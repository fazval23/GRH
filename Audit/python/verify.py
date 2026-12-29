"""Auditoría independiente de NEXUS-Z I.

Ejecutar con python verify.py. Requiere numpy, sympy y mpmath. El informe JSON
sale por stdout. No se leen ficheros de Wolfram ni se accede a la red.

Las cuadraturas y las sumas finitas comprueban la transferencia por partes.
No comprueban la cota aritmética eventual ni la no anulación de torsiones.
"""

import json
import math
import platform

import mpmath as mp
import numpy as np
import sympy as sp

Q, D = 18480, 9239
PHI = int(sp.totient(Q))
SCALES = (12 * Q, 22 * Q, 31 * Q, 42 * Q)
N_FREQ, N_GL = 12, 48
TOL = 2e-10
mp.mp.dps = 50


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def weights(stop):
    """Λ(n)(1 − (n/d)) en la clase 1 módulo Q, incluidas potencias."""
    for n in range(Q + 1, stop + 1, Q):
        fs = sp.factorint(n)
        if len(fs) == 1:
            p = int(next(iter(fs)))
            val = 1 - int(sp.legendre_symbol(n, D))
            if val:
                yield n, p, val


def exact():
    """Ventana h(Pt)=w(t)/√P de discreto.wl, sin redondear los logaritmos."""
    t, n, s, z, m, k = sp.symbols("t n s z m k")
    P = 22 * Q
    a, b = sp.Rational(1, 2), sp.Integer(2)
    h = (t - a)**3 * (b - t)**3 / sp.sqrt(P)
    op = sp.diff(t**2 * sp.diff(h, t), t).expand()

    def integ(poly, left=a):
        prim = sp.integrate(poly.expand(), t)
        return sp.expand(prim.subs(t, b) - prim.subs(t, left))

    # El salto y el centrado continuo se integran por separado, frente a
    # las primitivas de tramos completos usadas en la otra auditoría.
    jump = integ((P / n - 1 / t) * op, n / P)
    check(sp.simplify(jump - h.subs(t, n / P)) == 0, "signo del salto")
    check(integ(op) == 0 and integ(op / t) == 0, "cancelación de términos anteriores")
    ih = P * integ(h)
    check(sp.simplify(P * integ(sp.log(P*t) * op) - ih) == 0, "signo del logaritmo")
    kernel_res = sp.residue((k - m) / (PHI * s * (s-1) * (s-z)), s, z)
    check(sp.cancel(kernel_res - (m-k)/(PHI*z*(1-z))) == 0, "residuo del resto")
    check(sp.cancel(PHI*z*(z-1)*kernel_res - (k-m)) == 0, "residuo del detector")
    summed = sp.summation(h.subs(t, n/P).expand(), (n, P//2, 2*P))
    correction = sp.simplify(ih - summed)
    tv = 2 * h.subs(t, sp.Rational(5, 4))
    check(bool(-tv < correction) and bool(correction < 0), "variación y signo")
    active = [(r, p, v) for r, p, v in weights(2*P) if 2*r > P]
    prime = sum(v * sp.log(p) * h.subs(t, sp.Rational(r, P)) for r, p, v in active)
    # La constante 1/17 se anula exactamente.
    transformed = sum(v * sp.log(p) * jump.subs(n, r) for r, p, v in active)
    transformed -= P * (integ(sp.log(P*t) * op) / PHI + integ(op)/17)
    discrete = PHI * prime - summed
    residual = sp.simplify(discrete - PHI*transformed - correction)
    check(residual == 0, "identidad exacta")
    check(sp.simplify(discrete - PHI*transformed) != 0, "omisión de la corrección")
    return dict(P=P, jump_log_constant_and_residues=True, identity_error=str(residual),
                correction_exact=str(correction), correction=float(correction),
                discrete=float(discrete), variation=float(tv), omission_detected=True)


def curve(t):
    """Derivadas de w(t) = [(t − 1/2)(2 − t)]³."""
    v = (t - 0.5)*(2 - t)
    vp = 2.5 - 2*t
    return v**3, 3*v**2*vp, 6*v*(vp**2 - v)


def legendre(P, terms, nodes, u, offset):
    """Integra la ventana y el operador en tramos separados por n/P."""
    intervals = [mp.mpf(1)/2] + [mp.mpf(n)/P for n, _ in terms if P < 2*n < 4*P] + [mp.mpf(2)]
    integral = transformed = mp.mpc(0)
    for a, b in zip(intervals, intervals[1:]):
        for x, wt in nodes:
            t = (a+b + (b-a)*x)/2
            dt = wt * (b-a)/2
            r = sum(lam*(1/mp.mpf(n) - 1/(P*t)) for n, lam in terms if n <= P*t)
            r -= mp.log(P*t)/PHI + offset
            w, wp, wpp = curve(t)
            z = mp.exp(-mp.j*u*mp.log(t)) / mp.sqrt(P*t)
            h = z*w
            kh = z*(t*t*wpp + (1-2*mp.j*u)*t*wp - (mp.mpf(1)/4 + u*u)*w)
            integral += dt * P * h
            transformed += dt * P * kh * r
    return integral, transformed


def direct(P, u):
    """Se suman todos los enteros de la ventana, sin Euler-Maclaurin."""
    result = np.clongdouble(0)
    for start in range(P//2, 2*P+1, 65536):
        x = np.arange(start, min(start+65536, 2*P+1), dtype=np.float64)
        t = x/P
        w = ((t-0.5)*(2-t))**3
        result += np.sum(w / np.sqrt(x) * np.exp(-1j*float(u)*np.log(t)), dtype=np.clongdouble)
    return mp.mpc(str(result.real), str(result.imag))


def hurwitz_large(s, x):
    """Desarrollo de Euler–Maclaurin para ζ(s,x) a x≥110880.

    La comparación de 6 y 8 términos controla la estabilidad numérica.
    No se utiliza esta cuadratura como certificado de error riguroso.
    """
    a = mp.mpf(x)
    leading = a/(s-1) + mp.mpf(1)/2
    terms = [mp.bernoulli(2*k)*mp.rf(s,2*k-1)/(mp.factorial(2*k)*a**(2*k-1))
             for k in range(1,9)]
    check(abs(mp.fsum(terms[6:])) < mp.mpf("1e-45"), "estabilidad de Hurwitz")
    return mp.power(a, -s) * (leading + mp.fsum(terms))


def via_hurwitz(P, u):
    """Suma independiente por telescopado de ζ(s,l)−ζ(s,h+1).

    La expansión de w en potencias enteras de t deja siete sumas de potencias
    complejas. Con P par se incluyen los dos extremos, donde w vale cero.
    """
    a = mp.mpf(1)/2
    coeff = [mp.mpf(1)]
    for c, d in [(-a, 1)] * 3 + [(2, -1)] * 3:
        coeff = [c*x + d*y for x, y in zip(coeff + [0], [0] + coeff)]
    answer = mp.mpc(0)
    for j, val in enumerate(coeff):
        s = a + mp.j*u - j
        answer += val * mp.power(P, s-a) * (hurwitz_large(s, P//2) - hurwitz_large(s, 2*P+1))
    return answer


def window(P, nodes, idx):
    terms = [(n, v*mp.log(p)) for n, p, v in weights(2*P)]
    active = [(n, lam) for n, lam in terms if P < 2*n < 4*P]
    check(len(active) >= 1, "ventana sin pesos")
    point_errors, continuous_errors, corrections, squares, squares_r = [], [], [], [], []
    offset = [mp.mpf(0), mp.mpf(1)/17, -mp.mpf(3)/29, mp.mpf(1)/71][idx]
    for j in range(N_FREQ):
        u = mp.cos((2*j+1)*mp.pi/(2*N_FREQ))  # medida de arcoseno de masa 1
        prime = sum(lam*curve(mp.mpf(n)/P)[0] * mp.exp(-mp.j*u*mp.log(mp.mpf(n)/P))
                    / mp.sqrt(n) for n, lam in active)
        ih, ir = legendre(P, terms, nodes, u, offset)
        summed = direct(P, u)
        corr = ih - via_hurwitz(P, u)
        lhs = PHI*prime - summed
        rhs = PHI*ir + corr
        continuous_errors.append(abs(prime - ih/PHI - ir))
        point_errors.append(abs(lhs - rhs))
        corrections.append(abs(corr))
        squares.append(abs(lhs)**2)
        squares_r.append(abs(rhs)**2)
    energy = mp.fsum(squares)/N_FREQ
    energy_r = mp.fsum(squares_r)/N_FREQ
    err_energy = abs(energy-energy_r)/max(1, energy)
    check(max(point_errors) < TOL and err_energy < TOL, "discrepancia de cuadratura")
    return dict(P=P, terms_in_window=[n for n, _ in active], terms_through_2P=len(terms),
                offset=float(offset), max_abs_error_continuous=float(max(continuous_errors)),
                max_abs_error_discrete=float(max(point_errors)),
                max_abs_hurwitz_correction=float(max(corrections)),
                chebyshev_energy_direct=float(energy), chebyshev_energy_transfer=float(energy_r),
                scaled_energy_error=float(err_energy))


if __name__ == "__main__":
    check(sp.isprime(D) and D % Q == Q//2 - 1 and math.gcd(Q,D) == 1, "admisibilidad")
    nodes = list(zip(*mp.gauss_quadrature(N_GL, "legendre")))
    report = dict(python=platform.python_version(), sympy=sp.__version__, numpy=np.__version__,
                  mpmath=mp.__version__, Q=Q, d=D, phi=PHI, legendre_nodes_per_interval=N_GL,
                  chebyshev_nodes_per_window=N_FREQ, working_dps_integrals=mp.mp.dps,
                  discrete_sum="float64, accumulated in clongdouble",
                  note="La corrección usa la zeta de Hurwitz a 50 dígitos, independiente de la suma directa. "
                       "La prueba polinómica de SymPy detecta el término de manera exacta. "
                       "La comparación de energía emplea los mismos 12 nodos en ambos lados.",
                  tolerance=TOL, symbolic=exact(),
                  windows=[window(P, nodes, idx) for idx, P in enumerate(SCALES)], passed=True)
    print(json.dumps(report, ensure_ascii=False, indent=2, allow_nan=False))

"""Normalization tests for NEXUS-Z II.

Run python verify.py with mpmath and sympy. The tests read no Wolfram
files and make no assumption about zeros off the critical line.
"""

import json
import platform

import mpmath as mp
import sympy as sp

mp.mp.dps = 65
Q, D = 18480, 9239
PHI = int(sp.totient(Q))
NODES = 24
HALF = mp.mpf(1) / 2
RHO = mp.mpc(mp.mpf(5) / 8, mp.mpf(7) / 3)
MULT = 2
TOL = mp.mpf("1e-40")
PACKET = (1, 2, 258720, 258721, 258722, 794641, D**2)


def check(test, tag):
    if not test:
        raise ArithmeticError(tag)


def weight(n):
    """Evaluate b(n) on selected integers, including prime powers."""
    fs = sp.factorint(n)
    if n % Q != 1 or len(fs) != 1:
        return mp.mpf(-1)
    p = int(next(iter(fs)))
    return PHI * mp.log(p) * (1 - int(sp.legendre_symbol(n, D))) - 1


def w(t):
    return ((t-HALF) * (2-t))**3 if HALF <= t <= 2 else mp.mpf(0)


def mellin_w(z):
    """Antiderivative in t for each monomial, including z+j = 0."""
    coeff = [-1, mp.mpf(15)/2, -mp.mpf(87)/4, mp.mpf(245)/8,
             -mp.mpf(87)/4, mp.mpf(15)/2, -1]
    return mp.fsum(c * ((2**(z+j) - HALF**(z+j))/(z+j) if z+j else mp.log(4))
                   for j, c in enumerate(coeff))


def pair(z):
    return [float(mp.re(z)), float(mp.im(z))]


def finite_packet():
    check(D % Q == Q//2-1 and sp.isprime(D), "twist")
    check(weight(D**2) == PHI * mp.log(D) - 1, "prime power weight")
    rows = []
    # Integrate in log P and sum all active windows on each interval.
    # Summing the whole packet checks the support convention.
    nodes = list(zip(*mp.gauss_quadrature(72, "legendre")))
    cut = sorted({mp.log(n) + sign * mp.log(2) for n in PACKET for sign in (-1,1)})
    coeff = [(mp.log(n), weight(n) / mp.sqrt(n)) for n in PACKET]
    points = []
    for left, right in zip(cut, cut[1:]):
        for x, wt in nodes:
            v = (left + right + x * (right - left))/2
            terms = [(ln-v, c*w(mp.exp(ln-v))) for ln, c in coeff if abs(ln-v)<mp.log(2)]
            if terms:
                points.append((v, wt * (right-left)/2, terms))
    for s, u in [(mp.mpc(mp.mpf(6)/5, mp.mpf(1)/3), mp.mpf(2)/3),
                 (mp.mpc(mp.mpf(9)/8, -mp.mpf(4)/3), -HALF),
                 (mp.mpc(mp.mpf(7)/6), mp.mpf(0)),
                 (RHO, mp.mpf(3)/5)]:
        def integrate(cutoff):
            return mp.fsum(wt * mp.exp((HALF-s)*v) *
                           mp.fsum(b*mp.exp(-mp.j*u*t) for t, b in terms)
                           for v, wt, terms in points if (v < mp.log(2)) == cutoff)

        small, tail = integrate(True), integrate(False)
        direct = small + tail
        series = mp.fsum(weight(n)*mp.power(n,-s) for n in PACKET)
        expected = series * mellin_w(s-HALF-mp.j*u)
        error = abs(direct-expected)
        check(error < TOL, "finite Mellin identity")
        check(abs(small) > TOL, "compact contribution")
        if u:
            check(abs(direct-series*mellin_w(s-HALF+mp.j*u)) > mp.mpf("1e-7"),
                  "negative test for the modulation sign")
        rows.append(dict(s=pair(s), u=float(u), integral=pair(direct),
                         compact_part=pair(small), abs_error=float(error)))
    return rows


def pole_and_damping():
    """Test the projection and limit in v = log P."""
    freqs = [mp.cos((2*j+1)*mp.pi/(2*NODES)) for j in range(NODES)]
    vs = [mellin_w(RHO-HALF-mp.j*u) for u in freqs]
    # Integrate independently in t to check the antiderivative of w.
    via_quad = [mp.quad(lambda t: w(t)*t**(RHO-HALF-mp.j*u-1), [HALF, 1, 2])
                for u in freqs]
    err = max(abs(a-b) for a, b in zip(vs, via_quad))
    check(err < TOL, "window transform")
    norm2 = mp.fsum(abs(v)**2 for v in vs) / NODES
    projected = mp.fsum(x*mp.conj(y) for x, y in zip(via_quad, vs)) / NODES
    check(norm2 > 0 and abs(projected-norm2) < TOL, "Hermitian projection")
    check(abs(mp.fsum(x*y for x,y in zip(via_quad, vs))/NODES - norm2) > TOL,
          "negative test for omitted conjugation")
    r = mp.mpf(1)/8
    low = mp.log(2)

    def energy(v, damping):
        raw = MULT**2 * norm2 * abs(mp.exp((RHO-HALF-damping)*v))**2
        return raw * mp.exp((1-2*RHO.real)*v)

    observed = []
    for width in [1, 4, 16, 64]:
        mass = mp.quad(lambda v: energy(v, 0), [low, low+width])
        check(abs(mass-MULT**2*norm2*width)<TOL, "logarithmic mass")
        observed.append(dict(log_width=width, critical_mass=float(mass)))
    finite = mp.quad(lambda v: energy(v, r), [low, mp.inf])
    check(abs(finite - MULT**2*norm2*2**(-2*r)/(2*r)) < TOL, "damped mass")

    def projected_abel(h, damping):
        # x = (h+damping)(v-log 2). Retain the phase of F until it
        # is multiplied by the phase of the Mellin weight.
        def integrand(x):
            v = low + x/(h+damping)
            signal = -MULT*projected * mp.exp((RHO-HALF-damping)*v)
            return signal * mp.exp((HALF-RHO-h)*v)
        return h / (h+damping) * mp.quad(integrand, [0, mp.inf])

    trials = []
    maxerr = mp.mpf(0)
    for k in [1, 3, 6, 12, 24]:
        h = HALF**k
        pole = projected_abel(h, 0)
        regular = projected_abel(h, r)
        bound = mp.sqrt(norm2 * finite * h/2) * 2**(-h)
        ratio = abs(regular/bound)**2
        maxerr = max(maxerr, abs(pole+MULT*norm2*2**(-h)),
                     abs(regular+MULT*norm2*h*2**(-h-r)/(h+r)),
                     abs(ratio-4*h*r/(h+r)**2))
        check(maxerr<TOL and abs(regular)<=bound+TOL, "limits and Cauchy")
        trials.append(dict(h=float(h), scaled_pole=float(pole.real),
                           scaled_damped=float(regular.real), cauchy_bound=float(bound),
                           squared_ratio=float(ratio)))
    return dict(rho=pair(RHO), multiplicity=MULT, damping=float(r), nodes=NODES,
                vector_norm_squared=float(norm2), window_error=float(err),
                expected_pole_limit=float(-MULT * norm2),
                expected_damped_limit=0, finite_damped_mass=float(finite),
                critical_mass=observed, trials=trials, max_test_residual=float(maxerr))


if __name__ == "__main__":
    packet = finite_packet()
    report = dict(python=platform.python_version(), mpmath=mp.__version__, sympy=sp.__version__,
                  working_digits=mp.mp.dps, absolute_tolerance=float(TOL), Q=Q, d=D, phi=PHI,
                  ns=PACKET, finite_packet=packet,
                  max_packet_error=max(x["abs_error"] for x in packet),
                  model=pole_and_damping(), passed=True)
    print(json.dumps(report, ensure_ascii=False, indent=2, allow_nan=False))

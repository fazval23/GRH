"""Independent symbolic and numerical tests for the accumulated mean.

Use Python 3.12, mpmath and sympy. The arithmetic finite-scale tests use a
known centering offset. The signal with a conjugate pair of poles is synthetic.
"""

import json
import platform

import mpmath as mp
import sympy as sp

mp.mp.dps = 60
Q, D = 18480, 9239
PHI = int(sp.totient(Q))
OFFSET = mp.mpf(1) / 17
BETA, GAMMA = mp.mpf(5) / 8, mp.mpf(7) / 3
Z = mp.mpc(BETA, GAMMA)
C = 2/(PHI*Z*(1-Z))
U = C/Z
TOL = mp.mpf("1e-40")


def check(test, tag):
    if not test:
        raise ArithmeticError(tag)


def pair(z):
    return [float(mp.re(z)), float(mp.im(z))]


def symbolic():
    p, n, v, t, b, g = sp.symbols("p n v t b g", positive=True)
    s, z, y, c, d = sp.symbols("s z y c d")
    jump = p/n - 1 - sp.log(p/n)
    center = p*(sp.log(p)-1)+1
    # Each nonzero frequency has zero mean over a period.
    u, w = sp.symbols("u w", real=True)
    wave = 2*(u*sp.cos(g*t)-w*sp.sin(g*t))
    average = sp.integrate(wave**2, (t, 0, 2*sp.pi/g)) * g/(2*sp.pi)
    # Transform the two distinct exponential modes separately.
    transformed = (c/z)*(1/(s-z)-1/s) + (d/y)*(1/(s-y)-1/s)
    phi = c/(s-z) + d/(s-y)
    test = {
        "discrete_derivative": sp.diff(jump,p)-(1/n-1/p),
        "entry_value": jump.subs(p,n),
        "log_centering": sp.diff(center,p)-sp.log(p),
        "laplace_antiderivative": sp.diff(-sp.exp(-s*v)/s,v)-sp.exp(-s*v),
        "mean_transform": transformed-phi/s,
        "residue": sp.limit((s-z)*transformed,s,z)-c/z,
        "energy_slope": average-2*(u**2+w**2),
        "decaying_energy": sp.integrate(sp.exp(-2*b*t),(t,0,sp.oo))-1/(2*b),
    }
    for label, expr in test.items():
        check(sp.simplify(expr) == 0, label)
    return list(test)


def arithmetic(scale):
    """Check every admissible n ≤ P against integration in v = log x."""
    terms = []
    for n in range(Q+1, scale+1, Q):
        factors = sp.factorint(n)
        if len(factors) == 1:
            weight = mp.log(int(next(iter(factors)))) * (1-int(sp.legendre_symbol(n,D)))
            if weight:
                terms.append((n,weight))
    t = mp.log(scale)
    def integrand(v):
        return mp.exp(v)*(mp.fsum(c*(mp.mpf(1)/n-mp.exp(-v))
                                  for n,c in terms if v>=mp.log(n))-v/PHI-OFFSET)
    value = mp.quad(integrand, [0, *(mp.log(n) for n,_ in terms), t])
    closed = mp.fsum(c*(mp.mpf(scale)/n-1-mp.log(mp.mpf(scale)/n)) for n,c in terms)
    closed -= (scale*(t-1)+1)/PHI+OFFSET*(scale-1)
    check(abs(closed-value)<TOL, "arithmetic primitive")
    return dict(P=scale, active_ns=[n for n,_ in terms], A=float(value),
                abs_error=float(abs(closed-value)))


def mean(t):
    return 2*mp.re(U*mp.expm1(Z*t))


def phi(s):
    return C/(s-Z) + mp.conj(C)/(s-mp.conj(Z))


def model():
    points = []
    for t in [mp.mpf(1)/8, 1, 15]:
        value = mp.quad(lambda v: 2*mp.re(C*mp.exp((Z-1)*v))*mp.exp(v), [0,t])
        check(abs(value-mean(t))<TOL, "mean integral")
        points.append(dict(t=float(t), A=float(value), abs_error=float(abs(value-mean(t)))))
    transforms = []
    # Integrate the normalized signal over a finite interval and bound the tail.
    # |A(t)| ≤ 4|U| exp(βt). The cutoff is chosen independently of phase.
    for s in (mp.mpc(2,1), mp.mpc(3,-0.5)):
        step = mp.pi/GAMMA
        cuts = [j*step for j in range(81)]
        tail = 4*abs(U)*mp.exp((BETA-s.real)*cuts[-1])/(s.real-BETA)
        value = mp.quad(lambda t: mean(t)*mp.exp(-s*t), cuts)
        err = abs(value-phi(s)/s)
        check(tail<TOL and err<TOL, "Laplace transform")
        check(abs(value-phi(s))>mp.mpf("1e-7"), "missing factor 1/s")
        transforms.append(dict(s=pair(s), integral=pair(value), abs_error=float(err),
                               analytic_tail_bound=float(tail)))
    # At full periods the persistent wave has exactly this mean square.
    slope = 2*abs(U)**2
    energy = []
    for k in [1,4,16,64]:
        cuts = [j*mp.pi/GAMMA for j in range(2*k+1)]
        length = cuts[-1]
        value = mp.quad(lambda t: (mean(t)*mp.exp(-BETA*t))**2, cuts)
        # Explicit correction from -2 Re(U) exp(-βt) in the normalized signal.
        transient = (2*U.real**2/BETA)*(-mp.expm1(-2*BETA*length))
        transient -= 8*U.real*mp.re(U*mp.expm1((-BETA+mp.j*GAMMA)*length) /
                                     (-BETA+mp.j*GAMMA))
        err = abs(value-slope*length-transient)
        check(err<TOL, "integrated critical energy")
        energy.append(dict(periods=k, average=float(value/length), energy=float(value),
                           abs_error=float(err)))
    radial = []
    for k in [3,12,30,60]:
        h = mp.mpf(2)**(-k)
        value = h*phi(Z+h)/(Z+h)
        err = abs(value-U)
        check(err < h*abs(U), "radial residue")
        radial.append(dict(h=float(h), scaled_transform=pair(value), distance_to_limit=float(err)))
    return dict(rho=pair(Z), remainder_residue=pair(C), mean_residue=pair(U),
                primitive=points, laplace=transforms, asymptotic_energy_per_unit=float(slope),
                critical_energy=energy, radial=radial)


if __name__ == "__main__":
    check(sp.isprime(D) and D%Q==Q//2-1, "admissibility")
    report = dict(python=platform.python_version(), sympy=sp.__version__, mpmath=mp.__version__,
                  digits=mp.mp.dps, absolute_quadrature_tolerance=float(TOL),
                  symbolic_tests=symbolic(), Q=Q, d=D, phi=PHI, centering_offset="1/17",
                  arithmetic=[arithmetic(k*Q) for k in [22,44]], model=model(), passed=True)
    print(json.dumps(report, indent=2, allow_nan=False))

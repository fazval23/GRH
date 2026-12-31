"""Numerical checks of the analytic supplement. Requires mpmath 1.3.0."""
from fractions import Fraction as F
from mpmath import mp

mp.dps = 70
tol = mp.mpf("1e-55")


def require(predicate, message):
    if not predicate:
        raise ValueError(message)


def whole(f):
    return mp.quad(f, [0, mp.mpf("0.01"), 1, 10, mp.inf])


def sharp_tests():
    """Integrate in physical time and compare to exact rational arithmetic."""
    a = F(3, 5)
    largest = mp.zero
    print("lambda    beta     2 beta E (exact)      2 beta E (decimal)")
    for b in (F(7, 10), a):
        beta = mp.mpf(b.numerator) / b.denominator
        for rate in (1, 4, 16, 64, 256):
            c = rate - mp.mpf(a.numerator) / a.denominator
            value = whole(lambda t: (rate * mp.expm1(-c*t) / c)**2 * mp.exp(-2*beta*t))
            ratio = F(rate**2) / ((rate + b - a) * (rate + 2*b - a))
            error = abs(2*beta*value - mp.mpf(ratio.numerator) / ratio.denominator)
            require(error < tol and 0 < ratio < 1, "concentration test")
            if a == b:
                require(ratio == F(rate) / (rate + a), "boundary value")
            largest = max(largest, error)
            print(f"{rate:>5}   {str(b):>6}   {str(ratio):>18}      {mp.nstr(2*beta*value, 13)}")
    print("maximum absolute discrepancy", mp.nstr(largest, 6))


def complex_test():
    """Use independent time and two-triangle formulas with nonreal coefficients."""
    beta = mp.mpf(7) / 10
    cs = [(1 + 2*mp.j, 1 + mp.j), (2 - mp.j, 2 - 3*mp.j),
          (-mp.j, beta)]
    # g_beta(t) = sum c exp(-r t). Include a removable quotient at r=beta.
    def signal(t):
        return sum(c * (t*mp.exp(-beta*t) if r == beta else
                        (mp.exp(-r*t) - mp.exp(-beta*t)) / (beta-r)) for c, r in cs)

    def gram(conjugate):
        def star(w):
            return mp.conj(w) if conjugate else w
        return sum(c * star(d) / (2*beta*(r+star(s))) *
                   (1/(beta+r) + 1/(beta+star(s)))
                   for c, r in cs for d, s in cs)

    direct = whole(lambda t: abs(signal(t))**2)
    error = abs(direct - gram(True))
    wrong = abs(direct - gram(False))
    require(error < tol and wrong > mp.mpf("0.1"), "Hermitian pairing")
    print("complex energy", mp.nstr(direct, 14))
    print("absolute discrepancy", mp.nstr(error, 6))
    print("error with conjugation omitted", mp.nstr(wrong, 9))


if __name__ == "__main__":
    sharp_tests()
    complex_test()
    print("PASS")

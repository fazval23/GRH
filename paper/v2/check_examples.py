"""Recheck the finite examples in the NEXUS-Z reader's edition with Python 3.8+."""
from fractions import Fraction as F
from math import fsum, gcd, isqrt, log


def prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def check(statement, label):
    if not statement:
        raise ValueError(label)
    print("PASS", label)


def main():
    small = [n for n in range(20) if prime(n)]
    check([[p for p in small if p % 4 == r] for r in (1, 3, 2, 0)]
          == [[5, 13, 17], [3, 7, 11, 19], [2], []], "p. 1 / primes below 20")

    Q, d = 18480, 9239
    p, n = 18481, 258721
    check(d == Q // 2 - 1 and all(map(prime, (d, p, n))) and
          p == Q + 1 and n == 14 * Q + 1, "p. 3 / primes and remainders")
    squares = {k * k % d for k in range(d)}
    check(2145**2 % d == p % d == 3 and n % d not in squares,
          "p. 3 / quadratic residue and nonresidue")
    check(sum(gcd(k, Q) == 1 for k in range(Q)) == 3840, "p. 3 / totient")
    check(2 * (F(1, n) - F(1, 2 * n)) == F(1, n), "p. 3 / endpoint factor")

    for k in (1, 10, 100):
        h = F(1, k)
        s = 3 + h
        ratio = 2 * (s - 3) / (s - 3)**2
        check(ratio == 2 * k and h * ratio == 2, f"p. 4 / double zero at h = {h}")

    # Composite midpoint rule on the original interval [n, 2n].
    count = 100000
    dx = n / count
    approx = dx * fsum(2 * log(n) * (1 / n - 1 / (n + (i + .5) * dx))
                       for i in range(count))
    area = 2 * log(n) * (1 - log(2))
    check(abs(approx - area) < 1e-9 and f"{area:.5f}" == "7.64892",
          f"p. 7 / single-prime area = {area:.10f}")

    # For exp(-a*t), the normalized integral is h / (a + h).
    for k in (1, 10, 100):
        h = F(1, k)
        check(h / (0 + h) == 1 and h / (1 + h) == F(1, k + 1),
              f"p. 8 / constant and decaying averages at h = {h}")

    beta = F(70, 100)
    check([1 / (2 * (beta - a)) for a in (F(60, 100), F(69, 100))] == [5, 50],
          "pp. 7, 10 / energy multipliers")


if __name__ == "__main__":
    main()

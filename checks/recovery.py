"""Exact arithmetic checks of the finite normalization and product inversion.

These finite checks supply no premise of the mathematical argument.
Run with an ordinary Python 3 interpreter. No packages are required.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import prod


def check(p):
    q = Fraction(p)

    @lru_cache(None)
    def gl(n):
        return prod((q**n - q**a for a in range(n)), start=Fraction(1))

    @lru_cache(None)
    def gaussian(n, k):
        return prod(q**n - q**a for a in range(k)) / gl(k)

    def mu(n):
        return (-1)**n * q**(n*(n-1)//2)

    def phi(n):
        return gl(n) / q**(n*n)

    window = 0
    for nu, K, delta in product(range(3), range(1, 9), range(4)):
        m = K + delta
        X = q**(-m)
        Z = phi(m+K) * phi(2*m+nu+1+K)
        for i in range(-K, K+1):
            b, D = m+i, 2*m+nu-i
            first = prod(1 - q**(-a)*X for a in range(i+1, K+1))
            second = prod(1 - q**(-nu-1-a)*X**2 for a in range(1-i, K+1))
            assert Z == first * second * phi(b) * phi(D+1)
            window += 1

    # One weight. Fix the final quotient with dimension H, character
    # dimension e, desired exponent v and total correction j. Sum over
    # the subspace dimension y, the entry shift i, and u = j-y-i.
    flags = 0
    for H, v, j in product(range(9), range(1, 6), range(9)):
        for e in range(H+1):
            total = Fraction(0)
            for y in range(min(j, H)+1):
                h = H-y
                subgroup = q**(-y*e) * gaussian(H, y)
                for i in range(j-y+1):
                    u, b = j-y-i, v+i
                    weight = gl(v)*gaussian(b, v)
                    summand = (mu(y) * q**(b*(h-e)) / gl(b)
                               * mu(u) * q**(-u*(e+b)) / gl(u))
                    total += subgroup * weight * summand
            assert total == (q**(v*(H-e)) if j == 0 else 0)
            flags += 1
    return window, flags


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    counts = [check(p) for p in (3, 5, 7, 11, 17)]
    print("primes 3 5 7 11 17")
    print("finite-product identities", sum(a for a, _ in counts))
    print("product inversion identities", sum(b for _, b in counts))
    print("PASS")

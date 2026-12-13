#!/usr/bin/env python3
"""Exact checks for Sections 3 and 4 of the two manuscripts.

Python 3.10+, standard library only. The arithmetic is independent of Lean.
All comparisons use rational numbers. Decimal approximations are printed
only for orientation. No candidate points are enumerated by this script.
"""
from fractions import Fraction as F
from math import comb, prod


def volume_terms():
    m, k, h = 28, 57, F(1, 15)
    h1 = sum(F(1, j) for j in range(1, m + 1))
    h2 = sum(F(1, j*j) for j in range(1, m + 1))
    x = [max(F(0), 1 - i*h) for i in range(2*m + 1)]
    f = [u**(k+1) for u in x]
    derivative = [(k+1)*u**k for u in x]
    slope = [derivative[0]] + [(1 - f[i])/(i*h) for i in range(1, 2*m + 1)]

    def triangle(i, j):
        if i != j:
            return (slope[i] - slope[j])/((j-i)*h*k*(k+1))
        if i == 0:
            return F(1, 2)
        return (slope[i] - derivative[i])/(i*h*k*(k+1))

    c = [(-1)**i * comb(m, i) for i in range(m+1)]
    incoming = 4*h*h*sum(c[i]*c[j]*triangle(2*i, 2*j)
                         for i in range(m+1) for j in range(m+1))
    removed = -4*h*h*sum(c[i]*c[j]*triangle(i, i+j)
                         for i in range(1, m+1) for j in range(m+1))
    full = 2*h2/(k*(k+1))
    first = h1/k
    mixed = h1*h1/(k*(k+1))
    return first, mixed, full, incoming, removed


def ratio(c):
    if c not in range(1, 30):
        raise ValueError("codimension must be in [1,29]")
    gaps = prod(F(c**5 - j**5, 29**5) for j in range(c))
    weights = prod(F(1+100*j, 31-j) for j in range(c))
    return F(665601, 10)**c / (gaps*weights)


def run():
    first, mixed, full, incoming, removed = volume_terms()
    margin = mixed - 2*F(1, 640)*first - 5*(full + incoming - removed)
    A = 640*10**16
    delta = F(1624, A)
    error = (16 + F(2, 640))*(20*((1+delta)**56-1) + 60*delta) + F(612, A)
    if not (8707222 < 10**11*incoming < 8707224
            and 17235410 < 10**11*removed < 17235413
            and 66795862231873677 < 10**22*margin < 66795862231873678):
        raise ArithmeticError("a printed interval in Section 3 failed")
    if not (0 <= removed <= full and error < F(1, 10**7) < F(66, 10**7) < margin):
        raise ArithmeticError("insufficient volume surplus")
    ratios = {c: ratio(c) for c in range(1, 30)}
    M = max(ratios.values())
    critical = [c for c, value in ratios.items() if value == M]
    if critical != [28] or not 3164*10**89 < 32*M < 3165*10**89 < 10**93:
        raise ArithmeticError("intersection bound failed")
    print("Node-volume margin > 66/10^7. Approximation:", format(float(margin), ".16g"))
    print("Uniform error < 1/10^7. Upper estimate:", format(float(error), ".10g"))
    print("Unique maximizing codimension:", critical[0])
    print("floor(32 M*) =", (32*M).numerator // (32*M).denominator)
    print("All 29 exact rational comparisons passed.")


if __name__ == "__main__":
    run()

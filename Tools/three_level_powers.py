"""Exact integer root bounds for generating the Lean witnesses."""
from fractions import Fraction as Q
from functools import cache

UNIT = 2**48


@cache
def root_bounds(x, exponent):
    """Enclose x**(m/n) by comparing n-th powers of integers."""
    m, n = exponent.as_integer_ratio()
    if x < 0 or m < 0:
        raise ValueError("Expected nonnegative input and exponent")
    if n == 1:
        return x**m, x**m
    target = (UNIT**n * x.numerator**m) // x.denominator**m
    lo, hi = 0, 1 << ((target.bit_length() + n - 1) // n)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**n <= target:
            lo = mid
        else:
            hi = mid
    return Q(lo, UNIT), Q(hi, UNIT)

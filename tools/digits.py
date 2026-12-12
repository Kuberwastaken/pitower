"""Enclose log10(t_3) and its mantissa. Python 3 standard library only.

All inputs to products and quotients are positive. Decimal ln and exp are
correctly rounded to nearest, so one adjacent representable number on each
side encloses the exact value. We use the same padding for basic arithmetic.
"""
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
from fractions import Fraction as Q

getcontext().prec = 70
getcontext().rounding = ROUND_HALF_EVEN


def atan_bounds(q):
    # Alternating series for atan(1/q), stopped after a negative term.
    s = sum(Q((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(60))
    return s, s + Q(1, 121*q**121)


def enclose(upper):
    # Machin's identity. Reverse endpoints in the subtracted term.
    pi = 16*atan_bounds(5)[upper] - 4*atan_bounds(239)[not upper]
    out = D.next_plus if upper else D.next_minus
    p = out(D(pi.numerator)/D(pi.denominator))
    logp = out(p.ln())
    log10 = (D.next_minus if upper else D.next_plus)(D(10).ln())
    t = p
    for _ in range(2):
        t = out(out(t*logp).exp())
    return out(out(t*logp)/log10)


lo, hi = enclose(False), enclose(True)
assert int(lo) == int(hi) == 666262452970848503
print("log10(t_3) in", lo, hi)
digits = []
for upper, x in enumerate((lo, hi)):
    out = D.next_plus if upper else D.next_minus
    fraction = out(x - D(int(lo)))
    mantissa = out(out(fraction*out(D(10).ln())).exp())
    print("mantissa bound", mantissa)
    digits.append(int(out(mantissa*D(10)**9)))
assert digits == [9080222455, 9080222455]
print(f"{int(lo)+1:,} digits before the point, beginning {digits[0]}")

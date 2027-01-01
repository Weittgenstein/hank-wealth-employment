"""Rational envelopes for the first-moment example and its capped laws.

The survival integrals and disintegration in the corollary are analytic.
The cap is n=r². Affine endpoint/slope tests below cover all r>=1.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("assertions required")

zero, tail, central = map(Q, (".02", ".001", ".979"))
e, B = Q(".9"), Q("1.054")
assert zero + tail + central == 1
assert (tail + central) * (e / Q(".98")) == e
assert Q(".997") + 3*tail == 1
# E[min(X,r²)] = 3 - 2/r ranges from one to three.
for mean in (1, 3):
    atom = (1-tail*mean) / central
    assert Q(".95") < atom < Q("1.13")
    assert central*atom + tail*mean == 1
    assert zero + tail + 2*B*tail*mean <= Q(".027324") < Q(".05")
# Mean cost on the tail plus the compensating central displacement.
assert 2*tail*2 == Q(".004")
# b_s^a <= .56 B. Consumption at large labels is bounded below by
# .62 chi and shifted wealth by 2.5 chi, with chi >= (1+a)/4.
assert Q(".56")*B < Q(".60")
assert 3-Q(".60") > 2
assert Q(".5") - Q(".60")/4 > Q(1,4)
assert Q(".33") >= 4*Q(".08")
assert Q(".62")/4 > Q(".08")
assert (Q("2.5")/4-Q(1,4))*4 >= Q(".5")
assert B/2 < 1 and 1+Q(".56")*B < Q("1.62") and B < Q("1.62")
# For g=1+a and g=c the lower bound is tail*coef²*(4r-3).
for coef in (Q(1,4), Q(".08")):
    slope, intercept = 4*tail*coef**2, -3*tail*coef**2
    assert slope > 0 and slope+intercept == tail*coef**2
print("Pareto charge <= .027324, W1 <= .004/r, positive second-moment slopes")

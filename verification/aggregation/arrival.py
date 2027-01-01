"""Rational margins in clock, contact and packing. No stochastic simulation."""
from fractions import Fraction as Q
from math import comb


def clock():
    b, u, l, r = map(Q, (".33", ".338", "1.8", ".002"))
    a, v = Q(".003"), Q(".002")
    e, f = Q(".363"), Q(".531")
    gain = (Q(".603")-Q(".052")-u/10)/Q(".9") + Q(".149")*(
        1/Q(".55")-Q("1.526")/Q(".9")) - Q(".55")
    assert gain > Q(".04")
    lo = l*b*(1-(u/e)**2)-r*u-2*a-3*v*v/b
    hi = l*u*(1-(b/f)**2)+r*u+2*a
    assert Q(".26")**2 < lo < hi < Q(".63")**2
    assert Q("1.054")*Q(".009")**2 < Q(".01")**2
    assert r*Q(".34")+2*a+3*v*v/b-l*b*(1-(Q(".34")/e)**2)+Q(".20")**2 < 0
    assert 1-(l+r)*Q(".348")-2*a-Q(".052")/100 > 0
    assert (Q(".20")-Q(".052")/100)/2 > Q(".099") > Q(1, 11)
    assert 11**2*Q("2.5") < 20**2
    assert Q(".99799")*(l*(u**-2-e**-2)-r/b**2-2*a/b**3-3*v*v/b**4) > Q("1.90")


def contact():
    # Coefficient of v^(2+i) in 10^(-4) times the third derivative.
    h = [Q((-1)**i*comb(5, i)*(i+5)*(i+4)*(i+3), 10000) for i in range(6)]
    assert 0 < sum(map(abs, h)) <= 1 and sum(h) == 0
    for j in range(3):
        assert sum(c/(i+3+j) for i,c in enumerate(h)) == 0
    y, Y, D = Q(".703"), Q(".735"), Q("1.00201")
    assert 3*Q(".339")**2/Q(".99799") < Q(".35")
    assert 100*y*Q(".0585")/10000 > Q(".0004")
    assert Q(".634") + Q(".1") + Q(".3")**2/(200*y) < Y
    x = Q(".3")**2/(200*y**2)
    assert Q(".33")**3/(2*D*Y*(1+x)) > Q(".024")
    assert ((1-x)/(D*Q("2.95"))-Q(".338")**3*D/(2*y))/(1+x) > Q(".30")
    assert Q(".024")*Q(".0001")/(100*Y*Q("2.95")) > Q(1, 10**8)


def sections():
    # Remaining calculus and geometry are in the analytic proof.
    p = Q(99, 100)  # lower bound for the fraction of retained dimensions
    assert 18*1024 <= 2**16
    assert Q(4*49, 2048) < Q(1, 2)
    assert 18/p < (7*Q(5, 8))**2 and Q(5, 8)**3 < Q(1, 4)
    assert Q(1, 4)+Q(1, 128)-p*Q(2, 3) < -Q(1, 3)
    assert 9/p < 4**2 and Q(3, 2048)+Q(1, 128)-p < -Q(1, 2)


if __name__ == "__main__":
    clock()
    contact()
    sections()
    print("Arrival, pricing and section margins passed.")

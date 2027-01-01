"""Rational checks for the annual arrival and market-compensator bounds."""
from fractions import Fraction as F


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def main():
    r, l, b, u = F(".002"), F("1.8"), F(".330"), F(".338")
    lo = l*b*(1-(u/F(".363"))**2)-r*u-2*F(".003")-3*F(".002")**2/b
    hi = l*u*(1-(b/F(".54"))**2)+r*u+2*F(".003")
    check(F(".26")**2 < lo < hi < F(".63")**2, "conditional root coefficient")
    e = (F(".600")-F(".052")-F(".1")*u)/F(".9")+F(".147")*(1/F(".55")-F("1.525")/F(".9"))-F(".55")
    check(e > F(".039"), "employed at low wealth")
    check(F(".53")+F(".052")*F(".01") < F(".531"), "employed upper speed")
    check((F(".20")-F(".052")*F(".01"))/2 > F(".099") > F(1,11), "root speed")
    print("Gamma in (.26,.63), employed speed in (.039,.531)")

    # Time left w <= .04. Limit policy b + min(y,.024) - .01w.
    A, B, d = F(".011"), F(".023"), F(".04")
    cap = F(".024")
    check(u+cap == F(".362") < F(".363") and b-F(".01")*d > F(".329"), "capped policy")
    check(F(".001")*F(".362")+F(".003")+F("1.5")*F(".002")**2/F(".329") < F(".01"),
          "capped drift")
    check(F(".052")*cap+F(".01") < F(".0113"), "ratio derivative")
    check(A-d/4 == F(".001") and B+F(".0113")*d < cap, "terminal strip")
    check(d*(B-A) == F(".00048"), "strip width")
    print("terminal strip [.00044,.00092] at t=.96, ratio stays in [.001,.024)")

    # Smooth terminal correction, all current states and all wealth.
    M, sigma, root = F(".02"), F(".002"), F(".2")
    tol = M+sigma/2
    kappa = F(".375")
    check(root**2 == d and b-tol*root > F(".325"), "positive smooth candidate")
    margin = M/2-sigma**2/(4*sigma)
    check(margin == F(".0095"), "curvature deduction")
    check(F(".001")*kappa+F(".003")-margin/root
          +F("1.5")*sigma**2/F(".325")
          +F(".9")*kappa*((kappa/F(".363"))**2-1)<0, "smooth barrier")
    rate = F(".05")
    check(2*tol+F(".052")*F(".045")*root < rate and root/4 <= rate, "ratio change")
    check(1/b**2-1/kappa**2 < F("2.1") and 2/b**3 < 56, "observation norm")
    osc = F(".003")*root + 2*sigma
    check(osc == F(".0046"), "public motion")
    check((56*(osc+rate)+F("2.1")*F("1.8")*root)/300 < F(".0128"), "forecast")
    check((F(".0128")+F(56,8000))**3*8000 == F(".396")**3, "measurement")
    check(root**3 == F(8000,10**6), "bandwidth limit")
    print("terminal reading: .0128 sqrt(w) + 56 Delta/w, <= .396 Delta^(1/3) at stated lead")

    # Triangular pulse and a trapezoid on the entire interval [0,.6].
    atom, stop = F(".0014"), F(".00009")
    density = F(".001")
    head = density*F(".5")
    end = density*F(".1")/2
    mass = atom+head+end
    liquid = atom*stop/2 + head*F(".25") + end*(F(".5")+F(".1")/3)
    centre = (1-liquid)/(1-mass)
    x = F(".42")
    check(F("1") < centre < F("1.002"), "body")
    check(F("1.5")*mass+liquid < F(".005")*(1-x+x*x/2-x**3/6), "outside domain")
    check(F(".5")+F(".33")-F(".36")*2 > F(".01"), "upper seed")
    h = F(".18")
    check(1+h+(h**2/2)/(1-h) < F("1.2") and F("1.2")**10*F(".16") < 1, "survival")
    check(stop < (F(".099")*F(".1"))**2, "first hits")
    check(atom*(1-h) > F(".00114"), "early arrivals")
    theta = F(".000224")
    check(atom*F(".16") == theta, "persistent atom")
    check(2*F(".011")/F(".63") > F(".034"), "incoming positive density")
    print("annual continuous example, initial fringe H", F("1.5")*mass+liquid,
          "body centre", centre, "boundary atom >= .000224 from t=.1")

    # Repeated arrivals after the initial pulse.
    check(F(".15")-F(".005")/F(".531") > F(".1"), "left window")
    check(F(".15") > F(".005")/F(".039"), "last switch")
    low = F(".00075")
    check(theta*l*(1-F(".2")*F(".005")/F(".531"))/F(".531") > low, "outgoing")
    check(l*F(".1")/F(".039") < F("4.62"), "outgoing upper")
    check(F(".002") < (F(".099")/2)**2, "return window")
    check(F(".2")/2*low*F(".002")*(1-l*F(".1")/2) > F(".00000013"), "return mass")
    print("outgoing per wealth .00075 to 4.62; repeated entries >= 1.3e-7 times length cubed")

    # Distinguish the stock at T- from the flow concentrated at T.
    jump = F(".000000072")
    check(F(".16")*density*d*(B-A)/F("1.054") > jump, "terminal entrants")
    D = 1-r
    check(D*F(".26")**2*theta/u**3 > F(".00039"), "drift")
    check(F(".26")**2*theta/u**3/F("2.78") > F(".00014"), "shareholder rate floor")
    check(F(".63")**2/300/b**3/F("2.52") < F(".0147"), "shareholder rate cap")
    print("additional shareholder discount rate < .0147 in domain, > .00014 in example from t=.1")
    check(D*theta*(1/u**2-1/F(".375")**2) > F(".00036"), "drop from earlier hits")
    check(D*jump*(1/F(".362")**2-1/F(".375")**2) > F(".000000037"), "additional drop")
    print("terminal entrants > 7.2e-8, S drift loss > .00039, drop > .00036 + 3.7e-8")


if __name__ == "__main__":
    main()

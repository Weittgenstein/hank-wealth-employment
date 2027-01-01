"""Rational cross-checks for the two-band projection and spending comparison."""
from fractions import Fraction as Q
from itertools import product

def check():
    # A five-atom core, with a separate small low-wealth group.
    mass=list(map(Q,(".05",".2",".3",".2",".2")))
    # The conditional projection is a shift followed by clipping.
    l,h=Q("2.13"),Q("2.69")
    low,high=Q("2.5")-Q(".05")*Q("2.12"),Q("2.5")-Q(".05")*Q("1.5")
    assert sum(mass)==Q(".95")
    y=list(map(Q,("1.95","2.31","2.49","2.57","2.85")))
    def avg(x):
        return sum(p*i for p,i in zip(mass,x))
    def clip(u):
        return min(h,max(l,u))
    k=(low-sum(p*clip(a) for p,a in zip(mass,y)))/sum(mass[1:-1])
    x=[clip(v+k) for v in y]
    assert k>0 and avg(x)==low
    assert any(a!=b for a,b in zip(x,y)) and avg(list(map(clip,y)))<low
    assert all(x[i]<=x[i+1] and x[i+1]-x[i]<=y[i+1]-y[i] for i in range(4))
    tilted=[(3*i+j)/4 for i,j in zip(x,y)]
    assert [clip(v+k/4) for v in tilted]==x
    n=0
    for z in product((l,Q("2.5"),Q("2.535"),Q("2.55"),h), repeat=len(x)):
        if low<=avg(z)<=high:
            n+=1
            for w in (y,tilted):
                assert avg([(a-b)*(c-b) for a,b,c in zip(w,x,z)])<=0
    assert n>100
    print("conditional projection and relaxed normal tested on",n,"competitors; clip-only rejected")
    # Explicit oblique projection effect even for uniform c and k.
    # x=1 for E, 1/2 for U, equal D. Integral x*(-TDx) is positive.
    e,u=Q(".9"),Q(".1")
    xe,xu=Q(1),Q(".5")
    d=Q(".4")
    mean=e*xe+u*xu
    energy=e*xe*d*(mean/e-xe)-u*d*xu*xu
    assert energy==Q(".01") and energy<Q(".07")*(e*xe**2+u*xu**2)
    # Inverse-utility and budget identities by tensor-product interpolation.
    # Multiply the first by c1^2*c2^2 and the spending identity by c1*c2.
    # The exposure coefficient is evaluated at c2, with k1 in the divided difference.
    for c1,c2 in product(map(Q,(".33",".37",".52",".63")),repeat=2):
        assert c2**2-c1**2==-(c1+c2)*(c1-c2)
        for k1,k2 in product((Q(".149"),Q(".238")),repeat=2):
            lhs=(c1-c2)*c1*c2-k1*c2+k2*c1
            rhs=(c1*c2+k1)*(c1-c2)-(k1-k2)*c1
            assert lhs==rhs
            if c1!=c2 and k1!=k2:
                assert lhs!=(c1*c2+k1)*(c1-c2)-(k1-k2)*c2
    print("oblique sign witness",energy,"and exact quotient identities, wrong cross coefficient rejected")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()

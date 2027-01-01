"""Outward rational checks for the annual domain with excess outside the core."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions required")
POOL = runpy.run_path(str(Path(__file__).resolve().parents[1]/"pool"/"bounds.py"))
LOC = runpy.run_path(str(Path(__file__).resolve().parents[1]/"pool"/"localize.py"))
ep, em, root, up, psi, e, u = [POOL[n] for n in ("ep","em","root","up","psi","e","u")]
down = LOC["down"]
mass, speed, slope = Q(".05"),Q(".052"),Q(".047")
B,D = Q("1.054"),Q("1.00201")
a,b,j,s = map(Q, (".531",".674",".363",".33"))
l,h,o = map(Q, ("2.13","2.69","2.12"))
k,K = Q(".149"),Q(".238")
penalty = Q(2)
cap = mass/penalty
gap = Q(1,10**13)
def maximum(p):
    return (mass-p)/penalty

def chord(l,h,o,d,D,p):
    # Use W=(mass-p)/penalty. Affine in p. d multiplies excess at T.
    total = o*p+d*maximum(p)
    return 16*D*((h*(1-p)-Q("2.5")+total)/l**2+
                 (Q("2.5")-total-l*(1-p))/h**2)/(h-l)

def envelope(l,h,o,d,D,b,floor,j,n=1024):
    # Extremize the Jensen and chord bounds on all adjacent closed cells.
    def m(p):
        return chord(l,h,o,d,D,p)
    lo,hi,top = Q(1),Q(0),Q(0)
    for i in range(n):
        x,y=mass*i/n,mass*(i+1)/n
        A,B=sorted((m(x),m(y)))
        lo=min(lo,root((1-y)**3/B)-gap+x*floor)
        if j:
            assert A>u/b**2 and (B+e/b**2)**2 < 4*(e-y)*(A-u/b**2)/j**2
            hi=max(hi,root((e-x)*(B-u/b**2))+y/j)
        top=max(top,B+y/floor**2)
    return lo,hi,top

def public():
    lo,hi,top=envelope(l,h,o,1,D,b,s,j)
    print("new C floor, A and mu ceilings", down(lo),up(hi),up(top))
    assert lo>Q(".603") and hi<Q("1.526") and top<Q("2.95")
    for p in (0,mass):
        W=maximum(p)
        assert l*(1-p)<Q("2.5")-o*p-W and Q("2.5")-Q("1.5")*p<h*(1-p)
        G=(Q("2.5")-Q("1.5")*p)*root(D)/4
        assert G+a*(p+W/2)<Q(".634")
        assert e**2>Q("1.395")*(G-(u-p)*a+a*W/2)>0
    assert Q("2.5")+B*(Q(".13")+slope)<h

def improve(row,first=False):
    l,h,o,rho=map(Q,row)
    D=ep(rho)
    B=ep(Q(".05")+rho)
    a,b,oc=l/(4*root(D)),h*root(D)/4,o*root(D)/4
    d=Q("1.04")
    assert ep(Q(".039")-Q(".002"))<d
    floor,j=(Q(".19"),None) if first else (Q(".33"),Q(".361"))
    ci,ah,_=envelope(l,h,o,d,D,b,floor,j,512)
    cx=Q(".625")*root(D)
    y,Y=ci+u,(cx+u)/(1-200*rho**2)
    r,R=Q(".05")-rho,Q(".05")+rho
    assert ci-R>Q(".338")
    g=ci-R-4*psi*Y**3*Q(".375")**2/(27*e**3*Q(".99")**3)
    assert g>Q(".375")
    drift=Q('.55') if rho>Q('.002') else Q('.46')
    assert rho/s**2+Q('1.8')*(Q(64,9)+drift-1/Q('.338')**2)+2*Q('.003')/s**3+3*Q('.002')**2/s**4<0
    assert rho*(Q(64,9)+drift)-drift+Q('.2')*(1/s**2-Q(64,9))<0
    assert Q(64,9)+drift<1/(Q('.361') if rho>Q('.002') else Q('.363'))**2
    if first:
        print("first improvement",down(ci),down(g),up(Y))
        return
    al=e**2/(cx-u*a+mass*max(0,a-floor))
    k=psi*(y/Q("1.011")/ah)**3
    K=psi*(Y/Q(".99")/al)**3
    F=max(Y-Q("2.5")*k*ah,Q("2.5")*K*al-y)
    rr=F/(200*y)
    assert a>floor and k<K and j<oc
    savings=cx-r-j+K*(1/j-al)
    assert savings>=max(Q(".338"),cx-r)-floor
    fm=min(Q(".38")-rho-b,ci-b+K*min(0,1/b-ah/e))
    # Charge the excess only once, whether employed or unemployed.
    tail=max(mass*max(0,oc-a)*(1+K/(a*oc)),cap*d*root(D)/4*(1+K/a**2))
    fx=max((u*(max(b,oc)-Q(".38")+rho)+tail)/e,
           Q(".388")+rho-a,cx-k*ah-a)
    low=Q("2.5")-B*(Q(".05")+max(Q(".300"),-fm))
    high=Q("2.5")+B*(Q(".13")+max(slope,fx))
    out=Q("1.5")+B*(Q(".01")+max(Q(".55"),savings))
    return low,high,out,rr

def localize():
    rows=[("1.50","3.45","3.50",".009"),("1.69","2.90","2.16",".0055"),
          ("2.04","2.698","2.11",".003"),("2.13","2.69","2.12",".002")]
    improve(rows[0],True)
    print("input (G low, G high, O intercept, rate) and output (lower down, rest up)")
    for row,target in zip(rows,rows[1:]):
        l,h,o,r=improve(row)
        print(*row,"->",down(l),up(h),up(o),up(r))
        x,y,z,w=map(Q,target)
        assert x<l and h<y and o<z and r<w
    improve(rows[-1])
    print("employment floor .363 recovered at final spread")


def support():
    assert ep(speed)<B and em(-speed)>Q(".948")
    assert Q("1.5")+B*Q(".56")<o and Q("2.5")-B*Q(".35")>o
    assert root(D)*o/4<a and root(D)/4<a/2
    # When the scale L>1, excess d=4L-2. Verify the affine lower
    # bound H >= 1.5 + .948d + .18 - 1.062L > 2.5L on [1,infinity).
    assert Q("1.5")+Q(".948")*2+Q(".18")-2*a>Q("2.5")
    assert Q(".948")*4-2*a>Q("2.5")
    assert Q("2.5")>4*root(D)*Q(".62")
    # Integration with the new weight. rho=1+d/2, L=max(1,rho/2)
    # gives rho^2/L <= 1+3d/2, with equality at d=0 and 2.
    assert penalty>=Q("1.5")
    assert a*a/Q(".65")<a*a+K
    assert 1/(2*a) < penalty*(1/j-1/b)
    # Broader support at the upper end in both the fixed point
    # and the frozen trial environment.
    ap=Q(".509")
    fhi=(Q(".634")-u*Q(".378"))/e-ap+K*(1/ap-Q("1.395")/e)
    jump=a/2*(1+K/a**2)*cap
    assert fhi>slope and Q("2.5")+B*(Q(".13")+fhi)<Q("2.93")
    assert (u*(b-Q(".378"))+jump)/e<slope
    assert Q("1.094")*slope<Q("1.046")*Q(".740")
    print("cap on current excess and upper feedback",up(cap),up((u*(b-Q(".378"))+jump)/e))

def response():
    # Inverse normalized consumption z=omega/v, v=c/L.
    P,Z,omega=Q(".04"),Q("12"),Q(".65")
    V=Q(".272")+Q(".246")*P
    dc=V+mass*a*a*Z/omega
    da=Q(".949")*V/a**2+mass*Z
    dy=Q("1.001")*dc+Q(".59")*P
    dk=3*K*(dy/Q(".703")+da/Q("1.395"))
    rem=(Q(".334")+Q(".55"))*P+Q("1.055")*mass*(a*a+K)*Z+Q(".203")*dk
    m=Q("1.055")+K/a**2
    N=m*V+rem
    assert rem<Q(".6422") and m<Q("1.9") and B*N<Q("1.25")
    U=2*a
    assert Q(".708")*D**2*max(Q(".55"),U)<Q(".76")
    b1=D*Q(".708")*root(D*(1+K/j**2)*U**2/(2*s**3))
    b2=4*D*root(D)*(2*o)/(Q("1.5")*(root(Q(3))-gap))
    b3=4*D**2*root(D*4*o)/Q("1.5")
    assert b1+b2+b3<20
    print("three discount terms",up(b1),up(b2),up(b3))
    # Evaluate both extrema of the derivative coefficients for each box.
    for category,vlo,invlo,amp,qmin in [
            ("ordinary",j,1/U,Q("4.44"),Q("1.21")),
            ("large",Q(".62"),Q(0),Q("2.90"),Q("1.08"))]:
        ka=max(1/vlo-Q("1.395")/e,Q("1.526")/e-invlo)
        aa=max(3/(Q("1.395")*vlo)-2/e,2/e-3*invlo/Q("1.526"))
        I=(dc+P)/e+3*K*ka*(dc/Q(".703")+Q(".802")*P)+K*aa*da
        if category=="ordinary":
            assert 2/(j*(j*j+k))<amp**2
            assert Q(".95")*4*(root(k)-gap)>qmin**2
            assert Q(".95")*2*s>(qmin*omega)**2
        else:
            assert 2/vlo**3<amp**2 and Q(".95")*2*vlo>qmin**2
        assert 2/s**3<Q("7.47")**2 and D*Q(".708")/s**2<Q("6.55")
        lin=amp*I+(Q("7.47")*Q(".76")+20)*P
        cross=Q("6.55")*P*(I+Q(".76")*P)
        eta=(lin+root(lin**2+4*cross))/(2*qmin*Z)
        print(category,"I, relative bound",up(I),up(eta))
        assert eta<Q(".91")

def tail():
    # Homogeneous flow, all lengths up to one.  Its terminal Picard map
    # is a contraction on [.70,1.054].  tau is the unit consumption.
    z=Q(".70")
    high,low=Q(".264"),Q(".174")
    assert B*root(D)/4<high and low<z/(4*root(D))
    assert 1-high>z and speed*B-low<-Q(".119")
    lpos=B*root(D)/(4*z)
    assert B*lpos<Q(".40")
    # For x>=3 truly unconstrained, H_T in [.625,1.77]x.
    assert 3-B*Q(".56")>2 and 2+3-B*Q(".56")>3
    assert B+o/3<Q("1.77")
    assert B*Q("1.77")*root(D)/(4*Q(".625"))<Q(".75")
    assert Q(".634")-Q(".048")+K/Q(".62")<1
    pos=Q("1.5")+B
    assert Q(".40")*pos<Q("1.5") and Q(".40")*Q(".75")<1
    assert lpos*pos<1
    # For x<=3 compare the affine lower bound on H_s to spending and
    # the convex upper bound on employed income less spending.
    def cmax(x):
        return a*(1+B*x/2)
    def Hmin(x):
        return Q("1.5")+x+Q(".18")-cmax(x)
    def cmin(x):
        return Q(".286")+Q(".179")*x
    for x in (0,3):
        assert Q(".18")-cmax(x)+low*x>-1
    assert Q(".55")+high/2<1
    for x in (Q(".5"),3):
        assert Hmin(x)>Q("1.5")
        assert Hmin(x)>4*root(D)*cmin(x)
        assert Q(".586")+K/cmin(x)-cmin(x)+high*x<1
    # Second moment decreases above threshold for every positive interval.
    coef=2*Q(".119")-Q(".119")**2
    assert 10*coef>2*B
    assert Q(".003")*2*Q("1.0005")/Q(".0005")>10
    print("tail consumption slope floor, ceiling, wealth drift ceiling",low,high,"-.119")
    print("absolute flow error <= 1.054 times time, second moment strictly down at >=10")


def examples():
    # Full-support family, no bound on the second moment beyond finiteness.
    low,wide=Q(".04"),Q(".003")
    center=(1-low*Q(".000045")-wide)/(1-low-wide)
    assert Q(".95")<center-Q(".01")<center+Q(".01")<Q("1.13")
    assert 0<e*(1-wide)<1-low-wide
    assert low+wide+penalty*B*wide<mass
    assert low*em(-Q("1.8"))>Q(".00661")
    assert (1/Q("1.5")+penalty*B)*Q(".005")<mass
    assert low*Q("1.5")>Q(".005")
    # The heavy tail piece has mass .003/n and shape 2+n^(-2).
    # Its second moment exceeds .006*n for every positive integer n.
    assert 2*wide==Q(".006")
    assert Q(".625")*4==Q("2.5") and Q(".625")*2>1
    print("center and sufficient mass budget, zero lower",up(center),up(low+wide+penalty*B*wide),
          down(low*em(-Q("1.8"))))
    assert em(speed)>Q("1.052") and Q("1.052")*Q("1.99")>2
    assert B*Q(".55")<Q(".58")
    # Full support and mass in the former gap for every shape in (2,3].
    right=Q(".625")
    assert B*Q(".56")<Q(".60")<right<1-B*Q(".35")
    density=Q("1.5")/(1+2*(right+Q("1.5")))**4
    minor=wide*u*em(-Q("1.8"))*density/B
    assert Q(".025")*minor>Q(2,10**9)
    print("common gap U mass > 2e-9 on [.60,.625], E at least .9 times this after .5")
    # Negative control. A small atom of very rich households is affordable.
    # Removing the scale destroys a global bound from inverse consumption.
    for d in (4,400,40000):
        p=Q(".01")/d
        L=(1+Q(d)/2)/2
        assert p+penalty*p*d<mass
        for disc in (Q(".948"),Q(1)):
            wealth=Q(".01")+d*disc
            c=(1-p*wealth)/(1-p)
            assert Q(".95")<c<Q("1.13")<wealth
        assert Q("2.5")*L>o and Q("2.5")*L*p>o*p
        assert Q(".62")<Q(".8")<Q(".9")<2*a
        raw=Q(".72")*p*L**2
        scaled=raw/L
        assert scaled<Q(".004")
        print("excess, unscaled lower ratio, normalized lower/upper",d,down(raw),
              down(scaled),up(scaled/Q(".65")))
    assert raw>18

def main():
    POOL["main"]()
    LOC["opening"]()
    public()
    support()
    response()
    localize()
    tail()
    examples()

if __name__=="__main__":
    main()

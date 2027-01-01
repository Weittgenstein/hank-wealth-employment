"""Rational certificates for the annual two-band HANK fixed point."""
from fractions import Fraction as Q
from pathlib import Path
import runpy
if not __debug__:
    raise RuntimeError("assertions required")
k0=runpy.run_path(str(Path(__file__).resolve().parents[1]/"cohort"/"bounds.py"))
up,ep,em,root=[k0[n] for n in ("up","exp_hi","exp_lo","sqrt_hi")]
D,B=Q("1.00201"),Q("1.054")
a,b,o,j,s=map(Q,(".531",".674",".531",".363",".33"))
l,h,O=map(Q,("2.13","2.69","2.12"))
e,u,p=map(Q,(".9",".1",".05"))
cl,ch,al,ah=map(Q,(".603",".634","1.395","1.526"))
ml,mh,yl,yh,k,K=map(Q,("2.48","2.95",".703",".735",".149",".238"))
F=Q(".137")
psi=Q(".4")*(Q("1.44")/Q(".725"))**2
r=Q(".002")
def line(name,*values):
    print(name,*[up(x) for x in values])

def inputs():
    assert D>ep(r) and B>ep(Q(".052"))
    assert D*D< Q("1.0041") and B*(D-1)<Q(".0022")
    assert l*l>16*D*a*a and h*h*D<16*b*b and O*O*D<16*o*o
    assert (1-p)*(h-Q("2.5"))>p
    assert a>=o
    # Bounds over a continuous mass axis. For fixed mass the lower and upper A
    # surrogates increase in the mass of low-wealth employed households.
    assert 1/ch**2>ml
    def mg(x):
        return 16*D*((h-Q("2.5")+(O-h)*x)/l**2+(Q("2.5")-l+(l-O)*x)/h**2)/(h-l)
    assert mg(p)<mg(0)
    n=1000
    for i in range(n):
        x,y=p*i/n,p*(i+1)/n
        assert (1-y)**3>mg(x)*(cl-s*x)**2
        Cmax=(Q("2.5")-Q("1.5")*x)*root(D)/4
        assert Cmax+y*o<ch
        assert mg(x)+y/s**2<mh
        assert e**2>al*(Cmax-(u-y)*a)
        # f(t) = sqrt((e-t)*(mg-(u-mass+t)/b^2))+t/j, 0<=t<=mass.
        high=mg(x)
        low=mg(y)-u/b**2
        assert low>0 and (high+e/b**2)**2 < 4*(e-y)*low/j**2
        assert (e-x)*(high-u/b**2)<(ah-y/j)**2
    assert cl+u==yl and (ch+u)/(1-200*r*r)<yh
    assert psi*(yl/Q("1.011")/ah)**3>k and psi*(yh/Q(".99")/al)**3<K
    assert 1+Q(".01")<Q("1.011") and ep(Q(".01"))<Q("1.011") and em(-Q(".01"))>Q(".99")
    assert Q("7.5")*k*ah/yl>1
    assert max(yl-Q("2.5")*k*ah,Q("2.5")*K*al-yh)<F
    assert F*mh/(ml*200*yl)<r
    assert k*ah/(Q(".8")*yl)>Q(".40")
    assert mh*yh/(64*Q(".40"))<50*yl*Q(".948")*ml
    assert yh/(64*Q(".40"))<50*yl*Q(".948")
    assert em(-Q(".052"))>Q(".948")
    assert Q(4,27)*Q("1.011")**3*ah**2/psi<Q(".478")**2
    assert (cl-Q(".052")-u*Q(".338")-K*al)/e>Q(".18")
    line("G marginal chord at p=0,.05 and r-update",mg(0),mg(p),F*mh/(ml*200*yl))

def drift():
    assert Q(".18")+k/Q(".375")>Q(".375")
    assert Q(64,9)+Q(".46")<1/j**2
    assert (r/s**2+Q("1.8")*(Q(64,9)+Q(".46")-Q(".338")**-2)
            +2*Q(".003")/s**3+3*Q(".002")**2/s**4)<0
    assert r*(Q(64,9)+Q(".46"))-Q(".46")+Q(".2")*(s**-2-Q(64,9))<0
    high=(ch-Q(".048")-u*Q(".33"))/e-j+K*(1/j-al/e)
    assert Q(".51")<high<Q(".55")
    assert Q("1.5")+B*Q(".56")<O
    assert o-Q(".18")<Q(".55")
    assert Q("2.5")-B*Q(".35")>l and Q("2.5")+B*Q(".164")<h
    # Frozen-price reconstruction, before the sharp support bounds.
    l0,h0,a0,b0=map(Q,("2.04","2.93",".509",".734"))
    assert l0**2>16*D*a0*a0 and h0**2*D<16*b0*b0
    assert B*(b0+K/a0)/l0<Q(".63")
    def flo(c):
        return (cl-u*Q(".390"))/e-c+min(0,K*(1/c-ah/e))
    def fhi(c):
        return (ch-u*Q(".378"))/e-c+max(0,K*(1/c-al/e))
    f0=min(flo(b0),Q(".378")-b0)
    f1=max(fhi(a0),Q(".390")-a0)
    assert f0<=-Q(".300") and f1>=Q(".034")
    assert Q("2.5")+B*(f0-Q(".05"))>l0 and Q("2.5")+B*(f1+Q(".13"))<h0
    assert max(Q("2.5")-l0,h0-Q("2.5"))<Q(".55")
    # Employment feedback at the upper edge. Positive part only for low group.
    cap=(u*(b0-Q(".378"))+p*(o-a0)*(1+K/(a0*o)))/e
    assert Q(".390")<a0
    assert Q("2.5")+B*(Q(".13")+cap)<h and cap>Q(".034")
    assert u*(b-Q(".378"))/e<Q(".034")
    assert min(flo(b),Q(".378")-b)>-Q(".300")
    # A positive mass really reaches zero.
    assert (Q(".001")*Q(".34")+Q(".003")+Q("1.5")*Q(".002")**2/Q(".33")
            +Q(".20")**2/2+Q(".9")*Q(".33")*((Q(".34")/j)**2-1))<0
    assert Q(".05")*em(-Q("1.8"))>Q(".00826")
    center=(1-p*Q(".000045"))/(1-p)
    assert 1<center-Q(".01")<center+Q(".01")<Q("1.13")
    line("O saving, coarse G positive feedback, G upper drift",high,cap,u*(b-Q(".378"))/e)

def core():
    base=(h/l)**2
    def chord(m,x):
        return (m*x-m+1)**2/x**3
    m=((h/l)**3-1)/(base-1)
    x=3*(m-1)/m
    assert 1<x<base
    assert D*chord(m,x)/16<Q(".256")**2
    assert Q(".249")**2*16*D<1
    m=base*base+base+1
    x=3*(m-1)/(2*m)
    assert 1<x<base
    assert D**3*(m*x-m+1)/x**3/16<Q(".272")**2
    assert Q(".272")**2-Q(".249")**2<Q(".110")**2
    assert Q(".708")**2>Q(".5")
    assert b*Q(".708")*(D*h/l+l/(D*h))/4<Q(".246")
    # Oblique rank one projection. The bound is on the numerical range.
    low=Q(".249")*(1+k/b**2)
    high=Q(".256")*(1+K/a**2)
    J=root(high/(e*low))
    assert high>Q(".256") and J>1
    assert (J-1)*high/2<Q(".07")
    assert 1/e<Q("1.055")**2 and e<Q(".949")**2 and u/e<Q(".334")**2
    assert e*(1/a-1/b)**2/4+p*p*(1/j-1/b)**2/(e-p)<Q(".203")**2
    line("weighted rank, diagonal, signed cost",J,high,(J-1)*high/2)

def variational():
    # Energy of inverse consumption, coefficient on U is w.
    w=Q(".65")
    assert em(-Q(".05"))>Q(".95")
    assert min(2*s/w**2,4*(root(k)-Q(1,10**13)))*Q(".95")>Q("1.21")**2
    assert 2/(j*(j*j+k))<Q("4.44")**2
    assert 2/s**3<Q("7.47")**2
    assert Q(".708")*D**2*Q(".55")<Q(".40")
    # Discount perturbations in flow, terminal D, terminal B, residual cross term.
    b1=D*Q(".708")*root(D*(1+K/j**2)*o**2/(2*s**3))
    b2=4*D*root(D)*O/(Q("1.5")*root(Q(3)-Q(1,10**11)))
    b3=root(32*D/Q("1.5")**3)*D**2*(O-Q("1.5"))
    assert root(Q(3)-Q(1,10**11))**2<3
    assert b1+b2+b3<8
    assert D*Q(".708")/s**2<Q("6.55")
    assert 1/o>ah/e and 3/(o*ah)>2/e
    line("discount sensitivity of flow and two terminal terms",b1,b2,b3)

def system():
    P,Z,w=Q(".04"),Q("12"),Q(".65")
    assert 1/(1-200*r*r)<Q("1.001") and yh*400*r/(1-200*r*r)<Q(".59")
    V=Q(".272")+Q(".246")*P
    dc=V+p*o*o*Z/w
    da=Q(".949")*V/(a*a)+p*Z
    dm=32*D/l**3+Q(".708")*mh*D**2*P+2*p*Z/(s*w)
    dy=Q("1.001")*dc+Q(".59")*P
    dk=3*K*(dy/yl+da/al)
    df=(Q("7.5")*K*al/yh-1)*dy+5*K*da
    dp=max(Q(".708")*df+F*P,(Q(".708")*(mh*df+F*dm)+F*(mh/ml)*dm)/ml)
    rate=(dp+F*(mh/ml)*dy/yl)/(200*yl)
    assert rate<Q(".70")*P
    # S on low-wealth employment, including the direct spread term.
    work=(dc+P)/e+3*K*(1/j-al/e)*(dc/yl+Q(".802")*P)+K*(3/(j*al)-2/e)*da
    assert 400*r/(1-200*r*r)<Q(".802")
    lin=Q("4.44")*work+(Q("7.47")*Q(".40")+8)*P
    cross=Q("6.55")*P*(work+Q(".40")*P)
    outside=(lin+root(lin**2+4*cross))/(2*Q("1.21"))
    assert outside<Q(".87")*Z
    assert o*o/w<o*o+K
    rem=(Q(".334")+Q(".55"))*P+Q("1.055")*p*(o*o+K)*Z+Q(".203")*dk
    m=Q("1.055")+K/a**2
    raw=m*V+rem
    assert B*raw<Q("1.25")
    # upper box on the numerical range of the raw derivative, t=norm of projection
    n=128
    bound=0
    for i in range(n):
        t=Q(i+1,n)
        err=Q(".110")*root(1-Q(i,n)**2)+Q(".246")*P
        bound=max(bound,B*t*(Q(".07")*t+m*err+rem)+Q(".0022")*raw)
    assert bound<Q(".82")
    z=Q(".25")
    sq=(1-z)**2+2*z*(1-z)*bound+z*z*(B*raw)**2
    assert sq<Q(".962")<Q(".99")**2
    line("C A mu Y k F",dc,da,dm,dy,dk,df)
    line("spread low wealth, relative Lipschitz",work,rate/P,outside/Z)
    line("rem raw tilted-inner-product relaxed-square",rem,B*raw,bound,sq)

def main():
    k0["constants"]()
    inputs()
    drift()
    core()
    variational()
    system()

if __name__=="__main__":
    main()

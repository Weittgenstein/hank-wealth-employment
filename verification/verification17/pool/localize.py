"""A priori localization for two-band equilibria under the Osgood condition."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions required")
P=runpy.run_path(str(Path(__file__).with_name("bounds.py")))
psi,e,u,p,up,ep,root=[P[k] for k in ("psi","e","u","p","up","ep","root")]
def down(x):
    assert x>0
    z=x*10**7//1
    return f"{z//10**7}.{z%10**7:07d}"

def opening():
    # The coarse public ranges used here are those of ceiling15/osgood15.
    c,C,R,A,Y,K=map(Q,(".3677",".6374",".039","1.27",".7416",".324"))
    B,D=ep(Q(".089")),ep(R)
    assert B<Q("1.094") and (B-1)/Q(".089")<Q("1.046")
    assert Q("1.5")**2>16*c*c*D
    assert Q("3.45")**2*D<16*Q(".88")**2
    assert Q("1.046")*max(x+K/x for x in (c,Q(".88")))<Q(".89")*Q("1.5")
    assert C-c+K*(1/c-A)<Q(".740")
    assert Q("2.5")+B*Q(".13")+Q("1.046")*Q(".740")<Q("3.45")
    assert (Q("2.5")+Q("1.046")*Q(".740"))**2*D<16*Q(".85")**2
    for d in (e,Q(1)):
        for a in (0,C):
            assert (a-(1-d)*Q(".427"))/d - 4*psi*(a+Q(".156"))**3*Q(".85")**2/(27*d**3*Q(".99")**3)>-Q(".049")
    assert Q("2.5")-B*Q(".05")-Q("1.046")*Q(".899")>Q("1.5")
    assert B*Q(".30")<Q("1.046")*Q(".899") and B*Q(".034")<Q("1.046")*Q(".740")
    # Without conditioning on the low-asset event the same bound fails at the wider cap.
    assert Q("2.5")-B*Q(".05")-Q("1.046")*Q(".929")<Q("1.5")
    assert (1-p)*c>Q(".349")
    assert (Q(".349")-Q(".089")-u*Q(".6374"))/e-4*psi*Y**3*Q(".2")**2/(27*e**3*Q(".99")**3)>Q(".2")
    assert Q(".2")**2>D*Q(".19")**2
    saving=C-Q(".011")-Q(".19")+K*(1/Q(".19")-A)
    assert saving>Q(".55") and Q("1.5")+B*(Q(".01")+saving)<Q("3.50")
    assert Q("2.61")*Y**2<2 and Y/(200*Q(".449"))<Q(".009")
    print("clipped continuation at 3.45, present H <=2.5, low-type bounds and coarse rate passed")

def lower(x):
    return max(0,root(x)-Q(1,10**13))

def improve(row,first=False):
    l,h,o,rho=map(Q,row)
    D=ep(rho)
    B=ep(Q(".05")+rho)
    a,b,oc=l/(4*root(D)),h*root(D)/4,o*root(D)/4
    floor,j=(Q(".19"),Q(".19")) if first else (Q(".33"),Q(".361"))
    def chord(x):
        return 16*D*((h-Q("2.5")+(o-h)*x)/l**2+(Q("2.5")-l+(l-o)*x)/h**2)/(h-l)
    ci,ah=Q(1),Q(0)
    n=512
    for i in range(n):
        x,y=p*i/n,p*(i+1)/n
        lo=min(chord(x),chord(y))
        hi=max(chord(x),chord(y))
        ci=min(ci,lower((1-y)**3/hi)+x*floor)
        if not first:
            assert lo>u/b**2 and (hi+e/b**2)**2<4*(e-y)*(lo-u/b**2)/j**2
            ah=max(ah,root((e-x)*(hi-u/b**2))+y/j)
    cx=Q(".625")*root(D)
    y,Y=ci+u,(cx+u)/(1-200*rho**2)
    r,R=Q(".05")-rho,Q(".05")+rho
    assert ci-R>Q(".338")
    g=ci-R-4*psi*Y**3*Q(".375")**2/(27*e**3*Q(".99")**3)
    assert g>Q(".375")
    dr=Q(".55") if rho>Q(".002") else Q(".46")
    assert rho/Q(".33")**2+Q("1.8")*(Q(64,9)+dr-1/Q(".338")**2)+2*Q(".003")/Q(".33")**3+3*Q(".002")**2/Q(".33")**4<0
    assert rho*(Q(64,9)+dr)-dr+Q(".2")*(1/Q(".33")**2-Q(64,9))<0
    assert Q(64,9)+dr<1/(Q(".361") if dr>Q(".46") else Q(".363"))**2
    if first:
        print("first improvement: C floor, employment income at .375, upper Y",
              down(ci),down(g),up(Y))
        return
    al=e*e/(cx-u*a+p*max(0,a-floor))
    k=psi*(y/Q("1.011")/ah)**3
    K=psi*(Y/Q(".99")/al)**3
    F=max(Y-Q("2.5")*k*ah,Q("2.5")*K*al-y)
    rr=F/(200*y)
    assert a>floor and k<K and j<oc
    savings=cx-r-j+K*(1/j-al)
    assert savings>=max(Q(".338"),cx-r)-floor
    # Upper and lower drifts for any regime of the transfer, by comparison.
    fm=min(Q(".38")-rho-b,ci-b+K*min(0,1/b-ah/e))
    fx=max((u*(max(b,oc)-Q(".38")+rho)+p*max(0,oc-a)*(1+K/(a*oc)))/e,
           Q(".388")+rho-a,cx-k*ah-a)
    low=Q("2.5")-B*(Q(".05")+max(Q(".300"),-fm))
    high=Q("2.5")+B*(Q(".13")+max(Q(".034"),fx))
    out=Q("1.5")+B*(Q(".01")+max(Q(".55"),savings))
    return low,high,out,rr

def main():
    P["inputs"]()
    opening()
    rows=[("1.50","3.45","3.50",".009"),("1.69","2.90","2.16",".0055"),
          ("2.04","2.70","2.11",".003"),("2.13","2.69","2.12",".002")]
    improve(rows[0],True)
    print("input (G low, G high, O high, R abs) -> lower rounded down; others rounded up")
    for row,target in zip(rows,rows[1:]):
        l,h,o,r=improve(row)
        print(*row,"->",down(l),up(h),up(o),up(r))
        x,y,z,w=map(Q,target)
        assert x<l and h<y and o<z and r<w
    improve(rows[-1])
    print("final barrier with employed floor .363 checked, preconditions of the narrow box recovered")
if __name__=="__main__":
    main()

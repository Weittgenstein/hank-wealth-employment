"""Independent finite test cases, sign/moment mutations and fixed-point diagnostics."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

def cohort_unit():
    # Two-state pair law with memory exp(-2h)=3/5. Conditional cross-sectional
    # averages at the later time, no alignment or independence of wealth imposed.
    e,u,eta=Q(".9"),Q(".1"),Q(".6")
    cap={(1,1):e*(e+u*eta),(1,0):e*u*(1-eta),
         (0,1):u*e*(1-eta),(0,0):u*(u+e*eta)}
    x={(1,1):Q(".01"),(1,0):Q(".06"),(0,1):Q("-.1"),(0,0):Q("-.04")}
    def avg(a): return sum(cap[i,j]*a[i,j] for i,j in cap)
    def by(a,j): return sum(cap[i,j]*a[i,j] for i in (0,1))/(e if j else u)
    off=avg(x)
    x={k:v-off for k,v in x.items()}
    assert avg(x)==0 and sum(cap.values())==1
    gamma,r,g=Q(".319"),Q(".05"),Q(".02")
    d={(i,j):x[i,j]*(Q(".4") if j else Q(".25")) for i,j in cap}
    f={(i,j):(g/e if j else -g/u)-d[i,j]+by(d,j) for i,j in cap}
    v={k:r*x[k]+f[k] for k in cap}
    S=sum(j*cap[i,j]*x[i,j] for i,j in cap)
    z=sum(i*cap[i,j]*x[i,j] for i,j in cap)
    X=z-eta*S
    ds=sum(j*cap[i,j]*v[i,j] for i,j in cap)-2*S
    assert ds==(r-2)*S+g
    dz=sum(i*cap[i,j]*v[i,j] for i,j in cap)
    dx=dz-eta*(ds-2*S)
    a={(i,j):i-(e+(j-e)*eta) for i,j in cap}
    residual=sum(cap[k]*a[k]*(d[k]-gamma*x[k]) for k in cap)
    assert avg({k:y*y for k,y in a.items()})==e*u*(1-eta**2)
    assert sum(cap[k]*a[k]*x[k] for k in cap)==X
    assert dx==(r-gamma)*X+4*eta*S-residual
    assert dx!=(r-gamma)*X+2*eta*S-residual
    assert dx!=(r-gamma)*X+4*eta*S
    assert dx!=(r-gamma)*X+4*eta*S+residual
    assert avg({k:2*x[k]*v[k] for k in cap}) <= (
        2*r*avg({k:b*b for k,b in x.items()})+2*g*S/(e*u)
        -2*Q(".162")*(avg({k:b*b for k,b in x.items()})-S*S/(e*u)))
    print("cohort: centered drift and variance checked; 3 wrong identities rejected")

def finite_extremes():
    p,l,m=Q(".001"),Q("2.08"),Q("2.5")
    lhs=16*(p/l**2+(1-p)/m**2)
    def rhs(k):
        return (4/m-Q(".64")*p*(l-m)+Q(k)*p*(l-m)**2)**2
    assert rhs(".492")<lhs<=rhs(".493")
    # Gaussian moments. Mutations change the weights or omit the OU variance.
    for n,target in ((0,1),(1,0),(2,1),(3,0),(4,3),(5,0)):
        raw=0 if n%2 else Q(2*3**(n//2)+4*int(n==0),6)
        assert raw==target
    assert Q(4*3,6)!=1 and Q(2*3,6)!=0
    print("inverse consumption: .492 rejected, .493 passed; Hermite exact through degree five")

def fixed_arithmetic():
    # Decimal checks are cross-checks, not used to certify the error constants.
    from decimal import Decimal as D, localcontext
    exe=runpy.run_path(str(Path(__file__).with_name("quote.py")))
    with localcontext() as ctx:
        ctx.prec=65
        for n in (0,1,2,200,500,1000):
            t=D(n)/1000
            a=(-t/2).exp()
            b=(3*(1-(-t).exp())/4).sqrt()
            for z in (-400000,-399999,-12003,-2,0,1,5000,6231,400000):
                z0=D(z)*a/10000
                def phi(x):
                    y=(2*x).exp()
                    return (-D(".03")*(y-1)/(y+1)).exp()
                ref=(phi(z0-b)+4*phi(z0)+phi(z0+b))/6
                got=exe["hermite"](Q(n,1000),z)
                assert abs(ref-D(got.numerator)/got.denominator)<D("1e-9")
    print("54 Decimal cross-checks including extreme public codes passed")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("assertions required")
    cohort_unit()
    finite_extremes()
    fixed_arithmetic()

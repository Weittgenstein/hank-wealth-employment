"""Outward rational enclosures for the annual cohort quote."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions required")

U, E, CHI = Q(".1"), Q(".9"), Q(".09")
Y0, PSI = Q(".725"), Q(".4")*(Q("1.44")/Q(".725"))**2
N = 96
SCALE = 10**13
STEP = Q(1,N)

def lo(x):
    return Q((x*SCALE)//1,SCALE)

def hi(x):
    return -lo(-x)

def sqrt_hi(x):
    assert x >= 0
    b = Q(isqrt((x*SCALE**2)//1)+1,SCALE)
    assert (b-1/Q(SCALE))**2 <= x <= b*b
    return b

@lru_cache(maxsize=8192)
def expbox(x):
    assert abs(x)<=2
    r=Q(1)
    for j in range(27,0,-1):
        r=1+x*r/j
    tail=8*abs(x)**28/factorial(28)
    return lo(r-tail),hi(r+tail)

def exp_hi(x):
    return expbox(x)[1]

def exp_lo(x):
    return expbox(x)[0]

def minabs(x,y):
    assert x<=y
    return max(0,x,-y)

def left(x, a,b):
    assert 0<=a<=b
    return x*(a if x>=0 else b)

def right(x, a,b):
    return -left(-x,a,b)

def constants():
    # exp(2)<8, via the ratio of successive tail terms.
    assert sum(Q(2**i,factorial(i)) for i in range(6))+Q(2**6,factorial(6))/(1-Q(2,7)) < 8
    # |R_s|<=rho*(1-s).
    assert Q(".13")*Q("2.76")/Q("2.55")/(200*Q(".702")) < Q(".00101")
    assert Q(".1")*(Q(".519")-Q(".052")-Q(".338"))==Q(".0129")
    assert Q(".1")*(Q(".711")-Q(".048")-Q(".330"))==Q(".0333")
    assert Q(".0333")<Q("1.948")*Q(".018")
    # Conditional Cauchy / chord for the household wealth derivative.
    h,l=Q("2.84"),Q("2.08")
    m=((h/l)**3-1)/((h/l)**2-1)
    x=3*(m-1)/m
    assert 1<x<(h/l)**2
    assert (m*x-m+1)**2 < Q("1.037")**2*x**3
    g=1+Q(".223")/Q(".519")**2
    assert g*Q("1.037")*exp_hi(Q(".053"))/4 < Q(".501")
    assert exp_lo(Q(".047")-Q(".501"))/4>Q(".052")
    assert g*Q("1.037")*exp_hi(Q(".001"))/4 < Q(".476")
    assert exp_lo(Q(".047")-Q(".476"))/4>Q(".162")
    assert Q(".319")-Q(".157")==Q(".162") and Q(".319")+Q(".157")==Q(".476")
    assert 5*(2*l+Q("2.5"))/(Q("2.5")**3*l*l)<Q(".493")
    assert Q(".493")/Q("1.6")**2<Q(".193")
    assert (2*l+h)/(8*l*l)<Q(".203")
    assert 4/(Q("2.5")**2*h)>Q(".225")
    assert Q("3.2")*Q(".493")<Q("1.58")
    assert Q("7.5")*PSI*Q(".702")**2*exp_lo(-Q(".03"))/Q("1.518")**2>1

def propagate(s0,gl,gu,rho):
    sl,su=s0
    v=Q(".0025")
    box=[]
    kl,ku=expbox(-Q("1.95")*STEP)
    a,b=(1-ku)/Q("1.95"),(1-kl)/Q("1.95")
    # -2*.162+2*.052 = -.220.
    vl,vu=expbox(-Q(".220")*STEP)
    for i in range(N):
        snl=lo(left(sl,kl,ku) + (gl[i]-Q(".018")*rho)*a)
        snu=hi(right(su,kl,ku)+(gu[i]+Q(".018")*rho)*b)
        l,u=min(sl,snl),max(su,snu)
        assert -Q(".018")<=l<=u<=Q(".018")
        src=2*(gu[i]*max(0,u)+Q(".162")*max(l*l,u*u))/CHI
        vn=hi(vu*v+src*(1-vl)/Q(".220"))
        d=max(v,vn)-minabs(l,u)**2/CHI
        box.append((l,u,hi(Q(".157")*sqrt_hi(CHI*d))))
        sl,su,v=snl,snu,vn
    return box,(sl,su),v

# Cached time weights. No dependence on wealth or the initial bin.
def kernels():
    e=[expbox(-2*i*STEP) for i in range(N+1)]
    a=[(exp_lo(-Q(".271")*(N-j)*STEP),exp_hi(-Q(".267")*(N-j-1)*STEP)) for j in range(N)]
    w=[]
    for i in range(N):
        ql,qu=e[i+1][0],e[max(i-1,0)][1]
        w.append((ql,qu,sqrt_hi(1-ql**2)))
    return e,a,w

def cohort(kern,box,st):
    e,a,w=kern
    raw=[]
    for i in range(N):
        x,y=e[N-i][0],e[N-i-1][1]
        zl,zu=left(st[0],x,y),right(st[1],x,y)
        for j in range(i,N):
            ql,qu,sigma=w[j-i]
            l,u,dev=box[j]
            err=dev*sigma
            low=left(4*left(l,ql,qu)-err,*a[j])
            top=right(4*right(u,ql,qu)+err,*a[j])
            zl+=STEP*(low if j>i else min(0,low))
            zu+=STEP*(top if j>i else max(0,top))
        raw.append((lo(zl),hi(zu)))
    return raw

def flows(zs,v,rho,gl,gu):
    slabs=[]
    for i,(zl,zu) in enumerate(zs):
        h=(N-i)*STEP
        dl=exp_lo(-rho*h*h/4)
        du=exp_hi(rho*h*h/4)
        zm=minabs(zl,zu)**2
        assert v>=zm/CHI
        cl=dl*(Q(".625")-min(Q(".193")*v,Q(".203")*(v-zm/CHI)))
        cu=du*Q(".625")
        al=dl*(Q("1.44")-Q(".64")*zu+Q(".225")*zm/E)
        au=du*(Q("1.44")-Q(".64")*zl+Q(".493")*(v-zm/U))
        al,au=max(Q("1.410"),lo(al)),min(Q("1.518"),hi(au))
        yl,yu=max(Q(".702"),lo(cl+U)),min(Q(".727"),hi((cu+U)/(1-200*(rho*h)**2)))
        assert yl<=yu and al<=au
        ml,mu=lo(Q("2.5")*PSI*yl**3/au**2),hi(Q("2.5")*PSI*yu**3/al**2)
        b=max(yl-ml*exp_lo(-Q(".03")),mu*exp_hi(Q(".03"))-yu)
        gap=((mu-ml)*exp_hi(Q(".03"))-(yu-yl))/2
        assert gap>=0 and 0<b<Q(".13")
        slabs.append((yl,yu,ml,mu,hi(b),hi(gap)))
        ul=dl*(Q(".625")-Q("2.5")*zu-Q("1.93")*v)
        uu=du*(Q(".625")-Q("2.5")*zl)
        gl[i]=max(gl[i],lo(U*(ul-Q(".388")-rho*h)))
        gu[i]=min(gu[i],hi(U*(uu-Q(".380")+rho*h)))
        assert gl[i]<=gu[i]
    return slabs

def solve(s0,kern):
    gl,gu=[Q(".0129")]*N,[Q(".0333")]*N
    rho=Q(".00101")
    for _ in range(6):
        box,st,v=propagate(s0,gl,gu,rho)
        zs=cohort(kern,box,st)
        slabs=flows(zs,v,rho,gl,gu)
        yl=min(b[0] for b in slabs)
        yu=max(b[1] for b in slabs)
        f=max(b[4] for b in slabs)
        ratio=exp_hi(rho)*(1+Q("1.58")*v/Q("2.56"))
        bias=max(Y0/yl,yu/Y0)*ratio-1
        bp=100/Y0*sum(gap+bias*b for _,_,_,_,b,gap in slabs)*STEP
        assert rho>0 and v>0 and bias>=0
        rho=min(rho,hi(ratio*f/(200*yl)))
    assert f<Q(".035") and max(s[3] for s in slabs)<Q(".74")
    return bp,slabs


def high_derivative():
    # phi^(k)=P_k(tanh z) phi(z).
    p=[Q(1)]
    for _ in range(6):
        d=[Q(0)]*(len(p)+2)
        for i,a in enumerate(p):
            if i:
                d[i-1]+=i*a
                d[i+1]-=i*a
            d[i]-=Q(".03")*a
            d[i+2]+=Q(".03")*a
        p=d
    bound=0
    for i in range(-256,256):
        l,u=Q(i,256),Q(i+1,256)
        low=high=Q(0)
        for a in reversed(p):
            vals=(low*l,low*u,high*l,high*u)
            low,high=min(vals)+a,max(vals)+a
        bound=max(bound,-low,high)
    return bound*exp_hi(Q(".03"))

def budgets():
    # Returns upper bp allowances, relative to the exact OU integral of the midcurve.
    m,b,g,gen=Q(".74"),Q(".035"),Q(".031"),Q(".024")
    assert Q(".03")*exp_hi(Q(".03")) < g
    assert (Q(".03")*Q(".75")+Q(".03")**2/8)*exp_hi(Q(".03")) < gen
    assert high_derivative()<2
    assert exp_lo(-Q(".5"))>Q(".6")
    mult=100/Y0
    time=Q(".05")*b+m*gen
    dt=time/(4*N)
    gauss=m*Q(2*6,720)*((1-exp_lo(-Q(1)))/4)**3
    quant=m*g/Q(20000)
    algebra=Q("1e-9")
    extra=mult*(dt+gauss+quant+algebra)+Q(".0000005")
    assert extra<Q(".0139")
    print("unit: annualized bp, upper endpoints rounded up to 1e-7")
    print("midpoint Hermite quantization fixed-arithmetic total-incl-rounding",*[up(mult*x) for x in (dt,gauss,quant,algebra)],up(extra))
    for n,rms,peak in ((52,".201",".412"),(365,".050",".111"),(4096,".012",".028")):
        a=b+time+m*gen
        c=m*g/2
        point=mult*(a/n+c*sqrt_hi(Q(1,n)))
        average=mult*(a*sqrt_hi(Q(1,3))/n+c*sqrt_hi(Q(1,6*n)))
        assert point<Q(peak) and average<Q(rms)
        print("extra hold", n, "RMS(dt dP), sup_t RMS(dP)", up(average),up(point))
    # Brownian maximal tail, union of 4096 blocks.
    n,k=4096,10
    assert 2*n<exp_lo(Q(k,10))**10
    xnoise=sqrt_hi(2*(exp_hi(Q(1,n))-1)*(k+1))/2
    mean=m*g*Q("1.4")/2
    sup=mult*((b+time+mean)/n+m*g*xnoise)
    assert sup<Q(".119")
    print("extra hold",n,"RMS(sup_t)",up(sup))
    return extra

def up(x):
    a=-((-x*10**7)//1)
    return f"{a//10**7}.{a%10**7:07d}"

def certify():
    constants()
    extra=budgets()
    kern=kernels()
    for bits,target,direct in ((0,".845",".859"),(1,".708",".722"),(2,".635",".649")):
        m=2**bits
        for j in range(m):
            s0=(-Q(".005")+Q(j,m)/100,-Q(".005")+Q(j+1,m)/100)
            bp,slabs=solve(s0,kern)
            assert bp<Q(target) and bp+extra<Q(direct)
            print("bits",bits,"bin",j,"continuous, finite pointwise",up(bp),up(bp+extra))
            yield bits,j,bp+extra,slabs

if __name__=="__main__":
    exe=runpy.run_path(str(Path(__file__).with_name("quote.py")))
    exe["check_arithmetic"]()
    for bits,j,err,slabs in certify():
        pair=[exe["quote"](slabs,Q(0),int(z*10000)) for z in (-1,1)]
        assert exe["quote"](slabs,Q(1),0)==0
        if bits==2:
            l,u=Q(pair[0],10**6)-err,Q(pair[1],10**6)+err
            assert l>Q("1.92") and u<-Q(".37") and l-u>Q("2.36")
        print(" t=0, z=-1,+1; quotes in 1e-6 bp", *pair)
    controls=runpy.run_path(str(Path(__file__).with_name("controls.py")))
    for check in ("cohort_unit","finite_extremes","fixed_arithmetic"):
        controls[check]()

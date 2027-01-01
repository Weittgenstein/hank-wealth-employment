"""Directed bounds on annual dispersion contrasts."""
from fractions import Fraction as Q
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions required")
c=runpy.run_path(str(Path(__file__).resolve().parents[1]/"cohort"/"bounds.py"))
E,U,CHI=Q(".9"),Q(".1"),Q(".09")
PSI,Y0=c["PSI"],c["Y0"]
lo,hi=c["lo"],c["hi"]
ep,em=c["exp_hi"],c["exp_lo"]
sh=c["sqrt_hi"]
left,right,minabs=c["left"],c["right"],c["minabs"]

# Use directed rounding where indicated. Otherwise retain exact fractions.
def sl(x):
    assert x>=0
    return max(0,sh(x)-Q(1,10**13))

def opening():
    c["constants"]()
    kern=c["kernels"]()
    n=c["N"]
    gl,gu=[Q(".0129")]*n,[Q(".0333")]*n
    rho=Q(".00101")
    for _ in range(6):
        box,st,v=c["propagate"]((-Q(".005"),Q(".005")),gl,gu,rho)
        zs=c["cohort"](kern,box,st)
        slabs=c["flows"](zs,v,rho,gl,gu)
        yl=min(b[0] for b in slabs)
        yu=max(b[1] for b in slabs)
        f=max(b[4] for b in slabs)
        ratio=ep(rho)*(1+Q("1.58")*v/Q("2.56"))
        rho=min(rho,hi(ratio*f/(200*yl)))
    assert min(gl)>=GLO and max(gu)<=GHI and rho<=RHO
    assert yl>Q(".722") and yu<Q(".726")
    assert v<Q(".0064") and all(0<=l<=u<Q(".018") for l,u in zs)
    assert em(-RHO/4)*(Q("1.44")-Q(".64")*Q(".018"))>Q("1.42")
    assert ep(RHO/4)*(Q("1.44")+Q(".493")*v)<Q("1.45")
    assert PSI*(Q(".722")/Q("1.45"))**3*em(-Q(".03"))>Q(".189")
    assert PSI*(Q(".726")/Q("1.42"))**3*ep(Q(".03"))<Q(".218")
    # Barriers at the lower and upper support.
    a=ep(Q(".052"))
    assert Q(".05")*a+(a-1)*GHI/(U*Q(".052")) < Q(".31")
    assert Q(".05")*a+(a-1)*GHI/(E*Q(".052")) < Q(".09")
    l,h=Q("2.19"),Q("2.59")
    assert em(-RHO/4)*l/4>Q(".547") and ep(RHO/4)*h/4<Q(".648")
    # Household chord slope.
    m=((h/l)**3-1)/((h/l)**2-1)
    x=3*(m-1)/m
    assert 1<x<(h/l)**2 and (m*x-m+1)**2<Q("1.011")**2*x**3
    jlo,jhi=em(-RHO/4)/4,ep(RHO/4)*Q("1.011")/4
    assert jlo>Q(".2499") and jhi<Q(".253")
    assert (1+Q(".189")/Q(".648")**2)*jlo>Q(".362")
    assert (1+Q(".218")/Q(".547")**2)*jhi<Q(".438")
    assert Q(".438")-(Q(".05")-RHO)<Q(".39")
    assert Q(".162")-(Q(".05")+RHO)>Q(".111")
    assert Q(".2499")*em(-Q(".39"))>Q(".16")
    assert max(Q(".438")-Q(".30"),Q(".30")-Q(".16"))<=Q(".14")
    # Conditional consumption and inverse consumption.
    assert 1+3*(h-l)**2/(4*l*l)<Q("1.013")**2
    assert (2*h+l)/(4*h*h*Q("1.013")*Q("2.013"))>Q(".134")
    assert (2*l+h)/(8*l*l)<Q(".182")
    assert 4/(Q("6.25")*h)>Q(".247")
    assert 4/(Q("6.25")*l)<Q(".293")
    assert 4/(Q("6.25")*h)+2*l/h**4>Q(".344")
    assert 4/(Q("6.25")*l)+2*h/l**4<Q(".518")
    assert 16*(2*h+Q("2.5"))/(Q("2.5")**3*h*h)>Q("1.172")
    assert 16*(2*l+Q("2.5"))/(Q("2.5")**3*l*l)<Q("1.469")
    print("annual 0-bit envelope and household chord replayed")

GLO,GHI=Q(".018"),Q(".0245")
RHO=Q(".00025")
N=192
H=Q(1,N)
GAP,WIDTH=Q(".0499"),Q(".0001")
EXIT,ENTRY,FLOW=Q(".2"),Q("1.8"),Q(".18")
R=Q(".05")
BAR=Q(".30")
assert EXIT*E==ENTRY*U==FLOW
assert GAP+WIDTH==Q(".05")

def slope(i):
    dl,du=(N-i-1)*H,(N-i)*H
    mn,mx=em(-Q(".39")*du),ep(-Q(".111")*dl)
    return ((Q(".362")*mn,Q(".438")*mx),(Q(".2499")*mn,Q(".253")*mx))

def advance(bounds,src,rate):
    """Endpoint and cell for y'=rate*y+src, with source enclosed on the cell."""
    l,u=bounds
    ql,qu=src
    assert l<=u and ql<=qu and rate<0
    a,b=em(rate*H),ep(rate*H)
    nl=lo(left(l,a,b)+left(ql,(1-b)/(-rate),(1-a)/(-rate)))
    nu=hi(right(u,a,b)+right(qu,(1-b)/(-rate),(1-a)/(-rate)))
    assert nl<=nu
    return (nl,nu),(min(l,nl),max(u,nu))

def propagate(sgn,gl,gu):
    # Exact triangular variances.
    S=(sgn*U*GAP,)*2
    de=(E*WIDTH**2/6+U*GAP**2-S[0]**2/E,)*2
    du=(U*WIDTH**2/6,)*2
    cells=[]
    for i in range(N):
        slo,shi=gl[i]-RHO*Q(".018"),gu[i]+RHO*Q(".018")
        S,(l,u)=advance(S,(slo,shi),-Q("1.95"))
        assert -Q(".018")<=l<=u<=Q(".018")
        flow_l=FLOW*(minabs(l,u)/CHI)**2
        flow_h=FLOW*(max(-l,u)/CHI)**2
        mx=(max(de[1],du[1])+H*flow_h)/(1-ENTRY*H)
        nxt=[]
        for (al,ah),own,other,away,into in zip(slope(i),(de,du),(du,de),(EXIT,ENTRY),(ENTRY,EXIT)):
            kl=2*(R-RHO-ah)-away
            ku=2*(R+RHO-al)-away
            assert -3<kl<=ku<0
            iflow=flow_l+into*other[0]*em(-3*H)
            oflow=flow_h+into*min(mx,other[1]+H*(away*mx+flow_h))
            L=lo(em(kl*H)*(own[0]+H*iflow))
            U1=hi(ep(ku*H)*own[1]+H*oflow)
            assert 0<=L<=U1
            cell_l=lo(em(kl*H)*own[0])
            cell_u=hi(own[1]+H*oflow)
            nxt.append(((L,U1),(cell_l,cell_u)))
        (de,ce),(du,cu)=nxt
        assert ce[1]+cu[1]+max(-l,u)**2/CHI<Q(".01")
        cells.append(((l,u),ce,cu))
    vl=lo(de[0]+du[0]+minabs(*S)**2/CHI)
    vu=hi(de[1]+du[1]+max(-S[0],S[1])**2/CHI)
    assert 0<=vl<=vu<Q(".01")
    return cells,S,(vl,vu)

def backwards(cells,st,gl,gu):
    # Terminal dual weights, tagged group center and its error.
    le,lu=(Q(1),Q(1)),(Q(1),Q(1))
    zcenter,zw=st,Q(0)
    # Type martingale coefficient and its square integrals.
    k=(Q(0),Q(0))
    q=(Q(0),Q(0))
    qeta=(Q(0),Q(0))
    rw=Q(0)
    tag=[]
    for i in range(N-1,-1,-1):
        (l,u),(_,de),(_,du)=cells[i]
        nxt=[]
        for (al,ah),own,other,away,w,d in zip(slope(i),(le,lu),(lu,le),(EXIT,ENTRY),
                                                (Q(".081"),Q(".025")),(de,du)):
            a=(al+ah)/2
            kl=R-away-a
            assert -3<kl<0
            # Dual components in [0,1]. Bound the other over this whole cell.
            ol=other[0]*em(-3*H)
            ou=min(1,other[1]+H*away_other(away))
            assert ol<=ou and ol>=0
            adj,box=advance(own,(away*ol,away*ou),kl)
            adj=(adj[0],min(1,adj[1]))
            box=(box[0],min(1,box[1]))
            assert 0<=box[0]<=box[1]<=1 and 0<=adj[0]<=adj[1]
            zw+=H*box[1]*(RHO+(ah-al)/2)*sh(w*d)
            nxt.append((adj,box))
        (le,we),(lu,wu)=nxt
        wl,wh=we[0]+wu[0],we[1]+wu[1]
        zcenter,(zl,zh)=advance(zcenter,(2*left(l,wl,wh),2*right(u,wl,wh)),-Q(2))
        zl,zh=lo(zl-zw),hi(zh+zw)
        # Decompose terminal centered wealth into a deterministic initial term,
        # private martingale and a remainder bounded in L2.
        mask_l=em(-Q(".25")*(N-i)*H)
        mask_u=ep(-Q(".25")*(N-i-1)*H)
        b=(gu[i]+gl[i]+BAR*(l+u))/(2*CHI)
        assert b>0
        rem=RHO*Q(".1")+(gu[i]-gl[i]+BAR*(u-l))/Q(".6")+Q(".14")*sh(de+du)
        rw+=H*mask_u*rem
        k,(kl,ku)=advance(k,(b*mask_l,b*mask_u),-Q(2))
        assert 0<=kl<=ku
        q=(q[0]+H*kl**2,q[1]+H*ku**2)
        qc=(q[0]-H*kl**2,q[1])
        qeta,qe=advance(qeta,(kl**2,ku**2),-Q(2))
        def var(loq,hiq):
            assert loq<=hiq and hiq>=0
            return lo(max(0,sl(max(0,loq))-rw)**2),hi((sh(hiq)+rw)**2)
        allv=var(Q(".36")*qc[0],Q(".36")*qc[1])
        ev=var(Q(".324")*qc[0]-Q(".144")*qe[1],
               Q(".324")*qc[1]-Q(".144")*qe[0])
        uv=var(Q(".036")*qc[0]+Q(".144")*qe[0],
               Q(".036")*qc[1]+Q(".144")*qe[1])
        tag.append(((zl,zh),ev,uv,allv))
    return tag[::-1]

def away_other(rate):
    return EXIT+ENTRY-rate

def flows(cells,tag,vt,gl,gu,sgn,test):
    prices=[]
    for i,((_,de,du),((zl,zh),we,wu,wt)) in enumerate(zip(cells,tag)):
        dl,dh=(N-i-1)*H,(N-i)*H
        z2l,z2h=minabs(zl,zh)**2,max(-zl,zh)**2
        fl=em(-Q(".78")*dh)
        fu=ep(-Q(".222")*dl)
        be=(fl*de[0]+z2l/E,fu*de[1]+z2h/E)
        bu=(fl*du[0]+z2l/U,fu*du[1]+z2h/U)
        wlo=max(wt[0],vt[0]-be[1]-bu[1],we[0]+wu[0])
        whi=min(wt[1],vt[1]-be[0]-bu[0],we[1]+wu[1])
        assert 0<=wlo<=whi
        e0,e1=max(we[0],wlo-wu[1]),min(we[1],whi-wu[0])
        u0,u1=max(wu[0],wlo-we[1]),min(wu[1],whi-we[0])
        assert 0<=e0<=e1 and 0<=u0<=u1
        r0,r1=em(-RHO*dh*dh/4),ep(RHO*dh*dh/4)
        a0=lo(r0*(Q("1.44")-Q(".64")*zh+Q(".247")*be[0]+Q(".344")*e0))
        a1=hi(r1*(Q("1.44")-Q(".64")*zl+Q(".293")*be[1]+Q(".518")*e1))
        y0=lo(r0*(Q(".625")-Q(".182")*whi)+U)
        y1=hi((r1*(Q(".625")-Q(".134")*wlo)+U)/(1-200*(RHO*dh)**2))
        assert Q("1.42")<=a0<=a1<=Q("1.45")
        assert Q(".722")<=y0<=y1<=Q(".726")
        m0=lo(Q("2.5")*PSI*y0**3/a1**2)
        m1=hi(Q("2.5")*PSI*y1**3/a0**2)
        b=max(y0-m0*em(-Q(".03")),m1*ep(Q(".03"))-y1)
        prices.append((m0,m1,y0,y1,b))
        cu0=r0*(Q(".625")-Q("2.5")*zh-Q(".182")*u1/U)
        cu1=r1*(Q(".625")-Q("2.5")*zl-Q(".134")*u0/U)
        next_l=lo(U*(cu0-Q(".388")-RHO*dh))
        next_u=hi(U*(cu1-Q(".380")+RHO*dh))
        if test:
            if sgn==1: assert next_l>=gl[i]
            if sgn==-1: assert next_u<=gu[i]
        gl[i]=max(gl[i],next_l)
        gu[i]=min(gu[i],next_u)
        assert gl[i]<=gu[i]
    yy0=min(x[2] for x in prices)
    yy1=max(x[3] for x in prices)
    ratio=ep(RHO)*(Q("2.56")+Q("1.469")*vt[1])/(Q("2.56")+Q("1.172")*vt[0])
    eps=hi(ratio*max(Y0/yy0,yy1/Y0)-1)
    assert eps>0
    return prices,eps

def solve(sgn):
    gl,gu=[GLO]*N,[GHI]*N
    for j in range(4):
        cells,st,vt=propagate(sgn,gl,gu)
        tag=backwards(cells,st,gl,gu)
        prices,eps=flows(cells,tag,vt,gl,gu,sgn,j==2)
    return cells,st,vt,tag,prices,eps

def common_benefit():
    # Integral of the part of the two forcing gaps fixed by b(z) and shared paths.
    def shift(v):
        return Q(".0008")*(1-ep(-Q("1.95")*v))/Q("1.95")
    b=(shift(1),)*2
    bumps=[]
    for i in range(N-1,-1,-1):
        s=H*i
        src=4*em(-Q(".39")*(1-s))*shift(s)
        b,cell=advance(b,(src,src),-2)
        bumps.append(5*Q(".189")*Q(".64")*em(-RHO/4)*cell[0])
    return bumps[::-1]

def floor7(x):
    n=(x*10**7)//1
    return f"{n//10**7}.{n%10**7:07d}"

def out(x):
    return f"[{floor7(x[0])}, {c['up'](x[1])}]"

def contrast(pa,ea,pb,eb):
    """pa is unemployed low, pb is unemployed high. Units of the returned flow are bp/year."""
    vals=[]
    separate=[]
    for a,b,bump in zip(pa,pb,common_benefit()):
        dm=a[0]-b[1]
        base=left(dm,em(-Q(".03")),ep(Q(".03")))-a[2]+b[3]-a[4]*ea-b[4]*eb
        vals.append(lo(left(base+bump,em(-R),1)*100/Y0))
        separate.append(lo(left(base,em(-R),1)*100/Y0))
    assert len(vals)==N and min(vals)>Q(".0109")
    assert min(separate)<0  # without common b, these enclosures fail near T
    # Lower path integrals. Exact square integral for a piecewise linear primitive.
    delta=energy=Q(0)
    stops={}
    for i in range(N-1,-1,-1):
        before=delta+H*vals[i]
        energy+=H*(before**2+before*delta+delta**2)/3
        delta=before
        if i in (0,N//4,N//2,3*N//4):
            stops[i]=delta
    assert N%4==0 and delta>Q(".117") and energy>Q(".047")**2
    assert stops[N//4]>Q(".055") and stops[N//2]>Q(".023") and stops[3*N//4]>Q(".0069")
    print("price units: annualized bp; all lower endpoints rounded down to 1e-7")
    print("min discounted flow, with common benefit",floor7(min(vals)))
    print("lower flow without common benefit coupling has a negative cell")
    print("t=0,.25,.50,.75",*(floor7(stops[i]) for i in sorted(stops)))
    print("integrated RMS",floor7(sl(energy)))
    return vals

def initial(pa,ea,pb,eb):
    # Real OU expectation approximated by the same three-point Hermite rule, N=192.
    assert N>=c["N"] and c["high_derivative"]()<2
    assert all(b<Q(".035") and m<Q(".74") for _,m,_,_,b in pa+pb)
    qt=runpy.run_path(str(Path(__file__).resolve().parents[1]/"cohort"/"quote.py"))
    qt["check_arithmetic"]()
    time=(R*Q(".035")+Q(".74")*Q(".024"))/(4*N)
    gm=Q(".74")*Q(12,720)*((1-em(-Q(1)))/4)**3
    fixed=Q("1e-9")
    extra=(time+gm+fixed)*100/Y0+Q(".0000005")
    assert extra<Q(".0104")
    def lower(zcode,prices,eps,take_upper=False):
        # Return a lower bound for A or the negative of an upper bound for B.
        j=int(take_upper)
        table=[(s[j+2],s[j+2],s[j],s[j],0,0) for s in prices]
        ans=qt["quote"](table,Q(0),zcode)
        margin=eps*100/Y0*sum(s[4] for s in prices)/N
        return Q(ans*(1-2*j),10**6)-margin-extra
    # The sign interval uses monotonicity of the deterministic envelopes only.
    a0=lower(4500,pa,ea)
    b0=lower(4300,pb,eb,True)
    a1=lower(4400,pa,ea)
    b1=lower(4400,pb,eb,True)
    assert min(a0,b0)>Q(".014") and min(a1,b1)>Q(".033")
    print("z0 in [.43,.45] lower bounds on A, -B",floor7(a0),floor7(b0))
    print("z0=.44 lower bounds on A, -B",floor7(a1),floor7(b1))

if __name__=="__main__":
    opening()
    runpy.run_path(str(Path(__file__).with_name("controls.py")))["test"]()
    rows=[]
    for name,sgn in (("low U",1),("high U",-1)):
        cells,st,vt,tag,p,eps=solve(sgn)
        print(name,"terminal S, V",out(st),out(vt),"factor <=",c["up"](eps))
        print("cell 0 terminal E-group tag, total conditional variance",out(tag[0][0]),out(tag[0][-1]))
        print("final cell within E,U variances (mass-weighted)",out(cells[-1][1]),out(cells[-1][2]))
        rows.extend([p,eps])
    contrast(*rows)
    initial(*rows)

"""Finite independent checks of the two group equations and the coefficient on type shocks."""
from fractions import Fraction as Q

def test():
    assert __debug__
    e,u,t=Q(".9"),Q(".1"),Q(".6")
    p={0:u,1:e}
    lam={0:Q("1.8"),1:Q(".2")}
    # Label a (earlier employment) and current employment j. The two labels are correlated.
    m={(1,1):e*(e+u*t),(1,0):e*u*(1-t),(0,1):e*(u-u*t),(0,0):u*(u+e*t)}
    assert all(sum(m[i,j] for i in p)==p[j] for j in p)
    assert all(sum(m[i,j] for j in p)==p[i] for i in p)
    x={(1,1):Q(".03"),(1,0):Q(".055"),(0,1):Q("-.03"),(0,0):Q("-.047")}
    def sumj(f,j): return sum(m[i,j]*f[i,j] for i in p)
    def avg(f,j): return sumj(f,j)/p[j]
    off=sum(sumj(x,j) for j in p)
    x={k:w-off for k,w in x.items()}
    assert sum(sumj(x,j) for j in p)==0
    d={(i,j):Q(".3")*w+(1-2*j)*w*w for (i,j),w in x.items()}
    r,g=Q(".05"),Q(".021")
    s=sumj(x,1)
    v={(i,j):r*w+(2*j-1)*g/p[j]-d[i,j]+avg(d,j) for (i,j),w in x.items()}
    assert sum(sumj(v,j) for j in p)==0
    center={(i,j):w-avg(x,j) for (i,j),w in x.items()}
    tag={j:sumj({k:k[0]*v for k,v in center.items()},j) for j in p}
    ds={j:sumj({k:v*v for k,v in center.items()},j) for j in p}
    for j in p:
        k=1-j
        # Apply the two-state generator directly to means, variances and tagged first moments.
        rate=lam[j]
        mu=avg(x,j)
        drift=(sumj(v,j)-rate*sumj(x,j)+lam[k]*sumj(x,k))/p[j]
        tagged=variance=0
        covtag=cov=0
        for i in p:
            a,b=m[i,j],m[i,k]
            y,z=x[i,j]-mu,x[i,k]-mu
            dy=v[i,j]-drift
            tagged+=i*(a*(dy-rate*y)+lam[k]*b*z)
            variance+=a*(2*y*dy-rate*y*y)+lam[k]*b*z*z
            covtag+=i*a*(d[i,j]-avg(d,j))
            cov+=a*y*d[i,j]
        base=(r-rate)*tag[j]+lam[k]*tag[k]-covtag
        assert tagged==base+2*t*s
        assert tagged!=base+t*s and tagged!=base+4*t*s
        dr=(2*r-rate)*ds[j]+lam[k]*ds[k]-2*cov
        assert variance==dr+Q(".18")*(s/(e*u))**2
        assert variance!=dr
        # Type hazard conditional on earlier group.
        h=sum(m[j,i]*lam[i] for i in p)
        assert h==(Q(".324")-Q(".144")*t if j else Q(".036")+Q(".144")*t)
        assert h!=p[j]*Q(".36")
    print("both type equations, incoming variance and conditional jump hazards; mutations rejected")

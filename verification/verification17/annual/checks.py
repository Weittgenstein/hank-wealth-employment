"""Finite tests for a size-weighted quantile protocol, including atoms."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('assertions required')

def powcell(mu,n,power):
    assert sum(mu.values())==1
    s=[Q(0)]*n
    # Distribution mu/2 + uniform/2. Uniform segments in quantile
    # coordinates have slope two, atoms give flat parts.
    left=pre=Q(0)
    def block(lo,hi,x,slope):
        if lo==hi:
            return
        for i in range(n):
            a,b=max(Q(i,n),lo),min(Q(i+1,n),hi)
            if b<=a:
                continue
            u,v=x+slope*(a-lo),x+slope*(b-lo)
            s[i]+=n*(b-a)*sum(u**k*v**(power-k) for k in range(power+1))/(power+1)
    for x in sorted(set(mu)|{Q(1)}):
        assert pre<=x<=1
        end=left+(x-pre)/2
        block(left,end,pre,2)
        left=end+mu.get(x,Q(0))/2
        block(end,left,x,0)
        pre=x
    assert left==1 and s==sorted(s)
    assert sum(s)/n==(sum(w*x**power for x,w in mu.items())+Q(1,1+power))/2
    return s

def code(s,power):
    n=len(s)
    if power==2:
        # Downward rounding within n^-2.
        y=[Q(isqrt((x*n**4)//1),n**2) for x in s]
        assert all(a**2<=x<=(a+Q(1,n*n))**2 for x,a in zip(s,y))
    else:
        y=s
    bits=[0]*(2*n)
    digits=[]
    r=0
    for i,a in enumerate(y):
        d=(n*a)//1
        assert not bits[d+i]
        bits[d+i]=1
        b=(n*sum(y[:i+1])+Q(1,2))//1
        digits.append(b-r-d)
        r=b
    assert all(x in (0,1) for x in digits)
    z=[Q(j-i+digits[i],n) for i,j in enumerate(k for k,a in enumerate(bits) if a)]
    assert all(2*n*abs(sum(z[:i])-sum(y[:i]))<=1 for i in range(n+1))
    return bits+digits

def add(m,key,w):
    m[key]=m.get(key,Q(0))+w

def check_tail(A,n):
    # Actual debt 1, both types independent, two core atoms and one at A.
    # Fourth atom is at zero.  d contribution bounded by 1.054*A*mass.
    q=Q(1,100*A)
    assert Q(1,100)+2*Q('1.054')*q*A<Q('.05')
    x,y=7*Q(3,8)**2,7*Q(2,5)**2
    r=(1-x)/(y-x)
    assert Q('.95')<=x<1<y<=Q('1.13')
    w={Q(0):(A-1)*q,x:Q('.99')*(1-r),y:Q('.99')*r,Q(A):q}
    assert sum(w.values())==sum(x*p for x,p in w.items())==1
    bits=[]
    for e in (Q('.9'),Q('.1')):
        high={Q(1):1-e}
        for a,p in w.items():
            add(high,Q(7)/a if a>7 else Q(1),e*p*a)
        low={Q(0):w[0],Q(1):w[A],Q(3,8):w[x],Q(2,5):w[y]}
        bits+=code(powcell(low,n,2),2)+code(powcell(high,n,1),1)
        def f(x):
            return Q((x+1)**2,1+x**2)
        value=sum(e*p*f(a) for a,p in w.items())
        cut=sum(e*p*f(min(a,7)) for a,p in w.items())
        def psi(z):
            return z*(f(7/z)-f(7))/7
        correct=cut+sum(p*psi(z) for z,p in high.items())
        missing=cut+e*q*psi(Q(7,A))
        assert correct==value and missing!=value
    assert len(bits)==12*n

for n in (1,2,3,8,17,32):
    for A in (8,70,10**7):
        check_tail(A,n)
print('18 atom/length cases, 36 omitted wealth weights rejected')

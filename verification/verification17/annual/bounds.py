"""Rational estimates for high-wealth response and initial-message bounds."""
from fractions import Fraction as Q
from math import comb

def show(label,*xs):
    def up(x):
        t=-((-x*10**6)//1)
        return f'{t//10**6}.{t%10**6:06d}'
    print(label,*(up(x) for x in xs))

if not __debug__:
    raise RuntimeError('assertions required')
L,B,D,l,k,q,Qmax=map(Q,('7','1.054','1.00201','.625','.238','.156','.34'))
assert l**2>(4*q)**2*D and (B+Q('2.12')/L)**2*D<(4*Qmax)**2
assert Q('.33')**2+Q('.149')>Q('.25')
assert Q('.363')**2+Q('.149')>Q('.25')
assert Q('.33')**2*Q('9.2')>1
bmin=Q('.33')**3/(2*D*B)
zeta=Q('2.76')
assert B*D*(L*Qmax)*((L*Qmax)**2+k)/2<zeta**2
assert D**2/(40**2*bmin)<zeta**2
R=Q('.264')
assert Q('3.04')**2>Q('9.2')
assert Q('2.646')**2>7
lo=8*zeta*Q('3.04')*Q('2.646')+8*L*R
show("low total",lo)
assert lo<193

beta=k/L**2
gain=B*max(q+beta/q,Qmax+beta/Qmax)/l
assert gain<Q('.61')
x1=((Q('1.5')+B*Q('.586'))/L+2*B*beta/q)/(1-gain)
v1=Qmax*x1/l
w1=v1/q**2
extra2=3*Qmax*(x1/l)**2
x2=B*((1+beta/q**2)*extra2+beta*(2/q+4*w1+2*v1**2/q**3))/(1-gain)
v2=extra2+Qmax*x2/l
w2=v2/q**2+2*v1**2/q**3
extra3=Qmax*(54*(x1/l)**3+9*x1*x2/l**2)
x3=B*((1+beta/q**2)*extra3+beta*(6*w1+6*w2+6*v1*v2/q**3+6*v1**3/q**4))/(1-gain)
v3=extra3+Qmax*x3/l
show('terminal gain and derivatives',gain,x1,x2,x3)
show('scaled consumption',v1,v2,v3)
high=max(v2,(2/q+4*w1+w2)/(4*L**2),
         (6/q**2+12*w1/q+2*w1**2+2*w2/q)/(40*L**3))
ordinary=max(L*v3/3,(2*w1+w2)/(4*L),
             (2/q**2+8*w1/q+2*w1**2+2*w2/q)/(40*L**2))
show("weighted, ordinary second derivative",high,ordinary)
show("quantile n^-2, rho",lo+4*high,lo+6*high)
show("ordinary hat low, high",Q('.75')*zeta*Q('3.04')*Q('2.646')+L*R/4,ordinary/8)
assert high<Q('7.5') and ordinary<968
assert lo+4*high<223 and lo+6*high<238
assert Q('.75')*zeta*Q('3.04')*Q('2.646')+L*R/4<18
assert L*Qmax<3 and L*R<3 and 3*4*3+29*(18+121)<4070
assert 223+238*3==937
for J in range(1,13):
    n=2**J
    S=[n*n//(1<<max(0,j-abs(j-J)//2)) for j in range(2*J)]
    assert all(a>=b for a,b in zip(S,S[1:]))
    assert n*n*sum(Q(1,s*2**j) for j,s in enumerate(S))<=9
    assert 4*(2*n+1+3*sum(S[J:]))<=46*n
    bits=2*(2*J+1)
    if J<=7:
        bits+=sum((comb(2**j+s,s)-1).bit_length() for j,s in enumerate(S))
        assert 4*bits<=156*n
print('dyadic levels J=1..12, combination ranks J=1..7')

# C(X) along finite directions. Expand S^(-1/2) where S=E[D X^-2].
# Compare directional moment formulas to formal convolution of the series.
from itertools import product
def mul(a,b):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(4)]
count=broken=0
for x,y,r,s,p in product((1,2,3), (1,2,3), (-1,0,1),(-1,0,1),(1,2,3)):
    # p/4 is the weight after reweighting with D X^-2.
    m=[(p*Q(r,x)**i+(4-p)*Q(s,y)**i)/4 for i in range(4)]
    _,a,b,c=m
    Y=[1,a,3*(a*a-b)/2,(12*c-27*a*b+15*a**3)/6]
    S=[(-1)**i*(i+1)*m[i] for i in range(4)]
    assert mul(S,mul(Y,Y))==[1,0,0,0]
    count+=1
    Y[-1]+=a*b/6
    broken+=mul(S,mul(Y,Y))!=[1,0,0,0]
assert broken>0
print('inverse square jet samples, wrong cubic term rejected',count,broken)

"""Interior reconstruction for an arbitrary admissible implementation, rational bounds."""
from fractions import Fraction as Q
from math import factorial


def check(test,msg):
    if not test:
        raise ValueError(msg)


def show(label,x):
    print(label,'millionths', x*10**6//1, -((-x*10**6)//1))


def expmax(x):
    return sum(x**j/factorial(j) for j in range(12))+x**12/factorial(12)/(1-x/13)


def intmax(x):
    return (expmax(x)-1)/x


def q(s):
    return list(map(Q,s.split()))


psi=Q('.4')*(Q('1.44')/Q('.725'))**2
mean,e,u,z,r0=q('2.5 .90 .10 .99 .05')
K,anchor,ratio=q('2.61 .82 1.022')
check(Q('.071')**2*200>1 and expmax(Q('.021'))<ratio,'initial bounds')
check(mean/4*expmax(Q('.0355'))<Q('.648') and Q('.81')/Q('.648')==Q('1.25'),'C')
check(Q('2.5')*psi/z**3/Q('1.25')**2<K and K*anchor**2<2,'F')
check(Q('.748')+anchor*ratio/14<anchor,'barrier')
# a=(1+K(Y^2+bY+b^2))/sqrt(200). bY <= (Y^2+b^2)/2
check(max(1+K*Q('1.5')*anchor**2,K*Q('1.5'))/14<Q('.32'),'integrability')
def y(c,p):
    # For positive proposed y, y - p^2/(200y) is strictly increasing.
    return lambda high: high-Q('.1')-p*p/(200*high)>c


check(y(Q('.648'),ratio*anchor)(Q('.753')) and ratio*Q('.753')<Q('.78'),'p')
rho=Q('.039')
check(Q('.78')==200*rho*u,'R')
C,Ql,Y,kh=q('.6374 1.27 .7416 .324')
check(expmax(rho/2)*mean/4<C and e**2/C>Ql and y(C,Q('.78'))(Y),'tighter')
check(psi*(Y/(z*Ql))**3<kh,'k')
l,h,c,v=q('1.5 3.33 .3677 .850')
check(expmax(rho/2)*c*4<l and h*expmax(rho/2)<4*v,'household')
g=expmax(r0+rho)
i=intmax(r0+rho)
check(g<Q('1.094') and i<Q('1.046'),'account')
fplus=C-c+kh*(1/c-Ql)
gamma=4*psi*v**2/(27*e**3*z**3)
check(Q('.1')+Q('.78')/14<Q('.156'),'goods')
phi=lambda b: b/e-gamma*(b+Q('.156'))**3
excess=(r0+rho+Q('.338'))/9-min(phi(Q('0')),phi(C))
# Non-topup uses C instead of C/e in the lower bound.
excess2=max(gamma*Q('.156')**3,gamma*(C+Q('.156'))**3-C)
check(excess2<=excess and excess<Q('.049'),'E drift')
check(r0-rho+Q('.33')>0 and r0+rho+Q('.338')-c<fplus,'U drift')
show('positive drift bound',fplus)
show('negative drift bound',v+excess)
check(fplus<Q('.74'),'upper')
check(mean+Q('1.094')*Q('.05')+Q('1.046')*Q('.74')<h,'upper H')
check(mean-Q('1.094')*Q('.05')-Q('1.046')*Q('.899')>Q('1.504'),'lower H')
check(i*max(c+kh/c,v+kh/v)/l<Q('.88'),'single contraction')
show('single contraction', i*max(c+kh/c,v+kh/v)/l)

# Each round encloses the same implementation. No fixed-point iterations assumed.
prev=None
for row in (
    '1.50 3.33 .039',
    '1.91 3.23 .004',
    '2.00 2.91 .003',
):
    low,high,r=q(row)
    if prev is not None:
        check(prev[0]>low and prev[1]<high and prev[2]<r, 'need '+row)
    E=expmax(r/2)
    a,b=low/(4*E),high*E/4
    mu=16*E**2*((high-mean)/low**2+(mean-low)/high**2)/(high-low)
    from math import isqrt
    def down(x):
        return Q(isqrt(x.numerator*10**16//x.denominator),10**8)
    cl,cu=down(1/mu),mean*E/4
    al,au=e**2/(cu-u*a),down(e*(mu-u/b**2))+Q('1e-8')
    yl,yu=cl+u,min(Y,(cu+u)/(1-200*r**2))
    km=psi*(yu/(z*al))**3
    maxf=max(cu-a+km*max(0,1/a-al),r0+r+Q('.338')-a)
    minf=min(r0-r+Q('.33')-b,(cl-u*(r0+r+max(Q('.338'),cu-r0+r)))/e-b
             -4*psi*yu**3*b**2/(27*e**3*z**3))
    # Evaluate at calendar time zero. Starting later replaces part of the
    # integral by the initial support at rates .334 and .215.
    growth=expmax(r0+r); cost=intmax(r0+r)
    lo=mean-growth*Q('.05')-max(growth*Q('.334'),-minf*cost)
    hi=mean+growth*Q('.05')+max(growth*Q('.215'),maxf*cost)
    driver=yu*max(1-Q('2.5')*psi*yl**2/(Q('1.011')**3*au**2),
                  Q('2.5')*psi*yu**2/(z**3*al**2)-1)
    rr=driver/(200*yl)
    print(row,'gives lower H, upper H and spread with ratios rounded out to millionths',
          lo*10**6//1,-((-hi*10**6)//1),-((-rr*10**6)//1))
    prev=(lo,hi,rr)

check(prev[0]>Q('2.08') and prev[1]<Q('2.84') and prev[2]<Q('.002'),'one-year tube')

"""Annual quote using a 20-bit public signal and a precomputed bound table.

Call quote(slabs, t, code) -> integer millionths of an annualized basis point.
The precomputed table is solve(s0, kernels())[1] from bounds.py. Inputs are a
rational time t and code = nearest 1e-4 times 10000, clipped at +/-400000.
No exact equilibrium oracle. No stochastic simulation.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

D=10**18

def check_arithmetic():
    assert __debug__
    assert 3/Q(factorial(22))+3/Q(D)<4/Q(D)
    assert (128*5+127)<800
    assert Q(4, D)+Q(".031")*Q(1601,D)+Q("1.04")/D<55/Q(D)
    assert (Q("1e-8")-1/Q(D))**2 > Q(3*5,4*D)
    assert 2*Q(1,2**46)<Q(1,20000)
    assert Q(".031")*(Q("1e-8")+201/Q(D))+55/Q(D)+Q(".035")*5/Q(D)<Q("1e-9")

def tiny(x):
    # Represent exp(x/D) in units 1/D. All divisions round down.
    assert -D<=x<=D
    y=D
    for i in range(21,0,-1):
        y=D+(x*y)//(i*D)
    return y

def ex(x):
    assert isinstance(x,Q) and -1<=x<=0
    return tiny((x*D)//1)

def phi(x):
    # exp(-.03*tanh(x/D)).
    assert abs(x)<=42*D
    e=tiny((-abs(x))//64)
    for _ in range(7):
        e=(e*e)//D
    sign=1 if x>=0 else -1
    u=(sign*D*(D-e))//(D+e)
    return tiny((-3*u)//100)

def hermite(h,zcode):
    center=(zcode*ex(-h/2))//10000
    shift=isqrt((3*D*(D-ex(-h)))//4)
    return Q(phi(center-shift)+4*phi(center)+phi(center+shift),6*D)

def quote(slabs,t,code):
    assert isinstance(t,Q) and 0<=t<=1
    assert isinstance(code,int) and abs(code)<=400000
    total=Q(0)
    n=len(slabs)
    for i in range((n*t)//1,n):
        yl,yu,ml,mu,_,_=slabs[i]
        a,b=max(t,Q(i,n)),Q(i+1,n)
        h=(a+b)/2-t
        total+=(b-a)*Q(ex(-h/20),2*D)*((ml+mu)*hermite(h,code)-(yl+yu))
    return (total*10**8/Q(".725")+Q(1,2))//1

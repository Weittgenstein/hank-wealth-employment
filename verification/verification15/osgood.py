"""Bound checks for truncation of the backward inequality and doubling."""
from fractions import Fraction as F


def need(ok,step):
    if not ok:
        raise ArithmeticError(step)


b,z,K,e,B=map(F,['.82','.99','2.61','.90','1.022'])
psi=F('.4')*(F('1.44')/F('.725'))**2
need(F('2.5')*psi/(z**3*F('1.25')**2)<K,'M')
need(1-F('.021')>1/B and 1-F('.052')>0,'discount')
need(1-F('.384')/(1-F('.052'))>F('.59'),'initial band')
need((F('.08')+F('.121')+F('.1')*F('.669'))/e<F('.30'),'comparison')
need(F('.40')*B<F('.59'),'budget')
need(K*b**2<2 and 1+7*K*b**2<14 and F('.748')+B*b/14<b,'cut')
need(14**2<200,'goods normalization')
for n in range(2,103):
    peak=F(1,2**n)
    L=F(2**n,7)
    cost=peak/2
    need((peak-cost)/(2*peak*(1+L))==1/(4*(1+L)),'doubling')
    a=F(n,3)
    t=2/a**2
    need(1/a**2+2*t>=4/a**2,'survival')
print('pass rational margins, doubling and stage controls; no simulation of infinite tail')

"""Exact bounds from fixed environment errors to annual flows, and back."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError('assertions required')

def show(label,*xs):
    def up(x):
        t=-((-x*10**6)//1)
        return f'{t//10**6}.{t%10**6:06d}'
    print(label,*(up(x) for x in xs))

B,D,P,K,a,b,k,e,p,u,l,h,o,g=map(Q,(
    '1.054','1.00201','.04','12','.531','.674','.238','.90','.05','.10','2.13','2.69','2.12','.1305'))
cats=[tuple(map(Q,('.363', '1.062', '4.44','1.21'))),
      tuple(map(Q,('.62','0','2.90','1.08')))]
def income(c,A,r,row):
    v,y,_,_=row
    inv=1/y if y else Q(0)
    ka=max(1/v-Q("1.395")/e,Q("1.526")/e-inv)
    aa=max(3/(Q("1.395")*v)-2/e,2/e-3*inv/Q("1.526"))
    return (c+r)/e+3*k*ka*(c/Q(".703")+Q(".802")*r)+k*aa*A

def forward():
    # Available capacity on each side of the mean constraint.
    for q in [0,p]:
        assert h*(1-q)-(Q('2.5')-Q('1.5')*q)>=g
        assert Q('2.5')-o*q-(p-q)/2-l*(1-q)>=g
    assert Q('2.08')**2*g>h-l
    rx=Q('2.08')*B*(1+4*k)
    c=1+Q('.272')*rx
    A=4+Q('.949')*Q('.272')*rx/a**2
    mu=40+32*D*rx/l**3
    y=Q('1.001')*c
    dk=3*k*(y/Q('.703')+A/Q('1.395'))
    df=(Q('7.5')*k*Q('1.395')/Q('.735')-1)*y+5*k*A
    show('projected input X C A mu Y k F',rx,c,A,mu,y,dk,df)
    f,top,base=map(Q,('.137','2.95','2.48'))
    r=(Q('.708')*(top*df+f*mu)+f*(top/base)*mu)/base
    sr=(r+f*(top/base)*y/Q('.703'))/(200*Q('.703')*P)
    sx=B*((1+k/a**2)*Q('.272')*rx+Q('1.055')*(c+k*A)+Q('.203')*dk)/4
    so=[row[2]*income(c,A,0,row)/(row[3]*K) for row in cats]
    show('normalized residual X R O-small O-large',sx,sr,*so)
    assert max(sx,sr,*so)<Q('3.69')
    n=123
    assert n*Q('.03')==Q('3.69')
    ds=[z+n*d for z,d in zip((c,A,mu,0),map(Q,('.542112','1.548593','8.996339','.04')))]
    show('public C A mu R',*ds)
    assert all(x<=y for x,y in zip(ds,(69,199,1161,Q('4.92'))))

def backward():
    dk=3*k*((Q('1.001')+Q('.59'))/Q('.703')+4/Q('1.395'))
    va=max(1/a-Q('1.395')/e,Q('1.526')/e-1/b)
    vs=(1+u+4*k)/e+va*dk+Q('.55')
    gain=B*(1+k/a**2)*Q('.272')
    assert gain<1
    X=B*(vs+(1+k/a**2)*Q('.246'))/(1-gain)
    c=Q('.272')*X+Q('.246')
    show('reverse k gain X G-consumption',dk,gain,X,c)
    z=Q(60)
    for row in cats:
        v=income(1,4,1,row)
        lin=row[2]*v+Q('7.47')*Q('.76')+20
        cross=Q('6.55')*(v+Q('.76'))
        val=row[3]*z
        show('reverse I linear constant positive test point',v,lin,cross,val)
        assert val**2>lin*val+cross
    differences=[1+c+p*a*a*z/Q('.65'), 1+(c/a**2+p*z)/4,
                 1+(2*c/a**3+2*p*z/(Q('.33')*Q('.65')))/40]
    show('reverse C A/4 mu/40',*differences)
    assert max(differences)<6

if __name__=='__main__':
    forward()
    backward()

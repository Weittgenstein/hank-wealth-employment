"""Exact tensor interpolation for the scaled expenditure and marginal identities."""
from fractions import Fraction as Q
from itertools import product


if not __debug__:
    raise RuntimeError("assertions required")


def main():
    # Clear by scale^2*a*b and measure both expenditures in units of B1.
    # Separate degree <=2 in scale,a,b and <=1 in the five other arguments.
    pairs = list(product((1,2,3), repeat=3))
    switches = list(product((0,1), repeat=5))
    broken = count = 0
    for scale,a,b in pairs:
        for r,x,y,k,l in switches:
            # r=B1/B2, x,y cash incomes, k,l effective labor coefficients.
            c,d = scale*Q(a),scale*Q(b)
            f,g = (c-x-k/c)/scale,(d-y-l/d)/scale
            w = 1+k/(c*d)
            S = (Q(x-y)+(k-l)/d)/scale+(r-1)*g
            assert f-r*g == w*(a-b)-S
            # Dropping the outer division of the labor-price change by scale.
            wrong = Q(x-y,scale)+(k-l)/d+(r-1)*g
            broken += f-r*g != w*(a-b)-wrong
            count += 1
    assert broken
    print("expenditure identity",count,"wrong scaling rejected",broken)
    # Clear by scale^2*a^3*b^3. Degree <=4 in a,b, <=2 in scale,
    # <=1 in k. Consumption is normalized by scale.
    n = 0
    for a,b,scale,k in product(range(1,6),range(1,6),(1,2,3),(0,1)):
        a,b = Q(a),Q(b)
        gamma = (a+b)/(a*b)**2
        w = 1+k/(scale**2*a*b)
        assert gamma*w*(a-b)**2 == ((a+b)+k*(1/a+1/b)/scale**2)*(1/a-1/b)**2
        n += 1
    print("inverse energy identity",n)
    # Terminal and flow marginal identities after clearing by y1^2*y2^2.
    # Separate degree <=2 in the first five and <=1 in the discounts.
    broken = count = 0
    for offset,b,c,x,z in product((1,2,3),repeat=5):
        y1,y2 = Q(offset+b*x),Q(offset+c*z)
        gamma = (y1+y2)/(y1*y2)**2
        for d,e in product((0,1),repeat=2):
            delta = d/y1**2-e/y2**2
            rhs = -d*gamma*b*(x-z)+(d-e)/y2**2
            assert delta == rhs-d*gamma*(b-c)*z
            broken += delta != rhs
            count += 1
    assert broken
    print("terminal marginal identity",count,"missing terminal term rejected",broken)


if __name__ == "__main__":
    main()

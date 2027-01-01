"""Rational margins and finite regression tests for the one-coordinate proof.
No assertion here verifies a stochastic integral, limit or supremum over laws.
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import floor

if not __debug__:
    raise RuntimeError("assertions required")


def margins():
    # Inputs from the derivative estimates of annual/bounds.py.
    q, v1, v2, v3 = map(F, (".156", ".498", "7.474", "413"))
    w1, w2 = v1/q**2, v2/q**2 + 2*v1**2/q**3
    assert max(7*v2/2, (1/q+w1)/28, (2/q**2+2*w1/q)/1960) < 27
    assert max(7*v3/3, (2*w1+w2)/28,
               (2/q**2+8*w1/q+2*w1**2+2*w2/q)/1960) < 968
    # log 2 = 2 atanh(1/3), using the geometric bound after the linear term.
    assert 2*(F(1,3)+F(1,81)/(1-F(1,9))) < F(".70")
    high = 54+968+27*F(".70")
    assert high < 1041
    assert (1100-1041-F(".264")*14)**2 > F("2.76")**2*F("9.2")*28
    # Clipping at wealth 7 and restoring the inverse coordinate.
    for a in map(F, ("0",".0001",".95","1","6.999","7","7.001","700","1e30")):
        y = a/28 if a <= 7 else (1-7/(2*a))**2
        assert 28*min(y,F(1,4)) == min(a,7)
        if a >= 7:
            assert 0 < 7/a <= 1 and (1-7/(2*a))**2 == y
    assert 1+2*F("1.054") < 100*F(".05")
    assert 16*F("1.00201")*(F(".19")/F("2.13")**2+
                            F(".37")/F("2.69")**2)/F(".56") < F("2.67")
    assert F(".05")/F(".338")**2+F(".95")**3/(
        F(".634")-F(".05")*F(".33"))**2 > F("2.68")
    assert F(".375") > F(".338")
    for j in range(1,201):
        sigma = F(j,200)
        m = -((-1)//(2*sigma))
        assert F(1,2*m) <= sigma and 2*m*sigma <= 3


def encode(block):
    n = len(block)
    y = sorted(max(0,min(1,s)) for s in block)
    mask, carry = [0]*(2*n), []
    total = last = 0
    for i, z in enumerate(y):
        d = floor(n*z)
        mask[i+d] = 1
        total += n*z
        r = floor(total+F(1,2))
        carry.append(r-last-d)
        last = r
    assert sum(mask) == n and set(carry) <= {0,1}
    return mask, carry


def decode(record):
    mask, bits = record
    occupied = [i for i, v in enumerate(mask) if v]
    return [F(pos-i+bits[i],len(bits)) for i, pos in enumerate(occupied)]


def prefix(x,y):
    return max(abs(sum(x[:i])-sum(y[:i])) for i in range(1,len(x)+1))/len(x)


def carries():
    for n in (2,3,4):
        eps = F(1,n*n)
        for x in combinations_with_replacement([F(i,4) for i in range(5)],n):
            for bias in product((-eps,0,eps),repeat=n):
                recovered = decode(encode([z+b for z,b in zip(x,bias)]))
                assert prefix(x,recovered) <= 3*eps/2
    # Increments can be unsorted. Sorting them can invalidate the prefix bound.
    x = (F(1,16),)*8
    y = decode(encode(x))
    assert prefix(x,y) <= F(1,128) and prefix(x,sorted(y)) > F(3,128)


def hat(v,r,i):
    return max(0,1-abs(2*(v*2**r-i)-1))


def step(r,j):
    return F(2**max(0,r-abs(r-j)//2),4**j)


def branch(j,atoms,bias):
    n, eps = 2**j, F(1,4**j)
    def avg(f):
        return sum(f(v)*p for v,p in atoms)
    def low(x):
        return max(0,min(1,x+(bias-1)*eps))
    assert avg(lambda v: 1) == 1
    visited = set()
    count = 1
    for r in range(2*j):
        h = step(r,j)
        children = set()
        for i in range(2**r):
            x = avg(lambda v: hat(v,r,i))
            ask = r < j
            if r == j or i in visited:
                count += 1
                mass = avg(lambda v: int(min(2**r-1,floor(v*2**r)) == i))
                ask = low(mass) >= h
                if ask:
                    children.update((2*i,2*i+1))
            count += int(ask)
            k = floor(low(x)/h) if ask else 0
            assert k*h <= x <= (k+3)*h
        visited = children
    assert count <= 11*n


def adaptive():
    for j in range(1,41):
        n = 2**j
        steps = [step(r,j) for r in range(2*j)]
        assert steps == sorted(steps)
        assert sum(h/2**r for r,h in enumerate(steps)) <= F(9,n*n)
        assert sum(1/h for h in steps[j:]) <= 3*n
    for j in range(1,6):
        for bias in (-1,0,1):
            for atoms in ([(F(1,2),F(1))], [(F(0),F(1,4)),(F(1),F(3,4))],
                          [(F(i,8),F(1,9)) for i in range(9)],
                          [(F(1,100),F(9,10)),(F(27,28),F(1,10))]):
                branch(j,atoms,bias)
    for w in (F(1,127),F(1,3),F(1,2),F(99,100),F(1)):
        for r in range(9):
            n = 2**r
            grid = [min(F(i,2*n)**2,w*w)/w for i in range(2*n+1)]
            detail = sum(abs(grid[i]-(grid[i-1]+grid[i+1])/2)
                         for i in range(1,2*n,2))
            assert detail <= F(1,n)


if __name__ == "__main__":
    margins()
    carries()
    adaptive()
    print("profile margins, rounding, signed errors, dyadic branches and hats checked")

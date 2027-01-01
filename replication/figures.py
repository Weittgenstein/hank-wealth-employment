"""Typeset polynomial illustrations. Neither graph is used for a proof."""
from fractions import Fraction as F
from math import comb


def third_derivative(x):
    # d^3 [x^5 (1-x)^5] / dx^3. Verify the factored formula coefficientwise
    # by checking eight distinct rational nodes for two degree-seven polynomials.
    return sum((-1)**j * comb(5, j) * (5+j)*(4+j)*(3+j) * x**(2+j)
               for j in range(6))


def curve(function, width, scale, segments):
    # Interpolate at the endpoints and midpoint of each segment. Only the
    # final plotting coordinates are rounded to thousandths of a point.
    pieces = []
    for j in range(segments):
        a, b = F(j, segments), F(j+1, segments)
        mid = (a+b)/2
        left, right = function(a), function(b)
        control = 2*function(mid) - (left+right)/2
        points = [(a, left), (mid, control), (b, right)]
        pieces.append(r'\qbezier' + ''.join(
            f'({float(width*x):.3f},{float(scale*y):.3f})' for x, y in points))
    return '\n'.join(pieces)


def plot(name):
    if name == 'weights':
        return '\n'.join(curve(f, 320, 175, 8) for f in (
            lambda x: x*x*(1-x), lambda x: x*(3-x)*(1-x)))
    assert name == 'assignment'
    for j in range(8):
        x = F(j, 7)
        assert third_derivative(x) == 60*x*x*(1-x)**2*(1-2*x)*(1-6*x+6*x*x)
    for power in range(3):
        assert sum(F((-1)**j * comb(5, j) * (5+j)*(4+j)*(3+j), 3+j+power)
                   for j in range(6)) == 0
    # One vertical point represents 10^-6 in h, excluding mass and theta.
    return curve(third_derivative, 120, 100, 32)

from functools import total_ordering
from math import gcd

@total_ordering
class R:
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a=0, b=0, d=1):
        assert d != 0
        h = gcd(a, b, d) * (1 if d > 0 else -1)
        self.a = a // h
        self.b = b // h
        self.d = d // h

    def __add__(x, y):
        if type(y) is int:
            return R(x.a + x.d * y, x.b, x.d)
        return R(x.a * y.d + x.d * y.a, x.b * y.d + x.d * y.b, x.d * y.d)
    __radd__ = __add__

    def __neg__(x):
        return R(-x.a, -x.b, x.d)

    def __sub__(x, y):
        if type(y) is int:
            return R(x.a - x.d * y, x.b, x.d)
        return R(x.a * y.d - x.d * y.a, x.b * y.d - x.d * y.b, x.d * y.d)

    def __rsub__(x, y):
        return -x + y

    def __mul__(x, y):
        if type(y) is int:
            return R(x.a * y, x.b * y, x.d)
        return R(x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a, x.d * y.d)
    __rmul__ = __mul__

    def __truediv__(x, y):
        if type(y) is int:
            return R(x.a, x.b, x.d * y)
        return R((x.a * y.a - 2 * x.b * y.b) * y.d, (x.b * y.a - x.a * y.b) * y.d, x.d * (y.a * y.a - 2 * y.b * y.b))

    def __rtruediv__(x, y):
        return R(y) / x

    def __abs__(x):
        return -x if x < 0 else x

    def __eq__(x, y):
        if type(y) is int:
            return x.a == y and (not x.b) and (x.d == 1)
        return isinstance(y, R) and x.a == y.a and (x.b == y.b) and (x.d == y.d)

    def __lt__(x, y):
        if type(y) is int:
            a, b = (x.a - x.d * y, x.b)
        else:
            a, b = (x.a * y.d - x.d * y.a, x.b * y.d - x.d * y.b)
        if a * b >= 0:
            return a + b < 0
        return (a < 0) == (a * a > 2 * b * b)

    def __hash__(x):
        return hash((x.a, x.b, x.d)) if x.b or x.d != 1 else hash(x.a)

    def __repr__(x):
        a, b, d = (x.a, x.b, x.d)
        t = str(a) if a or not b else ''
        if b:
            t += ('+' if a and b > 0 else '') + ('' if b == 1 else '-' if b == -1 else str(b)) + 'r'
        if d > 1:
            t = ('(' + t + ')' if a and b else t) + '/' + str(d)
        return t

r = R(0, 1)
q = r - 1
u = r / 2
H = (2 + r) / 4

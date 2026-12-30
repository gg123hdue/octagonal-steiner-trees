"""Exact local checks for the six-point cell and sector argument.
Self-contained. Python 3.10+. No floating point or external dependencies."""
from fractions import Fraction as F
from itertools import combinations,product
from functools import total_ordering
from collections import Counter
if not __debug__: raise RuntimeError("Use assertions")

@total_ordering
class Q:
    __slots__=("a","b")
    def __init__(s,a,b=0):
        s.a,s.b=F(a),F(b)
    def __repr__(s):
        if not s.b: return str(s.a)
        return f"({s.a}{'+' if s.b>0 else ''}{s.b}r)"
    def __hash__(s):
        return hash((s.a,s.b)) if s.b else hash(s.a)
    def __eq__(x,y):
        if not isinstance(y,Q): return not x.b and x.a==y
        return x.a==y.a and x.b==y.b
    def __neg__(x): return Q(-x.a,-x.b)
    def __add__(x,y):
        if not isinstance(y,Q): y=Q(y)
        return Q(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return -x+y
    def __mul__(x,y):
        if not isinstance(y,Q): y=Q(y)
        return Q(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a)
    __rmul__=__mul__
    def __truediv__(x,y):
        if not isinstance(y,Q): y=Q(y)
        d=y.a*y.a-2*y.b*y.b
        return Q((x.a*y.a-2*x.b*y.b)/d,(x.b*y.a-x.a*y.b)/d)
    def __lt__(x,y):
        z=x-y
        if z.b>=0:
            return z.a<0 and z.a*z.a>2*z.b*z.b
        return z.a<=0 or z.a*z.a<2*z.b*z.b
    def __abs__(x): return max(x,-x)
r=Q(0,1)
q,u=r-1,r/2
h=u+F(1,2)
alpha=(7+r)/10

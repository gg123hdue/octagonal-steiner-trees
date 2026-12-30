"""Minimal exact arithmetic for the upper and fan verifiers."""
from math import gcd, lcm
from functools import total_ordering
if not __debug__:
    raise RuntimeError("Run without -O or -OO")

def sign(a, b):
    """Sign of a + b sqrt(2) for integers a,b."""
    if a == 0: return (b > 0) - (b < 0)
    if b == 0 or (a > 0) == (b > 0): return 1 if a > 0 else -1
    return (1 if a > 0 else -1) * (1 if a*a > 2*b*b else -1)

@total_ordering
class K:
    __slots__ = ('a','b','d')
    def __init__(self,a=0,b=0,d=1):
        assert type(a)==type(b)==type(d)==int and d
        g=gcd(a,b,d)*(1 if d>0 else -1)
        self.a,self.b,self.d = a//g,b//g,d//g
    def __repr__(v): return f"{v.a}:{v.b}:{v.d}"
    def __bool__(v): return bool(v.a or v.b)
    def __hash__(v): return hash((v.a,v.b,v.d)) if v.b or v.d!=1 else hash(v.a)
    def __eq__(x,y):
        if type(y)==int: return not x.b and x.a==y*x.d
        return isinstance(y,K) and x.a==y.a and x.b==y.b and x.d==y.d
    def __lt__(x,y):
        if type(y)==int: return sign(x.a-y*x.d,x.b)<0
        return sign(x.a*y.d-y.a*x.d,x.b*y.d-y.b*x.d)<0
    def __neg__(v): return K(-v.a,-v.b,v.d)
    def __add__(x,y):
        if type(y)==int: return K(x.a+y*x.d,x.b,x.d)
        if not x:return y
        if not y:return x
        return K(x.a*y.d+y.a*x.d,x.b*y.d+y.b*x.d,x.d*y.d)
    __radd__=__add__
    def __sub__(x,y): return x+(-y)
    def __rsub__(x,y): return (-x)+y
    def __mul__(x,y):
        if type(y)==int: return K(x.a*y,x.b*y,x.d)
        if not x or not y:return Z
        return K(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a,x.d*y.d)
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y)==int:return K(x.a,x.b,x.d*y)
        return K((x.a*y.a-2*x.b*y.b)*y.d,(x.b*y.a-x.a*y.b)*y.d,
                 x.d*(y.a*y.a-2*y.b*y.b))
    def __rtruediv__(x,y):return K(y)/x
    def __abs__(x):return -x if x<0 else x

Z,U,R=K(),K(1),K(0,1)
u,q=R/2,R-1
def parse(t):
    if type(t)==int:return K(t)
    p=t.split(':')
    assert len(p) in (1,3)
    return K(*map(int,p))
def row(s):return tuple(map(parse,s.split()))
def dot(x,y):
    assert len(x)==len(y)
    return sum((a*b for a,b in zip(x,y) if a and b),Z)
def add(x,y):
    assert len(x)==len(y)
    return tuple(a+b for a,b in zip(x,y))
def sub(x,y):
    assert len(x)==len(y)
    return tuple(a-b for a,b in zip(x,y))
def scale(a,x):return tuple(a*b for b in x)
def mix(x,A):
    assert len(x)==len(A) and len(set(map(len,A)))==1
    return tuple(dot(x,t) for t in zip(*A))
def eye(n):return [tuple(U if i==j else Z for j in range(n)) for i in range(n)]
def suffix(r):
    a=Z; w=[]
    for b in reversed(r):a+=b;w.append(a)
    return tuple(reversed(w))
def integral(r):
    d=lcm(*(v.d for v in r))
    return d,tuple((v.a*(d//v.d),v.b*(d//v.d)) for v in r)
def intcmp(r,s):
    """Sign of <r,s> for two vectors in integral() format."""
    a=b=0
    assert len(r[1])==len(s[1])
    for (x,y),(z,t) in zip(r[1],s[1]):
        a+=x*z+2*y*t;b+=x*t+y*z
    return sign(a,b)

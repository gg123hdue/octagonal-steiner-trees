"""Seven-atom witness for the two-block example. Run python -B -S seven_witness.py.
No input files. Each mass is alpha times the atom's probability.
"""
from fractions import Fraction
from functools import total_ordering
from itertools import combinations

if not __debug__:
    raise RuntimeError("Enable assertions.")


@total_ordering
class Q:
    """Rational pair a + b sqrt(2)."""
    def __init__(self, a, b=0):
        self.a, self.b = Fraction(a), Fraction(b)

    def __add__(self, v):
        t = lift(v)
        return Q(self.a+t.a, self.b+t.b)

    __radd__ = __add__

    def __neg__(self): return Q(-self.a, -self.b)
    def __sub__(self, v): return self+(-v)
    def __rsub__(self, v): return v+(-self)

    def __mul__(self, v):
        t = lift(v)
        return Q(self.a*t.a+2*self.b*t.b, self.a*t.b+self.b*t.a)

    __rmul__ = __mul__

    def __truediv__(self, v):
        t = lift(v)
        z = t.a*t.a-2*t.b*t.b
        return self*Q(t.a/z, -t.b/z)

    def __hash__(self): return hash((self.a, self.b)) if self.b else hash(self.a)
    def __eq__(self, v): return (self.a, self.b) == (lift(v).a, lift(v).b)

    def __lt__(self, v):
        t = self-v
        if t.a*t.a > 2*t.b*t.b:
            return t.a < 0
        return t.b < 0


def lift(v): return v if isinstance(v, Q) else Q(v)
def add(v, w): return tuple(x+y for x, y in zip(v, w, strict=True))
def mul(k, v): return tuple(k*x for x in v)
def sub(v, w): return add(v, mul(-1, w))
def value(f, h, t): return f[0]+f[1]*h+f[2]*t


r, o, z = Q(0, 1), Q(1), Q(0)
q, u, alpha = r-1, r/2, (7+r)/10
xmax, ymax = (4*r-5)/5, (5+4*r)/35


def table(x, y):
    h = x-r*y
    J, K, P, R = (1-q*h)/2, (1+q*h)/2, (1+r-q*h)/4, (1+h)/4
    return ((K+r*y, J-y, P-y, R+y, K-x, R-u*x, P+u*x, J, K),
            (K-x, J-y, P+u*x, R-u*x+y, K, R, P, J, K))


def check_equations(x, y):
    # The three distinct outward contact directions for a lower index.
    b, c, d = (q, o), (-q, o), (-o, -q)
    edges = ((0,1,b),(0,2,c),(1,2,d),(1,3,c),(2,3,b),
             (2,4,c),(3,4,d),(3,5,c),(4,5,b))
    a = (3-2*r)*x+(4-3*r)*y
    A, B = (a, o), ((1-a)/2-r, (a-1)/2)
    def reflect(p): return (u*(p[0]-p[1]), -u*(p[0]+p[1]))
    diff = [(z, z)]*11
    blocks = ((0,1,2,3,4,5),(2,6,7,8,9,10))
    for k, (labels, weights) in enumerate(zip(blocks, table(x,y))):
        f = [A, B, mul(-1,B), B, mul(-1,B), mul(-1,A)]
        for (i,j,g), w in zip(edges, weights):
            f[i], f[j] = sub(f[i],mul(w,g)), add(f[j],mul(w,g))
        for i, v in zip(labels, f):
            diff[i] = add(diff[i], reflect(v) if k else v)
    for i,j,g in [(4,7,mul(-x,b)),(0,6,mul(y,d))]:
        diff[i], diff[j] = sub(diff[i],g), add(diff[j],g)
    assert all(v == (z,z) for v in diff)


# Check affine identities on three independent right sides.
for x0, y0 in [(z,z),(o,z),(z,o)]:
    check_equations(x0,y0)
for h in (-r*ymax,xmax):
    s = 1-alpha
    d = s/2+q*h/4
    U,V = (1-q*h)/2-s,(1+q*h)/2-s
    assert 0<d<(1+h)/4<min(U,V) and xmax<s<min(U,V)-d

# Independently verify all distances and the two external normals.
L=((z,z),(o,z),(z,o),(o,o),(z,2*o),(o,2*o))
b,c = (r/4,(2+r)/4), (-(1+r)/4,3*o/4)
P = [add(mul(i,b),mul(j-1,c)) for i,j in L]
P += [add(mul(-i-j,b),mul(j,c)) for i,j in L[1:]]
directions=[(o,q),(q,o),(-q,o),(-o,q)]
directions += [mul(-1,w) for w in directions]
graph={}
for i,j in combinations(range(11),2):
    v=sub(P[j],P[i])
    scores=[a*v[0]+b*v[1] for a,b in directions]
    assert max(scores)>=1
    if max(scores)==1:
        assert scores.count(o)==1
        graph[i,j]=directions[scores.index(o)]
assert graph[0,6]==(-o,-q) and graph[4,7]==(-q,-o)

# Pressure units are tenths. All vertices with labels 0,...,10.
trees=[
( q*q, ((0,1),(1,2),(2,3),(2,4),(2,6),(4,5),(6,8),(7,8),(7,9),(9,10))),
( q*q, ((0,1),(0,2),(2,3),(2,6),(2,7),(3,5),(4,5),(7,8),(8,10),(9,10))),
( q, ((1,2),(2,3),(2,4),(2,6),(4,5),(6,8),(7,8),(7,9),(9,10),(0,6))),
( q, ((0,2),(1,2),(2,4),(2,7),(3,5),(4,5),(6,8),(7,9),(8,10),(9,10))),
( o, ((0,2),(1,3),(2,4),(2,7),(3,5),(4,5),(7,9),(8,10),(9,10),(0,6))),
( 1+r, ((0,1),(0,2),(1,3),(2,7),(3,4),(4,5),(6,7),(6,8),(8,9),(9,10))),
( 1+2*r, ((0,1),(1,2),(2,3),(2,6),(3,4),(3,5),(6,7),(7,8),(8,9),(8,10)))]
x,y=z,r/10
check_equations(x,y)
L=(0,1,2,3,4,5)
R=(2,6,7,8,9,10)
es=[(i,j)for i,j in combinations(range(6),2)if j-i<=2]
target={(0,6):y,(4,7):x}
for B,weights in zip((L,R),table(x,y),strict=True):
    for (i,j),w in zip(es,weights,strict=True):
        target[B[i],B[j]]=w
assert set(graph)==set(target) and len(target)==20 and len(set(t for w,t in trees))==7
assert sum(w for w,t in trees)==10*alpha
for w,t in trees:
    assert len(t)==len(set(t))==10 and set(t)<=set(target) and w>0
    seen={0}
    for _ in range(10):
        for i,j in t:
            if i in seen or j in seen:seen.update((i,j))
    assert len(seen)==11
assert all(sum(w for w,t in trees if e in t)==10*u for e,u in target.items())
a=(3-2*r)*x+(4-3*r)*y
assert -q*q<a<q*q
print('PASS 7 distinct terminal MSTs. x=0, y=sqrt(2)/10.')
for w,T in trees:
    print(''.join(str(i+1) for i,(a,b) in enumerate(es) if (L[a],L[b]) in T),
          ''.join(str(i+1) for i,(a,b) in enumerate(es) if (R[a],R[b]) in T),
          int((0,6)in T))

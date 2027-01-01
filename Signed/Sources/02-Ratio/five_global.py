"""Five-atom exclusion for the two-block example. Run python -B -S five_global.py.
No input files. Each mass is alpha times the atom's probability.
"""
from fractions import Fraction
from functools import total_ordering
from itertools import product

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


# Each triple represents the affine form c + a*h + b*t.
H, T = (z,o,z), (z,z,o)
S, D = (1-alpha,z,z), ((1-alpha)/2,q/4,z)
U, V = (alpha-o/2,-q/2,z), (alpha-o/2,q/2,z)
R = (o/4,o/4,z)
W = sub(R,D)


def patterns():
    # Split one of four classes. Masks forbidden for x correspond to
    # taking the entire first, third, or fourth class.
    for b in (mul(0,D), D):
        C, F = sub(U,b), add(sub(V,D),b)
        yield (T,sub(S,T),D,C,F), (S,T), (3,8,16)
        yield (S,D,T,sub(C,T),F), (S,T,add(S,T)), (1,12,16)
        yield (S,D,C,T,sub(F,T)), (S,T,add(S,T)), (1,4,24)
    for b in (mul(0,D), T, D):
        yield (S,T,sub(D,T),sub(U,b),add(sub(V,D),b)), (S,), (1,8,16)


def candidates():
    count = roots = 0
    result = set()
    for m, allowed, forbidden in patterns():
        sums = [(z,z,z)]
        for v in m:
            sums.extend([add(w,v) for w in sums])
        assert sums[-1] == (alpha,z,z)
        for opt, i, g in product(allowed, range(32), sums):
            if any(i & mask == mask for mask in forbidden):
                continue
            count += 1
            a,b,c = sub(opt,W)
            d,e,f = sub(sub(sums[i],mul(r,g)),H)
            det = b*f-c*e
            p, v = c*d-a*f, a*e-b*d
            if det == 0:
                assert p != 0 or v != 0     # Inconsistent, no line of solutions.
                continue
            roots += 1
            h, t = p/det, v/det
            x, y = value(sums[i],h,t), value(g,h,t)
            if not (0 <= x <= xmax and 0 <= y <= ymax and x+y > 0):
                continue
            if q*x+(3*r-2)*y > (2+r)/5 or (1+r)*x+(2-r)*y > (3-r)/5:
                continue
            weights = tuple(sorted(value(w,h,t) for w in m))
            if min(weights)>0:
                result.add((x,y,weights))
    print('Systems, nonsingular, distinct candidates:',count,roots,len(result))
    assert (count,roots,len(result)) == (3456,3176,232)
    return result


def choices(w):
    ans = {z: [0]}
    for i, a in enumerate(w):
        updated = {}
        for b, masks in ans.items():
            for flag in (0, 1):
                updated.setdefault(b+flag*a, []).extend(j+(flag << i) for j in masks)
        ans = updated
    return ans


def run():
    for x, y in [(z,z),(o,z),(z,o)]:
        check_equations(x, y)
    for h in (-r*ymax, xmax):
        s,d,l,n,w = (value(v,h,z) for v in (S,D,U,V,R))
        assert 0 < d < w < min(l,n) and xmax < s < min(l,n)-d
    data = {t:choices(t[2]) for t in candidates()}
    for j, target in [(0,24),(6,2),(2,1)]:
        data = {t:c for t,c in data.items() if table(*t[:2])[0][j] in c}
        print('After contact index',j,'remaining',len(data))
        assert len(data)==target
    ((x,y,m),c), = data.items()
    assert (x,y) == (z,r/10) and mul(10,m) == (2-r,r,3-r,2*r-1,3)
    p = table(x,y)[0]
    for j in (0,1,3,4):                 # 01,02,13,23
        mask, = c[p[j]]
        assert mask & (1<<2)           # These four edges would be in one tree.
    print('PASS all laws on at most five trees have zero external pressure.')


if __name__ == '__main__':
    run()

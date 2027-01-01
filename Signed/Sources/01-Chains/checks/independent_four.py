"""Independent exact check for the four-terminal polyhedral assertions.
Rebuild all vertices by intersections of five of the sixteen planes.
Uses no article code, witness files, optimization library or floating point.
Python 3.11+, run with assertions enabled. The closed-cone and two other
topology claims in Section 7 are included.
"""

from functools import total_ordering
from math import gcd, isqrt
from itertools import combinations, permutations, product

if not __debug__:
    raise SystemExit("assertions required")


@total_ordering
class Q2:
    """A real number (a + b sqrt(2))/d in primitive form. d is positive."""

    def __bool__(s):
        return s.a != 0 or s.b != 0

    __slots__ = ("a", "b", "d")

    def __init__(s, a=0, b=0, d=1):
        assert d and type(a) == type(b) == type(d) == int
        z = gcd(a, b, d) * (-1 if d < 0 else 1)
        s.a, s.b, s.d = a // z, b // z, d // z

    def __hash__(s):
        return hash((s.a, s.b, s.d)) if s.b or s.d != 1 else hash(s.a)

    def __eq__(s, t):
        if type(t) == int:
            return s.d == 1 and s.b == 0 and s.a == t
        return isinstance(t, Q2) and (s.a, s.b, s.d) == (t.a, t.b, t.d)

    def __lt__(s, t):
        if type(t) == int:
            t = Q2(t)
        a, b = s.a * t.d - t.a * s.d, s.b * t.d - t.b * s.d
        # Exact floor from an integer square root. sqrt(2)*b is
        # nonintegral for b!=0, including negative b.
        return a + (isqrt(2 * b * b) if b >= 0 else -1 - isqrt(2 * b * b)) < 0

    def __neg__(s):
        return Q2(-s.a, -s.b, s.d)

    def __add__(s, t):
        if type(t) == int:
            return Q2(s.a + t * s.d, s.b, s.d)
        return Q2(s.a * t.d + t.a * s.d, s.b * t.d + t.b * s.d, s.d * t.d)

    __radd__ = __add__

    def __sub__(s, t):
        return s + (-t)

    def __rsub__(s, t):
        return -s + t

    def __mul__(s, t):
        if type(t) == int:
            return Q2(t * s.a, t * s.b, s.d)
        return Q2(s.a * t.a + 2 * s.b * t.b, s.a * t.b + s.b * t.a, s.d * t.d)

    __rmul__ = __mul__

    def inverse(s):
        return Q2(s.a * s.d, -s.b * s.d, s.a**2 - 2 * s.b**2)

    def __truediv__(s, t):
        return s * (Q2(1, 0, t) if type(t) == int else t.inverse())

    def __rtruediv__(s, t):
        return s.inverse() * t

    def __repr__(s):
        return str(s.a) if not s.b and s.d == 1 else f"({s.a}{s.b:+}r)/{s.d}"

    def __abs__(s):
        return max(s, -s)


def field(x):
    return Q2(x) if type(x) == int else x


def row(v):
    return tuple(map(field, v))


def scale(t, v):
    return tuple(t * a for a in v)


def plus(*v):
    return tuple(map(sum, zip(*v, strict=True)))


def minus(v, w):
    return plus(v, scale(-1, w))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def mv(A, x):
    return tuple(dot(a, x) for a in A)


def transpose(rows):
    return list(zip(*rows, strict=True))


def eye(i, n=7):
    return row(int(i == j) for j in range(n))


r = Q2(0, 1)
u = r / 2
q = r - 1
eta = (15 + 2 * r) / 21
B = (2 + r) / 4
V = (1 + 2 * r) / 7
d = u * V
U = 1 - d
mu = (13 - 9 * r) / 7
nu = (8 - 5 * r) / 7
w = (U, d, d, V, U)
kappa = (227 * r - 282) / 574
Lambda = (57 - 19 * r) / 21
budget = 3 * (B - eta)
assert 0 < mu < nu and 0 < eta < B < eta + kappa / 6


def solve(M, v):
    n = len(M)
    rows = [row(x) + (field(y),) for x, y in zip(M, v, strict=True)]
    for k in range(n):
        p = next((j for j in range(k, n) if rows[j][k]), None)
        if p is None:
            return None
        rows[p], rows[k] = rows[k], rows[p]
        rows[k] = scale(1 / rows[k][k], rows[k])
        for j in range(n):
            if j != k and rows[j][k]:
                rows[j] = minus(rows[j], scale(rows[j][k], rows[k]))
    out = tuple(t[-1] for t in rows)
    assert mv(M, out) == tuple(v)
    return out


def mat(r, n=6):
    return tuple(eye(i, n) for i in range(r))


pairs = tuple(combinations(range(4), 2))
H = (pairs[0],) + pairs[2:]


def tree(T):
    parts = [{i} for i in range(4)]
    for j in T:
        a, b = H[j]
        c = parts[a] | parts[b]
        parts = [c if t & c else t for t in parts]
    return len(parts[0]) == 4


trees = tuple(t for t in combinations(range(5), 3) if tree(t))
assert len(trees) == 8

D = [(1, q)]
R = [(Q2(1), Q2())]
for t in range(7):
    for dirs in (D, R):
        a, b = dirs[-1]
        dirs.append(((a - b) * u, (a + b) * u))


def norm(v):
    return max(mv(D, v))


def columns(k):
    return tuple(
        tuple(c * (int(i in cut) - int(3 in cut)) for i in range(3) for c in v)
        for cut in ((0,), (1,), (2,), (3,), (0, k))
        for v in R
    )


C = columns(1)


def coords(X, i):
    return X[2 * i : 2 * i + 2] if i < 3 else (Q2(), Q2())


def dx(X, a, b):
    return minus(coords(X, a), coords(X, b))


def l(X):
    return tuple(dot(D[j], dx(X, a, b)) for (a, b), j in zip(H, (0, 1, 1, 3, 4), strict=True))


phi = scale(r, (1, -1, 0, 1, -1, 1))


def k(X):
    return dot(phi, X)


def S(X):
    return dot(w, l(X)) + max(mu * k(X), -nu * k(X))


def M(X):
    return min(sum(l(X)[i] for i in t) for t in trees)


def ray(X, Y):
    return tuple(dot(Y, v) for v in X)


def supports(X):
    scores = [mv(D, dx(X, *pair)) for pair in pairs]
    return tuple(tuple(i for i, a in enumerate(row) if a == max(row)) for row in scores)


def anchor(X, i):
    return sum(norm(dx(X, j, i)) for j in range(4))


L = transpose([l(v) for v in mat(6)])


def z(b, t=0):
    return solve(L + [phi], tuple(b) + (t,))


P = z([1] * 5)
x = z([0] * 5, 1)
I = (1, 12, 21, 24, 34)
assert P == tuple(sum(coeff * C[j][p] for coeff, j in zip((U, d, U, d, V), I)) for p in range(6))
assert x == minus(C[11], z(l(C[11])))
assert dot(w, l(P)) == 3 * eta


def forces(X):
    return tuple(
        B * sum(l(X)[i] for i in tree) - dot(w, l(X)) - t * k(X)
        for tree in trees
        for t in (mu, -nu)
    )


forms = transpose([forces(Y) for Y in mat(6)])
section = tuple(dot(w, l(Y)) for Y in mat(6))
assert min(mv(forms, P)) > 0
vertices = set()
for sub in combinations(forms, 5):
    pt = solve([*sub, section], (0, 0, 0, 0, 0, 3 * eta))
    if pt and min(mv(forms, pt)) >= 0:
        vertices.add(pt)
assert len(vertices) == 9
rays = [scale(3 / M(pt), pt) for pt in vertices]
assert all(M(pt) == 3 and S(pt) == 3 * B for pt in rays)
for f in forms:
    active = [pt for pt in rays if dot(f, pt) == 0]
    assert any(solve([*sub, f], (0, 0, 0, 0, 0, 1)) for sub in combinations(active, 5))

F = ((0,), (1,), (2,), (4,), (0, 1, 3), (2, 3, 4), (0, 1, 2, 4))


def gen(f):
    t = max(len(set(T) & set(f)) for T in trees)
    return tuple(Q2(t, 0, 3) - int(i in f) for i in range(5)), eta * t - sum(w[i] for i in f)


def facept(f):
    e, c = gen(f)
    assert c > 2 * kappa
    return z(plus((1,) * 5, scale(budget / c, e)))


pts = [facept(f) for f in F] + [plus(P, scale(u / 2, x)), minus(P, scale(q / 4, x))]
assert set(pts) == set(rays)
print("PASS all 4368 facet intersections give exactly nine vertices and all 16 facets")

word = (0, 1, 1, 1, 3, 4)
tie = []
for j, pt in enumerate(pts):
    sp = supports(pt)
    assert norm(dx(pt, 0, 2)) >= u + max(l(pt))
    for s in product(*sp):
        if s != word:
            tie.append((j, s))
assert tie == [(0, (0, 1, 2, 1, 3, 4)), (3, (0, 1, 1, 2, 3, 4))]
assert list(product(*supports(P))) == [word]


def act(X, p, sg, h):
    t = R[h]
    result = []
    for i in p[:3]:
        a, b = dx(X, i, p[3])
        b = sg * b
        result.extend((a * t[0] - b * t[1], a * t[1] + b * t[0]))
    return tuple(result)


group = [(p, sg, h) for p in permutations(range(4)) for sg in (-1, 1) for h in range(8)]
orb = {}
for g in group:
    (wd,) = product(*supports(act(P, *g)))
    orb.setdefault(wd, []).append(g)
assert len(orb) == 192 and all(len(gs) == 2 for gs in orb.values())
assert all(s not in orb for _, s in tie)
ident, flip = orb[word]
assert flip == ((2, 3, 0, 1), 1, 4)
for v in mat(6):
    u1 = act(v, *flip)
    assert (l(u1), k(u1)) == (tuple(l(v)[j] for j in (4, 2, 1, 3, 0)), k(v))
assert act(x, *flip) == x and act(C[13], *flip) == C[25]
print(
    "PASS 384 direct coordinate symmetries, 192 chambers, 2 possible wall words, fixed three-space and exchanged distance directions"
)


def growth(t, sig, X):
    return dot(w, l(X)) - eta * sum(l(X)[i] for i in t) + sig * k(X)


for sig, extras in [(mu, (11, 31)), (-nu, (35,))]:
    vals = [dot(w, l(c)) + sig * k(c) for c in C]
    assert max(vals) == 1
    assert tuple(i for i, a in enumerate(vals) if a == 1) == tuple(sorted(I + extras))
    for j in extras:
        for pt in pts:
            if sig * k(pt) < 0:
                continue
            A = transpose([C[i] for i in I + (j,)])
            coeff = solve(A, pt)
            assert min(coeff) >= 0 and sum(coeff) == 3 * B
for pt in pts:
    assert anchor(minus(pt, P), 1) < Q2(1, 0, 4)
long = dx(P, 0, 2)
assert norm(long) == (11 + r) / 7
sides = []
for g in group:
    p, sg, h = g
    if set((p[0], p[2])) != {0, 2}:
        continue
    t = act(P, *g)
    v = dx(t, 0, 2)
    cross = long[0] * v[1] - long[1] * v[0]
    if cross:
        sides.append(abs(cross) / max(mv(R, v)))
    elif v == long:
        assert t == P or dx(t, 1, 3) == scale(-1, dx(P, 1, 3))
    else:
        assert v == scale(-1, long)
assert min(sides) == (156 * r - 69) / 287 > Q2(1, 0, 2)
for f, j in zip(F, (2, 2, 0, 0, 2, 0, 0)):
    ids = f if len(f) < 4 else (3,)
    assert anchor(z([int(i in ids) for i in range(5)]), j) < 2
J = (7, 10, 19, 29, 30)
coeff = solve(transpose([C[j] for j in J] + [P]), x)
assert min(coeff[:5]) > 0 and sum(coeff[:5]) * kappa == mu
force = solve([C[j] for j in J] + [P], (1, 1, 1, 1, 1, 0))
assert max(mv(C[:32], force)) == 1 and dot(force, x) == mu / kappa
tops = []
for t in trees:
    for s in (mu, -nu):
        scores = [growth(t, s, c) for c in C[:32]]
        assert max(scores) <= Lambda
        tops.extend((t, s, j) for j, a in enumerate(scores) if a == Lambda)
assert tops == [((0, 1, 2), -nu, 25), ((1, 2, 4), -nu, 13)]
print("PASS sharp kappas, upper support and distance separation for all target lines")

# Exact profiles for the other two topologies and every placement.
gains = []
for alt, splits, basis, rank0 in [
    (2, (q, 1, -1, q, -q, -1), (1, 11, 21, 31), ((2, 22), (12, 24))),
    (3, (q, 1, r - 2, 2 * q, -q, -1), (1, 11, 21, 31, 32), ((2, 22),)),
]:
    K = columns(alt)
    vals = mv(K, splits)
    assert max(vals) == 1
    assert set(j for j, b in enumerate(vals) if b == 1) == set(basis + sum(rank0, ()))
    for ids in product(*rank0):
        table = transpose([K[j] for j in basis + ids])
        trial = [solve(table, pt) for pt in pts]
        assert min(map(min, trial)) >= (2 - r) / 8
    base = dot(splits, P)
    assert base == ((18 + r) / 7 if alt == 2 else (23 - 3 * r) / 7)
    gains.append(tuple((dot(splits, pt) - base) / budget for pt in pts))
A = (2, 2 * r)
B0 = ((40 - 15 * r) / 23, (30 - 17 * r) / 23)
E = (-2 - 2 * r, -1 - r)
G = (r, r / 2)
rates = tuple(transpose(gains))
assert rates == (A, B0, B0, A, (Q2(1, 0, 2), r / 2), (Q2(1, 0, 2), r / 2), (r, 3 * r - 3), E, G)


def det2(a, b):
    return a[0] * b[1] - a[1] * b[0]


for point in rates:
    for first, second in zip((A, E, B0, G), (E, B0, G, A)):
        assert det2(minus(second, first), minus(point, first)) >= 0
assert all(sum(l(pts[j])[i] for i in (0, 1, 2)) == 3 for j in (0, 1, 7, 8))
a, b = (18 + r) / 21, (23 - 3 * r) / 21
assert min(b + v * (B - eta) - B for _, v in rates) == (3 - 2 * r) / 6
assert min(a - b + (h - v) * (B - eta) for h, v in rates) == (3 * r - 4) / 12
print("PASS two other linear costs, alternate optimal placements and complete joint quadrilateral")

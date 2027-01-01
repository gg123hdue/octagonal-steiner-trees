"""Independent audit of free displacement theorem. Run Python 3.11+ without -O."""

from functools import total_ordering
from math import gcd, isqrt
from itertools import combinations, permutations, product
from collections import Counter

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

    def __pow__(self, n):
        if n < 0:
            return self.inverse() ** (-n)
        out = Q2(1)
        for i in range(n):
            out = out * self
        return out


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


r = Q2(0, 1)
q = r - 1
o = Q2(1)
u = r / 2
theta = 2 - r
tau = r - o / 2
alpha = (7 + r) / 10
O = row((0, 0))


def R(p, k=1):
    x, y = p
    for _ in range(k % 8):
        x, y = u * (x - y), u * (x + y)
    return x, y


def I(p):
    return (p[0], -p[1])


def D(p):
    return R(I(p))


def J(p):
    return R(I(p), 6)


def H(p):
    return D(p)[0]


def orient(p, k):
    return R(I(p) if k >= 8 else p, k)


def refs(p, k=0):
    return J(p) if k % 2 == 0 else D(J(D(p)))


X = row((1, 0))
Y = row((0, 1))
HG = D(X)
facets = [R(X, k) for k in range(8)]


def N(p):
    x, y = map(abs, p)
    return max(x, y, u * (x + y))


def dist(a, b):
    return N(minus(a, b))


def support(p):
    return [g for g in facets if dot(g, p) == N(p)]


def diameter(P):
    return max(dist(a, b) for a, b in combinations(P, 2))


def block(B, base, k, t):
    return tuple(plus(base, scale(t, orient(p, k))) for p in B)


P = tuple(row((o * (i // 2) / 2 + i % 2, tau * (i // 2))) for i in range(6))
A = P
B = block(P, A[4], 8 + 4, 1)
C = block(P, O, 5, theta)
L = block(P, C[1], 8 + 5, theta)
T = block(P, L[2], 1, theta)
U = set(A + B)
W = set(C + L + T)
V = U | W
a = B[2]
e = L[5]


def f(p):
    return plus(e, scale(theta, D(minus(p, a))))


def refl(p):
    return plus(e, J(minus(p, e)))


def frame(p, n):
    for _ in range(n):
        p = f(p)
    return p


def copy(P, i):
    return tuple(frame(p, i) for p in P)


def chain(n):
    joint = frame(e, n - 1)
    return {minus(p, joint) for i in range(n) for p in copy(V, i)}


def axes(p, n):
    return D(p) if n % 2 else p


def extrema(P, n):
    points = [axes(p, n) for p in P]
    funs = [
        lambda x, y: abs(y),
        lambda x, y: x,
        lambda x, y: -x,
        lambda x, y: x + abs(y),
        lambda x, y: abs(y) - x,
    ]
    return [max(fn(x, y) for x, y in points) for fn in funs]


def opt(P, n):
    a, b, c, d, e = extrema(P, n)
    return (a, (b + c) / 2, (d + e) / (2 * r), (b + e) / (1 + r), (d + c) / (1 + r))


# Model junctions and basis change from original norm.
b = row((r / 4, (2 + r) / 4))
c = row((-(1 + r) / 4, 3 * o / 4))
b1 = scale(o / tau, minus(c, scale(o / 2, b)))
w = row((-(2 + r) / 8, (2 + r) / 8))
j0 = row((0, o / 2))


def to_axis(v):
    return tuple(dot(v, z) / dot(z, z) for z in (b, b1))


M = tuple(to_axis(v) for v in (j0, plus(j0, w), plus(j0, j0, w), plus(j0, j0, w, w)))
JM = (
    M,
    block(M, A[4], 8 + 4, 1),
    block(M, O, 5, theta),
    block(M, C[1], 8 + 5, theta),
    block(M, L[2], 1, theta),
)
VV = V | set(sum(JM, ()))
F = scale(o / (1 - theta**2), f(f(O)))
assert f(F) == F


def rpair(n, t, un):
    """n denotes a parity case. t=theta^(true n-1)."""
    x, y = plus(F, scale(t, axes(minus(e, F), n + 1)))
    if n == 1:
        return (1 + 3 * r) / 2, (34 - 21 * r) / 2
    if n == 2:
        return 4 * tau - y, 4 * tau - y
    assert n == 3
    d = t * theta
    T = theta * (2 - x)
    return (T - q * d / 2, T + theta * d / 2) if un else (T, T)


def cases():
    yield 1, 0, o, o, True
    for n in [2, 3]:
        for i in [0, 1]:
            for t, lam in ((0, 0), (theta**i, 0), (theta**i, theta ** (n - 1))):
                yield n, i, t, lam, False
    for lam in (0, theta**2):
        yield 3, 0, lam, lam, True


def model_checks():
    assert dot(b, b) == dot(b1, b1) and dot(b, b1) == 0
    assert all(to_axis(plus(scale(i // 2, c), scale(i % 2, b))) == P[i] for i in range(6))
    assert all(
        max(abs(x), abs(y)) + q * min(abs(x), abs(y)) == N(to_axis((x, y)))
        for x, y in product(range(5), repeat=2)
    )
    # Original eight supports in the new basis.
    assert set(facets) == {
        row((dot(g, b), dot(g, b1)))
        for i, j in product((-1, 1), repeat=2)
        for g in ((i, j * q), (i * q, j))
    }
    assert all(N(g) == 1 and I(I(g)) == D(D(g)) == J(J(g)) == g for g in facets)
    assert len(VV) == 46 and len(V) == 26
    assert diameter(A) == 2 + u
    assert {(i, j) for i, j in combinations(range(6), 2) if dist(A[i], A[j]) == 1} == {
        (i, j) for i, j in combinations(range(6), 2) if j - i <= 2
    }
    assert len({frozenset(block(P, O, k, 1)) for k in range(16)}) == 16
    assert sum(frozenset(block(P, v, k, 1)) == frozenset(P) for v in P for k in range(16)) == 2
    assert len(set(M)) == 4

    # Every model junction in hull of terminals; distinct internal directions.
    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    hull = (P[0], P[1], P[5], P[4])
    assert (
        min(det(minus(v, p), minus(z, p)) for p, v in zip(hull, hull[1:] + hull[:1]) for z in M) > 0
    )
    assert det(minus(M[1], M[0]), minus(M[2], M[1]))
    assert all(plus(p, q0) == P[-1] for p, q0 in zip(M, M[::-1]))
    assert JM[3][3] == plus(e, D(scale(theta / 2, (1, q))))
    assert D(minus(L[3], e))[0] == theta / 2
    assert all(g == refs(refs(g, 1), 1) and refs(g, 1) == (-g[0], g[1]) for g in facets)
    assert all(axes(refs(g, n - 1), n) == I(scale(-1, axes(g, n))) for n in [1, 2] for g in facets)
    assert (len(U), len(W), U & W, V & set(copy(V, 1))) == (11, 16, {O}, {e})
    assert (A[4], C[1], L[2], a, e) == (B[0], L[0], T[0], (o / 2, 3 * tau), (-2, 8 - 6 * r))

    def minimum(G, H):
        return min(dist(x, y) for x in G for y in H if x != y)

    assert [minimum(G, G) for G in (U, W)] == [1, theta]
    assert [minimum(G, copy(H, 1)) for G, H in product([U - {O}, W], [U, W])] == [
        5 - 2 * r,
        9 - 4 * r,
        theta,
        2 * theta,
    ]
    assert [(x, y) for x, y in product(U - {O}, W - {O}) if dist(x, y) < 1] == []
    assert {(x, y) for x, y in product(U - {O}, W - {O}) if dist(x, y) == 1} == {
        (A[1], C[2]),
        (B[1], T[5]),
    }
    assert (min(x for x, y in V), max(x for x, y in V)) == (-2, 2)
    assert max(x for x, y in copy(V, 1)) < 2
    assert f(f(O)) == (-30 + 18 * r, 71 - 51 * r)
    assert f(f(O))[0] + theta**2 * 2 < -3
    assert min(H(minus(z, e)) for z in U - {O}) == 6 - 5 * r / 2 > 1
    assert {z for z in W if H(minus(z, e)) <= theta / 2} == {L[3], e}
    assert min(minus(z, e)[0] for z in V) == 0
    assert min(H(minus(a, e)), minus(a, e)[0]) > o / theta
    for z, v, w, g, beta, d in [
        (A[4], A[2], B[1], (u, -u), 1 - u, 1),
        (C[1], C[3], L[1], X, 1 - u, theta),
        (L[2], L[0], T[1], (0, -1), 1 - u, theta),
        (e, L[3], f(B[4]), HG, o / 2, theta),
        (e, L[3], refl(L[3]), HG, o / 2, theta),
    ]:
        assert (
            dist(v, w) == d
            and support(minus(v, w)) == [g]
            and dot(g, minus(v, z)) == beta * d
            and 0 < beta < 1
        )
    for v, w, t in ((A[1], C[2], u), (B[1], T[5], 2 - u)):
        assert support(minus(v, w)) == [HG] and H(v) == t and H(w) == t - 1
    print("Pass. Original and rotated norms, 5-block geometry, contact forcing, joint.")


def covers(S, d, h):
    # Unordered subset matching derived from all long diagonals, then all coverings.
    cand = set()
    for v, w in permutations(S, 2):
        if dist(v, w) != d * (2 + u):
            continue
        for k in range(16):
            if minus(w, v) != scale(d, orient(P[5], k)):
                continue
            C = frozenset(block(P, v, k, d))
            if C <= S:
                cand.add(C)
    incid = {z: [X for X in cand if z in X] for z in S}
    forced = {row[0] for row in incid.values() if len(row) == 1}
    found = []
    for sub in combinations(cand, h):
        if any(len(t & u) > 1 for t, u in combinations(sub, 2)):
            continue
        if set().union(*sub) == S:
            found.append(set(sub))
    print("Covers", len(S), h, len(cand), len(forced), len(found))
    return len(cand), len(forced), len(found)


def cover_checks():
    assert covers(U, o, 2) == (3, 2, 1)
    assert covers(W | set(copy(U, 1)), theta, 5) == (14, 4, 1)
    assert covers(W | set(map(refl, W)), theta, 6) == (12, 4, 1)
    assert max((p[0], p) for p in V) == (2, A[5])
    assert {p for p in V if H(p) >= 2 + u} == {A[5]}
    assert all(X in support(p) or HG in support(p) for p in P[1:])


def radius_checks():
    assert F == ((-6 - 30 * r) / 7, (-53 + 29 * r) / 7)
    assert D(minus(JM[3][3], e)) == (theta / 2, theta * q / 2)
    assert D(minus(L[3], e))[0] == theta / 2
    assert sum(D(minus(B[5], e))[i] * [1, -1][i] for i in range(2)) == 20 - 10 * r
    assert D(minus(C[5], e))[1] - D(minus(C[5], e))[0] == -14 + 11 * r
    assert (20 - 10 * r - 14 + 11 * r) / (2 * r) == (1 + 3 * r) / 2
    trials = 0
    for n, i, t, lam, last in cases():
        for un in (False, True):
            R0, s = rpair(n, lam, un)
            F0 = plus(F, scale(lam, axes(minus(e, F), n + 1)))
            assert 0 < q * s < R0 and R0 > (2 + u) / 2
            if n == 2:
                assert R0 == B[5][1] - F0[1]
            if n == 3:
                D0 = sum(axes(minus(A[5], F0), n))
                assert D0 == r * (2 - F0[0])
                assert R0 == (D0 - s) / r == s - (theta * lam / 2 if un else 0)
            p0 = VV - {e} if last and un else VV
            for p in p0:
                z = minus(plus(F, scale(t, axes(minus(p, F), i))), F0)
                assert dist((s, 0), axes(z, n)) <= R0, (n, i, t, lam, last, p, un, R0, s)
                trials += 1
            if t == 1 and not un:
                assert dist((s, 0), axes(minus(A[3], F0), n)) < R0
    print(
        "Pass. Two sharp radii, active leaves, central arms, all", trials, "affine endpoint tests."
    )


def extras_checks():
    # Suggested first extension at B4. Subsequent blocks use the same orientation.
    G = block(P, O, 10, o)
    assert G[1] == (0, 1) and G[2] == (tau, o / 2) and H(G[2]) == 1
    assert min(H(p) for p in G[3:]) > 1
    assert G[-1] == (2 * tau, 2) and all(G[-1][1] > p[1] and H(G[-1]) > H(p) for p in G[:-1])
    assert all(HG in support(p) or Y in support(p) for p in G[1:])
    assert {p for p in V if p[1] >= 4 * tau} == {B[4], B[5]}
    assert {p for p in V if H(p) >= 4 * tau * u} == {B[4], A[5]}
    assert max(p[1] for p in copy(V, 1)) == 5 * r - 6 < 4 * tau
    assert max(H(p) for p in copy(V, 1)) == (-6 + 3 * r) / 2 < 4 * tau * u
    assert f(f(O))[1] < 0 and H(f(f(O))) < 0
    assert B[4][0] == 0 and B[5][0] == -1 and u * 3 > 2
    assert H(B[4]) + 2 * H(G[5]) > H(A[5])
    assert B[4][1] - A[5][1] + 2 * G[2][1] > 2
    for p in G[3:]:
        assert H(B[4]) + 2 * H(p) - H(A[5]) > 2
    # Tiny labels on the A3 arm. Exact decrease of the spanning cost.
    assert {p for p in V if dist(p, A[3]) == 1} == {A[1], A[2], A[4], A[5]}
    h = scale(o / dist(M[2], A[3]), minus(M[2], A[3]))
    assert h == (-1, q)
    slopes = []
    for j in (1, 2, 4, 5):
        G_j = support(minus(A[j], A[3]))
        assert len(G_j) == 1
        slopes.append(dot(G_j[0], h))
    assert slopes == [q, 1, 1, -q]
    print("Pass. B4 attachment, A3 contacts, exact quadratic residue.")


def assemble(n, k, j, eps, new):
    F0 = frame(e, n - 1)

    def halves(point, i):
        z = minus(frame(point, i), F0)
        return z, scale(1 - eps, refs(z, n - 1))

    tree = []
    for i in range(n):
        for G in (A, B, C, L, T):
            for G1 in zip(*(halves(p, i) for p in G), strict=True):
                tree.append(tuple(G1))
    base = minus(B[4] if new else A[5], F0)
    for t in range(2, k + 2):
        G = block(P, base, 10 if new else 0, t)
        tree.append(G)
        base = G[5]
    all_sites = set(sum(tree, ()))
    assert len(all_sites) == 50 * n + 5 * k + 1
    old = minus(A[3], F0)
    for l in range(1, j + 1):
        all_sites.add(plus(old, scale(l * eps**2 / j, (-1, q))))
    expected = (
        sum(dist(G[0], G[1]) * 5 for G in tree) - eps * theta**n / 2 - (r * eps**2 if j else 0)
    )
    special = frozenset(halves(L[3], n - 1))
    return all_sites, tree, expected, special


def audit_mst(n, k, j, eps, new):
    S, blocks, expected, special = assemble(n, k, j, eps, new)
    assert len(S) == 50 * n + 5 * k + j + 1
    scale_blocks = Counter(dist(G[0], G[1]) for G in blocks)
    # Construct minimax distances by merging classes in increasing block scale.
    comp = {p: {p} for p in S}
    levels = {}
    for G in sorted(blocks, key=lambda K: dist(K[0], K[1])):
        parts = [comp[p] for p in G]
        core = set.union(*parts)
        assert len(core) == sum(map(len, parts))
        for c1, c2 in combinations(parts, 2):
            for x, y in product(c1, c2):
                levels[frozenset((x, y))] = dist(G[0], G[1])
        for p in core:
            comp[p] = core
    assert len(comp[next(iter(blocks[0]))]) + j == len(S)
    edges = sorted((dist(x, y), x, y) for x, y in combinations(S, 2))
    bad = {frozenset((x, y)) for d, x, y in edges if d < levels.get(frozenset((x, y)), 0)}
    assert bad == ({special} if eps else set())
    if not eps:
        # Check, at every nonsmallest level, precisely the number of candidates
        # from the lower component with at least two outside contacts.
        comps = {p: {p} for p in S}
        for d in sorted(scale_blocks):
            if d > theta**n:
                smaller = [C for C in {frozenset(c0) for c0 in comps.values()} if len(C) > 1]
                assert len(smaller) == 1
                LL = smaller[0]
                counts = Counter()
                for wt, x, y in edges:
                    if wt == d and (x in LL) != (y in LL):
                        counts[x if x in LL else y] += 1
                assert sum(c >= 2 for c in counts.values()) == (2 if d <= 1 else 1)
            for wt, x, y in edges:
                if wt == d and comps[x] != comps[y]:
                    part = comps[x] | comps[y]
                    for p in part:
                        comps[p] = part
    comp = {p: {p} for p in S}
    cost = 0
    observed = Counter()
    for wt, x, y in edges:
        if comp[x] != comp[y]:
            cost += wt
            observed[wt] += 1
            c = comp[x] | comp[y]
            for p in c:
                comp[p] = c
    assert cost == expected, (n, k, j, eps, new, cost, expected)
    if not eps:
        assert observed == Counter({d: 5 * w for d, w in scale_blocks.items()})
    print(
        "Pass. MST, levels and singleton contacts m =",
        len(S),
        "k =",
        k,
        "j =",
        j,
        "eps =",
        eps,
        "joint B4" if new else "joint A5",
        flush=True,
    )


def exact_center_samples():
    # Eliminate the translation s from N((x,y)-(s,0))<=R.
    # The necessary and sufficient conditions are |y|<=R and
    # max(x-R,x+|y|-rR) <= s <= min(x+R,x-|y|+rR) for all vertices.
    # Compare the resulting five lower bounds against the closed formulas.
    for n in range(1, 25):
        sites = chain(n)
        nr = min(n, 2 if n % 2 == 0 else 3)
        for un in (False, True):
            radius, s = rpair(nr, theta ** (n - 1), un)
            if un:
                sites.remove(O)
            assert max(opt(sites, n)) == radius
            assert max(dist(axes(p, n), (s, 0)) for p in sites) == radius
    print("Pass. Independent interval elimination, n=1,...,24 (48 minimax problems).")


def samples():
    exact_center_samples()
    for n, k, j in [(1, 0, 1), (1, 9, 4), (2, 3, 2), (3, 1, 3), (4, 9, 4), (5, 0, 2), (7, 3, 4)]:
        for new in (False, True):
            audit_mst(n, k, 0, 0, new)
            audit_mst(n, k, j, o / 4096, new)


if __name__ == "__main__":
    import sys

    model_checks()
    cover_checks()
    radius_checks()
    extras_checks()
    if "--samples" in sys.argv:
        samples()

"""Exact checks for the model contacts and the network multiplicity example.

Uses rational pairs and explicit enumeration. No dependence on either of
the pressure calculations. Run with assertions enabled.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product


@dataclass(frozen=True)
class Q:
    a: F
    b: F = F(0)

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __add__(self, y):
        return Q(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        return Q(self.a*y.a + 2*self.b*y.b, self.a*y.b + self.b*y.a)

    def __lt__(self, y):
        d = self - y
        a, b = d.a, d.b
        if a <= 0 and b <= 0:
            return a < 0 or b < 0
        if a >= 0 and b >= 0:
            return False
        return (a < 0) == (a*a > 2*b*b)

    def __abs__(self):
        return -self if self < Q(0) else self


@dataclass(frozen=True)
class V:
    x: Q
    y: Q

    def __neg__(self):
        return V(-self.x, -self.y)

    def __add__(self, p):
        return V(self.x+p.x, self.y+p.y)

    def __sub__(self, p):
        return self + (-p)

    def __mul__(self, t):
        return V(self.x*t, self.y*t)

    def dot(self, p):
        return self.x*p.x + self.y*p.y

    def det(self, p):
        return self.x*p.y - self.y*p.x

    def norm(self):
        x, y = sorted((abs(self.x), abs(self.y)))
        return y + q*x

    def dual(self):
        x, y = abs(self.x), abs(self.y)
        return max(x, y, u*(x+y))


zero, one, two, r = Q(0), Q(1), Q(2), Q(0, 1)
half, quarter = Q(F(1, 2)), Q(F(1, 4))
u, q = half*r, r-one
O, north = V(zero, zero), V(zero, one)
east = V(one, zero)
b = V(r, two+r)*quarter
c = V(-one-r, Q(3))*quarter
w = V(-two-r, two+r)*Q(F(1, 8))
p = [c*Q(i)+b*Q(j) for i in range(3) for j in range(2)]
nodes = [north*half, north*half+w, north+w, north+w+w]
arm = [nodes[j]-x for x, j in zip(p, (0, 0, 1, 2, 3, 3))]
sw, se = V(-u, -u), V(u, -u)
supports = {north: north, sw: V(half-r, -half), se: V(r-half, -half)}
assert sum(supports.values(), O) == O
supports.update({-v: -f for v, f in supports.items()})


def support(x):
    matches = [f for v, f in supports.items() if v*x.norm() == x]
    assert len(matches) == 1 and x != O
    f = matches[0]
    assert f.dual() == one and f.dot(x) == x.norm()
    return f


def actions():
    a = east
    for _ in range(8):
        t = V(-a.y, a.x)
        for z in (t, -t):
            yield lambda p, v=a, w=z: v*p.x + w*p.y
        a = (a+t)*u
    assert a == east


def model():
    for i, a in enumerate(nodes):
        nbr = [nodes[j] for j in range(4) if abs(i-j) == 1]
        nbr += [x for x, y in zip(p, arm) if x+y == a]
        assert len(nbr) == 3
        assert sum((support(t-a) for t in nbr), O) == O
    corners = set(V(x, y) for x in (one, -one) for y in (q, -q))
    corners |= {V(z.y, z.x) for z in corners}
    for f in supports.values():
        assert f.dual() == one and f not in corners

    seen = {}
    for i, x in enumerate(p):
        contacts = [y-x for y in p if (y-x).norm() == one]
        assert len(contacts) == (2, 3, 4, 4, 3, 2)[i]
        for act in actions():
            key = frozenset(act(y-x) for y in p)
            row = frozenset(map(act, contacts)), act(support(arm[i]))
            assert row == seen.setdefault(key, row)
    assert len(seen) == 48
    cases = list(seen.values())
    good = set()
    largest = zero
    for i, j in combinations(range(len(cases)), 2):
        a, f = cases[i]
        d, g = cases[j]
        if any((x-y).norm() < one for x in a for y in d):
            continue
        good.add((i, j))
        largest = max(largest, (f+g).dual())
    assert good and largest < one
    assert not any((i,j) in good and (i,k) in good and (j,k) in good
                   for i,j,k in combinations(range(len(cases)), 3))
    print("anchored models", len(seen), "compatible pairs", len(good),
          "compatible triples 0")
    print("maximum dual norm", largest.a, "+", largest.b, "* sqrt(2)")


def lattice():
    assert half < abs(b.det(c))
    xy = lambda x, y: b*Q(x) + c*Q(y)
    small = [xy(i,j) for i,j in product((-1,0,1), repeat=2) if i or j]
    assert min(x.norm() for x in small) == one
    unit = {x for x in small if x.norm() == one}
    assert unit == {b, -b, c, -c, c-b, b-c}
    axes = {x for x in unit if x.dot(x) == b.dot(b)}
    assert axes == {b, -b}
    images = {(g(b), g(c)) for g in actions() if g(b) in axes}
    assert images == {(b,c), (-b,-c), (-b,c-b), (b,b-c)}
    print("unit directions", len(unit), "admissible linear maps", len(images))


def block(x, y, d=0):
    return frozenset((x+i-d*j, y+j) for i in range(2) for j in range(3))


def move(P):
    return frozenset((x+y+2, 4-y) for x, y in P)


A, B, C, D = block(0,2), block(1,0), block(5,2,1), block(6,0,1)
U, V0 = block(2,2), block(3,2,1)


def options(x, y):
    for d, i, j in product(range(2), range(2), range(3)):
        yield block(x-i+d*j, y-j, d)


def verify_rows():
    assert move(A) == D and move(B) == C
    assert (U-V0) == {(2,2), (3,4)} and (V0-U) == {(1,4), (4,2)}
    for path, joints in (
        ((A,B,U,C,D), ((1,2),(2,2),(3,4),(5,2))),
        ((B,A,V0,D,C), ((1,2),(1,4),(4,2),(5,2))),
    ):
        for i,j in combinations(range(5), 2):
            expected = {joints[i]} if j == i+1 else set()
            assert path[i] & path[j] == expected
    core = A|B|U
    assert move(move(core)) == frozenset((x+8,y) for x,y in core)
    grid = core | move(core)
    rows = {y: sorted({x%8 for x,t in grid if t == y}) for y in range(5)}
    assert rows == {0: [0,1,2,6,7], 1: [0,1,2,5,6,7], 2: list(range(8)),
                    3: list(range(6)), 4: list(range(5))}
    def allowed(z):
        return all(x%8 in rows.get(y, ()) for x,y in z)
    def fit(x, y):
        return set(filter(allowed, options(x,y)))
    a, b0, g = fit(0,3), fit(2,1), fit(3,2)
    assert a == {A,block(0,1)} and b0 == {B,block(1,1)}
    assert g == {U,V0,block(2,2,1),block(3,2)}
    assert [(x,y) for x in a for y in b0 if len(x&y) <= 1] == [(A,B)]
    assert {x for x in g if max(len(x&A), len(x&C)) <= 1} == {U,V0}
    assert len(U & V0) > 1
    print("periodic array forced pairs verified")


def admissible(blocks):
    covered = set(blocks[0])
    remaining = list(blocks[1:])
    while remaining:
        nxt = next((z for z in remaining if z & covered), None)
        if nxt is None or len(nxt & covered) != 1:
            return False
        covered.update(nxt)
        remaining.remove(nxt)
    return True


def finite_checks():
    sites = A|B|C|D|U
    candidates = set(z for w in sites for z in options(*w) if z <= sites)
    assert len(candidates) == 12
    solutions = [T for T in combinations(candidates, 5) if admissible(T)]
    assert len(solutions) == 2
    print("26 sites", len(candidates), "candidate blocks", len(solutions),
          "admissible decompositions")
    fixed, bridges = [A,B], []
    current = U, V0
    for k in range(1, 9):
        fixed.extend(tuple(map(move, fixed[-2:])))
        bridges.append(current)
        current = tuple(map(move, current))
        sites = frozenset().union(*fixed, *(p[0] for p in bridges))
        assert len(sites) == 15*k + 11
        systems = set()
        for choice in product(*bridges):
            T = fixed + list(choice)
            assert admissible(T) and sites == frozenset().union(*T)
            systems.add(frozenset(T))
        assert len(systems) == 2**k
    print("chains k=1..8 verified, last site count", len(sites),
          "decompositions", len(systems))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    model()
    lattice()
    verify_rows()
    finite_checks()

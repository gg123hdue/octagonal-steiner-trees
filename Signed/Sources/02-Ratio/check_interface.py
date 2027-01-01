"""Small exact cross-checks for the geometric input. No search for new rows.

Run python -B -S check_interface.py.
Only lattice endpoints, local fan tests and the two prescribed joins are used.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
import importlib.util
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions.")
source = Path(__file__).with_name('circle.py')
print('circle.py', sha256(source.read_bytes()).hexdigest())
spec = importlib.util.spec_from_file_location('circle', source)
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)


@dataclass(frozen=True)
class Q:
    a: Fraction
    b: Fraction = 0

    def __add__(self, v):
        v = pair(v)
        return Q(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return pair(v) - self

    def __mul__(self, v):
        v = pair(v)
        return Q(self.a*v.a + 2*self.b*v.b, self.a*v.b + self.b*v.a)

    __rmul__ = __mul__

    def __truediv__(self, n):
        assert type(n) == int and n
        return Q(Fraction(self.a, n), Fraction(self.b, n))

    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return a+b > 0
        if a <= 0 and b <= 0:
            return False
        return (a > 0) == (a*a > 2*b*b)


def pair(v): return v if isinstance(v, Q) else Q(v)
zero, one, r = Q(0), Q(1), Q(0, 1)
q, u, alpha = r-1, r/2, (7+r)/10
origin = (zero, zero)
axes = [(one, zero), (-u, u), (zero, -one)]
def add(P, S): return P[0]+S[0], P[1]+S[1]
def sub(P, S): return P[0]-S[0], P[1]-S[1]
def scale(a, P): return a*P[0], a*P[1]
def dot(P, S): return P[0]*S[0]+P[1]*S[1]
def cross(P, S): return P[0]*S[1]-P[1]*S[0]
def cw(P): return u*(P[0]+P[1]), u*(P[1]-P[0])
def ccw(P): return u*(P[0]-P[1]), u*(P[0]+P[1])
def phi(P): return u*(P[0]-P[1]), -u*(P[0]+P[1])
def reflect(P): return -P[1], -P[0]
def rotate(P, k):
    for _ in range(k):
        P = cw(P)
    return P


def evaluate(f, s): return Q(*f[:2]) + Q(*f[2:])*s
def site(P, s): return tuple(evaluate(f, s) for f in P)
G = [rotate((one, q), (-j) % 8) for j in range(8)]
assert [tuple(Q(*z) for z in g) for g in c.G] == G


def supports(P):
    values = [dot(g, P) for g in G]
    assert all(not (v-1).positive() for v in values)
    return {i for i, v in enumerate(values) if v == one}


def ab(p, second=False):
    a = (1-q*p, p)
    b = ((u/2-u*p, (2+r)/4+(1-u)*p) if second else
         (one/2-r*p, 1-q/2+(1-q)*p))
    return a, b


# Every position is affine within each range, so equality at both ends
# and a common support certify the whole corresponding segment.
def triangle_and_modes():
    assert ab(q/2, True) == ab(q/2)
    for low, high, second in [(zero, q/2, False), (q/2, r/4, True)]:
        common = [set(range(8)) for _ in range(3)]
        for p in (low, high):
            a, b = ab(p, second)
            for i, z in enumerate([a, b, sub(b, a)]):
                common[i] &= supports(z)
            if second:
                assert (ccw(sub(a, b)), ccw(a)) == ab(u*(p-q/2))
            else:
                assert (phi(sub(a, b)), phi(scale(-1, b))) == ab(q/2-p)
                assert dot((one, -q), a)+dot((-q*q, one), b) == 1+u
        assert all(common)
    assert u*(r/4-q/2) == q/4
    assert ((1-q*q/4)*(1-q/2)-q/8-one/2).positive()
    assert (1+u-2*alpha).positive()
    lattice = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
    assert list(lattice) == c.E
    for k in range(4):
        position = c.lattice(k)
        for s in (zero, one):
            a, b = [rotate(z, k) for z in ab(s*q/4)]
            for i, j in enumerate(lattice):
                z = add(scale(j[0], a), scale(j[1], b))
                assert site(position(j), s) == scale(40, z)
                sector = (i + (i >= 3) - k) % 8
                assert sector == (c.S[i]-k) % 8
                hits = supports(z)
                assert sector in hits
                if s == one:
                    assert hits == {sector}
        for h, j in product(range(6), repeat=2):
            a, b = lattice[h], lattice[j]
            tri = add(a, b) in lattice and cross(a, b) == 1
            assert tri == (j == (h+2) % 6)
            if tri:
                assert add(a, b) == lattice[(h+1) % 6]
                assert cross(G[(c.S[h]+4-k) % 8], G[(c.S[j]-k) % 8]) != zero
    assert [reflect(v) for v in axes] == list(reversed(axes))
    for t in (q*q, q, 1-u, 3*r-4):
        f = [site(c.F[3*i], t) for i in range(3)]
        assert f[0] == (Q(40), 40*t)
        assert f[2] == (40*(t-2+r), Q(-40))
        assert add(add(*f[:2]), f[2]) == origin
        for i in range(3):
            assert dot(f[i], axes[i]) == Q(40)
            assert all(not (dot(f[i], rotate(axes[0], a))-40).positive() for a in range(8))
            assert reflect(f[i]) == site(c.F[3*(2-i)], 2-r-t)
    for h in range(3):
        i, j = (h+1) % 3, (h+2) % 3
        assert cross(c.V[i], c.V[j]) == 1
        assert [c.corner(x, y) for x, y in [(h, i), (i, j), (j, h)]] == [
            1+(h == 2), 1+(h == 1), 1+(h == 0)]
    print('PASS two triangle charts, four rotations, six steps, ear signs and force reflection')


def fan_tests():
    # One interior leaf of a three-leaf block. Only relative sector order
    # matters. Count actual triangles from successive lifted spokes, then
    # compare both implementations of the complete-turn bookkeeping.
    checked = 0
    original = c.peel
    try:
        for k, j in product(range(4), range(6)):
            def lifted(z):
                w, a = divmod(z, 6)
                return 8*w+c.S[a]-k
            g = lifted(j)
            back = (g % 8)
            active = {(a-k) % 8 for a in c.S}
            for triangles in range(1, 25):
                b = lifted(j+triangles)
                prev = (j+triangles+3) % 6
                for d in range(g+1, b+1):
                    if d % 8 not in c.F:
                        continue
                    left, right = d-g-1, b-d
                    l = (d % 8+7-back) % 8
                    carry = ((b-4) % 8+12-d % 8) % 8 + 8*(right//8)
                    # The preceding side is in sector b-4. The natural
                    # subtractions above are nonnegative, as in Lean.
                    m = sum((g+a) % 8 in active for a in range(1, carry+l+2))
                    assert m+6*(left//8) == triangles
                    turns = (1+(0-(b-4)-1) % 8+right, 1+left+(g+4-0) % 8)
                    rim = c.Rim(add(c.E[j], c.E[prev]), (0, d % 8, 0), (prev, j), turns, 0, 0)
                    observed = []
                    c.peel = lambda _, __, counts, ___: observed.append(counts[1])
                    c.forces(k, rim, None)
                    # Contributions from either gap vary independently.
                    start = triangles-6*((right//8)+(left//8))
                    counts = Counter(start+6*(a+z) for a in range(right//8+1)
                                     for z in range(left//8+1))
                    assert triangles in observed and Counter(observed) == counts
                    checked += 1
    finally:
        c.peel = original
    print('PASS', checked, 'local lifted fans up to four revolutions (regression only)')


def contact_system():
    b, w = (r/4, (2+r)/4), (-(1+r)/4, Q(3)/4)
    p = [add(scale(j, w), s) for j in range(3) for s in (origin, b)]
    v = [add(scale(j, (u, 1-u)), s) for j in range(3)
         for s in (origin, (one, -q))]
    y = {(0, 1):one/2, (0, 2):one/2, (1, 2):(1+r)/4, (1, 3):one/4, (2, 3):one/2,
         (2, 4):one/4, (3, 4):(1+r)/4, (3, 5):one/2, (4, 5):one/2}
    demand = [origin]*6
    for (i, j), load in y.items():
        sector, = supports(sub(p[j], p[i]))
        g = G[sector]
        assert dot(g, sub(v[j], v[i])) == zero
        demand[i] = add(demand[i], scale(load, g))
        demand[j] = sub(demand[j], scale(load, g))
    trees = []
    rho = 1-alpha
    trees.append((rho, ((0, 1), (0, 2), (2, 3), (3, 5), (4, 5))))
    for m, edges in [(one/2-rho, ((1, 2), (3, 4), (2, 3))),
                     (alpha-Q(3)/4, ((1, 2), (3, 4), (1, 3))),
                     (alpha-Q(3)/4, ((1, 2), (3, 4), (2, 4))),
                     (rho/2, ((1, 2), (1, 3), (2, 4))),
                     (rho/2, ((3, 4), (1, 3), (2, 4)))]:
        for i, j in product((1, 2), (3, 4)):
            trees.append((m/4, edges+((0, i), (j, 5))))
    mass = dict.fromkeys(y, zero)
    assert sum(m for m, _ in trees) == alpha
    for m, tree in trees:
        assert m.positive() and len(tree) == 5
        labels = list(range(6))
        for i, j in tree:
            mass[i, j] += m
            a, z = labels[i], labels[j]
            assert a != z
            labels = [z if x == a else x for x in labels]
        assert len(set(labels)) == 1
    assert mass == y
    print('PASS all nine contact derivatives and', len(trees), 'trees of total mass alpha')
    return b, p, v, demand


def finite_joins():
    b, marks, velocities, full = contact_system()
    w = (-(2+r)/8, (2+r)/8)
    J = [(zero, one/2)]
    for step in (w, J[0], w):
        J.append(add(J[-1], step))
    want = {frozenset((marks[i], J[j])) for i, j in enumerate([0, 0, 1, 2, 3, 3])}
    want.update(frozenset(edge) for edge in zip(J, J[1:]))
    arm6, arm7 = (0, 1, 4), (1, 2, 1)
    for k, sigma, x, y, e in [(2, 1, arm6, (0, (arm6, 0, 3), 3), 0),
                              (3, -1, arm7, ((2, arm7, 2), 2, 2), 2)]:
        def orth(z):
            return sigma*u*(z[0]+z[1]), u*(z[0]-z[1])
        def canonical(z):
            return add((b if k == 2 else origin), scale(one/40, orth(z)))
        pos = c.lattice(k)
        def draw(tree):
            if isinstance(tree, int):
                return c.seed(tree, False), [origin], []
            P, lp, ep = draw(tree[0])
            Q_, lq, eq = draw(tree[1])
            h = 3-P.color-Q_.color
            result = c.merge(k, False, pos, P, Q_, c.branch_data(P, Q_, h), tree[2])
            out = c.Item(*result[:-1], (P, Q_, tree[2], result[-1]))
            v = site(pos(result[-1]), one)
            root = site(out.root, one)
            left = lambda z: scale(-1, z)
            right = lambda z: sub(v, z)
            leaves = list(map(left, lp))+list(map(right, lq))
            edges = [(left(a), left(b)) for a, b in ep]+[(right(a), right(b)) for a, b in eq]
            edges += [(root, left(site(P.root, one))), (root, right(site(Q_.root, one)))]
            return out, leaves, edges
        X, lx, ex = draw(x)
        Y, ly, ey = draw(y)
        shift = add(X.rim.end, c.E[e])
        assert sub(Y.rim.end, shift) in c.E
        assert shift == ((1, -1) if k == 2 else (-1, 2))
        V = site(pos(shift), one)
        inv = lambda z: sub(V, z)
        leaves = lx+list(map(inv, ly))
        edges = ex+[(inv(a), inv(b)) for a, b in ey]+[(site(X.root, one), inv(site(Y.root, one)))]
        assert len(leaves) == 6 and set(map(canonical, leaves)) == set(marks)
        assert len(edges) == 9 and {frozenset(map(canonical, edge)) for edge in edges} == want
        d = X.rim.dirs+tuple((a+4) % 8 for a in Y.rim.dirs)
        for t in (1-u, 3*r-4):
            for row in (X, Y):
                lo, hi = (evaluate(f, t) for f in row.force)
                assert not (-lo).positive() and not hi.positive()
            f = {canonical(p):scale(one/40, orth(site(c.F[j], t))) for p, j in zip(leaves, d)}
            A, B = f[marks[0]], f[marks[1]]
            a = sigma*r*(t-1+u)
            assert A == (a, one) and B == ((1-a)/2-r, (a-1)/2)
            forces = [f[p] for p in marks]
            assert forces == [A, B, scale(-1, B), B, scale(-1, B), scale(-1, A)]
            work = sum(dot(F, v) for F, v in zip(forces, velocities))
            assert work == -(2+r)*a
            if t == 1-u:
                assert forces == full and work == zero
            else:
                assert forces != full and work == sigma*(3*r-4) != zero
        print('PASS K', k+4, 'shift', shift, 'six marks, nine rods, physical t=1-u,',
              'formal-only residual', '+' if sigma == 1 else '-', '(3r-4)')


if __name__ == '__main__':
    triangle_and_modes()
    fan_tests()
    finite_joins()
    print('PASS. No closure search or generated tables used.')

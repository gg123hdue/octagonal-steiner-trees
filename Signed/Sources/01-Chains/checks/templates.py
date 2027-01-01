"""Six distinct weight multisets are necessary for the split and rank test.

All six words have strict pair supports. Each claim is a sum of <= 6
inequalities on v = w/eta. The checks use no optimization software.
"""
from itertools import combinations, permutations
from quadratic import R, r, q, u

if not __debug__:
    raise RuntimeError("Assertions required")

ETA = (15 + 2*r)/21
PAIRS = tuple(combinations(range(4), 2))
CUTS = ({0}, {1}, {2}, {3}, {0, 1})
D = ((1,q), (q,1), (-q,1), (-1,q), (-1,-q), (-q,-1), (q,-1), (1,-q))
RAYS = ((1,0), (u,u), (0,1), (-u,u), (-1,0), (-u,-u), (0,-1), (u,-u))
E = [[R(int(i == j)) for j in range(6)] for i in range(6)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def inequalities(word, points):
    """Rows A v <= b. Confirm each support at the indicated integer example."""
    g = tuple(map(int, word))
    assert len(points) == 4
    for k, (i, j) in zip(g, PAIRS, strict=True):
        p = [a-b for a, b in zip(points[i], points[j], strict=True)]
        evaluations = [dot(d, p) for d in D]
        assert all(evaluations[k] > a for l, a in enumerate(evaluations) if l != k)
    # 0..5: deleting any pair leaves weight >= 2.  6..11: nonnegativity.
    for e in E:
        yield [v-1 for v in e], -2
    for e in E:
        yield [-v for v in e], 0
    # 12..51: five oriented cuts, eight unit rays.  52: total weight >= 3.
    for cut in CUTS:
        for ray in RAYS:
            a = [((i in cut)-(j in cut))*dot(D[k], ray)
                 for k, (i, j) in zip(g, PAIRS, strict=True)]
            yield a, 1/ETA
    yield [-1]*6, -3


def check(rows, ids, target, limit):
    """Recover nonnegative multipliers, then test the identity from scratch."""
    assert 1 <= len(ids) <= 6
    a, b = zip(*(rows[i] for i in ids))
    t = [[v+R() for v in row] for row in zip(*a, target, strict=True)]
    for i in range(len(ids)):
        p = next(j for j in range(i, 6) if t[j][i] != 0)
        t[i], t[p] = t[p], t[i]
        t[i] = [x/t[i][i] for x in t[i]]
        for j in range(6):
            if j != i:
                t[j] = [x-t[j][i]*y for x, y in zip(t[j], t[i], strict=True)]
    lam = [t[i][-1] for i in range(len(ids))]
    assert min(lam) >= 0
    assert [dot(lam, col) for col in zip(*a, strict=True)] == target
    assert dot(lam, b)*100 < limit


# Constraints on the sorted vector a. A negative threshold means a strict
# lower bound. The key "g" denotes a_2-a_3, all limits are in hundredths.
CLAIMS = {
    "001134": [(1, 75)],
    "001234": [(1, -75), (2, 70)],
    "011124": [(1, -75), (2, -70), (2, -85), (4, 40)],
    "012224": [(1, -75), (2, -70), (2, -85), (4, -40)],
    "002123": [(1, -75), (2, -70), (2, 85), ("g", 10)],
    "011220": [(1, -75), (2, -70), (2, 85), ("g", -10)],
}


def sorted_bounds(word, bounds):
    """Propagate the strict estimates to decreasing order, ties allowed."""
    low = {i: -t for i, t, _ in bounds if type(i) is int and t < 0}
    high = {i: t for i, t, _ in bounds if type(i) is int and t > 0}
    saw_order = False
    for p in permutations(range(6)):
        # A lower bound on any later entry applies to all earlier ones,
        # and an upper bound on an earlier entry applies to all later ones.
        lo = [max((low[i] for i in p[j:] if i in low), default=None) for j in range(6)]
        hi = [min((high[i] for i in p[:j+1] if i in high), default=None) for j in range(6)]
        if any(a is not None and b is not None and a >= b for a, b in zip(lo, hi)):
            continue
        saw_order = True
        for k, t in CLAIMS[word]:
            if k != "g":
                assert lo[k-1] >= -t if t < 0 else hi[k-1] <= t
            elif t < 0:
                assert lo[1] - hi[2] >= -t
            else:
                assert any(type(pair) is tuple and s <= t and
                           pair[0] in p[:2] and pair[1] in p[2:]
                           for pair, s, _ in bounds)
    assert saw_order


def certify(word, points, bounds):
    rows = list(inequalities(word, (*points, (0,0))))
    assert len(rows) == 53
    for name, limit, ids in bounds:
        # One index is v_i. A pair is v_i-v_j. A negative limit means
        # the named coordinate is bounded below by |limit|/100.
        if type(name) is int:
            target = E[name] if limit > 0 else [-v for v in E[name]]
        else:
            i, j = name
            target = [a-b for a, b in zip(E[i], E[j], strict=True)]
        check(rows, ids, target, limit)
    sorted_bounds(word, bounds)
    return len(bounds)


def main():
    n = 0
    # Sorted coordinates are a_1 >= ... >= a_6. Limits are in hundredths.
    # a_1 > .75, a_2 < .70
    n += certify("001234", ((1,2), (-4,1), (-3,-1)), [
        (5, -75, (13,24,33,36,46,52)),
        (0, 70, (7,13,24,33,46,52)),
        (1, 70, (13,24,33,36,46,52)),
        (2, 70, (5,7,13,36,46,52)),
        (3, 70, (7,13,24,33,46,52)),
        (4, 70, (13,24,33,36,46,52)),
    ])
    # a_2 > .85, a_4 < .40
    n += certify("011124", ((1,3), (-1,2), (-2,-1)), [
        (0, -85, (7,13,33,43,46,52)),
        (5, -85, (7,13,23,33,46,52)),
        (1, 40, (13,23,33,43,52)),
        (2, 40, (7,13,33,43,46,52)),
        (3, 40, (7,13,23,33,46,52)),
    ])
    # .70 < a_2 < .85, a_2-a_3 < .10
    n += certify("002123", ((-1,6), (-4,5), (-7,1)), [
        (0, -90, (32,43,46,52)),
        (5, -70, (0,12,13,46,52)),
        (1, 70, (12,13,32,43,46,52)),
        (2, 70, (0,10,13,43,46,52)),
        (4, 70, (0,8,12,43,46,52)),
        (3, 85, (0,7,33,46)),
        (5, 85, (0,7,32,43)),
        ((3,5), 10, (0,7,33,46)),
        ((5,3), 10, (0,12,13,32,43,52)),
    ])
    # .70 < a_2 < .85, a_2-a_3 > .10
    n += certify("011220", ((3,6), (-1,5), (2,1)), [
        (0, -80, (5,46)),
        (5, -80, (13,23,46,52)),
        (0, 85, (5,13,24)),
        (1, 70, (5,8,13,46)),
        (2, 70, (13,24,28,41,46,52)),
        (3, 70, (13,24,35,41,46,52)),
        (4, 70, (8,13,24,41,46,52)),
    ])
    # a_2 > .85, a_4 > .40
    n += certify("012224", ((-1,5), (-3,4), (-2,-1)), [
        (0, -85, (7,33,36,46,52)),
        (5, -85, (13,24,46,47,52)),
        (2, -40, (13,24,33,36,46,52)),
        (3, -40, (13,24,33,36,46,52)),
    ])
    # a_1 < .75
    n += certify("001134", ((1,2), (-2,1), (-3,-1)), [
        (0, 75, (7,13,24,33,46,52)),
        (1, 75, (13,24,33,36,46,52)),
        (2, 75, (7,13,33,36,46,52)),
        (3, 75, (7,13,24,33,46,52)),
        (4, 75, (13,24,33,36,46,52)),
        (5, 75, (7,13,33,36,46,52)),
    ])
    assert n == 37
    for x, y in combinations(CLAIMS.values(), 2):
        assert any((i, -t) in y for i, t in x)
    print("Six strict support words, 37 exact inequalities, six disjoint classes.")


if __name__ == "__main__":
    main()

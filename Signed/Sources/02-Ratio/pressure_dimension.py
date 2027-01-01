"""Exact support comparisons for the eleven-terminal pressure projection.

Usage: python -B -S pressure_dimension.py PATH
PATH is the seven-tree catalog, plain ASCII or gzip. This script validates
every input row, then uses the completeness proved by the separate replay.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import gzip
import sys
from check_catalog import (record, tree, check_balance, add, sub, mul, pos,
                           edges, z)

if not __debug__:
    raise SystemExit("Enable assertions.")

# Exact pressure coordinates in units of 1/7140.
D = 7140

def p(a, b, c):
    assert c > 0 and D % c == 0
    return a * (D // c), b * (D // c)

X = p(-5,4,5), z
V = z, p(1,1,10)
F = p(8,-5,10), p(3,-1,10)
B = p(2,3,70), p(5,4,70)
E = p(4,-1,30), p(3,1,30)
R = z, p(0,1,10)


def segment(P):
    x,y = P
    assert pos(add(x,y)) and not pos(sub(z,x)) and not pos(sub(z,y))
    if y == z and not pos(sub(x,X[0])):
        return 'H'
    if x == z and not pos(sub(y,V[1])):
        return 'V'
    if x == mul((2,-1),y) and not pos(sub(y,F[1])):
        return 'D'
    return None


def joint_supports():
    # The five-atom compatible extremizers. Local edge numbers run from 0 to 8.
    def local(l,r):
        a,b = l,7+r
        s = [(0,1,4,7,8),(a,3,4,5,b),(a,2,4,6,b),
             (1-a,2,3,6,15-b),(1-a,2,5,6,15-b)]
        return [sum(1<<i for i in t) for t in s]
    for a,b,c,d,f in product(range(2),repeat=5):
        first,second = local(a,b),local(c,d)
        if f:
            second[3],second[4] = second[4],second[3]
        yield frozenset(i+(j<<9) for i,j in zip(first,second,strict=True))


def project_rows(W):
    # Reduce a 19 x 6 matrix by invertible column operations. Its selected
    # rows will form an identity matrix, starting with the total-mass row.
    b = [14]+[10,10,5,5,10,5,5,10,10]*2
    a = [[1]*5+[14]]
    a.extend([int(t>>e&1) for t in W]+[b[e+1]] for e in range(18))
    a = [list(map(Fraction,row)) for row in a]
    a.append(list(map(Fraction,[0,0,0,0,0,1])))  # tracks the last coefficient
    for j in range(6):
        i = next(i for i,row in enumerate(a[:19]) if any(row[j:]))
        if j == 0:
            assert i == 0
        k = next(k for k in range(j,6) if a[i][k])
        for row in a:
            row[j],row[k] = row[k],row[j]
        pivot = a[i][j]
        for row in a:
            row[j] /= pivot
        for k in range(6):
            if k!=j and a[i][k]:
                factor = a[i][k]
                for row in a:
                    row[k] -= factor*row[j]
    return a[:19],a[-1]


def contained(W):
    # Every tree column in the span is uniquely specified by six binary
    # coordinates. The first is the total 1.
    a,b = project_rows(W)
    for rest in product(range(2),repeat=5):
        idx = [j for j,v in enumerate((1,)+rest) if v]
        t = 0
        for e,row in enumerate(a[1:]):
            s = sum(row[j] for j in idx)
            if s not in (0,1):
                break
            if s:
                t |= 1<<e
        else:
            if t.bit_count()!=10:
                continue
            labels = list(range(11))
            for j,(u,v) in enumerate(edges[:18]):
                if t>>j&1:
                    old,new = labels[u],labels[v]
                    labels = [new if c==old else c for c in labels]
            if len(set(labels))==1:
                # Every such tree is already in the original five-column span.
                assert not sum(b[j] for j in idx)
                yield t


# Rows of the ten-tree table. Each atom entry has integer coordinates a,b.
table = [
('12478','23468',0,z,z,(6,2)),
('23478','23478',0,(2,1),(-3,3),(10,8)),
('23678','23678',0,(2,1),(-8,7),z),
('14579','13569',0,z,(8,-5),z),
('14569','14569',0,(3,-1),z,(16,-11)),
('13579','13579',0,(1,3),(12,-7),(14,21)),
('12589','12589',0,(6,-2),(8,-5),(38,-20)),
('13479','3579',1,z,(-5,4),z),
('1289','24589',1,z,(-5,4),(4,6)),
('14678','3678',2,z,z,(10,8))
]


def witness(j,den,xy):
    g = [z]*20
    s = set()
    total = z
    for a,b,e,*cols in table:
        def bits(raw):
            return sum(1<<(int(x)-1) for x in raw)
        t = bits(a)+(bits(b)<<9)+(e<<18)
        val = cols[j]
        if val==z:
            continue
        assert pos(val) and t not in s
        s.add(t)
        total = add(total,val)
        for k in tree(t):
            g[k] = add(g[k],val)
    assert total == (7*(den//10),den//10)
    assert tuple(p(*v,den) for v in g[18:]) == xy
    check_balance(den,g[18],g[19],g)
    return frozenset(s)


def run(path):
    groups = defaultdict(list)
    catalog = {}
    reader = gzip.open if path.suffix=='.gz' else open
    with reader(path,'rt',encoding='ascii') as src:
        for line in src:
            support,coords,_ = record(line)
            P = tuple(p(*map(int,t.split(':'))) for t in coords)
            S = frozenset(support)
            assert S not in catalog
            catalog[S] = P
            for t in S:
                groups[S-{t}].append(P)
    assert len(catalog) == 16116 and len(set(catalog.values())) == 22
    same = different = 0
    links = set()
    for group in groups.values():
        for P,Q in combinations(group,2):
            if P == Q:
                same += 1
            else:
                different += 1
                assert segment(P) and segment(P)==segment(Q)
                links.add(frozenset((P,Q)))
    assert (same,different) == (2837,78)
    assert frozenset((R,V)) in links and frozenset((E,F)) in links
    assert not pos(sub(E[1],B[1])) and not pos(sub(B[1],F[1]))
    joint = set(joint_supports())
    assert len(joint)==32
    faces = {s for T in joint for s in map(frozenset,combinations(T,4))}
    exceptional = set()
    count = 0
    origin_links = set()
    for S,P in catalog.items():
        W = frozenset(t for t in S if t<1<<18)
        assert len(W)<=5
        if any(frozenset(w) in faces for w in combinations(W,4)):
            origin_links.add(P)
            assert segment(P)
        if len(W)==5 and not segment(P):
            exceptional.add(W)
            count += 1
    assert R in origin_links
    assert (count,len(exceptional)) == (516,452)
    from collections import Counter
    alternatives=Counter()
    for W in exceptional:
        L = set(contained(sorted(W)))-W
        alternatives[len(L)] += 1
    assert alternatives=={0:316,1:136}
    print('PASS 2837 equal pairs, 78 unequal pairs, 452 exact rank tests.')
    s0 = witness(0,20,(z,z))
    sx = witness(1,10,X)
    sb = witness(2,140,B)
    assert s0 in joint and catalog[sx]==X and catalog[sb]==B
    assert len(s0|sx)==len(s0|sb)==8 and len(s0|sx|sb)==10
    assert mul(X[0],B[1])==(D*D//50,0)
    print('PASS three segments and ten-tree triangle of area 1/100.')


if __name__=='__main__':
    run(Path(sys.argv[1]))

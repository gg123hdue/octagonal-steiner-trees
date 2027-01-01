"""Check the corner laws and the sharp sizes 10, 11 and 12.

Usage: python -B -S verify_corners.py [--tables-only].
The full replay also uses GNU C++17. Run after verify_support.py for
the bound on seven-tree laws. The two tables are independent of all
search results. Only the Python standard library is needed for them.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys
from check_catalog import add, sub, mul, pos, check_balance, z, tree

if not __debug__ or sys.version_info < (3,11):
    raise SystemExit("Use Python 3.11+ with assertions enabled.")

# Rows are the two local strings of edge numbers, external code (0,47,06
# encoded by 0,1,2), and four pairs of coefficients in the printed scales.
full = [
  ("12568","12468",0,(3,-1),(0,0),(0,0),(19,-10)),
  ("13478","23478",0,(-1,2),(-16,12),(58,-31),(-11,15)),
  ("13678","23678",0,(2,1),(-8,7),(-82,60),(4,-1)),
  ("13579","13579",0,(0,0),(44,-31),(16,11),(24,8)),
  ("23579","13579",0,(4,2),(-24,19),(0,0),(0,0)),
  ("12489","12589",0,(3,-1),(8,-5),(30,-17),(19,-10)),
  ("14589","24589",0,(3,-1),(13,-9),(76,-44),(23,-4)),
  ("2478","23468",1,(0,0),(13,-9),(0,0),(0,0)),
  ("12579","3569",1,(0,0),(-5,4),(30,-17),(0,0)),
  ("1489","24589",1,(0,0),(-18,13),(-64,47),(0,0)),
  ("12478","3478",2,(0,0),(0,0),(-42,49),(16,10)),
  ("1678","13678",2,(0,0),(0,0),(76,-44),(4,6)),
]
inner = [
  ("12478","23478",0,(0,0),(-5,4),(2,-1),(2,2)),
  ("23478","23478",0,(2,1),(2,-1),(0,0),(0,0)),
  ("12678","23678",0,(0,0),(0,0),(0,1),(2,2)),
  ("23678","23678",0,(2,1),(-8,7),(0,0),(0,0)),
  ("14579","13569",0,(3,-1),(13,-9),(2,-1),(6,-3)),
  ("13579","13579",0,(-2,4),(7,-3),(1,1),(-4,8)),
  ("13569","14579",0,(3,-1),(0,0),(0,0),(6,-3)),
  ("12589","12589",0,(6,-2),(8,-5),(2,-1),(12,-6)),
  ("13479","3569",1,(0,0),(-5,4),(0,0),(0,0)),
  ("2489","24589",1,(0,0),(-5,4),(-2,2),(0,0)),
  ("13478","3478",2,(0,0),(0,0),(-1,2),(4,2)),
  ("4589","14589",2,(0,0),(0,0),(3,-2),(0,2)),
]

# The six rational vectors are the two parts of the constant (scaled by
# 20) and of the x and y coefficients (each scaled by 4). Order of rows
# is total mass, 18 contacts, then external 47,06.
coeff = [
    (14,2,0,0,0,0),
    (10,0,-2,2,-4,6), (10,0,2,-2,0,-2), (5,5,1,-1,-2,-1),
    (5,0,1,0,4,-1), (10,0,-6,2,-4,2), (5,0,1,-2,0,-1),
    (5,5,1,1,2,-1), (10,0,2,-2,4,-2), (10,0,-2,2,-4,2),
    (10,0,-6,2,-4,2), (10,0,2,-2,0,-2), (5,5,1,1,2,-1),
    (5,0,1,-2,4,-1), (10,0,-2,2,-4,2), (5,0,1,0,0,-1),
    (5,5,1,-1,2,-1), (10,0,2,-2,4,-2), (10,0,-2,2,-4,2),
    (0,0,4,0,0,0), (0,0,0,0,4,0)]
basis = list(zip(*coeff))


def target(x,y):
    """All 21 sums, scaled by 280. Inputs x,y are scaled by 140."""
    out = []
    for a,b,u,v,w,t in coeff:
        h,k = add(mul(x,(u,v)),mul(y,(w,t)))
        assert h%2==k%2==0
        out.append((14*a+h//2,14*b+k//2))
    return out


O = target(z,z)
H = target((-140,112),z)
C = target((-34,30),(34,5))
Y = target(z,(20,16))
P = target((-28,28),(28,0))
V = target(z,(14,14))


def column(t):
    return (1,)+tuple(t>>i&1 for i in range(20))


def entry(trees,weights):
    net = [z]*21
    assert len(trees)==len(set(trees))
    for t,val in zip(trees,weights,strict=True):
        assert val==z or pos(val)
        net[0] = add(net[0],val)
        for i in tree(t):
            net[1+i] = add(net[1+i],val)
    return net


def check_table(data,scales,expected,relations):
    def bits(raw):
        return sum(1<<(int(x)-1) for x in raw)
    trees = [bits(a)+(bits(b)<<9)+(e<<18) for a,b,e,*_ in data]
    assert len(trees)==12
    for j,(d,b) in enumerate(zip(scales,expected,strict=True)):
        assert 280%d==0
        weights = [tuple(a*(280//d) for a in row[3+j]) for row in data]
        assert entry(trees,weights)==b
        check_balance(280,b[19],b[20],b[1:])
    for rel in relations:
        assert all(sum(v*w for v,w in zip(row,rel,strict=True))==0
                   for row in zip(*map(column,trees)))
    assert len(rref(list(map(column,trees))))==12-len(relations)


def check_tables():
    check_table(full,[20,10,140,140],[O,H,C,Y],
                [(0,2,-1,-2,1,0,0,-1,1,0,-1,1)])
    check_table(inner,[20,10,10,40],[O,H,P,V],
                [(1,-1,-1,1,0,0,0,0,0,0,0,0),
                 (1,0,0,0,-1,0,0,0,1,-1,-1,1)])
    for b,c,area in [(C,Y,(-120,113)),(P,V,(-126,112))]:
        det = add(mul(H[19],b[20]),mul(b[19],c[20]))
        assert det==tuple(v*(2*280**2//1400) for v in area)
    print("PASS both twelve-tree tables, ranks 11 and 10, areas.")


def read_corner(path,b):
    supports = set()
    multisets = set()
    for line in path.read_text(encoding="ascii").splitlines():
        row = list(map(int,line.split()))
        assert len(row)==25 and row[0]>0
        den = row[0]
        vals = tuple(zip(row[1::3],row[2::3]))
        assert all(map(pos,vals))
        trees = row[3::3]
        net = entry(trees,vals)
        assert all((2*a,2*d)==(den*u,den*v)
                   for (a,d),(u,v) in zip(net,b,strict=True))
        check_balance(140*den,net[19],net[20],net[1:])
        S = frozenset(trees)
        assert S not in supports
        supports.add(S)
        multisets.add((den,tuple(sorted(vals))))
    assert (len(supports),len(multisets))==((101,31) if b==C else (1482,107))
    return supports


# Rank modulo a prime gives a lower bound. Equality with the candidate
# list length permits a modular superset of all further tree columns.
prime = 1009
assert all(prime%d for d in range(2,isqrt(prime)+1))


def rref(columns):
    A = []
    for E in columns:
        v = [x%prime for x in E]
        for i,c in A:
            h = v[i]
            if h:
                v = [(x-h*y)%prime for x,y in zip(v,c)]
        if any(v):
            i = next(j for j,x in enumerate(v) if x)
            h = pow(v[i],-1,prime)
            v = [u*h%prime for u in v]
            for j,(l,c) in enumerate(A):
                if c[i]:
                    A[j] = (l,[(x-c[i]*y)%prime for x,y in zip(c,v)])
            A.append((i,v))
    return tuple(sorted((i,tuple(c)) for i,c in A))


def groups(supports):
    out = defaultdict(list)
    for T in supports:
        out[rref(basis+[column(t) for t in sorted(T)])].append(T)
    return out


def candidates(A):
    # Pivot entries are binary and the first entry equals one.
    assert A[0][0]==0
    for mask in range(1,1<<len(A),2):
        rows = [row for j,(_,row) in enumerate(A) if mask>>j&1]
        t = 0
        for i in range(1,21):
            x = sum(row[i] for row in rows)%prime
            if x not in (0,1):
                break
            t |= x<<(i-1)
        else:
            if t.bit_count()==10:
                # Validate connectivity directly on the prescribed edge list.
                from check_catalog import edges
                labels = list(range(11))
                for j,(a,b) in enumerate(edges):
                    if t>>j&1:
                        h,k = labels[a],labels[b]
                        labels = [k if u==h else u for u in labels]
                if len(set(labels))==1:
                    yield t


def rational_rank(trees):
    A = []
    for t in trees:
        v = column(t)
        for i,w in A:
            h = v[i]
            if h:
                v = [x*w[i]-h*g for x,g in zip(v,w)]
                d = gcd(*v)
                if d>1:
                    v = [x//d for x in v]
        if any(v):
            i = next(j for j,x in enumerate(v) if x)
            A.append((i,v))
    return len(A)


def origin_extensions(W):
    """Allow any missing binary column, even if it is not a tree."""
    n = len(W)
    assert 4<=n<=6
    A = [[Fraction(x) for x in row]+[Fraction(i==j) for j in range(n)]
         for i,row in enumerate(map(column,W))]
    pivot = []
    for j in range(n):
        h = next(h for h in range(21) if any(row[h] for row in A[j:]))
        k = next(k for k in range(j,n) if A[k][h])
        A[j],A[k] = A[k],A[j]
        A[j] = [x/A[j][h] for x in A[j]]
        for i in range(n):
            if i!=j and A[i][h]:
                A[i] = [x-A[i][h]*y for x,y in zip(A[i],A[j])]
        pivot.append(h)
    assert pivot[0]==0
    # A has the reduced incidence rows on the left and the matching
    # change of coordinates on the right. O and weight are scaled by 280.
    weight = sub(O[0],O[1])
    rows = [[(i,q) for i,q in enumerate(c) if q] for c in zip(*A)]
    for tail in product((0,1),repeat=n-1):
        r = [sub(O[j],weight) if bit else O[j]
             for j,bit in zip(pivot,(1,)+tail,strict=True)]
        mask = 0
        for j,terms in enumerate(rows):
            val = tuple(sum(q*r[i][k] for i,q in terms) for k in (0,1))
            if j<21:
                v = sub(O[j],val)
                if v!=z and v!=weight:
                    break
                if v==weight and j:
                    mask |= 1<<(j-1)
            elif pos(sub(z,val)):
                break
        else:
            yield mask


def one_side(t):
    return ((t>>18).bit_count()+1-(t&1)+int((t>>6&7).bit_count()<2))<=1


def lower_bounds(c,y):
    uc,uy = groups(c),groups(y)
    assert (len(uc),len(uy))==(29,829)
    for A in uc:
        assert len(A)==10
        assert rational_rank(candidates(A))==9
    assert all(len(A)==11 for A in uy)
    eligible = Counter()
    extensions = {}
    hits = 0
    for T in y:
        if not all(map(one_side,T)):
            continue
        W = tuple(sorted(t for t in T if t>>18==0))
        eligible[len(W)] += 1
        if W not in extensions:
            extensions[W] = list(origin_extensions(W))
        if extensions[W]:
            assert extensions[W]==[0x2ab56]
            # Local 34 is entry 7 in each nine-edge block.
            assert all((t>>6&1)==(t>>15&1) for t in T)
            hits += 1
    assert eligible=={4:133,5:500,6:685}
    assert len(extensions)==892 and hits==24
    print("PASS 29 and 829 spaces, 1318 supports, 24 extensions, matched 34 edges.")


def nonnegative_test(T):
    """Return an exact membership test in the cone of the eight columns."""
    a = [list(map(Fraction,row)) for row in zip(*(column(t) for t in T))]
    A = [r+[Fraction(i==j) for j in range(21)] for i,r in enumerate(a)]
    for j in range(8):
        i = next(i for i in range(j,21) if A[i][j])
        A[i],A[j] = A[j],A[i]
        A[j] = [x/A[j][j] for x in A[j]]
        for i in range(21):
            if i!=j and A[i][j]:
                A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[j])]
    R = [[(i,q) for i,q in enumerate(row[8:]) if q] for row in A]
    def test(b):
        out = [tuple(sum(q*b[i][j] for i,q in row) for j in (0,1)) for row in R]
        return all(v==z for v in out[8:]) and not any(pos(sub(z,v)) for v in out[:8])
    return test


def mode(t):
    # Nonzero slack on a given side forces the atom to vanish on that side.
    s = (t>>18&1,t>>19&1,1-(t&1),2-((t>>6)&7).bit_count())
    if sum(x>0 for x in s)>1:
        return -1
    return next((j+1 for j,v in enumerate(s) if v),0)


def remove_trees(b,trees,val):
    for t in trees:
        b = [sub(v,val) if h else v for h,v in zip(column(t),b,strict=True)]
    return b


def cross_check(c,y):
    uc,uy = groups(c),groups(y)
    assert (len(uc),len(uy))==(29,829)
    for A in uc:
        assert len(A)==10
        assert rational_rank(candidates(A))==9
    counts = Counter()
    for A,S in uy.items():
        assert len(A)==11
        tt = list(candidates(A))
        omit = [t for t in tt if mode(t)==3]
        left = [t for t in tt if mode(t)==1 and (t&511).bit_count()==4]
        right = [t for t in tt if mode(t)==1 and (t&511).bit_count()==5]
        for T in S:
            if any(mode(t)<0 for t in T):
                continue
            counts['eligible'] += 1
            counts['triples'] += len(omit)*len(left)*len(right)
            if not omit or not left or not right:
                continue
            test = nonnegative_test(sorted(T))
            for a in omit:
                if not test(remove_trees(O,[a],sub(O[0],O[1]))):
                    continue
                counts['origin'] += len(left)*len(right)
                for l,r in product(left,right):
                    half_x = tuple(v//2 for v in C[19])
                    assert add(half_x,half_x)==C[19]
                    assert not test(remove_trees(C,[l,r],half_x))
    assert counts==dict(eligible=1318,triples=6209,origin=7)
    print("PASS 29 and 829 spaces, 6209 triples, 7 survive O, none survive C.")


def main():
    p = ArgumentParser()
    p.add_argument("--tables-only",action="store_true")
    args = p.parse_args()
    check_tables()
    if args.tables_only:
        return
    root = Path(__file__).resolve().parent
    with TemporaryDirectory(dir=root) as folder:
        temp = Path(folder)
        binary = temp/("corners.exe" if os.name=="nt" else "corners")
        subprocess.run([os.environ.get("CXX","g++"),"-O3","-std=c++17","-ftrapv",
                        "-fsanitize=undefined","-fsanitize-undefined-trap-on-error",
                        root/"pressure_corners.cpp","-o",binary],check=True)
        def replay(name,b):
            path = temp/(name+".txt")
            subprocess.run([binary,name,path],check=True)
            return read_corner(path,b)
        c,y = replay("C",C),replay("Y",Y)
        assert sub(C[0],C[1])==z
        assert add(sub(C[7],C[16]),sub(C[7],C[16]))==mul(C[19],(0,1))
        lower_bounds(c,y)
        cross_check(c,y)
        from affine_reduction import check as check_affine
        check_affine(y)
        from polynomial_all import check as check_continuation
        check_continuation(y)


if __name__=="__main__":
    main()

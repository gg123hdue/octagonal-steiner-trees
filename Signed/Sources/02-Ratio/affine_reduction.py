"""Exact elimination of n_X+n_A=4 for a twelve-tree affine selector.

Python 3.11+, standard library. Place next to verify_corners.py and
check_catalog.py. The full run of verify_corners.py calls check(y_supports)
on its freshly generated Y catalogue. To use a saved catalogue, run
python -B -S affine_reduction.py Y.txt.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path
import sys
from verify_corners import C, H, Y, column, mode, origin_extensions, read_corner
from check_catalog import add, mul, sub, sign, z

if not __debug__:
    raise SystemExit("Enable assertions.")


def divide(x,y):
    a,b = y
    return tuple(Fraction(v,a*a-2*b*b) for v in mul(x,(a,-b)))


def scale(x,n):
    return x[0]*n,x[1]*n


# C,H,Y have the mass scale 280. It cancels in the ratios below.
eta = divide(C[20],Y[20])
difference = [divide(scale(sub(c,mul(eta,y)),2),C[19]) for c,y in zip(C,Y,strict=True)]


def row_test(W):
    """Find a difference of two row sums annihilating the columns in W.
    The resulting coordinate of 2 (b(C)-eta b(Y)) / x_C must be integral
    if the two X atoms have equal mass. A nonzero r coefficient suffices.
    """
    rows = list(zip(*(column(t) for t in W)))
    h = [v[1] for v in difference]
    for degree in (1,2):
        seen = {}
        for indices in combinations_with_replacement(range(19),degree):
            key = tuple(map(sum,zip(*(rows[j] for j in indices))))
            val = sum(h[j] for j in indices)
            if key in seen and val!=seen[key]:
                return degree
            seen[key] = val
    raise AssertionError("Missing row obstruction")


def interpolation(K):
    """Map selected entries of a column combination to every entry and
    to its coefficients. Left row operations and exact rational pivots.
    """
    n = len(K)
    A = [[Fraction(v) for v in row]+[Fraction(i==j) for j in range(n)]
         for i,row in enumerate(map(column,K))]
    pivot = []
    for j in range(n):
        h = next(h for h in range(21) if any(row[h] for row in A[j:]))
        i = next(i for i in range(j,n) if A[i][h])
        A[i],A[j] = A[j],A[i]
        A[j] = [v/A[j][h] for v in A[j]]
        for i in range(n):
            if i!=j and A[i][h]:
                A[i] = [v-A[i][h]*w for v,w in zip(A[i],A[j],strict=True)]
        pivot.append(h)
    assert n==5 and pivot[0]==0
    # Clear denominators once per evaluation row.
    rows = []
    for j,c in enumerate(zip(*A)):
        if j not in pivot:
            d = lcm(*(q.denominator for q in c))
            rows.append((j,d,[(i,int(q*d)) for i,q in enumerate(c) if q]))
    return pivot,rows


def test_H(K,a):
    # All quantities here are in units of x_H/28.
    residual = [sub(v,scale(sub(H[0],H[1]),h))
                for h,v in zip(column(a),H,strict=True)]
    R = [divide(scale(v,28),H[19]) for v in residual]
    assert all(x.denominator==1 and y.denominator==1 for x,y in R)
    R = [(int(x),int(y)) for x,y in R]
    pivot,rows = interpolation(K)
    count = 0
    # These are 14 times the smaller split fraction q or 1-u.
    for lam in [(-14,14),(14,-7)]:
        atoms = [(14,0),lam,sub((14,0),lam)]
        choices = {z}
        for v in atoms:
            choices |= {add(t,v) for t in choices}
        assert len(choices)==7
        allowed = {d:{scale(w,d) for w in choices} for _,d,_ in rows}
        for rest in product(choices,repeat=4):
            count += 1
            p = [sub(R[j],w) for j,w in zip(pivot,((28,0),)+rest,strict=True)]
            for j,d,terms in rows:
                x=y=0
                for i,k in terms:
                    x += k*p[i][0]
                    y += k*p[i][1]
                if j<21:
                    if sub(scale(R[j],d),(x,y)) not in allowed[d]:
                        break
                elif sign(x,y)<0:
                    break
            else:
                raise AssertionError("H extension was not excluded")
    return count


def check(y_supports):
    assert len(y_supports)==1482
    eligible = [S for S in y_supports if all(mode(t)>=0 for t in S)]
    assert len(eligible)==1318
    degrees = Counter()
    extensions = {}
    hits = assignments = 0
    for S in eligible:
        W = tuple(sorted(t for t in S if t>>18==0))
        degrees[row_test(W)] += 1
        if W not in extensions:
            extensions[W] = list(origin_extensions(W))
        if not extensions[W]:
            continue
        assert extensions[W]==[0x2ab56]
        assert all(column(t)[7]==column(t)[16] for t in S)
        K = tuple(t for t in W if mode(t)==0)
        assignments += test_H(K,extensions[W][0])
        hits += 1
    assert degrees=={1:1296,2:22}
    assert hits==24 and assignments==115248
    print("PASS 1296 single-row and 22 two-row obstructions, 115248 H trials.")


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit('Pass a Y catalogue or use verify_corners.py for the full run.')
    check(read_corner(Path(sys.argv[1]),Y))

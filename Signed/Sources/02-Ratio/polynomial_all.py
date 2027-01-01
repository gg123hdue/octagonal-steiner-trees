"""Check the two line intersections used for analytic continuation.

verify_corners.py calls check on the newly generated Y supports.
A catalogue from pressure_corners.cpp may also be passed as Y.txt.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path
import sys
from check_catalog import sub, mul, sign
from verify_corners import O,H,C,Y,column,basis,candidates,rref,read_corner
from affine_origin import inside

def status(t):
    return (t>>18&1, t>>19&1, 1-(t&1), int(sum(column(t)[7:10])<2))

def cross(A,B,u,v):
    return [sub(mul(v,a),mul(u,b))for a,b in zip(A,B)]
def slack(Z):
    return (2*Z[0][0]-sum(t[0]for t in Z[7:10]),2*Z[0][1]-sum(t[1]for t in Z[7:10]))
XT=cross(O,Y,slack(O),slack(Y))
AY=cross(O,H,sub(O[0],O[1]),sub(H[0],H[1]))
@lru_cache(None)
def test(S,b):
    assert len(S)<=10
    A=rref(list(map(column,S)))
    return all(inside(A,z)for z in b)
O0,X0,C0,A0,H0=[tuple(zip(*u))for u in [O,XT,C,AY,H]]

@lru_cache(None)
def positive(S,b):
    n=len(S)
    if n==0:return False
    A=[list(x)+[a,c]for x,a,c in zip(zip(*map(column,S)),*b)]
    for i in range(n):
        j=next((k for k in range(i,21)if A[k][i]),None)
        if j is None:
            return any(positive(S[:l]+S[l+1:],b)for l in range(i+1))
        A[i],A[j]=A[j],A[i]
        v=A[i]
        for k,w in enumerate(A):
            if k==i or not w[i]:continue
            q=[v[i]*s-w[i]*t for s,t in zip(w,v)]
            d=gcd(*q)
            A[k]=[x//d for x in q]if d>1 else q
    if any(a[-1] or a[-2] for a in A[n:]):return False
    return all(sign(z[-2]*z[i],z[-1]*z[i])>=0 for i,z in enumerate(A[:n]))

def check(supports):
    from three_tests import verify
    lists=[]
    count=Counter()
    assert len(supports)==1482
    memo={}
    for S in supports:
        A=rref([column(t)for t in S]+basis)
        assert len(A)==11
        if A not in memo:memo[A]=list(candidates(A))
        E0=[t for t in memo[A] if t not in S]
        st={z:status(z)for z in memo[A]}
        x=[t for t in E0 if st[t][0] and not st[t][2] and not st[t][3]]
        a=[t for t in E0 if st[t][2] and not st[t][0] and not st[t][1]]
        xa=[t for t in E0 if st[t]==(1,0,1,0)]
        if len(x)<2 or len(a)<1:continue
        gy=tuple(t for t in S if not st[t][3])
        gt=tuple(t for t in S if not st[t][1])
        g=tuple(t for t in S if not any(st[t]))
        left=[]
        for n in (1,2):
            for j in combinations(a,n):
                if test(gt+j,O0)and test(gy+tuple(t for t in j if not st[t][3]),X0):left.append(j)
        if not left:continue
        count['left']+=1
        right=[]
        for n in (2,3):
            if min(map(len,left))+n>4:continue
            for j in combinations(x,n):
                if test(gy+j,C0)and test(gt+tuple(t for t in j if not st[t][1]),A0):right.append(j)
        if not right:continue
        count['right']+=1
        for l,r in product(left,right):
            if len(l+r)>4:continue
            for z in combinations(xa,4-len(l+r)):
                U=l+r+z
                count['comb']+=1
                if test(g+tuple(t for t in U if not st[t][1] and not st[t][3]),H0):
                    count['H']+=1
                    lists.append(tuple(sorted((*S,*U))))
                    if not positive(gt+l,O0):continue
                    count['+O']+=1
                    if not positive(gy+r,C0):continue
                    count['+C']+=1
                    if not positive(g+tuple(t for t in U if not st[t][1] and not st[t][3]),H0):continue
                    count['+H']+=1

    assert len(memo)==829
    expected={'left':587, 'right':70, 'comb':811, 'H':811, '+O':5, '+C':5}
    assert count==expected, count
    verify(lists,(O,H,C,Y))
    print("PASS analytic extension tests, 811 span survivors, 5 survive O,C and none H.")


if __name__=='__main__':
    if len(sys.argv)!=2:
        raise SystemExit("Pass a Y catalogue or run verify_corners.py for the complete check.")
    check(read_corner(Path(sys.argv[1]),Y))

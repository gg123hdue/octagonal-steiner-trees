"""Validate a list of positive-external seven-tree laws without replaying the search.

Run python -B -S check_catalog.py PATH. PATH may be plain ASCII or .gz.
This checks all listed supports and equilibrium conditions, not completeness.
Only the standard library is used. Quadratic values have integer coordinates
a,b in a common denominator chosen separately for each record.
"""
from collections import Counter
from math import lcm
from pathlib import Path
import gzip
import sys

if not __debug__: raise SystemExit('Enable assertions.')


def sign(a,b):
    if a*a>2*b*b:return (a>0)-(a<0)
    return (b>0)-(b<0)


def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):return x[0]*y[0]+2*x[1]*y[1],x[1]*y[0]+x[0]*y[1]
def k(x,n):return x[0]*n,x[1]*n
def pos(x):return sign(*x)>0


edges = []
for block in [(0,1,2,3,4,5),(2,6,7,8,9,10)]:
    edges += [(block[i],block[j]) for i in range(6) for j in range(i+1,6)
              if j-i<=2]
edges += [(4,7),(0,6)]
z=(0,0)
trees={}


def tree(t):
    if t in trees:return trees[t]
    assert 0<t<1<<20 and t.bit_count()==10
    ids=[i for i in range(20)if t>>i&1]
    verts={0}
    for _ in range(10):
        for j in ids:
            a,b=edges[j]
            if a in verts or b in verts:
                verts.update((a,b))
    assert len(verts)==11
    trees[t]=ids
    return ids



def check_balance(den, X, Y, masses):
    # Work in the world frame with terminal forces multiplied by four.
    # A contact or an external edge contributes its pressure times the
    # outward normal in the corresponding direction.
    arm=sub(k(X,3),mul(X,(0,2)))
    arm=add(arm,mul(Y,(4,-3)))
    A=(k(arm,4),(4*den,0))
    B=(sub((2*den,-4*den),k(arm,2)),sub(k(arm,2),(2*den,0)))
    def rotate(U):
        a,b=U
        def unit(v):
            assert v[0]%2==0
            return (v[1],v[0]//2)
        return unit(sub(a,b)),unit(k(add(a,b),-1))
    def neg(W):
        return k(W[0],-1),k(W[1],-1)
    net=[[z,z]for _ in range(11)]
    def inc(i,g):
        net[i]=[add(a,b)for a,b in zip(net[i],g)]
    for i,F in enumerate([A,B,neg(B),B,neg(B),neg(A)]):
        inc(i,F)
        inc((2,6,7,8,9,10)[i],rotate(F))
    b,c,d=((-4,4),(4,0)),((4,-4),(4,0)),((-4,0),(4,-4))
    local=(b,c,d,c,b,c,d,c,b)
    dirs=list(local)+list(map(rotate,local))+[neg(b),d]
    for val,(i,j),G in zip(masses,edges,dirs,strict=True):
        D=tuple(mul(val,axis)for axis in G)
        inc(i,neg(D))
        inc(j,D)
    assert all(f==[z,z] for f in net)

def record(line):
    row=line.split()
    assert len(row)==16
    v=[tuple(map(int,s.split(':')))for s in row[:9]]
    assert all(len(t)==3 and t[2]>0 for t in v)
    den=lcm(10,*(t[2] for t in v))
    X,Y,*w=[(a*(den//d),b*(den//d))for a,b,d in v]
    assert sign(*X)>=0 and sign(*Y)>=0 and pos(add(X,Y))
    assert all(pos(t)for t in w)
    assert tuple(map(sum,zip(*w)))==(7*(den//10),den//10)
    # Direct incidence sum in the mass units of this row.
    masks=tuple(int(x,16)for x in row[9:])
    assert len(set(masks))==7
    g=[z]*20
    for val,mask in zip(w,masks,strict=True):
        for j in tree(mask):
            g[j]=add(g[j],val)
    assert g[18:]==[X,Y]
    check_balance(den,X,Y,g)
    # Recheck all affine weights by direct coefficient rows, scaled by 4.
    # Each triple records the coefficients of (1,x,y) separately.
    coef=[
        ((2,0),(-2,2),(-4,6)), ((2,0),(2,-2),(0,-2)),
        ((1,1),(1,-1),(-2,-1)), ((1,0),(1,0),(4,-1)),
        ((2,0),(-6,2),(-4,2)), ((1,0),(1,-2),(0,-1)),
        ((1,1),(1,1),(2,-1)), ((2,0),(2,-2),(4,-2)),
        ((2,0),(-2,2),(-4,2))]
    coef+=[coef[4],coef[1],coef[6],((1,0),(1,-2),(4,-1)),coef[8],
           ((1,0),(1,0),(0,-1)),((1,1),(1,-1),(2,-1)),coef[7],coef[8]]
    for t,(a,b,c) in zip(g[:18],coef,strict=True):
        assert k(t,4)==add(k(a,den),add(mul(b,X),mul(c,Y)))
    # The arm parameter stays in the open segment exactly when |x-r*y|<1.
    h=sub(X,mul(Y,(0,1)))
    assert pos(add((den,0),h)) and pos(sub((den,0),h))
    return tuple(sorted(masks)),tuple(row[:2]),tuple(sorted(row[2:9]))


def run(path):
    supports=set()
    pairs=Counter()
    values=set()
    reader=gzip.open if path.suffix=='.gz'else open
    with reader(path,'rt',encoding='ascii')as f:
        for line in f:
            t,p,m=record(line)
            assert t not in supports
            supports.add(t)
            pairs[p]+=1
            values.add(m)
    assert (len(supports),len(pairs),len(values))==(16116,22,198)
    assert pairs['0:0:1','0:1:10']==8617
    print('PASS 16116 distinct labelled supports, 22 pressure pairs, 198 mass multisets.')


if __name__=='__main__':
    run(Path(sys.argv[1]))

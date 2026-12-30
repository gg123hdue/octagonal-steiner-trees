"""Independent finite algebra for the one-point Lipschitz theorem.
No solver or third-party modules. Use python -B -E -S -s one_point.py.
"""
from collections import Counter
from itertools import combinations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'localbase'))
from quadratic import R,r,q,u
if not __debug__:raise RuntimeError('Use assertions')
o,z=R(1),R()
O=(z,z)
E=(o,z);N=(z,o)
V=(E,(u,u),N,(-u,u),(-o,z),(-u,-u),(z,-o),(u,-u))
H=((o,q),(q,o),(-q,o),(-o,q),(-o,-q),(-q,-o),(q,-o),(o,-q))
L=(3+2*r)/5
def mul(s,v):return tuple(s*x for x in v)
def add(*U):return tuple(map(sum,zip(*U,strict=True)))
def sub(x,y):return add(x,mul(-1,y))
def dot(p,z):return sum(x*y for x,y in zip(p,z,strict=True))
def det(p,z):return p[0]*z[1]-p[1]*z[0]
def norm(p):
    x,y=sorted(map(abs,p))
    return y+q*x
def dual(p):
    x,y=sorted(map(abs,p))
    return max(y,(x+y)*u)
def exposed(f):
    L=dual(f)
    return {i for i,v in enumerate(V)if dot(f,v)==L}

def circuits():
    for i,h in enumerate(H):
        assert dual(h)==norm(V[i])==1
        assert exposed(h)=={i,(i+1)%8}
        g=H[(i+2)%8]
        assert add(h,g)==mul(r,H[(i+1)%8])
        assert dual(add(h,g))==dual(sub(h,g))==r
    pairs={(i,j)for i,j in combinations(range(8),2) if add(H[i],H[j])==O}
    triples=[]
    for i,j,k in combinations(range(8),3):
        ds=[det(H[i],H[j]),det(H[j],H[k]),det(H[k],H[i])]
        if min(ds)>0:
            triples.append(frozenset((i,j,k)))
            assert sorted([j-i,k-j,8+i-k])==[2,3,3]
    assert triples and set(triples)=={frozenset((j,(j+2)%8,(j+5)%8))for j in range(8)}
    assert len(pairs)==4 and len(triples)==8
    print('Dual circuits:',len(pairs),'pairs and',len(triples),'triples.')

# Coefficient vectors of a+b, c+r*b, c+r*a, u*(a+b+c)
# in the three independent source point displacements.
def rows(i,j,k):
    a,b,c=H[i],H[j],H[k]
    return [(a,b,mul(-1,add(a,b))),
            (c,sub(mul(r,b),c),mul(-r,b)),
            (add(c,mul(r,a)),mul(-1,c),mul(-r,a)),
            (mul(u,add(a,c)),mul(u,sub(b,c)),mul(-u,add(a,b)))]
def sigma(i,j,k):
    j,k=(j-i)%8,(k-i)%8
    if j>4:j,k=8-j,-k%8
    return j,k
def proofrow(j,k):
    if j>=2:return 0
    if (k-j)%8 in (7,0,1):return 1
    if k in (3,4,5):return 2
    if j==0:
        assert k in (2,6)
        return 3
    assert j==1 and k in (6,7)
    return -1
def upper():
    W=(o,o,r)
    counts=Counter();exceptional=0
    for i,j,k in product(range(8),repeat=3):
        s,t=sigma(i,j,k)
        w=proofrow(s,t)
        data=rows(i,j,k)
        T=[tuple(map(dual,row))for row in data]
        U=[tuple(map(dual,row))for row in rows(0,s,t)]
        assert T==U
        counts[w]+=1
        if w>=0:
            assert all(x<=y for x,y in zip(T[w],W,strict=True))
            continue
        exceptional+=1
        # The two exceptional words are carried to one another by
        # swapping the first two labels and interchanging plane coordinates.
        inds=(0,1,3) if t==7 else (0,2,3)
        table=[T[i] for i in inds]
        if t==6:table=[(y,x,c)for x,y,c in table]
        assert table==[(o,o,2*o),(o,2*r-1,r),(r,o,r)]
        avg=add(*(mul(o*s/5,row)for s,row in zip((2,1,2),table,strict=True)))
        assert avg==mul(L,W)
    print('All 512 source support triples checked.',sorted(counts.items()))
    assert exceptional==32
    assert 2*r-1>1 and 1<L==1+2*q/5<1+q*q==4-2*r
    print('Exceptional orientations:',exceptional,'all one orbit. Exact bound',L)
def equality():
    data=rows(0,1,7)
    assert exposed(data[0][2])=={5}
    assert exposed(data[1][1])=={2}
    assert exposed(data[3][0])=={0}
    assert exposed(H[0])&exposed(H[1])=={1}
    assert exposed(H[1])&exposed(H[2])=={2}
    b=1+r
    x=((2*o,z),N,(-o,-o))
    y=((b,b),(z,b),O)
    radii=tuple(map(norm,x))
    assert radii==(2*o,o,r)
    assert radii[0]+radii[1]+r*radii[2]==5
    assert q*radii[0]==2*q*radii[1]==(2-r)*radii[2]
    vals=[]
    for i,j,h in [(0,2,0),(1,2,1),(0,1,7)]:
        d=norm(sub(x[i],x[j]))
        assert dot(H[h],sub(x[i],x[j]))==d==norm(sub(y[i],y[j]))
        vals.append(d)
    assert vals==[2+r,b,b]
    P=mul(b/5,(o,3*o))
    assert dot(H[0],y[0])+dot(H[2],y[1])==3+2*r==5*L
    assert det(H[0],H[2])!=0
    for j,h in enumerate((0,2,5)):
        assert L*radii[j]==norm(sub(y[j],P))==dot(H[h],sub(y[j],P))
    def lin(v):return mul(b/5,(2*v[0]-v[1],v[0]+2*v[1]))
    assert all(norm(lin(v))==L for v in V)
    assert tuple(add(lin(v),P)for v in x)==y
    print('Sharp isometric witness, equality exposures and unique image:',P)
    print('Affine extension of the three-point witness has exact norm',L)

def compare():
    B=1+r
    y1,y2=(u*B,u*B),(z,B)
    assert norm(y1)==norm(y2)==B
    assert norm(sub(y1,y2))==2
    assert dot(H[0],y1)+dot(H[2],y2)==2*B
    assert 1<L<4-2*r<B/2
    assert (1+r)/2==1+q/2
    assert 1+q*q==4-2*r
    print('Metric-source star witness and strict separation:',L,'<',4-2*r,'<',B/2)

if __name__=='__main__':circuits();upper();equality();compare()

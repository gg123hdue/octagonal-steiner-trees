"""A second four-point check, generating all support choices and all permutations.
No external data or imported project source. Signed integer coordinates are unbounded.
The new check also computes S(4) and the illustrated six-terminal upper bound directly.
"""
from itertools import product, permutations, combinations
from functools import cache
from collections import Counter
if not __debug__:raise RuntimeError('Keep assertions enabled')

# Each row is 28 times the six weights, stored as coefficients of 1 and sqrt(2).
P=[
 ((14,7),(0,14),(0,14),(28,-14),(0,0),(0,0)),
 ((-56,56),(-56,56),(56,-28),(84,-56),(84,-56),(0,0)),
 ((14,7),(14,0),(14,0),(0,7),(0,7),(0,0)),
 ((42,-14),(42,-14),(14,0),(14,0),(0,0),(0,0)),
 ((14,7),(0,14),(84,-49),(28,-14),(-84,63),(0,0)),
 ((20,-2),(20,-2),(4,8),(8,2),(8,2),(0,0))]
E=list(combinations(range(4),2))
def ok(a,b):
    # a + b sqrt(2) >=0
    if b>=0:return a>=0 or a*a<=2*b*b
    return a>=0 and a*a>=2*b*b
def add(terms):return tuple(map(sum,zip(*terms)))
def ge(x,y):return ok(x[0]-y[0],x[1]-y[1])
def times(a,b):
    x,y=a;z,t=b
    return (x*z+2*y*t,y*z+x*t)
def sub(v,w):return tuple((x[0]-y[0],x[1]-y[1])for x,y in zip(v,w))
def cost(v):
    x,y=(p if ok(*p) else (-p[0],-p[1]) for p in v)
    if not ge(x,y):x,y=y,x
    return add([x,times((-1,1),y)])
def check_examples():
    # Fixed coordinates, scaled by 28 as above. V=(1+2r)/7, U=(10-r)/14.
    U=(20,-2);V=(4,8);ua=(-2,10);uv=(8,2)
    O=((0,0),(0,0))
    P=[(ua,add([V,ua])),((-8,-2),V),((2,-10),(2,-10)),(uv,(0,0))]
    J=[((0,0),V),O]
    assert [cost(sub(P[i],P[j]))==(28,0) for i,j in E]==[True,False,True,True,True,True]
    assert ge(cost(sub(P[0],P[2])),(28,0))
    assert add([cost(sub(P[i],J[i//2]))for i in range(4)]+[V])==(60,8)
    # All coordinates below are doubled. A,B,C,D,E,F then O,U,V,W.
    z=(0,0)
    X=[((0,-1),(0,1)),(z,(-2,0)),((1,1),(1,0)),((1,2),(-1,-1)),
       ((2,3),(2,-1)),((2,4),(0,-2)),(z,z),((1,1),z),((1,2),(0,-1)),((2,3),(0,-1))]
    for a,b in combinations(range(6),2):
        L=cost(sub(X[a],X[b]))
        assert ge(L,(4,0)) and (L==(4,0))==(b-a<=2)
    tree=[(0,6),(1,6),(2,7),(3,8),(4,9),(5,9),(6,7),(7,8),(8,9)]
    assert add([cost(sub(X[i],X[j])) for i,j in tree])==(14,2)
    assert ok(150-147,20-21) and not ok(147-150,21-20)
    print('Six and four: explicit tree lengths and all pair costs checked.')

def audit(v):
    # The complete four-point cut system, without preprocessing weights.
    total=add(v)
    if not all(ge(total,times(x,(3,0)))for x in v):return False
    for mask in range(1,8):
        cut=add([w for w,(a,b) in zip(v,E) if (mask>>a^mask>>b)&1])
        if not ge(times(cut,(3,0)),total):return False
    return True

# The eight pair supports tested on the eight primal unit rays are circulant.
# For support (1,q), successive evaluations are 1,1,q,-q,-1,-1,-q,q.
coeff=[(1,0),(1,0),(-1,1),(1,-1),(-1,0),(-1,0),(1,-1),(-1,1)]
@cache
def valid(x):
    # x contains the incoming signed weighted pair-support directions.
    for j in range(8):
        if not ge((28,0),add([times(w,coeff[(j-s)%8])for w,s in x])):
            return False
    return True
def supports(a,v):
    for mask in [1,2,4,8,3]:
        x=tuple((w,(s+4*((mask>>j)&1))%8)for w,s,(i,j) in zip(v,a,E)
                if w!=(0,0) and ((mask>>i)^(mask>>j))&1)
        if not valid(x):return False
    return True
def verify():
    rows=[]
    for i,p in enumerate(P):
        t=add(p)
        assert ge(t,(60,8)) and (ge((60,8),t)==(i==5))
        assert all(ok(*w) for w in p)
        rows.extend((i,v)for v in sorted(set(permutations(p))) if audit(v))
    count=Counter()
    for g in product(range(8), repeat=5):
        # Fix the LAST pair's support to zero, in place of the first.
        a=g+(0,)
        i=next(i for i,v in rows if supports(a,v))
        count[i]+=1
    assert [count[t] for t in range(6)]==[32394,72,152,78,48,24]
    print('Independent support count',dict(sorted(count.items())))
if __name__=='__main__':
    check_examples()
    verify()

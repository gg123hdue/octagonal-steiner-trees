"""Standalone certificate check for sharp one-block Hausdorff recovery.

Run with Python 3.10 or newer. No LP package, floating point or data downloads.
All field elements are integer pairs (a,b) for a+b sqrt(2).
"""
import sys,json
from collections import Counter
from pathlib import Path
if not __debug__:raise SystemExit("Assertions must be enabled.")
def add(x,y):return x[0]+y[0],x[1]+y[1]
def neg(x):return -x[0],-x[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def half(x):
    assert x[0]%2==x[1]%2==0
    return x[0]//2,x[1]//2
def pos(x):
    a,b=x
    return a>0 if a*a>2*b*b else b>0
def le(x,y):return not pos(sub(x,y))
def dot(p,n):return add(mul(p[0],n[0]),mul(p[1],n[1]))
def diff(p,t):return sub(p[0],t[0]),sub(p[1],t[1])
def plus(p,t):return add(p[0],t[0]),add(p[1],t[1])
def times(k,p):return mul(k,p[0]),mul(k,p[1])
def scale(k,p):return times((k,0),p)
def rot(p):
    x,y=p
    return half(mul(R,sub(x,y))),half(mul(R,add(x,y)))
def move(g,p):
    if g>=4:p=p[0],neg(p[1])
    for _ in range(g%4):p=rot(p)
    return p
Z=(0,0)
R=(0,1)
O=(Z,Z)
# Six sites and four junctions, all scaled by 16.
b=((0,4),(8,4));c=((-4,-4),(12,0));j=(Z,(8,0));w=((-4,-2),(4,2))
P=[O,b,c,plus(b,c),scale(2,c),plus(b,scale(2,c)),j,plus(j,w),plus(scale(2,j),w),scale(2,plus(j,w))]
E=[(6,7),(7,8),(8,9),(6,1),(7,2),(8,3),(9,4),(0,6),(5,9)]
# First eight give 2N as their maximum. The other eight are dominated by 2N.
q=(-2,2);d=(2,0)
F=[(mul((s,0),x),mul((t,0),y))for s in (1,-1)for t in (1,-1)for x,y in [(d,q),(q,d)]]
G=[(d,Z)]
for _ in range(7):G.append(rot(G[-1]))
N=F+G
K=(18,-5)
U=tuple(range(9))
def at(L,i):
    assert type(i)is int and 0<=i<len(L)
    return L[i]
def ends(group):return [i for k in group for i in at(E,k)]
def det(M):
    if not M:return (1,0)
    if len(M)==1:return M[0][0]
    if len(M)==2:return sub(mul(M[0][0],M[1][1]),mul(M[0][1],M[1][0]))
    d=Z
    for t,w in enumerate(M[0]):
        if w!=Z:
            p=mul(w,det([a[:t]+a[t+1:]for a in M[1:]]))
            d=(sub if t%2 else add)(d,p)
    return d

corners=(0,1,4,5)
class Check:
    allowed=corners
    def __init__(self,g,i):
        self.gi=(g,i)
        self.X=[diff(p,P[i])for p in P]
        self.Y=[move(g,p)for p in P]
        self.stats=Counter()
    def row(self,word,far,near):
        assert all(type(x)is int for x in word)
        kind,*args=word
        if kind==0:
            i,=args
            assert i in (0,1)
            return tuple((-1,0)if k==i else Z for k in range(5))
        if kind==2:
            j,n=args
            assert far.get(j)==n
            h=at(F,n)
            return Z,neg(dot(self.Y[j],h)),neg(h[0]),neg(h[1]),K
        if kind==1:
            side,n,s,t=args
            assert side in (0,1)
            targets=range(10)
        else:
            assert kind==3
            a,k,n=args
            assert a in near
            side,s=divmod(a,10)
            targets=ends(near[a])
            h=at(N,n)
            T=self.X if side else self.Y
            t,v=at(E,k)
            if pos(dot(diff(T[v],T[t]),h)):t=v
        h=at(N,n)
        S,T=(self.Y,self.X)if side else(self.X,self.Y)
        assert s in self.allowed and (s in corners or (self.gi==(6,2) and side==0 and s==2))
        aff=dot(at(S,s),h)
        maximum=dot(at(T,t),h)
        assert all(le(dot(T[l],h),maximum)for l in targets)
        if side:return neg(maximum),aff,h[0],h[1],(-10,0)
        return aff,neg(maximum),neg(h[0]),neg(h[1]),(-10,0)
    def evaluate(self,tree,far=None,near=None):
        if far is None:far,near={},{}
        kind,*args=tree
        self.stats[kind]+=1
        if kind=='far':
            j,children=args
            assert type(j)is int and 0<=j<6 and j not in far and len(children)==8
            for n,child in enumerate(children):self.evaluate(child,{**far,j:n},near)
        elif kind=='hit':
            j,children,groups=args
            assert type(j)is int and 0<=j<20 and len(children)==len(groups)
            assert sorted(e for g in groups for e in g)==sorted(near.get(j,U))
            for child,edges in zip(children,groups):
                assert edges and all(type(i)is int for i in edges)
                self.evaluate(child,far,{**near,j:edges})
        else:
            assert kind=='done'
            rows,=args
            coeff=[Z]*5
            strict=False
            for a,b,word in rows:
                assert type(a)is type(b)is int and pos((a,b))
                self.stats['terms']+=1
                strict|=word[0]==2
                v=self.row(word,far,near)
                coeff=[add(x,mul((a,b),y)) for x,y in zip(coeff,v)]
            assert strict and all(x==Z for x in coeff[:4]) and le(Z,coeff[4])
            if coeff[4]==Z:
                self.stats['tight']+=1
                assert self.gi==(5,1)
                M=[self.row(w,far,near)for a,b,w in rows]
                assert len(M)==5 and det([v[:4]for v in M[:4]])==(90112,-73728)
                parameters=[(22,6),(12,16),(-288,-336),(640,240),(64,0)]
                for v in M:
                    value=Z
                    for c,s in zip(v,parameters):value=add(value,mul(c,s))
                    assert value==Z
def verify(path):
    data=json.loads(path.read_text(encoding='ascii'))
    assert len(data)==21
    overall=Counter()
    for g in range(1,8):
        for i in range(3):
            run=Check(g,i)
            run.evaluate(data[str(g)+str(i)])
            overall.update(run.stats)
    assert overall==Counter(far=73,hit=75,done=607,terms=2482,tight=1)
    print('All 21 pairs certified',dict(overall))
def equality_example():
    # Multiply the scales and translation by 20, then every
    # coordinate by 16. This makes D=320 in integral coordinates.
    for n in F:
        assert any(all(le(dot(q,n),dot(P[h],n)) for q in P)for h in corners)
    for i in range(10):
        assert plus(P[i],P[5-i if i<6 else 15-i])==P[5]
    assert {frozenset(5-i if i<6 else 15-i for i in e)for e in E}==set(map(frozenset,E))
    t=scale(16,((-18,-21),(40,15)))
    X=[times((22,6),diff(p,P[1]))for p in P]
    Y=[plus(t,times((12,16),move(5,p)))for p in P]
    def inside(p,bound):
        return all(le(dot(p,n),bound)for n in F)
    threshold=mul(K,(64,0))
    assert all(any(le(threshold,dot(p,f))for f in F)for p in Y[:6])
    assert inside(Y[3],threshold)and inside(Y[5],threshold)
    # The perpendicular projection on edge 8 is exactly (-160r,-160r).
    t0=(6,-2)
    t1=(8,3)
    z=((0,-160),(0,-160))
    assert pos(t0)and pos(sub(t1,t0))
    assert times(t1,diff(z,Y[5]))==times(t0,diff(Y[9],Y[5]))
    # Each pair gives the images of the two source endpoints in one target edge.
    common=[(9,8),(8,7),(7,6),None,(8,9),(7,7),(6,7),(5,5),(6,6)]
    for A,B,special in [(X,Y,(5,10)),(Y,X,(5,5))]:
        ref=B+[z]
        for (k,l),e in zip(E,common):
            i,h=e or special
            assert any({i,h}<={a,b}for a,b in E)or(A is X and (i,h)==(5,10))
            assert inside(diff(A[k],ref[i]),(640,0))
            assert inside(diff(A[l],ref[h]),(640,0))
    print('Attainment by two explicit blocks. All eighteen closed rods covered.')
if __name__=='__main__':
    equality_example()
    verify(Path(__file__).with_name("one-block.json"))

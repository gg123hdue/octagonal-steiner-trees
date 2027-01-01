"""Independent verifier for the 398-row unit exhaustion, Python 3.10+.

This program accepts no file inputs. It grows components by increasing
leaf count in cyclic child order, records root paths rather than turn
counters, and strips ears from the opposite end of a block. Arithmetic
uses two fractions for each scalar and two endpoint values for each
affine function. The force parameter also ranges from zero to one.
"""
from collections import namedtuple, defaultdict
from fractions import Fraction as Fr
from functools import cache
from itertools import product
if not __debug__:
    raise ValueError('assertions required')

class R(namedtuple('R','a b')):
    __slots__=()
    def __add__(x,y):return R(x.a+y.a,x.b+y.b)
    def __sub__(x,y):return R(x.a-y.a,x.b-y.b)
    def __neg__(x):return R(-x.a,-x.b)
    def __mul__(x,y):return R(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a)
    def __truediv__(x,y):
        p=x*R(y.a,-y.b)
        d=y.a**2-2*y.b**2
        return R(Fr(p.a,d),Fr(p.b,d))
    def __abs__(x):return -x if x<zero else x
    def sign(x):
        if x.a*x.b>=0:
            return int(x.a+x.b>0)-int(x.a+x.b<0)
        return (1 if x.a>0 else -1)*(1 if x.a*x.a>2*x.b*x.b else -1)
    def __lt__(x,y):return (x-y).sign()<0
    def __le__(x,y):return (x-y).sign()<=0
    def __gt__(x,y):return (x-y).sign()>0
    def __ge__(x,y):return (x-y).sign()>=0

def rat(a,b=1):return R(Fr(a,b),0)
zero,one,two,q,u,alpha=R(0,0),R(1,0),R(2,0),R(-1,1),R(0,Fr(1,2)),R(Fr(7,10),Fr(1,10))
class L(namedtuple('L','a b')):
    __slots__=()
    def __neg__(x):return L(-x.a,-x.b)
    def __add__(x,y):return L(x.a+y.a,x.b+y.b)
    def __sub__(x,y):return L(x.a-y.a,x.b-y.b)
    def __mul__(x,y):return L(x.a*y,x.b*y)
    def value(x,t):return (one-t)*x.a+t*x.b
def const(c):return L(c,c)
A=const(alpha)
origin=(0,0);null=(const(zero),)*2
def plus(x,y):return (x[0]+y[0],x[1]+y[1])
def minus(x,y):return (x[0]-y[0],x[1]-y[1])
def negative(x):return -x[0],-x[1]
def product2(x,y):return x*y[0],x*y[1]
def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def wedge(x,y):return x[0]*y[1]-x[1]*y[0]
def ccw(z):return (z[0]-z[1])*u,(z[1]+z[0])*u
def norm(z):return min(map(abs,z))*q+max(map(abs,z))
def join(t,p):return max(t[0],p[0]),min(t[1],p[1])
@cache
def allowed(x):
    a,b=x.a.sign(),x.b.sign()
    if min(a,b)>=0:return zero,one
    if max(a,b)<0:return one,zero
    root=x.a/(x.a-x.b)
    if a<0:return root,one
    return zero,root
def constrain(t,weak,strong=()):
    lo,hi=t
    for x in weak+strong:
        l,r=allowed(x)
        if l>lo:lo=l
        if r<hi:hi=r
        if lo>hi:return None
    for x in strong:
        if x==null[0] or (lo==hi and x.value(lo)<=zero):return None
    return (lo,hi)
ray=((one,zero),(-u,u),(zero,-one))
gradient=[(one,q)]
for _ in range(7):gradient.append(ccw(gradient[-1]))
def support():
    f={}
    for w in [q*q,q]:
        east=(one,w);south=(w+q-one,-one)
        northwest=negative(plus(east,south))
        for i,force in enumerate([east,northwest,south]):
            assert dot(force,ray[i])==one
            for sign in (1,-1):
                idx=(3*i+(4 if sign<0 else 0))%8
                f.setdefault(idx,[]).append(force if sign>0 else negative(force))
    return {i:tuple(L(x,y)for x,y in zip(*v))for i,v in f.items()}
F=support()
steps={(a,b)for a in (-1,0,1)for b in (-1,0,1)if max(abs(a),abs(b),abs(a+b))==1}
assert len(steps)==6

def basis(k,t):
    p=t*q*rat(1,4)
    a=(one-q*p,p)
    b=(rat(1,2)-(one+q)*p,one-q*rat(1,2)+(one-q)*p)
    for _ in range((-k)%8):a,b=ccw(a),ccw(b)
    return a,b

def turn(L,R):
    i=0
    while L[i]==R[i]:i+=1
    chain=tuple((a+4)%8 for a in L[i:][::-1])+R[i:]
    curve=[(x-y)%8 for x,y in zip(chain,chain[1:])]
    assert all(n in (1,2)for n in curve)
    return sum(curve)

def pressure(points,paths,mid,force_interval):
    n=len(points)
    def sector(i,j):return mid[minus(points[j],points[i])]
    d=[(path[-1]+4)%8 for path in paths]
    choices=[]
    for i in range(n-1):
        g=sector(i,i+1)
        r0=(2*d[i]-g)%16
        l1=(g+8-2*d[i+1])%16
        total=turn(paths[i],paths[i+1])*2
        if total<r0+l1 or (total-r0-l1)%16:return None
        choices.append([(v,total-v)for v in range(r0,total,16)])
    def remove(angles):
        degree=[None]*n
        for i in range(1,n-1):
            width=angles[i-1][1]+angles[i][0]
            g=sector(i,i+1)
            assert (g+width)%16==sector(i,i-1)
            degree[i]=sum((g+j)%16 in mid.values() for j in range(1,width+1))
        t=force_interval
        remain=list(range(n))
        demand=[F[x]for x in d]
        used={(i,i+1):const(zero)for i in range(n-1)}
        while True:
            assert degree[0] is None and degree[-1] is None
            if any(degree[i]==0 for i in remain):return None
            for k in range(len(remain)-2,0,-1):
                if degree[remain[k]]==1:break
            else:return t
            a,i,b=remain[k-1:k+2]
            if minus(points[a],points[b])not in steps:return None
            if wedge(minus(points[b],points[i]),minus(points[a],points[i]))!=1:return None
            u=gradient[sector(i,a)//2];v=gradient[sector(i,b)//2]
            x=wedge(demand[i],v)*(one/wedge(u,v))
            y=wedge(demand[i],u)*(one/wedge(v,u))
            left=used[a,i]+x
            right=used[i,b]+y
            t=constrain(t,(x,y,A-x,A-y,A*rat(i-a)-left,A*rat(b-i)-right))
            if t is None:return None
            used[a,b]=left+right
            demand[a]=plus(demand[a],product2(x,u))
            demand[b]=plus(demand[b],product2(y,v))
            for j in (a,b):
                if degree[j]is not None:degree[j]-=1
            del remain[k]
    result=[t for assignment in product(*choices)if (t:=remove(assignment))is not None]
    if not result:return None
    return min(x[0]for x in result),max(x[1]for x in result)

Part=namedtuple('Part','n J L p paths children domain force')
def model(edgepairs,leaves):
    b=(u*rat(1,2),(one+u)*rat(1,2))
    c=(-(one+two*u)*rat(1,4),rat(3,4))
    P=[plus(product2(rat(i),c),v)for i in range(3)for v in ((zero,zero),b)]
    J=[(zero,rat(1,2))]
    w=(-b[1]*rat(1,2),b[1]*rat(1,2))
    for x in [w,J[0],w]:J.append(plus(J[-1],x))
    edges=[(P[i],J[j])for i,j in enumerate((0,0,1,2,3,3))]+list(zip(J,J[1:]))
    assert len(edgepairs)==9 and sum((norm(minus(x,y))for x,y in edgepairs),zero)==alpha*rat(5)
    assert len(set(leaves))==6
    def bag(E):return {frozenset((x,y))for x,y in E}
    for a in leaves:
        for z in leaves:
            d=minus(z,a)
            if dot(d,d)!=dot(b,b):continue
            for sign in (one,-one):
                def move(x):
                    base=product2(dot(x,b)/dot(b,b),d)
                    perp=product2(sign*wedge(b,x)/dot(b,b),(-d[1],d[0]))
                    return plus(a,plus(base,perp))
                if set(map(move,P))!=set(leaves):continue
                if bag((move(p),move(q))for p,q in edges)!=bag(edgepairs):continue
                e=minus(move((one,zero)),a)
                assert dot(e,e)==one and norm(e)==one
                return
    raise AssertionError('unclassified tree')

def test(frame,boundary):
    ends=[basis(frame,t)for t in (zero,one)]
    @cache
    def locate(p):
        xy=[plus(product2(rat(p[0]),a),product2(rat(p[1]),b))for a,b in ends]
        return tuple(L(x,y)for x,y in zip(*xy))
    mid={}
    for p in steps:
        v=tuple(x.b for x in locate(p))
        assert norm(v)==one
        hits=[i for i,g in enumerate(gradient)if dot(g,v)==one]
        assert len(hits)==1
        mid[p]=2*hits[0]+1
    assert len(set(mid.values()))==6
    parts=defaultdict(list)
    for h in range(3):
        initial=(zero,zero if boundary else one)
        parts[1,h].append(Part(1,null,const(zero),(origin,),((),),None,initial,(zero,one)))
    size=2
    biggest=1
    count=3
    joins=closed=final=shifted=hits=0
    while size<=2*biggest:
        for h in range(3):
            i,j=(h+1)%3,(h+2)%3
            det=wedge(ray[i],ray[j])
            for a in range(1,size):
                for X,Y in product(parts[a,i],parts[size-a,j]):
                    geom=join(X.domain,Y.domain)
                    force=join(X.force,Y.force)
                    if geom[0]>geom[1] or force[0]>force[1]:continue
                    joins+=1
                    for step in steps:
                        offset=plus(minus(Y.p[0],X.p[-1]),step)
                        Jx=negative(X.J)
                        Jy=minus(locate(offset),Y.J)
                        D=minus(Jy,Jx)
                        x=wedge(D,ray[j])*(-one/det)
                        y=wedge(D,ray[i])*(-one/det)
                        cost=X.L+Y.L+x+y
                        t=constrain(geom,(A*rat(a)-X.L-x,A*rat(size-a)-Y.L-y,
                                              cost-A*rat(size-1)),(x,y,A*rat(size)-cost))
                        if t is None or (not boundary and t[1]==zero):continue
                        closed+=1
                        J=minus(Jx,product2(x,ray[i]))
                        assert J==minus(Jy,product2(y,ray[j]))
                        labels=tuple(map(negative,X.p))+tuple(minus(offset,z)for z in Y.p)
                        paths=tuple((3*c,)+tuple((a+4)%8 for a in path)
                                  for c,W in ((i,X),(j,Y))for path in W.paths)
                        u=force if boundary else pressure(labels,paths,mid,force)
                        if u is None:continue
                        parts[size,h].append(Part(size,J,cost,labels,paths,(X,Y,offset),t,u))
                        biggest=size
                        count+=1
        size+=1
    def reconstruct(X):
        if not X.children:return []
        L,R,offset=X.children
        E=[]
        for U,v in ((L,origin),(R,offset)):
            tr=locate(v)
            E.append((X.J,minus(tr,U.J)))
            E.extend((minus(tr,a),minus(tr,b))for a,b in reconstruct(U))
        return E
    for h in range(3):
        for n in range(2,biggest+1):
            for X,Y in product(parts[2,h],parts[n,h]):
                geom=join(X.domain,Y.domain)
                force=join(X.force,Y.force)
                if geom[0]>geom[1] or force[0]>force[1]:continue
                final+=1
                for first in steps:
                    offset=plus(first,plus(X.p[-1],Y.p[0]))
                    if minus(offset,plus(X.p[0],Y.p[-1]))not in steps:continue
                    shifted+=1
                    delta=minus(locate(offset),plus(X.J,Y.J))
                    z=dot(delta,ray[h])
                    col=wedge(delta,ray[h])
                    gap=A*rat(n+1)-X.L-Y.L-z
                    t=constrain(geom,(gap,col,-col,A*rat(2)-X.L-z,A*rat(n)-Y.L-z),(z,))
                    if t is None or (not boundary and t[1]==zero):continue
                    assert t[0]==t[1]==one and n==4 and gap.value(one)==zero
                    def end(v):return tuple(m.b for m in v)
                    tr=locate(offset)
                    edges=reconstruct(X)+[(X.J,minus(tr,Y.J))]
                    edges.extend((minus(tr,p),minus(tr,q))for p,q in reconstruct(Y))
                    leaves=[end(locate(p))for p in X.p]+[end(minus(tr,locate(p)))for p in Y.p]
                    model([(end(p),end(q))for p,q in edges],leaves)
                    hits+=1
    print(int(boundary),frame,count,biggest,joins,closed,final,shifted,hits,flush=True)
    return count,hits

if __name__=='__main__':
    print('boundary k rows largest pairs clipped final shifts models')
    results=[test(k,z)for z in (True,False)for k in range(4)]
    print('Independent totals',sum(a for a,b in results),sum(b for a,b in results))

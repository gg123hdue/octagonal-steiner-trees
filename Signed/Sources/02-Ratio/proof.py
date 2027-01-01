"""Exact unit-disk exclusion at alpha=(7+sqrt(2))/10, all cardinalities.

Standard Python 3.10+ with assertions enabled. No input certificates.
The credit recursion uses the ratio bound on each proper branch.
The rim translations, ear-pressure inequalities and rank filters use the
all-marked ratio reduction, including equality. See main.tex for assumptions.
"""
from collections import namedtuple
from functools import cache
from math import gcd
from itertools import product
if not __debug__:raise RuntimeError('Keep assertions enabled')

class Q:
    """(a + b sqrt(2))/d in primitive form, d positive."""
    __slots__='a','b','d'
    def __init__(self,a=0,b=0,d=1):
        assert d
        g=gcd(a,b,d)*(1 if d>0 else -1)
        self.a,self.b,self.d=a//g,b//g,d//g
    def __hash__(x):return hash((x.a,x.b,x.d))
    def __repr__(x):return f'{x.a}:{x.b}:{x.d}'
    def __eq__(x,y):return (x.a,x.b,x.d)==(y.a,y.b,y.d)
    def __neg__(x):return Q(-x.a,-x.b,x.d)
    def __add__(x,y):return Q(x.a*y.d+x.d*y.a,x.b*y.d+x.d*y.b,x.d*y.d)
    def __sub__(x,y):return Q(x.a*y.d-x.d*y.a,x.b*y.d-x.d*y.b,x.d*y.d)
    def __mul__(x,y):return Q(x.a*y.a+2*x.b*y.b,x.a*y.b+x.b*y.a,x.d*y.d)
    def __truediv__(x,y):
        return Q((x.a*y.a-2*x.b*y.b)*y.d,(x.b*y.a-x.a*y.b)*y.d,(y.a*y.a-2*y.b*y.b)*x.d)
    def __lt__(x,y):
        a=x.a*y.d-x.d*y.a;b=x.b*y.d-x.d*y.b
        if a>=0:return b<0 and a*a<2*b*b
        return b<=0 or a*a>2*b*b
    def __le__(x,y):return not y<x
    def __abs__(x):return -x if x<Z else x

Z,O,R,U=Q(),Q(1),Q(0,1),Q(0,1,2)
q=R-O
alpha=Q(7,1,10)
class Line(namedtuple('Line','p d')):
    def __call__(x,s):return x.p+x.d*s
    def __neg__(x):return Line(-x.p,-x.d)
    def __add__(x,y):return Line(x.p+y.p,x.d+y.d)
    def __sub__(x,y):return Line(x.p-y.p,x.d-y.d)
    def __mul__(x,y):return Line(x.p*y,x.d*y)

def const(x):return Line(x,Z)
H=const(Q(28,4))  # 40 alpha
ZERO=(0,0)
V=((O,Z),(-U,U),(Z,-O))
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):return x*y[0],x*y[1]
def rotate(p):return (p[0]+p[1])*U,(p[1]-p[0])*U
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def meet(a,b):return max(a[0],b[0]),min(a[1],b[1])

def clip(interval,weak=(),strong=()):
    """Safe closed superset. A strong inequality must hold somewhere."""
    lo,hi=interval
    for p,d in weak+strong:
        if d>Z:lo=max(lo,-p/d)
        elif d<Z:hi=min(hi,-p/d)
        elif p<Z:return None
        if hi<lo:return None
    for a in strong:
        if max(a(lo),a(hi))<=Z:return None
    return lo,hi

# Sector indices of the directed elementary sides before frame rotation.
SECTOR={(1,0):0,(0,1):1,(-1,1):2,(-1,0):4,(0,-1):5,(1,-1):6}
G=((O,q),(q,O),(-q,O),(-O,q),(-O,-q),(-q,-O),(q,-O),(O,-q))
BETA=const(alpha)
T0=(q*q,q)
def forces():
    t=Line(Z,O)
    x=(const(O),t)
    y=(t-const(Q(2,-1)),const(-O))
    z=sub((const(Z),const(Z)),add(x,y))
    positive={0:x,3:z,6:y}
    return {**positive,**{(k+4)%8:(-a,-b)for k,(a,b)in positive.items()}}
F=forces()

def pressure_one(k,z,dirs,interval,extra):
    """Eliminate certified interior ears, leaving the two ends free."""
    n=len(z)
    degree=[-1]*n
    for i in range(1,n-1):
        g=SECTOR[sub(z[i+1],z[i])]
        b=SECTOR[sub(z[i-1],z[i])]
        count=1+(dirs[i]-g+k-1)%8+(b-k-dirs[i])%8
        degree[i]=sum((g+j)%8 in SECTOR.values() for j in range(1,count+1))+6*extra[i]
    seq=list(range(n));demand=[F[d]for d in dirs]
    spent=[const(Z)]*n
    while True:
        for p,i in enumerate(seq):
            if degree[i]==0:return None
            if degree[i]==1:break
        else:return interval
        a,b=seq[p-1],seq[p+1]
        if sub(z[b],z[a]) not in SECTOR or cross(sub(z[i],z[a]),sub(z[b],z[a]))!=1:
            return None
        A=G[(SECTOR[sub(z[a],z[i])]-k)%8]
        B=G[(SECTOR[sub(z[b],z[i])]-k)%8]
        den=cross(A,B);assert den!=Z
        x=cross(demand[i],B)*(O/den)
        y=cross(demand[i],A)*(-O/den)
        left=spent[a]+x;right=spent[i]+y
        interval=clip(interval,(x,y,BETA-x,BETA-y,BETA*Q(i-a)-left,BETA*Q(b-i)-right))
        if interval is None:return None
        spent[a]=left+right
        demand[a]=add(demand[a],mul(x,A))
        demand[b]=add(demand[b],mul(y,B))
        if degree[a]>0:degree[a]-=1
        if degree[b]>0:degree[b]-=1
        seq.pop(p)


def pressure(k,z,dirs,turns,interval):
    n=len(z)
    wraps=[0]*(n-1)
    for i,u in enumerate(turns):
        g=SECTOR[sub(z[i+1],z[i])]-k
        turns0=1+(dirs[i]-g-1)%8+(g+4-dirs[i+1])%8
        assert u>=turns0 and (u-turns0)%8==0
        wraps[i]=(u-turns0)//8
    parts=[]
    for w in product(*(range(1+i) for i in wraps)):
        extra=[0]*n
        for i,m in enumerate(wraps):
            extra[i]+=w[i]
            extra[i+1]+=m-w[i]
        t=pressure_one(k,z,dirs,interval,extra)
        if t is not None:parts.append(t)
    if parts:return min(x for x,y in parts),max(y for x,y in parts)
    return None

# Row data. h is the missing color. J is the junction. C is its credit.
# I is the lattice parameter interval, T the force parameter interval.
# The turns at both ends include the path to the missing edge.
Row=namedtuple('Row','h J C I T z dirs turns left right children')

def edgeset(edges):
    return frozenset(frozenset(e) for e in edges)

def norm(p):
    x,y=sorted(map(abs,p))
    return y+q*x

def model():
    b=(Q(0,10),Q(20,10));c=(Q(-10,-10),Q(30))
    p=[add(mul(Q(j),c),d) for j in range(3) for d in ((Z,Z),b)]
    w=(Q(-10,-5),Q(10,5));u=(Z,Q(20))
    J=[u,add(u,w),add(add(u,u),w),mul(Q(2),add(u,w))]
    edges=[*zip(J,J[1:]),*zip(J,p[1:]),(J[0],p[0]),(J[-1],p[-1])]
    assert sum((norm(sub(a,b)) for a,b in edges),Z)==Q(5)*H.p
    for i in range(6):
        for j in range(i):
            d=norm(sub(p[i],p[j]))
            assert (d==Q(40) if i-j<=2 else d>Q(40))
    return edgeset(edges),min(p)

def check(s,X,Y,v,pos):
    """Reconstruct the two components and compare all edges to P6."""
    assert len(X.z)==2 and len(Y.z)==4 and s==(O,O)
    def val(J):return tuple(x(s[0]) for x in J)
    def component(W):
        if W.children is None:return []
        X,Y,v=W.children
        K=val(W.J)
        return reflected(X,ZERO,K)+reflected(Y,v,K)
    def reflected(W,v,K):
        c=val(pos(v))
        return [(sub(c,p),sub(c,q)) for p,q in component(W)]+[(K,sub(c,val(W.J)))]
    E=component(X)+reflected(Y,v,val(X.J))
    assert len(E)==9 and all(p!=q for p,q in E)
    L=[val(pos(z))for z in X.z]+[val(pos(sub(v,z)))for z in Y.z]
    M,p0=model()
    for flip in (False,True):
        for k in range(8):
            def image(p):
                x,y=p
                if flip:y=-y
                for _ in range(k):x,y=rotate((x,y))
                return x,y
            v0=sub(p0,min(map(image,L)))
            if edgeset((add(v0,image(p)),add(v0,image(q)))for p,q in E)==M:
                return
    raise AssertionError('Nonstandard survivor')

def run(k,zero):
    A=Line(Q(40),Q(-30,20)),Line(Z,Q(-10,10))
    B=Line(Q(20),Q(-20,10)),Line(Q(60,-20),Q(-40,30))
    for _ in range(k):A,B=rotate(A),rotate(B)
    @cache
    def pos(z):
        return tuple(a*Q(z[0])+b*Q(z[1]) for a,b in zip(A,B))
    initial=(Z,Z)if zero else(Z,O)
    rows=[Row(c,pos(ZERO),H,initial,T0,(ZERO,),(3*c,),(),0,0,None)for c in range(3)]
    paired=accepted=angular=rejected=0
    for j,_ in enumerate(rows):
        for i in range(j):
            X,Y=rows[i],rows[j]
            if X.h==Y.h:continue
            if X.h>Y.h:X,Y=Y,X
            subI=meet(X.I,Y.I);subT=meet(X.T,Y.T)
            if subI[0]>subI[1] or subT[0]>subT[1]:continue
            paired+=1;h=3-X.h-Y.h
            L,M=(Y,X)if h==1 else(X,Y)
            turn=L.right+M.left+1+(h==1)
            dirs=tuple((u+4)%8 for u in L.dirs+M.dirs)
            turns=L.turns+(turn,)+M.turns
            # Neighboring rim leaves force just six translations.
            for step,g in SECTOR.items():
                if h==1:v=sub(sub(Y.z[-1],X.z[0]),step)
                else:v=add(sub(Y.z[0],X.z[-1]),step)
                a,b=sub(sub(Y.J,X.J),pos(v))
                x,y=((-a*R,a+b),(a,b),(a+b,-b*R))[h]
                u,w=X.C-x,Y.C-y
                t=clip(subI,(H-u-w,u,w),(x,y,u+w))
                if t is None or (not zero and t[1]==Z):continue
                accepted+=1
                if not zero:
                    left=(L.dirs[-1]+4)%8;right=(M.dirs[0]+4)%8
                    g=(g-k)%8
                    gap=1+(left-g-1)%8+(g+4-right)%8
                    if turn<gap or (turn-gap)%8:
                        angular+=1;continue
                U1=tuple(sub(ZERO,p)for p in X.z)
                U2=tuple(sub(v,p)for p in Y.z)
                z=U2+U1 if h==1 else U1+U2
                assert sub(z[len(L.z)],z[len(L.z)-1])==step
                J=sub(sub(pos(ZERO),X.J),mul(x,V[X.h]))
                assert add(J,mul(y,V[Y.h]))==sub(pos(v),Y.J)
                t0=subT
                if not zero:
                    t0=pressure(k,z,dirs,turns,subT)
                    if t0 is None:
                        rejected+=1;continue
                rows.append(Row(h,J,u+w,t,t0,z,dirs,turns,L.left+1+(h==2),M.right+1+(h==0),(X,Y,v)))
    assert len(rows)==3+accepted-angular-rejected
    final=translated=hits=0
    for X in rows:
        if len(X.z)!=2:continue
        for Y in rows:
            if Y.h!=X.h or len(Y.z)<2:continue
            t=meet(X.I,Y.I);h=meet(X.T,Y.T)
            if t[0]>t[1] or h[0]>h[1]:continue
            final+=1
            for step in SECTOR:
                v=add(step,add(X.z[-1],Y.z[0]))
                if sub(X.z[0],sub(v,Y.z[-1])) not in SECTOR:continue
                translated+=1
                a,b=sub(pos(v),add(X.J,Y.J))
                z,col=((a,b),(b*R,a+b),(-b,a))[X.h]
                gap=X.C+Y.C-H-z
                s=clip(t,(col,-col,gap,X.C-z,Y.C-z),(z,))
                if s is not None and (zero or s[1]>Z):
                    assert s[0]==s[1] and gap(s[0])==Z
                    check(s,X,Y,v,pos)
                    hits+=1
                    print('P6',k,rows.index(X),rows.index(Y),v,'s=1')
    line=(len(rows),max(len(x.z)for x in rows),paired,accepted,angular,rejected,final,translated,hits)
    print('zero'if zero else 'generic',k,*line,flush=True)
    return line
if __name__=='__main__':
    print('case k rows largest pairs clipped angle pressure final translations P6')
    runs=[run(k,z) for z in (True,False)for k in range(4)]
    print('PASS',sum(x[0]for x in runs),'rows',sum(x[-1] for x in runs),'strip joins')

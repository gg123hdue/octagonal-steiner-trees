"""Exact closure for unit disks in all orders.

No solver, floating point, incoming certificates, system state or size cutoffs.
A row is anchored by its first leaf. Children are taken in counterclockwise
order after the missing edge. Ears are peeled from the right.
"""
from typing import NamedTuple
from functools import cache
from itertools import product
from collections import Counter, defaultdict

if not __debug__:
    raise RuntimeError("This checker requires assertions")

# Quadratic integer a+b*r, r = positive square root of 2.
def mul(u, v):
    a,b=u
    c,d=v
    return a*c+2*b*d, a*d+b*c

def sign(u):
    a,b=u
    if not b or b*b*2 < a*a:
        return int(a>0)-int(a<0)
    assert 2*b*b!=a*a
    return 1 if b>0 else -1

# Affine forms on either the shape parameter s or the force parameter t.
O=(0,0,0,0)
ONE=(1,0,0,0)
ARG=(0,0,1,0)
H=(28,4,0,0)   # 40 times the proposed sharp ratio
def plus(f,g):
    return f[0]+g[0],f[1]+g[1],f[2]+g[2],f[3]+g[3]

def diff(f,g):
    return f[0]-g[0],f[1]-g[1],f[2]-g[2],f[3]-g[3]

def scale(f,k):
    return f[0]*k,f[1]*k,f[2]*k,f[3]*k

def times(f,z):
    return mul(f[:2],z)+mul(f[2:],z)

def neg(f):
    return -f[0],-f[1],-f[2],-f[3]

# An endpoint is a form of positive slope, standing for its zero.
def at(f,x):
    a,b=mul(f[:2],x[2:])
    c,d=mul(f[2:],x[:2])
    return sign((a-c,b-d))

def meet(D,E):
    lo,hi=D
    a,b=E
    if at(lo,a)>0: lo=a
    if at(hi,b)<0: hi=b
    if at(lo,hi)>=0: return lo,hi

def cut(D,rows,strict=()):
    lo,hi=D
    for f in rows+strict:
        s=sign(f[2:])
        if s>0:
            if at(f,lo)<0: lo=f
        elif s<0:
            if at(f,hi)<0: hi=neg(f)
        elif sign(f[:2])<0:
            return
    if at(lo,hi)<0:return
    if any(at(f,lo)<=0 and at(f,hi)<=0 for f in strict):return
    return lo,hi

# Coordinates use the scale 40 from the paper.
P0=(O,O)
def add(P,Q):
    return plus(P[0],Q[0]),plus(P[1],Q[1])
def sub(P,Q):
    return diff(P[0],Q[0]),diff(P[1],Q[1])
def mult(P,q):
    return scale(P[0],q),scale(P[1],q)
def act(f,v):
    return times(f,v[0]),times(f,v[1])
def cross(P,g):
    return diff(times(P[0],g[1]),times(P[1],g[0]))
def det(P,v):
    return diff(scale(P[0],v[1]),scale(P[1],v[0]))
def rotate(P):
    def halfroot(f):
        assert f[0]%2==f[2]%2==0
        return f[1],f[0]//2,f[3],f[2]//2
    return halfroot(plus(*P)),halfroot(diff(P[1],P[0]))
V=[(1,0),(-1,1),(0,-1)]
E=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def minus(A,B):
    return A[0]-B[0],A[1]-B[1]
def join(A,B):
    return A[0]+B[0],A[1]+B[1]
def axis_distance(x,c):
    return times(x,(0,1)) if c==1 else x

# Sector j has normal G[j]. S gives sectors of directed lattice edges.
I=(1,0)
Q=(-1,1)
def rev(v):
    return (-v[0],-v[1])
G=[(I,Q),(Q,I),(rev(Q),I),(rev(I),Q),
   (rev(I),rev(Q)),(rev(Q),rev(I)),(Q,rev(I)),(I,rev(Q))]
S=[0,1,2,4,5,6]
# All demands and loads are multiplied by 40.
f0=(scale(ONE,40),scale(ARG,40))
f2=(scale((-2,1,1,0),40),scale(ONE,-40))
f1=sub(P0,add(f0,f2))
F={0:f0,3:f1,6:f2}
F.update({(j+4)%8:sub(P0,v) for j,v in F.items()})

def divide(f,a,b):
    # The sign of a nonzero determinant is immaterial.
    d=a*a-2*b*b
    assert d
    p=times(f,(a,-b))
    q=tuple(x//d for x in p)
    assert times(q,(a,b))==f
    return q

def solve(P,A,B):
    a,b=mul(A[0],B[1])
    c,d=mul(A[1],B[0])
    x=divide(cross(P,B),a-c,b-d)
    y=divide(neg(cross(P,A)),a-c,b-d)
    assert add(act(x,A),act(y,B))==P
    return x,y

# A component remembers only the last leaf, the lattice-step word, inward
# directions and corner turns. The first leaf has lattice position (0,0).
class Rim(NamedTuple):
    end: tuple
    dirs: tuple
    sides: tuple
    turns: tuple
    entry: int
    exit: int
def reflection(w,N):
    return tuple((j+N//2)%N for j in w)
def corner(i,j):
    return 4-((3*j-3*i)%8)
def combine(L,R,h,j,v):
    i,k=(h+1)%3,(h+2)%3
    return Rim(minus(v,R.end),
               reflection(L.dirs+R.dirs,8),
               reflection(L.sides,6)+(j,)+reflection(R.sides,6),
               L.turns+(L.exit+corner(i,k)+R.entry,)+R.turns,
               L.entry+corner(h,i), R.exit+corner(k,h))

def peel(sector, A, counts, T):
    n=len(A.dirs)
    # Directed side after original vertex i, rank endpoints of residual
    # subchains, demands and remaining number of incident triangles.
    active=list(range(n))
    step=list(A.sides)
    load=[F[u] for u in A.dirs]
    weight=[O]*n
    while True:
        if 0 in counts[1:-1]:return
        pick=next((j for j in range(len(active)-2,0,-1) if counts[j]==1),None)
        if pick is None: return T
        j=pick
        a,b,c=active[j-1:j+2]
        h=step[a]
        # Two successive sides of a positive elementary triangle.
        if step[b]!=(h+2)%6:return
        g=G[(sector[h]+4)%8]
        w=G[sector[step[b]]]
        x,y=solve(load[b],g,w)
        U,V=plus(weight[a],x),plus(weight[b],y)
        T=cut(T,(x,y,diff(H,x),diff(H,y),
                 diff(scale(H,b-a),U),diff(scale(H,c-b),V)))
        if T is None:return
        load[a]=add(load[a],act(x,g))
        load[c]=add(load[c],act(y,w))
        weight[a]=plus(U,V)
        step[a]=(h+1)%6
        counts[j-1]-=1
        counts[j+1]-=1
        del counts[j],active[j]

walk_stats=Counter()
def forces(k,A,T):
    sector=[(v-k)%8 for v in S]
    n=len(A.dirs)
    mass=[0]*n
    laps=[]
    # Split integral complete turns between the two endpoints.
    for i,j in enumerate(A.sides):
        g=sector[j]
        L=(A.dirs[i]-g-1)%8
        R=(g+4-A.dirs[i+1])%8
        remaining=A.turns[i]-1-L-R
        if remaining<0 or remaining%8:return
        laps.append(remaining//8)
        mass[i]+=L
        mass[i+1]+=R
    base=[-1]*n
    for i in range(1,n-1):
        v=sector[A.sides[i]]
        base[i]=sum((v+t)%8 in sector for t in range(1,mass[i]+2))
    result=None
    walk_stats[sum(laps)]+=1
    for put in product(*(range(v+1) for v in laps)):
        a=base[:]
        for i,j in enumerate(put):
            a[i]+=6*j
            a[i+1]+=6*(laps[i]-j)
        d=peel(sector,A,a,T)
        if d is None: continue
        if result is None: result=d
        else:
            lo,hi=result
            result=(d[0] if at(lo,d[0])<0 else lo,
                    d[1] if at(hi,d[1])>0 else hi)
    return result

class Item(NamedTuple):
    color: int
    root: tuple
    cap: tuple
    shape: tuple
    force: tuple
    rim: Rim
    origin: tuple
def seed(color,zero):
    t=((-3,2,1,0),(1,-1,1,0))
    s=(ARG,ARG if zero else diff(ARG,ONE))
    return Item(color,P0,H,s,t,Rim((0,0),(3*color,),(),(),0,0),())

def lattice(k):
    A=((40,0,-30,20),(0,0,-10,10))
    B=((20,0,-20,10),(60,-20,-40,30))
    for _ in range(k):
        A,B=rotate(A),rotate(B)
    @cache
    def pos(w):
        return add(mult(A,w[0]),mult(B,w[1]))
    return pos

def branch_data(P,Q,h):
    i,j=(h+1)%3,(h+2)%3
    assert P.color==i and Q.color==j
    D=meet(P.shape,Q.shape)
    T=meet(P.force,Q.force)
    if not (D and T):return
    return D,T,sub(Q.root,P.root)

def merge(k,zero,pos,P,Q,base,edge):
    # Both children are reflected through the origin. Their colors
    # determine which lattice point receives the next leaf.
    i,j=P.color,Q.color
    h=3-i-j
    D,T,K=base
    v=minus(E[edge],P.rim.end)
    e=sub(K,pos(v))
    a,b=det(e,V[j]),det(e,V[i])
    x,y=axis_distance(a,i),axis_distance(b,j)
    u,w=diff(P.cap,x),diff(Q.cap,y)
    cap=plus(u,w)
    d=cut(D,(u,w,diff(H,cap)),(x,y,cap))
    if d is None or (not zero and at(ARG,d[1])<=0):return
    rim=combine(P.rim,Q.rim,h,edge,v)
    t=T if zero else forces(k,rim,T)
    if t is None:return
    X=sub(sub(P0,P.root),tuple(scale(a,m) for m in V[i]))
    Y=sub(sub(pos(v),Q.root),tuple(scale(b,m) for m in V[j]))
    assert X==Y
    return h,X,cap,d,t,rim,v

def close(k,zero):
    pos=lattice(k)
    rows=[seed(i,zero) for i in range(3)]
    by_size=defaultdict(list)
    for i in range(3):
        by_size[i,1].append(i)
    pairs=0
    target=2
    largest=1
    # A missing size by itself is not a stopping condition.
    while target<=2*largest:
        for h in range(3):
            for n in range(1,target):
                for i in by_size[(h+1)%3,n]:
                    P=rows[i]
                    for j in by_size[(h+2)%3,target-n]:
                        Q=rows[j]
                        info=branch_data(P,Q,h)
                        if info is None:continue
                        pairs+=1
                        for e in range(6):
                            row=merge(k,zero,pos,P,Q,info,e)
                            if row is None:continue
                            by_size[h,target].append(len(rows))
                            rows.append(Item(*row[:-1],(i,j,e,row[-1])))
                            largest=target
        target+=1
    return rows,pairs,largest

def finish(k,zero,rows):
    pos=lattice(k)
    hits=[]
    count=joins=0
    for i,P in enumerate(rows):
        if len(P.rim.dirs)!=2:continue
        h=P.color
        for j,Q in enumerate(rows):
            if Q.color!=h or not Q.origin:continue
            D=meet(P.shape,Q.shape)
            if D is None or meet(P.force,Q.force) is None:continue
            count+=1
            for side in E:
                v=join(P.rim.end,side)
                if minus(Q.rim.end,v) not in E:continue
                joins+=1
                M=sub(sub(pos(v),P.root),Q.root)
                a=det(M,V[(h+1)%3])
                c=det(M,V[h])
                z=axis_distance(a,h)
                gap=diff(diff(plus(P.cap,Q.cap),H),z)
                result=cut(D,(c,neg(c),diff(P.cap,z),diff(Q.cap,z),gap),(z,))
                if result is None or (not zero and at(ARG,result[1])<=0):continue
                # Both endpoints are 1. All constraints are exact.
                assert not zero and at(diff(ARG,ONE),result[0])==at(diff(ARG,ONE),result[1])==0
                assert at(gap,result[1])==0
                assert len(Q.rim.dirs)==4
                hits.append((i,j,v))
    return hits,count,joins

def value(P):
    return tuple((a+c,b+d) for a,b,c,d in P)

def compare_edges(k,rows,i,j,v):
    pos=lattice(k)
    def get(i,sgn,shift):
        w=rows[i]
        here=add(mult(w.root,sgn),pos(shift))
        if not w.origin:return here,[],[here]
        left,right,_,v=w.origin
        a,g,L=get(left,-sgn,shift)
        b,h,R=get(right,-sgn,join(shift,(sgn*v[0],sgn*v[1])))
        return here,g+h+[(here,a),(here,b)],L+R
    x,A,L=get(i,1,(0,0))
    y,B,R=get(j,-1,v)
    edges={(value(a),value(b)) for a,b in A+B+[(x,y)]}
    terminals={value(u) for u in L+R}
    assert len(edges)==9 and len(terminals)==6
    # Match the nine edges as an unrooted tree by the 16 isometries
    # and an independent choice of image for the first model terminal.
    def pt(x=0,y=0,u=0,v=0):
        return ((x,y,0,0),(u,v,0,0))
    def from_vec(u):
        return pt(*u[0],*u[1])
    b=pt(0,10,20,10)
    c=pt(-10,-10,30,0)
    marks=[add(mult(c,t//2),mult(b,t%2)) for t in range(6)]
    a,w=pt(0,0,20,0),pt(-10,-5,10,5)
    branch=[a,add(a,w),add(mult(a,2),w),mult(add(a,w),2)]
    want=list(zip(branch,branch[1:]))+list(zip(marks[1:5],branch))
    want.extend([(marks[0],branch[0]),(marks[5],branch[3])])
    matched={frozenset(e) for e in edges}
    for reflect in (False,True):
        for _ in range(8):
            for u in terminals:
                def map_to_model(x):
                    if reflect:x=(x[0],neg(x[1]))
                    return value(add(from_vec(u),x))
                if {map_to_model(x)for x in marks}!=terminals:continue
                if {frozenset([map_to_model(a),map_to_model(b)])for a,b in want}==matched:
                    return True
            marks=list(map(rotate,marks))
            want=[(rotate(a),rotate(b))for a,b in want]
    raise AssertionError("nonmodel survivor")

EXPECTED=[
    (9,10,26,5,22,0),(3,1,3,0,0,0),(9,10,26,5,22,0),(6,2,12,3,18,0),
    (16,7,73,9,38,0),(3,1,3,0,0,0),(50,14,471,36,112,1),(302,29,8700,295,814,1)]
def main():
    print("s k rows max pairs final translations survivors")
    for key,want in enumerate(EXPECTED):
        k,zero=key%4,key<4
        rows,pairs,largest=close(k,zero)
        hits,count,joins=finish(k,zero,rows)
        result=len(rows),largest,pairs,count,joins,len(hits)
        print('zero' if zero else 'positive',k,*result,flush=True)
        assert result==want,(result,want)
        for i,j,v in hits:
            assert compare_edges(k,rows,i,j,v)
            print("verified nine edges",k,i,j,v)
    print('extra turns',sorted(walk_stats.items()))
    print('PASS unrestricted closure and both six-point models')
if __name__=='__main__':main()

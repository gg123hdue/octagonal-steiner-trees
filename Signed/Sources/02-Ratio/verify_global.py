"""Independent exact audits for equality, rigidity and pressure identities.

No manuscript package or other checks are imported. Python 3.10+,
run with assertions enabled. The finite tests below supplement the
geometric arguments and do not certify the unbounded disk reduction.
"""
from dataclasses import dataclass
from functools import total_ordering
from itertools import chain, combinations, product, permutations
from math import gcd

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")


@total_ordering
@dataclass(frozen=True, slots=True)
class F:
    a: int=0
    b: int=0
    d: int=1

    def __post_init__(self):
        assert self.d!=0
        k=gcd(self.a,self.b,self.d)*(1 if self.d>0 else -1)
        if k!=1:
            for t in ('a','b','d'):
                object.__setattr__(self,t,getattr(self,t)//k)
    def __eq__(self,v):
        if isinstance(v,int):
            return self.b==0 and self.d==1 and self.a==v
        if not isinstance(v,F):return NotImplemented
        return (self.a,self.b,self.d)==(v.a,v.b,v.d)
    def __hash__(self):
        return hash(self.a) if not self.b and self.d==1 else hash((self.a,self.b,self.d))
    def __lt__(self,v):
        if isinstance(v,int):
            a,b=self.a-v*self.d,self.b
        else:
            a,b=self.a*v.d-v.a*self.d,self.b*v.d-v.b*self.d
        if a>=0 and b>=0:return False
        if a<=0 and b<=0:return True
        return a<0 if a*a>2*b*b else b<0
    def __add__(s,t):
        if isinstance(t,int):return F(s.a+t*s.d,s.b,s.d)
        return F(s.a*t.d+s.d*t.a,s.b*t.d+s.d*t.b,s.d*t.d)
    __radd__=__add__
    def __neg__(s):return F(-s.a,-s.b,s.d)
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return t+(-s)
    def __abs__(s):return s if s>=0 else -s
    def __mul__(s,t):
        if isinstance(t,int):return F(s.a*t,s.b*t,s.d)
        return F(s.a*t.a+2*s.b*t.b,s.b*t.a+s.a*t.b,s.d*t.d)
    __rmul__=__mul__
    def __truediv__(s,t):
        if isinstance(t,int):return F(s.a,s.b,s.d*t)
        return s*F(t.a*t.d,-t.b*t.d,t.a*t.a-2*t.b*t.b)
    def __rtruediv__(s,t):return F(t)/s
    def __pow__(s,n):
        assert isinstance(n,int) and n>=0
        x=F(1)
        for _ in range(n):x*=s
        return x
    def __repr__(s):
        return f"({s.a}{s.b:+d}r)/{s.d}"


r=F(0,1)
u=r/2
tau=r-F(1)/2
theta=2-r
alpha=(7+r)/10
q=r-1
o=(F(),F())
one=F(1)
def plus(v,w):return v[0]+w[0],v[1]+w[1]
def minus(v,w):return v[0]-w[0],v[1]-w[1]
def dot(v,w):return v[0]*w[0]+v[1]*w[1]
def scale(s,v):return s*v[0],s*v[1]
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def R(v):return u*(v[0]-v[1]),u*(v[0]+v[1])
def flip(v):return v[0],-v[1]
def dihedral(v,j):
    if j>=8:v=flip(v)
    for _ in range(j%8):v=R(v)
    return v
def oldnorm(v):
    a,b=sorted(map(abs,v))
    return b+q*a

b=(r/4,(2+r)/4)
c=(-(1+r)/4,F(3)/4)
G=[dihedral((one,F()),j)for j in range(8)]
oldG=[dihedral((one,q),j)for j in range(8)]
base=tuple(plus(scale(i//2,c),scale(i%2,b))for i in range(6))
JO=(F(),one/2);w=(-(2+r)/8,(2+r)/8)
junctions=[JO,plus(JO,w),plus(scale(2,JO),w),scale(2,plus(JO,w))]


def neg(z):return scale(-1,z)
def norm(z):return oldnorm(z)
def dual(z):return max(dot(z,v)for v in G)
def normal(z):
    y,=(g for g in oldG if dot(g,z)==norm(z))
    return y
def unit(z):return scale(1/norm(z),z)
def inward(i):return unit(minus(junctions[max(0,min(i-1,3))],base[i]))
def tied(i):return [j for j in range(6)if norm(minus(base[j],base[i]))==1]
def pressures(a):
    A=(a,one)
    B=((one-a)/2-r,(a-one)/2)
    return A,B,neg(B),B,neg(B),neg(A)
def vecsum(vs):
    v=o
    for w in vs:v=plus(v,w)
    return v


contacts=[(i,j)for i in range(6)for j in tied(i)if j>i]
assert contacts==[(i,j)for i,j in combinations(range(6),2)if j-i<=2]
assert set(norm(minus(x,y))for x,y in combinations(base,2))=={1,1+u,2*r-1,2,2+u}
edges=[(6,7),(7,8),(8,9),(0,6),(1,6),(2,7),(3,8),(4,9),(5,9)]
V=base+tuple(junctions)
assert [norm(minus(V[i],V[j]))for i,j in edges]==[(1+r)/4,one/2,(1+r)/4,one/2,one/2,one/4,one/4,one/2,one/2]
hull=[base[i]for i in [0,1,5,4]]
assert all(det(minus(hull[(i+1)%4],hull[i]),minus(x,hull[i]))>0 for x in junctions for i in range(4))
assert all(norm(minus(x,y))==norm(minus(y,x))for x,y in combinations(V,2))
assert all(norm(g)==1 and dot(g,g)==1 for g in G)
assert all(dual(g)==1 for g in oldG)
assert len({tuple(dihedral(g,j)for g in G)for j in range(16)})==16
assert [G.index(inward(i))for i in range(6)]==[2,5,1,5,1,6]
assert [i for i in range(6)if len(tied(i))==2]==[0,5]
assert [p for p in permutations(range(6))
        if all({p[j]for j in tied(i)}==set(tied(p[i]))for i in range(6))
        ]==[tuple(range(6)),tuple(reversed(range(6)))]
# Compass support intervals, checked independently on each directed segment.
def support_list(a):
    leaf=pressures(a)
    spine=[vecsum(leaf[:k])for k in [2,3,4]]
    return spine+list(leaf)
bounds=[]
for (i,j),z,z1 in zip(edges,support_list(F()),support_list(one)):
    arm=minus(V[j],V[i])
    assert dot(z,arm)==dot(z1,arm)==norm(arm)
    assert dual(z)==1
    for g in G:
        if dot(g,z)!=dot(g,z1):
            bounds.append((dot(g,z1)>dot(g,z),(1-dot(g,z))/dot(g,minus(z1,z))))
assert min(t for flag,t in bounds if flag)==q*q
assert max(t for flag,t in bounds if not flag)==-q*q
assert all(sum(dot(g,z)==1 for g in G)==1 for z in support_list(F()))

# Split-sector comparison: normalize one common signed triple to N,SW,SE.
# All 16 frame choices are tried, retaining the common pair of triples.
directions={(2,5,7),(1,3,6)}
def triple(j,s):
    return tuple(sorted(G.index(dihedral(G[z],j))for z in s))
ok=[j for j in range(16)if {triple(j,s)for s in directions}==directions]
assert ok==[0,4,8,12]
def wedges(arm,contacts,target):
    return [v for v in contacts if det(arm,v)>0 and det(v,target)>0]
def records(ids):
    for i,j in product(range(6),ids):
        yield dihedral(inward(i),j),dihedral(pressures(F())[i],j),[
                dihedral(minus(base[k],base[i]),j)for k in tied(i)]
split=0
for (v,_,C),(w,_,J) in permutations(records(ok),2):
    if G.index(v)not in [2,5,7]or G.index(w)not in [2,5,7]or det(v,w)<=0:continue
    best=min(norm(minus(x,y))for x in wedges(v,C,w)for y in wedges(v,J,w))
    assert best in [0,(1+q*q)/4,u]and best<1
    split+=1
assert split
# Network support at a shared site. Discard pairs ruled out at equal or
# unequal scales by the common necessary condition on contacts.
survive=[]
for (v,f,C),(w,g,J) in combinations(records(range(16)),2):
    if min(norm(minus(x,y))for x in C for y in J)<1:continue
    assert dot(v,w)<=-u
    z=dual(plus(f,g))
    assert z<=u<1
    survive.append(z)
assert survive
print("Model, pressure interval, split sectors, joint supports:",split,len(survive),max(survive))


# Exact period-two lattice proof of network multiplicity.
def I(x,y):return frozenset((x+i,y+j)for i in [0,1]for j in range(3))
def J(x,y):return frozenset((x+i-j,y+j)for i in [0,1]for j in range(3))
def T(B):return frozenset((x+y+2,4-y)for x,y in B)
A=I(0,2); B=I(1,0); C=J(5,2); E=J(6,0); L=I(2,2); H=J(3,2)
assert T(A)==E and T(B)==C and abs(det(b,c))>one/2
P=A|B|C|E|L
assert P==A|B|C|E|H and len(P)==26
for family in [[A,B,L,C,E],[B,A,H,E,C]]:
    assert all(len(x&y)==(j==i+1)for i,x in enumerate(family)for j,y in enumerate(family)if j>i)
residues=[[0,1,2,6,7],[0,1,2,5,6,7],list(range(8)),list(range(6)),list(range(5))]
assert all(set(row)=={x%8 for x,k in P|T(P)if k==j}for j,row in enumerate(residues))
def lattice_blocks(site):
    i,j=site
    for x,y,builder in product(range(i-1,i+3),range(j-2,j+1),[I,J]):
        Q=builder(x,y)
        if site in Q and all(0<=z<=4 and x%8 in residues[z]for x,z in Q):
            yield Q
assert set(lattice_blocks((0,3)))=={A,I(0,1)}
assert set(lattice_blocks((2,1)))=={B,I(1,1)}
assert set(lattice_blocks((3,2)))=={L,H,J(2,2),I(3,2)}
assert [(x,y)for x in lattice_blocks((0,3))for y in lattice_blocks((2,1))if len(x&y)<=1]==[(A,B)]
assert {z for z in lattice_blocks((3,2))if len(z&A)<=1 and len(z&C)<=1}=={L,H}
assert len(L&H)>1
print("Multiplicity lattice and periodic forced blocks verified.")


# Solve the ten affine equations directly in the local model.
def matrix_solution(rows):
    n=len(rows[0])-1
    A=[row.copy()for row in rows]
    for i in range(n):
        j=next(k for k in range(i,len(A))if A[k][i]!=0)
        A[i],A[j]=A[j],A[i]
        line=[w/A[i][i]for w in A[i]]
        A[i]=line
        for k,row in enumerate(A):
            if k==i:continue
            A[k]=[v-row[i]*u for u,v in zip(line,row)]
    assert all(all(v==0 for v in row)for row in A[n:])
    return [A[i][-1]for i in range(n)]


def solve_block(ext):
    assert len(ext)==6 and vecsum(ext)==o
    equations=[]
    for i in range(6):
        rhs=minus(pressures(F())[i],ext[i])
        lin=minus(pressures(F())[i],pressures(one)[i])
        dirs=[normal(minus(base[k],base[j]))for j,k in contacts]
        cols=[scale(int(i==j)-int(i==k),d)for (j,k),d in zip(contacts,dirs)]
        equations += [list(row)for row in zip(*cols,lin,rhs)]
    data=matrix_solution(equations)
    return data[:-1],data[-1]


y0,a0=solve_block([o]*6)
assert a0==0 and sum(y0)==5*alpha
assert [20*x for x in y0]==[10,10,5+5*r,5,10,5,5+5*r,10,10]
db=(one,-q);dc=(u,1-u)
vels=[plus(scale(i%2,db),scale(i//2,dc))for i in range(6)]
assert all(dot(normal(minus(base[i],base[j])),minus(vels[i],vels[j]))==0 for i,j in contacts)
assert all(sum(dot(v,f)for v,f in zip(vels,pressures(a)))==-(2+r)*a for a in [F(),one])
# Read both ears at 5 and 4 algebraically. The displayed formulas are
# affine, so two evaluations test all coefficients.
def erase(i,k,j,demands):
    g=normal(minus(base[k],base[i]))
    h=normal(minus(base[j],base[i]))
    a=det(demands[i],h)/det(g,h)
    d=det(g,demands[i])/det(g,h)
    demands[k]=plus(demands[k],scale(a,g))
    demands[j]=plus(demands[j],scale(d,h))
    return 40*a,40*d


for sigma,t in product([1,-1],[F(),one,q*q,q,one/5,F(9)/5-r,1-u]):
    a=sigma*r*(t-1+u)
    forces=list(pressures(a))
    L1,L2=erase(5,4,3,forces)
    X,Y=erase(4,2,3,forces) # physical contacts 42 and 43, respectively
    Z=80*alpha-L1-L2-Y
    assert {L1,L2}=={(40+20*r)*t,40-(40+20*r)*t}
    if sigma==1:
        assert (X,Y,Z)==(-10*r+(40+30*r)*t,(20+10*r)*(1-t),(20+10*r)*t-4-2*r)
    else:
        # K=7 reverses the order of the remaining neighbours.
        assert (Y,X,Z)==(10*r+(20+10*r)*t,20+10*r-(40+30*r)*t,16-2*r-(20+10*r)*t)
    if q*q<=t<=q:
        assert all(0<=v<=40*alpha for v in [L1,L2,X,Y])
        assert (Z>=0)==(t>=one/5 if sigma==1 else t<=F(9)/5-r)
# Interiority and explicit laws, by solving subset assignments on the nine edges.
def internal_weight(U,weights):
    return sum(w for (i,j),w in weights.items()if i in U and j in U)


small_graph=dict(zip(contacts,y0))
assert [20*max(internal_weight(U,small_graph)for U in combinations(range(6),k))
        for k in [2,3,4,5]]==[5+5*r,25+5*r,40+5*r,50+10*r]
def tree(row,m):
    if len(row)!=m-1:return False
    seen={0}
    for _ in range(m):
        for i,j in row:
            if i in seen or j in seen:seen.update([i,j])
    return len(seen)==m
def choices(masses):
    pools={}
    for j in range(len(masses)+1):
        for S in combinations(range(len(masses)),j):
            pools.setdefault(sum((masses[i]for i in S),F()),[]).append(S)
    return pools


d=2+r;h=3-r
atoms=[2*h,h,2*d-h,d,d]
pool=choices(atoms)
laws=set()
for sets in product(*(pool[20*y]for y in y0)):
    rows=[frozenset(edge for edge,S in zip(contacts,sets)if i in S)for i in range(5)]
    if all(tree(row,6)for row in rows):
        laws.add(frozenset(zip(atoms,rows)))
assert len(laws)==4
print("Ear intervals, six-force equations and four five-atom laws verified.")


# Solve the two blocks in their own frames by routing the two external forces.
def phi(v):return u*(v[0]-v[1]),-u*(v[0]+v[1])
labels=[tuple(range(6)),(2,6,7,8,9,10)]
pts=[minus(v,c)for v in base]+[phi(v)for v in base[1:]]
assert pts[2]==o and phi(b)==neg(b)and phi(c)==minus(c,b)
assert min(norm(minus(x,y))for x,y in combinations(pts,2))==1
all_edges={(i,j)for i,j in combinations(range(11),2)if norm(minus(pts[j],pts[i]))==1}
ext_edges=[(4,7),(0,6)]
internal=[[(ids[i],ids[j])for i,j in contacts]for ids in labels]
assert all_edges==set(internal[0]+internal[1]+ext_edges)
for (i,j),cuts in zip(ext_edges,[(one/2,one/2),(1-u,u)]):
    g=normal(minus(pts[j],pts[i]))
    assert (dot(g,neg(pts[i])),dot(g,pts[j]))==cuts


def solve_two(x,y):
    ext=[o]*6,[o]*6
    for (i,j),mass in zip(ext_edges,[x,y]):
        v=scale(mass,normal(minus(pts[j],pts[i])))
        for k,force in enumerate([v,phi(v)]):
            a=labels[k].index(i if k==0 else 2)
            z=labels[k].index(j if k==1 else 2)
            ext[k][a]=plus(ext[k][a],force)
            ext[k][z]=minus(ext[k][z],force)
    local=[solve_block(forces)for forces in ext]
    assert all(a==(3-2*r)*x+(4-3*r)*y for vec,a in local)
    return [vec for vec,a in local]


sol_x=solve_two(one,F());sol_y=solve_two(F(),one)
seen=[[4*(column[i]-y0[i])for column in (sol_x[0],sol_y[0],sol_x[1],sol_y[1])]
      for i in range(len(contacts))]
assert seen==[
    [2*r-2,6*r-4,2*r-6,2*r-4],
    [2-2*r,-2*r,2-2*r,-2*r],
    [1-r,-2-r,1+r,2-r],
    [1,4-r,1-2*r,4-r],
    [2*r-6,2*r-4,2*r-2,2*r-4],
    [1-2*r,-r,1,-r],
    [1+r,2-r,1-r,2-r],
    [2-2*r,4-2*r,2-2*r,4-2*r],
    [2*r-2,2*r-4,2*r-2,2*r-4]]
vertices=[o,(4*r/5-1,F()),(F(),(5+4*r)/35),((15*r-17)/70,(34+5*r)/140)]
assert [i for i,(x,y)in enumerate(vertices)if x+y>=r/4]==[3]and sum(vertices[3])==r/4
stats=[[]for _ in range(6)]
for idx,(x,y)in enumerate(vertices):
    assert min(x,y)>=0 and abs((3-2*r)*x+(4-3*r)*y)<=q*q
    M1,M2=solve_two(x,y)
    W=dict(zip(internal[0]+internal[1]+ext_edges,M1+M2+[x,y]))
    assert sum(W.values())==10*alpha and min(W.values())>=0
    assert all(internal_weight(U,W)<=alpha*(j-1)for j in range(1,12)for U in combinations(range(11),j))
    assert 4*(alpha-internal_weight([0,1],W))==4*alpha-2-(2*r-2)*x-(6*r-4)*y
    assert 4*(2*alpha-internal_weight([3,4,5],W))==(3-r)/5-(1+r)*x-(2-r)*y
    assert (internal_weight([0,1],W)==alpha)==(idx in [2,3])
    assert (internal_weight([3,4,5],W)==2*alpha)==(idx in [1,3])
    for i in [5,10,9,8]:
        pairs=[e for e in W if i in e]
        a,j=sorted(v for e in pairs for v in e if v!=i)
        s,t=[W.pop(e)for e in pairs]
        assert max(s,t)<=alpha<=s+t
        stats[0]+= [s,t,s+t-alpha]
        W[a,j]+=s+t-alpha
    rim=[0,1,3,4,7,6]
    def weight(i,j):
        return W[tuple(sorted([i,j]))]
    spokes=[weight(i,2)for i in rim]
    Bs=[weight(i,j)for i,j in zip(rim,rim[1:]+rim[:1])]
    assert len(W)==12
    Ps=[None]*5+[u*y]
    for i in range(5):
        Ps[i]=alpha-spokes[i]-Bs[i-1]+Ps[i-1]
    assert Ps[3]==x/2 and Ps[5]==alpha-spokes[5]-Bs[4]+Ps[4]
    stats[1]+=spokes;stats[2]+=Bs;stats[3]+=Ps
    stats[4]+=[z-v for z,v in zip(Bs,Ps)]
    stats[5]+=[sum(spokes)-alpha]
assert [(min(s),max(s))for s in stats]==[
    (2*r/5-one/2,(79+24*r)/140),
    ((8*r-3)/70,(1+r)/4),
    (0,alpha),
    (0,(11+6*r)/35),
    (0,(71+19*r)/140),
    ((6-r)/5,(36+3*r)/20)]
print("Both routed force systems, 8188 subset bounds and the wheel verified.")


# Optional cross-check of the last subsection on unrestricted five-atom laws.
# Interpret each line by evaluating it at three basis parameter pairs, then
# solve the two affine constraints via exact determinants in Q(sqrt(2)).
def rows(case,h,t):
    S=1-alpha
    U=(1-q*h)/2-S
    V=(1+q*h)/2-S
    D=S/2+q*h/4
    b=[F(),D,t][case[1]]
    C=U-b
    F0=V-D+b
    blocks=[S,C,F0,D]
    j=case[0]
    data=[([t,m-t]if i==j else [m])for i,m in enumerate(blocks)]
    masses=sum(data,[])
    need=(one+h)/4-D-[S,t,S+t][case[2]]
    assert sum(masses)==alpha
    return masses,need


def subsets(split):
    a=0
    constrained=[]
    for j in range(4):
        k=1+(split==j)
        if j!=3:constrained.append(set(range(a,a+k)))
        a+=k
    allsets=tuple(U for j in range(6)for U in combinations(range(5),j))
    good=[U for U in allsets if not any(C<=set(U)for C in constrained)]
    return good,allsets


def sum_on(nums,S):
    return sum((nums[i]for i in S),F())


seen_table=seen
seen=set()
systems=unique=0
for split in range(4):
    allowed,allsets=subsets(split)
    assert len(allowed)==(4 if split==3 else 6)
    for bmode,wmode in product(range(2+(split==3)),range([2,3,3,1][split])):
        case=split,bmode,wmode
        C0,C1,C2=[rows(case,h,t)for h,t in [(F(),F()),(one,F()),(F(),one)]]
        for U,V0 in product(allowed,allsets):
            systems+=1
            columns=[]
            for h,(masses,demand) in zip([F(),one,F()],[C0,C1,C2]):
                x=sum_on(masses,U);y=sum_on(masses,V0)
                columns.append((demand,h-x+r*y))
            rhs=neg(columns[0])
            hv=minus(columns[1],columns[0]);tv=minus(columns[2],columns[0])
            divisor=det(hv,tv)
            if divisor==0:
                assert det(hv,rhs)!=0 or det(tv,rhs)!=0 or (hv==tv==o and rhs!=o)
                continue
            unique+=1
            h=det(rhs,tv)/divisor;t=det(hv,rhs)/divisor
            nums,demand=rows(case,h,t)
            x=sum_on(nums,U);y=sum_on(nums,V0)
            assert h==x-r*y and demand==0
            if min(nums)<=0 or x+y==0:continue
            if (2*r-2)*x+(6*r-4)*y>4*alpha-2 or (1+r)*x+(2-r)*y>(3-r)/5:continue
            seen.add((x,y,tuple(sorted(nums))))
assert (systems,unique,len(seen))==(3456,3176,232)
for i,expected in [(0,24),(6,2),(2,1)]:
    seen={(x,y,masses)for x,y,masses in seen
          if y0[i]+(seen_table[i][0]*x+seen_table[i][1]*y)/4 in choices(masses)}
    assert len(seen)==expected
x,y,masses=next(iter(seen))
assert x==0 and y==r/10 and [10*m for m in masses]==[theta,r,3-r,2*r-1,3]
pool=choices(masses)
assert [pool[w/10]for w in [8-r,F(4),2+r,6-r]]==[[(0,1,2,4)],[(0,2,3)],[(2,3)],[(2,4)]]
print("Unrestricted-support example: 3456 systems, 3176 nonsingular, 232/24/2/1 survivors; forced cycle.")


# An independent minimum-support check. The rational span of the incidence
# vectors of any support representing the pressure vector over R contains
# BOTH rational columns YA,YB: each rational annihilator kills both.
# If there were a support of size at most four, remove linear dependencies
# while maintaining nonnegativity (all columns have the same coordinate
# sum), then extend an independent support to five independent incidence
# vectors with some zero masses, using the rank-nine span below. In either
# case projection modulo span(YA,YB) gives rank three on these five rows.
# Thus enumerate the spans of independent projected triples and solve all
# five-element subsets of each closure having size at least five.
# Rational target lies in the two-space generated by Y_A,Y_B.
YA=[2,2,1,1,2,1,1,2,2]
YB=[0,0,1,0,0,0,1,0,0]
assert all(4*y==a+r*b for y,a,b in zip(y0,YA,YB))
trees=[frozenset(T)for T in combinations(contacts,5)if tree(T,6)]
inc=[tuple(int(j in T)for j in contacts)for T in trees]
assert len(trees)==55


def project(row):
    return tuple((v-row[3]*a-(row[2]-row[3])*b)
                 for j,(v,a,b)in enumerate(zip(row,YA,YB))if j not in [2,3])


def echelon(vectors):
    basis=[]
    for v in vectors:
        for i,w in basis:
            if v[i]!=0:
                v=tuple(w[i]*a-v[i]*b for a,b in zip(v,w))
        if any(v):
            i=next(i for i,x in enumerate(v)if x!=0)
            basis=[(j,tuple(v[i]*a-w[i]*b for a,b in zip(w,v)))if w[i]else(j,w)for j,w in basis]
            basis.append((i,v))
    return basis


assert len(echelon(inc))==9
proj=list(map(project,inc))
assert len(echelon(proj))==7
def flats():
    for i,j,k in combinations(range(55),3):
        B=echelon([proj[i],proj[j],proj[k]])
        if len(B)!=3:continue
        (a,v),(b,w),(c,h)=B
        eqs=[(t,v[a]*w[b]*h[c],v[t]*w[b]*h[c],v[a]*w[t]*h[c],v[a]*w[b]*h[t])
             for t in range(7)if t not in [a,b,c]]
        flat=tuple(z for z,row in enumerate(proj)
                if all(g*row[t]==x*row[a]+y*row[b]+u*row[c]for t,g,x,y,u in eqs))
        assert i in flat and j in flat and k in flat
        if len(flat)>=5:yield flat
flat_list=set(flats())
supports=set(chain.from_iterable(combinations(flat,5)for flat in flat_list))
assert (len(flat_list),max(map(len,flat_list)),len(supports))==(68,6,98)
print("Projected triple spans with >=5 rows:",len(flat_list),"; five-subsets:",len(supports))


def masses(S):
    # Solve for the five tree coefficients in 20*y units.
    data=[[inc[j][e]for j in S]+[5*YA[e],5*YB[e]]for e in range(9)]
    basis=echelon(data)
    if len(basis)!=5 or any(i>=5 for i,row in basis):
        return None
    ret=[F()]*5
    for i,row in basis:
        ret[i]=F(row[5],row[6],row[i])
    assert all(sum((m*inc[j][e]for m,j in zip(ret,S)),F())==20*y0[e]for e in range(9))
    return ret
solutions=set()
for S in supports:
    m=masses(S)
    if m is None or min(m)<0:continue
    assert min(m)>0
    solutions.add(frozenset((t,trees[j])for t,j in zip(m,S)))
assert solutions==laws
print("Independent minimum-support verification:",len(solutions),"laws, all masses positive.")


# Latest extended two-block theorem: check the displayed seven-tree witness.
witness_rows=[
    (q*q,'13569','14569',0),(q*q,'12589','12589',0),
    (q,'3569','14569',1),(q,'23689','24689',0),
    (one,'24689','2689',1),(1+r,'12479','23479',0),
    (1+2*r,'13578','13578',0)]
collected={key:F()for key in all_edges}
M1,M2=solve_two(F(),r/10)
all_witnesses=set()
for m7,l7,r7,extra in witness_rows:
    row=set()
    for p,idx in zip([l7,r7],internal):
        row.update(idx[int(d)-1]for d in p)
    if extra:row.add((0,6))
    assert tree(row,11)
    for k in row:collected[k]+=m7/10
    all_witnesses.add(frozenset(row))
assert len(all_witnesses)==7
assert collected==dict(zip(internal[0]+internal[1]+ext_edges,M1+M2+[F(),r/10]))
print("Positive-external-pressure seven-atom witness verified.")

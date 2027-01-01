"""Sharp four-site growth and a smooth counterexample family.
Run from any directory, Python 3.10+, assertions enabled.  Uses no certificates.
All positions in the first calculation are relative to label 3.
"""
from itertools import combinations, permutations
from quadratic import R, r, q, u, H as B
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

eta=(15+2*r)/21
alpha=(7+r)/10
V=(1+2*r)/7
d=u*V
U=1-d
mu=(13-9*r)/7
nu=(8-5*r)/7
assert 0 < mu < nu
D=(59*r-60)/41
kappa=(227*r-282)/574
assert 0<kappa and mu==kappa*D

def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))
def mv(A,v):
    return [dot(a,v) for a in A]
def col(A,j):
    return [a[j]for a in A]
def comb(A,x):
    return mv(list(zip(*A,strict=True)),x)
def det(A):
    if len(A)==1:return A[0][0]
    return sum((-1)**j*v*det([b[:j]+b[j+1:]for b in A[1:]]) for j,v in enumerate(A[0])if v!=0)
def inverse(A):
    n=len(A)
    X=[[R(0)+c for c in v]+[int(i==j)for j in range(n)]for i,v in enumerate(A)]
    for j in range(n):
        p=next(i for i in range(j,n)if X[i][j]!=0)
        X[p],X[j]=X[j],X[p]
        X[j]=[z/X[j][j]for z in X[j]]
        for i in range(n):
            if i!=j:X[i]=[t-X[i][j]*w for t,w in zip(X[i],X[j],strict=True)]
    assert all(y[i]==int(i==j)for j,y in enumerate(X)for i in range(n))
    return [y[n:]for y in X]
def shift(x,j):
    v=list(x)+[0,0]
    return [c-v[2*j+i%2]for i,c in enumerate(v)]
def norm(x):
    return sum(max(abs(a),abs(b))+q*min(abs(a),abs(b))for a,b in zip(x[::2],x[1::2],strict=True))

rays=[(1,0),(u,u),(0,1),(-u,u),(-1,0),(-u,-u),(0,-1),(u,-u)]
C=[[z*(int(i in e)-int(3 in e))for i in range(3)for z in v]
   for e in [(0,),(1,),(2,),(3,),(0,1)]for v in rays]
edges=[(0,1),(0,3),(1,2),(1,3),(2,3)]
L=[[z*(int(i==a)-int(i==b))for i in range(3)for z in v]
   for (a,b),v in zip(edges,[(1,q),(q,1),(q,1),(-1,q),(-1,-q)],strict=True)]
weights=[U,d,d,V,U]
I=[1,12,21,24,34]
A=[C[i]for i in I]
F=[[dot(y,c)for c in A]for y in L]
assert det(F)==10-6*r
G=inverse(F)
phi=[r,-r,0,r,-r,r]
assert mv(A,phi)==[0]*5
P=comb(A,[U,d,U,d,V])
assert mv(L,P)==[1]*5
assert P==[u*U-d,V+u*U,-2*d,V,-u*U-d,-u*U]
for i,(a,b)in enumerate(edges):
    dx,dy=shift(P,b)[2*a:2*a+2]
    assert abs(dx)>0 and abs(dy)>0 and abs(dx)!=abs(dy) and norm([dx,dy])==1
assert 1<norm(shift(P,2)[:2])<2
for sign in [1,-1]:
    c=[a+sign*(mu if sign==1 else nu)*b for a,b in zip(comb(L,weights),phi,strict=True)]
    scores=mv(C,c)
    assert max(scores)==1
    assert [j for j,h in enumerate(scores)if h==1]==sorted(I+([11,31]if sign==1 else[35]))
print('Four sites. Both split forces and all tight rays verified.')

def project(y):
    return comb(A,mv(G,y))

x=[a-b for a,b in zip(C[11],project(mv(L,C[11])),strict=True)]
assert dot(phi,x)==1 and mv(L,x)==[0]*5
assert x==[(3*r-2)/14,(5*r-8)/14,(8-5*r)/14,(3*r-2)/14,(10-8*r)/14,(6-2*r)/14]
J=[7,10,19,29,30]
basis=[C[i]for i in J]+[P]
a=[(R(0)+z)/82 for z in (62-35*r,36-19*r,33*r-28,68*r-90,71*r-100,58-42*r)]
assert min(a[:5])>0 and sum(a[:5])==D
assert comb(basis,a)==x
t=(5+19*r)/41
y=[t,t-r,q,1,-t,r-t]
assert mv(basis,y)==[1,1,1,1,1,0] and max(mv(C[:32],y))==1 and dot(x,y)==D
print('Quotient norm on the flex',D,'charge',mu,'sharp ratio',kappa)

for size in range(1,5):
    for S in combinations(range(5),size):
        v=project([int(i in S)for i in range(5)])
        vertices=list(range(4))
        for i in S:
            a,b=[vertices[j] for j in edges[i]]
            vertices=[b if t==a else t for t in vertices]
        rank=4-len(set(vertices))
        charge=rank*eta-sum(weights[j]for j in S)
        estimates=[norm(shift(v,j))for j in range(4)]
        assert charge>kappa*min(estimates)
        if size==1 or size==3 and rank==2:
            print('  Contact set',S,'anchor',estimates.index(min(estimates)),'cost',min(estimates))
            assert min(estimates)<2
assert min(eta-U,1-eta,d)>2*kappa
print('All 30 proper nonempty contact sets verified.')
assert dot(phi,C[11])==1 and 1-dot(weights,mv(L,C[11]))==mu

# Open cones below the three-site cap. Seven contact generators and two apices.
def rank_of(rows):
    rows = [[x+R() for x in row] for row in rows]
    if not rows:
        return 0
    rank = 0
    for j in range(len(rows[0])):
        index = next((i for i in range(rank,len(rows)) if rows[i][j] != 0), None)
        if index is None:
            continue
        rows[rank], rows[index] = rows[index], rows[rank]
        for i in range(rank+1, len(rows)):
            fac = rows[i][j]/rows[rank][j]
            rows[i] = [a-fac*b for a,b in zip(rows[i],rows[rank],strict=True)]
        rank += 1
    return rank


def kruskal_generator(subset):
    rank = max(len(set(t) & set(subset)) for t in trees)
    fee = eta*rank-sum(weights[j] for j in subset)
    assert fee > 0
    return [R(rank)/3-int(j in subset) for j in range(5)], fee


triangles = ((0,1,3), (2,3,4))
trees = [t for t in combinations(range(5),3) if t not in triangles]
assert len(trees)==8
families = [(0,), (1,), (2,), (4,), *triangles, (0,1,2,4)]
budget = 3*(B-eta)
assert budget/mu == u/2 and budget/nu == q/4
rays6 = []
for subset in families:
    z, fee = kruskal_generator(subset)
    ell = [1+budget*c/fee for c in z]
    assert min(mv(G,ell)) > R(1)/3
    rays6.append(ell+[0])
rays6.extend([[1]*5+[u/2], [1]*5+[-q/4]])
forms = [[B*int(i in tree)-wt for i,wt in enumerate(weights)]+[-slope]
         for tree in trees for slope in (mu,-nu)]
assert len(forms)==16 and rank_of(rays6)==6
assert min(dot(a,b) for a in forms for b in rays6)==0
assert all(rank_of([v for v in rays6 if dot(v,f)==0])==5 for f in forms)
assert all(rank_of([f for f in forms if dot(v,f)==0])==5 for v in rays6)

# Check the elementary decompositions into singleton or triangle generators.
# The first five coordinates are rank/3 times the constant vector minus the indicator.
for size in range(1,5):
    for subset in combinations(range(5),size):
        z,fee = kruskal_generator(subset)
        if len(subset)==4 or subset in triangles:
            if subset in families:
                pieces = [subset]
            else:
                e = next(j for j in range(5) if j not in subset)
                tri = next(t for t in triangles if e not in t)
                pieces = [tri, tuple(j for j in subset if j not in tri)]
        else:
            pieces = [t for j in subset for t in (triangles if j==3 else [(j,)])]
        assert all(part in families for part in pieces)
        cols = [kruskal_generator(part) for part in pieces]
        assert [sum(col) for col in zip(*(v for v,a in cols),strict=True)]==z
        assert sum(a for v,a in cols)==fee

# No prior assumption on directions or distances in the cone inequalities.
pairlist = list(combinations(range(4),2))
dual = [(1,q),(q,1),(-q,1),(-1,q),(-1,-q),(-q,-1),(q,-1),(1,-q)]
word = (0,1,1,1,3,4)
walls = []
def recover(ell,k):
    return [v+k*z for v,z in zip(project(ell),x,strict=True)]
def supports(v):
    vals=[]
    for j,(a,b) in enumerate(pairlist):
        scores=[dot(d,shift(v,b)[2*a:2*a+2]) for d in dual]
        assert scores[word[j]]==max(scores)>0
        vals.append((max(scores),tuple(i for i,t in enumerate(scores) if t==max(scores))))
    return vals

for i,v in enumerate(rays6):
    ell,k = v[:5], v[5]
    pos = recover(ell,k)
    assert mv(L,pos)==ell and dot(phi,pos)==k
    scores = supports(pos)
    assert scores[1][0]-max(ell)>=u
    assert min(sum(ell[j] for j in t) for t in trees)==3
    for j,(_,high) in enumerate(scores):
        if len(high)>1:
            walls.append((i,pairlist[j],high))
    for j in ([11,31] if k>0 else [35] if k<0 else [None]):
        y = C[j] if j is not None else [0]*6
        if j is not None:
            assert dot(phi,y)==(1 if k>0 else -1)
        factors = mv(G,[a-abs(k)*b for a,b in zip(ell,mv(L,y),strict=True)])
        assert min(factors)>=0 and sum(factors)+abs(k)==3*B
        if j==11:assert factors==[B,0,R(1)/2,R(1)/2,r/4]
        if j==31:assert factors==[R(1)/2,R(1)/2,B,0,r/4]
        if j==35:assert factors==[(4-r)/4,r/4,(4-r)/4,r/4,(2*r-1)/4]
        assert [a+abs(k)*b for a,b in zip(comb(A,factors),y,strict=True)]==pos
assert walls==[(0,(0,3),(1,2)),(3,(1,2),(1,2))]
assert [a for _,a in supports(P)]==[(i,) for i in word]
assert rank_of(A+[C[11],C[31]])==rank_of(A+[C[35]])==6
assert C[11][:2]==[0,0] and C[11][2:4]==[-u,u] and C[31][2:4]==[-u,u]
print('Four sites. Nine extreme rays, 16 facets, two apices, two support walls.')

# Identify the stabilizer and check the only two possible ties along a boundary.
forward = dict(zip(pairlist,word,strict=True))
backward = {(b,a):(k+4)%8 for (a,b),k in forward.items()}
oriented = {**forward,**backward}
orbit = {}
for perm in permutations(range(4)):
    for sign in (1,-1):
        for rot in range(8):
            w = tuple((rot+sign*oriented[perm[a],perm[b]])%8 for a,b in pairlist)
            orbit.setdefault(w,[]).append((perm,sign,rot))
assert len(orbit)==192 and all(len(v)==2 for v in orbit.values())
assert orbit[word]==[((0,1,2,3),1,0),((2,3,0,1),1,4)]
for w in ((0,1,2,1,3,4),(0,1,1,2,3,4)):
    assert w not in orbit
for i in range(6):
    v = [int(j==i) for j in range(6)]
    mapped = [-c for j in (2,3,0) for c in shift(v,1)[2*j:2*j+2]]
    assert mv(L,mapped)==[mv(L,v)[j] for j in (4,2,1,3,0)]
    assert dot(phi,v)==dot(phi,mapped)
assert [weights[i] for i in (4,2,1,3,0)]==weights
print('Distinct support words',len(orbit),'and a two-element stabilizer.')


# Exact normalized distance profile over the entire open cone.
for v in rays6:
    coord = recover(v[:5],v[5])
    disp = [a-b for a,b in zip(coord,P,strict=True)]
    assert norm(shift(disp,1)) < R(1)/4
long = shift(P,2)[:2]
assert long==[(5*r-1)/7,r] and norm(long)==(11+r)/7
assert R(3)/2 < norm(long) < 2
sep=[]
for sign in (1,-1):
    v=(long[0],sign*long[1])
    for _ in range(4):
        dualden=max(abs(v[0]),abs(v[1]),u*(abs(v[0])+abs(v[1])))
        sep.append(abs(v[0]*long[1]-v[1]*long[0])/dualden)
        v=((v[0]-v[1])*u, (v[0]+v[1])*u)
assert sep[0]==0 and min(sep[1:])==(156*r-69)/287>R(1)/2
for subset,anchor,estimate in zip(families,[2,2,0,0,2,0,0],
        [11+r,3+6*r,3+6*r,11+r,6+5*r,6+5*r,3+6*r],strict=True):
    ids=subset if len(subset)<4 else (3,)
    disp=project([int(i in ids) for i in range(5)])
    assert 7*norm(shift(disp,anchor))==estimate<14
    assert kruskal_generator(subset)[1]>=min(eta-U,1-eta,V)>2*kappa
high=(57-19*r)/21
maximizers=[]
for tree in trees:
    for slope in (mu,-nu):
        w=comb(L,[v-eta*int(i in tree) for i,v in enumerate(weights)])
        f=[a+slope*b for a,b in zip(w,phi,strict=True)]
        vals=mv(C[:32],f)
        assert dot(f,P)==0 and max(vals)<=high
        maximizers.extend((tree,slope,i) for i,e in enumerate(vals) if e==high)
assert maximizers==[((0,1,2),-nu,25),((1,2,4),-nu,13)]
print('Full four-site profile. Lower and upper growth coefficients',kappa,high)

assert eta<B<eta+kappa/6
a=R(1)/2
assert norm([a,1-q/2])==norm([2*a,0])==1
assert 1-u+2*norm([a,u-q/2])==2*B
print('The three-site cap and four-site limiting obstruction are sharp.')
assert eta/alpha>R(20179,0,20000)
def power(x,n):
    a=R(1)
    for _ in range(n):a*=x
    return a
assert power(R(20179,0,20000),78)>R(1001,0,500)>2+2*power(q,156)
assert power(eta/alpha,77)<2
print('Smooth family. The distortion test holds from m=78 and fails at m=77.')

# The endpoint counts in the displacement profile and both competing
# binary topologies on the closed nonzero cone.
def check_other_costs():
    from itertools import product
    def reflected(pt):
        return [-c for j in (2,3,0) for c in shift(pt,1)[2*j:2*j+2]]
    assert reflected(x)==x and reflected(C[13])==C[25]
    assert rank_of([P,C[13],C[25]])==3
    normalized=[recover(t[:5],t[5]) for t in rays6]
    slopes=[]
    fixed2=(1,11,21,31)
    for leaf, force, fixed, choices, centre in (
            (2,[q,1,-1,q,-q,-1],fixed2,((2,22),(12,24)),(18+r)/7),
            (3,[q,1,r-2,2*q,-q,-1],fixed2+(32,),((2,22),),(23-3*r)/7)):
        cut=(0,leaf)
        cols=C[:32]+[[z*(int(i in cut)-int(3 in cut))for i in range(3)
                       for z in v]for v in rays]
        scores=mv(cols,force)
        assert max(scores)==1
        assert {i for i,s in enumerate(scores)if s==1}==set(fixed+sum(choices,()))
        for picked in product(*choices):
            A=list(zip(*(cols[j]for j in fixed+picked),strict=True))
            inv=inverse(A)
            for pt in normalized:
                coeffs=mv(inv,pt)
                assert mv(A,coeffs)==pt
                assert min(coeffs)>=(2-r)/8 and sum(coeffs)==dot(force,pt)
        assert dot(force,P)==centre
        slopes.append([(dot(force,pt)-centre)/budget for pt in normalized])
    aa,ee=(2,2*r),(-2-2*r,-1-r)
    bb,gg=((40-15*r)/23,(30-17*r)/23),(r,r/2)
    cc=(R(1)/2,r/2)
    values=list(zip(*slopes,strict=True))
    assert values==[aa,bb,bb,aa,cc,cc,(r,3*r-3),ee,gg]
    def side(a,b,p):
        return (b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])
    for a,b in zip((aa,ee,bb,gg),(ee,bb,gg,aa),strict=True):
        assert all(side(a,b,p)>0 for p in values if p!=a and p!=b)
    assert all(sum(rays6[j][:3])==3 for j in (0,1,7,8))
    f2,f3=(18+r)/21,(23-3*r)/21
    for j,(s2,s3) in enumerate(values):
        g1=f3+(B-eta)*s3-B
        g2=f2-f3+(B-eta)*(s2-s3)
        assert g1>=(3-2*r)/6 and (g1==(3-2*r)/6)==(j==7)
        assert g2>=(3*r-4)/12 and (g2==(3*r-4)/12)==(j==7)
    assert f3-eta>(3-2*r)/6 and f2-f3>(3*r-4)/12

check_other_costs()

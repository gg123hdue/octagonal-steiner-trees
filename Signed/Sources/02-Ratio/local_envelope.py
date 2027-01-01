"""Independent exact envelope check for the local recovery constants.

The only geometric assumptions are the transverse junction bounds, the
unit bound for an unshared leaf, and the forced companion at a shared
site of index 2 or 3. No geometric witness script is imported.
"""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")


class K(tuple):
    def __new__(cls,a,b=0):
        return tuple.__new__(cls,(a,b))
    def __add__(a,b):
        return K(a[0]+b[0],a[1]+b[1])
    def __neg__(a):
        return K(-a[0],-a[1])
    def __sub__(a,b):
        return K(a[0]-b[0],a[1]-b[1])
    def __mul__(a,b):
        if isinstance(b,int):
            return K(a[0]*b,a[1]*b)
        return K(a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
    def sign(a):
        p,q=a
        if p*p>=2*q*q:
            return (p>0)-(p<0)
        return (q>0)-(q<0)
    def __lt__(a,b):
        return (a-b).sign()<0
    def __gt__(a,b):
        return (a-b).sign()>0


def add(A,B):
    return A[0]+B[0],A[1]+B[1]


def sub(A,B):
    return A[0]-B[0],A[1]-B[1]


def mul(z,s):
    return z[0]*s,z[1]*s


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


O=K(0)
I=K(1)
R=K(0,1)
Q=R-I
B,C=(R*2,K(4,2)),(K(-2,-2),K(6))
# Site and junction coordinates in units of 1/8.
P=[add(mul(C,i),mul(B,j)) for i,j in product(range(3),range(2))]
J=[(O,K(4)),(K(-2,-1),K(6,1)),(K(-2,-1),K(10,1)),(K(-4,-2),K(12,2))]
# Support rows in units of 1/2.
E=[(K(i),O) for i in (-2,2)]+[(R*i,R*j) for i,j in product((-1,1),repeat=2)]
D=[w for i,j in product((-2,2),repeat=2) for w in ((K(i),Q*j),(Q*i,K(j)))]
A=K(-6,-10)
Y=(A,P[5][0]-A)
targets=[(I,1),(K(2,1),2),(K(11,1),7),(K(17,42),41),(K(-25,27),7)]


def det(M):
    (a,b,c),(d,e,f),(g,h,i)=M
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def equivalent(z):
    # Represent z_i/h in reduced a+b*sqrt(2) rational form.
    from fractions import Fraction as F
    h=z[-1]
    n=K(h[0],-h[1])
    d=(h*n)[0]
    return tuple(tuple(F(y,d) for y in x*n) for x in z[:-1])


def clip(shared):
    # By simultaneously negating all displacements take t>=0.
    # With the same first two coefficients only the largest
    # coefficient of t can be active for positive t.
    rows={}
    def addrow(v,g):
        a,b=g
        c=dot(v,g)
        rows[g]=max(c,rows.get(g,c))
    for v in J:
        for g in E:
            addrow(v,g)
    for i,v in enumerate(P):
        if i not in shared:
            for g in D:
                addrow(v,g)
        elif i in (2,3):
            for j in (-2,2):
                addrow((Y[i-2],O),(K(j),O))
    # Rows are a*x+b*y+c*t<=16, except for the sign restriction.
    return [(a*8,b*8,c,K(16)) for (a,b),c in rows.items()]+[(O,O,-I,O)]


def corners(rows):
    seen=set()
    for a,b,c in combinations(rows,3):
        m,n,p,h=zip(a,b,c)
        w=det((m,n,p))
        if w==O:
            continue
        x,y,t=det((h,n,p)),det((m,h,p)),det((m,n,h))
        if w<O:
            x,y,t,w=-x,-y,-t,-w
        if t<O:
            continue
        if any(d*w<l*x+s*y+f*t for l,s,f,d in rows):
            continue
        z=equivalent((x,y,t,w))
        if z not in seen:
            seen.add(z)
            yield x,y,t,w


def calculate():
    winners=[set() for _ in range(5)]
    placements=[set() for _ in range(5)]
    count=0
    for k in range(7):
        j=min(k,4)
        g,l=targets[j]
        for S in combinations(range(6),k):
            for x,y,t,w in corners(clip(S)):
                count+=1
                for i,v in enumerate(P):
                    a=add((x*8,y*8),mul(v,t))
                    score=max(dot(a,z) for z in D)
                    assert not g*w*16<score*l
                    if score*l!=g*w*16 or not k:
                        continue
                    assert i in (0,5)
                    accepted=tuple(sorted(h if i==0 else 5-h for h in S))
                    if i:
                        a=mul(a,-1)
                    winners[j].add(accepted)
                    placements[j].add(equivalent((*a,t*8,w*8)))
    print("Feasible vertices across all 64 shared-site choices",count)
    assert count==1010
    assert winners[1:]==[{(0,)},{(0,5)},{(0,4,5)},{(0,1,4,5)}]
    print("PASS upper constants and the maximizing shared-site lists")
    return placements


def halve(x):
    assert all(v%2==0 for v in x)
    return K(x[0]//2,x[1]//2)


def act(z,id0):
    a,b=z
    k,flip=id0
    if flip:
        b=-b
    for _ in range(k):
        a,b=halve((a-b)*R),halve((a+b)*R)
    return a,b


def length(x):
    return max(dot(g,x) for g in D)


def solve(X,site,portal,H):
    Y=[act(sub(v,P[portal]),H) for v in P]
    u=[sub(v,P[site]) for v in P if length(sub(v,P[site]))==K(16)]
    v=[w for w in Y if length(w)==K(16)]
    if any(length(sub(z,w))<K(16) for z in u for w in v):
        return None
    low=high=None
    x,y,t,n=X
    U=add((x*8,y*8),mul(P[site],t))
    Z=[act(sub(w,P[portal]),H) for w in J]
    E2=[act(g,H) for g in E]
    for i,z in enumerate(Y+Z):
        if i==portal:
            continue
        for g in (D if i<6 else E2):
            a,b=K(16*n)-dot(g,U),dot(g,z)
            if b==O:
                if a<O:
                    return None
            elif O<b:
                if high is None or a*high[1]<high[0]*b:
                    high=a,b
            else:
                if low is None or low[0]*(-b)<(-a)*low[1]:
                    low=-a,-b
    assert low is not None and high is not None
    if high[0]*low[1]<low[0]*high[1]:
        return None
    return tuple(equivalent((a,b*n))[0] for a,b in (low,high))


# Numerators of the maximizing (x,y,t), followed by a positive denominator.
patterns=[
    [],
    [(I,K(-5,-1),K(4),4),(R,K(-2,-3),K(4),4)],
    [(K(-2,3),K(-3,-6),K(2,4),7)],
    [(K(24,-1),K(-60,-59),K(8,68),82)],
    [(K(14,-7),K(22,-33),K(-16,24),14)],
]
# (k,flip) means: first reflect about the horizontal axis if flip
# is true, then rotate counterclockwise by k times 45 degrees.
choices=[(0,False),(1,False),(5,True)]
expected={1:{},2:{5:choices},3:{4:[(6,True)],5:[(5,True)]},
          4:{1:[(2,True)],4:[(6,True)],5:[(5,True)]}}


def analyse(actual):
    for j in range(1,5):
        values=set()
        for U in patterns[j]:
            x,y,t,n=U
            assert O<x<(-y)*Q and O<t
            values.add(equivalent((x,y,t,K(n))))
            for i,frames in expected[j].items():
                options=[]
                for root,k,flip in product(range(3),range(8),(False,True)):
                    if solve(U,i,root,(k,flip)) is not None:
                        options.append((root,k,flip))
                assert options==[(0,*H) for H in frames]
        assert values==actual[j]
    print("PASS equality displacements and allowed relative orientations")


def witnesses(U,plus=None,minus=None):
    # Blocks form a path, ordered from the positive side to the
    # negative side. All initial scales are one. Positions are scaled
    # by 8; velocities by 8n and scale rates by n.
    x,y,t,n=U
    x,y,t,n=x*2,y*2,t*2,n*2
    H=[(1,(0,False)),(-1,(0,False))]
    if plus is not None:
        H=[(1,plus),*H,(-1,minus)]
    rates=[]
    points={}
    normals={}
    for index,(sign0,F) in enumerate(H):
        external=(plus is not None and index in (0,3))
        base=P[5] if external else P[0]
        anchor=mul(base,sign0)
        vel=add((x*8,y*8),mul(base,t))
        rates.append(K(-sign0*n//2) if external else t*sign0)

        def put(z):
            offset=mul(act(z,F),sign0)
            return add(anchor,offset),add(vel,mul(offset,rates[-1]))

        for j,v in enumerate(P):
            pos,speed=put(v)
            if pos in points:
                assert points[pos][0]==speed
            else:
                points[pos]=(speed,[])
                normals[pos]=[]
            points[pos][1].append(index)
            foot=put(J[[0,0,1,2,3,3][j]])[0]
            normals[pos].append(dot(speed,sub(foot,pos)))
        for junction in J:
            _,speed=put(junction)
            for normal in E:
                assert not K(16*n)<dot(speed,act(normal,F))

    assert len(points)==5*len(H)+1
    leaves=0
    for z,(speed,blocks) in points.items():
        if len(blocks)==1:
            leaves+=1
            assert not K(16*n)<length(speed)
        else:
            assert len(blocks)==2 and blocks[1]==blocks[0]+1
            assert not O<min(normals[z]) and not max(normals[z])<O
    assert leaves==4*len(H)+2

    # Each site belongs to one block or a pair of consecutive blocks.
    # For distinct sites the shortest interval meeting both lists is
    # exactly the list of blocks on their incidence path.
    for a,b in combinations(points,2):
        da,A=points[a]
        db,B=points[b]
        left=min(A[-1],B[-1])
        right=max(A[0],B[0])
        assert left<=right
        delta=sub(a,b)
        end=add(mul(delta,100*n),sub(da,db))
        need=(K(100*n)+max(rates[left:right+1]))*16
        assert any(not dot(delta,g)<K(16) and not dot(end,g)<need for g in D)


if __name__=="__main__":
    analyse(calculate())
    for U in patterns[1]:
        witnesses(U)
    for a,b in product(choices,repeat=2):
        witnesses(patterns[2][0],a,b)
    print("PASS both endpoints at two blocks and all nine ordered frames at four")

"""Exact sensitivity of the reflected eleven-site example.

python -B -S pressure_selector.py
python -B -S pressure_selector.py 1/20 1/10
python -B -S pressure_selector.py -17:15:70 34:5:140

Each input is a rational or a:b:d meaning (a + b sqrt(2))/d.
Column masks are in the order of check_catalog.edges. The values
printed are masses, with total alpha, in a:b:d notation.
"""
from fractions import Fraction as F
from functools import cmp_to_key
from itertools import combinations
from math import lcm
import sys
from check_catalog import z, add, sub, mul, k, sign, pos
from verify_corners import (full, O,H,C,Y, column, entry, rref, candidates,
                            rational_rank, check_tables, coeff)

if not __debug__:
    raise SystemExit("Enable assertions.")


def mask(a,b,e):
    def bits(s):
        return sum(1<<(int(t)-1) for t in s)
    return bits(a)+(bits(b)<<9)+(e<<18)


def neg(x):
    return k(x,-1)


def div(x,y):
    a,b=y
    return k(mul(x,(a,-b)),F(1,a*a-2*b*b))


def total(xs):
    a,b=0,0
    for u,v in xs:
        a+=u
        b+=v
    return a,b


def det(x,y):
    return sub(mul(x[0],y[1]),mul(x[1],y[0]))


def vec(x,y):
    return sub(y[0],x[0]),sub(y[1],x[1])


def cross(a,b,p):
    return det(vec(a,b),vec(a,p))


def weights(A,w):
    return [total(mul(a,t) for a,t in zip(row,w,strict=True)) for row in zip(*A)]


corners=O,H,C,Y
quad=[tuple(k(b[j],F(1,280)) for j in (19,20)) for b in corners]
M=[mask(*row[:3]) for row in full]
Z=(0,2,-1,-2,1,0,0,-1,1,0,-1,1)
G=[[k(row[3+j],F(1,d)) for row in full] for j,d in enumerate((20,10,140,140))]
one=(1,0)
key=cmp_to_key(lambda a,b:sign(*sub(a,b)))


def lines(p):
    return [cross(quad[i],quad[(i+1)%4],p) for i in range(4)]


def target(p):
    x,y=p
    return [k(add((a,b),k(add(mul(x,(u,v)),mul(y,(w,t))),5)),F(1,20))
            for a,b,u,v,w,t in coeff]


xstar=(F(4,5),F(3,5))
ystar=(F(4,10),F(1,10))
h=(F(13,10),F(-9,10))
beta=div(quad[1][0],xstar)


def at(p):
    ax=div(p[0],quad[1][0])
    ay=div(p[1],quad[3][1])
    g=weights([G[0],G[1],G[3]],[sub(sub(one,ax),ay),ax,ay])
    return [add(a,k(g[7],h)) for a,h in zip(g,Z)]


def bounds(W):
    roots={i+1:k(a,F(1,h)) for i,(a,h) in enumerate(zip(W,Z)) if h}
    low={i:v for i,v in roots.items() if Z[i-1]<0}
    high={i:v for i,v in roots.items() if Z[i-1]>0}
    return low,high


def solve(p):
    ls=lines(p)
    if any(pos(neg(t)) for t in ls):
        raise ValueError("Pressure outside the closed quadrilateral OHCY.")
    W=at(p)
    l,u=bounds(W)
    ans={}
    for label,t in [('lower',max(l.values(),key=key)),('upper',min(u.values(),key=key))]:
        v=[sub(w,k(t,h)) for w,h in zip(W,Z)]
        assert v[7]==t and v.count(z)>=1 and entry(M,v)==target(p)
        ans[label]=dict(zip(M,v))
    # Quadratic numerator and one affine denominator.
    xi=div(p[0],quad[1][0])
    eta=div(p[1],quad[3][1])
    D=sub(one,div(p[0],xstar))
    assert pos(D)
    t=div(mul(mul(h,xi),sub(D,eta)),D)
    w=[sub(u,k(t,a)) for u,a in zip(W,Z)]
    assert entry(M,w)==target(p)
    ans['smooth']=dict(zip(M,w))
    U=[mask(*row[:3]) for row in aff]
    masses=[k(add(a,k(add(mul(p[0],b),mul(p[1],c)),5)),F(1,20)) for *_,a,b,c in aff]
    assert entry(U,masses)==target(p)
    ans['affine']=dict(zip(U,masses))
    return ans


# 20m=a+5bx+5cy in Q(sqrt(2)).
aff=[
 ("12478","3478",2,z,z,(0,2)),
 ("12489","12589",0,(3,-1),(-1,1),(-2,1)),
 ("12568","12468",0,(3,-1),(-1,-1),(-2,1)),
 ("12579","3569",1,z,(2,0),z),
 ("13478","23478",0,(-1,2),(3,-2),(4,-3)),
 ("13579","13579",0,(2,1),(-9,5),(-6,5)),
 ("13678","23678",0,z,(1,0),(-4,3)),
 ("1379","13579",1,z,(4,-2),z),
 ("14589","24589",0,(3,-1),(1,-1),(2,-1)),
 ("1478","23468",1,z,(-2,2),z),
 ("1678","13678",2,z,z,(4,-2)),
 ("23579","13579",0,(2,1),(1,-1),(2,-3)),
 ("23678","23678",0,(2,1),(1,-1),(2,-3)),
]


def regions():
    check_tables()
    assert cross(quad[2],quad[3],(xstar,z))==z
    assert cross(quad[1],quad[2],(z,ystar))==z
    radius=sub(xstar,quad[1][0])
    assert radius==(F(9,5),F(-1,5)) and pos(sub(radius,ystar))
    assert pos(beta) and pos(sub(one,beta))
    assert pos(h) and pos(sub(sub(one,beta),k(h,30)))
    for p,b,g in zip(quad,corners,G):
        assert target(p)==[k(t,F(1,280)) for t in b]
        assert at(p)==[add(t,k(g[7],h)) for t,h in zip(g,Z)]
        W=at(p)
        assert pos(W[2])
        xi=div(p[0],quad[1][0])
        eta=div(p[1],quad[3][1])
        s=sub(sub(one,mul(beta,xi)),eta)
        assert all(not pos(neg(t)) for t in (xi,sub(one,xi),eta,s))
        assert k(W[4],10)==mul((2,1),s)
        hx=mul(h,xi)
        assert all(not pos(sub(hx,t)) for t in (k(W[1],F(1,2)),W[8],W[11]))
        assert all(not pos(sub(eta,k(add(t,hx),10))) for t in (W[10],k(W[3],F(1,2))))
        assert ls_equal(p, g)
        a=solve(p)
        assert list(a['smooth'].values())==g
    assert all(any(pos(g[j]) for g in G) for j in range(12))
    for side,label,coeffs in [(0,8,(0,0,1,0)),(0,4,(0,6,1,0)),(0,11,(0,1,0,0)),
                              (1,2,(0,1,2,0)),(1,5,(0,0,1,0)),(1,9,(1,0,1,0)),(1,12,(0,1,0,0))]:
        p=tuple(weights(quad,[(F(v,sum(coeffs)),0) for v in coeffs]))
        choices=bounds(at(p))[side]
        best=(min if side else max)(choices.values(),key=key)
        assert [j for j in choices if choices[j]==best]==[label]
        solve(p)
    a=solve(weights(quad,[(F(1,4),0)]*4))
    assert all(pos(u) for u in a['smooth'].values())
    assert sum(map(pos,a['affine'].values()))==13
    assert G[0][11]==G[0][7]==G[1][11]==G[2][7]==G[3][7]==z and pos(G[1][7])
    assert at(quad[2])[4]==at(quad[3])[4]==z
    assert quad[2][1]!=quad[3][1]
    for invalid in [((-1,0),z),(z,(-1,0)),(one,z),(z,one)]:
        try:
            solve(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError(invalid)
    print("PASS. Three and four regions, unique corner laws, smooth and affine selectors.")


def ls_equal(p,g):
    a,b=bounds(at(p))
    return max(a.values(),key=key)==min(b.values(),key=key)==g[7]

def support(cols,rows,t):
    # Integer elimination. Scale 280 is immaterial to supports.
    n=len(rows)
    A=[[col[u] for col in cols]+list(t[u]) for u in rows]
    for j in range(n):
        for h in range(j,n):
            if A[h][j]:
                break
        else:
            return None
        A[h],A[j]=A[j],A[h]
        row=A[j]
        for h in range(j+1,n):
            b=A[h]
            if b[j]:
                c,d=row[j],b[j]
                for u in range(j+1,n+2):
                    b[u]=c*b[u]-d*row[u]
    # Solve only through the first strictly negative coefficient.
    m=0
    v=[z]*n
    D=1
    for j in reversed(range(n)):
        b=A[j]
        a,h=b[-2]*D,b[-1]*D
        for u in range(j+1,n):
            if b[u]:
                a-=b[u]*v[u][0]
                h-=b[u]*v[u][1]
        if b[j]<0:
            a,h=-a,-h
        if sign(a,h)<0:
            return None
        if a or h:
            m|=1<<j
        if abs(b[j])!=1:
            D*=abs(b[j])
            for u in range(j+1,n):
                v[u]=k(v[u],abs(b[j]))
        v[j]=a,h
    # All 21 equations, including nonpivot rows.
    assert all(total(v[j] for j in range(n) if cols[j][u])==k(t[u],D) for u in range(21))
    return m


def vertices(A,b):
    T=list(sorted(A))
    base=[column(t) for t in T]
    rows=[j for j,_ in rref(base)]
    assert len(rows)==rational_rank(T)==(8 if b==O else 9)
    out=set()
    for ii in combinations(range(len(T)),len(rows)):
        q=support([base[i] for i in ii],rows,b)
        if q:
            out.add(frozenset(T[i] for j,i in enumerate(ii) if q>>j&1))
    return out


def local():
    R=rref([column(t) for t in M])
    assert len(R)==rational_rank(M)==11
    alltrees=set(candidates(R))
    assert len(alltrees)==23 and set(M)<=alltrees
    assert all(rational_rank(M+[t])==11 for t in alltrees)
    assert all(mask(*u[:3]) in alltrees for u in aff)
    res=[]
    for j,b in enumerate(corners):
        # The support is confined to the common tight faces.
        zero=[i for i in range(1,21) if b[i]==z]
        forced=[i for i in range(1,21) if b[i]==b[0]]
        top=total(b[7:10])==k(b[0],2)
        assert all(sum(column(t)[7:10])<=2 for t in alltrees)
        A=[t for t in alltrees if all(not column(t)[i] for i in zero)
           and all(column(t)[i] for i in forced)
           and (not top or sum(column(t)[7:10])==2)]
        V=vertices(A,b)
        print("OHCY"[j],len(A),"admissible columns,",len(V),"vertex supports")
        res.append(V)
    assert list(map(len,res))==[8,199,32,5]
    unions={frozenset()}
    for j,n in zip((3,0,2,1),(5,38,62,2)):
        unions={a|b for a in unions for b in res[j] if len(a|b)<=12}
        assert len(unions)==n
    alt=mask("24578","23468",0)
    assert unions=={frozenset(M),frozenset(set(M)-{M[7]}|{alt})}
    assert all(a+b==u+v for a,b,u,v in zip(*map(column,[M[7],M[6],alt,M[9]])))
    # The transport to the alternative list is feasible at all four vertices.
    assert all(not pos(sub(g[7],g[6])) for g in G)
    print("PASS. Precisely two lists of size at most twelve within the column span.")


def decode(s):
    if ':' not in s:
        return (F(s),0)
    a,b,d=map(int,s.split(':'))
    return F(a,d),F(b,d)


def encode(v):
    a,b=map(F,v)
    d=lcm(a.denominator,b.denominator)
    return f"{a*d}:{b*d}:{d}"


if __name__=='__main__':
    if len(sys.argv)==1:
        regions()
        local()
    elif len(sys.argv)==3:
        for label,values in solve(tuple(map(decode,sys.argv[1:]))).items():
            masses=[(t,v) for t,v in values.items() if v!=z]
            print(label,len(masses))
            for t,v in masses:
                print(f"  {t:05x}  {encode(v)}")
    else:
        raise SystemExit("Use no arguments, or supply the two pressures x y.")

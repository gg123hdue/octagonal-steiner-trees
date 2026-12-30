"""The 14-coordinate system, the normal fan and the position tests."""
from math import lcm
from history_check import *
def inv(A):
    n=len(A)
    U=[tuple(row)+tuple(o if i==j else z for j in range(n))for i,row in enumerate(A)]
    assert all(len(row)==2*n for row in U)
    for i in range(n):
        j=next(k for k in range(i,n) if U[k][i]!=0)
        U[i],U[j]=U[j],U[i]
        U[i]=mul(1/U[i][i],U[i])
        for k in range(n):
            if k!=i and U[k][i]!=0:U[k]=sub(U[k],mul(U[k][i],U[i]))
    return [row[n:]for row in U]
def jobs():
    return [(i,F,None)for i,F in branch_sets()[1]]
def proj(i,j,k):return tuple(x*(int(a==i)-int(a==j))for a in range(1,8)for x in H[k])
def force_row(t):return tuple(x for j in d[1:]for x in force(j,t))
E=list(h);t0,m=graph(star)
D=[proj(i,j,k)for (i,j),k in h.items()]
F0,F1=force_row(1-q),force_row(2*q)
M=inv(D+[sub(F1,F0)])
def elem(row):
    a=tuple(dot(row,b)for b in zip(*M))
    assert row==add(*(mul(v,x)for v,x in zip(a,D+[sub(F1,F0)])))
    y=(t0-(1-q))/(2*q-(1-q))
    return a[:-1],tuple(c/m[e]for c,e in zip(a,E))+(a[-1]/(1-y),-a[-1]/y)
def levels(tag):return dict(zip(combinations(range(8),2),map(int,tag)))
@lru_cache(None)
def gen(i=1,j=7):
    if i==j:return [((i,j),)]
    return [a+b+((i,j),)for k in range(i,j)for a in gen(i,k)for b in gen(k+1,j)]

@lru_cache(None)
def dirs():
    L=[elem(tuple(o if i==k else z for i in range(14)))[1]for k in range(14)]
    return list(zip(*L))+[tuple(c*3*(int(s==i)-int(s==0)) for i in range(1,8)for c in V[k])for s in range(8)for k in range(8)]
def good(p,t):
    return all(dual(tuple(map(sum,zip(*[(p[2*i-2],p[2*i-1])for i in range(a,b+1)]))))<=1 for a,b in t)
def rot(v):return (u*(v[0]-v[1]),u*(v[0]+v[1]))
def rotate(v,m):
    for i in range(m):v=rot(v)
    return v
def twist(j,s):return ((j//3+s)%3)*3 if j in (0,3,6) else (((j+4)%8//3+s)%3*3+4)%8
def force0(s,k,t):
    return tuple(c for j in d[1:] for c in rotate(force(twist(j,s),t),k))

PAIRS=list(combinations(range(8),2))
def clear(row):
    d0=lcm(*(x.d for x in row))
    return tuple((x.a*(d0//x.d),x.b*(d0//x.d))for x in row)
def sign(i,j):
    if i==j==0:return 0
    return 1 if (i if i*i>2*j*j else j)>0 else -1
def eval_min(row,f):
    a=b=0
    for i,r0,s0 in row:
        x,y=f[i]
        a+=r0*x+2*s0*y;b+=r0*y+s0*x
    return sign(a,b)
def unit(j,n=28):
    return (z,)*j+(o,)+(z,)*(n-j-1)
ZERO=(z,)*28
def demand(i,j):
    return ZERO if i==j else unit(PAIRS.index(tuple(sorted((i,j)))))
class Tests:
    def __init__(self,R0,labels):
        self.rows=[clear(x)for x in R0]
        self.labels=labels
        assert len(dirs())==79
        self.count=0
    @lru_cache(None)
    def rate(self,a):
        return min(dot(a,v)for v in dirs())
    @lru_cache(None)
    def check(self,a,b=ZERO,strict=True,target=z):
        # Test a.p + b.H >= target on the whole position neighborhood.
        # If strict is set, demand strict inequality at every positive-gap vertex.
        assert len(a)==14 and len(b)==28
        self.count+=1
        row=clear(a+b+(self.rate(a),-target))
        nz=[(j,x,y)for j,(x,y)in enumerate(row)if x or y]
        for x,(_,positive) in zip(self.rows,self.labels):
            if eval_min(nz,x)<int(positive and strict):return False
        return True
    def per_cell(self,a,b):
        row=clear(a+b+(self.rate(a),z))
        nz=[(j,x,y)for j,(x,y)in enumerate(row)if x or y]
        usable=set(range(5))
        for x,(cells,positive)in zip(self.rows,self.labels):
            if eval_min(nz,x)<int(positive):usable.difference_update(cells)
        return usable

def pair(i,j):return (i,j)if i<j else(j,i)
def heading(i,j):return (h[pair(i,j)]+4*int(i<j))%8 # p_j-p_i
def chains(a):
    L=[(a+t+1)%8 for t in range(8)]
    for mask in range(64):
        C=[L[0]]+[L[j+1]for j in range(6)if mask>>j&1]+[L[7]]
        if all(pair(i,j)in h for i,j in zip(C,C[1:])):yield tuple(C)
def fans(C):
    def walk(S):
        if len(S)==len(C):yield S;return
        a=S[-1];k=len(S)
        b=heading(C[k-1],C[k])
        if 2<=(b-a)%8<=4:
            for j in range(3):
                t=(a+j)%8
                if 2<=(t+4-b)%8<=4:
                    yield from walk(S+(t,))
    for j in range(8): yield from walk((j,))
def omitted(C):
    A=set(C);B=set(pair(i,j)for i,j in zip(C,C[1:]))
    U=tuple(e for e in E if set(e)<=A and e not in B)
    assert len(U)==len(C)-2
    return U
@lru_cache(None)
def circuit(I,S):
    if len(I)==2:
        if (S[I[0]]-S[I[1]])%8==4:return(o,o)
    else:
        a,b,c=(H[S[i]]for i in I)
        coeff=(det(b,c),det(c,a),det(a,b))
        if min(coeff)>0 or max(coeff)<0:return tuple(abs(t)for t in coeff)
def allcircs(S,n):
    J=[i for i in range(len(S))if i!=n]
    for k in (2,3):
        for I in combinations(J,k):
            f=circuit(I,S)
            if f:yield I,f


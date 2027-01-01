"""Exact exclusion for two 47 trees and a single tree omitting 01.
Place beside verify_corners.py. Python 3.11+, standard library only.
"""
from itertools import combinations, product, permutations
from collections import Counter
from fractions import Fraction as F
from verify_corners import H, O, Y, column, mode, prime, rref
from check_catalog import sign, edges

if not __debug__:raise SystemExit('Enable assertions')
p=prime
def trees():
    for E0 in combinations(range(20),10):
        t=sum(1<<j for j in E0)
        if mode(t)<0:continue
        labels=list(range(11))
        for j in E0:
            u,v=edges[j]
            a,b=labels[u],labels[v]
            if a==b:break
            labels=[b if i==a else i for i in labels]
        else:yield t
TAB={t:column(t) for t in trees()}
G=[t for t in TAB if mode(t)==0]
E=[[t for t in TAB if mode(t)==2 and (t&511).bit_count()==j]for j in (4,5)]
assert (len(G),*map(len,E))==(1320,495,816)
def omit(j,k):return (86+(1<<j))+((86+(1<<k))<<9)
def flip(t):return (t&127)+((t&128)<<1)+((t&256)>>1)
def outer(t,j):return t if j==7 else flip(t)
def join(a,b,j,k):return outer(a,j)+(outer(b,k)<<9)
pool=sorted({t&511 for t in TAB if mode(t) in (0,4) and t&256})
assert len(pool)==21
assert all(join(i,j,a,b) in TAB for i,j in product(pool,repeat=2)for a,b in product((7,8),repeat=2))
def zcount(t):return ((t>>6)&7).bit_count()==2
def vblock(t):return column(t)[:10]
def residual(b,t):
    f=TAB[t]
    return [(x-f[i]*(b[0][0]-b[1][0]),y-f[i]*(b[0][1]-b[1][1]))for i,(x,y)in enumerate(b)]
w=residual(O,omit(7,7))
assert w[1:10]==w[10:19]
def gvec(t):return tuple((4*a+5*b)//28 for a,b in residual(H,t))
for j,k in product((7,8),repeat=2):
    assert all((4*a+5*b)%28==0 for a,b in residual(H,omit(j,k)))
f=gvec(omit(7,7))

def solve(S):
    """Return both components of the unique positive solution, if any."""
    m=len(S)
    B=[list(v)+list(a) for v,a in zip(zip(*(vblock(t)for t in S)),w)]
    for j in range(m):
        i=next((i for i in range(j,len(B)) if B[i][j]),None)
        if i is None:return
        B[i],B[j]=B[j],B[i]
        pivot=B[j]
        for i,vi in enumerate(B):
            if i!=j and vi[j]:
                B[i]=[a*pivot[j]-b*vi[j]for a,b in zip(vi,pivot)]
    if any(u[-1] or u[-2] for u in B[m:]):return
    z=tuple((F(v[-2],v[i]),F(v[-1],v[i]))for i,v in enumerate(B[:m]))
    if all(sign(a,b)>0 for a,b in z):return z
def local():
    m5={};m6={}
    for n in range(1,7):
        for s in combinations(pool,n):
            a=solve(s)
            if a:
                assert n>=5
                (m5 if n==5 else m6)[s]=a
    assert (len(m5),len(m6))==(11,193)
    assert all(sum(map(zcount,s))==4 for s in m5)
    support=set(m6)
    for a,b in combinations(m5,2):
        u=tuple(sorted(set(a)|set(b)))
        if len(u)==6:support.add(u)
    assert len(support)==199
    return m5,m6,support
def rem(A,v):
    x=list(v)
    for i,row in A:
        c=x[i]
        if c:x=[(a-c*b)%p for a,b in zip(x,row)]
    return tuple(a%p for a in x)
def inside(A,v):return not any(rem(A,v))
def span(S):return rref([TAB[t] for t in S])
def project(S):return rref([vblock(t)for t in S])
def joint(support):
    """Pair independent local supports having the same multiset of masses."""
    for u,w1 in support.items():
        for v,w2 in support.items():
            if sorted(w1)!=sorted(w2):continue
            for a in permutations(range(len(u))):
                if all(w1[i]==w2[j]for i,j in enumerate(a)):
                    yield u,tuple(v[j] for j in a)
def k1(a,b,S):
    first=lambda s:inside(project([v for v in s if zcount(v)]),f[:10])
    second=lambda s:inside(project(s),f[:1]+f[10:19])
    assert not any(first(s) or second(s) for s in a)
    X=list(filter(first,S))
    Y1=list(filter(second,S))
    assert (len(X),len(Y1))==(16,22)
    assert set(X+Y1)<=b.keys()
    assert all(len(project(s))==6 for s in X+Y1)
    for u,v in joint({q:b[q]for q in X+Y1}):
        if u not in X or tuple(sorted(v)) not in Y1:continue
        T=[join(i,j,7,7)for i,j in zip(u,v)]
        Z=[t for t in T if mode(t)==0]
        if inside(span(Z),f):
            yield T


from verify_corners import candidates
def k2(m5):
    """Return active trees, the known extra G trees and a missing-01 flag."""
    both=[t for t in G if not TAB[t][10]]
    first=[t for t in both if not TAB[t][8] and not TAB[t][17]]
    second=[t for t in both if TAB[t][8] and TAB[t][17]]
    for u,v in joint(m5):
        for j,k in product((7,8),repeat=2):
            T=[join(i,l,j,k) for i,l in zip(u,v)]
            Z=[t for t in T if mode(t)==0]
            A=span(Z)
            F0=gvec(omit(j,k))
            assert not inside(A,F0)
            R=rref([TAB[t]for t in Z]+[F0])
            for b in candidates(R):
                if b in TAB and mode(b)==0 and TAB[b][10] and not inside(A,TAB[b]):
                    yield T,[b],(j,k)
            if j==k==8:
                s=rem(A,F0)
                look={}
                for t in first:
                    b=tuple((14*a-v0)%p for a,v0 in zip(rem(A,TAB[t]),s))
                    look.setdefault(b,[]).append(t)
                for t in second:
                    b=tuple(14*a%p for a in rem(A,TAB[t]))
                    for v0 in look.get(b,()):
                        yield T,[v0,t],None


alpha=tuple(5*x-sum(t) for x,t in zip(Y[0],zip(*Y[1:10])))
beta=tuple(x-y for x,y in zip(Y[20],alpha))
assert (alpha,beta)==((8,12),(32,20))
def split(q):
    x,y=q
    return (20*x-32*y)*pow(-224,-1,p)%p,(-12*x+8*y)*pow(-224,-1,p)%p
slack=tuple(2*x-sum(t)for x,t in zip(Y[0],zip(*Y[7:10])))
def last(T,extra,flag):
    """Necessary condition at Y after projecting out the known G columns."""
    Z=[t for t in T if mode(t)==0]+extra
    A=span(Z)
    td,=[t for t in T if mode(t)==4]
    assert 2-sum(TAB[td][7:10])==1
    B=[split((a-d*slack[0],b-d*slack[1]))for (a,b),d in zip(Y,TAB[td])]
    U,V=zip(*B)
    u,v=rem(A,U),rem(A,V)
    if flag is None:
        return all(any(rem(A,TAB[t])==val for t in E[i])for i,val in enumerate((u,v)))
    assert all(TAB[t][10]for t in Z)
    look=[{(TAB[t][10],rem(A,TAB[t]))for t in es}for es in E]
    for t in G:
        if TAB[t][10]:continue
        if flag[0]==7 and TAB[t][9]:continue
        if flag[1]==7 and TAB[t][18]:continue
        q=rem(A,TAB[t])
        for i,j in product((0,1),repeat=2):
            m1,m2=(U[0]-U[10]-1+i)%p,(V[0]-V[10]-1+j)%p
            if (i,tuple((a-m1*b)%p for a,b in zip(u,q))) not in look[0]:continue
            if (j,tuple((a-m2*b)%p for a,b in zip(v,q))) in look[1]:return True
    return False
def main():
    a,b,S=local()
    k=list(k1(a,b,S))
    assert len(k)==16 and all(sum(mode(t)==4 for t in T)==1 for T in k)
    assert not any(last(T,[],(7,7))for T in k)
    print("PASS one G zero at O, 16 joined tests, none at Y.")
    z=list(k2(a))
    assert Counter(c for u,v,c in z)=={None:80,(7,7):26,(7,8):6,(8,7):6,(8,8):6}
    assert not any(last(T,extra,j)for T,extra,j in z)
    print("PASS two G zero at O, 44 single and 80 double omissions, none at Y.")
if __name__=='__main__':main()

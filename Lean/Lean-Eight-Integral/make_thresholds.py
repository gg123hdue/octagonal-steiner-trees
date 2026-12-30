"""Search integrality thresholds by strict outward rounding and exact integer dual simplex."""
from check_switch import *
from octfield import suffix

from math import isqrt,gcd,lcm
from fractions import Fraction
from itertools import accumulate
import json

def primitive(line):
    d=gcd(*line)
    return [a//d for a in line] if d>1 else line
def approx_upper(a,t):
    A,B=a.a*t,a.b*t
    # numerator of ceil(t*a) via floor(-t*a)
    C=isqrt(2*B*B)
    q=-((-A+(-1-C if B>0 else C))//a.d)
    assert q-1 < t*a <= q
    return q

RATE=10**7
def integral(z,t,b):
    h=[approx_upper(v,RATE)for v in z]
    m=gcd(*h)
    return [a//m for a in h]+[-b]
def build(i,strict=True,t=1600,key=-1,only=False,positive=False):
    F,A=price_rows('.')
    X=[h for a,b,h,v in expanded('.')if a==i]
    J=next(j for h,j,v in json.loads(Path('upper.json').read_text())['lift']if h==i)
    assert i not in J and len(J)==len(set(J)) and all(0<=j<100 for j in J)
    RV=[(suffix(sub(A[i][g],z)),1)for g in J for z in X]
    if key>=0 and len(X)>1:RV.append((suffix(sub(X[key],X[1-key])),int(not only)))
    if positive:
        RV.append((suffix(sub(X[positive-1],F[i])),1))
    demand=[0]+[int(strict)]*6
    C=[integral(z,t,b)for z,b in RV]
    return C,demand
def unary(j,b,side=1):
    v=[0]*8
    v[j]=side;v[-1]=-side*b
    return v

def pivot(T,B,U,i,j):
    # B[i] = sum a_k U[k]/m + c/m. Row includes [a..., c, m].
    row=T[i]
    z=row[j]
    if not z>0:raise ValueError('bad ratio')
    new=[-t for t in row]
    new[j]=row[-1];new[-1]=z
    new=primitive(new)
    u=new[-1]
    for k,L in enumerate(T):
        a=L[j]
        if k==i or a==0:continue
        V=[u*x+a*y for x,y in zip(L,new)]
        V[j]=a*new[j];V[-1]=u*L[-1]
        T[k]=primitive(V)
    T[i]=new
    B[i],U[j]=U[j],B[i]

def root(A):
    T=[v+[1]for v in A]+[[1]*7+[0,1]]
    B=list(range(7,len(A)+7));U=list(range(7))
    return T,B,U
def simplex(T,B,U):
    h=0
    while True:
        h+=1
        if h>300:raise ValueError('too many pivots')
        i=min((k for k,g in enumerate(T[:-1])if g[-2]<0),key=lambda k:B[k],default=None)
        if i is None:break
        row=T[i]
        j=None
        for c in range(7):
            if row[c]<=0:continue
            if j is None or (T[-1][c]*row[j],U[c])<(T[-1][j]*row[c],U[j]):j=c
        if j is None:return None,(T[i],U,B[i]),h
        pivot(T,B,U,i,j)
    assert min(T[-1][:7])>=0
    p=[Fraction(0)]*7
    for k,v in enumerate(B):
        if v<=6:p[v]=Fraction(T[k][-2],T[k][-1])
    assert sum(p)==Fraction(T[-1][-2],T[-1][-1])
    return p,(T[-1],U,None),h

def child(state,j,q,side):
    T,B,U=state
    T,B,U=T.copy(),B.copy(),U.copy()
    if j in B:L=T[B.index(j)].copy()
    else:L=unary(U.index(j),0)+[1]
    L[-2]-=q*L[-1]
    if side<0:L[:-1]=[-z for z in L[:-1]]
    T.insert(-1,L); B.append(len(B)+7)
    return T,B,U

def sparse(M):
    r,u,b=M
    a=[]if b is None else[[b,r[-1]]]
    a.extend([i,abs(m)]for i,m in zip(u,r)if m)
    return a


def prove(i,strict,N,positive=0,key=-1,allsol=False,weak=False):
    C,d=build(i,strict,N,key,only=weak,positive=positive)
    A=C+[unary(j,b)for j,b in enumerate(d)]+[[-1]*7+[N]]
    count=[0,0,0]
    sol=[]
    def visit(st):
        p,cert,h=simplex(*st)
        count[0]+=1;count[1]+=h
        if p is None:
            assert cert[2]is not None and max(cert[0][:7])<=0
            return sparse(cert)
        frac={j:min(v%1,1-v%1)for j,v in enumerate(p)if v.denominator>1}
        if not frac:
            z=list(map(int,p))
            x=tuple(accumulate(z))
            if not allsol:raise AssertionError(x)
            sol.append(x)
            count[2]+=1
            sub=[]
            for j,q in enumerate(z):
                sub.append(visit(child(st,j,q-1,-1)))
                sub.append(visit(child(st,j,q+1,1)))
                st=child(child(st,j,q,1),j,q,-1)
                p2,_,_=simplex(*st)
                assert p2==p
            return [-1,z,sub]
        j=max(frac,key=lambda j:(p[j]<2,frac[j])); b=int(p[j])
        return [j,b,visit(child(st,j,b,-1)),visit(child(st,j,b+1,1))]
    return visit(root(A)),count,sorted(sol)

def cases():
    for N,s,p in [(9,False,False),(36,False,True),(134,True,False)]:
        for i in (40,41,43):
            for v in (([1]if i==41 else[1,2])if p else[0]):yield N,i,v,s

def archive():
    out=[]
    RATE0=10**7
    assert RATE0==RATE
    for N,i,v,s in cases():
        C,d=build(i,s,N,positive=v)
        tree,count,u=prove(i,s,N,v,allsol=True)
        F,A=price_rows('.')
        B=[g for h,j,g,H in expanded('.')if h==i]
        V=A[i]+B
        J=next(j for h,j,v0 in json.loads(Path('upper.json').read_text())['lift']if h==i)
        keys=[(j,k+100)for j in J for k in range(len(B))]
        if v:keys.append((99+v,i))
        m=len(keys)
        assert m==len(C)
        used=set()
        def mark(t):
            if isinstance(t[0],list):
                used.update(a-7 for a,b in t if 7<=a<7+m)
                return
            if t[0]==-1:children=t[2]
            else:children=t[2:]
            for a in children:mark(a)
        mark(tree)
        idx=sorted(used)
        cuts=[]
        for a in idx:
            j,k=keys[a]
            V0=suffix(sub(V[j],V[k]))
            h=[approx_upper(r,RATE)for r in V0]
            scale=gcd(*h)
            c=C[a][:-1]
            assert [x*scale for x in c]==h
            cuts.append([j,k,scale,c])
        def rec(t,n):
            # newest inequality first. Drop generic lower bounds with zero RHS.
            if isinstance(t[0],list):
                r=[]
                for a,b in t:
                    if a<7:continue
                    j=a-7
                    if j<m:y=n+8+idx.index(j)
                    elif j==m+7:y=n
                    elif j<m+7:
                        if d[j-m]==0:continue
                        y=n+1+(j-m)
                    else:y=n-1-(j-m-8)
                    r.append([y,b])
                return r
            if t[0]==-1:
                _,z,ch=t
                q=[-1]
                for j in reversed(range(7)):
                    a=n+2*j
                    # history is z>=v, z<=v, in that order
                    # Upper exclusion z>=v+1 receives extra z>=v row.
                    L=rec(ch[2*j],a+1)
                    U=rec(ch[2*j+1],a+1)
                    def bump(u,dep=0):
                        if u==[-1]:return u
                        if isinstance(u[0],list):
                            return [[k+(k>dep),m]for k,m in u]
                        j,b,l,h=u
                        return [j,b,bump(l,dep+1),bump(h,dep+1)]
                    q=[j,z[j]-1,L,[j,z[j],q,bump(U)]]
                return q
            j,b,L,H=t
            return [j,b,rec(L,n+1),rec(H,n+1)]
        proof=rec(tree,0)
        out.append([N,i,v,cuts,proof])
        print(N,i,v,'active',len(cuts),'bytes',len(json.dumps(proof)),'lists',u)
    Path('thresholds.json').write_text(json.dumps(out,separators=(',',':'))+'\n',encoding='ascii',newline='\n')
if __name__=='__main__':archive()

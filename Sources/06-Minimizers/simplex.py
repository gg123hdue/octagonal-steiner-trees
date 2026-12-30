"""Eight marked labels in the strict disk-plane gap.
All arithmetic is exact, all manifest inputs are in the companion archives.
Run python -B -E -S -s simplex.py without optimization.
"""
from barrier import *

T=gen()[38]
K=tuple(map(int,'6447607607207'))
P=tuple(tuple(V[k][a]*int(l<=j<=v)for(l,v),k in zip(T,K))
        for j in range(1,8)for a in range(2))
J=[tuple(dot(row,v)for v in zip(*P))for row in D]
C=inv(J)
def lengths(p):
    h0=tuple(dot(a,p)for a in D)
    return tuple(dot(a,h0)for a in C)
def position(v):return tuple(dot(row,v)for row in P)
def price(H0):return sum(m[e]*H0[PAIRS.index(e)]for e in E)
def center(H0):
    rhs=tuple(H0[PAIRS.index(e)]for e in E)+(z,)
    return tuple(dot(a,rhs) for a in M)
def points(p):return [O]+list(zip(p[::2],p[1::2]))
def diam(p):
    y=points(p)
    return max(norm(sub(y[i],y[j]))for i,j in PAIRS)

def rays():
    assert len(P)==14 and all(len(s)==13 for s in P)
    assert all(dot(sub(F1,F0),v)==0 for v in zip(*P))
    assert all(dot(force_row(t0),v)==1 for v in zip(*P))
    assert all(sum(s)==m[e]for e,s in zip(E,zip(*C)))
    perms=[(0,1,7),(1,2,7),(2,6,7),(2,5,6),(2,3,5),(3,4,5)]
    assert {pair(a,b)for f in perms for a,b in combinations(f,2)}==set(E)
    for f in perms:
        U0=[heading(i,j)for i,j in zip(f,f[1:]+f[:1])]
        turns=[(b-a)%8 for a,b in zip(U0,U0[1:]+U0[:1])]
        assert all(2<=a<=4 for a in turns)and min(turns)==2
    for i,j in enumerate([6,7,5,7,2,1,3,3]):
        assert heading(i,(i+1)%8)==j
    y=(t0-(1-q))/(2*q-(1-q))
    A=dirs()[:15]
    assert diam(A[E.index((5,6))])==16+12*r
    # Each item is the 13 ordinary arm coefficients followed by the tilt.
    out=[]
    for n,v in enumerate(A[:13]):
        b=lengths(v)
        assert position(b)==v and sum(b)==1
        assert tuple(dot(a,v)*m[e]for e,a in zip(E,D))==unit(n,13)
        out.append((None,None,b+(z,)))
    lo,hi=1-q,2*q
    for n,k in enumerate(K):
        for t in (lo,hi):
            assert dual(force(k,t))==1
            opt={j for j in range(8)if dot(force(k,t),V[j])==1}
            expected={k}
            if t==lo and k in(2,6):expected.add(k-1)
            if t==hi and k in(0,4):expected.add(k+1)
            assert opt==expected
    for s,choices,jump,slope,num in ((1,(0,4),1,1-y,13),(-1,(2,6),-1,y,14)):
        L=[]
        for k,h0 in enumerate(K):
            if h0 not in choices:continue
            h1=h0+jump
            l,v=T[k]
            p=tuple(V[h1][a]*int(l<=j<=v)for j in range(1,8)for a in range(2))
            B=inv([row+(b,)for row,b in zip(P,p)])
            b=tuple(dot(a,A[num])for a in B)
            assert b[-1]>0 and sum(b)==1
            assert add(position(b[:-1]),mul(b[-1],p))==A[num]
            assert dot(sub(F1,F0),A[num])==s/slope
            assert all(dot(a,A[num])==0 for a in D)
            assert dot(sub(F1,F0),p)*b[-1]==s/slope
            L.append((k,b[-1]))
            out.append((k,h1,b))
        target=(5+4*r)if s==1 else (13+9*r)/2
        assert all(v==target for k,v in L)
        assert [k for k,v in L]==([1,2,5,8,11]if s==1 else [0,4,7,10])
        print('Tilt sign',s,'amount per unit excess',target,'edges',[k for k,v in L])
    assert len(out)==22
    return out

def separations(k,j,b):
    # The two additional x differences matter for the lower tilt only.
    def dx(t):
        return V[K[t]][0]*b[t]+(V[j][0]*b[13] if t==k else z)
    return (dx(7)+dx(6)+dx(5), dx(6)+dx(4)-dx(1))

def polygon(rows):
    Y=rays()
    costs=[v[:13]for k,j,v in Y]
    cuts=[separations(k,j,v)for k,j,v in Y if k is None or K[k]in(2,6)]
    worst=tuple(map(min,zip(*costs)))+tuple(map(min,zip(*cuts)))
    count=Counter()
    for row in rows:
        p=row[:14];H0=row[14:-2];tau=row[-2]
        assert p==center(H0) and dot(force_row(t0),p)==price(H0)==1-tau
        b=lengths(p)
        assert position(b)==p and sum(b)==1-tau
        init=b+separations(None,None,b+(z,))
        assert min(init)>=0 and (tau==0 or min(init)>0)
        lim=add(init,mul(tau,worst))
        assert min(lim)>=0
        if tau>0:count.update(i for i,v in enumerate(lim)if v==0)
    print('Zero minima among the 15 tests on positive closed records',count)
    assert count==Counter({1:184})
    print('All 13 arm tests, both separation tests passed.')

def canonical(i):
    s={40:'25671034',41:'25634710',43:'25346710'}[i]
    return tuple(max(s.index(str(a)),s.index(str(b)))-1 for a,b in PAIRS)
def alternate(i):
    assert i in(40,43)
    base='256' if i==40 else '25346'
    k=len(base)
    def rank(a,b):
        a,b=map(str,(a,b))
        if a in '017'and b in '017':return k-1 if a=='1'else k
        if i==40 and (a in '34'or b in '34'):return 6 if '4'in (a,b)else 5
        if a in '017'or b in '017':return k+1
        return max(base.index(a),base.index(b))-1
    return tuple(rank(*e)for e in PAIRS)
def matrix(x,h0):return tuple(x[c]for c in h0)
def move(i,b):
    k={40:3,43:5}[i]
    return tuple(c*(b[k+1]-b[k])*int(j in(1,7))for j in range(1,8)for c in V[3])
def connected(t):
    # The first s merges all have contact edges even after deleting 56.
    for a in range(7):
        assert any(e!=(5,6) and t[PAIRS.index(e)]==a for e in E)
def spread(i,x):
    p=points(center(matrix(x,canonical(i))))
    s=sum(dot(V[3],sub(p[a],p[b])) for a in (1,7) for b in range(8)if b not in(1,7))
    n={40:3,43:5}[i]
    return s+6*(x[n+1]-x[n])
def template_test():
    A=data()[0]
    assert min(min(v)for v in A)==(2+r)/6
    c=(8-5*r)/7
    rate=8+4*r
    best=z
    ntags=set()
    I=[(z,)*j+(o,)*(7-j)for j in range(7)]
    for h0,(i,F,J0)in enumerate(jobs()):
        main=canonical(i)
        assert ''.join(map(str,main))in dict(J0)
        connected(main)
        for b in I:
            Y=matrix(b,main)
            assert price(Y)==dot(A[i],b)
        if i!=41:
            alt=alternate(i)
            k={40:3,43:5}[i]
            connected(alt)
            for j,b in enumerate(I):
                X=matrix(b,alt)
                assert price(X)==dot(A[i],b)+c*int(j==k)
                if j==k:continue
                assert price(X)==dot(A[i],b)
                assert center(X)==add(center(matrix(b,main)),move(i,b))
            # On alpha=0 take all vertices for the primary tag on this arm.
            W=poly(i,F)
            count=0
            for v in W:
                if v[k]!=0:continue
                b=tuple(sum(v[:j+1],z)for j in range(7))
                assert spread(i,b)>0
                count+=1
            print('Spread checked on',count,'vertices for arm',h0)
        local=Counter()
        for t,p0 in J0:
            ntags.add(t)
            tag=tuple(map(int,t))
            n=0
            if i!=41:
                b=I[k+1]
                R0=matrix(b,tag)
                if price(R0)==dot(A[i],b)and center(R0)!=center(matrix(b,main)):n=1
            local[n]+=1
            for j,b in enumerate(I):
                X=matrix(b,tag);L=dot(A[i],b)
                gap=price(X)-L
                assert price(X)==p0[j]and gap>=0
                dest=center(matrix(b,main))
                if n:
                    assert gap>=c*int(j==k)
                    dest=add(dest,move(i,b))
                dist=diam(sub(center(X),dest))
                assert dist<=rate*gap
                if gap>0:best=max(best,dist/gap)
                else:assert X==matrix(b,alt if n else main)
        print('History assignments',i,'arm',h0,'primary',local[0],'second',local[1])
        assert local[1]==(9 if h0 in(1,4)else 0)
    print('Distinct histories',len(ntags),'largest displacement rate',best)
    assert len(ntags)==117 and best==rate
def examples():
    A,D1,D2,B=data()
    J0=targets(A,D1,D2)
    for i,x,l,q0 in [(40,(4,8,10,10,11,16,16),(226+158*r)/7,43+15*r),
                     (43,(2,5,5,7,8,8,9),(275+179*r)/14,25+9*r)]:
        y=tuple(a-b for a,b in zip(x,(0,)+x[:-1]))
        assert l==dot(A[i],x)==min(dot(a,x)for a in A)
        assert q0==min([dot(v,y)for v in B]+[max(dot(a,y),dot(b,y))for a,b in J0])
        assert l<q0
        k=3 if i==40 else 5
        assert x[k-1]==x[k]<x[k+1]and x[k-2]<x[k-1]
        print('Two configurations',x,'L',l,'Q',q0)
def main():
    examples()
    template_test()
    rows,labels=build()
    polygon(rows)
    print('PASS. Strict sublevels and equality templates.')
if __name__=='__main__':main()

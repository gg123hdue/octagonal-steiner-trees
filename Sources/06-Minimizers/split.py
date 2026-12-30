"""Exact verifier for Part III of Plane-Minimizers. Run with Python 3.11+ assertions
and the standard library. All arithmetic is in the ordered field Q(sqrt(2))."""
from gap import *
from itertools import permutations
import frames
def splitrows0():
    R0={n:[]for n in range(2,8)}
    for ln in (ROOT/'prices.low').read_text().splitlines():R0[int(ln[0])].append(decode(ln[1:]))
    R0[8]=A
    return R0
def partitions0(n,W):
    S=defaultdict(list)
    for m in range(2,(n+1)//2+1):
        k=n+1-m
        for i,x in enumerate(W[m]):
            for j,y in enumerate(W[k]):
                for U,R0 in zip(combinations(range(n-1),m-1),active_sets(x,y)):
                    S[R0].append((m,i,j,U))
    return S
W=splitrows0()
def singles():
    gaps=[]
    for n in range(3,9):
        F=B if n==8 else [suffix(f)for f in W[n]]
        S=partitions0(n,W)
        U=[suffix(w)for w,T in S.items()if any(m==2 for m,*_ in T)]
        y=min(max(x[0]-g[0]for g in F if all(a>=b for a,b in zip(x,g)))for x in U)
        gaps.append((len(U),y))
    print('Singleton rows and minimum strict margins',gaps)
    assert gaps==list(zip((1,2,6,23,65,155),((2-r)/2,(2-r)/4,(3-2*r)/4,(10-7*r)/2,(3-2*r)/4,(3-2*r)/4)))
def polycut(W,a,b,n):
    if not W:return W
    D={x:dot(a,x)-b for x in W}
    if min(D.values())>0:return W
    out={x:m|((1<<n)if D[x]==0 else 0)for x,m in W.items()if D[x]>=0}
    for x in W:
        if D[x]<=0:continue
        for y in W:
            if D[y]>=0:continue
            common=W[x]&W[y]
            if common.bit_count()<len(a)-1:continue
            if sum(1 for m in W.values()if m&common==common)>2:continue
            v=add(y,mul(-D[y]/(D[x]-D[y]),sub(x,y)))
            assert dot(a,v)==b and v not in out
            out[v]=common|(1<<n)
    return out

def trivalid(y,s,m,perm):
    x=y[-1]
    def pos(i):
        a,b=add(*(mul(y[i*8+k],V[k])for k in range(8)))
        return rotate((a,s*b),m)
    p,g,h=map(pos,perm)
    ax,a=sub(g,p);bx,b=sub(h,p);b=-b
    return (x==1 or perm[0]==0)and x/2<=a<=r*x/2 and ax+q*a==1 and bx+q*b==1 and x==(1+q*q)*a+(1-q*q)*b and p==(r*b-1,z)
def tritest():
    from itertools import permutations
    W={}
    for j in (0,1):
        for i in range(-1,24):
            y=tuple((1+u*j if k==i else z)for k in range(24))+(o*j,)
            W[y]=((1<<24)-1)^(1<<i if i>=0 else 0)|(1<<(24+j))|(1<<26 if i>=0 else 0)
    def L(i,j,k):
        return tuple((int(i==r)-int(j==r))*dot(H[k],v)for r in range(3)for v in V)
    K=polycut(W,L(1,0,0)+(z,),o,27)
    F=Counter()
    table={(1,6):(3,-1,1,(0,1,2)),(1,7):(3,1,7,(0,2,1)),(2,7):(2,1,4,(1,0,2)),
           (6,1):(2,-1,5,(1,0,2)),(7,1):(3,-1,0,(0,2,1)),(7,2):(3,1,0,(0,1,2))}
    for j in range(8):
        J=polycut(K,L(2,0,j)+(z,),o,28)
        for k in range(8):
            U=polycut(J,L(1,2,k)+(-o,),z,29)
            if not any(x[-1]>0 for x in U):continue
            D=[(s,m,P)for P in permutations(range(3))for s in (1,-1)for m in range(8)if all(trivalid(y,s,m,P)for y in U)]
            F[len(D)]+=1
            m,*rec=table.pop((j,k));assert m==len(U) and tuple(rec)in D
    assert not table
    print('Three-leaf cells',F)
    assert F==Counter({1:4,2:2})

from frames import graphs,allwords,pathh
def direct0(n):
    count=Counter()
    for w in allwords(n):
        d=tuple(map(int,w))
        X=pathseq(d)
        M=sorted(set(p[:k]for p in X for k in range(1,len(p)+1)))
        L=len(M);assert L==2*n-3
        U={(a,b,k):[dot(H[k],V[j[-1]])*(int(X[a][:len(j)]==j)-int(X[b][:len(j)]==j))for j in M]
              for a,b in pairs(n)for k in range(8)}
        for _,p,C in graphs(d):
            count['total']+=1
            A0=[list(a)+[o]for a in zip(*(U[e]for e in C))]
            for i in range(L):
                t=next((k for k in range(i,L)if A0[k][i]!=0),None)
                if t is None:break
                A0[i],A0[t]=A0[t],A0[i]
                B0=A0[i]
                for j in range(i+1,L):
                    b=A0[j];q0=b[i]
                    if q0==0:continue
                    c=q0/B0[i]
                    for v in range(i+1,L):b[v]-=c*B0[v]
                    b[L]-=c*B0[L]
            else:
                mu=[z]*L
                for i in range(L-1,-1,-1):
                    a=A0[i];mu[i]=(a[L]-dot(a[i+1:L],mu[i+1:]))/a[i]
                P=[O for j in d]
                for (a,b,k),x in zip(C,mu):
                    y=mul(x,H[k]);P[a]=add(P[a],y);P[b]=sub(P[b],y)
                S0=force(d[0],z);S1=force(d[0],o)
                t=next((a-b)/(c-b)for a,b,c in zip(P[0],S0,S1)if c!=b)
                assert all(force(j,t)==x for j,x in zip(d,P))
                if not 1-q<=t<=2*q:count['force']+=1;continue
                if min(mu)<0:count['negative']+=1;continue
                count['ok']+=1
                yield (w,''.join(map(str,p)),''.join(str(k)for a,b,k in C)),t,{(a,b):x for (a,b,k),x in zip(C,mu)}
                continue
            count['singular']+=1
    assert tuple(count[x]for x in ('total','singular','force','negative','ok'))=={
        4:(30,0,8,0,22),5:(187,0,73,38,76),6:(4124,26,1729,1347,1022)}[n]
    print('Linear solves',n,count,flush=True)

def cutn(W,a,n):
    if not W:return W
    D={x:dot(a,x)-1 for x in W}
    if min(D.values())>=0:return W
    out={x:m|((1<<n)if D[x]==0 else 0)for x,m in W.items()if D[x]>=0}
    for x in W:
        if D[x]<=0:continue
        for y in W:
            if D[y]>=0:continue
            common=W[x]&W[y]
            if common.bit_count()<len(a)-1:continue
            if sum(1 for m in W.values()if m&common==common)>2:continue
            v=add(y,mul(-D[y]/(D[x]-D[y]),sub(x,y)))
            assert dot(a,v)==1 and v not in out
            out[v]=common|(1<<n)
    return out

def facesn(n):
    allf=[suffix(f)for f in W[n]]
    U=set()
    for f in allf:
        C={(z,)*(n-1):(1<<(n-1))-1}
        for i,x in enumerate(f):
            C[(z,)*i+(1/x,)+(z,)*(n-2-i)]=((1<<n)-1)^(1<<i)
        for j,g in enumerate(allf):C=cutn(C,g,n+j)
        assert C and all(dot(f,v)==1 for v in C)
        U.update(C)
    S=[suffix(t)for t in partitions0(n,W)]
    B0={}
    for v in U:
        b=sum(1<<j for j,y in enumerate(S)if dot(y,v)==1)
        m=sum(1<<i for i,x in enumerate(v)if x>0)
        assert min(dot(y,v)for y in S)>=1
        B0[v]=b,m
    return B0

@lru_cache(None)
def pairs(n):return tuple(combinations(range(n),2))
def headingn(k,I):
    d,p,h=k
    return tuple(dict(zip(I,map(int,h))).get(e,-1)for e in pairs(len(d)))

def orientn(d,h,i,s,m):
    n=len(d)
    ids=[(i+s*k)%n for k in range(n)]
    L=tuple((m+s*d[j])%8 for j in ids)
    def heading(a,b):
        x=h[pairs(n).index(pair(a,b))]
        if x<0:return -1
        return (m+s*(x+4*(a>b))-int(s<0))%8
    return L,tuple(heading(ids[a],ids[b])for a,b in pairs(n))
def ordert(t,n,i,s):
    return tuple(t[pairs(n).index(pair((i+s*a)%n,(i+s*b)%n))]for a,b in pairs(n))

def canon0(n,t,d,h):
    return min((ordert(t,n,i,s),*orientn(d,h,i,s,m))
               for i in range(n)for s in (1,-1)for m in ((0,4)if s==1 else(2,6)))

def wtpart(n,a,P):
    return sum((q for (i,j),q in a if P[i]!=P[j]),z)
@lru_cache(None)
def nextn(P):
    return [tuple(i if t==j else t for t in P) for i,j in combinations(sorted(set(P)),2)]
@lru_cache(None)
def graphmin(n,c):
    @lru_cache(None)
    def solve(P):
        if len(set(P))==1:return ((),)
        ret=pareto(y for Q in nextn(P)for y in solve(Q))
        x=wtpart(n,c,P)
        return tuple((x,)+y for y in ret)
    return solve(tuple(range(n)))
@lru_cache(None)
def partn(n):
    S=[{}for _ in range(n-1)]
    def go(P):
        j=n-len(set(P))
        if j==n-1 or P in S[j]:return
        S[j][P]=sum(1<<k for k,(a,b)in enumerate(pairs(n))if P[a]!=P[b])
        for y in nextn(P):go(y)
    go(tuple(range(n)))
    return S
@lru_cache(None)
def eqtags(n,c,v):
    return [[t for P,t in U.items()if wtpart(n,c,P)==value]for U,value in zip(partn(n),v)]

def makeh(n,D,G0):
    stats=Counter()
    X={};Y={}
    for k,r0,a in G0:
        d=tuple(map(int,k[0]))
        h=headingn(k,a)
        C=tuple(a.items())
        for y in graphmin(n,C):
            stats['rows']+=1
            U=[]
            for v in D:
                w=dot(v,y)
                assert w>=1
                if w==1:U.append(v)
            if not any(v[0]>0 for v in U):continue
            stats['occurs']+=1
            if not 1-q<r0<2*q:stats['edgeT']+=1
            if min(a.values())==0:stats['zero']+=1
            T0=eqtags(n,C,y)
            for s in range(1,1<<(n-1),2):
                J=frozenset(v for v in U if D[v][1]&s==D[v][1])
                mask=0
                for v in J:mask|=D[v][1]
                if mask!=s or not eligible(J,D,s):continue
                assert 1-q<r0<2*q and min(a.values())>0
                I=tuple(iterbits(s))
                for seq in product(*(T0[k]for k in I)):
                    if not compatible(seq):continue
                    t=tuple(max(j for j,g in zip(I,seq)if g>>r&1)for r in range(len(pairs(n))))
                    a0,d0,h0=canon0(n,t,d,h)
                    key=(a0,d0,h0,s)
                    if key in X:assert X[key]==J
                    X[key]=J
                    Y[key]=r0
    assert (len(D),stats['rows'])=={4:(4,22),5:(9,81),6:(32,1569)}[n]
    print('order',n,'verts',len(D),stats,'charts',len(X),'distinct tags',len({t for t,d,h,s in X}),'costs',Counter(Y.values()),flush=True)
    return X,Y

def projn(n,e,k):
    i,j=e;return tuple(x*(int(a==i)-int(a==j))for a in range(1,n)for x in H[k])
@lru_cache(None)
def eqn(t,d,h):
    n=len(d)
    X=pathseq(d)
    M=sorted(set(p[:k]for p in X for k in range(1,len(p)+1)))
    P=[tuple(V[p[-1]][a]*int(k[:len(p)]==p)for p in M)for k in X[1:]for a in range(2)]
    E=[(e,k,y)for e,k,y in zip(pairs(n),h,t)if k>=0]
    C=inv([tuple(dot(projn(n,e,k),v)for v in zip(*P))for e,k,y in E])
    A0=[tuple(sum((b for b,(_,_,y)in zip(a,E)if y>=j),z)for j in range(n-1))for a in C]
    Z=[tuple(dot(p,v)for v in zip(*A0))for p in P]
    return M,A0,Z
def demandn(n,k):
    return (o,)*(k+1)+(z,)*(n-2-k)
def testn(n,D,X):
    C=Counter()
    for (t,d,h,s),vs in X.items():
        M,A0,Z=eqn(t,d,h)
        def test(c,e):
            vals={v:dot(c,v)for v in vs}
            if min(vals.values())<0: C['bad',e]+=1
            K=[v for v in vs if vals[v]==0]
            if K:
                a=-1;b=0
                for v in K:
                    a&=D[v][0];b|=D[v][1]
                if b==s:C['split'if a else'general',e]+=1
        assert all(dot(add(*A0),v)==1 for v in vs)
        for c in A0:test(c,'arm')
        for e,i,j in zip(pairs(n),h,t):
            y=demandn(n,j)
            def p(k):return tuple(dot(projn(n,e,k),v)for v in zip(*Z))
            if i>=0:
                assert p(i)==y
                for k in ((i+1)%8,(i-1)%8):test(sub(y,p(k)),'sector')
            else:
                U=[sub(p(k),y)for k in range(8)]
                c=max(U,key=lambda f:min(dot(f,v)for v in vs))
                test(c,'noncontact')
    assert not any(e[0]=='bad'or (e[0]=='general'and e[1]!='sector')for e in C)
    print('Sign tests',C,flush=True)
def pointsn(n,Z,v):
    return [O]+[(dot(x,v),dot(y,v))for x,y in zip(*[iter(Z)]*2)]
def safe(n,X):
    return {(i,j,l)for i,p in enumerate(X)for j in range(8)for l in (-1,1)if all(dot(sub(p,q),g)>=0 for q in X for g in (H[j],H[(j-1)%8],V[(j+l)%8]))}
def valid_joint(D,U,s):
    return U and eligible(U,D,s)
def common(n,D,A,B,i,a,m):
    t,d,h,s,vs=A
    t1,d1,h1,s1,vs1=B
    assert s==s1
    E=vs&vs1
    if not valid_joint(D,E,s):return []
    k0,k1=orientn(d1,h1,i,a,m)
    if any((v-w)%8 in (3,4,5)for (p,q),v,w in zip(pairs(n),h,k1)if q-p in(1,n-1)):return []
    M,A0,Z=eqn(t,d,h)
    M,A1,Z1=eqn(t1,d1,h1)
    def pos(v):
        P=pointsn(n,Z,v);Q=pointsn(n,Z1,v)
        Y=[]
        for j in range(n):
            x,y=sub(Q[(i+a*j)%n],Q[i])
            Y.append(rotate((x,a*y),m))
        return P,Y
    X={v:pos(v) for v in E}
    L={E}
    for (p,q),j,k in zip(pairs(n),h,k1):
        if q-p not in (1,n-1) or j==k:continue
        new=set()
        for l in range(8):
            if (j-l)%8 not in(0,1,7)or (k-l)%8 not in(0,1,7):continue
            W=frozenset(v for v,(P,Q)in X.items()if all(dot(g,H[l])==norm(g)for g in [sub(P[p],P[q]),sub(Q[p],Q[q])]))
            for U in L:
                if valid_joint(D,W&U,s):new.add(W&U)
        L={y for y in new if not any(y<t0 for t0 in new)}
        if not L:break
    return [(U,all(X[v][0]==X[v][1]for v in U),k0==d)for U in L]
def checks(n,D,X):
    bytag=defaultdict(list)
    for (t,d,h,s),vs in X.items():
        if eligible(vs,D,s):bytag[t].append((t,d,h,s,vs))
    log=Counter()
    F=[]
    for t,W in bytag.items():
        for y,A in enumerate(W):
            for B in W[y:]:
                for i in range(n):
                    for a in (1,-1):
                        if ordert(t,n,i,a)!=t:continue
                        for m in range(8):
                            if A==B and (i,a,m)==(0,1,0):continue
                            log['tried']+=1
                            for U,same,word in common(n,D,A,B,i,a,m):
                                log[same,word]+=1
                                if not(same and word):F.append((A,B,i,a,m,U))
    print('order',n,'tags',len(bytag),'pairs',log)
    assert not F
    assert (len(bytag),log['tried'],log[True,True])=={5:(8,426,17),6:(43,1185,43)}[n]
def histories0(n):
    def rec(P,T,k):
        if len(P)==1:return [tuple(T[e]for e in pairs(n))]
        return [t for i,j in combinations(range(len(P)),2)
                for t in rec([s for a,s in enumerate(P)if a not in(i,j)]+[P[i]+P[j]],
                             dict(T)|{pair(a,b):k for a in P[i]for b in P[j]},k+1)]
    return tuple(rec([[j]for j in range(n)],{},0))


def x4charts():
    for w in frames.allwords(4):
        for s in (-1,1):
            X=pathseq(tuple(map(int,w)))
            M=sorted(set(a[:k]for a in X for k in range(1,len(a)+1)))
            J=[]
            for i,a in enumerate(M):
                k=a[-1];J.append((i,a,k))
                if s==1 and k%4==0 or s==-1 and k%4==2:J.append((i,a,(k+s)%8))
            P=[[(V[k]if x[:len(a)]==a else O)for i,a,k in J]for x in X]
            U=[tuple(int(i==a)for i,t,d in J)for a in range(5)]
            yield w,s,P,U
    P=[[V[2*i]if i==j else O for j in range(4)]for i in range(4)]
    U=[tuple(int(i==a)for i in range(4))for a in range(4)]
    yield 'cross',0,P,U
@lru_cache(None)
def model4(v,j):
    t,d,h=(0,1,2,1,2,2),(0,3,4,7),(7,0,2,j+1,-1,3)
    Z=eqn(t,d,h)[2]
    return [O]+[(dot(a,v),dot(b,v))for a,b in zip(*[iter(Z)]*2)]
def canon4(A):
    for j,fw in enumerate(W[4]):
        if any(dot(v,suffix(fw))!=1 for v,Q in A):continue
        B=[(model4(v,j),Q)for v,Q in A]
        for perm in permutations(range(4)):
            for s in (1,-1):
                for k in range(8):
                    if all(rotate((x,s*y),k)==sub(Q[l],Q[0])for P,Q in B for l in(1,2,3)for x,y in [sub(P[perm[l]],P[perm[0]])]):return True
    return False
def cut4():
    D=facesn(4)
    for fw in W[4]:
        f=suffix(fw)
        vs=[v for v in D if dot(v,f)==1]
        assert len(vs)==3
        for w,s,P,U in x4charts():
            d=len(P[0]);m=d+3
            tags=[tuple(z+int(i==a)for i in range(d))+(z,)*3 for a in range(d)]
            tags+= [(z,)*d+tuple(z+int(i==a)for i in range(3))for a in range(3)]
            cuts=[]
            for a,b in pairs(4):
                R0=[tuple(dot(h,sub(x,y))for x,y in zip(P[a],P[b]))for h in H]
                cuts.append(sorted(set(v for v in R0 if not any(v!=t and all(x<=y for x,y in zip(v,t))for t in R0))))
            init={add(x,y):sum(1<<k for k,t in enumerate(add(x,y))if t==0)|(3<<m)for x in tags[:d]for y in tags[d:]}
            req=[tuple(o*i for i in u)+(z,)*3 for u in U]+[(z,)*d+tuple(v[0]for v in vs)]
            def valid(Y):return Y and all(any(dot(q,x)>0 for x in Y)for q in req)
            cnt=Counter()
            hits=[]
            for h in histories0(4):
                Y=init;A=[]
                for i,t in enumerate(h):
                    M=tuple(-sum(v[:t+1],z)for v in vs)
                    for j,u in enumerate(U):
                        if not any(a!=0 and b for a,b in zip(cuts[i][0],u)):continue
                        A.append(tuple(-o*k for k in u)+mul(-1,M))
                for j,b in enumerate(A):
                    Y=polycut(Y,b,z,m+2+j)
                    if not valid(Y):break
                if not valid(Y):continue
                seq=sorted(range(6),key=lambda i:(len(cuts[i]),-h[i]))
                def go(Y,i):
                    cnt['nodes']+=1
                    if i==6:
                        hits.append((h,Y))
                        return
                    a=seq[i];t=h[a];M=tuple(-sum(v[:t+1],z)for v in vs)
                    for row in cuts[a]:
                        T=polycut(Y,row+M,z,m+2+len(A)+i)
                        if valid(T):go(T,i+1)
                go(Y,0)
            print(fw[0],w,s,len(hits),cnt,flush=True)
            assert len(hits)=={'0246':12,'0347':(48 if s==-1 else 12),'cross':0}[w]*(1+W[4].index(fw))
            for h,Y in hits:
                assert w!='cross'
                Z=[]
                for x in Y:
                    v=add(*(mul(b,v0)for b,v0 in zip(x[d:],vs)))
                    Q=[add(*(mul(t,a)for t,a in zip(x[:d],row)))for row in P]
                    Z.append((v,Q))
                assert canon4(Z),(h,Z)
                for u0 in U:
                    assert sum(any(a!=0 for a in col)for j,col in enumerate(zip(*Y))if j<d and u0[j])==1

def direct_charts(n,D,X):
    K={}
    for j,w in enumerate(W[n]):
        if w in partitions0(n,W):continue
        vs=frozenset(v for v in D if dot(suffix(w),v)==1)
        assert vs
        C=[]
        for (t,d,h,s),V0 in sorted(X.items()):
            if s!=(1<<(n-1))-1 or not vs<=V0:continue
            M,A0,Z=eqn(t,d,h)
            assert all(dot(a,v)>=0 for a in A0 for v in vs)
            assert all(dot(add(*A0),v)==1 for v in vs)
            S={v:pointsn(n,Z,v)for v in sorted(vs)}
            good=set.intersection(*(safe(n,P)for P in S.values()))
            if not good:continue
            for e,i in zip(pairs(n),t):
                assert any(all(dot(sub(P[e[0]],P[e[1]]),k)>=dot(demandn(n,i),v)for v,P in S.items())for k in H)
            for k in range(n):
                C0={tuple(a==b or t[pairs(n).index(pair(a,b))]<k for a in range(n))for b in range(n)}
                assert len(C0)==n-k and all(not any(x and y for x,y in zip(c,d0))for c,d0 in combinations(C0,2))
            C.append((t,d,h,S,good))
        assert C
        K[j]=C
    assert tuple(K)=={4:(0,1),5:tuple(range(1,6)),6:(0,1,2,*range(5,14))}[n]
    print('Direct rows',n,{j:len(c)for j,c in K.items()})
    return K
def chartcalc():
    for n,c in zip((4,5,6,7,8),(2,2,6,10,31)):
        L=allwords(n)
        assert len(L)==c
        for w in L:pathseq(tuple(map(int,w)))
    Q={}
    for n in range(4,7):
        D=facesn(n)
        X,Y=makeh(n,D,direct0(n))
        assert len(X)=={4:6,5:22,6:71}[n]
        testn(n,D,X)
        if n>4:checks(n,D,X)
        Q[n]=direct_charts(n,D,X)
    return Q
def rayset(C,i,j,k=0,l=1):
    t,d,h,S,g=C
    assert i!=j
    V0=[rotate((x,l*y),k)for Q in S.values()for x,y in [sub(Q[j],Q[i])]]
    Y=[dot(demandn(len(d),t[pairs(len(d)).index(pair(i,j)) ]),v[:len(d)-1])for v in S]
    return V0,Y
def tri(k,s,a=o/2,b=o):
    S={}
    for x,th in ((z,z),(o,a),(o,b)):
        A=x/2+th*q*x/2
        B=x/2-th*(2-r)*x/2
        S[x,o-x,th]=[O,rotate((1-q*A,s*A),k),rotate((1-q*B,-s*B),k)]
    return (1,1,0),(0,0,0),(),S,()
def path_ok(R0):
    return all(any(all(dot(h,v)>=t for v,t in zip(U,T))and
                   all(dot(h,v)>=0 for j,(V0,_)in enumerate(R0)if i!=j for v in V0)
                   for h in H)for i,(U,T)in enumerate(R0))
def two(C,P,D,Q,k=0,l=1):
    return all(path_ok((rayset(C,i,P),rayset(D,Q,j,k,l)))
               for i in range(len(C[1]))if i!=P for j in range(len(D[1]))if j!=Q)
def three(X,p,C,i,j,Y,v):
    assert two(X,p,C,i)and two(C,j,Y,v)
    for a in range(len(X[1])):
        if a==p:continue
        for b in range(len(Y[1])):
            if b==v:continue
            assert path_ok((rayset(X,a,p),rayset(C,i,j),rayset(Y,v,b)))
def divide4(C):
    t,d,h,S,g=C
    a=suffix((2-r,-r,o));b=suffix((3-3*u,-q,z))
    for fs in ((a,), (mul(-1,a),b), (mul(-1,a),mul(-1,b))):
        f=suffix(W[4][0])
        V0={(z,)*3:7}
        for j,x in enumerate(f):V0[(z,)*j+(1/x,)+(z,)*(2-j)]=15^(1<<j)
        for j,G0 in enumerate(W[4]):V0=polycut(V0,suffix(G0),o,4+j)
        for j,v in enumerate(fs):V0=polycut(V0,v,z,6+j)
        yield t,d,h,{v:pointsn(4,eqn(t,d,h)[2],v)for v in V0},g
def weld(Q):
    joins=iter([(3,1,0,-1),(1,1,1,1),(2,1,3,1),(3,1,7,1),(3,1,7,1),(3,3,2,-1),(1,3,7,1),
                (1,1,1,1),(1,1,3,1),(1,1,3,1),(1,1,3,1),(1,1,2,-1)])
    attach=iter([(1,3,-1),(4,7,-1),(5,7,-1),(1,2,1),(5,7,-1),*[(1,2,1)]*6,(2,5,1)])
    for i,U in Q[4].items():
        C,=U
        assert C[:3]==((0,1,2,1,2,2),(0,3,4,7),(7,0,2,i+1,-1,3))
        three(tri(2,1),0,C,1,3,tri(7,-1),0)
        for j,T in Q[5].items():
            for c in (divide4(C)if i==0 and j==1 else (C,)):
                tests=((l,a,b,k,s)for l,D in enumerate(T)for a in range(4)for b in range(5)
                        for k in range(8)for s in(1,-1)if two(c,a,D,b,k,s))
                result=next(tests)
                assert result==(0,*next(joins))
                print('Join',i,j,result)
    for i,U in Q[6].items():
        c=U[0];a,k,s=min(c[4])
        assert (a,k,s)==next(attach)
        assert two(c,a,tri(k,s),0)
        print('Attach',i,(a,k,s))
    assert not list(joins)and not list(attach)
    assert two(tri(0,1),0,tri(4,1),0)
def flex(x,y,s,t,b,c):
    def vals(x,y,B):
        a=x/2+q*B*x/2
        b=x/2-(2-r)*x*B/2
        return (y-q*a,a),(y-q*b,-b),a,b
    U,V0,A,B0=vals(x,y,b)
    C,D,E,F=vals(s,t,c)
    P=[V0,C,sub(C,D),O,sub(V0,U)]
    g=min(y-r*B0,r*(A-B0),r*F-q*E)
    h0=(3,2,1,1,3,3,3,2,2,0)
    return P,g,(A,B0,E,F),[norm(sub(P[i],P[j]))-(x,y,s,t)[h]for (i,j),h in zip(pairs(5),h0)]
def example_flex():
    T=tuple(map(R,(11,12,15,16,40,41,42)))
    assert all(dot(T,f)>dot(T,A[33])for f in A if f!=A[33])
    assert all(dot(T[:4],f)>dot(T[:4],W[5][0])for f in W[5][1:])
    Q=model4((T[4],o,o),1)
    Ps=[];Gs=[];bounds=[]
    for a,b in product((R(9,0,100),R(11,0,100)),(R(89,0,100),R(91,0,100))):
        P,g,(I,J,K,L),U=flex(*T[:4],a,b)
        assert min(U)>=0 and g>=R(27,0,40)
        G0=[add(P[2],sub(Q[1],v))for v in Q]
        for u0 in (z,R(1,0,2)):
            X=(J+u0,-J);Y=(u0,z);Z=(r*L-q*K,K)
            E=[sub(A0,B0)for A0,B0 in ((P[0],X),(P[4],X),(X,Y),(P[3],Y),(Z,Y),(P[1],Z),(P[2],Z))]
            assert sum(map(norm,E),z)==dot(T[:4],W[5][0])
            assert all(norm(w)>0 for i,w in enumerate(E)if i!=3 or u0>0)
            assert not any(dot(h,x)==norm(x)and dot(j,x)==norm(x)
                           for x in (E[1],E[4])for h,j in combinations(H,2))
        Ps.append(P);Gs.append(G0)
    h0=(3,2,1,1,3,3,3,2,2,0)
    for (a,b),t in zip(pairs(5),h0):
        if (a,b)not in ((0,1),(0,2),(1,4),(2,4)):continue
        g=max(min(dot(h,sub(P[a],P[b]))-T[t]for P in Ps)for h in H)
        assert g>0
        bounds.append(g)
    M=[]
    for a in (0,1,3,4):
        for b in (0,2,3):
            t=(0,1,2,1,2,2)[pairs(4).index(pair(1,b))]
            M.append(max(min(dot(h,sub(P[a],G0[b]))-T[4+t]for P,G0 in zip(Ps,Gs))for h in H))
    assert min(M)>0
    assert tuple(bounds)==((1979-1386*r)/100,(-1816+1937*r)/100,(21+336*r)/50,R(11))
    assert min(M)==(501-234*r)/20
    assert tuple(dot(T[:4],sub(f,W[5][0]))for f in W[5][1:])==(
        (22*r-31)/2,(22-15*r)/2,57-40*r,(12*r-13)/4,(54-32*r)/7)
    assert dot(T[4:],W[4][1])<dot(T[4:],W[4][0])
    assert A[33]==W[5][0]+W[4][1]
    print('Flex lower bounds',bounds,'extension',min(M))
def split_models(Q):
    return {str(n)+'.'+str(i):[list(t),list(d),list(h),list(min(g))]
            for n in (4,5,6) for i,U in Q[n].items()for t,d,h,S,g in U[:1]}

def examples():
    S=partitions0(8,W)
    for j,E in [(31,(5,9,10,11,17,18,19)),(1,(11,17,24,27,33,35,36)),
                (33,(4,5,7,10,20,21,22)),(50,(2,5,6,14,20,24,25)),(53,(4,5,7,11,23,26,27))]:
        x=tuple(map(R,E));v=dot(x,A[j])
        assert all(dot(x,g)>v for g in A if g!=A[j])
        assert [g for g in S if dot(x,g)<=v]==[A[j]]
        print('Example',j,E,S[A[j]])
def main():
    singles();tritest();examples();example_flex()
    Q=chartcalc();weld(Q)
    assert split_models(Q)==json.loads((ROOT/'split-models.json').read_text(encoding='ascii'))
    cut4()
    print('PASS all split assembly tests')
if __name__=='__main__':main()

"""One-chord transfer to the plane via a Lipschitz extension.
Run with assertions enabled. No optimization software or floating point.
All input histories are regenerated and all linear tests are exact.
"""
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
def cut(W,a,b,i):
    if not W:return W
    D={x:dot(a,x)-b for x in W}
    if min(D.values())>=0:return W
    out={x:m|((1<<i)if D[x]==0 else 0)for x,m in W.items()if D[x]>=0}
    for x in W:
        if D[x]<=0:continue
        for y in W:
            if D[y]>=0:continue
            common=W[x]&W[y]
            if common.bit_count()<6:continue
            if sum(1 for m in W.values()if m&common==common)>2:continue
            v=add(y,mul(-D[y]/(D[x]-D[y]),sub(x,y)))
            assert dot(a,v)==b and v not in out
            out[v]=common|(1<<i)
    return out
def poly(i,L):
    f=suffix(data()[0][i])
    W={(z,)*7:127}
    for j,m in enumerate(f):W[(z,)*j+(1/m,)+(z,)*(6-j)]=255^(1<<j)
    for j,u0 in enumerate(L):W=cut(W,u0,o,8+j)
    assert W
    return W

@lru_cache(None)
def jobs():
    B,K=branch_sets()
    cert=json.loads((ROOT/'transport.json').read_text())
    t,c=graph(star)
    Y=traces(c,B)
    active=verify_rows(B,Y,False,cert,'base')
    after=histories(c,active)
    full=[]
    for j,(i,F)in enumerate(K):
        sol=set(verify_rows(F,active,False,cert,str(j)))
        J=[(t,p)for t,p in after if p in sol]
        full.append((i,F,J))
    return full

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
def build():
    # The actual vertices and their coefficient masks are computed, not imported.
    records=set();classes=[]
    for a,(i,F,J)in enumerate(jobs()):
        L=set(t for tag,p in J for t in sym(tag))
        assert len(L)==16*len(J)==(144,864,144,144,864)[a]
        W=poly(i,F)
        W0=set()
        for tag,p in J:
            V0=cut(W,mul(-1,p),-o,8+len(F))
            A=levels(tag);block=[]
            for x in V0:
                b=tuple(sum(x[:j+1],z)for j in range(7))
                tau=1-dot(p,x)
                assert tau>=0
                B=tuple(b[A[e]]for e in PAIRS)
                assert tau==1-sum(m[e]*B[PAIRS.index(e)]for e in E)
                W0.add((B,tau))
        print('Cell',i,'arm index',a,len(J),'histories',len(W0),'different records',flush=True)
        records.update(W0);classes.append(W0)
    assert len(records)==1303 and sum(int(t>0)for b,t in records)==232
    rows=[];labels=[]
    for b,t in sorted(records):
        target=tuple(b[PAIRS.index(e)]for e in E)+(z,)
        loc=tuple(dot(r0,target)for r0 in M)
        assert dot(force_row(t0),loc)+t==1
        rows.append(loc+b+(t,o))
        labels.append((tuple(i for i,g in enumerate(classes)if (b,t)in g),t>0))
    assert list(map(len,classes))==[196,216,127,478,631]
    return rows,labels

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

def chamber(Q):
    assert 1-q<t0<2*q and min(m.values())>0
    # The support and force rows determined by the uncorrected graph.
    for e,j in h.items():
        for k in ((j-1)%8,(j+1)%8):
            assert Q.check(sub(proj(*e,j),proj(*e,k)))
    options={}
    for i,j in PAIRS:
        if (i,j)in h:continue
        if (i,j)==(1,3):
            for k in range(8):
                a=mul(-1,proj(i,j,k))
                assert Q.rate(a)<0
                assert Q.check(a,demand(i,j),False)
        else:
            found={}
            for k in range(8):
                for g in Q.per_cell(proj(i,j,k),mul(-1,demand(i,j))):
                    found.setdefault(g,k)
            assert len(found)==5
            options[i,j]=''.join(str(found[k])for k in range(5))
    print('Other pairs',options,flush=True)
    T=gen()
    assert len(T)==len(set(T))==132
    assert sorted(e for e in T[38] if e[0]<e[1])==[(1,7),(2,5),(2,6),(2,7),(3,4),(3,5)]
    rows=[witness(row)for row in json.loads((ROOT/'gateforces3.json').read_text())]
    J=set()
    for p in rows:
        assert Q.check(p,ZERO,False,o)
        J.update(i for i,T0 in enumerate(T)if good(p,T0))
    assert J==set(range(132))-{38}
    print('Force rows',len(rows),'cover all',len(J),'alternative topologies.',flush=True)
    assert len(rows)==36
    # Identify the planted directions and capacities directly on the surviving tree.
    headed='6447607607207'
    assert len( headed)==len(T[38])
    for t in (1-q,2*q):
        F=force_row(t)
        assert good(F,T[38]) and add(*(force(j,t)for j in d))==O
        for (i,j),k in zip(T[38],map(int,headed),strict=True):
            y=add(*(force(d[a],t)for a in range(i,j+1)))
            assert dual(y)==1 and y==force(k,t)
    assert Q.check(force_row(t0))
    assert max(-Q.rate(proj(*e,k)) for e in PAIRS for k in range(8))==16+12*r
    for s in range(3):
        for k in range(4):
            if (s,k)==(0,0):continue
            a=sub(force0(s,k,1-q),force0(s,k,2*q))
            assert Q.check(a) or Q.check(mul(-1,a))
    print('PASS. The pure leaf word is forced.',flush=True)

def central(rows):
    lower=[min((b[14+PAIRS.index((1,3))]-dot(proj(1,3,k),b[:14]))/(b[-2])for b in rows if b[-2]>0)for k in range(8)]
    print('All central projections, minimum ratio',min(lower),flush=True)
    assert min(lower)==3+r
    x=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
    A,J,D0,B=data()
    lo=(1754+995*r)/14;Q0=(306+103*r)/2
    assert lo==min(dot(f,x)for f in A)
    P=targets(A,J,D0)
    y=tuple(a-b for a,b in zip(x,(z,)+x[:-1]))
    assert Q0==min([dot(v,y)for v in B]+[max(dot(a,y),dot(b,y))for a,b in P])
    assert lo<Q0
    # Reconstruct every tied minimizing assignment on this witness.
    Y=set()
    for a,(idx,F,J)in enumerate(jobs()):
        if min(dot(v,y)for v in F)<Q0:continue
        for tag,p in J:
            if dot(p,y)!=lo:continue
            L=levels(tag)
            Y.add(tuple(x[L[e]]for e in PAIRS))
    print('Tied minimizing assignments',len(Y),flush=True)
    assert len(Y)==1
    insertion='25671034'
    assert tuple(x[max(insertion.index(str(i)),insertion.index(str(j)))-1]for i,j in PAIRS)in Y
    for b in Y:
        target=tuple(b[PAIRS.index(e)]for e in E)+(z,)
        loc=tuple(dot(mr,target)for mr in M)
        gap=b[PAIRS.index((1,3))]-max(dot(proj(1,3,k),loc)for k in range(8))
        assert gap==(3+r)*(Q0-lo), (gap,(3+r)*(Q0-lo))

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

@lru_cache(None)
def apart(i,heads):
    for w in V+H:
        if all(dot(H[k],w)<=0 for k in heads):
            if min(dot(force(d[i],t),w)for t in (1-q,2*q))>norm(w)/3:return True
    return False

def reject(Q,C,S,n,U):
    p=C[n]
    if not any(allcircs(S,n)):return 'no balance'
    # The force at p uses only retained old headings. The nearest spoke is uncharged.
    J=tuple((k+4*int(p==e[1]))%8 for e,k in h.items()if p in e and e not in U)
    if apart(p,J):return 'nearest terminal'
    for j,t in zip(C,S):
        if j==p:continue
        for k,g in enumerate(H):
            a=min(dot(g,V[t]),dot(g,V[(t+1)%8]))
            b=max(z,dot(g,V[S[n]]),dot(g,V[(S[n]+1)%8]))
            if a>=b and Q.check(proj(p,j,k),mul(a-b,demand(p,j))):
                return 'two rays'
    for I,w in allcircs(S,-1):
        assert add(*(mul(s,H[S[k]])for k,s in zip(I,w)))==O
        a=add(*(mul(s,proj(p,C[k],S[k]))for k,s in zip(I,w)))
        b=add(*(mul(s,demand(p,C[k]))for k,s in zip(I,w)))
        if Q.check(a,b):return 'circuit'
    return 'remaining'

def checkfans(Q):
    chain_count=fan_count=0
    log=Counter()
    for a in range(8):
        for C in chains(a):
            chain_count+=1
            U=omitted(C)
            for S in fans(C):
                fan_count+=1
                for n in range(len(C)):
                    r=reject(Q,C,S,n,U)
                    log[r]+=1
                    if r=='remaining':print('CHECK',C,S,n,flush=True)
    print('Chains',chain_count,'headings',fan_count,'nearest choices',sum(log.values()),flush=True)
    print('Fan exclusions',log,flush=True)
    assert chain_count==76 and fan_count==801 and sum(log.values())==4089
    assert log==Counter({'two rays':2216,'nearest terminal':1103,'no balance':495,'circuit':275})
def main():
    rows,labels=build()
    Q=Tests(rows,labels)
    central(rows)
    chamber(Q)
    checkfans(Q)
    print('PASS. All one-chord transfer inequalities hold.')
if __name__=='__main__':main()

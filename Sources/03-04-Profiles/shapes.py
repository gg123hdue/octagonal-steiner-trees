"""Small data certificate for the entire image of the absolute loss parameters."""
from price_tables import *

def unit(k,n):return tuple(o*int(k==j)for j in range(n))
def rowreduce(rows):
    """RREF omitting zero rows and a pivot column list."""
    A=list(rows);P=[]
    for j in range(len(A[0])):
        r0=len(P)
        i=next((i for i in range(r0,len(A))if A[i][j]!=0),None)
        if i is None:continue
        P.append(j)
        A[r0],A[i]=A[i],A[r0]
        A[r0]=mul(1/A[r0][j],A[r0])
        for i in range(len(A)):
            if i!=r0 and A[i][j]!=0:A[i]=sub(A[i],mul(A[i][j],A[r0]))
    return A[:len(P)],P
def rank(M):return len(rowreduce(M)[0])if M else 0
def one_null(M):
    R0,P=rowreduce(M)
    n=len(M[0]);assert len(P)==n-1
    j,=set(range(n))-set(P)
    v=tuple(o if k==j else -R0[P.index(k)][j]for k in range(n))
    assert all(dot(v,w)==0 for w in M)
    return v
def map0(M,x):return tuple(dot(v,x)for v in M)
def transpose(X):return list(zip(*X,strict=True))
def norm0(v):
    c=next(t for t in v if t!=0)
    return mul(1/abs(c),v)

def eta(i,j):
    w,v,k=raw(i,'A',j)
    return mul(1/a0[j],sub(tails(v),tails(w)))
def uncut(i):
    f=tails(F[i])
    a=1 if i==40 else 2
    H={k:sub(tails(b),f)for k,b in enumerate(F)if i!=k}
    H.update({'g7':sub(tails(contact(i,2)),f),'g0':sub(tails(contact(i,3)),f),
              'H41':sub(tails(SINGLES[-1]),f)})
    E=[eta(i,a),eta(i,a+1)]
    assert all(t[6]>=0 for t in H.values()) and all(v[6]==0 for v in E)
    return H,E
def source(i):
    H,E=uncut(i)
    M=([unit(3,7),unit(4,7)]if i==40 else[])+E+[unit(6,7)]
    G={f'd{k+1}':unit(k,7)for k in range(7)}
    G.update({k:t[:-1]+(-o,)for k,t in H.items()if t[6]==0})
    assert rank(M)==len(M)
    return M,G

def projected_row(M,G,tags):
    # Positive linear combination of t named rows which factors through M.
    U=[G[k]for k in tags]
    w=one_null(transpose(U+[mul(-1,v)for v in M]))
    if w[0]<0:w=mul(-1,w)
    c=w[:len(U)];v=w[len(U):]
    assert min(c)>0 and map0(transpose(U),c)==map0(transpose(M),v)
    return norm0(v)
def rays(F0):
    # Use the section given by sum of the nonnegative coordinates = 1.
    n=len(F0[0])
    W={unit(j,n) for j in range(n)}
    R0=[unit(j,n)for j in range(n)]
    for v in F0:
        D={w:dot(w,v)for w in W}
        keep={w for w,d in D.items()if d>=0}
        E0={w:[b for b in R0 if dot(b,w)==0]for w in W}
        for a in W:
            if D[a]<=0:continue
            for b in W:
                if D[b]>=0:continue
                if rank([h for h in E0[a]if h in E0[b]])==n-2:
                    keep.add(add(a,mul(-D[a]/(D[b]-D[a]),sub(b,a))))
        W=keep;R0.append(v)
    return sorted(map(norm0,W))
def readback(i,cert):
    subsets,lifts=cert
    M,G=source(i)
    P=[projected_row(M,G,t)for t in subsets]
    assert len(P)==len(set(P))==(20 if i==40 else 4)
    assert P==sorted(P)
    V0=rays(P)
    n=len(M)
    assert rank(V0)==n and len(V0)==(38 if i==40 else 4)

    if i==40:
        assert P[-4:]==[unit(4,5),(z,z,z,o,-3-r),unit(1,5),unit(0,5)]
        assert P[-5]==(-o,z,(1+r)/5,z,(-1835-1307*r)/35)
        assert all(len(t)==3 and 13 in t for t in subsets[:16])
        assert all(v[2]>=0 and v[3]>=0 and v[2]+v[3]>0 for v in P[:16])
    else:
        assert P==[(-o,1+r,-154-109*r),(z,z,o),(z,o,-69-49*r),(o,z,-3-r)]
    # Thus the orthant constraints used to initialize rays() are implied.
    for v in P:
        assert min(dot(v,w)for w in V0)>=0
        assert rank([w for w in V0 if dot(v,w)==0])==n-1
    for v,mask in zip(V0,lifts,strict=True):
        x=one_null([G[k]for k in mask])
        if min(x)<0:x=mul(-1,x)
        assert min(map0(list(G.values()),x))>=0 and min(x)>=0
        assert norm0(map0(M,x))==v
        assert all(dot(G[t],x)==0 for t in ([13]if i==40 else[31,47]))
    print('cell',i,'facets',len(P),'rays with exact lifts',len(V0))

anchors={
 40:(13,((3906+2511*r)/34,(4847-227*r)/34,93,0,0,379,1)),
 41:(12,((15013+7219*r)/17,(-11350+49095*r)/34,229,119,1030,277,1)),
 43:(14,((3906+2511*r)/34,(1395+2139*r)/17,(-383+2883*r)/34,107,93,0,0))}
def anchor(i):
    H,(a,b)=uncut(i)
    l,X=anchors[i]
    T={40:[3,4],41:[],43:[5]}[i]
    M=[unit(k,7) for k in T]+([a,b] if i==43 else[sub(b,a)])+[H[l]]
    assert rank(M)==len(M)
    assert all(dot(v,X)==0 for v in M)
    assert all(t>0 for j,t in enumerate(X)if j not in T and (j!=6 or i!=43))
    if i==43:
        assert all(d[6]==0 for d in M)
        assert rank([d[:6]for d in M])==4
    if i!=43:assert dot(a,X)>0
    assert all(dot(t,X)>0 for k,t in H.items()if k!=l and not(i==43 and k in ('g0','g7')))
    print('cell',i,'anchor',l,'rank',len(M))

def main():
    assert (1/a0[1],1/a0[2],1/a0[3])==((4+3*r)/2,3+r,6*r-4)
    assert (2-r)/(1/a0[2]-1/a0[1])==2
    assert q/(1/a0[3]-1/a0[2])==3+2*r
    assert (q+9*r-12)/(1/a0[3]-1/a0[2])==9+5*r
    assert 6*q-r==5*r-6 and q<5*r-6<10*r-13
    for i in (40,41,43):
        anchor(i)
        if i!=43:
            data=json.loads((ROOT/('sourcefaces%d.json'%i)).read_text())
            readback(i,data)
    print('PASS absolute loss shapes, including the two inverse projections.')
if __name__=='__main__':main()

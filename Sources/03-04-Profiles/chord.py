"""The 96 singles, six pairs and distinguished contact graph."""
from profiles import *
star=('36447002','126534','2313643547653')
d,tri,h=info(star)
def lifted(A):
    X=[[z]*7 for _ in range(7)]
    for i in range(7):
        X[i][i]=o
        if i>0:X[i][i-1]=-o
    E=(40,41,43)
    s=((0,1,2,3,5),(0,1,4,5,2),(0,3,4,5,1))
    G={}
    for j,I in zip(E,s):
        pair=[]
        for C,H in [(2+3*r,(4-7*r,r-2,r,-5*r,4-r)),(12-4*r,(4-6*r,10*r-16,10*r-16,z,20-16*r))]:
            T=[z]*7
            for k,v in zip(I,H):T[k]=v
            T[5]+=C
            pair.append(add(A[j],mul(o/28,T)))
        G[j]=pair
    c,d,e,t=(8-5*r)/7,(3-r)/7,(4*r-5)/7,(13*r-18)/28
    H={40:(add(A[40],mul(c,X[3])),add(G[40][1],mul(-e,X[3]),mul(-d,X[4]))),
        41:(add(A[41],mul(t,X[2])),),
        43:(add(A[43],mul(c,X[5])),add(G[43][1],mul(-e,X[5])))}
    return G,H
def data():
    A=[decode(x)for x in (ROOT/'rowsd5.dat').read_text().splitlines()]
    G,H=lifted(A)
    B=[suffix(f) for j,f in enumerate(A)if j not in G]
    B+=[suffix(H[41][0])]
    assert len(B)==len(set(B))==96
    return A,G,H,B

def bigger(A,B):return all(x>=y for x,y in zip(A,B,strict=True))

def targets(A,G,H):
    P=[(i,A[i],G[i][1])for i in G]+[(43,A[43],G[43][0])]
    P.extend((i,*H[i])for i in (40,43))
    T={(suffix(x),suffix(y)):3 if y==G[i][0]else 2 for i,x,y in P}
    assert len(T)==6
    return T

def redundant(A,G,H):
    # One extra pair is lower than all 96 linear terms somewhere.
    # Its FIRST entry is at least f41 and dominates a convex average
    # of three retained single terms and the second arm of pair 41.
    c,e=(8-5*r)/7,(4*r-5)/7
    gap=(z,z,z,z,-o,o,z)
    x,y=add(A[41],mul(c,gap)),add(G[41][1],mul(-e,gap))
    l=[490-42*r,264+164*r,16+25*r,224-147*r]
    w=[H[41][0],A[47],A[37],G[41][1]]
    assert min(l)>0 and sum(l)==994
    assert bigger(suffix(x),suffix(A[41]))
    assert bigger(suffix(mul(994,x)),suffix(add(*(mul(t,v)for t,v in zip(l,w)))))
    return suffix(x),suffix(y)


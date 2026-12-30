"""Read exact sparse certificates. No LP, vertex or tree enumeration.
Usage: python -BS check_upper.py [directory_with_rowsd5.dat] [upper.json]
All indices are zero-based except negative order slots in the peak table.
"""
from pathlib import Path
from itertools import combinations
import json, sys
from octfield import K, U, Z, R, q, u, row, parse, dot, mix, scale, sub, add, suffix, eye
from upper_form import SPECIAL, COEFF, X, PEAK, BASIS, price_rows

DIR=((U,Z),(u,u),(Z,U),(-u,u),(-U,Z),(-u,-u),(Z,-U),(u,-u))
G=((U,q),(q,U),(-q,U),(-U,q),(-U,-q),(-q,-U),(q,-U),(U,-q))
E=eye(7)
PAIRS=list(combinations(range(8),2))
assert all(max(dot(g,v) for g in G)==1 for v in DIR)

def conic(H,targets,cert):
    """Subtract the given nonnegative row combination and check residual gaps."""
    assert len(H) and len(targets)
    d=len(H[0])
    assert d in (7,8) and all(len(t)==d for t in list(H)+list(targets))
    seen=set()
    for idx,lam in cert:
        assert type(idx)==int and 0<=idx<len(targets) and idx not in seen
        seen.add(idx)
        for j,w in lam:
            w=parse(w)
            assert type(j)==int and 0<=j<len(H) and w>0
            targets[idx]=sub(targets[idx],scale(w,H[j]))
    for i,t in enumerate(targets):
        assert min(suffix(t[:7])+t[7:])>=0,(i,t)

def lift(i,R,J):
    def a(j):return sub(R[j],R[i])+(-U,)
    return [a(j) for j in J],[a(j) for j in range(100) if j not in J and j!=i]

def domain(A,R,faces,i,j):
    if i==-1:
        return [sub(f,A[j]) for k,f in enumerate(A) if k!=j],A[j]
    g=R[i][j]
    return [sub(R[i][k],g) for k in faces[i] if k!=j]+[sub(g,A[i])],g

def positions(arcs):
    """Traverse an abstract tree with terminals 0,...,7. Each component is a row."""
    n=len(arcs)+1
    assert 8<=n<=14
    adj=[[] for _ in range(n)]
    for a,b,d,c in arcs:
        assert all(type(k)==int for k in (a,b,d)) and 0<=a<n and 0<=b<n and 0<=d<8 and len(c)==7
        adj[a].append((b,d,c))
        adj[b].append((a,(d+4)%8,c))
    O=(Z,)*7
    P={0:(O,O)}
    work=[0]
    while work:
        a=work.pop()
        for b,d,c in adj[a]:
            z=tuple(add(v,scale(t,c)) for v,t in zip(P[a],DIR[d]))
            if b in P:assert P[b]==z
            else:
                P[b]=z
                work.append(b)
    assert len(P)==n
    return {p:tuple(sub(v,w) for v,w in zip(P[p[1]],P[p[0]])) for p in PAIRS}

def merges(edges):
    assert len(edges)==7
    parent=list(range(8))
    rank={}
    for k,e in enumerate(edges):
        assert e in PAIRS
        a,b=map(parent.__getitem__,e)
        assert a!=b
        for p in PAIRS:
            if {parent[t] for t in p}=={a,b}:rank[p]=k
        parent=[a if t==b else t for t in parent]
    assert len(rank)==28
    return rank

def drawing(i,j,g,arcs,edges,supports,R):
    assert len(supports)==28 and mix([U]*len(arcs),[c for a,b,d,c in arcs])==g
    V=positions(arcs)
    H=merges(edges)
    targets=[c for a,b,d,c in arcs]
    for p,(h,w) in zip(PAIRS,supports):
        if i==-1 and j in SPECIAL and p==(1,3):
            assert H[p]==5 and h==-1 and w==0
            for t,m in [(0,98),(7,99)]:
                assert add(g,scale(COEFF[t],sub(E[5],mix(G[t],V[p]))))==R[j][m]
        else:
            assert type(h)==int and 0<=h<8 and 0<=w<=1
            dual=add(scale(U-w,G[h]),scale(w,G[(h+1)%8]))
            targets.append(sub(mix(dual,V[p]),E[H[p]]))
    for k,p in enumerate(edges):
        targets.extend(sub(E[k],mix(normal,V[p])) for normal in G)
    return targets

def equalities(A,R,witnesses):
    # The three exceptional base cells each have an interior exact drawing.
    assert len(witnesses)==3
    for i,z in zip(SPECIAL,witnesses):
        x=row(z)
        assert len(x)==len(set(x))==7 and tuple(sorted(x))==x and x[0]>0
        a=dot(A[i],x)
        assert min(dot(f,x) for j,f in enumerate(A) if i!=j)>a
        assert min(dot(g,x) for g in R[i][98:])<=a
    # A tie between exceptional minima also has an ordinary minimizer.
    for i,j,t,combo in [
      (40,41,K(-4,3,4),{12:K(34,-23,14),13:K(-36,26,14),47:K(16,-3,14)}),
      (40,43,K(44,-31,4),{12:K(34,-23,28),14:K(-38,29,28),49:K(32,-6,28)}),
      (41,43,K(1,0,9),{42:U})]:
        assert 0<t<1 and min(combo.values())>0 and sum(combo.values())==1
        assert set(combo).isdisjoint(SPECIAL)
        target=mix((t,1-t),[A[i],A[j]])
        assert min(suffix(sub(target,mix(list(combo.values()),[A[k] for k in combo]))))>=0

def peaks(A,R,cert):
    # For each row, check a positive dual, a two-sided inverse and all primal inequalities.
    assert len(cert)==3
    O=[E[0]]+[sub(E[j],E[j-1]) for j in range(1,7)]
    for i,J,a,(dual,inverse) in zip(SPECIAL,BASIS,PEAK,cert):
        C=[R[i][k] if k>=0 else O[-1-k] for k in J]
        b=tuple(U if k>=0 else Z for k in J)
        y=row(dual)
        M=list(map(row,inverse))
        assert [mix(w,M) for w in C]==[mix(w,C) for w in M]==E
        x=tuple(dot(w,b) for w in M)
        assert min(y)>0 and mix(y,C)==A[i] and dot(y,b)==a
        assert x[0]>0 and tuple(sorted(x))==x
        assert dot(A[i],x)==a<1 and min(dot(g,x) for k,g in enumerate(R[i]) if k!=i)==1
        if i==40:assert scale(36209,x)==X
    assert PEAK[0]<PEAK[2]<PEAK[1]<1
    assert U/PEAK[0]-1==K(87558,-61904,78319)

def branches(i,j):
    if i==-1 and j==50:
        a,b,c=E[:3]
        A=add(sub(c,scale(R,b)),scale(2-R,a))
        B=sub(scale(3-3*u,a),scale(q,b))
        return [[A],[scale(-1,A),B],[scale(-1,A),scale(-1,B)]]
    if i==-1 and j==58:
        C=sub(scale(R,E[0]),E[1])
        return [[C],[scale(-1,C)]]
    return [[]]

def verify(src,archive):
    A,R=price_rows(src)
    cert=json.loads(Path(archive).read_text())
    equalities(A,R,cert['interior'])
    peaks(A,R,cert['peak'])
    print('PASS. Interior, tie, three positive dual and unique peak checks.')
    faces={}
    clauses=counts=0
    for i,J,proof in cert['lift']:
        assert i in SPECIAL and i not in faces
        assert len(J)==len(set(J)) and all(type(k)==int and 0<=k<100 and k not in SPECIAL for k in J)
        H,L=lift(i,R[i],J)
        conic(H,L,proof)
        faces[i]=J
        clauses+=len(L)
    assert [len(faces[i]) for i in SPECIAL]==[14,9,22]
    print('PASS. Reduced corrections',faces,'omitted rows',clauses)
    todo={(-1,j) for j in range(98)}|{(i,j) for i,J in faces.items() for j in J}
    todo={(i,j,t) for i,j in todo for t in range(len(branches(i,j)))}
    for i,j,t,T,L,P,proof in cert['drawings']:
        todo.remove((i,j,t))
        H,g=domain(A,R,faces,i,j)
        H=H+branches(i,j)[t]
        arcs=[(a,b,d,row(z)) for a,b,d,z in T]
        edges=list(map(tuple,L))
        supports=[(h,parse(w)) for h,w in P]
        tests=drawing(i,j,g,arcs,edges,supports,R)
        conic(H,tests,proof)
        counts+=len(tests)
    assert not todo
    print('PASS. All',len(cert['drawings']),'drawings,',counts,'arm and distance inequalities.')

if __name__=='__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else '.',sys.argv[2] if len(sys.argv)>2 else 'upper.json')

"""Eight-mark lifts for the 151 upper drawings. Exact, standard library.
Run with assertions enabled. A normal replay imports no search procedure.
"""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import json,sys,hashlib
from check_upper import verify,branches,domain,DIR as V,drawing,conic
from check_switch import expanded
from upper_form import price_rows
from octfield import K,row,sub,scale,suffix,mix,parse
if not __debug__:raise RuntimeError('Keep assertions enabled')
ROOT=Path(__file__).resolve().parent
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def key(i,j,k,p):return ','.join(map(str,(i,j,k,p)))
def comps(T):
    G=defaultdict(dict)
    for a,b,d,*rest in T:
        assert b not in G[a]
        G[a][b]=d;G[b][a]=(d+4)%8
    assert set(G)==set(range(len(T)+1))
    # Validate the abstract tree separately before following any path.
    seen=set();todo=[(0,-1)]
    while todo:
        a,b=todo.pop()
        assert a not in seen;seen.add(a)
        todo.extend((x,a)for x in G[a]if x!=b)
    assert seen==set(G)
    assert all(len(G[i])==3 for i in G if i>=8)
    A=defaultdict(set)
    for i in range(8):
        for j in G[i]:
            Q=[(i,j)]
            while Q:
                a,b=Q.pop()
                if b<8:
                    A[i,j].add(b);continue
                Q.extend((b,c)for c in G[b]if c!=a)
    U=[]
    for (i,j),M0 in A.items():
        if i>min(M0):continue
        M=set(M0)|{i}
        H={}
        for p in sorted(M):
            a,b=next((p,x)for x in G[p]if A[p,x]==M-{p})
            seq=[(a,b,G[a][b])]
            tot=0
            while b>=8:
                d=G[b][a]
                c=min((x for x in G[b]if x!=a),key=lambda x:(d-G[b][x])%8)
                u=(G[b][c]-G[a][b])%8
                assert u in (1,2)
                tot+=u;seq.append((b,c,G[b][c]))
                a,b=b,c
            H[p]=b,tot,seq
        assert len(H)>=3
        # The left turns give a single tour traversing every arm both ways.
        Q=[];x=i
        for q in H:
            Q.append(x);x=H[x][0]
        assert x==i and set(Q)==M
        U.append(H)
    D=Counter((a,b)for H in U for c,w,t in H.values()for a,b,d in t)
    assert D==Counter((a,b)for a in G for b in G[a])
    assert all({(G[i][b]-G[i][a])%8 for a in G[i] for b in G[i]if a!=b}<={2,3,5,6}
               for i in G if i>=8)
    assert sum(len(H)-1 for H in U)==7
    return U

def sides(C,p):
    v=next(q for q in C if C[q][0]==p)
    i=[(b,a,(d+4)%8)for a,b,d in C[v][2][::-1]]
    j=C[p][2]
    return i,j
def paths(T,F):
    Z={(c,d):row(w)for a,b,j,w in T for c,d in ((a,b),(b,a))}
    assert len(Z)==2*len(T)
    for Y in F:
        for p,(b,t,S)in Y.items():
            assert 1<=t<=6
            v,w=V[S[0][2]],V[S[-1][2]]
            weights=([det(v,V[d])for a,c,d in S],[det(V[d],w)for a,c,d in S])
            assert all(sum(B)>0 for B in weights)
            if t<=4:assert all(min(B)>=0 for B in weights)
            yield p,t,tuple(mix(B,[Z[a,c]for a,c,d in S])for B in weights)
def bridge(P,Q):
    D=[det(V[a],V[b])for _,_,a in P for _,_,b in Q]
    return min(D)>=0 and sum(D)>0
def assemble(F,pos):
    J=[];used=set()
    for (i,C),(j,D) in combinations(enumerate(F),2):
        I=set(C)&set(D)
        if not I:continue
        p,=I
        L,R=sides(C,p);A,B=sides(D,p)
        # The chord at p points toward L and arrives from R. The new
        # face can fill the sector from R to A or the one from B to L.
        def chosen(X,Y):
            return bridge(X,Y) and any((a,b)in pos and (c,d)in pos and det(V[e],V[f])>0
                          for a,b,e in X for c,d,f in Y)
        test=chosen(R,A),chosen(B,L)
        assert any(test)
        # Prefer the first sign. Both joins in each triple chart can
        # then use distinct boundary edges of the middle component.
        X,Y=(R,A)if test[0]else(B,L)
        E={tuple(sorted((p,t[-1][1])))for t in (X,Y)}
        assert len(E)==2 and not used&E
        used.update(E)
        J.append((p,test))
    assert len(J)==len(F)-1 and len(set(p for p,t in J))==len(J)
    return J
def strict_arms(i,j,k,T,P,D,cert,counts):
    # An arm is certified positive whenever the residual first suffix
    # is positive. Eight supplementary records certify the remaining
    # internal arms. Only this sufficient subset of terminal arms is used.
    pos=set()
    M=dict(P)
    for l,(a,b,d,c)in enumerate(T):
        assert a>=8
        y=row(c)
        for v,w in M.get(l,[]):y=sub(y,scale(parse(w),D[v]))
        assert min(suffix(y))>=0
        if b>=8 and suffix(y)[0]==0:
            y=row(c)
            proof=cert.pop((i,j,k,l))
            for u,w in proof:
                v=parse(w);assert v>0 and 0<=u<len(D)
                y=sub(y,scale(v,D[u]))
            assert min(suffix(y))>=0 and suffix(y)[0]>=K(1,0,2)
        if suffix(y)[0]>0:
            pos.update(((a,b),(b,a)))
            counts[b<8]+=1
        else:assert b<8
    return pos
SOURCES={'upper.json':'66bfbf8b6a0770357531529e3971adb9ca673c3167fade074a1ffca5153b8f39',
         'switch.json':'6a5ae65fc2f0075fa4ff1be0564698d065cd851a305aa6a3ca1605a28a102830',
         'rowsd5.dat':'f9b58dc966e9328e45e14d40901474724f73ef442bdae231eae465f6b2464ddd'}
def switch_rows():
    # Use the exact domains and order of source/check_switch.py.
    todo={(i,j):(g,D)for i,j,g,D in expanded(ROOT)}
    S=json.loads((ROOT/'switch.json').read_text(encoding='ascii'))
    assert [(p[0],p[1])for p in S]==[(40,0),(40,1),(41,0),(43,0),(43,1)]
    inc=[];n=0
    for i,j,T,L,W,P in S:
        g,D=todo.pop((i,j))
        arcs=[(a,b,d,row(w))for a,b,d,w in T]
        Z=drawing(i,j,g,arcs,list(map(tuple,L)),[(h,parse(w))for h,w in W],None)
        conic(D,Z,P)
        n+=len(Z)
        inc.append((i,j,-1,T,L,W,P,D))
    assert not todo and n==485
    print('PASS. All 5 switch drawings, 485 sign and distance inequalities.')
    return inc
def checks():
    for name,h in SOURCES.items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==h
        print(name,h)
    path=ROOT/'upper.json';verify(ROOT,path)
    A,R=price_rows(ROOT)
    U=json.loads(path.read_text(encoding='utf8'))
    faces={i:J for i,J,proof in U['lift']}
    cert={
        '-1,39,0,7;0':["arm",[[8,"3:-1:7"]]],
        '-1,40,0,2;0':["domain",[[8,"1:1:10"],[23,"-5:9:10"],[79,"7:5:5"]]],
        '-1,41,0,2;0':["domain",[[11,"-7:7:3"],[38,"-2:2:3"],[67,"4:-1:1"]]],
        '-1,42,0,2;0':["domain",[[48,"4:3:2"],[61,"4:3:2"]]],
        '-1,43,0,2;0':["domain",[[48,"4:3:2"],[61,"4:3:2"]]],
        '-1,45,0,2;0':["domain",[[48,"4:3:2"],[61,"4:3:2"]]],
        '-1,66,0,7;0':["arm",[[12,"10:-7:2"]]],
        '-1,76,0,3;1':["arm",[[8,"3:-2:1"]]],
        '-1,9,0,7;0':["arm",[[8,"3:-1:7"]]],
        '-1,91,0,3;0':["arm",[[12,"-1:1:1"]]],
        '40,0,-1,2;0':["arm",[[6,"3:-2:1"]]],
        '40,1,-1,2;0':["arm",[[8,"10:-7:2"]]],
        '40,1,-1,2;1':["arm",[[5,"3:-2:3"]]],
        '40,99,0,2;0':["domain",[[0,"213:27:205"],[3,"208:210:205"],[13,"578:895:820"]]],
        '40,99,0,2;1':["arm",[[5,"3:-2:3"]]],
        '41,0,-1,2;0':["domain",[[11,"-7:7:3"],[38,"-2:2:3"],[67,"4:-1:1"]]],
        '41,42,0,2;0':["domain",[[0,"-2:14:97"],[2,"79:29:97"],[4,"2:1:1"],[8,"157:162:97"]]],
        '41,99,0,2;0':["domain",[[0,"106:86:127"],[8,"-218:415:508"]]],
        '43,0,-1,2;0':["arm",[[6,"3:-2:1"]]],
        '43,42,0,2;0':["domain",[[8,"4:3:2"],[12,"4:3:2"]]],
        '43,45,0,2;0':["domain",[[8,"4:3:2"],[12,"4:3:2"]]],
        '43,98,0,2;0':["domain",[[9,"10:8:7"],[13,"4:3:2"],[21,"90:9:14"]]],
        '43,99,0,2;0':["arm",[[5,"59:-41:17"],[12,"-16:14:17"]]],
    }
    labels=[
        [[40,99,0,11],[[13,"11:-1:2"]]],
        [[41,99,0,11],[[8,"11:-1:2"]]],
        [[43,44,0,10],[[0,"6:4:1"],[2,"2:2:1"]]],
        [[43,46,0,10],[[0,"6:4:1"],[2,"2:2:1"]]],
        [[43,98,0,11],[[21,"15:5:4"]]],
        [[43,99,0,11],[[21,"11:-1:2"]]],
        [[40,1,-1,11],[[99,"11:-1:2"]]],
        [[43,1,-1,11],[[99,"11:-1:2"]]],
    ]
    positive={tuple(key0):v for key0,v in labels}
    assert len(positive)==len(labels)==8
    counts=Counter();tags=set()
    records=Counter();turns=Counter();joints=Counter();proofs=Counter()
    assert len(U['drawings'])==146
    X=[(i,j,k,T,L,W,P,domain(A,R,faces,i,j)[0]+branches(i,j)[k])for i,j,k,T,L,W,P in U['drawings']]
    for i,j,k,T,L,W,P,D in X+switch_rows():
        assert (i,j,k)not in tags
        tags.add((i,j,k))
        F=comps(T);records[tuple(sorted(map(len,F)))]+=1
        pos=strict_arms(i,j,k,T,P,D,positive,counts)
        for p,t in assemble(F,pos):joints[t]+=1
        for p,t,L in paths(T,F):
            turns[t]+=1
            if t<=4:continue
            S=[row(w)for a,b,d,w in T]
            for l,T0 in enumerate(L):
                tag=key(i,j,k,p)+';'+str(l)
                if min(suffix(T0))>=0:
                    proofs['free',0]+=1;continue
                name,P=cert.pop(tag)
                assert name in ('arm','domain')and P
                C=S if name=='arm'else D
                for a,b in P:
                    v=parse(b);assert 0<=a<len(C) and v>0
                    T0=sub(T0,scale(v,C[a]))
                assert min(suffix(T0))>=0
                proofs[name,len(P)]+=1
    assert not cert
    assert not positive and counts==Counter({False:619,True:1120})
    print('Positive arms internal/terminal',counts[False],counts[True])
    print('Shapes',dict(sorted(records.items())))
    print('Path turns',dict(sorted(turns.items())))
    print('Endpoint witnesses',dict(sorted(proofs.items())))
    print('Join choices',dict(sorted(joints.items())))
    assert records==Counter({(8,):85,(4,5):46,(3,6):18,(3,3,4):2})
    assert sum(turns.values())==sum(8+(len(k)-1)for k,v in records.items()for j in range(v))
    assert sum(joints.values())==68 and sum(proofs.values())==78
    print('PASS all 151 charts admit eight-mark lifts')
if __name__=='__main__':checks()

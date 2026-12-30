"""Exact price with free labels and prescribed development.
The four old checks use the same generous neighborhood as barrier.py.
The nearest-leaf check here is for a unit Lipschitz constant.
"""
from simplex import *

def reject(Q,C,S,n,U):
    p=C[n]
    if not any(allcircs(S,n)):return 'no balance'
    # The force at p uses only retained old headings. The nearest spoke is uncharged.
    J=tuple((k+4*int(p==e[1]))%8 for e,k in h.items()if p in e and e not in U)
    if all(dot(H[k],V[d[p]])<=0 for k in J):return 'nearest terminal'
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

def final_test(C,S,n,U):
    p=C[n]
    assert p in(2,7)
    e=(1,7)if p==7 else (2,7)
    assert e in U
    a=tuple(row[E.index(e)]for row in M)
    assert tuple(dot(x,a)for x in D)==unit(E.index(e),13)
    assert dot(sub(F1,F0),a)==0
    P=set();N0=set()
    for j,t in enumerate(S):
        if j==n:continue
        assert (3<=t<=7 if p==7 else t in (7,0,1,2,3))
        if t==3:P.add(C[j])
        if t==7:N0.add(C[j])
    assert P and N0
    if p==7:assert P=={0}and N0<={5,6}
    else:assert P=={1}and N0=={5}
    for i in P:
        for j in N0:
            assert dot(proj(i,j,3),a)==((5-4*r)/7 if (i,j)==(0,5)else z)
    return p
def verify_fans(Q):
    out=Counter()
    chains0=n0=0
    for a in range(8):
        for C in chains(a):
            chains0+=1
            U=omitted(C)
            for S in fans(C):
                n0+=1
                for n in range(len(C)):
                    w=reject(Q,C,S,n,U)
                    if w=='remaining':w=final_test(C,S,n,U)
                    out[w]+=1
    print('Fan checks',chains0,n0,sum(out.values()),out)
    assert (chains0,n0,sum(out.values()))==(76,801,4089)
    assert out==Counter({'two rays':2883,'no balance':495,'circuit':371,'nearest terminal':329,2:3,7:8})

# Small integral separating objectives, indexed first by the 15 simplex
# generators and then by individual moves in lexicographic order.
NORMALS={0: (0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
1: (-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
2: (0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0),
3: (0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0),
4: (0, 0, 0, 0, 1, -1, 0, -2, 0, 2, 0, 0, 0, 0),
5: (0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0),
6: (0, 0, -2, 0, 2, 0, 0, 0, 2, -1, -1, 0, 0, 0),
7: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0),
8: (0, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0),
9: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -1, 0, 0),
10: (1, 0, 0, -2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1),
11: (-3, -3, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 1, 4),
12: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 6, 0),
13: (0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0),
14: (0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, -1, 0, 0),
15: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0),
21: (0, 2, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0),
22: (0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0),
23: (4, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
24: (20, 20, -20, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
25: (0, 3, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
26: (-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0),
29: (1, -5, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3),
30: (2, -2, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0),
31: (0, 0, 3, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0),
32: (0, 0, 4, 4, 0, -1, 0, 0, 0, 0, -4, -2, 0, 0),
33: (0, 0, 0, 4, 0, -1, 0, 0, 0, 0, -1, -1, 0, 0),
34: (0, 0, -2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0),
35: (0, 0, -2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0),
36: (0, 0, -3, -3, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0),
37: (0, 0, 0, -2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
38: (0, 0, 2, -2, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0),
39: (0, 0, 0, 0, 4, 0, -1, 0, -2, 0, 0, 0, 0, 0),
40: (0, 0, -4, 0, 4, 4, 0, 0, 0, 0, -1, -1, 0, 0),
41: (0, 0, 0, -1, 0, 5, 0, 0, 0, 0, -3, -2, 0, 0),
42: (0, 0, -1, 0, -8, 16, 4, 0, -4, 0, -3, -5, 0, 0),
46: (0, 0, 0, 0, 1, -1, -1, 0, 0, 1, 0, 0, 0, 0),
49: (0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, -2, 0, 0),
50: (0, 0, 0, 0, 0, -1, -2, 2, 0, 0, 0, 0, 0, 0),
51: (0, 0, 0, 0, 6, -3, -8, 1, 0, 3, 0, -1, 0, 0),
55: (0, 0, -1, 0, -1, 0, 0, 0, 3, 0, 0, -1, 0, 0),
56: (0, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0),
57: (0, 0, -1, 0, 0, 0, 0, 0, 0, 3, 0, -1, 0, 0),
58: (0, 0, 1, 0, 0, 0, 0, 0, -2, 2, 0, 0, 0, 0),
59: (0, 0, 0, 0, 1, 1, 0, 0, -5, 0, 0, 1, 0, 0),
60: (0, 0, 0, 0, 0, 1, 0, 2, -4, -4, 0, 2, 0, 0),
61: (0, 0, 0, 0, 0, 1, 0, 2, 0, -4, 0, 0, 0, 0),
62: (0, 0, -1, 0, -1, 0, 0, 2, 5, -5, 0, -1, 0, 0),
66: (0, 0, -1, -2, 0, -1, 0, 0, 0, 0, -4, 4, 1, 0),
67: (1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0),
68: (0, 0, 0, 0, 0, 0, 0, 1, 0, 4, -4, -4, 0, 0),
69: (0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, -4, 0, 0),
70: (0, 0, -3, 0, 0, 0, 0, 0, 0, 5, 3, -6, 0, 0),
71: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 3, 0),
72: (0, 0, -3, -1, -1, 0, 0, 0, 0, 0, 0, 0, 4, 3),
73: (0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, -1, -1, 6),
74: (0, -2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -5, 5),
75: (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -3, 0),
76: (1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -3, -3),
77: (1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -4),
78: (0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 3, -3)}
def vertices():
    Y=dirs()[:15]+[mul(o/3,v)for v in dirs()[15:]]
    assert len(set(Y))==79
    assert len(NORMALS)==61 and all(0<=i<79 for i in NORMALS)
    assert all(len(v)==14 and all(type(a)is int and abs(a)<=20 for a in v)for v in NORMALS.values())
    for i,a in NORMALS.items():
        assert dot(a,Y[i])>max(dot(a,v)for j,v in enumerate(Y)if i!=j)
    def simplex(v,b):return min(dot(a,v)for a in D)>=0 and max(dot(a,v)for a in(F0,F1))<=b
    out=Counter()
    for i,v in enumerate(Y):
        if i in NORMALS:continue
        assert i>=15
        if simplex(v,o):out['inside']+=1
        else:
            assert any(simplex(sub(v,mul(q,Y[j])),1-q)for j in NORMALS if j>=15)
            out['one-spur']+=1
    assert out==Counter({'inside':11,'one-spur':7})
    print('Exposed',len(NORMALS),'redundant',out)
    words=[''.join(str(j)for j in range(8)if 15+8*i+j in NORMALS)for i in range(8)]
    print('Spur rays by mark',words)
def main():
    vertices()
    Q=Tests(*build())
    verify_fans(Q)
    print('PASS. Unit penalty and exact position body.')
if __name__=='__main__':main()

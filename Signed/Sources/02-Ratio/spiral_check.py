"""Exact checks for the shrinking spiral family in the stability section.

Run with Python 3.11+ and assertions enabled beside network_check.py.
The text proves the all-size induction, uniqueness and neighbourhood
statements. This tests the local inequalities for that induction and
independently reconstructs the bottlenecks on 25 finite examples.
"""
from fractions import Fraction as F
from itertools import combinations
from network_check import (
    Q, V, zero, one, two, r, q, u, half, quarter, O, east,
    b, c, p, nodes, actions, support,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

a, D, alpha = q*q, two+u, (Q(7)+r)*Q(F(1,10))
centre = p[5]*half
old = (0,1,2,3,5)


def J(x):
    return V(-x.y,x.x)


def T(x):
    return p[4]+J(x)*a


def local():
    assert zero<a<one and a*(Q(3)+two*r)==one and two+a*D<D
    assert p[4]==c*two and p[2]==c and p[1]==b
    assert (J(p[1])).norm()==one and (J(p[2])).norm()==one
    row={i:[(T(p[k])-p[i]).norm() for k in range(1,6)] for i in old}
    assert [min(row[i]) for i in old]==[
        Q(7)*u-Q(3),half+r,one,Q(3)*u-one,one]
    assert {(i,k) for i in old for k in range(1,6)
            if row[i][k-1]==one}=={(2,2),(5,1)}
    for i,k,f,delta in [(2,2,V(-one,q),half),(5,1,V(-q,-one),zero)]:
        v=T(p[k])-p[i]
        assert v.norm()==one and f.dot(v)==one and f.dot(J(p[k]))==delta
        assert abs(v.x)!=abs(v.y) and v.x!=zero and v.y!=zero
    offset=Q(5)*half-r
    assert min((T(T(O))-p[i]).norm() for i in old)==offset
    assert offset-a*a*D>one
    assert (offset-a*a*D-one)*two==Q(29)*r-Q(41)
    assert (T(T(O))-centre).norm()==offset and offset+a*a*D<D*half
    assert max((T(y)-centre).norm() for y in p)==Q(11)*half-Q(3)*r<D*half
    assert p[5].norm()==max(z.norm() for z in p)==D
    assert max((z-centre).norm() for z in p[1:5])<D*half
    assert (p[1]-centre).norm()==r-half and r-half+a<D*half
    assert p[4].x+a*D<p[1].x
    assert all(z.x<p[1].x for i,z in enumerate(p) if i!=1)
    assert support(nodes[0]-p[1])==V(half-r,-half)
    assert (support(nodes[0]-p[1])+east).dual()<one
    assert (nodes[3]-p[4]).det(J(nodes[0]-p[0]))!=zero
    assert b.dot(b)!=c.dot(c)
    assert sum(act(c)==c for act in actions())==1
    five={p[i] for i in old}
    extensions={frozenset(act(z-start) for z in p)
                for start in p for act in actions()}
    assert {w for w in extensions if five<=w}=={frozenset(p)}
    print("PASS two crossing contacts, gap, radii, five-site extension and bend")


def bottle(sites):
    # Kruskal with explicit class merging also gives all bottleneck entries.
    M = len(sites)
    edges=sorted(((sites[i]-sites[j]).norm(),i,j)
                 for i,j in combinations(range(M),2))
    groups=[{i} for i in range(M)]
    values={}
    weights=[]
    for w,i,j in edges:
        A,B=groups[i],groups[j]
        if A is B:
            continue
        for h in A:
            for k in B:
                values[min(h,k),max(h,k)]=w
        C=A|B
        for h in C:
            groups[h]=C
        weights.append(w)
    assert len(weights)==M-1
    return weights,values


def test(n,j):
    # Exact choice t=a^n/64. For j=0 shorten only the last scale.
    # For j>0 retain all old scales and attach j sites on a segment.
    anchor,scales,blocks = O,[],[]
    stamp,vertices,offset=one,[],[]
    turn = lambda z:z
    for i in range(n):
        data=[turn(v)*stamp for v in p+nodes]
        blocks.append([anchor+z for z in data])
        offset.append(data)
        scales.append(stamp)
        stamp=stamp*a
        anchor=blocks[-1][4]
        turn=(lambda prev:(lambda z:J(prev(z))))(turn)
    t=stamp*Q(F(1,64))
    loss=a*Q(F(1,64))
    assert t==loss*scales[-1]
    for i,w in enumerate(blocks):
        if i:
            assert set(w[:6]) & set(blocks[i-1][:6])=={w[0]}
        for k in range(1 if i else 0,len(w)):
            x=w[k]
            source=x-offset[i][k]*loss if i==n-1 and j==0 else x
            target=x-(x-centre)*loss
            vertices.append((source,target,k<6))
    for i in range(j):
        vertices.append((p[1]+east*(t+Q(i)*t*t),p[1]-(p[1]-centre)*loss,True))
    terminals=[(x,y) for x,y,flag in vertices if flag]
    assert len(terminals)==5*n+1+j
    xs,ys=zip(*terminals)
    assert len(set(xs))==len(xs) and len(set(ys))==5*n+1
    w,F0=bottle(xs)
    w1,F1=bottle(ys)
    changes={zero:zero}
    for h in F0:
        z=F0[h]
        if z in changes:
            assert F1[h]==changes[z]
        changes[z]=F1[h]
    a0=sorted(changes)
    for y,z in zip(a0,a0[1:]):
        assert not changes[z]<changes[y]
        assert not z-y<changes[z]-changes[y]
    assert changes[one]==one-loss
    assert max(x-y for x,y in changes.items())==loss
    expected=[s for s in scales for _ in range(5)]
    if j:
        expected += [t]+[t*t]*(j-1)
        arm=t+Q(j-1)*t*t
        E=(one-alpha)*arm
        cost=Q(5)*alpha*sum(scales,zero)+arm
        assert changes[t]==zero
    else:
        expected[-6]=expected[-6]-t*half
        expected[-5:]=[scales[-1]-t]*5
        cost=Q(5)*alpha*(sum(scales,zero)-t)
        E=alpha*t*half
        assert changes[scales[-1]-t]==scales[-1]-t
    assert w==sorted(expected)
    assert w1==sorted([zero]*j+[s*(one-loss) for s in scales for _ in range(5)])
    assert cost-alpha*sum(w,zero)==E
    assert max((x-y).norm() for x,y,_ in vertices)==D*half*loss
    assert max((x-y).norm() for x,y in combinations(xs,2))==D
    assert max((x-y).norm() for x,y in combinations(ys,2))==D*(one-loss)


if __name__=='__main__':
    local()
    count=0
    for n in range(2,7):
        for j in range(5):
            test(n,j)
            count+=1
    print("PASS spiral examples, full bottleneck arrays, diameters and displacements", count)

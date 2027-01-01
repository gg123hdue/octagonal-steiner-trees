"""Arithmetic checks for the Hausdorff estimates in the network section.

Run with Python 3.11+ and assertions enabled beside network_check.py.
This checks the model supports, projection inequalities, sharpness and
nonuniformity examples, the two split tables, the terminal cover and
the constants for moving terminals. The geometric arguments for
arbitrary arcs, compactness and cone decomposition are in the text.
"""
from fractions import Fraction as F
from itertools import combinations, product

from network_check import (
    Q, V, one, two, zero, r, q, u, half, quarter, O, north, east,
    p, nodes, b, c, supports, support, B, C, D, U, V0, block, options,
    admissible,
)

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

gamma = q - (one-u)


def le(x, y):
    return not y < x


def rot(v):
    return V(-v.y, v.x)


def normal(w):
    return rot(w) * (r if w.x == zero else one)


def support_test():
    assert zero < gamma < one
    assert gamma == q*(one-u)
    assert (two + Q(3)*u) * two * gamma == one
    assert (two + Q(3)*u) * (one-two*q) == u
    assert one+two*u == one+ r and q*(one+two*u) == one
    unit = [V(i, j) for i, j in product([u,-u], repeat=2)] + [
        east, -east, north, -north
    ]
    edges = [(nodes[j], p[i]) for i,j in enumerate((0,0,1,2,3,3))]
    edges += list(zip(nodes, nodes[1:]))
    for a in nodes:
        neighbours = [y if x==a else x for x,y in edges if x==a or y==a]
        assert len(neighbours)==3
        directions = [next(w for w in unit if w*(b-a).norm() == b-a)
                      for b in neighbours]
        assert sum((normal(w) for w in directions), O) == O
        assert sum((supports[w] for w in directions), O) == O
    # For unit d the linear term plus the absolute and positive
    # parts is convex. Its maximum is attained at an octagon vertex.
    count = 0
    for w,f in supports.items():
        assert w.norm()==one and f == support(w)
        for d in unit:
            cost = f.dot(d)+gamma*abs(normal(w).dot(d))+two*max(zero, -w.dot(d))
            assert le(cost,one)
            count += 1
    print("PASS calibrated junctions", len(nodes), "arc tests", count)


def branch_test():
    # Reserve 2b for a backward increment, normalizing R to one.
    # Test endpoints of intervals. The bounds are convex in the
    # remaining coordinates, whose interval ends are affine here.
    for R,back in [(one,zero),(zero,gamma)]:
        assert le(R+back,one)
        for drift in [zero, two*q*R]:
            for mu,inv in [(r,u),(one,one)]:
                cap=half*inv*(two*R-(one+r-mu)*drift)
                assert le(cap,R-u*drift)
            assert le(V(drift+back,R-u*drift).norm(),one)
        for h,k in product([zero,u*R],[zero,r*R+back]):
            assert le(u*abs(h-k),one) and le(u*(h+k),two)
        for a,b0 in product([-R,zero,R],[-R-back,zero]):
            if le(a,zero):
                assert le(-b0,one) and le(-a,two)
            if le(zero,a):
                assert le(u*abs(a+b0),one) and le(u*(a-b0),two)
    # For a branch cut the four aggregate signed sums are
    # A', A-A', B, C (or permutations). Their sum is zero and
    # total absolute sum is at most two. The convex hull of
    # transfers e_i - e_j contains all such tuples: match the
    # positive masses to negative masses, allowing a zero transfer.
    count=0
    for i,j in product(range(4),repeat=2):
        x=[zero]*4
        x[i]=x[i]+one
        x[j]=x[j]-one
        assert sum(x,zero)==zero
        for m in range(3):
            a,b0,c0=x[1:]
            if m==0:
                a=a+x[0]
            if m==1:
                b0=b0+x[0]
            if m==2:
                c0=c0+x[0]
            X,Y=u*(a+b0),u*(b0-a)
            assert r*X==-c0 and le(V(X,Y).norm(),r)
            assert le(abs(x[0]),one)
            # Reverse projection bounds, evaluated at t=0 and
            # the other endpoint, extended affinely to both signs.
            if m==0:
                assert le(abs(x[0]+u*Y),one)
            if m==1:
                assert le(abs(b0-x[0]),one)
            if m==2:
                assert le(abs(x[0]+b0),one)
            count += 1
    print("PASS two-way projection bounds, signed transfers", count)


def junction_test():
    # Equality example at a single block. On the two incident
    # diagonal rays the perturbed junction projects a distance uh.
    h=Q(F(1,64))
    z=nodes[0]+north*h
    before,after=zero,zero
    for other in [p[0],p[1],nodes[1]]:
        before += (nodes[0]-other).norm()
        after += (z-other).norm()
        if other!=p[0]:
            w=next(x for x in supports
                   if x*(other-nodes[0]).norm()==other-nodes[0])
            t=w.dot(z-nodes[0])
            assert zero<t<(other-nodes[0]).norm()
            assert (z-nodes[0]-w*t).norm()==u*h
    assert after-before==(one-two*q)*h
    assert (after-before)*(two+Q(3)*u)==u*h
    print("PASS sharp coefficient 2+3 sqrt(2)/2")

def point(z):
    return b*Q(z[0])+c*Q(z[1])


def threshold_test():
    F0, G, H = block(0,4), block(-1,2), block(0,0,1)
    first = (F0,G,H,B,U,C,D)
    second = (B,H,G,F0,V0,D,C)
    old = frozenset().union(*first)
    assert old==frozenset().union(*second) and len(old)==36
    for system,row in [(first, [(0,4),(-1,2),(1,0),(2,2),(3,4),(5,2)]),
                       (second,[(1,0),(-1,2),(0,4),(1,4),(4,2),(5,2)])]:
        for i,j in combinations(range(7),2):
            assert system[i]&system[j]==({row[i]} if i+1==j else set())
    z0=(0,4)
    moving=F0-{z0}
    choices = {a for z in old for a in options(*z) if a<=old}
    assert len(choices)==16
    table={
        (-2,2):{H},(-1,4):{G},(5,3):{C},(6,0):{D},
        (2,0):{B,block(1,0,1)},(3,2):{U,V0,block(3,2)},
    }
    for z,row in table.items():
        assert {a for a in choices if z in a}==row
    assert len(H&block(1,0,1))>1 and len(C&block(3,2))>1
    assert V0&moving=={(1,4)}
    solutions={frozenset(T) for T in combinations(choices,7) if admissible(T)}
    assert solutions=={frozenset(first),frozenset(second)}
    assert [T for T in solutions if all(not(a&moving)
            for a in T if a!=F0)]==[frozenset(first)]
    displacements={z:point(z0)-point(z) for z in moving}
    assert displacements[1,4]==-b
    velocities={}
    # Exact inequalities valid for the entire interval 0<t<=1/8.
    t=Q(F(1,8))
    normals=[V(a,d) for a,d in product([one,-one,q,-q],repeat=2)
             if abs(a)!=abs(d)]
    for x,y in combinations(old,2):
        v=point(y)-point(x)
        assert le(one,v.norm())
        if x in F0 and y in F0:
            assert v.norm()==one or one<(one-t)*v.norm()
    for x,y in product(moving, old-F0):
        d=point(y)-point(x)
        if d.norm()==one:
            fs=[f for f in normals if f.dot(d)==one]
            assert len(fs)==1
            velocities[x,y]=-fs[0].dot(displacements[x])
        else:
            assert one+t*displacements[x].norm()<d.norm()
    assert velocities=={((1,4),(2,4)):one, ((1,4),(2,3)):u, ((1,5),(2,4)):q}
    print("PASS 36 sites, 16 candidates, 2 decompositions at t=0, 1 for 0<t<=1/8")


def moving_constants():
    # Two support coefficients have residue 1 in Z[sqrt(2)]/(sqrt(2)).
    for a in (one, -one, q, -q):
        assert a.a % 2 == 1
    # Squared comparison-row bounds and product for their conjugates.
    row = Q(3)+two*q*q
    assert row == Q(9)-Q(4)*r
    assert row*Q(row.a,-row.b)==Q(49)
    assert Q(7)<Q(8)
    assert Q(40)*(two+r)+(Q(7)-r)<Q(150)
    assert Q(1500)*r<Q(2**12)
    # A=C_m E/16. For m>=2 the coefficient C_m/16 is at least 1,
    # so E+A+(E+4A)/q <= (2+5/q)*A <= 16 A.
    assert two+Q(5)*(one+r)<Q(16)
    print("PASS moving-terminal constants")


def six_rows():
    # Dual certificate for the gap on the 104 non-model topologies.
    # A half-turn reverses the indices and negates the six forces.
    a,d,s,t=two*q,two-r,q*q,Q(3)*r-Q(4)
    data=[
        [(-s,-one),(one,q),(-s,-one),(one,q),(-a,d),(-a,d)],
        [(-q,-one),(one,s),(-q,-one),(q,one),(-one,-s),(q,one)],
        [(s,-one),(a,d),(-d,-d),(one,-s),(-one,s),(-q,one)],
        [(q,-one),(one,-s),(-one,s),(one,-s),(-one,s),(-q,one)],
        [(s,-one),(t,zero),(q,-one),(d,d),(-one,q),(-q,one)],
        [(q,-one),(one,-q),(zero,zero),(zero,zero),(-one,q),(-q,one)],
    ]
    return [[V(x,y) for x,y in row] for row in data]


def six_splits():
    labels=set(range(6))
    for x,y in combinations(range(1,6),2):
        left=(0,x,y)
        right=sorted(labels-set(left))
        for h,k in product(combinations(left,2),combinations(right,2)):
            yield h,k,left
    for j in range(1,6):
        rem=sorted(labels-{0,j})
        for k in rem[1:]:
            yield (0,j),(rem[0],k),tuple(sorted(set(rem)-{rem[0],k}))


def gap_test():
    topologies=set(six_splits())
    assert len(topologies)==105
    counts=[]
    alpha=Q(F(1,10))*(Q(7)+r)
    gap=(one-u)*half
    assert Q(5)*alpha+gap==Q(4)+r*quarter
    assert gap == two*gamma*(one+r)*quarter
    for row in six_rows():
        for forces in [row,[-v for v in reversed(row)]]:
            assert sum(forces,O)==O
            assert le(max(v.dual() for v in forces),one)
            val=sum((v.dot(z) for v,z in zip(forces,p)),zero)
            assert le(Q(5)*alpha+gap,val)
            topologies={T for T in topologies if any(one<sum(
                (forces[i] for i in side),O).dual() for side in T)}
        counts.append(len(topologies))
    assert counts==[30,25,18,16,10,1]
    assert topologies=={((0,1),(4,5),(0,1,2))}
    z=V(-(one+r)*quarter,Q(3)*half)
    path=[nodes[0],p[2],z,z+V(q,q)*quarter]
    value=sum(((w-y).norm() for y,w in zip(path,path[1:])),zero)
    for i,j in enumerate((0,0,1,3,2,3)):
        value=value+(p[i]-path[j]).norm()
    assert value==Q(5)*alpha+gap
    print("PASS one-block gap, surviving topologies", counts)


def minimality():
    # The row and its half-turn count as one seed. At least six
    # such seeds and nine individual rows are required at the centre.
    def canon(side):
        v=set(int(i) for i in side)
        if len(v)>3 or (len(v)==3 and 0 not in v):
            v=set(range(6))-v
        return ''.join(map(str,sorted(v)))

    def flip(T):
        return frozenset(canon(5-int(i) for i in v) for v in T)

    L=(one+r)*quarter
    # In each entry (base, cost, vectors) the vectors are indexed by
    # splits. Residuals use the six singleton costs.
    costs=[
        (b+c,Q(4),{'01':-c,'02':-b}),
        (c,Q(4),{'01':-c,'13':b,'45':c}),
        (c*two,Q(4),{'13':b-c,'012':-c}),
        (b+c,Q(4),{'01':-c,'024':-b}),
        (nodes[2],(Q(7)+r)*half,{'01':nodes[0]-nodes[1],
                                 '45':nodes[3]-nodes[2],
                                 '012':nodes[1]-nodes[2]}),
        (nodes[3],Q(3)*half+two*r,{'02':c-nodes[3],'013':V(L,-L)}),
    ]
    blocks=[]
    for base,cost,vec in costs:
        total=sum((v.norm() for v in vec.values()),zero)
        for i,pt in enumerate(p):
            z=base+sum((v for I,v in vec.items() if str(i) in I),O)
            total=total+(pt-z).norm()
        assert total==cost and cost<Q(4)+r*quarter
        blocks.extend((frozenset(vec),flip(vec)))

    seeds=[frozenset(v.split()) for v in (
        "01 35 012","01 45 013","02 35 012","01 24 35","01 24 013","02 13 024")]
    raw=seeds+[flip(seeds[i]) for i in (0,3,4)]
    assert len(set(raw))==9
    actual={frozenset(canon(s) for s in T) for T in six_splits()}
    assert all(t in actual for t in raw)
    for A,B in combinations(raw,2):
        assert any(h<=A|B for h in blocks)
    for A,B in combinations(seeds,2):
        assert any(h<=A|flip(B) for h in blocks)
    rows={tuple(x) for row in six_rows() for x in (row,[-v for v in reversed(row)])}
    assert len(rows)==9
    print("PASS minimum gap certificate, 9 rows or 6 half-turn orbits")


def cover():
    # Prescribed vertices of Q lie in every compass half-space.
    # The six edge normals belong to the compass set and support Q.
    rays=[V(i,j) for i,j in product([u,-u],repeat=2)]+[east,-east,north,-north]
    a=V(u,u)*half
    h=V(u,Q(3)-u)*half
    vertices=[O,a,h,p[5],p[5]-a,p[5]-h]
    for d in rays:
        assert max(d.dot(z) for z in vertices)==max(d.dot(z) for z in p)
    for z,w0 in zip(vertices,vertices[1:]+vertices[:1]):
        assert any(d.dot(z)==d.dot(w0)==max(d.dot(y) for y in p)
                   for d in rays)
    bound=Q(F(3,5))
    # Centre in each consecutive triple, with the unique
    # b-edge taken first.
    for i in range(4):
        v=p[i:i+3]
        x,y,z=(v[0],v[1],v[2]) if i%2==0 else (v[2],v[1],v[0])
        t=(x+y)*Q(F(5,16))+z*Q(F(3,8))
        assert max((w0-t).norm() for w0 in v)<bound
    assert a.norm()==(a-b).norm()==half
    assert (h-b).norm()==one-u
    direction=V(-u,u)
    assert h+direction*(one+u)==p[5]
    for offset,i,j in [(quarter,1,3),(half+u,3,5)]:
        t=h+direction*offset
        assert max((t-p[i]).norm(),(t-p[j]).norm())<bound
    factor=(one+q*q)*(one-u)
    assert factor+bound<one
    assert bound<(one+r)*quarter and bound<u
    print("PASS terminal cover and clipping factor")


def extended_projections():
    # Normalize R=1. For a vertical overshoot the three disjoint
    # sums give u(k+|h|)<=1. On the longer diagonal,
    # L=(1+sqrt(2))/4 and L+1/(2u)>1.
    L=(one+r)*quarter
    assert L+half*r>one
    assert r-half<one
    for i,node in enumerate(nodes):
        # Verify the adjacent long diagonal and continuation
        # in the frame whose third ray points south.
        j=i^1
        k=3 if j==3 else (0 if j==0 else None)
        if k is None:
            z=nodes[3-j]
        else:
            z=p[5 if k else 0]
        direction=nodes[j]-node
        assert direction.norm()==L and abs(direction.x)==abs(direction.y)
        nxt=z-nodes[j]
        assert nxt.x==zero and abs(nxt.y)==half
        assert zero<nxt.y*direction.y
    print("PASS longer arms and their continuations")


if __name__ == '__main__':
    support_test()
    branch_test()
    junction_test()
    threshold_test()
    gap_test()
    minimality()
    cover()
    extended_projections()
    moving_constants()

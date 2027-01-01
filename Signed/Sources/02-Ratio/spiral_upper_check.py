"""Exact finite data for the local upper estimate in the spiral appendix.

The proof handles arbitrary assemblies and competitors. These checks
verify the 144 relative orientations, six-site pressure slack, linear
map on a single block, universal constants and finite instances of the
two-parameter lower construction. No LP solver is used.
Run beside network_check.py and spiral_check.py with assertions enabled.
"""
from itertools import combinations,product
from fractions import Fraction as F
from spiral_check import bottle
from network_check import (
    Q, V, p, nodes, O, zero, one, two, r, u, q, half, quarter, east,
)

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


a=q*q
d=two-r
gamma=Q(3)*u-two
mu=(Q(3)-r)*Q(F(1,20))
alpha=(Q(7)+r)*Q(F(1,10))
normals=[V(x,y) for x,y in product((one,-one,q,-q),repeat=2)
         if abs(x)!=abs(y)]


def le(x,y):
    return not y<x


def J(x):
    return V(-x.y,x.x)


def sym(g,v):
    if g%2:
        v=V(v.x,-v.y)
    for _ in range(g//2):
        v=(v+J(v))*u
    return v


def pairs():
    # Each key contains the two attachment indices and the symmetry code.
    # The last two entries witness the left slope for a positive threshold.
    table={
        (0,0,1):(zero,None), (0,0,3):(zero,None),
        (0,0,6):(zero,None), (0,0,8):(zero,None),
        (0,0,10):(d,(1,2)), (0,0,15):(one,(2,2)),
        (0,1,4):(zero,None), (0,1,5):(zero,None),
        (0,1,7):(one,(1,3)), (0,2,15):(one,(1,0)),
        (1,0,5):(d,(0,2)), (1,0,7):(one,(3,1)),
        (1,0,12):(a,(3,2)), (1,1,8):(one,(0,3)),
        (2,0,15):(one,(0,1)),
    }
    good=0
    possible_sizes=[]
    for i,j,g in product(range(3),range(3),range(16)):
        X={h:v-p[i] for h,v in enumerate(p) if h!=i}
        Y={h:sym(g,v-p[j]) for h,v in enumerate(p) if h!=j}
        possible=all(le(one,(x-y).norm()) for x in X.values() for y in Y.values()
                     if x.norm()==y.norm()==one)
        assert possible==((i,j,g) in table)
        if not possible:
            continue
        good+=1
        c,w=table[i,j,g]
        left,right=set(),set()
        for (v,x),(z,y) in product(X.items(),Y.items()):
            values=[(f.dot(x-y*c),f.dot(x-y)) for f in normals]
            assert any(le(one,a0) and le(one,a1) for a0,a1 in values)
            if not any(one<a1 and (one<a0 or (c==zero and a0==one))
                       for a0,a1 in values):
                assert v!=5 and z!=5
                assert v not in left and z not in right
                left.add(v)
                right.add(z)
        possible_sizes.append(len(left))
        assert len(left)<=2
        if c==zero:
            continue
        x,y=X[w[0]],Y[w[1]]
        assert x.norm()==y.norm()==(x-y*c).norm()==one
        slope=min(-f.dot(y) for f in normals if f.dot(x-y*c)==one)
        assert le(one-u,slope)
    assert good==15
    print("PASS relative frames 144, admissible 15, endpoint and slope tests")
    print("PASS external contacts form matchings omitting terminal 5",possible_sizes)


def pressure():
    weights=[half,half,(one+r)*quarter,quarter,half,quarter,(one+r)*quarter,
             half,half]
    pairs=[z for z in combinations(range(6),2) if z[1]-z[0]<=2]
    assert len(pairs)==len(weights)==9
    assert sum(weights,zero)==Q(5)*alpha and min(weights)==quarter
    least=[]
    for size in range(2,6):
        masses=[sum((y for (i,j),y in zip(pairs,weights) if i in S and j in S),
                    zero) for S in combinations(range(6),size)]
        least.append(alpha*Q(size-1)-max(masses))
    assert min(least)==mu and mu<quarter
    print("PASS positive rank margin (3-sqrt(2))/20")

def inv(x):
    star=Q(x.a,-x.b)
    n=(x*star).a
    assert n
    return star*Q(F(1)/n)


def matrix_data():
    verts=p+nodes
    rad=[V(x,y) for x in (u,-u) for y in (u,-u)]
    rad.extend([east,-east,J(east),-J(east)])
    normals=[V(x,y) for x in (one,-one,q,-q) for y in (one,-one,q,-q)
             if abs(x)!=abs(y)]
    rows=[]
    A=[(i,j) for i,j in combinations(range(6),2) if j-i<=2]
    G=[(6+i,k) for k,i in enumerate((0,0,1,2,3,3))]
    G.extend((i,i+1) for i in (6,7,8))
    for i,j in A+G:
        v=verts[j]-verts[i]
        if (i,j) in A:
            h,=[y for y in normals if y.dot(v)==one]
        else:
            w,=[y for y in rad if y*v.norm()==v]
            h=J(w)
        R=[O]*10
        R[i]=-h
        R[j]=h
        rows.append([z for x in R[1:] for z in (x.x,x.y)])
    A=[row+[Q(int(i==j)) for j in range(18)] for i,row in enumerate(rows)]
    det=one
    for i in range(18):
        j=next(k for k in range(i,18) if A[k][i]!=zero)
        if i!=j:
            A[i],A[j]=A[j],A[i]
            det=-det
        det=det*A[i][i]
        z=inv(A[i][i])
        A[i]=[v*z for v in A[i]]
        for j in range(18):
            if i!=j and A[j][i]!=zero:
                A[j]=[v-A[j][i]*w for v,w in zip(A[j],A[i])]
    assert all(v==Q(int(i==j)) for i,row in enumerate(A)
               for j,v in enumerate(row[:18]))
    X=[row[18:] for row in A]
    A1=max(sum(map(abs,row[:9]),zero) for row in X)
    A2=max(sum(map(abs,row[9:]),zero) for row in X)
    assert abs(det)==Q(160)-Q(112)*r
    assert (A1,A2)==(two+Q(5)*u,Q(3)+Q(3)*u)
    assert max(A1,A2)<Q(6)
    print("PASS anchored 18 by 18 system and inverse row sums")


def constants():
    assert le(inv(mu),Q(13))
    assert le(inv(gamma),Q(9))
    assert inv(one-u)<inv(gamma)
    assert Q(6)*r*Q(13)<Q(120)
    assert inv(alpha)+Q(5)*inv(mu)<Q(65)
    assert Q(65)+(Q(65)+Q(240*7*2))*inv(one-u)<Q(2**14)
    assert Q(2)*a<one
    assert Q(484)+(two+u)*Q(2**14)*inv(one-a)<Q(2**16)
    assert two+Q(5)*inv(q)<Q(16)
    print("PASS growth constants")


def long_spiral(scales,outer):
    """There are 'outer' unit blocks and scales-1 smaller ones."""
    assert scales>=2 and outer>=1
    D=two+u
    assert Q(3)*half-a*D>one and one<p[5].y
    for z in p[1:]:
        assert all(zero<f.dot(z) for f in (V(-q,one),V(q,one)))
        assert max(V(-q,one).dot(z),V(q,one).dot(z))==z.norm()
    g=V(one,-q)
    assert max(map(g.dot,p))-min(map(g.dot,p))==two*r-one
    assert g.dot(p[1]-p[4])==two*r-one
    coords={x-p[5]*Q(i) for x in p for i in range(outer)}
    old=[one]*outer
    base=p[4]
    turn=J
    for i in range(1,scales):
        old.append(old[-1]*a)
        Z=[base+turn(x)*old[-1] for x in p]
        assert coords.intersection(Z)=={base}
        if i<scales-1:
            coords.update(Z)
            base=Z[4]
            turn=(lambda prev:lambda x:J(prev(x)))(turn)
    n=outer+scales-1
    assert len(coords)==5*(n-1)+1
    loss=a*Q(F(1,64))
    t=loss*old[-1]
    o=p[5]*Q(2-outer)*half
    roots=sorted(coords,key=lambda v:(v.x,v.y))
    xs=roots+[z-(z-base)*loss for z in Z[1:]]
    ys=[z-(z-o)*loss for z in roots+Z[1:]]
    weights,B=bottle(xs)
    targets,U=bottle(ys)
    expected=[x for x in old for _ in range(5)]
    assert targets==sorted(x*(one-loss) for x in expected)
    expected[-6]=expected[-6]-t*half
    expected[-5:]=[old[-1]-t]*5
    assert weights==sorted(expected)
    levels={zero:zero}
    for k in B:
        assert levels.setdefault(B[k],U[k])==U[k]
    ordered=sorted(levels)
    assert levels[one]==one-loss
    for x,y in zip(ordered,ordered[1:]):
        assert le(zero,levels[y]-levels[x]) and le(levels[y]-levels[x],y-x)
    assert Q(5)*(sum(old,zero)-t)-sum(weights,zero)==t*half
    width=Q(outer)*D
    assert max((x-y).norm() for x,y in combinations(xs,2))==width
    assert max((x-y).norm() for x,y in combinations(ys,2))==width*(one-loss)
    assert max((x-y).norm() for x,y in zip(xs,ys))==width*half*loss


if __name__=='__main__':
    pairs()
    pressure()
    matrix_data()
    constants()
    for pcount,outer in product(range(2,7),range(1,6)):
        long_spiral(pcount,outer)
    print("PASS two-parameter spirals, arrays, diameters and motion 25")

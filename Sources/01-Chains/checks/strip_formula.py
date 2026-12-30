"""Algebra and finite examples for the two-row construction.
No graph search, floating-point arithmetic or external packages.
"""
from itertools import combinations
from quadratic import R,r,q,u,H
if not __debug__:raise RuntimeError('Run with assertions')
def D(k):return (2+r)*k+r-2
def L(k):return ((3+2*r)*k*k-(3+r)*k+r)/D(k)
def U(k):return L(k)/(2*k-1)
def N(x,y):return max(abs(x),abs(y))+q*min(abs(x),abs(y))
def sub(P,Q):return P[0]-Q[0],P[1]-Q[1]
def turn(P):return r*(P[1]-P[0]),-r*(P[0]+P[1])
def plus(P,Q):return P[0]+Q[0],P[1]+Q[1]
def times(a,P):return a*P[0],a*P[1]
alpha=(7+r)/10
eta=(15+2*r)/21
assert U(2)==eta and U(3)==alpha and eta-alpha==(3-r)/210 and alpha<eta<H
# After clearing denominators the following equalities are polynomial
# identities of degree at most five. More than five distinct k are checked.
for k in range(2,14):
    t=1/D(k)
    v,z=1-u+2*t,u-t
    a,e,d=r*v,2*z,2*(1+r)*t
    assert r*a+(k-1)*d==e+r*a-q*d==q*e+k*d==2
    assert 2*L(k)==k*r*a+(k-1)*e+k*(k-1)*d
    assert L(k)==H*(2*k-1)+H-1+2*q*t
    den=2+(2-3*r)*t
    gamma=(1+u-(1+r)*t+2*r*t*t)/den
    assert den==(2+r)*t*(2*k-1) and gamma==U(k)
    assert den*(gamma-H)==(H-1+2*q*t)*(2+r)*t
    assert (2*k-1)*(U(k)-alpha)==q*(k-3)*(k-3-u)/(5*D(k))
    delta=(4*k*k-1)*D(k)*D(k+1)*(U(k+1)-U(k))/2
    assert delta==(2+r)*(k-3)**2/2+(5+u)*(k-3)+2-r
    assert (delta>0)==(k>=3)
assert 1/D(2)<q/2 and 1/D(3)==q/4
print('Strip identities, end values and consecutive differences verified.')
# Independent geometry. Check all contact pairs in these examples.
for k in [*range(2,21),31,64]:
    t=1/D(k)
    b=(R(1)/2-r*t,1-q/2+(2-r)*t)
    c=(-R(1)/2-t,1-q/2-q*t)
    pts=[plus(times(i,c),times(s,b)) for i in range(k) for s in (0,1)]
    for i,j in combinations(range(2*k),2):
        d0=N(*sub(pts[i],pts[j]))
        assert d0>=1 and (d0==1)==(j-i<=2)
    v,z=1-u+2*t,u-t
    pos=pts[0]
    cost=R()
    for j in range(k):
        pos=plus(pos,(0,v))
        cost+=v
        if j==k-1:break
        arm=sub(pts[2*j+1],pos)
        assert arm[0]==arm[1]>0 and N(*arm)==(1+r)*(k-1-j)*t
        cost+=N(*arm)
        pos=plus(pos,(-u*z,u*z))
        cost+=z
        arm=sub(pts[2*j+2],pos)
        assert arm[0]==arm[1]<0 and N(*arm)==(1+r)*(j+1)*t
        cost+=N(*arm)
    assert pos==pts[-1] and cost==L(k)
    if k==3:
        h=R(1)/2+u
        assert [plus(turn(x),(-u,u)) for x in pts]==[
            (-u,u),(0,-1),(h,R(1)/2),(h+u,-h),(2*h+u,1-u),(2*h+2*u,-2*u)]
print('All strip contacts and arm lengths for k=2..20,31,64 verified.')

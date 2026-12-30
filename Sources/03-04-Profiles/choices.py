"""Exact inverse-profile and affine-choice checks. Python 3.11+ standard library.
Run python -B -S choices.py    (next to rowsd5.dat)
The only external input is the ordinary table of the 98 disk-price rows.
No precomputed faces, lifts, vertices, active sets or project modules.
"""
from collections import Counter
from functools import total_ordering
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import sys
if not __debug__:raise SystemExit('Run with assertions.')
ROOT=Path(sys.argv[1])if len(sys.argv)>1 else Path(__file__).resolve().with_name('rowsd5.dat')
@total_ordering
class Q2:
    __slots__=('a','b','d')
    def __init__(s,a=0,b=0,d=1):
        assert d and type(a)==type(b)==type(d)==int
        z=gcd(a,b,d)*(-1 if d<0 else 1)
        s.a,s.b,s.d=a//z,b//z,d//z
    def __hash__(s):return hash((s.a,s.b,s.d)) if s.b or s.d!=1 else hash(s.a)
    def __eq__(s,t):
        if type(t)==int:return s.d==1 and s.b==0 and s.a==t
        return isinstance(t,Q2) and (s.a,s.b,s.d)==(t.a,t.b,t.d)
    def __lt__(s,t):
        if type(t)==int:t=Q2(t)
        a,b=s.a*t.d-t.a*s.d,s.b*t.d-t.b*s.d
        # Exact floor from an integer square root. sqrt(2)*b is
        # nonintegral for b!=0, including negative b.
        return a+(isqrt(2*b*b) if b>=0 else -1-isqrt(2*b*b))<0
    def __neg__(s):return Q2(-s.a,-s.b,s.d)
    def __add__(s,t):
        if type(t)==int:return Q2(s.a+t*s.d,s.b,s.d)
        return Q2(s.a*t.d+t.a*s.d,s.b*t.d+t.b*s.d,s.d*t.d)
    __radd__=__add__
    def __sub__(s,t):return s+(-t)
    def __rsub__(s,t):return -s+t
    def __mul__(s,t):
        if type(t)==int:return Q2(t*s.a,t*s.b,s.d)
        return Q2(s.a*t.a+2*s.b*t.b,s.a*t.b+s.b*t.a,s.d*t.d)
    __rmul__=__mul__
    def inverse(s):return Q2(s.a*s.d,-s.b*s.d,s.a**2-2*s.b**2)
    def __truediv__(s,t):return s*(Q2(1,0,t) if type(t)==int else t.inverse())
    def __rtruediv__(s,t):return s.inverse()*t
    def __repr__(s):return str(s.a) if not s.b and s.d==1 else f'({s.a}{s.b:+}r)/{s.d}'
    def __abs__(s):return max(s,-s)
def field(x):return Q2(x) if type(x)==int else x
def row(v):return tuple(map(field,v))
def scale(t,v):return tuple(t*a for a in v)
def plus(*v):return tuple(map(sum,zip(*v,strict=True)))
def minus(v,w):return plus(v,scale(-1,w))
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def mv(A,x):return tuple(dot(a,x)for a in A)
def transpose(rows):return list(zip(*rows,strict=True))
def eye(i,n=7):return row(int(i==j)for j in range(n))
def cum(x):return tuple(sum(x[:i])for i in range(1,len(x)+1))
def suffix(x):return tuple(sum(x[i:])for i in range(len(x)))
def changes(x):return minus(x,(0,)+tuple(x[:-1]))
def dominates(x,y):return min(suffix(minus(x,y)))>=0
def solve(A,b): # square nonsingular system
    m=len(b)
    aug=[list(row(a))+[field(u)]for a,u in zip(A,b,strict=True)]
    for i in range(m):
        p=next(k for k in range(i,m) if aug[k][i]!=0)
        aug[i],aug[p]=aug[p],aug[i]
        for j in range(i+1,m):
            if aug[j][i]!=0:
                scale0=aug[j][i]/aug[i][i]
                for k in range(i,m+1):aug[j][k]-=aug[i][k]*scale0
    ans=[None]*m
    for i in reversed(range(m)):
        ans[i]=(aug[i][-1]-dot(aug[i][i+1:-1],ans[i+1:]))/aug[i][i]
    assert mv(A,ans)==tuple(b)
    return tuple(ans)
def coeff(line):return tuple(Q2(*map(int,c.split(':')))for c in line.split())
r=Q2(0,1);q=r-1;o=Q2(1);z=Q2()
F=[coeff(v)for v in ROOT.read_text(encoding='ascii').splitlines()]
assert len(F)==len(set(F))==98 and all(len(t)==7 and min(t)>0 for t in F)
# Indices of x and of the merger ranks start at 1.
def E(l):return eye(l-1)
def delta(l):return minus(E(l),E(l-1))
A={1:3*r-4,2:(3-r)/7,3:(2+3*r)/28}
c=(8-5*r)/7
ex=(40,41,43)
M=[f for i,f in enumerate(F)if i not in ex]+[plus(F[41],scale((13*r-18)/28,delta(3)))]
assert len(M)==len(set(M))==96
Xraw={40:'12346',41:'12563',43:'14562'}
def G(i,j):
    if j==1:
        assert i==40
        return scale(o/2,(-45+33*r,-7+6*r,-13+10*r,-26+20*r,2,r,2))
    raw={2:(4-6*r,10*r-16,10*r-16,0,20-16*r),
         3:(4-7*r,r-2,r,-5*r,4-r)}[j]
    return plus(F[i],scale(A[j],E(6)),*(scale(a*o/28,E(int(k)))for a,k in zip(raw,Xraw[i],strict=True)))

D0=(z,)*7
relevant={40:(1,2),41:(2,3),43:(2,3)}
def basis(i):
    rows={k:suffix(minus(f,F[i]))for k,f in enumerate(F)if k!=i}
    rows['g7']=suffix(minus(G(i,2),F[i]))
    rows['g0']=suffix(minus(G(i,3),F[i]))
    rows['h']=suffix(minus(M[-1],F[i]))
    d={f'd{k+1}':eye(k)for k in range(7)}
    d.update({k:w[:6]+(-o,)for k,w in rows.items()if w[-1]==0})
    extra={k:w[:6]+(-o,)for k,w in rows.items()if w[-1]!=0}
    return d,extra

# Independent kernel and cone routine. For each n-1 subset of target
# inequalities enumerate both orientations of a one-dimensional kernel.
def eliminate(mat):
    B=[list(row(t))for t in mat]
    p=[]
    if not B:return B,p
    for j in range(len(B[0])):
        h=len(p)
        if h==len(B):break
        v=next((k for k in range(h,len(B))if B[k][j]!=0),None)
        if v is None:continue
        p.append(j);B[h],B[v]=B[v],B[h]
        for k in range(h+1,len(B)):
            if B[k][j]==0:continue
            w=B[k][j]/B[h][j]
            for l in range(j,len(B[k])):B[k][l]-=w*B[h][l]
    return B,p
def rk(mat):return len(eliminate(mat)[1])
def null1(mat):
    B,p0=eliminate(mat);n=len(B[0])
    if len(p0)!=n-1:return None
    v=[o]*n
    for i,j in reversed(list(enumerate(p0))):
        v[j]=-dot(B[i][j+1:],v[j+1:])/B[i][j]
    v=tuple(v)
    assert all(dot(a,v)==0 for a in mat)
    return v
def orient(v):
    return scale(1/abs(next(p for p in v if p!=0)),v)
def rays0(lines):
    n=len(lines[0]);ret=set()
    for sub0 in combinations(lines,n-1):
        v=null1(sub0)
        if v is None:continue
        if min(v)<0:v=scale(-1,v)
        if min(v)<0:continue # only after checking nonnegative orthant implied
        if all(dot(v,t)>=0 for t in lines):ret.add(orient(v))
    return sorted(ret)
def eta(i,j):return scale(1/A[j],suffix(minus(G(i,j),F[i])))
def projection(i):
    ts=[eye(3),eye(4)]if i==40 else []
    return ts+[eta(i,j)for j in relevant[i]]+[eye(6)]
def target0(M0,S,ids):
    t=[S[k]for k in ids]
    h=null1(transpose(t+[scale(-1,v)for v in M0]))
    assert h is not None
    if h[0]<0:h=scale(-1,h)
    assert min(h[:len(t)])>0
    out=h[len(t):]
    assert mv(transpose(M0),out)==mv(transpose(t),h[:len(t)])
    return orient(out)
cuts40=[(12,28),(12,68),(68,85),(37,68),(48,68),(12,57),(11,12),(11,37),
        (10,37),(28,48),(48,57),(11,48),(37,67),(67,84),(48,67),(10,48)]
def localrows(i):
    S,extra=basis(i)
    assert set(extra)=={19,20,44,46,58,66,91}
    P=projection(i)
    assert rk(P)==len(P)
    return S,extra,P

def target_rays(i):
    S,extra,P=localrows(i);n=len(P)
    tags=([[13,j,k]for j,k in cuts40]+[['d7'],['g7'],['d5'],['d4']])if i==40 else [[31,37,47,51],['d7'],[31,37,47,'h'],['g7']]
    B=[target0(P,S,t)for t in tags]
    assert len(B)==len(set(B))
    if i==40:
        assert B[-4:]==[eye(4,5),row([0,0,0,1,-3-r]),eye(1,5),eye(0,5)]
        assert B[-5]==row((-1,0,(1+r)/5,0,(-1835-1307*r)/35))
        assert all(a[2]>=0 and a[3]>=0 and a[2]+a[3]>0 for a in B[:16])
    else:
        assert B==[row(t)for t in [(-1,1+r,-154-109*r),(0,0,1),(0,1,-69-49*r),(1,0,-3-r)]]
    rays=rays0(B)
    assert len(rays)==(38 if i==40 else 4)and rk(rays)==n
    assert all(rk([v for v in rays if dot(b,v)==0])==n-1 for b in B)
    return rays
rays=target_rays(41)
S,extra,P=localrows(41)
print('41, four facets and four rays')
r0=69+49*r
assert rays==sorted([orient(row(v))for v in ((0,1,0),(1+r,1,0),(3+r,r0,1),(13+9*r,r0,1))])
for v in rays:
    u=solve(P+[S[k]for k in (31,37,47,'d4')],v+(z,)*4)
    assert min(mv(S.values(),u))>=0 and min(mv(extra.values(),u))>=0
print('41 linear section at b31=b37=b47=d*, Delta4=0')

# Anchor tests, including a global linear section in 43.
def ordinary(i):
    out={k:suffix(minus(f,F[i]))for k,f in enumerate(F)if k!=i}
    out['g7']=suffix(minus(G(i,2),F[i]))
    out['g0']=suffix(minus(G(i,3),F[i]))
    out['h']=suffix(minus(M[-1],F[i]))
    assert min(b[-1]for b in out.values())>=0
    return out
B40=row(((3906+2511*r)/34,(4847-227*r)/34,93,0,0,379,1))
B41=row(((15013+7219*r)/17,(-11350+49095*r)/34,229,119,1030,277,1))
B43=row(((3906+2511*r)/34,(1395+2139*r)/17,(-383+2883*r)/34,107,93,0,0))
for i,h,X,zeros in [(40,13,B40,[3,4]),(41,12,B41,[]),(43,14,B43,[5])]:
    a,b=[eta(i,j)for j in relevant[i]]
    B=ordinary(i)
    W0=[eye(k)for k in zeros]+([a,b]if i==43 else[minus(b,a)])+[B[h]]
    assert rk(W0)==len(W0) and mv(W0,X)==(z,)*len(W0)
    assert all(t>0 for k,t in enumerate(X)if k not in zeros and (i!=43 or k!=6))
    assert all(dot(v,X)>0 for k,v in B.items()if k!=h and (i!=43 or k not in ('g7','g0')))
    if i!=43:assert dot(a,X)==dot(b,X)>0
    if i==43:
        assert all(v[6]==0 for v in W0) and rk([v[:6]for v in W0])==4
        # Choose a linear right inverse on the first six increments by
        # setting two arbitrary independent free coordinates to zero.
        fr=next([eye(j),eye(k)]for j,k in combinations(range(5),2)
                if rk(W0+[eye(j),eye(k),eye(6)])==7)
        assert fr==[eye(0),eye(2)]
        inv=[solve(W0+fr+[eye(6)],eye(j))for j in range(4)]
        rowchecks=[(eye(k),D0)for k in range(5)]
        rowchecks+=[(t,eye(3))for k,t in B.items()if k not in (14,'g7','g0')]
        C=max((rhs[j]-dot(v,w))/dot(v,X) for v,rhs in rowchecks for j,w in enumerate(inv))+1
        assert C-1<3
        C=3
        exact=[plus(w,scale(C,X)) for w in inv]
        for j,x in enumerate(exact):
            assert mv(W0,x)==eye(j,4) and x[-1]==0
            assert all(dot(v,x)>rhs[j]for v,rhs in rowchecks)
        print('43 global lift via free indices', [f.index(o)+1 for f in fr],'and positive multiplier',C)
    print('strict anchor',i,'tie',h)
assert (2-r)/(1/A[2]-1/A[1])==2
assert q/(1/A[3]-1/A[2])==3+2*r
assert (q+9*r-12)/(1/A[3]-1/A[2])==9+5*r
S,extra,P=localrows(40)
U=S|extra  # all at Delta7=0
R0=target_rays(40)
print('40, twenty facets and 38 rays')
assert len(R0)==38 and rk(R0)==5
# Given y=(u,v,eta1,eta2,d), impose the ordinary tie b13=d.
# The additional coordinate Delta1=z then fixes a unique lift Py+wz.
W0=P+[S[13],eye(0)]
B0=transpose([solve(W0,eye(k)) for k in range(5)])
w=solve(W0,eye(6))
assert w==row((1,(-17+8*r)/3,(14-9*r)/3,0,0,(-11+12*r)/6,0))
def last(k):return scale(-1/dot(U[k],w),mv(transpose(B0),U[k]))
theta=(296-188*r)/529
star=plus(scale(1-theta,last(84)),scale(theta,last(67)))
assert star==plus(scale(1-theta,last(85)),scale(theta,last(68)))
assert star==scale(o/529,row((-678-513*r,0,390+267*r,0,-2656-1916*r)))
selectors={j:last(j) for j in (12,37,48)}
selectors['*']=star
assert selectors[12]==scale(o/41,row((54+33*r,54+33*r,0,-54-33*r,508+356*r)))
assert selectors[37]==scale(o/97,row((156+72*r,114+75*r,0,-114-75*r,1436+1006*r)))
assert selectors[48]==scale((1712+1210*r)/7,eye(4,5))
stats=Counter()
for k,g in U.items():
    t=dot(g,w)
    h=mv(transpose(B0),g)
    def safe(v):
        row0=plus(h,scale(t,v))
        return all(dot(row0,y)>=0 for y in R0)
    valid=[j for j,l in selectors.items()if safe(l)]
    if t<=0:
        assert len(valid)==4
        stats['nonpositive']+=1
    elif valid:
        stats['positive']+=1
    else:
        assert k==71 and safe(scale(o/2,plus(last(12),star)))
        stats['average']+=1
print('lift slope tests',stats)
assert stats=={'nonpositive':62,'positive':44,'average':1}
print('fiber direction',w)
# Four mutually incompatible forced pieces. A full-dimensional portion
# of each facet survives both d>0 and one strict max comparison.
four=[(12,28),(68,85),(11,37),(48,57)]
mats=[]
for j,k in four:
    G0=[S[13],S[j],S[k]]
    p=target0(P,S,[13,j,k]);assert (j,k)in cuts40
    R=[y for y in R0 if dot(y,p)==0]
    assert len(R)==(10,7,10,4)[len(mats)]
    assert rk(R)==4 and rk(G0)==3 and rk(P+G0)==7
    # Two witnesses can be combined with tiny positive weights on all
    # other rays of this face so that the resulting point is relative
    # interior, d>0, and the desired linear comparison remains strict.
    assert any(y[-1]>0 for y in R)
    left=any(c*u>d for u,v,p1,p2,d in R)
    right=any(A[2]*(p2-q*u-v)>d for u,v,p1,p2,d in R)
    assert left
    mats.append(G0)
    print('forced facet',j,k,len(R),int(left),int(right))
assert all(rk(a+b)==5 for a,b in combinations(mats,2))
# A fixed prefix need not work for all lambda. Six pairs from the
# companion's plane formula plus the 96 ordinary single forms.
def prices(x):
    y=changes(x)
    tests=[dot(m,x)for m in M]
    tests+=[max(dot(F[i],x),dot(G(i,j),x)) for i,j in ((40,2),(41,2),(43,2),(43,3))]
    for i,a,b in [(40,y[3],y[4]),(43,y[5],0)]:
        tests.append(max(dot(F[i],x)+c*a,dot(G(i,2),x)-A[2]*(q*a+b)))
    return min(mv(F,x)),min(tests)
x=(10,22,25,36,53,62,62)
assert prices(x)==(dot(F[44],x),)*2
x=(*x[:-1],63)
low,high=prices(x)
assert low==dot(F[43],x)==(1755+1074*r)/14<high==(637+211*r)/4
print('prescribing lambda may require changing the prefix')
print('PASS exactly four affine choices in cell 40, even for Delta1 alone')

"""Independent audit of two-list prices. Python 3.11+, no project imports.

Pass the directory containing rowsd5.dat, prices.low, transport.json,
folds.json and strict.json. Optionally pass the directory of the TeX
sources of the companion article on eight sites. This audit starts
with those base rows and the geometric chart theorem.
"""
from collections import Counter,defaultdict
from functools import cache,total_ordering
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path
import json,re,sys

if not __debug__: raise SystemExit('Run with assertions.')
ROOT=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
def read(f):return (ROOT/f).read_text(encoding='ascii')
def readjson(f):return json.loads(read(f+'.json'))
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
bases=defaultdict(list)
for line in read('prices.low').splitlines():bases[int(line[0])].append(coeff(line[1:]))
F=bases[8]=[coeff(line)for line in read('rowsd5.dat').splitlines()]
assert [len(bases[i])for i in range(2,9)]==[1,1,2,6,14,28,98]
assert min(min(v)for b in bases.values()for v in b)>0
if len(sys.argv)>2:
    src=Path(sys.argv[2])
    printed=[s for s in (src/'coefficients.tex').read_text(encoding='ascii').splitlines()if re.search(r'\$\-?\d+,\-?\d+\$',s)]
    expected=[(m,j,f)for m in range(2,9)for j,f in enumerate(bases[m])]
    for line,(m,j,f) in zip(printed,expected,strict=True):
        a=[k.strip()for k in line.split('&')]
        if m!=8:assert int(a.pop(0))==m
        assert int(re.search(r'\d+',a.pop(0)).group())==j
        den=int(a.pop(0))
        assert tuple(Q2(int(v),int(w),den) for v,w in re.findall(r'\$(-?\d+),(-?\d+)\$',line))==f
    print('TeX coefficient rows',len(expected))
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
D4,D5,D6,D7=(delta(j)for j in range(4,8)); D0=(z,)*7
C1=plus(scale(-1,D4),scale(-q,D5)); C2=plus(scale(-q,D4),scale(-1,D5))
Dw=scale(2*(4*r-5)/7,D7); Dp=scale(2-r,D7)
# Increment table from the paper. Entry = [(W-fi),k,{j: d_j}].
raw={
 (40,'A'):(D0,6,{1:D0,2:D0}),
 (40,'C'):(scale(c,D4),6,{1:C1,2:C2}),
 (40,'A+'):(Dw,7,{1:Dp}),
 (40,'C+'):(plus(scale(c,D4),Dw),7,{1:plus(C1,Dp)}),
 (41,'A'):(D0,6,{2:D0,3:D0}),
 (43,'A'):(D0,6,{2:D0,3:D0}),
 (43,'B'):(scale(c,D6),6,{2:scale(-q,D6)}),
 (43,'C'):(scale(c,D6),7,{2:scale(-q,D6),3:scale(9*r-12,D6)}),
 (43,'D'):(scale(2*A[2],D6),5,{2:scale(r,D6),3:scale(6*q,D6)})}
pairs={(i,n,j):(plus(F[i],w),plus(G(i,j),scale(A[j],d)),k)
       for (i,n),(w,k,ds) in raw.items()for j,d in ds.items()}
pl=[(40,'A',2),(41,'A',2),(43,'A',2),(43,'A',3),(40,'C',2),(43,'C',2)]
keys=list(pairs)
keys[10],keys[11]=keys[11],keys[10] # order in folds.json
plane=[(f,)for f in M]+[pairs[a][:2]for a in pl]
joint=[(f+D0,)for f in M]
for a in keys:
    w,g,k=pairs[a];v=scale(A[a[2]],E(k));joint.append((w+D0,minus(g,v)+v))
assert all(min(f)>0 for p in plane for f in p)
assert [(keys[i-96],j+1) for i,p in enumerate(joint)for f in p for j,t in enumerate(f[:7])if t==0]==[((43,'D',3),5)]
assert all(min(f)>=0 for p in joint for f in p)
def vals(terms,x):return tuple(max(mv(p,x))for p in terms)
def strictwins(terms,inputs):
    margins=[]
    assert len(terms)==len(inputs)
    for j,x in enumerate(inputs):
        assert min(changes(x[:7]))>0
        if len(x)>7:assert min(changes(x[7:]))>0 and min(minus(x[:7],x[7:]))>0
        v=vals(terms,x)
        assert len(set(terms[j]))==len(terms[j]) and len(set(mv(terms[j],x)))==1
        margins.append(min(v[:j]+v[j+1:])-v[j]if len(v)>1 else o)
    assert min(margins)>0
    print('cover, occurrences, distinct, minimum margin:',len(terms),sum(map(len,terms)),len(set(sum(terms,()))),min(margins) if len(terms)>1 else '-')
strict=readjson('strict');folds=readjson('folds')
if len(sys.argv)>2:
    tf=(src.parent/'trade/minimal.tex').read_text(encoding='ascii')
    rows=[list(map(int,re.findall(r'\d+',s)))for s in tf.splitlines()if re.match(r'^4[013]&',s)]
    assert [s[2:]for s in rows]==folds['j']
    assert [(s[0],s[1])for s in rows]==[(i,j)for i,n,j in keys]
    tf=(src/'covers.tex').read_text(encoding='ascii')
    assert [list(map(int,re.findall(r'\d+',s.split('&',1)[1])))for s in tf.splitlines()if re.match(r'^(\\max\(|H_\{4[03]\}&)',s) and '&' in s]==[t for k,t in folds['p']]
for k in range(2,9):strictwins([(f,)for f in bases[k]],strict[str(k)])
wx=[row(x)for i,x in enumerate(strict['8'])if i not in ex]+[row(strict['pairs']['0.0'])]
wp=wx[:]
for (w,g),(dummy,v)in zip(plane[96:],folds['p'],strict=True):
    h=minus(w,g);x1=-dot(h[1:],v)/sum(h)
    wp.append((x1,)+tuple(x1+x for x in v))
strictwins(plane,wp)
eps=o/10**9
wj=[x+scale(1-eps,x)for x in wx]
for key,x0 in zip(keys,folds['j'],strict=True):
    x=row(x0);w,g,k=pairs[key]
    t=x[k-1]-dot(minus(g,w),x)/A[key[2]]
    y=tuple(t if l==k else a*(1-eps) if l>k else min(a,t)*(1-eps*(k-l)) for l,a in enumerate(x,1))
    wj.append(x+y)
strictwins(joint,wj)
assert [len(set(sum(P,())))for P in (plane,joint)]==[107,119]

# Derive the price and projection maps directly from the arm intervals.
def orbit(x):
    for _ in range(8):
        yield x
        a,b=x;x=((a-b)*r/2,(a+b)*r/2)
V=list(orbit((o,z)));H=list(orbit((o,q)))
contacts='01 12 23 34 45 35 25 56 26 67 27 17 07'.split()
edge=[tuple(map(int,k))for k in contacts]
allpairs=list(combinations(range(8),2));ij13=allpairs.index((1,3))
def vec(i,h):return tuple(a*int(i==k)for k in range(1,8)for a in h)
def chord(p):return minus(p[:2],p[4:6])
def proj(p,j):return dot(chord(p),H[j])
def det(v,w):return v[0]*w[1]-w[0]*v[1]
cols=['1','2','3','4','34','5','35','25','6','26','7','27','17']
P=[tuple(c*int(int(a[0])<=m<=int(a[-1])) for m in range(1,8) for c in V[k])
   for a,k in zip(cols,map(int,'6447607607207'),strict=True)]
Araw=[minus(vec(i,H[k]),vec(j,H[k]))for (i,j),k in zip(edge,map(int,'2313643547653'),strict=True)]
AP=transpose([mv(Araw,p)for p in P])
invcols=[solve(AP,eye(i,13))for i in range(13)]
omega=tuple(map(sum,invcols));assert min(omega)>0
pc=[mv(transpose(P),w)for w in invcols] # column e of Pi*(A*Pi)^(-1)
dirs=[scale(1/w,p)for w,p in zip(omega,pc,strict=True)]
def force(t):
    f={0:(o,t-q),3:(-t,r-t),6:(t-1,-o)}
    fs={**f,**{(j+4)%8:scale(-1,h)for j,h in f.items()}}
    return tuple(x for j in map(int,'6447002')for x in fs[j])
flo,fhi=force(1-q),force(2*q);mix=minus(fhi,flo)
assert mv(P,flo)==mv(P,fhi)==(o,)*13
assert mv(transpose(Araw),omega)==force((19*r-22)/7)
for f in (fhi,flo):
    v=solve(Araw+[f],(z,)*13+(o,))
    assert max(dot(v,fhi),dot(v,flo))==1
    dirs.append(v)
assert dot(dirs[13],mix)>0>dot(dirs[14],mix)
for m in range(8):
    for h in V:dirs.append(minus(vec(m,h),h*7 if not m else (z,)*14))
assert len(dirs)==79
U=[scale(A[2],chord(v))for v in dirs]
assert (U[1],U[2],U[7])==(((-6-5*r)/14,(24-15*r)/14),((2-3*r)/28,(20+5*r)/28),((8+9*r)/14,(-18-15*r)/14))
for i,j,eq in [(1,7,[1,7]),(7,2,[2,5,7,10,14]),(2,1,[1,2])]:
    signs=[det(minus(U[j],U[i]),minus(w,U[i]))for w in U]
    assert min(signs)==0 and [a for a,s in enumerate(signs)if s==0]==eq
argmax={1:2,2:2,3:1}
for j in (1,2,3):
    v=[proj(p,j)for p in dirs]
    assert max(v)==1/A[j] and [l for l,a in enumerate(v)if a==max(v)]==[argmax[j]]
print('triangle, support maxima and equality sets verified')
def history(i,n):
    chain={40:'25671034',41:'25634710',43:'25346710'}[i]
    if n.endswith('+'):chain=chain[:-2]+'43'
    if n=='D':chain='25346170'
    code=[chain[:l]for l in range(2,9)]
    if n[0] in 'BC':
        k=3 if i==40 else 5
        code[k-1]='17'
        if n[0]=='C':code[k]='017'
    tag=tuple(next(l for l,s in enumerate(code,1)if str(a)in s and str(b)in s)for a,b in allpairs)
    return tag
def histvalues(h,x):return tuple(x[k-1]for k in h)
def rank(h):return h[ij13]
def group(h,v):
    out=[z]*7
    for p,t in zip(edge,v,strict=True):out[h[allpairs.index(p)]-1]+=t
    return tuple(out)
@cache
def W(h):return group(h,omega)
@cache
def Z(h,j):return plus(W(h),scale(A[j],minus(E(rank(h)),group(h,[proj(p,j)for p in pc]))))
for (i,n,j),triple in pairs.items():
    h=history(i,n)
    assert (W(h),Z(h,j),rank(h))==triple
for i,k in zip(ex,[4,6,6]):
    for m,n,l in [('A','B',k),('B','C',k+1)]:
        assert {b for b in range(1,8) if histvalues(history(i,m),cum(E(b)))!=histvalues(history(i,n),cum(E(b)))}=={l}
    if i==41:continue
    B0=history(i,'B'); C0=history(i,'C')
    assert W(B0)==W(C0)
    for j in ((1,2) if i==40 else (2,3)):
        assert Z(B0,j)==(plus(Z(C0,j),scale(A[j]*(q if j==1 else o),D5)) if i==40 else Z(C0,j))
for i in ex:
    for n in ('A',)if i==41 else ('A','B','C'):
        h=history(i,n)
        m=[[8]*8 for _ in range(8)]
        for a,b in edge:
            if (a,b)not in [(1,2),(2,3)]:m[a][b]=m[b][a]=h[allpairs.index((a,b))]
        for j in range(8):
            for a,b in allpairs:m[a][b]=m[b][a]=min(m[a][b],max(m[a][j],m[j][b]))
        assert tuple(m[a][b]for a,b in allpairs)==h
print('15 pairs from the geometry, and intrinsic bottleneck paths verified')

# Enumerate all 1,587,600 ranked merger trees. A partition is a sorted
# tuple of disjoint nonempty bitsets. No saved histories are used.
pairsbits=[(1<<i)|(1<<j)for i,j in allpairs]
ebits=[(1<<i)|(1<<j)for i,j in edge]; Mtail=list(map(suffix,M))
@cache
def part(p):
    k=8-len(p)
    f=sum(w for b,w in zip(ebits,omega) if all((block&b)!=b for block in p))
    cheap=sum(1<<i for i,r0 in enumerate(Mtail)if r0[k]<=f)
    children=[]
    for a,b in combinations(p,2):
        children.append((a|b,tuple(sorted((a|b,)+tuple(c for c in p if c!=a and c!=b)))))
    return cheap,children
L0=defaultdict(list)
def visit(p,mask,trace):
    cheap,children=part(p);mask&=cheap
    if len(p)==2:
        if mask==0:
            merges=trace+(255,)
            h=tuple(next(k for k,block in enumerate(merges,1)if b&block==b)for b in pairsbits)
            L0[suffix(W(h))].append(h)
        return 1
    return sum(visit(q0,mask,trace+(b,))for b,q0 in children)
assert visit(tuple(1<<k for k in range(8)),(1<<96)-1,())==1587600
assert len(L0)==830 and sum(map(len,L0.values()))==1059
kept=[]
for (f,words),(tag,cert)in zip(sorted(L0.items()),readjson('transport')['base'],strict=True):
    if tag=='M':
        weights=[Q2(*w)for _,w in cert]
        assert all(type(i)==int and 0<=i<96 for i,_ in cert)
        assert min(weights)>0 and sum(weights)==1
        rhs=plus(*(scale(Q2(*w),Mtail[i])for i,w in cert))
        assert min(minus(f,rhs))>=0
    else:
        assert tag=='W'
        x=tuple(Q2(*w)for w in cert)
        assert min(x)>=0 and min(mv(Mtail,x))>dot(f,x)
        kept.extend(words)
assert len(kept)==len(set(kept))==162 and len({W(t)for t in kept})==153
# Direct replacement of the five clipped history lists used in the two-list paper.
dist=defaultdict(list)
for t in kept:
    owner,=[i for i in ex if dominates(W(t),F[i])]
    dist[owner].append(t)
assert [len(dist[i])for i in ex]==[54,54,54]
extra=plus(F[41],scale(c,D6))
lam=[490-42*r,264+164*r,16+25*r,224-147*r]
assert sum(lam)==994 and min(lam)>0
assert dominates(scale(994,extra),plus(*(scale(w,v)for w,v in zip(lam,[M[-1],F[47],F[37],G(41,2)]))))
dist[41]=[t for t in dist[41]if not dominates(W(t),extra)]
assert len(dist[41])==9
print('all histories -> 1059 -> 162 -> 54,9,54; no clipped-record input')
# Direct sector and one-pair inequalities, at any budget s<Q.
ax=lambda v:-v[0]; ay=lambda v:v[1]
sector={
 40:((lambda v:ay(v)+ax(v),9+7*r,F[28]),(lambda v:ay(v)-ax(v),3+2*r,F[24])),
 41:((ax,(6+5*r)/2,F[12]),(ay,(12+9*r)/2,F[68])),
 43:((ax,(6+5*r)/2,F[12]),(ay,(12+9*r)/2,scale(o/3,plus(scale(2,F[49]),F[55]))))}
relevant={40:(1,2),41:(2,3),43:(2,3)}
for i,words in dist.items():
    for a,m0,g in sector[i]:
        assert m0==-min(a(chord(v))for v in dirs)
        f=[a(chord(p))for p in pc]
        for t in words:
            assert dominates(plus(W(t),scale(1/m0,group(t,f))),g)
    if i==40:
        for t in words:
            f=plus(W(t),scale(A[2]/A[1],minus(Z(t,1),W(t))))
            assert dominates(f,F[57])
print('direct signs and the stronger heading-1 majorant verified')
# Transport, absolute and relative equality labels.
joint_refs={(40,1):('A C A+ C+',[26,10,13,5]),(40,2):('A C',[39,15]),
 (41,2):('A',[9]),(41,3):('A',[9]),(43,2):('A C B D',[30,12,3,9]),(43,3):('A C D',[36,9,9])}
abs_refs={(40,1):('A C',[39,15]),(40,2):('A C',[39,15]),
 (41,2):('A',[9]),(41,3):('A',[9]),(43,2):('A C',[45,9]),(43,3):('A',[54])}
def hstep(t,l):return tuple(k>=l for k in t)
for refs in (joint_refs,abs_refs):
    for (i,j),(ns,counts)in refs.items():
        ns=ns.split(); hist=Counter()
        for t in dist[i]:
            for n in ns:
                tt=history(i,n);k=rank(t);kp=rank(tt)
                if not dominates(W(t),W(tt)):continue
                d=minus(Z(t,j),Z(tt,j))
                if refs is joint_refs:
                    if k<kp or not dominates(d,scale(A[j],minus(E(k),E(kp)))):continue
                elif min(suffix(d))<0:continue
                labels={history(i,name)for name in (['A']if i==41 else ['A','B','C'])}
                for l,g in enumerate(suffix(d),1):
                    if g!=0:continue
                    if refs is joint_refs:
                        if kp<l<=k:continue
                        assert hstep(t,l)==hstep(tt,l)
                    else:labels={v for v in labels if hstep(t,l)==hstep(v,l)}
                assert labels
                hist[n]+=1
                break
            else:raise AssertionError((i,j,t))
        assert [hist[n]for n in ns]==counts
print('all 234 transports per table; equal relative minima preserve the chosen demand matrix')

# Optimizing the explicit chain. Recover all rays and the nine sharp
# constants by solving in the original x-coordinates, not in increments.
X40=(o,(2+3*r)/2,3+r,2+2*r,2+2*r,(18+9*r)/4,(18+9*r)/4)
X41=(o,(-4+7*r)/2,(2+3*r)/2,(2+3*r)/2,-3+5*r,(-4+9*r)/2,(-4+9*r)/2)
X43=(o,(39+35*r)/8,(39+35*r)/8,(25+21*r)/4,(33+23*r)/4,(33+27*r)/4,(33+27*r)/4)
which={40:(5,[48,67,84],[1,2]),41:(4,[37,47,51,73],[2]),43:(3,[49,50,73],[2,3])}
rays={40:(X40,3-r),41:(X41,(19-13*r)/2),43:(X43,(7+16*r)/8)}
target={40:((720*r-1012)/113,(76-51*r)/82,(16-10*r)/9),
        41:((1051*r-1460)/1687,(623*r-838)/3218,(119*r-158)/146),
        43:((10124-6293*r)/25153,(3087-1741*r)/14978,(211-113*r)/246)}
def prices(x):
    v=mv(F,x); cost=min(v)
    return v.index(cost),cost,min(vals(plane,x))
for i,(l,numbers,headings)in which.items():
    rows=[w+(z,)for w in [delta(l),D7]+[minus(F[k],F[i])for k in numbers]]
    rows+=[scale(1/A[j],minus(G(i,j),F[i]))+(-o,)for j in headings]
    p=solve(rows+[eye(0,8)],(z,)*7+(o,))
    x,y=p[:7],p[7]
    assert (x,y)==rays[i] and min(changes(x))>=0
    _,L,Q=prices(x);assert Q==L==dot(F[i],x)
    assert all(dot(F[k],x)>L for k in ex if k!=i)
    assert min((dot(G(i,j),x)-L)/A[j]for j in relevant[i])==y
    for k,D in enumerate((F[i],(o,)*7,E(6))):
        sol=solve(transpose(rows+[scale(-1,D)+(z,)]),scale(-1,eye(7,8)))
        weights,beta=sol[:7],sol[-1]
        assert beta==target[i][k]==y/dot(x,D)
        assert min(weights)>=0 and [n for n,a in enumerate(weights)if a==0]==([]if k<2 else [1]if i==43 else [0,1])
        if i==43 and k==2:assert all(v[6]==0 for v,m in zip(rows,weights)if m>0)
    print('recovered sharp chain bounds',i,target[i])
assert all(0<target[41][k]<target[43][k]<target[40][k]for k in (0,1))
assert 0<target[41][2]<target[40][2]<target[43][2]<2-r
assert all(F[i][6]==1 for i in (40,41,43,49))
# Check budget values by the full set of 162 potentially cheap histories;
# in addition to the reduced envelope, take the max norm over all three
# vertices of every affordable triangle and quotient by demand matrices
# and positions to recover the number of inequivalent records.
def center(h,x):
    v=(x[h[allpairs.index(e)]-1]for e in edge)
    return mv(transpose(pc),tuple(v))
def norm(v):return max(mv(H,v))
def costs(i,x,s,relative=False):
    assert s<prices(x)[2]
    vals0={}
    for h in kept:
        w=dot(W(h),x)
        if w>s:continue
        assert h in dist[i]
        p=center(h,x);need=x[rank(h)-1]
        for col in (1,2,7):
            pos=plus(p,scale(s-w,dirs[col]))
            gap=need-norm(chord(pos));assert gap>0
            v=gap/need if relative else gap
            vals0[histvalues(h,x),pos]=v
    best=min(vals0.values())
    C={}
    for (i0,n,j),(w,g,k)in pairs.items():
        if i0!=i or dot(w,x)>s:continue
        v=(dot(g,x)-s)/A[j]
        C[n+str(j)]=v/x[k-1]if relative else v
    assert best==min(C.values())
    return best,[k for k,v in C.items()if v==best],sum(v==best for v in vals0.values())
F40=row((1067,2536,3041,3045,3048,5151,5854))
F43=row((3207,8044,9855,11969,13505,13506,14315))
breaks=[
 (40,F40,(10691+6851*r,6587+9753*r,(74869+47937*r)/7,6589+9753*r,(53994+19469*r)/4),
  ['A1','A2','C1','C2'],(-49087+34735*r)/7,(1084+975*r)/4),
 (43,F43,((474735+297105*r)/14,(70189+40768*r)/2,(474751+297095*r)/14,(70195+40772*r)/2,(169414+61021*r)/4),
  ['A2','A3','C2','A3'],(-233208+164907*r)/14,84778-59651*r)]
def val(i,x,s,name,rel=False):
    j=int(name[-1]);w,g,k=pairs[i,name[:-1],j]
    return (dot(g,x)-s)/A[j]/(x[k-1]if rel else o)
for i,x,ss,order,jump,end in breaks:
    L,t,b,u,Q=ss
    assert prices(x)==(i,L,Q)and L<t<b<u<Q and min(changes(x))>0
    assert min(dot(F[k],x)for k in range(98)if k!=i)>L
    assert min(dot(G(i,j),x)for j in (2,3))>L
    assert b==dot(pairs[i,'C',2][0],x)
    for m,p in enumerate((t,b,u)):
        v=val(i,x,p,order[m])-val(i,x,p,order[m+1])
        assert v==(jump if m==1 else 0)
    assert jump>0 and val(i,x,Q,order[-1])==end>0
    for a,d,name in zip(ss,ss[1:],order):
        _,labels,n=costs(i,x,(a+d)/2)
        assert name in labels
    assert (costs(i,x,t)[2],costs(i,x,u)[2])==((1,1)if i==40 else (2,3))
    X=rays[i][0]
    assert min(dot(G(i,j),X)for j in (2,3))>=dot(F[i],X)
    assert dot(pairs[i,'C',2][0],X)>dot(F[i],X)
    print('absolute budget',i,'four pieces, jump and end',jump,end)
for i,x,s,n in [(41,row((165,360,386,396,517,548,695)),(2954+1659*r)/2,2),
                (43,row((54,135,163,199,226,226,257)),(1205+682*r)/2,4)]:
    idx,L,Q=prices(x);assert i==idx and L<s<Q
    assert costs(i,x,s)[2]==n
    print('records at the additional example in',i,'absolute',n,'relative',costs(i,x,s,True)[2])

# Strict five-piece relative example, and a triple equality.
x=row((9415,27669,33077,43395,47807,47808,47820))
i,L,Q=prices(x);assert i==43 and min(changes(x))>0
assert L==(1647393+1015404*r)/14
assert Q==(568954+220679*r)/4==dot(F[49],x)
T=(242267+140161*r)/2
b=L+c
U0=T+9+5*r
V0=(833107+501133*r)/7
assert b==dot(pairs[43,'C',2][0],x) and L<T<b<U0<V0<Q
assert (val(i,x,U0,'A3')-val(i,x,U0,'A2'))==13-10*r
assert val(i,x,V0,'A3')==(9*r-12)*x[5]/12
expected=[['A2'],['A2','A3'],['A3'],['C2'],['C2'],['C2','C3'],['C3'],['A3','C3'],['A3']]
tests=[L,T,(T+b)/2,b,(b+U0)/2,U0,(U0+V0)/2,V0,(V0+Q)/2]
for s,labels in zip(tests,expected,strict=True):
    _,L0,n=costs(43,x,s,True)
    assert labels==L0 and len(L0)==n
jump0=val(43,x,b,'A3',True)-val(43,x,b,'C2',True)
end0=val(43,x,Q,'A3',True)
assert jump0==(-1358803802+960842199*r)/1333604160>0
assert end0==(242133-169166*r)/47808>0
print('relative: five pieces. Breaks',L,T,b,U0,V0,Q,'jump',jump0,'end',end0)
v=(9*r-12)*x[5]/val(i,x,U0,'A3')
assert v==(15473856-4047744*r)/813809 and 11<v<12
y=x[:6]+(x[5]+v,)
assert prices(y)==(i,L+v-12,Q+v-12)
s=U0+v-12
val0,L0,n=costs(i,y,s,True)
assert L0==['A3','C2','C3']and n==3
assert val0==(-2360+1897*r)/5312
print('relative: three optimal records for a strict list, v',v,'s',s,'R',val0)
h3=row((207,503,567,742,840,841,870))
s3=(4223+2553*r)/2
assert prices(h3)==(43,(28477+18636*r)/14,(10318+3783*r)/4)
assert costs(43,h3,s3,True)==((9*r-12)/29,['A3','C2','C3'],3)
assert dot(pairs[43,'C',2][0],h3)<s3<prices(h3)[2]
print('relative: three optimal records for the integer input',h3,'s',s3)
# Peak illustration, independently by the 13-arm map.
Y=(12+4*r,30-r,38-r,38-r,38-r,57-2*r,57-2*r)
i,L,Q=prices(Y)
assert i==40 and L==(1754+995*r)/14 and Q==(306+103*r)/2
h=history(40,'A'); assert dot(W(h),Y)==L and dot(Z(h,2),Y)==Q
assert Q-L==(194-137*r)/7 and (3+r)*(Q-L)==44-31*r
for s in (L,Q):
    p=plus(center(h,Y),scale(s-L,dirs[2]))
    v=(z,z)+p
    lengths=solve(AP,mv(Araw,p))
    assert min(lengths)>0 and sum(lengths)==s and mv(transpose(P),lengths)==p
    sh=[Y[k-1]-norm(minus(v[2*i:2*i+2],v[2*j:2*j+2]))for (i,j),k in zip(allpairs,h)]
    assert sh[ij13]==max(sh)==(3+r)*(Q-s)and max(sh[:ij13]+sh[ij13+1:])<=0
print('peak and limiting triangle placements checked')
print('PASS')

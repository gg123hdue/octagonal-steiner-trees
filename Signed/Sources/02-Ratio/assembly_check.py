"""Exact one-block and two-block pressure and tree tests over Q(sqrt(2))."""
from fractions import Fraction
from dataclasses import dataclass
from itertools import combinations
from functools import cache
@dataclass(frozen=True)
class Q:
    a: Fraction
    b: Fraction = 0

    def __add__(self, v):
        v = pair(v)
        return Q(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, v):
        return self + (-v)

    def __rsub__(self, v):
        return pair(v) - self

    def __mul__(self, v):
        v = pair(v)
        return Q(self.a*v.a + 2*self.b*v.b, self.a*v.b + self.b*v.a)

    __rmul__ = __mul__

    def __truediv__(self, n):
        if type(n) == int:
            return Q(Fraction(self.a, n), Fraction(self.b, n))
        t = n.a*n.a-2*n.b*n.b
        assert t
        z = self * Q(n.a,-n.b)
        return Q(Fraction(z.a,t),Fraction(z.b,t))

    def __lt__(self, v):
        return (pair(v)-self).positive()

    def __str__(self):
        return str(self.a) if not self.b else str(self.a)+('+' if self.b>0 else '')+str(self.b)+'r'


    def positive(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return a+b > 0
        if a <= 0 and b <= 0:
            return False
        return (a > 0) == (a*a > 2*b*b)


def pair(v): return v if isinstance(v, Q) else Q(v)
zero, one, r = Q(0), Q(1), Q(0, 1)
q, u, alpha = r-1, r/2, (7+r)/10
origin = (zero, zero)
def add(P, S): return P[0]+S[0], P[1]+S[1]
def sub(P, S): return P[0]-S[0], P[1]-S[1]
def scale(a, P): return a*P[0], a*P[1]
def dot(P, S): return P[0]*S[0]+P[1]*S[1]
def ccw(P): return u*(P[0]-P[1]), u*(P[0]+P[1])
def phi(P): return u*(P[0]-P[1]), -u*(P[0]+P[1])

def ccw_list():
    vals=[(one,q)]
    for _ in range(7):
        vals.append(ccw(vals[-1]))
    return vals
normal_set=ccw_list()
def norm(p):return max(dot(p,h)for h in normal_set)
def normal(p):
    val=norm(p)
    active=[h for h in normal_set if dot(p,h)==val]
    assert len(active)==1
    return active[0]

b,c=(r/4,(2+r)/4),(-(1+r)/4,3*one/4)
model=[add(scale(i%2,b),scale(i//2,c))for i in range(6)]
edges=[(i,j)for i,j in combinations(range(6),2)if norm(sub(model[j],model[i]))==one]
assert edges==[(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),(3,5),(4,5)]
def loads(av):
    A=(av,one)
    B=((one-av)/2-r,(av-one)/2)
    return [A,B,scale(-1,B),B,scale(-1,B),scale(-1,A)]

def plane(w):
    # First nine entries represent contact pressures, last entry is a.
    net=loads(w[-1])
    for y,(i,j)in zip(w,edges):
        g=normal(sub(model[j],model[i]))
        net[i]=sub(net[i],scale(y,g))
        net[j]=add(net[j],scale(y,g))
    return [v for a in net for v in a]

def solve(force):
    n=10
    v=plane([zero]*n)
    mat=[plane([one if i==j else zero for i in range(n)])for j in range(n)]
    a=[[col[i]-v[i] for col in mat]+[force[i//2][i%2]-v[i]]for i in range(len(v))]
    for k in range(n):
        row=next(i for i in range(k,len(a)) if a[i][k]!=zero)
        a[k],a[row]=a[row],a[k]
        a[k]=[u/a[k][k]for u in a[k]]
        for i in range(len(a)):
            if i!=k:
                a[i]=[t-a[i][k]*y for t,y in zip(a[i],a[k])]
    assert all(t==zero for row in a[n:]for t in row)
    w=[row[-1]for row in a[:n]]
    assert plane(w)==[v for f in force for v in f]
    return w

@cache
def data():
    P=[sub(p,c)for p in model]
    T=[phi(p)for p in model]
    assert P[2]==T[0]==origin and set(P)&set(T)=={origin}
    points=P+T[1:]
    el=edges+[(i+5 if i else 2,j+5)for i,j in edges]+[(4,7),(0,6)]
    assert len(set(points))==11
    full=[(i,j,norm(sub(points[i],points[j])))for i,j in combinations(range(11),2)]
    assert min(z for i,j,z in full)==one
    assert {frozenset((i,j))for i,j,z in full if z==one}=={frozenset(ij)for ij in el}
    assert len(el)==20
    return points,el

@cache
def pressure(x,y):
    pts,el=data()
    a=[origin]*6
    b=[origin]*6
    for z,(i,j)in zip([x,y],el[-2:]):
        f=scale(z,normal(sub(pts[j],pts[i])))
        a[i]=add(a[i],f)
        a[2]=sub(a[2],f)
        b[0]=add(b[0],phi(f))
        b[j-5]=sub(b[j-5],phi(f))
    L,R=solve(a),solve(b)
    assert sum(L[:9],zero)==5*alpha-x/2-(one-u)*y
    assert sum(R[:9],zero)==5*alpha-x/2-u*y
    return L[:9]+R[:9]+[x,y,L[9],R[9]]

def coefficients():
    a=pressure(zero,zero)
    b=pressure(one,zero)
    c=pressure(zero,one)
    return [(p,q-p,r-p)for p,q,r in zip(a,b,c)]


def constraints():
    V=coefficients()
    for e,f in enumerate(V[:20]):
        yield 'edge '+str(e),f
    for i,(a,b,c) in enumerate(V[20:]):
        yield 'lower arm '+str(i),(q*q+a,b,c)
        yield 'upper arm '+str(i),(q*q-a,-b,-c)
    pts,el=data()
    for bit in range(1<<11):
        size=bit.bit_count()
        if size<2:continue
        inside=[f for e,f in zip(el,V) if all((bit>>i)&1 for i in e)]
        if not inside:continue
        coef=tuple(k-sum(col,zero) for k,col in zip((alpha*(size-1),zero,zero),zip(*inside)))
        if size==11:
            assert coef==(zero,zero,zero)
        else:
            yield 'set '+','.join(str(i)for i in range(11) if bit>>i&1),coef

def wheel(x,y):
    vs=pressure(x,y)
    points, pairs=data()
    wt=dict(zip(pairs,vs))
    ears=[]
    for v,i,j in [(5,3,4),(10,8,9),(9,7,8),(8,6,7)]:
        a,b=wt.pop((i,v)),wt.pop((j,v))
        wt[i,j]+=a+b-alpha
        ears.extend([a,b,a+b-alpha])
    ring=[0,1,3,4,7,6]
    sp=[wt[tuple(sorted((i,2)))]for i in ring]
    re=[wt[tuple(sorted((i,j)))]for i,j in zip(ring,ring[1:]+ring[:1])]
    assert sum(sp,zero)+sum(re,zero)==6*alpha
    cov=[]
    tmp=zero
    for i in range(6):
        tmp+=alpha-sp[i]-re[i-1]
        cov.append(tmp)
    assert tmp==zero
    p=[c+u*y for c in cov]
    assert p[5]==u*y and p[3]==x/2
    assert not sum(sp,zero)<alpha
    assert all(not t<zero and not alpha<t for t in sp+re+ears)
    assert all(not a<zero and not b<a for a,b in zip(p,re))
    assert all(sp[i]+p[i]+re[i-1]-p[i-1]==alpha for i in range(6))
    return ears,sp,re,p,[b-a for a,b in zip(p,re)],[sum(sp,zero)-alpha]
def read_table(V):
    # Compare the four slope columns to the actual paper, cell by cell.
    import re
    from pathlib import Path
    def parse(cell):
        mono=re.findall(r'[+-]?(?:\d+r?|r)',cell)
        assert ''.join(mono)==cell
        def term(s):
            if s.endswith('r'):
                c=s[:-1]
                return {'':1,'-':-1,'+':1}.get(c,0)*r if c in ('','-','+')else int(c)*r
            return int(s)*one
        return sum(map(term,mono),zero)
    paper=Path(__file__).with_name('assembly.tex').read_text(encoding='utf8')
    rows=paper.split(r'ij& U&V&U&V\\ \hline')[1].split(r'\end{array}')[0].strip().splitlines()
    assert len(rows)==9
    for i,row in enumerate(rows):
        k,*cols=row.rstrip('\\').replace(' ','').split('&')
        assert k==''.join(map(str,edges[i]))
        assert [parse(s)for s in cols]==[4*t for h in (i,i+9)for t in V[h][1:]]
    print('PASS printed affine coefficients')

corners=[origin,(-1+4*r/5,zero),((-17+15*r)/70,(34+5*r)/140),(zero,(5+4*r)/35)]
def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    a0=pressure(zero,zero)
    assert a0[:9]==a0[9:18]
    assert list(map(lambda z:4*z,a0[:9]))==[2*one,2*one,1+r,one,2*one,one,1+r,2*one,2*one]
    for j,w in enumerate([5+5*r,25+5*r,40+5*r,50+10*r],2):
        assert max(sum((20*t for t,ij in zip(a0,edges)if set(ij)<=set(T)),zero)
                   for T in combinations(range(6),j))==w
        assert w<20*alpha*(j-1)
    print('PASS strict interior at all 56 nontrivial proper subsets of six vertices')
    V=coefficients()
    read_table(V)
    assert V[-2:]==[(zero,3-2*r,4-3*r)]*2
    for x,y in corners:
        actual=pressure(x,y)
        assert all(a+b*x+c*y==t for t,(a,b,c)in zip(actual,V))
        assert all(not t<zero for t in actual[:20])
        assert all(not q*q<t and not t< -q*q for t in actual[20:])
    tests=dict(constraints())
    assert tests['set 0,1']==(alpha-one/2,-q/2,1-3*r/2)
    assert tests['set 3,4,5']==((3-r)/20,-(1+r)/4,(r-2)/4)
    for name,i,j in [('edge 18',0,3),('edge 19',0,1),('set 0,1',2,3),('set 3,4,5',1,2)]:
        a,b,c=tests[name]
        assert [k for k,(x,y)in enumerate(corners)if a+b*x+c*y==zero]==[i,j]
    assert sum(corners[2],zero)==r/4
    assert all(sum(corners[j],zero)<r/4 for j in (0,1,3))
    assert all(not a+b*x+c*y<zero for a,b,c in tests.values()for x,y in corners)
    print('PASS all subset, arm and nonnegativity tests at the four vertices')
    vals=[wheel(*p)for p in corners]
    expected=[
        (2*r/5-one/2,(79+24*r)/140),
        ((8*r-3)/70,(1+r)/4),
        (zero,alpha),
        (zero,(11+6*r)/35),
        (zero,(71+19*r)/140),
        ((6-r)/5,(36+3*r)/20)]
    for i,key in enumerate(['ear','spoke','rim','rim tail','rim head','spoke slack']):
        allval=[t for row in vals for t in row[i]]
        assert (min(allval),max(allval))==expected[i]
        print(key,str(min(allval)),str(max(allval)))
    print('PASS second proof by four ear deletions and a wheel')
if __name__=='__main__':main()

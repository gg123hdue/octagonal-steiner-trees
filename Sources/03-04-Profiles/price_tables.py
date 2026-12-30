"""Independent checks on the price tables, including the minimum convex covers.
No geometry routines enter the definitions below. All vectors here act on
the ordered list itself, not its consecutive differences.
"""
from metric import R,r,u,q,o,z,add,sub,mul,dot
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
def coeff(s):return tuple(R(*map(int,t.split(':')))for t in s.split())
def unit7(k):return (z,)*(k-1)+(o,)+(z,)*(7-k)
def step(k):return unit7(k)if k==1 else sub(unit7(k),unit7(k-1))
def inc(x):return sub(x,(z,)+tuple(x[:-1]))
def cumulative(t):return tuple(sum(t[:k+1],z)for k in range(len(t)))
def tails(x):return tuple(sum(x[k:],z)for k in range(len(x)))
def low():
    H0={i:[] for i in range(2,8)}
    for ln in (ROOT/'prices.low').read_text(encoding='ascii').splitlines():
        H0[int(ln[0])].append(coeff(ln[1:]))
    H0[8]=[coeff(t) for t in (ROOT/'rowsd5.dat').read_text(encoding='ascii').splitlines()]
    return H0
F=low()[8]
Slots={40:[1,2,3,4,6],41:[1,2,5,6,3],43:[1,4,5,6,2]}
def contact(i,j):
    b,h={2:(12-4*r,[4-6*r,10*r-16,10*r-16,z,20-16*r]),
         3:(2+3*r,[4-7*r,r-2,r,-5*r,4-r])}[j]
    t=add(mul(b,unit7(6)),*(mul(a,unit7(k))for a,k in zip(h,Slots[i],strict=True)))
    return add(F[i],mul(o/28,t))
a0={1:3*r-4,2:(3-r)/7,3:(2+3*r)/28}
c0=(8-5*r)/7
def raw(i,n,j):
    K=6;w=F[i]
    b=mul(o/2,(-45+33*r,-7+6*r,-13+10*r,-26+20*r,2,r,2))if j==1 else contact(i,j)
    if n[0]=='C' or n=='B':
        if i==40:
            t=add(mul(-1 if j==1 else -q,step(4)),mul(-q if j==1 else -1,step(5)))
            w=add(w,mul(c0,step(4)))
        else:
            assert i==43
            t=mul(-q if j==2 else 9*r-12,step(6))
            w=add(w,mul(c0,step(6)))
            if n=='C':K=7
        b=add(b,mul(a0[j],t))
    if n.endswith('+'):
        assert (i,j)==(40,1)
        w=add(w,mul((8*r-10)/7,step(7)))
        b=add(b,mul(a0[j]*(2-r),step(7)))
        K=7
    if n=='D':
        assert i==43
        w=add(w,mul((6-2*r)/7,step(6)))
        b=add(b,mul(a0[j]*(r if j==2 else 6*r-6),step(6)))
        K=5
    return w,b,K
J_LIST={40:['A1','A2','C1','C2','A+1','C+1'],41:['A2','A3'],
        43:['A2','A3','C2','B2','C3','D2','D3']}
KEYS=[(i,s[:-1],int(s[-1]))for i,t in J_LIST.items()for s in t]
PL=[(40,'A',2),(41,'A',2),(43,'A',2),(43,'A',3),(40,'C',2),(43,'C',2)]
SINGLES=[t for i,t in enumerate(F)if i not in Slots]+[add(F[41],mul((13*r-18)/28,step(3)))]
def plane_rows():
    return [(t,)for t in SINGLES]+[raw(*key)[:2]for key in PL]
def joint_rows():
    null=(z,)*7
    out=[(v+null,) for v in SINGLES]
    for key in KEYS:
        w,g,k=raw(*key);j=key[2]
        t=mul(a0[j],unit7(k))
        out.append((w+null,sub(g,t)+t))
    return out
def unique(forms,k,x):
    active=forms[k];v=dot(active[0],x)
    assert len(set(active))==len(active)
    assert all(dot(f,x)==v for f in active)
    assert all(max(dot(f,x)for f in term)>v for a,term in enumerate(forms)if k!=a)
def interior(x):return min(inc(x))>0
def fold_witness(key,x):
    i,n,j=key;w,g,k=raw(i,n,j)
    t=x[k-1]-dot(sub(g,w),x)/a0[j]
    assert 0<t<x[k-1]
    eps=o/10**9
    y=tuple(min(a,t)*(1-eps*(k-l))if l<k else (t if l==k else a*(1-eps))
            for l,a in enumerate(x,1))
    assert min(sub(x,y))>0 and interior(y)
    return y
def test_folds():
    data=json.loads((ROOT/'strict.json').read_text())
    P=plane_rows();J=joint_rows()
    for m,L in low().items():
        assert len(L)==len(data[str(m)])==len(set(L))
        for k,x in enumerate(data[str(m)]):
            assert len(x)==m-1 and interior(x)
            unique([(r0,)for r0 in L],k,x)
    S0=[x for i,x in enumerate(data['8']) if i not in Slots]+[data['pairs']['0.0']]
    assert len(S0)==96
    for k,x in enumerate(S0):
        x=tuple(map(R,x));assert interior(x)
        unique(P,k,x)
        unique(J,k,x+mul(1-o/10**9,x))
    R0=json.loads((ROOT/'folds.json').read_text())
    assert len(R0['p'])==6 and len(R0['j'])==15
    for k,(a,v) in enumerate(R0['p']):
        w,g=P[96+k]
        t=tails(sub(w,g))
        assert a==0 and t[0]!=0
        s=inc(v)
        u=-dot(t[1:],s)/t[0];x=cumulative((u,)+s)
        assert interior(x)
        unique(P,96+k,x)
    for k,x in enumerate(R0['j']):
        x=tuple(map(R,x))
        assert len(x)==7 and interior(x)
        unique(J,96+k,x+fold_witness(KEYS[k],x))
    for table,size in ((P,107),(J,119)):
        distinct={f for term in table for f in term}
        assert len(distinct)==size
        print('Convex terms',len(table),'arms',sum(map(len,table)),'different rows',size)
    print('PASS exposed singles and strict switches for all pairs.')
if __name__=='__main__':test_folds()

"""Four rows extending the sharp shape bounds to the half-unit ball.
The calculation is independent of the original solver data.
Python 3.10+, assertions enabled.
"""
from itertools import combinations, product
from quadratic import R, r, q, u
if not __debug__:
    raise RuntimeError('Keep assertions enabled')
letters='ABCDEF'
H='AB AC BC BD CD CE DE DF EF'.split()
mutable='AC BC BD CE DE DF'.split()
A='AC BD CE DF'.split()
B='BC DE'.split()
alpha=(7+r)/10
m=3*u-2
kappa=(115*r-72)/2170
w=1-u
h=u+R(1)/2
P=[-u,u,0,-1,h,R(1)/2,h+u,-h,2*h+u,1-u,2*h+2*u,-2*u]
g=[-u,u,-w,-1,w,1,-w,-1,w,1,u,-u]
K=[1,1,-1,0,1,0,-1,0,1,0,-1,-1]
right=[-2*q,2-r,-q*q,-1,0,2*q,-2*q,-2+r,2*q,2-r,1,-q]
left=[-v for i in reversed(range(6))for v in right[2*i:2*i+2]]
def dot(a,b):return sum(x*y for x,y in zip(a,b,strict=True))
def n(x,y):return max(abs(x),abs(y))+q*min(abs(x),abs(y))
def dual(x,y):return max(abs(x),abs(y),u*(abs(x)+abs(y)))
def delta(e):
    i,j=map(letters.index,e)
    return [b-a for a,b in zip(P[2*i:2*i+2],P[2*j:2*j+2],strict=True)]
def direction(e):
    if e in A:return 1,-q
    if e in B:return q,1
    return q,-1
def covector(e,changed):
    i,j=map(letters.index,e)
    return [(int(a==j)-int(a==i))*b for a in range(6) for b in ((1,q)if e in changed else direction(e))]
def bound(W):
    return dot(W,P)-max(dual(x,y)for x,y in zip(W[::2],W[1::2],strict=True))/2
assert dot(g,P)==7+r and dot(K,P)==0 and dot(right,P)==dot(left,P)==7+r+w
assert R(3)/125>kappa/2 and 25*m>=3
for ij in combinations(letters,2):
    e=''.join(ij)
    x,y=delta(e)
    if e not in H:
        assert n(x,y)>=2+r
        continue
    assert n(x,y)==dot((x,y),direction(e))==2
    if e in A:
        assert x-abs(y)>1 and y==-q/2
    elif e in B:
        assert min(x,y)>R(1)/2 and y-x==w
    else:
        assert x>R(1)/2 and -y-x>u
    if e in mutable:
        assert dot((x,y),(1,q))==2-q*q
rows=[
    ('BC',  2, [21,6,23,1,20,10,13,11,20]),
    ('AC', -3, [23,20,7,7,14,9,17,14,14]),
    ('BD', -1, [14,15,12,10,23,3,19,18,11]),
    ('TL',None,[10,24,12,16,10,6,16,11,20])]
masks=[frozenset(e for e,b in zip(mutable,s,strict=True)if b)for s in product(range(2),repeat=6)]
def allowed(e,t):
    if e=='BC':return e in t
    if e=='AC':return e in t and not t.intersection(('BC','DE'))
    if e=='BD':return e in t and t.issubset(('BD','CE'))
    return e=='TL'
def mirror(t):return frozenset(''.join(letters[5-letters.index(c)]for c in reversed(e))for e in t)
for s in masks:
    assert (any(allowed(e,s)or allowed(e,mirror(s))for e,_,_ in rows[:3]))==bool(s)
exact=[1144-791*r,425-292*r,500-343*r,196*r-205]
for (e,b,a),count,minimum in zip(rows,[32,8,2,64],exact,strict=True):
    assert min(a)>=0 and sum(a)==125 and len(a)==9
    for k in range(1,7):
        for subset in combinations(letters,k):
            assert sum(v for pair,v in zip(H,a,strict=True)if set(pair)<=set(subset))<=25*(k-1)
    dry=[]
    for s in masks:
        if not allowed(e,s):continue
        Y=left if b is None else [y+R(b)*t/25 for y,t in zip(g,K,strict=True)]
        J=[covector(h,s) for h in H]
        W=[y-alpha*dot(a,col)/25 for y,col in zip(Y,zip(*J,strict=True),strict=True)]
        value=bound(W)
        assert value>R(3)/125
        dry.append(value)
    assert len(dry)==count and 500*min(dry)==minimum
    print(e,count,'masks, exact minimum',min(dry))
print('All four rows verified with strict gap above 3/125.')

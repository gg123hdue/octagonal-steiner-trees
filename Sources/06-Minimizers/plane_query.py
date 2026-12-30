"""Query the complete unsplit catalogue, or construct a split example.
All decisions and output coordinates use exact Q(sqrt(2)) arithmetic.
"""
from split import *
import show_unsplit as us
import argparse
if not __debug__:raise RuntimeError('Run with assertions enabled.')
MODELS=json.loads((ROOT/'split-models.json').read_text(encoding='ascii'))

def select(x,I):return tuple(x[i]for i in I)
def minus(I,J):return tuple(i for i in I if i not in J)
def best(x):
    return min((dot(f,x),i)for i,f in enumerate(W[len(x)+1]))
def splits(x,U):
    for i in range(1,len(U)//2+1):
        for I in combinations(U,i):
            J=minus(U,I)
            a,f=best(select(x,I));b,g=best(select(x,J))
            yield a+b,(I,f),(J,g)

def cases(x):
    if len(x)!=7 or x[0]<=0 or any(a>b for a,b in zip(x,x[1:])):
        raise ValueError('Use seven positive nondecreasing lengths.')
    L=best(x)[0]
    inc,M,Q=qval(x)
    E=list(splits(x,tuple(range(7))))
    T=min(a for a,*_ in E)
    assert L<=Q<=T==min(dot(f,inc)for f in allsplit())
    types=defaultdict(list)
    for value,U,V in E:
        if value>Q:continue
        assert len(U[0])in (2,3)
        I,g=U;J,k=V
        name='36'if len(I)==2 else'45'
        types[name].append((U,V))
        for value2,(H,h),(K,l)in splits(x,J):
            if value2!=best(select(x,J))[0]:continue
            assert len(H)==2
            C=tuple(sorted((U,(H,h),(K,l)),key=lambda rec:(len(rec[0]),rec)))
            assert tuple(len(I)for I,i in C)==(2,2,3)
            if C not in types['334']:types['334'].append(C)
    if '334'in types:assert '36'in types and '45'in types
    return L,Q,T,dict(types)

def triangle(x,y,t):
    assert 0<x<=y and o/2<=t<=1
    a=(1+q*t)*x/2;b=(1-(2-r)*t)*x/2
    P=[O,(y-q*a,a),(y-q*b,-b)]
    J=(y-r*b,z)
    return P,[(J,p)for p in P]
def model(x,i):
    n=len(x)+1
    t,d,h,_=(tuple(y)for y in MODELS[f'{n}.{i}'])
    inc=(x[0],)+tuple(a-b for a,b in zip(x[1:],x))
    E,A0,Z=eqn(t,d,h)
    ps={():O}
    for e,row in zip(E,A0):ps[e]=add(ps[e[:-1]],mul(dot(row,inc),V[e[-1]]))
    P=[ps[e]for e in pathseq(d)]
    assert P==pointsn(n,Z,inc)
    return P,[(ps[e[:-1]],ps[e])for e in E if ps[e[:-1]]!=ps[e]]
def attach(A,B,a,b,k,s):
    P,E=A;L,F=B
    def trans(v):
        x,y=sub(v,L[b])
        return add(P[a],rotate((x,s*y),k))
    return P+[trans(p)for i,p in enumerate(L)if i!=b],E+[(trans(v),trans(w))for v,w in F]
JOINS={(0,2):(3,1,7,1),(0,3):(3,1,7,1),(0,4):(3,3,2,-1),(0,5):(1,3,7,1),
       (1,1):(1,1,1,1),(1,2):(1,1,3,1),(1,3):(1,1,3,1),(1,4):(1,1,3,1),(1,5):(1,1,2,-1)}
def choose_45(i,j,y):
    if (i,j)!=(0,1):return JOINS[i,j]
    a,b,c=y
    if c-r*b+(2-r)*a>=0:return 3,1,0,-1
    if 3*(1-u)*a-q*b>=0:return 1,1,1,1
    return 2,1,3,1
def witness(x,types,t=o/2,v=o/2):
    if '334'in types:
        (I,i),(J,j),(K,k)=types['334'][0]
        R0=model(select(x,K),k)
        R1=attach(R0,triangle(*select(x,I),t),1,0,2,1)
        return attach(R1,triangle(*select(x,J),v),3,0,7,-1)
    if '36'in types:
        (I,i),(J,j)=types['36'][0]
        R0=model(select(x,J),j)
        a,k,s=MODELS[f'6.{j}'][3]
        return attach(R0,triangle(*select(x,I),t),a,0,k,s)
    (I,i),(J,j)=types['45'][0]
    y=select(x,I)
    return attach(model(y,i),model(select(x,J),j),*choose_45(i,j,y))
def validate(x,Q,Y):
    P,E=Y
    assert len(P)==len(set(P))==8 and all(a!=b for a,b in E)
    assert sum((norm(sub(a,b))for a,b in E),z)==Q
    vertices=set(P)|{v for e in E for v in e}
    assert len(vertices)==len(E)+1
    S={P[0]}
    for _ in vertices:
        for a,b in E:
            if a in S or b in S:S.update((a,b))
    assert S==vertices
    L=list(range(8));X=[]
    for c,i,j in sorted((norm(sub(P[i],P[j])),i,j)for i,j in pairs(8)):
        if L[i]==L[j]:continue
        X.append(c)
        L=[L[i]if k==L[j]else k for k in L]
    assert tuple(X)==x

DEFORM=tuple(map(R,(11,12,15,16,40,41,42)))
def deformation(h):
    assert 0<=h<=o/2
    P,_,(a,b,e,f),_=flex(*DEFORM[:4],o/10,9*o/10)
    X=(b+h,-b);Y=(h,z);Z=(r*f-q*e,e)
    E=[(P[0],X),(P[4],X),(X,Y),(Z,Y),(P[1],Z),(P[2],Z)]
    if Y!=P[3]:E.append((Y,P[3]))
    return attach((P,E),model(DEFORM[4:],1),2,1,4,1)

SAMPLES={'one':(11,17,24,27,33,35,36),'two':(4,5,7,10,20,21,22),
         'finite':(5,9,10,11,17,18,19),'flex':DEFORM}
def args_x(args):
    if len(args)==1:
        name=args[0]
        if name in SAMPLES:
            return DEFORM if name=='flex'else tuple(map(R,SAMPLES[name]))
        if name in ('gap7','gap12','peak8','peak23'):return getattr(us,name)()
    return tuple(map(us.parse,args))
def run_query(args):
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lengths',nargs='+',help='seven lengths or peak23, peak8, gap12, gap7, finite, one, two, flex')
    parser.add_argument('--full',action='store_true',help='print exact coordinates and arms')
    parser.add_argument('--theta',default='1/2',type=us.parse,help='first triangle parameter in [1/2,1]')
    parser.add_argument('--phi',default='1/2',type=us.parse,help='second triangle parameter in [1/2,1]')
    parser.add_argument('--deform',type=us.parse,help='for flex only, h in [0,1/2], overrides theta and phi')
    a=parser.parse_args(args)
    if not o/2<=a.theta<=1 or not o/2<=a.phi<=1:parser.error('theta and phi must be in [1/2,1]')
    try:
        x=args_x(a.lengths)
        L,Q,T,types=cases(x)
    except (ValueError,ZeroDivisionError)as ex:parser.error(str(ex))
    if a.deform is not None and (x!=DEFORM or not 0<=a.deform<=o/2):parser.error('Use flex and a deformation in [0,1/2].')
    if Q<T:return us.run(a.lengths+(['--full']if a.full else []))
    print('r = sqrt(2)')
    print('x =',x)
    print('L =',L,' Q =',Q,' T =',T)
    for name,F in types.items():
        print('Active',name,'rank partitions (one-based)')
        for K in sorted({tuple(I for I,_ in Y)for Y in F}):
            print('   ',' + '.join(''.join(str(a+1)for a in I)for I in K))
    print('Sets admitting cuts:',('two-cut locus has dimension 2, split locus at least 2'if '334'in types
          else 'split locus has dimension 1'if '36'in types else 'nonempty and finite'))
    P,E=witness(x,types,a.theta,a.phi)if a.deform is None else deformation(a.deform)
    validate(x,Q,(P,E))
    print('One representative verified by Kruskal, connectivity and total cost.')
    if a.full:
        Y=P+sorted({v for e in E for v in e}-set(P))
        for i,v in enumerate(Y):print('  p'+str(i),'=',v)
        for v,w in E:print('  p%d -- p%d'%(Y.index(v),Y.index(w)),norm(sub(v,w)))
if __name__=='__main__':run_query(sys.argv[1:])

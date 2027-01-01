"""Exact ordered single-block bounds, supplementary to check_one.py."""
from check_one import *
PARAMETERS={"10":[[65,136],[360,-48],[-127,205],[127,12],[-230,320],[217,0]],"30":[[128,86],[830,-456],[-257,216],[-298,602],[-1269,1041],[199,0]],"51":[[22,6],[12,16],[-18,-21],[40,15],[36,-10],[20,0]],"60":[[50,10],[84,-20],[-70,-37],[78,11],[-154,144],[46,0]]}
class Profile(Check):
    def __init__(self,g,i,table=PARAMETERS):
        self.table=table
        super().__init__(g,i)
        self.m,self.d=map(tuple,table[str(g)+str(i)][-2:]) if str(g)+str(i)in table else ((1,0),(1,0))
        if self.gi==(6,2):self.allowed=corners+(2,)
        self.maxrank=Counter()
    def row(self,word,far,near):
        v=super().row(word,far,near)
        if word[0]==2:return (*v[:4],mul((10,0),self.m))
        if word[0]==0:return v
        return (*v[:4],mul((-10,0),self.d))
    def evaluate(self,tree,far=None,near=None):
        if far is None:far,near={},{}
        kind,*args=tree
        self.stats[kind]+=1
        if kind=='far':
            j,children=args
            assert type(j)is int and 0<=j<6 and j not in far and len(children)==8
            for n,child in enumerate(children):self.evaluate(child,{**far,j:n},near)
        elif kind=='hit':
            j,children,groups=args
            assert type(j)is int and 0<=j<20 and len(children)==len(groups)
            assert sorted(e for g in groups for e in g)==sorted(near.get(j,U))
            for child,edges in zip(children,groups):
                assert edges and all(type(i)is int for i in edges)
                self.evaluate(child,far,{**near,j:edges})
        else:
            assert kind=='done'
            rows,=args
            coeff=[Z]*5
            strict=False
            for a,b,word in rows:
                assert type(a)is type(b)is int and pos((a,b))
                self.stats['terms']+=1
                strict|=word[0]==2
                v=self.row(word,far,near)
                coeff=[add(x,mul((a,b),y)) for x,y in zip(coeff,v)]
            assert strict and all(x==Z for x in coeff[:4]) and le(Z,coeff[4])
            if coeff[4]==Z:
                self.stats['tight']+=1
                if self.m==self.d:return
                M=[self.row(w,far,near)for a,b,w in rows]
                assert len(M)==5 and det([v[:4]for v in M[:4]])!=Z
                self.maxrank['unique']+=1
                a,b,x,y,_,_=map(tuple,self.table['%d%d'%self.gi])
                p=[mul((5,0),v)for v in [a,b,mul((16,0),x),mul((16,0),y)]]+[(16,0)]
                for v in M:
                    assert sum_pair([mul(c,s)for c,s in zip(v,p)])==Z,(self.gi,M,p)
def sum_pair(L):
    s=Z
    for u in L:s=add(s,u)
    return s

# For each representative, an extra point on Y[l]Y[r] has fraction
# numerator/denominator, stored as an exact field element pair.
SPECIAL={"10":[0,6,[-447,320],[-228,204]],"30":[5,9,[-1468,1041],[-871,643]],"51":[5,9,[8,-5],[5,-1]],"60":[5,9,[-100,72],[-31,26]]}
EXTRA={'10':((0,1736),(0,1736)),'30':((0,-1592),(0,1592)),
       '51':((0,-160),(0,-160)),'60':((0,0),(736,0))}
def witness(gi,p):
    a,b,x,y,m,D=map(tuple,p)
    assert all(map(pos,(a,b,D,sub(m,D))))
    c=Check(*map(int,gi))
    X=[times(a,v)for v in c.X]
    Y=[plus(times(b,v),scale(16,(x,y)))for v in c.Y]
    assert X[int(gi[1])]==O
    threshold=mul((32,0),m)
    assert all(any(le(threshold,dot(p,n))for n in F)for p in Y[:6])
    assert any(all(le(dot(p,n),threshold)for n in F)for p in Y[:6])
    l,r,n,d=SPECIAL[gi]
    z=EXTRA[gi]
    assert (l,r)in E and pos(n)and pos(sub(d,n))
    assert times(d,diff(z,Y[l]))==times(n,diff(Y[r],Y[l]))
    cost=mul((32,0),D)
    for A,B in [(X,Y+[z]),(Y,X)]:
        for i,j in E:
            mid2=plus(A[i],A[j])
            for h in (i,j):
                assert any(all(le(dot(diff(A[h],b),f),cost)and
                               le(dot(diff(mid2,scale(2,b)),f),add(cost,cost))
                               for f in F)for b in B)
    print(gi,'nearest site value',m,'drawing upper bound',D,'all 36 half rods covered')
def verify_profile():
    data=json.loads(Path(__file__).with_name('profile.json').read_text(encoding='ascii'))
    assert set(data)=={str(g)+str(i)for g in range(8)for i in range(3)}
    stat=Counter()
    exceptions=Counter()
    for k,t in sorted(data.items()):
        c=Profile(*map(int,k))
        c.evaluate(t)
        stat.update(c.stats)
        exceptions.update(c.maxrank)
    assert stat==Counter(far=94,hit=119,done=802,terms=3295,tight=323)
    assert exceptions==Counter(unique=6)
    print('Verified all 24 ordered bounds',dict(stat))
    for k,p in PARAMETERS.items():witness(k,p)
if __name__=='__main__':verify_profile()

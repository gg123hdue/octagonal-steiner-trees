"""Exact isolation and shape of the optimum at the distinguished sextuple.
The proof uses only integer matrix operations and Q(sqrt(2)) order.
"""
from six_exact import require,trees,coords,rhs,dual,cost,matrix,rank,let,Path,json,sys,combinations
from qfield import Q,F,r,q,u,h,alpha
def dot(a,b):return sum(t*z for t,z in zip(a,b))
def sub(a,b):return [x-y for x,y in zip(a,b)]
def add(a,b):return [x+y for x,y in zip(a,b)]
def scale(t,a):return [x*t for x in a]
def inv(A):
    n=len(A)
    B=[list(map(F,row))+[F(i==j)for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n)if B[j][i])
        B[i],B[j]=B[j],B[i]
        B[i]=[v/B[i][i]for v in B[i]]
        for j in range(n):
            if i!=j and B[j][i]:
                B[j]=sub(B[j],scale(B[j][i],B[i]))
    require(all(row[:n]==[F(i==j)for j in range(n)]for i,row in enumerate(B)),"inverse")
    return [row[n:]for row in B]
def det(A):
    U=[[(Q(0)+t)for t in a]for a in A];d=Q(1)
    for i in range(len(A)):
        j=next(j for j in range(i,len(A))if U[j][i]!=0)
        if j!=i:U[i],U[j]=U[j],U[i];d=-d
        d=d*U[i][i]
        for j in range(i+1,len(A)):
            if U[j][i]!=0:U[j]=sub(U[j],scale(U[j][i]/U[i][i],U[i]))
    return d
def translated(v):return [Q(a,b)/2 for a,b in v]
X=('AB','ABC','EF')
A=matrix(X)
cols=list(zip(*A))
C=[Q(*c) for c in cost]
b=translated(rhs('ideal')[0])
w=1-u;m=3*u-2
R=[3,14,18,30,34,47,52,59,64]
N=[cols[j]for j in R]
K=[1,1,-1,0,1,0,-1,0,1,0]
g=[-u,u,-w,-1,w,1,-w,-1,w,1]
beta=5-3*r
rho=(4+r)/14
extra={1:[13,17,29,33],-1:[53,65]}
def f(sign):return add(g,scale(m*sign,K))
def bases():
    require(dot(K,b)==0 and dot(g,b)==7+r,'centre')
    W={}
    for s in [1,-1]:
        y=f(s)
        slack=[C[j]-dot(col,y) for j,col in enumerate(cols)]
        require(min(slack)==0 and [i for i,d in enumerate(slack)if d==0]==sorted(R+extra[s]),'tight rays')
        for j in extra[s]:
            require(dot(cols[j],K)==s,'transverse choice')
            W[j]=inv(list(zip(*(N+[cols[j]]))))
    V=[add(b,scale(Q(1)/(2*C[i]),cols[i])) for i in range(48)]
    pos=[v for v in V if dot(v,K)>0]
    neg=[v for v in V if dot(v,K)<0]
    def feasible(j,v):return all(dot(row,v)>=0 for row in W[j])
    for v in V:
        s=1 if dot(v,K)>=0 else -1
        require(any(feasible(j,v)for j in extra[s]),'outside the principal cone')
    for a in pos:
        for z in neg:
            t=dot(a,K)/(dot(a,K)-dot(z,K))
            v=add(scale(1-t,a),scale(t,z))
            require(dot(v,K)==0 and feasible(13,v),'bad section')
    print('Principal value through radius 1/2:',len(V),'vertices and',len(pos)*len(neg),'section tests')
    out=[]
    for s in (1,-1):
        for j in extra[s]:
            V0=W[j]
            def D(row):
                v=row+[-sum(row[a::2])for a in range(2)]
                return max(max(abs(x),abs(y),(abs(x)+abs(y))*u)for x,y in zip(v[::2],v[1::2]))
            out.append(min(dot(row,b)/D(row)for row in V0[:9]))
    require(out==[r/4,r/8,r/8,r/4,r/4,r/4],'simplex radii')
    print('Full simplex radii:',*out)
    return W
def test_gap(data):
    require(beta*rho==w,'intercept')
    targets={('AC','ABC','EF'):[15,19],('AB','ABC','DF'):[31,35]}
    for s in (1,-1):
        tight={}
        for n in trees():
            if n==X:continue
            d,y=data['ideal']['.'.join(n)][2:]
            dual(matrix(n),'ideal',d,y)
            v=sub([Q(a,b0)/d for a,b0 in y],f(s))
            diff=dot(b,v)
            slopes=[dot(v,cols[i])/C[i] for i in range(48)]
            require(diff>=w and diff+rho*min(slopes)>=0,'support misses radius')
            if diff+rho*min(slopes)==0:
                require(diff==w and min(slopes)==-beta,'not a common slope')
                tight[n]=[i for i,z in enumerate(slopes)if z==-beta]
        require(tight==(targets if s<0 else {}),'contact directions')
    print('All 208 separating supports verified. Sharp radius:',rho)
    d=rho/r
    for a,c in ((Q(0),Q(0)),(d,Q(0)),(Q(0),d)):
        v=add(b,add(scale(a,cols[15]),scale(c,cols[19])))
        H=matrix(('AC','ABC','EF'))
        t=a+c
        x={3:3*u/2-Q(1)/2-a-2*c,4:1+2*t,13:(1+u)/2,17:u/2-t,
           34:Q(1),47:u,50:w+2*t,59:3*u/2-a,64:u,65:Q(1)/2}
        require(min(x.values())>0 and [sum(row[i]*x[i] for i in x)for row in H]==v,'runner realization')
        require(sum(C[i]*z for i,z in x.items())-dot(v,f(-1))==w-beta*r*t,'runner length')
    print('All nearest ties attained by the displayed family and its half-turn.')
if __name__=='__main__':
    bases()
    test_gap(json.loads(Path(__file__).with_name('six_witness.json').read_text()))

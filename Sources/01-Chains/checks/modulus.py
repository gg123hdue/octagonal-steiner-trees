from stability import *

H='AB AC BC BD CD CE DE DF EF'.split()
prices=[Q(1)/2,Q(1)/2,(1+r)/4,Q(1)/4,Q(1)/2,Q(1)/4,(1+r)/4,Q(1)/2,Q(1)/2]
def gradient(e):
    a,i=map(let.index,e)
    x,y=sub((b+[0,0])[2*i:2*i+2], (b+[0,0])[2*a:2*a+2])
    x0=1 if x>0 else -1
    y0=1 if y>0 else -1
    v=(x0*q,y0)if abs(x)<abs(y)else(x0,y0*q)
    return [z*(int(j==i)-int(j==a))for j in range(5)for z in v]
L=[gradient(e)for e in H]
def grank(ids):
    cl={i:i for i in let}
    for i in ids:
        a,b0=map(cl.get,H[i])
        if a!=b0:cl={x:(a if y==b0 else y)for x,y in cl.items()}
    return 6-len(set(cl.values()))

def qinv(A):
    n=len(A)
    B=[[(Q(0)+z)for z in row]+[Q(int(i==j))for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n)if B[j][i]!=0)
        B[i],B[j]=B[j],B[i]
        B[i]=[v/B[i][i]for v in B[i]]
        for j in range(n):
            if i!=j and B[j][i]!=0:
                B[j]=sub(B[j],scale(B[j][i],B[i]))
    require(all(row[:n]==[int(i==j)for j in range(n)]for i,row in enumerate(B)),"inverse")
    return [row[n:]for row in B]
def Nl(z):return sum(max(abs(a),abs(b))+q*min(abs(a),abs(b))for a,b in zip(z[::2],z[1::2]))
def easy(x):
    p=[]
    for j in range(6):
        for s in [F(0),F(-1,2),F(-1,4)]:
            t=sub(x,scale(s,b))+[0,0]
            p.append((Nl(sub(t,t[2*j:2*j+2]*6)),j,s))
    return min(p)

def upper_constant():
    from short_proof import dn,last
    labels=[[(2+r)/5,(2+r)/5],[Q(1)/2+3*r/5,(27-9*r)/10],[(19-2*r)/10,(18*r-11)/10]]
    for j in range(3):
        ids=[i for i,e in enumerate(H)if let[j]in e]
        for s,value in zip((1,-1),labels[j]):
            item=[]
            for k in range(1,len(ids)+1):
                for I in combinations(ids,k):
                    d=sub(f(s)[2*j:2*j+2],scale(alpha,[sum(L[i][l]for i in I)for l in range(2*j,2*j+2)]))
                    item.append((dn(d),I))
            require(max(v for v,I in item)==value,'upper constant')
    V=(19-2*r)/10
    pairs=[]
    for I in combinations(range(9),5):
        if grank(I)!=5:continue
        for s in (1,-1):
            d=last(sub(f(s),scale(alpha,[sum(L[i][j]for i in I)for j in range(10)])))
            require(dn(d)<=V and dot(d,b)==0,'upper support')
            if dn(d)==V:
                pairs.append([j for j in range(48)if dot(cols[j],d[:10])==V*C[j]])
    require(sorted(pairs)==[[23],[23],[27],[27]],'upper equality')
    print('Sharp upper modulus and all extreme rays verified',V)

def check_tables():
    require([dot(row,b)for row in L]==[2]*9 and sum(prices)==5*alpha,'contacts')
    require([dot(prices,col)for col in zip(*L)]==g,'leaf force identity')
    require(det([[dot(a,c)for c in N]for a in L])==448-320*r,'transversality')
    P=b+[0,0]
    for i,j in combinations(range(6),2):
        x,y=sub(P[2*j:2*j+2],P[2*i:2*i+2])
        if let[i]+let[j] in H:
            require(min(abs(x),abs(y),abs(abs(x)-abs(y))*u)>=q/2,'support sector')
        else:
            require(Nl((x,y))>2+q,'noncontact')
    G=qinv(L+[K])
    D=(39*r-2)/28; a0=(3-r)/20
    sharp=a0/D
    require(sharp==(115*r-72)/2170,'simplification')
    def lift(z,k):return [dot(row,z+[k])for row in G]
    def sharp_test(t):
        jj=[0,10,20,21,29,30,35,40,47]
        base=[cols[i]for i in jj]+[b]
        dual=[dot(row,[C[i]for i in jj]+[Q(0)])for row in qinv(base)]
        pr=[dot(row,t)for row in qinv(list(zip(*base)))]
        require(min(pr[:9])>0 and dot(dual,t)==D and dot(dual,b)==0,'exposing functional')
        require(all(dot(dual,cols[i])<=C[i]for i in range(48)),'outside the dual ball')
        require(dual[0]!=sum(dual[::2]),'two distinct supports')
        print('Sharp direction. Cost',D,'dual',dual,'primal',pr)
    special=[0,1,2],[6,7,8]
    a=lift([0]*9,1)
    require(easy(a)[0]==3*u-1 and m>sharp*easy(a)[0],'transverse generator')
    for i in range(9):
        x=lift([int(k==i)for k in range(9)],0)
        c=easy(x)[0]
        require(c<3 and min(prices[i],alpha-prices[i])>sharp*c,'single edge')
    for i in range(6):
        for j in range(i+2,6):
            ids=[k for k,e in enumerate(H)if let[i]<=e[0]and e[1]<=let[j]]
            x=lift([-int(k in ids)for k in range(9)],0)
            fee=(j-i)*alpha-sum(prices[k]for k in ids)
            if ids in special:
                require(fee==a0,'triangle fee')
                if i==0:sharp_test(x)
            elif len(ids)<9:
                require(easy(x)[0]<3 and fee>=2*a0>3*sharp,'flat certificate')
            else:
                require(easy(x)[0]==0 and fee==0,'scaling')
    for j in range(1,9):
        for z in combinations(range(9),j):
            fee=alpha*grank(z)-sum(prices[i]for i in z)
            require(fee>=a0 and ((fee==a0)==(list(z)in special)),'rank table')
    print('All contact directions and 510 nontrivial rank inequalities verified.')
    print('Sharp local stability modulus',sharp)
if __name__=='__main__':
    check_tables()
    upper_constant()
    print('PASS')

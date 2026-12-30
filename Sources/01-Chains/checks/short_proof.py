"""Small hand certificates for the sharp stability radius. No witness file."""
from stability import *
def dn(v):
    return max(max(abs(x),abs(y),(abs(x)+abs(y))*u) for x,y in zip(v[::2],v[1::2]))
def last(v):return v+[-sum(v[::2]),-sum(v[1::2])]
def flip(v):return [-v[2*(5-i)+j] for i in range(6) for j in (0,1)]
def split(v,e):return [sum(v[2*let.index(i)+j] for i in e)for j in range(2)]
def supports():
    a=2*q;d=2-r;s=q*q
    return [
      ([-a,d,-s,-1,0,a,-a,-d,a,d,1,-q],w,d,beta),
      ([-a,d,-s,-1,0,a,-q,-1,q,1,1,-q],q,d,3*r-4),
      ([-1,q,-a,-d,a,d,-a,-d,a,d,1,-q],beta,d,beta),
      ([-q,1,-d,-d,-1,q,s,-1,a,d,1,-q],3*w,r,3*q),
      ([-q,1,-d,-a,-q,1,q,-1,d,a,q,-1],6*r-8,a,d),
      ([-1,q,-1,q,-1,q,1,-q,1,-q,1,-q],Q(1),r,2-q),
      ([-1,q,-1,-q,0,0,0,0,1,q,1,-q],4*q-1,Q(1),Q(1)),
      ([-d,a,-q,-1,-d,d,-q,-q,1,q,1,-q],(5*q-1)/2,Q(1),Q(1)),

    ]
def table():
    good={}
    for i,(v,gap,d1,d2)in enumerate(supports()):
        require(dn(v)<=1 and sum(v[::2])==sum(v[1::2])==0,'force')
        for j,y in enumerate([v,flip(v)]):
            tag='123456789'[i] if j==0 else 'abcdefghi'[i]
            require(dot(y[:10],b)-7-r==gap,'length')
            for s,d in ((1,d1),(-1,d2)):
                v0=sub(y,last(f(s)))
                require(dn(v0)==d,'slope')
                require(gap>=w and gap-d*rho>=0 and ((gap==d*rho)==(i==0 and s<0)),'gap')
                if i:require(gap-d/2>=(5*q-2)/2,'margin through 1/2')
                if i==0 and s<0:
                    require([l for l in range(48)if dot(cols[l],v0[:10])==-d*C[l]]==([15,19]if j else[31,35]),'equality rays')
            if j and y==v:continue
            good[tag]=[t for t in trees() if all(dn(split(y,e))<=1 for e in t)]
    T=list(trees());out=''
    win={('AB','ABC','DF'),('AC','ABC','EF')}
    for t in T:
        tag=next((k for k in good if t in good[k]and ((k in '1a')==(t in win))),'.')
        require((tag=='.')==(t==X),('coverage',t))
        out+=tag
    print('Support table, paths')
    for i in range(0,90,9):print(T[i][1],out[i:i+3],out[i+3:i+6],out[i+6:i+9])
    print('Stars',' '.join(out[i:i+3] for i in range(90,105,3)))
    return out
def principal():
    V={k:inv(list(zip(*(N+[cols[k]])))) for k in (13,33,53,65)}
    B=V[13][:9]
    modifications={33:[-1,2,-1,1,-2,1,1,0,-1],53:[-1,2,0,0,0,0,2,0,0],65:[-1,2,-1,1,0,0,1,0,1]}
    for j,y in modifications.items():require(V[j][:9]==[add(row,scale(x,K))for row,x in zip(B,y)],'basis formula')
    for z,t in zip(B,[0,u,-u,w,0,0,0,0,0]):
        require(dn(last(add(z,scale(t,K))))<=2*dot(z,b),'equator')
    for i in range(48):
        v=add(b,scale(Q(1)/(2*C[i]),cols[i]))
        if dot(v,K)==0:continue
        k=(33 if i==45 else 13)if dot(v,K)>0 else (65 if i in (21,41)else 53)
        require(all(dot(row,v)>=0 for row in V[k]),'selected ray')
    print('Equator rows and explicit principal bases verified.')
if __name__=='__main__':
    table()
    principal()
    print('PASS')

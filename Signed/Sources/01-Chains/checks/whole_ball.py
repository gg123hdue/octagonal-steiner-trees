"""Independent vertex check of the exact three-topology formula on E <= 1/2."""
from short_proof import *
def points(bl):
    x=bl+[Q(0),Q(0)]
    return [x[i:i+2]for i in range(0,12,2)]
def length(v):
    a,bx=sorted(map(abs,v))
    return bx+q*a
def realize(v,y):
    A,B,C,D,E,F0=points(v)
    ax,ay=A;bx,by=B;cx,cy=C;dx,dy=D;ex,ey=E;fx,fy=F0
    l=max(Q(0),(ax+ay-cy+cx-2*bx)/2,dy-by)
    h=min(cx-bx,ay-cy+cx-bx,(dx+dy-bx-by)/2)
    require(l<h,'empty competitor interval')
    d=fx+fy-ex-dy
    require(min(cy-cx+bx-by,d,ex-dx-d)>=0,'non-support direction')
    for z in [l,h]:
        t=cx-bx-z
        J1=[cx-t,cy-t];J2=[bx+z,by+z];J3=D;J4=[ex,fx+fy-ex]
        edges=[(A,J1),(B,J2),(C,J1),(D,J3),(E,J4),(F0,J4),(J1,J2),(J2,J3),(J3,J4)]
        require(sum(length(sub(a,c))for a,c in edges)==dot(y[:10],v),'failed construction')
def check():
    y=flip(supports()[0][0])
    z=flip(y)
    XL=('AC','ABC','EF')
    require(all(dn(split(y,e))<=1 for e in XL),'bad left support')
    moves=[add(b,scale(Q(1)/(2*C[i]),cols[i])) for i in range(48)]
    for s in (1,-1):
        diff=sub(y[:10],f(s))
        inner=[v for v in moves if dot(v,diff)<=0]
        outer=[v for v in moves if dot(v,diff)>0]
        total=0
        def check_vertex(v):
            require(dot(v,diff)<=0,'outside half-space')
            realize(v,y)
            for sign in (1,-1):
                require(dot(z[:10],v)>dot(f(sign),v),'simultaneous competitors')
        for v in inner:
            check_vertex(v);total+=1
            if dot(v,diff)==0:continue
            for t in outer:
                a=dot(v,diff)/(dot(v,diff)-dot(t,diff))
                vz=add(scale(1-a,v),scale(a,t))
                require(dot(vz,diff)==0,'slice')
                check_vertex(vz);total+=1
        require(total>0,'empty slice')
        print('Competitor polytope',s,len(inner),'old and',total-len(inner),'crossing checks')
    for j in [15,19]:
        v=add(b,scale(Q(1)/(2*r),cols[j]))
        realize(v,y)
        require(dot(y[:10],v)-dot(f(-1),v)==w-beta/2,'gap at 1/2')
    realize(b,y)
    print('PASS: exact three-topology formula through 1/2')
if __name__=='__main__':check()
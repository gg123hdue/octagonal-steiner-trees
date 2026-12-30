"""Coefficient rows used by both verifiers. Entries of lists are numbered 1,...,7."""
from pathlib import Path
from octfield import K, Z, U, R, q, u, row, add, scale, eye
from itertools import combinations, product

SPECIAL=(40,41,43)
SLOTS=((1,2,3,4,6),(1,2,5,6,3),(1,4,5,6,2))
RAW=(K(-15,19,14),K(3,6,14),K(13,-2,14),K(-1,5,7),u)
COEFF={0:K(2,3,28),7:K(3,-1,7)}
SHIFT={0:(4-7*R,-2+R,R,-5*R,4-R),
       7:(4-6*R,10*R-16,10*R-16,Z,20-16*R)}
X=tuple( [2848-12*R,9386-3396*R]+[11834-4220*R]*3+[17854-6483*R]*2 )
BASIS=((10,13,48,99,-4,-5,-7),(12,31,37,47,99,-4,-7),(14,31,49,98,99,-3,-7))
PEAK=(K(165877,61904,253463),K(-18721,28526,21623),K(16342645,283732,16746233))

def price_rows(src):
    arr=[row(s.split('/')[0]) for s in (Path(src)/'rowsd5.dat').read_text().splitlines()]
    assert len(set(arr))==len(arr)==98 and all(len(a)==7 and min(a)>0 for a in arr)
    ext={}
    for i,slots in zip(SPECIAL,SLOTS):
        assert arr[i]==tuple(RAW[slots.index(j)] if j in slots else U for j in range(1,8))
        ext[i]=list(arr)
        for h in (0,7):
            dif=tuple(SHIFT[h][slots.index(j)]/28 if j in slots else Z for j in range(1,8))
            v=add(add(arr[i],dif),scale(COEFF[h],eye(7)[5]))
            assert min(v)>0
            ext[i].append(v)
    return arr,ext

def smaller():
    """Known rows through seven, used only for the disk checks."""
    C,A,B,D=(2+R)/4,(10-R)/14,(6+5*R)/14,3-3*u
    M={2:[(U,)],3:[(u,U)],4:[(C,u,U),(A,B,U)],
       5:[(u,U,u,U),(5-3*R,R-U/2,3*R-7*U/2,U),
          (2*q,u,D,U),(D,D,u,U),(U/4+u,C,u,U),(B,A,B,U)]}
    M[6]=[tuple(U*t/r[0] for t in r[1:]) for r in [
      (4,1+R,4,3,2+R,4),(14,6+2*R,14,4+6*R,7*R,14),(14,7*R,10+R,14,7*R,14),
      (14,7*R,14,10-R,6+5*R,14),(4,2*R,4,2+R,2*R,4),(4,16-9*R,6-2*R,8-3*R,2*R,4),
      (2,-4+4*R,R,2,R,2),(4,-8+8*R,-4+5*R,2+R,6-2*R,4),(2,13-8*R,6-3*R,6-3*R,R,2),
      (4,2+R,1+2*R,2+R,2*R,4),(2,-11+9*R,-4+4*R,R,6-3*R,2),
      (12,2+6*R,6+2*R,10+R,-2+7*R,10+2*R),(14,11+R,6+5*R,10-R,6+5*R,14),
      (2,-8+7*R,10-6*R,-1+2*R,-7+6*R,2)]]
    H,I=M[4]
    v=[(u,U)+w for w in M[5][1:]]+[H+H,H+I,I+H,I+I,(C,C,u,U,u,U),(C,A,B,U,u,U)]
    a,b,c,d=(1+2*R)/4,(9+3*R)/14,(8-3*R)/4,(7*R-8)/2
    v.extend((t,)+M[6][j-1] for j,t in zip(
        [1,2,3,6,7,8,9,10,11,12,13,14],[a,b,b,9*q/4,c,c,d,a,d,2*R/3,B,(9*R-11)/2]))
    M[7]=v+[((4+R)/7,(19-4*R)/14,B,A,B,U),(C,(5-R)/4,U/4+u,C,u,U),
            (2*q,R-U/2,2*q,u,D,U),(D,D,D,D,u,U),(2*q,R-U/2,3*R-7*U/2,c,(4-R)/4,(5-2*R)/2)]
    for m in M:assert len(set(M[m]))==len(M[m]) and all(min(t)>0 and len(t)==m-1 for t in M[m])
    return M

def divisions(M):
    out=[]
    for m in [2,3,4]:
        for S in combinations(range(7),m-1):
            for f,g in product(M[m],M[9-m]):
                a,b=iter(f),iter(g)
                out.append(tuple(next(a) if j in S else next(b) for j in range(7)))
    assert len(out)==910
    return out

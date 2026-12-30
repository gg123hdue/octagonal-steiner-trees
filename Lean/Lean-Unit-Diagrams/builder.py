from circle import *
from pathlib import Path
import json,sys
OUT=Path(__file__).resolve().parent
def q(x):
    return f'({x})' if x<0 else str(x)
def pf(f):
    return 'form '+' '.join(map(q,f))
def spec(rows,w):
    if not w.origin:return f'(.tip {w.color})'
    a,b,e,v=w.origin
    return f'(.merge {e} {spec(rows,rows[a])} {spec(rows,rows[b])})'
def cell(rows,w):
    def span(s):
        return '⟨'+','.join(map(pf,s))+'⟩'
    def lst(u):
        return '['+','.join(map(str,u))+']'
    u=w.rim
    rim='⟨⟨%d,%d⟩,%s,%s,%s,%d,%d⟩'%(*u.end,lst(u.dirs),lst(u.sides),lst(u.turns),u.entry,u.exit)
    return '⟨⟨%d,%s,%s,%s,%s⟩,%s,%s⟩'%(w.color,span(w.root),pf(w.cap),rim,spec(rows,w),span(w.shape),span(w.force))
def send(file,s):
    (OUT/(file+'.lean')).write_text(s,encoding='utf8',newline='\n')
def weak(a):
    return a,False
def strong(a):
    return a,True
def both(I):return [weak(I[0]),weak(neg(I[1]))]
def conflict(A,B):
    f,k=A
    g,l=B
    u,v=sign(f[2:]),sign(g[2:])
    if u<0 or v>0:return False
    a,b=mul(f[:2],g[2:])
    c,d=mul(f[2:],g[:2])
    s=sign((a-c,b-d))
    return s>0 or s==0 and (k and v<0 or l and u>0)
def block(ps):
    for i,f in enumerate(ps):
        for j,g in enumerate(ps):
            if conflict(f,g):
                assert i<256 and j<256
                return i+256*j
def implication(ps,f):
    for i,(g,_) in enumerate(ps):
        if g==f:return i
    h=block([strong(neg(f)),*ps])
    assert h is not None
    return 256+h
def enclosed(ps,d):
    return implication(ps,d[0])+131072*implication(ps,neg(d[1]))
def shape(pos,P,Q,e):
    i,j=P.color,Q.color
    K=sub(Q.root,P.root)
    v=minus(E[e],P.rim.end)
    D=sub(K,pos(v))
    a,b=det(D,V[j]),det(D,V[i])
    x,y=axis_distance(a,i),axis_distance(b,j)
    u,w=diff(P.cap,x),diff(Q.cap,y)
    C=plus(u,w)
    return [strong(x),strong(y),weak(u),weak(w),strong(C),weak(diff(H,C))]
def prev(mode,P,Q):
    sh=both(P.shape)+both(Q.shape)+([strong(ARG)] if mode>=4 else [])
    ft=both(P.force)+both(Q.force)
    return sh,ft
def pairCode(mode,pos,P,Q):
    sh,ft=prev(mode,P,Q)
    if not meet(P.shape,Q.shape):
        h=block(sh); assert h is not None
        return h
    if not meet(P.force,Q.force):
        h=block(ft); assert h is not None
        return 65536+h
    hints=[]
    for e in range(6):
        z=block(sh+shape(pos,P,Q,e))
        if z is None:return
        hints.append(z)
    return 131072+sum(n<<(16*i)for i,n in enumerate(hints))
def basefile(mode,rows):
    return 'import Lattice\nnamespace Disk\n'+''.join(f'def c{mode}_{i} : Box := {cell(rows,b)}\n' for i,b in enumerate(rows))+'end Disk\n'

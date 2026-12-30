from tables import *

def one_bar(mode,pos,P,Q,sh,e):
    h=P.color
    v=join(P.rim.end,E[e])
    if minus(Q.rim.end,v) not in E:return 0
    M=sub(sub(pos(v),P.root),Q.root)
    a=det(M,V[(h+1)%3])
    c=det(M,V[h])
    z=axis_distance(a,h)
    gap=diff(diff(plus(P.cap,Q.cap),H),z)
    A=sh+[weak(g) for g in (c,neg(c),diff(P.cap,z),diff(Q.cap,z),gap)]+[strong(z)]
    b=block(A)
    if b is not None:return b
    print('hit',mode,e,v,flush=True)
    last=diff(ARG,ONE)
    result=65536+enclosed(A,(last,last))+(implication(A,neg(gap))<<34)
    assert result<2**52
    return result

def all_bars(mode,pos,P,Q):
    if P.color!=Q.color or len(Q.rim.dirs)<2:return 0
    sh,ft=prev(mode,P,Q)
    h=block(sh)
    if h is not None:return h
    h=block(ft)
    if h is not None:return 65536+h
    return 131072+sum(one_bar(mode,pos,P,Q,sh,e)<<(52*e) for e in range(6))

def run(mode):
    rows,_,_=close(mode%4,mode<4)
    pos=lattice(mode%4)
    hs=bracket(bracket(all_bars(mode,pos,P,Q) for Q in rows) for P in rows if len(P.rim.dirs)==2)
    src=f'import Rows{mode}\nimport Finish\n'+head
    src+=f'def exitHints{mode} : List (List Nat) := {hs}\n'
    src+=f"theorem starts{mode} : Seeds {mode} table{mode} :=\n  seeds_cert (by decide +kernel)\n"
    src+=f"#time theorem ends{mode} : Scanned {mode} table{mode} table{mode} :=\n  allLeft_sound exitHints{mode} (by decide +kernel)\n"
    send(f'Final{mode}',src+'end Disk\n')

if __name__=='__main__':
    for k in range(8):run(k)

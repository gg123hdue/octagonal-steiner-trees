from tables import *
from builder import *
# A hint can only direct the Lean checker to an atom. It cannot
# introduce a bound or remove a case from the list being checked.
def restrictions(k,A,counts):
    n=len(A.dirs)
    sector=[(v-k%4)%8 for v in S]
    order=list(range(n))
    side=list(A.sides)
    loads=[F[d]for d in A.dirs]
    used=[O]*n
    while len(order)>2:
        j=next((i for i in range(len(order)-2,0,-1)if counts[i]<2),None)
        if j is None:return
        a,b,c=order[j-1:j+2]
        r=side[a]
        if not counts[j] or (r+2)%6!=side[b]:
            yield strong(O)
            return
        u=G[(sector[r]+4)%8]
        v=G[sector[side[b]]]
        try:
            x,y=solve(loads[b],u,v)
        except AssertionError:
            return       # verified division guard in the formal checker
        left=plus(used[a],x)
        right=plus(used[b],y)
        yield from map(weak,(x,y,diff(H,x),diff(H,y),
             diff(scale(H,b-a),left),diff(scale(H,c-b),right)))
        used[a]=plus(left,right)
        side[a]=(r+1)%6
        counts[j-1]-=1
        counts[j+1]-=1
        loads[a]=add(loads[a],act(x,u))
        loads[c]=add(loads[c],act(y,v))
        del order[j],counts[j]

def choices(k,A,ft):
    if k<4:
        yield ft
        return
    sector=[(v-k%4)%8 for v in S]
    n=len(A.dirs)
    mass=[0]*n
    laps=[]
    for i,j in enumerate(A.sides):
        g=sector[j]
        L=(A.dirs[i]-g-1)%8
        R=(g+4-A.dirs[i+1])%8
        u=A.turns[i]-L-R-1
        if u<0 or u%8:return
        laps.append(u//8)
        mass[i]+=L
        mass[i+1]+=R
    base=[-1]*n
    for i in range(1,n-1):
        g=sector[A.sides[i]]
        base[i]=sum((g+t)%8 in sector for t in range(1,mass[i]+2))
    for put in product(*(range(v+1) for v in laps)):
        counts=base[:]
        for i,j in enumerate(put):
            counts[i]+=6*j
            counts[i+1]+=6*(laps[i]-j)
        yield ft+list(restrictions(k,A,counts))

def action(mode,P,Q,e,idx,rows,pos):
    sh,ft=prev(mode,P,Q)
    A=sh+shape(pos,P,Q,e)
    nope=block(A)
    if nope is not None:
        assert idx is None
        return '.bad '+str(nope)
    h=3-P.color-Q.color
    rim=combine(P.rim,Q.rim,h,e,minus(E[e],P.rim.end))
    B=list(choices(mode,rim,ft))
    if idx is None:
        return '.pressure '+str(sum(block(a)<<(34*j) for j,a in enumerate(B)))
    return '.give %d %d %d'%(idx,enclosed(A,rows[idx].shape),sum(enclosed(a,rows[idx].force)<<(34*j) for j,a in enumerate(B)))
def late(mode,seqsize=8):
    rows,_,_=close(mode%4,mode<4)
    pos=lattice(mode%4)
    lookup,hints,live=prepare(mode,rows)
    groups=[]
    paths=[]
    for z,start in enumerate(range(0,len(rows),2)):
        data=list(chain.from_iterable(live[start:start+2]))
        src=f'import Rows{mode}\nimport Certificate\n'+head
        marks=[]
        for b in range(0,len(data),seqsize):
            part=data[b:b+seqsize]
            es=en(mode,part)
            m=f'{mode}_{z}_{b}'
            seq=bracket(bracket(action(mode,rows[i],rows[j],e,lookup.get((i,j,e)),rows,pos)for e in range(6))for i,j in part)
            src+=f'def witness{m} : List (List Action) := {seq}\n'
            src+=f'#time theorem proven{m} : Complete {mode} table{mode} {es} := complete_cert witness{m} (by decide +kernel)\n'
            marks.append(f'proven{m}')
        chainBody=app(marks,'complete_union') if marks else 'complete_cert [] (by decide +kernel)'
        name=f'segment{mode}_{z}'
        src+=f'theorem {name} : Complete {mode} table{mode} seg{mode}_{z} := {chainBody}\n'
        groups.append(name)
        paths.append(f'Ear{mode}x{z}')
        send(paths[-1],src+'end Disk\n')
    src=''.join('import '+j+'\n'for j in paths)+head
    src+=f"theorem done{mode} : Complete {mode} table{mode} links{mode} :=\n  {app(groups,'complete_union')}\n"
    send(f'Done{mode}',src+'end Disk\n')
    print(mode,len(groups),flush=True)
if __name__=='__main__':
    for k in map(int,sys.argv[1]):late(k,int(sys.argv[2]))

"""Generate untrusted certificate data for the Lean proof."""
from builder import *
from itertools import chain
from collections import Counter
D=Path(__file__).resolve().parent
def bracket(seq):
    return '['+','.join(map(str,seq))+']'
def cn(k,j):return f'c{k}_{j}'
def pn(k,pair):return '('+','.join(cn(k,j)for j in pair)+')'
def ln(k,ids):return bracket(cn(k,j)for j in ids)
def en(k,edges):return bracket(pn(k,q)for q in edges)
def rec(seq,op):
    assert seq
    if len(seq)==1:return seq[0]
    j=len(seq)//2
    return '('+op(rec(seq[:j],op),rec(seq[j:],op))+')'
def packs(seq):return rec(seq,lambda a,b:a+'++'+b)
def app(seq,f):return rec(seq,lambda a,b:f+' '+a+' '+b)
head='''set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false
namespace Disk
'''
def prepare(mode,rows):
    pos=lattice(mode%4)
    lookup={}
    for i,w in enumerate(rows):
        if not w.origin:continue
        a,b,e,v=w.origin
        assert (a,b,e) not in lookup
        lookup[a,b,e]=i
    hints=[]
    live=[[]for _ in rows]
    for i,P in enumerate(rows):
        line=[]
        for j,Q in enumerate(rows):
            if Q.color!=(P.color+1)%3:
                line.append(0)
                continue
            val=pairCode(mode,pos,P,Q)
            if val is None:
                live[i].append((i,j))
                line.append(0)
            else:line.append(val)
        hints.append(line)
    return lookup,hints,live
def gen(mode,bsize=4,nper=12,smoke=False):
    rows,_,_=close(mode%4,mode<4)
    n=len(rows)
    lookup,hints,live=prepare(mode,rows)
    print('mode',mode,'n',n,'edges',sum(map(len,live)),'max',max(map(len,live)),flush=True)
    seg=[list(range(j,min(n,j+bsize)))for j in range(0,n,bsize)]
    data=basefile(mode,rows).replace('end Disk\n','')
    for t,ids in enumerate(seg):
        data+=f'def blk{mode}_{t} : List Box := {ln(mode,ids)}\n'
        data+=f'def seg{mode}_{t} : Links := {en(mode,chain.from_iterable(live[i]for i in ids))}\n'
    def key(g,j):return f'{g}{mode}_{j}'
    def cells(g):return [key(g,j)for j in range(len(seg))]
    data+=f"def table{mode} : List Box := {packs(cells('blk'))}\n"
    data+=f"def links{mode} : List (Box × Box) := {packs(cells('seg'))}\n"
    data=data.replace('import Lattice','import Thin')
    send(f'Rows{mode}',data+'end Disk\n')
    paths=[]
    for part in range(0,len(seg),nper):
        src=f'import Rows{mode}\n'+head
        for ix in range(part,min(part+nper,len(seg))):
            ids=seg[ix]
            h=bracket(bracket(hints[i]) for i in ids)
            hname=key('hint',ix)
            src+=f'def {hname} : List (List Nat) := {h}\n'
            src+=(f"#time theorem {key('thin',ix)} : Thin {mode} {key('blk',ix)} table{mode} {key('seg',ix)} :=\n"
                  +f"  useMatrix {hname} (by decide +kernel)\n")
        path=f'Cut{mode}x{part//nper}'
        send(path,src+'end Disk\n')
        paths.append(path)
    src=''.join('import '+j+'\n' for j in paths)+head
    src+=f"theorem screened{mode} : Thin {mode} table{mode} table{mode} links{mode} :=\n  {app(cells('thin'),'thinUnion')}\n"
    send('Covered'+str(mode),src+'end Disk\n')
    print(paths)
if __name__=='__main__':
    for k in map(int,sys.argv[1]):gen(k,int(sys.argv[2]),int(sys.argv[3]))

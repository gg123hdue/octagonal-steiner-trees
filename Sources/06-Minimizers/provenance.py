"""Optional provenance check for graphs.txt. Uses the direct affine drawings."""
from discover import *

def extract():
    def digits(v):return ''.join(str(k)for k in v)
    widths=collections.Counter()
    seeds=[];joined=[]
    for j,A,T in charts():
        dirs,cand=active(j,A,T)
        base0=cand
        for shift in range(8):
            cand={}
            for (a,b),(k,J) in base0.items():
                i=(a-shift)%8;j0=(b-shift)%8
                if i<j0:cand[i,j0]=(k,J)
                else:cand[j0,i]=(k,[(l+4)%8 for l in J])
            tr,=triang(cand)
            if all((cand[a,k][1][0]-cand[k,b][1][0])%4 for a,b in tr for k in range(a+1,b)
                   if (a,k) in cand and (k,b)in cand):break
        else:raise AssertionError(j)
        dirs=dirs[shift:]+dirs[:shift]
        widths[shift]+=1
        assert len(cand)==13 and all(len(vals)==1 for _,vals in cand.values())
        def visit(a,b):
            if a+1==b:return []
            k,=[k for k in range(a+1,b)if (a,k)in cand and (k,b)in cand]
            return [k]+visit(a,k)+visit(k,b)
        seed=[digits(dirs),digits(visit(0,7)),digits(cand[t][1][0]for t in tr),digits(cand[t][0]for t in tr)]
        seeds.append([j,*seed])
    print('Root shifts',dict(widths))
    G={}
    for j,d,k,h,rankword in seeds:
        G.setdefault((d,k),set()).add(h)
    text=''.join(' '.join([d,k,*sorted(J)])+'\n'for(d,k),J in sorted(G.items()))
    assert (root/'graphs.txt').read_bytes()==text.encode('ascii')
    assert len(text)==748 and len(seeds)==60 and len(G)==10 and sum(map(len,G.values()))==42
    print('Provenance verified. All 60 direct drawings give the 748-byte unranked graph list.')
if __name__=='__main__':extract()

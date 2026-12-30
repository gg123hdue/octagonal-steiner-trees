"""An independent transport certificate for the plane history interface.
This runs no geometric branch search. It reads only exact coefficient
rows and finite witnesses, then compares against the larger history lists.
"""
from chord import *
def traces(c,cols):
    @lru_cache(None)
    def part(P):
        f=sum(a for (i,j),a in c.items()if P[i]!=P[j])
        k=8-len(set(P))
        mask=sum(1<<j for j,x in enumerate(cols)if x[k]<=f)
        nexts=[]
        for i,j in combinations(sorted(set(P)),2):
            nexts.append(tuple(i if a==j else a for a in P))
        return f,mask,nexts
    @lru_cache(None)
    def visit(P,M):
        f,m,S=part(P);M&=m
        if len(S)==1:return {}if M else {(f,):1}
        ans=Counter()
        for V in S:
            for row,n in visit(V,M).items():ans[(f,)+row]+=n
        return ans
    return visit(tuple(range(8)),(1<<len(cols))-1)

def histories(c,rows):
    @lru_cache(None)
    def part(P):
        f=sum(a for (i,j),a in c.items()if P[i]!=P[j])
        nexts=[]
        for i,j in combinations(sorted(set(P)),2):
            nexts.append(tuple(i if a==j else a for a in P))
        return f,nexts
    out=[]
    def visit(P,candidates,levels):
        f,S=part(P)
        candidates=[v for v in candidates if v[len(levels)]==f]
        if not candidates:return
        if len(S)==1:
            assert len(candidates)==1
            steps=levels+[P,S[0]]
            tags=''.join(str(next(i for i,A in enumerate(steps[1:])if A[a]==A[b]))for a,b in combinations(range(8),2))
            out.append((tags,candidates[0]));return
        for V in S:visit(V,candidates,levels+[P])
    visit(tuple(range(8)),rows,[])
    return out
def sym(t):
    G=dict(zip(combinations(range(8),2),t))
    for i in range(8):
        for k in (-1,1):
            yield ''.join(G[tuple(sorted(((i+a*k)%8,(i+b*k)%8)))]for a,b in combinations(range(8),2))

def branch_sets():
    A,G,H0,B=data()
    K=[]
    for i in G:
        U=[suffix(v)for j,v in enumerate(A)if j!=i]+list(map(suffix,G[i]))
        for h in H0[i]:K.append((i,U+[suffix(h)]))
    return B,K
def verify_rows(B,Y,build,C,key):
    Y=sorted(Y);out=[]
    if build:
        from make_profiles import solve_convex
        items=[]
        for p in Y:
            ok,data=solve_convex(B,p)
            items.append(['M',[[i,encode(t)]for i,t in data]]if ok else ['W',list(map(encode,data))])
        C[key]=items
    for p,(tag,cert)in zip(Y,C[key],strict=True):
        if tag=='M':
            total=z;row=(z,)*7
            for i,w in cert:
                assert type(i)is int and 0<=i<len(B)
                a,=witness([w]);assert a>0
                total+=a;row=add(row,mul(a,B[i]))
            assert total==1 and bigger(p,row)
        else:
            assert tag=='W'
            y=witness(cert)
            assert len(y)==7 and min(y)>=0 and min(dot(v,y)for v in B)>dot(p,y)
            out.append(p)
    return out
def main(build=False):
    B,K=branch_sets()
    path=ROOT/'transport.json'
    cert={} if build else json.loads(path.read_text(encoding='ascii'))
    t,c=graph(star)
    Y=traces(c,B)
    assert (len(Y),sum(Y.values()))==(830,1059)
    print('Residual after direct comparisons',len(Y),'profiles',sum(Y.values()),'histories',flush=True)
    active=verify_rows(B,Y,build,cert,'base')
    after=histories(c,active)
    assert len(active)==153 and len(after)==162
    assert Counter(p for t,p in after)=={p:Y[p]for p in active}
    print('Residual after convex comparisons',len(active),'profiles',len(after),'histories',flush=True)
    full={}
    for j,(i,F)in enumerate(K):
        sol=set(verify_rows(F,active,build,cert,str(j)))
        J={t for t,p in after if p in sol}
        MJ={w for t in J for w in sym(t)}
        assert (len(sol),len(J),len(MJ))==((51,54,864)if j in(1,4)else(9,9,144))
        full.setdefault(i,set()).update(MJ)
        print('Branch',i,j,'profiles',len(sol),'histories',len(J),'with dihedral images',len(MJ),flush=True)
    source=ROOT/'source'if (ROOT/'source'/'history0.dat').is_file()else ROOT.parent/'combined'/'checks'
    for j,i in enumerate((40,41,43)):
        pool=(source/f'history{j}.dat').read_text(encoding='ascii').splitlines()
        assert len(pool)==len(set(pool))==(864,288,864)[j]
        assert len(full[i])==(864,144,864)[j] and full[i]<=set(pool)
    if build:path.write_text(json.dumps(cert,separators=(',',':'))+'\n',encoding='ascii',newline='\n')
    print('PASS. The required 864, 144, 864 histories are covered by the archived plane tests.')
if __name__=='__main__':
    assert sys.argv[1:]in ([],['--rebuild'])
    main(len(sys.argv)>1)

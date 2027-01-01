"""Check the ordered columns of the LaTeX tables against exact calculations.

Runs on the distributed LaTeX, witness files and the reference verifier log.
Use reproduce.py separately to regenerate the log from the certificates.
"""
from __future__ import annotations
import ast,collections,io,json,re
from contextlib import redirect_stdout
from pathlib import Path
from itertools import combinations
from qfield import Q,r,u,q,alpha
import stability as st,modulus as mo,short_proof as sh
import family_verify as fv,family_rank as fr,family_mst as fm,six_exact as sx
import four
if not __debug__:raise RuntimeError("Run without optimization.")
root=Path(__file__).resolve().parent.parent
def read(p):return (root/p).read_text(encoding='utf8')
def js(p):return json.loads(read('checks/'+p+'.json'))
def rows(name):
    text=read('tex/'+name+'.tex')
    parts=re.findall(r"\\begin\{(array|tabular)\}[^\n]*\n([\s\S]*?)\\end\{\1\}",text)
    out=[]
    for kind,body in parts:
        body=re.sub(r"\\(?:toprule|midrule|bottomrule|hline)","",body)
        body=re.sub(r"\\(?:texttt|text|topo|mathrm)\{([^{}]*)\}",r"\1",body)
        body=body.replace(r'\mathrm ','').replace(r'\(','').replace(r'\)','').replace(r'\,','')
        body=body.replace(r'\xi','xi').replace(r'\alpha','alpha').replace(r'\beta','beta')
        body=body.replace(r'\eta','eta').replace(r'\ell','ell').replace(r'\infty','infty')
        body=body.replace(r'\lambda','lam')
        out.append([[re.sub(r"\s+","",c.replace("\\ ","")) for c in x.split('&')]
                    for x in body.split(r'\\') if x.strip()])
    return out
def val(s,/,**kw):
    names={'r':r,'q':q,'u':u,'w':1-u,'m':st.m,'beta':st.beta,'alpha':alpha,
           'xi':(3-r)/20,'eta':(15+2*r)/21}
    names.update(kw)
    if s=='infty':return None
    def parse(t):
        if isinstance(t,ast.Constant) and type(t.value)is int:return Q(t.value)
        if isinstance(t,ast.Name):return names[t.id]
        if isinstance(t,ast.UnaryOp) and isinstance(t.op,ast.USub):
            return -parse(t.operand)
        if isinstance(t,ast.BinOp):
            x,y=parse(t.left),parse(t.right)
            if isinstance(t.op,ast.Add):return x+y
            if isinstance(t.op,ast.Sub):return x-y
            if isinstance(t.op,ast.Mult):return x*y
            if isinstance(t.op,ast.Div):return x/y
            if isinstance(t.op,ast.Pow) and y==2:return x*x
        raise ValueError(s)
    simple=re.sub(r'(?<=[0-9)])(?=[(a-zA-Z])','*',s.replace('^','**').replace('ulam','u*lam'))
    return parse(ast.parse(simple,mode='eval').body)
def vector(s,/,**kw):
    assert s[0] in '([' and s[-1] in ')]'
    return tuple(val(v,**kw) for v in s[1:-1].split(','))
def basis():
    A,V,B=rows('sbasis')
    assert A[0]==['Sign','Extraindices','Edgeanddirection']
    names=list('ABCDEF')+list(st.X)
    directions='E NE N NW W SW S SE'.split()
    for s,row in zip((1,-1),A[1:],strict=True):
        ids=list(map(int,row[1].split(',')))
        assert row[0]==('+' if s==1 else '-') and ids==st.extra[s]
        assert row[2].split(',')==[names[i//8]+directions[i%8]for i in ids]
    assert len(V)==9 and V[1]==['-x_A-y_A+x_B-y_B-2d']
    assert B[0]==['j']+list('123456789')
    def inv(i):return st.inv(list(zip(*(st.N+[st.cols[i]]))))[:9]
    C=inv(13)
    for row in B[1:]:
        j=int(row[0])
        assert inv(j)==[st.add(c,st.scale(int(a),st.K))for a,c in zip(row[1:],C,strict=True)]
def separation():
    A,B,C=rows('ssep')
    assert A[0]==['',*'ABCDEF'] and B[0]==['Row',*'12345678']
    assert [x[0]for x in B[1:]]==['b_Y','L_+','L_-']
    kw={'a':2*q,'s':q*q,'d':2-r}
    for i,(f,b,x,y) in enumerate(sh.supports(),1):
        assert A[i][0]==str(i)
        assert [a for t in A[i][1:] for a in vector(t,**kw)]==f
        assert [val(t[i],**kw) for t in B[1:]]==[b,x,y]
    assert C[0]==['Path','Rows','Path','Rows','Star','Rows']
    table={row[j]:row[j+1] for row in C[1:] for j in (0,2,4)}
    with redirect_stdout(io.StringIO()):letters=sh.table()
    T=list(st.trees())
    for i in range(0,90,9):assert table[T[i][1]]==letters[i:i+9]
    for i in range(90,105,3):assert table[T[i][0]]==letters[i:i+3]

def growth():
    A,B,C=rows('smod')
    assert A[0]==['Generator','Anchor','Scale','U','Charge']
    G=mo.qinv(mo.L+[st.K])
    for tag,label,s,U,cost in A[1:]:
        ids=[i for i,h in enumerate(mo.H) if set(h)<=set(tag)]
        k=int(tag=='(0,1)')
        z=[-int(i in ids)for i in range(9)]+[k]
        x=[st.dot(g,z)for g in G]
        fee=st.m if k else alpha*mo.grank(ids)-sum(mo.prices[i] for i in ids)
        assert val(cost)==fee,(tag,fee,cost)
        j='ABCDEF'.index(label)
        D=st.sub(x,st.scale(val(s),st.b))+[0,0]
        gap=mo.Nl(st.sub(D,D[2*j:2*j+2]*6))
        assert gap==val(U),(tag,gap,U)
    assert B[0]==['','A','B','C']
    assert [t[0]for t in B[1:]]==['Subsets','+maximum','-maximum','Maximizingedges']
    for j,tag in enumerate('ABC'):
        ids=[i for i,h in enumerate(mo.H) if tag in h]
        for k,s in enumerate((1,-1)):
            data=[]
            for size in range(1,len(ids)+1):
                for I in combinations(ids,size):
                    v=[st.f(s)[l]-alpha*sum(mo.L[i][l]for i in I)
                       for l in (2*j,2*j+1)]
                    data.append((sh.dn(v),','.join(mo.H[i]for i in I)))
            assert len(data)==int(B[1][j+1])
            high=max(t for t,_ in data)
            names=[h for t,h in data if t==high]
            assert high==val(B[k+2][j+1])
            assert names==[B[4][j+1]],(tag,s,names,B[4][j+1])

    with redirect_stdout(io.StringIO()):
        import growth_six as ext
    assert C[0]==['','ell',*ext.H,'N_I',r'500b_{\min}']
    for row, (word,ell,coeff), size, exact in zip(C[1:],ext.rows,[32,8,2,64],ext.exact,strict=True):
        assert row[0].replace('_','')==word
        assert row[1]==('-' if ell is None else str(ell))
        assert list(map(int,row[2:-2]))==coeff and int(row[-2])==size
        assert val(row[-1])==Q(exact.a,exact.b)/exact.d

def phases():
    A,B,C,D=rows('sphase')
    assert A[0]==['Rangeofx','M','Treeedges']
    for calc,rec in zip(fm.compress(fm.arrangement()),A[1:],strict=True):
        left,right,coeff,trees=calc
        assert tuple(map(val,rec[0].split('to')))==(left,right)
        assert vector(rec[1])==coeff and {tuple(rec[2].split(','))}==trees
    names={r[i]:r[i+1].split(',')for r in B for i in(0,2)if r[i]}
    word=list(fv.cases())
    lines={'f':word[0][2],'a':word[2][2],'b':word[3][2],
           'c':word[6][2],'ell':word[0][4],'e':word[4][4],'j':word[8][4]}
    jsrank=js('family_rank')
    assert C[0]==['Rightendpoint','Minimum','Topologies','Nextvalue','Topologies']
    assert D[0]==['Knot','Minimizers','Nextvalue','Nexttopologies']
    def check(i,text,cost,t):
        records=[]
        for key in text.split('+'):
            tag,dim=key.split('_')
            for name in names[tag]:
                sign=jsrank[str(i)+'.'+name]
                (a,b,d),k=sx.case(tuple(name.split('.')),sign,fr.base(t))
                assert k==int(dim) and Q(a,b)==cost*d,(i,text,name,cost)
                records.append(name)
        return set(records)
    left=Q(0)
    for i,((b0,win,c0,other,c1),(right,line,A,nextline,X))in enumerate(zip(word,C[1:],strict=True),1):
        assert val(right)==b0 and lines[line]==c0 and lines[nextline]==c1
        t=(left+b0)/2 if b0 is not None else left+1
        assert check(2*i-1,A,fv.at(c0,t),t)==set(win.split())
        assert check(2*i-1,X,fv.at(c1,t),t)==set(other.split())
        if b0 is not None:
            k,tops,line2,runner=D[i]
            assert k==str(i)
            first=check(2*i,tops,fv.at(c0,b0),b0)
            value=val(line2,d=1) if i==2 else fv.at(lines[line2],b0)
            second=check(2*i,runner,value,b0)
            full={s.split('.',1)[1]for s in jsrank if s.split('.')[0]==str(2*i)}
            assert not first&second and first|second==full
        left=b0
def grid():
    table,=rows('sgrid')
    assert table[0]==['','DE','DF','EF']
    assert [row[0] for row in table[1:]]==['AB','AC','BC']
    data=js('six_witness')['six']
    for row in table[1:]:
        for i,cell in enumerate(row[1:],1):
            name=(row[0],'ABC',table[0][i])
            cost,dim=sx.case(name,data['.'.join(name)],'six')
            v,d=map(int,re.fullmatch(r'\(s_(\d)\)_(\d)',cell).groups())
            assert dim==d and cost==[(7,2,1),(9,1,1)][v]
def fourpoints():
    T,S,R=rows('four')
    assert R[0]==['','fixed','furtherpairs','lowerbound'] and len(R)==3
    for row,expected in zip(R[1:],[
            ('T_2',(1,11,21,31),((2,22),(12,24))),
            ('T_3',(1,11,21,31,32),((2,22),))],strict=True):
        assert row[0]==expected[0]
        fixed=tuple(map(int,row[1].split(',')))
        options=ast.literal_eval('('+row[2]+',)')
        assert (fixed,options)==expected[1:]
        assert val(row[3])==(2-r)/8
    with redirect_stdout(io.StringIO()):
        import growth_four  # the six inverse and sharp comparison checks
    assert T[0]==['','Weightmultiset','W','Kept','Firstsuccesses']
    W=list(four.weights())
    indices=js('four')
    kept=collections.Counter(t for t,v in W)
    hits=collections.Counter(W[i][0] for i in indices)
    kw={'d':(4+r)/14,'B':(2+r)/4,'U':(10-r)/14,'V':(1+2*r)/7}
    for i,(number,entries,total,n,hit)in enumerate(T[1:]):
        assert int(number)==i+1 and kept[i]==int(n) and hits[i]==int(hit)
        values=[val(v,**kw)for v in entries.split(',')]
        assert values==[Q(a,b)/28 for a,b in four.TEMPLATES[i]]
        assert sum(values)==val(total,**kw)

    import templates
    with redirect_stdout(io.StringIO()):
        templates.main()
    assert S[0]==['Word','Necessaryconditions']*2
    cells = {}
    for row in S[1:]:
        for word, sig in zip(row[::2],row[1::2],strict=True):
            assert word not in cells
            cells[word]=sig.removeprefix(r'\multicolumn{3}{l}{').removesuffix('}').replace(r'\quad','')
    assert cells.keys()==templates.CLAIMS.keys()
    for word, claims in templates.CLAIMS.items():
        expected=[]
        for i, t in claims:
            if (2,-85) in claims and t in (-75,-70):
                continue
            symbol='a_2-a_3' if i=='g' else 'a_'+str(i)
            if (2,85) in claims and t==-70:
                expected.append('0.70<a_2<0.85')
            elif not ((2,85) in claims and t==85):
                expected.append(symbol+('>' if t<0 else '<')+'0.'+str(abs(t)))
        assert ','.join(expected)==cells[word], (word, expected, cells[word])

def graph_tables():
    import strips
    from quadratic import R
    def field(x):
        return Q(x.a,x.b)/x.d if isinstance(x,R) else Q(x)
    def columns(T):
        assert T[0][0]=='p' and T[1][0]=='sidemask'
        ans=[p+'-'+key for p,key in zip(T[0][1:],T[1][1:],strict=True)]
        assert ans==[str(p)+'-'+''.join(map(str,mask)) for p,mask in strips.frames()]
        return ans
    U,S,W,T=rows('strip')
    assert U[0]==['h','0','1','2']
    for i in range(3):
        for x in [0,1]:
            assert vector(U[1][i+1],lam=Q(x))==tuple(map(field,strips.vector(0,i,x)))
        assert vector(U[2][i+1])==tuple(map(field,strips.force(0,i)))
    logged={}
    for key,n,m in re.findall(r'^(\S+-[01]{6}) (?:vertices|states) (\d+) arcs (\d+)',read('verification.txt'),re.M):
        assert key not in logged
        logged[key]=int(n),int(m)
    records=js('strips')
    def counts(key,a,b):
        assert logged.pop(key)==(a,b),key
        rec=records[key]
        assert all(len(x)==a+1 for x in rec),key
        print('Matched',key,a,b)
    for pref,table in (('',S),('limit-',T)):
        assert [t[0] for t in table[2:4]]==['states','arcs']
        for j,key in enumerate(columns(table),1):
            counts(pref+key,int(table[2][j]),int(table[3][j]))
            if pref:
                sink=records[pref+key][0][-1]
                if sink is None:assert table[4][j]=='unreachable'
                else:assert val(table[4][j].rstrip('.'))==Q(sink[0],sink[1])/sink[2]
    # Check the compass directions, order and signs in the displayed walk patterns.
    assert W[0][1:]==['L_0(S)','L_0(SW),R_{-1}(SE)']
    assert W[1][1].endswith('{R_0(NE)}') and W[2][1].endswith('{L_i(SW),R_i(NE)}')
    assert W[3][1:]==['L_{j+1}(NW)','R_{j+1}(N),L_{j+1}(SW)']
    if (root/'tex/chains.tex').is_file():
        X,Y=rows('chains')
        assert X[0]==['','p=0','p=1','p=2','p=3']
        values=[[(0,0),(0,0),(-4*st.m/5,-4*st.m/5),(6*st.m/5,6*st.m/5)],
                [(q/10,q/10),(-2*st.m,-st.m),(-4*st.m/5,0),(6*st.m/5,2*st.m)],
                [(2*st.m,6*st.m/5),(0,0),(-st.m,-6*st.m/5),(0,-q/10)]]
        assert [[vector(x)for x in row[1:]]for row in X[1:]]==values
        records=js('chains')
        for i,tag in enumerate(['M','H',"A'"]):
            assert X[i+1][0]==Y[i+2][0]==tag
            for j,key in enumerate(columns(Y),1):
                n,m=map(int,Y[i+2][j].split('/'))
                counts(tag[0]+'-'+key,n,m)
    assert not logged,logged
if __name__=='__main__':
    for fn in [basis,separation,growth,phases,grid,fourpoints,graph_tables]:
        fn()
        print('PASS',fn.__name__)
    print('The source table labels match the certificates and computed columns.')

"""Export deterministic illustrations, separate from the exact verification."""
from show_ordinary import *
def fl(t):return (t.a+2**.5*t.b)/t.d
def xy(v):return f'({v[0]:.5f},{v[1]:.5f})'
def panel(i,t,d,h,pts,lengths,order):
    seq,arms,*_=methods(d,h)
    pos={():O}
    for k,l in zip(arms,lengths):
        pos[k]=add(pos[k[:-1]],mul(l,V[k[-1]]))
    assert all(pos[k]==p for k,p in zip(seq,pts))
    assert order==1
    x,y=[list(map(fl,v))for v in zip(*pos.values())]
    dx,dy=max(x)-min(x),max(y)-min(y)
    cx,cy=(max(x)+min(x))/2,(max(y)+min(y))/2
    scale=min(3.17/dx,2.58/dy)
    p={k:xy((1.82+scale*(fl(v[0])-cx),1.46+scale*(fl(v[1])-cy)))for k,v in pos.items()}
    out=[r'\begin{scope}[shift={'+xy((3.83*((i-1)%4),-3.28*((i-1)//4)))+'}]']
    out.append(r'\draw[quiet!30,thin] (0,0) rectangle (3.64,3.09);')
    out.append(r'\node[navy,anchor=north west,inner sep=2pt,font=\sffamily\scriptsize\bfseries] at (0,3.09) {'+f'{i:02d}'+'};')
    for k in arms:out.append(r'\draw[teal,line width=.63pt] '+p[k[:-1]]+'--'+p[k]+';')
    for k in arms:
        if k not in seq:out.append(r'\fill[teal] '+p[k]+' circle(.8pt);')
    for k in seq:out.append(r'\fill[navy] '+p[k]+' circle(1.4pt);')
    out.append(r'\end{scope}')
    return '\n'.join(out)
def gallery():
    x=peak23();Q,T,C=solve(x)
    out=[r'\begin{tikzpicture}[x=1cm,y=1cm]']
    for i,p in enumerate(C,1):out.append(panel(i,*p))
    out.append(r"""
\begin{scope}[shift={(11.49,-16.4)}]
\draw[quiet!30,thin] (0,0) rectangle (3.64,3.09);
\draw[teal,line width=.63pt](.5,2.2)--(1.05,2.2);
\fill[navy](.75,1.54)circle(1.4pt);
\fill[teal](.75,.88)circle(.8pt);
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.18,2.2){tree arm};
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.18,1.54){terminal};
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.18,.88){junction};
\end{scope}
\end{tikzpicture}""")
    (ROOT/'ordinary-gallery.tex').write_text('\n'.join(out)+'\n',encoding='ascii',newline='\n')
def twins():
    from distance_twins import pose
    import distance_twins as dt
    x=peak23()
    Q,T,C=solve(x)
    cases=[canonical_set(k[3])[0]for k in C]
    out=[r'\begin{tikzpicture}[x=1cm,y=1cm,font=\large]']
    for other,panelno in [(0,4),(1,12)]:
        X=tuple(dt.R(k.a,k.b,k.d)for k in (x[0],x[1],x[3],x[6]))
        Y,L=pose(X,other)
        p=[tuple(R(w.a,w.b,w.d)for w in v)for v in Y]
        assert cases.index(canonical_set(p)[0])+1==panelno
        J=[O]
        for w,t in zip([6,7,6,7,6],L):
            J.append(add(J[-1],mul(R(t.a,t.b,t.d),V[w])))
        def vertical(v):
            return xy((2.6-2.25*fl(v[1]),2.35+2.25*fl(v[0])))
        p=list(map(vertical,p))
        j=list(map(vertical,J))
        out.append(r'\begin{scope}[shift={(0,'+str(-7.87*other)+')}]')
        out.append(r'\draw[quiet!32,thin](.2,.3)rectangle(15.2,7.8);')
        out.append(r'\node[font=\sffamily\large\bfseries,text=navy,anchor=west]at(.7,7.2){'+f'{panelno:02d}'+'};')
        out.append(r'\node[font=\large,text=quiet,anchor=east]at(14.82,1.10){'+(r'$h=1,\ g=a$'if not other else r'$h=a,\ g=1$')+'};')
        for i,k in zip(j,j[1:]):out.append(r'\draw[teal,line width=1.05pt]'+i+'--'+k+';')
        for i,k in zip(p,[0,0,1,3,5,5,4,2]):out.append(r'\draw[teal,line width=1.05pt]'+i+'--'+j[k]+';')
        for a,b,k in [(0,2,0),(4,6,1),(0,3,0),(4,7,1)]:
            style='violet,dashed'if k!=other else 'orange!65!black,densely dotted'
            out.append(r'\draw['+style+r',line width=.9pt]'+p[a]+'--'+p[b]+';')
        for i in j:out.append(r'\fill[teal]'+i+' circle(1pt);')
        for a,(v,side)in enumerate(zip(p,['above','left','below','below','below','right','above','above'])):
            out.append(r'\fill[navy]'+v+r' circle(2.2pt)node['+side+','+r'font=\large]{$'+str(a)+'$};')
        out.append(r'\end{scope}')
    out += [r'\end{tikzpicture}']
    (ROOT/'ordinary-twins.tex').write_text('\n'.join(out)+'\n',encoding='ascii',newline='\n')
if __name__=='__main__':gallery();twins()
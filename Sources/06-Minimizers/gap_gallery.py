"""Export deterministic illustrations, separate from the exact verification."""
from gap_table import *
def fl(t):return (t.a+2**.5*t.b)/t.d
def xy(v):return f'({v[0]:.5f},{v[1]:.5f})'
def panel(i,name,t,d,h,pts,lengths,order):
    seq,arms,*_=methods(d,h)
    pos={():O}
    for k,l in zip(arms,lengths):
        pos[k]=add(pos[k[:-1]],mul(l,V[k[-1]]))
    assert all(pos[k]==p for k,p in zip(seq,pts))
    assert order==1
    x,y=[list(map(fl,v))for v in zip(*pos.values())]
    dx,dy=max(x)-min(x),max(y)-min(y)
    cx,cy=(max(x)+min(x))/2,(max(y)+min(y))/2
    scale=min(3.17/dx,2.16/dy)
    p={k:xy((1.82+scale*(fl(v[0])-cx),1.31+scale*(fl(v[1])-cy)))for k,v in pos.items()}
    out=[r'\begin{scope}[shift={'+xy((3.83*((i-1)%4),-3.28*((i-1)//4)))+'}]']
    out.append(r'\draw[quiet!30,thin] (0,0) rectangle (3.64,3.09);')
    out.append(r'\node[navy,anchor=north west,inner sep=2pt,font=\sffamily\scriptsize\bfseries] at (0,3.09) {'+f'{i:02d}'+'};')
    if isinstance(name,int):label='row '+str(name)
    else:label=name
    col='teal'if isinstance(name,int)else'violet'
    out[-1]=out[-1].replace('{'+f'{i:02d}'+'}','{'+label+'}').replace('navy,anchor',col+',anchor')
    for k in arms:out.append(r'\draw['+col+r',line width=.63pt] '+p[k[:-1]]+'--'+p[k]+';')
    for k in arms:
        if k not in seq:out.append(r'\fill[teal] '+p[k]+' circle(.8pt);')
    for k in seq:out.append(r'\fill[navy] '+p[k]+' circle(1.4pt);')
    out.append(r'\end{scope}')
    return '\n'.join(out)
def gallery():
    out=[r'\begin{tikzpicture}[x=1cm,y=1cm]']
    for i0,x in [(0,gap12()),(12,gap7())]:
        C=unsplit(x)[3]
        J=printed(x)
        U={J[canonical_set(p)[0]]:(t,d,h,p,a,g)for n,t,d,h,p,a,g in C}
        for i,n in enumerate(J.values(),i0+1):
            out.append(panel(i,n,*U[n]))
    out.append(r"""
\begin{scope}[shift={(11.49,-13.12)}]
\draw[quiet!30,thin] (0,0) rectangle (3.64,3.09);
\draw[teal,line width=.9pt](.35,2.33)--(1,2.33);
\draw[violet,line width=.9pt](.35,1.55)--(1,1.55);
\fill[navy](.665,.77)circle(1.4pt);
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.06,2.33){ordinary};
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.06,1.55){exceptional};
\node[quiet,anchor=west,font=\sffamily\footnotesize]at(1.06,.77){terminal};
\end{scope}
\end{tikzpicture}
""")
    (ROOT/'gap-gallery.tex').write_text('\n'.join(out),encoding='ascii',newline='\n')
if __name__=='__main__':gallery()
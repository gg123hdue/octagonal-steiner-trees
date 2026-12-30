"""Regenerate the two integer-coordinate diagrams for the paper."""
from pathlib import Path
from examples import diag,diag12,check,rectangle


def figure(blocks,nvar,label):
    W={(x,x+y) for x,y in check(blocks)}
    lo=min(x for x,z in W)
    hi=max(x for x,z in W)
    rows=sorted({z for x,z in W})
    out=[r"\begin{minipage}{.49\linewidth}\centering",
         r"\begin{tikzpicture}[x=.307cm,y=.307cm]"]
    for z in rows:
        out.append(rf"\draw[gray!45,thin,dotted] ({lo-1},{z}) -- ({hi+1},{z});")
        out.append(rf"\node[anchor=east,font=\tiny,text=gray!80!black] at ({lo-1},{z}) {{$ {z} $}};")
    for n,(a,h,e) in enumerate(blocks):
        z=a+h
        points=[(a-2,z-2-e),(a,z-1),(a+2,z+2+e),(a,z+1)]
        color="blue!70!black" if n<len(blocks)-nvar else "orange!85!black"
        tone="blue!11" if n<len(blocks)-nvar else "orange!25"
        out.append(rf"\draw[draw={color},fill={tone},line width=.5pt] "+
                   " -- ".join(f"({x},{y})"for x,y in points)+" -- cycle;")
    for x,y in sorted(W):
        out.append(rf"\fill ({x},{y}) circle[radius=1.05pt];")
    out+=[r"\end{tikzpicture}\par\smallskip",r"\small "+label,r"\end{minipage}"]
    return "\n".join(out)


def array():
    k=5
    marks={(0,1),(1,2),(0,3)}
    masks=[sum(1<<j for i,j in marks if i==a)for a in (0,1)]
    blocks=rectangle(2,k,masks)
    W={(x,x+y)for x,y in check(blocks)}
    assert len(W)==71
    out=[r"\begin{tikzpicture}[x=.30cm,y=.255cm]"]
    for n,(a,h,e) in enumerate(blocks):
        z=a+h
        points=[(a-2,z-2-e),(a,z-1),(a+2,z+2+e),(a,z+1)]
        if n>=2*k:
            color,tone="black!70","gray!18"
        elif e<0:
            color,tone="orange!90!black","orange!30"
        else:
            color,tone="blue!70!black","blue!9"
        out.append(rf"\draw[draw={color},fill={tone},line width=.6pt] "+
                   " -- ".join(f"({x},{y})"for x,y in points)+" -- cycle;")
    for x,y in sorted(W):
        out.append(rf"\fill ({x},{y}) circle[radius=1.05pt];")
    def p(i,j):
        return f"({22+5*i},{-5+4*j})"
    bonds=[]
    for j in range(k):
        if (0,j)not in marks and (1,j)not in marks:
            bonds.append((p(0,j),p(1,j)))
        if j+1<k:
            for i in (0,1):
                if i==j%2 or (i,j)in marks or (i,j+1)in marks:
                    bonds.append((p(i,j),p(i,j+1)))
    assert len(bonds)==2*k-1
    for a,b in bonds:
        out.append(rf"\draw[blue!50!black,line width=.8pt] {a} -- {b};")
    for j in range(k):
        out.append(rf"\node[font=\scriptsize,anchor=east] at (21,{-5+4*j}) {{$j={j}$}};")
        for i in (0,1):
            color="orange!95" if (i,j)in marks else "white"
            out.append(rf"\draw[fill={color},line width=.6pt] {p(i,j)} circle[radius=2.5pt];")
    out.append(r"\end{tikzpicture}")
    return "\n".join(out)


if __name__=="__main__":
    a=figure(diag(11)[-1],4,r"\(D_{10}(11)=8\) on 56 sites")
    b=figure(diag12(4)[-1],5,r"\(D_{12}(14)=16\) on 71 sites")
    Path(__file__).with_name("strip-diagrams.tex").write_text(a+"%\n"+b+"\n",encoding="ascii")

    Path(__file__).with_name("array-diagram.tex").write_text(array()+"\n",encoding="ascii")

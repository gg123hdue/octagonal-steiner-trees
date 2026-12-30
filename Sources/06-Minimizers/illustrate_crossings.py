"""Reproduce fig-crossings.pdf using ReportLab and Georgia/Calibri fonts."""
from pathlib import Path
import math,os
from reportlab.pdfgen import canvas
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont

root=Path(__file__).resolve().parent
fonts=Path(os.environ.get('FONT_FOLDER','C:/Windows/Fonts'))
for name,filename in [('G','georgia'),('GB','georgiab'),('GI','georgiai'),('S','calibri'),('SB','calibrib')]:
    fm.registerFont(TTFont(name,str(fonts/(filename+'.ttf'))))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GB')
fm.registerFontFamily('S',normal='S',bold='SB',italic='S',boldItalic='SB')

W,H=(466,152)
L=47;R=W-L;T=R-L
ink,teal,orange,quiet,pale,light,white=map(HexColor,
    ['#172F45','#00655E','#AB470C','#455C70','#CCDEDE','#EFF6F6','#FFFFFF'])
target=root/'fig-crossings.pdf'
target.parent.mkdir(parents=True,exist_ok=True)
pdf=canvas.Canvas(str(target),pagesize=(W,H),invariant=1)
pdf.setTitle('Two crossing configurations')
pdf.setAuthor('Geometry note')
pdf.setCreator('Geometry note | Reproducible diagram')
pdf.setSubject('Replacing two equal-support crossing arcs and chords forced by boundary order')
def string(x,y,s,f='S',n=11,color=ink,anchor='left'):
    assert all(fm.getFont(f).face.charToGlyph.get(ord(ch)) for ch in s)
    length=fm.stringWidth(s,f,n)
    x-=length*{'left':0,'center':.5,'right':1}[anchor]
    assert 0<x<x+length<W and 0<y<H
    pdf.setFont(f,n);pdf.setFillColor(color)
    pdf.drawString(x,y,s)
def line(x,y,X,Y,color=ink,weight=1.0):
    pdf.setStrokeColor(color)
    pdf.setLineWidth(weight)
    pdf.line(x,y,X,Y)

pdf.setLineJoin(1);pdf.setLineCap(1)
def dotlabel(x,y,l,dx,dy,col=teal):
    pdf.setFillColor(col);pdf.circle(x,y,2.7,stroke=0,fill=1)
    string(x+dx,y+dy,l,'GI',11.7,col,'center')
for left,title in [(0,'PRESERVING THE TWO RECTANGLES'),(239,'FORCED CYCLIC ORDER')]:
    pdf.setFillColor(light);pdf.roundRect(left,1,227,H-2,5,fill=1,stroke=0)
    string(left+11,H-17,title,'SB',10.3,teal)
a,b,c,d=((30,99),(197,43),(30,43),(197,99))
for e,g in [(a,c),(b,d)]:line(*e,*g,pale,.8)
for e,g in [(a,d),(c,b)]:line(*e,*g,orange,1.8)
for e,g in [(a,b),(c,d)]:line(*e,*g,ink,1.25)
for (x,y),n in zip((a,b,c,d),'abcd'):dotlabel(x,y,n,0,6 if y>80 else -15)
P=((262,71),(307,113),(393,113),(443,71),(393,29),(307,29))
for i in range(6):line(*P[i],*P[(i+1)%6],pale,.95)
for i,j in [(0,5),(2,3)]:line(*P[i],*P[j],orange,1.55)
for i,j in [(0,3),(1,4),(2,5)]:line(*P[i],*P[j],ink,1.2)
for (x,y),name in zip(P,'ABECDF'):
    dotlabel(x,y,name,-10 if x<270 else 10 if x>430 else 0,4 if y>100 else -14 if y<40 else -4)
pdf.showPage();pdf.save()

"""Reproduce fig-chord.pdf using ReportLab and Georgia/Calibri fonts."""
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

W,H=(466,174)
L=47;R=W-L;T=R-L
ink,teal,orange,quiet,pale,light,white=map(HexColor,
    ['#172F45','#00655E','#AB470C','#455C70','#CCDEDE','#EFF6F6','#FFFFFF'])
target=root/'fig-chord.pdf'
target.parent.mkdir(parents=True,exist_ok=True)
pdf=canvas.Canvas(str(target),pagesize=(W,H),invariant=1)
pdf.setTitle('The decisive chord and the endpoint forces')
pdf.setAuthor('Geometry note')
pdf.setCreator('Geometry note | Reproducible diagram')
pdf.setSubject('Octagon with the decisive pair and its two relevant shifted charges')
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
from profiles import info
from chord import star
def panel(x,k):
    top=('BASE GRAPH','HEADING 2','HEADING 3')[k]
    lost=(None,(2,3),(1,2))[k]
    bottom=('All 13 edges charged','Edge 23 loses its charge','Edge 12 loses its charge')[k]
    pdf.setFillColor(light);pdf.roundRect(x-74,1,148,H-2,5,fill=1,stroke=0)
    string(x,156,top,'SB',10.6,teal,'center')
    theta=[math.pi*(1-i/4) for i in range(8)]
    def pt(i,r=46):return x+r*math.cos(theta[i]),88+r*math.sin(theta[i])
    for e in info(star)[2]:
        line(*pt(e[0]),*pt(e[1]),pale if e==lost else quiet,1 if e==lost else 1.1)
    if not k:pdf.setDash([3.3,2.3])
    line(*pt(1),*pt(3),orange,1.5)
    pdf.setDash([])
    for i in range(8):
        c=orange if i in(1,3)else teal
        pdf.setFillColor(c)
        pdf.circle(*pt(i),2.4,stroke=0,fill=1)
        X,Y=pt(i,57)
        string(X,Y-3.4,str(i),'SB',10.2,c,'center')
    string(x,11,bottom,'S',10.6,ink,'center')
for k in range(3):panel(75+158*k,k)
pdf.showPage();pdf.save()

"""Regenerate the two planar sections in the collar figure with ReportLab."""
from pathlib import Path
from math import sin,cos,radians
import reportlab
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
fonts=Path(reportlab.__file__).parent / "fonts"
for name in ("Vera", "VeraIt"):
    pdfmetrics.registerFont(TTFont(name, str(fonts/(name+".ttf"))))
from reportlab.lib.colors import HexColor
c=canvas.Canvas(str(Path(__file__).with_name("collars.pdf")),pagesize=(418,142),invariant=1,initialFontName="Vera")
c.setTitle("Preserving a boundary and preserving old directions")
ink="#193E51"
teal="#007772"
fill="#C1E6DE"
faint="#738A95"
def poly(points,edge,color=None,w=1):
    c.setLineWidth(w)
    c.setStrokeColor(HexColor(edge))
    if color: c.setFillColor(HexColor(color))
    p=c.beginPath()
    p.moveTo(*points[0])
    for xy in points[1:]: p.lineTo(*xy)
    if color:p.close()
    c.drawPath(p,fill=int(bool(color)))
def dot(xy,r=1.85,col=teal):
    c.setFillColor(HexColor(col)); c.circle(*xy,r,fill=1,stroke=0)
def label(x,y,t,font="VeraIt",size=10,col=ink):
    c.setFont(font,size); c.setFillColor(HexColor(col)); c.drawCentredString(x,y,t)
c.setLineJoin(1)
poly([(16,28),(186,28),(91,129)],teal,fill,1.5)
poly([(40,39),(160,39),(92,111)],teal,'#FFFFFF',.75)
for x in [(16,28),(186,28),(91,129)]:dot(x,2)
label(97,69,"fill", "Vera")
label(100,30.5,"A",size=9)
label(58,94,"B")
label(101,6,"(a)   Boundary of a face", "Vera",9.4)
o=(240,29)
def z(r,a):
    return (o[0]+r*cos(radians(a)),o[1]+r*sin(radians(a)))
theta=44
c.setDash(2.4,2.5)
poly([z(153,0),z(135,theta)],faint,w=.8)
poly([z(84,a) for a in range(theta+1)],faint,w=.8)
c.setDash()
poly([z(67,0),z(101,0),z(101,7),z(67,7)],teal,fill,.8)
poly([z(67,theta),z(101,theta),z(101,theta-7),z(67,theta-7)],teal,fill,.8)
poly([z(153,0),o,z(135,theta)],teal,w=1.5)
for a in [0,theta]:
    poly([z(153 if a==0 else 135,a),z(171 if a==0 else 154,a)],faint,w=.8)
    dot(z(84,a))
dot(o,2)
label(231,26,"0")
label(307,60,"r")
label(277,91,"A")
label(349,71,"fill", "Vera")
label(319,6,"(b)   Directions in a truncated sector","Vera",9.4)
c.save()

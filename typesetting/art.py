from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics as pdf
for n,path in [('reg','msyh.ttc'),('bold','msyhbd.ttc'),('num','georgia.ttf')]:
    pdf.registerFont(TTFont(n,'C:/Windows/Fonts/'+path,subfontIndex=0))
ink='#172A41';teal='#056D6C';sl='#536779';pale='#DAF0EB';rose='#E4A874';oc='#87451E';grey='#E7ECF0';bg='#FAFBFC'
def rect(x,y,w,h,c,b=None):
    cv.setFillColor(HexColor(c))
    if b:cv.setStrokeColor(HexColor(b));cv.setLineWidth(.6)
    cv.rect(x,y,w,h,stroke=int(bool(b)),fill=1)
def label(x,y,t,size=9,c=ink,font='reg',align='left'):
    cv.setFillColor(HexColor(c));cv.setFont(font,size)
    getattr(cv,dict(left='drawString',right='drawRightString',center='drawCentredString')[align])(x,y,t)
def ln(x,y,x1,y1,col,w=.65):
    cv.setLineWidth(w);cv.setStrokeColor(HexColor(col));cv.line(x,y,x1,y1)
cv=Canvas('slices.pdf',pagesize=(480,181))
cv.setTitle('小素数坐标的裁剪')
x=48;y=20;cw=47;rh=46
for c in range(5):
 for r in range(3):
    fill=grey if r==2 or c==4 else pale
    rect(x+c*cw,y+(2-r)*rh,cw,rh,fill)
for i in range(4):
    rect(x+i*cw,y+3*rh-rh/3,cw,rh/3,rose)
    rect(x+i*cw,y+2*rh-rh/9,cw,rh/9,rose)
rect(x+2*cw-cw/5,y+rh,cw/5,2*rh,rose)
rect(x,y+rh,cw,rh,'#BCCAD4')
for c in range(6):ln(x+c*cw,y,x+c*cw,y+3*rh,'#FFFFFF',1.4)
for r in range(4):ln(x,y+rh*r,x+5*cw,y+rh*r,'#FFFFFF',1.4)
for j in range(5):label(x+(j+.5)*cw,y+3*rh+6,'列 '+str(j) if j!=4 else '模 5',8.8,sl,'reg','center')
for j in range(3):label(x-8,y+(2-j+.5)*rh-3,'行 '+str(j) if j!=2 else '模 3',8.8,sl,'reg','right')
label(x+.5*cw,y+1.5*rh-4,'15',11,ink,'bold','center')
label(x+.45*cw,y+3*rh-rh/3+4,'9',9,oc,'bold','center')
label(x+3.46*cw,y+2*rh+10,'保留',8.5,teal,'reg','center')
ln(x+3.5*cw,y+2*rh-rh/18,x+4.3*cw,y+2*rh-rh/18,oc)
label(x+4.49*cw,y+2*rh-6,'27',8,oc,'bold','center')
ln(x+1.90*cw,y+1.38*rh,x+2.32*cw,y+1.38*rh,oc)
label(x+2.52*cw,y+1.38*rh-3,'25',8,oc,'bold','center')
label(301,150,'标记 (1, 1, 1)',10.6,ink,'bold')
for i,(a,b) in enumerate([('15','删去行 1 与列 0 的交格'),('27','行 1 再去掉 1/27'),('25','列 1 再去掉 1/25')]):
    label(302,124-20*i,a,9.2,teal,'bold');label(322,124-20*i,b,8.9,ink)
ln(302,71,475,71,'#C8D3DC')
for i,(c,b) in enumerate([(grey,'先去掉模 3、5 的类'),(rose,'再扣除纯幂条带'),(pale,'留给后续检验的区域')]):
    rect(302,53-16*i,10,8,c);label(321,53-16*i,b,8.4,sl)
label(48,4,'行、列均从 0 编号，图中尺寸按面积比例绘制。',7.8,sl)
cv.save()

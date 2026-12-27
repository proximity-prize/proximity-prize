import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
namespace _F6_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def y3:=m 4 (a (s v3 v4) v7)
def y4:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def y5:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def y6:=s (m 8 v3) (m 4 v7)
def y7:=s v10 (m 2 v5)
def y8:=a (a (a (a (a (a (a (m 1640378946 (s v0 v1)) (m 1206922565 v1)) (m (-1733098001) v2)) (m 337863939 v3)) (m 1035582910 (s v4 v5))) (m (-1373430849) v6)) (m (-252113106) (s v7 v5))) (m 27831230 v8)
def y9:=a (a (a (a (a (a (a (m 1642020581 (s v0 v1)) (m 1206375063 v1)) (m (-1732580043) v2)) (m 337305552 v3)) (m 1035715074 (s v4 v5))) (m (-1373004627) v6)) (m (-254772275) (s v7 v5))) (m 32756540 v8)
def ya:=a (a (a (a (a (a (a (m 1660117325 (s v0 v1)) (m 1200339612 v1)) (m (-1726870284) v2)) (m 349815745 v3)) (m 1018506370 (s v4 v5))) (m (-1368306115) v6)) (m (-275252656) (s v7 v5))) (m 43492825 v8)
def yb:=m 4 (a (s v0 v1) v2)
def yc:=m 2 (k 512)
def yd:=a (a y4 (k 21)) (m 15 v15)
def ye:=a (a y4 (k 31)) (m 15 v15)
def yf:=m 4 (a (s v3 v4) v6)
def yg:=s v4 v6
def yh:=m 2 (k 64)
def yi:=m 4 (a (s v3 v4) v5)
def yj:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def yk:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def yl:=m 3 (k 512)
def ym:=m 5 (a (a y6 v16) v6)
def yn:=s (s y6 (k 34)) (m 31 v0)
def yo:=m (-2) (k 512)
def yp:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def yq:=m (-2) (k 64)
def yr:=m 4 v11
def ys:=s v2 v3
def yt:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def yu:=m 3 (k 64)
def yv:=s (s (s (a ym (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def yw:=a (s (m 4 v2) (m 3 v0)) v1
def yx:=s (a (m 3 v6) v2) (m 2 v0)
def yy:=s v1 (m 2 v0)
def yz:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def yA:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def yB:=m 5 (k 512)
def yC:=s (s (s (m 8 v2) (m 4 v5)) (k 34)) (m 31 v0)
def yD:=a v4 v0
def yE:=m (-3) (k 512)
def yF:=m (-6) (k 512)
def yG:=m 2 v11
def yH:=a z0 z1
def yI:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def yJ:=m (-3) (k 64)
def yK:=m (-6) (k 64)
def yL:=s v0 v1
def yM:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def yN:=m 2 (a (k 20) z1)
def gz:=E (a (s v3 v4) v7) z0
def J:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def j:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cz:=L (a v6 v5) yD
def dq:=L z0 (a (a v3 v7) v0)
def g:=L z0 v0
def l:=L z0 v10
def h:=L z0 v11
def d:=L z0 v12
def b1:=L z0 v13
def oX:=L z0 v14
def b3:=L z0 v5
def c:=L z0 v8
def r:=L z0 v9
def b:=L v1 v0
def b6:=T (a (a (a (a (a (a y8 (m 27906776 v9)) (m 41546485 v10)) (m 100 v11)) (m 56034455 v12)) (m 4790453 v13)) (m 48656917 v14)) z0
def be:=L (k 512) v11
def bX:=L (m 0 (k 512)) v14
def rW:=E yf (k 512)
def iQ:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def eS:=L yw (s (m 2 v3) v6)
def y:=L (a v0 v2) z1
def bf:=L z0 v1
def f:=L z0 v2
def iS:=L (s (m 2 v6) (m 2 v0)) v7
def iT:=L v6 yD
def rb:=L (k 2) v0
def g1:=L v0 z0
def A:=E y3 (k 512)
def dw:=L (a (a yn v15) v6) v9
def t:=L (k (-512)) v12
def fz:=L z0 v15
def o:=L z0 v4
def B:=L yE v14
def M:=L (m (-4) (k 512)) v13
def cA:=L (s (a (a (s (m 5 (a (a y6 v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def wu:=L y7 (m 4 (k 258))
def cB:=L v7 yD
def D:=L (a (a v6 v0) v2) z1
def wE:=L (m 4 (a (k 258) z1)) y7
def eV:=L (a v2 (m 3 v5)) v15
def w:=L z0 v6
def cl:=L (s (a (s (m 5 (a (a y6 v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ez:=L (s (m 2 v7) (m 2 v0)) v15
def W:=L v15 (a (a (m 2 v4) v0) z1)
def eh:=L v3 (s v15 (m 2 v7))
def q:=L v6 z1
def xr:=L (a (s v2 (m 2 v1)) z1) v0
def xy:=L v0 (s v2 (m 2 v1))
def db:=L (a v4 (m 2 v7)) (m 2 v15)
def e:=L (m 2 v5) v10
def ei:=L (s y5 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def i:=L v10 z0
def bE:=L v15 z1
def gP:=L z0 (a yd yI)
def dx:=L z0 (a yd yA)
def bZ:=L v6 v4
def cM:=L z0 (a yd yt)
def dP:=L z0 (a (m 6 yd) yj)
def gQ:=L z0 (a (m 12 yd) yk)
def eW:=L z0 (a ye yI)
def cn:=L (s y5 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def cC:=L v6 z0
def eX:=L z0 (a ye yA)
def eY:=L z0 (a ye yt)
def eZ:=L z0 (a (m 6 ye) yj)
def f0:=L z0 (a (m 12 ye) yk)
def j8:=L z0 (a yd yz)
def ql:=L v15 (m 2 v4)
def ej:=L (s y5 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bU:=L (s y5 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def qm:=L z0 (a ye yz)
def bV:=L (s y5 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def y1:=E yf yc
def d0:=E y3 yc
def bH:=L yF v14
def dh:=L (m (-8) (k 512)) v13
def y2:=L yl yf
def di:=L (m (-12) (k 512)) v13
def d1:=L yl y3
def bg:=L (a v2 v5) z1
def rG:=L yo v14
def f1:=L (m 2 v2) (a v3 v0)
def f2:=L (m 3 y3) v13
def j9:=L y3 (k (-512))
def dy:=L v5 (a v3 v0)
def rH:=L (a yF (m 1 y3)) v14
def rI:=L y3 yo
def fD:=L (a (m (-12) (k 512)) (m 3 y3)) v14
def ja:=L (a yF (m 1 y3)) v15
def z:=L yw (s (m 2 v3) v7)
def b0:=L (k (-512)) v13
def co:=L (s yG v0) v4
def bP:=L (s v11 (k 512)) v8
def b4:=T (a (a (a (a (a (a (a (a y8 (m 5000 v6)) (m 27906776 v9)) (m 41546485 v10)) (m (-559187399) v11)) (m 100 v12)) (m 56034455 v13)) (m 4790453 v14)) (m 48656917 v15)) z0
def qn:=L z0 y3
def bs:=L yF v15
def d2:=L (a yG v16) (a v7 v4)
def N:=L (a v2 (m 3 v5)) v16
def gR:=L y3 z0
def bj:=L z0 v16
def cj:=L (m (-12) (k 512)) v14
def rJ:=E v0 (k 512)
def rK:=L yc v0
def bM:=E v8 v11
def de:=L yc v11
def es:=E v11 yl
def df:=L yG (m 3 v8)
def U:=L (a v0 v2) v6
def gA:=L (m 4 (k 512)) v11
def gB:=L (m 4 (k 512)) v8
def rL:=L yc yb
def rM:=L yb (k 512)
def hl:=L (a (k 512) v6) v4
def qJ:=L yc y3
def iH:=L (s (m 3 y3) (m 15 (k 512))) v14
def dV:=L v11 v4
def rN:=E yb yc
def rO:=L yl yb
def bk:=L (a (a yn v16) v6) v9
def eO:=L v7 v4
def cx:=L (m (-4) (k 512)) v14
def qK:=L yB y3
def et:=L (m 7 (k 512)) y3
def eP:=L (m (-4) (k 512)) v15
def iI:=L (m (-5) (k 512)) v14
def bx:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ct:=L (m 4 (s (s (a v16 yG) v7) v4)) v17
def qL:=L v17 (k 512)
def du:=L (s yr (m 2 yD)) v16
def qM:=L v16 (k 512)
def oY:=L (k 512) v0
def gC:=L (m 4 v0) v1
def rP:=L v1 (k 512)
def dg:=L (m 0 (k 512)) v15
def fr:=L yc v13
def iJ:=L yc v14
def qN:=L v17 yc
def qO:=L v16 yc
def rQ:=L v1 yc
def dH:=L (m 9 (k 512)) v14
def qP:=L v17 yl
def bh:=E v11 (k 512)
def hm:=L v16 (s yr (k 512))
def rR:=L v1 yl
def fY:=L (m 2 v2) v4
def eQ:=L (m 6 (k 512)) v15
def eu:=L (s v17 (k 512)) v13
def oZ:=E v3 (s v4 v7)
def fZ:=L (m 4 (k 512)) v13
def bd:=L v2 z0
def rS:=L v7 z0
def rT:=L yH v7
def bt:=L v5 z0
def q0:=L yH v0
def q1:=L z1 v5
def eR:=L (k 3) v16
def bG:=L (s (a (a (s ym (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fs:=E v2 z1
def qQ:=L yL (m 2 z0)
def qR:=L v1 z1
def rU:=L (m 2 yH) yg
def iK:=L (a yo (m 2 v17)) v15
def iL:=L (a yE (m 3 v18)) v14
def iM:=L (m 4 (s (s (a v16 yG) v7) v4)) v18
def gD:=L (s yr (m 2 yD)) v18
def qS:=L (s v18 (k 512)) v13
def iN:=L (a yo (m 2 v18)) v15
def ft:=L (a yE (m 3 v17)) v14
def qT:=L v18 (s yr (k 512))
def iO:=L (a yo (m 2 v16)) v15
def g0:=L (s yr (m 2 yD)) v17
def qU:=L (s v16 (k 512)) v13
def qV:=L yr v18
def q2:=L yr v13
def qW:=L yr v16
def rV:=E yi (m 0 (k 512))
def gE:=E v5 (s (a (m 2 v6) v7) v4)
def gF:=L yw (s (m 2 v3) v5)
def iP:=L (a v4 z1) v5
def fu:=L z0 v7
def q3:=L (k 512) v6
def rX:=E yi (m 1 (k 512))
def x:=E v7 (s (a yG v16) v4)
def q4:=L (a v4 z1) v7
def ck:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def qX:=L (m (-9) (k 512)) v14
def hn:=E y3 yl
def ho:=L (k 2) v10
def cf:=L v5 z1
def qY:=E y3 (m 4 (k 512))
def bS:=L yo v15
def q5:=E yf yB
def hp:=E v6 (s (a (m 2 v7) v8) v4)
def iR:=L (k 512) v7
def rY:=L (s v4 v5) (m 2 (k 178))
def q6:=L (a v0 v2) v5
def rZ:=L (m 2 (a (k 178) z1)) (s v4 v5)
def t0:=L v4 (k 358)
def fv:=E y3 yB
def qZ:=L (a (k 358) z1) v4
def t1:=E (m 4 (a yL v3)) yB
def t2:=E v3 (s (a (m 2 v4) v5) v1)
def q7:=E v5 z1
def t3:=L (k 4) (s (m 2 v0) v3)
def t4:=L (k 512) v4
def t5:=L (s v1 v2) (m 2 (k 179))
def r0:=L v2 z1
def hq:=E v16 z1
def r1:=L (m 2 (a (k 179) z1)) yg
def cI:=E y3 (m 6 (k 512))
def ba:=G (m 2 (s (m 3 v4) yG)) (a (m 3 (s v16 v0)) v6)
def cJ:=L yE v15
def t6:=L y7 (m 4 (k 174))
def t7:=L (m 4 (a (k 174) z1)) y7
def bD:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ev:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def eT:=L yx yp
def cK:=L (s yv (m 20 yp)) (m 2 v9)
def t8:=L v9 (k 1653)
def t9:=L (a (k 1653) z1) v9
def gG:=L (k 2) yx
def dW:=L (s yv (m 20 yx)) (m 2 v9)
def r2:=E v1 z1
def ta:=L yM (s (a (m 3 v3) v1) (m 2 v0))
def gH:=L v3 z1
def r3:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def dI:=L yp z0
def dJ:=L (s (s (a ym (m 35 v6)) (k 25)) (m 21 v0)) v9
def fw:=L (m (-8) (k 512)) v14
def dK:=L (m 5 v7) (a (a (s (a yr (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fx:=L (m 8 (k 512)) y3
def cS:=E v11 yc
def r4:=L y3 (m 9 (k 512))
def r5:=E y3 (m 10 (k 512))
def r6:=E v4 yc
def hr:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def fy:=L (a v0 v1) z1
def tb:=L ys (m 2 (k 340))
def dv:=L (m 11 (k 512)) y3
def gI:=L (m 2 (a (k 340) z1)) yg
def r7:=L y7 (m 4 (k 88))
def dp:=L v1 z0
def tc:=L v9 (k 286)
def ew:=L yH v1
def td:=L (a (k 286) z1) v9
def te:=L (m 4 (a (k 88) z1)) yy
def tf:=L v1 (k 355)
def hs:=E v5 (s (a (m 2 v6) v7) v3)
def r8:=E v6 yc
def ht:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def iU:=L (a v0 v1) v4
def r9:=L (m 11 (k 512)) (m 4 (a ys v5))
def tg:=L v2 (k 724)
def th:=L (a (k 355) z1) v10
def ti:=L (a (k 724) z1) v3
def ra:=L (k 3) v5
def tj:=L ys (m 2 (k 341))
def tk:=L (m 2 (a (k 341) z1)) yg
def tl:=L v16 z0
def tm:=L yH v16
def rc:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def tn:=L v2 (k 725)
def tp:=L (a (k 725) z1) v3
def tq:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def tr:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def rd:=L y3 (m 15 (k 512))
def ts:=E y3 (m 16 (k 512))
def re:=L (m 17 (k 512)) y3
def b7:=T (a (a (a (a (a (a y9 (m 27899027 v9)) (m 41732139 v10)) (m 100 v11)) (m 56523228 v12)) (m 5323562 v13)) (m 47722381 v14)) z0
def b5:=T (a (a (a (a (a (a (a (a y9 (m 2746014253 v6)) (m 27899027 v9)) (m 41732139 v10)) (m (-560333261) v11)) (m 100 v12)) (m 56523228 v13)) (m 5323562 v14)) (m 47722381 v15)) z0
def g2:=L (m 2 v5) yD
def tt:=E yi yl
def tu:=L v4 (k 460)
def tv:=L (a (k 460) z1) v4
def tw:=L yg (m 2 (k 230))
def tx:=L (m 2 (a (k 230) z1)) yg
def ty:=E yf yl
def q8:=L (k 3) v8
def tz:=L (m 2 (a (k 230) z1)) (s v4 v5)
def tA:=L v4 (k 462)
def tB:=L (a (k 462) z1) v4
def tC:=L yg (m 2 (k 179))
def tD:=L v7 (k 666)
def tE:=L (a (k 666) z1) v7
def rf:=L v3 (k 333)
def dL:=L yH v6
def tF:=E yb yB
def tG:=E v2 (s (a (m 2 v3) v4) v1)
def tH:=L (a (k 333) z1) v0
def tI:=L (k 3) v4
def tJ:=L (k 512) v3
def tK:=L v1 (k 360)
def tL:=L (a (k 333) z1) v3
def tM:=L (a (k 360) z1) v4
def rg:=L yg (m 2 (k 170))
def tN:=E (m 4 (a (s v1 v2) v5)) (m 6 (k 512))
def tO:=E v5 (s (a (m 2 v8) v9) v2)
def tP:=E v8 (k 512)
def tQ:=L z0 v3
def tR:=L (m 2 (a (k 170) z1)) (s v2 v4)
def tS:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def tT:=L (s v7 (m 2 v3)) (m 4 (k 170))
def tU:=L v6 (k 658)
def tV:=L v9 z1
def tW:=L (a z1 z1) v0
def tX:=L v0 (a z1 yL)
def tY:=E (m 4 (a ys v6)) (m 6 (k 512))
def rh:=E v6 (s (a (m 2 v9) v10) v3)
def tZ:=E v9 (k 512)
def w0:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def w1:=L (a v0 v1) v5
def w2:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def ri:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def w3:=L (s v8 (m 2 v4)) (m 4 (k 170))
def w4:=L v2 (k 426)
def w5:=L v7 (k 658)
def iV:=L (a (k 426) z1) v3
def q9:=L y7 (m 4 (k 170))
def w6:=L v9 (k 658)
def g3:=L (m 2 (a (k 170) z1)) yg
def rj:=L v3 (k 426)
def w7:=L y7 (m 4 (k 171))
def w8:=L (m 4 (a (k 171) z1)) yy
def w9:=L v1 (k 686)
def wa:=L (a (k 686) z1) v1
def wb:=L yy (m 4 (k 171))
def wc:=L (m 4 (a (k 171) z1)) y7
def wd:=L yg (m 2 (k 171))
def wf:=L (m 2 (a (k 171) z1)) yg
def wg:=L v9 (k 1679)
def wh:=L (a (k 1679) z1) v9
def b8:=T (a (a (a (a (a (a ya (m 27813599 v9)) (m 38862536 v10)) (m 100 v11)) (m 50050568 v12)) (m 30000815 v13)) (m 11097800 v14)) z0
def bN:=L (k 64) v11
def dX:=L (m 0 (k 64)) v14
def bb:=E y3 (k 64)
def rk:=L (a (a y6 v15) v6) (s (a (k 34) (m 31 v0)) z1)
def b9:=L (k (-64)) v12
def bc:=L yJ v14
def bi:=L (m (-4) (k 64)) v13
def wi:=E v15 z1
def wj:=E v6 z0
def wk:=L (k 2) v4
def hu:=L v7 (k (-1))
def wl:=L y7 (m 4 (k 34))
def wm:=L v3 (k 15)
def wn:=L (a (k 15) z1) v3
def wo:=L (m 4 (a (k 34) z1)) y7
def fA:=E y3 yh
def dM:=L yK v14
def g4:=L (m (-8) (k 64)) v13
def rl:=L (s (m 5 yn) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def wp:=L yu yf
def rm:=L (m (-12) (k 64)) v13
def qa:=L yu y3
def wq:=L yq v14
def rn:=L y3 (k (-64))
def wr:=L (a yK (m 1 y3)) v14
def ws:=L y3 yq
def wt:=L (a (a yC v7) v4) v6
def ro:=L (m 4 (a ys v5)) (m 64 (k (-49)))
def rp:=L (n v0) v2
def rq:=L (s v3 v4) (m 2 (k 63))
def rr:=L v4 z1
def wv:=L v6 (k 2509)
def dY:=L (a (m (-12) (k 64)) (m 3 y3)) v14
def ey:=L (a yK (m 1 y3)) v15
def bq:=L (k (-64)) v13
def qb:=L (m 64 (a (k (-49)) z1)) y3
def fB:=L (n v0) v3
def cL:=L (s v11 (k 64)) v8
def iW:=L yg (m 2 (k 63))
def V:=T (a (a (a (a (a (a (a (a ya (m 1248135780 v6)) (m 27813599 v9)) (m 38862536 v10)) (m (-536790404) v11)) (m 100 v12)) (m 50050568 v13)) (m 30000815 v14)) (m 11097800 v15)) z0
def gJ:=L (a (s (m 5 yn) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ww:=L y3 (m 64 (k (-49)))
def wx:=L v7 (k (-646))
def wy:=L (a (k (-646)) z1) v5
def wz:=L (a (k 2509) z1) v9
def bC:=E v11 (k 64)
def wA:=L (m 2 (a (k 63) z1)) yg
def eU:=E v11 yh
def gK:=E v11 yu
def iX:=L (m 4 (k 64)) v11
def iY:=L (m 4 (k 64)) v8
def wB:=L (a (s ym (m 18 v10)) (m 10 v5)) v9
def cu:=L yK v15
def dN:=L (m (-12) (k 64)) v14
def wC:=E v0 (k 64)
def wD:=L yh v0
def fC:=L yh v11
def wF:=L yh yb
def wG:=L yb (k 64)
def iZ:=L (a (k 64) v6) v4
def wH:=L yh y3
def rs:=L (s (m 3 y3) (m 15 (k 64))) v14
def wI:=E yb yh
def wJ:=L yu yb
def bT:=L (m (-4) (k 64)) v14
def wK:=L (m 5 (k 64)) y3
def hv:=L (m 7 (k 64)) y3
def gL:=L (m (-4) (k 64)) v15
def rt:=L (m (-5) (k 64)) v14
def wL:=L v17 (k 64)
def wM:=L v16 (k 64)
def qc:=L (k 64) v0
def wN:=L v1 (k 64)
def gM:=L (m 0 (k 64)) v15
def j0:=L yh v13
def ru:=L yh v14
def wO:=L v17 yh
def wP:=L v16 yh
def wQ:=L v1 yh
def j1:=L (m 9 (k 64)) v14
def wR:=L v17 yu
def rv:=L v16 (s yr (k 64))
def wS:=L v1 yu
def rw:=L (m 6 (k 64)) v15
def hw:=L (s v17 (k 64)) v13
def wT:=L (m 4 (k 64)) v13
def qd:=L (a yq (m 2 v17)) v15
def qe:=L (a yJ (m 3 v18)) v14
def wU:=L (s v18 (k 64)) v13
def rx:=L (a yq (m 2 v16)) v15
def qf:=L (a yJ (m 3 v17)) v14
def wV:=L (s v16 (k 64)) v13
def wW:=L (a yq (m 2 v18)) v15
def wX:=E yi (m 0 (k 64))
def qg:=L (k 64) v6
def wY:=E yi (m 1 (k 64))
def wZ:=L (m (-9) (k 64)) v14
def j2:=E y3 yu
def x0:=L v4 (k 57)
def x1:=L (a (k 57) z1) v0
def x2:=L yL (m 2 (k 28))
def x3:=L (a (k 57) z1) v4
def x4:=L (m 2 (a (k 28) z1)) yg
def x5:=E y3 (m 4 (k 64))
def dO:=L yq v15
def x6:=E yi (m 5 (k 64))
def x7:=L v4 (k 44)
def ry:=E y3 (m 5 (k 64))
def x8:=L (a (k 44) z1) v4
def x9:=L z0 (s v16 v17)
def xa:=L (s v16 v17) v16
def xb:=L yg (m 2 (k 22))
def xc:=E yf (m 5 (k 64))
def xd:=L (k 64) v7
def xe:=L (s v4 v5) (m 2 (k 22))
def xf:=L (m 2 (a (k 22) z1)) yg
def qh:=L (k 64) v4
def xg:=L ys (m 2 (k 20))
def cg:=E y3 (m 6 (k 64))
def bY:=L yJ v15
def j3:=L y7 (m 4 (k 23))
def xh:=L v7 (k 85)
def xi:=E v4 (s (a (m 2 v5) v6) v2)
def xj:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def xk:=L (a (k 85) z1) v4
def qi:=L (a v0 v1) v3
def rz:=L ys (m 2 (k 21))
def xl:=L v3 z0
def gN:=L (m 2 (a (k 21) z1)) yg
def xm:=L (a (k 85) z1) v1
def xn:=L yy (m 4 (k 21))
def xo:=L (m 4 (a (k 21) z1)) y7
def xp:=L (a (k 85) z1) v7
def xq:=L yN yg
def j4:=E (m 4 (a ys v5)) (m 6 (k 64))
def qj:=E v6 (k 64)
def rA:=L v2 (k 53)
def rB:=L v4 z0
def qk:=L v3 (k 53)
def j5:=L (a (k 53) z1) v3
def xs:=L yN ys
def xt:=L v2 (k 42)
def xu:=E v5 (s (a (m 2 v7) v8) v3)
def xv:=E v7 (k 64)
def xw:=L (a (a yC v8) v4) v6
def rC:=L (a (k 42) z1) v3
def xx:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def xz:=L v6 (k 23)
def hx:=L y7 (m 4 (k 24))
def rD:=L v9 (k 23)
def xA:=L (m 4 (a (k 24) z1)) yy
def xB:=L v1 (k 99)
def xC:=L v2 (k 52)
def eA:=L (a (k 42) z1) v4
def hy:=L (a (k 52) z1) v3
def xD:=L (a (k 99) z1) v10
def xE:=L (a (k 42) z1) v0
def xF:=L yL (m 2 (k 21))
def hz:=L (m 4 (a (k 23) z1)) y7
def rE:=L v9 (k 30)
def xG:=E (m 4 (a ys v6)) (m 6 (k 64))
def xH:=E v9 (k 64)
def xI:=L yH v5
def xJ:=L (s v8 (m 2 v4)) (m 4 (k 24))
def xK:=L v10 z1
def xL:=L v7 (k 27)
def xM:=L (a z1 z1) v16
def xN:=L (a (k 30) z1) v9
def rF:=L (a (k 23) z1) v9
def xO:=L (m 4 (a (k 24) z1)) y7
def xP:=E v2 (s (a (m 2 v3) v4) v0)
def xQ:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def xR:=L (k 64) v3
def xS:=L yN yL
def xT:=L v0 (k 42)
def xU:=L v9 (k 158)
def xV:=L (a (k 158) z1) v9
def j6:=L (m (-8) (k 64)) v14
def j7:=L (m 8 (k 64)) y3
def xW:=L y3 (m 9 (k 64))
def xX:=E y3 (m 10 (k 64))
def gO:=L (m 11 (k 64)) y3
def xY:=L yM z0
def xZ:=L y3 (m 15 (k 64))
def y0:=L (m 17 (k 64)) y3
def I:Int:=400
def b2:Int:=1200
def bl:Int:=120003260
def bm:Int:=173971300
def bn:Int:=200202272
def bo:Int:=44391200
def bp:Int:=200
def br:Int:=1839110852
def bu:Int:=19161812
def bv:Int:=194627668
def bw:Int:=224137820
def bz:Int:=27899027
def bA:Int:=2000
def bB:Int:=111324920
def bF:Int:=1733825524
def bI:Int:=133173600
def bJ:Int:=360009780
def bK:Int:=600606816
def bL:Int:=600
def bO:Int:=55813552
def bQ:Int:=521913900
def bR:Int:=55627198
def bW:Int:=1486507428
def ca:Int:=10647124
def cb:Int:=113046456
def cc:Int:=1566939608
def cd:Int:=65513080
def ce:Int:=95444762
def ch:=-906087725
def ci:Int:=871291036
def cm:Int:=556271980
def cp:Int:=111254396
def cq:Int:=1400753668
def cr:Int:=100
def cs:Int:=1331057284
def cv:Int:=5517332556
def cw:Int:=583883004
def cy:Int:=57485436
def cD:Int:=1674406560
def cE:Int:=221956000
def cF:Int:=6000
def cG:Int:=600016300
def cH:Int:=672413460
def cN:Int:=1001011360
def cO:Int:=111627104
def cP:Int:=286334286
def cQ:Int:=780942799
def cR:Int:=869856500
def cT:=-895999459
def cU:Int:=31941372
def cV:Int:=339139368
def cW:Int:=556624600
def cX:Int:=678278736
def cY:Int:=697478521
def cZ:Int:=83697081
def d3:Int:=1120689100
def d4:Int:=155450144
def d5:Int:=27813599
def d6:Int:=5201476572
def d7:Int:=572668572
def d8:Int:=63882744
def d9:Int:=95809060
def da:Int:=973138340
def dc:=-447643046
def dd:Int:=333763188
def dj:Int:=125196417
def dk:Int:=166881594
def dl:Int:=167394162
def dm:Int:=333974760
def dn:Int:=393078480
def dr:Int:=167440656
def ds:Int:=196539240
def dt:Int:=5227746216
def dz:Int:=166185940
def dA:Int:=2403406700
def dB:Int:=287427180
def dC:Int:=2919415020
def dD:Int:=4459522284
def dE:Int:=558135520
def dF:Int:=777250720
def dG:Int:=8669127620
def dQ:Int:=1860470896
def dR:Int:=2492789100
def dS:Int:=27906776
def dT:Int:=3362067300
def dU:Int:=836970810
def dZ:Int:=112068910
def e0:Int:=1442044020
def e1:Int:=1561885598
def e2:Int:=2311867336
def e3:Int:=250392834
def e4:Int:=278990270
def e5:Int:=300303408
def e6:Int:=3365503719
def e7:Int:=4202261004
def e8:Int:=466350432
def e9:Int:=4700818824
def ea:Int:=4955024760
def eb:Int:=55662460
def ec:Int:=7809427990
def ed:Int:=83092970
def ee:Int:=86119499
def ef:Int:=9580906
def eg:Int:=97313834
def ek:Int:=11419318172
def el:Int:=1184155654
def em:Int:=180004890
def en:Int:=2092435563
def eo:Int:=3133879216
def ep:Int:=3993171852
def er:Int:=66586800
def eB:=-4479997295
def eC:Int:=169569684
def eD:Int:=19615241404
def eE:Int:=260956950
def eF:Int:=2613873108
def eG:Int:=2973014856
def eH:Int:=41732139
def eI:Int:=4184871126
def eJ:Int:=5869812448
def eK:Int:=5927862932
def eL:Int:=69863969
def eM:Int:=83464278
def eN:Int:=9800009354
def f3:Int:=1112543960
def f4:Int:=124639455
def f5:Int:=1251964170
def f6:Int:=143167143
def f7:Int:=1431671430
def f8:Int:=1550793664
def f9:Int:=15669396080
def fa:Int:=15970686
def fb:Int:=159706860
def fc:Int:=1669873800
def fd:Int:=1695696840
def fe:Int:=2017608176
def ff:Int:=233175216
def fg:Int:=2994389572
def fh:Int:=32756540
def fi:Int:=418485405
def fj:Int:=4652380992
def fk:Int:=55454091
def fl:Int:=6464293412
def fm:Int:=6907481136
def fo:Int:=70080619
def fp:Int:=82405550940
def fq:Int:=980128819
def fE:Int:=131026160
def fF:Int:=1668815940
def fG:Int:=1704073412
def fH:Int:=2237702307
def fI:Int:=2500273604
def fJ:Int:=41546485
def fK:Int:=445924518
def fL:Int:=4685656794
def fM:Int:=47722381
def fN:Int:=500785668
def fO:Int:=505958328
def fP:Int:=5323562
def fQ:Int:=56523228
def fR:Int:=5658857642
def fS:Int:=6712584279
def fT:Int:=780135472
def fU:Int:=800978226
def fV:Int:=86985650
def fW:Int:=901337136
def fX:Int:=98269620
def g5:=-2687998377
def g6:=-2718263175
def g7:Int:=100101136
def g8:Int:=11097800
def g9:Int:=1115961080
def ga:Int:=12102828264
def gb:Int:=1221992196
def gc:Int:=1429717454
def gd:Int:=190889524
def gf:Int:=21294248
def gg:Int:=22195600
def gh:Int:=226092912
def gi:Int:=2342828397
def gj:Int:=2718263175
def gk:Int:=2758666278
def gl:Int:=30000815
def gm:Int:=3017058952
def gn:Int:=3835326356
def go:Int:=38862536
def gp:Int:=43492825
def gq:Int:=447643046
def gr:Int:=459777713
def gs:Int:=50050568
def gu:Int:=60001630
def gv:Int:=6023430348
def gw:Int:=7973562064
def gx:Int:=8059668112
def gy:Int:=830929700
def gS:=-11419318172
def gT:Int:=10088040880
def gU:Int:=111596108
def gV:Int:=1289600057
def gW:Int:=1467453112
def gX:Int:=1742582072
def gY:Int:=1800048900
def gZ:Int:=200689567
def h0:Int:=21103376
def h1:Int:=2201179668
def h2:Int:=2243372633
def h3:Int:=250572601
def h4:Int:=2579200114
def h5:Int:=2687998377
def h6:Int:=2829428821
def h7:Int:=2854829543
def h8:Int:=2858097274
def h9:Int:=307407939
def ha:Int:=337863939
def hb:Int:=5112220236
def hc:Int:=529048823
def hd:Int:=5709659086
def he:Int:=5837905484
def hf:Int:=6052824528
def hg:Int:=7432537140
def hh:Int:=7986343704
def hi:Int:=8821159371
def hj:Int:=8919044568
def hk:Int:=895999459
def hA:=-111324920
def hB:Int:=1003905058
def hC:Int:=106742806
def hD:Int:=10838452692
def hE:Int:=11036008260
def hF:Int:=11761545828
def hG:Int:=11790590718
def hH:Int:=1180404896
def hI:Int:=12610070454
def hJ:Int:=1278774822
def hK:Int:=12972684764
def hL:Int:=1357228314
def hM:Int:=14092475036
def hN:Int:=14396354024
def hO:Int:=14865074280
def hP:Int:=17609437344
def hQ:Int:=2015790036
def hR:Int:=2021126464
def hS:Int:=2098894470
def hT:Int:=223192216
def hU:Int:=2308618648
def hV:Int:=23561086728
def hW:Int:=2439605776
def hX:Int:=2446296132
def hY:Int:=2473189394
def hZ:Int:=25293180444
def i0:Int:=2662114568
def i1:Int:=2687031140
def i2:Int:=3003034080
def i3:Int:=3123771196
def i4:Int:=336206730
def i5:Int:=3418438086
def i6:Int:=35284637484
def i7:Int:=359607626
def i8:Int:=3612817564
def i9:Int:=37018031028
def ia:Int:=3904713995
def ib:Int:=3977434588
def ic:Int:=401379134
def ie:Int:=4034314740
def ig:Int:=4113402392
def ih:Int:=41190288780
def ii:Int:=435645518
def ij:Int:=4658984264
def ik:Int:=4919573220
def il:Int:=55798054
def im:Int:=5708721300
def io:Int:=585419653
def ip:Int:=6462375772
def iq:Int:=6655286420
def ir:Int:=665868000
def it:Int:=68176744
def iu:Int:=7003768340
def iv:Int:=7088042286
def iw:Int:=72391860
def ix:Int:=747926936
def iy:Int:=7753968320
def iz:Int:=7834698040
def iA:Int:=786636060
def iB:Int:=837203280
def iC:Int:=866912762
def iD:Int:=8705558956
def iE:Int:=919555426
def iF:Int:=9195554260
def iG:Int:=947189464
def jb:=-17609437344
def jc:=-2685858276
def jd:=-333974760
def je:=-35284637484
def jf:=-4530438625
def jg:=-4924073506
def jh:=-521913900
def ji:=-572324537
def jj:=-9855994049
def jk:Int:=10051094176
def jl:Int:=1013591817
def jm:Int:=10135918170
def jn:Int:=1026062926
def jo:Int:=103667555
def jp:Int:=10428537660
def jq:Int:=10452817164
def jr:Int:=1047747391
def js:Int:=1049892382
def jt:Int:=106471240
def ju:Int:=10825799224
def jv:Int:=11042955638
def jw:Int:=11075142596
def jx:Int:=1116271040
def jy:Int:=1118374798
def jz:Int:=1121890404
def jA:Int:=1130464560
def jB:Int:=1150544816
def jC:Int:=117118364
def jD:Int:=1180340896
def jE:Int:=11868011886
def jF:Int:=1201213632
def jG:Int:=12126758784
def jH:Int:=1224574120
def jI:Int:=12417605380
def jJ:Int:=1243511016
def jK:Int:=1243637140
def jL:Int:=1300369143
def jM:Int:=1310261600
def jN:Int:=13425168558
def jO:Int:=13800700404
def jP:Int:=1387729644
def jQ:Int:=14007536680
def jR:Int:=145970751
def jS:Int:=1462359705
def jT:Int:=1497194786
def jU:Int:=15059603244
def jV:Int:=1513206132
def jW:Int:=15384323744
def jX:Int:=15408290348
def jY:Int:=1587146469
def jZ:Int:=15871464690
def l0:Int:=158918059
def l1:Int:=159121646
def l2:Int:=16607831856
def l3:Int:=166987380
def l4:Int:=1673941620
def l5:Int:=168103365
def l6:Int:=17236335688
def l7:Int:=172583211
def l8:Int:=1732580043
def l9:Int:=17425820720
def la:Int:=18830804672
def lb:Int:=19072080764
def lc:Int:=1908895240
def ld:Int:=194747817
def lf:Int:=1963755639
def lg:Int:=1975202979
def lh:Int:=1990581364
def li:Int:=20595144390
def lj:Int:=20722443408
def lk:Int:=2090393710
def ll:Int:=210779932
def lm:Int:=2125424676
def ln:Int:=21277100804
def lo:Int:=212942480
def lp:Int:=2140904348
def lq:Int:=2172881739
def lr:Int:=22193689936
def ls:Int:=2260929120
def lu:Int:=2283985924
def lv:Int:=2417169170
def lw:Int:=2465516020
def lx:Int:=249278910
def ly:Int:=2529791640
def lz:Int:=266347200
def lA:Int:=266704540
def lB:Int:=2675547108
def lC:Int:=278524664
def lD:Int:=291941502
def lE:Int:=2921323410
def lF:Int:=2939531508
def lG:Int:=294670796
def lH:Int:=2967709908
def lI:Int:=3011715174
def lJ:Int:=3025736055
def lK:Int:=307432373
def lL:Int:=3118702172
def lM:Int:=3119750628
def lN:Int:=3134771364
def lO:Int:=327565400
def lP:Int:=3444337695
def lQ:Int:=3476179220
def lR:Int:=3498157450
def lS:Int:=3584263498
def lT:Int:=3691113124
def lU:Int:=3699433428
def lV:Int:=370452768
def lW:Int:=38687904828
def lX:Int:=3920515276
def lY:Int:=4004891130
def lZ:Int:=4059674709
def o0:Int:=4077621549
def o1:Int:=4088835922
def o2:Int:=4169089544
def o3:Int:=4178205084
def o4:Int:=4266003532
def o5:Int:=446508416
def o6:Int:=4475404614
def o7:Int:=4664122986
def o8:Int:=4712280300
def o9:Int:=4795486644
def oa:Int:=4814661927
def ob:Int:=4819977429
def oc:Int:=4883900152
def od:Int:=4900004677
def oe:Int:=4913374630
def og:Int:=491348100
def oh:Int:=50990298134
def oi:Int:=5359859284
def oj:Int:=5390569243
def ol:Int:=5403301697
def om:Int:=5581412688
def oo:Int:=5697396810
def op:Int:=585387655
def oq:Int:=586398209
def os:Int:=6066682212
def ot:Int:=61128450136
def ou:Int:=625982085
def ov:Int:=6260858740
def ow:Int:=626175114
def ox:Int:=655130800
def oy:Int:=6615286342
def oz:Int:=6621101456
def oA:Int:=666097136
def oB:Int:=676002852
def oC:Int:=715403748
def oD:Int:=715835715
def oE:Int:=720643880
def oF:Int:=7672263731
def oG:Int:=7744519382
def oH:Int:=7765568568
def oI:Int:=7853695576
def oJ:Int:=7890031336
def oK:Int:=8304179822
def oL:Int:=834407970
def oM:Int:=8521234532
def oN:Int:=8590370789
def oO:Int:=8712910360
def oP:Int:=8744099820
def oQ:Int:=8798829518
def oR:Int:=8839572388
def oS:Int:=9146794906
def oT:Int:=954447620
def oU:Int:=9584201396
def oV:Int:=982696200
def oW:Int:=9875191044
def qo:=-11761545828
def qp:=-13591315875
def qq:=-1393550138
def qr:=-1462359705
def qs:=-1669873800
def qt:=-196539240
def qu:=-2853006169
def qv:=-2960792557
def qw:=-2962520516
def qx:=-4476430460
def qy:=-5436526350
def qz:=-5578052837
def qA:=-869856500
def qB:=-894354880
def qC:=-8952860920
def qD:=-982696200
def qE:Int:=121390346730
def qF:Int:=130693655400
def qG:Int:=150585758700
def qH:Int:=218602495500
def qI:Int:=268667218590
@[reducible] def c0:List FQ.C:=[p [rb,g1] [1,1],p [rJ,rK] [1,1],p [wC,wD] [1,1]]
@[reducible] def c1:List FQ.C:=[p [rb,qQ,qR] [1,1,1],p [g,te,tf] [2,1,1],p [tW,qQ,tX] [1,1,1],p [g,w8,w9] [2,1,1],p [wa,wb,g1] [1,1,2],p [qc,gC,wN] [4,1,1],p [qc,gC,wQ] [4,1,1],p [qc,gC,wS] [4,1,1],p [x1,x2,qR] [1,1,1],p [xm,xn,g1] [1,1,2],p [g,xA,xB] [2,1,1],p [xE,xF,dp] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [xr,xy] [1,1],p [rL,rM] [1,1],p [q0,tq,dp,r0] [2,1,1,3],p [wF,wG] [1,1],p [wI,wJ] [1,1]]
@[reducible] def c3:List FQ.C:=[p [ew,tr,b,bd,gH] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [xP,xQ,o,xR,xS,xT] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [r2,q7,g,ta,gH,r3] [-3,1,1,1,2,1],p [hr,fy,bf,b3,qh,xg,gH] [1,3,3,3,4,6,5],p [hr,fy,bf,ra,qh,rz,gH] [1,3,3,3,4,6,5],p [hr,qi,bf,b3,qh,xs,xt] [1,3,3,3,4,2,8],p [r2,q7,qi,xY,r3] [-5,1,1,1,1]]
@[reducible] def c6:List FQ.C:=[p [xi,xj,xk,qi,bf,w,rz,xl] [2,1,2,3,3,1,4,6]]
@[reducible] def c7:List FQ.C:=[p [rW,iQ,eS,y,bf,f,b3,iS,iT] [-1,1,2,43,2,51,1,1,4],p [y1,iQ,eS,y,bf,f,b3,iS,iT] [-1,1,2,43,2,51,1,1,4],p [iQ,eS,y,bf,f,b3,y2,iS,iT] [1,2,43,2,51,1,1,1,4],p [rV,gE,gF,y,iP,bf,f,fu,q3] [1,-1,2,6,5,2,14,1,2],p [rX,gE,gF,y,iP,bf,f,fu,q3] [1,-1,2,6,5,2,14,1,2],p [iQ,eS,y,bf,f,b3,wp,iS,iT] [1,2,43,2,51,1,1,1,4],p [wX,gE,gF,y,iP,bf,f,fu,qg] [1,-1,2,6,5,2,14,1,2],p [wY,gE,gF,y,iP,bf,f,fu,qg] [1,-1,2,6,5,2,14,1,2],p [x6,gE,gF,y,bf,f,fu,qg,x7] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [xc,hp,eS,y,bf,f,q8,xd,xe,cf] [1,-6,2,6,2,14,6,12,10,10]]
@[reducible] def c9:List FQ.C:=[p [rN,rO] [1,1],p [oY,gC,rP] [4,1,1],p [oY,gC,rQ] [4,1,1],p [oY,gC,rR] [4,1,1],p [q5,hp,eS,y,bf,f,c,iR,rY,cf] [1,-6,2,6,2,14,6,12,10,10],p [q5,hp,eS,q6,bf,f,c,iR,rZ,t0] [1,-6,2,6,2,14,6,12,6,16],p [t1,t2,q7,t3,t4,t5,r0] [1,-6,-6,2,12,10,10],p [r6,hr,fy,bf,b3,tb,gH] [-4,1,3,3,3,6,5],p [hs,r8,ht,fy,iU,bf,r9,tg] [12,8,4,8,4,12,3,12],p [r6,hr,fy,bf,ra,tj,gH] [-4,1,3,3,3,6,5],p [hs,r8,ht,rc,r9,g1,dp,tn] [36,24,12,4,9,28,4,36],p [tt,gE,gF,y,bf,f,fu,q3,tu] [1,-6,2,6,2,14,6,12,10],p [ty,hp,eS,q6,bf,f,q8,iR,tz,tA] [1,-6,2,6,2,14,6,12,6,16],p [q5,hp,eS,q6,bf,f,q8,iR,rf,bt] [-1,-4,8,24,8,56,4,8,20,24],p [tF,tG,tH,tI,tJ,tK] [1,-4,4,4,8,8],p [tN,tO,tP,g,tQ,o,tR,tS,tT,tU,tV] [-10,60,120,48,2,105,cr,1,4,1,55],p [tY,rh,tZ,w0,w1,bf,o,w2,ri,w3,w4,w5] [-139,316,584,92,292,292,16,80,8,32,236,8],p [wt,fy,bf,fu,ro,rp,rq,rr,wv] [1,43,43,1,1,12,4,3,1],p [wy,fy,bf,ro,rp,rq,rr] [4,4,4,1,4,4,4],p [j4,hs,qj,ht,iU,bf,rA,rB] [-3,12,8,4,12,12,12,8],p [j4,xu,xv,xw,rC,iU,bf,xx,rB,xz] [-10,5,54,5,1,210,210,11,183,5],p [j4,hs,qj,ht,fy,iU,bf,xC] [-3,12,8,4,8,4,12,12],p [xG,rh,xH,ew,xI,rC,o,ri,xJ,b,xK,xL] [-10,60,120,48,5,cr,2,1,4,48,55,1],p [j4,hs,qj,ht,rc,g1,dp,rA] [-9,36,24,12,4,28,4,36]]
@[reducible] def c10:List FQ.C:=[p [gz,J,j,cz,dq,g,l,h,d,b1,oX,b3,c,r,b,b6] [-675695878,553143911,1179954090,1013763697,32000,220095343,ed,bp,dZ,ef,eg,553111911,eb,bO,iC,2],p [gz,J,j,cz,dq,g,l,d,b1,b3,c,r,be,bX,b,b6] [-675695878,553143911,1179954090,1013763697,32000,220095343,ed,dZ,ef,553111911,eb,bO,bp,eg,iC,2],p [D,bg,t,dq,g,h,c,r,rG,f1,e,f2,j9,b,dy,b6] [2746861698,386977820,dZ,cc,2413813130,bp,eb,bO,eg,166178242,ed,ef,489048737,iC,1013775848,2],p [D,bg,t,dq,g,c,r,be,bX,f1,e,f2,j9,b,dy,b6] [2746861698,386977820,dZ,cc,2413813130,eb,bO,bp,eg,166178242,ed,ef,489048737,iC,1013775848,2],p [D,rH,bg,t,dq,g,h,c,r,f1,e,f2,rI,b,dy,b6] [2746861698,eg,386977820,dZ,cc,2413813130,bp,eb,bO,166178242,ed,ef,391734903,iC,1013775848,2],p [gz,J,j,cz,dq,g,l,h,d,b1,oX,b3,c,r,b,b7] [-674579106,548424389,el,1013429211,31998,215133263,eM,bp,cb,ca,ce,548392391,cd,il,ci,2],p [gz,J,j,cz,dq,g,l,d,b1,b3,c,r,be,bX,b,b7] [-674579106,548424389,el,1013429211,31998,215133263,eM,cb,ca,548392391,cd,il,bp,ce,ci,2],p [D,bg,t,dq,g,h,c,r,rG,f1,e,f2,j9,b,dy,b7] [8238027762,1140753608,cV,fL,7238154384,bL,ds,dl,cP,508349444,e3,cU,1457748495,eF,3044117518,6],p [D,bg,t,dq,g,c,r,be,bX,f1,e,f2,j9,b,dy,b7] [8238027762,1140753608,cV,fL,7238154384,ds,dl,bL,cP,508349444,e3,cU,1457748495,eF,3044117518,6],p [D,rH,bg,t,dq,g,h,c,r,f1,e,f2,rI,b,dy,b7] [8238027762,cP,1140753608,cV,fL,7238154384,bL,ds,dl,508349444,e3,cU,1171414209,eF,3044117518,6],p [gz,J,j,cz,dq,g,l,h,d,b1,oX,b3,c,r,b,b8] [-349799745,238366741,625068401,504870973,16000,70384238,go,cr,gs,gl,g8,238350741,gp,d5,gr,1],p [gz,J,j,cz,dq,g,l,d,b1,b3,c,r,bN,dX,b,b8] [-349799745,238366741,625068401,504870973,16000,70384238,go,gs,gl,238350741,gp,d5,cr,g8,gr,1],p [D,bg,b9,dq,g,h,c,r,wq,f1,e,f2,rn,b,dy,b8] [8209836690,878969302,e5,dD,7201941672,bL,eE,dk,er,636207856,ff,em,987744885,gk,3114202550,6],p [D,bg,b9,dq,g,c,r,bN,dX,f1,e,f2,rn,b,dy,b8] [8209836690,878969302,e5,dD,7201941672,eE,dk,bL,er,636207856,ff,em,987744885,gk,3114202550,6],p [D,wr,bg,b9,dq,g,h,c,r,f1,e,f2,ws,b,dy,b8] [8209836690,er,878969302,e5,dD,7201941672,bL,eE,dk,636207856,ff,em,921158085,gk,3114202550,6]]
@[reducible] def c11:List FQ.C:=[p [A,dw,J,j,t,h,fz,f,o,c,B,M,cA,wu,b,cB,b6] [-36052129693,1128256832,41091180316,116425071168,6948272420,12400,12789173792,100128350844,4902380212,3451072520,6033457708,594016172,2332183392,4176969428,53748591244,110202167916,124],p [A,dw,J,D,j,t,h,fz,f,o,c,B,M,wE,b,cB,b6] [-561118147,cO,cq,2332183392,1649159232,bw,I,cO,1499617188,1286617132,bB,bv,bu,dz,bF,2050274196,4],p [A,dw,J,y,eV,j,t,f,o,w,c,be,M,bX,cA,b,b6] [-893490027,fo,942487617,1044242357,277813044,5693664708,bw,7661968047,1080139423,1420241973,bB,I,bu,bv,fJ,bF,4],p [A,J,D,j,t,h,f,o,c,B,M,cA,cl,ez,b,cB,b6] [qv,o0,oa,oy,cH,b2,ol,lg,dm,cw,cy,f4,fo,cD,d6,oQ,12],p [A,J,D,j,t,f,o,c,be,M,bX,cA,cl,ez,b,cB,b6] [qv,o0,oa,oy,cH,ol,lg,dm,b2,cy,cw,f4,fo,cD,d6,oQ,12],p [A,J,D,t,g,l,h,b3,c,B,M,cl,b,W,eh,q,b6] [qq,jV,lq,l5,l7,f4,300,oB,83493690,jR,14371359,dS,jL,lJ,lP,lG,3],p [A,J,D,t,g,l,b3,c,be,M,bX,cl,b,W,eh,q,b6] [qq,jV,lq,l5,l7,f4,oB,83493690,300,14371359,jR,dS,jL,lJ,lP,lG,3],p [A,D,db,j,t,h,f,o,c,B,M,e,ei,b,i,bE,b6] [cT,249296240,371680952,4965359396,bw,I,2131351988,3132651032,bB,bv,bu,cc,bO,bF,cq,1301497424,4],p [A,D,j,t,gP,h,f,o,w,c,B,M,e,b,i,W,b6] [cT,f8,im,bw,bO,I,ik,fW,4556469168,bB,bv,bu,cc,bF,cq,dE,4],p [A,y,j,t,dx,h,f,o,c,B,M,e,b,i,W,bZ,b6] [cT,f8,lQ,bw,bO,I,1570760100,1674470560,bB,bv,bu,cc,bF,cq,dE,343137616,4],p [A,y,db,j,t,cM,h,f,o,w,c,B,M,e,b,i,b6] [cT,f8,iB,ie,bw,bO,I,i1,hH,1331268944,bB,bv,bu,cc,bF,cq,4],p [A,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,bZ,b6] [g5,fj,jp,cH,dS,b2,o8,5581547200,dm,cw,cy,e9,d6,e7,jx,471277328,12],p [A,y,j,t,gQ,h,f,o,w,c,B,M,e,b,i,W,b6] [g5,fj,11544808700,cH,13953388,b2,6944822380,hf,644993712,dm,cw,cy,e9,d6,e7,dE,12],p [A,y,j,t,f,o,w,c,be,M,bX,e,ei,b,i,W,b6] [cT,f8,im,bw,ik,fW,494065664,bB,I,bu,bv,cc,bO,bF,cq,dE,4],p [A,J,j,t,eW,h,o,c,B,M,e,cn,b,i,bE,cC,b6] [eB,263809870,18617025060,d3,154985492,bA,19750812450,cW,da,d9,7570888170,124082268,dG,6739958470,5272322960,218096110,20],p [A,J,j,t,eX,h,o,c,B,M,e,cn,b,i,bE,cC,b6] [eB,oe,jI,d3,154985492,bA,18200957530,cW,da,d9,lE,124082268,dG,lk,5272322960,4867660870,20],p [A,J,j,t,eY,h,o,c,B,M,e,cn,b,i,bE,cC,b6] [eB,oe,jI,d3,77492746,bA,16651102610,cW,da,d9,lE,201575014,dG,lk,3722468040,5255124600,20],p [A,J,j,t,eZ,h,o,c,B,M,e,cn,b,i,bE,cC,b6] [-58239964835,70073289870,155229450260,14568958300,309970984,26000,227313318370,7236119800,12650798420,1245517780,31777784650,1768054976,112698659060,20975698550,65440488640,60954808930,260],p [A,J,j,t,f0,h,o,c,B,M,e,cn,b,i,bE,cC,b6] [-31359981065,34393622410,86923237660,7844823700,77492746,14000,124306992870,3896372200,6811968380,670663420,20449263870,1023561368,60683893340,14632755970,33806550880,34848553550,140],p [A,y,j,t,gP,h,f,o,w,c,B,M,e,b,i,W,b6] [cT,f8,im,bw,bO,I,ik,fW,3005675504,bB,bv,bu,cc,bF,cq,dE,4],p [A,y,j,t,dx,j8,h,o,c,B,M,e,b,i,W,cC,b6] [cT,1236641644,2847875180,bw,40105951,15707601,I,2331760196,bB,bv,bu,cc,bF,cq,872287540,971441656,4],p [A,y,j,t,cM,h,f,o,c,B,M,e,cn,b,i,cC,b6] [cT,992658144,lQ,bw,dS,I,1012624580,2575743696,bB,bv,bu,cc,dS,bF,cq,482671496,4],p [A,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,cC,b6] [g5,fj,jp,cH,dS,b2,o8,hf,dm,cw,cy,e9,d6,e7,jx,471277328,12],p [A,J,j,t,g,l,h,f,b3,c,B,M,cn,b,ql,q,b6] [cT,eo,jK,bw,1239883936,dz,I,1822640708,eo,bB,bv,bu,bO,bF,cD,837139280,4]]
@[reducible] def c12:List FQ.C:=[p [A,J,D,j,t,l,f,b3,c,be,M,bX,cn,b,W,q,b6] [cT,eo,434522624,jK,bw,dz,2257163332,eo,bB,I,bu,bv,bO,bF,cD,402616656,4],p [A,D,y,db,j,t,h,f,o,c,B,M,e,ej,b,i,b6] [cT,jD,lV,iB,ie,bw,I,i1,hH,bB,bv,bu,cc,bO,bF,cq,4],p [A,D,y,db,j,t,f,o,c,be,M,bX,e,ej,b,i,b6] [cT,jD,lV,iB,ie,bw,i1,hH,bB,I,bu,bv,cc,bO,bF,cq,4],p [A,j,t,eW,h,f,o,w,c,B,M,e,bU,b,i,bE,b6] [eB,21098670420,d3,217026626,bA,3194848300,20014622320,4791590410,cW,da,d9,iz,62041134,dG,iu,7133556980,20],p [A,D,j,t,dx,h,f,o,w,c,B,M,e,b,i,W,b6] [cT,f8,lQ,bw,bO,I,1570760100,fe,1207656048,bB,bv,bu,cc,bF,cq,dE,4],p [A,D,j,t,cM,h,f,o,w,c,B,M,e,bU,b,i,b6] [jj,jW,42703055580,lw,o5,4400,24534122860,lr,20819046048,jH,lp,ll,l6,dr,lb,jX,44],p [A,D,j,t,dP,h,f,o,w,c,B,M,e,b,i,W,b6] [g5,fj,jp,cH,dS,b2,o8,hf,4181103664,dm,cw,cy,e9,d6,e7,jx,12],p [A,D,j,t,gQ,h,f,o,w,c,B,M,e,b,i,W,b6] [g5,fj,11544808700,cH,13953388,b2,6944822380,hf,5297374704,dm,cw,cy,e9,d6,e7,dE,12],p [A,J,j,t,eX,qm,h,o,c,B,M,e,b,i,bE,bZ,b6] [eB,oe,jI,d3,154985492,124082268,bA,16435353360,cW,da,d9,lE,dG,lk,5272322960,1765604170,20],p [A,D,y,j,t,dx,h,f,o,c,B,M,e,b,i,W,b6] [cT,343137616,1207656048,lQ,bw,bO,I,1570760100,fe,bB,bv,bu,cc,bF,cq,dE,4],p [A,y,j,t,cM,h,f,o,w,c,B,M,e,bU,b,i,b6] [jj,jW,42703055580,lw,o5,4400,24534122860,lr,5434722304,jH,lp,ll,l6,dr,lb,jX,44],p [A,D,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,b6] [g5,471277328,4181103664,jp,cH,dS,b2,o8,hf,dm,cw,cy,e9,d6,e7,jx,12],p [A,y,j,t,eY,h,f,o,c,B,M,e,bU,b,i,cB,b6] [jj,jW,37268333276,lw,o5,4400,13664678252,lr,jH,lp,ll,l6,dr,lb,jX,5434722304,44],p [A,J,j,t,eZ,h,o,c,B,M,e,bU,b,i,bE,bZ,b6] [-111999932375,140196495830,293078004420,28017227500,868106504,50000,393362494080,13915615000,24328458500,2395226500,55670955170,1768054976,216728190500,34897712670,176168658240,70979348570,500],p [A,y,j,t,cM,h,f,o,c,B,M,e,bU,b,i,cB,b6] [jj,jW,37268333276,lw,o5,4400,13664678252,lr,jH,lp,ll,l6,dr,lb,jX,5434722304,44],p [A,J,j,t,f0,h,o,c,B,M,e,bU,b,i,bE,bZ,b6] [-58239964835,63873870190,161428869940,14568958300,217026626,26000,208541786840,7236119800,12650798420,1245517780,37977204330,1023561368,112698659060,27175118230,90565974480,39860823370,260],p [A,J,D,t,g,l,b3,c,be,M,bX,cl,bU,b,W,q,b6] [-4315179805,gT,14485878260,d3,8039230130,gy,4506685680,cW,bA,d9,da,32963498,229622513,dG,17875348570,1581767785,20],p [A,j,t,eW,h,f,o,w,c,B,M,e,bV,b,i,bE,b6] [eB,20271455300,d3,196346248,bA,1954025620,21669052560,3033758280,cW,da,d9,iz,82721512,dG,iu,iy,20],p [A,D,j,t,cM,h,f,o,w,c,B,M,e,bV,b,i,b6] [eB,iy,20171573700,d3,195347432,bA,13435155700,gT,10642898280,cW,da,d9,iz,83720328,dG,iu,20],p [A,J,j,t,eX,h,o,c,B,M,e,bV,b,i,bE,bZ,b6] [eB,oe,jI,d3,196346248,bA,16848960920,cW,da,d9,lE,82721512,dG,lk,iy,3833641970,20],p [A,y,j,t,cM,h,f,o,w,c,B,M,e,bV,b,i,b6] [eB,iy,20171573700,d3,195347432,bA,13435155700,gT,2888929960,cW,da,d9,iz,83720328,dG,iu,20],p [A,y,j,t,eY,h,f,o,w,c,B,M,e,bV,b,i,b6] [eB,iy,20171573700,d3,195347432,bA,13435155700,gT,2888929960,cW,da,d9,iz,83720328,dG,iu,20],p [A,J,j,t,eZ,h,o,c,B,M,e,bV,b,i,bE,bZ,b6] [-85119948605,105134892850,224153727340,21293092900,589038744,38000,315221601280,10575867400,18489628460,1820372140,43724369910,1768054976,164713424780,27936705610,147325398080,65967078750,380],p [A,J,j,t,f0,h,o,c,B,M,e,bV,b,i,bE,bZ,b6] [-22399986475,24566873150,62088026900,5603445500,73629843,10000,84735670220,2783123000,4865691700,479045300,14606617050,511780684,43345638100,10451968550,38769841600,18677344230,cr]]
@[reducible] def c13:List FQ.C:=[p [A,J,D,j,t,g,l,b3,c,be,M,bX,bV,b,W,q,b6] [cT,fe,2642443452,127366100,bw,1091649788,dz,fW,bB,I,bu,bv,bO,bF,3906948640,427237908,4],p [d0,dw,J,D,eV,j,t,h,f,o,w,c,bH,dh,cA,b,b6] [-893490027,fo,942487617,1044242357,277813044,5693664708,bw,I,7661968047,1080139423,2464484330,bB,bv,bu,fJ,bF,4],p [d0,J,D,j,t,h,f,o,c,bH,dh,cA,cl,ez,b,cB,b6] [qv,o0,oa,oy,cH,b2,ol,lg,dm,cw,cy,f4,fo,cD,d6,oQ,12],p [d0,J,D,t,g,l,h,b3,c,bH,dh,cl,b,W,eh,q,b6] [qq,jV,lq,l5,l7,f4,300,oB,83493690,jR,14371359,dS,jL,lJ,lP,lG,3],p [d0,y,j,t,h,f,o,w,c,bH,dh,e,ei,b,i,W,b6] [cT,f8,im,bw,I,ik,fW,494065664,bB,bv,bu,cc,bO,bF,cq,dE,4],p [d0,J,D,j,t,l,h,f,b3,c,bH,dh,cn,b,W,q,b6] [cT,eo,434522624,jK,bw,dz,I,2257163332,eo,bB,bv,bu,bO,bF,cD,402616656,4],p [d0,D,y,db,j,t,h,f,o,c,bH,dh,e,ej,b,i,b6] [cT,jD,lV,iB,ie,bw,I,i1,hH,bB,bv,bu,cc,bO,bF,cq,4],p [d0,J,D,t,g,l,h,b3,c,bH,dh,cl,bU,b,W,q,b6] [-4315179805,gT,14485878260,d3,8039230130,gy,bA,4506685680,cW,da,d9,32963498,229622513,dG,17875348570,1581767785,20],p [d0,J,D,j,t,g,l,h,b3,c,bH,dh,bV,b,W,q,b6] [cT,fe,2642443452,127366100,bw,1091649788,dz,I,fW,bB,bv,bu,bO,bF,3906948640,427237908,4],p [dw,J,D,j,t,h,fz,f,o,c,di,bH,d1,cA,b,cB,b6] [fo,1359207183,1044242357,2812460812,bw,I,277813044,2455186343,663419857,bB,bu,bv,893490027,fJ,bF,2881203896,4],p [J,D,j,t,h,f,o,c,di,bH,d1,cA,cl,ez,b,cB,b6] [o0,oa,oy,cH,b2,ol,lg,dm,cy,cw,2960792557,f4,fo,cD,d6,oQ,12],p [J,D,t,g,l,h,b3,c,di,bH,d1,cl,b,W,eh,q,b6] [jV,lq,l5,l7,f4,300,oB,83493690,14371359,jR,1393550138,dS,jL,lJ,lP,lG,3],p [y,j,t,h,f,o,w,c,di,bH,e,d1,ei,b,i,W,b6] [f8,im,bw,I,ik,fW,494065664,bB,bu,bv,cc,hk,bO,bF,cq,dE,4],p [J,D,j,t,l,h,f,b3,c,di,bH,d1,cn,b,W,q,b6] [eo,434522624,jK,bw,dz,I,2257163332,eo,bB,bu,bv,hk,bO,bF,cD,402616656,4],p [D,y,db,j,t,h,f,o,c,di,bH,e,d1,ej,b,i,b6] [jD,lV,iB,ie,bw,I,i1,hH,bB,bu,bv,cc,hk,bO,bF,cq,4],p [J,D,t,g,l,h,b3,c,di,bH,d1,cl,bU,b,W,q,b6] [gT,14485878260,d3,8039230130,gy,bA,4506685680,cW,d9,da,4315179805,32963498,229622513,dG,17875348570,1581767785,20],p [J,D,j,t,g,l,h,b3,c,di,bH,d1,bV,b,W,q,b6] [fe,2642443452,127366100,bw,1091649788,dz,I,fW,bB,bu,bv,hk,bO,bF,3906948640,427237908,4],p [fD,ja,z,y,bg,b0,g,l,d,r,be,co,bP,b,dy,q,b4] [4790453,48656917,2,1539605228,193492765,56034455,1373080944,fJ,cr,dS,1035583443,783469806,27831230,433456379,589977039,1373425849,1],p [fD,z,y,bg,b0,qn,l,d,r,be,bs,e,co,bP,b,q,b4] [bu,iA,oA,lM,bw,2031345,l1,I,cO,5715605876,bv,7064294,lX,bB,iG,5493703396,4],p [A,z,y,bg,b0,l,d,r,be,cj,bs,e,co,bP,b,q,b4] [fk,iA,oA,lM,bw,l1,I,cO,5715605876,bu,bv,7064294,lX,bB,iG,5493703396,4],p [A,bM,z,y,bg,b0,l,d,r,cj,bs,de,e,co,b,q,b4] [fk,hA,iA,oA,lM,bw,l1,I,cO,bu,bv,5715605876,7064294,lX,iG,5493703396,4],p [A,es,z,y,bg,b0,l,d,r,cj,bs,df,e,co,b,q,b4] [166362273,-17035492708,2359908180,1998291408,9359251884,cH,477364938,b2,334881312,cy,cw,bB,21192882,hF,2841568392,16481110188,12],p [A,z,U,bg,b0,l,d,r,cj,bs,e,gA,gB,co,b,q,b4] [fk,iA,oA,lM,bw,l1,I,cO,bu,bv,7064294,5604280956,bB,lX,iG,6159800532,4],p [hl,z,y,bg,g,l,d,b1,r,bs,qJ,iH,bP,b,dV,q,b4] [1795090600,iA,651968548,eo,3906386688,dz,I,bw,cO,bv,2031345,bu,bB,iG,lm,3698612796,4]]
@[reducible] def c14:List FQ.C:=[p [bh,oZ,cz,g,l,d,c,r,fZ,eQ,dH,b,bd,dy,bZ,rS,b4] [559187399,-337842939,783448804,423452761,fJ,cr,27831230,dS,56034455,48656917,4790453,433456381,1733098001,21000,589977045,589956045,1],p [bh,rT,z,l,d,f,c,r,bx,fZ,eQ,dH,g1,b,bt,q,b4] [jy,2940386457,ha,ed,bp,2027591394,eb,bO,1035582910,dZ,eg,ef,1368631478,hc,cc,2746851698,2],p [bh,oZ,q0,z,l,d,c,r,fZ,eQ,dH,b,bd,bt,q,bZ,b4] [559187399,fk,813604535,196659015,fJ,cr,27831230,dS,56034455,48656917,4790453,236797366,946461941,783469804,393297030,fq,1],p [bh,fs,z,g,l,d,c,r,rU,bx,fZ,eQ,dH,b,bt,q,b4] [jy,1892923882,ha,1571754979,ed,bp,eb,bO,1960257638,fk,dZ,eg,ef,hc,cc,786594060,2],p [A,dw,J,y,eV,j,t,h,f,o,w,c,B,M,cA,b,b7] [qB,eL,935437907,jr,lC,5710607276,gh,I,7688042249,1074234633,1432551339,fE,gd,gf,eH,gX,4],p [A,dw,J,y,eV,j,t,f,o,w,c,be,M,bX,cA,b,b7] [qB,eL,935437907,jr,lC,5710607276,gh,7688042249,1074234633,1432551339,fE,I,gf,gd,eH,gX,4],p [A,J,D,j,t,h,f,o,c,B,M,cA,cl,ez,b,cB,b7] [qw,lZ,ob,oz,cX,b2,oj,lf,dn,d7,d8,dj,eL,l4,dt,oR,12],p [A,J,D,j,t,f,o,c,be,M,bX,cA,cl,ez,b,cB,b7] [qw,lZ,ob,oz,cX,oj,lf,dn,b2,d8,d7,dj,eL,l4,dt,oR,12],p [A,J,D,t,g,l,h,b3,c,B,M,cl,b,W,eh,q,b7] [qz,gv,oP,cX,oC,fN,b2,lB,dn,d7,d8,gU,dt,jG,jO,jB,12],p [A,J,D,t,g,l,b3,c,be,M,bX,cl,b,W,eh,q,b7] [qz,gv,oP,cX,oC,fN,lB,dn,b2,d8,d7,gU,dt,jG,jO,jB,12],p [A,D,db,j,t,h,f,o,c,B,M,e,ei,b,i,bE,b7] [-1790572184,499124094,752728357,9926932382,452185824,800,4260426354,6273805303,262052320,381779048,42588496,i3,gU,3485164144,2789914084,2621417794,8],p [A,D,j,t,gP,h,f,o,w,c,B,M,e,b,i,W,b7] [dc,fT,h8,cb,bz,bp,hY,fK,2287174842,cd,ce,ca,cQ,ci,cY,e4,2],p [A,y,j,t,dx,h,f,o,c,B,M,e,b,i,W,bZ,b7] [dc,fT,1742136194,cb,bz,bp,799247774,837002808,cd,ce,ca,cQ,ci,cY,e4,166902250,2],p [A,y,db,j,t,cM,h,f,o,w,c,B,M,e,b,i,b7] [dc,fT,fi,hR,cb,bz,bp,hL,io,670068560,cd,ce,ca,cQ,ci,cY,2],p [A,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,bZ,b7] [jc,4680812832,jq,cX,bz,b2,o9,5579997388,dn,d7,d8,fL,dt,eI,g9,443432960,12],p [A,y,j,t,gQ,h,f,o,w,c,B,M,e,b,i,W,b7] [-5371716552,9361625664,23137556488,1356557472,bz,2400,14054817608,12046860696,1345056240,786156960,1145337144,127765488,9371313588,10455492432,8369742252,g9,24],p [A,y,j,t,f,o,w,c,be,M,bX,e,ei,b,i,W,b7] [dc,fT,h8,cb,hY,fK,251583155,cd,bp,ca,ce,cQ,bz,ci,cY,e4,2],p [A,J,j,t,eW,h,o,c,B,M,e,cn,b,i,bE,cC,b7] [qC,609542850,37116137400,ls,h9,4000,39514366390,jM,lc,lo,15009313130,h3,l9,13340027570,10591257420,571244875,40],p [A,J,j,t,eX,h,o,c,B,M,e,cn,b,i,bE,cC,b7] [qC,9831781020,24819819840,ls,h9,4000,36440287000,jM,lc,lo,5787074960,h3,l9,4117789400,10591257420,9793483045,40],p [A,J,j,t,eY,h,o,c,B,M,e,cn,b,i,bE,cC,b7] [-17905721840,19663562040,49639639680,4521858240,h9,8000,66732415220,2620523200,3817790480,425884960,11574149920,808553141,34851641440,8235578800,15034356060,21124005785,80],p [A,J,j,t,eZ,h,o,c,B,M,e,cn,b,i,bE,cC,b7] [-58193595980,70054735410,155180670180,14696039280,h9,26000,227639627330,8516700400,12407819060,1384126120,31467828460,1782425876,113267834680,20617472320,65769093840,61352080250,260],p [A,J,j,t,f0,h,o,c,B,M,e,cn,b,i,bE,cC,b7] [-125340052880,137644934280,347477477760,31653007680,h9,56000,497867700440,18343662400,26724533360,2981194720,81019049440,4122832292,243961490080,57649051600,135981286320,140182842020,560],p [A,y,j,t,gP,h,f,o,w,c,B,M,e,b,i,W,b7] [dc,fT,h8,cb,bz,bp,hY,fK,1507039370,cd,ce,ca,cQ,ci,cY,e4,2],p [A,y,j,t,dx,j8,h,o,c,B,M,e,b,i,W,cC,b7] [-22382152300,31014295860,71121854220,5652322800,995327463,399623887,10000,58187730640,3275654000,4772238100,532356200,39047139950,43564551800,34873926050,21941991240,24330067980,cr]]
@[reducible] def c15:List FQ.C:=[p [A,y,j,t,cM,h,f,o,c,B,M,e,cn,b,i,cC,b7] [-895286092,1002290404,3484272388,gh,bz,I,1040515008,2565790656,fE,gd,gf,e1,bz,gX,1394957042,473299635,4],p [A,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,cC,b7] [jc,4680812832,jq,cX,bz,b2,o9,gv,dn,d7,d8,fL,dt,eI,g9,443432960,12],p [A,J,j,t,g,l,h,f,b3,c,B,M,cn,b,ql,q,b7] [dc,e1,ow,cb,614815878,eM,bp,910961338,e1,cd,ce,ca,bz,ci,dU,418453407,2],p [A,J,D,j,t,l,f,b3,c,be,M,bX,cn,b,W,q,b7] [dc,e1,222154932,ow,cb,eM,1133116270,e1,cd,bp,ca,ce,bz,ci,dU,196298475,2],p [A,D,y,db,j,t,h,f,o,c,B,M,e,ej,b,i,b7] [dc,op,ld,fi,hR,cb,bp,hL,io,cd,ce,ca,cQ,bz,ci,cY,2],p [A,D,y,db,j,t,f,o,c,be,M,bX,e,ej,b,i,b7] [dc,op,ld,fi,hR,cb,hL,io,cd,bp,ca,ce,cQ,bz,ci,cY,2],p [A,j,t,eW,h,f,o,w,c,B,M,e,bU,b,i,bE,b7] [-17905721840,84255178840,4521858240,865388479,8000,12596184660,80247818480,18937095635,2620523200,3817790480,425884960,31237711960,h3,34851641440,27899140840,28699692870,80],p [A,D,j,t,dx,h,f,o,w,c,B,M,e,b,i,W,b7] [dc,fT,1742136194,cb,bz,bp,799247774,hB,613233222,cd,ce,ca,cQ,ci,cY,e4,2],p [A,D,j,t,cM,h,f,o,w,c,B,M,e,bU,b,i,b7] [jg,oG,21395420294,jJ,hT,2200,12418599024,jv,10511934087,oE,js,jC,oN,cZ,oU,oF,22],p [A,D,j,t,dP,h,f,o,w,c,B,M,e,b,i,W,b7] [jc,4680812832,jq,cX,bz,b2,o9,gv,4237379872,dn,d7,d8,fL,dt,eI,g9,12],p [A,D,j,t,gQ,h,f,o,w,c,B,M,e,b,i,W,b7] [-5371716552,9361625664,23137556488,1356557472,bz,2400,14054817608,12046860696,10706681904,786156960,1145337144,127765488,9371313588,10455492432,8369742252,g9,24],p [A,J,j,t,eX,qm,h,o,c,B,M,e,b,i,bE,bZ,b7] [qC,9831781020,24819819840,ls,h9,h3,4000,32911118980,jM,lc,lo,5787074960,l9,4117789400,10591257420,3529168020,40],p [A,D,y,j,t,dx,h,f,o,c,B,M,e,b,i,W,b7] [dc,166902250,613233222,1742136194,cb,bz,bp,799247774,hB,cd,ce,ca,cQ,ci,cY,e4,2],p [A,y,j,t,cM,h,f,o,w,c,B,M,e,bU,b,i,b7] [jg,oG,21395420294,jJ,hT,2200,12418599024,jv,2767414705,oE,js,jC,oN,cZ,oU,oF,22],p [A,D,y,j,t,dP,h,f,o,c,B,M,e,b,i,W,b7] [jc,443432960,4237379872,jq,cX,bz,b2,o9,gv,dn,d7,d8,fL,dt,eI,g9,12],p [A,y,j,t,eY,h,f,o,c,B,M,e,bU,b,i,cB,b7] [jg,oG,18628005589,jJ,hT,2200,6883769614,jv,oE,js,jC,oN,cZ,oU,oF,2767414705,22],p [A,J,j,t,eZ,h,o,c,B,M,e,bU,b,i,bE,bZ,b7] [-111910761500,140205032330,292939978420,28261614000,865388479,50000,393822973080,16378270000,23861190500,2661781000,55030667420,1782425876,217822759000,34164597920,177209609240,71367477570,500],p [A,y,j,t,cM,h,f,o,c,B,M,e,bU,b,i,cB,b7] [jg,oG,18628005589,jJ,hT,2200,6883769614,jv,oE,js,jC,oN,cZ,oU,oF,2767414705,22],p [A,J,j,t,f0,h,o,c,B,M,e,bU,b,i,bE,bZ,b7] [-232774383920,255626306520,645315315840,58784157120,865388479,104000,835074932020,34066801600,49631276240,5536504480,150463948960,4122832292,453071338720,107062524400,364442122520,160213636660,1040],p [A,J,D,t,g,l,b3,c,be,M,bX,cl,bU,b,W,q,b7] [-64697527070,qG,qH,16956968400,qE,12519641700,66888677700,9826962000,30000,1597068600,14316714300,489785966,3450175101,qF,qI,23013328565,300],p [A,j,t,eW,h,f,o,w,c,B,M,e,bV,b,i,bE,b7] [-13429291380,60685658120,3391393680,oq,cF,5688549480,65197315880,8878153955,1965392400,2863342860,319413720,23428283970,h3,26138731080,20924355630,23404064160,60],p [A,D,j,t,cM,h,f,o,w,c,B,M,e,bV,b,i,b7] [qx,7801354720,20211264640,jA,195293189,bA,13572283140,10039050580,10735671675,ox,oT,jt,ec,cZ,oO,6974785210,20],p [A,J,j,t,eX,h,o,c,B,M,e,bV,b,i,bE,bZ,b7] [-13429291380,14747671530,37229729760,3391393680,oq,cF,50619541475,1965392400,2863342860,319413720,8680612440,h3,26138731080,6176684100,23404064160,11558067055,60],p [A,y,j,t,cM,h,f,o,w,c,B,M,e,bV,b,i,b7] [qx,7801354720,20211264640,jA,195293189,bA,13572283140,10039050580,2934316955,ox,oT,jt,ec,cZ,oO,6974785210,20]]
@[reducible] def c16:List FQ.C:=[p [A,y,j,t,eY,h,f,o,w,c,B,M,e,bV,b,i,b7] [qx,7801354720,20211264640,jA,195293189,bA,13572283140,10039050580,2934316955,ox,oT,jt,ec,cZ,oO,6974785210,20],p [A,J,j,t,eZ,h,o,c,B,M,e,bV,b,i,bE,bZ,b7] [-85052178740,105129883870,224060324300,21478826640,oq,38000,315703777600,12447485200,18134504780,2022953560,43249247940,1782425876,165545296840,27391035120,148225739680,66359778910,380],p [A,J,j,t,f0,h,o,c,B,M,e,bV,b,i,bE,bZ,b7] [-179057218400,196635620400,496396396800,45218582400,oq,80000,678836541060,26205232000,38177904800,4258849600,115741499200,4122832292,348516414400,82355788000,312054188800,150198239340,800],p [A,J,D,j,t,g,l,b3,c,be,M,bX,bV,b,W,q,b7] [dc,hB,1320960822,68194574,cb,540825350,eM,fK,cd,bp,ca,ce,bz,ci,1952931890,213453665,2],p [d0,dw,J,D,eV,j,t,h,f,o,w,c,bH,dh,cA,b,b7] [qB,eL,935437907,jr,lC,5710607276,gh,I,7688042249,1074234633,2480298730,fE,gd,gf,eH,gX,4],p [d0,J,D,j,t,h,f,o,c,bH,dh,cA,cl,ez,b,cB,b7] [qw,lZ,ob,oz,cX,b2,oj,lf,dn,d7,d8,dj,eL,l4,dt,oR,12],p [d0,J,D,t,g,l,h,b3,c,bH,dh,cl,b,W,eh,q,b7] [qz,gv,oP,cX,oC,fN,b2,lB,dn,d7,d8,gU,dt,jG,jO,jB,12],p [d0,y,j,t,h,f,o,w,c,bH,dh,e,ei,b,i,W,b7] [dc,fT,h8,cb,bp,hY,fK,251583155,cd,ce,ca,cQ,bz,ci,cY,e4,2],p [d0,J,D,j,t,l,h,f,b3,c,bH,dh,cn,b,W,q,b7] [dc,e1,222154932,ow,cb,eM,bp,1133116270,e1,cd,ce,ca,bz,ci,dU,196298475,2],p [d0,D,y,db,j,t,h,f,o,c,bH,dh,e,ej,b,i,b7] [dc,op,ld,fi,hR,cb,bp,hL,io,cd,ce,ca,cQ,bz,ci,cY,2],p [d0,J,D,t,g,l,h,b3,c,bH,dh,cl,bU,b,W,q,b7] [-64697527070,qG,qH,16956968400,qE,12519641700,30000,66888677700,9826962000,14316714300,1597068600,489785966,3450175101,qF,qI,23013328565,300],p [d0,J,D,j,t,g,l,h,b3,c,bH,dh,bV,b,W,q,b7] [dc,hB,1320960822,68194574,cb,540825350,eM,bp,fK,cd,ce,ca,bz,ci,1952931890,213453665,2],p [dw,J,D,j,t,h,fz,f,o,c,di,bH,d1,cA,b,cB,b7] [eL,1353224903,jr,2812521550,gh,I,lC,2448920125,656447637,fE,gf,gd,894354880,eH,gX,2898085726,4],p [J,D,j,t,h,f,o,c,di,bH,d1,cA,cl,ez,b,cB,b7] [lZ,ob,oz,cX,b2,oj,lf,dn,d8,d7,2962520516,dj,eL,l4,dt,oR,12],p [J,D,t,g,l,h,b3,c,di,bH,d1,cl,b,W,eh,q,b7] [gv,oP,cX,oC,fN,b2,lB,dn,d8,d7,5578052837,gU,dt,jG,jO,jB,12],p [y,j,t,h,f,o,w,c,di,bH,e,d1,ei,b,i,W,b7] [fT,h8,cb,bp,hY,fK,251583155,cd,ca,ce,cQ,gq,bz,ci,cY,e4,2],p [J,D,j,t,l,h,f,b3,c,di,bH,d1,cn,b,W,q,b7] [e1,222154932,ow,cb,eM,bp,1133116270,e1,cd,ca,ce,gq,bz,ci,dU,196298475,2],p [D,y,db,j,t,h,f,o,c,di,bH,e,d1,ej,b,i,b7] [op,ld,fi,hR,cb,bp,hL,io,cd,ca,ce,cQ,gq,bz,ci,cY,2],p [J,D,t,g,l,h,b3,c,di,bH,d1,cl,bU,b,W,q,b7] [qG,qH,16956968400,qE,12519641700,30000,66888677700,9826962000,1597068600,14316714300,64697527070,489785966,3450175101,qF,qI,23013328565,300],p [J,D,j,t,g,l,h,b3,c,di,bH,d1,bV,b,W,q,b7] [hB,1320960822,68194574,cb,540825350,eM,bp,fK,cd,ca,ce,gq,bz,ci,1952931890,213453665,2],p [fD,ja,z,y,U,bg,b0,g,l,d,r,be,co,bP,b,dy,b5] [fP,fM,7,170705396,1373009626,188864993,fQ,1377069459,eH,cr,bz,1034308891,780942806,fh,435645511,592077806,1],p [fD,z,U,b0,qn,g,d,w,r,be,bs,e,co,bP,b,cf,b5] [cU,el,fR,cV,9704617,ij,bL,h4,dl,8574164570,cP,e3,eJ,ds,gc,eI,6],p [A,z,U,b0,g,d,w,r,be,cj,bs,e,co,bP,b,cf,b5] [ee,el,fR,cV,ij,bL,h4,dl,8574164570,cU,cP,e3,eJ,ds,gc,eI,6],p [A,bM,z,U,b0,g,d,w,r,cj,bs,de,e,co,b,cf,b5] [ee,qt,el,fR,cV,ij,bL,h4,dl,cU,cP,8574164570,e3,eJ,gc,eI,6]]
@[reducible] def c17:List FQ.C:=[p [A,es,z,U,b0,g,d,w,r,cj,bs,df,e,co,b,cf,b5] [ee,-8508651490,el,fR,cV,ij,bL,h4,dl,cU,cP,cd,e3,eJ,gc,eI,6],p [A,z,U,b0,g,d,w,r,cj,bs,e,gA,gB,co,b,cf,b5] [ee,el,fR,cV,ij,bL,h4,dl,cU,cP,e3,8377625330,ds,eJ,gc,eI,6],p [z,U,bf,d,b1,w,r,be,bs,qJ,e,iH,bP,b,dV,cf,b5] [el,fR,10528796712,bL,cV,h4,dl,2704352122,cP,9704617,e3,cU,ds,11958514166,eJ,eI,6],p [bh,z,U,g,l,d,b3,w,c,r,g2,bx,fZ,eQ,dH,b,b5] [1680999783,fO,h6,h2,dj,300,3526984051,gV,fX,cZ,2934906224,ee,eC,f6,fa,fU,3],p [hn,bh,z,U,b0,g,l,d,w,c,r,eP,bH,tx,b,bt,b5] [ee,3361999566,el,fR,cV,10528796712,e3,bL,8449012562,ds,dl,cP,cU,eJ,gc,fL,6],p [hn,bh,tB,z,bg,b0,g,d,w,c,r,q1,ho,eP,bH,b,b5] [ee,3361999566,eJ,el,fR,cV,4869939070,bL,8238057756,ds,dl,973200848,e3,cP,cU,gc,6],p [fv,bh,U,b0,g,l,d,w,c,r,bX,dg,r1,b,bt,tD,b5] [-84326388,560333261,l8,fQ,2938955106,eH,cr,1013450209,fh,bz,fP,fM,1373020626,ii,cQ,592077827,1],p [fv,bh,tE,z,U,b0,bf,l,d,f,w,c,r,bX,dg,bt,b5] [517857537,1120666522,2934906224,1373020626,835020716,cb,501729590,eM,bp,2861943134,1910998536,cd,il,ca,ce,e1,2],p [bb,rk,y,j,b9,h,f,w,c,r,bc,bi,e,ez,b,i,b8] [-3322830601,bW,61618734560,17365347884,bn,I,89441949192,13378630852,bm,cp,bo,bl,bW,bW,br,cs,4],p [bb,J,D,b9,g,l,h,b3,c,bc,bi,cl,b,W,eh,q,b8] [qu,2790706344,4779809016,e5,554882958,ff,bL,jz,eE,er,em,bR,gk,6253634316,iv,361185340,6],p [bb,D,db,j,b9,h,f,o,c,bc,bi,e,ei,b,i,bE,b8] [-1812175450,504984418,895309223,9885192522,400404544,800,4235319270,6406869461,347942600,88782400,240006520,eG,cp,3678221704,i0,2903162406,8],p [bb,D,j,b9,gP,h,f,o,w,c,bc,bi,e,b,i,W,b8] [ch,fG,he,bn,bR,I,oi,ix,4850114336,bm,bo,bl,bW,br,cs,cm,4],p [bb,y,j,b9,dx,h,f,o,c,bc,bi,e,b,i,W,bZ,b8] [ch,fG,i8,bn,bR,I,2022227404,1668879940,bm,bo,bl,bW,br,cs,cm,191590956,4],p [bb,y,db,j,b9,cM,h,f,o,w,c,bc,bi,e,b,i,b8] [ch,fG,oL,o2,bn,bR,I,lN,jn,1477224984,bm,bo,bl,bW,br,cs,4],p [bb,y,j,b9,dP,h,f,o,c,bc,bi,e,b,i,W,bZ,b8] [g6,hb,hD,bK,d5,b2,os,5562911800,bQ,bI,bJ,dD,cv,ep,f3,18500888,12],p [bb,y,j,b9,gQ,h,f,o,w,c,bc,bi,e,b,i,W,b8] [qy,10224440472,23901993304,jF,d5,2400,16583540264,11162825376,2188086144,1043827800,lz,720019560,hj,11034665112,hh,f3,24],p [bb,J,j,b9,g,l,h,o,b3,c,bc,bi,cn,b,bE,cC,b8] [ch,2066010924,jP,bn,1077286488,d4,I,4244635812,1159006992,bm,bo,bl,bR,br,fF,1741347902,4],p [bb,y,j,b9,gP,h,f,o,w,c,bc,bi,e,b,i,W,b8] [ch,fG,he,bn,bR,I,oi,ix,3146040924,bm,bo,bl,bW,br,cs,cm,4],p [bb,y,j,b9,dx,j8,h,o,c,bc,bi,e,b,i,W,cC,b8] [-22652193125,32490698280,70098165060,5005056800,885123099,505556851,10000,56622909420,4349282500,1109780000,3000081500,37162685700,45977771300,33276432100,24017936520,25012047940,cr],p [bb,y,j,b9,cM,h,f,o,c,bc,bi,e,cn,b,i,cC,b8] [ch,1147801432,i8,bn,d5,I,1465955424,2416742876,bm,bo,bl,bW,d5,br,cs,330658951,4],p [bb,y,j,b9,dP,h,f,o,c,bc,bi,e,b,i,W,cC,b8] [g6,hb,hD,bK,d5,b2,os,om,bQ,bI,bJ,dD,cv,ep,f3,18500888,12],p [bb,J,j,b9,g,l,h,f,b3,c,bc,bi,cn,b,ql,q,b8] [ch,eG,jP,bn,1077286488,d4,I,1814007864,eG,bm,bo,bl,bR,br,fF,834343970,4],p [bb,D,y,db,j,b9,h,f,o,c,bc,bi,e,ej,b,i,b8] [ch,1025998926,678074486,oL,o2,bn,I,lN,jn,bm,bo,bl,bW,bR,br,cs,4],p [bb,j,b9,eW,h,f,o,w,c,bc,bi,e,bU,b,i,bE,b8] [-9060877250,41162033360,2002022720,412796801,4000,4993319340,41560737600,7787004705,1739713000,443912000,1200032600,hO,143475179,18391108520,13310572840,15605982330,40]]
@[reducible] def c18:List FQ.C:=[p [bb,y,j,b9,cM,h,f,o,w,c,bc,bi,e,bU,b,i,b8] [ch,1552362872,4017379004,bn,40456144,I,2679639744,dQ,642817014,bm,bo,bl,bW,15171054,br,cs,4],p [bb,j,b9,eX,qm,h,o,c,bc,bi,e,b,i,bE,bd,bZ,b8] [jf,12325080660,cN,134660811,143475179,bA,16776623080,cR,cE,cG,hg,iF,iq,5650863480,9887244360,6696961940,20],p [bb,D,j,b9,dx,j8,h,o,c,bc,bi,e,b,i,W,bd,b8] [qp,17998688900,39067438900,i2,456287356,378120614,cF,35469475720,2609569500,ir,gY,22297611420,27586662780,19965859260,15906491980,7478650340,60],p [bb,D,j,b9,cM,h,o,c,bc,bi,e,bU,b,i,bd,cB,b8] [ch,1552362872,1822199118,bn,40456144,I,dQ,bm,bo,bl,bW,15171054,br,cs,1710720028,2195179886,4],p [bb,D,j,b9,dP,h,o,c,bc,bi,e,b,i,W,bd,cB,b8] [g6,hb,5744733344,bK,d5,b2,om,bQ,bI,bJ,dD,cv,ep,f3,4120756484,5093719348,12],p [bb,D,j,b9,eY,h,o,c,bc,bi,e,bU,b,i,bd,cB,b8] [ch,1552362872,1822199118,bn,40456144,I,dQ,bm,bo,bl,bW,15171054,br,cs,1710720028,2195179886,4],p [bb,j,b9,eZ,h,o,c,bc,bi,e,bU,b,i,bE,bd,bZ,b8] [-113260965625,291615144460,25025284000,825593602,50000,401160450290,21746412500,5548900000,15000407500,185813428500,1999838138,229888856500,166382160500,193010795120,280204853080,217420001950,500],p [bb,D,j,b9,dx,h,o,c,bc,bi,e,b,i,W,bd,cB,b8] [ch,fG,2100335108,bn,bR,I,dQ,bm,bo,bl,bW,br,cs,cm,1002737508,1512482456,4],p [bb,j,b9,f0,h,o,c,bc,bi,e,bU,b,i,bE,bd,bZ,b8] [-117791404250,320452097160,26026295360,412796801,52000,424802329440,22616269000,5770856000,15600423800,193245965640,2277974128,239084410760,173037446920,198749802280,257068353360,214558491600,520],p [bb,D,y,j,b9,dP,h,f,o,c,bc,bi,e,b,i,W,b8] [g6,18500888,5093719348,hD,bK,d5,b2,os,om,bQ,bI,bJ,dD,cv,ep,f3,12],p [bb,wi,fs,wj,b9,g,l,h,fu,c,wk,bc,bi,bU,b,bt,b8] [ch,4450175840,fm,5195088470,bn,2465016132,d4,I,837358276,bm,9923464300,bo,bl,bR,br,eG,4],p [bb,J,b9,eW,g,l,h,o,b3,w,c,bc,bi,b,W,hu,b8] [ch,4010012548,bn,bR,4133832072,d4,I,2575819872,5047010240,1318147988,bm,bo,bl,br,cm,he,4],p [bb,J,cz,b9,eX,l,h,o,b3,w,c,bc,bi,b,W,hu,b8] [ch,3453740568,1908744152,bn,bR,d4,I,110803740,5843210432,1558076200,bm,bo,bl,br,cm,i8,4],p [bb,J,b9,eY,g,l,h,fz,o,b3,w,c,bc,bi,b,hu,b8] [ch,3453740568,bn,bR,2465016132,d4,I,fF,907003932,3934466280,761876008,bm,bo,bl,br,he,4],p [bb,J,cz,b9,eZ,l,h,o,b3,w,c,bc,bi,b,W,hu,b8] [g6,10361221704,5726232456,bK,d5,e8,b2,332411220,17529631296,5230500580,bQ,bI,bJ,cv,f3,hD,12],p [bb,J,cz,b9,f0,l,h,o,b3,w,c,bc,bi,b,W,hu,b8] [qy,lj,13677552832,jF,d5,932700864,2400,664822440,37284350512,12686089080,1043827800,lz,720019560,11034665112,f3,23901993304,24],p [bb,j,b9,eW,h,f,o,w,c,bc,bi,e,bV,b,i,bE,b8] [qp,58873546460,i2,547457612,cF,3185723640,68080113560,5582811950,2609569500,ir,gY,22297611420,286950358,27586662780,19965859260,25561101180,60],p [bb,D,j,b9,dx,h,f,o,w,c,bc,bi,e,b,i,W,b8] [ch,fG,i8,bn,bR,I,2022227404,dQ,1512482456,bm,bo,bl,bW,br,cs,cm,4],p [bb,D,j,b9,cM,h,f,o,w,c,bc,bi,e,bV,b,i,b8] [jf,8520367060,20845447720,cN,194695193,bA,15673856820,9302354480,12151656115,cR,cE,cG,hg,83440797,iF,iq,20],p [bb,D,j,b9,dP,h,f,o,w,c,bc,bi,e,b,i,W,b8] [g6,hb,hD,bK,d5,b2,os,om,5093719348,bQ,bI,bJ,dD,cv,ep,f3,12],p [bb,D,j,b9,gQ,h,f,o,w,c,bc,bi,e,b,i,W,b8] [qy,10224440472,23901993304,jF,d5,2400,16583540264,11162825376,12412526616,1043827800,lz,720019560,hj,11034665112,hh,f3,24],p [bb,J,j,b9,eX,h,o,c,bc,bi,e,bV,b,i,bE,bZ,b8] [qp,14830866540,36975241980,i2,547457612,cF,51764621030,2609569500,ir,gY,7466744880,286950358,27586662780,5134992720,25561101180,12433778230,60],p [bb,D,y,j,b9,dx,h,f,o,c,bc,bi,e,b,i,W,b8] [ch,191590956,1512482456,i8,bn,bR,I,2022227404,dQ,bm,bo,bl,bW,br,cs,cm,4],p [bb,y,j,b9,cM,h,f,o,w,c,bc,bi,e,bV,b,i,b8] [jf,8520367060,20845447720,cN,194695193,bA,15673856820,9302354480,3631289055,cR,cE,cG,hg,83440797,iF,iq,20]]
@[reducible] def c19:List FQ.C:=[p [bb,D,j,b9,eY,h,f,o,w,c,bc,bi,e,bV,b,i,b8] [jf,8520367060,20845447720,cN,194695193,bA,15673856820,9302354480,12151656115,cR,cE,cG,hg,83440797,iF,iq,20],p [bb,J,j,b9,eZ,h,o,c,bc,bi,e,bV,b,i,bE,bZ,b8] [-86078333875,104877973660,223227380300,19019215840,547457612,38000,323280453090,16527273500,4217164000,11400309700,36340232000,1999838138,174715530940,21572468320,161886974140,72360256650,380],p [bb,J,j,b9,f0,h,o,c,bc,bi,e,bV,b,i,bE,bZ,b8] [-45304386250,49436221800,123250806600,10010113600,136864403,20000,173461166120,8698565000,2219560000,6000163000,24889149600,1138987064,91955542600,17116642400,85203670600,40533498080,bp],p [bb,J,eV,j,b9,h,f,o,w,c,bc,bi,cA,wl,b,wm,b8] [-851933864,192697459,278135990,5070784728,g7,bp,7351359796,181266009,2805005947,fV,gg,gu,bR,144783720,iE,483016046,2],p [bb,dw,J,wn,j,cz,b9,h,fz,f,c,bc,bi,cA,b,bZ,b8] [-141561805,36195930,365525051,1200202430,1650161612,561144646,g7,bp,133352270,577632758,fV,gg,gu,19431268,iE,26428651,2],p [bb,dw,J,y,j,b9,h,fz,f,o,b3,c,bc,bi,wo,b,b8] [ji,cp,1526643708,2482854184,gn,bn,I,cp,6299313176,1001353564,391172848,bm,bo,bl,d4,br,4],p [bb,rk,y,j,b9,f,w,c,r,bN,bi,dX,e,ez,b,i,b8] [-3322830601,bW,61618734560,17365347884,bn,89441949192,13378630852,bm,cp,I,bl,bo,bW,bW,br,cs,4],p [bb,J,D,b9,g,l,b3,c,bN,bi,dX,cl,b,W,eh,q,b8] [qu,2790706344,4779809016,e5,554882958,ff,jz,eE,bL,em,er,bR,gk,6253634316,iv,361185340,6],p [bb,y,j,b9,f,o,w,c,bN,bi,dX,e,ei,b,i,W,b8] [ch,fG,he,bn,oi,ix,642817014,bm,I,bl,bo,bW,bR,br,cs,cm,4],p [bb,J,D,j,b9,l,f,b3,c,bN,bi,dX,cn,b,W,q,b8] [ch,eG,591529452,jP,bn,d4,2405537316,eG,bm,I,bl,bo,bR,br,fF,242814518,4],p [bb,D,y,db,j,b9,f,o,c,bN,bi,dX,e,ej,b,i,b8] [ch,1025998926,678074486,oL,o2,bn,lN,jn,bm,I,bl,bo,bW,bR,br,cs,4],p [bb,J,D,cz,b9,g,l,b3,c,bN,bi,dX,cl,bU,b,W,b8] [-131726367370,266918069305,502286031790,12152565095,30030340800,280282129475,23317521600,100036475305,26095695000,60000,18000489000,6658680000,837358276,iv,275866627800,554483008740,bL],p [bb,J,D,j,cz,b9,g,l,b3,c,bN,bi,dX,bV,b,W,b8] [ch,1648838939,3059431890,275185684,211631957,bn,1143726521,d4,536294979,bm,I,bl,bo,bR,br,3893903860,4],p [bb,dw,J,y,eV,j,b9,f,o,w,c,bN,bi,dX,cA,b,b8] [-883224825,iw,892137938,1278115568,lA,5700728084,bn,7823071016,1014058758,1386346102,bm,I,bl,bo,go,br,4],p [fA,J,D,y,b9,h,f,c,dM,g4,e,rl,b,i,W,eh,b8] [qu,jz,7087946286,1420274018,e5,bL,390779408,eE,er,em,1441633926,bR,gk,2543511462,iv,iv,6],p [fA,y,j,b9,h,f,o,w,c,dM,g4,e,ei,b,i,W,b8] [ch,fG,he,bn,I,oi,ix,642817014,bm,bo,bl,bW,bR,br,cs,cm,4],p [fA,J,D,j,b9,l,h,f,b3,c,dM,g4,cn,b,W,q,b8] [ch,eG,591529452,jP,bn,d4,I,2405537316,eG,bm,bo,bl,bR,br,fF,242814518,4],p [fA,D,y,db,j,b9,h,f,o,c,dM,g4,e,ej,b,i,b8] [ch,1025998926,678074486,oL,o2,bn,I,lN,jn,bm,bo,bl,bW,bR,br,cs,4],p [fA,J,D,b9,g,l,h,b3,c,dM,g4,rl,bU,b,W,q,b8] [-65863183685,126974943060,264111199080,15015170400,126947236844,1610461488,30000,25949622264,13047847500,3329340000,9000244500,418679138,3544021143,137933313900,283521691440,1685586645,300],p [fA,J,D,j,b9,g,l,h,b3,c,dM,g4,bV,b,W,q,b8] [ch,dQ,2636167976,275185684,bn,932094564,d4,I,ix,bm,bo,bl,bR,br,3893903860,423263914,4],p [fA,dw,J,y,eV,j,b9,h,f,o,w,c,dM,g4,cA,b,b8] [-883224825,iw,892137938,1278115568,lA,5700728084,bn,I,7823071016,1014058758,1386346102,bm,bo,bl,go,br,4],p [dw,J,D,j,b9,h,fz,f,o,c,rm,dM,qa,cA,b,cB,b8] [iw,1292194748,1278115568,2636209604,bn,I,lA,2227443136,614001948,bm,bl,bo,883224825,go,br,3064518480,4],p [J,D,eV,j,b9,l,h,f,o,w,c,rm,dM,qa,cl,b,b8] [1956298374,10118668056,fF,14176084572,bK,e8,b2,23329806480,287482434,10387649602,bQ,bJ,bI,2161991195,cp,cv,12],p [dY,ey,gJ,U,bq,d,bN,e,ww,fB,co,cL,iW,b,i,q,V] [90002445,33293400,d5,5180610852,150151704,300,373108663,1281762165,42206752,3544021143,926500700,130478475,365555498,1379333139,1832700933,5906677355,3]]
@[reducible] def c20:List FQ.C:=[p [dY,ey,gJ,U,bq,d,bN,e,qb,co,cL,iW,b,i,q,wx,V] [bJ,bI,cp,lj,bK,b2,29844603796,5127048660,3375194135,17882087372,bQ,1462221992,cv,7330803732,23626709420,14176084572,12],p [wz,dY,ey,y,bq,d,bN,e,qb,fB,co,cL,iW,b,i,q,V] [d5,gl,g8,1726870284,gs,cr,4110985411,371626857,32287081,625068401,2302141495,gp,1558887781,gr,332764321,1679058116,1],p [dY,z,U,bg,bq,qn,l,d,r,bN,cu,e,co,cL,b,q,V] [bJ,fI,hQ,iD,bK,879339773,i7,b2,dd,16919065396,bI,hC,ek,bQ,gm,3457834056,12],p [bb,z,U,bg,bq,l,d,r,bN,dN,cu,e,co,cL,b,q,V] [gZ,fI,hQ,iD,bK,i7,b2,dd,16919065396,bJ,bI,hC,ek,bQ,gm,3457834056,12],p [bb,bM,z,y,bg,bq,l,d,r,dN,cu,fC,e,co,b,q,V] [gZ,jh,fI,hQ,iD,bK,i7,b2,dd,bJ,bI,16919065396,hC,ek,gm,e0,12],p [bb,gK,z,y,bg,bq,l,d,r,dN,cu,df,e,co,b,q,V] [gZ,-16745094096,fI,hQ,iD,bK,i7,b2,dd,bJ,bI,bm,hC,ek,gm,e0,12],p [bb,z,U,bg,bq,l,d,r,dN,cu,e,iX,iY,co,b,q,V] [gZ,fI,hQ,iD,bK,i7,b2,dd,bJ,bI,hC,16397151496,bQ,ek,gm,3457834056,12],p [iZ,z,U,bg,g,d,b1,r,bN,cu,wH,e,rs,cL,b,dV,V] [4177049308,fI,2735005288,hh,12138533424,b2,bK,dd,1322697916,bI,879339773,e8,bJ,bQ,gm,7242268864,12],p [bC,z,g,l,d,b3,c,r,fY,g2,bx,wT,rw,j1,b,bZ,V] [3220742424,1049447235,2192774673,ff,bL,157077372,eE,dk,2680337248,2308299828,gZ,e5,er,em,1709219043,721022010,6],p [j2,bC,x3,z,bq,g,l,d,c,r,gL,dM,x4,b,bd,bt,V] [gZ,6441484848,9977274152,fI,bK,9403528136,e8,b2,bQ,dd,bI,bJ,e0,gm,10721348992,hj,12]]
@[reducible] def c21:List FQ.C:=[p [fD,ja,d2,z,N,b0,g,l,d,f,b3,r,be,gR,bP,b,q,b4] [d9,da,hF,oI,hF,d3,8431060148,gy,bA,8514368112,eD,dE,12895968276,976962573,cW,815432044,27468516980,20],p [fD,d2,z,N,b0,g,l,d,bj,f,r,be,bs,gR,bP,b,q,b4] [dB,i6,hV,f9,dT,hZ,dR,cF,eD,eK,cD,lW,dC,5850302739,fc,hX,fp,60],p [A,d2,z,N,b0,g,l,d,bj,f,r,be,cj,bs,bP,b,q,b4] [fS,i6,hV,f9,dT,hZ,dR,cF,eD,eK,cD,lW,dB,dC,fc,hX,fp,60],p [A,bM,d2,z,N,b0,g,l,d,bj,f,r,cj,bs,de,b,q,b4] [fS,qs,i6,hV,f9,dT,hZ,dR,cF,eD,eK,cD,dB,dC,lW,hX,fp,60],p [A,es,d2,z,N,b0,g,l,d,bj,f,r,cj,bs,df,b,q,b4] [fS,-38131280228,i6,hV,f9,dT,hZ,dR,cF,eD,eK,cD,dB,dC,cW,hX,fp,60],p [A,d2,z,N,b0,g,l,d,bj,f,r,cj,bs,gA,gB,b,q,b4] [fS,i6,hV,f9,dT,hZ,dR,cF,eD,eK,cD,dB,dC,i9,fc,hX,fp,60],p [bk,hl,y,N,bg,b0,g,l,d,bs,d1,iH,bP,b,dV,q,eO,b4] [cO,561946124,4021766996,cO,2798997904,bw,5389017032,dz,I,bv,618603583,bu,bB,bF,lm,4820130168,lU,4],p [bk,hl,y,N,bg,b0,g,l,d,cx,bs,qK,bP,b,dV,q,eO,b4] [cO,561946124,4021766996,cO,2798997904,bw,5389017032,dz,I,bu,bv,561118147,bB,bF,lm,4820130168,lU,4],p [bk,hl,y,N,bg,b0,bf,l,d,cj,bs,et,bP,b,dV,q,eO,b4] [cO,561946124,4021766996,cO,2798997904,bw,5389017032,dz,I,bu,bv,561118147,bB,7122842556,lm,4820130168,lU,4],p [z,U,bg,g,d,b1,c,r,be,eP,iI,e,bx,du,b,qM,q,b4] [ha,492170214,cq,jo,bp,dZ,eb,bO,2802140478,eg,ef,ed,fk,fq,hc,fq,3239021912,2],p [z,U,bg,g,d,c,r,be,dg,fr,iJ,e,bx,du,b,qO,q,b4] [ha,492170214,cq,jo,bp,eb,bO,2802140478,eg,dZ,ef,ed,fk,fq,hc,fq,3239021912,2],p [bh,z,U,bg,g,d,c,r,dg,fr,e,bx,dH,du,b,hm,q,b4] [jy,ha,492170214,cq,jo,bp,eb,bO,eg,dZ,ed,fk,ef,fq,hc,fq,3239021912,2],p [bh,oZ,y,cz,d,c,r,q1,eR,fZ,eQ,dH,bG,b,bd,dy,q,b4] [2236749596,1839382124,333725256,2302949516,I,bB,fo,4437232430,207732425,bw,bv,bu,fJ,bF,6598666748,4852697280,2983021455,4],p [bh,fs,z,y,l,d,c,r,bx,fZ,eQ,dH,du,b,hm,bt,q,b4] [jy,1504421223,ha,388502659,ed,bp,eb,bO,fk,dZ,eg,ef,fq,hc,fq,cc,2746851698,2],p [d0,x,z,N,q4,ck,bf,d,b1,f,c,r,be,bs,qX,e,q,b4] [10690093145,-50690967632,4490055448,19610551352,ip,31080416280,30240552004,8400,4706894220,16312206180,2337823320,2344169184,54410193748,4087181028,402398052,3489904740,84287355036,84],p [hn,x,N,ck,b0,g,bf,l,d,bj,c,r,be,eP,bH,bt,q,b4] [2237528093,qo,3247177716,oI,d3,1392796616,7038263532,gy,bA,660672536,cW,dE,12339343676,da,d9,eK,19614821404,20],p [hn,x,z,bg,b0,g,d,c,r,ho,eR,be,eP,bH,b,cf,q,b4] [2237528093,qo,oI,3247177716,d3,8431060148,bA,cW,dE,gy,hF,12339343676,da,d9,815432044,12422218364,27468516980,20],p [qY,x,z,N,ck,g,bf,d,b1,f,c,r,be,bS,B,e,q,b4] [fS,je,lu,jQ,ln,ip,la,cF,dT,o4,fc,cD,i9,dC,dB,dR,ot,60],p [fv,bh,x,qZ,z,ck,b0,g,l,d,c,r,bX,dg,bd,bt,q,b4] [86926387,407982700,-355196049,1368264223,156520664,355196049,dZ,1390411704,ed,bp,eb,bO,ef,eg,1419329150,cc,2391655649,2],p [fv,bh,hq,fs,x,bk,U,b0,g,l,d,c,bX,dg,r1,b,bt,b4] [-561118147,9635616452,3587806324,2228230640,lU,cO,4704161364,bw,6071411400,dz,I,bB,bu,bv,10086237656,bF,eo,4],p [fv,x,z,bg,b0,g,d,c,r,ho,eR,be,bX,dg,b,cf,q,b4] [2237528093,qo,oI,3247177716,d3,8431060148,bA,cW,dE,gy,hF,12339343676,d9,da,815432044,12422218364,27468516980,20],p [cI,bh,x,ba,bk,N,d,b1,bj,c,cJ,cx,bG,t6,b,bd,q,b4] [-153871674207,811151793092,962158817124,343716385972,2032764792,101907048520,46800,26224124940,24254088944,13025015640,22771437156,2241932004,11027606376,24666670524,202857586308,709182815948,241876114688,468],p [cI,bh,x,ba,bk,y,N,d,b1,f,c,cJ,cx,t7,b,q,bD,b4] [-1683354441,8734374044,7969439932,3478688652,334881312,9463176200,2801507336,b2,cH,3982948932,dm,cw,cy,498557820,d6,12667540224,3128860352,12],p [cI,bh,x,y,ev,d,b1,f,c,cJ,cx,e,eT,cK,b,i,t8,b4] [-134482958265,716024862540,341236809300,667279216696,113746023100,cF,dT,661369123656,fc,dC,dB,23504094120,98075787020,12941499918,26007382860,21011305020,24208593276,60]]
@[reducible] def c22:List FQ.C:=[p [cI,bh,x,t9,N,l,d,b1,b3,c,cJ,cx,eT,cK,b,q,bD,b4] [-84003795919,430081210212,-32120225252,22802416904,478161608800,36727092740,88400,49534458220,741897519664,24602807320,43012714628,4234760452,436705518148,933586540,383175440804,340697414220,154297876484,884],p [cI,bh,x,ba,d,b1,bj,c,gG,cJ,cx,e,dW,b,i,bd,q,b4] [g5,hM,17126163900,6717525388,b2,cH,1352005704,dm,3002193348,cw,cy,e9,dr,d6,e7,27148182480,25467791084,12],p [cI,bh,x,ba,U,d,b1,f,c,cJ,cx,e,dI,dJ,b,i,q,b4] [-1454134979,7674214452,jw,o3,jk,I,bw,lL,bB,bv,bu,cc,fe,cO,bF,cq,oc,4],p [bh,x,ba,bk,y,N,bg,b0,d,c,bs,fw,et,bG,b,q,bD,b4] [42156972372,41769632594,15378259795,630725571,13763328004,6865464187,3869336733,2017240380,3600,1001924280,1751649012,172456308,8041410243,373918365,15604429716,31564753373,9473349778,36],p [bh,x,y,b0,d,f,c,bs,fw,e,et,eT,cK,b,i,q,bD,b4] [hM,lT,fj,cH,b2,18150035912,dm,cw,cy,e9,h5,2016706564,dr,d6,e7,12447697060,8069531092,12],p [bh,x,ba,U,b0,d,c,bs,fw,e,dK,et,dW,b,i,q,bD,b4] [hM,1405808730,1026738430,fj,cH,b2,dm,cw,cy,e9,2169390627,h5,dr,d6,e7,22465597736,4873402035,12],p [bh,x,ba,U,b0,d,f,c,bs,fw,e,et,dI,dJ,b,i,q,b4] [7674214452,jw,o3,jk,bw,I,lL,bB,bv,bu,cc,1454134979,fe,cO,bF,cq,oc,4],p [bh,x,ba,bk,y,N,bg,b0,d,c,cj,bs,fx,bG,b,q,bD,b4] [42156972372,41769632594,15378259795,630725571,13763328004,6865464187,3869336733,2017240380,3600,1001924280,172456308,1751649012,8041410243,373918365,15604429716,31564753373,9473349778,36],p [bh,x,y,b0,d,f,c,cj,bs,e,fx,eT,cK,b,i,q,bD,b4] [hM,lT,fj,cH,b2,18150035912,dm,cy,cw,e9,h5,2016706564,dr,d6,e7,12447697060,8069531092,12],p [bh,x,ba,U,b0,d,c,cj,bs,e,dK,fx,dW,b,i,q,bD,b4] [hM,1405808730,1026738430,fj,cH,b2,dm,cy,cw,e9,2169390627,h5,dr,d6,e7,22465597736,4873402035,12],p [bh,x,ba,U,b0,d,f,c,cj,bs,e,fx,dI,dJ,b,i,q,b4] [7674214452,jw,o3,jk,bw,I,lL,bB,bu,bv,cc,1454134979,fe,cO,bF,cq,oc,4],p [cS,x,bM,z,N,ck,b0,g,bf,d,f,r,bS,B,e,r4,q,b4] [-38687904828,je,qs,lu,jQ,ln,dT,ip,la,cF,o4,cD,dC,dB,dR,fS,ot,60],p [r5,cS,x,bM,z,N,ck,g,bf,d,b1,f,r,bS,B,e,q,b4] [fS,-38687904828,je,qs,lu,jQ,ln,ip,la,cF,dT,o4,cD,dC,dB,dR,ot,60],p [cS,x,bM,ba,bk,b0,d,bS,B,dv,gI,bG,r7,dp,bd,bt,tc,b4] [1868585608848,1916168708160,-22598958760,598803254175,16878419205,45499977460,81200,39509416604,3889847836,308104270887,396659589578,20576105286,48568675324,351966581372,1407275576812,527553778636,14794222379,812],p [cS,x,bM,ba,ew,b0,d,bS,B,dv,gI,bG,r7,b,bd,bt,q,b4] [26723884948,27172603260,jd,8499398900,5059177056,cH,b2,cw,cy,4362404937,hf,334881312,840967428,10260653628,20797176012,7734759384,254480200,12],p [cS,x,bM,ba,bk,b0,g,d,bS,B,dv,gI,bG,dp,bd,bt,q,b4] [6291618540,5693664708,hA,1805283888,fo,bw,967396211,I,bv,bu,893490027,2578253128,fJ,bF,6932392004,2718414366,832353336,4],p [cS,x,bM,ba,ew,td,b0,d,bS,B,dv,gI,bG,b,bd,bt,q,b4] [16912598288,14558091840,jd,4644964855,6530870055,210241857,cH,b2,cw,cy,2259986367,8155243098,f4,11732346627,20797176012,8155243098,3057704960,12],p [cS,x,bM,ba,bk,th,ti,b0,d,bS,B,dv,gI,b,bd,bt,q,b4] [3260178908,1478877140,hA,455750012,cO,dz,2220556288,bw,I,bv,bu,5979075,2910625008,bF,6932392004,eo,2015701272,4],p [cS,x,bM,bk,y,U,b0,d,bS,B,dv,tk,dK,bG,b,bd,cf,b4] [35068660476,1389065220,-556624600,350403095,772777693,3059368872,d3,bA,da,d9,4467450135,18307117304,5415851664,207732425,dG,30829813455,13592071830,20],p [cS,x,bM,ba,b0,d,bS,B,dv,gI,e,cK,b,i,tl,bd,bD,b4] [7772297528,4252450910,hA,714507242,bw,I,bv,bu,hk,4779196154,cc,bO,bF,cq,f8,5572394604,339999350,4],p [cS,x,bM,tm,b0,ev,d,bS,B,dv,e,eT,cK,b,i,bd,q,b4] [13758500276,lT,jd,8069531092,cH,6360956042,b2,cw,cy,h5,e9,3725281614,dr,d6,e7,17071894398,15391503002,12],p [cS,hq,fs,x,bM,y,b0,l,d,bS,B,dv,cK,b,bt,q,bD,b4] [13758500276,2016706564,-22183449040,lT,jd,2635674428,cH,498557820,b2,cw,cy,h5,dr,d6,9401637648,16481110188,10086237656,12],p [cS,x,bM,ba,tp,b0,g,d,bj,bS,B,e,dW,dp,i,bd,q,b4] [549208717,531180866,-27831230,261127296,hk,56034455,829090282,cr,112667142,48656917,4790453,391734902,13953388,433456381,350188417,2012165761,1670434073,1],p [cS,x,bM,ba,U,b0,d,f,bS,B,dv,e,dI,dJ,b,i,q,b4] [7562889532,jw,hA,o3,jk,bw,I,lL,bv,bu,1454134979,cc,fe,cO,bF,cq,oc,4]]
@[reducible] def c23:List FQ.C:=[p [es,x,z,N,ck,b0,g,bf,d,f,r,bS,B,df,e,rd,q,b4] [-38131280228,je,lu,jQ,ln,dT,ip,la,cF,o4,cD,dC,dB,cW,dR,fS,ot,60],p [ts,es,x,ba,z,N,ck,g,bf,d,b1,r,bS,B,df,e,q,b4] [7415200605,-42344733448,-38502161802,1066500883,2100882579,16809044016,24892620435,9034651986,20677264017,7200,4034480760,2009287872,3503298024,344912616,667949520,2991346920,72927539810,72],p [es,x,ba,bk,y,N,b0,l,d,bj,bS,B,re,df,b,q,bD,b4] [59582069428,64416721148,28666141376,2344169184,70557554212,21937154512,4706894220,3489904740,8400,1988717652,4087181028,402398052,11783481087,779274440,36410336004,84357460756,13271380840,84],p [x,ba,z,N,ck,b0,g,d,r,bS,B,e,gA,gB,b,q,bD,b4] [-2947119794,2003322651,700294193,5603014672,3354073075,1344826920,9903972001,2400,669762624,1167766008,114970872,997115640,487032616,667949520,2994512801,27604824650,4943467070,24],p [fD,ja,d2,z,N,b0,g,l,d,f,b3,w,r,be,gR,bP,b,b5] [53235620,477223810,eJ,3930196906,eJ,565232280,4203356818,417321390,1000,4264799642,eN,13730096260,e4,6463857686,484903903,lO,426258274,10],p [fD,d2,z,N,b0,g,l,d,bj,f,w,r,be,bs,gR,bP,b,b5] [fb,hP,hG,ec,fd,hI,f5,3000,eN,fg,ih,dU,19391573058,f7,2886383139,oV,hJ,30],p [A,d2,z,N,b0,g,l,d,bj,f,w,r,be,cj,bs,bP,b,b5] [e6,hP,hG,ec,fd,hI,f5,3000,eN,fg,ih,dU,19391573058,fb,f7,oV,hJ,30],p [A,bM,d2,z,N,b0,g,l,d,bj,f,w,r,cj,bs,de,b,b5] [e6,qD,hP,hG,ec,fd,hI,f5,3000,eN,fg,ih,dU,fb,f7,19391573058,hJ,30],p [A,es,d2,z,N,b0,g,l,d,bj,f,w,r,cj,bs,df,b,b5] [e6,-19064007658,hP,hG,ec,fd,hI,f5,3000,eN,fg,ih,dU,fb,f7,lO,hJ,30],p [A,d2,z,N,b0,g,l,d,bj,f,w,r,cj,bs,gA,gB,b,b5] [e6,hP,hG,ec,fd,hI,f5,3000,eN,fg,ih,dU,fb,f7,18408876858,oV,hJ,30],p [bk,hl,U,N,bg,b0,bf,d,bs,e,d1,iH,bP,b,dV,cf,eO,b5] [bz,141769970,1542678623,bz,162002393,fQ,1884183849,cr,fM,eH,156095128,fP,fh,2319829367,527576721,451779047,926866151,1],p [bk,U,N,bg,b0,bf,d,be,cx,bs,e,qK,bP,b,dV,cf,eO,b5] [bz,1400908653,bz,303772363,fQ,1742413879,cr,141769970,fP,fM,eH,140124442,fh,2178059397,669346691,310009077,926866151,1],p [bk,U,N,bg,b0,g,d,be,cj,bs,e,et,bP,b,dV,cf,eO,b5] [bz,1400908653,bz,303772363,fQ,1742413879,cr,141769970,fP,fM,eH,140124442,fh,ii,669346691,310009077,926866151,1],p [z,U,g,d,b1,w,c,r,be,eP,iI,e,bx,du,b,qM,cf,b5] [fO,h6,h2,300,eC,gV,fX,cZ,4188812665,f6,fa,dj,ee,gW,fU,gW,en,3],p [z,U,g,d,w,c,r,be,dg,fr,iJ,e,bx,du,b,qO,cf,b5] [fO,h6,h2,300,gV,fX,cZ,4188812665,f6,eC,fa,dj,ee,gW,fU,gW,en,3],p [bh,z,U,g,d,w,c,r,dg,fr,e,bx,dH,du,b,hm,cf,b5] [1680999783,fO,h6,h2,300,gV,fX,cZ,f6,eC,dj,ee,fa,gW,fU,gW,en,3],p [d0,x,z,U,N,q4,ck,bf,l,d,b1,f,c,r,be,bs,qX,b5] [2509071879,-5357858604,2234087408,12034030762,e1,9179855676,3795973006,7212160312,e3,bL,cV,27320677758,ds,dl,7353717642,cP,cU,6],p [hn,x,tv,z,N,ck,b0,bf,d,f,c,r,be,eP,bH,e,tw,b5] [4364023777,-23083840698,60888251840,85449044,8369742252,14714098446,2034836208,13830407288,3600,5195050664,1179235440,1004364972,25995684000,1718005716,191648232,1502357004,64142444982,36],p [qY,x,z,N,ck,g,bf,l,d,b1,f,w,c,r,be,bS,B,b5] [e6,jb,lh,ec,eN,o1,oM,f5,3000,fd,fg,oh,oV,dU,18408876858,f7,fb,30],p [fv,x,qZ,ck,b0,g,bf,l,d,c,r,be,bX,dg,tC,bd,bt,b5] [254772275,-1184155654,8615809700,el,gh,1831459708,625729236,166928556,I,fE,gU,126978264,gf,gd,6676194158,2193697556,i3,4],p [fv,x,dL,z,b0,bf,d,f,c,r,ho,eR,be,bX,dg,rf,cf,b5] [1114720733,-7969697956,16476115512,6568082324,cX,1340336108,b2,5481368780,dn,334788324,fN,7969697956,9215396780,d8,d7,4629615092,9371313588,12],p [fv,bh,x,tL,tM,b0,g,d,w,c,r,bX,dg,bG,b,bd,cf,b5] [1645071185,10634617736,834642780,18654315812,ju,904371648,27314571696,1600,22802796796,524104640,279455876,85176992,763558096,166928556,6970328288,27721280688,ju,16],p [cI,bh,x,ba,bk,U,N,d,b1,bj,c,cJ,cx,bG,rg,b,bD,b5] [-10732258560,20764710282,62555011367,32810327245,838367628,48448939060,ju,4800,2713114944,28392467112,1572313920,2290674288,255530976,fN,53608146201,20910984864,5972275945,48],p [cI,bh,x,iV,U,g,d,b1,w,c,cJ,cx,bG,q9,b,bt,w6,b5] [14261864735,53651042400,15618855980,195490528860,69303201720,267499221648,4000,ls,1236039300,jM,lc,lo,i3,ju,l9,21651598448,2007810116,40]]
@[reducible] def c24:List FQ.C:=[p [cI,bh,x,U,d,b1,f,c,cJ,cx,g3,dK,bG,q9,b,rj,bt,b5] [-21453412885,79674358632,g9,70835486108,800,452185824,56974845764,262052320,381779048,42588496,22255562828,18239942596,hT,558911752,3485164144,74187518484,5133443736,8],p [cI,bh,x,iV,U,g,d,b1,w,c,cJ,cx,g3,bG,q9,b,bt,b5] [168314420,839323531,139495135,2126524312,l8,4278108402,cr,fQ,281877247,fh,fM,fP,501952529,bz,eL,ii,641680467,1],p [cI,bh,x,bk,U,d,b1,f,c,cJ,cx,g3,dK,bG,b,rj,bt,b5] [-61291398421,230389377712,2228197312,558911752,222700019340,3200,1808743296,167257457964,1048209280,1527116192,170353984,72534354628,52000579684,333857112,13940656576,216546237524,21651598448,32],p [cI,bh,x,iV,U,g,d,b1,w,c,cJ,cx,g3,bG,w7,b,bt,b5] [168314420,839323531,139495135,2126524312,l8,4278108402,cr,fQ,281877247,fh,fM,fP,501952529,bz,eL,ii,641680467,1],p [cI,bh,x,bk,iV,U,g,d,b1,w,c,cJ,cx,g3,wc,b,bt,b5] [84617339,616131315,bz,bz,898967124,l8,2074085269,cr,fQ,393473355,fh,fM,fP,725144745,eH,ii,cY,1],p [cI,bh,x,ba,bk,U,bg,d,b1,c,eR,cJ,cx,bG,wd,b,cf,b5] [-7154839040,13843140188,45684858208,23864310145,558911752,34290051355,21152510021,3200,1808743296,1048209280,28136269539,1527116192,170353984,333857112,35738764134,13940656576,499088427,32],p [cI,bh,x,bk,U,bg,d,b1,w,c,q1,cJ,cx,wf,dK,bG,b,b5] [-4471774400,35720242308,1392623320,349319845,3846113635,30805487225,bA,jA,54136559381,ox,17273238195,oT,jt,18265691952,5432082612,208660695,oO,20],p [cI,bh,x,U,d,b1,bj,f,c,cJ,cx,e,cK,rg,b,i,bD,b5] [-895286092,2408631750,83649353,2034602131,I,gh,474331187,13170618419,fE,gd,gf,e1,il,3457436373,gX,1394957042,4516584115,4],p [cI,bh,x,U,ev,g,d,b1,c,cJ,cx,g3,e,cK,b,i,wg,b5] [-2950125790,22058420430,8227543910,17325800430,6120682000,20540731038,1000,565232280,lO,477223810,53235620,9716386170,ia,210686191,4356455180,3487392605,142382112,10],p [cI,bh,x,wh,U,ev,g,d,b1,w,c,cJ,cx,g3,e,b,i,b5] [-168652776,2304822176,592077827,il,3465160086,592077827,5877910212,bp,cb,842744764,cd,ce,ca,2153963425,cQ,ci,cY,2],p [cI,bh,x,ba,g,d,b1,bj,c,gG,cJ,cx,e,dW,b,i,bd,b5] [dc,2356794666,h8,1120016601,830285451,bp,cb,222962259,cd,916691591,ce,ca,cQ,bz,ci,cY,4939832217,2],p [cI,bh,x,ba,U,d,b1,f,w,c,cJ,cx,e,dI,dJ,b,i,b5] [-2179899948,11534228318,l2,ov,jU,bL,cV,o7,oS,ds,cP,cU,gi,lI,dl,eF,en,6],p [bh,x,ba,bk,U,N,b0,g,d,w,c,bs,fw,et,bG,b,bD,b5] [14125868604,14844555836,5571810550,209591907,8935446742,2706449806,cX,3921328755,b2,13948053312,dn,d7,d8,2683064640,dj,dt,2287265992,12],p [bh,x,U,b0,ev,d,f,w,c,bs,fw,e,et,cK,b,i,bD,b5] [2356794666,618064072,101987868,cb,339073802,bp,2008743222,2304957582,cd,ce,ca,cQ,gq,bz,ci,cY,1342978860,2],p [bh,ba,U,b0,g,d,c,gG,bs,fw,e,dK,et,dW,b,i,bD,b5] [7070383998,e4,3315820998,cV,3819092278,bL,ds,1421838848,cP,cU,gi,1206086378,1342929138,cZ,eF,en,2543859932,6],p [bh,x,ba,U,b0,d,f,w,c,bs,fw,e,et,dI,dJ,b,i,b5] [11534228318,l2,ov,jU,cV,bL,o7,oS,ds,cP,cU,gi,2179899948,lI,dl,eF,en,6],p [bh,x,ba,bk,U,N,b0,g,d,w,c,cj,bs,fx,bG,b,bD,b5] [14125868604,14844555836,5571810550,209591907,8935446742,2706449806,cX,3921328755,b2,13948053312,dn,d8,d7,2683064640,dj,dt,2287265992,12],p [bh,x,U,b0,ev,d,f,w,c,cj,bs,e,fx,cK,b,i,bD,b5] [2356794666,618064072,101987868,cb,339073802,bp,2008743222,2304957582,cd,ca,ce,cQ,gq,bz,ci,cY,1342978860,2],p [bh,ba,U,b0,g,d,c,gG,cj,bs,e,dK,fx,dW,b,i,bD,b5] [7070383998,e4,3315820998,cV,3819092278,bL,ds,1421838848,cU,cP,gi,1206086378,1342929138,cZ,eF,en,2543859932,6],p [bh,x,ba,U,b0,d,f,w,c,cj,bs,e,fx,dI,dJ,b,i,b5] [11534228318,l2,ov,jU,cV,bL,o7,oS,ds,cU,cP,gi,2179899948,lI,dl,eF,en,6],p [cS,x,bM,z,N,ck,b0,g,bf,l,d,f,w,r,bS,B,r4,b5] [-19391573058,jb,qD,lh,ec,eN,fd,o1,oM,f5,3000,fg,oh,dU,f7,fb,e6,30],p [r5,cS,x,bM,z,N,ck,g,bf,l,d,b1,f,w,r,bS,B,b5] [e6,-19391573058,jb,qD,lh,ec,eN,o1,oM,f5,3000,fd,fg,oh,dU,f7,fb,30],p [cS,x,bM,ba,bk,U,N,b0,g,d,w,bS,B,dv,bG,b,bD,b5] [13732790124,14844555836,-393078480,5571810550,209591907,8935446742,2706449806,cX,3921328755,b2,13948053312,d7,d8,2683064640,dj,dt,2287265992,12],p [cS,x,bM,U,b0,ev,d,f,w,bS,B,dv,e,cK,b,i,bD,b5] [2291281586,618064072,-65513080,101987868,cb,339073802,bp,2008743222,2304957582,ce,ca,gq,cQ,bz,ci,cY,1342978860,2]]
@[reducible] def c25:List FQ.C:=[p [cS,bM,ba,U,b0,g,d,gG,bS,B,dv,e,dK,dW,b,i,bD,b5] [6873844758,qt,e4,3315820998,cV,3819092278,bL,1421838848,cP,cU,1342929138,gi,1206086378,cZ,eF,en,2543859932,6],p [cS,x,bM,ba,U,b0,d,f,w,bS,B,dv,e,dI,dJ,b,i,b5] [11337689078,l2,qt,ov,jU,cV,bL,o7,oS,cP,cU,2179899948,gi,lI,dl,eF,en,6],p [es,x,z,N,ck,b0,g,bf,l,d,f,w,r,bS,B,df,rd,b5] [-19064007658,jb,lh,ec,eN,fd,o1,oM,f5,3000,fg,oh,dU,f7,fb,lO,e6,30],p [es,x,ba,z,N,ck,g,l,d,b1,w,r,bS,B,df,b,bD,b5] [-445861796,-1359530030,1047187137,646513067,i3,1377320245,4894308703,fN,b2,cX,18900622894,334788324,d7,d8,fE,1826592659,2392964018,12],p [es,x,ba,bk,U,N,b0,l,d,bj,w,bS,B,re,df,b,bD,b5] [2130525623,2307257162,1024868851,cZ,2523432166,cQ,eC,dj,300,70103673,2704162644,f6,fa,420373326,fh,1306936554,473341291,3],p [x,ba,z,N,ck,b0,g,l,d,w,r,bS,B,gA,gB,b,bD,b5] [-1359530030,1047187137,646513067,i3,1377320245,cX,4894308703,fN,b2,18900622894,334788324,d7,d8,183809476,dn,1826592659,2392964018,12],p [bk,dY,ey,y,N,bq,d,bN,e,qb,fB,co,cL,iW,b,i,q,V] [bR,gu,gg,3398113370,bR,g7,bp,3326777398,659812917,8946964,1917663178,2156686278,fV,892687642,iE,582087845,1077401114,2],p [bC,bk,dY,ey,gJ,y,U,N,bg,bq,d,b3,c,wA,fB,b,i,V] [536790404,h0,gl,g8,2236741,387504481,425568791,h0,892693636,gs,cr,185909158,gp,524635750,1012513373,gr,14819248,1],p [eU,bM,bk,dY,ey,gJ,y,N,bg,bq,d,e,fB,co,b,i,q,V] [-555973921,-43492825,h0,gl,g8,2236741,1337709022,h0,368057886,gs,cr,169363296,1012513373,524635750,gr,184182544,99066959,1],p [gK,bk,dY,ey,gJ,y,N,bg,bq,d,df,e,fB,co,b,i,q,V] [-1624428938,63310128,90002445,33293400,6710223,4013127066,63310128,1104173658,150151704,300,gp,508089888,3037540119,1573907250,1379333139,552547632,297200877,3],p [bk,dY,ey,gJ,U,N,bg,bq,d,e,iX,iY,fB,co,b,i,q,V] [h0,gl,g8,2236741,1337709022,h0,368057886,gs,cr,169363296,512481096,gp,1012513373,524635750,gr,184182544,1436775981,1],p [bk,dY,ey,wB,y,bq,d,bj,r,bN,fB,co,cL,b,bd,dy,q,V] [193427389,270007335,99880200,19431268,9832761418,450455112,900,290583729,37463734,6614218809,2617649611,5526948510,391435425,4137999417,5709071138,6494970746,790949286,9],p [dY,ey,d2,z,N,bq,g,l,d,bj,f,r,bN,gR,cL,b,q,V] [cG,cE,ek,gw,ea,cN,gx,dF,bA,fl,e2,cm,hK,215697407,cR,gb,dA,20],p [dY,d2,z,N,bq,g,l,d,bj,f,r,bN,cu,gR,cL,b,q,V] [cG,ek,gw,ea,cN,gx,dF,bA,fl,e2,cm,hK,cE,437653407,cR,gb,dA,20],p [bb,d2,z,N,bq,g,l,d,bj,f,r,bN,dN,cu,cL,b,q,V] [fH,ek,gw,ea,cN,gx,dF,bA,fl,e2,cm,hK,cG,cE,cR,gb,dA,20],p [bb,bM,d2,z,N,bq,g,l,d,bj,f,r,dN,cu,fC,b,q,V] [fH,qA,ek,gw,ea,cN,gx,dF,bA,fl,e2,cm,cG,cE,hK,gb,dA,20],p [bb,gK,d2,z,N,bq,g,l,d,bj,f,r,dN,cu,df,b,q,V] [6713106921,-38048197792,34257954516,23920686192,hO,i2,24179004336,2331752160,cF,19392880236,6935602008,fF,gY,ir,cR,3665976588,7210220100,60],p [bb,d2,z,N,bq,g,l,d,bj,f,r,dN,cu,iX,iY,b,q,V] [fH,ek,gw,ea,cN,gx,dF,bA,fl,e2,cm,cG,cE,ga,cR,gb,dA,20],p [bk,iZ,y,U,N,bg,bq,g,l,d,cu,qa,rs,cL,b,dV,eO,V] [cp,554806956,3971595060,185380012,cp,2639251668,bn,5509447244,d4,I,bo,932334317,bl,bm,br,1973190316,gn,4],p [bk,iZ,y,U,N,bg,bq,g,l,d,bT,cu,wK,cL,b,dV,eO,V] [cp,554806956,3971595060,185380012,cp,2639251668,bn,5509447244,d4,I,bl,bo,572324537,bm,br,1973190316,gn,4],p [bk,iZ,y,U,N,bg,bq,g,l,d,dN,cu,hv,cL,b,dV,eO,V] [cp,554806956,3971595060,185380012,cp,2639251668,bn,5509447244,d4,I,bl,bo,572324537,bm,br,1973190316,gn,4],p [z,y,bg,l,d,b1,c,r,bN,gL,rt,e,bx,du,b,wM,q,V] [hS,lv,oK,l0,b2,bK,bQ,dd,16397151496,bI,bJ,lK,ic,hd,i5,hd,e0,12],p [z,y,bg,l,d,c,r,bN,gM,j0,ru,e,bx,du,b,wP,q,V] [hS,lv,oK,l0,b2,bQ,dd,16397151496,bI,bK,bJ,lK,ic,hd,i5,hd,e0,12],p [bC,z,y,bg,l,d,c,r,gM,j0,e,bx,j1,du,b,rv,q,V] [6441484848,hS,lv,oK,l0,b2,bQ,dd,bI,bK,lK,ic,bJ,hd,i5,hd,e0,12]]
@[reducible] def c26:List FQ.C:=[p [fA,x,z,N,q4,ck,bf,l,d,b1,bj,f,c,r,bN,cu,wZ,V] [2030446745,-7539416264,4717743940,eG,3439126804,e0,2084499424,e8,b2,bK,3124357388,6889723288,bQ,dd,8637347680,bI,bJ,12],p [j2,x,z,N,bq,bf,l,d,bj,f,c,r,bN,gL,dM,x0,q,V] [2270787415,-12420587088,6640469300,eG,bK,1123136744,e8,b2,9447572232,8812448648,bQ,dd,18399689328,bI,bJ,9281660308,e0,12],p [j2,x,z,bq,g,d,c,r,ho,eR,bN,gL,dM,b,bd,cf,q,V] [fH,gS,gw,cN,gx,bA,cR,cm,dF,ek,ga,cE,cG,gb,2643157424,hO,dA,20],p [j2,hq,fs,x,z,bq,g,l,d,c,r,bN,gL,dM,b,bt,q,V] [fH,gS,2643157424,gS,gw,cN,gx,dF,bA,cR,cm,ga,cE,cG,gb,hO,dA,20],p [x5,x,z,N,ck,g,bf,l,d,b1,bj,f,c,r,bN,dO,bc,V] [fH,gS,5570155364,ea,dA,6878253608,1181414504,dF,bA,cN,4060886712,e2,cR,cm,ga,cE,cG,20],p [ry,bC,x,z,U,N,bq,g,d,w,c,r,dX,gM,xf,e,b,V] [1933125985,3351767136,-7986343704,10162935380,13529245000,hh,1801820448,36415600272,3600,3092004616,1565741700,1001289564,1080029340,399520800,20947381676,1399051296,6389062288,36],p [cg,x,N,g,d,b1,bj,w,c,bN,bY,bT,bG,j3,b,bd,xh,V] [-4387079115,-29770392900,hW,30424708368,b2,bK,28999603064,226771920,bQ,53099300952,bI,bJ,dd,868702320,cv,18282837632,57297004992,12],p [cg,bC,x,ba,bk,U,d,b1,w,c,bY,bT,gN,bG,b,bd,bt,V] [-2649674475,18909759176,17102184252,5434023544,217175580,3034233084,b2,bK,9076677388,bQ,bI,bJ,7318817328,116587608,cv,17688210324,7753168488,12],p [cg,bC,x,ba,bk,U,d,b1,w,c,bY,bT,gN,xo,b,bd,bt,V] [ji,4852385048,gn,1241357320,cp,2371599788,I,bn,1250836652,bm,bo,bl,2750506064,d4,br,4535881348,i0,4],p [cg,bC,x,ba,dL,xp,d,b1,c,bY,bT,xq,bG,j3,b,bd,bt,V] [qr,10020751880,10697841436,3380523152,3794280616,1522304072,I,bn,bm,bo,bl,338166824,cp,289567440,br,fm,hW,4],p [cg,bC,x,ba,dL,d,b1,c,eR,bY,bT,bG,j3,dp,bd,qk,cf,V] [-3105231861,14079532328,17410075260,5990340154,6103726114,bL,e5,eE,1395353172,er,em,dk,434351160,gk,10361221704,3646769214,3659408664,6],p [cg,bC,x,bk,j5,g,d,b1,c,eR,bY,bT,bG,dp,bd,cf,q,V] [780231783,240964920,-953098348,iw,6653826432,6261723368,I,bn,bm,1219802888,bo,bl,go,br,fm,2584389496,213976800,4],p [cg,bC,x,ew,U,d,b1,f,c,bY,bT,gN,dK,bG,j3,b,cf,V] [-7311798525,50775589416,2781359900,43149624192,35538103832,bA,cN,1000698152,cR,cE,cG,17921619864,8619265384,cm,1447837200,52345178452,12198028880,20],p [cg,bC,x,ba,bk,dL,d,b1,c,bY,bT,bG,hx,b,bd,bt,rD,V] [-2023603836009,0x9cc0fa93e38,0xb43dae13cf4,3826926628336,3299616672,4439474715928,243600,121923183648,105948521700,27034240800,73081985340,180396681396,626917587888,1120018508868,4206656011824,1260434409120,115942370904,2436],p [cg,bC,x,bk,eA,hy,xD,d,b1,c,bY,bT,dp,bd,bt,q,rD,V] [13513184311,79842948696,6640469300,6640469300,78882521936,150553644024,4818954464,12400,6206270432,5393110300,1376127200,3720101060,57012436412,214131915216,92163460536,8260652240,3191583024,124],p [cg,bC,x,bk,ew,eA,hy,d,b1,c,bY,bT,bG,b,bd,bt,q,V] [475281061,2680570696,lA,iw,4422612516,hW,5434023544,I,bn,bm,bo,bl,go,6261723368,fm,2584389496,213976800,4],p [cg,bC,x,ba,bk,U,d,b1,w,c,bY,bT,gN,hz,b,bd,bt,V] [ji,4852385048,gn,1241357320,cp,2371599788,I,bn,1250836652,bm,bo,bl,2750506064,d4,br,4535881348,i0,4],p [cg,bC,x,ba,bk,dL,d,b1,c,bY,bT,bG,hx,dp,bd,bt,rE,V] [-289086262287,1538862961160,1769437558380,546703804048,4412325636,634210673704,34800,17417597664,15135503100,3862034400,10440283620,24982764120,86406893952,160002644124,600950858832,181638439176,19715957304,348],p [cg,bC,x,ba,ew,dL,xM,d,b1,c,bY,bT,bG,hx,b,bd,bt,V] [qr,oH,9175537364,3183166944,592068624,3258757584,930235448,I,bn,bm,bo,bl,cp,289567440,2431179476,fm,hW,4],p [cg,bC,x,ew,dL,hy,d,b1,c,bY,bT,bG,hx,b,bd,bt,rE,V] [6950666135,25600882360,hg,95359148784,5029130440,94259276560,bA,cN,cR,cE,cG,bW,5168778992,104554703044,34537405680,10337557984,930235448,20],p [cg,bC,x,ba,bk,dL,eA,d,b1,c,bY,bT,hz,g1,dp,bd,bt,V] [ji,4852385048,gn,1241357320,cp,871930376,2750506064,I,bn,bm,bo,bl,d4,532488936,br,fm,i0,4],p [cg,bC,x,ba,q0,dL,xN,eA,d,b1,c,bY,bT,hz,dp,bd,bt,V] [-1049447235,11442032056,7500820812,fI,12420587088,1058229584,dd,hj,b2,bK,bQ,bI,bJ,e8,cv,lj,hh,12],p [cg,bC,x,ew,dL,eA,hy,d,b1,c,bY,bT,bG,hx,b,bd,bt,V] [692456641,3259705576,cm,10141569456,75590640,dQ,8619265384,I,bn,bm,bo,bl,cp,289567440,11980680308,fm,hW,4],p [cg,bC,x,ba,bk,dL,rF,eA,d,b1,c,bY,bT,xO,dp,bd,bt,V] [-1640903763,14202162520,11049559980,3584610572,295728264,2438294816,38034924,8327588040,b2,bK,bQ,bI,bJ,e8,cv,lj,hh,12]]
@[reducible] def c27:List FQ.C:=[p [cg,bC,x,ew,rF,eA,hy,d,b1,c,bY,bT,bG,b,bd,bt,q,V] [210493583,1267893488,97156340,3333380088,36195930,1292194748,2318856542,bp,g7,fV,gg,gu,19431268,4252935514,3453740568,1292194748,143184330,2],p [cg,bC,x,bk,U,d,b1,f,c,bY,bT,gN,hz,dK,b,qk,cf,V] [-3949552209,19673545984,222508792,222508792,15962812116,800,400404544,2147849844,347942600,88782400,240006520,9234563420,310900288,3733551292,3678221704,11219612540,5324229136,8],p [cg,x,bk,j5,g,d,b1,c,eR,bN,bY,bT,gN,hz,b,bd,cf,V] [656328343,-1079285164,cp,4914611520,1352472172,I,bn,bm,1190539560,11408712,bo,bl,369426944,d4,br,fm,i0,4],p [cg,bC,x,eA,ev,g,d,b1,c,bY,bT,e,cK,b,i,bd,cC,V] [ch,7428795120,2640816752,3945015668,2084544772,2465016132,I,bn,bm,bo,bl,bW,bR,br,cs,fm,2565226112,4],p [cg,bC,x,y,ev,d,b1,f,c,bY,bT,e,cK,b,i,q,xU,V] [-43980595305,234394759000,111829475460,153365577396,69597958880,bA,cN,118828171716,cR,cE,cG,hg,4223151658,iF,iq,72001365580,oJ,20],p [cg,bC,x,dL,xV,eA,d,b1,c,bY,bT,e,eT,b,i,bd,qk,V] [-231271739,1737130016,600169806,1080169277,d5,1343423520,cr,gs,gp,g8,gl,371626857,600169806,gr,332764321,1126700478,575271211,1],p [bC,x,dL,eA,j5,g,d,b1,c,bY,bT,e,eT,cK,b,i,bd,V] [1902222110,414320651,32028652,1066420109,1812175450,960138744,bp,g7,fV,gg,gu,743253714,136184661,d5,iE,665528642,3317555907,2],p [cg,bC,hq,fs,x,y,l,d,b1,c,bY,bT,cK,b,bt,q,bD,V] [g6,hN,hU,-22875758116,ib,2803601588,e8,b2,bK,bQ,bI,bJ,dk,cv,hj,e0,10198649984,12],p [cg,bC,x,j5,g,d,b1,bj,c,bY,bT,e,dW,dp,i,bd,q,V] [392973754,143345360,-465117724,3384070466,3264607452,bp,g7,186981734,fV,gg,gu,743253714,d5,iE,665528642,4010012548,1352884630,2],p [cg,bC,x,ba,U,d,b1,f,w,c,bY,bT,e,dI,dJ,b,i,V] [qr,oH,hE,ig,oW,I,bn,lH,it,bm,bo,bl,bW,dQ,cp,br,cs,4],p [bC,x,ba,bk,y,U,N,bg,bq,d,c,cu,j6,hv,bG,b,bD,V] [14030547624,14081195252,5143331932,217175580,681745716,4501401532,2148914164,1306425996,bK,b2,bQ,bI,bJ,2649674475,116587608,cv,3020989000,12],p [bC,x,y,U,bq,d,f,c,cu,j6,e,hv,eT,cK,b,i,bD,V] [hN,ib,1937026960,3175193276,bK,b2,18258520820,bQ,bI,bJ,dD,gj,hU,dk,cv,ep,oJ,12],p [bC,x,ba,U,bq,d,c,cu,j6,e,dK,hv,dW,b,i,q,bD,V] [hN,310837914,659884618,hb,bK,b2,bQ,bI,bJ,dD,2493182955,gj,dk,cv,ep,7583277488,4736963763,12],p [bC,x,ba,U,bq,d,f,w,c,cu,j6,e,hv,dI,dJ,b,i,V] [oH,hE,ig,oW,bn,I,lH,it,bm,bo,bl,bW,jS,dQ,cp,br,cs,4],p [bC,x,ba,bk,y,U,N,bg,bq,d,c,dN,cu,j7,bG,b,bD,V] [14030547624,14081195252,5143331932,217175580,681745716,4501401532,2148914164,1306425996,bK,b2,bQ,bJ,bI,2649674475,116587608,cv,3020989000,12],p [bC,x,y,U,bq,d,f,c,dN,cu,e,j7,eT,cK,b,i,bD,V] [hN,ib,1937026960,3175193276,bK,b2,18258520820,bQ,bJ,bI,dD,gj,hU,dk,cv,ep,oJ,12],p [bC,x,ba,U,bq,d,c,dN,cu,e,dK,j7,dW,b,i,q,bD,V] [hN,310837914,659884618,hb,bK,b2,bQ,bJ,bI,dD,2493182955,gj,dk,cv,ep,7583277488,4736963763,12],p [bC,x,ba,U,bq,d,f,w,c,dN,cu,e,j7,dI,dJ,b,i,V] [oH,hE,ig,oW,bn,I,lH,it,bm,bl,bo,bW,jS,dQ,cp,br,cs,4],p [eU,x,bM,z,N,ck,bq,g,bf,l,d,bj,f,r,dO,bc,xW,V] [-12972684764,gS,qA,5570155364,ea,dA,cN,6878253608,1181414504,dF,bA,4060886712,e2,cm,cE,cG,fH,20],p [xX,eU,x,bM,z,N,ck,g,bf,l,d,b1,bj,f,r,dO,bc,V] [fH,-12972684764,gS,qA,5570155364,ea,dA,6878253608,1181414504,dF,bA,cN,4060886712,e2,cm,cE,cG,20],p [eU,x,bM,ba,bk,U,N,bq,d,r,dO,bc,gO,bG,b,bd,bD,V] [732066923364,808051365344,-28705264500,302403052366,10922038326,266074261792,142141422280,33033374880,66000,1022618574,7324548000,19800537900,143686858977,6412318440,303453290580,250329320856,120297345628,660],p [eU,x,bM,y,bq,ev,d,f,dO,bc,gO,e,cK,b,i,q,bD,V] [13874440124,ib,jh,494982940,bK,hU,b2,11332664876,bI,bJ,gj,dD,dk,cv,ep,3750662668,oJ,12],p [eU,x,bM,ba,bq,d,bj,gG,dO,bc,gO,e,dW,b,i,bd,q,V] [13874440124,17513716452,jh,6768140932,bK,b2,jz,3117055320,bI,bJ,gj,dD,dk,cv,ep,27177130608,10700332808,12],p [eU,x,bM,ba,U,bq,d,f,w,dO,bc,gO,e,dI,dJ,b,i,V] [7591597268,hE,-173971300,ig,oW,bn,I,lH,it,bo,bl,jS,bW,dQ,cp,br,cs,4]]
@[reducible] def c28:List FQ.C:=[p [eU,x,bM,ba,U,bq,g,d,f,dO,bc,gO,e,dI,dJ,b,i,V] [7591597268,hE,-173971300,ig,9943367788,bn,it,I,3035886652,bo,bl,jS,bW,dQ,cp,br,cs,4],p [eU,hq,fs,x,bM,y,bq,l,d,dO,bc,gO,cK,b,bt,q,bD,V] [13874440124,hU,-22875758116,ib,jh,2803601588,bK,e8,b2,bI,bJ,gj,dk,cv,hj,e0,10198649984,12],p [gK,x,z,N,ck,bq,g,bf,l,d,bj,f,r,dO,bc,df,xZ,V] [-38048197792,-34257954516,16710466092,hO,7210220100,i2,20634760824,3544243512,2331752160,cF,12182660136,6935602008,fF,ir,gY,cR,6713106921,60],p [gK,x,ba,z,N,ck,g,l,d,b1,b3,r,dO,bc,df,b,bD,V] [-224496088,-401637586,616998010,945423235,2148607616,104024000,2248442885,ff,bL,e5,1986300564,dk,er,em,fV,1605195043,1003706287,6],p [gK,x,ba,bk,U,N,bq,l,d,b3,dO,bc,y0,df,b,q,bD,V] [8708200416,9720603784,4206637350,dd,10347870818,3233071454,bK,e8,b2,780169794,bI,bJ,1716973611,bm,cv,7249514300,1785375284,12],p [x,ba,z,N,ck,bq,g,l,d,f,r,dO,bc,iX,iY,b,bD,V] [-354579258,95315972,204791047,495502476,145024698,g7,859830993,77725072,bp,662100188,bR,gg,gu,16841596,fV,424714983,555268825,2]]
@[reducible] def c29:List FQ.C:=[p [z,N,g,l,d,b1,bj,f,c,r,be,eP,iI,bx,ct,b,qL,q,b4] [jm,f9,jE,dR,cF,dT,eD,eK,fc,cD,i9,dC,dB,jN,hi,jZ,hi,fp,60],p [z,N,g,l,d,bj,f,c,r,be,dg,fr,iJ,bx,ct,b,qN,q,b4] [jm,f9,jE,dR,cF,eD,eK,fc,cD,i9,dC,dT,dB,jN,hi,jZ,hi,fp,60],p [z,N,g,l,d,bj,f,c,r,be,dg,fr,bx,ct,dH,b,qP,q,b4] [jm,f9,jE,dR,cF,eD,eK,fc,cD,i9,dC,dT,jN,hi,dB,jZ,hi,fp,60],p [bh,z,N,cz,g,l,d,b3,c,r,fY,bx,ct,eQ,dH,eu,b,q,b4] [665470554,jl,1344826920,2368973631,1001464386,lx,bL,1702635567,l3,dr,1270421083,614637913,i4,lD,28742718,i4,jY,5871581463,6],p [iO,ft,z,U,bg,l,d,r,de,e,bx,du,g0,bP,qU,b,hm,q,b4] [bv,bu,675727878,777005318,3008842446,jo,I,cO,558089692,62518385,110908182,1902772202,cy,bB,bw,1058097646,1289379046,6270708714,4],p [iO,ft,z,bg,cz,g,d,r,de,fY,e,bx,q2,qW,g0,bP,b,q,b4] [lD,28742718,jl,888886814,3313374190,1229434439,bL,dr,837134538,2394942416,lx,166362273,i4,cw,86228154,l3,jY,4927180904,6],p [z,N,g,l,d,b1,bj,f,w,c,r,be,eP,iI,bx,ct,b,qL,b5] [ly,ia,lF,ou,1500,847848420,od,jT,li,og,fi,9204438429,oD,79853430,e6,h1,lY,h1,15],p [z,N,g,l,d,bj,f,w,c,r,be,dg,fr,iJ,bx,ct,b,qN,b5] [ly,ia,lF,ou,1500,od,jT,li,og,fi,9204438429,oD,847848420,79853430,e6,h1,lY,h1,15],p [z,N,g,l,d,bj,f,w,c,r,be,dg,fr,bx,ct,dH,b,qP,b5] [ly,ia,lF,ou,1500,od,jT,li,og,fi,9204438429,oD,847848420,e6,h1,79853430,lY,h1,15],p [bh,z,U,g,l,d,bj,b3,w,c,r,g2,bx,ct,eQ,dH,eu,b,b5] [324442311,fO,1925057173,1791186809,dj,300,cX,1266054931,2193971705,fX,cZ,1804441664,312212411,eC,f6,fa,eC,fU,3],p [iO,ft,z,U,g,d,w,r,de,e,bx,du,g0,bP,qU,b,hm,cf,b5] [f6,fa,fO,h6,h2,300,gV,cZ,432533949,dj,ee,1419541054,47912058,fX,eC,fU,963637084,en,3],p [iO,ft,z,U,g,l,d,b3,w,r,de,g2,bx,q2,du,g0,bP,b,b5] [f6,fa,fO,h6,h2,dj,300,2189998675,gV,cZ,432533949,2266413536,ee,eC,cP,47912058,fX,fU,3],p [z,N,g,l,d,b1,bj,f,c,r,bN,gL,rt,bx,ct,b,wL,q,V] [lR,ea,lS,dF,bA,cN,fl,e2,cR,cm,ga,cE,cG,o6,h7,oo,h7,dA,20],p [z,N,g,l,d,bj,f,c,r,bN,gM,j0,ru,bx,ct,b,wO,q,V] [lR,ea,lS,dF,bA,fl,e2,cR,cm,ga,cE,cN,cG,o6,h7,oo,h7,dA,20],p [z,N,g,l,d,bj,f,c,r,bN,gM,j0,bx,ct,j1,b,wR,q,V] [lR,ea,lS,dF,bA,fl,e2,cR,cm,ga,cE,cN,o6,h7,cG,oo,h7,dA,20],p [bC,z,N,cz,g,l,d,b3,c,r,fY,g2,bx,ct,rw,j1,hw,b,V] [818315160,1049447235,jF,721022010,871145847,ff,bL,3280526646,eE,dk,1278921344,1707693012,601094111,e5,er,em,e5,1709219043,6],p [rx,qf,z,y,bg,l,d,r,fC,e,bx,du,g0,cL,wV,b,rv,q,V] [bI,bJ,hS,lv,oK,l0,b2,dd,1868362476,lK,ic,4629629746,1080029340,bQ,bK,i5,3762675730,e0,12],p [rx,qf,z,bg,cz,g,d,r,fC,fY,g2,e,bx,q2,qW,g0,cL,b,V] [bI,bJ,hS,815608866,e0,2535700893,b2,dd,1868362476,4952870063,2864345409,e8,ic,bK,lz,1080029340,bQ,i5,12],p [ry,x,x8,N,ck,bq,x9,bf,l,d,c,r,bN,dX,gM,xa,xb,bt,V] [960485835,-4960156742,1704822848,534023672,3320234650,400404544,1105898420,2962247596,310900288,800,347942600,222508792,5625990252,240006520,88782400,1105898420,2358871970,4343958696,8]]
@[reducible] def c30:List FQ.C:=[p [iK,iL,z,N,g,l,d,b1,bj,f,r,de,bx,ct,iM,bP,eu,b,q,b4] [dC,dB,jm,f9,jE,dR,cF,1242019509,eD,eK,cD,lW,jN,7958877831,862281540,fc,2120047791,jZ,fp,60],p [iK,iL,z,N,g,l,d,bj,f,r,de,bx,ct,gD,bP,eu,qS,b,q,b4] [2043590514,201199026,7095142719,10968577256,7313992713,1744952370,4200,12240245572,2162272838,1172084592,29068764594,8900810187,5802205707,1242019509,1168911660,1715024679,638422431,11110025283,57683885658,42],p [iN,ft,z,U,N,g,l,d,b3,r,de,bx,ct,gD,bP,eu,b,qT,q,b4] [lD,28742718,jl,1736046062,1689739536,1697031109,lx,bL,368399784,dr,2526874074,729608785,422434884,1532270177,l3,i4,jY,948387173,9976601156,6],p [iN,ft,z,N,cz,g,l,d,b3,r,de,fY,bx,ct,qV,bP,eu,b,q,b4] [lD,28742718,jl,1689739536,2196517323,829008078,lx,bL,2564917107,dr,2526874074,868023031,729608785,422434884,cw,l3,i4,jY,6044037771,6],p [iK,iL,z,N,g,l,d,b1,bj,f,w,r,de,bx,ct,iM,bP,eu,b,b5] [oD,79853430,ly,ia,lF,ou,1500,317900472,od,jT,li,fi,9695786529,e6,1961619378,239560290,og,529947948,lY,15],p [iK,iL,z,N,g,l,d,bj,f,w,r,de,bx,ct,gD,bP,eu,qS,b,b5] [1002170001,111794802,3541708296,5466599593,3606703356,876374919,2100,6097045415,1078791190,28833202146,585879567,14591382651,4457384829,2890911252,635800944,687887340,886571250,300416538,5606847582,21],p [iN,ft,z,U,N,g,l,d,b3,w,r,de,bx,ct,gD,bP,eu,b,qT,b5] [f6,fa,fO,799599229,869926968,793494353,dj,300,266952507,3319429649,cZ,1302460917,376095155,217481742,742513972,fX,eC,fU,456179686,3],p [iN,ft,z,U,N,g,l,d,bj,w,r,de,g2,bx,ct,gD,bP,eu,b,b5] [429501429,47912058,1517874984,4490468938,518109653,4472154310,375589251,900,2091671251,7866617696,251091243,3907382751,2737078116,1128285465,652445226,859002858,294808860,508709052,2402934678,9],p [qd,qe,z,N,g,l,d,b1,bj,f,r,fC,bx,ct,iM,cL,hw,b,q,V] [cE,cG,lR,ea,lS,dF,bA,390142717,fl,e2,cm,hK,o6,1054780643,gY,cR,610868643,oo,dA,20],p [qd,qe,z,U,N,cz,g,l,d,b3,r,fC,fY,bx,ct,gD,cL,hw,b,V] [er,em,1049447235,722632944,1733908032,1443654954,966115119,ff,bL,2185856766,dk,2668089270,296128072,778658911,433477008,540014670,eE,e5,1709219043,6],p [qd,qe,z,N,g,l,d,bj,f,r,fC,bx,iM,g0,cL,hw,wU,b,q,V] [155369200,420011410,2448710215,3468517332,2196870275,544075504,1400,4056834128,994078788,389390386,9705107682,2976726143,1881337865,390142717,608899550,79404317,621303635,3988177767,1682384690,14],p [wW,qf,z,N,cz,g,l,d,bj,f,r,fC,bx,ct,qV,cL,hw,b,q,V] [199760400,540014670,3148341705,4351983718,322615698,3096790869,699525648,1800,5731833218,1715049478,500644782,12886360650,3963341013,2520954234,399520800,782870850,900910224,5127657129,1840450332,18]]
end _F6_0
private theorem _k0:FQ.allOk 1 _F6_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F6_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F6_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F6_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F6_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F6_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F6_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F6_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F6_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F6_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F6_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F6_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F6_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F6_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F6_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F6_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F6_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F6_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F6_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F6_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F6_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F6_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F6_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F6_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F6_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F6_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F6_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F6_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F6_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 18 _F6_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 19 _F6_0.c30=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG512x68pd97a308cbb:MixRules62 .psi 512 ⟨1640378946,1206922565,-1733098001,337863939,1035582910,-1373430849,-252113106,0,27831230,5000,27906776,41546485,-559187399,100,56034455,0,4790453⟩ 48656917:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have J9:=h.q.hr;have F3:=h.limit;have F4:=h.cz;have F5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m1,m5,p2,p8⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩
   ·exact _P fun z=>FQ.f15 _k10 0 m1 ezr erz ue kwz J8 Q8 F4 m5 p8 u8 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f15 _k10 1 m1 ezr erz ue kwz J8 Q8 m5 p8 un J6 J1 u8 k9 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 0 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases splitGap53 h.modT (by decide) (258) with m7|m7
      ·exact _P fun z=>FQ.f16 _k11 0 m1 J0 ezr erz J7 F4 h.q.ha J4 J9 J6 m3 m5 m8 m7 F5 hz.hw z
      ·exact _P fun z=>FQ.f16 _k11 1 m1 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m3 m5 m7 F5 hz.hw z
     ·exact _P fun z=>FQ.f16 _k11 2 m1 J0 ezr J5 av erz J7 J4 J9 J2 J6 m3 m5 u7 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,u4⟩|⟨m7,u4,u9⟩
      ·exact _P fun z=>FQ.f16 _k11 3 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m5 m3 m4 az F5 hz.hw z
      ·exact _P fun z=>FQ.f16 _k11 4 m1 ezr ez erz J7 J4 J9 J6 u4 m5 u9 m3 m4 az F5 hz.hw z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·exact _P fun z=>FQ.f16 _k11 5 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 F5 F3 m8 J3 z
     ·exact _P fun z=>FQ.f16 _k11 6 m1 ezr ez J7 J8 Q8 un J6 m3 m5 u7 m4 F5 F3 m8 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k11 7 m1 ez u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 m7 z
      ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k11 9 m1 J5 erz J7 u4 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k11 10 m1 J5 u6 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 z
      ·exact _P fun z=>FQ.f16 _k11 11 m1 J5 erz J7 m7 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k11 13 m1 J5 erz J7 J4 J9 J2 J6 m3 m5 u7 ut u2 F5 m0 F3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero66 with m7|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·rcases h.zero67 with u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 m8 u1)
        ·exact _P fun z=>FQ.f16 _k11 14 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k11 15 m1 ezr erz J7 k8 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k11 16 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k11 17 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k11 18 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
       ·exact _P fun z=>FQ.f16 _k11 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 J5 erz J7 k2 m2 F4 J9 J6 m3 m5 ut F5 m0 F3 m7 z
       ·exact _P fun z=>FQ.f16 _k11 21 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 m7 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 m7 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k11 23 m1 ezr erz J7 J8 Q8 F4 J4 un J6 m3 m5 u2 F5 m7 J3 z
     ·exact _P fun z=>FQ.f16 _k12 0 m1 ezr ez erz J7 Q8 J4 un J6 m3 m5 u7 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·exact _P fun z=>FQ.f16 _k12 1 m1 ez J5 u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 z
     ·exact _P fun z=>FQ.f16 _k12 2 m1 ez J5 u6 erz J7 J4 J9 J6 m3 m5 u7 ut u2 F5 m0 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 3 m1 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k11 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 4 m1 ez erz J7 k2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 5 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 6 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 7 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 8 m1 ezr erz J7 u4 m7 F4 J9 J6 m3 m5 ut F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 10 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k12 12 m1 J5 erz J7 m7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 hz.hw z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 13 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 14 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 hz.hw z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 15 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 10 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k12 16 m1 ezr ez J7 J8 Q8 un J6 m3 m5 u7 m4 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 17 m1 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k11 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 4 m1 ez erz J7 k2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 18 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 6 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 7 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 19 m1 ezr erz J7 u4 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 20 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k12 21 m1 J5 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 22 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 20 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 23 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 20 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k12 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k13 0 m1 ezr ez erz J7 J8 Q8 un J6 m3 m5 u7 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 1 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 1 m1 J0 ezr ez av erz J7 F4 J4 J9 J2 J6 m3 m5 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·obtain ⟨m7,u4⟩:=compatibleZero67x2 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 2 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m5 m3 m4 az F5 hz.hw z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 3 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 F5 F3 m8 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 4 m1 J5 erz J7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 F3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 5 m1 ezr ez erz J7 Q8 F4 J4 un J6 m3 m5 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 6 m1 ez J5 u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 7 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 8 m1 ezr ez erz J7 J8 Q8 F4 un J6 m3 m5 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 2 m4 h.so J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 9 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m5 m3 m1 m8 F5 hz.hw z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·obtain ⟨m7,u4⟩:=compatibleZero67x3 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 10 ezr ez erz J7 F4 J4 J9 J6 m5 u4 m1 m3 m4 az F5 hz.hw z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 11 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m1 m4 F5 F3 m8 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 12 J5 erz J7 F4 J4 J9 J2 J6 m5 m3 ut m1 u2 F5 m0 F3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 13 ezr ez erz J7 Q8 F4 J4 un J6 m5 m3 m1 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 14 ez J5 u6 erz J7 F4 J4 J9 J6 m5 m3 ut m1 u2 F5 m0 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 15 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m1 m4 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 16 ezr ez erz J7 J8 Q8 F4 un J6 m5 m3 m1 u2 F5 F3 J3 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·exact _P fun z=>FQ.f15 _k10 2 ez uv J7 kwz J8 F4 J6 J1 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 3 ez uv J7 kwz J8 J6 J1 m9 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 4 ez m9 uv J7 kwz J8 F4 J6 J1 kz ut m5 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,p2⟩|⟨m1,m5,p2⟩|⟨m1,m5⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·exact _P fun z=>FQ.f16 _k13 17 m5 m8 F7 J5 uv J7 J8 Q8 F4 J1 hg m4 cm F5 uk J3 z
    ·exact _P fun z=>FQ.f16 _k13 18 m5 F7 J5 uv J7 m0 Q8 F4 J1 hg u6 ut m4 cm F5 J3 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·exact _P fun z=>FQ.f17 _k21 0 m5 m8 m4 F7 av J7 J8 Q8 F4 J4 un J1 hg m1 cm F5 J3 z
    ·exact _P fun z=>FQ.f17 _k21 1 m5 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg u6 m1 cm F5 J3 z
  ·rcases hf with m4|m4
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m6,m3,u7⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 19 m1 F7 J5 uv J7 Q8 F4 J1 hg m5 u7 ut m4 cm F5 J3 z
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 m6 m0)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 20 m1 m3 F7 J5 uv J7 Q8 F4 J1 m5 u9 m0 ut m4 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 21 m1 m6 F7 J5 uv J7 Q8 F4 J1 m5 u9 m3 ut m4 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 22 m1 F7 ie uv J7 Q8 F4 J1 m5 u9 ut m6 m3 m4 F5 J3 z
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m6,m3,u7⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f17 _k21 2 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg m5 u7 cm F5 J3 z
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 m6 m0)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k21 3 m1 m3 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m0 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k21 4 m1 m6 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m3 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k21 5 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m6 m3 F5 J3 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 1 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact _P fun z=>FQ.f16 _k13 23 her F7 J5 uv J8 Q8 F4 m9 J1 u6 m1 p2 cm F5 gr J3 z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 0 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 0 m0 m4)
    ·exact _P fun z=>FQ.f17 _k21 6 J0 her J5 av uv J7 J8 Q8 F4 m8 m4 p2 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k21 7 J0 her J5 av uv J7 J8 Q8 F4 p2 m9 m1 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k21 8 J0 her J5 av uv J7 h.b0 Q8 F4 m5 m9 m1 cm F5 gr J3 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u0|u0
  ·specialize eqn2 u0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 0 F7 av J8 Q8 F4 hL F0 J4 J6 J1 hg m3 wax1 hs m4 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 9 F7 ie uv J8 F4 hL J6 J1 hg u4 wax1 ut hs m4 F5 m7 J3 z
     ·obtain ⟨m7,u4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 1 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 1 F7 av J8 Q8 F4 F0 J4 J6 J1 hg k4 wax1 wax3 hs m4 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 10 F7 ie uv J8 F4 J6 J1 hg k1 wax1 wax3 ut hs m4 F5 m7 J3 z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 2 F7 av J8 Q8 F4 F0 J4 J6 J1 hg k4 wax1 hs m4 wax3 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 11 u0 F7 ie uv J8 F4 J6 J1 k1 wax1 ut hs wax3 m4 F5 m0 J3 z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 3 u0 F7 av ue J8 Q8 F4 un J6 J1 rv hs m4 u7 wax2 lmu2 F5 J3 z
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
     ·rcases step53 w (0) with m2|m2
      ·exact _P fun z=>FQ.f16 _k14 0 u0 hk ue J8 Q8 F4 J6 J1 wax0 u7 wax2 F5 m7 uk re m2 z
      ·rcases h.uCases with u1|⟨u1,k8,n2,n6,n7⟩
       ·rcases step53 i (0) with k0|k0
        ·exact _P fun z=>FQ.f16 _k14 1 u0 m2 F7 Q8 F4 J4 J6 J1 hs wax0 u7 wax2 k0 F5 u1 J3 z
        ·exact _P fun z=>FQ.f16 _k14 2 u0 hk k0 F7 Q8 F4 J6 J1 wax0 u7 wax2 F5 m7 u1 J3 re z
       ·rcases h.cash67 with k0|⟨k0,n3⟩
        ·exact False.elim (FQ.f1 _k0 0 k8 k0)
        ·exact _P fun z=>FQ.f17 _k21 12 u0 hk h.q.hv.2 ue F4 J6 J1 u1 n2 wax0 u7 wax2 n3 F5 m7 uk J3 z
     ·have vr:=hv m7
      rcases nearDiv53 nuq2 with m2|⟨m2,k2⟩
      ·exact _P fun z=>FQ.f17 _k21 13 u0 m7 F7 h.q.hv.2 Q8 F4 J6 J1 hs wax0 u7 wax2 m4 F5 m2 p4 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with u1|u1
       ·exact False.elim (FQ.f2 _k1 0 vr u1 J3)
       ·exact _P fun z=>FQ.f16 _k14 3 u0 m7 F7 J8 Q8 F4 J6 J1 u1 hs wax0 u7 wax2 F5 p4 J3 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f19 _k30 0 y2 y F7 av J8 Q8 F4 hL F0 J4 J1 u0 hs m4 m0 cm lmu2 F5 J3 z
    ·exact _P fun z=>FQ.f19 _k30 1 y2 y F7 av J8 Q8 F4 F0 J4 J1 u0 hs m4 m0 cm lmu2 lmu F5 J3 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 2 y2 y F7 ie av J8 Q8 F4 un J1 u0 hs m6 m4 cm lmu F5 m0 J3 z
     ·exact _P fun z=>FQ.f18 _k29 4 y2 y F7 ie uv Q8 F4 J1 u0 ut hs m4 m6 cm lmu2 F5 m0 J3 z
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 3 y2 y F7 av ue J8 Q8 F4 un J1 u0 rv hs m6 m8 cm lmu F5 J3 z
     ·exact _P fun z=>FQ.f18 _k29 5 y2 y F7 uv ue J8 F4 J1 u0 rv ut hs m0 m8 m6 cm F5 J3 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F6:=h.b0;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u0|⟨u0,k3⟩|⟨u0,k3⟩|⟨u0,k3⟩
  ·have extra:=mainY u0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 14 wax0 high.eq F7 av hw la F6 F4 wax1 J4 J6 J1 hg u3 wax2 ut J3 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with m0|⟨m0,m8,u6,u2,p7⟩
    ·exact _P fun z=>FQ.f17 _k21 15 wax0 high.eq av la J7 J8 F6 Q8 F4 F0 J6 J1 hg m9 wax1 m0 J3 z
    ·exact _P fun z=>FQ.f17 _k21 16 wax0 high.eq F7 uv J7 J8 F4 J6 J1 m8 u6 hg m9 wax1 F5 um J3 z
   ·obtain ⟨m4,m9,u3,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 17 wax0 high.eq F7 av la J8 F6 F4 wax1 J4 J6 J1 hg u8 wax3 ut J3 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m0|⟨m0,m8,u6,u2,p7⟩
    ·rcases step53 r (358) with m6|m6
     ·rcases splitGap53 h.q.hp (by decide) (178) with m7|m7
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 4 wax0 high.eq F7 J5 F6 J4 F0 hg m7 J3)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 5 wax0 high.eq F7 ie F6 J4 F0 hg m7 m6)
     ·rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·exact _P fun z=>FQ.f17 _k21 18 wax0 u0 high.eq m6 F7 la J7 J8 Q8 F4 J6 J1 wax2 u3 m7 m0 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with m2|m2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq u4 k1 hg m2 J3)
       ·exact _P fun z=>FQ.f17 _k21 19 wax0 u0 u4 m7 high.eq J0 ie J7 J8 Q8 F4 J6 wax2 u3 m2 F5 m0 z
    ·exact _P fun z=>FQ.f17 _k21 20 wax0 high.eq F7 uv J7 J8 F4 J6 J1 m8 u6 hg wax2 u3 F5 um J3 z
   ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
    ·rcases h.cash67 with m0|⟨m0,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m0)
     ·obtain ⟨m6,m3,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·rcases splitGap53 h.modT (by decide) (174) with m2|m2
       ·exact _P fun z=>FQ.f17 _k21 21 wax0 u0 high.eq lm J0 av F4 wax1 F0 J6 u7 wax2 m8 m2 F5 m7 J3 z
       ·exact _P fun z=>FQ.f17 _k21 22 wax0 u0 high.eq lm J0 J5 av F4 wax1 J4 J6 u7 wax2 m2 F5 J3 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 m4 p3)
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with m6|m6
     ·exact _P fun z=>FQ.f17 _k21 23 wax0 u0 high.eq J5 m9 F4 wax1 J4 J6 u6 wax2 ut u3 u8 F5 m4 m6 z
     ·exact _P fun z=>FQ.f17 _k22 0 wax0 u0 high.eq m6 av Q8 F4 wax1 un J6 u6 wax2 u3 u8 F5 J3 high.w2 z
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m6|⟨m6,m3,u7,k4,p5,n1⟩
     ·exact _P fun z=>FQ.f17 _k22 1 wax0 u0 high.eq lm F4 wax1 F0 J6 m9 u6 wax2 ut u8 F5 m4 m6 J3 z
     ·exact False.elim (FQ.f6 _k5 0 m6 m3 J8 u3 J3 high.w2)
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 2 wax0 u0 high.eq lm ie F4 wax1 J4 J6 u6 wax2 ut m9 u8 F5 m4 J3 z
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 2 wax0 u0 high.eq lm ie F4 wax1 J4 J6 u6 wax2 ut m9 u8 F5 m4 J3 z
   ·rcases se u0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k22 3 u0 high.eq lm J0 J5 av uv J7 F4 J6 m3 y7 wax0 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 4 u0 high.eq J5 J7 F4 J4 J6 m8 y7 ut wax0 u3 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 5 u0 high.eq lm ie J7 F4 J6 m8 y7 ut high.w5 wax0 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 6 u0 high.eq lm ie J7 F4 J4 J6 m8 y7 ut wax0 m9 u8 F5 m4 J3 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 6 u0 high.eq lm ie J7 F4 J4 J6 m8 y7 ut wax0 m9 u8 F5 m4 J3 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k22 7 u0 high.eq lm J0 J5 av uv J7 F4 J6 wax1 m3 ge8 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 8 u0 high.eq J5 J7 F4 J4 J6 wax1 m8 ut ge8 u3 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 9 u0 high.eq lm ie J7 F4 J6 wax1 m8 ut high.w5 ge8 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 10 u0 high.eq lm ie J7 F4 J4 J6 wax1 m8 ut ge8 m9 u8 F5 m4 J3 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 10 u0 high.eq lm ie J7 F4 J4 J6 wax1 m8 ut ge8 m9 u8 F5 m4 J3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u0 with m4|⟨m4,m9⟩|m4
   ·exact _P fun z=>FQ.f17 _k22 11 u0 high.eq k3 F7 av la J7 J8 F6 F4 J4 J1 y2 y ut m4 J3 z
   ·exact _P fun z=>FQ.f17 _k22 12 m4 u0 high.eq k3 F7 av la J8 F6 F4 m9 J4 J1 y2 y ut J3 z
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2,p7⟩|⟨m0,m8,u6,u2,p7⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·rcases splitGap53 h.q.hp (by decide) (340) with m2|m2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 u0 lm J5 J4 F0 m2 J3)
       ·rcases h.uCases with u1|⟨u1,k8,n2,n6,n7⟩
        ·rcases step53 T (355) with k0|k0
         ·rcases splitGap53 h.modT (by decide) (88) with u5|u5
          ·rcases step53 p (286) with k6|k6
           ·rcases step53 b (0) with k5|k5
            ·exact _P fun z=>FQ.f17 _k22 13 u0 high.eq k3 lm J0 J7 F4 y2 y m4 m2 m3 u5 k5 m7 u1 k6 z
            ·exact _P fun z=>FQ.f17 _k22 14 u0 high.eq k3 lm k5 J7 F4 y2 y m4 m2 m3 u5 F5 m7 u1 J3 z
           ·rcases step53 b (0) with k5|k5
            ·exact _P fun z=>FQ.f17 _k22 15 u0 high.eq k3 lm J0 J7 J8 F4 y2 y m4 m2 m3 k5 m7 u1 J3 z
            ·exact _P fun z=>FQ.f17 _k22 16 u0 high.eq k3 lm k5 k6 J7 F4 y2 y m4 m2 m3 F5 m7 u1 J3 z
          ·exact False.elim (FQ.f2 _k1 1 un u5 k0)
         ·rcases step53 k (724) with u5|u5
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 high.eq u0 lm J5 ie J4 m4 u5)
          ·exact _P fun z=>FQ.f17 _k22 17 u0 high.eq k3 lm J0 k0 u5 J7 F4 y2 y m4 m2 F5 m7 u1 J3 z
        ·rcases splitGap53 h.q.hp (by decide) (341) with k0|k0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 9 u0 lm J5 J4 n2 k0 J3)
         ·exact _P fun z=>FQ.f17 _k22 18 u0 high.eq k3 J0 J5 ie J7 F4 y2 y m4 k0 high.w5 m3 F5 m7 um z
      ·exact False.elim (FQ.f1 _k0 0 m0 p3)
    ·rcases splitGap53 h.q.hp (by decide) (340) with m6|m6
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 u0 lm J5 J4 F0 m6 J3)
     ·rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·rcases step53 a (0) with m2|m2
       ·exact _P fun z=>FQ.f17 _k22 19 u0 high.eq k3 lm J7 F4 y2 y m4 m6 ut u2 F5 m0 m2 m7 high.w2 z
       ·exact _P fun z=>FQ.f17 _k22 20 u0 high.eq k3 m2 J7 m8 F4 y2 y m4 ut u6 u2 F5 m0 m7 J3 z
      ·exact _P fun z=>FQ.f17 _k22 21 u0 u4 m7 high.eq k3 J5 J7 Q8 F4 y2 y m4 u2 F5 p4 J3 high.w2 z
    ·rcases h.vCases with m6|⟨m6,m3,u7,k4,p5,n1⟩
     ·rcases step53 b (0) with m7|m7
      ·rcases step53 i (0) with m2|m2
       ·rcases step53 k (725) with u1|u1
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 10 high.eq u0 lm m8 m4 m2 m6 u1)
        ·exact _P fun z=>FQ.f17 _k22 22 u0 high.eq k3 lm u1 J7 J8 F4 F0 y2 y ut u2 m7 m0 m6 J3 z
       ·exact False.elim (FQ.f3 _k2 2 m2 m8 m6 J3)
      ·exact False.elim (FQ.f4 _k3 0 m7 m8 F5 m6 J3)
     ·exact False.elim (FQ.f6 _k5 0 m6 m3 J8 u6 J3 high.w2)
    ·exact _P fun z=>FQ.f17 _k22 23 u0 high.eq k3 lm ie J7 F4 J4 y2 y m4 ut m8 u2 F5 m0 J3 z
    ·exact _P fun z=>FQ.f17 _k22 23 u0 high.eq k3 lm ie J7 F4 J4 y2 y m4 ut m8 u2 F5 m0 J3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u0 with m4|⟨m4,m9,u3⟩|m4
   ·exact _P fun z=>FQ.f17 _k23 0 u0 high.eq F7 av la J7 J8 F6 F4 J4 J1 y2 y k3 ut m4 J3 z
   ·exact _P fun z=>FQ.f17 _k23 1 m4 u0 high.eq lm F7 av la J8 F6 F4 m9 J1 y2 y k3 ut J3 z
   ·exact _P fun z=>FQ.f17 _k23 2 u0 high.eq lm J0 J5 av J7 Q8 F4 F0 y2 y m4 k3 F5 J3 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k23 3 high.eq lm F7 av la J7 J8 F4 J1 y2 y ut u0 k3 F5 J3 high.w2 z
theorem cashG512x68p9e20c25c59:MixRules62 .psi 512 ⟨1642020581,1206375063,-1732580043,337305552,1035715074,-1373004627,-254772275,0,32756540,2746014253,27899027,41732139,-560333261,100,56523228,0,5323562⟩ 47722381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have J9:=h.q.hr;have F3:=h.limit;have F4:=h.cz;have F5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m1,m5,p2,p8⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩
   ·exact _P fun z=>FQ.f15 _k10 5 m1 ezr erz ue kwz J8 Q8 F4 m5 p8 u8 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f15 _k10 6 m1 ezr erz ue kwz J8 Q8 m5 p8 un J6 J1 u8 k9 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 0 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·exact _P fun z=>FQ.f16 _k14 4 m1 J0 ezr J5 av erz J7 F4 J4 J9 J2 J6 m3 m5 m8 F5 z
     ·exact _P fun z=>FQ.f16 _k14 5 m1 J0 ezr J5 av erz J7 J4 J9 J2 J6 m3 m5 u7 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,u4⟩|⟨m7,u4,u9⟩
      ·exact _P fun z=>FQ.f16 _k14 6 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m5 m3 m4 az F5 hz.hw z
      ·exact _P fun z=>FQ.f16 _k14 7 m1 ezr ez erz J7 J4 J9 J6 u4 m5 u9 m3 m4 az F5 hz.hw z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·exact _P fun z=>FQ.f16 _k14 8 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 F5 F3 m8 J3 z
     ·exact _P fun z=>FQ.f16 _k14 9 m1 ezr ez J7 J8 Q8 un J6 m3 m5 u7 m4 F5 F3 m8 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k14 10 m1 ez u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 m7 z
      ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k14 12 m1 J5 erz J7 u4 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k14 13 m1 J5 u6 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 z
      ·exact _P fun z=>FQ.f16 _k14 14 m1 J5 erz J7 m7 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k14 16 m1 J5 erz J7 J4 J9 J2 J6 m3 m5 u7 ut u2 F5 m0 F3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero66 with m7|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·rcases h.zero67 with u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 m8 u1)
        ·exact _P fun z=>FQ.f16 _k14 17 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k14 18 m1 ezr erz J7 k8 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k14 19 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k14 20 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
        ·exact _P fun z=>FQ.f16 _k14 21 m1 ezr erz J7 u1 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 m7 z
       ·exact _P fun z=>FQ.f16 _k14 22 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 23 m1 J5 erz J7 k2 m2 F4 J9 J6 m3 m5 ut F5 m0 F3 m7 z
       ·exact _P fun z=>FQ.f16 _k15 0 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 m7 z
       ·exact _P fun z=>FQ.f16 _k15 1 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 m7 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k15 2 m1 ezr erz J7 J8 Q8 F4 J4 un J6 m3 m5 u2 F5 m7 J3 z
     ·exact _P fun z=>FQ.f16 _k15 3 m1 ezr ez erz J7 Q8 J4 un J6 m3 m5 u7 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·exact _P fun z=>FQ.f16 _k15 4 m1 ez J5 u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 z
     ·exact _P fun z=>FQ.f16 _k15 5 m1 ez J5 u6 erz J7 J4 J9 J6 m3 m5 u7 ut u2 F5 m0 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 6 m1 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k14 22 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 7 m1 ez erz J7 k2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 9 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 10 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 11 m1 ezr erz J7 u4 m7 F4 J9 J6 m3 m5 ut F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 13 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k15 15 m1 J5 erz J7 m7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 hz.hw z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 16 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 17 m1 J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 hz.hw z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 18 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 13 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k15 19 m1 ezr ez J7 J8 Q8 un J6 m3 m5 u7 m4 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,m3⟩|⟨m6,m3,u7⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u4⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 20 m1 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k14 22 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 7 m1 ez erz J7 k2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 21 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 9 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 10 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k15 22 m1 ezr erz J7 u4 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k16 0 m1 J5 erz J7 m7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k16 1 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k16 2 m1 ezr erz J7 m7 F4 J9 J6 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k14 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 12 m1 ez J5 erz J7 k2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k15 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k15 14 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k14 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k16 3 m1 ezr ez erz J7 J8 Q8 un J6 m3 m5 u7 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 1 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 4 m1 J0 ezr ez av erz J7 F4 J4 J9 J2 J6 m3 m5 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·obtain ⟨m7,u4⟩:=compatibleZero67x2 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k16 5 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m5 m3 m4 az F5 hz.hw z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 6 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 F5 F3 m8 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 7 m1 J5 erz J7 F4 J4 J9 J2 J6 m3 m5 ut u2 F5 m0 F3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 8 m1 ezr ez erz J7 Q8 F4 J4 un J6 m3 m5 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 9 m1 ez J5 u6 erz J7 F4 J4 J9 J6 m3 m5 ut u2 F5 m0 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 10 m1 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m4 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 11 m1 ezr ez erz J7 J8 Q8 F4 un J6 m3 m5 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 2 m4 h.so J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 12 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m5 m3 m1 m8 F5 hz.hw z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·obtain ⟨m7,u4⟩:=compatibleZero67x3 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k16 13 ezr ez erz J7 F4 J4 J9 J6 m5 u4 m1 m3 m4 az F5 hz.hw z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 14 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m1 m4 F5 F3 m8 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 15 J5 erz J7 F4 J4 J9 J2 J6 m5 m3 ut m1 u2 F5 m0 F3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 16 ezr ez erz J7 Q8 F4 J4 un J6 m5 m3 m1 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 17 ez J5 u6 erz J7 F4 J4 J9 J6 m5 m3 ut m1 u2 F5 m0 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 18 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m1 m4 u2 F5 F3 J3 z
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 19 ezr ez erz J7 J8 Q8 F4 un J6 m5 m3 m1 u2 F5 F3 J3 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·exact _P fun z=>FQ.f15 _k10 7 ez uv J7 kwz J8 F4 J6 J1 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 8 ez uv J7 kwz J8 J6 J1 m9 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 9 ez m9 uv J7 kwz J8 F4 J6 J1 kz ut m5 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J4:=h.q.hv.1;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,p2⟩|⟨m1,m5,p2⟩|⟨m1,m5⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·exact _P fun z=>FQ.f16 _k16 20 m5 m8 F7 h.q.hv.2 ie uv J7 J8 Q8 F4 J1 hg m4 cm F5 uk z
    ·exact _P fun z=>FQ.f16 _k16 21 m5 F7 ie J7 m0 J8 F4 J2 J1 hg u6 ut m4 cm F5 um z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·exact _P fun z=>FQ.f17 _k23 4 m5 m8 m4 F7 av J7 J8 Q8 F4 J4 un J2 J1 hg m1 cm F5 z
    ·exact _P fun z=>FQ.f17 _k23 5 m5 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 hg u6 m1 cm F5 z
  ·rcases hf with m4|m4
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m6,m3,u7⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f16 _k16 22 m1 F7 ie J7 J8 F4 J2 J1 hg m5 u7 ut m4 cm F5 um z
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 m6 m0)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k16 23 m1 m3 F7 ie J7 J8 F4 J2 J1 m5 u9 m0 ut m4 F5 um z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k17 0 m1 m6 F7 ie J7 J8 F4 J2 J1 m5 u9 m3 ut m4 F5 um z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k17 1 m1 F7 ie J7 J8 F4 J2 J1 m5 u9 ut m6 m3 m4 F5 um z
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m6,m3,u7⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f17 _k23 6 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 hg m5 u7 cm F5 z
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 1 m6 m0)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 7 m1 m3 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m5 u9 m0 F5 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 8 m1 m6 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m5 u9 m3 F5 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 9 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m5 u9 m6 m3 F5 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 1 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact _P fun z=>FQ.f16 _k17 2 F7 ie h.b0 F4 m9 J2 J1 hg u6 m1 ut p2 cm F5 gr um z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 0 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 0 m0 m4)
    ·exact _P fun z=>FQ.f17 _k23 10 J0 her ie av uv J7 h.b0 F4 m8 ut m4 p2 cm F5 gr um hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k23 11 J0 ie av uv J7 h.b0 F4 hg p2 m9 ut m1 cm F5 gr um hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k23 12 J0 ie av uv J7 J8 F4 hg m5 m9 ut m1 cm F5 gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J2:=h.q.he.1;have J4:=h.q.hv.1;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u0|u0
  ·specialize eqn2 u0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 6 F7 av J8 Q8 F4 hL F0 J4 J2 J6 J1 hg m3 wax1 hs m4 F5 m6 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 13 F7 ie J8 F4 hL J2 J6 J1 hg u4 wax1 ut hs m4 F5 m7 um z
     ·obtain ⟨m7,u4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 1 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 7 F7 av J8 Q8 F4 F0 J4 J2 J6 J1 hg k4 wax1 wax3 hs m4 F5 m6 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 14 F7 ie J8 F4 J2 J6 J1 hg k1 wax1 wax3 ut hs m4 F5 m7 um z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 8 F7 av J8 Q8 F4 F0 J4 J2 J6 J1 hg k4 wax1 hs m4 wax3 F5 m6 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 15 u0 F7 ie J8 F4 J2 J6 J1 k1 wax1 ut hs wax3 m4 F5 m0 um z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 9 u0 F7 ie J8 Q8 F4 F0 un J2 J6 J1 ur hs m4 u7 wax2 lmu2 F5 z
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     exact _P fun z=>FQ.f16 _k17 3 u0 F7 ie J8 Q8 F4 un J2 J6 J1 ur hs wax0 u7 wax2 F5 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f19 _k30 4 y2 y F7 av J8 Q8 F4 hL F0 J4 J2 J1 u0 hs m4 m0 cm lmu2 F5 z
    ·exact _P fun z=>FQ.f19 _k30 5 y2 y F7 av J8 Q8 F4 F0 J4 J2 J1 u0 hs m4 m0 cm lmu2 lmu F5 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 6 y2 y F7 ie av J8 Q8 F4 un J2 J1 u0 hs m6 m4 cm lmu F5 m0 z
     ·exact _P fun z=>FQ.f18 _k29 10 y2 y F7 ie J8 F4 J2 J1 u0 ut hs m4 m6 cm lmu2 F5 m0 um z
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 7 y2 y F7 ie av J8 Q8 F4 F0 J2 J1 u0 ur hs m6 m4 cm lmu F5 z
     ·exact _P fun z=>FQ.f18 _k29 11 y2 y F7 ie J8 Q8 F4 un J2 J1 u0 ur hs m0 m4 m6 cm F5 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F6:=h.b0;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u0|⟨u0,k3⟩|⟨u0,k3⟩|⟨u0,k3⟩
  ·have extra:=mainY u0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 16 wax0 high.eq F7 ie av hw la F6 Q8 F4 wax1 J4 J6 J1 hg u3 wax2 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with m0|m0
    ·rcases step53 r (460) with m6|m6
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 11 wax0 high.eq F7 J5 F6 J4 F0 hg m6)
     ·exact _P fun z=>FQ.f17 _k23 17 wax0 high.eq m6 F7 av la J7 F6 F4 J4 J6 J1 hg m9 wax1 ut m0 z
    ·rcases h.uCases with m6|⟨m6,m3,u7,k4,p5⟩
     ·exact _P fun z=>FQ.f16 _k17 4 wax0 u0 F7 ie J7 J8 Q8 F4 J2 J6 J1 m9 wax1 m0 F5 m6 z
     ·rcases step53 r (462) with m7|m7
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 12 wax0 high.eq F7 ie F6 J4 u7 hg m0 m7)
      ·exact _P fun z=>FQ.f16 _k17 5 wax0 u0 m7 F7 uv J7 J8 F4 J2 J6 J1 m6 m3 m9 wax1 F5 z
   ·obtain ⟨m4,m9,u3,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 18 wax0 high.eq F7 av la J8 F6 Q8 F4 wax1 J4 J2 J6 J1 hg u8 wax3 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (178) with m6|m6
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 4 wax0 high.eq F7 J5 F6 J4 F0 hg m6 h.q.he.2)
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 5 wax0 high.eq F7 ie F6 J4 F0 hg m6 m0)
    ·rcases h.uCases with m6|⟨m6,m3,u7,k4,p5⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with m7|m7
      ·rcases h.vCases with m2|⟨m2,k2,n4,n8,Q0,Q3⟩
       ·exact _P fun z=>FQ.f17 _k23 19 wax0 high.eq m0 la J7 J8 F6 Q8 F4 J6 J1 hg wax2 u3 m7 m2 m6 z
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq k2 n8 hg m7 h.q.he.2)
      ·rcases step53 w (666) with m2|m2
       ·exact _P fun z=>FQ.f16 _k17 6 wax0 u0 ie J7 J8 Q8 F4 J2 J6 J1 wax2 u3 m7 F5 m6 m2 z
       ·exact _P fun z=>FQ.f16 _k17 7 wax0 u0 m2 F7 ie J7 F6 Q8 F4 J4 J2 J6 J1 wax2 u3 m6 z
     ·rcases step53 k (333) with m7|m7
      ·rcases step53 e (0) with m2|m2
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 13 wax0 high.eq F7 ie F6 J4 u7 hg m7 m2)
       ·exact _P fun z=>FQ.f17 _k23 20 wax0 high.eq m2 F7 J7 F6 F4 J4 J6 J1 m3 u7 hg wax2 u3 m7 um z
      ·rcases h.fix with m2|⟨m2,k2,n4⟩
       ·exact False.elim (FQ.f1 _k0 0 m3 m2)
       ·rcases h.cash67 with u1|⟨u1,k8⟩
        ·exact False.elim (FQ.f1 _k0 0 m3 u1)
        ·rcases step53 r (360) with k0|k0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 wax0 high.eq m7 u7 hg k0)
         ·exact _P fun z=>FQ.f17 _k23 21 wax0 u0 high.eq m7 k0 J7 J8 F4 J2 J6 J1 wax2 u3 k8 F5 k2 um z
   ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
    ·rcases h.cash67 with m0|⟨m0,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m0)
     ·obtain ⟨m6,m3,u7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with m7|m7
      ·exact _P fun z=>FQ.f17 _k23 22 wax0 u0 high.eq lm J0 ie av F4 wax1 F0 J6 u7 wax2 m8 m7 F5 high.w2 z
      ·rcases h.uCases with m2|⟨m2,k2,n4,n8,Q0⟩
       ·rcases splitGap53 h.modT (by decide) (170) with u1|u1
        ·rcases step53 p (658) with k0|k0
         ·rcases step53 a (1) with u5|u5
          ·exact False.elim (FQ.f11 (x10:=0) _k9 15 wax0 high.eq u0 J8 un J2 m7 m8 u1 k0 u5)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k6|k6
           ·exact False.elim (FQ.f2 _k1 2 u5 k6 ay)
           ·rcases step53 k (426) with k5|k5
            ·exact False.elim (FQ.f11 _k9 16 wax0 high.eq u0 lm ie J4 un high.w5 m8 u1 k5 k0)
            ·exact _P fun z=>FQ.f17 _k23 23 wax0 u0 high.eq k5 ie J8 F4 wax1 J2 J6 u7 wax2 m8 u1 F5 m2 k0 z
         ·rcases step53 k (426) with u5|u5
          ·exact _P fun z=>FQ.f17 _k24 0 wax0 u0 high.eq ie F4 wax1 J4 J6 u7 wax2 m7 high.w5 m8 u1 F5 u5 m2 z
          ·exact _P fun z=>FQ.f17 _k24 1 wax0 u0 high.eq u5 ie J8 F4 wax1 J2 J6 u7 wax2 m7 m8 u1 F5 m2 z
        ·rcases step53 k (426) with k0|k0
         ·exact _P fun z=>FQ.f17 _k24 2 wax0 u0 high.eq J0 ie F4 wax1 J4 J6 u7 wax2 m7 high.w5 m8 F5 k0 m2 z
         ·rcases step53 T (686) with u5|u5
          ·rcases splitGap53 h.modT (by decide) (171) with k6|k6
           ·exact _P fun z=>FQ.f17 _k24 3 wax0 u0 high.eq k0 ie J8 F4 wax1 J2 J6 u7 wax2 m7 m8 k6 F5 m2 z
           ·exact False.elim (FQ.f2 _k1 3 un k6 u5)
          ·rcases splitGap53 h.modT (by decide) (171) with k6|k6
           ·exact False.elim (FQ.f2 _k1 4 u5 k6 m2)
           ·exact _P fun z=>FQ.f17 _k24 4 wax0 u0 high.eq J0 k0 ie J8 F4 wax1 J2 J6 u7 wax2 m7 k6 F5 m2 z
       ·rcases splitGap53 h.q.hp (by decide) (171) with u1|u1
        ·exact _P fun z=>FQ.f17 _k24 5 wax0 u0 high.eq lm J0 ie uv F4 wax1 J6 n4 u7 wax2 m8 u1 F5 um z
        ·exact _P fun z=>FQ.f17 _k24 6 wax0 u0 high.eq J0 ie uv F4 wax1 J2 J6 m2 u7 wax2 u1 high.w5 m8 F5 z
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with m6|m6
     ·exact _P fun z=>FQ.f17 _k24 7 wax0 u0 high.eq ie F4 wax1 F0 J4 J6 u6 wax2 ut u8 m6 F5 m4 high.w2 z
     ·rcases step53 p (1679) with m7|m7
      ·exact _P fun z=>FQ.f17 _k24 8 wax0 u0 high.eq ie m9 J8 F4 wax1 J6 u6 wax2 m6 ut u8 F5 m4 m7 z
      ·exact _P fun z=>FQ.f17 _k24 9 wax0 u0 high.eq m7 ie m9 J8 F4 wax1 J2 J6 u6 wax2 m6 ut F5 m4 z
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m6|⟨m6,m3,u7,k4,p5,n1⟩
     ·exact _P fun z=>FQ.f17 _k24 10 wax0 u0 high.eq lm J8 F4 wax1 F0 J6 m9 u6 wax2 ut u8 F5 m4 m6 z
     ·exact False.elim (FQ.f6 _k5 0 m6 m3 J8 u3 h.q.he.2 high.w2)
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 11 wax0 u0 high.eq lm ie F4 wax1 J4 J2 J6 u6 wax2 ut m9 u8 F5 m4 z
    ·obtain ⟨m0,m8,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 11 wax0 u0 high.eq lm ie F4 wax1 J4 J2 J6 u6 wax2 ut m9 u8 F5 m4 z
   ·rcases se u0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 12 u0 high.eq lm J0 ie av J7 J8 F4 J2 J6 m3 y7 wax0 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 13 u0 high.eq ie J7 m9 F4 J4 J2 J6 m8 y7 ut wax0 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 14 u0 lm ie J7 J8 F4 J6 m9 m8 y7 ut high.w5 wax0 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 15 u0 high.eq lm ie J7 F4 J4 J2 J6 m8 y7 ut wax0 m9 u8 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 15 u0 high.eq lm ie J7 F4 J4 J2 J6 m8 y7 ut wax0 m9 u8 F5 m4 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 16 u0 high.eq lm J0 ie av J7 J8 F4 J2 J6 wax1 m3 ge8 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 17 u0 high.eq ie J7 m9 F4 J4 J2 J6 wax1 m8 ut ge8 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 18 u0 lm ie J7 J8 F4 J6 m9 wax1 m8 ut high.w5 ge8 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 u0 high.eq lm ie J7 F4 J4 J2 J6 wax1 m8 ut ge8 m9 u8 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 u0 high.eq lm ie J7 F4 J4 J2 J6 wax1 m8 ut ge8 m9 u8 F5 m4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u0 with m4|⟨m4,m9⟩|m4
   ·exact _P fun z=>FQ.f17 _k24 20 u0 high.eq k3 F7 av la J7 J8 F6 Q8 F4 J4 J2 J1 y2 y m4 z
   ·exact _P fun z=>FQ.f17 _k24 21 m4 u0 high.eq k3 F7 av la J8 F6 Q8 F4 m9 J4 J2 J1 y2 y z
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2,p7⟩|⟨m0,m8,u6,u2,p7⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·exact _P fun z=>FQ.f17 _k24 22 u0 high.eq k3 lm J0 ie av J7 J8 F4 J2 y2 y m4 m3 F5 high.w2 z
    ·exact _P fun z=>FQ.f17 _k24 23 u0 high.eq k3 ie J7 m8 F4 J4 J2 y2 y m4 ut u2 F5 m0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 0 u0 k3 lm ie J7 J8 F4 m8 y2 y m4 ut high.w5 u2 F5 m0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 1 u0 high.eq k3 lm ie J7 F4 J4 J2 y2 y m4 ut m8 u2 F5 m0 z
    ·exact _P fun z=>FQ.f17 _k25 1 u0 high.eq k3 lm ie J7 F4 J4 J2 y2 y m4 ut m8 u2 F5 m0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u0 with m4|⟨m4,m9,u3⟩|m4
   ·exact _P fun z=>FQ.f17 _k25 2 u0 high.eq F7 av la J7 J8 F6 Q8 F4 J4 J2 J1 y2 y k3 m4 z
   ·exact _P fun z=>FQ.f17 _k25 3 u0 high.eq lm F7 av la J8 Q8 F4 m9 J2 J1 y2 y k3 F5 high.w2 z
   ·exact _P fun z=>FQ.f17 _k25 4 u0 high.eq lm J0 ie av J7 Q8 F4 F0 J2 y2 y m4 k3 F5 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k25 5 high.eq lm F7 av la J7 J8 Q8 F4 J2 J1 y2 y u0 k3 F5 high.w2 z
theorem cashG64x68pc00a6ed276:MixRules62 .psi 64 ⟨1660117325,1200339612,-1726870284,349815745,1018506370,-1368306115,-275252656,0,43492825,1248135780,27813599,38862536,-536790404,100,50050568,0,30000815⟩ 11097800:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have J9:=h.q.hr;have F3:=h.limit;have F4:=h.cz;have F5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m1,m5,p2,p8⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩
   ·exact _P fun z=>FQ.f15 _k10 10 m1 ezr erz ue kwz J8 Q8 F4 m5 p8 u8 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f15 _k10 11 m1 ezr erz ue kwz J8 Q8 m5 p8 un J6 J1 u8 k9 F5 z
  ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u3⟩
   ·rcases h.fix with m0|⟨m0,m8,u6⟩
    ·rcases h.noGPay with m6|⟨m6,m3⟩|m6
     ·exact _P fun z=>FQ.f16 _k17 8 m1 m6 J5 erz J7 F4 J4 J2 J6 J1 m9 m5 ut az F5 m0 z
     ·exact False.elim (FQ.f1 _k0 0 m6 m0)
     ·rcases h.zeros60 with ⟨m7,u4⟩|⟨m7,u4⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact _P fun z=>FQ.f16 _k17 9 m1 ezr ez J7 J8 Q8 F4 un J6 m9 m5 m6 F5 F3 u4 J3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·exact _P fun z=>FQ.f16 _k17 10 m1 ez u9 erz J7 F4 J4 J9 J6 m9 m5 ut k1 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k17 11 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k17 12 m1 J5 erz J7 k2 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 re z
       ·exact _P fun z=>FQ.f16 _k17 13 m1 J5 u9 erz J7 m2 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 z
       ·exact _P fun z=>FQ.f16 _k17 14 m1 J5 erz J7 m2 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 re z
       ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
      ·rcases h.zero66 with m2|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·rcases h.zero67plus with u1|u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k17 16 m1 ezr erz J7 J8 Q8 F4 J9 un J6 m9 m5 k1 F5 u1 m2 z
        ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k17 18 m1 J5 erz J7 k8 u1 F4 J9 J6 m9 m5 ut F5 m0 F3 m2 z
        ·exact _P fun z=>FQ.f16 _k17 19 m1 J5 erz J7 u1 F4 J4 J9 J6 m9 m5 ut k1 F5 m0 m2 z
        ·exact _P fun z=>FQ.f16 _k17 20 m1 J5 erz J7 u1 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 m2 z
        ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k17 21 m1 ezr erz J7 J8 Q8 F4 J4 un J6 m9 m5 k1 F5 m2 J3 z
      ·exact _P fun z=>FQ.f16 _k17 22 m1 ez J5 u9 erz J7 F4 J4 J9 J6 m9 m5 ut k1 F5 m0 z
      ·rcases h.neg hz with m2|⟨m2,k2⟩
       ·rcases h.vCases with u1|⟨u1,k8,n2,n6,n7,Q1⟩
        ·rcases h.zero67 with k0|k0|k0|⟨k0,n3⟩|k0|k0|k0
         ·exact False.elim (FQ.f1 _k0 0 k0 m0)
         ·exact False.elim (FQ.f3 _k2 0 u4 k0)
         ·rcases h.zero67plus with u5|u5|u5|u5|⟨u5,p9⟩|u5|u5|u5
          ·exact False.elim (FQ.f1 _k0 0 u5 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u5)
          ·exact _P fun z=>FQ.f16 _k17 23 m1 erz J7 k0 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 u5 z
          ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f16 _k17 12 m1 J5 erz J7 p9 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 re z
          ·exact _P fun z=>FQ.f16 _k18 0 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f16 _k17 14 m1 J5 erz J7 u5 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 re z
          ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
         ·rcases h.zero67plus with u5|u5|u5|u5|⟨u5,p9⟩|u5|u5|u5
          ·exact False.elim (FQ.f1 _k0 0 u5 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u5)
          ·exact _P fun z=>FQ.f16 _k18 1 m1 erz J7 n3 k0 F4 J9 J6 m9 m5 ut F5 m0 u5 u1 re z
          ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f16 _k18 2 m1 ez erz J7 p9 u5 F4 J9 J6 m9 m5 ut F5 m0 F3 u1 z
          ·exact _P fun z=>FQ.f16 _k18 3 m1 ez erz J7 u5 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k18 4 m1 ez erz J7 u5 F4 J9 J6 m9 m5 ut F5 m0 F3 u1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
         ·exact _P fun z=>FQ.f16 _k18 5 m1 ez erz J7 k0 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 hz.hw z
         ·rcases h.zero67plus with u5|u5|u5|u5|⟨u5,p9⟩|u5|u5|u5
          ·exact False.elim (FQ.f1 _k0 0 u5 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u5)
          ·exact _P fun z=>FQ.f16 _k18 6 m1 erz J7 k0 F4 J9 J6 m9 m5 ut k1 F5 m0 u5 u1 re z
          ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f16 _k18 7 m1 ez erz J7 p9 F4 J9 J6 m9 m5 ut F5 m0 F3 u1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k18 3 m1 ez erz J7 u5 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k18 4 m1 ez erz J7 u5 F4 J9 J6 m9 m5 ut F5 m0 F3 u1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
         ·rcases h.zero67plus with u5|u5|u5|u5|⟨u5,p9⟩|u5|u5|u5
          ·exact False.elim (FQ.f1 _k0 0 u5 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u5)
          ·exact _P fun z=>FQ.f16 _k18 8 m1 erz J7 k0 F4 J9 J6 m9 m5 ut k1 F5 m0 u5 u1 re z
          ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f16 _k18 2 m1 ez erz J7 p9 u5 F4 J9 J6 m9 m5 ut F5 m0 F3 u1 z
          ·exact _P fun z=>FQ.f16 _k18 0 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f16 _k18 9 m1 ez J5 erz J7 u5 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u5 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u1
         exact _P fun z=>FQ.f16 _k18 10 m4 k8 u1 ve J7 J8 Q8 F4 m2 J6 vr m9 m5 k1 F5 Q1 z
       ·rcases h.zero67 with u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k18 11 m1 ezr J7 u1 J8 Q8 F4 J9 un J2 J6 m9 m5 F5 F3 m2 z
        ·exact _P fun z=>FQ.f16 _k18 12 m1 ezr ue J7 k8 Q8 F4 J9 un J2 J6 m9 m5 F5 F3 m2 z
        ·exact _P fun z=>FQ.f16 _k18 13 m1 ezr J7 u1 J8 Q8 F4 h.q.ha J9 un J2 J6 m9 m5 F5 m2 z
        ·exact _P fun z=>FQ.f16 _k18 14 m1 ezr ue J7 u1 Q8 F4 J9 un J2 J6 m9 m5 F5 F3 m2 z
        ·exact _P fun z=>FQ.f16 _k18 15 m1 ezr ue J7 u1 Q8 F4 J9 un J2 J6 m9 m5 F5 F3 m2 z
      ·rcases h.zero67 with m2|m2|m2|⟨m2,k2⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·rcases h.zero67plus with u1|u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k18 16 m1 erz J7 m2 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 u1 z
        ·exact _P fun z=>FQ.f16 _k17 17 m1 J5 erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 17 m1 ez erz J7 k8 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 18 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f16 _k18 19 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 20 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
       ·rcases h.zero67plus with u1|u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k18 21 m1 ezr erz J7 k2 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 re z
        ·exact _P fun z=>FQ.f16 _k17 11 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 22 m1 ez J5 erz J7 k8 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 23 m1 J5 erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f16 _k18 9 m1 ez J5 erz J7 u1 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k17 15 m1 J5 erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k19 0 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
       ·rcases h.zero67plus with u1|u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k19 1 m1 ezr erz J7 m2 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 re z
        ·exact _P fun z=>FQ.f16 _k17 11 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 22 m1 ez J5 erz J7 k8 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 18 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f16 _k18 9 m1 ez J5 erz J7 u1 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 20 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
       ·rcases h.zero67plus with u1|u1|u1|u1|⟨u1,k8⟩|u1|u1|u1
        ·exact False.elim (FQ.f1 _k0 0 u1 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u1)
        ·exact _P fun z=>FQ.f16 _k19 2 m1 ezr erz J7 m2 F4 J9 J6 m9 m5 ut k1 F5 m0 u1 re z
        ·exact _P fun z=>FQ.f16 _k17 11 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 22 m1 ez J5 erz J7 k8 F4 J4 J9 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 18 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f16 _k18 19 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f16 _k18 20 m1 ez erz J7 u1 F4 J4 J9 J2 J6 m9 m5 ut F5 m0 F3 z
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·rcases splitGap53 h.modT (by decide) (34) with m7|m7
      ·rcases step53 k (15) with m2|m2
       ·exact _P fun z=>FQ.f16 _k19 3 m1 ezr av erz J7 F4 J4 J9 J2 J6 m9 m5 m3 m7 F5 m2 z
       ·exact _P fun z=>FQ.f16 _k19 4 m1 J0 ezr m2 erz ue J7 F4 h.q.ha J4 J6 m9 m5 m3 F5 re z
      ·exact _P fun z=>FQ.f16 _k19 5 m1 J0 ezr J5 erz J7 F4 h.q.ha J4 J9 un J6 m9 m5 m7 F5 z
   ·rcases h.fix with m0|⟨m0,m8,u6⟩
    ·rcases h.noGPay with m6|⟨m6,m3⟩|m6
     ·exact _P fun z=>FQ.f16 _k19 6 m1 m6 J5 erz J7 J4 J2 J6 J1 m9 m5 u3 ut az F5 m0 z
     ·exact False.elim (FQ.f1 _k0 0 m6 m0)
     ·rcases h.zeros60 with ⟨m7,u4⟩|⟨m7,u4⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩|⟨m7,u4,u9,k1⟩
      ·exact False.elim (FQ.f1 _k0 0 m7 m0)
      ·exact _P fun z=>FQ.f16 _k19 7 m1 ezr ez J7 J8 Q8 un J6 m9 m5 u3 m6 F5 F3 u4 J3 z
      ·exact _P fun z=>FQ.f16 _k19 8 m1 J5 erz J7 J4 J9 J2 J6 m9 m5 u3 ut k1 F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k19 9 m1 ezr ez erz J7 Q8 J4 un J6 m9 m5 u3 k1 F5 F3 J3 z
      ·exact _P fun z=>FQ.f16 _k19 10 m1 ez J5 u9 erz J7 J4 J9 J6 m9 m5 u3 ut k1 F5 m0 z
      ·exact _P fun z=>FQ.f16 _k19 11 m1 ezr ez ue J7 J8 Q8 un J6 m9 m5 u3 m6 k1 F5 F3 z
      ·exact _P fun z=>FQ.f16 _k19 12 m1 ezr ez erz ue J7 J8 Q8 un J6 m9 m5 u3 k1 F5 F3 z
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·exact _P fun z=>FQ.f16 _k19 13 m1 J0 ezr J5 av erz J7 J4 J9 J2 J6 m9 m5 u3 m3 F5 z
  ·rcases h.fix with m4|⟨m4,m9,u3⟩
   ·obtain ⟨m0,m8⟩:=compatibleZero67x2 (mix) m1 (by decide)
    rcases h.zeros60 with ⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩
    ·exact False.elim (FQ.f1 _k0 0 m6 m4)
    ·exact _P fun z=>FQ.f16 _k19 14 m1 ezr ez J5 J7 F4 J4 J6 m8 m5 ut rb F5 m4 F3 m3 z
    ·exact _P fun z=>FQ.f16 _k19 15 m1 J5 erz J7 F4 J4 J9 J2 J6 m8 m5 ut k4 F5 m4 F3 z
    ·exact _P fun z=>FQ.f16 _k19 16 m1 ezr ez erz J7 Q8 F4 J4 un J6 m8 m5 k4 F5 F3 J3 z
    ·exact _P fun z=>FQ.f16 _k19 17 m1 ez J5 u7 erz J7 F4 J4 J9 J6 m8 m5 ut k4 F5 m4 z
    ·exact _P fun z=>FQ.f16 _k19 18 m1 ezr ez J7 J8 Q8 F4 un J6 m8 m5 rb k4 F5 F3 J3 z
    ·exact _P fun z=>FQ.f16 _k19 19 m1 ezr ez erz J7 J8 Q8 F4 un J6 m8 m5 k4 F5 F3 J3 z
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k19 20 m1 J0 ezr J5 av erz J7 F4 J4 J9 J2 J6 m3 m5 m8 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k7 5 m4 h.so J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m6,m3⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k19 21 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m5 m3 m1 m8 F5 hz.hw z
   ·obtain ⟨m0,m8⟩:=compatibleZero67x3 (mix) m1 (by decide)
    exact _P fun z=>FQ.f16 _k19 22 ezr ez av erz J7 Q8 F4 J4 J9 J2 J6 m5 m8 m1 m4 F5 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·exact _P fun z=>FQ.f15 _k10 12 ez uv J7 kwz J8 F4 J6 J1 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 13 ez uv J7 kwz J8 J6 J1 m9 u3 kz ut m5 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k10 14 ez m9 uv J7 kwz J8 F4 J6 J1 kz ut m5 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,p2⟩|⟨m1,m5,p2⟩|⟨m1,m5⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·rcases h.fix with m6|⟨m6,m3,u7⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with m7|m7
      ·rcases step53 p (2509) with m2|m2
       ·rcases splitMultiple53 hb0 (by decide) (-49) with u1|u1
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 17 J0 J5 J4 F0 u1 h.q.hK m7 J3 m2)
        ·exact _P fun z=>FQ.f17 _k25 6 J0 m5 m8 J5 av J7 F4 hg ut u1 h.q.hK m4 cm m7 F5 m6 J3 z
       ·rcases step53 w (-646) with u1|u1
        ·rcases splitMultiple53 hb0 (by decide) (-49) with k0|k0
         ·exact _P fun z=>FQ.f16 _k19 23 m5 m8 lf ie J7 F4 hg ut k0 h.q.hK m4 cm m7 F5 m6 J3 z
         ·exact _P fun z=>FQ.f16 _k20 0 m5 m8 lf ie J7 F4 hg ut k0 m4 cm m7 F5 m6 J3 u1 z
        ·rcases splitMultiple53 hb0 (by decide) (-49) with k0|k0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 u1 J5 J4 k0 h.q.hK m7 J3)
         ·exact _P fun z=>FQ.f16 _k20 1 m2 m5 m8 J5 J7 F4 hg ut k0 h.q.hK m4 cm m7 F5 m6 J3 z
      ·rcases h.bucket hg with m2|⟨m2,k2⟩|⟨m2,k2⟩|⟨m2,k2⟩
       ·exact _P fun z=>FQ.f17 _k25 7 m2 J0 m5 m8 lf J5 ie av uv J7 F4 un h.q.hc m7 h.q.hK F5 m6 z
       ·exact _P fun z=>FQ.f17 _k25 8 m2 k2 J0 m5 m8 lf J5 av uv J7 F4 ut h.q.hK m4 F5 m6 J3 z
       ·exact _P fun z=>FQ.f17 _k25 9 m2 J0 m5 m8 lf J5 av uv J7 F4 k2 ut h.q.hK m4 F5 m6 J3 z
       ·exact _P fun z=>FQ.f17 _k25 10 J0 m5 m8 lf ie av uv J7 F4 ut m2 k2 h.q.hK m4 F5 m6 J3 z
     ·exact _P fun z=>FQ.f17 _k25 11 J0 m5 m8 u7 J5 J7 F4 F0 J1 hg h.q.hK m4 cm F5 m3 uk J3 z
    ·exact _P fun z=>FQ.f16 _k20 2 m5 F7 ie uv J7 m0 Q8 F4 J1 hg u6 ut m4 cm F5 J3 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u6⟩
    ·exact _P fun z=>FQ.f17 _k25 12 m5 m8 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg m1 cm F5 J3 z
    ·exact _P fun z=>FQ.f17 _k25 13 m5 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg u6 m1 cm F5 J3 z
  ·rcases h.far1 hg more m1 with m4|m4
   ·obtain ⟨m0,m8,u6⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
    rcases hf with m6|m6
    ·exact _P fun z=>FQ.f16 _k20 3 m1 F7 ie uv J7 Q8 F4 J1 hg m5 u6 ut m6 cm F5 J3 z
    ·exact _P fun z=>FQ.f17 _k25 14 m1 m6 F7 av J7 J8 Q8 F4 F0 J4 J1 hg m5 u6 cm F5 J3 z
   ·rcases hf with m0|m0
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 2 m6 m4)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k20 4 m1 m3 F7 J5 uv J7 Q8 F4 J1 m5 u9 m4 ut m0 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k20 5 m1 m6 F7 J5 uv J7 Q8 F4 J1 m5 u9 m3 ut m0 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k20 6 m1 F7 ie uv J7 Q8 F4 J1 m5 u9 ut m6 m3 m0 F5 J3 z
    ·rcases h.bucket hg with m6|⟨m6,m3⟩|⟨m6,m3⟩|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 2 m6 m4)
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k25 15 m1 m3 m0 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m4 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k25 16 m1 m6 m0 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m3 F5 J3 z
     ·obtain ⟨m7,u4,u9⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k25 17 m1 m0 F7 av J7 J8 Q8 F4 F0 J4 J1 m5 u9 m6 m3 F5 J3 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 3 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact _P fun z=>FQ.f16 _k20 7 her F7 ie uv J8 F4 m9 J1 hg u6 m1 ut p2 cm F5 gr z
    ·exact False.elim (FQ.f3 _k2 4 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u6⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f3 _k2 4 m0 m4)
    ·exact _P fun z=>FQ.f17 _k25 18 J0 her J5 ie av uv J7 J8 Q8 F4 m8 m4 p2 cm F5 gr hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k25 19 J0 her J5 ie av uv J7 J8 Q8 F4 p2 m9 m1 cm F5 gr hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k25 20 J0 her J5 ie av uv J7 J8 Q8 F4 m5 m9 m1 cm F5 gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u0|u0
  ·specialize eqn2 u0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 12 F7 av J8 Q8 F4 hL F0 J4 J6 J1 hg m3 wax1 hs m4 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k25 21 F7 J5 uv Q8 F4 hL J6 J1 hg u4 wax1 ut hs m4 F5 m7 J3 z
     ·obtain ⟨m7,u4⟩:=eqn2
      exact False.elim (FQ.f2 _k1 5 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 13 F7 av J8 Q8 F4 F0 J4 J6 J1 hg k4 wax1 wax3 hs m4 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k25 22 F7 J5 uv Q8 F4 J6 J1 hg k1 wax1 wax3 ut hs m4 F5 m7 J3 z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 6 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7,k4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 14 F7 av J8 Q8 F4 F0 J4 J6 J1 hg k4 wax1 hs m4 wax3 F5 m6 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k25 23 u0 F7 J5 uv Q8 F4 J6 J1 k1 wax1 ut hs wax3 m4 F5 m0 J3 z
     ·obtain ⟨m7,u4,u9,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 7 hg m8 m7)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 15 u0 F7 av ue J8 Q8 F4 un J6 J1 rv ur hs m4 u7 wax2 lmu2 F5 z
    ·obtain ⟨m6,m3,u7⟩:=eqn2
     exact _P fun z=>FQ.f16 _k20 8 u0 F7 J8 Q8 F4 un J6 J1 rv ur hs wax0 u7 wax2 F5 re z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f19 _k30 8 y2 y F7 av J8 Q8 F4 hL F0 J4 J1 u0 hs m4 m0 cm lmu2 F5 J3 z
    ·exact _P fun z=>FQ.f19 _k30 9 y2 y F7 ie av ue J8 Q8 F4 un J1 u0 rv hs m4 m0 cm lmu2 F5 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 10 y2 y F7 av J8 Q8 F4 F0 J4 J1 u0 hs m6 m4 cm lmu2 lmu F5 J3 z
     ·exact _P fun z=>FQ.f18 _k29 16 y2 y F7 J5 uv Q8 F4 J1 u0 ut hs m4 m6 cm lmu2 F5 m0 J3 z
    ·rcases nu with m6|m6
     ·exact _P fun z=>FQ.f19 _k30 11 y2 y F7 av ue J8 Q8 F4 F0 J4 J1 u0 hs m6 m8 cm lmu F5 J3 z
     ·exact _P fun z=>FQ.f18 _k29 17 y2 y F7 uv ue J8 F4 J1 u0 rv ur ut hs m0 m8 m6 cm F5 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F6:=h.b0;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u0|⟨u0,k3⟩|⟨u0,k3⟩|⟨u0,k3⟩
  ·have extra:=mainY u0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 6 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k7 7 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 0 wax0 high.eq F7 av hw la F6 Q8 F4 wax1 F0 J4 J6 J1 hg u3 wax2 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with m0|m0
    ·exact _P fun z=>FQ.f17 _k26 1 wax0 high.eq F7 av J7 F6 Q8 F4 F0 J4 J6 J1 hg m9 wax1 m0 J3 z
    ·rcases h.vCases with m6|⟨m6,m3,u7,k4,p5,n1⟩
     ·rcases h.uCases with m7|⟨m7,u4,u9,k1,p3⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with m2|m2
       ·exact False.elim (FQ.f2 _k1 8 m0 m2 J3)
       ·exact _P fun z=>FQ.f16 _k20 9 wax0 u0 m0 F7 J7 J8 Q8 F4 J6 J1 m9 wax1 m2 F5 m6 m7 z
      ·exact _P fun z=>FQ.f17 _k26 2 wax0 high.eq F7 J7 J8 F4 J6 J1 u4 u9 hg m9 wax1 F5 m6 um J3 z
     ·exact _P fun z=>FQ.f17 _k26 3 wax0 m3 m6 high.eq F7 J7 J8 Q8 F4 J6 J1 hg m9 wax1 F5 n1 J3 z
   ·obtain ⟨m4,m9,u3,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 4 wax0 high.eq F7 av la J8 F6 Q8 F4 wax1 F0 J4 J6 J1 hg u8 wax3 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with m0|m0
    ·rcases step53 r (44) with m6|m6
     ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq F7 J5 F6 J4 F0 hg m6)
     ·rcases h.uCases with m7|⟨m7,u4,u9,k1,p3⟩
      ·exact _P fun z=>FQ.f18 _k29 18 wax0 high.eq m6 av la J7 yn F6 Q8 F4 J6 J1 hg wax2 u3 ya m0 m7 z
      ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq F7 J5 F6 J4 u9 hg m0 J3)
    ·exact _P fun z=>FQ.f17 _k26 5 wax0 u0 high.eq F7 ie av J7 J8 F4 J2 J6 J1 wax2 u3 m0 ut F5 z
   ·obtain ⟨m4,m9,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2⟩|⟨m0,m8,u6,u2,p7⟩|⟨m0,m8,u6,u2,p7⟩
    ·rcases h.cash67 with m6|⟨m6,m3⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m6)
     ·rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with m2|m2
       ·exact False.elim (FQ.f6 _k5 1 lm J5 J4 F0 hg m2 J3)
       ·rcases splitGap53 h.modT (by decide) (23) with u1|u1
        ·rcases step53 w (85) with k0|k0
         ·exact _P fun z=>FQ.f17 _k26 6 wax0 high.eq av J8 F4 wax1 F0 J2 J6 hg u3 wax2 m3 u1 F5 m7 k0 z
         ·rcases h.uCases with u5|⟨u5,p9,n5,Q4,Q5⟩
          ·rcases step53 e (0) with k6|k6
           ·rcases step53 T (85) with k5|k5
            ·rcases splitGap53 h.q.hp (by decide) (21) with k7|k7
             ·exact False.elim (FQ.f7 _k6 0 high.eq lm k0 ie J4 F0 k7 k6)
             ·exact _P fun z=>FQ.f17 _k26 7 wax0 u0 high.eq lm J0 ie F4 wax1 J2 J6 u3 wax2 k7 m3 F5 m7 u5 z
            ·rcases splitGap53 h.modT (by decide) (21) with k7|k7
             ·exact False.elim (FQ.f2 _k1 9 k5 k7 u5)
             ·rcases splitGap53 h.q.hp (by decide) (21) with p0|p0
              ·exact False.elim (FQ.f7 _k6 0 high.eq lm k0 ie J4 F0 p0 k6)
              ·exact _P fun z=>FQ.f17 _k26 8 wax0 u0 high.eq lm J0 ie F4 wax1 J2 J6 u3 wax2 p0 k7 F5 m7 u5 z
           ·exact _P fun z=>FQ.f17 _k26 9 wax0 u0 high.eq lm k6 k0 F4 wax1 J6 u3 wax2 m2 m3 u1 F5 m7 u5 z
          ·rcases step53 b (0) with k6|k6
           ·rcases step53 k (53) with k5|k5
            ·rcases step53 e (0) with k7|k7
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 19 wax0 high.eq u0 lm ie J4 k5 k7)
             ·exact _P fun z=>FQ.f17 _k26 10 wax0 u0 high.eq lm k7 F4 wax1 J6 n5 u3 wax2 m3 u1 k6 m7 k5 um z
            ·exact _P fun z=>FQ.f17 _k26 11 wax0 u0 high.eq J0 k5 J8 F4 wax1 J6 n5 u3 wax2 m3 k6 m7 um J3 z
           ·rcases splitGap53 h.q.hp (by decide) (21) with k5|k5
            ·exact False.elim (FQ.f6 _k5 2 lm J5 J4 n5 hg k5 J3)
            ·exact _P fun z=>FQ.f17 _k26 12 wax0 u0 high.eq k6 ie F4 wax1 J4 J6 u3 wax2 k5 high.w5 m3 u1 F5 um z
        ·rcases h.uCases with k0|⟨k0,n3,n9,Q6,Q7⟩
         ·rcases step53 r (42) with u5|u5
          ·exact False.elim (FQ.f6 _k5 3 lm ie J4 F0 hg m2 u5)
          ·rcases step53 p (23) with k6|k6
           ·rcases step53 e (0) with k5|k5
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 20 wax0 high.eq u0 J0 u5 ie J4 high.w5 k5 k6)
            ·rcases step53 T (99) with k7|k7
             ·rcases splitGap53 h.modT (by decide) (24) with p0|p0
              ·exact _P fun z=>FQ.f17 _k26 13 wax0 u0 high.eq lm J0 k5 F4 wax1 J6 u3 wax2 m3 p0 F5 m7 k0 k6 z
              ·exact False.elim (FQ.f2 _k1 10 un p0 k7)
             ·rcases step53 k (52) with p0|p0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 21 wax0 high.eq u0 lm J5 ie J4 p0)
              ·rcases step53 b (0) with p1|p1
               ·exact _P fun z=>FQ.f17 _k26 14 wax0 u0 high.eq J0 u5 p0 k7 F4 wax1 J6 u3 wax2 p1 m7 k0 J3 k6 z
               ·exact _P fun z=>FQ.f17 _k26 15 wax0 u0 high.eq J0 p1 u5 p0 F4 wax1 J6 u3 wax2 m3 F5 m7 k0 J3 z
           ·rcases step53 e (0) with k5|k5
            ·rcases splitGap53 h.q.hp (by decide) (21) with k7|k7
             ·exact False.elim (FQ.f2 _k1 11 u5 k7 k5)
             ·exact _P fun z=>FQ.f17 _k26 16 wax0 u0 high.eq lm J0 ie F4 wax1 J2 J6 u3 wax2 k7 u1 F5 m7 k0 z
            ·rcases splitGap53 h.modT (by decide) (24) with k7|k7
             ·rcases step53 p (30) with p0|p0
              ·rcases step53 b (0) with p1|p1
               ·exact _P fun z=>FQ.f17 _k26 17 wax0 u0 high.eq lm J0 k5 F4 wax1 J6 u3 wax2 m3 k7 p1 m7 k0 p0 z
               ·rcases step53 p (27) with p6|p6
                ·rcases step53 a (1) with n0|n0
                 ·exact False.elim (FQ.f11 _k9 22 wax0 high.eq u0 p1 k5 u5 un m3 k7 F5 n0 p6)
                 ·exact _P fun z=>FQ.f17 _k26 18 wax0 u0 high.eq lm p1 k5 n0 F4 wax1 J6 u3 wax2 m3 k7 F5 m7 k0 z
                ·rcases step53 k (52) with n0|n0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 21 wax0 high.eq u0 lm J5 ie J4 n0)
                 ·exact _P fun z=>FQ.f17 _k26 19 wax0 u0 high.eq p1 k5 n0 F4 wax1 J6 u3 wax2 m3 k7 F5 m7 k0 p0 z
              ·rcases step53 b (0) with p1|p1
               ·rcases step53 i (0) with p6|p6
                ·exact _P fun z=>FQ.f17 _k26 20 wax0 u0 high.eq lm J0 k5 u5 F4 wax1 J6 u3 wax2 u1 p6 p1 m7 k0 z
                ·exact _P fun z=>FQ.f17 _k26 21 wax0 u0 high.eq lm p6 k5 p0 u5 F4 wax1 J6 u3 wax2 u1 p1 m7 k0 z
               ·rcases step53 k (52) with p6|p6
                ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 21 wax0 high.eq u0 lm J5 ie J4 p6)
                ·exact _P fun z=>FQ.f17 _k26 22 wax0 u0 high.eq p1 k5 u5 p6 F4 wax1 J6 u3 wax2 m3 k7 F5 m7 k0 z
             ·rcases step53 b (0) with p0|p0
              ·exact _P fun z=>FQ.f17 _k26 23 wax0 u0 high.eq lm J0 k5 k6 u5 F4 wax1 J6 u3 wax2 k7 p0 m7 k0 z
              ·rcases step53 k (52) with p1|p1
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 21 wax0 high.eq u0 lm J5 ie J4 p1)
               ·exact _P fun z=>FQ.f17 _k27 0 wax0 u0 high.eq p0 k6 u5 p1 F4 wax1 J6 u3 wax2 m3 F5 m7 k0 J3 z
         ·rcases splitGap53 h.q.hp (by decide) (21) with u5|u5
          ·exact False.elim (FQ.f6 _k5 2 lm J5 J4 n9 hg u5 J3)
          ·rcases step53 k (53) with k6|k6
           ·exact _P fun z=>FQ.f17 _k27 1 wax0 u0 high.eq J0 ie F4 wax1 J4 J6 u3 wax2 u5 u1 high.w5 F5 k6 um z
           ·exact _P fun z=>FQ.f17 _k27 2 wax0 high.eq J0 k6 J8 F4 wax1 J6 n9 hg u3 wax2 u5 u1 F5 m7 um z
      ·exact False.elim (FQ.f1 _k0 0 m0 p3)
    ·rcases splitGap53 h.q.hp (by decide) (20) with m6|m6
     ·exact False.elim (FQ.f6 _k5 1 lm J5 J4 F0 hg m6 J3)
     ·rcases h.vCases with m7|⟨m7,u4,u9,k1,p3,p4⟩
      ·rcases step53 r (42) with m2|m2
       ·exact False.elim (FQ.f5 _k4 0 high.eq m8 F0 hg m6 m2)
       ·rcases step53 e (0) with u1|u1
        ·exact _P fun z=>FQ.f17 _k27 3 wax0 u0 high.eq m2 m8 J8 F4 wax1 J6 u3 wax2 ut u2 F5 m0 m7 u1 z
        ·rcases step53 p (158) with k0|k0
         ·exact _P fun z=>FQ.f17 _k27 4 wax0 u0 high.eq J5 m8 F4 wax1 J4 J6 u3 wax2 ut u2 F5 m0 J3 k0 z
         ·rcases step53 k (53) with u5|u5
          ·exact _P fun z=>FQ.f17 _k27 5 wax0 u0 high.eq u1 k0 m2 F4 wax1 J6 u3 wax2 ut u6 F5 m0 m7 u5 z
          ·exact _P fun z=>FQ.f17 _k27 6 u0 high.eq u1 m2 u5 J8 F4 wax1 J6 u3 wax2 ut u6 u2 F5 m0 m7 z
      ·exact _P fun z=>FQ.f17 _k27 7 wax0 u0 u4 m7 high.eq J5 Q8 F4 wax1 J6 u3 wax2 u2 F5 p4 J3 high.w2 z
    ·rcases h.vCases with m6|⟨m6,m3,u7,k4,p5,n1⟩
     ·rcases step53 b (0) with m7|m7
      ·rcases step53 i (0) with m2|m2
       ·rcases step53 k (53) with u1|u1
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 23 wax0 high.eq u0 lm m8 m2 m6 u1)
        ·exact _P fun z=>FQ.f17 _k27 8 wax0 u0 high.eq u1 J8 F4 wax1 F0 J6 u3 wax2 ut u2 m7 m0 m6 J3 z
       ·exact False.elim (FQ.f3 _k2 2 m2 m8 m6 J3)
      ·exact False.elim (FQ.f4 _k3 0 m7 m8 F5 m6 J3)
     ·exact False.elim (FQ.f6 _k5 0 m6 m3 J8 u6 J3 high.w2)
    ·exact _P fun z=>FQ.f17 _k27 9 wax0 u0 high.eq lm ie F4 wax1 J4 J2 J6 u3 wax2 ut m8 u2 F5 m0 z
    ·exact _P fun z=>FQ.f17 _k27 9 wax0 u0 high.eq lm ie F4 wax1 J4 J2 J6 u3 wax2 ut m8 u2 F5 m0 z
   ·rcases se u0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k27 10 u0 high.eq lm J0 J5 ie av uv J7 F4 J6 m3 y7 wax0 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 11 u0 high.eq J5 ie J7 F4 J4 J6 m8 y7 ut wax0 u3 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 12 u0 high.eq lm ie J7 F4 J6 m8 y7 ut high.w5 wax0 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 13 u0 high.eq lm ie J7 F4 J4 J2 J6 m8 y7 ut wax0 m9 u8 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 13 u0 high.eq lm ie J7 F4 J4 J2 J6 m8 y7 ut wax0 m9 u8 F5 m4 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8⟩|⟨m4,m9,u3,u8,k9⟩|⟨m4,m9,u3,u8,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m6,m3⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k27 14 u0 high.eq lm J0 J5 ie av uv J7 F4 J6 wax1 m3 ge8 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 15 u0 high.eq J5 ie J7 F4 J4 J6 wax1 m8 ut ge8 u3 u8 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 16 u0 high.eq lm ie J7 F4 J6 wax1 m8 ut high.w5 ge8 u8 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 17 u0 high.eq lm ie J7 F4 J4 J2 J6 wax1 m8 ut ge8 m9 u8 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 17 u0 high.eq lm ie J7 F4 J4 J2 J6 wax1 m8 ut ge8 m9 u8 F5 m4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u0 with m4|⟨m4,m9⟩|m4
   ·exact _P fun z=>FQ.f17 _k27 18 u0 high.eq k3 F7 av la J7 J8 F6 Q8 F4 F0 J4 J1 y2 y m4 z
   ·exact _P fun z=>FQ.f17 _k27 19 m4 u0 high.eq k3 F7 av la J8 F6 Q8 F4 m9 F0 J4 J1 y2 y z
   ·rcases h.vCases with m0|⟨m0,m8,u6,u2,p7,Q2⟩
    ·rcases h.mains60 high with ⟨m6,m3⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4,p5⟩|⟨m6,m3,u7,k4,p5⟩
     ·rcases h.cash67 with m7|⟨m7,u4⟩
      ·exact False.elim (FQ.f1 _k0 0 m6 m7)
      ·exact _P fun z=>FQ.f17 _k27 20 u0 high.eq k3 lm J0 ie av J7 F4 J1 y2 y m4 u4 F5 m0 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 21 u0 high.eq k3 J5 J7 m3 F4 J4 y2 y m4 ut k4 F5 m6 J3 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 22 u0 high.eq k3 lm J7 F4 F0 m3 y2 y m4 ut k4 F5 m6 m0 J3 z
     ·exact _P fun z=>FQ.f17 _k27 23 u0 high.eq k3 lm ie J7 F4 J4 J2 y2 y m4 ut m3 k4 F5 m6 z
     ·exact _P fun z=>FQ.f17 _k28 0 u0 high.eq k3 lm ie J7 J8 F4 J4 y2 y m4 ut m3 k4 F5 m6 z
    ·rcases h.mains60 high with ⟨m6,m3⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4⟩|⟨m6,m3,u7,k4,p5⟩|⟨m6,m3,u7,k4,p5⟩
     ·exact False.elim (FQ.f1 _k0 0 m6 p7)
     ·exact _P fun z=>FQ.f17 _k28 1 u0 m8 m0 high.eq k3 J5 J7 Q8 F4 y2 y m4 k4 F5 Q2 J3 high.w2 z
     ·exact False.elim (FQ.f6 _k5 0 m0 m8 J8 u7 J3 high.w2)
     ·exact False.elim (FQ.f6 _k5 4 m0 m8 ie m3 high.w2)
     ·exact False.elim (FQ.f6 _k5 4 m0 m8 ie m3 high.w2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u0 with m4|⟨m4,m9,u3⟩|m4
   ·exact _P fun z=>FQ.f17 _k28 2 u0 high.eq F7 av la J7 J8 F6 Q8 F4 F0 J4 J1 y2 y k3 m4 z
   ·exact _P fun z=>FQ.f17 _k28 3 u0 high.eq lm F7 av la J8 Q8 F4 m9 un J1 y2 y k3 F5 high.w2 z
   ·exact _P fun z=>FQ.f17 _k28 4 u0 high.eq lm J0 ie av J7 Q8 F4 un y2 y m4 k3 F5 J3 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k28 5 high.eq lm F7 av la J7 J8 Q8 F4 J4 J1 y2 y u0 k3 F5 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

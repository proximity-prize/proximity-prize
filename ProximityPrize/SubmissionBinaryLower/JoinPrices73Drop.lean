import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F549_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def D3:=m 4 (a (s v3 v4) v7)
def D4:=s (m 8 v3) (m 4 v7)
def D5:=a (s (s (m 2 v9) (m 5 (a (a D4 v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def D6:=a (s (s (m 2 v9) (m 5 (a (a D4 v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def D7:=m 4 (a (s v4 v7) v5)
def D8:=s v10 (m 2 v5)
def D9:=s (s (s (m 5 (a (a D4 v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def Da:=s (s (s (m 5 (a (a D4 v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def Db:=a (a (s (m 2 v4) v7) z1) v6
def Dc:=m 4 (a (s v0 v1) v2)
def Dd:=s (a (m 3 v6) v2) (m 2 v0)
def De:=a (a (a (a (a (a (a (m 22612220772 (s v0 v1)) (m 15328357610 v1)) (m (-25384923409) v2)) (m 4273743919 v3)) (m 15726256481 (s v4 v5))) (m (-20000000000) v6)) (m (-3467910830) (s v7 v5))) (m 564735959 v8)
def Df:=a (a (a (a (a (a (a (m 34931729869 (s v0 v1)) (m 3000 v1)) (m (-39999997000) v2)) (m 5946005717 v3)) (m 21347465436 (s v4 v5))) (m (-27293470754) v6)) (m (-4716598939) (s v7 v5))) (m 40000000000 v8)
def Dg:=a (a (a (a (a (a (a (m 2993590707 (s v0 v1)) (m 2607051856 v1)) (m (-3263948999) v2)) (m 561219163 v3)) (m 2078092411 (s v4 v5))) (m (-2639311174) v6)) (m (-453459138) (s v7 v5))) (m 40000000000 v8)
def Dh:=a (a (a (a (a (a (a (m 16305318312 (s v0 v1)) (m 3000 v1)) (m (-20414364601) v2)) (m 2831825582 v3)) (m 11984154385 (s v4 v5))) (m (-14815979567) v6)) (m (-2402696986) (s v7 v5))) (m 379959338 v8)
def Di:=m 2 (k 512)
def Dj:=s z1 v6
def Dk:=s v4 v6
def Dl:=s (a (m 5 (a (a D4 v15) v6)) (m 15 v6)) (m 42 v0)
def Dm:=s (a (m 5 (a (a D4 v16) v6)) (m 15 v6)) (m 42 v0)
def Dn:=m 2 (k 256)
def Do:=m 3 (k 256)
def Dp:=m 2 (k 1024)
def Dq:=a (a D5 (k 21)) (m 15 v14)
def Dr:=a (a D5 (k 31)) (m 15 v14)
def Ds:=a (a D6 (k 21)) (m 15 v15)
def Dt:=a (a D6 (k 31)) (m 15 v15)
def Du:=m 20 (s (a (a (m 2 Dj) v4) z1) (m 2 v7))
def Dv:=m 20 (s (a (m 3 Dj) v2) (m 2 v0))
def Dw:=m (-2) (k 256)
def Dx:=m 3 (k 1024)
def Dy:=s v1 (m 2 v0)
def Dz:=m 3 (k 512)
def DA:=m 6 (k 256)
def DB:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 Dj)) (m 3 v6)) v0) (k 8))
def DC:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 Dj)) (m 7 v6)) (k 16))
def DD:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 Dj)) (m 3 v6)) v0) (k 8))
def DE:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 Dj)) (m 7 v6)) (k 16))
def DF:=m (-6) (k 256)
def DG:=m (-2) (k 512)
def DH:=m 2 v11
def DI:=m 4 (a (s v4 v8) v5)
def DJ:=m (-2) (k 1024)
def DK:=m 5 (k 512)
def DL:=m 2 (a (k 340) z1)
def DM:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 Dj)) v6) z1)
def DN:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 Dj)) v6) z1)
def DO:=m 2 (s (m 3 v3) (m 2 v4))
def DP:=s (s D4 (k 34)) (m 31 v0)
def DQ:=a (k 341) z1
def DR:=m 11 (k 512)
def DS:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def DT:=m (-6) (k 1024)
def DU:=s v15 v16
def DV:=m 2 (k 341)
def DW:=a z0 z1
def DX:=m (-6) (k 512)
def DY:=m 5 (a (a D4 v15) v6)
def DZ:=m 4 v11
def I0:=m 20 (s (a (a v14 (m 3 Dj)) v6) (m 4 v7))
def I1:=m 20 (s (a (a v15 (m 3 Dj)) v6) (m 4 v7))
def I2:=m 4 (a (s v4 v3) v1)
def I3:=m 4 (a (s v7 v3) v6)
def I4:=m 4 (a (s v3 v8) v4)
def I5:=m 4 (a (s v7 v6) v3)
def I6:=m 4 (a (s v8 v4) v7)
def I7:=m 3 (s v2 v1)
def I8:=a (m 2 v6) v1
def I9:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def Ia:=a (k 170) z1
def Ib:=m 6 (k 1024)
def Ic:=m 4 (k 1024)
def Id:=s v16 v17
def Ie:=a v4 v0
def If:=m 2 (a (k 85) z1)
def jg:=L (k 2) v0
def hU:=L v0 z0
def xU:=L Dn v0
def z7:=E v0 (k 256)
def zn:=E v0 z1
def zM:=L Di v0
def Aq:=E v0 (k 512)
def Bf:=L Dp v0
def BR:=E v0 (k 1024)
def ih:=L (k 256) v0
def eX:=L (m 4 v0) v1
def wQ:=L v1 (k 256)
def wY:=L v1 Dn
def x7:=L v1 Do
def xc:=L (k 2) v1
def xk:=L Dy (m 4 z0)
def h:=L z0 v0
def xw:=L (m 4 (a (k 87) z1)) Dy
def jk:=L v1 z0
def th:=L v0 (a z1 (s v0 v1))
def tk:=L (s v0 v1) (m 2 z0)
def y0:=L v1 (k 355)
def y4:=L (m 4 (a (k 88) z1)) Dy
def jn:=L (k 512) v0
def yj:=L v1 (k 512)
def ys:=L v1 Di
def yB:=L v1 Dz
def yH:=L (a z1 z1) v0
def yO:=L v1 (k 686)
def yW:=L (m 4 (a (k 171) z1)) Dy
def z8:=L (a (k 686) z1) v1
def za:=L Dy (m 4 (k 171))
def zb:=L (a (k 345) z1) v1
def ze:=L Dy (m 4 (k 86))
def tJ:=L z1 v0
def zj:=L v1 (k 345)
def zk:=L (m 4 (a (k 85) z1)) Dy
def zl:=L v1 (k 341)
def zm:=L (m 4 (a (k 84) z1)) Dy
def qB:=L (k 1024) v0
def zo:=L v1 (k 1024)
def zp:=L v1 Dp
def zt:=L v1 Dx
def zw:=L (a (s v0 (m 2 v1)) z1) v2
def zA:=L v2 (s v0 (m 2 v1))
def zC:=L Dn Dc
def zD:=L Dc (k 256)
def tT:=E Dc Dn
def tW:=L Do Dc
def zI:=L Di Dc
def zN:=L Dc (k 512)
def w4:=E Dc Di
def w5:=L Dz Dc
def zV:=L Dp Dc
def zY:=L Dc (k 1024)
def wc:=E Dc Dp
def wf:=L Dx Dc
def qO:=E v1 (s (a (m 2 v0) v2) v3)
def Ad:=E I2 Do
def qR:=L (k 3) v2
def Ar:=L (a (k 141) z1) v4
def Av:=L v3 (k 232)
def AE:=E I2 DA
def AH:=L (a (k 213) z1) v4
def AL:=L v3 (k 172)
def AM:=E I2 DK
def AO:=L (a (k 333) z1) v4
def AT:=L v3 (k 360)
def B2:=L (k 1024) v1
def B6:=E v2 (s (a (m 2 v1) v0) v3)
def Bg:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def Bo:=L DL (s v3 v4)
def wF:=L v3 (k 682)
def dj:=L v0 z1
def BL:=L (k 256) v1
def BM:=E v2 (s (a (m 2 v1) v3) v4)
def BN:=E (m 4 (a (s v5 v4) v2)) Do
def BO:=L (s v4 v0) (m 2 (k 115))
def BP:=E v3 z1
def BQ:=L (k 4) (s (m 2 v5) v2)
def dJ:=L (a v1 v0) z1
def e:=L z0 v2
def ig:=L (k 256) v3
def BS:=L (a v1 v0) v4
def BT:=G (m 2 (s (m 3 v5) (m 2 v3))) (a I7 v4)
def BU:=L v5 (k 170)
def b9:=L z0 v1
def cS:=L (a v2 v1) z1
def wJ:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def BV:=L (s v4 v0) (m 2 (k 85))
def gg:=L (k 3) v5
def BW:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def BX:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def BY:=E v4 z1
def r3:=E v5 z1
def BZ:=L (k 512) v1
def ii:=L (a v2 v0) v3
def D0:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def D1:=L (m 2 Ia) (s v4 v3)
def D2:=L v4 (k 342)
def wK:=L (a v1 v0) v3
def wL:=G (m 2 (s (m 3 v4) (m 2 v5))) (a I7 v3)
def ql:=E v5 Di
def wM:=L v4 (k 682)
def wN:=G DO (a (m 3 (s v5 v2)) v0)
def ft:=E v4 Di
def wO:=L (s v3 v0) DV
def gW:=L (a v1 v0) v2
def gX:=G DO (a (m 3 (s v5 v1)) v2)
def wP:=L (m 2 DQ) (s v3 v2)
def qm:=L v3 (k 684)
def cF:=L z0 v3
def wR:=L (k 1024) v4
def wS:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def wT:=L (s v5 v0) (m 2 (k 340))
def wU:=L (k 1024) v2
def jh:=L (a v3 v0) v4
def wV:=G (m 2 (s (m 3 v5) (m 2 v2))) (a (m 3 (s v1 v3)) v4)
def wW:=L DL (s v5 v4)
def wX:=L v5 (k 682)
def wZ:=L (k 1024) v3
def x0:=L (s v4 v0) DV
def t9:=L (s v1 v2) v1
def x1:=L Ie v5
def x2:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def x3:=L If (s v6 v5)
def ta:=L (m 2 (a z1 z1)) (s v1 v2)
def x4:=L v6 (k 172)
def x5:=G (m 2 (s (m 3 v4) (m 2 v3))) (a I7 v5)
def x6:=E v6 (s (a (m 2 v3) v2) v4)
def x8:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def x9:=L v4 (k 170)
def tb:=L (a v1 v2) z1
def xa:=E v4 (s (a (m 2 v3) v5) v6)
def xb:=L v4 (s I8 (m 4 v2))
def tc:=L (s v6 v0) (m 2 (k 85))
def ji:=E v2 z1
def qn:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def td:=E v6 Di
def te:=L (m 2 DQ) (s v5 v4)
def xd:=L v5 (k 684)
def xe:=G DO (a I7 v5)
def xf:=E v6 (s (a (m 2 v4) v2) v3)
def xg:=L z0 (s (a (s (m 2 v3) v6) v5) v2)
def hV:=E v3 (s (a (m 2 v4) v5) v6)
def xh:=L v3 (s I8 (m 4 v2))
def tf:=L (s v6 v0) DV
def jj:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def xi:=L (a v2 v0) v5
def xj:=E (m 4 (a (s v3 v6) v4)) Dx
def xl:=L (a (k 921) z1) v6
def xm:=L v3 (k 563)
def b4:=L v5 z0
def ef:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eY:=L (s (m 2 v5) (m 2 v2)) v6
def eZ:=L v5 (a v7 v2)
def xn:=E D7 (k 256)
def f0:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def xo:=E D7 Dn
def xp:=L Do D7
def gY:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def qo:=L (k 256) v6
def gZ:=L (a v7 z1) v5
def h0:=E v5 (s (a (m 2 v6) v2) v7)
def xq:=E D7 (m 0 (k 256))
def xr:=E D7 (m 1 (k 256))
def xs:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def xt:=E v5 (s (a (m 2 v2) v3) v1)
def xu:=E v2 (k 256)
def xv:=E (m 4 (a (s v6 v1) v5)) DA
def xx:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def xy:=L v7 z0
def xz:=L v6 (k 213)
def hW:=E v6 (s (a (m 2 v4) v5) v3)
def tg:=E v4 (k 256)
def xA:=E I3 DA
def xB:=L v7 (k 212)
def xC:=E D7 (k 512)
def xD:=E D7 Di
def xE:=L Dz D7
def qp:=L (k 512) v6
def xF:=E D7 (m 0 (k 512))
def xG:=E D7 (m 1 (k 512))
def xH:=L DR I3
def xI:=L v7 (k 724)
def xJ:=E D7 (k 1024)
def xK:=E D7 Dp
def xL:=L Dx D7
def jl:=L (k 1024) v6
def xM:=E D7 (m 0 (k 1024))
def xN:=E D7 (m 1 (k 1024))
def xO:=E v4 (k 1024)
def xP:=E I3 Ib
def xQ:=L v7 (k 852)
def t:=L z0 v4
def ti:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def xR:=L (k 256) v7
def tj:=E v6 (s (a (m 2 v7) v3) v8)
def xS:=E (m 4 (a (s v5 v8) v6)) Do
def xT:=L (s v8 v0) (m 2 (k 114))
def tl:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def tm:=L (a v3 v0) v7
def tn:=E v5 (s I8 v8)
def xV:=E DI Do
def xW:=L v8 (k 230)
def xX:=L (m 2 (a (k 114) z1)) (s v8 v7)
def xY:=L (k 256) v5
def qq:=L (a v2 v0) v6
def qr:=E v4 (s (a (m 2 v5) v7) v8)
def xZ:=E I4 Do
def jm:=L (k 3) v7
def hX:=L v3 (k 141)
def f1:=L v6 z0
def tp:=L v1 (a z1 (s v1 v2))
def tq:=E v7 (s I8 v5)
def y1:=E v6 (k 256)
def y2:=E (m 4 (a (s v8 v5) v7)) DA
def y3:=L If (s v5 v4)
def tr:=L v8 (k 213)
def ts:=L (s v1 v2) (m 2 z1)
def y5:=E I5 DA
def qs:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def qt:=L (s (s (s (s (a I9 (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def tt:=L v8 (k 798)
def tu:=L (k 512) v5
def y6:=E I4 Dz
def y7:=L (m 2 (a (k 230) z1)) (s v8 v6)
def y8:=L v8 (k 462)
def y9:=L (k 512) v7
def ya:=E (m 4 (a (s v5 v8) v6)) DK
def yb:=L (s v8 v0) (m 2 (k 178))
def yc:=E DI DK
def yd:=L v8 (k 358)
def ye:=L (m 2 (a (k 178) z1)) (s v8 v7)
def yf:=E I4 DK
def yg:=L v3 (k 333)
def tv:=E v4 (k 512)
def tw:=E I5 (m 6 (k 512))
def yh:=L (s v6 v0) (m 2 (k 170))
def yi:=L v8 (k 1653)
def yk:=L DR (m 4 (a (s v8 v5) v7))
def tx:=L v8 (k 725)
def yl:=L DR I5
def qu:=E v5 (s (a (m 2 v6) v7) v8)
def ym:=E DI Dx
def yn:=L v4 (k 563)
def yo:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v2))
def yp:=E DI (m 5 (k 1024))
def yq:=L (s v8 v0) (m 2 (k 358))
def yr:=L (s (a (a (s I9 (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def yt:=L (m 2 Ia) (s v6 v0)
def yu:=L (s v8 (m 2 v2)) (m 4 (k 170))
def ty:=L v9 (k 658)
def bj:=L v5 z1
def yv:=E v1 (s (a (m 2 v2) v3) v4)
def yw:=L (m 5 v1) (a (a (s (a (m 4 v2) (m 4 v4)) (m 2 v5)) (m 5 v0)) (k 2))
def yx:=E v2 Di
def yy:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v1)) v3) v5)) (m 4 v7)) (m 10 v8)) (m 48 v0)) (k 28)) v9
def yz:=L z1 v8
def yA:=L (a (k 725) z1) v6
def yC:=L (s v7 (m 2 v8)) (m 4 (k 86))
def yD:=L v9 (k 316)
def g2:=L (a (k 684) z1) v4
def yE:=L (s v4 v5) (m 2 (k 342))
def jo:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def jp:=E v7 (s (a (m 2 v5) v6) v4)
def qv:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def yF:=E v5 (k 256)
def yG:=E I6 DA
def jq:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def tz:=L v10 (k 304)
def tA:=L v9 (k 340)
def yI:=E v5 (k 512)
def yJ:=E I6 (m 6 (k 512))
def yK:=L (s v9 (m 2 v1)) (m 4 (k 170))
def yL:=L v10 (k 658)
def yM:=L v8 (k 426)
def tB:=L DR I6
def yN:=L (s v4 v3) DV
def ew:=L (a (k 682) z1) v4
def yP:=L v9 (k 355)
def yQ:=L v10 (k 271)
def tC:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def tD:=L z1 v9
def tE:=L (a (k 725) z1) v7
def yR:=L (s v8 (m 2 v9)) (m 4 (k 86))
def yS:=L v10 (k 316)
def yT:=L (s v8 (m 2 v9)) (m 4 (k 85))
def yU:=L v10 (k 332)
def yV:=L v1 v2
def yX:=L (a v2 v0) v4
def yY:=E v6 (k 1024)
def yZ:=E (m 4 (a (s v9 v8) v5)) Ib
def z2:=L (s (a (a (s (m 5 (a (a (s (m 8 v9) (m 4 v5)) v7) v4)) (m 4 v10)) (m 10 v3)) (m 48 v2)) (k 28)) v11
def z3:=L DL (s v8 v4)
def z4:=L (s v10 (m 2 v3)) (m 4 (k 344))
def jr:=L DW v1
def z5:=L v11 (k 1307)
def z6:=L v7 z1
def bp:=T (a (a (a (a (a De (m 494463057 v9)) (m 736011295 v10)) (m 10 v11)) (m 826522849 v12)) (m 866977721 v13)) z0
def c:=L z0 v8
def z9:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def j:=L z0 v11
def l:=L z0 v9
def o:=L z0 v10
def I:=L z0 v5
def tF:=L (a v6 v5) Ie
def z:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def x:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cv:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def y:=L z0 v13
def B:=L (n (k 256)) v12
def i:=L (m 2 v5) v10
def bi:=L (a v2 v5) z1
def cW:=L v5 (a v3 v0)
def A:=L (a (a v6 v0) v2) z1
def dT:=L (m 2 v2) (a v3 v0)
def dU:=L z0 (a (a v3 v7) v0)
def js:=L D3 (n (k 256))
def bh:=L Dw v13
def bq:=L (k 256) v11
def zc:=L (m 0 (k 256)) v13
def tG:=L D3 Dw
def zd:=L (a DF (m 1 D3)) v13
def bb:=T (a (a (a (a (a Df (m 637562092 v9)) (m 952001954 v10)) (m 40000000010 v11)) (m 1150103122 v12)) (m 1155907390 v13)) z0
def ey:=L (k 2) v10
def tH:=L D8 (m 4 z0)
def f:=L z0 v6
def w:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def fu:=L (m 4 DW) D8
def jt:=L v3 (n z1)
def cK:=L v6 v4
def ju:=L v4 z0
def jv:=L (a (n z1) z1) v3
def jw:=L DW v4
def r:=L v10 z0
def bx:=L (n (k 1024)) v12
def tI:=L D3 (n (k 1024))
def zf:=L DJ v13
def cw:=L (k 1024) v11
def zg:=L (m 0 (k 1024)) v13
def zh:=L D3 DJ
def zi:=L (a DT (m 1 D3)) v13
def bc:=T (a (a (a (a (a (a Dg (m 65367833 v9)) (m 97300588 v10)) (m 40000000010 v11)) (m 110189974 v12)) (m 2092183 v13)) (m 113364785 v14)) z0
def W:=L (n (k 256)) v13
def b6:=L Dw v14
def eg:=L (m 0 (k 256)) v14
def qw:=L (a DF (m 1 D3)) v14
def q:=L (a v0 v2) z1
def h1:=L (a (a DP v14) v6) v9
def qx:=L (a v2 (m 3 v5)) v14
def b0:=E D3 (k 256)
def dV:=L (s (a (a (s (m 5 (a (a D4 v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cs:=L (m (-3) (k 256)) v13
def f2:=L (s (m 2 v7) (m 2 v0)) v14
def cL:=L (s (a (s (m 5 (a (a D4 v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bS:=L v14 (a (a (m 2 v4) v0) z1)
def h2:=L v3 (s v14 (m 2 v7))
def h3:=L (s D9 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cM:=L v14 z1
def tK:=L z0 (a Dq Dv)
def qy:=L z0 (a Dq Du)
def dW:=L (a v4 (m 2 v7)) (m 2 v14)
def jx:=L z0 (a Dq DM)
def qz:=L z0 (a (m 6 Dq) DB)
def tL:=L z0 (a (m 12 Dq) DC)
def fv:=L (s D9 (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def h4:=L (s D9 (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def dy:=L (s D9 (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def jy:=L z0 (a Dr Dv)
def tM:=L z0 (a Dr I0)
def qA:=L z0 (a Dr Du)
def tN:=L z0 (a Dq I0)
def jz:=L z0 (a Dr DM)
def jA:=L z0 (a (m 6 Dr) DB)
def d0:=L v7 Ie
def jB:=L z0 (a (m 12 Dr) DC)
def dm:=L (s D9 (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cN:=E D3 Dn
def dd:=L DF v13
def ce:=L v6 z1
def bV:=L z0 v14
def d1:=L Do D3
def V:=T (a (a (a (a (a (a (a De (m 40000000120 v6)) (m 494463057 v9)) (m 736011295 v10)) (m (-8507957519) v11)) (m 10 v12)) (m 826522849 v13)) (m 866977721 v14)) z0
def cO:=L (s v11 (k 256)) v8
def g:=L (a v0 v2) v6
def cP:=L (s DH v0) v4
def bO:=L DF v14
def fw:=L Dn v11
def br:=E v8 v11
def fx:=E v11 Do
def de:=L DH (m 3 v8)
def h5:=L (m 4 (k 256)) v11
def h6:=L (m 4 (k 256)) v8
def df:=L v11 v4
def eh:=L (m 2 v5) Ie
def bZ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b1:=E v11 (k 256)
def tO:=L (m 4 (k 256)) v13
def tP:=L DA v14
def ez:=E D3 Do
def g3:=L (m (-4) (k 256)) v14
def jC:=L (m 2 (a (k 115) z1)) Dk
def jD:=L (a (k 141) z1) v3
def dX:=E D3 (m 5 (k 256))
def jE:=L (m 2 (a (k 89) z1)) Dk
def bd:=T (a (a (a (a (a (a Dh (m 398770808 v9)) (m 596417578 v10)) (m 10 v11)) (m 656102790 v12)) (m 87913236 v13)) (m 600674192 v14)) z0
def bs:=L (n (k 512)) v12
def tQ:=L D3 (n (k 512))
def b7:=L (n (k 512)) v13
def b2:=L DG v14
def bz:=L DG v13
def cQ:=L (k 512) v11
def zq:=L (m 0 (k 512)) v14
def zr:=L D3 DG
def zs:=L (a DX (m 1 D3)) v14
def jF:=L (a (s v14 (m 2 v7)) z1) v3
def bW:=E D3 (k 1024)
def ct:=L (m (-3) (k 1024)) v13
def zu:=L D8 (m 4 (k 514))
def zv:=L (m 4 (a (k 514) z1)) D8
def f3:=E D3 Dp
def dg:=L DT v13
def f4:=L Dx D3
def b5:=T (a (a (a (a (a (a (a Df (m 40000000120 v6)) (m 637562092 v9)) (m 952001954 v10)) (m (-11535856625) v11)) (m 40000000010 v12)) (m 1150103122 v13)) (m 1155907390 v14)) z0
def bR:=L (n (k 1024)) v13
def eA:=L (s v11 (k 1024)) v8
def tR:=L (a DT (m 1 D3)) v14
def cA:=L DT v14
def jG:=L Dp v11
def qC:=E v11 Dx
def qD:=L Ic v11
def qE:=L Ic v8
def zx:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def zy:=L Dp D3
def hY:=L (m 2 v2) v4
def bX:=E v11 (k 1024)
def zz:=L Ic v13
def tS:=L Ib v14
def g4:=E D3 Dx
def f5:=L (m (-4) (k 1024)) v14
def qF:=L (a (k 921) z1) v4
def bK:=L v2 z0
def g5:=L DW v6
def zB:=L (a (k 563) z1) v3
def bL:=L (a (a DP v15) v6) v9
def b8:=L (a v2 (m 3 v5)) v15
def bM:=L (s (a (a (s DY (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ba:=L (m (-3) (k 256)) v14
def hZ:=L (s (m 2 v7) (m 2 v0)) v15
def cR:=L (s (a (s DY (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bI:=L v15 (a (a (m 2 v4) v0) z1)
def h7:=L v3 (s v15 (m 2 v7))
def dY:=L (a v4 (m 2 v7)) (m 2 v15)
def h8:=L (s Da (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cm:=L v15 z1
def h9:=L z0 (a Ds Dv)
def i0:=L z0 (a Ds I1)
def jH:=L z0 (a Ds DN)
def qG:=L z0 (a (m 6 Ds) DD)
def qH:=L z0 (a (m 12 Ds) DE)
def dG:=L (s Da (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def i1:=L z0 (a Dt Dv)
def jI:=L z0 (a Dt Du)
def i2:=L z0 (a Dt DN)
def i3:=L z0 (a (m 6 Dt) DD)
def i4:=L z0 (a (m 12 Dt) DE)
def zE:=L v15 (m 2 v4)
def ha:=L (s Da (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dz:=L (s Da (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def tU:=L z0 (a Dt I1)
def dn:=L (s Da (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def b3:=T (a (a (a (a (a (a (a (a Dg (m 5278622468 v6)) (m 65367833 v9)) (m 97300588 v10)) (m (-1127224950) v11)) (m 40000000010 v12)) (m 110189974 v13)) (m 2092183 v14)) (m 113364785 v15)) z0
def cG:=L DF v15
def zF:=L Do v14
def tV:=L DA v15
def g6:=L (m (-4) (k 256)) v15
def eB:=L (m 0 (k 256)) v15
def jJ:=L D3 z0
def eC:=L (a DH v15) (a v7 v4)
def cx:=L z0 v15
def dZ:=L v7 v4
def tX:=L (m 5 (k 256)) D3
def ei:=L (m 7 (k 256)) D3
def fy:=L (s DZ (m 2 Ie)) v15
def zG:=L v15 (k 256)
def fz:=L Dn v13
def zH:=L v15 Dn
def zJ:=L v15 (s DZ (k 256))
def zK:=L (s v15 (k 256)) v13
def zL:=L (a Dw (m 2 v15)) v14
def dh:=L (a v6 v1) (a (a DS v15) v0)
def jK:=L (a v4 z1) v7
def U:=E v7 (s (a DH v15) v4)
def tY:=L (a (k 230) z1) v4
def tZ:=L Dk (m 2 (k 115))
def jL:=L (k 3) v15
def w0:=L (a (k 232) z1) v4
def w1:=E D3 (m 4 (k 256))
def w2:=L Dk (m 2 (k 89))
def qI:=L (k 2) v15
def w3:=L (s Db v15) Dd
def bQ:=G (m 2 (s (m 3 v4) DH)) (a (m 3 (s v15 v0)) v6)
def bC:=E D3 DA
def eD:=L Dk (m 2 (k 85))
def f6:=L Ia v4
def zO:=L D8 (m 4 (k 88))
def zP:=L v9 (k 286)
def zQ:=L (m 4 (a (k 87) z1)) D8
def zR:=L (a (k 286) z1) v9
def zS:=L (a (k 355) z1) v10
def zT:=L (a (k 212) z1) v3
def cf:=L (m 5 v7) (a (a (s (a DZ (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cH:=L If Dk
def g7:=L v3 (k 213)
def hb:=L v9 (k 304)
def dp:=L (a (k 213) z1) v3
def qJ:=L (a (k 304) z1) v9
def jM:=L (a (k 172) z1) v4
def dH:=L z1 v5
def w6:=L Dk (m 2 (k 86))
def w7:=L (m 2 (a (k 86) z1)) Dk
def hc:=L Dd (s Db v15)
def w8:=L (a (k 798) z1) v9
def eE:=L (s (s (s Dl (k 31)) (m 15 v15)) (m 20 (s Db v15))) (m 2 v9)
def fA:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def zU:=L (s (s (s Dl (k 21)) (m 15 v15)) (m 20 (s Db v15))) (m 2 v9)
def w9:=L v9 (k 829)
def wa:=L (a (k 829) z1) v9
def zW:=L (s (s (s Dl (k 21)) (m 15 v15)) (m 20 Dd)) (m 2 v9)
def dA:=L (k 2) Dd
def g8:=L (s (s (s Dl (k 31)) (m 15 v15)) (m 20 Dd)) (m 2 v9)
def fB:=L (s Db v15) z0
def fC:=L (s (s (a DY (m 35 v6)) (k 25)) (m 21 v0)) v9
def bt:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fD:=L (m 8 (k 256)) D3
def g9:=E v11 Dn
def zX:=L D3 (m 9 (k 256))
def zZ:=E D3 (m 10 (k 256))
def jN:=L (m 11 (k 256)) D3
def A0:=L D3 (m 15 (k 256))
def A1:=L (m 17 (k 256)) D3
def qK:=L (a (s v15 (m 2 v7)) z1) v3
def bT:=E D3 (k 512)
def cr:=L (m (-3) (k 512)) v14
def wb:=L z0 (a Ds Du)
def eF:=E D3 Di
def di:=L DX v14
def f7:=L Dz D3
def J:=T (a (a (a (a (a (a (a (a Dh (m 40000000120 v6)) (m 398770808 v9)) (m 596417578 v10)) (m (-6492195822) v11)) (m 10 v12)) (m 656102790 v13)) (m 87913236 v14)) (m 600674192 v15)) z0
def eG:=L (s v11 (k 512)) v8
def wd:=L (a DX (m 1 D3)) v15
def cI:=L DX v15
def jO:=L Di v11
def i5:=E v11 Dz
def qL:=L (m 4 (k 512)) v11
def qM:=L (m 4 (k 512)) v8
def cc:=E v11 (k 512)
def A2:=L (m 4 (k 512)) v13
def A3:=L Dz v14
def wg:=L (m 6 (k 512)) v15
def qN:=E D3 Dz
def i6:=L (m (-4) (k 512)) v15
def A4:=L (m 2 (a (k 230) z1)) Dk
def A5:=L (a (k 462) z1) v4
def i7:=E D3 DK
def f8:=L (m 0 (k 512)) v15
def A6:=L (m 2 (a (k 179) z1)) Dk
def A7:=L v7 (k 666)
def A8:=L (a (k 666) z1) v7
def cj:=E v11 Di
def bU:=L DG v15
def dB:=L (a (k 725) z1) v3
def A9:=L (a (k 332) z1) v9
def Aa:=L DQ v10
def Ab:=L (a (k 316) z1) v9
def Ac:=L (a (k 345) z1) v10
def qP:=L (m 4 (a (k 86) z1)) D8
def Ae:=L (a (k 309) z1) v9
def qQ:=L (a (k 1024) v6) v4
def Af:=L (m 5 (k 1024)) D3
def i8:=L (m 7 (k 1024)) D3
def dI:=E v3 (s v4 v7)
def Ag:=L v15 (k 1024)
def jP:=L Dp v13
def Ah:=L v15 Dp
def ga:=L (m 0 (k 1024)) v14
def Ai:=L v15 (s DZ (k 1024))
def Aj:=L (s v15 (k 1024)) v13
def Ak:=L (a DJ (m 2 v15)) v14
def Al:=L v4 (k 921)
def wh:=E v15 z1
def Am:=E D3 Ic
def jQ:=L DJ v14
def qS:=E D3 (m 5 (k 1024))
def An:=L v3 (k 665)
def Ao:=L Dk (m 2 (k 358))
def Ap:=L (a (k 665) z1) v3
def As:=L (m 2 (a (k 358) z1)) Dk
def d6:=E D3 Ib
def d7:=L (m (-3) (k 1024)) v14
def i9:=L Dk DV
def ej:=L (m 2 DQ) Dk
def At:=L D8 (m 4 (k 343))
def wi:=L (m 4 (a (k 343) z1)) D8
def qT:=L DW v15
def wj:=L D8 (m 4 (k 344))
def Au:=L (a z1 z1) v15
def Aw:=L DL Dk
def wk:=L (a (k 852) z1) v3
def Ax:=L (m 4 (a (k 344) z1)) D8
def Ay:=L D8 (m 4 (k 341))
def Az:=L (m 4 DQ) D8
def AA:=L v15 (k 3)
def AB:=L (a (k 3) z1) v15
def AC:=L v9 (k 3358)
def AD:=L (a (k 3358) z1) v9
def ia:=L (m 8 (k 1024)) D3
def AF:=E v11 Dp
def qU:=L DU (a (m 2 v4) (m 2 v0))
def AG:=L z0 DU
def qV:=L v15 (a z1 DU)
def bP:=L (a (a DP v16) v6) v9
def bl:=L (a v2 (m 3 v5)) v16
def wl:=L (a DF (m 1 D3)) v15
def cd:=L z0 v16
def eH:=L (a DH v16) (a v7 v4)
def jR:=L (n (k 256)) v14
def fE:=L (s DZ (m 2 Ie)) v16
def wm:=L v16 (k 256)
def wn:=L v16 Dn
def wo:=L (k 256) v14
def AI:=L v16 (s DZ (k 256))
def qW:=L (s v16 (k 256)) v13
def AJ:=L (s v16 Dn) v14
def AK:=L (a Dw (m 2 v16)) v15
def f9:=L (a v6 v1) (a (a DS v16) v0)
def D:=E v7 (s (a DH v16) v4)
def ib:=L (k 3) v16
def bD:=L (s (a (a (s (m 5 (a (a D4 v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def jS:=L Dw v15
def qX:=L v16 z1
def wp:=L (k 2) v16
def wq:=L (s Db v16) Dd
def bY:=G (m 2 (s (m 3 v4) DH)) (a (m 3 (s v16 v0)) v6)
def cX:=L (m (-3) (k 256)) v15
def qY:=L D8 (m 4 (k 87))
def qZ:=L v10 (k 340)
def jT:=L Dd (s Db v16)
def fF:=L (s (s (s Dm (k 31)) (m 15 v16)) (m 20 (s Db v16))) (m 2 v9)
def e0:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def wr:=L (s (s (s Dm (k 21)) (m 15 v16)) (m 20 (s Db v16))) (m 2 v9)
def ws:=L (s (s (s Dm (k 21)) (m 15 v16)) (m 20 Dd)) (m 2 v9)
def gb:=L (s (s (s Dm (k 31)) (m 15 v16)) (m 20 Dd)) (m 2 v9)
def gc:=L (s Db v16) z0
def gd:=L (s (s (a (m 5 (a (a D4 v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eI:=L (m 4 (s (s (a v15 DH) v7) v4)) v16
def AN:=L v16 Do
def AP:=L (a Dw (m 2 v16)) v14
def AQ:=L DU (m 2 z0)
def wt:=L DU v15
def wu:=L (m 2 DW) DU
def wv:=L v10 (k 347)
def ww:=L (a (k 347) z1) v10
def AR:=L DK D3
def ic:=L (m 7 (k 512)) D3
def ie:=L (n (k 512)) v14
def AS:=L v16 (k 512)
def jU:=L Di v13
def AU:=L v16 Di
def wx:=L (k 512) v14
def AV:=L v16 (s DZ (k 512))
def AW:=L (s v16 (k 512)) v13
def AX:=L (s v16 Di) v14
def AY:=L (a DG (m 2 v16)) v15
def AZ:=L Dk (m 2 (k 230))
def B0:=E D3 (m 4 (k 512))
def B1:=L (a (k 358) z1) v4
def B3:=L Dk (m 2 (k 179))
def B4:=L (a (k 333) z1) v3
def B5:=L (a (k 360) z1) v4
def dq:=E D3 (m 6 (k 512))
def dr:=L (m (-3) (k 512)) v15
def wy:=L Dk (m 2 (k 170))
def r0:=L D8 (m 4 (k 170))
def jV:=L (a (k 426) z1) v3
def gf:=L (m 2 Ia) Dk
def wz:=L v3 (k 426)
def B7:=L D8 (m 4 (k 171))
def B8:=L (m 4 (a (k 171) z1)) D8
def wA:=L Dk (m 2 (k 171))
def B9:=L v10 (k 692)
def Ba:=L (a (k 342) z1) v4
def Bb:=L (m 2 (a (k 171) z1)) Dk
def Bc:=L (a (k 1653) z1) v9
def Bd:=L v9 (k 1679)
def Be:=L (a (k 1679) z1) v9
def jW:=L (m 8 (k 512)) D3
def Bh:=L D3 (m 9 (k 512))
def Bi:=E D3 (m 10 (k 512))
def eJ:=L DR D3
def Bj:=L v10 (k 355)
def wB:=L (a (k 724) z1) v3
def r1:=L v3 (k 725)
def Bk:=L v10 (k 345)
def Bl:=L v7 (k 1366)
def Bm:=L (a (k 1366) z1) v7
def Bn:=L (m 2 (a (k 342) z1)) Dk
def Bp:=L v9 (k 320)
def wC:=L D8 (m 4 (k 85))
def Bq:=L v9 (k 336)
def wD:=L D8 (m 4 (k 84))
def Br:=L D3 (m 15 (k 512))
def Bs:=L (m 17 (k 512)) D3
def Bt:=L v16 (k 1024)
def Bu:=L v16 Dp
def Bv:=L v16 Dx
def wE:=L (s v16 (k 1024)) v13
def Bw:=L (a DJ (m 2 v16)) v14
def eK:=L (m 4 (s (s (a v16 DH) v7) v4)) v17
def Bx:=L v17 (k 256)
def By:=L v17 Dn
def Bz:=L v17 Do
def wG:=L (s v17 (k 256)) v13
def BA:=L (s v17 Dn) v14
def BB:=L (a Dw (m 2 v17)) v15
def BC:=L z0 Id
def r2:=L Id v16
def BD:=L v16 (a z1 Id)
def BE:=L Id (m 2 z0)
def wH:=L (m 2 DW) Id
def BF:=L v17 (k 512)
def BG:=L v17 Di
def BH:=L v17 Dz
def wI:=L (s v17 (k 512)) v13
def BI:=L (s v17 Di) v14
def BJ:=L (a DG (m 2 v17)) v15
def BK:=L v15 z0
def M:Int:=160000000000
def N:Int:=160000000040
def be:Int:=1201348384
def bf:Int:=1312205580
def bg:Int:=175826472
def bk:Int:=759918676
def bm:Int:=480000000120
def bn:Int:=3306091396
def bo:Int:=3467910884
def bu:Int:=440759896
def bv:Int:=453459140
def bw:Int:=8368732
def bA:Int:=2258943836
def bB:Int:=32610630624
def bE:Int:=4600412488
def bF:Int:=4623629560
def bG:Int:=480000000000
def bH:Int:=797541616
def bJ:Int:=1546155404
def bN:Int:=29135452648
def ca:Int:=139726907476
def cb:Int:=24516691302
def cg:Int:=21572646122
def ch:Int:=2550248368
def ci:Int:=988926114
def ck:Int:=130735666
def cl:Int:=398770808
def cn:Int:=1192835156
def co:Int:=1322279688
def cp:Int:=1360377420
def cq:Int:=25106196
def cu:Int:=9581457399
def cy:Int:=1275124184
def cz:Int:=3249266546
def cB:Int:=3604045152
def cC:Int:=3936616740
def cD:Int:=527479416
def cE:Int:=6498533092
def cJ:Int:=120
def cT:Int:=13801237464
def cU:Int:=13870888680
def cV:Int:=97831891872
def cY:Int:=29453725178
def cZ:Int:=8388622243
def d2:Int:=1977852228
def d3:Int:=33261732994
def d4:Int:=419180722428
def d5:Int:=80000000000
def d8:=-1868575823
def d9:Int:=2279756028
def da:Int:=3808007816
def db:Int:=38253725520
def dc:Int:=389202352
def dk:Int:=784413996
def dl:Int:=80000000020
def ds:=-14163005059
def dt:Int:=2400000000600
def du:Int:=261471332
def dv:Int:=2860064194
def dw:Int:=2944045180
def dx:Int:=800000000000
def dC:Int:=164170744
def dD:Int:=240000000060
def dE:Int:=800000000200
def dF:Int:=9889261140
def dK:Int:=1167607056
def dL:Int:=240000000000
def dM:Int:=2400000000000
def dN:Int:=332617329940
def dO:Int:=34114590703
def dP:Int:=392206998
def dQ:Int:=4638466212
def dR:Int:=57120117240
def dS:Int:=69354443400
def e1:=-18697247557
def e2:=-5403620871
def e3:Int:=10403732652
def e4:Int:=1129471918
def e5:Int:=16530456980
def e6:Int:=17339554420
def e7:Int:=25165866729
def e8:Int:=33562495914
def e9:Int:=3825372552
def ea:Int:=6795778953
def eb:Int:=69006187320
def ec:Int:=8580192582
def ed:Int:=97300588
def ee:Int:=9918274188
def ek:Int:=11294719180
def el:Int:=12751241840
def em:Int:=14720225900
def en:Int:=1653045698
def eo:Int:=1733955442
def ep:Int:=2392624848
def er:Int:=28744372197
def es:Int:=291901764
def et:Int:=600674192
def eu:Int:=656102790
def ev:Int:=87913236
def eL:Int:=120000000000
def eM:Int:=120000000030
def eN:Int:=148553877456
def eO:Int:=16777244486
def eP:Int:=345699113
def eQ:Int:=3987708080
def eR:Int:=596417578
def eS:Int:=65367833
def eT:Int:=66523465988
def eU:Int:=665454788188
def eV:Int:=87406357944
def eW:Int:=887359247
def fa:Int:=123062946924
def fb:Int:=1241840933
def fc:Int:=12553098
def fd:Int:=14163005059
def fe:Int:=1472022590
def ff:Int:=1640430702432
def fg:Int:=19162914798
def fh:Int:=2300206244
def fi:Int:=2311814780
def fj:Int:=29254860324
def fk:Int:=394045119824
def fl:Int:=455472909708
def fm:Int:=49033382604
def fo:Int:=661139844
def fp:Int:=6776831508
def fq:Int:=680188710
def fr:Int:=736011295
def fs:Int:=9747799638
def fG:Int:=10469045136
def fH:Int:=12295214805
def fI:Int:=1307356660
def fJ:Int:=17160385164
def fK:Int:=17163822539
def fL:Int:=178066766808
def fM:Int:=194601176
def fN:Int:=2385670312
def fO:Int:=2856005862
def fP:Int:=29667783420
def fQ:Int:=3043473732
def fR:Int:=379959338
def fS:Int:=4010100507
def fT:Int:=4058713204
def fU:Int:=40828729202
def fV:Int:=583803528
def fW:Int:=635575617
def fX:Int:=637562092
def fY:Int:=8020198014
def fZ:Int:=88361175534
def g0:Int:=894626367
def g1:Int:=99785198982
def gh:=-9342879115
def gi:Int:=1054958832
def gj:Int:=110966620596
def gk:Int:=1159616553
def gl:Int:=1196312424
def gm:Int:=11963124240
def gn:Int:=1269106452
def go:Int:=1297093858
def gp:Int:=13055795996
def gq:Int:=1598246414
def gr:Int:=17630915889
def gs:Int:=181665612441
def gu:Int:=19040039080
def gv:Int:=195663783744
def gw:Int:=220379948
def gx:Int:=2203799480
def gy:Int:=22258345851
def gz:Int:=226729570
def gA:Int:=2267295700
def gB:Int:=23002062440
def gC:Int:=23118147800
def gD:Int:=2402696768
def gE:Int:=3193819133
def gF:Int:=340094355
def gG:Int:=351652944
def gH:Int:=3601959820
def gI:Int:=3922069980
def gJ:Int:=40855868764
def gK:Int:=41020982308
def gL:Int:=4184366
def gM:Int:=41843660
def gN:Int:=499332827
def gO:Int:=6276549
def gP:Int:=6840054574
def gQ:Int:=7208090304
def gR:Int:=7730777020
def gS:Int:=7873233480
def gT:Int:=8832135540
def gU:Int:=883286718
def gV:Int:=952001954
def hd:Int:=101539693636
def he:Int:=11326298255
def hf:Int:=11424023448
def hg:Int:=1443999884
def hh:Int:=14838897234
def hi:Int:=1595083232
def hj:Int:=163053153120
def hk:Int:=164821019
def hl:Int:=166241307884
def hm:Int:=17890318544
def hn:Int:=1904003908
def ho:Int:=1997331308
def hp:Int:=20185068049
def hq:Int:=22652596510
def hr:Int:=23554312480
def hs:Int:=2409447904
def ht:Int:=2624411160
def hu:Int:=2831825582
def hv:Int:=29120948912
def hw:Int:=294704054212
def hx:Int:=29778805042
def hy:Int:=31671735528
def hz:Int:=328928065
def hA:Int:=330569922
def hB:Int:=34710642644
def hC:Int:=3489681712
def hD:Int:=39180537312
def hE:Int:=40000000000
def hF:Int:=40000000010
def hG:Int:=43145292244
def hH:Int:=4559512056
def hI:Int:=579753008
def hJ:Int:=5888578120
def hK:Int:=5933556684
def hL:Int:=6006741920
def hM:Int:=650673684
def hN:Int:=6561027900
def hO:Int:=6900618732
def hP:Int:=762391761960
def hQ:Int:=7634054396
def hR:Int:=81722304340
def hS:Int:=879132360
def hT:Int:=96344462468
def ij:=-178066766808
def ik:=-379959338
def il:=-759918676
def im:Int:=10293982405
def io:Int:=10322206332
def ip:Int:=11187498638
def iq:Int:=11216123728
def ir:Int:=1150103122
def it:Int:=1155907390
def iu:Int:=1162397387
def iv:Int:=11651459316
def iw:Int:=11902853164
def ix:Int:=12984391644
def iy:Int:=138546369099
def iz:Int:=14132587488
def iA:Int:=14567726324
def iB:Int:=1497998481
def iC:Int:=1519837352
def iD:Int:=18813246316
def iE:Int:=196103499
def iF:Int:=1993854040
def iG:Int:=2208033885
def iH:Int:=22432169376
def iI:Int:=25899585520
def iJ:Int:=2701130361
def iK:Int:=2966778342
def iL:Int:=34395293616
def iM:Int:=3799593380
def iN:Int:=400000002400
def iO:Int:=4131109488
def iP:Int:=4273743919
def iQ:Int:=4517887672
def iR:Int:=46555495884
def iS:Int:=4921897408
def iT:Int:=4944630570
def iU:Int:=4959137094
def iV:Int:=50309983981
def iW:Int:=50331733458
def iX:Int:=5403620871
def iY:Int:=5525527212
def iZ:Int:=5712011724
def j0:Int:=5772150008
def j1:Int:=5888090360
def j2:Int:=59355588936
def j3:Int:=60250868308
def j4:Int:=60634402416
def j5:Int:=657856130
def j6:Int:=6612182792
def j7:Int:=6935444340
def j8:Int:=6935821768
def j9:Int:=6966104883
def ja:Int:=726662449764
def jb:Int:=761173502028
def jc:Int:=7980783184
def jd:Int:=84633911008
def je:Int:=8769575700
def jf:Int:=9614361384
def jX:=-1899796690
def jY:=-2258943836
def jZ:=-242220816588
def l0:=-27018104355
def l1:=-31448489397
def l2:=-56091742671
def l3:=-6795778953
def l4:=-93486237785
def l5:Int:=1032777372
def l6:Int:=10376750864
def l7:Int:=104795180607
def l8:Int:=10497644640
def l9:Int:=11178670744
def la:Int:=115010312200
def lb:Int:=115590739000
def lc:Int:=119157869664
def ld:Int:=125510101268
def lf:Int:=12775276532
def lg:Int:=129446615264
def lh:Int:=134459347872
def li:Int:=136267648160
def lj:Int:=1406611776
def lk:Int:=14216806208
def ll:Int:=14407839280
def lm:Int:=14420968614
def ln:Int:=14833891710
def lo:Int:=15246816406
def lp:Int:=1532272978
def lq:Int:=15518498628
def lr:Int:=157885410078
def ls:Int:=158511259208
def lu:Int:=1624633273
def lv:Int:=166693078616
def lw:Int:=1683657489
def lx:Int:=17015915038
def ly:Int:=17147934944
def lz:Int:=176722351068
def lA:Int:=178479678532
def lB:Int:=178892613000
def lC:Int:=1789252734
def lD:Int:=1802022576
def lE:Int:=185974383236
def lF:Int:=1908513599
def lG:Int:=1912686276
def lH:Int:=19126862760
def lI:Int:=1922784782
def lJ:Int:=1961034990
def lK:Int:=1968308370
def lL:Int:=19749132172
def lM:Int:=19894789327
def lN:Int:=200000001200
def lO:Int:=208527122202
def lP:Int:=21325209312
def lQ:Int:=21368719595
def lR:Int:=21894119548
def lS:Int:=236686303012
def lT:Int:=2403590346
def lU:Int:=24686547260
def lV:Int:=2493628976
def lW:Int:=2614713320
def lX:Int:=263739708
def lY:Int:=26870002354
def lZ:Int:=280371597684
def o0:Int:=29564766184
def o1:Int:=298208789
def o2:Int:=3003370960
def o3:Int:=30125434154
def o4:Int:=3161173502028
def o5:Int:=320000000000
def o6:Int:=320000000080
def o7:Int:=3212082478
def o8:Int:=3280513950
def o9:Int:=34353566400
def oa:Int:=34931726869
def ob:Int:=3493172686900
def oc:Int:=3578505468
def od:Int:=36335531556
def oe:Int:=37736969160
def og:Int:=3955704456
def oh:Int:=3994662616
def oi:Int:=4000000000000
def oj:Int:=4000000001000
def ol:Int:=40861152170
def om:Int:=42457542920
def oo:Int:=43216146862
def op:Int:=439566180
def oq:Int:=4416067770
def os:Int:=4716598939
def ot:Int:=48172231234
def ou:Int:=49591370940
def ov:Int:=50826117464
def ow:Int:=51469912025
def ox:Int:=5201866326
def oy:Int:=52018663260
def oz:Int:=5205936518
def oA:Int:=53806953620
def oB:Int:=5385033392
def oC:Int:=554185476396
def oD:Int:=5605727469
def oE:Int:=56091742671
def oF:Int:=5647359590
def oG:Int:=5663651164
def oH:Int:=57003446448
def oI:Int:=57488744394
def oJ:Int:=58278539292
def oK:Int:=58907450356
def oL:Int:=59166979182
def oM:Int:=5949244104
def oN:Int:=59557610084
def oO:Int:=5964175780
def oP:Int:=5981562120
def oQ:Int:=602361976
def oR:Int:=60584979960
def oS:Int:=6347378240
def oT:Int:=6392985656
def oU:Int:=66086070728
def oV:Int:=69863453738
def oW:Int:=698634537380
def oX:Int:=73253399040
def oY:Int:=7360112950
def oZ:Int:=74730047084
def q0:Int:=75975342120
def q1:Int:=76708831292
def q2:Int:=76708846760
def q3:Int:=76939984896
def q4:Int:=7917933882
def q5:Int:=7952942730
def q6:Int:=80740272196
def q7:Int:=80904144144
def q8:Int:=81526576560
def q9:Int:=8202364801
def qa:Int:=8293390000
def qb:Int:=85107490484
def qc:Int:=8669777210
def qd:Int:=88318681160
def qe:Int:=8945159272
def qf:Int:=90029387892
def qg:Int:=90302185836
def qh:Int:=910945639416
def qi:Int:=95200195400
def qj:Int:=9610787072
def qk:Int:=9874566086
def r4:=-11294719180
def r5:=-14117538735
def r6:=-1415912791
def r7:=-1862566531
def r8:=-18662518085
def r9:=-2279756028
def ra:=-3464786596
def rb:=-5396666335
def rc:=-561219163
def rd:=-70815025295
def re:Int:=0x975704e4000
def rf:Int:=0x975704e4a28
def rg:Int:=100142024520
def rh:Int:=106193034380
def ri:Int:=112565229920
def rj:Int:=114977488788
def rk:Int:=116766265087
def rl:Int:=117362377468
def rm:Int:=118540556343
def rn:Int:=118712026807
def ro:Int:=1213562162160
def rp:Int:=125457635037
def rq:Int:=127472773164
def rr:Int:=139726901476
def rs:Int:=145677263240
def rt:Int:=147100147812
def ru:Int:=149172094168
def rv:Int:=151824303236
def rw:Int:=159999988000
def rx:Int:=160943747964
def ry:Int:=167748830845
def rz:Int:=170737529776
def rA:Int:=172880921406
def rB:Int:=177791754804
def rC:Int:=182187440744
def rD:Int:=183940286520
def rE:Int:=186133380924
def rF:Int:=187272615520
def rG:Int:=191707460284
def rH:Int:=195665320704
def rI:Int:=197269102416
def rJ:Int:=205773692836
def rK:Int:=2095903612140
def rL:Int:=224567550814
def rM:Int:=240556779228
def rN:Int:=242220816588
def rO:Int:=242712432432
def rP:Int:=245166913020
def rQ:Int:=246011424504
def rR:Int:=253724500676
def rS:Int:=254130587320
def rT:Int:=260885044992
def rU:Int:=280966157952
def rV:Int:=282175715652
def rW:Int:=288178034372
def rX:Int:=289033387404
def rY:Int:=318698941392
def rZ:Int:=3200000000000
def t0:Int:=3200000000800
def t1:Int:=336482540640
def t2:Int:=386958447500
def t3:Int:=426971921547
def t4:Int:=489159459360
def t5:Int:=494738475576
def t6:Int:=496344464868
def t7:Int:=546810234144
def t8:Int:=815265765600
@[reducible] def c0:List FQ.C:=[p [jg,hU] [1,1],p [hU,jg] [1,1],p [xU,z7] [1,1],p [jg,zn] [1,1],p [zM,Aq] [1,1],p [Bf,BR] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ih,eX,wQ] [4,1,1],p [ih,eX,wY] [4,1,1],p [ih,eX,x7] [4,1,1],p [hU,xc,xk] [2,1,1],p [h,xw,jk] [2,1,1],p [th,jg,tk] [1,1,1],p [h,y0,y4] [2,1,1],p [jn,eX,yj] [4,1,1],p [jn,eX,ys] [4,1,1],p [jn,eX,yB] [4,1,1],p [th,yH,tk] [1,1,1],p [h,yO,yW] [2,1,1],p [hU,z8,za] [2,1,1],p [hU,zb,ze] [2,1,1],p [tJ,zj,zk] [2,1,1],p [tJ,zl,zm] [2,1,1],p [qB,eX,zo] [4,1,1],p [qB,eX,zp] [4,1,1],p [qB,eX,zt] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [zw,zA] [1,1],p [zC,zD] [1,1],p [tT,tW] [1,1],p [tW,tT] [1,1],p [zI,zN] [1,1],p [w4,w5] [1,1],p [w5,w4] [1,1],p [zV,zY] [1,1],p [wc,wf] [1,1],p [wf,wc] [1,1]]
@[reducible] def c3:List FQ.C:=[p [ih,qO,Ad,qR,Ar,Av] [8,-4,1,4,4,8],p [ih,qO,AE,qR,AH,AL] [8,-4,1,4,4,8],p [jn,qO,AM,qR,AO,AT] [8,-4,1,4,4,8],p [h,B2,B6,Bg,Bo,wF] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [dj,BL,BM,BN,BO,BP,BQ] [10,12,-6,1,10,-6,2],p [h,dJ,e,ig,BS,BT,BU] [3,2,3,4,1,1,6],p [dj,b9,cS,ig,wJ,BV,gg] [5,3,3,4,1,6,3],p [dj,b9,BW,BX,BY,r3] [2,1,1,1,-3,1],p [h,BZ,ii,D0,D1,gg,D2] [3,4,3,1,2,3,8],p [h,dJ,e,wK,wL,ql,wM] [3,2,3,1,1,-4,6],p [dj,b9,cS,wN,ft,wO,gg] [5,3,3,1,-4,6,3],p [h,gW,gX,ft,wP,gg,qm] [3,3,1,-4,2,3,8],p [dj,b9,cS,cF,wR,wS,wT] [5,3,3,3,4,1,6],p [h,b9,wU,jh,wV,wW,wX] [3,3,4,3,1,2,8],p [dj,b9,cS,wZ,wJ,gg,x0] [5,3,3,4,1,3,6]]
@[reducible] def c5:List FQ.C:=[p [h,t9,ig,x1,x2,x3,ta,x4] [3,3,4,3,1,2,3,8],p [h,dJ,e,ig,x5,x6,x8,x9] [3,3,5,6,1,-1,1,9],p [dj,tb,ig,xa,xb,tc,ji,r3] [3,1,2,-1,1,3,-5,-1],p [h,t9,jh,qn,td,te,ta,xd] [3,3,3,1,-4,2,3,8],p [h,dJ,e,xe,xf,ft,xg,wF] [3,3,5,1,-1,-6,1,9],p [dj,tb,hV,xh,ft,tf,ji,r3] [3,1,-1,1,-2,3,-5,-1],p [h,b9,jj,xi,xj,xl,xm,b4] [28,4,4,12,-1,4,12,12]]
@[reducible] def c6:List FQ.C:=[p [h,b9,cS,cF,ef,eY,eZ,xn,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xo,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xp,f0] [1,51,43,2,2,1,4,1,1],p [h,dJ,e,cF,gY,qo,gZ,h0,xq] [14,6,1,2,2,2,5,-1,1],p [h,dJ,e,cF,gY,qo,gZ,h0,xr] [14,6,1,2,2,2,5,-1,1],p [dj,xs,xt,xu,xv,xx,xy,xz] [14,4,12,8,-3,6,6,12],p [h,dJ,gW,gX,hW,tg,xA,xB] [12,8,4,4,12,8,-3,12],p [h,b9,cS,cF,ef,eY,eZ,xC,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xD,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xE,f0] [1,51,43,2,2,1,4,1,1],p [h,dJ,e,cF,gY,qp,gZ,h0,xF] [14,6,1,2,2,2,5,-1,1],p [h,dJ,e,cF,gY,qp,gZ,h0,xG] [14,6,1,2,2,2,5,-1,1],p [h,dJ,gW,gX,hW,ft,xH,xI] [12,8,4,4,12,8,3,12],p [h,b9,cS,cF,ef,eY,eZ,xJ,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xK,f0] [1,51,43,2,2,1,4,-1,1],p [h,b9,cS,cF,ef,eY,eZ,xL,f0] [1,51,43,2,2,1,4,1,1],p [h,dJ,e,cF,gY,jl,gZ,h0,xM] [14,6,1,2,2,2,5,-1,1],p [h,dJ,e,cF,gY,jl,gZ,h0,xN] [14,6,1,2,2,2,5,-1,1],p [h,dJ,gW,gX,hW,xO,xP,xQ] [12,8,4,4,12,8,-3,12]]
@[reducible] def c7:List FQ.C:=[p [dj,b9,cS,cF,t,ti,xR,tj,xS,xT] [10,14,6,6,2,2,12,-6,1,10],p [h,b9,e,tl,qo,tm,tn,xV,xW,xX] [14,6,2,2,12,6,-6,1,16,6],p [h,b9,jj,xY,qq,qr,xZ,jm,hX,f1] [56,8,8,8,24,-4,-1,4,20,24],p [h,tp,jh,qn,tq,y1,y2,y3,tr,ts] [3,1,3,1,4,4,-1,2,4,1],p [dj,b9,cS,hV,tg,y5,qs,qt,tc,tt] [20,42,42,25,50,-10,15,1,5,2],p [h,b9,jj,tu,qq,qr,y6,y7,jm,y8] [14,2,2,12,6,-6,1,6,6,16],p [dj,b9,cS,cF,t,ti,y9,tj,ya,yb] [10,14,6,6,2,2,12,-6,1,10],p [h,b9,e,tl,qp,tm,tn,yc,yd,ye] [14,6,2,2,12,6,-6,1,16,6],p [h,b9,jj,tu,qq,qr,yf,jm,yg,f1] [56,8,8,8,24,-4,-1,4,20,24],p [dj,b9,cS,hV,tv,tw,qs,qt,yh,yi] [20,42,42,25,50,-10,15,1,5,2],p [h,tp,jh,qn,tq,td,yk,te,tx,ts] [3,1,3,1,4,4,1,2,4,1],p [dj,b9,cS,hV,ft,yl,qs,qt,tf,tt] [20,42,42,25,50,10,15,1,5,2],p [dj,b9,cS,cF,ef,jl,qu,ym,yn,yo] [8,16,4,4,4,8,-4,1,4,4],p [dj,b9,cS,cF,ef,jl,qu,yp,yq,jm] [10,14,6,2,2,12,-6,1,10,6]]
@[reducible] def c8:List FQ.C:=[p [h,b9,e,hV,tv,tw,yr,yt,yu,ty,bj] [105,48,2,60,cJ,-10,1,100,4,1,55],p [h,yv,yw,yx,yy,yz,yA,yC,yD,g2,yE] [33,5,3,22,1,2,40,4,1,4,11]]
@[reducible] def c9:List FQ.C:=[p [h,b9,ii,jo,jp,qv,yF,yG,jq,tz,tA,tr] [292,80,292,92,316,80,584,-139,8,8,32,236],p [h,b9,ii,jo,jp,qv,yI,yJ,jq,yK,yL,yM] [292,16,292,92,316,80,584,-139,8,32,8,236],p [h,b9,ii,jo,jp,ql,tB,jq,yN,ew,yP,yQ] [21,30,21,55,180,140,30,3,49,19,12,3],p [h,b9,ii,jo,jp,qv,ql,tB,jq,tz,tA,tx] [292,80,292,92,316,80,584,139,8,8,32,236],p [h,gW,gX,hW,ft,tC,tD,gg,tE,yR,yS,qm] [63,63,53,40,-132,2,4,129,80,8,2,278],p [h,gW,gX,hW,ft,tC,tD,gg,tE,yT,yU,qm] [63,63,53,40,-132,2,4,129,80,8,2,278]]
@[reducible] def c10:List FQ.C:=[p [h,yV,cF,yX,qu,yY,yZ,z2,z3,z4,jr,z5,z6] [105,153,2,105,60,cJ,-10,1,100,4,153,1,55]]
@[reducible] def c11:List FQ.C:=[p [bp,c,h,z9,b,j,l,o,I,tF,z,x,cv,d,y] [2,e4,558329131,160,iA,20,ci,fe,9901615031,14615076591,9901614871,15483308538,-8547487198,en,eo],p [bp,c,B,h,b,j,l,i,bi,cW,A,dT,dU,js,bh] [12,fp,ee,rD,eV,cJ,hK,gT,45897040132,83538836600,dL,9361020388,rt,47178769443,e3],p [bp,c,B,h,b,l,i,bi,cW,A,dT,dU,js,bq,zc] [12,fp,ee,rD,eV,hK,gT,45897040132,83538836600,dL,9361020388,rt,47178769443,cJ,e3],p [bp,c,B,h,b,j,l,i,bi,cW,A,dT,dU,tG,zd] [12,fp,ee,rD,eV,cJ,hK,gT,45897040132,83538836600,dL,9361020388,rt,36775036791,e3],p [bb,c,e,b,j,l,cW,A,z,x,cv,d,y,ey,tH] [1,hE,3924342852,oa,hF,fX,10662602055,10662601656,16630866497,2601,4716596338,ir,it,14598736230,13646734276],p [bb,c,f,e,t,w,j,l,A,z,d,cv,y,fu,jt] [2,d5,99866822557,368634447606,88398324143,oV,dl,cy,rr,14726862589,fh,-60430255860,fi,hn,188265151902],p [bb,c,h,b,j,l,cK,I,z,cv,d,y,fu,ju,jv] [1,hE,3000,oa,hF,fX,7293472254,25273134411,19999998500,os,ir,it,gV,10662604257,10662604656],p [bb,c,e,b,w,j,l,A,z,x,cv,d,y,fu,jw] [8,o5,45346411341,276663481247,2790333705,o6,5100496736,82510479543,oK,76929836133,-41987378326,9200824976,9247259120,7616015632,76929815325],p [bb,c,f,e,t,w,j,l,i,A,d,cv,y,r,jt] [2,d5,85139959968,339180722428,103125186732,oV,dl,cy,16630866497,rr,fh,-60430255860,fi,14726862589,188265151902],p [bb,c,h,b,j,l,o,cK,I,z,cv,d,y,ju,jv] [1,hE,3000,oa,hF,fX,gV,7293472254,23369130503,19999998500,os,ir,it,10662604257,10662604656],p [bb,c,h,b,j,l,i,A,z,x,cv,d,y,r,jw] [2,d5,7848685704,oV,dl,cy,12543023317,29173889016,4087843180,lP,-11892011434,fh,fi,10639019409,29173889814],p [bb,c,bx,h,b,j,l,i,bi,cW,A,dT,dU,tI,zf] [3,eL,3450309366,7803,l7,eM,lG,fO,20835042112,23345545655,81880412262,8642268313,49892599491,16010599077,3467722170],p [bb,c,bx,h,b,l,i,bi,cW,A,dT,dU,tI,cw,zg] [3,eL,3450309366,7803,l7,lG,fO,20835042112,23345545655,81880412262,8642268313,49892599491,16010599077,eM,3467722170],p [bb,c,bx,h,b,j,l,i,bi,cW,A,dT,dU,zh,zi] [3,eL,3450309366,7803,l7,eM,lG,fO,20835042112,23345545655,81880412262,8642268313,49892599491,12542876907,3467722170]]
@[reducible] def c12:List FQ.C:=[p [bc,c,B,h,b,j,l,i,bi,cW,A,dT,dU,js,W,b6] [4,M,bu,10428205824,bJ,N,du,dc,1940460556,3779667832,10557244696,279045372,cE,2078092411,bw,bv],p [bc,c,B,bh,h,b,l,i,bi,cW,A,dT,dU,js,bq,eg] [4,M,bu,bw,10428205824,bJ,du,dc,1940460556,3779667832,10557244696,279045372,cE,2078092411,N,bv],p [bc,c,B,bh,h,b,j,l,i,bi,cW,A,dT,dU,tG,qw] [4,M,bu,bw,10428205824,bJ,N,du,dc,1940460556,3779667832,10557244696,279045372,cE,1624633271,bv],p [bp,c,B,f,e,q,t,b,j,h1,qx,z,x,b0,dV,cs] [4,bA,bn,28405074015,142233041201,31884484215,15892004257,bN,40,fb,iS,13453788715,qf,r5,fr,bo],p [bp,c,B,f,e,t,b,j,A,z,x,f2,b0,cL,dV,cs] [12,fp,ee,rJ,t3,25254676491,eV,cJ,rp,62509904481,rM,fP,-47319979937,fb,iG,e3],p [bp,c,B,e,q,b,j,bS,o,I,A,z,b0,cL,h2,cs] [1,564735959,826522849,4401104514,3296417937,7283863162,10,15158600604,fr,2369084511,11862179824,7313715081,-7124375142,hk,gr,866977721],p [bp,c,B,f,e,q,t,b,j,i,x,b0,r,h3,cs,cM] [4,bA,bn,lo,90252763380,30966607624,fj,bN,40,cb,qg,ds,cg,ci,bo,dF],p [bp,c,B,f,e,t,b,j,bS,i,A,x,b0,r,cs,tK] [4,bA,bn,100604360300,rg,9476338044,bN,40,dF,cb,gJ,qg,ds,cg,bo,ci],p [bp,c,B,f,e,q,t,b,j,bS,i,x,b0,r,cs,qy] [4,bA,bn,412924696,40806457680,gJ,fj,bN,40,dF,cb,50745141276,ds,cg,bo,ci],p [bp,c,B,f,e,q,t,b,j,i,x,b0,r,dW,cs,jx] [4,bA,bn,30080708116,oR,gJ,lm,bN,40,cb,j4,ds,cg,ln,bo,ci],p [bp,c,B,f,e,q,t,b,j,bS,i,x,b0,r,cs,qz] [4,bA,bn,3709345076,40806457680,gJ,fj,bN,40,6592840760,cb,50745141276,ds,cg,bo,hk],p [bp,c,B,f,e,q,t,b,j,bS,i,x,b0,r,cs,tL] [8,iQ,j6,20604371672,107984278400,81711737528,58509720648,58270905296,80,6592840760,fm,114675964072,-28326010118,hG,j8,hk],p [bp,c,B,h,e,t,b,j,o,I,z,x,b0,fv,cs,cM] [4,bA,bn,8590436936,48571045224,44501676730,bN,40,dw,78701162824,63867272714,11188096716,ds,ci,bo,fP],p [bp,c,B,e,q,t,b,j,i,A,x,b0,r,fv,cs,jx] [4,bA,bn,30917196540,28907217035,39144121464,bN,40,cb,2059390589,50745141276,ds,cg,494463057,bo,494463057],p [bp,c,B,e,q,t,b,j,i,A,x,b0,r,dW,h4,cs] [4,bA,bn,oR,26434901750,lm,bN,40,cb,14420967014,j4,ds,cg,ln,ci,bo],p [bp,c,B,f,t,b,j,i,z,x,b0,r,dy,cs,jy,cM] [40,22589438360,33060913960,88158709165,782520679670,291354526480,400,115806836970,129360076050,438522744000,-141630050590,86366385170,3870825953,34679108840,6018435187,369850428110],p [bp,c,B,f,t,b,j,o,I,z,x,b0,cs,tM,qA,cM] [20,ek,e5,2188151190,322459904370,rs,200,em,64746218640,154956565830,98892668260,rd,e6,3870825953,1073804617,126862824760],p [bp,c,B,e,q,t,b,j,bS,i,x,b0,r,cs,tN,qy] [20,ek,e5,198870729700,203247032080,147306613360,rs,200,50478617440,122583456510,251661082900,rd,107863230610,e6,51615587,4893014983],p [bp,c,B,f,e,q,t,b,j,i,x,b0,r,dy,cs,jz] [4,bA,bn,lo,52493766300,38158797544,fj,bN,40,cb,57937331196,ds,cg,269707122,bo,719218992],p [bp,c,B,t,b,j,o,cK,I,z,x,b0,dy,cs,jA,cM] [500,282367979500,413261424500,7738859975230,3641931581000,5000,368005647500,989422362920,2100130280960,4114651553230,2231579299020,-1770375632375,51394542006,433488860500,12036870374,4593038175440],p [bp,c,B,e,q,t,b,j,bS,i,x,d0,b0,r,cs,qz] [4,bA,bn,33387767528,gJ,fj,bN,40,6592840760,cb,47035796200,3709345076,ds,cg,bo,hk],p [bp,c,B,t,b,j,o,cK,I,z,x,b0,dy,cs,jB,cM] [520,293662698680,429791881480,8159153581680,3787608844240,5200,382725873400,1110849975980,1683401684640,4028870711580,2571209374760,-1841190657670,56339172576,450828414920,6018435187,4747871213560],p [bp,c,B,f,t,b,j,i,z,x,b0,r,dm,cs,jy,cM] [60,33884157540,ou,25790350040,1270551668330,437031789720,600,115647866160,252102503370,580367596940,-212445075885,71487188460,7741651906,oy,7092239804,612838031460],p [bp,c,B,t,b,j,o,cK,I,z,x,b0,dm,cs,qA,cM] [60,33884157540,ou,0xebc6c9c3e2,437031789720,600,44160677700,186976844080,194238655920,464869697490,296678004780,-212445075885,7741651906,oy,7092239804,612838031460],p [bp,c,B,f,e,q,t,b,j,i,x,b0,r,dm,cs,jz] [20,ek,e5,83651027885,302924899800,204279343820,146274301620,rs,200,122583456510,303172012080,rd,107863230610,1483389171,e6,3461241399],p [bp,c,B,t,b,j,o,cK,I,z,x,b0,dm,cs,jA,cM] [380,214599664420,314078682620,6354363367630,2767868001560,3800,279684292100,1101443881460,1513867746320,3086019546850,1737115900860,-1345485480605,51394542006,329451533980,7092239804,3881307532580],p [bp,c,B,t,b,j,o,cK,I,z,x,b0,dm,cs,jB,cM] [200,112947191800,165304569800,3387328487040,1456772632400,2000,147202259000,611435747260,647462186400,1549565658300,988926682600,-708150252950,28169586288,173395544200,1773059951,2042793438200],p [bp,c,B,f,e,t,b,j,h1,qx,A,z,x,cN,dV,dd] [4,bA,bn,60289558230,142233041201,15892004257,bN,40,fb,iS,31884484215,13453788715,qf,r5,fr,bo],p [bp,c,B,f,e,t,b,j,A,z,x,f2,cN,cL,dV,dd] [12,fp,ee,rJ,t3,25254676491,eV,cJ,rp,62509904481,rM,fP,-47319979937,fb,iG,e3],p [bp,c,B,e,q,b,j,bS,o,I,A,z,cN,cL,h2,dd] [1,564735959,826522849,4401104514,3296417937,7283863162,10,15158600604,fr,2369084511,11862179824,7313715081,-7124375142,hk,gr,866977721],p [bp,c,B,f,e,q,t,b,j,bS,i,x,cN,r,h3,dd] [4,bA,bn,lo,rg,gJ,9476338044,bN,40,dF,cb,qg,ds,cg,ci,bo],p [bp,c,B,e,q,b,j,bS,o,I,A,z,x,cN,fv,dd] [4,bA,bn,39980611488,6243456374,bN,40,fP,dw,fm,14833890110,fm,11188096716,ds,ci,bo]]
@[reducible] def c13:List FQ.C:=[p [bp,c,B,e,q,t,b,j,i,A,x,cN,r,dW,h4,dd] [4,bA,bn,oR,26434901750,lm,bN,40,cb,14420967014,j4,ds,cg,ln,ci,bo],p [bp,c,B,ce,h,b,j,bS,o,I,A,z,cN,cL,dy,dd] [100,56473595900,82652284900,81083797885,88817025270,728386316200,1000,1339550901510,73601129500,236908451100,0xfa77a8079c,731371508100,-330434336605,4728157974,gr,86697772100],p [bp,c,B,ce,h,b,j,bS,o,I,A,z,cN,cL,dm,dd] [80,45178876720,66121827920,58990066345,529956660,582709052960,800,1212688048320,58880903600,189526760880,860599459760,585097206480,-276101413210,1431737594,gr,69358217680],p [bp,c,B,f,e,t,bV,b,j,h1,A,z,x,d1,dV,dd] [4,bA,bn,67672404342,152076836017,8509158145,iS,bN,40,fb,31884484215,20836634827,qf,14117538735,fr,bo],p [bp,c,B,f,e,t,b,j,A,z,x,f2,d1,cL,dV,dd] [12,fp,ee,rJ,t3,25254676491,eV,cJ,rp,62509904481,rM,fP,47319979937,fb,iG,e3],p [bp,c,B,e,q,b,j,bS,o,I,A,z,d1,cL,h2,dd] [1,564735959,826522849,4401104514,3296417937,7283863162,10,15158600604,fr,2369084511,11862179824,7313715081,7124375142,hk,gr,866977721],p [bp,c,B,f,e,q,t,b,j,bS,i,x,d1,r,h3,dd] [4,bA,bn,lo,rg,gJ,9476338044,bN,40,dF,cb,qg,fd,cg,ci,bo],p [bp,c,B,e,q,b,j,bS,o,I,A,z,x,d1,fv,dd] [4,bA,bn,39980611488,6243456374,bN,40,fP,dw,fm,14833890110,fm,11188096716,fd,ci,bo],p [bp,c,B,e,q,t,b,j,i,A,x,d1,r,dW,h4,dd] [4,bA,bn,oR,26434901750,lm,bN,40,cb,14420967014,j4,fd,cg,ln,ci,bo],p [bp,c,B,ce,h,b,j,bS,o,I,A,z,d1,cL,dy,dd] [100,56473595900,82652284900,81083797885,88817025270,728386316200,1000,1339550901510,73601129500,236908451100,0xfa77a8079c,731371508100,330434336605,4728157974,gr,86697772100],p [bp,c,B,ce,h,b,j,bS,o,I,A,z,d1,cL,dm,dd] [80,45178876720,66121827920,58990066345,529956660,582709052960,800,1212688048320,58880903600,189526760880,860599459760,585097206480,276101413210,1431737594,gr,69358217680],p [V,W,f,h,b,w,d,l,bj,i,cO,bq,g,b0,cP,bO] [4,bn,lL,41564297148,iD,io,40,d2,hG,dw,bA,86938291632,j3,eW,j2,bo],p [V,W,f,h,b,w,d,l,bj,i,g,b0,cP,fw,br,bO] [4,bn,lL,41564297148,iD,io,40,d2,hG,dw,j3,eW,j2,86938291632,jY,bo],p [V,W,f,h,b,w,d,l,bj,i,g,b0,cP,fx,de,bO] [12,ee,59247396516,124692891444,56439738948,30966618996,cJ,hK,129435876732,gT,180752604924,2662077741,fL,-258555931060,bA,e3],p [V,W,f,h,b,w,d,l,bj,i,g,b0,cP,h5,h6,bO] [4,bn,lL,41564297148,iD,io,40,d2,hG,dw,j3,eW,j2,84679347796,bA,bo],p [V,f,h,b,w,d,l,bj,i,cO,bq,g,df,cN,y,bO] [4,lL,100919886084,iD,io,40,d2,hG,dw,bA,27582702696,j3,j2,eW,bn,bo],p [V,c,f,h,b,w,d,l,o,I,eh,g,bZ,b1,tO,tP] [2,e4,qk,lM,im,iP,20,ci,fe,34838897634,29677794468,o3,eW,lx,en,eo],p [V,c,W,e,b9,w,d,l,o,g,b1,ez,g3,b4,jC,hX] [8,iQ,j6,1152398709756,161211360876,219482266172,80,og,j1,477549032340,68063660152,-47934744883,j8,98066765208,317549031380,596513560524],p [V,c,W,h,e,b,d,l,o,g,b1,ez,g3,b4,jC,jD] [2,e4,en,95173406762,13746844724,iA,20,ci,fe,64516691542,lx,1733955415,eo,cb,cb,15483309498],p [V,c,W,f,h,b,w,d,l,g,b1,dX,eg,jE,b4,fu] [4,bA,bn,79104721108,100919886084,iD,io,40,d2,j3,34031830076,eW,bo,j2,hG,dw],p [bd,c,e,b,j,l,cW,A,z,x,cv,d,y,bV,ey,tH] [2,bk,7966149930,bB,20,bH,10469039936,10469039136,fg,5200,4805388772,bf,bg,be,16008812523,14815977367],p [bd,c,f,e,t,w,j,l,A,z,d,y,cv,bV,fu,jt] [2,bk,43977918357,171612293028,43384923179,bB,20,bH,65221255248,cZ,bf,bg,-27805236652,be,cn,87362846736],p [bd,c,h,b,j,l,cK,I,z,cv,d,y,bV,fu,ju,jv] [2,bk,6000,bB,20,bH,9217594533,24051484716,20414364601,4805393972,bf,bg,be,cn,10469044336,fG],p [bd,c,ce,e,b,j,l,A,z,x,cv,d,y,bV,fu,jw] [2,bk,305252619,7355644692,bB,20,bH,10469039136,cZ,fG,-5663651164,bf,bg,be,cn,10774292555],p [bd,c,f,e,t,w,j,l,i,A,d,y,cv,bV,r,jt] [2,bk,35589296114,154835048542,51773545422,bB,20,bH,cu,65221255248,bf,bg,-27805236652,be,cZ,87362846736],p [bd,c,h,b,j,l,o,cK,I,z,cv,d,y,bV,ju,jv] [2,bk,6000,bB,20,bH,cn,9217594533,21665814404,20414364601,4805393972,bf,bg,be,10469044336,fG],p [bd,c,ce,b,j,l,i,A,z,x,cv,d,y,bV,r,jw] [2,bk,3983074965,bB,20,bH,4870657502,10469039136,4710799897,fG,-5663651164,bf,bg,be,3677822346,14452114901],p [bd,c,bs,h,b,j,l,i,bi,cW,A,dT,dU,tQ,b7,b2] [12,hH,gS,31200,gv,cJ,4785249696,7157010936,47626337536,53037129380,rB,9777141436,rj,35952463155,gi,gQ],p [bd,c,bs,bz,h,b,l,i,bi,cW,A,dT,dU,tQ,cQ,zq] [12,hH,gS,gi,31200,gv,4785249696,7157010936,47626337536,53037129380,rB,9777141436,rj,35952463155,cJ,gQ],p [bd,c,bs,bz,h,b,j,l,i,bi,cW,A,dT,dU,zr,zs] [12,hH,gS,gi,31200,gv,cJ,4785249696,7157010936,47626337536,53037129380,rB,9777141436,rj,28744372851,gQ],p [bb,c,h,b,j,l,i,A,z,x,cv,d,y,r,jF,dW] [2,d5,7848685704,oV,dl,cy,12543023317,29173889016,4087843180,lP,46455768194,fh,fi,10639019409,58347779628,29173889814],p [bb,c,h,b,j,l,i,qx,A,x,cv,d,y,r,jF,dW] [1,hE,3924342852,oa,hF,fX,6782492056,1021960795,15608905303,11684565451,24249844892,ir,it,5830490102,30195850609,14586944907]]
@[reducible] def c14:List FQ.C:=[p [bb,c,b,w,j,l,i,A,x,cv,d,y,r,jF,dW,dy] [294,0xab2169f6000,0x92e098b65b6,176594423400,0xab2169f6b7c,130867451840,2444737375059,4712060362912,3170780530744,8737201513038,338130317868,339836772660,2164848800583,0xa3e861ebbbc,4500311141438,28287901604],p [bb,c,e,b,w,j,l,i,A,cv,d,y,r,jF,dW,dm] [134,5360000000000,1615332460408,3800886979478,879964420968,5360000001340,4693037728,1114268055299,3455474374536,6776463725990,154113818348,154891590260,986699793463,7428105302132,2301097705566,40370141300],p [bb,c,bx,q,b,j,I,A,z,x,f2,d0,bW,dV,ct,zu] [4,M,bE,20204046344,ca,N,28235010996,53049340696,gK,2352318172,el,167810518852,l1,ch,bF,oT],p [bb,c,bx,e,q,t,bV,b,j,h1,I,z,x,bW,ct,zv] [4,M,bE,205558367744,152311086448,22952236908,ch,ca,N,ch,7833020860,33370235608,oX,-11046502453,bF,da],p [bb,c,bx,e,q,b,j,I,A,z,f2,d0,bW,cL,dV,ct] [12,bG,cT,rA,rL,d4,bm,75115554504,rC,fa,db,rY,-62380539911,gq,fO,cU],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,bW,cL,h2,ct] [12,bG,cT,rQ,rW,d4,bm,rO,hf,iR,rG,fa,-113582040319,ch,rU,cU],p [bb,c,bx,f,e,q,t,b,j,i,x,bW,r,h3,ct,cM] [4,M,bE,16359607568,174521373680,121708106032,gK,ca,N,d3,lc,e1,cY,cy,bF,el],p [bb,c,bx,f,e,q,t,b,j,bS,i,x,bW,r,ct,tK] [4,M,bE,73740195848,rF,lh,lq,ca,N,el,d3,lc,e1,cY,bF,cy],p [bb,c,bx,e,q,t,b,j,bS,o,I,z,x,bW,ct,tN] [4,M,bE,90797191184,108956864192,12751243436,ca,N,db,da,41020979116,53772222552,ly,e1,bF,cy],p [bb,c,bx,f,e,q,t,b,j,i,x,bW,r,dW,ct,jx] [4,M,bE,35486470328,li,lh,lR,ca,N,d3,q7,e1,cY,lH,bF,cy],p [bb,c,bx,f,e,q,t,b,j,bS,i,x,bW,r,ct,qz] [12,bG,cT,4449476264,332295493440,403378043616,fa,d4,bm,25502483680,g1,204458706912,l2,fZ,cU,fX],p [bb,c,bx,f,e,q,t,b,j,bS,i,x,bW,r,ct,tL] [12,bG,cT,29951959944,383300460800,403378043616,fa,d4,bm,el,g1,229961190592,l2,fZ,cU,318781046],p [bb,c,bx,e,q,t,b,j,o,I,z,x,bW,fv,ct,cM] [4,M,bE,116299674864,70703138672,57380589876,ca,N,da,104777188316,85650327152,ly,e1,cy,bF,db],p [bb,c,bx,e,q,t,b,j,bS,i,A,x,bW,r,ct,qy] [4,M,bE,110765164480,131692092680,gK,ca,N,el,d3,2767255192,68152902304,e1,cY,bF,cy],p [bb,c,bx,e,q,t,b,j,i,A,x,bW,r,fv,ct,jx] [4,M,bE,98013922640,115753040380,53772224148,ca,N,d3,5955065652,68152902304,e1,cY,fX,bF,fX],p [bb,c,bx,e,q,t,b,j,i,A,x,bW,r,dW,h4,ct] [4,M,bE,li,ri,lR,ca,N,d3,21894117952,q7,e1,cY,lH,cy,bF],p [bb,c,bx,e,q,t,b,j,o,I,z,bW,dy,ct,jy,cM] [20,dx,gB,284152247000,211347631280,548981334600,oW,dE,gu,568401419460,450509374700,l4,4964911236,gC,1410709684,411299995720],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dy,ct,tM,cM] [20,dx,gB,125699895140,620521973900,oW,dE,gu,199606591420,142076123500,266111960680,l4,2143491868,gC,4232129052,298443221000],p [bb,c,bx,f,e,q,t,b,j,i,x,bW,r,dy,ct,jz] [44,1760000000000,50604537368,179955683248,1384182953200,1440799101072,451230805388,1536995982236,1760000000440,365879062934,851691860064,-205669723127,323990976958,e9,50859925160,10200993472],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dy,ct,jA,cM] [20,dx,gB,83378604620,652262941790,oW,dE,gu,192553043000,191450962440,262585186470,l4,4259556394,gC,352677421,354871608360],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dy,ct,jB,cM] [260,re,299026811720,978118633760,8574641146940,9082248985940,rf,247520508040,2594885688460,2502969608560,3459455488840,-1215321091205,57490297648,300535921400,2116064526,4683866392880],p [bb,c,bx,e,q,t,b,j,o,I,z,bW,dm,ct,jy,cM] [100,oi,la,2165497920400,1255334605840,2720082116820,ob,oj,qi,3288849108540,2475967879120,-467431188925,29789467416,lb,2088637184,2106149090960],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dm,ct,qA,cM] [60,dM,eb,111905936120,2244103176900,rK,dt,dR,598819774260,691422119800,798335882040,-280458713355,17038225576,dS,2088637184,ro],p [bb,c,bx,f,e,q,t,b,j,i,x,bW,r,dm,ct,jz] [20,dx,gB,91361469220,681338240800,672296739360,205104911540,oW,dE,166308664970,404520720720,l4,147268625890,lG,gC,4462934644],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dm,ct,jA,cM] [180,7200000000000,207018561960,367047366120,6700979972940,6287710836420,7200000001800,171360351720,1775572950940,2063823173480,2384564460200,-841376140065,51114676728,208063330200,1044318592,3619800114640],p [bb,c,bx,q,t,b,j,o,I,A,z,bW,dm,ct,jB,cM] [100,oi,la,188250424520,3740171961500,ob,oj,qi,998032957100,1150629668680,1330559803400,-467431188925,28745148824,lb,261079648,2022603603600],p [bb,c,bx,f,e,t,b,j,h1,A,z,f2,d0,f3,dV,dg] [4,M,bE,48485122266,19802484322,25305230396,ca,N,gq,122799025874,28501723224,6358256184,106232980464,r8,gV,bF],p [bb,c,bx,e,q,b,j,I,A,z,f2,d0,f3,cL,dV,dg] [12,bG,cT,rA,rL,d4,bm,75115554504,rC,fa,db,rY,-62380539911,gq,fO,cU],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f3,cL,h2,dg] [12,bG,cT,rQ,rW,d4,bm,rO,hf,iR,rG,fa,-113582040319,ch,rU,cU],p [bb,c,bx,f,e,q,t,b,j,bS,i,x,f3,r,h3,dg] [4,M,bE,16359607568,rF,lh,lq,ca,N,el,d3,lc,e1,cY,cy,bF],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,x,f3,fv,dg] [4,M,bE,116299678056,89830003028,ca,N,db,da,eT,19126861164,eT,ly,e1,cy,bF],p [bb,c,bx,e,q,t,b,j,i,A,x,f3,r,dW,h4,dg] [4,M,bE,li,ri,lR,ca,N,d3,21894117952,q7,e1,cY,lH,cy,bF]]
@[reducible] def c15:List FQ.C:=[p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f3,cL,dy,dg] [100,oi,la,1347679809320,1738091302380,ob,oj,1788465138640,qi,387962465700,1558539091540,0xeec606e784,-439216995245,5642838736,23413846496,lb],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f3,cL,dm,dg] [60,dM,eb,878849425080,1118949782540,rK,dt,ro,dR,232777479420,929269993300,615314734620,-275237120395,1044318592,17560384872,dS],p [bb,c,bx,f,e,t,b,j,h1,A,z,f2,d0,f4,dV,dg] [4,M,bE,48485122266,19802484322,25305230396,ca,N,gq,122799025874,28501723224,6358256184,106232980464,18662518085,gV,bF],p [bb,c,bx,e,q,b,j,I,A,z,f2,d0,f4,cL,dV,dg] [12,bG,cT,rA,rL,d4,bm,75115554504,rC,fa,db,rY,62380539911,gq,fO,cU],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f4,cL,h2,dg] [12,bG,cT,rQ,rW,d4,bm,rO,hf,iR,rG,fa,113582040319,ch,rU,cU],p [bb,c,bx,f,e,q,t,b,j,bS,i,x,f4,r,h3,dg] [4,M,bE,16359607568,rF,lh,lq,ca,N,el,d3,lc,18697247557,cY,cy,bF],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,x,f4,fv,dg] [4,M,bE,116299678056,89830003028,ca,N,db,da,eT,19126861164,eT,ly,18697247557,cy,bF],p [bb,c,bx,e,q,t,b,j,i,A,x,f4,r,dW,h4,dg] [4,M,bE,li,ri,lR,ca,N,d3,21894117952,q7,18697247557,cY,lH,cy,bF],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f4,cL,dy,dg] [100,oi,la,1347679809320,1738091302380,ob,oj,1788465138640,qi,387962465700,1558539091540,0xeec606e784,439216995245,5642838736,23413846496,lb],p [bb,c,bx,e,q,b,j,bS,o,I,A,z,f4,cL,dm,dg] [60,dM,eb,878849425080,1118949782540,rK,dt,ro,dR,232777479420,929269993300,615314734620,275237120395,1044318592,17560384872,dS],p [b5,bR,h,q,b,w,d,l,o,bi,cW,eA,cw,g,cP,tR] [1,ir,6087481353,20674420140,34838757490,92969379,hF,fX,gV,6247169978,10383696519,hE,61911815127,12706529366,16723835876,it],p [b5,bR,ce,e,b,w,d,l,bj,i,eA,cw,g,bW,cP,cA] [4,bE,58347755148,6041109444,ld,lk,N,ch,oK,da,M,275337117892,109173872612,iu,q6,bF],p [b5,bR,e,q,b,w,d,l,bj,i,g,bW,cP,jG,br,cA] [4,bE,6041109444,58347755148,ld,lk,N,ch,oK,da,ov,iu,q6,275337117892,-160000000000,bF],p [b5,bR,e,q,b,w,d,l,bj,i,g,bW,cP,qC,de,cA] [12,cT,18123328332,175043265444,376530303804,42650418624,bm,7650745104,lz,hf,152478352392,3487192161,rN,-666011353676,M,cU],p [b5,bR,ce,e,b,w,d,l,bj,i,g,bW,cP,qD,qE,cA] [4,bE,58347755148,6041109444,ld,lk,N,ch,oK,da,109173872612,iu,q6,115337117892,M,bF],p [b5,h,b,d,l,bj,i,bi,eA,cw,g,zx,df,zy,y,cA] [4,29500920152,129064302820,N,ch,3046603100,da,55860847256,M,191042644144,61488722120,10662604656,77186070644,614703389,bE,bF],p [b5,c,t,b,w,d,l,o,cK,eh,g,bZ,hY,bX,zz,tS] [2,d5,7364105495,63917448021,5946005717,dl,cy,hn,6597005360,16630866497,32010064092,iu,9778158746,23071713250,fh,fi],p [b5,c,bR,q,b,w,d,l,bX,g4,f5,qF,bK,b4,g5,ey] [4,M,bE,28433600416,ld,lk,N,ch,46143426500,iu,bF,q6,74699162752,eT,ov,da],p [b5,c,bR,f,h,b,d,l,o,bX,g4,f5,qF,bK,b4,zB] [4,M,bE,ov,12000,ca,N,ch,da,46143426500,os,bF,eT,rw,eT,42650418624]]
@[reducible] def c16:List FQ.C:=[p [bc,c,B,bh,e,q,b,j,bL,cK,b8,z,x,d0,b0,bM,ba] [4,M,bu,bw,5047303988,1857454828,bJ,N,dC,2109085276,hM,1786753080,6010732656,5856064756,r7,ed,bv],p [bc,c,B,bh,e,b,j,cK,A,z,x,hZ,d0,b0,cR,bM,ba] [12,bG,co,cq,3376555772,dQ,bm,3363168498,9512462340,8288290818,8227449892,gI,23468900240,-6244382569,dC,es,cp],p [bc,c,B,bh,ce,e,b,j,bI,o,I,A,z,b0,cR,h7,ba] [3,eL,hA,gO,434589239,277522950,gk,eM,5985587388,es,951829839,4243640289,2912864829,-2816118923,eS,j9,gF],p [bc,c,B,bh,f,e,t,b,j,i,x,b0,r,dY,h8,ba,cm] [4,M,bu,bw,263169726,4662962868,6487995380,bJ,N,cz,10166736092,d8,dv,868058536,ck,bv,fQ],p [bc,c,B,bh,f,e,t,b,j,bI,i,A,x,b0,r,ba,h9] [4,M,bu,bw,10925865500,l9,gn,bJ,N,fI,cz,fQ,iw,d8,dv,bv,ck],p [bc,c,B,bh,e,q,t,b,j,bI,o,I,z,x,b0,ba,i0] [4,M,bu,bw,643313848,428760412,1307358260,bJ,N,gI,dc,3883816572,5191174832,hg,d8,bv,ck],p [bc,c,B,bh,f,e,q,t,b,j,i,x,b0,r,dY,ba,jH] [4,M,bu,bw,3960321788,oM,fQ,lI,bJ,N,cz,jc,d8,dv,lJ,bv,ck],p [bc,c,B,bh,f,e,q,t,b,j,bI,i,x,b0,r,ba,qG] [12,bG,co,cq,1422112084,10003592352,9130421196,iv,dQ,bm,lW,fs,20020279572,-5605727469,ec,cp,eS],p [bc,c,B,bh,f,e,q,t,b,j,bI,i,x,b0,r,ba,qH] [24,960000000000,2644559376,50212392,8073650808,30466037984,18260842392,23302918632,9276932424,960000000240,lW,19495599276,45269985784,-11211454938,fJ,2720754840,eS],p [bc,c,B,bh,f,t,b,j,i,x,d0,b0,r,dG,ba,cm,i1] [20,dx,gx,gM,7138161440,36780269580,gR,dE,16246332730,37006126950,5146968150,gh,14300320970,217014634,gA,10877075980,436663696],p [bc,c,B,bh,t,b,j,i,z,x,b0,r,dG,ba,f1,cm,jI] [20,dx,gx,gM,37560600770,gR,dE,qa,q5,lU,gh,oS,217014634,gA,5961749440,10877075980,436663696],p [bc,c,B,bh,t,b,j,i,z,x,b0,r,dG,ba,f1,cm,i2] [20,dx,gx,gM,33193963810,gR,dE,qa,q5,lU,gh,oS,435346482,gA,7053408680,6510439020,218331848],p [bc,c,B,bh,t,b,j,i,z,x,b0,r,dG,ba,f1,cm,i3] [260,re,28649393240,543967580,462087988250,100500101260,rf,90347522160,120854803330,303458566540,-121457428495,65049369280,3257853938,29474844100,70952787280,132668713820,873327392],p [bc,c,B,bh,t,b,j,i,z,x,b0,r,dG,ba,f1,cm,i4] [20,dx,gx,gM,36312990210,gR,dE,qa,q5,lU,gh,oS,279395162,gA,6273652080,9629465420,31190264],p [bc,c,B,bh,f,e,q,t,b,j,bI,i,x,b0,r,ba,h9] [4,M,bu,bw,7882391768,l9,fQ,gn,bJ,N,fI,cz,iw,d8,dv,bv,ck],p [bc,c,B,bh,q,t,b,j,bI,o,I,z,x,b0,ba,f1,i0] [4,M,bu,bw,428760412,1629015184,bJ,N,gI,dc,3240502724,4869517908,hg,d8,bv,321656924,ck],p [bc,c,B,bh,q,t,b,j,i,x,d0,b0,r,dG,ba,f1,jH] [4,M,bu,bw,1736117072,5191176432,bJ,N,cz,5659839462,1013587062,d8,dv,eS,bv,1302174419,eS],p [bc,c,B,bh,ce,h,e,b,j,o,I,z,x,b0,dG,ba,zE] [4,M,bu,bw,1961033390,3493309568,2829269956,bJ,N,dc,cE,cE,hg,d8,ck,bv,gI],p [bc,c,B,bh,e,q,t,b,j,i,A,x,b0,r,dY,ha,ba] [4,M,bu,bw,oM,1120690550,lI,bJ,N,cz,1922783182,jc,d8,dv,lJ,ck,bv],p [bc,c,B,bh,f,e,t,b,j,i,x,b0,r,dz,ba,i1,cm] [20,dx,gx,gM,21508251535,16804375320,36780269580,gR,dE,16246332730,46493387780,gh,14300320970,108507317,gA,545171013,14132295490],p [bc,c,B,bh,f,t,b,j,bI,i,A,x,d0,b0,r,ba,h9] [4,M,bu,bw,5336530128,gn,bJ,N,fI,cz,fQ,6313517792,5589335372,d8,dv,bv,ck],p [bc,c,B,bh,t,b,j,cK,i,z,x,b0,r,ba,tU,jI,cm] [20,dx,gx,gM,37024217180,gR,dE,536383590,qa,q5,lU,gh,oS,gA,217014634,436663696,10877075980],p [bc,c,B,bh,e,q,b,j,bI,o,I,A,z,d0,b0,ba,i0] [4,M,bu,bw,370030600,292118788,bJ,N,gI,dc,cE,136641624,cE,hg,d8,bv,ck],p [bc,c,B,bh,f,e,q,t,b,j,i,x,b0,r,dz,ba,i2] [44,1760000000000,4848358856,92056052,21992154778,53675475204,29556141072,42722017492,17007709444,1760000000440,35741932006,83866545044,-20554334053,31460706134,dP,4988050540,1045885328],p [bc,c,B,bh,t,b,j,cK,i,z,x,b0,r,dz,ba,i3,cm] [500,20000000000000,55094987000,1046091500,887509319290,193269425500,20000000005000,51242257160,163721068960,242437249290,573550000460,-233571977875,115070774960,3257853938,56682392500,2180684052,347855677120],p [bc,c,B,bh,t,b,j,cK,i,z,x,b0,r,dz,ba,i4,cm] [260,re,28649393240,543967580,471535992670,100500101260,rf,34060299500,107814070000,103388255490,320925114380,-121457428495,82515917120,1955766134,29474844100,545171013,178268131240],p [bc,c,B,bh,f,e,t,b,j,bI,i,A,x,b0,r,ba,qH] [24,960000000000,2644559376,50212392,26334493200,30466037984,23302918632,9276932424,960000000240,lW,19495599276,18260842392,45269985784,-11211454938,fJ,2720754840,eS],p [bc,c,B,bh,f,e,t,b,j,i,x,b0,r,dn,ba,i1,cm] [60,dM,6611398440,125530980,55301632660,43902686940,119021394100,23192331060,dt,48738998190,135139870660,-28028637345,42900962910,434029268,6801887100,1527005722,45652105980],p [bc,c,B,bh,f,e,b,j,bI,i,A,z,x,b0,r,ba,h9] [4,M,bu,bw,12194971952,13716883648,bJ,N,fI,1980160094,fQ,gn,iw,d8,1590957742,bv,ck],p [bc,c,B,bh,e,t,b,j,o,I,z,d0,b0,dn,ba,jI,cm] [60,dM,6611398440,125530980,24919764940,39183156100,23192331060,dt,5838035280,123278708500,110378352440,74059641780,-28028637345,434029268,6801887100,1527005722,45652105980],p [bc,c,B,bh,f,e,q,t,b,j,i,x,b0,r,dn,ba,i2] [20,dx,gx,gM,10976951485,29746220520,15217368660,19419098860,gR,dE,16246332730,39903915920,gh,14300320970,iE,gA,457574831],p [bc,c,B,bh,t,b,j,cK,i,z,x,b0,r,dn,ba,i3,cm] [380,0xdd30699c000,41872190120,795029540,704479338890,146884763380,0xdd30699ced8,61097522220,127034295560,181646026310,438504283500,-177514703185,90060072120,3257853938,43078618300,1527005722,289130004540]]
@[reducible] def c17:List FQ.C:=[p [bc,c,B,bh,f,e,t,b,j,bI,i,A,x,b0,r,ba,qG] [12,bG,co,cq,10552533280,10003592352,iv,dQ,bm,lW,fs,9130421196,20020279572,-5605727469,ec,cp,eS],p [bc,c,B,bh,t,b,j,cK,i,z,x,b0,r,dn,ba,i4,cm] [400,0xe8d4a510000,44075989600,836873200,760042004940,154615540400,0xe8d4a510fa0,77975864060,165867800000,159058854600,493730945200,-186857582300,126947564800,3911532268,45345914000,763502861,304347373200],p [bc,c,B,bh,e,q,b,j,bL,cK,b8,z,x,d0,cN,bM,bO] [4,M,bu,bw,5047303988,1857454828,bJ,N,dC,2109085276,hM,1786753080,6010732656,5856064756,r7,ed,bv],p [bc,c,B,bh,e,b,j,cK,A,z,x,hZ,d0,cN,cR,bM,bO] [12,bG,co,cq,3376555772,dQ,bm,3363168498,9512462340,8288290818,8227449892,gI,23468900240,-6244382569,dC,es,cp],p [bc,c,B,bh,ce,e,b,j,bI,o,I,A,z,cN,cR,h7,bO] [3,eL,hA,gO,434589239,277522950,gk,eM,5985587388,es,951829839,4243640289,2912864829,-2816118923,eS,j9,gF],p [bc,c,B,bh,f,e,q,t,b,j,bI,i,x,cN,r,h8,bO] [4,M,bu,bw,1999286798,l9,fQ,gn,bJ,N,fI,cz,iw,d8,dv,ck,bv],p [bc,c,B,bh,e,q,t,b,j,i,A,x,cN,r,dY,ha,bO] [4,M,bu,bw,oM,1120690550,lI,bJ,N,cz,1922783182,jc,d8,dv,lJ,ck,bv],p [bc,c,B,bh,ce,h,b,j,bI,o,I,A,z,cN,cR,dz,bO] [300,0xae9f7bcc000,33056992200,627654900,59601044095,181230851490,115961655300,0xae9f7bccbb8,528897689970,29190176400,95182983900,396611733900,291286482900,-130679619835,1892713378,j9,34009435500],p [bc,c,B,bh,ce,h,b,j,bI,o,I,A,z,cN,cR,dn,bO] [80,rZ,8815197920,167374640,15119600105,39040087220,30923108080,t0,159615663680,7784047040,25382129040,105763129040,77676395440,-36395921930,195118906,2322034961,9069182800],p [bc,c,B,bh,f,e,q,t,b,j,bL,b8,z,x,d1,bM,bO] [4,M,bu,bw,3746979480,16759433500,1857454828,2109085276,bJ,N,dC,hM,1786753080,11866797412,1862566531,ed,bv],p [bc,c,B,bh,f,e,q,t,b,j,b8,z,x,d1,cR,bM,bO] [12,bG,co,cq,12554304392,58158496212,9512462340,1402133508,dQ,bm,gI,2405185848,39540490092,6244382569,dC,es,cp],p [bc,c,B,bh,ce,e,b,j,bI,o,I,A,z,d1,cR,h7,bO] [3,eL,hA,gO,434589239,277522950,gk,eM,5985587388,es,951829839,4243640289,2912864829,2816118923,eS,j9,gF],p [bc,c,B,bh,f,e,q,t,b,j,bI,i,x,d1,r,h8,bO] [4,M,bu,bw,1999286798,l9,fQ,gn,bJ,N,fI,cz,iw,1868575823,dv,ck,bv],p [bc,c,B,bh,e,q,t,b,j,i,A,x,d1,r,dY,ha,bO] [4,M,bu,bw,oM,1120690550,lI,bJ,N,cz,1922783182,jc,1868575823,dv,lJ,ck,bv],p [bc,c,B,bh,ce,h,b,j,bI,o,I,A,z,d1,cR,dz,bO] [300,0xae9f7bcc000,33056992200,627654900,59601044095,181230851490,115961655300,0xae9f7bccbb8,528897689970,29190176400,95182983900,396611733900,291286482900,130679619835,1892713378,j9,34009435500],p [bc,c,B,bh,ce,h,b,j,bI,o,I,A,z,d1,cR,dn,bO] [80,rZ,8815197920,167374640,15119600105,39040087220,30923108080,t0,159615663680,7784047040,25382129040,105763129040,77676395440,36395921930,195118906,2322034961,9069182800],p [b3,W,f,h,b,w,d,l,i,bi,cO,bq,g,b0,cP,bV,cG] [12,co,iI,oB,hI,fT,bm,dk,dK,fJ,bG,513581925560,j0,eP,hr,cq,cp],p [b3,W,b6,f,h,b,w,d,l,i,bi,g,b0,cP,fw,br,cG] [12,co,cq,iI,oB,hI,fT,bm,dk,dK,fJ,j0,eP,hr,513581925560,-480000000000,cp],p [b3,W,b6,f,h,b,w,d,l,i,bi,g,b0,cP,fx,de,cG] [12,co,cq,iI,oB,hI,fT,bm,dk,dK,fJ,j0,eP,hr,-353581925560,M,cp],p [b3,W,b6,f,h,b,w,d,l,i,bi,g,b0,cP,h5,h6,cG] [12,co,cq,iI,oB,hI,fT,bm,dk,dK,fJ,j0,eP,hr,33581925560,bG,cp],p [b3,b6,f,h,b,w,d,l,i,bi,cO,bq,g,df,cN,y,cG] [12,cq,iI,28939345872,hI,fT,bm,dk,dK,fJ,bG,490027613080,j0,hr,eP,co,cp],p [b3,c,f,h,b,w,d,l,o,I,eh,bZ,hY,b1,tO,zF,tV] [6,dL,15835867764,5193876372,fW,lw,dD,dP,fV,2340245256,6044022447,eP,5733133793,6763349700,fo,fc,fq],p [b3,c,W,b6,e,b9,w,d,l,o,g,b1,ez,g6,b4,jC,hX] [4,M,bu,bw,76575335012,12968915144,14515070548,N,du,dc,31570848816,4508899800,-3175308499,bv,cE,21013603640,39486498440],p [b3,c,W,b6,h,e,b,d,l,o,g,b1,ez,g6,b4,jC,jD] [2,d5,gw,gL,13741992846,1999991136,773077702,dl,ck,fM,8527889134,2254449900,226729569,gz,cz,cz,2029356602],p [b3,c,W,f,h,b,w,d,l,g,b1,dX,bV,eB,jE,b4,fu] [12,bG,co,32293512836,46099731036,hI,fT,bm,dk,22932535172,13526699400,eP,cq,cp,hr,fJ,dK],p [V,W,h,q,b,d,l,o,bL,bi,b8,cW,cO,bq,g,cP,qw] [2,en,32393178759,1736465125,iA,20,988926087,fe,27,9033381399,27,15483309822,e4,33146939268,40000000267,24516691194,eo],p [V,W,f,h,e,b,w,d,l,o,I,b8,cO,bq,jJ,eC,qw] [20,e5,iN,jd,114234781012,hB,gj,200,dF,em,rX,fL,ek,rI,16775036283,fL,e6],p [V,W,f,h,e,cx,b,w,d,l,o,b8,cO,bq,b0,eC,bO] [20,e5,iN,jd,hm,hT,hB,gj,200,dF,em,hR,ek,rI,dO,fL,e6],p [V,W,f,h,e,cx,b,w,d,l,o,b8,b0,eC,fw,br,bO] [20,e5,iN,jd,hm,hT,hB,gj,200,dF,em,hR,dO,fL,rI,r4,e6],p [V,W,f,h,e,cx,b,w,d,l,o,b8,b0,eC,fx,de,bO] [60,ou,1200000007200,253901733024,53670955632,rX,104131927932,332899861788,600,fP,44160677700,rP,102343772109,534200300424,-580512588068,ek,oy],p [V,W,f,h,e,cx,b,w,d,l,o,b8,b0,eC,h5,h6,bO] [20,e5,iN,jd,hm,hT,hB,gj,200,dF,em,hR,dO,fL,lE,ek,e6],p [V,W,h,b,d,bL,bj,i,bi,b8,cO,bq,g,df,dZ,d1,bO] [4,bn,81977864080,bN,40,d2,19627746860,dw,17583988700,d2,bA,9349087452,81977852708,41121973692,54700845732,8229448375,bo]]
@[reducible] def c18:List FQ.C:=[p [V,W,h,b,d,bL,bj,i,bi,b8,cO,bq,g,df,dZ,tX,bO] [4,bn,81977864080,bN,40,d2,19627746860,dw,17583988700,d2,bA,9349087452,81977852708,41121973692,54700845732,8229448375,bo],p [V,W,h,b,d,bL,bj,i,bi,b8,cO,bq,g,df,dZ,ei,bO] [4,bn,81977864080,bN,40,d2,19627746860,dw,17583988700,d2,bA,9349087452,81977852708,41121973692,54700845732,8229448375,bo],p [V,c,f,h,b,w,d,l,bj,i,bq,g,bZ,y,fy,zG,g3] [2,e4,qk,lM,im,iP,20,ci,cg,fe,42339673898,o3,eW,en,hh,hh,eo],p [V,c,f,h,b,w,d,l,bj,i,bq,g,bZ,fz,fy,zH,eg] [2,e4,qk,lM,im,iP,20,ci,cg,fe,42339673898,o3,eW,en,hh,hh,eo],p [V,c,f,h,b,w,d,l,bj,i,g,bZ,b1,fz,fy,zJ,eg] [2,e4,qk,lM,im,iP,20,ci,cg,fe,o3,eW,lx,en,hh,hh,eo],p [V,f,h,b,w,d,l,o,eh,cO,g,bZ,hY,zK,fw,zL,fy] [2,24229637392,12717253674,im,iP,20,ci,fe,12258345651,e4,15770362848,eW,7177535653,en,4597383208,eo,5120956582],p [V,c,e,b9,w,d,l,o,b8,bq,g,dh,jK,U,cN,y,bO] [12,fp,775950970494,192783658710,60707750482,cJ,hK,gT,fm,215453541152,349741134526,109741133086,259672278026,-158774515690,72403210027,ee,e3],p [V,c,W,h,b9,d,l,o,dh,U,b1,ez,g3,tY,b4,tZ,bK] [2,e4,en,14257822548,915583174,20,ci,fe,7741654749,-7741654749,1532605540,1733955415,eo,64516691542,cb,47741654989,19803227822],p [V,c,W,e,b9,w,d,l,bj,bq,U,ez,g3,ey,jL,hX,g5] [8,iQ,j6,38117634296,2028350096,60299255392,80,og,98066765208,90302360448,-79183010300,11656760387,j8,j1,79183010300,39781517884,160000000960],p [V,c,W,f,h,b,d,l,bj,U,b1,ez,g3,jD,bK,bM,w0] [16,9035775344,13224365584,334720227820,386567890400,116541810592,160,4967363732,lv,em,165567772104,24911812745,13871643536,285788960884,406158774544,dw,lv],p [V,c,f,h,e,b9,w,d,l,o,b8,bq,dh,U,w1,y,b6] [20,ek,t6,23000091184,hm,61633819824,14622158128,200,dF,em,hR,lE,hT,ij,dO,e5,e6],p [V,c,W,e,b9,w,d,l,o,I,b8,bq,g,U,dX,eg,w2] [16,9035775344,13224365584,515256737940,24165941490,140707752082,160,7911408912,11776180720,698636810370,298256780262,460386240220,60327723894,-298256780262,53258900365,13871643536,259672278026],p [V,c,W,f,h,b,d,l,o,g,U,b1,dX,eg,jE,b4,cm] [4,bA,bn,89426927440,162853124076,bN,40,d2,dw,hd,30966618996,95965068068,-4273743919,bo,gj,fm,30966618996],p [V,c,W,f,h,b,w,d,l,o,bq,g,U,dX,eg,b4,qI] [20,ek,e5,336168016604,148465896804,hB,gj,200,dF,em,lE,63831985796,ij,dO,e6,rP,fL],p [V,c,W,ce,e,b9,w,d,o,bL,bq,g,U,dX,eg,b4,w3] [4,bA,bn,317521732672,305605207100,113742897152,142878349800,40,dw,d2,337924521364,23587529484,-185978175720,63209726525,bo,fm,187956027948],p [V,c,W,f,h,b,w,d,l,bj,bi,bq,U,dX,eg,ey,jL] [20,ek,e5,iN,jd,hB,gj,200,dF,181334927224,63831985796,lE,ij,dO,e6,em,fL],p [V,c,b,d,bQ,U,b1,bC,y,bM,ba,eD,f6,bK,b4,zO,zP] [84,47437820556,611844505608,840,1885840962392,6112725058836,5396754699700,-0xe8ddc321f3,69427919316,91040434332,72826128564,4021043144132,4140339835496,2132333566356,723970268460,302336788548,49505537544],p [V,c,b,d,bL,bQ,U,b1,bC,y,ba,eD,zQ,f6,bK,b4,zR] [252,142313461668,1835533516824,2520,45520217166,817206461858,2497139602740,3869458652836,-360286301229,208283757948,218478385692,5902726709264,185474846340,8900789378984,6397000699068,2718153411372,79084473198],p [V,c,b,d,bL,bQ,U,b1,bC,y,ba,eD,f6,bK,b4,zS,zT] [6,3388415754,43703178972,60,iK,5686,2966795400,56981313170,7426945737,iU,ox,122966784748,190583301970,152309540454,73550073906,oq,79084473198],p [V,c,e,b,d,bL,g,U,cf,b1,bC,y,bM,ba,cH,b4,g7] [32,18071550688,2367651008556,233083621184,320,9934727464,3179968557644,39375179264,729025557412,3267107228784,-854007275677,26448731168,j1,27743287072,0xf2bc5c6e04,333386157232,2964267863188],p [V,c,e,b,d,bL,g,U,b1,bC,y,bM,ba,cH,b4,hb,dp] [512,289144811008,2160163823708,3729337938944,5120,887981196836,0xdc9122e425c,1359028425636,7074131101000,1463163905467,423179698688,94209445760,443892593152,3558216122040,5334178515712,729025557412,18913039913484],p [V,c,e,b,d,g,U,cf,b1,bC,y,bM,ba,cH,b4,qJ,g7] [32,18071550688,2854452654292,233083621184,320,3666770203380,29440451800,887981196836,3883060331552,-0xf6d609069b,26448731168,j1,27743287072,1221367354068,333386157232,9934727464,3868328062412],p [V,c,e,b,d,bL,bj,g,U,cf,b1,bC,y,bM,ba,g7,jM] [16,9035775344,315040287848,116541810592,160,4967363732,lv,721199062392,19687589632,190755735420,938525441248,-209807333731,13224365584,dw,13871643536,613348715164,347514086572],p [V,c,h,b,d,bL,bi,U,b1,bC,y,bM,ba,dH,dp,jM,w6] [4,bA,58144903677,bN,40,fb,hd,iS,43875624892,7159333886,bn,fr,bo,59866423982,qb,124111485676,84921897888],p [V,c,f,h,b,d,bL,bi,U,b1,bC,y,bM,ba,dH,dp,w7] [4,bA,124111485676,58144903677,bN,40,fb,hd,iS,43875624892,7159333886,bn,fr,bo,59866423982,qb,39189587788],p [V,c,b,d,i,U,b1,bC,y,r,hc,ba,eD,f6,bK,w8,g7] [2,e4,iA,20,12258345651,15328357610,47672630258,-5930223390,en,10786323061,15328357610,eo,70656715460,110501764372,35441489208,ci,15173405722],p [V,c,h,cx,b,d,i,b1,y,r,eE,bC,ba,eD,f6,bK,dp] [2,e4,9889266826,iT,iA,20,12258345651,lx,en,10786323061,494463057,1733955415,eo,40000000240,44738169262,50769846818,35261831778],p [V,c,f,h,b,d,i,g,U,b1,bC,y,r,eE,ba,cH,cm] [4,bA,128983972000,121318227288,bN,40,cb,hd,70523663556,175079157188,ds,bn,cg,ci,bo,150523665156,j4],p [V,c,b,d,i,g,U,b1,bC,y,r,fA,ba,cH,zU,w9,bK] [124,70027258916,903199032088,1240,760017430362,2096566740364,2859317763488,6773622259332,-0xfc708e3f55,102488833276,668752029782,1907583695868,107505237404,1524150421352,95173406762,129033394456,0xf4be3e1eb0],p [V,c,h,b,d,i,g,U,b1,bC,y,r,fA,ba,cH,qI,wa] [4,bA,162853124076,bN,40,cb,hd,8609887136,51251604348,-4273743919,bn,cg,22356731860,bo,43896425016,13746844724,d2],p [V,c,h,b,d,i,g,U,b1,bC,y,r,fA,hc,ba,cH,zW] [4,bA,127104602664,bN,40,cb,103468485428,40206462348,114444754772,ds,bn,cg,32245993000,17849730488,bo,59572061532,ci],p [V,c,h,b,d,i,bq,U,bC,y,r,dA,w3,g8,ba,bK,dp] [12,fp,277845322564,eV,cJ,73550073906,14098104876,-58096797552,46869077121,ee,64717938366,21490279832,28429014132,iK,e3,413873941712,357432369192]]
@[reducible] def c19:List FQ.C:=[p [V,c,f,e,b,d,i,g,bQ,U,b1,bC,y,r,fB,fC,ba] [4,bA,q0,q3,bN,40,cb,lA,oU,lB,rq,-24052266199,bn,cg,fj,d2,bo],p [V,c,W,e,b,d,bL,b8,g,bQ,U,bt,b1,ei,bM,bO,eD] [48,27107326032,39673096752,2623566491448,349625431776,480,14902091196,lv,490244120300,130568853461,284076250663,796276404041,454259048394,169410464820,gT,41614930608,659387507817],p [V,c,W,f,h,b,d,bL,b8,g,bQ,U,b1,ei,bM,bO,cH] [36,20330494524,29754822564,375122060504,421154343537,262219073832,360,11176568397,125019808962,788837433762,296995741106,810264491028,738832488316,127057848615,6624101655,31211197956,102666672168],p [V,c,W,f,e,b,d,i,g,U,bt,b1,ei,r,fA,eE,bO] [4,bA,bn,49603979080,77255311152,bN,40,cb,19936174036,20349108504,39714707688,oZ,fd,cg,10459847364,ci,bo],p [V,c,W,h,b,d,i,g,bQ,bt,cf,b1,ei,r,dA,g8,bO] [4,bA,bn,19537366712,bN,40,cb,39817055300,3296420380,22947312676,13470974632,oZ,fd,cg,10288090088,ci,bo],p [V,c,W,f,e,b,d,i,g,bQ,U,b1,ei,r,fB,fC,bO] [4,bA,bn,q0,q3,bN,40,cb,lA,oU,lB,rq,24052266199,cg,fj,d2,bo],p [V,c,W,f,h,b,d,bL,b8,g,bQ,U,bt,b1,fD,bM,bO] [12,fp,ee,216299950984,3495884955,eV,cJ,3725522799,41673269654,126056915030,87591172350,235865939620,34222224056,223462680068,42352616205,iG,e3],p [V,c,W,f,e,b,d,i,g,U,bt,b1,fD,r,fA,eE,bO] [4,bA,bn,49603979080,77255311152,bN,40,cb,19936174036,20349108504,39714707688,oZ,fd,cg,10459847364,ci,bo],p [V,c,W,h,b,d,i,g,bQ,bt,cf,b1,fD,r,dA,g8,bO] [4,bA,bn,19537366712,bN,40,cb,39817055300,3296420380,22947312676,13470974632,oZ,fd,cg,10288090088,ci,bo],p [V,c,W,f,e,b,d,i,g,bQ,U,b1,fD,r,fB,fC,bO] [4,bA,bn,q0,q3,bN,40,cb,lA,oU,lB,rq,24052266199,cg,fj,d2,bo],p [V,W,f,h,e,b9,w,d,l,o,b8,dh,U,g9,br,b6,zX] [20,e5,t6,23000091184,hm,61633819824,14622158128,200,dF,em,hR,hT,ij,-197269102416,r4,e6,dO],p [V,f,h,e,b9,w,d,l,o,b8,dh,U,g9,br,b6,zZ,y] [20,t6,23000091184,hm,61633819824,14622158128,200,dF,em,hR,hT,ij,-197269102416,r4,e6,dO,e5],p [V,W,f,h,b,d,bL,b8,g,bQ,U,bt,g9,br,b6,jN,bM] [12,ee,216299950984,3495884955,eV,cJ,3725522799,41673269654,126056915030,87591172350,235865939620,34222224056,216685848560,-6776831508,e3,42352616205,iG],p [V,W,f,e,b,d,i,g,U,bt,g9,br,b6,jN,r,fA,eE] [4,bn,49603979080,77255311152,bN,40,cb,19936174036,20349108504,39714707688,72471103248,jY,bo,fd,cg,10459847364,ci],p [V,W,h,b,d,i,g,bQ,bt,cf,g9,br,b6,jN,r,dA,g8] [4,bn,19537366712,bN,40,cb,39817055300,3296420380,22947312676,13470974632,72471103248,jY,bo,fd,cg,10288090088,ci],p [V,W,f,e,b,d,i,g,bQ,U,g9,br,b6,jN,r,fB,fC] [4,bn,q0,q3,bN,40,cb,lA,oU,lB,125213829328,jY,bo,24052266199,cg,fj,d2],p [V,W,f,h,e,b9,w,d,l,o,b8,dh,U,fx,de,b6,A0] [60,ou,1489033394604,69000273552,53670955632,184901459472,43866474384,600,fP,44160677700,rP,rX,-534200300424,-580512588068,ek,oy,102343772109],p [V,f,h,b,w,d,l,o,b8,bQ,dh,U,bt,fx,de,b6,y] [6,136599277070,24719286357,21776475951,3715760493,60,iK,oq,cb,7493805086,9105471264,-11140747308,19126980531,-3467913682,e4,ox,iU],p [V,W,f,e,b,d,o,bL,b8,g,bQ,U,bt,fx,de,b6,A1] [12,ee,95409927084,100281707640,eV,cJ,gT,hK,fm,207202329000,56678697960,126936267960,37166269236,124735346636,bA,e3,24688345125],p [V,W,f,h,e,b,w,d,l,o,b8,dh,U,bt,h5,h6,b6] [6,iU,121611666898,32213091443,59950440688,29270281037,11209565579,60,iK,oq,cb,1611666178,-26128357480,dO,1208969846,3388415754,ox],p [bd,c,h,b,j,l,i,A,z,x,cv,d,y,bV,r,qK,dY] [2,bk,7966149930,bB,20,bH,8853732467,18435189066,727724932,fG,31206728568,bf,bg,be,7660897311,36870379732,18435189866],p [bd,c,e,b,j,l,i,A,x,cv,d,y,bV,r,qK,dY,dz] [174,66112924812,67096053846,2837124864288,1740,51998370868,833586793713,1449826646276,0xfc8c3ad388,2841609523584,114161885460,15296903064,104517309408,729810135141,3682102169332,1493296090186,8693874862],p [bd,c,e,b,w,j,l,i,A,cv,d,y,bV,r,qK,dY,dn] [134,50914551292,977892164110,1724577560004,460334691804,1340,8130084852,641957645733,1872078253428,3803178705060,87917773860,11780373624,80490341728,562037690281,4168078017840,1291197949070,22652601710],p [bd,c,bs,bz,f,e,q,t,b,j,bL,b8,z,x,bT,bM,cr] [2,bk,bf,bg,11816832334,75597333127,35518856165,6096559414,bB,20,gN,1990376772,5104848296,o9,rb,o1,be],p [bd,c,bs,bz,e,q,b,j,I,z,x,hZ,d0,bT,cR,bM,cr] [6,d9,cC,cD,159906531601,rm,cV,60,18582511104,e8,48363585518,gm,42754853050,-18187330313,gN,g0,cB],p [bd,c,bs,bz,e,q,t,b,j,bI,i,A,bT,cR,r,h7,cr] [6,d9,cC,cD,18981672810,56559691094,e8,cV,60,67296508128,er,84908169322,-32038062625,bH,e7,79259632368,cB],p [bd,c,bs,bz,f,e,q,t,b,j,i,x,bT,r,h8,cr,cm] [2,bk,bf,bg,6757188522,55179271102,35192829232,ip,bB,20,cu,iL,e2,cZ,cl,be,eQ],p [bd,c,bs,bz,f,e,t,b,j,bI,i,A,x,bT,r,cr,h9] [2,bk,bf,bg,63882412194,oL,o7,bB,20,eQ,cu,hD,iL,e2,cZ,be,cl],p [bd,c,bs,bz,e,q,t,b,j,bI,o,I,z,x,bT,cr,i0] [2,bk,bf,bg,25714061738,31205121152,3987708880,bB,20,gm,cn,11187497038,15175205918,lV,e2,be,cl],p [bd,c,bs,bz,f,e,q,t,b,j,i,x,bT,r,dY,cr,jH] [2,bk,bf,bg,12738750642,oo,hD,oz,bB,20,cu,iH,e2,cZ,oP,be,cl],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,bT,r,cr,qG] [6,d9,cC,cD,6314587286,105722192106,117541611936,e8,cV,60,7975416160,er,55333383888,-16210862613,e7,cB,199385404],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,bT,r,cr,qH] [6,d9,cC,cD,14290003446,121673024426,117541611936,e8,cV,60,eQ,er,63308800048,-16210862613,e7,cB,99692702]]
@[reducible] def c20:List FQ.C:=[p [bd,c,bs,bz,e,q,t,b,j,o,I,z,x,bT,dG,cr,cm] [2,bk,bf,bg,33689477898,19241996912,17944687160,bB,20,cn,31126037438,25144476118,lV,e2,cl,be,gm],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,bT,r,cr,h9] [2,bk,bf,bg,24701874882,oL,hD,o7,bB,20,eQ,cu,iL,e2,cZ,be,cl],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,bT,r,cr,wb] [2,bk,bf,bg,775626402,35240730702,hD,ip,bB,20,eQ,cu,18444461296,e2,cZ,be,cl],p [bd,c,bs,bz,e,q,t,b,j,i,A,x,bT,r,dG,cr,jH] [2,bk,bf,bg,31253022622,34971528614,15175206718,bB,20,cu,221300618,18444461296,e2,cZ,199385404,be,199385404],p [bd,c,bs,bz,e,q,t,b,j,i,A,x,bT,r,dY,ha,cr] [2,bk,bf,bg,oo,33974601594,oz,bB,20,cu,5205935718,iH,e2,cZ,oP,cl,be],p [bd,c,bs,bz,f,t,b,j,o,I,A,z,bT,dz,cr,i1,cm] [10,iM,hN,hS,25377305585,208217043285,hj,100,oO,58230240700,61313167440,77022407345,l0,1433137234,hL,560716806,120258146780],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dz,cr,tU,cm] [10,iM,hN,hS,47805977825,180181202985,hj,100,oO,24587232340,35935861855,60200903165,l0,311703622,hL,1682150418,75400802300],p [bd,c,bs,bz,e,q,t,b,j,bI,i,x,bT,r,cr,i0,wb] [40,15198373520,26244111600,3516529440,666033293940,775854482220,231506236780,652212612480,400,87510425620,191629147980,353376697880,-108072417420,167772444860,24026967680,387813201,7587602959],p [bd,c,bs,bz,f,e,q,t,b,j,i,x,bT,r,dz,cr,i2] [22,8359105436,14434261380,1934091192,74329073742,439488242762,419022786192,123062485018,358716936864,220,105396031389,234790738896,-59439829581,92274844673,gl,13214832224,3190166464],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dz,cr,i3,cm] [20,7599186760,13122055800,1758264720,61968947290,385594662240,326106306240,200,11928351560,43567296620,111121900130,117598222300,-54036208710,2305557662,12013483840,280358403,195658949080],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dz,cr,i4,cm] [10,iM,hN,hS,27749568995,195708745305,hj,100,oO,24587232340,55992270685,60200903165,l0,1217476924,hL,64698093,99986077640],p [bd,c,bs,bz,f,t,b,j,o,I,A,z,bT,dn,cr,i1,cm] [50,18997966900,32805139500,4395661800,76726724735,1141404822805,t8,500,29820878900,205162969460,363891326560,342117919705,-135090521775,8598823404,30033709600,1370446796,615622106240],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dn,cr,jI,cm] [30,11398780140,19683083700,2637397080,51517822025,660174851355,t4,300,17892527340,73761697020,199707697015,180602709495,-81054313065,4611115324,18020225760,1370446796,t1],p [bd,c,bs,bz,f,e,q,t,b,j,i,x,bT,r,dn,cr,i2] [10,iM,hN,hS,36776723670,216080734310,195902686560,55937493190,hj,100,47907286995,112160846880,l0,41943111215,598156212,hL,1395697828],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dn,cr,i3,cm] [90,34196340420,59049251100,7912191240,175110168015,1959967852125,1467478378080,900,53677582020,207580623100,592270857065,534955894505,-243162939195,13833345972,54060677280,685223398,995743153960],p [bd,c,bs,bz,q,t,b,j,o,I,A,z,bT,dn,cr,i4,cm] [100,37995933800,65610279000,8791323600,174010151410,2200582837850,1630531531200,1000,59641757800,245872323400,663408245390,602009031650,-270181043550,15827200012,60067419200,342611699,1121608468800],p [bd,c,bs,bz,f,e,q,t,b,j,bL,b8,z,x,eF,bM,di] [2,bk,bf,bg,11816832334,75597333127,35518856165,6096559414,bB,20,gN,1990376772,5104848296,o9,rb,o1,be],p [bd,c,bs,bz,e,q,b,j,I,z,x,hZ,d0,eF,cR,bM,di] [6,d9,cC,cD,159906531601,rm,cV,60,18582511104,e8,48363585518,gm,42754853050,-18187330313,gN,g0,cB],p [bd,c,bs,bz,e,q,t,b,j,bI,i,A,eF,cR,r,h7,di] [6,d9,cC,cD,18981672810,56559691094,e8,cV,60,67296508128,er,84908169322,-32038062625,bH,e7,79259632368,cB],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,eF,r,h8,di] [2,bk,bf,bg,6757188522,oL,hD,o7,bB,20,eQ,cu,iL,e2,cZ,cl,be],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,x,eF,dG,di] [2,bk,bf,bg,33689479498,25223559832,bB,20,gm,cn,fg,5981561320,fg,lV,e2,cl,be],p [bd,c,bs,bz,e,q,t,b,j,i,A,x,eF,r,dY,ha,di] [2,bk,bf,bg,oo,33974601594,oz,bB,20,cu,5205935718,iH,e2,cZ,oP,cl,be],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,eF,cR,dz,di] [50,18997966900,32805139500,4395661800,519406457730,563877426420,t8,500,494754540760,29820878900,80302061950,416872329460,279687465950,-123876185655,2242867224,6604969364,30033709600],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,eF,cR,dn,di] [30,11398780140,19683083700,2637397080,331458782730,359792606285,t4,300,t1,17892527340,48181237170,248472155335,167812479570,-77628196075,685223398,4953727023,18020225760],p [bd,c,bs,bz,f,e,q,t,b,j,bL,b8,z,x,f7,bM,di] [2,bk,bf,bg,11816832334,75597333127,35518856165,6096559414,bB,20,gN,1990376772,5104848296,o9,5396666335,o1,be],p [bd,c,bs,bz,f,e,q,b,j,I,z,x,hZ,f7,cR,bM,di] [6,d9,cC,cD,42754853050,245416237701,rm,cV,60,18582511104,e8,91118438568,gm,18187330313,gN,g0,cB],p [bd,c,bs,bz,e,q,t,b,j,bI,i,A,f7,cR,r,h7,di] [6,d9,cC,cD,18981672810,56559691094,e8,cV,60,67296508128,er,84908169322,32038062625,bH,e7,79259632368,cB],p [bd,c,bs,bz,f,e,q,t,b,j,bI,i,x,f7,r,h8,di] [2,bk,bf,bg,6757188522,oL,hD,o7,bB,20,eQ,cu,iL,iX,cZ,cl,be],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,x,f7,dG,di] [2,bk,bf,bg,33689479498,25223559832,bB,20,gm,cn,fg,5981561320,fg,lV,iX,cl,be],p [bd,c,bs,bz,e,q,t,b,j,i,A,x,f7,r,dY,ha,di] [2,bk,bf,bg,oo,33974601594,oz,bB,20,cu,5205935718,iH,iX,cZ,oP,cl,be],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,f7,cR,dz,di] [50,18997966900,32805139500,4395661800,519406457730,563877426420,t8,500,494754540760,29820878900,80302061950,416872329460,279687465950,123876185655,2242867224,6604969364,30033709600],p [bd,c,bs,bz,e,q,b,j,bI,o,I,A,z,f7,cR,dn,di] [30,11398780140,19683083700,2637397080,331458782730,359792606285,t4,300,t1,17892527340,48181237170,248472155335,167812479570,77628196075,685223398,4953727023,18020225760]]
@[reducible] def c21:List FQ.C:=[p [J,b7,b2,f,h,b,w,d,l,bj,i,cW,eG,cQ,g,cP,wd] [1,eu,ev,4769656824,5598386762,16305315094,218,10,cl,3154100329,eR,5234521914,fR,13050678750,20414363729,9581457617,et],p [J,b7,f,e,b,w,d,l,bj,i,eG,cQ,g,bT,cP,bV,cI] [2,bf,20736087172,2761951580,hv,hC,20,bH,eO,cn,bk,33080720052,29631953934,hz,hq,bg,be],p [J,b7,b2,f,e,b,w,d,l,bj,i,g,bT,cP,jO,br,cI] [2,bf,bg,20736087172,2761951580,hv,hC,20,bH,eO,cn,29631953934,hz,hq,33080720052,il,be],p [J,b7,b2,f,e,b,w,d,l,bj,i,g,bT,cP,i5,de,cI] [6,cC,cD,62208261516,8285854740,87362846736,fG,60,ep,iW,oc,88895861802,986784195,67957789530,-98482241480,bk,cB],p [J,b7,b2,f,e,b,w,d,l,bj,i,g,bT,cP,qL,qM,cI] [2,bf,bg,20736087172,2761951580,hv,hC,20,bH,eO,cn,29631953934,hz,hq,32320801376,bk,be],p [J,b2,f,h,b,w,d,l,bj,i,eG,cQ,g,df,eF,y,cI] [2,bg,23498038752,19890644930,hv,hC,20,bH,eO,cn,bk,10428123542,lY,hq,hz,bf,be],p [J,c,f,h,t,b,w,d,l,o,eh,g,bZ,cc,A2,A3,wg] [2,bk,23498038752,9651331401,13071139111,hx,hu,20,bH,cn,cu,lY,j5,ix,bf,bg,be],p [J,c,b7,b2,f,h,b,w,d,l,o,g,cc,qN,i6,A4,b4] [2,bk,bf,bg,46150635262,19890644930,hv,hC,20,bH,cn,lY,ix,hz,be,hq,fg],p [J,c,b7,b2,f,b,w,d,l,bi,g,cc,qN,i6,dH,ey,A5] [2,bk,bf,bg,43388683682,hv,hC,20,bH,19890644930,6979357424,ix,hz,be,727730132,cn,hq],p [J,c,b7,f,h,b,d,l,o,g,cc,i7,bV,f8,b4,A6,A7] [2,bk,bf,39171271838,40828735202,bB,20,bH,cn,fU,ix,r6,bg,be,fg,29631959934,fG],p [J,c,b7,f,e,b,w,d,l,o,g,cc,i7,bV,f8,b4,A8] [4,iC,ht,41472174344,96134289200,35589301314,29631959934,40,hi,fN,59263907868,25968783288,11984154385,gG,gD,38325829596,67957789530],p [J,b7,b2,f,b,d,bi,g,cf,cj,br,bU,dH,dB,A9,Aa,g2] [5,o8,op,rn,q8,50,90058353075,12013469930,2402696986,40171970364,jX,o2,42151066080,14159127910,iF,2982087890,iV],p [J,b7,b2,f,b,d,bi,g,cf,cj,br,bU,dH,dB,Ab,Ac,g2] [5,o8,op,rn,q8,50,90058353075,12013469930,2402696986,40171970364,jX,o2,42151066080,14159127910,iF,2982087890,iV],p [J,b7,b2,f,b,d,bi,g,cf,cj,br,bU,dH,dB,qP,Ae,g2] [5,o8,op,rn,q8,50,90058353075,12013469930,2402696986,40171970364,jX,o2,48115241860,14159127910,2982087890,iF,iV],p [b5,bR,e,q,cx,b,w,d,l,o,b8,eA,cw,g,jJ,eC,tR] [60,eb,eU,eN,fk,ff,fl,dt,db,dR,dN,dM,o4,hP,69191925699,ja,dS],p [b5,bR,ce,e,cx,b,w,d,l,o,b8,eA,cw,g,bW,eC,cA] [60,eb,eN,eU,fk,ff,fl,dt,db,dR,dN,dM,o4,qh,iy,ja,dS],p [b5,bR,e,q,cx,b,w,d,l,o,b8,g,bW,eC,jG,br,cA] [60,eb,eU,eN,fk,ff,fl,dt,db,dR,dN,hP,iy,ja,o4,-2400000000000,dS],p [b5,bR,e,q,cx,b,w,d,l,o,b8,g,bW,eC,qC,de,cA] [60,eb,eU,eN,fk,ff,fl,dt,db,dR,dN,hP,iy,ja,-2361173502028,dx,dS],p [b5,bR,ce,e,cx,b,w,d,l,o,b8,g,bW,eC,qD,qE,cA] [60,eb,eN,eU,fk,ff,fl,dt,db,dR,dN,qh,iy,ja,jb,dM,dS],p [b5,bR,h,b,d,bL,i,bi,b8,eA,cw,g,df,qQ,dZ,f4,cA] [4,bE,27135346972,ca,N,ch,da,51256705252,ch,M,rl,rh,3505803968,52816668548,oX,11046502453,bF],p [b5,bR,h,b,d,bL,i,bi,b8,eA,cw,g,df,qQ,dZ,Af,cA] [4,bE,27135346972,ca,N,ch,da,51256705252,ch,M,rl,rh,3505803968,52816668548,oX,11046502453,bF],p [b5,bR,h,b,d,bL,i,bi,b8,eA,cw,g,df,qQ,dZ,i8,cA] [4,bE,27135346972,ca,N,ch,da,51256705252,ch,M,rl,rh,3505803968,52816668548,oX,11046502453,bF],p [b5,c,e,q,b,w,d,l,bj,i,cw,g,dI,y,fy,Ag,f5] [2,d5,3020554722,29173877574,62755050634,7108403104,dl,cy,cY,hn,57668558946,25413058732,2324794774,fh,hp,hp,fi],p [b5,c,e,q,b,w,d,l,bj,i,cw,g,dI,jP,fy,Ah,ga] [2,d5,3020554722,29173877574,62755050634,7108403104,dl,cy,cY,hn,57668558946,25413058732,2324794774,fh,hp,hp,fi],p [b5,c,e,q,b,w,d,l,bj,i,g,dI,bX,jP,fy,Ai,ga] [2,d5,3020554722,29173877574,62755050634,7108403104,dl,cy,cY,hn,25413058732,2324794774,23071713250,fh,hp,hp,fi],p [b5,q,b,w,d,l,i,bi,cW,tF,eA,g,dI,Aj,jG,Ak,fy] [2,3643382319,63747019869,6116433869,dl,cy,hn,947322218,2975907705,25530495255,d5,50943553987,3316764009,fh,84623629966,fi,6923835804],p [b5,c,e,q,w,d,l,i,b8,cw,g,dh,jK,U,f3,y,cA] [36,1440000000000,3276358036692,554840510352,255669727924,1440000000360,22952235312,34272070344,lz,940026302996,958371276856,500936219680,1208305504448,-677658570748,324788922349,41403712392,41612666040],p [b5,c,bR,e,q,cx,d,l,o,b8,cw,g,dh,U,g4,f5,Al] [6,dL,hO,422032816636,28555986411,112353000284,dD,e9,iZ,d3,431604688020,181034356803,l7,-250409913885,43478581728,j7,296239448181],p [b5,c,bR,b,w,d,l,o,U,bX,g4,f5,qF,bK,b4,g5,cm] [4,M,bE,rr,6000,N,ch,da,42650400624,131444227748,-5946002717,bF,151824273236,159999964000,eT,ov,42650400624],p [b5,c,bR,e,q,b,w,d,l,o,cw,U,g4,f5,b4,g5,qI] [20,dx,gB,110945819416,303648546472,t7,rv,dE,el,gu,rR,jZ,46182123033,gC,dN,rS,rN],p [b5,c,bR,e,q,b,w,d,l,bj,cw,g,U,g4,f5,ey,jL] [20,dx,gB,110945819416,49517959152,t7,rv,dE,el,dN,rR,rS,jZ,46182123033,gC,gu,rN],p [b5,c,bR,q,b,w,d,l,o,cw,g,U,g4,f5,ji,wh,b4] [20,dx,gB,49517959152,t7,rv,dE,el,gu,rR,rS,jZ,46182123033,gC,-110945819416,jZ,dN]]
@[reducible] def c22:List FQ.C:=[p [b5,c,e,cx,b,w,d,l,o,b8,cw,g,dh,U,Am,y,jQ] [60,dM,eU,245491242368,1491876824976,306919032252,dt,db,dR,dN,jb,qh,eN,-726662449764,iy,eb,dS],p [b5,c,bR,e,q,b,d,l,o,cw,g,dh,U,qS,ga,An,b4] [4,M,bE,239140795928,15697336524,6679975500,N,ch,da,86903505476,117349583452,eT,-66523465988,os,bF,90396513352,eT],p [b5,c,bR,ce,b,d,l,o,I,b8,cw,dh,U,qS,ga,Ao,Ap] [4,M,bE,202650344548,139726895476,N,ch,da,413476426012,159999964000,273856513500,6000,-159999970000,44716589939,bF,253476468012,202650370624],p [b5,c,bR,f,h,b,w,d,l,i,b8,g,U,bX,qS,ga,As] [36,1440000000000,41403712392,373717539140,142125411564,0xf949b515c0,186858706228,1440000000360,22952235312,34272070344,lz,515842716020,-176722351068,61846136364,39915301661,41612666040,432125197984],p [b5,c,h,d,bL,bQ,U,bX,d6,y,bM,d7,bK,b4,ew,jk,i9] [4,M,23286137786,N,gq,37530412216,118949492832,133920763300,r8,bE,gV,bF,rw,oH,148521739484,ca,94714785864],p [b5,c,f,h,d,bL,bQ,U,bX,d6,y,bM,d7,bK,b4,jk,ej] [4,M,148521739484,23286137786,N,gq,37530412216,118949492832,133920763300,r8,bE,gV,bF,rw,oH,ca,oA],p [b5,c,b,d,g,bQ,U,bX,d6,y,bM,d7,bK,b4,At,ew,jr] [12,bG,611320443604,bm,373646156776,182914078864,586995962112,580765888268,-94345468191,cT,7650745104,cU,106353807224,161420860860,19178956968,fa,192139721176],p [b5,c,f,d,bL,g,bQ,U,bX,d6,y,d7,bK,b4,wi,qT,jk] [12,bG,139307487104,bm,7650745104,122236245690,101414635298,219760197120,172292132548,-33139507359,cT,cU,357763718310,lz,hf,92134453878,d4],p [b5,c,b,d,g,bQ,U,bX,d6,y,bM,d7,bK,b4,wj,jr,Au] [4,M,190099820432,N,131385549310,67808190006,rH,hl,l1,bE,ch,bF,28614438690,oA,oT,50372912956,20510491154],p [b5,c,b,d,g,bX,d6,y,bM,d7,Aw,bK,b4,qT,wj,jr,wk] [4,M,341234699072,N,79095857932,46143426500,17467840779,bE,ch,bF,lq,80904130068,oA,el,oT,201507791596,rH],p [b5,c,b,d,bL,cw,g,U,d6,y,bM,d7,bK,b4,qT,Ax,wk] [664,26560000000000,23194666641016,26560000006640,371978585936,867919348224,9065927300720,-4263864073612,2477713243973,763668473008,51362643152,767522506960,0xfe927dec450,9675911472792,4892655875308,426678724848,18889335185548],p [b5,c,h,b,d,bj,g,bQ,U,bX,d6,y,bM,d7,bK,jL,Ay] [4,M,50372912956,ca,N,oA,131385549310,67808190006,rH,hl,l1,bE,ch,bF,28614438690,20510491154,oT],p [b5,c,b,d,bL,bj,g,bQ,U,bX,d6,y,d7,bK,ej,Az,AA] [8,o5,279453814952,o6,5100496736,117814900712,290976336581,44286987255,146506798080,208152500140,-22093004906,9200824976,9247259120,29023639419,139936617662,7616015632,8545339579],p [b5,c,b,d,bL,bj,g,bQ,cf,bX,d6,y,bM,d7,bK,ej,AB] [80,rZ,2794538149520,t0,31964928280,1140068928960,2807321652919,117113711813,475797971328,2357605568060,-373250361700,92008249760,gu,92472591200,392678107081,594924525490,478506259119],p [b5,c,e,q,b,d,i,U,bX,d6,y,r,fA,hc,eE,d7,AC] [12,bG,2435921970804,2681876817056,d4,bm,g1,1381705757436,2901841794372,-544930068951,cT,fZ,620568587888,234045117748,52709205180,cU,97767665256],p [b5,c,b,d,i,g,U,bX,d6,y,r,fA,eE,d7,bK,ew,f1] [4,M,ca,N,d3,53555203728,53203313912,152550054324,e1,bE,cY,40452072072,cy,bF,106444784272,81473054380,43181158336],p [b5,c,q,b,d,i,U,bX,d6,y,r,hc,d7,bK,ew,AD,g5] [4,M,42650406624,ca,N,d3,lP,88793845124,-5946005717,bE,cY,lP,bF,96024372064,87848675300,ch,93476536088],p [b5,c,q,b,d,o,g,U,bt,bX,d6,y,eE,d7,ji,wh,b4] [12,bG,211016529388,d4,bm,hf,152478352392,78136887356,202829270596,hw,l2,cT,e9,cU,-694812000164,39883161836,199570397964],p [b5,c,ce,cx,b,d,i,bQ,U,bX,d6,y,r,dA,g8,d7,bK] [12,bG,500851876207,23277747942,d4,bm,g1,139668360818,357473608992,hw,l2,cT,fZ,213327895779,e9,cU,769835310819],p [b5,c,e,q,b,d,i,g,bQ,U,bX,d6,y,r,fB,fC,d7] [4,M,ls,od,ca,N,d3,rV,qd,lS,hl,l1,bE,cY,gK,ch,bF],p [b5,c,bR,e,q,b,d,bL,b8,g,bQ,U,bt,bX,i8,bM,cA] [12,bG,cT,172985109822,118984905098,d4,bm,4794739242,oH,287340850420,115787729476,309434510532,47413967964,294148382660,55987554255,fO,cU],p [b5,c,bR,e,q,b,d,i,g,U,bt,bX,i8,r,hc,eE,cA] [12,bG,cT,615045676492,171133367552,d4,bm,g1,232244676064,78136887356,162946108760,hw,oE,fZ,39883161836,e9,cU],p [b5,c,bR,ce,b,d,i,g,bQ,U,bt,bX,i8,r,dA,g8,cA] [12,bG,cT,298554851132,d4,bm,g1,381316302208,116390612876,310918113108,iR,hw,oE,fZ,11030870704,e9,cU],p [b5,c,bR,e,q,b,d,i,g,bQ,U,bX,i8,r,fB,fC,cA] [4,M,bE,ls,od,ca,N,d3,rV,qd,lS,hl,31448489397,cY,gK,ch,bF],p [b5,c,bR,e,q,b,d,bL,b8,g,bQ,U,bt,bX,ia,bM,cA] [12,bG,cT,172985109822,118984905098,d4,bm,4794739242,oH,287340850420,115787729476,309434510532,47413967964,294148382660,55987554255,fO,cU],p [b5,c,bR,e,q,b,d,i,g,U,bt,bX,ia,r,hc,eE,cA] [12,bG,cT,615045676492,171133367552,d4,bm,g1,232244676064,78136887356,162946108760,hw,oE,fZ,39883161836,e9,cU],p [b5,c,bR,ce,b,d,i,g,bQ,U,bt,bX,ia,r,dA,g8,cA] [12,bG,cT,298554851132,d4,bm,g1,381316302208,116390612876,310918113108,iR,hw,oE,fZ,11030870704,e9,cU],p [b5,c,bR,e,q,b,d,i,g,bQ,U,bX,ia,r,fB,fC,cA] [4,M,bE,ls,od,ca,N,d3,rV,qd,lS,hl,31448489397,cY,gK,ch,bF],p [b5,c,bR,ce,e,b,d,i,g,bQ,U,bX,ia,r,fB,fC,cA] [4,M,bE,od,ls,ca,N,d3,318511247208,qd,lS,hl,31448489397,cY,gK,ch,bF],p [b5,bR,b,w,d,l,o,I,b8,g,bQ,dh,U,bt,AF,br,jQ] [6,hO,rE,12219054012,dD,e9,iZ,54539701992,51441633658,103198189582,21340050247,5618963139,6959553944,3502022539,-242225953350,-240000000000,j7],p [b5,bR,b,w,d,l,o,I,b8,g,bQ,dh,U,bt,qC,de,jQ] [6,hO,rE,12219054012,dD,e9,iZ,54539701992,51441633658,103198189582,21340050247,5618963139,6959553944,3502022539,-162225953350,d5,j7],p [b5,bR,e,cx,b,w,d,l,o,b8,g,bQ,dh,bt,qD,qE,jQ] [6,hO,6178538140,14700123692,rE,12219054012,dD,e9,iZ,d3,99718412610,17860273275,5618963139,10461576483,2225953350,dL,j7]]
@[reducible] def c23:List FQ.C:=[p [bc,c,h,e,b,j,l,o,qU,I,AG,z,x,cv,d,y,bV] [1,hE,1592373155,2014673349,386538851,hF,eS,ed,200,1624632473,200,1624632873,1014678301,rc,110189974,2092183,113364785],p [bc,c,B,bh,e,b,j,bI,o,qU,I,qV,A,z,x,cN,dG,bO] [4,M,bu,bw,4790303346,bJ,N,2389797002,dc,lp,cE,lp,1961033390,cE,hg,d8,ck,bv],p [bc,c,B,bh,e,b,j,bI,o,qU,I,qV,A,z,x,d1,dG,bO] [4,M,bu,bw,4790303346,bJ,N,2389797002,dc,lp,cE,lp,1961033390,cE,hg,1868575823,ck,bv],p [b3,W,b6,h,q,b,d,l,o,bP,bi,bl,cW,cO,bq,g,cP,wl] [2,gw,gL,5243468593,29365479,773077702,dl,130735665,fM,1,1219909929,1,2029356614,d5,84244083184,5278622589,3249266542,gz],p [b3,W,b6,f,h,e,cd,b9,w,d,l,o,bl,cO,bq,jJ,eH,wl] [12,co,cq,hy,jf,hs,hQ,iO,je,bm,dk,dK,cE,bG,t5,1340752941,iz,cp],p [b3,W,f,h,e,cd,b9,w,d,l,o,bl,cO,bq,b0,eH,bV,cG] [12,co,hy,jf,hs,hQ,iO,je,bm,dk,dK,cE,bG,t5,iJ,iz,cq,cp],p [b3,W,b6,f,h,e,cd,b9,w,d,l,o,bl,b0,eH,fw,br,cG] [12,co,cq,hy,jf,hs,hQ,iO,je,bm,dk,dK,cE,iJ,iz,t5,-480000000000,cp],p [b3,W,b6,f,h,e,cd,b9,w,d,l,o,bl,b0,eH,fx,de,cG] [12,co,cq,hy,jf,hs,hQ,iO,je,bm,dk,dK,cE,iJ,iz,-334738475576,M,cp],p [b3,W,b6,f,h,e,cd,b9,w,d,l,o,bl,b0,eH,h5,h6,cG] [12,co,cq,hy,jf,hs,hQ,iO,je,bm,dk,dK,cE,iJ,iz,14738475576,bG,cp],p [b3,W,b6,f,h,b,d,bP,i,bi,bl,cO,bq,g,df,dZ,d1,cG] [4,bu,bw,2960106236,10181206404,bJ,N,du,dc,4935714392,du,M,rx,7858610272,5452647764,7196369188,1084161827,bv],p [b3,W,b6,f,h,b,d,bP,i,bi,bl,cO,bq,g,df,dZ,tX,cG] [4,bu,bw,2960106236,10181206404,bJ,N,du,dc,4935714392,du,M,rx,7858610272,5452647764,7196369188,1084161827,bv],p [b3,W,b6,f,h,b,d,bP,i,bi,bl,cO,bq,g,df,dZ,ei,cG] [4,bu,bw,2960106236,10181206404,bJ,N,du,dc,4935714392,du,M,rx,7858610272,5452647764,7196369188,1084161827,bv],p [b3,c,f,h,b,w,d,l,i,bi,bq,g,bZ,y,jR,fE,wm,g6] [6,dL,12949792760,2346817583,fW,lw,dD,dP,fV,ec,16790962780,2886075004,eP,fo,fc,hJ,hJ,fq],p [b3,c,f,h,b,w,d,l,i,bi,bq,g,bZ,fz,bV,fE,wn,eB] [6,dL,12949792760,2346817583,fW,lw,dD,dP,fV,ec,16790962780,2886075004,eP,fo,fc,hJ,hJ,fq],p [b3,c,f,h,b,w,d,l,i,bi,g,bZ,b1,fz,wo,fE,AI,eB] [6,dL,12949792760,2346817583,fW,lw,dD,dP,fV,ec,2886075004,eP,6763349700,fo,fc,hJ,hJ,fq],p [b3,f,h,b,w,d,l,i,eh,cO,g,dI,hY,qW,AJ,fw,AK,fE] [6,11207438628,7853790053,289876504,2029356602,dD,dP,fV,4290096291,dL,4628429136,691398226,3418919225,fo,fc,241372931748,fq,2034070362],p [b3,c,W,b6,h,b9,d,l,o,f9,D,b1,ez,g6,tY,b4,tZ,bK] [2,d5,gw,gL,1928468210,1256278900,dl,ck,fM,1014678301,-1014678301,225093298,226729569,gz,8527889134,cz,6293300889,2469184794],p [b3,c,W,b6,e,b9,w,d,l,bj,bq,D,ez,g6,ey,ib,hX,g5] [2,d5,gw,gL,1455010554,1222649436,1995727138,dl,ck,cz,2990543784,-2622496842,383421995,gz,fM,2622496842,1335327970,5278622588],p [b3,c,W,b6,f,h,b,d,l,bj,D,b1,ez,g6,jD,bK,bD,w0] [4,M,bu,bw,11043748116,15098635648,bJ,N,dC,iY,486502940,5481905680,818336343,bv,9410245544,gp,ed,iY],p [b3,c,f,h,e,b9,w,d,l,o,bl,bq,f9,D,w1,y,jR,jS] [12,bG,39305789924,1980306988,hs,11765163884,1135521304,bm,dk,dK,cE,14738475576,hQ,-14132587488,iJ,co,cq,cp],p [b3,c,W,e,b9,w,d,l,o,I,bl,bq,g,D,dX,bV,eB,w2] [2,d5,gw,8672793676,1548645267,2321722969,dl,ck,fM,11558170369,4935812305,7617174710,977987493,-4935812305,880251903,gL,gz,4300635095],p [b3,c,W,f,h,b,d,l,o,g,D,b1,dX,bV,eB,jE,b4,qX] [4,M,bu,12117408680,23484003420,bJ,N,du,dc,gp,fT,12626326208,rc,bw,bv,14615959500,cE,fT],p [b3,c,W,f,h,b9,w,d,l,o,bq,g,D,dX,bV,eB,b4,wp] [4,M,bu,9194216780,4567815524,1377036496,2923191900,N,du,dc,4912825192,1363028396,-4710862496,900376787,bw,bv,cE,4710862496],p [b3,c,W,ce,e,q,b9,w,d,o,bP,bq,D,dX,bV,eB,b4,wq] [4,M,bu,38904621772,40692996032,3066146320,17339923308,18886078712,N,dc,du,44691495816,-24600197808,8358877529,bw,bv,cE,24861669140],p [b3,c,W,f,h,b9,w,d,l,bj,bi,bq,D,dX,bV,eB,ey,ib] [4,M,bu,10557245176,3204787128,1377036496,2923191900,N,du,5135504696,1363028396,4912825192,-4710862496,900376787,bw,bv,dc,4710862496],p [b3,c,b6,b,d,bP,bl,bY,D,b1,bC,y,bD,cX,eD,qY,f6,bK] [428,0xf920f84c000,895454324,165438628228,0xf920f84d0b8,8420398964,190979890132,597841145788,1708749113996,1508585923440,-272461583969,47161308872,19557033560,48520127980,1833671946384,36583482576,1934644073436,1205990281440],p [b3,c,b6,q,b,d,bP,bY,D,b1,bC,y,bD,cX,eD,f6,bK,b4] [12,bG,cq,3620343432,dQ,bm,492512232,iq,35600392236,39862988960,-5587699593,co,es,cp,44839880308,60431437480,35547044556,16576581636],p [b3,c,b6,e,b,d,bP,g,D,b1,bC,y,bD,cX,b4,hb,qZ,dp] [1624,64960000000000,3397705192,304790584756,627739094024,64960000016240,554276779876,5605443759132,1319202217676,4469017754152,1173506073285,178948517776,152985087560,184104410840,1108553559752,601104506644,453924195328,0xeb25325d2bc],p [b3,c,b6,e,b,d,bP,g,D,cf,b1,bC,y,bD,cX,cH,b4,g7] [4,M,bw,42970979340,bJ,N,dC,56026775336,hM,13207223584,58639141504,-15567565079,bu,ed,bv,18404409308,iY,54819994192],p [b3,c,b6,e,b,d,bP,g,D,b1,bC,y,bD,cX,cH,b4,hb,dp] [8,o5,16737464,5047714228,3092310808,o6,1979244436,31159306220,2952250316,14922300232,3121106013,881519792,fM,906918280,7092565552,11051054424,1650902948,40592179884],p [b3,c,b6,e,b,d,g,D,cf,b1,bC,y,bD,cX,cH,b4,qJ,g7] [4,M,bw,51015345796,bJ,N,64071141792,486502940,15833955488,68817727632,-18974108017,bu,ed,bv,21359482700,iY,dC,69759531896],p [b3,c,b6,e,b,d,bP,bj,g,D,cf,b1,bC,y,bD,cX,g7,jM] [6,dL,fc,18445445740,2319233106,dD,246256116,8288290818,38029139734,976010526,10608630722,51149893640,-11848591801,fo,145950882,fq,36218968018,18404409308]]
@[reducible] def c24:List FQ.C:=[p [b3,c,b6,h,b,d,bP,bi,D,b1,bC,y,bD,cX,dH,dp,jM,w6] [4,M,bw,10009342584,bJ,N,dC,gp,hM,5810247168,941464401,bu,ed,bv,7530268784,iq,16405104584,11207918860],p [b3,c,b6,f,h,b,d,bP,bi,D,b1,bC,y,bD,cX,dH,dp,w7] [4,M,bw,16405104584,10009342584,bJ,N,dC,gp,hM,5810247168,941464401,bu,ed,bv,7530268784,iq,5197185724],p [b3,c,b6,q,b,d,i,D,bt,b1,bC,y,r,jT,fF,cX,eD,f6] [28,1120000000000,58581124,21304316124,10823087828,1120000000280,22744865822,31062307092,12043861344,93686912784,-13080030761,3085319272,20020449358,21910810472,915149662,3174213980,117722337176,154776024708],p [b3,c,b6,f,h,b,d,i,g,D,b1,bC,y,r,fF,cX,cH,qX] [4,M,bw,17346835320,17993105448,bJ,N,cz,gp,9288139844,23085179488,d8,bu,dv,ck,bv,19845386140,jc],p [b3,c,b6,b,d,i,g,D,b1,bC,y,r,e0,cX,cH,wr,w9,bK] [124,4960000000000,259430692,47930817524,4960000001240,100727262926,253889269388,406459875812,952695645424,-154817722513,13663556776,88661990014,269039947352,14057233340,195654616284,13741992846,19378374400,150840406488],p [b3,c,b6,h,b,d,i,g,D,b1,bC,y,r,e0,cX,cH,wp,wa] [4,M,bw,23484003420,bJ,N,cz,gp,1029361034,6567621868,rc,bu,dv,3029352170,bv,5527902990,1999991136,du],p [b3,c,b6,h,b,d,i,g,D,b1,bC,y,r,e0,jT,cX,cH,ws] [4,M,bw,19032057162,bJ,N,cz,13402113234,5297748252,15104396304,d8,bu,dv,4336708830,2268396082,bv,7874211364,ck],p [b3,c,b6,h,b,d,i,bq,D,bC,y,r,dA,wq,gb,cX,bK,dp] [4,M,bw,14564686084,bJ,N,cz,644026424,-2576463112,2068529859,bu,dv,929868544,gn,ck,bv,17869484312,15748422728],p [b3,c,b6,f,e,b,d,i,g,bY,D,b1,bC,y,r,gc,gd,cX] [12,bG,cq,37097131024,24642511680,dQ,bm,fs,63809899668,26207276008,70892438688,50482472744,-9527797449,co,ec,iv,dk,cp],p [b3,c,W,b6,f,h,b,d,bP,bl,g,bY,D,bt,b1,ei,bD,cG] [4,M,bu,bw,9896124004,2111326380,bJ,N,dC,1841842404,5159949928,3848155072,10353296496,1513500916,9822872504,1862566531,ed,bv],p [b3,c,W,b6,f,e,b,d,i,g,D,bt,b1,ei,r,e0,fF,cG] [12,bG,co,cq,26638277744,24762797296,dQ,bm,fs,936494372,8019033392,15748422728,o0,oD,ec,4096963412,dP,cp],p [b3,c,W,b6,h,b,d,i,g,bY,bt,cf,b1,ei,r,dA,gb,cG] [12,bG,co,cq,14441687314,dQ,bm,fs,14867207570,fI,9124192712,5316873356,o0,oD,ec,4352450470,dP,cp],p [b3,c,W,b6,f,e,b,d,i,g,bY,D,b1,ei,r,gc,gd,cG] [12,bG,co,cq,37097131024,24642511680,dQ,bm,fs,63809899668,26207276008,70892438688,50482472744,9527797449,ec,iv,dk,cp],p [b3,c,W,b6,f,h,b,d,bP,bl,g,bY,D,bt,b1,fD,bD,cG] [4,M,bu,bw,9896124004,2111326380,bJ,N,dC,1841842404,5159949928,3848155072,10353296496,1513500916,9822872504,1862566531,ed,bv],p [b3,c,W,b6,f,e,b,d,i,g,D,bt,b1,fD,r,e0,fF,cG] [12,bG,co,cq,26638277744,24762797296,dQ,bm,fs,936494372,8019033392,15748422728,o0,oD,ec,4096963412,dP,cp],p [b3,c,W,b6,h,b,d,i,g,bY,bt,cf,b1,fD,r,dA,gb,cG] [12,bG,co,cq,14441687314,dQ,bm,fs,14867207570,fI,9124192712,5316873356,o0,oD,ec,4352450470,dP,cp],p [b3,c,W,b6,f,e,b,d,i,g,bY,D,b1,fD,r,gc,gd,cG] [12,bG,co,cq,37097131024,24642511680,dQ,bm,fs,63809899668,26207276008,70892438688,50482472744,9527797449,ec,iv,dk,cp],p [b3,W,b6,f,h,e,b,w,d,l,o,bl,f9,D,bt,g9,br,jS] [6,fo,fc,16051387814,7773112223,8407738248,420055567,1468137439,dD,dP,fV,cz,215520050,ra,4501883935,-240166223492,-240000000000,fq],p [b3,W,b6,f,h,e,b,w,d,l,o,bl,f9,D,bt,fx,de,jS] [6,fo,fc,16051387814,7773112223,8407738248,420055567,1468137439,dD,dP,fV,cz,215520050,ra,4501883935,-160166223492,d5,fq],p [b3,W,b6,f,h,e,b,w,d,l,o,bl,f9,D,bt,h5,h6,jS] [6,fo,fc,16051387814,7773112223,8407738248,420055567,1468137439,dD,dP,fV,cz,215520050,ra,4501883935,166223492,dL,fq],p [V,c,f,h,e,cx,b,w,d,l,o,b8,bq,bZ,y,eI,wm,g3] [10,oF,lN,q9,qe,ot,ow,lQ,100,iT,oY,ol,92987191618,dO,8265228490,gy,gy,qc],p [V,c,f,h,e,cx,b,w,d,l,o,b8,bq,bZ,fz,eI,wn,eg] [10,oF,lN,q9,qe,ot,ow,lQ,100,iT,oY,ol,92987191618,dO,8265228490,gy,gy,qc],p [V,c,f,h,e,cx,b,w,d,l,o,b8,bq,bZ,fz,eI,AN,eg] [10,oF,lN,q9,qe,ot,ow,lQ,100,iT,oY,ol,92987191618,dO,8265228490,gy,gy,qc],p [V,c,f,h,cx,b,w,d,l,o,I,eh,g,bZ,qW,b1,eI,tP] [6,3388415754,56072429426,46460002397,19836548376,30881947215,12821231757,60,iK,oq,38394864982,55972469444,63927571294,9274260533,iU,11374648362,iU,ox],p [V,f,h,e,cx,b,w,d,l,o,b8,cO,bZ,y,qW,fw,AP,eI] [10,lN,q9,qe,ot,ow,lQ,100,iT,oY,ol,oF,dO,3346437059,4918791431,98634551208,qc,gy],p [V,c,f,h,b,d,bL,qV,g,U,b1,bC,y,bM,ba,cH,b4,AQ] [4,bA,192786773008,159684597313,bN,40,fb,qb,hd,qf,214090605860,r5,bn,fr,bo,209404568756,41673269654,qb],p [V,c,h,b,d,wt,g,U,b1,bC,y,bM,ba,cH,b4,dp,wu,wv] [8,iQ,515580062040,58270905296,80,17604428308,203079387272,2174093972,72411848096,26170820447,j6,og,j8,23300864032,58509720648,297101411380,17604428308,9934727464],p [V,c,h,b,d,bL,wt,g,U,b1,bC,y,ba,cH,b4,dp,wu,ww] [8,iQ,203079410016,58270905296,80,og,25515837220,203079387272,-21560132764,24943394624,16281559307,j6,j8,39123681856,98066765208,130961824228,25515837220,j1],p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,eG,cQ,g,jJ,eH,wd] [1,eu,ev,fK,gP,gH,fH,fS,10,cl,eR,gE,fR,7479321422,fY,696419666,ea,et],p [J,b7,f,e,cd,b,w,d,l,o,bl,eG,cQ,g,bT,eH,bV,cI] [1,eu,fK,gP,gH,fH,fS,10,cl,eR,gE,fR,7479321422,fY,go,ea,ev,et],p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,g,bT,eH,jO,br,cI] [1,eu,ev,fK,gP,gH,fH,fS,10,cl,eR,gE,fY,go,ea,7479321422,ik,et],p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,g,bT,eH,i5,de,cI] [3,lK,lX,51491467617,20520163722,10805879460,36885644415,12030301521,30,gl,lC,cu,24060594042,3891281574,20387336859,-22058004928,fR,lD]]
@[reducible] def c25:List FQ.C:=[p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,g,bT,eH,qL,qM,cI] [1,eu,ev,fK,gP,gH,fH,fS,10,cl,eR,gE,fY,go,ea,7099362084,fR,et],p [J,b7,b2,f,h,b,d,bP,bj,i,bl,eG,cQ,g,df,dZ,f7,cI] [2,bf,bg,11134395136,15307403490,bB,20,bH,14384619638,cn,bH,bk,3748275366,40031187586,15972748334,20039544528,3010996023,be],p [J,b7,b2,f,h,b,d,bP,bj,i,bl,eG,cQ,g,df,dZ,AR,cI] [2,bf,bg,11134395136,15307403490,bB,20,bH,14384619638,cn,bH,bk,3748275366,40031187586,15972748334,20039544528,3010996023,be],p [J,b7,b2,f,h,b,d,bP,bj,i,bl,eG,cQ,g,df,dZ,ic,cI] [2,bf,bg,11134395136,15307403490,bB,20,bH,14384619638,cn,bH,bk,3748275366,40031187586,15972748334,20039544528,3010996023,be],p [J,c,f,e,b,w,d,l,bj,i,cQ,g,bZ,y,ie,fE,AS,i6] [2,bk,20078231042,3419807710,hx,hu,20,bH,eO,cn,32320801376,30289810064,j5,bf,bg,he,he,be],p [J,c,f,e,b,w,d,l,bj,i,cQ,g,bZ,jU,bV,fE,AU,f8] [2,bk,20078231042,3419807710,hx,hu,20,bH,eO,cn,32320801376,30289810064,j5,bf,bg,he,he,be],p [J,c,f,e,b,w,d,l,bj,i,g,bZ,cc,jU,wx,fE,AV,f8] [2,bk,20078231042,3419807710,hx,hu,20,bH,eO,cn,30289810064,j5,ix,bf,bg,he,he,be],p [J,f,h,t,b,w,d,l,o,eh,eG,g,bZ,AW,AX,jO,AY,fE] [2,23498038752,1869873761,5289681471,hx,hu,20,bH,cn,cu,bk,lY,j5,bf,bg,3338442312,be,3890728820],p [J,c,b2,e,cd,w,d,l,o,bl,cQ,g,f9,jK,D,eF,y,cI] [3,1139878014,lX,197274387786,18108791061,34062731794,30,gl,lC,cu,50757123596,82978668730,7426607071,73647593360,-35116855531,18620800246,lK,lD],p [J,c,b7,b2,e,cd,b,d,l,o,bl,cQ,g,f9,D,qN,i6,AZ] [6,d9,cC,cD,168083865720,39899001970,7362839696,60,ep,oc,fg,169639710780,90469034176,45234526088,-104296442856,18369524671,cB,105869615230],p [J,c,f,e,cd,b,w,d,l,o,bl,cQ,g,D,B0,y,ie,bU] [1,fR,fK,gP,gH,fH,fS,10,cl,eR,gE,7099362084,fY,l3,go,eu,ev,et],p [J,c,b7,q,b,d,l,o,bl,cQ,f9,D,i7,bV,f8,B1,b4,B3] [16,6079349408,l8,102595512676,158289484316,160,6380332928,9542681248,18843199588,36406826700,51297780338,-70140979926,14321587841,lj,qj,518561248056,96773719620,454242109186],p [J,c,b7,e,b,w,d,l,bj,cQ,g,D,i7,bV,f8,ey,ib,g5] [1,fR,eu,3646235441,fH,fS,10,cl,cu,7099362084,fY,l3,go,ev,et,eR,ea,fK],p [J,c,b7,f,h,b,d,l,bj,D,cc,i7,bV,f8,B4,bK,bD,B5] [8,3039674704,5248822320,207436340204,57256111488,130442522496,80,ho,64723307632,oO,63865918136,9278525807,703305888,4805393536,107482114124,163314916808,cn,64723307632],p [J,c,b2,ce,e,b,d,bP,bl,g,D,bt,cc,dq,y,bD,dr,wy] [6,d9,cD,59776577299,463542487557,cV,60,iB,16180826908,rk,-10209696592,113270395792,18533781748,-16189999005,cC,g0,cB,100085565846],p [J,c,b2,f,h,b,d,g,D,cc,dq,y,bD,dr,b4,r0,ty,jV] [40,15198373520,3516529440,382415386060,2656214524648,652212612480,400,816574584040,191629147980,642946128840,ry,26244111600,38325829596,24026967680,258893230528,lg,22374997276,2317301530500],p [J,c,b2,e,b,d,g,D,cf,cc,dq,y,bD,dr,gf,b4,r0,wz] [2,bk,bg,180452395710,bB,20,221281124912,eQ,51912625696,228610310588,-60698652567,bf,bH,be,63100124334,15182161254,ho,205229294464],p [J,c,b2,f,h,b,d,g,D,cc,dq,y,bD,dr,gf,b4,r0,jV] [2,bk,bg,24714518622,79110732770,bB,20,fU,eQ,20959807804,4192129553,bf,bH,be,ip,15182161254,ho,54333834016],p [J,c,b2,e,b,d,bP,g,D,cf,cc,dq,y,bD,dr,gf,b4,wz] [16,6079349408,lj,0xeb34825764,rT,160,oh,1336828105460,15923014176,265501157468,1197725791376,-310323398259,l8,fN,qj,t2,lg,0xf8cd8a1dec],p [J,c,b2,f,h,b,d,g,D,cc,dq,y,bD,dr,gf,b4,jV,B7] [2,bk,bg,24714518622,79110732770,bB,20,fU,eQ,20959807804,4192129553,bf,bH,be,ip,15182161254,54333834016,ho],p [J,c,b2,f,h,b,d,bP,g,D,cc,dq,y,dr,gf,b4,jV,B8] [2,bk,bg,27904685086,16104945106,bB,20,bH,fU,bH,14579474876,1799504705,bf,be,17567831566,eO,19242002912,cn],p [J,c,b2,e,b,d,bj,g,bY,D,cc,dq,y,bD,dr,ib,wA,B9] [2,bk,bg,574112014,bB,20,ip,41402841216,26561614928,58321542096,23381016124,-9391328951,bf,bH,be,25351010768,39514522898,ho],p [J,c,b2,q,b,d,bP,bj,bi,bY,D,cc,dq,y,bD,dr,wA,Ba] [2,bk,bg,33528479393,bB,20,gN,8880577099,7300249809,10787729876,o9,38540604940,rb,bf,o1,be,63146147754,78328309008],p [J,c,b2,f,b,d,bP,bj,bi,g,D,cf,cc,dq,y,bD,dr,Bb] [10,iM,hS,267150067579,hj,100,2496664135,44402885495,36501249045,167642396965,9951883860,32363189628,214278484452,-26983331675,hN,1491043945,hL,108273995898],p [J,c,b2,e,cd,b,d,i,cQ,g,bY,bt,dq,y,r,dr,wy,Bc] [2,bk,bg,29738817340,18222326862,bB,20,cu,11312044172,28691365998,6074108954,fG,r6,bf,cZ,be,27750784062,bH],p [J,c,b2,e,b,d,i,g,D,cc,dq,y,r,e0,fF,dr,gf,Bd] [62,23557478956,5450620632,194459408722,0xeb6018c020,620,297025179369,1460150013984,0xf024a94270,2465330587780,-391548106041,40678372980,260047289533,683752413888,34765480952,37241799904,582493153586,44807171808],p [J,c,b2,f,h,b,d,i,g,D,cc,dq,y,r,e0,dr,gf,Be] [2,bk,bg,28702226702,40828735202,bB,20,cu,fU,5234522568,23453436780,r6,bf,cZ,5234522568,be,24397437366,bH],p [J,c,b2,ce,cd,b,d,i,bY,D,cc,dq,y,r,dA,gb,dr,bK] [12,hH,gi,80597868373,9636247434,gv,cJ,oI,79978085870,206371761696,rz,-32421725226,gS,iW,122359735653,ep,gQ,415184607825],p [J,c,b2,f,e,b,d,i,g,bY,D,cc,dq,y,r,gc,gd,dr] [6,d9,cD,q2,lr,cV,60,er,lZ,q1,lO,ru,-28173986853,cC,e7,e8,ep,cB],p [J,c,b7,b2,f,e,b,d,bP,bl,g,bY,D,bt,cc,ic,bD,cI] [6,d9,cC,cD,73670843829,63200224173,cV,60,iB,16180826908,rk,33361855282,89875869254,13184829946,85257492312,16189999005,g0,cB],p [J,c,b7,b2,f,e,b,d,i,g,D,bt,cc,ic,r,e0,fF,cI] [6,d9,cC,cD,44807182120,151794749462,cV,60,er,95052270460,23207794978,44807166652,85368764888,16210862613,e7,11244670738,gl,cB],p [J,c,b7,b2,b,d,i,g,bY,D,bt,cf,cc,ic,r,dA,gb,cI] [12,hH,gS,gi,gv,cJ,oI,151559489312,17373203102,28193360826,45756812535,26484317667,rz,32421725226,iW,41761867280,ep,gQ]]
@[reducible] def c26:List FQ.C:=[p [J,c,b7,b2,f,e,b,d,i,g,bY,D,cc,ic,r,gc,gd,cI] [6,d9,cC,cD,q2,lr,cV,60,er,lZ,q1,lO,ru,28173986853,e7,e8,ep,cB],p [J,c,b7,b2,f,e,b,d,bP,bl,g,bY,D,bt,cc,jW,bD,cI] [6,d9,cC,cD,73670843829,63200224173,cV,60,iB,16180826908,rk,33361855282,89875869254,13184829946,85257492312,16189999005,g0,cB],p [J,c,b7,b2,f,e,b,d,i,g,D,bt,cc,jW,r,e0,fF,cI] [6,d9,cC,cD,44807182120,151794749462,cV,60,er,95052270460,23207794978,44807166652,85368764888,16210862613,e7,11244670738,gl,cB],p [J,c,b7,b2,b,d,i,g,bY,D,bt,cf,cc,jW,r,dA,gb,cI] [12,hH,gS,gi,gv,cJ,oI,151559489312,17373203102,28193360826,45756812535,26484317667,rz,32421725226,iW,41761867280,ep,gQ],p [J,c,b7,b2,f,e,b,d,i,g,bY,D,cc,jW,r,gc,gd,cI] [6,d9,cC,cD,q2,lr,cV,60,er,lZ,q1,lO,ru,28173986853,e7,e8,ep,cB],p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,g,D,cj,br,bU,Bh] [1,eu,ev,fK,gP,gH,fH,fS,10,cl,eR,gE,fY,l3,-7479321422,ik,et,go],p [J,b2,f,e,cd,b,w,d,l,o,bl,g,D,cj,br,bU,Bi,y] [1,ev,fK,gP,gH,fH,fS,10,cl,eR,gE,fY,l3,-7479321422,ik,et,go,eu],p [J,b7,b2,q,b,d,bl,bY,D,bt,cj,br,bU,eJ,bD,i9,qY,ew] [4,ht,gG,42225101732,65221261248,40,10121440836,37153793303,109315355233,7327728959,94464483190,-1519837352,gD,18782657902,hi,145865291675,oh,140669678320],p [J,b7,b2,b,d,bP,bY,D,cj,br,bU,bD,i9,ew,b4,bK,Bj,wB] [201,131876660790,17670560436,3277368377712,2010,32270228034,432664447966,1569677093802,2637255929024,-76371826938,120735512592,47882704374,5766336329023,7148841766414,1447045893459,4103287284801,71650884318,2742666941214],p [J,b7,b2,q,b,d,bP,bY,D,cj,br,bU,bD,i9,ew,b4,bK,wB] [6,cC,cD,35825442159,cV,60,iB,10776524288,38300703180,70168728112,r9,cB,g0,167851777922,213398261684,48542480724,86660745447,64759996020],p [J,b7,b2,e,b,d,bP,g,D,cf,cj,br,bU,eJ,bD,ej,b4,r1] [16,l8,lj,0xeb34825764,rT,160,oh,1336828105460,15923014176,265501157468,1191646441968,-6079349408,qj,310323398259,fN,t2,lg,0xf8cd8a1dec],p [J,b7,b2,e,b,d,bP,g,bY,D,cj,br,bU,bD,ej,b4,hb,dB] [204,133844969160,17934300144,3091010518652,3326284323648,2040,228504767879,7255540897256,543974645317,2012515186220,3096028033908,-77511704952,122537535168,30417296478,1193434808858,1650444344616,177572819525,3622422420880],p [J,b7,b2,e,b,d,g,D,cf,cj,br,bU,eJ,bD,ej,b4,qJ,r1] [16,l8,lj,1205936740028,rT,160,1532566573644,11928351560,329415759324,1439315524160,-6079349408,qj,393212647541,fN,458862374588,lg,oh,1432114568372],p [J,b7,b2,f,h,b,d,g,D,cj,br,bU,bD,ej,b4,dB,Bk,Bl] [1,eu,ev,20741518417,39555366385,16305315312,10,20414364601,iF,10099944564,ik,et,cl,13978008425,5593749319,18782657902,998665654,8384259106],p [J,b7,b2,f,h,b,d,bP,g,bY,D,cj,br,bU,bD,b4,dB,Bm] [6,cC,cD,60547751570,41114261685,cV,60,iB,122486187606,25958685542,83847186942,100533050620,r9,cB,g0,48542480724,64759996020,45546483762],p [J,b7,b2,f,h,b,d,bP,g,bY,D,cj,br,bU,ej,b4,dB,qP] [3,lK,lX,45456037039,13360389429,48915945936,30,gl,61243093803,3599009410,11993340654,27927353120,-1139878014,lD,26351747349,e7,18065976138,lC],p [J,b7,b2,e,b,d,bP,bj,g,D,cf,cj,br,bU,eJ,bD,r1,g2] [24,15746466960,2109917664,547901289016,391327567488,240,5991993924,194169922896,0xf1a471cb90,23884521264,204772512452,0xebfc73e3d0,-9119024112,14416180608,223636067701,oc,635504286724,t2],p [J,b7,b2,f,b,d,bP,bi,g,D,cf,cj,br,bU,bD,dH,dB,Bn] [10,hN,hS,310323398259,hj,100,2496664135,144434575745,59709070265,9951883860,10776524288,124132229712,-3799593380,hL,1491043945,63530441205,107933326700,86687330558],p [J,b7,b2,f,h,b,d,bi,D,cf,cj,br,bU,bD,dH,dB,Bp,wC] [35,22963597650,3076963260,1468488300950,1576135181863,570686035920,350,714502761035,251549919905,ry,1388023440130,-13298576830,21023596720,iV,521520950492,2111513254610,36353005701,180365320694],p [J,b7,b2,f,h,b,d,bi,D,cf,cj,br,bU,bD,dH,dB,wC,g2] [5,o8,op,152657891177,53783713390,q8,50,102071823005,9969270200,8384259106,84036759244,jX,o2,iF,64116419870,93913289510,4993328270,36353005701],p [J,b7,b2,f,h,b,d,bi,D,cf,cj,br,bU,bD,dH,dB,Bq,wD] [35,22963597650,3076963260,1468488300950,1576135181863,570686035920,350,714502761035,251549919905,ry,1388023440130,-13298576830,21023596720,iV,521520950492,2111513254610,36353005701,180365320694],p [J,b7,b2,f,h,b,d,bi,bY,D,cj,br,bU,bD,dH,ib,dB,wD] [2,bf,bg,61809838363,15919736037,bB,20,fU,7454089177,20756226292,23920568844,il,be,bH,25646567948,5593749319,37565315804,ho],p [J,b7,b2,f,b,d,bP,bj,bi,g,D,cf,cj,br,bU,dB,qP,g2] [1,eu,ev,11061493667,16305315312,10,cl,3935159100,4453463143,15960901458,cl,719801882,9788985628,ik,et,6021992046,eR,9503717665],p [J,b7,b2,b,d,i,D,cj,br,bU,eJ,r,e0,jT,i9,ew,w8,bK] [2,bf,bg,bB,20,cu,5234522568,22693518104,il,be,1415912791,cZ,5234519568,3000,45133527538,69530964904,bH,40828726202],p [J,b7,b2,f,h,b,d,i,g,D,cj,br,bU,eJ,r,fF,ej,qX] [2,bf,bg,65591149294,24080361266,bB,20,cu,fU,26419877456,65064227880,il,be,iX,cZ,cl,56051837390,iH],p [J,b7,b2,f,h,b,d,i,g,D,cj,br,bU,eJ,r,e0,ej,wr] [2,bf,bg,20726810542,24080361266,bB,20,cu,fU,15203792768,42632058504,il,be,iX,cZ,11216084688,22403583326,cl],p [J,b7,b2,h,b,d,i,g,D,cj,br,bU,eJ,r,e0,jT,ej,ws] [4,ht,gG,79250938345,65221261248,40,fg,92020863675,30407585536,85264117008,-1519837352,gD,10807241742,eO,32795574647,5587427049,44807166652,bH],p [J,b7,b2,ce,cd,b,d,i,bY,D,cj,br,bU,eJ,r,dA,gb,bK] [12,gS,gi,80597868373,9636247434,gv,cJ,oI,79978085870,206371761696,166178017720,-4559512056,gQ,32421725226,iW,122359735653,ep,415184607825],p [J,b7,b2,f,e,b,d,i,g,bY,D,cj,br,bU,eJ,r,gc,gd] [6,cC,cD,q2,lr,cV,60,er,lZ,q1,lO,146892338140,r9,cB,28173986853,e7,e8,ep],p [J,b7,b2,f,e,cd,b,w,d,l,o,bl,g,D,i5,de,bU,Br] [3,lK,lX,51491467617,20520163722,10805879460,36885644415,12030301521,30,gl,lC,cu,24060594042,-20387336859,-22058004928,fR,lD,3891281574],p [J,f,cd,b,w,d,l,o,bl,g,bY,D,bt,i5,de,bU,y,ie] [21,378599587331,41683377906,312677452941,29734168611,210,8374186968,12524769138,67070201793,188944322016,38679477734,7284853503,13437614592,-9131522400,2659715366,12614158032,13778158590,1846177956],p [J,b7,b2,f,e,b,d,bP,i,bl,g,bY,D,bt,i5,de,bU,Bs] [6,cC,cD,23273558488,119561685294,cV,60,ep,oc,eO,148674605510,18451415832,40969627858,19149005726,45566929968,bk,cB,9032988069]]
@[reducible] def c27:List FQ.C:=[p [J,b7,b2,f,cd,b,d,l,o,bl,g,bY,f9,D,bt,qL,qM,bU] [21,13778158590,1846177956,408333755942,11949209295,282943284330,210,8374186968,12524769138,67070201793,188944322016,38679477734,29734168611,7284853503,13437614592,3812091668,7979146098,12614158032],p [b5,c,e,q,cx,b,w,d,l,o,b8,cw,g,dI,y,eI,Bt,f5] [60,dM,eU,eN,fk,ff,fl,dt,db,dR,dN,jb,hP,oC,eb,gs,gs,dS],p [b5,c,e,q,cx,b,w,d,l,o,b8,cw,g,dI,jP,eI,Bu,ga] [60,dM,eU,eN,fk,ff,fl,dt,db,dR,dN,jb,hP,oC,eb,gs,gs,dS],p [b5,c,e,q,cx,b,w,d,l,o,b8,cw,g,dI,jP,eI,Bv,ga] [60,dM,eU,eN,fk,ff,fl,dt,db,dR,dN,jb,hP,oC,eb,gs,gs,dS],p [b5,c,t,b,w,d,l,o,cK,b8,eh,g,bZ,hY,wE,bX,eI,tS] [6,dL,56595410145,191752344063,17838017151,dD,e9,iZ,5989778616,27602474928,8488887099,82228954812,12688017137,4032207554,hO,14010189894,hO,j7],p [b5,ce,e,cx,b,w,d,l,o,b8,eA,g,dI,y,wE,jG,Bw,eI] [60,eN,eU,fk,ff,fl,dt,db,dR,dN,dM,qh,oC,26049461679,42956725641,o4,dS,gs]]
@[reducible] def c28:List FQ.C:=[p [b3,c,f,h,e,cd,w,d,l,o,bl,bq,dI,bZ,y,jR,eK,Bx,g6] [3,eL,q4,lT,oQ,lF,gk,eM,iE,es,lu,3684618894,fW,l5,hA,gO,gU,gU,gF],p [b3,c,f,h,e,cd,w,d,l,o,bl,bq,dI,bZ,fz,bV,eK,By,eB] [3,eL,q4,lT,oQ,lF,gk,eM,iE,es,lu,3684618894,fW,l5,hA,gO,gU,gU,gF],p [b3,c,f,h,e,cd,w,d,l,o,bl,bq,dI,bZ,fz,wo,eK,Bz,eB] [3,eL,q4,lT,oQ,lF,gk,eM,iE,es,lu,3684618894,fW,l5,hA,gO,gU,gU,gF],p [b3,c,f,h,t,b,w,d,l,o,bl,eh,g,bZ,wG,BA,b1,eK,tV] [2,d5,3552466990,4296617226,2151375931,211858539,561219163,dl,ck,fM,898257256,277247389,1726155598,414652123,gw,gL,457935388,224564314,gz],p [b3,f,h,e,cd,w,d,l,o,bl,cO,dI,bZ,y,jR,wG,fw,BB,eK] [3,q4,lT,oQ,lF,gk,eM,iE,es,lu,eL,fW,l5,127471914,gO,203098008,123684618894,gF,gU],p [b3,c,b6,e,b9,w,d,l,o,bl,BC,r2,bq,g,jK,D,cN,y,cG] [12,bG,cq,89129312648,17893141792,22531608004,bm,dk,dK,cE,14515070548,14515070548,28500507880,hy,34405080760,-21013603640,9582146513,co,cp],p [b3,c,b6,f,h,b,d,bP,BD,g,D,b1,bC,y,bD,cX,cH,b4,BE] [4,M,bw,25781556044,23065138580,bJ,N,dC,iq,gp,11866797412,28242494624,r7,bu,ed,bv,27629433180,iY,iq],p [b3,c,b6,h,b,d,r2,g,D,b1,bC,y,bD,cX,cH,b4,dp,wH,wv] [8,o5,16737464,72069254712,3092310808,o6,2692625612,26111591992,-77912292,8861975016,3541109669,881519792,522942664,906918280,2382388320,7767639544,39571898540,2692625612,1313365952],p [b3,c,b6,f,h,b,d,bP,r2,g,b1,bC,y,cX,cH,b4,dp,wH,ww] [2,d5,gL,1607784138,7689196064,773077702,dl,ck,ck,6527897998,2254449900,357465235,gw,gz,2726323882,cz,3598184594,ck,fM],p [J,c,f,e,cd,b,w,d,l,o,bl,cQ,g,bZ,y,ie,eK,BF,i6] [4,iC,oJ,oe,ll,oN,oG,40,hi,fN,lf,28397448336,om,l6,ht,gG,ea,ea,gD],p [J,c,f,e,cd,b,w,d,l,o,bl,cQ,g,bZ,jU,bV,eK,BG,f8] [4,iC,oJ,oe,ll,oN,oG,40,hi,fN,lf,28397448336,om,l6,ht,gG,ea,ea,gD],p [J,c,f,e,cd,b,w,d,l,o,bl,cQ,g,bZ,jU,wx,eK,BH,f8] [4,iC,oJ,oe,ll,oN,oG,40,hi,fN,lf,28397448336,om,l6,ht,gG,ea,ea,gD],p [J,c,f,e,t,cd,b,w,d,l,o,eh,g,bZ,wI,BI,cc,eK,wg] [2,bk,27197241945,4236967751,3150925431,5952128208,hx,hu,20,bH,cn,cu,23170799161,2641898866,bf,bg,1080135228,1488032052,be],p [J,f,e,cd,b,w,d,l,o,bl,eG,g,bZ,y,ie,wI,jO,BJ,eK] [4,oJ,oe,ll,oN,oG,40,hi,fN,lf,iC,om,l6,634025743,gG,1990385417,29917285688,gD,ea]]
@[reducible] def c29:List FQ.C:=[p [V,c,b,d,bL,b8,bQ,U,b1,bC,y,bM,ba,eD,qY,f6,bK] [1284,725120971356,9352480300008,12840,30947849268,4213917792828,0xe76e5e74774,46548221844132,40405356865204,-7473194655735,0xf717bf5884,603942715920,1113199393764,44634487652312,1470732360900,45845045024804,28380323864328],p [V,c,e,b,d,bL,g,U,b1,bC,y,bM,ba,b4,hb,qZ,dp] [1624,917131197416,1208661247276,0xac226f8d5f0,16240,4011903587212,42433776863492,9953776668612,33724476348080,8873304298439,1342273106776,1188374616280,1407971818904,8023807174424,4397270198924,3558216122040,0x6f043ccdb764],p [b5,c,b,d,bL,g,U,bX,d6,y,bM,d7,bK,b4,wi,BK,ew] [332,0xc13fdaec000,0xa8c36eed33c,0xc13fdaeccf8,185989292968,4532963650360,7312735555968,18455375511436,-1122310276207,381834236504,25681321576,383761253480,8747035353640,4837955736396,213339362424,6998339655120,18889335185548]]
@[reducible] def c30:List FQ.C:=[p [J,b7,b2,e,b,d,bP,I,g,D,cf,cj,br,bU,bD,hb,qZ,dB] [1421,932322064590,124924708356,30611812920549,23169853058352,14210,3044623482813,721355566681,59620625018570,0x949e1def5ef,6810602532307,56353751669278,-539922219298,853558026832,1433660653066,3911630817711,4887133233926,85727438137166]]
end _F549_0
private theorem _k0:FQ.allOk 1 _F549_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F549_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F549_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F549_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F549_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F549_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F549_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F549_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 10 _F549_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F549_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 12 _F549_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 14 _F549_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F549_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F549_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F549_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _F549_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F549_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F549_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F549_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F549_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F549_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F549_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F549_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F549_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F549_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F549_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F549_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F549_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 18 _F549_0.c28=true:=by decide +kernel
private theorem _k29:W.ok 16 _F549_0.c29=true:=by decide +kernel
private theorem _k30:W.ok 17 _F549_0.c30=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x259a0r0:MixRules62 .psi 256 ⟨2993590707,2607051856,-3263948999,561219163,2078092411,-2639311174,-453459138,0,40000000000,5278622468,65367833,97300588,-1127224950,40000000010,110189974,2092183,0⟩ 113364785:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W1:=h.q.hX;have W2:=h.oddLimit;have W3:=h.limit;have W4:=h.cz;have W5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·have mixZ:=rootZero73 (by decide) m2 mix (by decide)
   obtain ⟨m1,m9,u4,u0⟩:=mixZ
   exact FQ.g17 _k23 0 T6 T8 T4 W5 W4 T1 O8 W2 un yn ezr erz m2 u2 k6 u0
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 0 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k16 0 T6 T7 W1 T4 T5 W5 W4 T0 re av ezr erz hz.hw m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨m3,u6⟩:=mixZ
      exact FQ.g16 _k16 1 T6 T7 W1 T4 W5 W4 re ez ezr erz az hz.hw m2 m1 m6 u6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k16 2 T6 T7 W1 T3 T4 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g16 _k16 3 T6 T7 W1 T2 T4 T9 W5 W4 ut erz m2 m0 u3 u1 m6 m3
     ·exact FQ.g16 _k16 4 T6 T7 W1 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m3
     ·exact FQ.g16 _k16 5 T6 T7 W1 T4 T5 T9 W5 W4 W3 O8 un ezr erz m2 m6 m3
     ·exact FQ.g16 _k16 6 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u3 m6 m3
     ·exact FQ.g16 _k16 7 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g16 _k16 8 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero66 with m3|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·rcases h.zero67plus with m8|m8|m8|m8|⟨m8,k9⟩|m8|m8|m8
      ·exact False.elim (FQ.f1 _k0 1 m0 m8)
      ·exact False.elim (FQ.f3 _k2 0 m5 m8)
      ·rcases h.zero67 with u5|u5|u5|⟨u5,Q2⟩|u5|u5|u5
       ·exact False.elim (FQ.f1 _k0 1 m0 u5)
       ·exact False.elim (FQ.f3 _k2 0 m5 u5)
       ·exact FQ.g16 _k16 9 T6 T7 W1 T2 T9 W5 W4 ut erz hz.hw m2 m0 u1 m6 m8 u5
       ·exact FQ.g16 _k16 10 T6 T7 W1 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8 Q2
       ·exact FQ.g16 _k16 11 T6 T7 W1 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8 u5
       ·exact FQ.g16 _k16 12 T6 T7 W1 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8 u5
       ·exact FQ.g16 _k16 13 T6 T7 W1 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8 u5
      ·exact FQ.g16 _k16 14 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
      ·exact FQ.g16 _k16 15 T6 T7 W1 T5 T9 W5 W4 W3 O8 un ezr erz m2 m6 m3 m8
      ·exact FQ.g16 _k16 16 T6 T7 W1 T5 T9 W5 W4 ut erz hz.hw m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 7 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
      ·exact FQ.g16 _k16 8 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·exact FQ.g16 _k16 17 T6 T7 W1 T3 T8 T4 W5 W4 O8 un ezr erz m2 u1 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k16 18 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k16 19 T6 T7 W1 T2 T4 T9 W5 W4 ut erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 20 T6 T7 W1 T2 T9 W5 W4 W3 ut ez erz hz.hw m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g16 _k16 21 T6 T7 W1 T9 W5 W4 re ut ezr erz m2 m0 m6 m3 u6 m8
      ·exact FQ.g16 _k16 22 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr hz.hw m2 m6 m8
     ·exact FQ.g16 _k16 23 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k16 24 T6 T7 W1 T9 W5 W4 re ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 7 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k16 25 T6 T7 W1 T9 W5 W4 re ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 26 T6 T7 W1 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m8
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k16 27 T6 T7 W1 T2 T4 T9 W5 W4 ut erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 28 T6 T7 W1 T2 T4 W5 W4 W3 ut ez ezr erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g16 _k16 29 T6 T7 W1 T4 T9 W5 W4 O8 un ezr hz.hw m2 u1 m6 u6 m8
      ·exact FQ.g16 _k16 22 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr hz.hw m2 m6 m8
     ·exact FQ.g16 _k16 30 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k16 31 T6 T7 W1 T9 W5 W4 re ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k17 0 T6 T7 W1 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k17 1 T6 T7 W1 T9 W5 W4 re ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g16 _k16 26 T6 T7 W1 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m8
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 1 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 2 T6 T7 W1 T4 T5 W5 W4 T0 re av ezr erz hz.hw m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_2 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g16 _k17 3 T6 T7 W1 T4 W5 W4 re ez ezr erz az hz.hw m2 m1 m6 u6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 4 T6 T7 W1 T3 T4 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 5 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g17 _k23 1 T6 T7 W1 T4 W5 W4 W3 O8 W2 un ay ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 6 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 7 T6 T7 W1 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 8 T6 T7 W1 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 2 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 9 T6 T7 W1 T2 T4 T5 T9 W5 W4 T0 av ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_3 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g16 _k17 10 T6 T7 W1 T2 T4 T5 T9 W5 W4 av ezr erz m2 m1 m6 u6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 11 T6 T7 W1 T3 T4 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 12 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g17 _k23 2 T6 T7 W1 T4 W5 W4 W3 O8 W2 un ay ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 13 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 14 T6 T7 W1 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k17 15 T6 T7 W1 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·have mixZ:=pickZero73_4 (by decide) m2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨m1,m9,u4⟩|⟨m1,m9,u4⟩|⟨m1,m9⟩
   ·exact FQ.g15 _k12 0 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g15 _k12 1 T6 T7 W1 T8 W5 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g15 _k12 2 T6 T7 W1 T8 W5 W4 T1 ut uv uk ez kz kwz m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g17 _k23 3 T7 W1 T8 h.q.hv.2 W5 W4 T1 O8 T0 uv av uk cm hg ie m1 m5
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g17 _k23 4 T7 W1 T2 T8 T4 W0 h.b0 W7 W4 T1 O8 av cm hg m2 m1 m5
  ·rcases hf with m1|m1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g16 _k17 16 T7 T2 T8 W5 W7 W4 T1 ut uv cm hg ie m2 m1 m0 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 2 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 17 T7 W1 T2 T8 W5 W7 W4 T1 ut uv ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 18 T7 W1 T2 T8 W5 W7 W4 T1 ut uv ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 19 T7 W1 T2 T8 W5 W7 W4 T1 ut uv ie m2 m1 m4 m6 k1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g17 _k23 5 T7 T2 T8 T4 W0 h.b0 W7 W4 T1 O8 av cm hg m2 m1 m0 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 2 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k23 6 T7 W1 T2 T8 T4 W0 h.b0 W7 W4 T1 O8 av m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k23 7 T7 W1 T2 T8 T4 W0 h.b0 W7 W4 T1 O8 av m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k23 8 T7 W1 T2 T8 T4 W0 h.b0 W7 W4 T1 O8 av m2 m1 m4 m6 k1
  ·rcases id hp with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f3 _k2 1 m2 m1)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.g16 _k17 20 W1 T2 T8 W5 W7 W4 T1 ut uv cm hg ie gr m1 m9 u3
    ·exact False.elim (FQ.f3 _k2 2 m1 m0)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact False.elim (FQ.f3 _k2 3 m1 m0)
    ·exact FQ.g17 _k23 9 T7 W1 T2 T8 W5 W4 T0 ut uv av cm hg ie gr hw m1 m5
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g17 _k23 10 T7 W1 T2 T8 W5 W4 T0 ut uv av cm hg ie gr hw m2 m9
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g17 _k23 11 T7 W1 T2 T8 W5 W4 T0 ut uv av cm hg ie gr hw m2 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T6:=h.q.hc;have T8:=h.q.hi;have W4:=h.cz;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m7|m7
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) m7 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6⟩:=mixCell
     exact FQ.g18 _k28 0 T6 T2 T8 T4 h.q.ha W7 W4 T1 O8 av hg hk hs hL hX m1 m4 m6
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.g17 _k23 12 T6 T2 T8 h.bi W7 W4 T1 ut uv hg ie hs hL hX m1 m3 u6
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g18 _k28 1 T6 T2 T8 T4 h.q.ha W7 W4 T1 O8 av hg hk hs wax1 wax2 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g17 _k23 13 T6 T2 T8 h.bi W7 W4 T1 ut uv hg ie hs wax1 wax2 m1 m3 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g18 _k28 2 T6 T2 T8 T4 h.q.ha W7 W4 T1 O8 av hg hk hs wax1 wax2 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g17 _k23 14 T6 T2 T8 h.bi W7 W4 T1 ut uv ie hs m7 wax1 wax2 m1 m0 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g18 _k28 3 T6 T2 T8 h.q.hr h.bi W7 W4 T1 O8 av ur ie hs lmu xmu m7 m1 u9
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g16 _k17 21 T6 T2 T8 h.bi W7 W4 T1 O8 un ur hs rv m7 wax0 wax1 u9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m1|m1
   ·exact FQ.g18 _k28 4 T2 T8 T4 h.q.ha W7 W4 T1 O8 av cm hk hs hL hX lmu2 m7 y2 m1
   ·exact FQ.g17 _k23 15 T2 T8 h.bi W7 W4 T1 ut ur cm ie hk rv lmu2 xmu2 m7 y2 m1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W5:=h.bi;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·have paired:=mainBands73 (by decide) (one m7) (mainY m7) (mainY m7)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k6 3 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 4 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    exact FQ.g18 _k28 5 T6 W1 T4 W6 W7 W4 T1 O8 av yn ya hg ie hw high.eq wax0 wax1 u4
   ·obtain ⟨m1,m9⟩:=mixCell
    rcases step53 r (230) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (114) with m4|m4
     ·exact False.elim (FQ.f9 _k7 0 T3 T4 T5 W0 W6 W7 hg high.eq wax0 m4)
     ·exact False.elim (FQ.f9 _k7 1 T4 W0 W6 W7 hg ie high.eq wax0 m0 m4)
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with m3|m3
      ·rcases h.vCases with m8|⟨m8,k9,p6,Q3,F0,G1⟩
       ·exact FQ.g17 _k23 16 T6 T7 W1 T8 W6 W4 T1 O8 la high.eq m7 wax0 m9 m0 m4 m3 m8
       ·exact False.elim (FQ.f6 _k4 0 T3 hg high.eq wax0 m3 k9 Q3)
      ·rcases step53 k (141) with m8|m8
       ·exact FQ.g16 _k17 22 T6 T7 W1 T4 W6 W7 W4 T1 O8 ie m7 wax0 m9 m4 m3 m8
       ·exact FQ.g16 _k17 23 T6 T7 W1 T8 T4 W5 W4 T1 O8 ie m7 wax0 m9 m4 m3 m8
     ·rcases step53 k (141) with m3|m3
      ·rcases step53 e (0) with m8|m8
       ·exact False.elim (FQ.f9 _k7 2 T4 W6 W7 hg ie high.eq wax0 u9 m3 m8)
       ·exact FQ.g17 _k23 17 T6 T7 W1 T4 W6 W7 W4 T1 um hg high.eq wax0 m9 m6 u9 m3 m8
      ·rcases h.fix with m8|⟨m8,k9,p6⟩
       ·exact False.elim (FQ.f1 _k0 0 m6 m8)
       ·rcases h.cash67 with u5|⟨u5,Q2⟩
        ·exact False.elim (FQ.f1 _k0 0 m6 u5)
        ·rcases step53 r (232) with u7|u7
         ·exact False.elim (FQ.f5 _k3 0 hg high.eq wax0 u9 m3 u7)
         ·exact FQ.g17 _k23 18 T6 T7 W1 T2 T8 W5 W4 T1 um high.eq m7 wax0 m9 m3 k9 Q2 u7
   ·obtain ⟨m1,m9,u4,u0⟩:=mixCell
    exact FQ.g17 _k23 19 T6 T2 T8 T4 W6 W7 W4 T1 O8 av hg la high.eq wax0 wax1 wax2 u0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with m0|m0
    ·exact FQ.g17 _k23 20 T6 T7 T4 W6 W7 W4 T1 O8 un av hg ie high.eq wax0 wax1 u4 m0
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m8|m8
       ·exact False.elim (FQ.f2 _k1 3 m4 m3 m8)
       ·exact FQ.g16 _k17 24 T6 T7 T2 T8 W5 W7 W4 T1 ie m7 wax0 wax1 u4 m0 m4 m8
      ·exact FQ.g17 _k23 21 T6 T7 T2 T8 W5 W4 T1 O8 ie high.eq m7 wax0 wax1 u4 m0 m4 m3
      ·exact FQ.g17 _k23 22 T6 T7 T2 T8 W6 W7 W4 T1 O8 hg ie high.eq wax0 wax1 u4 m4 u6
      ·exact FQ.g17 _k23 23 T6 T7 T3 T4 T5 W6 W7 W4 O8 T0 hg high.eq wax0 wax1 u4 m4 k1
     ·exact FQ.g17 _k23 24 T6 T7 T2 T8 W6 W7 W4 T1 um uv hg high.eq wax0 wax1 u4 m6 u9
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·rcases h.cash67 with m0|⟨m0,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m0)
     ·obtain ⟨m4,m6,u9,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with m3|m3
      ·rcases splitGap53 h.modT (by decide) (87) with m8|m8
       ·rcases step53 r (170) with u5|u5
        ·exact False.elim (FQ.f6 _k4 1 T4 T5 W0 hg ie lm u5)
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·exact FQ.g17 _k23 25 T6 W1 W5 W4 T0 av lm high.eq m7 wax0 wax1 m5 u9 m3 m8 u5 u7
         ·exact False.elim (FQ.f1 _k0 0 m1 Q5)
       ·rcases step53 r (170) with u5|u5
        ·exact False.elim (FQ.f6 _k4 1 T4 T5 W0 hg ie lm u5)
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·rcases h.uCases with u8|⟨u8,G6,G2,G7,G3⟩
          ·exact FQ.g17 _k23 26 T6 W1 T5 W5 W4 T0 lm high.eq m7 wax0 wax1 m5 u9 m3 u5 u7 u8
          ·exact False.elim (FQ.f6 _k4 2 T3 T4 T5 hg lm m3 G2)
         ·exact False.elim (FQ.f2 _k1 4 un m8 Q5)
      ·rcases h.uCases with m8|⟨m8,k9,p6,Q3,F0⟩
       ·rcases step53 p (304) with u5|u5
        ·rcases step53 T (340) with u7|u7
         ·rcases step53 k (213) with u8|u8
          ·exact False.elim (FQ.f11 _k9 0 T4 un ie lm high.eq high.w5 m7 wax0 m5 u5 u7 u8)
          ·exact FQ.g17 _k23 27 T6 W1 T4 W5 W4 T0 ie high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8
         ·rcases step53 k (213) with u8|u8
          ·exact FQ.g17 _k23 28 T6 W1 T4 W5 W4 T0 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u8
          ·exact FQ.g17 _k23 29 T6 W1 T4 W5 W4 T0 ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u5 u8
        ·rcases step53 k (213) with u7|u7
         ·exact FQ.g17 _k23 30 T6 W1 T4 W5 W4 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u5 u7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u8|u8
          ·exact FQ.g18 _k28 6 T6 W1 T2 T8 W5 W4 T0 ay ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u8
          ·rcases step53 T (347) with k2|k2
           ·exact FQ.g18 _k28 7 T6 W1 T8 W5 W4 ya ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u7 u8 k2
           ·exact FQ.g18 _k28 8 T6 W1 T2 T8 W5 W4 T0 ya ie m7 wax0 wax1 u9 m3 m8 u7 u8 k2
       ·rcases step53 k (213) with u5|u5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u7|u7
         ·exact False.elim (FQ.f9 _k7 3 T4 ay ie lm high.eq m7 wax0 m3 u5 u7)
         ·rcases step53 r (172) with u8|u8
          ·exact False.elim (FQ.f7 _k5 0 T4 ya hg ie lm m3 u7 u8)
          ·exact FQ.g17 _k23 31 T6 W1 T4 W5 W4 T0 um ie high.eq high.w5 m7 wax0 wax1 m5 u9 u5 u8
        ·rcases step53 r (172) with u7|u7
         ·exact False.elim (FQ.f5 _k3 1 hg high.eq wax0 p6 u5 u7)
         ·rcases splitGap53 h.q.hp (by decide) (86) with u8|u8
          ·exact FQ.g17 _k24 0 T6 W1 T8 W5 W4 T0 uv high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8
          ·exact FQ.g17 _k24 1 T6 W1 T2 T8 W5 W4 T0 uv high.eq m7 wax0 wax1 m5 u9 m8 u5 u8
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with m4|m4
     ·rcases step53 r (170) with m3|m3
      ·exact False.elim (FQ.f7 _k5 1 T4 T5 W0 hg lm high.eq m9 m3)
      ·exact FQ.g17 _k24 2 T6 W1 T5 W5 W4 ut high.eq high.w2 m7 wax0 wax1 m1 u4 u0 u3 m4 m3
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·exact False.elim (FQ.f1 _k0 1 m1 m3)
      ·exact FQ.g17 _k24 3 T6 W1 T2 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 u0 u3 m4 m3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m8|m8
       ·exact False.elim (FQ.f2 _k1 5 ay u6 m8)
       ·rcases step53 p (829) with u5|u5
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·exact FQ.g17 _k24 4 T6 W1 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u3 m4 k4 u5 u7
         ·exact False.elim (FQ.f1 _k0 3 u6 n6)
        ·exact FQ.g17 _k24 5 T6 W1 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u3 m4 u6 u5
      ·exact FQ.g17 _k24 6 T6 W1 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u4 u3 m4 k4
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases step53 k (213) with m3|m3
      ·exact False.elim (FQ.f8 _k6 5 T3 lm high.eq m7 wax0 m9 m4 m3)
      ·exact FQ.g17 _k24 7 T6 W1 T8 W5 W4 ut hg high.eq wax0 wax1 m1 m9 u4 u0 u3 m4 m3
     ·exact False.elim (FQ.f6 _k4 3 T3 T8 high.w2 u4 m4 m6)
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g17 _k24 8 T6 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g17 _k24 8 T6 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g17 _k24 9 T6 T7 W1 T2 T8 W5 W4 T0 av ie lm high.eq high.w2 m7 wax0 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 10 T6 T7 W1 T2 T4 W5 W4 ut ie high.eq high.w2 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 11 T6 T7 W1 T8 W5 W4 ut ie lm high.w2 high.w5 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 12 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 12 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g17 _k24 13 T6 T7 W1 T2 T8 W5 W4 T0 av ie lm high.eq high.w2 m7 ge8 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 14 T6 T7 W1 T2 T4 W5 W4 ut ie high.eq high.w2 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 15 T6 T7 W1 T8 W5 W4 ut ie lm high.w2 high.w5 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 16 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k24 16 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k24 17 T7 W1 T2 T8 T4 W5 W7 W4 T1 O8 av la high.eq high.w2 m7 k0 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k24 18 T7 W1 T2 T8 T4 W5 W7 W4 T1 O8 av la high.eq high.w2 m7 k0 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k24 19 T7 W1 T2 T8 T4 W5 W7 W4 T1 O8 av la high.eq high.w2 m7 k0 y2
theorem payDrop72x267a0r0:MixRules62 .psi 256 ⟨22612220772,15328357610,-25384923409,4273743919,15726256481,-20000000000,-3467910830,0,564735959,40000000120,494463057,736011295,-8507957519,10,826522849,0,0⟩ 866977721:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W3:=h.limit;have W4:=h.cz;have W5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·have mixZ:=rootZero73 (by decide) m2 mix (by decide)
   obtain ⟨m1,m9,u4,u0⟩:=mixZ
   exact FQ.g14 _k11 0 T6 T8 h.q.hs W5 W4 T1 O8 un ue ezr erz m2 u2 u0
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 0 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g15 _k12 3 T6 T7 T2 T4 T5 T9 W5 W4 T0 av ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨m3,u6⟩:=mixZ
      exact FQ.g15 _k12 4 T6 T7 T2 T4 T9 W5 W4 ez ezr erz az m2 m1 m6 u6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g15 _k12 5 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g15 _k12 6 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·exact FQ.g15 _k12 7 T6 T7 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m3
     ·exact FQ.g15 _k12 8 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 u6
     ·exact FQ.g15 _k12 9 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u3 m6 m3
     ·exact FQ.g15 _k12 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k12 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g15 _k12 12 T6 T7 T8 T4 T9 W5 W4 O8 un ezr erz m2 u1 m6 m3
     ·exact FQ.g15 _k12 7 T6 T7 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m3
     ·exact FQ.g15 _k12 8 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 u6
     ·exact FQ.g15 _k12 13 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u1 m6 m3
     ·exact FQ.g15 _k12 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k12 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g15 _k12 14 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 15 T6 T7 T2 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g15 _k12 7 T6 T7 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g15 _k12 16 T6 T7 T2 T9 W5 W4 O8 un ezr erz m2 m6 m3 u6 m8
      ·exact FQ.g15 _k12 17 T6 T7 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8 k9
     ·exact FQ.g15 _k12 18 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 19 T6 T7 T9 W5 W4 O8 re un ezr erz m2 u1 m6 m3 m8
      ·exact FQ.g15 _k12 20 T6 T7 T4 T5 T9 W5 W4 W3 ut erz hz.hw m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 21 T6 T7 T9 W5 W4 O8 re un ezr erz m2 u1 m6 m3 m8
      ·exact FQ.g15 _k12 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 22 T6 T7 T2 T9 W5 W4 ut ezr erz m2 m0 u1 m6 m3 m8
      ·exact FQ.g15 _k12 7 T6 T7 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g15 _k12 23 T6 T7 T9 W5 W4 O8 re un ezr erz m2 u1 m6 u6 m8
      ·exact FQ.g15 _k12 8 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 k9
     ·exact FQ.g15 _k12 24 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 25 T6 T7 T9 W5 W4 O8 re un ezr erz m2 u1 m6 m3 m8
      ·exact FQ.g15 _k12 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k12 26 T6 T7 T9 W5 W4 O8 re un ezr erz m2 u1 m6 m3 m8
      ·exact FQ.g15 _k12 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 1 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k12 27 T6 T7 T2 T4 T9 W5 W4 T0 av ez ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_2 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g15 _k12 28 T6 T7 T2 T4 T9 W5 W4 ez ezr erz az m2 m1 m6 u6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k12 29 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k12 30 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k12 31 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 0 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 1 T6 T7 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 2 T6 T7 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 2 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 3 T6 T7 T2 T4 T9 h.q.ha W5 W4 T0 ez ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_3 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g15 _k13 4 T6 T7 T2 T4 T9 W5 W4 ez ezr erz az m2 m1 m6 u6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 5 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 6 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 7 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 8 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 9 T6 T7 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k13 10 T6 T7 T3 T8 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·have mixZ:=pickZero73_4 (by decide) m2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨m1,m9,u4⟩|⟨m1,m9,u4⟩|⟨m1,m9⟩
   ·exact FQ.g14 _k11 1 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m2 u4
   ·exact FQ.g14 _k11 2 T6 T7 T8 W5 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g14 _k11 3 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T7:=h.q.hL;have T8:=h.q.hi;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g16 _k17 25 T7 T8 h.q.hv.2 W5 W4 T1 O8 T0 uv av uk cm hg ie m1 m5
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g16 _k17 26 T7 T2 T8 T4 W5 W7 W4 T1 O8 un av cm hg m2 m1 m5
  ·rcases hf with m1|m1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g15 _k13 11 T7 T2 T8 W5 W7 W4 T1 um ut cm hg ie m2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 2 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k13 12 T7 T2 T8 W5 W7 W4 T1 um ut ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k13 13 T7 T2 T8 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k13 14 T7 T2 T8 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g16 _k17 27 T7 T2 T8 T4 h.q.ha W5 W7 W4 T1 O8 av cm hg m2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 2 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 28 T7 T2 T8 T4 h.q.ha W5 W7 W4 T1 O8 av m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 29 T7 T2 T8 T4 h.q.ha W5 W7 W4 T1 O8 av m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k17 30 T7 T2 T8 T4 h.q.ha W5 W7 W4 T1 O8 av m2 m1 m4 m6 k1
  ·rcases id hp with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f3 _k2 1 m2 m1)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.g15 _k13 15 T2 T8 W5 W7 W4 T1 um ut cm hg ie gr m1 m9 u3
    ·exact False.elim (FQ.f3 _k2 2 m1 m0)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact False.elim (FQ.f3 _k2 3 m1 m0)
    ·exact FQ.g16 _k17 31 T7 T8 W5 W4 T0 um ut uv av cm hg ie gr hw m1 m5
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g16 _k18 0 T7 T8 W5 W4 T0 um ut uv av cm hg ie gr hw m2 m9
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g16 _k18 1 T7 T8 W5 W4 T0 um ut uv av cm hg ie gr hw m2 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T6:=h.q.hc;have T8:=h.q.hi;have W0:=h.q.ha;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m7|m7
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) m7 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6⟩:=mixCell
     exact FQ.g17 _k24 20 T6 T2 T8 T4 W0 W5 W7 W4 T1 O8 av hg hs hL m1 m4 m6
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.g16 _k18 2 T6 T2 T8 W5 W7 W4 T1 um ut hg ie hs hL m1 m3 u6
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g17 _k24 21 T6 T2 T8 T4 W0 W5 W7 W4 T1 O8 av hg hs wax1 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g16 _k18 3 T6 T2 T8 W5 W7 W4 T1 um ut hg ie hs wax1 m1 m3 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g17 _k24 22 T6 T2 T8 T4 W0 W5 W7 W4 T1 O8 av hg hs wax1 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g16 _k18 4 T6 T2 T8 W5 W7 W4 T1 um ut ie hs m7 wax1 m1 m0 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g17 _k24 23 T6 T2 T8 W0 W5 W7 W4 T1 O8 un ur ie hs lmu m7 m1 u9
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g15 _k13 16 T6 T2 T8 W5 W7 W4 T1 O8 un ur ie hs m7 wax0 u9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m1|m1
   ·exact FQ.g17 _k24 24 T2 T8 T4 W0 W5 W7 W4 T1 O8 av cm hs hL lmu2 m7 y2 m1
   ·exact FQ.g16 _k18 5 T2 T8 W5 W7 W4 T1 O8 ur cm ie hs rv lmu2 m7 y2 m1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W4:=h.cz;have W5:=h.bi;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·have paired:=mainBands73 (by decide) (one m7) (mainY m7) (mainY m7)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k6 3 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 4 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    exact FQ.g16 _k18 6 T6 T4 W6 W7 W4 T1 O8 av hg ie la hw high.eq wax0 wax1 u4
   ·obtain ⟨m1,m9⟩:=mixCell
    rcases step53 r (230) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (114) with m4|m4
     ·exact False.elim (FQ.f9 _k7 0 T3 T4 T5 W0 W6 W7 hg high.eq wax0 m4)
     ·exact False.elim (FQ.f9 _k7 1 T4 W0 W6 W7 hg ie high.eq wax0 m0 m4)
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with m3|m3
      ·rcases h.vCases with m8|⟨m8,k9,p6,Q3,F0,G1⟩
       ·exact FQ.g16 _k18 7 T6 T7 T8 W6 W4 T1 O8 la high.eq m7 wax0 m9 m0 m4 m3 m8
       ·exact False.elim (FQ.f6 _k4 0 T3 hg high.eq wax0 m3 k9 Q3)
      ·rcases step53 k (141) with m8|m8
       ·exact FQ.g15 _k13 17 T6 T7 T4 W6 W7 W4 T1 O8 ie m7 wax0 m9 m4 m3 m8
       ·exact FQ.g15 _k13 18 T6 T7 T8 T4 W5 W4 T1 O8 ie m7 wax0 m9 m4 m3 m8
     ·rcases step53 k (141) with m3|m3
      ·rcases step53 e (0) with m8|m8
       ·exact False.elim (FQ.f9 _k7 2 T4 W6 W7 hg ie high.eq wax0 u9 m3 m8)
       ·exact FQ.g16 _k18 8 T6 T7 T4 W6 W7 W4 T1 um hg high.eq wax0 m9 m6 u9 m3 m8
      ·rcases h.fix with m8|⟨m8,k9,p6⟩
       ·exact False.elim (FQ.f1 _k0 0 m6 m8)
       ·rcases h.cash67 with u5|⟨u5,Q2⟩
        ·exact False.elim (FQ.f1 _k0 0 m6 u5)
        ·rcases step53 r (232) with u7|u7
         ·exact False.elim (FQ.f5 _k3 0 hg high.eq wax0 u9 m3 u7)
         ·exact FQ.g16 _k18 9 T6 T7 T2 T8 W5 W4 T1 um high.eq m7 wax0 m9 m3 k9 Q2 u7
   ·obtain ⟨m1,m9,u4,u0⟩:=mixCell
    exact FQ.g16 _k18 10 T6 T2 T8 T4 W6 W7 W4 T1 O8 av hg la high.eq wax0 wax1 u0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with m0|m0
    ·exact FQ.g16 _k18 11 T6 T7 T4 W6 W7 W4 T1 O8 un av hg ie high.eq wax0 u4 m0
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m8|m8
       ·exact False.elim (FQ.f2 _k1 3 m4 m3 m8)
       ·exact FQ.g15 _k13 19 T6 T7 T2 T8 W5 W7 W4 T1 ie m7 wax0 u4 m0 m4 m8
      ·exact FQ.g16 _k18 12 T6 T7 T2 T8 W5 W4 T1 O8 ie high.eq m7 wax0 u4 m0 m4 m3
      ·exact FQ.g16 _k18 13 T6 T7 T2 T8 W5 W7 W4 T1 O8 hg ie high.eq wax0 u4 m4 u6
      ·exact FQ.g16 _k18 14 T6 T7 T3 T4 W6 W7 W4 O8 T0 hg ie high.eq wax0 u4 m4 k1
     ·exact FQ.g16 _k18 15 T6 T7 T2 T8 W5 W7 W4 T1 um uv hg high.eq wax0 u4 m6 u9
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·rcases h.cash67 with m0|⟨m0,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m0)
     ·obtain ⟨m4,m6,u9,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with m3|m3
      ·rcases splitGap53 h.modT (by decide) (87) with m8|m8
       ·rcases step53 r (170) with u5|u5
        ·exact False.elim (FQ.f6 _k4 1 T4 T5 W0 hg ie lm u5)
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·exact W.g16 _k29 0 T6 W5 W4 T0 av lm high.eq m7 wax0 wax1 m5 u9 m3 m8 u5 u7
         ·exact False.elim (FQ.f1 _k0 0 m1 Q5)
       ·rcases step53 r (170) with u5|u5
        ·exact False.elim (FQ.f6 _k4 1 T4 T5 W0 hg ie lm u5)
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·rcases h.uCases with u8|⟨u8,G6,G2,G7,G3⟩
          ·rcases step53 T (355) with k2|k2
           ·rcases splitGap53 h.modT (by decide) (88) with k3|k3
            ·rcases step53 p (286) with k5|k5
             ·exact FQ.g16 _k18 16 T6 W5 W4 lm high.eq m7 wax0 wax1 m5 u9 m3 u5 u7 u8 k3 k5
             ·exact FQ.g16 _k18 17 T6 W5 W4 T0 lm high.eq m7 wax0 wax1 u9 m3 m8 u5 u7 u8 k5
            ·exact False.elim (FQ.f2 _k1 6 un k2 k3)
           ·rcases step53 k (212) with k3|k3
            ·exact False.elim (FQ.f8 _k6 6 T4 T5 ie lm high.eq m7 wax0 k3)
            ·exact FQ.g16 _k18 18 T6 W5 W4 T0 lm high.eq m7 wax0 wax1 u9 m3 u5 u7 u8 k2 k3
          ·exact False.elim (FQ.f6 _k4 2 T3 T4 T5 hg lm m3 G2)
         ·exact False.elim (FQ.f2 _k1 4 un m8 Q5)
      ·rcases h.uCases with m8|⟨m8,k9,p6,Q3,F0⟩
       ·rcases step53 p (304) with u5|u5
        ·rcases step53 T (340) with u7|u7
         ·rcases step53 k (213) with u8|u8
          ·exact False.elim (FQ.f11 _k9 0 T4 un ie lm high.eq high.w5 m7 wax0 m5 u5 u7 u8)
          ·exact W.g16 _k29 1 T6 T4 W5 W4 T0 ie high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8
         ·rcases step53 k (213) with u8|u8
          ·exact FQ.g16 _k18 19 T6 T4 W5 W4 T0 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u8
          ·exact FQ.g16 _k18 20 T6 T4 W5 W4 T0 ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u5 u8
        ·rcases step53 k (213) with u7|u7
         ·exact FQ.g16 _k18 21 T6 T4 W5 W4 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u5 u7
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u8|u8
          ·exact FQ.g17 _k24 25 T6 T2 T8 W5 W4 T0 ay ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u8
          ·rcases step53 T (347) with k2|k2
           ·exact FQ.g17 _k24 26 T6 T8 W5 W4 ya ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u7 u8 k2
           ·exact FQ.g17 _k24 27 T6 T8 W5 W4 T0 ya ie high.eq m7 wax0 wax1 u9 m3 m8 u7 u8 k2
       ·rcases step53 k (213) with u5|u5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u7|u7
         ·exact False.elim (FQ.f9 _k7 3 T4 ay ie lm high.eq m7 wax0 m3 u5 u7)
         ·rcases step53 r (172) with u8|u8
          ·exact False.elim (FQ.f7 _k5 0 T4 ya hg ie lm m3 u7 u8)
          ·exact FQ.g16 _k18 22 T6 T4 W5 W4 T0 um ie high.eq high.w5 m7 wax0 wax1 m5 u9 u5 u8
        ·rcases step53 r (172) with u7|u7
         ·exact False.elim (FQ.f5 _k3 1 hg high.eq wax0 p6 u5 u7)
         ·rcases splitGap53 h.q.hp (by decide) (86) with u8|u8
          ·exact FQ.g16 _k18 23 T6 T8 W5 W4 T0 uv high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8
          ·exact FQ.g16 _k18 24 T6 T2 T8 W5 W4 T0 uv high.eq m7 wax0 wax1 m5 u9 m8 u5 u8
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with m4|m4
     ·rcases step53 r (170) with m3|m3
      ·exact False.elim (FQ.f7 _k5 1 T4 T5 W0 hg lm high.eq m9 m3)
      ·rcases h.vCases with m8|⟨m8,k9,p6,Q3,F0,G1⟩
       ·rcases step53 p (798) with u5|u5
        ·exact False.elim (FQ.f9 _k7 4 T3 T4 T5 high.eq m7 wax0 m9 u0 m4 u5)
        ·rcases step53 k (213) with u7|u7
         ·exact FQ.g16 _k18 25 T6 W5 W4 ut high.eq m7 wax0 wax1 m1 u4 u3 m4 m3 m8 u5 u7
         ·exact FQ.g16 _k18 26 T6 T8 W0 W5 W4 ut m7 wax1 m1 u0 m0 u3 m4 m3 m8 u7
       ·exact False.elim (FQ.f7 _k5 2 T3 T5 hg high.eq high.w2 m4 m8 k9)
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·exact False.elim (FQ.f1 _k0 1 m1 m3)
      ·exact FQ.g16 _k18 27 T6 T2 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 u0 u3 m4 m3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m8|m8
       ·exact False.elim (FQ.f2 _k1 5 ay u6 m8)
       ·rcases step53 p (829) with u5|u5
        ·rcases h.vCases with u7|⟨u7,n6,Q4,F3,Q5,G0⟩
         ·exact FQ.g16 _k18 28 T6 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u3 m4 k4 u5 u7
         ·exact False.elim (FQ.f1 _k0 3 u6 n6)
        ·exact FQ.g16 _k18 29 T6 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u3 m4 u6 u5
      ·exact FQ.g16 _k18 30 T6 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u4 u3 m4 k4
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases step53 k (213) with m3|m3
      ·exact False.elim (FQ.f8 _k6 5 T3 lm high.eq m7 wax0 m9 m4 m3)
      ·exact FQ.g16 _k18 31 T6 T8 W5 W4 ut hg high.eq wax0 wax1 m1 m9 u4 u0 u3 m4 m3
     ·exact False.elim (FQ.f6 _k4 3 T3 T8 high.w2 u4 m4 m6)
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g16 _k19 0 T6 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g16 _k19 0 T6 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (85) with m3|m3
       ·exact FQ.g16 _k19 1 T6 T7 T4 W5 W4 T0 av ie lm high.eq high.w2 m7 wax0 m5 m6 m3
       ·exact FQ.g16 _k19 2 T6 T7 T2 T8 W5 W4 T0 av ie lm high.eq m7 wax0 m5 m6 m3
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 3 T6 T7 T2 T4 W5 W4 ut ie high.eq high.w2 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 4 T6 T7 T8 W5 W4 ut ie lm high.w2 high.w5 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 5 T6 T7 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 5 T6 T7 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g16 _k19 6 T6 T7 T2 T8 W5 W4 T0 av ie lm high.eq high.w2 m7 ge8 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 7 T6 T7 T2 T4 W5 W4 ut ie high.eq high.w2 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 8 T6 T7 T8 W5 W4 ut ie lm high.w2 high.w5 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 9 T6 T7 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k19 9 T6 T7 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m1|⟨m1,m9⟩|m1
   ·exact FQ.g16 _k19 10 T7 T2 T8 T4 W6 W7 W4 T1 O8 av la high.eq m7 k0 y2 m1
   ·exact FQ.g16 _k19 11 T2 T8 T4 W6 W7 W4 T1 O8 av la high.eq m7 k0 y2 m1 m9
   ·rcases h.mains60 high with ⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1,p4⟩|⟨m0,m5,u3,u1,p4⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·exact FQ.g16 _k19 12 T7 T2 T8 W5 W4 T0 av ie lm high.eq high.w2 m7 k0 y2 m1 m6
    ·exact FQ.g16 _k19 13 T7 T2 T4 W5 W4 ut ie high.eq high.w2 m7 k0 y2 m1 m0 m5 u1
    ·exact FQ.g16 _k19 14 T7 T8 W5 W4 ut ie lm high.w2 high.w5 m7 k0 y2 m1 m0 m5 u1
    ·exact FQ.g16 _k19 15 T7 T2 T4 W5 W4 ut ie lm high.eq m7 k0 y2 m1 m0 m5 u1
    ·exact FQ.g16 _k19 15 T7 T2 T4 W5 W4 ut ie lm high.eq m7 k0 y2 m1 m0 m5 u1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m1|⟨m1,m9,u4⟩|m1
   ·exact FQ.g16 _k19 16 T7 T2 T8 T4 W6 W7 W4 T1 O8 av la high.eq m7 k0 y2 m1
   ·exact FQ.g16 _k19 17 T2 T8 W5 W7 W4 T1 O8 av lm la high.eq high.w2 m7 k0 y2 m9
   ·exact FQ.g16 _k19 18 T7 T2 T4 W5 W4 O8 T0 av ie lm high.eq high.w2 m7 k0 y2 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k19 19 T7 T2 T8 T4 W5 W7 W4 T1 O8 av la high.eq high.w2 m7 k0 y2
theorem payDrop72x325a0r0:MixRules62 .psi 512 ⟨16305318312,3000,-20414364601,2831825582,11984154385,-14815979567,-2402696986,0,379959338,40000000120,398770808,596417578,-6492195822,10,656102790,87913236,0⟩ 600674192:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W1:=h.q.hX;have W3:=h.limit;have W4:=h.cz;have W5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·have mixZ:=rootZero73 (by decide) m2 mix (by decide)
   obtain ⟨m1,m9,u4,u0⟩:=mixZ
   rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
    ·exact FQ.g15 _k13 20 T6 T4 W5 W4 T1 uk ez ezr erz m2 u2 k6 u0 m0 m4
    ·rcases step53 r (0) with m3|m3
     ·rcases step53 k (-1) with m8|m8
      ·exact FQ.g15 _k13 21 T6 T2 T4 T9 h.so W4 T1 ez ezr u2 k6 m1 u0 m4 m8
      ·exact FQ.g15 _k13 22 T6 T8 W5 W4 T1 re un ezr m2 u2 k6 u0 m4 m3 m8
     ·exact FQ.g15 _k13 23 T6 h.q.he.2 T4 W5 W4 T1 ez ezr erz m2 u2 k6 u0 m4 m3
   ·rcases step53 r (0) with m4|m4
    ·rcases step53 k (-1) with m3|m3
     ·exact FQ.g15 _k13 24 T6 T2 T4 T9 h.so W4 T1 ut ez u2 k6 m1 u0 m0 m3
     ·exact FQ.g15 _k13 25 T6 T8 W5 W4 T1 O8 re un ezr m2 u2 k6 u0 m4 m3
    ·exact FQ.g15 _k13 26 T6 h.q.he.2 W5 W4 T1 ut ez ezr erz m2 u2 k6 u0 m0 m4
   ·exact FQ.g16 _k19 20 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 k6 u0 m0 m5 u3
   ·exact FQ.g16 _k19 20 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 k6 u0 m0 m5 u3
   ·exact FQ.g16 _k19 20 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 k6 u0 m0 m5 u3
   ·exact FQ.g16 _k19 21 T6 T4 W5 W4 T1 ut ez erz m2 u2 k6 u0 m0 m5 u3 u1
   ·exact FQ.g16 _k19 22 T6 T4 W5 h.so W4 T1 ut ez m2 u2 k6 u0 m0 m5 u3 u1
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 7 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k19 23 T6 T7 W1 T2 T4 T5 T9 W5 W4 T0 av ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨m3,u6⟩:=mixZ
      exact FQ.g16 _k19 24 T6 T7 W1 T4 T5 W5 W4 un ezr erz az hz.hw m2 m1 m6 u6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k19 25 T6 T7 W1 T4 T5 T9 W5 W4 W3 ut ez m2 m1 m0 m5 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g16 _k19 26 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·exact FQ.g16 _k19 27 T6 T7 W1 T2 T4 T9 W5 W4 W3 ut ez erz m2 m0 m6 m3
     ·exact FQ.g16 _k19 28 T6 T7 W1 T4 T5 T9 W5 W4 W3 O8 un ezr erz m2 m6 m3
     ·exact FQ.g16 _k19 29 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u3 m6 m3
     ·exact FQ.g16 _k19 30 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g16 _k19 31 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g16 _k20 0 T6 T7 W1 T4 T5 T9 W5 W4 O8 un ezr erz m2 u1 m6 m3
     ·exact FQ.g16 _k20 1 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g16 _k20 2 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 u6
     ·exact FQ.g16 _k20 3 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u1 m6 m3
     ·exact FQ.g16 _k19 30 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g16 _k19 31 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g16 _k20 4 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 5 T6 T7 W1 T2 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k20 1 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g16 _k20 6 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k20 7 T6 T7 W1 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8 k9
     ·exact FQ.g16 _k20 8 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 9 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k19 30 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 10 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k19 31 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 11 T6 T7 W1 T2 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k20 1 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g16 _k20 12 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 u6 m8
      ·exact FQ.g16 _k20 2 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 k9
     ·exact FQ.g16 _k20 13 T6 T7 W1 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 14 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k19 30 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g16 _k20 15 T6 T7 W1 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g16 _k19 31 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 8 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 16 T6 T7 W1 T2 T4 T5 T9 W5 W4 T0 av ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_2 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g16 _k20 17 T6 T7 W1 T4 T5 W5 W4 un ezr erz az hz.hw m2 m1 m6 u6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 18 T6 T7 W1 T4 T5 T9 W5 W4 W3 ut ez m2 m1 m0 m5 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 19 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 20 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 21 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 22 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 23 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 9 T2 T4 T5 h.b0 h.so az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 24 T6 T7 W1 T2 T4 T5 T9 W5 W4 T0 av ezr erz m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_3 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g16 _k20 25 T6 T7 W1 T2 T4 T5 W5 W4 un ezr erz az m2 m1 m6 u6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 26 T6 T7 W1 T4 T5 T9 W5 W4 W3 ut ez m2 m1 m0 m5 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 27 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 28 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 29 T6 T7 W1 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 30 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g16 _k20 31 T6 T7 W1 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·have mixZ:=pickZero73_4 (by decide) m2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨m1,m9,u4⟩|⟨m1,m9,u4⟩|⟨m1,m9⟩
   ·exact FQ.g15 _k13 27 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g15 _k13 28 T6 T7 W1 T8 W5 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g15 _k13 29 T6 T7 W1 T8 W5 W4 T1 ut uv uk ez kz kwz m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g16 _k21 0 T7 W1 T2 T8 W5 W7 W4 T1 um ut uk cm hg ie m1 m5
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g17 _k24 28 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av cm hg ie m2 m1 m5
  ·rcases hf with m1|m1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g16 _k21 1 T7 T2 T4 W5 W7 W4 T1 um ut cm hg ie m2 m1 m0 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 4 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 2 T7 W1 T2 T4 W5 W7 W4 T1 um ut ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 3 T7 W1 T2 T4 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 4 T7 W1 T2 T4 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g17 _k24 29 T7 T2 T4 W0 W5 W7 W4 T1 O8 av cm hg ie m2 m1 m0 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 4 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k24 30 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k24 31 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g17 _k25 0 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie m2 m1 m4 m6 k1
  ·rcases id hp with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f3 _k2 4 m2 m1)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.g16 _k21 5 W1 T2 T8 W5 W7 W4 T1 um ut cm hg ie gr m1 m9 u3
    ·exact False.elim (FQ.f3 _k2 5 m1 m0)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact False.elim (FQ.f3 _k2 6 m1 m0)
    ·exact FQ.g17 _k25 1 T7 W1 T2 T8 W5 W4 T0 um ut av cm hg ie gr hw m1 m5
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g17 _k25 2 T7 W1 T2 T8 W5 W4 T0 um ut av cm hg ie gr hw m2 m9
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g17 _k25 3 T7 W1 T2 T8 W5 W4 T0 um ut av cm hg ie gr hw m2 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T6:=h.q.hc;have W0:=h.q.ha;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m7|m7
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) m7 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6⟩:=mixCell
     exact FQ.g18 _k28 9 T6 T2 T4 W0 W5 W7 W4 T1 O8 av hg ie hs hL hX m1 m4 m6
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.g17 _k25 4 T6 T2 T4 W5 W7 W4 T1 um ut hg ie hs hL hX m1 m3 u6
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 7 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g18 _k28 10 T6 T2 T4 W0 W5 W7 W4 T1 O8 av hg ie hs wax1 wax2 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g17 _k25 5 T6 T2 T4 W5 W7 W4 T1 um ut hg ie hs wax1 wax2 m1 m3 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 8 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g18 _k28 11 T6 T2 T4 W0 W5 W7 W4 T1 O8 av hg ie hs wax1 wax2 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g17 _k25 6 T6 T2 T4 W5 W7 W4 T1 um ut ie hs m7 wax1 wax2 m1 m0 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 9 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g18 _k28 12 T6 T2 T4 h.q.hr W0 W5 W7 W4 T1 O8 ur ie hs lmu xmu m7 m1 u9
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g16 _k21 6 T6 T2 h.q.hi h.q.hr W5 W7 W4 T1 O8 ur ie hs m7 wax0 wax1 u9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m1|m1
   ·exact FQ.g18 _k28 13 T2 T4 W0 W5 W7 W4 T1 O8 av cm ie hs hL hX lmu2 m7 y2 m1
   ·exact FQ.g17 _k25 7 T2 h.q.hi h.q.hr W5 W7 W4 T1 O8 ur cm ie hs lmu2 xmu2 m7 y2 m1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·have paired:=mainBands73 (by decide) (one m7) (mainY m7) (mainY m7)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k6 10 T4 T5 W0 h.b0 W7 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 11 T4 T5 W0 h.b0 W7 hg hw high.eq wax0)
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    exact FQ.g17 _k25 8 T6 W1 T4 W0 W7 W4 T1 O8 av hg ie la hw high.eq wax0 wax1 u4
   ·obtain ⟨m1,m9⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (230) with m0|m0
    ·exact FQ.g17 _k25 9 T6 T7 W1 T4 W0 W5 W4 T1 O8 av hg ie la high.eq wax0 m9 m0
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·exact FQ.g16 _k21 7 T6 T7 W1 T2 T8 W5 W7 W4 T1 O8 ie m7 wax0 m9 m0 m4
     ·rcases step53 r (462) with m3|m3
      ·exact False.elim (FQ.f9 _k7 5 T4 h.b0 W7 hg ie high.eq wax0 m0 u9 m3)
      ·exact FQ.g16 _k21 8 T6 T7 W1 T2 W5 W7 W4 T1 uv ie m7 wax0 m9 m4 m6 m3
   ·obtain ⟨m1,m9,u4,u0⟩:=mixCell
    exact FQ.g17 _k25 10 T6 T2 T4 W0 W5 W7 W4 T1 O8 av hg ie high.eq wax0 wax1 wax2 u0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    rcases step53 r (358) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (178) with m4|m4
     ·exact False.elim (FQ.f9 _k7 6 T3 T4 T5 W0 h.b0 W7 hg high.eq wax0 m4)
     ·exact False.elim (FQ.f9 _k7 7 T4 W0 h.b0 W7 hg ie high.eq wax0 m0 m4)
    ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with m3|m3
      ·exact FQ.g17 _k25 11 T6 T7 T5 W5 W4 T1 O8 av hg la high.eq wax0 wax1 u4 m0 m4 m3
      ·rcases step53 w (666) with m8|m8
       ·exact FQ.g16 _k21 9 T6 T7 T2 T8 W5 W4 T1 O8 ie m7 wax0 wax1 u4 m4 m3 m8
       ·exact FQ.g16 _k21 10 T6 T7 T2 T4 W5 W7 W4 T1 O8 ie m7 wax0 wax1 u4 m4 m8
     ·rcases step53 k (333) with m3|m3
      ·rcases step53 e (0) with m8|m8
       ·exact False.elim (FQ.f9 _k7 8 T4 h.b0 W7 hg ie high.eq wax0 u9 m3 m8)
       ·exact FQ.g17 _k25 12 T6 T7 T4 W5 W7 W4 T1 um hg ie high.eq wax0 wax1 u4 m6 u9 m8
      ·rcases h.fix with m8|⟨m8,k9,p6⟩
       ·exact False.elim (FQ.f1 _k0 0 m6 m8)
       ·rcases h.cash67 with u5|⟨u5,Q2⟩
        ·exact False.elim (FQ.f1 _k0 0 m6 u5)
        ·rcases step53 r (360) with u7|u7
         ·exact False.elim (FQ.f5 _k3 2 hg high.eq wax0 u9 m3 u7)
         ·exact FQ.g17 _k25 13 T6 T7 T2 T8 W5 W4 T1 um high.eq m7 wax0 wax1 u4 m3 k9 Q2 u7
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·rcases h.cash67 with m0|⟨m0,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m0)
     ·obtain ⟨m4,m6,u9,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (170) with m3|m3
      ·exact FQ.g17 _k25 14 T6 W1 T3 T4 W5 W4 T0 av ie high.eq high.w2 m7 wax0 wax1 m5 u9 m3
      ·rcases h.uCases with m8|⟨m8,k9,p6,Q3,F0⟩
       ·rcases splitGap53 h.modT (by decide) (170) with u5|u5
        ·rcases step53 p (658) with u7|u7
         ·rcases step53 a (1) with u8|u8
          ·exact False.elim (FQ.f10 _k8 0 T2 T8 un high.eq m7 wax0 m5 m3 u5 u7 u8)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k2|k2
           ·exact False.elim (FQ.f2 _k1 10 ay u8 k2)
           ·rcases step53 k (426) with k3|k3
            ·exact False.elim (FQ.f11 _k9 1 T4 un ie lm high.eq high.w5 m7 wax0 m5 u5 u7 k3)
            ·exact FQ.g17 _k25 15 T6 W1 T2 T8 W5 W4 ie high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 k3
         ·rcases step53 k (426) with u8|u8
          ·exact FQ.g17 _k25 16 T6 W1 T4 W5 W4 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u5 u8
          ·exact FQ.g17 _k25 17 T6 W1 T2 T8 W5 W4 ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u5 u8
        ·rcases step53 k (426) with u7|u7
         ·exact FQ.g17 _k25 18 T6 W1 T4 W5 W4 T0 ie high.eq high.w5 m7 wax0 wax1 m5 u9 m3 m8 u7
         ·rcases step53 T (686) with u8|u8
          ·rcases splitGap53 h.modT (by decide) (171) with k2|k2
           ·exact FQ.g17 _k25 19 T6 W1 T2 T8 W5 W4 ie high.eq m7 wax0 wax1 m5 u9 m3 m8 u7 k2
           ·exact False.elim (FQ.f2 _k1 11 un u8 k2)
          ·rcases splitGap53 h.modT (by decide) (171) with k2|k2
           ·exact False.elim (FQ.f2 _k1 12 m8 u8 k2)
           ·exact FQ.g17 _k25 20 T6 W1 T2 T8 W5 W4 T0 ie high.eq m7 wax0 wax1 u9 m3 m8 u7 k2
       ·rcases splitGap53 h.q.hp (by decide) (171) with u5|u5
        ·rcases step53 T (692) with u7|u7
         ·exact FQ.g17 _k25 21 T6 W1 T4 W5 W4 um ie lm high.eq m7 wax0 wax1 m5 u9 p6 u5 u7
         ·rcases step53 r (342) with u8|u8
          ·exact False.elim (FQ.f6 _k4 4 T4 hg ie lm m3 p6 u8)
          ·exact FQ.g17 _k25 22 T6 W1 T5 W5 W4 T0 um uv lm high.eq m7 wax0 wax1 m5 u9 u5 u8
        ·exact FQ.g17 _k25 23 T6 W1 T2 W5 W4 T0 um uv ie high.eq high.w5 m7 wax0 wax1 m5 u9 u5
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (170) with m4|m4
     ·rcases step53 p (1653) with m3|m3
      ·exact False.elim (FQ.f9 _k7 9 T3 T4 T5 high.eq m7 wax0 m9 u0 m4 m3)
      ·exact FQ.g17 _k25 24 T6 W1 T4 W0 W5 W4 ut hg ie lm high.w2 wax0 wax1 m1 u3 m4 m3
     ·rcases step53 p (1679) with m3|m3
      ·exact FQ.g17 _k25 25 T6 W1 T4 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u0 u3 m4 m3
      ·exact FQ.g17 _k25 26 T6 W1 T2 T8 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u3 m4 m3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·exact FQ.g17 _k25 27 T6 W1 T3 W0 W5 W4 ut lm high.eq m7 wax0 wax1 m1 m9 u0 u3 m4
     ·exact False.elim (FQ.f6 _k4 3 T3 T8 high.w2 u4 m4 m6)
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g17 _k25 28 T6 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g17 _k25 28 T6 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g17 _k25 29 T6 T7 W1 T2 T4 W5 W4 T0 av ie lm high.eq high.w2 m7 wax0 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k25 30 T6 T7 W1 T2 T4 W5 W4 ut ie high.eq high.w2 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k25 31 T6 T7 W1 W5 W4 ut ie lm high.eq high.w2 high.w5 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 0 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 0 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g17 _k26 1 T6 T7 W1 T2 T4 W5 W4 T0 av ie lm high.eq high.w2 m7 ge8 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 2 T6 T7 W1 T2 T4 W5 W4 ut ie high.eq high.w2 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 3 T6 T7 W1 W5 W4 ut ie lm high.eq high.w2 high.w5 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 4 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g17 _k26 4 T6 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m1|⟨m1,m9⟩|m1
   ·exact FQ.g17 _k26 5 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie high.eq m7 k0 y2 m1
   ·exact FQ.g17 _k26 6 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie high.eq m7 k0 y2 m1 m9
   ·rcases h.mains60 high with ⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1,p4⟩|⟨m0,m5,u3,u1,p4⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·rcases splitGap53 h.q.hp (by decide) (341) with m3|m3
      ·rcases splitGap53 h.modT (by decide) (87) with m8|m8
       ·rcases step53 r (682) with u5|u5
        ·exact False.elim (FQ.f6 _k4 5 T4 T5 W0 ie lm m7 u5)
        ·exact FQ.g17 _k26 7 T7 W1 T5 W5 W4 av lm high.eq high.w2 m7 k0 y2 m1 m6 m3 m8 u5
       ·rcases step53 r (682) with u5|u5
        ·exact False.elim (FQ.f6 _k4 5 T4 T5 W0 ie lm m7 u5)
        ·rcases h.uCases with u7|⟨u7,n6,Q4,F3,Q5⟩
         ·rcases h.vCases with u8|⟨u8,G6,G2,G7,G3,Y4⟩
          ·rcases step53 T (355) with k2|k2
           ·rcases step53 p (271) with k3|k3
            ·exact False.elim (FQ.f11 _k9 2 T4 un ie lm high.eq m7 m1 m6 m3 u5 k2 k3)
            ·rcases step53 k (724) with k5|k5
             ·exact False.elim (FQ.f8 _k6 12 T4 T5 ie lm high.eq m7 m1 k5)
             ·exact FQ.g17 _k26 8 T7 W1 W5 W4 T0 lm high.eq m7 k0 y2 m6 m3 u5 u7 u8 k2 k5
           ·rcases step53 k (724) with k3|k3
            ·exact False.elim (FQ.f8 _k6 12 T4 T5 ie lm high.eq m7 m1 k3)
            ·exact FQ.g17 _k26 9 T7 W1 T5 W5 W4 T0 lm high.eq m7 k0 y2 m6 m3 u5 u7 u8 k3
          ·exact False.elim (FQ.f2 _k1 4 un m8 G3)
         ·exact False.elim (FQ.f6 _k4 6 T3 T4 T5 lm m7 m3 Q4)
      ·rcases h.uCases with m8|⟨m8,k9,p6,Q3,F0⟩
       ·rcases step53 p (304) with u5|u5
        ·rcases step53 T (340) with u7|u7
         ·rcases step53 k (725) with u8|u8
          ·exact False.elim (FQ.f11 _k9 3 T4 un ie lm high.eq high.w5 m7 m1 m6 u5 u7 u8)
          ·exact W.g17 _k30 0 T7 W1 T4 W5 W4 T0 un ie high.eq high.w5 m7 k0 y2 m6 u5 u7 u8
         ·rcases step53 k (725) with u8|u8
          ·exact FQ.g17 _k26 10 T7 W1 T4 W5 W4 T0 ie high.eq high.w5 m7 k0 y2 m1 m6 m3 m8 u8
          ·exact FQ.g17 _k26 11 T7 W1 T4 W5 W4 T0 ie lm high.eq m7 k0 y2 m6 m3 m8 u5 u8
        ·rcases step53 k (725) with u7|u7
         ·exact FQ.g17 _k26 12 T7 W1 T4 W5 W4 ie high.eq high.w5 m7 k0 y2 m1 m6 m3 m8 u5 u7
         ·rcases step53 T (345) with u8|u8
          ·rcases step53 w (1366) with k2|k2
           ·exact FQ.g17 _k26 13 T7 W1 T2 T8 W5 W4 ie high.eq m7 k0 y2 m6 m3 m8 u7 u8 k2
           ·exact FQ.g17 _k26 14 T7 W1 T2 T8 W5 W4 T0 ie lm high.eq m7 k0 y2 m6 m8 u7 k2
          ·rcases splitGap53 h.modT (by decide) (86) with k2|k2
           ·exact False.elim (FQ.f2 _k1 13 m8 u8 k2)
           ·exact FQ.g17 _k26 15 T7 W1 T2 T8 W5 W4 T0 ie lm high.eq m7 k0 y2 m3 m8 u7 k2
       ·rcases step53 k (725) with u5|u5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u7|u7
         ·exact False.elim (FQ.f9 _k7 10 T4 ay ie lm high.eq m7 m1 m3 u5 u7)
         ·rcases step53 r (684) with u8|u8
          ·exact False.elim (FQ.f7 _k5 3 T4 ya ie lm m7 m3 u7 u8)
          ·exact FQ.g17 _k26 16 T7 W1 T4 W5 W4 T0 um ie high.eq high.w5 m7 k0 y2 m1 m6 u5 u8
        ·rcases splitGap53 h.modT (by decide) (86) with u7|u7
         ·rcases step53 p (316) with u8|u8
          ·rcases step53 r (684) with k2|k2
           ·exact False.elim (FQ.f11 _k9 4 T4 ie lm high.eq m7 m6 m8 p6 u5 u7 u8 k2)
           ·rcases splitGap53 h.q.hp (by decide) (342) with k3|k3
            ·exact False.elim (FQ.f10 _k8 1 T8 high.eq high.w5 m7 m6 m8 u5 u7 u8 k2 k3)
            ·exact FQ.g17 _k26 17 T7 W1 T2 W5 W4 T0 uv ie high.eq high.w5 m7 k0 y2 m6 m8 u5 k3
          ·rcases step53 T (345) with k2|k2
           ·rcases step53 p (320) with k3|k3
            ·rcases splitGap53 h.modT (by decide) (85) with k5|k5
             ·exact FQ.g17 _k26 18 T7 W1 T2 T8 W5 W4 uv high.eq high.w5 m7 k0 y2 m6 m8 u5 k3 k5
             ·exact False.elim (FQ.f2 _k1 14 m8 k2 k5)
            ·rcases splitGap53 h.modT (by decide) (85) with k5|k5
             ·rcases step53 p (332) with p0|p0
              ·rcases step53 r (684) with p1|p1
               ·exact False.elim (FQ.f11 _k9 5 T4 ie lm high.eq m7 m6 m8 p6 u5 k5 p0 p1)
               ·exact FQ.g17 _k26 19 T7 W1 T2 T8 W5 W4 uv high.eq high.w5 m7 k0 y2 m6 m8 u5 k5 p1
              ·rcases step53 T (341) with p1|p1
               ·rcases step53 p (336) with p2|p2
                ·rcases splitGap53 h.modT (by decide) (84) with p5|p5
                 ·exact FQ.g17 _k26 20 T7 W1 T2 T8 W5 W4 uv high.eq high.w5 m7 k0 y2 m6 m8 u5 p2 p5
                 ·exact False.elim (FQ.f2 _k1 15 m8 p1 p5)
                ·rcases splitGap53 h.modT (by decide) (84) with p5|p5
                 ·exact FQ.g17 _k26 21 T7 W1 T2 T8 W5 W4 uv lm high.eq m7 k0 y2 m6 m8 p6 u5 p5
                 ·exact False.elim (FQ.f2 _k1 15 m8 p1 p5)
               ·rcases step53 r (684) with p2|p2
                ·exact False.elim (FQ.f6 _k4 7 T4 ie lm m7 m3 p6 p2)
                ·exact FQ.g16 _k21 11 T7 W1 T2 W5 W4 uv ie high.w5 m7 k0 y2 m8 u5 p0 p1 p2
             ·exact False.elim (FQ.f2 _k1 14 m8 k2 k5)
           ·rcases step53 r (684) with k3|k3
            ·exact False.elim (FQ.f6 _k4 7 T4 ie lm m7 m3 p6 k3)
            ·exact FQ.g16 _k21 12 T7 W1 T2 W5 W4 uv ie high.w5 m7 k0 y2 m8 u5 u8 k2 k3
         ·rcases step53 p (309) with u8|u8
          ·rcases step53 r (684) with k2|k2
           ·exact False.elim (FQ.f6 _k4 7 T4 ie lm m7 m3 p6 k2)
           ·exact FQ.g17 _k26 22 T7 W1 T2 W5 W4 T0 um uv ie high.eq high.w5 m7 k0 y2 u5 u7 k2
          ·rcases step53 r (684) with k2|k2
           ·exact False.elim (FQ.f6 _k4 7 T4 ie lm m7 m3 p6 k2)
           ·exact FQ.g16 _k21 13 T7 W1 T2 W5 W4 uv ie high.w5 m7 k0 y2 m8 u5 u7 u8 k2
    ·rcases splitGap53 h.q.hp (by decide) (341) with m4|m4
     ·rcases step53 r (682) with m3|m3
      ·exact False.elim (FQ.f7 _k5 4 T4 T5 W0 lm high.eq m7 m5 m3)
      ·rcases step53 p (798) with m8|m8
       ·exact False.elim (FQ.f9 _k7 11 T3 T4 T5 high.eq m7 m1 m5 u1 m4 m8)
       ·rcases h.vCases with u5|⟨u5,Q2,G4,G8,G9,Y5⟩
        ·exact FQ.g17 _k26 23 T7 W1 W5 W4 ut high.eq m7 k0 y2 m1 m0 m5 u3 m4 m3 m8 u5
        ·exact False.elim (FQ.f7 _k5 5 T3 T5 high.eq high.w2 m7 m4 u5 Q2)
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·exact False.elim (FQ.f1 _k0 1 m0 m3)
      ·exact FQ.g17 _k26 24 T7 W1 T2 T8 W5 W4 ut ie high.eq m7 k0 y2 m1 m0 u1 m4 m3
      ·exact FQ.g17 _k26 25 T7 W1 T2 T8 W5 W4 ut ie high.eq m7 k0 y2 m1 m0 m5 m4 k4
      ·exact FQ.g17 _k26 26 T7 W1 T8 W5 W4 ut ie high.eq m7 k0 y2 m1 m0 m5 u3 m4 k4
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·exact FQ.g17 _k26 27 T7 W1 T3 W0 W5 W4 ut lm high.eq m7 k0 y2 m1 m0 m5 u1 m4
     ·exact False.elim (FQ.f6 _k4 3 T3 T8 high.w2 u3 m4 m6)
    ·exact FQ.g17 _k26 28 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 k0 y2 m1 m0 m5 u1
    ·exact FQ.g17 _k26 28 T7 W1 T2 T4 W5 W4 ut ie lm high.eq m7 k0 y2 m1 m0 m5 u1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m1|⟨m1,m9,u4⟩|m1
   ·exact FQ.g17 _k26 29 T7 W1 T2 T4 W0 W5 W7 W4 T1 O8 av ie high.eq m7 k0 y2 m1
   ·exact FQ.g17 _k26 30 T2 W0 W5 W7 W4 T1 O8 av ie lm high.eq high.w2 m7 k0 y2 m9 u4
   ·exact FQ.g17 _k26 31 T7 W1 T2 T4 W5 W4 T0 ut av ie lm high.eq high.w2 m7 k0 y2 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k27 0 T7 W1 T2 W0 W5 W4 T1 O8 av ie lm la high.eq high.w2 m7 k0 y2
theorem payDrop72x366a0r0:MixRules62 .psi 1024 ⟨34931729869,3000,-39999997000,5946005717,21347465436,-27293470754,-4716598939,0,40000000000,40000000120,637562092,952001954,-11535856625,40000000010,1150103122,0,0⟩ 1155907390:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W3:=h.limit;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·have mixZ:=rootZero73 (by decide) m2 mix (by decide)
   obtain ⟨m1,m9,u4,u0⟩:=mixZ
   rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
    ·exact FQ.g14 _k11 4 T6 T4 W5 W4 T1 uk ez ezr erz m2 u2 u0 m0 m4
    ·rcases step53 r (0) with m3|m3
     ·rcases step53 k (-1) with m8|m8
      ·exact FQ.g14 _k11 5 T6 T2 T4 T9 W7 W4 T1 ez ezr u2 m1 u0 m4 m8
      ·exact FQ.g14 _k11 6 T6 T8 W5 W4 T1 re un ezr m2 u2 u0 m4 m3 m8
     ·exact FQ.g14 _k11 7 T6 T4 W5 W7 W4 T1 ez ezr erz m2 u2 u0 m4 m3
   ·rcases step53 r (0) with m4|m4
    ·rcases step53 k (-1) with m3|m3
     ·exact FQ.g14 _k11 8 T6 T2 T4 T9 W7 W4 T1 ut ez u2 m1 u0 m0 m3
     ·exact FQ.g14 _k11 9 T6 T8 W5 W4 T1 O8 re un ezr m2 u2 u0 m4 m3
    ·exact FQ.g14 _k11 10 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 u0 m0 m4
   ·exact FQ.g15 _k13 30 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 u0 m0 m5 u3
   ·exact FQ.g15 _k13 30 T6 T8 W5 W4 T1 ut ez ezr erz m2 u2 u0 m0 m5 u3
   ·exact FQ.g15 _k13 31 T6 T8 W5 W4 T1 ut av ez erz m2 u2 u0 m0 m5 u3
   ·exact FQ.g15 _k14 0 T6 W5 W7 W4 T1 ut ez erz m2 u2 u0 m0 m5 u3 u1
   ·exact FQ.g15 _k14 1 T6 T4 W5 W7 W4 T1 ut ez m2 u2 u0 m0 m5 u3 u1
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 13 T2 T4 T5 h.b0 W7 az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases splitGap53 h.modT (by decide) (514) with m3|m3
     ·exact FQ.g15 _k14 2 T6 T7 T5 W5 W4 un ez ezr erz az hz.hw m2 m5 m6 m3
     ·exact FQ.g15 _k14 3 T6 T7 T4 T5 T9 h.q.ha W5 W4 T0 un ezr erz m2 m6 m3
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
      try simp only[TSpec62,psiSpec] at mixZ
      obtain ⟨m3,u6⟩:=mixZ
      exact FQ.g15 _k14 4 T6 T7 T4 T5 W5 W4 un ez ezr az hz.hw m2 m1 m6 u6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g15 _k14 5 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g15 _k14 6 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·exact FQ.g15 _k14 7 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k14 8 T6 T7 T4 T5 T9 W5 W4 W3 O8 un ezr erz m2 m6 m3
     ·exact FQ.g15 _k14 9 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u3 m6 m3
     ·exact FQ.g15 _k14 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k14 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67plus with m3|m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact False.elim (FQ.f1 _k0 1 m0 m3)
     ·exact False.elim (FQ.f3 _k2 0 m5 m3)
     ·exact FQ.g15 _k14 12 T6 T7 T4 T5 T9 W5 W4 O8 un ezr erz m2 u1 m6 m3
     ·exact FQ.g15 _k14 7 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k14 13 T6 T7 T4 T5 T9 W5 W4 W3 ut ez erz m2 m0 m6 u6
     ·exact FQ.g15 _k14 14 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u1 m6 m3
     ·exact FQ.g15 _k14 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
     ·exact FQ.g15 _k14 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m3
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.g15 _k14 15 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 16 T6 T7 T4 T5 T9 W5 W4 O8 un ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 7 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g15 _k14 17 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 13 T6 T7 T4 T5 T9 W5 W4 W3 ut ez erz m2 m0 m6 k9
     ·exact FQ.g15 _k14 18 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 19 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 20 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.alignedZero73 m0 m5 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 21 T6 T7 T4 T5 T9 W5 W4 O8 un ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 7 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|⟨m8,k9⟩
      ·exact FQ.g15 _k14 22 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 u6 m8
      ·exact FQ.g15 _k14 13 T6 T7 T4 T5 T9 W5 W4 W3 ut ez erz m2 m0 m6 k9
     ·exact FQ.g15 _k14 23 T6 T7 T2 T4 T5 T9 W5 W4 ut erz m2 m0 u1 m6 m3
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 24 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 10 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
     ·rcases alignedPay with m8|m8
      ·exact FQ.g15 _k14 25 T6 T7 T5 T9 W5 W4 O8 un ez ezr m2 u1 m6 m3 m8
      ·exact FQ.g15 _k14 11 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 m6 m8
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 14 T2 T4 T5 h.b0 W7 az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k14 26 T6 T7 T2 T4 T9 W5 W4 T0 ez ezr az hz.hw m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_2 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g15 _k14 27 T6 T7 T4 T5 W5 W4 un ez ezr az hz.hw m2 m1 m6 u6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k14 28 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k14 29 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k14 30 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k14 31 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 0 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 1 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f8 _k6 15 T2 T4 T5 h.b0 W7 az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m1 m0)
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 2 T6 T7 T2 T4 T9 W5 W4 T0 ez ezr az hz.hw m2 m5 m6
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m4)
     ·have mixZ:=pickZero73_3 (by decide) m2 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨m3,u6⟩
      ·exact FQ.g15 _k15 3 T6 T7 T4 T5 W5 W4 un ez ezr az hz.hw m2 m1 m6 u6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 4 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 m5 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 5 T6 T7 T2 T4 T5 T9 W5 W4 W3 ut erz m2 m0 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 6 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr erz m2 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 7 T6 T7 T4 T5 T9 W5 W4 ut ez erz m2 m0 u3 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 8 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.g15 _k15 9 T6 T7 T4 T5 W5 W4 W3 O8 un ez ezr m2 m1 u1 m6
  ·have mixZ:=pickZero73_4 (by decide) m2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨m1,m9,u4⟩|⟨m1,m9,u4⟩|⟨m1,m9⟩
   ·exact FQ.g14 _k11 11 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m2 u4
   ·exact FQ.g14 _k11 12 T6 T7 T8 W5 T1 ut uv uk ez kz kwz m2 m9 u4
   ·exact FQ.g14 _k11 13 T6 T7 T8 W5 W4 T1 ut uv uk ez kz kwz m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g15 _k15 10 T7 T8 T5 W5 W7 W4 T1 O8 uv uk cm hg ie m1 m5
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.g16 _k21 14 T7 T4 T5 W0 W5 W7 W4 T1 O8 av cm hg ie m2 m1 m5
  ·rcases hf with m1|m1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g15 _k15 11 T7 T3 T4 W5 W7 W4 T1 um ut cm hg ie m2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 5 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k15 12 T7 T4 T5 W5 W7 W4 T1 um ut ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k15 13 T7 T4 T5 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g15 _k15 14 T7 T3 T4 W5 W7 W4 T1 um ut ie m2 m1 m4 m6 k1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.g16 _k21 15 T7 T3 T4 W0 W5 W7 W4 T1 O8 av cm hg ie m2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k0 5 m0 m4)
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 16 T7 T4 T5 W0 W5 W7 W4 T1 O8 av ie m2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 17 T7 T4 T5 W0 W5 W7 W4 T1 O8 av ie m2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.g16 _k21 18 T7 T3 T4 W0 W5 W7 W4 T1 O8 av ie m2 m1 m4 m6 k1
  ·rcases id hp with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f3 _k2 7 m2 m1)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.g15 _k15 15 T8 W5 W4 T1 um ut uv cm hg ie ef gr m2 m9 u3
    ·exact False.elim (FQ.f3 _k2 8 m1 m0)
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact False.elim (FQ.f3 _k2 9 m1 m0)
    ·exact FQ.g16 _k21 19 T7 T8 W5 W4 T0 ut uv av cm hg ie gr her hw m1 m5
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g16 _k21 20 T7 T8 W5 W4 T0 ut uv av cm hg ie gr her hw m2 m9
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.g16 _k21 21 T7 T8 W5 W4 T0 ut uv av cm hg ie gr her hw m2 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m7|m7
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) m7 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6⟩:=mixCell
     exact FQ.g17 _k27 1 T6 T4 T5 h.q.ha W5 W7 W4 T1 O8 av hg ie hk hL m1 m4 m6
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.g16 _k21 22 T6 T4 T5 W5 W7 W4 T1 um ut hg ie hk hL m1 m3 u6
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 16 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g17 _k27 2 T6 T4 T5 h.q.ha W5 W7 W4 T1 O8 av hg ie hk wax1 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g16 _k21 23 T6 T4 T5 W5 W7 W4 T1 um ut hg ie hk wax1 m1 m3 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 17 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.g17 _k27 3 T6 T4 T5 h.q.ha W5 W7 W4 T1 O8 av hg ie hk wax1 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.g16 _k21 24 T6 T4 T5 W5 W7 W4 T1 um ut ie hk m7 wax1 m1 m0 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 18 hg m5 m3)
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g17 _k27 4 T6 h.q.hr W5 W7 W4 T1 O8 re av ur ie hs rv lmu m7 m1 u9
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.g15 _k15 16 T6 h.q.hr W5 W7 W4 T1 O8 re ur ie hs rv m7 wax0 u9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m1|m1
   ·exact FQ.g17 _k27 5 h.q.he.2 T4 h.q.ha W5 W7 W4 T1 O8 av cm ie hk hL lmu2 m7 y2 m1
   ·exact FQ.g16 _k21 25 T5 W5 W7 W4 T1 ut uv uk ue cm ie hk lmu2 m7 y2 m1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W4:=h.cz;have W5:=h.bi;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·have paired:=mainBands73 (by decide) (one m7) (mainY m7) (mainY m7)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k6 16 T4 T5 W0 h.b0 W7 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 17 T4 T5 W0 h.b0 W7 hg hw high.eq wax0)
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    exact FQ.g16 _k21 26 T6 T4 T5 W7 W4 T1 ut av hg ie la hw high.eq wax0 wax1 u4
   ·obtain ⟨m1,m9⟩:=mixCell
    rcases step53 r (921) with m0|m0
    ·exact FQ.g16 _k21 27 T6 T7 T4 T5 W0 W4 T1 O8 av hg ie la high.eq wax0 m9 m0
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases h.uCases with m3|⟨m3,u6,k1,k4,F4⟩
      ·rcases step53 k (563) with m8|m8
       ·rcases step53 e (0) with u5|u5
        ·exact False.elim (FQ.f7 _k5 6 T4 h.b0 W7 ie wax0 m0 m8 u5)
        ·rcases h.highCash64 high with ⟨u7,n6⟩|u7|⟨u7,n6,Q4,F3⟩|⟨u7,n6,Q4,F3⟩
         ·exact FQ.g15 _k15 17 T6 T7 T5 W5 W7 W4 T1 m7 wax0 m9 m0 m4 m3 u5 u7
         ·exact FQ.g16 _k21 28 T6 T7 W5 W7 W4 T1 O8 high.eq m7 wax0 m9 m0 m4 m3 u5 u7
         ·exact FQ.g16 _k21 29 T6 T7 T4 T5 W5 W7 W4 T1 O8 hg high.eq wax0 m9 m3 u5 n6
         ·exact False.elim (FQ.f9 _k7 12 T3 T4 T5 h.b0 W7 hg high.eq wax0 m8 Q4)
       ·exact FQ.g15 _k15 18 T6 T7 T2 T8 W5 W4 T1 O8 m7 wax0 m9 m0 m4 m3 m8
      ·exact FQ.g16 _k21 30 T6 T7 T4 T5 W5 W7 W4 T1 um hg ie high.eq wax0 m9 u6 k1
     ·exact FQ.g16 _k21 31 T6 T7 T5 W5 W7 W4 T1 O8 hg ie high.eq wax0 m9 m4 m6 n1
   ·obtain ⟨m1,m9,u4,u0⟩:=mixCell
    exact FQ.g16 _k22 0 T6 T4 W0 W5 W7 W4 T1 O8 av hg ie la high.eq wax0 wax1 u0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (358) with m0|m0
    ·rcases step53 k (665) with m4|m4
     ·rcases h.uCases with m3|⟨m3,u6,k1,k4,F4⟩
      ·exact FQ.g16 _k22 1 T6 T7 T4 T5 W5 W4 T1 O8 hg ie la high.eq wax0 u4 m4 m3
      ·exact False.elim (FQ.f9 _k7 13 T3 T4 T5 h.b0 W7 hg high.eq wax0 m0 k1)
     ·exact FQ.g16 _k22 2 T6 T7 T3 W5 W4 T1 O8 un av hg la high.eq wax0 u4 m0 m4
    ·exact FQ.g16 _k22 3 T6 T7 T2 T8 W5 W7 W4 T1 ut av ie high.eq m7 wax0 u4 m0
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·rcases h.cash67 with m0|⟨m0,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m0)
     ·obtain ⟨m4,m6,u9,_⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (340) with m3|m3
      ·exact False.elim (FQ.f6 _k4 8 T3 T4 T5 W0 hg lm m3)
      ·rcases h.vCases with m8|⟨m8,k9,p6,Q3,F0,G1⟩
       ·rcases h.uCases with u5|⟨u5,Q2,G4,G8,G9⟩
        ·rcases splitGap53 h.modT (by decide) (343) with u7|u7
         ·rcases step53 r (682) with u8|u8
          ·exact False.elim (FQ.f6 _k4 9 T4 W0 hg ie lm m3 u8)
          ·rcases step53 b (0) with k2|k2
           ·rcases splitGap53 h.q.hp (by decide) (341) with k3|k3
            ·exact FQ.g16 _k22 4 T6 T8 W4 T0 lm high.eq m7 wax0 wax1 m5 u9 m8 u5 u8 k2 k3
            ·exact FQ.g16 _k22 5 T6 T2 T8 W4 T0 lm high.eq m7 wax0 wax1 m5 u9 m8 u5 k2 k3
           ·exact FQ.g16 _k22 6 T6 W5 W4 ie lm high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8 k2
         ·rcases step53 a (0) with u8|u8
          ·rcases step53 r (682) with k2|k2
           ·exact False.elim (FQ.f6 _k4 9 T4 W0 hg ie lm m3 k2)
           ·exact W.g16 _k29 2 T6 W5 W4 T0 ie high.eq m7 wax0 wax1 m5 u9 m8 u5 u7 u8 k2
          ·rcases splitGap53 h.modT (by decide) (344) with k2|k2
           ·rcases step53 b (0) with k3|k3
            ·exact FQ.g16 _k22 7 T6 T2 W4 T0 ie lm high.eq m7 wax0 wax1 u9 m8 u5 u7 u8 k3
            ·rcases step53 p (1307) with k5|k5
             ·rcases step53 a (1) with p0|p0
              ·exact False.elim (FQ.f12 _k10 0 T4 W5 un ie high.eq m7 wax0 m5 m3 k2 k3 k5 p0)
              ·exact FQ.g16 _k22 8 T6 W5 W4 ie lm high.eq m7 wax0 wax1 m5 u9 m8 u5 k2 k3 p0
             ·rcases step53 k (852) with p0|p0
              ·exact False.elim (FQ.f8 _k6 18 T4 T5 ie lm high.eq m7 wax0 p0)
              ·exact FQ.g16 _k22 9 T6 W5 W4 ie m7 wax0 wax1 m5 u9 m3 m8 u5 u8 k2 k3 p0
           ·rcases step53 k (852) with k3|k3
            ·exact False.elim (FQ.f8 _k6 18 T4 T5 ie lm high.eq m7 wax0 k3)
            ·exact FQ.g16 _k22 10 T6 W5 W4 T0 hg ie high.eq wax0 wax1 m5 u9 m8 u5 u8 k2 k3
        ·rcases splitGap53 h.q.hp (by decide) (341) with u7|u7
         ·exact False.elim (FQ.f6 _k4 10 T3 T4 T5 hg lm G4 u7)
         ·rcases splitGap53 h.modT (by decide) (341) with u8|u8
          ·exact FQ.g16 _k22 11 T6 T8 W5 W4 um ie lm high.eq m7 wax0 wax1 m5 u9 m8 G4 u8
          ·rcases step53 a (3) with k2|k2
           ·exact FQ.g16 _k22 12 T6 W5 W4 T0 um ie lm high.eq m7 wax0 wax1 u9 m8 u7 u8 k2
           ·exact FQ.g16 _k22 13 T6 W5 W4 T0 um ie lm high.w5 m7 wax0 wax1 m5 u9 m8 u7 k2
       ·exact False.elim (FQ.f1 _k0 0 m1 F0)
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (340) with m4|m4
     ·exact False.elim (FQ.f6 _k4 8 T3 T4 T5 W0 hg lm m4)
     ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
      ·rcases step53 r (682) with m8|m8
       ·exact False.elim (FQ.f5 _k3 3 W0 hg high.eq m9 m4 m8)
       ·rcases step53 p (3358) with u5|u5
        ·exact FQ.g16 _k22 14 T6 T4 T5 W5 W4 ut high.eq m7 wax0 wax1 m1 m9 u4 u0 u3 u5
        ·rcases step53 e (0) with u7|u7
         ·exact FQ.g16 _k22 15 T6 W5 W4 ut ie high.eq m7 wax0 wax1 m1 m9 u0 u3 m3 m8 u7
         ·exact FQ.g16 _k22 16 T6 T5 W5 W4 ut high.eq m7 wax0 wax1 m1 u4 u3 m3 m8 u5 u7
      ·exact FQ.g16 _k22 17 T6 T5 W5 W4 O8 ie high.eq high.w2 m7 wax0 wax1 u0 u3 m3 u6 Q6
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·exact FQ.g16 _k22 18 T6 T3 W0 W5 W4 ut lm high.eq m7 wax0 wax1 m1 m9 u0 u3 m4
     ·exact False.elim (FQ.f6 _k4 3 T3 T8 high.w2 u4 m4 m6)
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g16 _k22 19 T6 T4 T5 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.g16 _k22 19 T6 T4 T5 W5 W4 ut ie lm high.eq m7 wax0 wax1 m1 m9 u0 u3
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g16 _k22 20 T6 T7 T4 T5 W5 W4 T0 av ie lm high.eq high.w2 m7 wax0 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 21 T6 T7 T4 T5 W5 W4 ut ie high.eq high.w2 m7 wax0 m1 u4 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 22 T6 T7 T3 W5 W4 ut ie lm high.eq high.w2 m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 23 T6 T7 T4 T5 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 23 T6 T7 T4 T5 W5 W4 ut ie lm high.eq m7 wax0 m1 m9 u0 m5
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m0)
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.g16 _k22 24 T6 T7 T4 T5 W5 W4 T0 av ie lm high.eq high.w2 m7 ge8 m5 m6
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 25 T6 T7 T4 T5 W5 W4 ut ie high.eq high.w2 m7 ge8 m1 u4 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 26 T6 T7 T3 W5 W4 ut ie lm high.eq high.w2 m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 27 T6 T7 T4 T5 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.g16 _k22 28 T6 T7 T3 T4 W5 W4 ut ie lm high.eq m7 ge8 m1 m9 u0 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k22 29 T7 W5 W7 W4 T1 O8 un av ie lm la high.eq high.w2 m7 k0 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k22 30 T7 W5 W7 W4 T1 O8 un av ie lm la high.eq high.w2 m7 k0 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k22 31 T7 T4 W0 W5 W7 W4 T1 O8 av ie lm la high.w2 m7 k0 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F549_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hj:=m 4 (a (s v3 v4) v7)
def hk:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def hl:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hm:=a (a (a (a (a (a (a (m 8658779960 (s v0 v1)) (m 9789476684 v1)) (m (-12777894290) v2)) (m 2058638848 v3)) (m 5660659798 (s v4 v5))) (m (-7719298246) v6)) (m (-1524769892) (s v7 v5))) (m 197588616 v8)
def hn:=m 2 (k 256)
def ho:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def hp:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hq:=m 3 (k 256)
def hr:=s (a (m 3 v6) v2) (m 2 v0)
def hs:=m (-2) (k 256)
def ht:=m 4 (a (s v0 v1) v2)
def hu:=m 4 (a (s v4 v7) v5)
def hv:=s (m 4 v11) (m 2 (a v4 v0))
def hw:=s (s (s (a ho (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def hx:=m 6 (k 256)
def hy:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hz:=m (-6) (k 256)
def hA:=m (-3) (k 256)
def hB:=m 2 v11
def fo:=L v0 z0
def fp:=L (k 2) v0
def fO:=L hn v0
def gp:=E v0 (k 256)
def eJ:=L (k 256) v0
def eM:=L (m 4 v0) v1
def gL:=L v1 (k 256)
def gU:=L v1 hn
def h5:=L v1 hq
def hf:=L (a (s v0 (m 2 v1)) z1) v2
def fq:=L v2 (s v0 (m 2 v1))
def ft:=L hn ht
def fx:=L ht (k 256)
def f1:=E ht hn
def f2:=L hq ht
def ck:=L v0 z1
def fz:=L (k 256) v1
def fA:=E v2 (s (a (m 2 v1) v3) v4)
def fD:=E (m 4 (a (s v5 v4) v2)) hq
def fK:=E v3 z1
def fP:=L (k 4) (s (m 2 v5) v2)
def fU:=L (s v4 v0) (m 2 (k 115))
def b:=L z0 v1
def g1:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def g4:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gb:=E v4 z1
def fe:=E v5 z1
def d:=L z0 v0
def dA:=L (a v1 v0) z1
def b6:=L z0 v2
def fj:=L (k 256) v3
def gq:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def gr:=E v6 (s (a (m 2 v3) v2) v4)
def gs:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def gu:=L v4 (k 170)
def gv:=L (a v1 v2) z1
def gw:=E v4 (s (a (m 2 v3) v5) v6)
def gx:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def fk:=L (s v6 v0) (m 2 (k 85))
def br:=E v2 z1
def eK:=L (a v2 v1) z1
def cG:=L z0 v3
def gy:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gz:=L (s (m 2 v5) (m 2 v2)) v6
def gA:=L v5 (a v7 v2)
def gB:=E hu (k 256)
def gC:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def eL:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dB:=L (k 256) v6
def fl:=L (a v7 z1) v5
def eN:=E v5 (s (a (m 2 v6) v2) v7)
def gD:=E hu (m 0 (k 256))
def gE:=E hu (m 1 (k 256))
def gF:=E hu (m 5 (k 256))
def gG:=L v4 (k 165)
def gH:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def gI:=E v5 (s (a (m 2 v2) v3) v1)
def fm:=E v2 (k 256)
def gJ:=E (m 4 (a (s v6 v1) v5)) hx
def gK:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def cH:=L v7 z0
def gM:=L v6 (k 213)
def b4:=L z0 v4
def gN:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gO:=L (k 256) v7
def gP:=E v6 (s (a (m 2 v7) v3) v8)
def gQ:=E (m 4 (a (s v5 v8) v6)) hq
def gR:=L (s v8 v0) (m 2 (k 114))
def gS:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gT:=L (a v3 v0) v7
def gV:=E v5 (s (a (m 2 v6) v1) v8)
def gW:=E (m 4 (a (s v4 v8) v5)) hq
def gX:=L v8 (k 230)
def gY:=L (m 2 (a (k 114) z1)) (s v8 v7)
def gZ:=L (k 256) v4
def h0:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def h1:=E v6 (s (a (m 2 v4) v2) v8)
def h2:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def h3:=L (s v8 v0) (m 2 (k 89))
def h4:=E v3 (s (a (m 2 v4) v5) v6)
def h6:=E v4 (k 256)
def h7:=E (m 4 (a (s v7 v6) v3)) hx
def h8:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def h9:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def ha:=L v8 (k 798)
def hb:=E v1 (s (a (m 2 v2) v3) v4)
def hc:=E (m 4 (a (s v5 v4) v1)) hx
def hd:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s (a (m 3 v0) v6) (m 2 v7))
def he:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v7)))) (m 2 v8)
def cY:=L v6 z0
def hg:=L (a (k 213) z1) v5
def hh:=L v8 (k 834)
def hi:=L v3 z0
def j:=T (a (a (a (a (a (a hm (m 140982461 v9)) (m 40000000200 v10)) (m 10 v11)) (m 299493573 v12)) (m 49435939 v13)) (m 232884655 v14)) z0
def e:=L z0 v8
def o:=L z0 v11
def t:=L z0 v9
def c:=L z0 v10
def b1:=L z0 v5
def ct:=L (a v6 v5) (a v4 v0)
def bn:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def N:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def df:=L z0 (a (a v3 v7) v0)
def fr:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def ba:=L z0 v13
def fs:=L z0 v14
def l:=L (n (k 256)) v12
def z:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def f:=L (m 2 v5) v10
def bM:=L (a (a v6 v0) v2) z1
def en:=L (m 2 v2) (a v3 v0)
def f0:=L hj (n (k 256))
def eo:=L (m 3 hj) v13
def fu:=L hs v14
def bk:=L (k 256) v11
def cr:=L (m 0 (k 256)) v14
def fv:=L hj hs
def fw:=L (a hz (m 1 hj)) v14
def r:=L z0 v6
def bl:=L (a v0 v2) z1
def ep:=L (a v2 (m 3 v5)) v15
def M:=E hj (k 256)
def b0:=L (m (-4) (k 256)) v13
def cj:=L (k 2) v10
def er:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def D:=L hA v14
def bo:=L v6 z1
def b5:=L v15 (a (a (m 2 v4) v0) z1)
def bC:=L v6 v4
def bD:=L (s (m 5 hy) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cy:=L v3 (s v15 (m 2 v7))
def U:=L v2 z0
def bN:=E v15 z1
def bu:=L v5 z0
def bZ:=E v6 z0
def bO:=L (k 2) v4
def es:=L (s hl (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def et:=L z0 (a hk (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dg:=L z0 (a hk (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def cQ:=L (s hl (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dh:=L z0 (a hk (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def eu:=L z0 (a (m 6 hk) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def ev:=L z0 (a (m 12 hk) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def di:=L v15 (m 2 v4)
def dj:=L z0 v15
def ew:=L (a v4 (m 2 v7)) (m 2 v15)
def ey:=L (s hl (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def fy:=L v7 (a v4 v0)
def cz:=L (s hl (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cA:=L (s hl (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bE:=E hj hn
def bP:=L (m (-8) (k 256)) v13
def b2:=L hz v14
def bF:=L hq hj
def bQ:=L (m (-12) (k 256)) v13
def h:=T (a (a (a (a (a (a (a (a hm (m 9194488871 v6)) (m 140982461 v9)) (m 40000000200 v10)) (m (-3040205477) v11)) (m 10 v12)) (m 299493573 v13)) (m 49435939 v14)) (m 232884655 v15)) z0
def A:=L (n (k 256)) v13
def bp:=L (s v11 (k 256)) v8
def q:=L (a v0 v2) v6
def bv:=L (m (-12) (k 256)) v14
def dk:=L (s hB v0) v4
def b3:=L hz v15
def cl:=L hn v11
def cm:=E v8 v11
def cR:=E v11 hq
def cS:=L hB (m 3 v8)
def ez:=L (m 4 (k 256)) v11
def eA:=L (m 4 (k 256)) v8
def dl:=L v11 v4
def dm:=L (a (k 256) v6) v4
def fB:=L hn hj
def f3:=L (s (m 3 hj) (m 15 (k 256))) v14
def bq:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dn:=L (m 2 v2) v4
def V:=E v11 (k 256)
def fC:=L (m 4 (k 256)) v13
def dp:=L (m 9 (k 256)) v14
def f4:=L hx v15
def eB:=E hj hq
def cT:=L (m (-4) (k 256)) v15
def fE:=L (a (k 230) z1) v4
def fF:=L (s v4 v6) (m 2 (k 115))
def f5:=L (m 2 (a (k 115) z1)) (s v4 v6)
def fG:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def fH:=L v15 (a z1 (s v15 v16))
def W:=L (a v2 (m 3 v5)) v16
def fI:=L hj z0
def fJ:=L (a (m (-12) (k 256)) (m 3 hj)) v14
def cU:=L (a hB v16) (a v7 v4)
def fL:=L (a hz (m 1 hj)) v15
def cB:=L (a (a hy v16) v6) v9
def eC:=L v7 v4
def fM:=L (m 5 (k 256)) hj
def bR:=L (m (-4) (k 256)) v14
def cC:=L (m 7 (k 256)) hj
def f6:=L (m (-5) (k 256)) v14
def cV:=L hv v16
def fN:=L v16 (k 256)
def dq:=L hn v13
def f7:=L hn v14
def fQ:=L v16 hn
def bS:=L (m 0 (k 256)) v15
def f8:=L v16 (s (m 4 v11) (k 256))
def fR:=L (a v4 z1) v7
def I:=E v7 (s (a hB v16) v4)
def fS:=L (m (-9) (k 256)) v14
def eD:=E v16 z1
def fT:=E hj (m 4 (k 256))
def bG:=L hs v15
def bT:=L z0 v16
def cD:=E hj (m 5 (k 256))
def fV:=L (a (k 165) z1) v3
def fW:=L (a z0 z1) v0
def eE:=L (m 2 (a (k 89) z1)) (s v4 v6)
def fX:=L v16 z1
def fY:=L (k 2) v16
def f9:=L hp hr
def cE:=L (a v2 v5) z1
def bw:=G (m 2 (s (m 3 v4) hB)) (a (m 3 (s v16 v0)) v6)
def bH:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ca:=E hj hx
def dr:=L (a (s ho (m 18 v10)) (m 10 v5)) v9
def cb:=L hA v15
def eF:=L hr hp
def ds:=L (s v4 v6) (m 2 (k 85))
def fa:=L (a (k 170) z1) v4
def fZ:=L v3 (k 213)
def g0:=L (a (k 798) z1) v9
def cs:=L (s hw (m 20 hp)) (m 2 v9)
def g2:=L v9 (k 834)
def eG:=L (a (k 213) z1) v3
def fb:=L (a (k 834) z1) v9
def dt:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def eH:=L (m 2 (a (k 85) z1)) (s v4 v6)
def du:=L (s hw (m 20 hr)) (m 2 v9)
def g3:=L (a z0 z1) v16
def dv:=L hp z0
def dw:=L (s (s (a ho (m 35 v6)) (k 25)) (m 21 v0)) v9
def cW:=L (m (-8) (k 256)) v14
def fc:=L (k 2) hr
def dx:=L (m 8 (k 256)) hj
def cF:=E v11 hn
def g5:=L hj (m 9 (k 256))
def g6:=E hj (m 10 (k 256))
def dy:=L (m 11 (k 256)) hj
def g7:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g8:=L hj (m 15 (k 256))
def g9:=E hj (m 16 (k 256))
def ga:=L (m 17 (k 256)) hj
def gc:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def cn:=L (m 4 (s (s (a v16 hB) v7) v4)) v17
def gd:=L v17 (k 256)
def gf:=L v17 hn
def gg:=L v17 hq
def gh:=L (m 2 v5) (a v4 v0)
def cX:=L (s v17 (k 256)) v13
def gi:=L (s v16 (k 256)) v13
def fd:=L (a hs (m 2 v16)) v15
def dz:=L (a hA (m 3 v17)) v14
def ff:=L hv v17
def gj:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def gk:=L (m 4 v11) v13
def fg:=L (a hs (m 2 v17)) v15
def fh:=L (a hA (m 3 v18)) v14
def gl:=L (m 4 (s (s (a v16 hB) v7) v4)) v18
def gm:=L (s v18 (k 256)) v13
def eI:=L hv v18
def fi:=L (a hs (m 2 v18)) v15
def gn:=L v18 (s (m 4 v11) (k 256))
def go:=L (m 4 v11) v18
def i:Int:=140982461
def w:Int:=598987146
def x:Int:=465769310
def y:Int:=98871878
def B:Int:=395177232
def J:Int:=2261393448
def b7:Int:=232884655
def b8:Int:=299493573
def b9:Int:=49435939
def bb:=-2439144034
def bc:Int:=1409824610
def bd:Int:=197588616
def be:Int:=4135889906
def bf:Int:=1164423275
def bg:Int:=1497467865
def bh:Int:=247179695
def bi:Int:=281964922
def bj:Int:=75864110494
def bm:Int:=15991078458
def bs:Int:=2067944953
def bt:Int:=37932055247
def bx:Int:=8271779812
def bz:Int:=11302707386
def bA:Int:=148307817
def bB:Int:=19209173880
def bI:Int:=698653965
def bJ:Int:=704912305
def bK:Int:=898480719
def bL:Int:=987943080
def bU:Int:=16956191006
def bV:Int:=27293785844
def bW:Int:=3392090172
def bX:Int:=592765848
def bY:Int:=80000000400
def cc:Int:=12073341090
def cd:Int:=200000001000
def ce:Int:=2439144034
def cf:Int:=2687563448
def cg:Int:=3078055133
def ch:Int:=422947383
def ci:Int:=4688389677
def co:Int:=1475190625
def cp:Int:=6524825345
def cq:Int:=7745027704
def cu:Int:=1130696724
def cv:Int:=1194469580
def cw:Int:=2325166304
def cx:Int:=38333682870
def cI:Int:=1029319424
def cJ:Int:=2160016148
def cK:Int:=2632481372
def cL:Int:=2665179743
def cM:Int:=40000000200
def cN:Int:=5639298440
def cO:Int:=7995539229
def cP:Int:=82575078
def cZ:=-15991078458
def d0:Int:=11396296558
def d1:Int:=1527519040
def d2:Int:=15625765140
def d3:Int:=165150156
def d4:Int:=21535503
def d5:Int:=2328846550
def d6:Int:=25555788580
def d7:Int:=25612231840
def d8:Int:=320152898
def d9:Int:=3583408740
def da:Int:=3948722058
def db:Int:=5330359486
def dc:Int:=5653483620
def dd:Int:=63889471450
def de:Int:=9868772270
def dC:=-7756097216
def dD:Int:=0xeb810e8e4a
def dE:Int:=10293194240
def dF:Int:=113796165741
def dG:Int:=1186462536
def dH:Int:=1197974292
def dI:Int:=12312220532
def dJ:Int:=1334770353
def dK:Int:=14733684187
def dL:Int:=154074172460
def dM:Int:=16789574687
def dN:Int:=17708984159
def dO:Int:=1975886160
def dP:Int:=197743756
def dQ:Int:=20476810515
def dR:Int:=21600161480
def dS:Int:=24146682180
def dT:Int:=286957828126
def dU:Int:=2876092480
def dV:Int:=3040205477
def dW:Int:=30528811548
def dX:Int:=31982156916
def dY:Int:=3806526447
def dZ:Int:=38185794674
def e0:Int:=400000002000
def e1:Int:=4329389980
def e2:Int:=44305265088
def e3:Int:=494359390
def e4:Int:=5059403646
def e5:Int:=5075371220
def e6:Int:=5375126896
def e7:Int:=5452130592
def e8:Int:=54587571688
def e9:Int:=5589231720
def ea:Int:=6203834859
def eb:Int:=6287885685
def ec:Int:=64041256656
def ed:Int:=7187845752
def ee:Int:=790354464
def ef:Int:=7977554900
def eg:Int:=8000015970
def eh:Int:=8086326471
def ei:Int:=8178195888
def ej:Int:=931538620
def ek:Int:=9376779354
def el:Int:=95211393350
def em:Int:=9986466700
def eO:=-14634864204
def eP:=-29269728408
def eQ:=-514659712
def eR:=-5990182570
def eS:=-987943080
def eT:Int:=109566691911
def eU:Int:=116616421536
def eV:Int:=131116197280
def eW:Int:=151728220988
def eX:Int:=199483148928
def eY:Int:=275155630731
def eZ:Int:=910369325928
@[reducible] def c0:List FQ.C:=[p [fo,fp] [1,1],p [fO,gp] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eJ,eM,gL] [4,1,1],p [eJ,eM,gU] [4,1,1],p [eJ,eM,h5] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [hf,fq] [1,1],p [ft,fx] [1,1],p [f1,f2] [1,1],p [f2,f1] [1,1]]
@[reducible] def c3:List FQ.C:=[p [ck,fz,fA,fD,fK,fP,fU] [10,12,-6,1,-6,2,10],p [ck,b,g1,g4,gb,fe] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [d,dA,b6,fj,gq,gr,gs,gu] [3,3,5,6,1,-1,1,9],p [ck,gv,fj,gw,gx,fk,br,fe] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c5:List FQ.C:=[p [d,b,eK,cG,gy,gz,gA,gB,gC] [1,51,43,2,2,1,4,-1,1],p [d,dA,b6,cG,eL,dB,fl,eN,gD] [14,6,1,2,2,2,5,-1,1],p [d,dA,b6,cG,eL,dB,fl,eN,gE] [14,6,1,2,2,2,5,-1,1],p [d,dA,b6,cG,eL,dB,eN,gF,gG] [56,24,4,8,8,8,-4,-1,20],p [ck,gH,gI,fm,gJ,gK,cH,gM] [14,4,12,8,-3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [ck,b,eK,cG,b4,gN,gO,gP,gQ,gR] [10,14,6,6,2,2,12,-6,1,10],p [d,b,b6,gS,dB,gT,gV,gW,gX,gY] [14,6,2,2,12,6,-6,1,16,6],p [ck,b,b6,cG,gZ,h0,h1,h2,h3,cH] [8,8,4,4,12,2,-6,1,10,8],p [ck,b,eK,h4,h6,h7,h8,h9,fk,ha] [20,42,42,25,50,-10,15,1,5,2],p [ck,hb,fm,hc,hd,he,cY,hg,hh,hi] [336,76,152,23,8,8,168,412,16,164]]
@[reducible] def c7:List FQ.C:=[p [j,e,d,b,o,t,c,b1,ct,bn,N,df,fr,g,ba,fs] [1,bd,3745019719,cu,10,i,cM,2805538005,1330351101,2805538405,d9,400,-2058638448,b8,b9,b7],p [j,e,l,d,b,z,o,t,c,f,bM,en,df,f0,eo,fu] [2,B,w,15209337684,4369614884,2108221436,20,bi,bj,be,15438596492,842153172,10380001248,2533714265,y,x],p [j,e,l,d,b,z,t,c,f,bM,en,df,f0,eo,bk,cr] [2,B,w,15209337684,4369614884,2108221436,bi,bj,be,15438596492,842153172,10380001248,2533714265,y,20,x],p [j,e,l,d,b,z,o,t,c,f,bM,en,df,eo,fv,fw] [2,B,w,15209337684,4369614884,2108221436,20,bi,bj,be,15438596492,842153172,10380001248,y,2067944955,x]]
@[reducible] def c8:List FQ.C:=[p [j,e,l,r,b6,bl,b4,b,o,ep,bn,N,M,b0,cj,er,D] [2,B,w,10667269299,32013271272,6767152880,2021152991,J,20,bc,611328381,24084712800,-3848968644,y,74924631804,bi,x],p [j,e,l,bo,b,o,b5,c,bC,f,bD,bM,M,b0,cy,U,D] [3,bX,bK,4124057225,bW,30,bB,eT,da,7049729625,i,15085115455,dC,bA,bB,23248567415,bI],p [j,e,l,d,b,o,c,bD,M,b0,cy,br,bN,bu,bZ,bO,D] [3,bX,bK,4124058425,bW,30,eU,i,dC,bA,bB,cx,bB,14099459250,23157894738,42367069818,bI],p [j,e,l,r,d,b6,b4,b,o,b5,c,f,N,M,b0,es,D] [2,B,w,892080953,5248,dU,cK,J,20,bc,bj,be,d2,bb,y,i,x],p [j,e,l,r,d,b6,b4,b,o,b5,c,f,N,M,b0,D,et] [2,B,w,7236291698,5248,dU,cK,J,20,bc,bj,be,d2,bb,y,x,i],p [j,e,l,d,b4,b,o,b5,c,f,N,M,b0,D,cY,U,dg] [2,B,w,5248,e7,J,20,bc,bj,be,em,bb,y,x,1222655962,5582855180,i],p [j,e,l,d,b4,b,o,c,f,N,M,b0,cQ,D,cY,U,dh] [4,ee,dH,2819659716,13723910404,4522786896,40,eW,bx,19972933400,-4878288068,dP,i,ej,3150224229,11165710360,i],p [j,e,l,d,b4,b,o,b5,c,f,N,M,b0,D,cY,U,eu] [12,2371063392,3593922876,31488,32712783552,13568360688,120,cN,455184662964,24815339436,59918800200,eO,593231268,2794615860,4516286552,33497131080,i],p [j,e,l,r,d,b4,b,o,b5,c,f,N,M,b0,D,U,ev] [24,4742126784,ed,2246023776,62976,65425567104,27136721376,240,cN,eZ,49630678872,eV,eP,dG,e9,44437068400,i],p [j,e,l,d,b,o,c,M,b0,cQ,D,cY,br,bN,bu,bO,cH] [2,B,w,d0,J,20,bY,bb,y,i,x,dK,d6,4229473830,bx,21077895732,4347168260],p [j,e,l,r,d,b6,b4,b,o,c,f,N,M,b0,D,di,et] [2,B,w,7236291698,1409829858,dU,cK,J,20,bj,be,d2,bb,y,x,bc,i],p [j,e,l,r,d,b6,b,o,c,b1,bn,N,M,b0,D,di,dg] [2,B,w,4229474630,1409829858,5321406004,J,20,bY,cK,e7,em,bb,y,x,bc,i],p [j,e,l,r,b4,dj,b,o,c,f,bn,N,M,b0,cQ,D,dh] [80,15807089280,23959485840,80373790825,120526208740,42294895740,90455737920,800,3089828329040,110171686960,55263909280,455851862320,-97565761360,3954875120,2114734291,18630772400,3524564149],p [j,e,l,r,d,b4,b,o,c,f,bn,N,M,b0,D,di,eu] [12,2371063392,3593922876,12232278988,5639329928,15964218012,13568360688,120,471933228504,8066773896,16748565540,59918800200,eO,593231268,2794615860,cN,i],p [j,e,l,r,d,b4,b,o,c,f,bn,N,M,b0,D,di,ev] [24,4742126784,ed,24464557976,5639361416,43207032904,27136721376,240,932587860128,27412144672,22218534200,eV,eP,dG,e9,cN,i],p [j,e,l,d,dj,b,o,c,bC,f,bn,N,M,b0,ew,ey,D] [2,B,w,3648,1600,J,20,77245711874,1955789897,2754288526,1381601380,11396292910,bb,y,2114736115,i,x],p [j,e,l,b4,b,o,b5,c,f,ct,N,fy,M,b0,U,D,et] [2,B,w,2632476124,J,20,bc,75864113118,4135887282,5248,8389468194,7236296946,bb,y,11596501412,x,i],p [j,e,l,r,d,b4,b,o,c,f,N,M,b0,cz,U,D,dh] [22,4346949552,6588858606,9812890483,4229531558,59973436512,24875327928,220,834505215434,45494788966,121129730580,-26830584374,1087590658,ch,38854213220,5123462410,1127859688],p [j,e,l,b4,b,o,b5,c,bC,f,ct,N,M,b0,U,D,eu] [12,2371063392,3593922876,28196497000,13568360688,120,cN,455184678708,4516255064,24815323692,31488,59918800200,eO,593231268,33497131080,2794615860,i],p [j,e,l,r,d,b4,b,o,b5,c,f,N,M,b0,U,D,ev] [24,4742126784,ed,2246023776,62976,65425567104,27136721376,240,cN,eZ,49630678872,eV,eP,dG,44437068400,e9,i],p [j,e,l,d,b,o,c,bD,M,b0,cz,br,bN,bu,bZ,bO,D] [5,bL,bg,26509475119,dc,50,eX,d4,eR,bh,d8,dd,d7,20937875566,36995726740,64208725070,bf],p [j,e,l,b4,b,o,b5,c,bC,f,ct,N,M,b0,U,D,dg] [2,B,w,4229474630,J,20,bc,75864113118,1222650714,4135887282,5248,em,bb,y,5582855180,x,i],p [j,e,l,r,d,b4,b,o,c,f,N,M,b0,cA,U,D,dh] [20,3951772320,5989871460,11035546445,52480,54521305920,22613934480,200,758641104940,41358899060,113962913100,-24391440340,988718780,ch,27632059600,4657693100,986877227],p [j,e,l,d,b,o,c,M,b0,cA,br,bN,bu,bZ,bO,cH,D] [2,B,w,d0,J,20,bY,bb,y,i,d6,de,bx,dK,26717194172,d1,x],p [j,e,l,r,b6,bl,b4,b,o,ep,bn,N,bE,bP,cj,er,b2] [2,B,w,10667269299,32013271272,6767152880,2021152991,J,20,bc,611328381,24084712800,-3848968644,y,74924631804,bi,x],p [j,e,l,bo,b,o,b5,c,bC,f,bD,bM,bE,bP,cy,U,b2] [3,bX,bK,4124057225,bW,30,bB,eT,da,7049729625,i,15085115455,dC,bA,bB,23248567415,bI],p [j,e,l,d,b,o,c,bD,bE,bP,cy,br,bN,bu,bZ,bO,b2] [3,bX,bK,4124058425,bW,30,eU,i,dC,bA,bB,cx,bB,14099459250,23157894738,42367069818,bI],p [j,e,l,r,d,b6,b4,b,o,b5,c,f,N,bE,bP,es,b2] [2,B,w,892080953,5248,dU,cK,J,20,bc,bj,be,d2,bb,y,i,x],p [j,e,l,bo,d,b,o,b5,c,b1,bM,bn,N,bE,bP,cQ,b2] [2,B,w,1796843679,3137546904,J,20,4229473830,bY,bx,317892436,bx,4347168260,bb,y,i,x],p [j,e,l,d,dj,b,o,c,bC,f,bn,N,bE,bP,ew,ey,b2] [2,B,w,3648,1600,J,20,77245711874,1955789897,2754288526,1381601380,11396292910,bb,y,2114736115,i,x],p [j,e,l,bo,d,b,o,b5,c,bC,f,bD,bE,bP,cz,U,b2] [5,bL,bg,24011465350,897243279,dc,50,d7,189014211145,12984261390,10468937783,d4,eR,bh,d8,dd,bf],p [j,e,l,d,b,o,c,bD,bE,bP,cz,br,bN,bu,bZ,bO,b2] [5,bL,bg,26509475119,dc,50,eX,d4,eR,bh,d8,dd,d7,20937875566,36995726740,64208725070,bf]]
@[reducible] def c9:List FQ.C:=[p [j,e,l,bo,b,o,b5,c,f,ct,bM,N,bE,bP,cA,U,b2] [2,B,w,2301909211,J,20,de,78590175790,bc,e7,5452125344,d1,bb,y,i,17048625156,x],p [j,e,l,d,b,o,c,bE,bP,cA,br,bN,bu,bZ,bO,cH,b2] [2,B,w,d0,J,20,bY,bb,y,i,d6,de,bx,dK,26717194172,d1,x],p [j,e,l,r,b6,bl,b4,b,o,ep,bn,N,bF,bQ,cj,er,b2] [2,B,w,10667269299,32013271272,6767152880,2021152991,J,20,bc,611328381,24084712800,3848968644,y,74924631804,bi,x],p [j,e,l,bo,b,o,b5,c,bC,f,bD,bM,bF,bQ,cy,U,b2] [3,bX,bK,4124057225,bW,30,bB,eT,da,7049729625,i,15085115455,7756097216,bA,bB,23248567415,bI],p [j,e,l,d,b,o,c,bD,bF,bQ,cy,br,bN,bu,bZ,bO,b2] [3,bX,bK,4124058425,bW,30,eU,i,7756097216,bA,bB,cx,bB,14099459250,23157894738,42367069818,bI],p [j,e,l,r,d,b6,b,o,b5,c,f,bn,N,bF,bQ,es,b2] [2,B,w,3524562325,5248,8141055224,J,20,bc,78496591866,1503408534,cK,d2,ce,y,i,x],p [j,e,l,bo,d,b,o,b5,c,b1,bM,bn,N,bF,bQ,cQ,b2] [2,B,w,1796843679,3137546904,J,20,4229473830,bY,bx,317892436,bx,4347168260,ce,y,i,x],p [j,e,l,d,dj,b,o,c,bC,f,bn,N,bF,bQ,ew,ey,b2] [2,B,w,3648,1600,J,20,77245711874,1955789897,2754288526,1381601380,11396292910,ce,y,2114736115,i,x],p [j,e,l,bo,d,b,o,b5,c,bC,f,bD,bF,bQ,cz,U,b2] [5,bL,bg,24011465350,897243279,dc,50,d7,189014211145,12984261390,10468937783,d4,5990182570,bh,d8,dd,bf],p [j,e,l,d,b,o,c,bD,bF,bQ,cz,br,bN,bu,bZ,bO,b2] [5,bL,bg,26509475119,dc,50,eX,d4,5990182570,bh,d8,dd,d7,20937875566,36995726740,64208725070,bf],p [j,e,l,bo,b,o,b5,c,f,ct,bM,N,bF,bQ,cA,U,b2] [2,B,w,2301909211,J,20,de,78590175790,bc,e7,5452125344,d1,ce,y,i,17048625156,x],p [j,e,l,d,b,o,c,bF,bQ,cA,br,bN,bu,bZ,bO,cH,b2] [2,B,w,d0,J,20,bY,ce,y,i,d6,de,bx,dK,26717194172,d1,x],p [h,A,bo,d,b,z,g,t,c,f,bp,bk,q,M,bv,dk,b3] [1,b8,cp,cq,cw,cv,10,i,bt,bs,bd,7818102111,eg,cP,b9,db,b7],p [h,A,d,bl,b,z,g,t,c,f,q,M,bv,dk,cl,cm,b3] [1,b8,cq,cp,cw,cv,10,i,bt,bs,co,cP,b9,db,7818102111,-197588616,b7],p [h,A,d,bl,b,z,g,t,c,f,q,M,bv,dk,cR,cS,b3] [1,b8,cq,cp,cw,cv,10,i,bt,bs,co,cP,b9,db,-7752239239,65862872,b7],p [h,A,bo,d,b,z,g,t,c,f,q,M,bv,dk,ez,eA,b3] [1,b8,cp,cq,cw,cv,10,i,bt,bs,eg,cP,b9,db,7620513495,bd,b7],p [h,d,bl,b,z,g,t,c,f,bp,q,dl,dm,fB,f3,ba,b3] [1,13075387190,4037082720,cw,cv,10,i,bt,bs,bd,3962933250,2842616861,2487742625,65732739,b9,b8,b7],p [h,e,d,b,z,g,t,c,b1,ct,q,bq,dn,V,fC,dp,f4] [1,bd,6550561845,cJ,cI,10,i,cM,3721,4135893627,5611084252,d3,1194465859,dV,b8,b9,b7],p [h,e,A,d,b,z,g,t,b1,f,V,eB,b2,cT,fE,U,fF] [1,bd,b8,e5,cw,cv,10,i,bj,cM,dV,cP,b9,b7,6805550111,eg,co],p [h,e,A,r,d,b,z,g,t,c,f,V,eB,b2,cT,U,f5] [1,bd,b8,6805550111,e5,cw,cv,10,i,bt,bs,dV,cP,b9,b7,eg,db]]
@[reducible] def c10:List FQ.C:=[p [j,e,l,b4,b,o,b5,c,fG,bC,f,fH,N,M,b0,U,D,dg] [2,B,w,4229474630,J,20,1409819362,bj,5248,1222655962,be,5248,em,bb,y,5582855180,x,i],p [h,A,r,d,b,z,g,t,c,b1,W,bp,bk,q,fI,fJ,cU,fL] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,bL,17769072611,cf,1172092773,bh,bm,bf],p [h,A,r,d,b,z,g,t,c,b1,W,bp,bk,q,M,bv,cU,b3] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,bL,17769072611,cf,cg,bh,bm,bf],p [h,A,r,d,b,z,g,t,c,b1,W,q,M,bv,cU,cl,cm,b3] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cg,bh,bm,17769072611,eS,bf],p [h,A,r,d,b,z,g,t,c,b1,W,q,M,bv,cU,cR,cS,b3] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cg,bh,bm,-17439758251,329314360,bf],p [h,A,r,d,b,z,g,t,c,b1,W,q,M,bv,cU,ez,eA,b3] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cg,bh,bm,16781129531,bL,bf],p [h,A,d,bl,b,g,c,cB,f,W,bp,q,dl,dm,eC,f3,bF,b3] [2,w,33850470996,20582791084,J,20,76287057877,bi,3712942523,bi,B,4691032574,5685233722,1458686402,10550396544,y,1889864902,x],p [h,A,d,bl,b,g,c,cB,f,W,bp,q,dl,dm,eC,fM,bR,b3] [2,w,33850470996,20582791084,J,20,76287057877,bi,3712942523,bi,B,4691032574,5685233722,1458686402,10550396544,1593249268,y,x],p [h,A,d,bl,b,g,c,cB,f,W,bp,q,dl,dm,eC,cC,bv,b3] [2,w,33850470996,20582791084,J,20,76287057877,bi,3712942523,bi,B,4691032574,5685233722,1458686402,10550396544,1593249268,y,x],p [h,e,d,bl,b,z,g,t,c,f,bk,q,bq,ba,f6,cV,fN,cT] [1,bd,cq,cp,cJ,cI,10,i,bt,bs,7620513495,co,d3,b8,b9,cL,cL,b7],p [h,e,d,bl,b,z,g,t,c,f,bk,q,bq,dq,f7,cV,fQ,bS] [1,bd,cq,cp,cJ,cI,10,i,bt,bs,7620513495,co,d3,b8,b9,cL,cL,b7],p [h,e,d,bl,b,z,g,t,c,f,q,bq,V,dq,dp,cV,f8,bS] [1,bd,cq,cp,cJ,cI,10,i,bt,bs,co,d3,dV,b8,b9,cL,cL,b7],p [h,e,b6,b,z,g,t,c,b1,W,bk,q,fR,I,bE,ba,fS,b3] [2,B,11932394331,9017373838,6755980390,20,bi,bY,14269860491,7513880101,8947349248,2950381250,5587243589,-7513880101,2348670771,w,y,x],p [h,e,A,d,b,g,c,cB,q,I,V,eB,b2,cT,br,eD,bu,f5] [1,bd,b8,20026853361,cu,10,cM,i,15738529692,5275198272,13590602021,-796624634,b9,b7,-2960635402,5134215811,be,14122356606],p [h,e,r,d,b,z,g,t,c,b1,W,bk,q,I,fT,ba,D,bG] [5,bL,ci,cc,bU,bz,50,bJ,cd,bV,bm,16781129531,cf,cZ,cg,bg,bh,bf],p [h,e,A,bl,bT,b,g,t,b1,f,bk,q,I,cD,cr,bS,fV,fW] [4,ee,dH,45210814660,bx,4522786896,40,563929844,303456441976,160000000800,4382737716,5900762500,-8271779812,3592714845,dP,ej,22605414772,85746697000],p [h,e,A,r,d,b,z,g,t,W,I,V,cD,cr,bS,eE,U,cj] [9,1778297544,2695442157,40570501469,33270671262,25062386642,14886116126,90,1268842149,12407669718,-12407669718,2546509857,2811120655,444923451,2095961895,bV,43048914388,360000001800],p [h,e,A,r,d,b,g,t,c,f,I,V,cD,cr,bS,eE,U,fX] [1,bd,b8,12777898011,8658779960,cu,10,i,bt,bs,d9,10207022957,eQ,b9,b7,bz,12777894290,d9],p [h,e,A,r,d,b,z,g,t,c,f,bk,I,cD,cr,bS,U,fY] [5,bL,bg,7375953125,9385777642,bU,bz,50,bJ,189660276235,10339724765,16781129531,cZ,cg,bh,bf,18678641906,bm],p [h,e,A,bo,b6,bl,b,z,g,c,cB,f,bk,I,cD,cr,bS,f9] [2,B,w,63551616880,45480540410,1691784284,27945525006,25684131558,20,bj,bi,be,60139622254,-33110016604,11248816511,y,x,33391981526],p [h,e,A,d,b,g,t,c,q,I,V,cD,cr,bS,eE,br,eD,bu] [1,bd,b8,21436677971,cu,10,i,cM,12777898011,d9,10207022957,eQ,b9,b7,bz,-3721,d9,be],p [h,e,d,b,g,cE,W,q,bw,I,bH,V,ca,ba,bR,cj,dr,cb] [27,5334892632,ec,dW,270,dQ,dN,dL,el,dT,dZ,eY,-51961076694,eh,dJ,dD,dY,eb],p [h,e,b,g,c,f,I,V,ca,ba,bR,eF,cb,ds,fa,U,fZ,g0] [1,bd,cu,10,bt,bs,e1,11698985437,-1783502517,b8,b9,e1,b7,10133970585,18599250471,8448504310,e5,i],p [h,e,bo,bT,b,g,c,f,V,ba,bR,cs,ca,cb,ds,U,g2,eG] [21,4149360936,55342908049,43293899800,23744631204,210,796573160187,43426844013,63844315017,6289365033,1038154719,e1,8005041933,4890577755,86321911174,268335780090,5698148279,248427182740],p [h,bT,b,g,c,f,bp,I,V,ca,ba,bR,eF,cb,ds,fa,U,fb] [1,e5,cu,10,bt,bs,bd,-745981240,1350654381,eQ,b8,b9,e1,b7,10133970585,8448508031,8448504310,i],p [h,e,r,d,b,g,c,f,I,V,ca,ba,bR,dt,cs,cb,eH,U] [2,B,8402511842,d0,J,20,bj,be,7107970265,20296351484,bb,w,y,5698145655,i,x,11150276247,d6],p [h,e,d,b,g,c,q,I,V,ca,ba,bR,cs,cb,eH,br,eD,bu] [2,B,42591391020,J,20,bY,31195094462,12806115920,31692642794,bb,w,y,i,x,28244713212,-5639305882,11396291310,bx],p [h,e,bo,d,b,g,c,f,I,V,ca,ba,bR,du,U,cb,eG,g3] [2,B,2688917190,17035594998,J,20,bj,be,-2726065296,628280362,2148813575,w,y,i,28375437800,x,18351830436,1316240686],p [h,e,d,bT,b,g,c,f,bk,I,ca,ba,bR,f9,U,cb,eG,fb] [16,3161417856,162143529360,27186356748,18091147584,160,606912883952,33087119248,29332475864,-38987881748,18796431255,4791897168,790975024,11801525000,216247833640,3726154480,108123946588,2255719376],p [h,e,r,d,b,g,c,f,q,bw,I,V,ca,ba,bR,dv,dw,cb] [3,bX,ef,e4,bW,30,dF,ea,cx,dM,e2,30572847859,-5773452966,bK,bA,ei,ch,bI],p [h,e,A,d,b,g,cE,W,q,bw,I,bH,V,cC,cW,cj,dr,b3] [27,5334892632,eh,ec,dW,270,dQ,dN,dL,el,dT,dZ,eY,51961076694,dJ,dD,dY,eb],p [h,e,A,b6,bT,b,g,c,f,bw,I,bH,V,cC,cW,cs,b3,ds] [2,B,w,11048012016,5248,J,20,bj,be,748448803,3655165771,9150950149,10396947284,ce,y,i,x,3698830053]]
@[reducible] def c11:List FQ.C:=[p [h,e,A,d,b,g,c,f,q,I,V,cC,cW,dt,eF,cs,b3,eH] [4,ee,dH,48174255169,4522786896,40,eW,bx,42534938791,14215940530,40592702968,4878288068,dP,2819652941,8576638369,bi,ej,22300552494],p [h,e,A,d,bT,b,g,c,f,bw,I,V,cC,cW,fc,du,U,b3] [6,1185531696,1796961438,2908012930,da,6784180344,60,227592331482,12407669718,18351830436,46877295420,38588501958,7317432102,296615634,3428359622,ch,88554673022,1397307930],p [h,e,A,r,d,b,g,c,f,q,bw,I,V,cC,cW,dv,dw,b3] [3,bX,bK,ef,e4,bW,30,dF,ea,cx,dM,e2,30572847859,5773452966,bA,ei,ch,bI],p [h,e,A,d,b,g,cE,W,q,bw,I,bH,V,bv,dx,cj,dr,b3] [27,5334892632,eh,ec,dW,270,dQ,dN,dL,el,dT,dZ,eY,dJ,51961076694,dD,dY,eb],p [h,e,A,r,d,b6,b,g,c,f,I,bH,V,bv,dx,dt,cs,b3] [2,B,w,968994344,3962779060,4178281412,J,20,bj,be,3391211516,7433517498,12862833986,y,ce,1981386906,i,x],p [h,e,A,d,bT,b,g,c,f,bw,I,V,bv,dx,fc,du,U,b3] [6,1185531696,1796961438,2908012930,da,6784180344,60,227592331482,12407669718,18351830436,46877295420,38588501958,296615634,7317432102,3428359622,ch,88554673022,1397307930],p [h,e,A,r,d,b,g,c,f,q,bw,I,V,bv,dx,dv,dw,b3] [3,bX,bK,ef,e4,bW,30,dF,ea,cx,dM,e2,30572847859,bA,5773452966,ei,ch,bI],p [h,A,r,d,b,z,g,t,c,b1,W,q,I,cF,cm,D,bG,g5] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cZ,-17769072611,eS,bh,bf,cg],p [h,r,d,b,z,g,t,c,b1,W,q,I,cF,cm,D,bG,g6,ba] [5,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cZ,-17769072611,eS,bh,bf,cg,bg],p [h,A,d,b,g,cE,W,q,bw,I,bH,cF,cm,D,bG,dy,cj,dr] [27,eh,ec,dW,270,dQ,dN,dL,el,dT,dZ,269820738099,-5334892632,dJ,eb,51961076694,dD,dY],p [h,A,r,d,b6,b,g,c,f,I,bH,cF,cm,D,bG,dy,dt,cs] [2,w,968994344,3962779060,4178281412,J,20,bj,be,3391211516,7433517498,12467656754,-395177232,y,x,ce,1981386906,i],p [h,A,d,b,g,c,f,cE,q,I,bH,g7,cF,cm,D,bG,dy,du] [2,w,2112124184,J,20,78929771056,1070229344,6131321124,2112118936,-1409824610,5032999435,2400518063,12467656754,-395177232,y,x,ce,i],p [h,A,r,d,b,g,c,f,q,bw,I,cF,cm,D,bG,dy,dv,dw] [3,bK,ef,e4,bW,30,dF,ea,cx,dM,e2,29980082011,-592765848,bA,bI,5773452966,ei,ch],p [h,A,r,d,b,z,g,t,c,b1,W,q,I,cR,cS,D,bG,g8] [5,bg,ci,cc,bU,bz,50,bJ,cd,bV,bm,cf,cZ,-17439758251,329314360,bh,bf,cg],p [h,r,d,bT,b,z,g,t,c,f,bw,bH,cR,cS,D,bG,g9,ba] [24,40725981004,105844691268,15964218012,31803943386,4667222010,240,3383579064,eZ,49630678872,5321406004,72000143730,48517889576,1580708928,dG,e9,-10018222083,ed],p [h,A,r,b6,b,g,c,cB,f,q,bw,I,bH,cR,cS,D,bG,ga] [1,b8,1197044553,3483697788,cu,10,bt,i,bs,845892142,426763609,1421273288,3853924984,4043971873,65862872,b9,b7,796624634],p [h,A,r,d,bT,b,g,t,c,f,W,gc,I,bH,ez,eA,D,bG] [3,bK,7513530147,7468396526,224391872,9568006716,30,ch,115832278818,4167721782,1357408718,3087958272,-4669758862,6156110266,218901293,bX,bA,bI]]
@[reducible] def c12:List FQ.C:=[p [h,e,r,d,b,z,g,t,c,b1,W,bk,q,bq,ba,f6,cn,gd,cT] [10,dO,ek,dS,dR,dE,100,bc,e0,e8,dX,33562259062,e6,dI,2994935730,e3,cO,cO,d5],p [h,e,r,d,b,z,g,t,c,b1,W,bk,q,bq,dq,f7,cn,gf,bS] [10,dO,ek,dS,dR,dE,100,bc,e0,e8,dX,33562259062,e6,dI,2994935730,e3,cO,cO,d5],p [h,e,r,d,b,z,g,t,c,b1,W,bk,q,bq,dq,dp,cn,gg,bS] [10,dO,ek,dS,dR,dE,100,bc,e0,e8,dX,33562259062,e6,dI,2994935730,e3,cO,cO,d5],p [h,e,d,b,z,g,t,c,b1,W,gh,q,bq,dn,cX,V,dp,cn,f4] [2,B,7767255771,4320032296,2058638848,20,bi,bY,4791904610,2395948584,2937919335,2950381250,1128949840,3729551997,w,1288513786,y,w,x],p [h,d,bl,b,z,g,t,c,f,bp,q,bq,gi,cl,fd,dz,cV,f8,ff] [1,cq,cp,cJ,cI,10,i,bt,bs,bd,co,d3,b8,811665939,b7,b9,2516871926,1751609043,bA],p [h,r,d,gj,b,z,g,t,c,f,bp,bq,dn,cl,fd,dz,cV,gk,ff] [5,7375953125,19236084830,102197247,10595686246,4942202626,50,bJ,189660276235,10339724765,bL,825750780,20408828913,4058329695,bf,bh,d5,bg,741539085]]
@[reducible] def c13:List FQ.C:=[p [h,r,d,b,z,g,t,c,b1,W,bp,q,bq,ba,cX,cl,fg,fh,cn,gl] [10,ek,dS,dR,dE,100,bc,e0,e8,dX,dO,e6,dI,1140167771,1854767959,35538145222,d5,e3,6512461059,1483078170],p [h,r,d,b,z,g,t,c,b1,W,bp,q,bq,cX,gm,cl,fg,fh,cn,eI] [7,3371275789,19183013068,15120113036,7205235968,70,986877227,280000001400,34106696206,21019308516,1383120312,6955058586,8162487264,1994441959,102013052,26700970089,1630192585,346051573,5254827129,1140167771],p [h,d,b,z,g,t,c,b1,cE,W,bp,q,bq,cX,cl,fi,dz,eI,gn,cn] [1,2414339399,cJ,cI,10,i,cM,3583072479,2345345705,1791205560,bd,co,762218676,b8,2602871499,b7,b9,1172508443,706739133,447801390],p [h,d,bT,b,z,g,t,c,f,bp,q,bq,dn,cX,cl,fi,dz,eI,go,cn] [4,17930460126,7164822240,8640064592,4117277696,40,563929844,eW,bx,ee,5900762500,3048874704,8273102530,dH,10411485996,ej,dP,553482507,1309594733,1791205560]]
end _F549_1
private theorem _k31:FQ.allOk 1 _F549_1.c0=true:=by decide +kernel
private theorem _k32:FQ.allOk 2 _F549_1.c1=true:=by decide +kernel
private theorem _k33:FQ.allOk 3 _F549_1.c2=true:=by decide +kernel
private theorem _k34:FQ.allOk 6 _F549_1.c3=true:=by decide +kernel
private theorem _k35:FQ.allOk 7 _F549_1.c4=true:=by decide +kernel
private theorem _k36:FQ.allOk 8 _F549_1.c5=true:=by decide +kernel
private theorem _k37:FQ.allOk 9 _F549_1.c6=true:=by decide +kernel
private theorem _k38:FQ.allOk 15 _F549_1.c7=true:=by decide +kernel
private theorem _k39:FQ.allOk 16 _F549_1.c8=true:=by decide +kernel
private theorem _k40:FQ.allOk 16 _F549_1.c9=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _F549_1.c10=true:=by decide +kernel
private theorem _k42:FQ.allOk 17 _F549_1.c11=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _F549_1.c12=true:=by decide +kernel
private theorem _k44:FQ.allOk 19 _F549_1.c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x994a1r0:MixRules62 .psi 256 ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W3:=h.limit;have W4:=h.cz;have W6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·have mixZ:=rootZero73 (by decide) m2 mix (by decide)
   obtain ⟨m1,m9,u4,u0⟩:=mixZ
   exact FQ.f15 _k38 0 payContra73 T6 T8 W6 W4 T1 O8 un ue ezr erz kwz m2 u2 Q9 u0
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩
   ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨m0,m5⟩:=mixZ
    exact FQ.f16 _k39 0 payContra73 T6 T7 T2 T4 T5 T9 W6 W4 av ezr erz m2 u2 m1 m9 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.f16 _k39 1 payContra73 T6 T7 T3 W6 W4 W3 O8 re ut rb ez m2 u2 m9 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.f16 _k39 2 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 m9 m0 m5 p3 ve vr m6
   ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨m0,m5⟩:=mixZ
    exact FQ.f16 _k39 3 payContra73 T6 T7 T2 T8 T4 T9 W6 W4 W3 O8 ut erz m2 u2 u0 m5
   ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨m0,m5⟩:=mixZ
    rcases h.zero66 with m4|m4|m4|m4
    ·exact FQ.f1 _k31 0 m1 m4
    ·exact FQ.f3 _k33 0 m9 m4
    ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
     ·rcases h.zero67 with m8|m8|m8|⟨m8,k9⟩|m8|m8|m8
      ·exact FQ.f1 _k31 0 m1 m8
      ·exact FQ.f3 _k33 0 m9 m8
      ·exact FQ.f16 _k39 4 payContra73 T6 T7 T2 T8 T4 T9 W6 W4 W3 O8 ut erz m2 u2 m5 m8
      ·exact FQ.f16 _k39 5 payContra73 T6 T7 T8 T9 W6 W4 W3 O8 ut erz m2 u2 m5 m4 m3 k9
      ·exact FQ.f16 _k39 6 payContra73 T6 T7 T8 T9 W6 W4 O8 ut erz m2 u2 u0 m5 m4 m3 m8
      ·exact FQ.f16 _k39 7 payContra73 T6 T7 T8 T9 W6 W4 W3 O8 ut erz m2 u2 m5 m4 m3 m8
      ·exact FQ.f16 _k39 8 payContra73 T6 T7 T2 T8 T9 W6 W4 W3 O8 ut erz m2 u2 m5 m3 m8
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      exact FQ.f16 _k39 9 payContra73 T6 T7 T8 W6 W4 O8 m2 u2 u0 m5 m4 m3 u6 Q6 vr vw
    ·rcases h.zero67 with m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact FQ.f1 _k31 0 m1 m3
     ·exact FQ.f3 _k33 0 m9 m3
     ·exact FQ.f16 _k39 10 payContra73 T6 T7 T2 T8 T4 T9 W6 W4 O8 ut erz m2 u2 m5 m4 m3
     ·exact FQ.f16 _k39 11 payContra73 T6 T7 T2 T8 T4 W6 W4 O8 un ezr erz m2 u2 m5 m4 u6
     ·exact FQ.f16 _k39 12 payContra73 T6 T7 T2 T9 h.q.ha W6 W4 O8 ut ezr erz m2 u2 u0 m5 m3
     ·exact FQ.f16 _k39 13 payContra73 T6 T7 T2 T8 T9 W6 W4 O8 ut ezr erz m2 u2 m5 m4 m3
     ·exact FQ.f16 _k39 14 payContra73 T6 T7 T2 T8 T9 W6 W4 O8 ut ezr erz m2 u2 m5 m4 m3
   ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
    try simp only[TSpec62,psiSpec] at mixZ
    obtain ⟨m0,m5⟩:=mixZ
    exact FQ.f16 _k39 15 payContra73 T6 T7 T8 h.q.ha W6 W4 O8 re ut ezr erz m2 u2 u4 u0 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.noGPay with m3|⟨m3,u6⟩|m3
     ·exact FQ.f8 _k36 0 T2 T4 T5 W6 h.so az hz.hw m2 m3
     ·exact FQ.f1 _k31 0 m1 m3
     ·rcases h.zero67 with m8|m8|m8|⟨m8,k9⟩|m8|m8|m8
      ·exact FQ.f1 _k31 0 m1 m8
      ·exact FQ.f3 _k33 0 m9 m8
      ·exact FQ.f16 _k39 16 payContra73 T6 T7 T9 W6 W4 W3 O8 ut ue erz hz.hw m2 u2 m0 m6 m8
      ·exact FQ.f17 _k41 0 payContra73 T6 T7 T9 W6 W4 W3 O8 h.oddLimit re ut ay erz m2 u2 m0 m6 k9
      ·exact FQ.f16 _k39 17 payContra73 T6 T7 T2 T8 T9 W6 W4 O8 ut erz m2 u2 u0 m0 m6 m8
      ·exact FQ.f16 _k39 18 payContra73 T6 T7 T9 W6 W4 W3 O8 re ut ue erz m2 u2 m0 m6 m8
      ·exact FQ.f16 _k39 19 payContra73 T6 T7 T2 T8 T9 W6 W4 W3 O8 ut erz m2 u2 m0 m6 m8
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.f16 _k39 20 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 u0 m0 m5 p3 ve vr m6
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     rcases h.zero67 with m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
     ·exact FQ.f1 _k31 0 m1 m3
     ·exact FQ.f3 _k33 0 m9 m3
     ·exact FQ.f16 _k39 4 payContra73 T6 T7 T2 T8 T4 T9 W6 W4 W3 O8 ut erz m2 u2 m6 m3
     ·exact FQ.f16 _k39 21 payContra73 T6 T7 T9 W6 W4 W3 O8 re ut ue erz m2 u2 m0 m6 u6
     ·exact FQ.f16 _k39 22 payContra73 T6 T7 T2 T8 T9 W6 W4 O8 ut erz m2 u2 u0 m0 m6 m3
     ·exact FQ.f16 _k39 18 payContra73 T6 T7 T9 W6 W4 W3 O8 re ut ue erz m2 u2 m0 m6 m3
     ·exact FQ.f16 _k39 19 payContra73 T6 T7 T2 T8 T9 W6 W4 W3 O8 ut erz m2 u2 m0 m6 m3
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=rootOne73 (by decide) m2 mix (by decide)
     try simp only[TSpec62,psiSpec] at mixZ
     obtain ⟨m4,m6⟩:=mixZ
     exact FQ.f16 _k39 23 payContra73 T6 T7 T8 W6 W4 O8 m2 u2 u0 m0 m5 p3 ve vr vw m6
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩
   ·have mixZ:=pickZero73_2 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k39 24 payContra73 T6 T7 T2 T4 T5 T9 W6 W4 av ezr erz m2 u2 m1 m9 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k39 25 payContra73 T6 T7 T3 W6 W4 W3 O8 re ut rb ez m2 u2 m9 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k39 26 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 m9 m0 m5 p3 ve vr m6
   ·have mixZ:=pickZero73_2 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k39 27 payContra73 T6 T7 T2 T8 T4 T9 W6 W4 W3 O8 ut erz m2 u2 u0 m5
   ·have mixZ:=pickZero73_2 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k39 28 payContra73 T6 T7 T3 T8 W6 W4 W3 O8 un ez ezr erz m2 u2 u0 m5
   ·have mixZ:=pickZero73_2 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k39 29 payContra73 T6 T7 T8 h.q.ha W6 W4 O8 re ut ezr erz m2 u2 u4 u0 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k39 30 payContra73 T6 T7 T3 T8 W6 W4 W3 O8 re ut rb m2 u2 u0 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k39 31 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 u0 m0 m5 p3 ve vr m6
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 0 payContra73 T6 T7 T3 W6 W4 W3 O8 ut ue ez erz m2 u2 u0 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_2 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 1 payContra73 T6 T7 T8 W6 W4 O8 m2 u2 u0 m0 m5 p3 ve vr vw m6
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩
   ·have mixZ:=pickZero73_3 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k40 2 payContra73 T6 T7 T2 T4 T5 T9 W6 W4 av ezr erz m2 u2 m1 m9 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 3 payContra73 T6 T7 T3 W6 W4 W3 O8 re ut rb ez m2 u2 m9 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 4 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 m9 m0 m5 p3 ve vr m6
   ·have mixZ:=pickZero73_3 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k40 5 payContra73 T6 T7 T2 T8 T4 W6 W4 W3 O8 ut ezr erz m2 u2 u0 m5
   ·have mixZ:=pickZero73_3 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k40 6 payContra73 T6 T7 T3 T8 W6 W4 W3 O8 un ez ezr erz m2 u2 u0 m5
   ·have mixZ:=pickZero73_3 (by decide) m2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨m0,m5⟩
    ·exact FQ.f16 _k40 7 payContra73 T6 T7 T8 h.q.ha W6 W4 O8 re ut ezr erz m2 u2 u4 u0 m5
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 8 payContra73 T6 T7 T3 T8 W6 W4 W3 O8 re ut rb m2 u2 u0 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 9 payContra73 T6 T7 T8 W6 W4 O8 rb m2 u2 u0 m0 m5 p3 ve vr m6
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 10 payContra73 T6 T7 T3 W6 W4 W3 O8 ut ue ez erz m2 u2 u0 m0 m6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     have mixZ:=pickZero73_3 (by decide) m2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨m4,m6⟩
     ·exact FQ.f16 _k40 11 payContra73 T6 T7 T8 W6 W4 O8 m2 u2 u0 m0 m5 p3 ve vr vw m6
  ·have mixZ:=pickZero73_4 (by decide) m2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨m1,m9,u4⟩|⟨m1,m9,u4⟩|⟨m1,m9⟩
   ·exact FQ.f15 _k38 1 payContra73 T6 T7 T8 W6 h.so W4 T1 O8 ut ez kz kwz m2 u2 u4
   ·exact FQ.f15 _k38 2 payContra73 T6 T7 T8 W6 h.so T1 O8 ut ez kz kwz m2 u2 m9 u4
   ·exact FQ.f15 _k38 3 payContra73 T6 T7 T8 W6 h.so W4 T1 O8 ut ez kz kwz u2 m1 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.he.1,h.q.he.2,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,m2,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,u2,m1,m5,neg,aa]
    ·linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,h.q.he.1,h.q.he.2,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,m2,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,av,uk,cm,hg,ie,u2,m1,m5,neg]
   ·obtain ⟨m0,m5⟩:=jointFarLeft73 mix m2
    exact FQ.f17 _k41 1 payContra73 h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie m2 u2 m1 m5
  ·rcases hf with m1|m1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.f16 _k40 12 payContra73 h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg ie m2 u2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact FQ.f1 _k31 1 m0 m4
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f16 _k40 13 payContra73 h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie m2 u2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f16 _k40 14 payContra73 h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie m2 u2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f16 _k40 15 payContra73 h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie m2 u2 m1 m4 m6 k1
   ·rcases h.far1 hg more m2 with m0|m0
    ·obtain ⟨m4,m6,u9⟩:=jointFarOne73 mix m2 (by decide)
     exact FQ.f17 _k41 2 payContra73 h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie m2 u2 m1 u9
    ·rcases h.bucket hg with m4|⟨m4,m6⟩|⟨m4,m6⟩|⟨m4,m6⟩
     ·exact FQ.f1 _k31 1 m0 m4
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f17 _k41 3 payContra73 h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie m2 u2 m1 m0 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f17 _k41 4 payContra73 h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie m2 u2 m1 m4 m6 k1
     ·obtain ⟨m3,u6,k1⟩:=jointFarOne73 mix m2 (by decide)
      exact FQ.f17 _k41 5 payContra73 h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie m2 u2 m1 m4 m6 k1
  ·rcases id hp with m1|⟨m1,m9⟩|m1
   ·exact FQ.f3 _k33 1 m2 m1
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.f16 _k40 16 payContra73 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her m2 k6 m9 u3
    ·exact FQ.f3 _k33 2 m1 m0
   ·rcases jointFarTwo73 mix m2 hp (by decide) with ⟨m0,m5,u3⟩|⟨m0,m5⟩
    ·exact FQ.f3 _k33 3 m1 m0
    ·exact FQ.f17 _k41 6 payContra73 h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw k6 m1 m5
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.f17 _k41 7 payContra73 h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw m2 k6 m9
  ·obtain ⟨m1,m9⟩:=jointFarRest73 mix m2 (by decide) (by decide)
   exact FQ.f17 _k41 8 payContra73 h.q.hL h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw m2 u2 m9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T2:=h.q.he.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T8:=h.q.hi;have W4:=h.cz;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with m7|m7
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) m7 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6⟩:=mixCell
     exact FQ.f18 _k43 0 payContra73 T6 T2 T8 W6 W7 W4 T1 O8 un av hg ie hs hL wax1 m1 m4 m6
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.f17 _k41 9 payContra73 T6 T8 T5 W6 W7 W4 T1 O8 ut hg ie hs hL wax1 m1 m3 u6
     ·have m4:=m1
      obtain ⟨m3,u6⟩:=mixCell
      exact FQ.f2 _k32 0 hg m5 m3
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.f18 _k43 1 payContra73 T6 T2 T8 W6 W7 W4 T1 O8 un av hg ie hs wax1 wax3 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.f17 _k41 10 payContra73 T6 T8 T5 W6 W7 W4 T1 O8 ut hg ie hs wax1 wax3 m1 m3 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.f2 _k32 1 hg m5 m3
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9,k8⟩:=mixCell
     exact FQ.f18 _k43 2 payContra73 T6 T2 T8 W6 W7 W4 T1 O8 un av hg ie hs wax1 wax3 m1 m4 k8
    ·rcases nearDiv53 nuq with m0|⟨m0,m5⟩
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.f17 _k41 11 payContra73 T6 T8 T5 W6 W7 W4 T1 O8 ut ie hs m7 wax1 wax3 m1 m0 k4
     ·have m4:=m1
      obtain ⟨m3,u6,k1,k4⟩:=mixCell
      exact FQ.f2 _k32 2 hg m5 m3
   ·rcases nu with m1|m1
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.f18 _k43 3 payContra73 T6 T8 W6 W7 W4 T1 O8 un av ur ie hs rv lmu m7 wax2 m1 u9
    ·have m0:=m1
     obtain ⟨m4,m6,u9⟩:=mixCell
     exact FQ.f16 _k40 17 payContra73 T6 T8 W6 W7 W4 T1 O8 un ue ie hs rv m7 wax0 wax2 u9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m1|m1
   ·rcases nu with m0|m0
    ·exact FQ.f19 _k44 0 payContra73 T2 T8 W6 W7 W4 T1 O8 un av cm ie hs hL lmu2 m7 y2 y m1 m0
    ·exact FQ.f19 _k44 1 payContra73 T2 T8 W6 W7 W4 T1 O8 un av cm ie hs lmu2 lmu m7 y2 y m1 m0
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m5⟩
    ·rcases nu with m4|m4
     ·exact FQ.f19 _k44 2 payContra73 T8 W6 W7 W4 T1 O8 un uv av cm ie hs lmu m7 y2 y m1 m0 m4
     ·exact FQ.f18 _k43 4 payContra73 T8 T5 W6 W7 W4 T1 O8 ut cm ie hs lmu2 m7 y2 y m1 m0 m4
    ·rcases nu with m4|m4
     ·exact FQ.f19 _k44 3 payContra73 T8 h.q.ha W6 W7 W4 T1 O8 ut cm ie hs rv lmu m7 y2 y m1 m5 m4
     ·exact FQ.f18 _k43 5 payContra73 T2 T8 h.q.hs W6 W7 W4 T1 O8 ut cm hs rv m7 y2 y m1 m0 m4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W4:=h.cz;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·have paired:=mainBands73 (by decide) (one m7) (mainY m7) (mainY m7)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact FQ.f8 _k36 1 T4 T5 W0 W6 W7 hg hw high.eq wax0
   ·exact FQ.f8 _k36 2 T4 T5 W0 W6 W7 hg hw high.eq wax0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    exact FQ.f17 _k41 12 payContra73 T6 T4 W6 W7 W4 T1 O8 un av hg ie hw high.eq wax0 wax1 wax2 u4
   ·obtain ⟨m1,m9⟩:=mixCell
    rcases step53 r (230) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (114) with m4|m4
     ·exact FQ.f9 _k37 0 T3 T4 T5 W0 W6 W7 hg high.eq wax0 m4
     ·exact FQ.f9 _k37 1 T4 W0 W6 W7 hg ie high.eq wax0 m0 m4
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with m3|m3
      ·exact FQ.f16 _k40 18 payContra73 T6 T7 T8 W6 W7 W4 T1 un ut m7 wax0 wax1 m9 m0 m4 m3
      ·exact FQ.f16 _k40 19 payContra73 T6 T7 T2 T8 W6 W7 W4 T1 O8 ut m7 wax0 wax1 m9 m4 m3
     ·rcases splitGap53 h.q.hp (by decide) (115) with m3|m3
      ·exact FQ.f6 _k34 0 T3 hg high.eq wax0 m6 k8 m3
      ·exact FQ.f17 _k41 13 payContra73 T6 T7 T8 W6 W4 O8 T0 ie high.eq m7 wax0 wax1 m9 m4 m6 n1 m3
   ·obtain ⟨m1,m9,u4,u0⟩:=mixCell
    exact FQ.f17 _k41 14 payContra73 T6 T2 T8 W6 W7 W4 T1 O8 un av hg ie high.eq wax0 wax1 wax3 u0
   ·obtain ⟨m1,m9,u4⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (89) with m0|m0
    ·rcases step53 k (165) with m4|m4
     ·exact FQ.f8 _k36 3 T4 T5 W0 W6 W7 hg high.eq wax0 m4
     ·rcases step53 i (0) with m3|m3
      ·exact FQ.f9 _k37 2 T3 T4 W0 W6 hg la high.eq wax0 m0 m3
      ·exact FQ.f17 _k41 15 payContra73 T6 T7 T5 W0 W6 W4 T1 un ut hg ie high.eq wax0 wax2 u4 m4 m3
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases h.highCash64 high with ⟨m3,u6⟩|m3|⟨m3,u6,k1,k4⟩|⟨m3,u6,k1,k4⟩
      ·exact FQ.f17 _k41 16 payContra73 T6 T7 T2 T8 W6 W7 W4 T1 av high.eq m7 wax0 wax2 u4 m0 m4 m3
      ·exact FQ.f17 _k41 17 payContra73 T6 T7 T2 T8 W6 W4 T1 O8 ut high.eq m7 wax0 wax2 u4 m0 m4 m3
      ·exact FQ.f17 _k41 18 payContra73 T6 T7 T2 T8 W6 W7 W4 T1 O8 ut hg high.eq wax0 wax2 u4 m4 u6
      ·exact FQ.f17 _k41 19 payContra73 T6 T7 T3 T4 T5 W6 W7 W4 O8 T0 ut hg high.eq wax0 wax2 u4 k1
     ·exact FQ.f17 _k41 20 payContra73 T6 T7 T8 W6 W4 T1 O8 ie high.eq m7 wax0 wax2 u4 m0 m4 m6 n1
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.f17 _k41 21 payContra73 T6 T8 W6 W4 uv av ie lm high.eq high.w2 m7 wax0 wax1 wax2 m1 m9 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with m4|m4
     ·rcases step53 r (170) with m3|m3
      ·exact FQ.f7 _k35 0 T4 T5 W0 hg lm high.eq m9 m3
      ·rcases h.vCases with m8|⟨m8,k9,p6,Q3,F0,G1⟩
       ·rcases step53 p (834) with u5|u5
        ·rcases step53 k (213) with u7|u7
         ·rcases step53 p (798) with u8|u8
          ·exact FQ.f9 _k37 3 T3 T4 T5 high.eq m7 wax0 m9 u0 m4 u8
          ·exact FQ.f17 _k41 22 payContra73 T6 W6 W4 O8 ut high.eq m7 wax0 wax1 wax2 u4 u3 m4 m3 m8 u7 u8
         ·exact FQ.f17 _k41 23 payContra73 T6 T3 W0 W6 W4 O8 ut m7 wax1 wax2 u0 m0 u3 m4 m8 u5 u7
        ·exact FQ.f17 _k41 24 payContra73 W0 W6 W4 O8 ut cm high.eq m7 wax0 wax1 wax2 u4 u3 m4 m3 m8 u5
       ·exact FQ.f7 _k35 1 T3 T5 hg high.eq high.w2 m4 m8 k9
     ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
      ·exact FQ.f17 _k41 25 payContra73 T6 T2 T8 W6 W4 O8 ut high.eq m7 wax0 wax1 wax2 m9 u0 u3 m4 m3
      ·exact FQ.f17 _k41 26 payContra73 T6 T8 W6 W4 O8 ie high.eq m7 wax0 wax1 wax2 u0 u3 m4 m3 u6 Q6
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·obtain ⟨m4,m6,u9,_⟩:=mixCell
      rcases step53 k (213) with m3|m3
      ·exact FQ.f8 _k36 4 T3 lm high.eq m7 wax0 m9 m0 m3
      ·rcases step53 p (834) with m8|m8
       ·rcases step53 a (0) with u5|u5
        ·exact FQ.f9 _k37 4 T3 high.eq m7 wax0 u4 u0 m0 m3 m8 u5
        ·exact FQ.f17 _k41 27 payContra73 T6 T3 T8 W6 W4 O8 ut high.eq m7 wax0 wax1 wax2 u0 m0 u9 m3 u5
       ·exact FQ.f17 _k41 28 payContra73 T6 T8 W0 W6 W4 O8 ut hg high.eq wax0 wax1 wax2 u4 m0 u9 m3 m8
     ·exact FQ.f6 _k34 1 T3 T8 high.w2 u4 m0 m5
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.f17 _k41 29 payContra73 T6 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax0 wax1 wax2 m9 u0 u3
    ·obtain ⟨m0,m5,u3,_⟩:=mixCell
     exact FQ.f17 _k41 29 payContra73 T6 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax0 wax1 wax2 m9 u0 u3
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k41 30 payContra73 T6 T7 T8 W6 W4 uv av ie lm high.eq high.w2 m7 wax0 y7 m1 m9 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with m4|m4
      ·exact FQ.f17 _k41 31 payContra73 T6 T7 T4 W0 W6 W4 O8 ut lm high.eq high.w2 m7 wax0 y7 u0 m5 m4
      ·exact FQ.f17 _k42 0 payContra73 T6 T7 T8 W6 W4 O8 ut ie high.eq m7 wax0 y7 m9 u4 u0 m5 m4
     ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.f17 _k42 1 payContra73 T6 T7 T8 W0 W6 W4 O8 ut lm high.eq m7 wax0 y7 m9 u0 m0 m6
      ·exact FQ.f6 _k34 1 T3 T8 high.w2 u4 m0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 2 payContra73 T6 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax0 y7 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 2 payContra73 T6 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax0 y7 m9 u0 m5
    ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 3 payContra73 T6 T7 T8 W6 W4 uv av ie lm high.eq high.w2 m7 wax1 ge8 m1 m9 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 4 payContra73 T6 T7 T2 T8 T4 W6 W4 O8 ut high.eq high.w2 m7 wax1 ge8 m9 u0 m5
     ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
      ·obtain ⟨m4,m6⟩:=mixCell
       exact FQ.f17 _k42 5 payContra73 T6 T7 T8 W0 W6 W4 O8 ut lm high.eq m7 wax1 ge8 m9 u0 m0 m6
      ·exact FQ.f6 _k34 1 T3 T8 high.w2 u4 m0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 6 payContra73 T6 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax1 ge8 m9 u0 m5
     ·obtain ⟨m0,m5⟩:=mixCell
      exact FQ.f17 _k42 6 payContra73 T6 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 wax1 ge8 m9 u0 m5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m7 with m1|⟨m1,m9⟩|m1
   ·exact FQ.f17 _k42 7 payContra73 T7 T2 T8 W6 W7 W4 T1 O8 un av ie high.eq m7 k0 y y2 m1
   ·exact FQ.f17 _k42 8 payContra73 T2 T8 W6 W7 W4 T1 O8 un av ie high.eq m7 k0 y y2 m1 m9
   ·rcases h.mains60 high with ⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1,p4⟩|⟨m0,m5,u3,u1,p4⟩
    ·exact FQ.f17 _k42 9 payContra73 T7 T8 W6 W4 uv av ie lm high.eq high.w2 m7 k0 y y2 m1 m0 m5
    ·exact FQ.f17 _k42 10 payContra73 T7 T2 T8 T4 W6 W4 O8 ut high.eq high.w2 m7 k0 y y2 m1 m5 u1
    ·exact FQ.f17 _k42 11 payContra73 T7 T8 W6 W4 O8 ut uv ie high.eq high.w2 high.w5 m7 k0 y y2 m1 u1
    ·exact FQ.f17 _k42 12 payContra73 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 k0 y y2 m1 m5 u1
    ·exact FQ.f17 _k42 12 payContra73 T7 T2 T8 W6 W4 O8 ut ie lm high.eq m7 k0 y y2 m1 m5 u1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m7 with m1|⟨m1,m9,u4⟩|m1
   ·exact FQ.f17 _k42 13 payContra73 T7 T2 T8 W6 W7 W4 T1 O8 un av ie high.eq m7 k0 y y2 m1
   ·exact FQ.f17 _k42 14 payContra73 T2 T8 W0 W6 W7 W4 T1 O8 ut lm high.w2 m7 k0 y y2 m1 m9
   ·exact FQ.f17 _k42 15 payContra73 T7 T2 T4 W6 W4 O8 T0 ut ie lm high.eq high.w2 m7 k0 y y2 m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.f17 _k42 16 payContra73 T7 T2 T8 W0 W6 W4 T1 O8 ut av la high.eq high.w2 m7 k0 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F549_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def JA:=m 4 (a (s v3 v4) v7)
def JB:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def JC:=a (s (s v7 v4) v17) (m 2 v6)
def JD:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)
def JE:=a (a v3 v17) (m 2 v6)
def JF:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def JG:=a (a (a (s (s (m 2 v9) JD) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)
def JH:=s v10 (m 2 v5)
def JI:=s (a v3 v7) v6
def JJ:=a (a (m 10000003000 (s v0 v1)) (m 9789476684 v1)) (m (-9507014544) v2)
def JK:=a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-39999997000) v2)) (m 9235263965 v3)) (m 23390127647 (s v4 v5))) (m (-32625391211) v6)) (m (-6404134844) (s v7 v5))) (m 1026778506 v8)
def JL:=a (a (a (a (a (a (a (m 6794611849 (s v0 v1)) (m 6443015013 v1)) (m (-25783764946) v2)) (m 3761771677 v3)) (m 9130112696 (s v4 v5))) (m (-12891883973) v6)) (m (-2568561144) (s v7 v5))) (m 400256246 v8)
def JM:=a (s (s v2 v4) v1) (m 2 v0)
def JN:=a (a (s (m 2 v4) v7) z1) v6
def JO:=s (s (m 3 v4) (m 2 v11)) v6
def JP:=s (s (s JD (m 42 v0)) (k 16)) (m 15 v16)
def JQ:=a (s v3 v4) v7
def JR:=m 2 (k 1024)
def JS:=s (m 8 v3) (m 4 v7)
def JT:=s v4 v6
def JU:=a (a JB (k 21)) (m 15 v15)
def JV:=a (a JB (k 31)) (m 15 v15)
def JW:=s (a (m 3 v6) v2) (m 2 v0)
def JX:=a (a (a (a (a JJ (m 2191630497 v3)) (m 5527668149 (s v4 v5))) (m (-7719298246) v6)) (m (-1528908011) (s v7 v5))) (m 248980630 v8)
def JY:=a (a (a (a (a JJ (m 2028592068 v3)) (m 5690706578 (s v4 v5))) (m (-7719298246) v6)) (m (-1488437131) (s v7 v5))) (m 159775226 v8)
def JZ:=m 2 (k 256)
def M0:=m 4 (a (s v4 v7) v5)
def M1:=s z1 v6
def M2:=s (s v4 v11) v6
def M3:=a (a v6 v4) (m 2 v0)
def M4:=m 4 (a (k 342) z1)
def M5:=m 3 (k 256)
def M6:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 M1)) (m 3 v6)) v0) (k 8))
def M7:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 M1)) (m 7 v6)) (k 16))
def M8:=a (a v6 v1) (m 2 v0)
def M9:=m 4 (a (s v4 v8) v5)
def Ma:=m 20 (s (a (a (m 2 M1) v4) z1) (m 2 v7))
def Mb:=m 2 v16
def Mc:=m 2 (s (m 3 v4) (m 2 v5))
def Md:=m (-2) (k 1024)
def Me:=s (s (s (a (m 5 (a (a JS v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def Mf:=m 4 (a (k 346) z1)
def Mg:=s v6 v4
def Mh:=a (s (s v7 (m 2 v4)) v17) (m 3 v6)
def Mi:=m 20 (s (a (m 3 M1) v2) (m 2 v0))
def Mj:=a z0 z1
def Mk:=m 2 v11
def Ml:=m 3 (k 1024)
def Mm:=m 4 (a (s v0 v1) v2)
def Mn:=a (a v8 v1) (m 2 v3)
def Mo:=s (m 3 v2) (m 2 v3)
def Mp:=a (s v5 v3) v0
def Mq:=s (a v8 v6) v0
def Mr:=s (s v4 v5) v0
def Ms:=m 4 v11
def Mt:=m 5 (k 256)
def Mu:=a (s (s v1 v4) v3) (m 2 v0)
def Mv:=a (s (s v0 v3) v2) (m 2 v6)
def Mw:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 M1)) v6) z1)
def Mx:=s (s (s (a JD (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def My:=m 40000000200 v10
def Mz:=s (s JS (k 34)) (m 31 v0)
def MA:=m 4 (k 1024)
def MB:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def MC:=m (-6) (k 1024)
def MD:=m (-3) (k 1024)
def ME:=a (s v6 v5) v3
def MF:=a v4 v0
def MG:=s (a v7 v8) v0
def MH:=m 140982461 v9
def MI:=m 20 (s (a (a v15 (m 3 M1)) v6) (m 4 v7))
def MJ:=a (s Mg v3) (m 2 v0)
def MK:=a (s Mg v1) (m 2 v3)
def ML:=a (m 2 v3) v1
def MM:=a (m 3 v0) v6
def MN:=m 4 (a (k 104) z1)
def MO:=m 4 (a (k 350) z1)
def MP:=m 4 (a (k 688) z1)
def MQ:=m 6 (k 1024)
def MR:=m 3 v16
def MS:=m 2 v17
def eS:=L v0 z0
def qk:=L (k 2) v0
def yu:=L JR v0
def zG:=E v0 (k 1024)
def b5:=L v0 z1
def Ay:=L (k 2) v1
def B0:=L (s v1 v0) (m 2 z0)
def BN:=L (a (k 179) z1) v1
def DX:=L (s v1 v0) (m 2 (k 89))
def Jo:=L v0 (a z1 (s v0 v1))
def xi:=L (s v0 v1) (m 2 z0)
def qn:=L (k 1024) v0
def qo:=L (m 4 v0) v1
def xH:=L v1 (k 1024)
def xO:=L v1 JR
def xW:=L v1 Ml
def y3:=L (a (s v0 (m 2 v1)) z1) v2
def ye:=L v2 (s v0 (m 2 v1))
def yk:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def hH:=L v1 z0
def t3:=L Mj v2
def yA:=L JR Mm
def yG:=L Mm (k 1024)
def tc:=E Mm JR
def tg:=L Ml Mm
def fN:=L v1 v2
def z8:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def gk:=L v3 z0
def jq:=L Mj v1
def ts:=L (k 256) v0
def tt:=E v1 (s (a (m 2 v0) v2) v3)
def tu:=E (m 4 (a (s v4 v3) v1)) Mt
def tw:=L v3 (k 180)
def cy:=E v2 z1
def tE:=L (k 4) (s (m 2 v4) v1)
def f:=L z0 v0
def Af:=L (a v0 v1) v2
def Ag:=E v3 (s v4 v5)
def Ah:=E v1 z1
def Aj:=L (k 4) (s (m 2 v3) v5)
def Am:=L (m 2 Mj) (s v4 v2)
def An:=L v3 (k 2)
def tV:=L (k 256) v1
def tW:=E v2 (s (a (m 2 v1) v3) v4)
def tZ:=E (m 4 (a (s v5 v4) v2)) M5
def w0:=L (s v4 v0) (m 2 (k 115))
def w3:=E v3 z1
def w4:=L (k 4) (s (m 2 v5) v2)
def j:=L z0 v1
def cv:=L (a v2 v1) z1
def bU:=L z0 v3
def AB:=L (k 256) v4
def wd:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def AF:=L (s v5 v0) (m 2 (k 84))
def AG:=L v2 (s ML (m 4 v4))
def AH:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def AK:=E v4 z1
def AL:=E v5 z1
def dU:=L (a v1 v0) z1
def i:=L z0 v2
def qO:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def B7:=E (m 4 (a (s v3 v5) v4)) Mt
def Bb:=L (a (k 178) z1) v5
def Bi:=L v3 (k 165)
def gy:=G (m 2 Mo) (a (m 3 (s v1 v4)) v0)
def Bu:=E v3 JZ
def qW:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def bp:=L v5 z0
def BD:=L v2 (k 341)
def BI:=L (k 1024) v4
def BO:=L (s v5 v0) (m 2 (k 340))
def BW:=E v3 JR
def D2:=L v2 (k 1365)
def r1:=E v0 v1
def r2:=E (m 4 (a (s v2 v3) v4)) (m 6 v1)
def Dr:=L (s (s v3 v0) v5) (m 2 (n (k 345)))
def Dx:=L (m 2 (a (k 2237) z1)) (s (a v2 v4) v5)
def DB:=L v1 (m 16 (k 129))
def DJ:=L (s (s v3 v0) v5) (m 2 (n (k 349)))
def DR:=L (m 2 (a (k 2263) z1)) (s (a v2 v4) v5)
def DY:=L v1 (m 16 (k 130))
def I9:=L (s (s v3 v0) v5) (m 2 (n (k 353)))
def If:=L (m 2 (a (k 2289) z1)) (s (a v2 v4) v5)
def Im:=L v1 (m 16 (k 132))
def Ix:=L (s Mo v0) (m 2 (n z1))
def ee:=G Mc (a (m 3 (s v3 v2)) v0)
def x5:=L (a (k 4136) z1) v5
def J2:=L (s v4 v0) (m 2 (k 1378))
def Ja:=L v5 v6
def Jg:=L (a v1 v0) v5
def Jp:=E v3 Mg
def Jw:=L v3 (n z1)
def Jx:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v0 v3)) v4)
def Jy:=E v5 (s (a (m 2 v2) v0) v1)
def r3:=E v2 (k 256)
def xg:=E (m 4 (a (s v6 v1) v5)) (m 6 (k 256))
def Jz:=L z0 (s (a (s (m 2 v1) v5) v4) v0)
def xh:=L v6 (k 213)
def i3:=E v1 (s (a (m 2 v2) v3) v4)
def r4:=E v2 v5
def xj:=E (m 4 (a Mg v1)) (m 3 v5)
def xk:=L MN Mu
def xl:=L (s (a v6 v1) v0) (m 2 (k 1725))
def xm:=L (m 2 (a (k 731) z1)) (s (s (m 3 v4) (m 2 v2)) v0)
def ql:=E v0 (s (a (m 2 v1) v2) v3)
def qm:=E v1 v4
def xn:=E (m 4 Mp) (m 3 v4)
def xo:=L MN Mv
def xp:=L (m 2 (a (k 943) z1)) (s v3 v6)
def xq:=L Mp (m 4 (k 393))
def gh:=E v3 (s (a (m 2 v2) v4) v5)
def gi:=E (m 4 ME) (m 6 v1)
def xr:=L (s (a v6 v3) v0) (m 2 (k 2227))
def hE:=L (s (s (m 3 v5) (m 2 v2)) v0) (m 2 (n z1))
def xs:=L (m 4 (a (k 428) z1)) M3
def rP:=E (m 4 Mp) (m 6 v4)
def xt:=L M4 Mv
def xu:=L (m 2 (a (k 2227) z1)) (s (a v5 v0) v6)
def xv:=L Mp (m 4 (k 771))
def xw:=L (m 4 (a (k 429) z1)) M3
def xx:=L ME (m 4 (k 773))
def xy:=L (s (a v6 v3) v0) (m 2 (k 2253))
def xz:=L (m 4 (a (k 433) z1)) M3
def xA:=L Mf Mv
def xB:=L (m 2 (a (k 2253) z1)) (s (a v5 v0) v6)
def xC:=L Mp (m 4 (k 780))
def xD:=L (m 4 (a (k 434) z1)) M3
def xE:=L ME (m 4 (k 782))
def xF:=L (m 2 (a z1 z1)) (a (s (s v3 (m 2 v5)) v4) (m 3 v0))
def xG:=L (s (a v6 v3) v0) (m 2 (k 2278))
def xI:=L (m 4 (a (k 438) z1)) M3
def rQ:=E (m 4 (a Mg v1)) (m 6 v5)
def xJ:=L MO Mu
def xK:=L (s (a v6 v1) v0) (m 2 (k 2278))
def rR:=L (m 2 (a (n z1) z1)) (s (s (m 3 v4) (m 2 v2)) v0)
def xL:=L (m 4 (a (k 439) z1)) M3
def xM:=L (m 2 (a (n (k 353)) z1)) (s (s v5 v2) v0)
def rS:=L (k 2048) v2
def qp:=L v2 v3
def xN:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v1 v5)) v0)
def xP:=L (k 2) (s MM (m 2 v5))
def dF:=L v6 z0
def qq:=L v4 (k 1365)
def xQ:=L M4 Mu
def xR:=L (s (a v6 v1) v0) (m 2 (k 2226))
def jk:=E v5 (s ML v2)
def xS:=L v5 (s (a (m 2 v2) v4) (m 4 v6))
def xT:=L (k 2) (s MM (m 2 v4))
def xU:=L (m 2 (a z1 z1)) (a (s (s v5 (m 2 v2)) v1) (m 3 v0))
def xV:=E v3 (s (a (m 2 v4) v1) v5)
def xX:=E v4 (m 2 v2)
def xY:=L (m 11 v2) (m 4 ME)
def xZ:=L z0 (s (a (s (m 2 v5) v3) v0) v1)
def y0:=L M8 (m 4 (k 725))
def eT:=E v2 (s ML v4)
def eU:=E v3 (m 2 v5)
def eV:=L (m 11 v5) (m 4 (a Mg v2))
def eW:=L z0 (s (a (s (m 2 v4) v2) v0) v1)
def y1:=L (m 4 (a (k 683) z1)) JM
def y2:=L M8 (m 4 (k 726))
def y4:=L (m 4 (a (k 685) z1)) JM
def y5:=L M8 (m 4 (k 728))
def y6:=L (m 4 (a (k 686) z1)) JM
def y7:=L M8 (m 4 (k 729))
def y8:=L MP JM
def y9:=L M8 (m 4 (k 731))
def ya:=L (m 4 (a (k 689) z1)) JM
def yb:=L (s (a v6 v2) v0) (m 2 (k 4221))
def yc:=L (m 4 (a (k 690) z1)) JM
def yd:=L (s (a v6 v2) v0) (m 2 (k 4227))
def yf:=L (m 2 (a (k 4227) z1)) (s (a v6 v2) v0)
def yg:=L v6 (k 2933)
def yh:=L (m 4 (a (k 691) z1)) JM
def yi:=L v6 (k 2937)
def jl:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def rT:=L (s (m 2 v5) (m 2 v2)) v6
def rU:=L v5 (a v7 v2)
def yj:=E M0 (k 256)
def rV:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def fM:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def hF:=L (k 256) v6
def jm:=L (a v7 z1) v5
def hG:=E v5 (s (a (m 2 v6) v2) v7)
def yl:=E M0 (m 0 (k 256))
def ym:=E M0 (m 1 (k 256))
def rW:=E M0 Mt
def yn:=L v7 (k 178)
def rX:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def yo:=E v5 (s (a (m 2 v6) v1) v7)
def yp:=L v7 (k 179)
def rY:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def rZ:=E v5 (s (a (m 2 v2) v3) v1)
def t0:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def gj:=L v7 z0
def yq:=E M0 (k 1024)
def t1:=L (k 1024) v6
def yr:=E M0 (m 0 (k 1024))
def ys:=E M0 (m 1 (k 1024))
def t2:=E v2 (k 1024)
def yt:=E (m 4 (a (s v6 v1) v5)) MQ
def yv:=L v6 (k 853)
def t4:=E v3 v6
def t5:=E (m 4 (a (s v7 v2) v5)) (m 6 v6)
def yw:=L (s (s v2 v3) v0) (m 2 (n (k 345)))
def yx:=L (a (a v7 v1) (m 2 v0)) (m 4 (k 431))
def t6:=L v4 z0
def yy:=L (s (s v2 v3) v0) (m 2 (n (k 349)))
def yz:=L (a (a v7 v1) (m 2 v0)) (m 4 (k 436))
def t7:=L MF v5
def t8:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def t9:=E v7 (s ML v6)
def ta:=L (s (s (m 3 v6) (m 2 v3)) v5) (m 2 (n z1))
def yB:=L (m 16 (a (k 132) z1)) v2
def yC:=L (a (s (s v7 v6) v1) (m 2 v5)) (m 4 (k 355))
def I:=L z0 v4
def qr:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def tb:=L (k 256) v7
def yD:=E v6 (s (a (m 2 v7) v3) v8)
def yE:=E (m 4 (a (s v5 v8) v6)) M5
def yF:=L (s v8 v0) (m 2 (k 114))
def yH:=L (a v3 v0) v7
def yI:=E v5 (s (a (m 2 v6) v1) v8)
def yJ:=E M9 M5
def yK:=L v8 (k 230)
def yL:=L (m 2 (a (k 114) z1)) (s v8 v7)
def yM:=L (s v5 v6) v5
def yN:=E v4 (s (a (m 2 v7) v5) v8)
def yO:=E (m 4 (a (s v3 v8) v4)) Mt
def yP:=L v8 (k 179)
def yQ:=L (m 2 Mj) (s v5 v6)
def yR:=E (m 4 (a (s v5 v4) v1)) (m 6 (k 256))
def td:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s MM (m 2 v7))
def te:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s MM (m 2 v7)))) (m 2 v8)
def yS:=L (a (k 213) z1) v5
def yT:=L v8 (k 834)
def yU:=E (m 4 (a (s v5 v4) v1)) MQ
def yV:=L (a (k 853) z1) v5
def yW:=L v8 (k 3394)
def jn:=L (k 2048) v6
def tf:=L (s (m 2 v5) (m 2 v2)) v7
def th:=L v5 (a v8 v2)
def yX:=E M9 v6
def ti:=L (a (a (s (m 8 v4) (m 4 v5)) v7) v0) (s (a (k 34) (m 31 v2)) z1)
def yY:=E M9 (m 2 v6)
def tj:=L v6 v7
def tk:=L (a v8 z1) v5
def tl:=E v5 (s (a (m 2 v7) v2) v8)
def yZ:=E M9 (m 0 v6)
def z2:=E M9 (m 1 v6)
def qs:=E v6 (s (a (m 2 v5) v3) v4)
def es:=E v5 v7
def et:=E (m 4 (a (s v8 v4) v6)) (m 6 v7)
def z3:=L M4 MJ
def z4:=L Mq (m 2 (k 2224))
def jo:=L (a v2 v0) v3
def jp:=G Mc (a (m 3 (s v1 v2)) v3)
def qt:=E v6 (s (a (m 2 v5) v1) v4)
def z5:=L M4 MK
def z6:=L (m 2 (a (k 2224) z1)) (s (a v8 v6) v3)
def z7:=L Mn (m 4 (k 428))
def tm:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def tn:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v0)) (m 5 v2)) (k 2))
def tp:=E v4 v7
def tq:=E (m 4 (a (s v8 v3) v6)) (m 6 v7)
def z9:=L M4 (a (s (s v6 v3) v5) (m 2 v0))
def za:=L Mq (m 2 (k 2227))
def tr:=L (k 3) v5
def qu:=E v5 v6
def qv:=E (m 4 (a (s v7 v4) v8)) (m 6 v6)
def zb:=L Mr (m 2 (n (k 345)))
def zc:=L MG (m 2 (k 2237))
def zd:=L (a v3 v1) v0
def ze:=G Mc (a (m 3 (s v2 v3)) v0)
def zf:=L (m 5 v6) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v0)) (m 5 v3)) (k 2))
def zg:=L (a (a v8 v2) (m 2 v0)) (m 4 (k 431))
def zh:=L (m 16 (a (k 129) z1)) v7
def zi:=L Mf MJ
def zj:=L Mq (m 2 (k 2250))
def zk:=L Mf MK
def zl:=L (m 2 (a (k 2250) z1)) (s (a v8 v6) v3)
def zm:=L Mn (m 4 (k 433))
def zn:=L Mf (a (s (s v6 v3) v5) (m 2 v0))
def zo:=L Mq (m 2 (k 2253))
def zp:=L Mr (m 2 (n (k 349)))
def zq:=L MG (m 2 (k 2263))
def zr:=L (m 5 v6) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def zs:=L Mn (m 4 (k 436))
def zt:=L (m 16 (a (k 130) z1)) v7
def zu:=L MO MJ
def zv:=L Mq (m 2 (k 2276))
def zw:=L MO MK
def zx:=L (m 2 (a (k 2276) z1)) (s (a v8 v6) v3)
def zy:=L Mn (m 4 (k 438))
def zz:=E (m 4 (a (s v8 v6) v7)) (m 6 v2)
def zA:=L (m 2 (a (k 2278) z1)) (s (a v8 v7) v5)
def zB:=L (a (s (s v7 v6) v1) (m 2 v5)) (m 4 (k 351))
def zC:=L (a v1 v0) v3
def zD:=G Mc (a (m 3 (s v2 v1)) v3)
def zE:=E v6 (s (a (m 2 v5) v2) v4)
def zF:=L (m 4 (a (k 351) z1)) (a (s Mg v2) (m 2 v3))
def zH:=L (a (a v8 v2) (m 2 v3)) (m 4 (k 439))
def zI:=L Mr (m 2 (n (k 353)))
def zJ:=L MG (m 2 (k 2289))
def zK:=G (m 2 Mo) (a (m 3 (s v1 v0)) v4)
def zL:=L v5 (s (a (m 2 v2) v0) (m 4 v6))
def zM:=E v3 v7
def zN:=E (m 4 (a (s v8 v2) v5)) (m 6 v7)
def zO:=L (k 2) (s (a (m 3 v4) v6) (m 2 v0))
def zP:=L (a (k 1365) z1) v2
def zQ:=L (a (a v8 v1) (m 2 v4)) (m 4 (k 427))
def qw:=E v5 (m 2 v6)
def qx:=L (m 11 v6) (m 4 (a (s v7 v4) v8))
def tv:=L z0 (s (a (s (m 2 v4) v8) v0) v3)
def zR:=L Mr (m 2 (n (k 685)))
def zS:=L (a (a v7 v3) (m 2 v0)) (m 4 (k 727))
def zT:=L Mr (m 2 (n (k 688)))
def zU:=L (a (a v7 v3) (m 2 v0)) (m 4 (k 730))
def zV:=L MG (m 2 (k 4222))
def zW:=L (k 2048) v1
def zX:=G (m 2 Mo) (a (m 3 (s v4 v5)) v0)
def zY:=E v6 (s (a (m 2 v3) v4) v2)
def zZ:=E v3 (m 2 v1)
def A0:=L (m 11 v1) (m 4 (a (s v7 v2) v6))
def A1:=L (k 2) (s (a (m 3 v0) v8) (m 2 v5))
def qy:=L v8 z0
def A2:=L v7 (k 2901)
def tx:=L v7 v8
def ty:=E v6 (s (a (m 2 v8) v3) v9)
def tz:=E (m 4 (a (s v5 v9) v6)) (m 3 v7)
def A3:=L (m 4 (a (k 282) z1)) (a (a v5 v3) (m 2 v0))
def A4:=L (s (s (m 3 v9) (m 2 v8)) v0) (m 2 (k 718))
def tA:=L v4 v5
def tB:=L (a v0 v3) (a (a (s (s (a (s (m 2 v6) v7) (m 3 v8)) (m 4 v1)) v3) v2) v8)
def tC:=E v7 (s (a (m 2 v5) v2) v9)
def tD:=E (m 4 (a (s v6 v9) v7)) (m 3 v4)
def A5:=L (m 4 (a (k 103) z1)) (a (s (s v7 v9) v2) (m 2 v0))
def A6:=L (a (a v6 v2) (m 2 v0)) (m 4 (k 285))
def A7:=L (m 4 (a (k 285) z1)) (a (a v5 v3) (m 2 v0))
def A8:=L (s (s (m 3 v9) (m 2 v8)) v0) (m 2 (k 726))
def A9:=L (k 2048) v4
def Aa:=L (m 2 (a (n (k 716)) z1)) (a (s (s v7 (m 2 v9)) v2) (m 3 v0))
def tF:=E v3 (s (a (m 2 v4) v5) v6)
def tG:=E v4 (m 2 v7)
def tH:=L (m 11 v7) (m 4 (a (s v8 v6) v3))
def tI:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def tJ:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v8) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v9)
def Ab:=L (m 4 (a (k 692) z1)) (a (s (s v3 v6) v5) (m 2 v0))
def Ac:=L v9 (k 3408)
def Ad:=L (m 4 (a (k 693) z1)) (a (s (s v3 v6) v5) (m 2 v0))
def Ae:=L v9 (k 3413)
def bG:=T (a (a (a (a (a (a JL (m 234397895 v9)) My) (m 10 v11)) (m 499039076 v12)) (m 344945356 v13)) (m 214046762 v14)) z0
def b:=L z0 v8
def jr:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def h:=L v1 v0
def o:=L z0 v11
def l:=L z0 v9
def c:=L z0 v10
def U:=L z0 v5
def bR:=L (a v6 v5) MF
def W:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def js:=E JQ z0
def d:=L z0 v12
def x:=L z0 v13
def cm:=L z0 v14
def b7:=L (n (k 256)) v12
def b8:=L (m (-2) (k 256)) v13
def b3:=L z0 v6
def g:=L (m 2 v5) v10
def d6:=L (s (m 5 Mz) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bx:=L (a (a v6 v0) v2) z1
def jt:=E JA JZ
def tK:=L (m (-8) (k 256)) v14
def tL:=L M5 JA
def tM:=L (m (-12) (k 256)) v14
def gl:=L (m 2 v2) (a v3 v0)
def gm:=L z0 (a (a v3 v7) v0)
def tN:=L JA (n (k 256))
def qz:=L (m 3 JA) v14
def cu:=T (a (a (a (a (a (a JX MH) My) (m 10 v11)) (m 308292494 v12)) (m 205605355 v13)) (m 127409001 v14)) z0
def ce:=L v7 MF
def B:=L (a v0 v2) z1
def e:=L v6 z1
def bs:=T (a (a (a (a (a (a JY MH) (m 9820433069 v10)) (m 10 v11)) (m 302327938 v12)) (m 42503140 v13)) (m 244599863 v14)) z0
def bv:=L (n (k 1024)) v12
def tO:=L JA (n (k 1024))
def qA:=L (m 3 JA) v13
def Ai:=L Md v14
def dg:=L (k 1024) v11
def tP:=L (m 0 (k 1024)) v14
def Ak:=L JA Md
def Al:=L (a MC (m 1 JA)) v14
def bh:=T (a (a (a (a (a (a JK (m 593820515 v9)) (m 889040446 v10)) (m 10 v11)) (m 1297227350 v12)) (m 916755808 v13)) (m 533677904 v14)) z0
def ju:=L (a v2 (m 3 v5)) v15
def bb:=E JA (k 256)
def bd:=L (m (-4) (k 256)) v14
def cO:=L (k 2) v10
def hI:=L (a (s (m 5 (a (a JS v15) v6)) (m 18 v10)) (m 10 v5)) v9
def bq:=L v15 (a (a (m 2 v4) v0) z1)
def br:=L (a v2 v5) z1
def eX:=L v3 (s v15 (m 2 v7))
def hJ:=L (s JF (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def eY:=L v15 z1
def qB:=L z0 (a JU Mi)
def tQ:=L z0 (a JU MI)
def gn:=L (a v4 (m 2 v7)) (m 2 v15)
def tR:=L z0 (a JU Mw)
def qC:=L z0 (a (m 6 JU) M6)
def tS:=L z0 (a (m 12 JU) M7)
def eu:=L (s JF (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def tT:=L z0 (a JU Ma)
def hK:=L (s JF (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cW:=L v6 v4
def e7:=L (s JF (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def A:=L v2 z0
def go:=L z0 (a JV Mi)
def tU:=L z0 (a JV MI)
def e8:=L z0 (a JV Mw)
def fO:=L z0 (a (m 6 JV) M6)
def gp:=L z0 (a (m 12 JV) M7)
def hL:=E v15 z1
def hM:=E v6 z0
def hN:=L (k 2) v4
def eZ:=L (s JF (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def b6:=T (a (a (a (a (a (a (a (a JL (m 120 v6)) (m 234397895 v9)) My) (m (-4957413028) v11)) (m 10 v12)) (m 499039076 v13)) (m 344945356 v14)) (m 214046762 v15)) z0
def b0:=L (n (k 256)) v13
def M:=L (m (-2) (k 256)) v14
def gq:=L v5 (a v3 v0)
def cX:=L (s v11 (k 256)) v8
def bS:=L (k 256) v11
def bc:=L (a v0 v2) v6
def jv:=L (a (m (-12) (k 256)) (m 3 JA)) v15
def ev:=L (s Mk v0) v4
def y:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def f0:=L (m (-12) (k 256)) v15
def dz:=L v11 v4
def gr:=L (a (k 256) v6) v4
def tX:=L JZ JA
def tY:=L (s (m 3 JA) (m 15 (k 256))) v15
def cP:=E v3 (s v4 v7)
def bf:=E v11 (k 256)
def f1:=L (m 4 (k 256)) v13
def f2:=L M5 v14
def dG:=L (m 9 (k 256)) v15
def bj:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def qD:=L Mj v7
def ew:=L Mj v0
def Ao:=L (a (n z1) z1) v3
def jw:=L (m 2 Mj) JT
def Ap:=L (a (k 2) z1) v3
def jx:=E JA M5
def jy:=L (m (-6) (k 256)) v15
def Aq:=L (m 2 (a (k 114) z1)) JT
def w1:=L (m 2 (a (k 115) z1)) JT
def dH:=E JA Mt
def dI:=L (m 0 (k 256)) v15
def w2:=L (a (k 178) z1) v4
def Ar:=L v7 (k 333)
def As:=L (a (k 333) z1) v7
def jz:=L (a (k 180) z1) v4
def At:=L (s (m 2 v7) (m 2 v0)) v15
def hO:=L z0 (a JV Ma)
def f3:=L v15 (m 2 v4)
def gs:=L z0 v15
def b4:=T (a (a (a (a (a (a (a (a JX (m 120 v6)) MH) My) (m (-2996666850) v11)) (m 10 v12)) (m 308292494 v13)) (m 205605355 v14)) (m 127409001 v15)) z0
def Au:=L Mj v3
def Av:=L (a (k 230) z1) v4
def Aw:=L (a (k 165) z1) v3
def bT:=E JA (k 1024)
def cJ:=L (m (-4) (k 1024)) v13
def bE:=L MD v14
def ey:=E JA JR
def f4:=L (m (-8) (k 1024)) v13
def cY:=L MC v14
def ez:=L Ml JA
def f5:=L (m (-12) (k 1024)) v13
def V:=T (a (a (a (a (a (a (a (a JY (m 120 v6)) MH) (m 9820433069 v10)) (m (-3059438989) v11)) (m 10 v12)) (m 302327938 v13)) (m 42503140 v14)) (m 244599863 v15)) z0
def bB:=L (n (k 1024)) v13
def dA:=L (s v11 (k 1024)) v8
def dr:=L (m (-12) (k 1024)) v14
def cz:=L MC v15
def f6:=L JR v11
def b2:=E v8 v11
def hP:=E v11 Ml
def dR:=L Mk (m 3 v8)
def qE:=L MA v11
def qF:=L MA v8
def jA:=L (a (k 1024) v6) v4
def Ax:=L JR JA
def w5:=L (s (m 3 JA) (m 15 (k 1024))) v14
def cn:=E v11 (k 1024)
def hQ:=L MA v13
def f7:=L (m 9 (k 1024)) v14
def gu:=L MQ v15
def bk:=L (n v15) v12
def bl:=L (m (-2) v15) v13
def bt:=E JA v15
def bu:=L (m (-4) v15) v14
def qG:=L (m 4 (a (k 1024) z1)) JH
def w6:=L (a (k 4064) z1) v9
def qH:=L v15 (m 16 (k 128))
def w7:=L (a (k 4100) z1) v10
def gv:=L v5 z1
def qI:=L (a (k 4065) z1) v9
def w8:=L (m 4 (a (k 1025) z1)) JH
def Az:=L (m 2 (a (k 256) z1)) JI
def AA:=L JQ (m 4 (k 128))
def w9:=L (a (k 4096) z1) v9
def wa:=L (a (k 4132) z1) v10
def wb:=L v15 (m 16 (k 129))
def qJ:=L (a (k 4097) z1) v9
def wc:=L (m 4 (a (k 1033) z1)) JH
def AC:=L (m 2 (a (k 258) z1)) JI
def AD:=L JQ (m 4 (k 129))
def cf:=L (k 2048) v15
def AE:=L JA (n v15)
def D:=L (a v2 (m 3 v5)) v16
def jB:=L JA z0
def eA:=L (a Mk v16) (a v7 v4)
def co:=L (a (a Mz v16) v6) v9
def eB:=L v7 v4
def wf:=L Mt JA
def cZ:=L (m (-4) (k 256)) v15
def dS:=L (m 7 (k 256)) JA
def e9:=L (n (k 256)) v14
def wg:=L v16 (k 256)
def jC:=L (m (-5) (k 256)) v15
def dB:=L (s Ms (m 2 MF)) v16
def wh:=L v16 JZ
def f8:=L JZ v13
def jD:=L JZ v15
def wi:=L v16 M5
def jE:=L (k 256) v14
def gw:=L (m 2 v2) v4
def wj:=L (s v16 (k 256)) v13
def wk:=L (s v16 JZ) v14
def jF:=L JZ v11
def wl:=L (a (m (-3) (k 256)) MR) v15
def jG:=L (a v4 z1) v7
def t:=E v7 (s (a Mk v16) v4)
def wm:=L (m (-9) (k 256)) v15
def wn:=E JA (m 4 (k 256))
def bK:=L (m (-3) (k 256)) v15
def ba:=L z0 v16
def cK:=L (a v6 v1) (a (a MB v16) v0)
def eC:=E v16 z1
def bm:=G (m 2 (s (m 3 v4) Mk)) (a (m 3 (s v16 v0)) v6)
def N:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def d7:=E JA (m 6 (k 256))
def dT:=L (a (s JD (m 18 v10)) (m 10 v5)) v9
def f9:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cw:=L (s Mx (m 20 (s JN v16))) (m 2 v9)
def AI:=L v9 (k 798)
def qK:=L (m 2 (a (k 84) z1)) JT
def wo:=L v16 z0
def ds:=L JW (s JN v16)
def AJ:=L (a (k 798) z1) v9
def jH:=L Mj v16
def ea:=L (s Mx (m 20 JW)) (m 2 v9)
def d8:=L (s JN v16) z0
def d9:=L (s (s (a JD (m 35 v6)) (k 25)) (m 21 v0)) v9
def eD:=L (m (-8) (k 256)) v15
def jI:=L (m 5 v7) (a (a (s (a Ms (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def wp:=L (m 8 (k 256)) JA
def cQ:=E v11 JZ
def wq:=L JA (m 9 (k 256))
def wr:=E JA (m 10 (k 256))
def dh:=L (m 11 (k 256)) JA
def ws:=L v9 (k 373)
def qL:=L (a (k 373) z1) v9
def AM:=L (k 2) JW
def gx:=E v11 M5
def wt:=L JA (m 15 (k 256))
def wu:=E JA (m 16 (k 256))
def wv:=L (m 17 (k 256)) JA
def ww:=L (m 4 (k 256)) v11
def wx:=L (m 4 (k 256)) v8
def AN:=L (a (k 179) z1) v4
def AO:=L v16 z1
def AP:=L (m 2 (a (k 89) z1)) JT
def AQ:=L (s JN v16) JW
def qM:=L (a (k 213) z1) v3
def AR:=L v9 (k 834)
def AS:=L (a (k 834) z1) v9
def AT:=L (a (k 341) z1) v4
def AU:=L (a (m (-12) (k 1024)) (m 3 JA)) v14
def AV:=L (a MC (m 1 JA)) v15
def AW:=L (m 5 (k 1024)) JA
def eb:=L (m (-4) (k 1024)) v14
def hR:=L (m 7 (k 1024)) JA
def wy:=L (m (-5) (k 1024)) v14
def AX:=L v16 (k 1024)
def jJ:=L (m (-4) (k 1024)) v15
def jK:=L JR v13
def wz:=L JR v14
def AY:=L v16 JR
def hS:=L (m 0 (k 1024)) v15
def qN:=L v16 (s Ms (k 1024))
def AZ:=L (m (-9) (k 1024)) v14
def wA:=E JA Ml
def B1:=L JT (m 2 (k 460))
def B2:=L (m 2 (a (k 460) z1)) JT
def B3:=E JA MA
def di:=L Md v15
def B4:=E JA (m 5 (k 1024))
def fa:=E JA MQ
def eE:=L MD v15
def B5:=L (m 2 (a (k 340) z1)) JT
def B6:=L v3 (k 853)
def jL:=L (a (k 853) z1) v3
def B8:=L v9 (k 3394)
def wB:=L (a (k 3394) z1) v9
def jM:=L (m (-8) (k 1024)) v14
def hT:=L (m 8 (k 1024)) JA
def ec:=E v11 JR
def B9:=E JA (m 10 (k 1024))
def fb:=L (m 11 (k 1024)) JA
def Ba:=L v9 (k 1653)
def wC:=L (a (k 1653) z1) v9
def wD:=L (a (k 1365) z1) v4
def Bc:=E JA (m 16 (k 1024))
def Bd:=L (m 17 (k 1024)) JA
def hU:=L (m 2 v5) MF
def hV:=L (s (m 2 v7) (m 2 v0)) v16
def dt:=L (s (a (a (s JD (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def Be:=L JH MA
def Bf:=L v9 (k 4064)
def qP:=L (m 16 (a (k 128) z1)) v15
def Bg:=L v10 (k 4100)
def Bh:=L v9 (k 4065)
def Bj:=L JH (m 4 (k 1025))
def Bk:=L (m 4 (a (k 128) z1)) JQ
def Bl:=L JH (m 4 (k 1032))
def Bm:=L (m 4 (a (k 1032) z1)) JH
def Bn:=L v9 (k 4096)
def wE:=L (m 16 (a (k 129) z1)) v15
def Bo:=L v10 (k 4132)
def Bp:=L v9 (k 4097)
def Bq:=L JH (m 4 (k 1033))
def Br:=L (m 4 (a (k 129) z1)) JQ
def qQ:=L (s (a (s JD (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ed:=L v16 (a (a (m 2 v4) v0) z1)
def Bs:=L v3 (s v16 (m 2 v7))
def bg:=L v10 z0
def Bt:=L (s JP (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def qR:=L z0 (a JG Mi)
def qS:=L (s JP (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def jN:=L z0 (a JG (m 20 (a (s (a (s (m 3 v4) Mb) (m 2 M1)) v6) z1)))
def qT:=L z0 (a (m 6 JG) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 M1)) (m 3 v6)) v0) (k 8))))
def qU:=L z0 (a (m 12 JG) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 M1)) (m 7 v6)) (k 16))))
def jO:=L v16 (m 2 v4)
def qV:=L z0 (a JG Ma)
def Bv:=L (s JP (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def Bw:=L (s JP (m 20 (a (s (s MR (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def wF:=E JA (m 2 v15)
def wG:=L (m (-8) v15) v14
def Bx:=L (m 3 v15) JA
def By:=L (m (-12) v15) v14
def r:=T (a (a (a (a (a (a (a (a JK (m 120 v6)) (m 593820515 v9)) (m 889040446 v10)) (m (-12742277757) v11)) (m 10 v12)) (m 1297227350 v13)) (m 916755808 v14)) (m 533677904 v15)) z0
def b1:=L (n v16) v13
def w:=L (m (-2) v16) v14
def bo:=L (k 2048) v16
def cg:=L v16 v11
def wH:=E JA v16
def jP:=L (m (-12) v16) v15
def gz:=L (s v11 v16) v8
def qX:=L (a v16 v6) v4
def Bz:=L Mb JA
def BA:=L (s (m 3 JA) (m 15 v16)) v15
def be:=E v11 v16
def hW:=L (m 4 v16) v13
def hX:=L MR v14
def gA:=L (m 9 v16) v15
def BB:=L z1 v5
def du:=E JA MR
def dv:=L (m (-6) v16) v15
def BC:=L (m 2 (a (k 718) z1)) JO
def qY:=L v16 (m 16 (k 128))
def wI:=L v17 (k 256)
def da:=L (m 4 (s (s (a v16 Mk) v7) v4)) v17
def wJ:=L v17 JZ
def wK:=L v17 M5
def wL:=L (s v17 (k 256)) v13
def wM:=L (s v17 JZ) v14
def wN:=L (a (m (-3) (k 256)) (m 3 v17)) v15
def qZ:=L (s v16 v17) v16
def BE:=L (m 2 Mj) (s v16 v17)
def BF:=L v4 (k 180)
def BG:=L v17 (k 1024)
def BH:=L v17 JR
def BJ:=L v17 Ml
def hY:=L (s v17 (k 1024)) v13
def hZ:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def fP:=L z0 (s v16 v17)
def BK:=L (s v16 (k 1024)) v13
def wO:=L (a Md Mb) v15
def jQ:=L (a MD (m 3 v17)) v14
def gB:=L (s Ms (m 2 MF)) v17
def BL:=L Ms v13
def BM:=L Ms v16
def BP:=L JA (m 9 (k 1024))
def BQ:=L JA (m 15 (k 1024))
def BR:=L JI JZ
def BS:=L JI (m 2 (k 258))
def BT:=L (a v4 (m 2 v7)) Mb
def BU:=L (s JP (m 20 (a (s (m 3 v4) Mb) (k 3)))) (m 2 v9)
def bH:=L z0 v17
def b9:=L (a v2 (m 3 v5)) v17
def BV:=L (a (m (-12) v16) (m 3 JA)) v15
def wP:=L (a Mk v17) (a v7 v4)
def bL:=L (a (a Mz v17) v6) v9
def BX:=L (m 5 v16) JA
def bw:=L (m (-4) v16) v15
def gC:=L (m 7 v16) JA
def r0:=L (s v17 v16) v13
def jR:=L (s v17 Mb) v14
def BY:=L v17 v16
def BZ:=L (m (-5) v16) v15
def D0:=L v17 Mb
def D1:=L Mb v13
def D3:=L Mb v15
def D4:=L v17 MR
def D5:=L Mb v11
def D6:=L (a (m (-3) v16) (m 3 v17)) v15
def d2:=L (a v6 v1) (a (a MB v17) v0)
def z:=E v7 (s (a Mk v17) v4)
def D7:=E JA Mb
def D8:=L (m (-9) v16) v15
def D9:=L Mh (m 2 (n (k 716)))
def Da:=L JE (m 4 (k 282))
def jS:=L (m 16 (a (k 128) z1)) v16
def Db:=L JC (m 4 (k 103))
def Dc:=L (m 4 (a (k 103) z1)) JC
def wQ:=L (m 2 (a (k 726) z1)) JO
def Dd:=L JT (m 2 (k 934))
def De:=L (m 2 (a (k 934) z1)) JT
def Df:=L JE (m 4 (k 286))
def Dg:=L (m 4 (a (k 286) z1)) JE
def Dh:=L JC (m 4 (k 104))
def Di:=L MN JC
def Dj:=L JO (m 2 (k 731))
def Dk:=L (m 2 (a (k 1725) z1)) JI
def Dl:=L JE (m 4 (k 288))
def Dm:=L (m 4 (a (k 288) z1)) JE
def Dn:=L JT (m 2 (k 943))
def Do:=L (m 4 (a (k 393) z1)) JQ
def Dp:=L JC (m 4 (k 105))
def Dq:=L (m 4 (a (k 105) z1)) JC
def jT:=L (k 3) v17
def gD:=L (k 2048) v17
def jU:=L v17 v11
def Ds:=E JA (m 4 v17)
def jV:=L (n v17) v14
def wR:=L (m (-3) v17) v15
def jW:=E JA (m 5 v16)
def jX:=L (m 0 v16) v15
def Dt:=L JE (m 4 (k 333))
def Du:=L (m 4 (a (k 333) z1)) JE
def Dv:=L JO (m 2 (k 102))
def Dw:=L (m 2 (a (k 102) z1)) JO
def bn:=G (m 2 (s (m 3 v4) Mk)) (a (m 3 (s v17 v0)) v6)
def bz:=E JA (m 6 v16)
def bW:=L (s (a (a (s (m 5 (a (a JS v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def wS:=L JH (m 4 (k 686))
def wT:=L (m 4 (a (k 686) z1)) JH
def Dy:=L JE (m 4 (k 427))
def wU:=L (m 4 (a (k 427) z1)) JE
def wV:=L JC (m 4 (k 342))
def Dz:=L M4 JC
def DA:=L JI (m 2 (k 2227))
def jY:=L (m 2 (a (n z1) z1)) JO
def DC:=L (m 4 (a (k 771) z1)) JQ
def DD:=L JE (m 4 (k 429))
def DE:=L (m 4 (a (k 429) z1)) JE
def DF:=L JH (m 4 (k 688))
def wW:=L MP JH
def wX:=L JQ (m 4 (k 773))
def DG:=L (m 4 (a (k 431) z1)) JE
def DH:=L JC (m 4 (k 345))
def DI:=L (m 4 (a (k 345) z1)) JC
def wY:=L JE (m 4 (k 432))
def wZ:=L JH (m 4 (k 694))
def x0:=L (m 4 (a (k 694) z1)) JH
def DK:=L (m 4 (a (k 432) z1)) JE
def DL:=L JC (m 4 (k 346))
def DM:=L Mf JC
def DN:=L JI (m 2 (k 2253))
def DO:=L (m 4 (a (k 780) z1)) JQ
def DP:=L JE (m 4 (k 434))
def DQ:=L (m 4 (a (k 434) z1)) JE
def DS:=L JH (m 4 (k 696))
def x1:=L (m 4 (a (k 696) z1)) JH
def x2:=L JQ (m 4 (k 782))
def i0:=L Mh (m 2 z1)
def x3:=L M2 (m 2 (n (k 350)))
def x4:=L JE (m 4 (k 437))
def DT:=L JH (m 4 (k 702))
def DU:=L (m 4 (a (k 702) z1)) JH
def DV:=L (m 4 (a (k 437) z1)) JE
def DW:=L JC (m 4 (k 350))
def DZ:=L JO (m 2 (n z1))
def I0:=L (m 4 (a (k 355) z1)) JC
def I1:=L (m 2 (a (k 2278) z1)) JI
def I2:=L (m 4 (a (k 436) z1)) JE
def I3:=L (m 2 (a (n (k 350)) z1)) M2
def I4:=L (m 4 (a (k 782) z1)) JQ
def I5:=L (m 2 (a (n (k 349)) z1)) M2
def I6:=L (m 4 (a (k 773) z1)) JQ
def I7:=L (m 2 (a (n (k 345)) z1)) M2
def I8:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def cH:=L JW (s JN v17)
def cp:=L (s Me (m 20 (s JN v17))) (m 2 v9)
def Ia:=L v9 (k 6773)
def Ib:=L (a (k 6773) z1) v9
def Ic:=L (m 2 (a z1 z1)) Mh
def Id:=E v17 z1
def gE:=L (s Me (m 20 JW)) (m 2 v9)
def Ie:=L (m 2 (a (k 2226) z1)) JI
def gF:=L (s JN v17) z0
def gG:=L (s (s (a (m 5 (a (a JS v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def i1:=L (m (-8) v16) v15
def Ig:=L (m 8 v16) JA
def bV:=E v11 Mb
def bJ:=L (m (-3) v16) v15
def Ih:=L JA (m 9 v16)
def Ii:=E JA (m 10 v16)
def d0:=L (m 11 v16) JA
def Ij:=L (m 4 (a (k 725) z1)) JE
def Ik:=L JC (m 4 (k 683))
def Il:=L M2 (m 2 (n (k 685)))
def In:=L (m 4 (a (k 727) z1)) JE
def Io:=L JC (m 4 (k 685))
def Ip:=L (m 4 (a (k 728) z1)) JE
def Iq:=L JC (m 4 (k 686))
def Ir:=L M2 (m 2 (n (k 688)))
def Is:=L (m 4 (a (k 730) z1)) JE
def It:=L JC (m 4 (k 688))
def Iu:=L MP JC
def Iv:=L (m 4 (a (k 731) z1)) JE
def Iw:=L JT (m 2 (k 1376))
def Iy:=L (m 2 (a (k 1376) z1)) JT
def Iz:=L JC (m 4 (k 689))
def IA:=L (m 4 (a (k 689) z1)) JC
def IB:=L (m 2 (a (k 4221) z1)) JI
def IC:=L v11 (k 4136)
def ID:=L (m 2 (a (k 1378) z1)) JT
def IE:=L JC (m 4 (k 690))
def IF:=L (m 4 (a (k 690) z1)) JC
def IG:=L (a (k 2933) z1) v3
def IH:=L JT (m 2 (k 1380))
def II:=L (m 2 (a (k 1380) z1)) JT
def IJ:=L JC (m 4 (k 691))
def IK:=L (m 4 (a (k 691) z1)) JC
def IL:=L (a (k 2937) z1) v3
def IM:=L JI (m 2 (k 4234))
def IN:=L (m 2 (a (k 4234) z1)) JI
def IO:=L JT (m 2 (k 1382))
def IP:=L (m 2 (a (k 1382) z1)) JT
def IQ:=L JC (m 4 (k 692))
def IR:=L (a (k 3408) z1) v9
def IS:=L JI (m 2 (k 4240))
def IT:=L (m 2 (a (k 4240) z1)) JI
def IU:=L JT (m 2 (k 1384))
def IV:=L (m 2 (a (k 1384) z1)) JT
def IW:=L JC (m 4 (k 693))
def IX:=L (m 4 (a (k 693) z1)) JC
def IY:=L (a (k 3413) z1) v9
def IZ:=L JI (m 2 (k 4246))
def J0:=L (m 2 (a (k 4246) z1)) JI
def J1:=L (m 4 (a (k 729) z1)) JE
def J3:=L (m 2 (a (n (k 688)) z1)) M2
def J4:=L (m 4 (a (k 726) z1)) JE
def J5:=L (m 2 (a (n (k 685)) z1)) M2
def x6:=L (a (k 2901) z1) v3
def J6:=L JI (m 2 (k 4181))
def J7:=L (m 2 (a (k 4181) z1)) JI
def x7:=E v11 MR
def J8:=L JA (m 15 v16)
def x8:=L (s v11 v17) v8
def J9:=E v11 (m 3 v17)
def Jb:=E JA (m 16 v17)
def Jc:=L (m 17 v16) JA
def Jd:=L (m 4 v16) v11
def Je:=L (m 4 v16) v8
def x9:=L (a Md MS) v15
def xa:=L (a MD (m 3 v18)) v14
def i2:=L (m 4 (s (s (a v16 Mk) v7) v4)) v18
def Jf:=L (s v18 (k 1024)) v13
def xb:=L (s Ms (m 2 MF)) v18
def xc:=L (a Md (m 2 v18)) v15
def Jh:=L v18 (s Ms (k 1024))
def Ji:=L Ms v18
def xd:=L (s v18 v17) v13
def Jj:=L v18 v17
def Jk:=L (m (-5) v17) v15
def xe:=L (s v18 MS) v14
def Jl:=L v18 MS
def xf:=L MS v13
def Jm:=L MS v15
def Jn:=L v18 (m 3 v17)
def Jq:=L v17 v14
def Jr:=L (m 9 v17) v15
def Js:=L MS v11
def Jt:=L (a (m (-3) v17) (m 3 v18)) v15
def Ju:=L z0 (s v17 v18)
def Jv:=L (s v17 v18) v17
def J:Int:=120
def bi:Int:=140982461
def bA:Int:=319550452
def bC:Int:=489199726
def bD:Int:=85006280
def bF:Int:=604655876
def bI:Int:=281964922
def bM:Int:=1379781424
def bN:Int:=1406387344
def bO:Int:=1601024984
def bP:Int:=1996156304
def bQ:Int:=856187048
def bX:Int:=1467599178
def bY:Int:=255018840
def bZ:Int:=1233169976
def ca:Int:=1813967628
def cb:Int:=509636004
def cc:Int:=563929844
def cd:Int:=822421420
def ch:Int:=2134711616
def ci:Int:=3667023232
def cj:Int:=4107114024
def ck:Int:=5188909400
def cl:Int:=845894766
def cq:Int:=2568561144
def cr:Int:=422947383
def cs:Int:=842105264
def ct:Int:=995922520
def cx:Int:=200
def cA:Int:=11001069696
def cB:Int:=12606808341
def cC:Int:=15566728200
def cD:Int:=2526315792
def cE:Int:=4139344272
def cF:Int:=5988468912
def cG:Int:=6404134848
def cI:Int:=468795790
def cL:Int:=13123103104
def cM:Int:=146876897696
def cN:Int:=46315790073
def cR:Int:=1528908012
def cS:Int:=2467264260
def cT:Int:=3699509928
def cU:Int:=421052632
def cV:Int:=593820515
def d1:Int:=12321342072
def d3:=-8449729577
def d4:Int:=4219162032
def d5:Int:=4687957900
def db:Int:=1187641030
def dc:Int:=1263157896
def dd:Int:=2987767560
def de:Int:=4803074952
def df:Int:=958651356
def dj:Int:=104059949908
def dk:Int:=152002480524
def dl:Int:=2375282060
def dm:Int:=26014987477
def dn:Int:=4202269447
def dp:Int:=7997520276
def dq:Int:=937591580
def dw:Int:=15438596691
def dx:Int:=39369309312
def dy:Int:=440630693088
def dC:Int:=11876410300
def dD:Int:=7858409461
def dE:Int:=91247471466
def dJ:Int:=1035904536
def dK:Int:=1409824610
def dL:Int:=16992453495
def dM:Int:=2648412643
def dN:Int:=2935198356
def dO:Int:=3627935256
def dP:Int:=7125846180
def dQ:Int:=76040141028
def dV:=-21111674265
def dW:=-2424120644
def dX:Int:=101915956818
def dY:Int:=1406387370
def dZ:Int:=1917302712
def e0:Int:=193059161684
def e1:Int:=210526316
def e2:Int:=234397895
def e3:Int:=2819649220
def e4:Int:=332655924602
def e5:Int:=510037680
def e6:Int:=5639298440
def ef:=-5011279717
def eg:Int:=14882154032
def eh:Int:=160000000800
def ei:Int:=1691789532
def ej:Int:=27705791895
def ek:Int:=2812774740
def el:Int:=3556161784
def em:Int:=4280935240
def en:Int:=7034058398
def eo:Int:=800000004000
def ep:Int:=9285504560
def er:Int:=9980781520
def eF:Int:=1067355808
def eG:Int:=15438596252
def eH:Int:=16870290408
def eI:Int:=1833511616
def eJ:Int:=23992560828
def eK:Int:=2594454700
def eL:Int:=474141097
def eM:Int:=49871937
def eN:Int:=62557595236
def eO:Int:=6898907120
def eP:Int:=76888868776
def eQ:Int:=8005124920
def eR:Int:=906983814
def fc:Int:=10355742112
def fd:Int:=10668485352
def fe:Int:=11932262604
def ff:Int:=127509420
def fg:Int:=12808269696
def fh:Int:=132573451836
def fi:Int:=1375350611
def fj:Int:=159775226
def fk:Int:=22002139392
def fl:Int:=23157894378
def fm:Int:=2411309154
def fo:Int:=244599863
def fp:Int:=24642684144
def fq:Int:=25321331284
def fr:Int:=29461299207
def fs:Int:=302327938
def ft:Int:=3042888102
def fu:Int:=31133456400
def fv:Int:=3202067424
def fw:Int:=3573005723
def fx:Int:=42503140
def fy:Int:=4494531138
def fz:Int:=456007441572
def fA:Int:=45759348616
def fB:Int:=479325678
def fC:Int:=480000002400
def fD:Int:=50353261017
def fE:Int:=5334242676
def fF:Int:=5413630480
def fG:Int:=5500534848
def fH:Int:=6516412586
def fI:Int:=733799589
def fJ:Int:=7783364100
def fK:Int:=8061918770
def fL:Int:=8404538894
def fQ:=-272135567926
def fR:Int:=12002046021
def fS:Int:=123018258645
def fT:Int:=1232969535
def fU:Int:=1418529353028
def fV:Int:=16985992803
def fW:Int:=1894258787616
def fX:Int:=19212404544
def fY:Int:=20064261789
def fZ:Int:=20438330012
def g0:Int:=265741050384
def g1:Int:=266389508872
def g2:Int:=2765240454
def g3:Int:=28818606816
def g4:Int:=28905853672
def g5:Int:=33003209088
def g6:Int:=3562923090
def g7:Int:=36964026216
def g8:Int:=46700184600
def g9:Int:=49504813632
def ga:Int:=50757917558
def gb:Int:=55446039324
def gc:Int:=6160671036
def gd:Int:=663695998968
def gf:Int:=70050276900
def gg:Int:=92631577512
def gH:=-158123889924
def gI:Int:=0xee34ea5e76
def gJ:Int:=1026778506
def gK:Int:=104059873908
def gL:Int:=10673558080
def gM:Int:=114084174528
def gN:Int:=11826538363
def gO:Int:=1297227350
def gP:Int:=1411752344
def gQ:Int:=141180394432
def gR:Int:=14452926836
def gS:Int:=15639398809
def gT:Int:=1608247462602
def gU:Int:=1612383754
def gV:Int:=16754669022
def gW:Int:=1770706451848
def gX:Int:=17780808920
def gY:Int:=180948818684
def gZ:Int:=18335116160
def h0:Int:=199773011900
def h1:Int:=2028592068
def h2:Int:=20535570120
def h3:Int:=206700947356
def h4:Int:=21377538540
def h5:Int:=22176075988
def h6:Int:=23752820600
def h7:Int:=2394157778
def h8:Int:=2548180020
def h9:Int:=25944547000
def ha:Int:=277933462604
def hb:Int:=281580409760
def hc:Int:=3120568086
def hd:Int:=32005456056
def he:Int:=33711908456
def hf:Int:=33971985606
def hg:Int:=34383999060
def hh:Int:=35629230900
def hi:Int:=3648648633080
def hj:Int:=36876483000
def hk:Int:=3720538508
def hl:Int:=38172866702
def hm:Int:=4112107100
def hn:Int:=45724179655
def ho:Int:=459392110254
def hp:Int:=46176319825
def hq:Int:=481921051766
def hr:Int:=4979612600
def hs:Int:=533677904
def ht:Int:=6165849880
def hu:Int:=618833280450
def hv:Int:=64863910932
def hw:Int:=6780192054
def hx:Int:=7272361932
def hy:Int:=729635478052
def hz:Int:=747797008344
def hA:Int:=82186397216
def hB:Int:=88610530176
def hC:Int:=916755808
def hD:Int:=98447116492
def i4:=-114999192672
def i5:=-2053557012
def i6:=-25349188731
def i7:=-32988084565
def i8:=-958651356
def i9:Int:=102676650496
def ia:Int:=108971639256
def ib:Int:=11285315031
def ic:Int:=11501835762
def ie:Int:=1169634518256
def ig:Int:=11921521823
def ih:Int:=11926282237
def ii:Int:=1284280572
def ij:Int:=14063873700
def ik:Int:=145289463200
def il:Int:=15207911911
def im:Int:=15995040552
def io:Int:=1607539436
def ip:Int:=167457436448
def iq:Int:=1778080892
def ir:Int:=19635576003
def it:Int:=203831913636
def iu:Int:=2069672136
def iv:Int:=208119854216
def iw:Int:=21102169252
def ix:Int:=2114736115
def iy:Int:=220822574948
def iz:Int:=2401537476
def iA:Int:=26246206208
def iB:Int:=2986218566842
def iC:Int:=2994234456
def iD:Int:=30415823822
def iE:Int:=320060184320
def iF:Int:=32020674240
def iG:Int:=32247675080
def iH:Int:=331029328379
def iI:Int:=33253948840
def iJ:Int:=33298688609
def iK:Int:=33302568112
def iL:Int:=334103352912
def iM:Int:=350488037648
def iN:Int:=38028058176
def iO:Int:=382227003
def iP:Int:=3974278320
def iQ:Int:=428093524
def iR:Int:=450060567600
def iS:Int:=46315788756
def iT:Int:=4716443672
def iU:Int:=47985121656
def iV:Int:=5052631584
def iW:Int:=55005348480
def iX:Int:=5770900502
def iY:Int:=591126879420
def iZ:Int:=5944966456
def j0:Int:=59771925248
def j1:Int:=616816065
def j2:Int:=62867275688
def j3:Int:=652507821820
def j4:Int:=6561551552
def j5:Int:=689890712
def j6:Int:=69856932056
def j7:Int:=744065448208
def j8:Int:=746941890
def j9:Int:=77833641000
def ja:Int:=800512492
def jb:Int:=837041325365
def jc:Int:=866185525
def jd:Int:=889040446
def je:Int:=919099342
def jf:Int:=924877482
def jg:Int:=9375915800
def jh:Int:=9908116384
def ji:Int:=995419771478
def jj:Int:=998078152
def jZ:=-104059949908
def l0:=-12321342072
def l1:=-15033839151
def l2:=-266389508872
def l3:=-30735109901
def l4:=-319550452
def l5:=-4731772678
def l6:=-4803074952
def l7:=-6449535016
def l8:=-6574891491
def l9:=-799168526616
def la:=-952951605099
def lb:Int:=0xfa1a94a608
def lc:Int:=10267785060
def ld:Int:=10944065114
def lf:Int:=110411287474
def lg:Int:=110719048644
def lh:Int:=114001860393
def li:Int:=11922834960
def lj:Int:=12355838240
def lk:Int:=1266341488
def ll:Int:=1268842149
def lm:Int:=1273441224296
def ln:Int:=127409001
def lo:Int:=1274090010
def lp:Int:=12861115888
def lq:Int:=12972273500
def lr:Int:=13137687477
def ls:Int:=13258408511
def lu:Int:=132646532888
def lv:Int:=13638889600
def lw:Int:=14149331016
def lx:Int:=1462513177064
def ly:Int:=15055396404
def lz:Int:=151059783051
def lA:Int:=1544113705997
def lB:Int:=154702606236
def lC:Int:=15493006058
def lD:Int:=157681998976
def lE:Int:=16010337120
def lF:Int:=1692615175011
def lG:Int:=176605903032
def lH:Int:=1894736844
def lI:Int:=19271088341
def lJ:Int:=19640866138
def lK:Int:=2021881448
def lL:Int:=2053557012
def lM:Int:=205605355
def lN:Int:=2105263160
def lO:Int:=21336970704
def lP:Int:=21347116160
def lQ:Int:=214046762
def lR:Int:=217551753
def lS:Int:=2201398767
def lT:Int:=220868358428
def lU:Int:=22203259892
def lV:Int:=2222263247
def lW:Int:=223123104200
def lX:Int:=22865542010
def lY:Int:=240000001200
def lZ:Int:=2424120644
def o0:Int:=2465939070
def o1:Int:=248980630
def o2:Int:=2489806300
def o3:Int:=25213616682
def o4:Int:=25349188731
def o5:Int:=2667121338
def o6:Int:=2720951442
def o7:Int:=27502674240
def o8:Int:=27763293264
def o9:Int:=277917627302
def oa:Int:=28196497000
def ob:Int:=304158238220
def oc:Int:=30585780050
def od:Int:=30803355180
def oe:Int:=308292494
def og:Int:=3082924940
def oh:Int:=31372656662
def oi:Int:=326253910910
def oj:Int:=3325083863
def ol:Int:=344945356
def om:Int:=351596836
def oo:Int:=35556021398
def op:Int:=36670232320
def oq:Int:=37617716770
def os:Int:=38228739178
def ot:Int:=382528260
def ou:Int:=38916820500
def ov:Int:=39271152006
def ow:Int:=40000000200
def ox:Int:=400256246
def oy:Int:=4073478506
def oz:Int:=41071140240
def oA:Int:=42223348530
def oB:Int:=42738329378
def oC:Int:=44191150612
def oD:Int:=47294104995
def oE:Int:=495010288396
def oF:Int:=499039076
def oG:Int:=51027904068
def oH:Int:=51889094000
def oI:Int:=522179710732
def oJ:Int:=53342426760
def oK:Int:=5336779040
def oL:Int:=53449078684
def oM:Int:=54555558400
def oN:Int:=56619976010
def oO:Int:=59073686784
def oP:Int:=5936797511
def oQ:Int:=5938205150
def oR:Int:=5998140207
def oS:Int:=60162655350
def oT:Int:=6024988122772
def oU:Int:=60730060462
def oV:Int:=62048345845
def oW:Int:=631578948
def oX:Int:=6330332821
def oY:Int:=6449535016
def oZ:Int:=65544738939
def q0:Int:=66597377218
def q1:Int:=69217953096
def q2:Int:=7099742506
def q3:Int:=7153444877276
def q4:Int:=7321611000
def q5:Int:=75353573904
def q6:Int:=76574778426
def q7:Int:=77192981260
def q8:Int:=84167196656
def q9:Int:=852775244215
def qa:Int:=8568009644
def qb:Int:=86773931412
def qc:Int:=8890404460
def qd:Int:=9152333808
def qe:Int:=9175734015
def qf:Int:=91792599488
def qg:Int:=94525383220
def qh:Int:=957145008693
def qi:Int:=98964253695
def qj:Int:=99907704336
def r5:=-126670045590
def r6:=-13137687477
def r7:=-14544723864
def r8:=-20979677066
def r9:=-210618023280
def ra:=-21916304970
def rb:=-30067678302
def rc:=-62867275688
def rd:=-63335022795
def re:=-895407098172
def rf:=-9235263965
def rg:=-924874924
def rh:=-995922520
def ri:Int:=103135059784
def rj:Int:=104310880572
def rk:Int:=104546812128
def rl:Int:=104654392584
def rm:Int:=108626613904
def rn:Int:=116976764176
def ro:Int:=125399188436
def rp:Int:=126595603904
def rq:Int:=127118701120
def rr:Int:=1288110171240
def rs:Int:=133194754436
def rt:Int:=1348643372472
def ru:Int:=138966731302
def rv:Int:=140238183480
def rw:Int:=168671724780
def rx:Int:=182494942932
def ry:Int:=189935842330
def rz:Int:=190234323244
def rA:Int:=209527263892
def rB:Int:=212388933716
def rC:Int:=257837677060
def rD:Int:=265146903672
def rE:Int:=307683015704
def rF:Int:=352612046408
def rG:Int:=361897550968
def rH:Int:=386241905240
def rI:Int:=492384473576
def rJ:Int:=514383963060
def rK:Int:=532194242375
def rL:Int:=647025221860
def rM:Int:=785674293228
def rN:Int:=832505707284
def rO:Int:=912014883144
@[reducible] def c0:List FQ.C:=[p [eS,qk] [1,1],p [yu,zG] [1,1],p [qk,eS] [1,1]]
@[reducible] def c1:List FQ.C:=[p [b5,Ay,B0] [1,1,1],p [b5,BN,DX] [1,1,1],p [Jo,qk,xi] [1,1,1],p [qn,qo,xH] [4,1,1],p [qn,qo,xO] [4,1,1],p [qn,qo,xW] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [y3,ye] [1,1],p [b5,yk,hH,t3] [3,1,1,2],p [yA,yG] [1,1],p [tc,tg] [1,1],p [tg,tc] [1,1]]
@[reducible] def c3:List FQ.C:=[p [b5,fN,z8,gk,jq] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [ts,tt,tu,tw,cy,tE] [12,-6,1,10,-6,2],p [ts,tt,tu,cy,tE,tw] [12,-6,1,-6,2,10]]
@[reducible] def c5:List FQ.C:=[p [f,Af,Ag,Ah,Aj,Am,An] [1,1,-1,-1,1,1,3],p [b5,tV,tW,tZ,w0,w3,w4] [10,12,-6,1,10,-6,2],p [b5,j,cv,bU,AB,wd,AF] [5,3,3,3,4,1,6],p [b5,j,AG,AH,AK,AL] [2,1,1,1,-3,1],p [b5,tV,tW,tZ,w3,w4,w0] [10,12,-6,1,-6,2,10],p [f,dU,i,qO,B7,Bb,Bi] [28,12,4,4,-1,4,12],p [b5,j,gy,Bu,qW,bp,BD] [7,6,2,-8,3,3,12],p [b5,j,cv,bU,BI,wd,BO] [5,3,3,3,4,1,6],p [b5,j,gy,BW,qW,bp,D2] [7,6,2,-8,3,3,12],p [r1,r2,Dr,Dx,DB] [4,1,4,4,10],p [r1,r2,DJ,DR,DY] [4,1,4,4,10],p [r1,r2,I9,If,Im] [4,1,4,4,10],p [b5,j,gy,qW,bp,Ix] [11,6,2,3,3,4],p [b5,j,cv,bU,ee,x5,J2] [5,3,3,3,1,4,6]]
@[reducible] def c6:List FQ.C:=[p [f,dU,i,qO,Ja,Jg,Jp,Jw] [7,2,1,1,1,1,-1,3],p [f,Jx,Jy,r3,xg,Jz,xh,gk] [4,8,28,24,-9,8,36,24],p [b5,i3,r4,xj,xk,xl,xm] [28,17,6,-2,17,8,14],p [ql,qm,xn,xo,xp,xq] [3,6,-2,3,6,8],p [b5,fN,gh,gi,xr,hE,xs] [38,12,-13,2,5,7,13],p [ql,qm,rP,xt,xu,xv] [3,6,-1,3,6,10],p [b5,fN,gh,gi,xw,xx,hE] [24,6,-9,1,9,5,6],p [b5,fN,gh,gi,xy,hE,xz] [38,12,-13,2,5,7,13],p [ql,qm,rP,xA,xB,xC] [3,6,-1,3,6,10],p [b5,fN,gh,gi,xD,xE,xF] [36,6,-3,1,9,5,6],p [b5,fN,gh,gi,xG,hE,xI] [38,12,-13,2,5,7,13],p [b5,i3,r4,rQ,xJ,xK,rR] [20,13,6,-1,13,4,10],p [b5,fN,gh,gi,hE,xL,xM] [4,6,-4,1,6,4,10],p [b5,j,rS,qp,xN,xP,dF,qq] [7,6,8,8,2,3,3,12],p [b5,i3,r4,rQ,xQ,xR,rR] [20,13,6,-1,13,4,10],p [b5,j,gy,jk,xS,xT,xU] [80,24,7,14,3,12,17],p [f,j,rS,xV,xX,xY,xZ,y0] [16,16,17,4,8,3,8,12],p [b5,j,eT,eU,eV,eW,y1,y2] [24,44,11,22,4,22,17,16],p [b5,j,eT,eU,eV,eW,y4,y5] [24,44,11,22,4,22,17,16],p [b5,j,eT,eU,eV,eW,y6,y7] [24,44,11,22,4,22,17,16],p [b5,j,eT,eU,eV,eW,y8,y9] [24,44,11,22,4,22,17,16],p [b5,j,eT,eU,eV,eW,ya,yb] [152,76,11,22,4,38,49,16],p [b5,j,eT,eU,eV,eW,yc,yd] [152,76,11,22,4,38,49,16],p [b5,j,eT,eU,eV,eW,yf,yg] [10,5,22,44,8,27,17,49],p [b5,j,eT,eU,eV,eW,yh,yi] [56,28,11,22,4,22,17,16]]
@[reducible] def c7:List FQ.C:=[p [f,j,cv,bU,jl,rT,rU,yj,rV] [1,51,43,2,2,1,4,-1,1],p [f,dU,i,bU,fM,hF,jm,hG,yl] [14,6,1,2,2,2,5,-1,1],p [f,dU,i,bU,fM,hF,jm,hG,ym] [14,6,1,2,2,2,5,-1,1],p [f,dU,i,bU,fM,hF,hG,rW,yn] [14,6,6,2,2,12,-6,1,10],p [f,j,i,rX,hF,yo,rW,yp,gk] [8,6,2,2,12,-6,1,10,6],p [b5,rY,rZ,r3,xg,t0,gj,xh] [14,4,12,8,-3,6,6,12],p [f,j,cv,bU,jl,rT,rU,yq,rV] [1,51,43,2,2,1,4,-1,1],p [f,dU,i,bU,fM,t1,jm,hG,yr] [14,6,1,2,2,2,5,-1,1],p [f,dU,i,bU,fM,t1,jm,hG,ys] [14,6,1,2,2,2,5,-1,1],p [b5,rY,rZ,t2,yt,t0,gj,yv] [14,4,12,8,-3,6,6,12],p [f,j,gy,jk,t4,t5,yw,yx,t6] [1,9,3,4,6,-1,10,4,9],p [f,j,gy,jk,t4,t5,yy,yz,t6] [1,9,3,4,6,-1,10,4,9],p [f,j,qp,t7,t8,t9,ta,yB,yC] [3,3,2,3,1,-3,4,2,3]]
@[reducible] def c8:List FQ.C:=[p [b5,j,cv,bU,I,qr,tb,yD,yE,yF] [10,14,6,6,2,2,12,-6,1,10],p [f,j,i,rX,hF,yH,yI,yJ,yK,yL] [14,6,2,2,12,6,-6,1,16,6],p [f,dU,i,qO,yM,tb,yN,yO,yP,yQ] [14,6,2,2,6,12,-6,1,10,6],p [b5,i3,r3,yR,td,te,dF,yS,yT,gk] [336,76,152,23,8,8,168,412,16,164],p [b5,i3,t2,yU,td,te,dF,yV,yW,gk] [336,76,152,23,8,8,168,412,16,164],p [f,j,cv,bU,jl,jn,tf,th,yX,ti] [1,51,43,2,2,1,1,4,-1,1],p [f,j,cv,bU,jl,jn,tf,th,yY,ti] [1,51,43,2,2,2,1,4,-1,1],p [f,dU,i,bU,fM,jn,tj,tk,tl,yZ] [14,6,1,2,2,2,2,5,-1,1],p [f,dU,i,bU,fM,jn,tj,tk,tl,z2] [14,6,1,2,2,1,2,5,-1,1],p [b5,j,cv,bU,ee,qs,es,et,z3,z4] [25,15,15,15,5,13,6,-1,13,4],p [f,j,jo,jp,qt,es,et,z5,z6,z7] [15,15,15,5,16,12,-2,6,2,10],p [b5,j,cv,tm,tn,tp,tq,z9,za,tr] [237,163,163,11,26,60,-10,130,40,163],p [b5,j,cv,bU,ee,qu,qv,zb,zc] [25,15,15,15,5,6,-1,26,4],p [f,j,i,zd,ze,zf,es,et,zg,zh] [80,66,66,66,2,12,40,-15,60,50],p [b5,j,cv,bU,ee,qs,es,et,zi,zj] [25,15,15,15,5,13,6,-1,13,4],p [f,j,jo,jp,qt,es,et,zk,zl,zm] [15,15,15,5,16,12,-2,6,2,10],p [b5,j,cv,tm,tn,tp,tq,zn,zo,tr] [237,163,163,11,26,60,-10,130,40,163],p [b5,j,cv,bU,ee,qu,qv,zp,zq] [25,15,15,15,5,6,-1,26,4],p [f,j,jo,jp,zr,es,et,zs,t3,zt] [146,66,146,2,12,40,-15,60,80,50],p [b5,j,cv,bU,ee,qs,es,et,zu,zv] [25,15,15,15,5,13,6,-1,13,4],p [f,j,jo,jp,qt,es,et,zw,zx,zy] [15,15,15,5,16,12,-2,6,2,10],p [f,j,qp,t7,t8,t9,zz,zA,ta,zB] [15,15,6,15,5,-13,1,4,20,13],p [f,dU,i,zC,zD,zE,es,et,zF,zH] [9,8,9,1,3,9,6,-1,5,4],p [b5,j,cv,bU,ee,qu,qv,zI,zJ] [25,15,15,15,5,6,-1,26,4],p [f,j,zK,jk,zL,zM,zN,zO,zP,zQ] [107,29,4,83,17,150,-25,68,125,100],p [b5,j,cv,bU,ee,qw,qx,tv,zR,zS] [15,9,9,41,3,22,4,16,34,16],p [b5,j,cv,bU,ee,qw,qx,tv,zT,zU] [15,9,9,41,3,22,4,16,34,16],p [b5,j,cv,bU,ee,qw,qx,x5,zV] [20,12,12,12,4,33,6,49,24],p [b5,zW,zX,zY,zZ,A0,A1,qy,A2] [14,17,4,12,8,3,6,6,12]]
@[reducible] def c9:List FQ.C:=[p [b5,j,cv,bU,I,qr,tx,ty,tz,A3,A4] [39,7,3,3,1,1,12,-17,4,14,11],p [b5,j,i,bU,tA,tB,tC,tD,A5,A6,qy] [8,24,12,12,6,6,-3,2,11,4,24],p [b5,j,cv,bU,I,qr,tx,ty,tz,A7,A8] [39,7,3,3,1,1,12,-17,4,14,11],p [b5,j,i,bU,A9,tA,tB,tC,tD,Aa,qy] [24,24,12,12,7,16,6,-8,3,10,24],p [b5,j,cv,tF,tG,tH,tI,tJ,Ab,Ac] [40,84,84,55,110,20,30,2,5,4],p [b5,j,cv,tF,tG,tH,tI,tJ,Ad,Ae] [40,84,84,55,110,20,30,2,5,4]]
@[reducible] def c10:List FQ.C:=[p [bG,b,f,jr,h,o,l,c,U,bR,W,q,js,d,x,cm] [1,ox,112680692,80,om,10,e2,ow,6561550212,1500,6561550132,6330332341,-3761771357,oF,ol,lQ],p [bG,b,b7,b8,b3,i,I,h,o,c,g,d6,bx,q,jt,tK] [12,de,cF,cE,177746884372,155263801348,22483123824,d4,J,412502945688,44994858792,dq,200230003396,132219488652,-20661230831,cq],p [bG,b,b7,b8,b3,i,I,h,o,c,g,d6,bx,q,tL,tM] [12,de,cF,cE,177746884372,155263801348,22483123824,d4,J,412502945688,44994858792,dq,200230003396,132219488652,20661230831,cq],p [bG,b,b7,b8,b3,f,h,o,l,c,g,bx,gl,gm,tN,qz] [1,ox,oF,ol,231215331,6674229944,om,10,e2,36719224424,3280775776,13123099304,oX,j4,1640387888,lQ],p [cu,b,f,i,jr,h,o,l,c,U,W,q,js,d,x,cm] [1,o1,6068938176,5931581948,80,e1,10,bi,ow,3998760298,3998760218,3720538028,-2191630177,oe,lM,ln],p [cu,b,b7,b8,i,h,o,c,g,d6,bx,W,q,ce,jt,tK] [12,dd,cT,cS,22761325028,cD,J,453238877268,13226808876,cc,48417658348,lw,30064589588,48417663148,-12214189931,cR],p [cu,b,b7,b8,i,B,I,h,o,c,g,d6,W,q,tL,tM] [12,dd,cT,cS,119596641724,48417658348,4800,cD,J,453238872468,13226813676,cc,14149326216,78482252736,12214189931,cR],p [cu,b,b7,b8,e,f,h,o,l,c,g,bx,gl,gm,tN,qz] [4,ct,bZ,cd,22613442872,16544462264,cs,40,cc,dk,dp,8263750112,eg,im,3998760137,cb],p [bs,b,f,jr,h,o,l,c,U,bR,W,q,js,d,x,cm] [1,fj,3306656511,80,e1,10,bi,9820433069,1236478633,2965790974,1236478553,3517028719,-2028591748,fs,fx,fo],p [bs,b,bv,e,f,h,o,l,c,g,bx,gl,gm,tO,qA,Ai] [2,bA,bF,10492684200,9086268368,cU,20,bI,dw,dn,4945912292,en,fL,2590334449,bD,bC],p [bs,b,bv,e,f,h,l,c,g,bx,gl,gm,tO,qA,dg,tP] [2,bA,bF,10492684200,9086268368,cU,bI,dw,dn,4945912292,en,fL,2590334449,bD,20,bC],p [bs,b,bv,e,f,h,o,l,c,g,bx,gl,gm,qA,Ak,Al] [2,bA,bF,10492684200,9086268368,cU,20,bI,dw,dn,4945912292,en,fL,bD,2101134723,bC],p [bh,b,f,jr,o,l,c,U,bR,W,q,js,d,x,cm] [5,5133892530,58676057400,401,50,2969102575,4445202230,21803001262,63126963555,21803000861,78196991639,-46176318221,6486136750,4583779040,2668389520]]
@[reducible] def c11:List FQ.C:=[p [bG,b,b7,b8,b3,i,I,h,o,ju,bx,W,q,bb,bd,cO,hI] [4,bO,bP,bM,91905222478,123317733024,6091166254,bN,40,d5,55804766032,1403208354,81576826084,r6,bQ,143123352360,dq],p [bG,b,b7,b8,b3,h,o,bq,c,U,br,d6,bx,W,bb,bd,eX] [6,iz,iC,iu,34005259772,2109581016,60,66109744326,228748902240,9592729186,32104464154,cI,100115001698,11241561912,-26858051497,ii,66109744326],p [bG,b,b7,b8,b3,i,I,h,o,c,g,bx,q,bb,bd,hJ,eY] [4,bO,bP,bM,32840131954,23001791996,eH,bN,40,cM,cL,28614610212,oL,d3,bQ,cI,d5],p [bG,b,b7,b8,b3,i,I,h,o,bq,c,g,bx,q,bb,bd,qB] [4,bO,bP,bM,58623900404,27689749896,7494374608,bN,40,d5,cM,cL,iK,oL,d3,bQ,cI],p [bG,b,b7,b8,b3,h,o,bq,c,U,bx,W,q,ce,bb,bd,tQ] [4,bO,bP,bM,26027193856,bN,40,ij,eh,iA,23926652312,iA,13357997528,2587417956,d3,bQ,cI],p [bG,b,b7,b8,b3,I,h,o,c,g,bx,q,ce,bb,bd,gn,tR] [4,bO,bP,bM,40091067556,9838353558,bN,40,cM,cL,iK,34916245836,4468959148,d3,bQ,7031936850,cI],p [bG,b,b7,b8,b3,h,o,bq,c,U,bx,W,q,ce,bb,bd,qC] [12,de,cF,cE,96833413168,d4,J,jg,fC,22483123824,qj,50610871224,54137866284,49953874968,i6,cq,e2],p [bG,b,b7,b8,b3,h,o,bq,c,U,bx,W,q,ce,bb,bd,tS] [24,9606149904,11976937824,8278688544,193666826336,8438324064,240,jg,960000004800,44966247648,199815408672,101221742448,108275732568,118659581536,-50698377462,5137122288,e2],p [bG,b,b7,b8,i,B,I,h,o,c,U,W,q,bb,bd,eu,eY] [4,bO,bP,bM,5174832712,9862778612,21095812150,bN,40,eh,40310076708,33278141458,15945415484,d3,bQ,cI,ij],p [bG,b,b7,b8,i,B,I,h,o,bq,c,g,W,q,bb,bd,tT] [4,bO,bP,bM,5174832712,iK,14063875300,bN,40,d5,149683312804,10316687996,2806415108,34697247084,d3,bQ,cI],p [bG,b,b7,b8,B,I,h,o,c,g,bx,W,q,bb,bd,eu,tR] [4,bO,bP,bM,27199183331,18995270606,bN,40,149439875398,10560125402,1415426881,2562977702,34697247084,d3,bQ,e2,e2],p [bG,b,b7,b8,i,B,I,h,o,bq,c,g,W,q,bb,bd,qC] [12,de,cF,cE,6148582336,qj,46879583800,d4,J,jg,444361980512,35638021888,3731287424,104091741252,i6,cq,e2],p [bG,b,b7,b8,b3,i,B,I,h,o,bq,c,g,q,bb,bd,tS] [24,9606149904,11976937824,8278688544,11289256752,34875678176,199815408672,101221742448,8438324064,240,jg,881261386176,78738618624,226935314104,-50698377462,5137122288,e2],p [bG,b,b7,b8,i,B,I,h,o,c,g,bx,q,bb,bd,gn,hK] [4,bO,bP,bM,8937918296,23464216154,9838353558,bN,40,cM,cL,9838351958,39385204984,d3,bQ,7031936850,cI],p [bG,b,b7,b8,I,h,o,c,cW,g,q,bb,bd,e7,A,go,eY] [80,32020499680,39923126080,27595628480,808064191235,28127746880,800,2937537953920,673926025405,262462062080,210543267320,-168994591540,17123740960,7153652553,1686059925980,lV,594514836710],p [bG,b,b7,b8,B,I,h,o,bq,c,g,bx,ce,bb,bd,A,qB] [4,bO,bP,bM,5174821720,7494374608,bN,40,d5,cM,cL,28127746392,oL,d3,bQ,79208407472,cI],p [bG,b,b7,b8,I,h,o,c,cW,g,q,bb,bd,e7,A,tU,eY] [40,16010249840,19961563040,13797814240,365142488795,14063873440,400,1468768976960,375852619525,131231031040,60826368720,-84497295770,8561870480,2465694653,909697860400,lV,263923469650],p [bG,b,b7,b8,B,I,h,o,bq,c,g,bx,q,bb,bd,A,tQ] [4,bO,bP,bM,2368405604,iA,bN,40,ij,cM,cL,21558246708,15945415484,d3,bQ,47317576504,cI],p [bG,b,b7,b8,b3,i,B,I,h,o,c,g,q,bb,bd,e7,e8] [44,17611274824,21957719344,15177595664,46480739162,56125480156,352264375532,185573194488,15470260784,440,1615645874656,144354134144,419173381124,-92947025347,9418057528,dY,3750366320],p [bG,b,b7,b8,I,h,o,c,cW,g,q,bb,bd,e7,A,fO,eY] [500,200128123000,249519538000,172472678000,4469834921940,175798418000,5000,18359612212000,5059275521700,1640387888000,715884344060,-0xf5eb642805,107023381000,45265894268,0xa6c4402e030,lV,3710162071320],p [bG,b,b7,b8,B,I,h,o,bq,c,g,bx,q,bb,bd,A,qC] [12,de,cF,cE,96176416912,50610871224,d4,J,jg,dy,dx,3731287424,104091741252,i6,cq,1313992512,e2],p [bG,b,b7,b8,I,h,o,c,cW,g,q,bb,bd,e7,A,gp,eY] [1040,416266495840,519000639040,358743170240,9338146281380,365660709440,10400,38187993400960,0x983a858232c,3412006807040,1581485586720,-2196929690020,222608632480,95219746436,23652144370400,lV,7706470244760],p [bG,b,b7,b8,f,h,o,c,d6,bb,bd,e7,cy,hL,bp,hM,hN] [300,120076873800,149711722800,103483606800,327102624064,105479050800,3000,0xae2206f86f0,1403208058,-626713677985,64214028600,33054872163,7735129483800,2644389773040,1985303962296,3702290831085,6511955084940],p [bG,b,b7,b8,I,h,o,c,cW,g,bx,q,bb,bd,eZ,A,eY] [4,bO,bP,bM,40334506562,bN,40,cM,42167194446,cL,486862812,6569499684,d3,bQ,cI,89509197604,32815705300],p [bG,b,b7,b8,b3,i,B,I,h,o,bq,c,g,q,bb,bd,qB] [4,bO,bP,bM,25321332292,27689749896,iK,7494374608,bN,40,d5,cM,cL,oL,d3,bQ,cI],p [bG,b,b7,b8,B,I,h,o,bq,c,g,bx,q,bb,bd,A,tT] [4,bO,bP,bM,30496153004,eH,bN,40,d5,cM,cL,2806415108,34697247084,d3,bQ,437997504,cI],p [bG,b,b7,b8,b3,i,B,I,h,o,c,g,q,bb,bd,eZ,e8] [4,bO,bP,bM,4928715427,8937918296,iK,eH,bN,40,cM,cL,39385204984,d3,bQ,140638737,328157053],p [bG,b,b7,b8,B,I,h,o,c,cW,g,q,bb,bd,eZ,A,eY] [4,bO,bP,bM,486862812,39847643750,bN,40,cM,42654057258,cL,6569499684,d3,bQ,cI,89509197604,32815705300],p [bG,b,b7,b8,f,h,o,c,bb,bd,eZ,cy,hL,bp,hM,hN,gj] [4,bO,bP,bM,6082636872,bN,40,eh,d3,bQ,cI,ri,32815705300,iA,49223556942,89071200692,6569499684],p [b6,b0,M,e,f,h,d,l,c,g,gq,cX,bS,bc,jv,ev] [2,jj,j5,77351297598,38669791172,703193672,20,cI,79768781669,231218731,12660665642,ja,17131892644,51567529892,iQ,cL],p [b6,b0,M,e,f,j,y,d,l,c,g,cX,bS,bc,bb,f0,ev] [12,cF,cE,362822460452,109631252644,iw,fq,J,ek,dy,dx,de,153434018432,iv,fi,cq,dj],p [b6,b0,M,e,f,B,j,y,d,l,c,g,cX,dz,gr,tX,tY] [12,cF,cE,105328537712,213691202552,iv,iw,fq,J,ek,dy,dx,de,54685881384,49374068524,oX,cq]]
@[reducible] def c12:List FQ.C:=[p [b6,b,h,d,l,c,cW,g,gq,bR,cP,bf,f1,f2,dG,A,gj] [2,ja,703193672,20,cI,79881463861,12897738720,118536539,1040,12886028986,-7523542314,9914826056,jj,j5,iQ,51567529892,12660664602],p [b6,b,e,i,j,y,d,l,c,g,bj,bf,f1,f2,dG,qD,eS] [2,ja,25783767706,7600,3058578005,3761771677,20,cI,73438448848,j4,9130112696,9914826056,jj,j5,iQ,dm,25086429421],p [b6,b,e,h,d,l,c,cW,g,cP,bf,f1,f2,dG,A,ew,Ao] [1,ox,6330332301,om,10,e2,36719224424,j4,3280775776,cq,4957413028,oF,ol,lQ,25783764946,6443015013,oX],p [b6,b,e,f,h,d,l,c,cP,bf,f1,f2,dG,cy,bp,jw,Ap] [1,ox,6330332301,6443015013,om,10,e2,ow,cq,4957413028,oF,ol,lQ,25783764946,j4,j4,oX],p [b6,b,b0,M,e,f,j,y,d,l,c,g,bf,jx,jy,A,Aq] [12,de,cF,cE,50642656328,5571348336,iw,fq,J,ek,dy,dx,59488956336,fi,cq,iv,dj],p [b6,b,b0,M,e,f,B,j,y,d,l,c,g,bf,jx,jy,w1] [12,de,cF,cE,50642656328,213691202552,iv,iw,fq,J,ek,dy,dx,59488956336,fi,cq,dj],p [b6,b,b0,e,h,d,l,U,g,bf,dH,cm,dI,A,w2,Ar,ew] [4,bO,bP,51567535412,bN,40,dq,293753795392,eh,19829652112,-3761771677,bM,bQ,ri,51567537492,fq,25772060052],p [b6,b,b0,e,i,B,j,y,d,l,U,g,bf,dH,cm,dI,As] [2,ja,jj,25783767706,25086437021,25086429421,12188690701,12891884373,20,cI,cM,80000000400,9914826056,4565056348,j5,iQ,dm],p [b6,b,b0,e,f,j,y,d,l,c,g,bf,dH,cm,dI,jz,A] [12,de,cF,lB,5571348336,iw,fq,J,ek,dy,dx,59488956336,fi,cE,cq,dj,iv],p [cu,b,b7,b8,i,h,o,U,bx,W,q,At,ce,bb,bd,cO,hI] [4,ct,bZ,cd,8526991416,cs,40,fc,9560037936,fc,8141763716,e3,34936882516,-7830928937,cb,149849263608,cc],p [cu,b,b7,b8,f,h,o,bq,c,g,br,d6,bx,W,bb,bd,eX] [12,dd,cT,cS,30064589588,cD,J,78482252736,456890509548,9575176596,7303264560,cc,78482247936,lw,-31834753115,cR,78482252736],p [cu,b,b7,b8,b3,f,i,I,h,o,bq,c,g,q,bb,bd,hJ] [4,ct,bZ,cd,2332680978,iP,19932742088,iT,cs,40,e3,dk,dp,31800049352,ef,cb,bI],p [cu,b,b7,b8,b3,f,h,o,bq,c,g,W,q,ce,bb,bd,go] [4,ct,bZ,cd,5054731424,iP,cs,40,e3,156718924196,3281076604,iT,17117234636,14682814716,ef,cb,bI],p [cu,b,b7,b8,f,i,I,h,o,bq,c,g,q,bb,bd,dF,hO] [4,ct,bZ,cd,iP,3014846768,fc,cs,40,e3,dk,dp,20521452472,ef,cb,1896792852,bI],p [cu,b,b7,b8,f,i,I,h,o,c,g,q,bb,bd,eu,dF,e8] [4,ct,bZ,cd,6793927540,3014846768,13175391332,cs,40,dk,dp,20521452472,ef,cb,bi,2601705157,bi],p [cu,b,b7,b8,f,I,h,o,bq,c,g,q,ce,bb,bd,dF,fO] [12,dd,cT,cS,li,31067226336,cD,J,e6,fz,eJ,57042087264,4522270152,l1,cR,7392999488,bi],p [cu,b,b7,b8,f,I,h,o,bq,c,g,q,ce,bb,bd,dF,gp] [24,5975535120,7399019856,4934528520,23845669920,62134452672,iV,240,e6,rO,iU,gM,20323137184,rb,3057816024,14785998976,bi],p [cu,b,b7,b8,b3,f,i,I,h,o,c,g,q,bb,bd,f3,go] [4,ct,bZ,cd,15021102468,6793927540,19932742088,iT,cs,40,dk,dp,31800049352,ef,cb,e3,bI],p [cu,b,b7,b8,f,i,I,h,o,c,U,W,q,bb,bd,f3,tU] [4,ct,bZ,cd,18072524420,6808432472,2819650820,cs,40,eh,10355738912,13175389732,9242855592,ef,cb,8458947660,bI],p [cu,b,b7,b8,f,i,I,gs,h,o,c,g,q,bb,bd,eu,e8] [500,124490315000,154146247000,102802677500,641104529940,793128671120,1282685194520,156102309420,105263158000,5000,19000310065500,999690034500,2773317971560,-626409964625,63704500500,15021102468,20224512782],p [cu,b,b7,b8,b3,f,i,h,o,c,U,W,q,bb,bd,f3,fO] [12,dd,cT,cS,oa,17562133400,71178992976,cD,J,fC,lw,31067226336,61564357416,l1,cR,e6,bi],p [cu,b,b7,b8,b3,f,i,I,h,o,c,g,q,bb,bd,f3,gp] [24,5975535120,7399019856,4934528520,5537138208,29484968360,40646274368,62134452672,iV,240,rO,iU,134407311712,rb,3057816024,e6,bi],p [cu,b,b7,b8,i,gs,h,o,c,cW,g,bR,q,bb,bd,gn,hK] [4,ct,bZ,cd,8654151608,3200,cs,40,153989618084,2151988362,6010382716,3974275120,23341104892,ef,cb,4229472230,bI],p [cu,b,b7,b8,f,i,h,o,bq,c,U,W,q,ce,bb,bd,hO] [4,ct,bZ,cd,iP,6808432472,cs,40,e3,eh,iT,fc,12062503212,8458949260,ef,cb,bI],p [cu,b,b7,b8,f,i,h,o,c,U,W,q,ce,bb,bd,e7,e8] [44,10955147720,13564869736,9046635620,52176009180,26958720452,9263157904,440,1760000008800,51880880392,113913163232,108720516962,139572653990,-55124076887,5605996044,cl,2255719376],p [cu,b,b7,b8,f,i,h,o,bq,c,U,W,q,ce,bb,bd,fO] [12,dd,cT,cS,li,14785998976,cD,J,e6,fC,lw,31067226336,33367860416,oa,l1,cR,bi],p [cu,b,b7,b8,b3,f,i,I,h,o,bq,c,g,q,bb,bd,gp] [24,5975535120,7399019856,4934528520,5537138208,23845669920,40646274368,62134452672,iV,240,e6,rO,iU,134407311712,rb,3057816024,bi],p [cu,b,b7,b8,f,i,h,o,c,U,W,q,ce,bb,bd,eZ,e8] [20,hr,ht,hm,19871391600,15714442430,4210526320,cx,eo,23582218360,51778710560,51148656095,65556852365,-25056398585,h8,cr,986877227],p [b4,b0,M,e,f,B,j,y,d,l,c,g,cX,bS,bb,f0,ev] [12,cT,cS,gg,67041856616,oM,lj,eg,J,ei,fz,eJ,dd,92762316736,jc,cR,j2],p [b4,b0,M,e,f,B,j,y,d,l,c,g,cX,dz,gr,tX,tY] [12,cT,cS,62736536464,129909132304,oM,lj,eg,J,ei,fz,eJ,dd,32972234640,29895041048,3720538511,cR],p [b4,b,i,j,y,d,l,c,U,bR,cP,bf,f1,f2,dG,gk,eS] [1,o1,5375137408,3510011672,3720537988,10,bi,ow,3720537988,7719298126,-2191629977,2996666850,oe,lM,ln,7441075456,8880909090],p [b4,b,e,j,y,d,l,cW,U,g,cP,bf,f1,f2,dG,A,ew] [3,j8,7441075456,3088959560,hk,30,cr,15716818922,228003720786,120000000600,jc,8990000550,jf,j1,iO,lv,18838393476]]
@[reducible] def c13:List FQ.C:=[p [b4,b,e,f,h,d,l,c,cW,g,cP,bf,f1,f2,dG,A,Au] [1,o1,3720537988,9789476684,e1,10,bi,38000620131,3998760138,1999380069,1528908011,2996666850,oe,lM,ln,9507014544,hk],p [b4,b,e,f,j,y,d,l,c,bj,bf,f1,f2,dG,cy,bp,jw] [6,1493883780,14882150912,37676786952,5311733595,6574891491,60,cl,lY,jc,17980001100,1849754964,1233632130,764454006,27277779200,eJ,31433637844],p [b4,b,b0,M,e,f,j,y,d,l,c,g,bf,jx,jy,Av,A] [12,dd,cT,cS,gg,q5,lj,eg,J,ei,fz,eJ,35960002200,jc,cR,j2,oM],p [b4,b,b0,e,B,h,d,l,U,g,bf,dH,cm,dI,ew,w2,Aw] [4,ct,bZ,30877192504,iN,cs,40,cc,304004961048,eh,11986667400,1528908011,cd,cb,77185964912,im,eg],p [b4,b,b0,e,f,j,y,d,l,c,g,bf,dH,cm,dI,A,jz] [12,dd,cT,gg,q5,lj,eg,J,ei,fz,eJ,35960002200,jc,cS,cR,oM,j2],p [bs,b,bv,b3,i,B,I,h,o,ju,W,q,bT,cJ,cO,hI,bE] [1,fj,fs,5300444879,18014059576,2186500175,1043766266,e1,10,704912305,338853961,11975976859,-1916972627,fx,7282748771,bi,fo],p [bs,b,bv,e,h,o,bq,c,g,bR,d6,bx,bT,cJ,eX,A,bE] [12,dZ,dO,13473146864,cD,J,dQ,84009406188,20301474384,16591442724,cc,62566989364,l3,e5,dQ,51517185164,dN],p [bs,b,bv,f,h,o,c,d6,bT,cJ,eX,cy,hL,bp,hM,hN,bE] [12,dZ,dO,30064594388,cD,J,rj,cc,l3,e5,dQ,gM,dQ,57194391492,92631578952,rw,dN],p [bs,b,bv,b3,f,i,I,h,o,bq,c,g,q,bT,cJ,hJ,bE] [2,bA,bF,759321871,h7,qd,g2,cU,20,dK,dw,dn,lC,dW,bD,bi,bC],p [bs,b,bv,b3,f,I,h,o,bq,c,g,q,ce,bT,cJ,bE,go] [2,bA,bF,2527365712,h7,g2,cU,20,dK,dw,dn,10916839154,4576166904,dW,bD,bC,bi],p [bs,b,bv,f,i,I,h,o,bq,c,g,q,bT,cJ,bE,dF,hO] [2,bA,bF,h7,693386148,5584889674,cU,20,dK,dw,dn,9853707618,dW,bD,bC,1355415044,bi],p [bs,b,bv,f,i,I,h,o,c,g,q,bT,cJ,eu,bE,dF,e8] [4,639100904,1209311752,7607964776,1386772296,13989428568,cs,40,30877193382,fL,19707415236,-4848241288,170012560,bi,978399452,3415742393,bi],p [bs,b,bv,f,i,I,h,o,bq,c,g,q,bT,cJ,bE,dF,fO] [12,dZ,dO,14364946668,4160316888,33509338044,cD,J,e6,92631580146,o3,59122245708,r7,e5,dN,5312841044,bi],p [bs,b,bv,b3,f,i,I,h,o,bq,c,g,q,bT,cJ,bE,gp] [24,3834605424,7255870512,652914792,28729893336,30877827536,67018676088,iV,240,e6,185263160292,50427233364,129523088296,-29089447728,1020075360,5870396712,bi],p [bs,b,bv,f,i,h,o,c,U,W,q,bT,cJ,eu,bE,f3,go] [34,5432357684,10279149892,143617885156,131182573332,7157894744,340,333894724346,109041383358,125959272278,105480733866,-41210050948,1445106760,1973754614,8316395342,63442110650,422947223],p [bs,b,bv,f,i,I,h,o,c,g,bR,q,bT,cJ,bE,f3,hO] [2,bA,bF,2448567344,693386148,4229474630,cU,20,16116304213,3524561925,1355415044,9853707618,dW,bD,bC,dK,bi],p [bs,b,bv,f,i,I,gs,h,o,c,g,q,bT,cJ,eu,bE,e8] [250,39943806500,75581984500,338868102780,359932659940,635237317990,102472271790,52631579000,2500,1929824586375,525283680875,1368343147970,-303015080500,10625785000,7103532616,61149965750,10519275009],p [bs,b,bv,f,i,I,h,o,c,g,bR,q,bT,cJ,bE,f3,fO] [12,dZ,dO,14691404064,4160316888,oa,cD,J,95288000668,22557196160,5312841044,59122245708,r7,e5,dN,e6,bi],p [bs,b,bv,b3,f,i,I,h,o,c,g,q,bT,cJ,bE,f3,gp] [24,3834605424,7255870512,652914792,34369191776,30877827536,67018676088,iV,240,185263160292,50427233364,129523088296,-29089447728,1020075360,5870396712,e6,bi],p [bs,b,bv,i,gs,h,o,c,cW,g,bR,q,bT,cJ,gn,hK,bE] [2,bA,bF,3513038568,1600,cU,20,16635674780,1075994181,3005191358,2394156178,11263533828,dW,bD,ix,bi,bC],p [bs,b,bv,b3,f,i,I,h,o,bq,c,g,q,bT,cJ,bE,go] [2,bA,bF,7103532616,h7,qd,g2,cU,20,dK,dw,dn,lC,dW,bD,bC,bi],p [bs,b,bv,f,i,I,h,o,bq,c,g,bR,q,bT,cJ,bE,hO] [2,bA,bF,1038742734,693386148,4229474630,cU,20,dK,16116304213,3524561925,1355415044,9853707618,dW,bD,bC,bi],p [bs,b,bv,b3,f,i,I,h,o,c,g,q,bT,cJ,e7,bE,e8] [22,3515054972,6651214636,8352540581,30565209388,30184441388,61433786414,4631578952,220,169824563601,46224963917,119669380678,-26665327084,935069080,cr,5381196986,1127859688],p [bs,b,bv,f,i,I,h,o,bq,c,g,bR,q,bT,cJ,bE,fO] [12,dZ,dO,9052105624,4160316888,oa,cD,J,e6,95288000668,22557196160,5312841044,59122245708,r7,e5,dN,bi],p [bs,b,bv,b3,f,i,I,h,o,c,g,q,bT,cJ,eZ,bE,e8] [20,3195504520,6046558760,9707955625,23941577780,35130353680,55848896740,4210526320,cx,154385966910,42022694470,112635322280,-24241206440,850062800,cr,4891997260,986877227],p [bs,b,bv,b3,i,B,I,h,o,ju,W,q,ey,f4,cO,hI,cY] [1,fj,fs,5300444879,18014059576,2186500175,1043766266,e1,10,704912305,338853961,11975976859,-1916972627,fx,7282748771,bi,fo],p [bs,b,bv,e,h,o,bq,c,g,bR,d6,bx,ey,f4,eX,A,cY] [12,dZ,dO,13473146864,cD,J,dQ,84009406188,20301474384,16591442724,cc,62566989364,l3,e5,dQ,51517185164,dN],p [bs,b,bv,f,h,o,c,d6,ey,f4,eX,cy,hL,bp,hM,hN,cY] [12,dZ,dO,30064594388,cD,J,rj,cc,l3,e5,dQ,gM,dQ,57194391492,92631578952,rw,dN],p [bs,b,bv,b3,f,i,I,h,o,bq,c,g,q,ey,f4,hJ,cY] [2,bA,bF,759321871,h7,qd,g2,cU,20,dK,dw,dn,lC,dW,bD,bi,bC],p [bs,b,bv,e,f,i,h,o,bq,c,U,W,q,ey,f4,eu,cY] [2,bA,bF,ix,5213806998,6223867056,cU,20,4229473830,lJ,fL,fL,4214409178,dW,bD,bi,bC],p [bs,b,bv,i,gs,h,o,c,cW,g,bR,q,ey,f4,gn,hK,cY] [2,bA,bF,3513038568,1600,cU,20,16635674780,1075994181,3005191358,2394156178,11263533828,dW,bD,ix,bi,bC],p [bs,b,bv,e,f,h,o,bq,c,U,d6,bx,W,ey,f4,e7,cY] [300,47932567800,90698381400,163621707555,1658891684956,63157894800,3000,1520802820560,2911932578412,312194041236,1424889262,1262130816720,794986773240,-356493650290,12750942000,19010035257,73379958900]]
@[reducible] def c14:List FQ.C:=[p [bs,b,bv,e,f,h,o,bq,c,U,bx,W,q,ey,f4,eZ,cY] [2,bA,bF,2699304731,7448887602,cU,20,9868772270,lJ,g2,5054729824,5584889674,1394759958,dW,bD,bi,bC],p [bs,b,bv,b3,i,B,I,h,o,ju,W,q,ez,f5,cO,hI,cY] [1,fj,fs,5300444879,18014059576,2186500175,1043766266,e1,10,704912305,338853961,11975976859,1916972627,fx,7282748771,bi,fo],p [bs,b,bv,e,h,o,bq,c,g,bR,d6,bx,ez,f5,eX,A,cY] [12,dZ,dO,13473146864,cD,J,dQ,84009406188,20301474384,16591442724,cc,62566989364,30735109901,e5,dQ,51517185164,dN],p [bs,b,bv,f,h,o,c,d6,ez,f5,eX,cy,hL,bp,hM,hN,cY] [12,dZ,dO,30064594388,cD,J,rj,cc,30735109901,e5,dQ,gM,dQ,57194391492,92631578952,rw,dN],p [bs,b,bv,b3,f,i,I,h,o,bq,c,g,q,ez,f5,hJ,cY] [2,bA,bF,759321871,h7,qd,g2,cU,20,dK,dw,dn,lC,lZ,bD,bi,bC],p [bs,b,bv,e,f,i,h,o,bq,c,U,W,q,ez,f5,eu,cY] [2,bA,bF,ix,5213806998,6223867056,cU,20,4229473830,lJ,fL,fL,4214409178,lZ,bD,bi,bC],p [bs,b,bv,i,gs,h,o,c,cW,g,bR,q,ez,f5,gn,hK,cY] [2,bA,bF,3513038568,1600,cU,20,16635674780,1075994181,3005191358,2394156178,11263533828,lZ,bD,ix,bi,bC],p [bs,b,bv,e,f,h,o,bq,c,U,d6,bx,W,ez,f5,e7,cY] [300,47932567800,90698381400,163621707555,1658891684956,63157894800,3000,1520802820560,2911932578412,312194041236,1424889262,1262130816720,794986773240,356493650290,12750942000,19010035257,73379958900],p [bs,b,bv,e,f,h,o,bq,c,U,bx,W,q,ez,f5,eZ,cY] [2,bA,bF,2699304731,7448887602,cU,20,9868772270,lJ,g2,5054729824,5584889674,1394759958,lZ,bD,bi,bC],p [V,bB,e,f,j,y,d,l,c,g,dA,dg,bc,bT,dr,ev,cz] [6,ca,75221642428,oo,iX,en,60,cl,cN,cB,df,47097367582,g4,eL,bY,iG,bX],p [V,bB,e,f,B,j,y,d,l,c,g,bT,dr,ev,f6,b2,cz] [6,ca,iS,oo,g4,iX,en,60,cl,cN,cB,eL,bY,iG,47097367582,i8,bX],p [V,bB,e,f,B,j,y,d,l,c,g,bT,dr,ev,hP,dR,cz] [6,ca,iS,oo,g4,iX,en,60,cl,cN,cB,eL,bY,iG,-46777817130,bA,bX],p [V,bB,e,f,j,y,d,l,c,g,bc,bT,dr,ev,qE,qF,cz] [6,ca,75221642428,oo,iX,en,60,cl,cN,cB,g4,eL,bY,iG,46138716226,df,bX],p [V,e,f,B,j,y,d,l,c,g,dA,dz,jA,Ax,w5,x,cz] [6,31466096254,67803696478,g4,iX,en,60,cl,cN,cB,df,17397982578,14849692502,290915423,bY,ca,bX],p [V,b,e,i,j,y,d,l,c,g,bj,cn,hQ,f7,gu,qD,eS] [2,bA,eG,11863165496,io,h1,20,bI,dw,dn,5690706578,6118877978,bF,bD,bC,16123837540,3157889938],p [V,b,e,j,y,d,l,c,cW,g,bj,cn,hQ,f7,gu,A,ew] [6,df,14068113676,4822618308,6085776204,60,cl,cN,iG,cB,948282194,18356633934,ca,bY,bX,g4,38897842806],p [V,b,e,f,j,y,d,l,c,bj,cn,hQ,f7,gu,cy,bp,jw] [3,fB,7034056838,19448921403,fm,ft,30,cr,fr,eL,9178316967,eR,ff,fI,gR,cB,16123837540],p [bh,b,bk,bl,f,i,I,o,U,W,q,bt,bu,qG,w6,qH] [4,cj,ck,ci,97442416764,101003141688,1604,40,75056291572,67943969608,eN,rf,ch,el,dl,gN],p [bh,b,bk,bl,f,I,o,U,bR,W,q,bt,bu,w6,w7,qH] [4,cj,ck,ci,46940845920,1604,40,17442397160,50501570844,17442398764,eN,rf,ch,dl,el,gN],p [bh,b,bk,bl,b3,f,o,gv,W,q,bt,bu,qI,w8,Az,AA] [1,gJ,gO,hC,401,24360604191,10,6486712529,4360599691,gS,-5265450582,hs,cV,jd,12625393112,24451931475],p [bh,b,bk,bl,f,I,o,U,bR,W,q,bt,bu,w9,wa,wb] [4,cj,ck,ci,46940845920,1604,40,17442397160,50501570844,17442398764,eN,rf,ch,dl,el,gN],p [bh,b,bk,bl,b3,f,o,gv,W,q,bt,bu,qJ,wc,AC,AD] [1,gJ,gO,hC,401,24360604191,10,6486712529,4360599691,gS,-5265450582,hs,cV,jd,12625393112,24451931475],p [bh,b,bk,bl,f,o,l,g,br,gq,cf,bx,gl,gm,AE,qz] [12,d1,cC,cA,480000031188,J,dP,fd,26046527972,156448414960,13389110805,391504694532,31224370748,it,50957978397,cG]]
@[reducible] def c15:List FQ.C:=[p [b6,b0,M,e,f,j,y,d,l,c,U,D,cX,bS,bc,jB,jv,eA] [20,er,eO,rG,ep,j6,eP,cx,d5,eo,gY,dj,eQ,rn,gK,6792770283,em,dj],p [b6,b0,M,e,f,j,y,d,l,c,U,D,cX,bS,bc,bb,f0,eA] [20,er,eO,rG,ep,j6,eP,cx,d5,eo,gY,dj,eQ,rn,gK,ir,em,dj],p [b6,b0,M,e,f,B,h,d,c,co,g,D,cX,dz,gr,eB,wf,cZ] [4,bP,bM,46362731072,98904189276,102197468204,bN,40,148283285066,dq,11716715734,dq,bO,18228627128,4267212760,36572430244,5636954837,bQ],p [b6,b0,M,e,f,h,d,c,co,g,D,cX,bc,dz,gr,eB,dS,f0] [4,bP,bM,148560199276,98904189276,bN,40,148283285066,dq,11716715734,dq,bO,102197468204,18228627128,4267212760,36572430244,5636954837,bQ],p [b6,b,e,j,y,d,l,c,U,br,bS,bc,bj,x,e9,wg,jC,dB] [6,iz,rp,qe,ib,60,dY,lY,15446317010,54815626322,74315471740,49244300786,fi,iC,iu,dm,ii,dm],p [b6,b,e,j,y,d,l,c,U,br,bS,bc,bj,wh,f8,cm,jD,dB] [6,iz,rp,qe,ib,60,dY,lY,15446317010,54815626322,74315471740,49244300786,fi,dm,iC,iu,ii,dm],p [b6,b,e,j,y,d,l,c,U,br,bS,bc,bj,wi,f8,jE,dG,dB] [6,iz,rp,qe,ib,60,dY,lY,15446317010,54815626322,74315471740,49244300786,fi,dm,iC,iu,ii,dm],p [b6,e,f,j,y,d,l,c,g,cX,bc,bj,gw,wj,wk,jF,wl,dB] [6,113018273550,20619147984,qe,ib,60,dY,220315346544,19684654656,iz,35666970432,fi,34196478338,iC,iu,8324052540,ii,8916748308],p [b6,b,M,e,B,j,y,d,l,c,U,D,bS,jG,t,jt,x,wm] [60,24015374760,20696721360,773513031180,295465713516,213284997992,234380808152,600,ij,2400000012000,548417758788,314036950636,330629119592,ep,-314036950636,60763828921,29942344560,12842805720],p [b6,b,e,f,B,j,y,d,l,c,U,D,bS,t,wn,x,e9,bK] [20,eQ,rC,ep,gK,j6,eP,cx,d5,eo,gY,dj,ia,jZ,ir,er,eO,em],p [b6,b,b0,e,ba,j,d,l,c,g,bS,cK,t,dH,cm,dI,A,eS] [20,eQ,er,180948808284,27171081132,146745800832,cx,d5,734384488480,65615515520,ia,eP,jZ,ir,eO,em,208119823816,171663238124],p [b6,b,b0,e,f,h,d,l,c,t,bf,dH,cm,dI,jz,cy,eC,bp] [4,bO,bP,51567535412,25772060052,bN,40,dq,eh,fq,70472314680,-3761771677,bM,bQ,eP,ri,fq,iA],p [b6,b,M,e,B,h,d,br,D,bm,t,N,bf,d7,x,cZ,cO,dT] [36,14409224856,12418032816,rA,rI,12657486096,360,54833012508,32333200388,rB,rL,87166212896,622961577864,-118239187293,17965406736,7705683432,rr,8438324220],p [b6,b,M,e,i,B,h,d,c,g,t,bf,d7,x,cZ,f9,cw,AI] [4,bO,bM,180948816604,197910603704,301045663488,bN,40,cM,cL,207195024892,434219701896,-81575515377,bP,bQ,129381281192,7781374370,14625157160],p [b6,b,M,h,d,c,g,bc,t,N,bf,d7,x,cZ,cw,qK,A,wo] [4,bO,bM,bN,40,cM,cL,6456313587,31534212425,12538950459,82898076962,d3,bP,bQ,cI,58023848999,46522944361,26846254525],p [b6,b,M,e,B,h,d,c,g,t,bf,d7,x,cZ,ds,A,AJ,jH] [12,de,cE,924868684,76461557396,d4,J,dy,dx,rg,57639206488,-11285315031,cF,cq,eP,156054753180,ek,77813743700],p [b6,b,M,e,B,h,d,c,t,N,bf,d7,x,cZ,cw,cy,eC,bp] [12,de,cE,lB,77392789760,d4,J,fC,36578788276,95640700376,lu,i6,cF,cq,dY,-150550411912,22514914576,78738618624],p [b6,b,M,e,ba,d,c,g,bm,t,bf,d7,x,cZ,ea,A,hH,eS] [12,de,cE,149073877148,11241561912,J,dy,dx,61884223888,160347236052,lu,i6,cF,cq,dY,337532926752,d4,106930104216],p [b6,b,M,i,B,h,d,c,g,bc,bm,t,bf,d7,x,cZ,d8,d9] [4,bO,bM,gP,hv,bN,40,cM,cL,39682901196,hj,hD,q1,r6,bP,bQ,eH,dq],p [b6,b,M,e,i,h,d,c,g,bc,bm,t,bf,d7,x,cZ,d8,d9] [4,bO,bM,hv,gP,bN,40,cM,cL,rk,hj,hD,q1,r6,bP,bQ,eH,dq],p [b6,b,b0,M,e,B,h,d,br,D,bm,t,N,bf,dS,eD,cO,dT] [36,14409224856,17965406736,12418032816,rA,rI,12657486096,360,54833012508,32333200388,rB,rL,87166212896,622961577864,118239187293,7705683432,rr,8438324220],p [b6,b,b0,M,e,i,B,h,d,c,g,t,N,bf,dS,eD,ds,cw] [12,de,cF,cE,109672777084,105520582760,qj,d4,J,dy,dx,36578788276,73125785800,lu,o4,cq,22514914576,dY],p [b6,b,b0,M,e,B,h,d,c,g,br,t,N,jI,bf,dS,eD,ea] [12,de,cF,cE,160315439060,qj,d4,J,463834394672,16165607728,46407403168,-14063873700,47804454812,25321330988,lu,o4,cq,dY],p [b6,b,b0,M,i,B,h,d,c,g,bc,bm,t,bf,dS,eD,d8,d9] [4,bO,bP,bM,gP,hv,bN,40,cM,cL,39682901196,hj,hD,q1,lr,bQ,eH,dq],p [b6,b,b0,M,e,i,h,d,c,g,bc,bm,t,bf,dS,eD,d8,d9] [4,bO,bP,bM,hv,gP,bN,40,cM,cL,rk,hj,hD,q1,lr,bQ,eH,dq],p [b6,b,b0,M,e,i,B,h,d,c,co,g,bm,t,N,bf,f0,wp] [12,de,cF,cE,140626015880,99831450000,116784352776,d4,J,dy,ek,dx,11263815616,36604221588,73113069144,87642137048,cq,16910864511],p [b6,b0,M,e,f,B,j,y,d,l,c,U,D,t,cQ,b2,bK,wq] [20,er,eO,rC,ep,gK,j6,eP,cx,d5,eo,gY,dj,jZ,-116976764176,-8005124920,em,ir],p [b6,M,e,f,B,j,y,d,l,c,U,D,t,cQ,b2,bK,wr,x] [20,eO,rC,ep,gK,j6,eP,cx,d5,eo,gY,dj,jZ,-116976764176,-8005124920,em,ir,er],p [b6,b0,M,e,B,h,d,br,D,bm,t,N,cQ,b2,bK,dh,cO,dT] [36,17965406736,12418032816,rA,rI,12657486096,360,54833012508,32333200388,rB,rL,87166212896,608552353008,-14409224856,7705683432,118239187293,rr,8438324220],p [b6,b0,M,i,B,h,d,c,g,t,cQ,b2,bK,dh,f9,ds,cw,ws] [12,cF,cE,1136578260924,1265034623672,d4,J,dy,dx,621585074676,1297856030736,l6,cq,244726546131,207195026972,180948816604,23344123110,43875471480],p [b6,b0,M,e,ba,h,d,c,g,t,N,cQ,b2,bK,dh,ds,qL,A] [12,cF,cE,153847983476,1352186304,d4,J,dy,dx,rg,76461557396,52836131536,l6,cq,ib,427311380,ek,3131638388],p [b6,b0,M,e,B,h,d,c,t,N,cQ,b2,bK,dh,cw,cy,eC,bp] [12,cF,cE,lB,77392789760,d4,J,fC,36578788276,95640700376,127843457936,l6,cq,o4,dY,-150550411912,22514914576,78738618624]]
@[reducible] def c16:List FQ.C:=[p [b6,b0,M,e,ba,h,d,c,g,bm,t,cQ,b2,bK,dh,AM,ea,A] [12,cF,cE,315797776520,11241561912,d4,J,dy,dx,61884223888,160347236052,127843457936,l6,cq,o4,55574633124,dY,393107559876],p [b6,b0,M,i,B,h,d,c,g,bc,bm,t,cQ,b2,bK,dh,d8,d9] [4,bP,bM,gP,hv,bN,40,cM,cL,39682901196,hj,hD,67616928112,-1601024984,bQ,lr,eH,dq],p [b6,b0,M,e,i,h,d,c,g,bc,bm,t,cQ,b2,bK,dh,d8,d9] [4,bP,bM,hv,gP,bN,40,cM,cL,rk,hj,hD,67616928112,-1601024984,bQ,lr,eH,dq],p [b6,b0,M,e,f,B,j,y,d,l,c,U,D,t,gx,dR,bK,wt] [60,29942344560,20696721360,773513031180,27856513680,312179621724,209570796168,230666606328,600,ij,2400000012000,542846456052,312179849724,-312179849724,-342925167608,eQ,12842805720,58906728009],p [b6,e,f,B,h,d,l,c,g,D,t,N,gx,dR,bK,wu,x,e9] [12,lB,1352140704,924829324,d4,J,ek,442018005474,37981996926,924874924,rg,eP,54437156520,bO,cq,-11285315031,cF,cE],p [b6,b0,M,e,i,B,h,d,c,co,g,bm,t,N,gx,dR,bK,wv] [12,cF,cE,140626015880,99831450000,116784352776,d4,J,dy,ek,dx,11263815616,36604221588,73113069144,84440087080,bO,cq,16910864511],p [b6,b0,M,e,f,B,j,y,d,l,c,U,D,t,N,ww,wx,bK] [2,jj,j5,25783767706,928550456,5169833790,3058578005,3761771677,20,cI,80000000400,2386421066,5169841390,-5169841390,6545192001,424856724,ja,iQ],p [b4,b0,M,e,f,B,h,d,l,c,co,g,D,gq,cX,bS,jv,ev] [8,2466339952,1644842840,61754385006,92617540576,76056116350,1684210528,80,1127859686,318887115095,2,1112886505,2,29764308088,1991845040,41998672432,1019272008,31990081096],p [b4,b0,M,e,f,ba,j,y,d,l,c,g,D,cX,bS,jB,jv,eA] [20,ht,hm,154385962520,62722014152,55764379272,41548822296,fA,cx,e3,770666747244,29333256756,7102896416,hr,70780826976,4276981763,h8,j2],p [b4,b0,M,e,f,ba,j,y,d,l,c,g,D,cX,bS,bb,f0,eA] [20,ht,hm,154385962520,62722014152,55764379272,41548822296,fA,cx,e3,770666747244,29333256756,7102896416,hr,70780826976,ig,h8,j2],p [b4,b0,M,e,f,B,h,d,c,co,g,D,cX,dz,gr,eB,wf,cZ] [4,bZ,cd,27564686364,59140209904,37464128332,cs,40,152848375290,cc,7151625510,cc,ct,10990744880,2748576296,21649312160,3319490185,cb],p [b4,b0,M,e,f,B,h,d,c,co,g,D,cX,dz,gr,eB,dS,f0] [4,bZ,cd,27564686364,59140209904,37464128332,cs,40,152848375290,cc,7151625510,cc,ct,10990744880,2748576296,21649312160,3319490185,cb],p [b4,b,e,f,B,h,d,l,c,g,bS,cP,bj,x,e9,wg,jC,dB] [3,j8,fl,16128885206,lv,oW,30,cr,lh,oR,22443637294,l8,hk,jf,j1,dD,iO,dD],p [b4,b,e,f,B,h,d,l,c,g,bS,cP,bj,wh,f8,cm,jD,dB] [3,j8,fl,16128885206,lv,oW,30,cr,lh,oR,22443637294,l8,hk,dD,jf,j1,iO,dD],p [b4,b,e,f,B,h,d,l,c,g,bS,cP,bj,wi,f8,jE,dG,dB] [3,j8,fl,16128885206,lv,oW,30,cr,lh,oR,22443637294,l8,hk,dD,jf,j1,iO,dD],p [b4,e,f,h,d,l,c,cW,g,cX,cP,bj,gw,wj,wk,jF,wl,dB] [3,19637269368,12830065416,oW,30,cr,lh,3520625010,oR,j8,l8,hk,6819444800,jf,j1,2510439564,iO,2688374556],p [b4,b,M,e,i,j,d,l,c,g,D,bS,cK,jG,t,jt,x,wm] [4,ct,cd,20877189504,4969472600,19157900736,40,cc,156498758688,3501242112,2997518776,14008376152,10000003000,2120333192,-12997521776,2808371003,bZ,cb],p [b4,b,b0,M,f,h,d,c,co,bc,t,bf,jx,jy,cy,eC,bp,w1] [4,ct,bZ,cd,48400764408,cs,40,eh,cc,26724682836,21649312160,55285291720,-3319490185,cb,11303375340,21085382316,im,57037945496],p [b4,b,e,f,i,j,d,l,c,g,D,bS,cK,t,wn,x,e9,bK] [20,hr,rm,16962665536,10005030656,87308170912,cx,e3,rM,14325710772,17107927072,65801214376,fA,rc,ig,ht,hm,h8],p [b4,b,b0,e,f,j,y,d,l,D,t,bf,dH,cm,dI,AN,A,cO] [12,dd,cT,gg,59358533352,17687518424,20213834216,J,ei,im,-15995040552,3969921096,3532025617,cS,cR,36208874768,17233797112,fC],p [b4,b,b0,b3,f,h,d,l,c,g,t,bf,dH,cm,dI,A,AO,AP] [4,ct,bZ,14882156112,39157906736,cs,40,cc,dk,dp,eg,41750975464,-2191630497,cd,cb,iN,eg,fA],p [b4,b,b0,e,f,i,j,y,d,c,co,g,bS,t,dH,cm,dI,AQ] [4,ct,bZ,161687112476,1432804520,99563993092,49977638780,50819744044,40,dk,cc,dp,118259322728,-65122995064,22090381837,cd,cb,65686924908],p [b4,b,b0,e,f,h,d,l,c,t,bf,dH,cm,dI,cy,eC,bp,jz] [4,ct,bZ,30877192504,39157906736,cs,40,cc,eh,eg,41750975464,-2191630497,cd,cb,iN,eg,im,fA],p [b4,b,M,e,B,h,d,br,D,bm,t,N,bf,d7,x,cZ,cO,dT] [36,8963302680,7401792780,ro,81154539544,7578947376,360,31728555708,20491041100,rq,rH,52219596808,371889012600,-70478360433,11098529784,4586724036,rt,5075368596],p [b4,b,M,e,d,c,g,t,bf,d7,x,cZ,f9,cw,qK,A,hH,ew] [4,ct,cd,20521450392,40,dk,dp,14490200066,40967067532,ef,bZ,cb,11670550846,bI,22026292958,iN,cs,28157485276],p [b4,b,M,e,h,d,c,g,t,bf,d7,x,cZ,f9,cw,qK,A,jq] [4,ct,cd,20521450392,28157485276,40,dk,dp,14490200066,40967067532,ef,bZ,cb,11670550846,bI,22026292958,iN,27315380012],p [b4,b,M,e,h,d,c,g,t,bf,d7,x,cZ,ds,cw,A,qM,AR] [164,40832823320,33719278220,1154598461128,34526315824,1640,6232101701484,327898331316,411423154968,1314299673336,-54091364233,50559969016,20895076164,55683215768,35573993920,1503467169448,1566021701376,48026864236],p [b4,b,M,e,f,ba,h,d,c,g,bS,t,d7,x,cZ,A,qM,AS] [1,o1,lM,7719298126,9789476684,1999380069,e1,10,38000620131,1999380069,1002093288,-1999380069,882072020,oe,ln,9507014544,5719918577,bi],p [b4,b,M,e,f,h,d,c,t,N,bf,d7,x,cZ,cw,cy,eC,bp] [12,dd,cS,gg,24908194540,cD,J,fC,21444307240,57037945496,78848616680,l1,cT,cR,cl,-114067607456,12985359580,iU],p [b4,b,M,e,f,h,d,c,g,t,bf,d7,x,cZ,ea,A,qM,jH] [4,ct,cd,42155789384,38593976892,cs,40,dk,dp,-5177871056,1630925288,4233200385,bZ,cb,bI,43667356616,36977920408,2358221836],p [b4,b,M,e,i,h,d,c,g,bc,bm,t,bf,d7,x,cZ,d8,d9] [4,ct,cd,ly,lk,cs,40,dk,dp,39294399664,lU,oO,41321001400,-7830928937,bZ,cb,fc,cc],p [b4,b,b0,M,e,B,h,d,br,D,bm,t,N,bf,dS,eD,cO,dT] [36,8963302680,11098529784,7401792780,ro,81154539544,7578947376,360,31728555708,20491041100,rq,rH,52219596808,371889012600,70478360433,4586724036,rt,5075368596]]
@[reducible] def c17:List FQ.C:=[p [b4,b,b0,M,e,i,ba,h,d,c,g,t,N,bf,dS,eD,ds,cw] [12,dd,cT,cS,42815188432,39343023836,li,cD,J,fz,eJ,21444307240,32129750956,78848616680,15033839151,cR,24908194540,cl],p [b4,b,b0,M,e,f,h,d,c,g,br,t,N,jI,bf,dS,eD,ea] [12,dd,cT,cS,96564113252,li,cD,J,463306559564,16693442836,14598235984,-8458947660,29100958466,14951627450,78848616680,15033839151,cR,cl],p [b4,b,b0,M,e,i,h,d,c,g,bc,bm,t,bf,dS,eD,d8,d9] [4,ct,bZ,cd,ly,lk,cs,40,dk,dp,39294399664,lU,oO,41321001400,7830928937,cb,fc,cc],p [b4,b,b0,M,e,i,h,d,c,co,g,D,bm,t,N,bf,f0,wp] [12,dd,cT,cS,82949488760,51917311464,cD,J,458665588224,ei,21334414176,1772097768,7990299220,23890589424,41057347056,51779984168,cR,9958470555],p [b4,b0,M,e,f,i,j,d,l,c,g,D,cK,t,cQ,b2,bK,wq] [20,ht,hm,rm,16962665536,10005030656,87308170912,cx,e3,rM,14325710772,17107927072,fA,rc,-70780826976,-4979612600,h8,ig],p [b4,M,e,f,i,j,d,l,c,g,D,cK,t,cQ,b2,bK,wr,x] [20,hm,rm,16962665536,10005030656,87308170912,cx,e3,rM,14325710772,17107927072,fA,rc,-70780826976,-4979612600,h8,ig,ht],p [b4,b0,M,e,B,h,d,br,D,bm,t,N,cQ,b2,bK,dh,cO,dT] [36,11098529784,7401792780,ro,81154539544,7578947376,360,31728555708,20491041100,rq,rH,52219596808,362925709920,-8963302680,4586724036,70478360433,rt,5075368596],p [b4,b0,M,i,B,h,d,c,g,t,cQ,b2,bK,dh,f9,ds,cw,ws] [60,18497549640,12336321300,3424560673248,3451848434768,12631578960,600,2280037207860,119962804140,1869324972840,3903511118880,-14938837800,7644540060,735957984495,623108334680,543133111120,70308352704,132157757748],p [b4,b0,M,ba,d,c,g,bm,t,cQ,b2,bK,dh,ds,cw,qL,A,hH] [1076,331722723544,221231361980,3720782896528,10760,40888667260956,2151332954244,341542293960,1707710910280,5005763017440,-267903157880,137092085076,0xeb7078dda5,3982211244808,42165568012,67365992012,6247336404536,226526316016],p [b4,b0,M,e,ba,h,d,c,g,t,cQ,b2,bK,dh,f9,qL,A,jq] [12,cT,cS,138390926128,46872235136,120000036000,J,fz,eJ,-1112886520,30746461600,-2987767560,cR,6574891491,fA,ei,gM,117473720208],p [b4,b0,M,e,f,h,d,c,t,N,cQ,b2,bK,dh,cw,cy,eC,bp] [12,cT,cS,gg,24908194540,cD,J,fC,21444307240,57037945496,75860849120,-2987767560,cR,15033839151,cl,-114067607456,12985359580,iU],p [b4,b0,M,e,f,h,d,c,g,bm,t,cQ,b2,bK,dh,ea,A,AT] [4,bZ,cd,30615889860,iP,cs,40,dk,dp,11539899524,31800049352,28431245488,rh,cb,5011279717,bI,43667356616,iT],p [b4,b0,M,e,i,h,d,c,g,bc,bm,t,cQ,b2,bK,dh,d8,d9] [4,bZ,cd,ly,lk,cs,40,dk,dp,39294399664,lU,oO,40325078880,rh,cb,7830928937,fc,cc],p [b4,b0,M,i,B,h,d,c,g,bc,bm,t,cQ,b2,bK,dh,d8,d9] [4,bZ,cd,lk,ly,cs,40,dk,dp,24239003260,lU,oO,40325078880,rh,cb,7830928937,fc,cc],p [b4,b0,M,e,f,i,j,d,l,c,g,D,cK,t,gx,dR,bK,wt] [60,18497549640,12336321300,325879841712,50887996608,30015091968,261924512736,600,8458947660,2357022879684,42977132316,51323781216,137278045848,-188601827064,-207362868328,hr,7644540060,35764565469],p [b4,e,f,i,j,d,l,c,g,D,cK,t,gx,dR,bK,wu,x,e9] [60,325879841712,50887996608,30015091968,261924512736,600,8458947660,2357022879684,42977132316,51323781216,137278045848,-188601827064,-207362868328,hr,7644540060,35764565469,18497549640,12336321300],p [b4,b0,M,e,i,h,d,c,co,g,D,bm,t,N,gx,dR,bK,wv] [12,cT,cS,82949488760,51917311464,cD,J,458665588224,ei,21334414176,1772097768,7990299220,23890589424,41057347056,49788139128,ct,cR,9958470555],p [b4,b0,M,e,f,j,d,l,c,g,D,bm,cK,t,N,ww,wx,bK] [42,12948284748,8635424910,258494641106,132760871742,83206375602,420,5921263362,1654418279574,25581728826,38928156048,19691639749,46024240437,-25877477238,44067373263,4661505772,10457186460,5351178042],p [V,bB,e,f,ba,j,y,d,l,c,g,D,dA,dg,jB,AU,eA,AV] [2,bF,eG,fH,fF,oy,fy,20,bI,dL,dM,dJ,bA,q2,488750969,bD,oY,bC],p [V,bB,e,f,ba,j,y,d,l,c,g,D,dA,dg,bT,dr,eA,cz] [2,bF,eG,fH,fF,oy,fy,20,bI,dL,dM,dJ,bA,q2,fT,bD,oY,bC],p [V,bB,e,f,ba,j,y,d,l,c,g,D,bT,dr,eA,f6,b2,cz] [2,bF,eG,fH,fF,oy,fy,20,bI,dL,dM,dJ,fT,bD,oY,q2,l4,bC],p [V,bB,e,f,ba,j,y,d,l,c,g,D,bT,dr,eA,hP,dR,cz] [6,ca,iS,19549237758,16240891440,12220435518,13483593414,60,cl,50977360485,7945237929,3107713608,3698908605,bY,19348605048,r8,bA,bX],p [V,bB,e,f,ba,j,y,d,l,c,g,D,bT,dr,eA,qE,qF,cz] [2,bF,eG,fH,fF,oy,fy,20,bI,dL,dM,dJ,fT,bD,oY,hw,bA,bC],p [V,bB,e,f,B,h,d,c,co,g,D,dA,dz,jA,eB,w5,ez,cz] [1,fs,6839639825,14785052476,9366032083,e1,10,7930772037,bi,1889661032,bi,fj,2899663763,738675840,5208818731,fx,916622359,fo],p [V,bB,e,f,B,h,d,c,co,g,D,dA,dz,jA,eB,AW,eb,cz] [1,fs,6839639825,14785052476,9366032083,e1,10,7930772037,bi,1889661032,bi,fj,2899663763,738675840,5208818731,789112939,fx,fo],p [V,bB,e,f,h,d,c,co,g,D,dA,bc,dz,jA,eB,hR,dr,cz] [1,fs,16205671908,14785052476,e1,10,7930772037,bi,1889661032,bi,fj,9366032083,2899663763,738675840,5208818731,789112939,fx,fo],p [V,b,e,f,j,y,d,l,c,U,br,dg,bj,x,wy,dB,AX,jJ] [3,fB,fl,oj,fm,ft,30,cr,fr,1846118495,gR,23069358113,eL,eR,ff,fK,fK,fI],p [V,b,e,f,j,y,d,l,c,U,br,dg,bj,jK,wz,dB,AY,hS] [3,fB,fl,oj,fm,ft,30,cr,fr,1846118495,gR,23069358113,eL,eR,ff,fK,fK,fI],p [V,b,e,f,j,y,d,l,c,U,br,bj,cn,jK,f7,dB,qN,hS] [3,fB,fl,oj,fm,ft,30,cr,fr,1846118495,gR,eL,9178316967,eR,ff,fK,fK,fI],p [V,b,e,f,j,y,d,l,c,bj,cn,hQ,f7,dB,gu,cy,bp,qN] [3,fB,fl,oj,fm,ft,30,cr,fr,eL,9178316967,eR,ff,fK,fI,gR,cB,fK],p [V,b,e,i,ba,j,d,l,c,g,dg,cK,jG,t,ey,x,AZ,cz] [2,bA,10438594752,985976912,1702268697,9578950368,20,bI,dw,dn,7285662416,5000001500,1263675905,-6702270197,1485704716,bF,bD,bC],p [V,b,bB,e,i,ba,j,d,l,c,g,dg,cK,t,wA,cY,jJ,B1] [2,bA,bF,12965946562,985976912,2965944602,9578950368,20,bI,dw,dn,9813014226,5000001500,-7965946102,1485704716,bD,bC,2527351810]]
@[reducible] def c18:List FQ.C:=[p [V,b,bB,e,f,j,d,l,c,g,D,dg,cK,t,wA,cY,jJ,B2] [12,dZ,dO,61987993316,15807686056,49569859180,J,ei,107469317022,10375879806,9891824584,35166556272,26048087486,-35939912070,6938267539,e5,dN,4595496710],p [V,b,e,f,ba,j,d,l,c,g,D,dg,cK,t,B3,x,bE,di] [2,bA,ld,lK,je,qa,20,bI,dL,dM,dJ,hw,fy,l7,fT,bF,bD,bC],p [V,b,bB,e,f,ba,j,d,l,c,g,D,dg,cK,t,B4,tP,hS] [2,bA,bF,ld,lK,je,qa,20,bI,dL,dM,dJ,hw,fy,l7,fT,bD,bC],p [V,b,e,h,d,br,D,bc,bm,t,N,cn,fa,x,eb,cO,dT,eE] [9,1437977034,oG,lH,90,q4,oP,lI,oh,qg,ls,91095090693,-17252753643,o6,ot,oZ,ll,lS],p [V,b,h,d,c,g,bm,t,cn,fa,x,eb,cw,eE,B5,A,B6,wo] [12,dZ,cD,J,92631580146,o3,27315380012,106308517424,140068782668,-22111817963,dO,e5,cl,dN,65316197500,gM,30268376396,15903429728],p [V,b,e,h,d,c,g,t,cn,fa,x,eb,f9,ds,cw,eE,A,jH] [6,df,12968137859,dc,60,cN,cB,jh,hl,-7272361932,ca,bY,7625419121,20486535009,cr,bX,36555552255,22433311576],p [V,b,e,h,d,c,g,t,cn,fa,x,eb,ds,cw,eE,A,jL,B8] [164,26203137064,1188788025040,34526315824,1640,1265964928662,344586094654,402468745372,1306685484940,-49238372425,49581781832,6970514960,38588433812,36388031156,40114377532,1520561951404,1591256855692,49654938708],p [V,b,e,f,ba,h,d,c,g,t,cn,x,eb,ds,eE,A,jL,wB] [2,bA,5866404640,10006761756,6595317350,cU,20,dw,dn,-1809221544,2500434890,bF,bD,4786095806,bC,14227933282,4057184136,bI],p [V,b,e,f,h,d,c,t,N,cn,fa,x,eb,cw,eE,cy,eC,bp] [6,df,iS,lp,dc,60,58922598414,jh,28111954130,hl,-7272361932,ca,bY,cr,bX,-55405729256,5678642554,o3],p [V,b,e,f,h,d,c,g,t,cn,fa,x,eb,ea,A,eE,jL,jH] [8,1278201808,84311578768,77187953784,1684210528,80,61754386764,16809077788,-11169779348,2135953216,8588968319,2418623504,340025120,cc,87334713232,1956798904,73141803580,5530480908],p [V,b,e,f,ba,h,d,c,g,dg,t,fa,x,eb,A,eE,jL,wB] [8,1278201808,61754385008,78315813472,16809077788,1684210528,80,61754386764,16809077788,9142643664,-16809077788,7179143709,2418623504,340025120,76056116352,1956798904,44945311380,1127859688],p [V,b,e,i,h,d,c,g,bc,bm,t,cn,fa,x,eb,d8,d9,eE] [6,df,h5,hc,dc,60,cN,cB,oS,he,hB,oU,-11501835762,ca,bY,gV,cl,bX],p [V,b,bB,e,h,d,br,D,bc,bm,t,N,cn,hR,jM,cO,dT,cz] [9,1437977034,o6,oG,lH,90,q4,oP,lI,oh,qg,ls,91095090693,17252753643,ot,oZ,ll,lS],p [V,b,bB,e,i,ba,h,d,c,g,t,N,cn,hR,jM,ds,cw,cz] [6,df,ca,20593556980,16822381592,7182473334,dc,60,cN,cB,jh,15250838242,hl,hx,bY,lp,cr,bX],p [V,b,bB,e,f,ba,h,d,c,g,bm,t,cn,hR,jM,ea,A,cz] [6,df,ca,44948233181,3034612653,4147860681,dc,60,cN,cB,18285450895,46479018174,hl,hx,bY,cr,65501034924,bX],p [V,b,bB,e,i,h,d,c,g,bc,bm,t,cn,hR,jM,d8,d9,cz] [6,df,ca,h5,hc,dc,60,cN,cB,oS,he,hB,oU,ic,bY,gV,cl,bX],p [V,b,bB,e,h,d,br,D,bc,bm,t,N,cn,dr,hT,cO,dT,cz] [9,1437977034,o6,oG,lH,90,q4,oP,lI,oh,qg,ls,91095090693,ot,17252753643,oZ,ll,lS],p [V,b,bB,e,i,ba,h,d,c,g,t,N,cn,dr,hT,ds,cw,cz] [6,df,ca,20593556980,16822381592,7182473334,dc,60,cN,cB,jh,15250838242,hl,bY,hx,lp,cr,bX],p [V,b,bB,e,f,ba,h,d,c,g,bm,t,cn,dr,hT,ea,A,cz] [6,df,ca,44948233181,3034612653,4147860681,dc,60,cN,cB,18285450895,46479018174,hl,bY,hx,cr,65501034924,bX],p [V,b,bB,e,i,h,d,c,g,bc,bm,t,cn,dr,hT,d8,d9,cz] [6,df,ca,h5,hc,dc,60,cN,cB,oS,he,hB,oU,bY,ic,gV,cl,bX],p [V,b,bB,i,B,h,d,c,g,bc,bm,t,cn,dr,hT,d8,d9,cz] [6,df,ca,hc,h5,dc,60,cN,cB,37986579362,he,hB,oU,bY,ic,gV,cl,bX],p [V,e,f,ba,j,d,l,c,g,D,cK,t,ec,b2,bE,di,B9,x] [2,ld,lK,je,qa,20,bI,dL,dM,dJ,fy,l7,-7099742506,l4,bD,bC,fT,bF],p [V,bB,e,h,d,br,D,bc,bm,t,N,ec,b2,bE,di,fb,cO,dT] [9,o6,oG,lH,90,q4,oP,lI,oh,qg,ls,89657113659,-1437977034,ot,lS,17252753643,oZ,ll],p [V,bB,e,i,h,d,c,g,bc,t,ec,b2,bE,di,fb,f9,cw,Ba] [10,3023279380,676412741716,307740947626,lN,100,77192983455,21011347235,402811093066,315624348320,660245334270,-1597752260,425031400,2445998630,124287161100,196408667390,11921568093,22433311576],p [V,bB,ba,d,c,g,bm,t,ec,b2,bE,di,fb,ds,cw,wC,A,hH] [538,162652430644,1911268775514,5380,4152982509879,1130410481243,153676365024,768381545360,2482076735118,-85959071588,22866689320,131594726294,491813845566,1999653013382,21896821242,32054921534,3115120811290,113263158008],p [V,bB,e,ba,h,d,c,g,bm,t,ec,b2,bE,di,fb,wC,A,jq] [2,bF,11693153637,dn,8763678155,20,dw,dn,3745442615,en,4885673862,l4,bD,bC,1014296034,bI,19014029088,8342625523],p [V,bB,e,f,h,d,c,t,N,ec,b2,bE,di,fb,cw,cy,eC,bp] [6,ca,iS,lp,dc,60,58922598414,jh,28111954130,37214215346,i8,bY,bX,hx,cr,-55405729256,5678642554,o3],p [V,bB,e,f,h,d,c,g,bm,t,ec,b2,bE,di,fb,ea,A,wD] [6,ca,46330853408,7182473334,dc,60,cN,cB,16902830668,46479018174,42744696254,i8,bY,bX,hx,cr,65501034924,8295721362],p [V,bB,e,i,h,d,c,g,bc,bm,t,ec,b2,bE,di,fb,d8,d9] [6,ca,h5,hc,dc,60,cN,cB,oS,he,hB,59771409106,i8,bY,bX,ic,gV,cl],p [V,bB,i,B,h,d,c,g,bc,bm,t,ec,b2,bE,di,fb,d8,d9] [6,ca,hc,h5,dc,60,cN,cB,37986579362,he,hB,59771409106,i8,bY,bX,ic,gV,cl],p [V,e,f,ba,j,d,l,c,g,D,cK,t,hP,dR,bE,di,Bc,x] [6,32832195342,6065644344,2757298026,25704028932,60,cl,50977360485,7945237929,3107713608,13483593414,-19348605048,r8,bA,bY,bX,3698908605,ca],p [V,bB,e,i,ba,h,d,c,co,g,bm,t,N,hP,dR,bE,di,Bd] [6,ca,41067725762,20188383432,2107104738,dc,60,cN,cl,cB,4402168228,11945294712,19307617674,23999449542,bA,bY,bX,4734677634]]
@[reducible] def c19:List FQ.C:=[p [V,bB,e,f,j,d,l,c,g,D,bm,cK,t,N,qE,qF,bE,di] [2,bF,12456724588,6822459682,3636131504,20,bI,18568052367,1072813771,2086303784,953279596,h1,-1255057064,2203339258,204354534,bA,bD,bC],p [bh,b,bk,bl,b3,f,i,ba,o,hU,cf,q,hV,bt,bu,dt,Be] [4,cj,ck,ci,78847152542,40898490282,234944626172,8075304425,40,28040541762,ih,197472307086,3801105875,i7,ch,dl,iZ],p [bh,b,bk,bl,i,I,ba,o,co,W,q,hV,bt,bu,dt,qG,qH] [124,127320534744,160856191400,113677720192,2946272210080,831713369840,75764364409,1240,68939032044,938195826666,3014940092374,16648226715,-471118365163,66176060096,4694711816,91462168040,181797507005],p [bh,b,bk,bl,b3,i,I,o,co,D,W,q,bt,bu,dt,Bf,qP] [172,lG,lW,lD,lA,q3,qh,1720,qb,o9,q9,oT,la,qf,os,lX,oD],p [bh,b,bk,bl,f,i,ba,o,W,q,ce,bt,bu,dt,qG,Bg,qP] [4,cj,ck,ci,68939032044,77250321088,dC,40,fZ,98186824532,106887694304,i7,ch,dl,1657245294,7602211750,ih],p [bh,b,bk,bl,b3,i,I,o,co,D,W,q,bt,bu,dt,Bh,qP] [172,lG,lW,lD,lA,q3,qh,1720,qb,o9,q9,oT,la,qf,os,lX,oD],p [bh,b,bk,bl,b3,f,i,o,W,q,hV,bt,bu,dt,w7,qI,Bj] [40,oz,oH,op,rK,rN,1956154518000,400,561174328490,1216902870510,59132691815,r9,lP,gN,268842628633,ih,280587164245],p [bh,b,bk,bl,b3,f,i,ba,o,hU,q,hV,bt,bu,dt,Bk,Bl] [4,cj,ck,ci,78847152542,40898490282,234944626172,8075304425,40,28040541762,197472307086,3801105875,-21061802328,ch,dl,47705128948,iZ],p [bh,b,bk,bl,b3,i,I,ba,o,co,W,q,bt,bu,dt,Bm,wb] [124,127320534744,160856191400,113677720192,33296453430,3012865116940,798416916410,92412591124,1240,68939032044,938195826666,3048236545804,-471118365163,66176060096,4694711816,91462168040,181797507005],p [bh,b,bk,bl,b3,i,I,o,co,D,W,q,bt,bu,dt,Bn,wE] [172,lG,lW,lD,lA,q3,qh,1720,qb,o9,q9,oT,la,qf,os,lX,oD],p [bh,b,bk,bl,f,i,ba,o,U,W,q,ce,bt,bu,dt,w9,Bo] [40,oz,oH,op,rN,891766033250,59132691815,400,324643561230,442908944860,802974011765,rK,r9,lP,gN,ih,11744535612],p [bh,b,bk,bl,b3,i,I,o,co,D,W,q,bt,bu,dt,Bp,wE] [172,lG,lW,lD,lA,q3,qh,1720,qb,o9,q9,oT,la,qf,os,lX,oD],p [bh,b,bk,bl,b3,f,i,o,W,q,hV,bt,bu,dt,wa,qJ,Bq] [40,oz,oH,op,rK,rN,1956154518000,400,561174328490,1216902870510,59132691815,r9,lP,gN,268842628633,ih,280587164245],p [bh,b,bk,bl,b3,i,I,ba,o,co,D,hU,q,bt,bu,dt,Br] [6,gc,fJ,fG,13747200546,167866023458,32028980739,2235924400,60,2229362421,6661241366,34298313015,200602382046,-31592703492,fv,1333560669,218095950],p [bh,b,bk,bl,b3,i,I,o,D,hU,cf,W,q,bt,bu,qQ,dt] [12,d1,cC,cA,68346359540,433797745524,26178486258,J,hh,32926827294,6054014431,2209676484,436874562828,-69239421415,cG,1486241614,o5],p [bh,b,bk,bl,e,f,o,ed,c,U,cf,bx,W,bt,bu,qQ,Bs] [6,gc,fJ,fG,16100886034,89695693170,60,147280239204,fE,30657495018,35410316419,107426530164,66286725918,-67003019911,fv,db,165094854654],p [bh,b,bk,bl,b3,f,i,I,o,ed,g,cf,q,bt,bu,bg,Bt] [4,cj,ck,ci,9252697342,fe,83879305472,fZ,40,dC,hf,eM,133816057036,dV,ch,iD,db],p [bh,b,bk,bl,b3,f,o,ed,g,cf,W,q,ce,bt,bu,bg,qR] [4,cj,ck,ci,20756890956,fe,40,dC,13533655594,eM,fZ,71438074288,62377982748,dV,ch,9977493810,db],p [bh,b,bk,bl,b3,i,ba,o,g,cf,W,q,bt,bu,bg,qS,jN] [40,oz,oH,op,400724140595,890429561400,178565046780,400,195696022760,498719370,144023833300,1101190887400,-211116742650,lP,160134404920,2962121037,8914289263],p [bh,b,bk,bl,f,o,ed,c,U,cf,W,q,ce,bt,bu,dF,qT] [12,d1,cC,cA,35796787812,J,h6,fd,61314990036,149615811,fh,107426530164,151504717344,rd,cG,32740609532,cV],p [bh,b,bk,bl,f,o,ed,c,U,cf,W,q,ce,bt,bu,dF,qU] [24,fp,fu,fk,71593575624,240,h6,lO,122629980072,299231622,rD,214853060328,350515075888,r5,fg,65481219064,cV],p [bh,b,bk,bl,f,i,o,c,U,cf,W,q,bt,bu,qS,jO,qR] [340,349104692040,441057299000,311696974720,5349132145000,5616164644920,3400,302273751640,4350068445340,4239114645,5062652999180,4723574951740,-1794492312525,181450487360,83134873704,2672192349580,17814613846],p [bh,b,bk,bl,f,i,o,c,U,cf,W,q,ce,bt,bu,jO,qV] [4,cj,ck,ci,23808672904,29744679888,40,el,fZ,eM,oC,50681183332,35629232504,dV,ch,dC,db],p [bh,b,bk,bl,b3,f,i,o,c,U,cf,W,q,bt,bu,qS,jN] [4,cj,ck,ci,44536540229,23808672904,124755965496,40,el,oC,eM,56067560912,86310415836,dV,ch,cV,cV],p [bh,b,bk,bl,f,i,o,c,U,cf,W,q,ce,bt,bu,jO,qT] [12,d1,cC,cA,59549608412,65481219064,J,fd,61314990036,149615811,fh,140167139696,118764107812,rd,cG,h6,cV],p [bh,b,bk,bl,f,i,I,o,g,cf,q,ce,bt,bu,bg,jO,qU] [24,fp,fu,fk,95346396224,130962438128,rD,240,it,299231622,545481183064,19886953152,r5,fg,rx,h6,cV],p [bh,b,bk,bl,b3,f,i,I,o,ed,g,cf,q,bt,bu,bg,qR] [4,cj,ck,ci,62696543692,fe,83879305472,fZ,40,dC,hf,eM,133816057036,dV,ch,iD,db],p [bh,b,bk,bl,f,i,o,ed,c,U,cf,W,q,ce,bt,bu,qV] [4,cj,ck,ci,fe,29744679888,40,dC,el,fZ,eM,oC,50681183332,35629232504,dV,ch,db],p [bh,b,bk,bl,b3,f,i,I,o,g,cf,q,bt,bu,bg,Bv,jN] [44,45178254264,57078003400,40337255552,101779670762,166884119544,328851845192,486102656732,440,373691841666,548591307,0xf32ca1d654,-232228416915,23481827776,334574062042,g6,9501128240],p [bh,b,bk,bl,f,i,I,o,ed,g,bR,cf,q,bt,bu,bg,qT] [12,d1,cC,cA,21987443788,37862531016,118764107812,J,h6,95011284806,13809344024,149615811,258931247508,rd,cG,84342799454,cV],p [bh,b,bk,bl,f,i,I,o,ed,g,cf,q,ce,bt,bu,bg,qU] [24,fp,fu,fk,71593575624,130962438128,rD,240,h6,it,299231622,545481183064,19886953152,r5,fg,rx,cV],p [bh,b,bk,bl,b3,f,i,I,o,g,cf,q,bt,bu,bg,Bw,jN] [4,cj,ck,ci,11034158887,fe,36373664272,oC,40,hf,eM,98186826136,dV,ch,iD,356292309,831348721]]
@[reducible] def c20:List FQ.C:=[p [bh,b,bk,bl,b3,i,I,ba,o,co,cf,bx,W,q,wF,wG,dT] [36,g7,g8,g5,128209728434,0xf135b5d120,200678826482,28489862108,360,19599457648,13788360674,72479781508,296857465994,904896702420,-140097099901,fX,iq],p [bh,b,bk,bl,b3,i,I,o,c,D,cf,bx,W,q,wF,wG,qQ] [12,d1,cC,cA,70124440432,384043811340,12842879568,J,fd,hh,14115278614,71090904888,48472110468,330189709308,-51458612495,cG,dl],p [bh,b,bk,bl,b3,i,I,ba,o,co,d6,cf,bx,W,q,Bx,By] [12,d1,cC,cA,55034968981,349181917378,49408480056,5792285511,J,5792285511,444520223,16788209673,52312874626,104583078156,283851425220,43735565147,cG],p [r,b,b1,w,e,f,B,j,y,d,l,c,br,bo,cg,wH,jP,ev] [12,d1,cC,cA,391504693092,51875410840,25937669420,eN,eN,J,dP,fd,it,261880193169,379871684660,fw,cG,g1],p [r,b1,w,e,f,B,j,y,d,l,c,br,gz,bo,dz,qX,Bz,BA] [12,cC,cA,265701175232,318264919712,25937669420,eN,eN,J,dP,fd,it,d1,11130083118,140585991012,125803517860,15639398821,cG],p [r,b,f,d,l,c,U,gq,bR,bo,cP,be,hW,hX,gA,A,gj] [1,gJ,7374611388,10,cV,jd,gS,521,32625391091,203,-9235263444,12742277757,gO,hC,hs,39999997000,15639398288],p [r,b,e,i,j,y,d,l,c,bo,bj,be,hW,hX,gA,qD,bp,eS] [2,lL,65250782182,50501572448,9235263965,9235263965,20,db,iq,406,23390127647,25484555514,eK,eI,eF,q0,hf,17876168836],p [r,b,e,j,y,d,l,c,cW,bo,bj,be,hW,hX,gA,A,bp,ew] [6,gc,62557592110,ej,ej,60,g6,fE,rs,1218,fw,76453666542,fJ,fG,fv,114884791528,dX,146163625146],p [r,b,e,f,d,l,gq,hU,bo,cP,be,hW,hX,gA,A,BB,cO] [1,gJ,32625391091,7374611388,10,cV,gS,fV,203,6404134844,12742277757,gO,hC,hs,39999997000,32625391612,jd],p [r,b,e,f,j,y,d,l,c,bo,bj,be,hW,hX,gA,cy,bp,jw] [6,gc,62557592110,146163625146,ej,ej,60,g6,fE,1218,fw,76453666542,fJ,fG,fv,114884791528,dX,rs],p [r,b,b1,w,e,f,j,y,d,l,c,U,br,be,du,dv,BC,qY] [36,g7,g8,g5,908124570404,876981750876,187672785708,187672785708,360,h4,hd,77813008260,689308749168,-74057018492,10719017169,fX,g1,186081063055]]
@[reducible] def c21:List FQ.C:=[p [b6,b,e,j,y,d,l,c,U,br,D,bS,bc,bj,x,e9,wI,jC,da] [20,eQ,rF,oc,oq,cx,d5,eo,rz,ep,dj,ia,94774369348,ov,er,eO,dm,em,dm],p [b6,b,e,j,y,d,l,c,U,br,D,bS,bc,bj,wJ,f8,cm,jD,da] [20,eQ,rF,oc,oq,cx,d5,eo,rz,ep,dj,ia,94774369348,ov,dm,er,eO,em,dm],p [b6,b,e,j,y,d,l,c,U,br,D,bS,bc,bj,wK,f8,jE,dG,da] [20,eQ,rF,oc,oq,cx,d5,eo,rz,ep,dj,ia,94774369348,ov,dm,er,eO,em,dm],p [b6,e,f,j,y,d,l,c,U,D,cX,bc,bj,e9,wL,wM,jF,wN,da] [20,rG,ep,oc,oq,cx,d5,eo,gY,dj,eQ,gK,ov,3707506883,er,3191400237,rn,em,dm],p [b4,b,e,f,ba,h,d,l,c,g,D,bS,cP,bj,x,e9,wI,jC,da] [10,o2,q7,29255743916,27882189636,lN,100,dK,385333373622,14666628378,3551448208,32900607188,ra,22879674308,og,2056053550,dD,lo,dD],p [b4,b,e,f,i,ba,h,d,l,c,D,bS,cP,bj,wJ,f8,cm,jD,da] [10,o2,q7,29255743916,9777752252,18104437384,lN,100,dK,400000002000,13329200460,32900607188,ra,22879674308,dD,og,2056053550,lo,dD],p [b4,b,e,f,i,ba,h,d,l,c,D,bS,cP,bj,wK,f8,jE,dG,da] [10,o2,q7,29255743916,9777752252,18104437384,lN,100,dK,400000002000,13329200460,32900607188,ra,22879674308,dD,og,2056053550,lo,dD],p [b4,e,f,ba,j,y,d,l,c,g,D,cX,bj,e9,wL,wM,jF,wN,da] [10,q7,31361007076,27882189636,8852889325,10958152485,100,dK,385333373622,14666628378,3551448208,o2,ig,1102839059,og,953214491,35390413488,lo,dD],p [b4,b,b0,e,i,j,y,d,l,c,g,qZ,bS,t,dH,cm,dI,BE,BF] [12,dd,cT,gg,45915873472,37473696208,40000012000,J,ei,fz,eJ,q5,114747145608,-75353573904,13425114509,cS,cR,q5,62722014152],p [V,b,e,f,ba,j,y,d,l,c,g,D,dg,bj,x,wy,da,BG,jJ] [2,bA,eG,fH,fF,io,h1,20,bI,dL,dM,dJ,hw,o0,bF,bD,gU,gU,bC],p [V,b,e,f,ba,j,y,d,l,c,g,D,dg,bj,jK,wz,da,BH,hS] [2,bA,eG,fH,fF,io,h1,20,bI,dL,dM,dJ,hw,o0,bF,bD,gU,gU,bC],p [V,b,e,f,ba,j,y,d,l,c,g,D,dg,bj,jK,f7,da,BJ,hS] [2,bA,eG,fH,fF,io,h1,20,bI,dL,dM,dJ,hw,o0,bF,bD,gU,gU,bC],p [V,b,e,f,j,y,d,l,c,U,D,bR,bj,gw,hY,cn,f7,da,gu] [3,fB,16074487884,8737579653,fm,ft,30,cr,fr,5360403921,dO,7083406494,1683452849,2993872286,eR,1922446455,ff,eR,fI],p [V,b,f,h,d,l,c,hZ,U,bR,fP,cP,cn,hQ,f7,gu,A,gj] [1,fj,2070178038,e1,10,bi,9820433069,260,3517028679,7719298126,260,-2028592068,3059438989,fs,fx,fo,9507014544,3517029199],p [V,e,f,h,d,l,c,g,dA,bc,cP,bj,BK,f6,wO,jQ,dB,qN,gB] [6,75221642428,34292863502,dc,60,cl,cN,cB,df,g4,-12171552408,en,ca,4658907438,bX,bY,15358781020,10609615036,765056520],p [V,e,f,j,y,d,l,c,g,bR,dA,bj,gw,f6,wO,jQ,BL,BM,gB] [6,30051153552,21103094562,4822618308,6085776204,60,cl,54448107675,4474490739,16264635204,df,948282194,gR,4658907438,bX,bY,ca,dN,765056520],p [V,bB,e,f,j,d,l,c,g,D,fP,qZ,cK,t,ec,b2,bE,di,BP] [2,bF,ld,lK,qa,20,bI,dL,dM,dJ,je,je,fy,l7,-7099742506,l4,bD,bC,fT],p [V,bB,e,f,j,d,l,c,g,D,fP,qZ,cK,t,hP,dR,bE,di,BQ] [6,ca,32832195342,6065644344,25704028932,60,cl,50977360485,7945237929,3107713608,2757298026,2757298026,13483593414,-19348605048,r8,bA,bY,bX,3698908605],p [bh,b,bk,bl,i,o,hZ,U,bR,fP,W,q,bt,bu,qI,w8,BR] [2,lL,eK,eI,365309136,20,401,36113091658,48721207580,401,8903853950,31278797618,-10530901164,eF,db,iq,23653076726],p [bh,b,bk,bl,i,o,hZ,U,bR,fP,W,q,bt,bu,qJ,wc,BS] [2,lL,eK,eI,365309136,20,401,36113091658,48721207580,401,8903853950,31278797618,-10530901164,eF,db,iq,23653076726],p [bh,b,bk,bl,b3,i,o,ed,c,hZ,g,fP,cf,W,q,bt,bu,qV] [4,cj,ck,ci,23696969900,77138619688,40,dC,1843064186,5966131302,1713097598,5966131302,eM,32258888008,86310415836,dV,ch,db],p [bh,b,bk,bl,i,o,hZ,cW,g,bR,fP,cf,q,bt,bu,bg,BT,BU] [4,cj,ck,ci,36373664272,40,802,14444272558,28005855106,11932261000,802,eM,98186826136,dV,ch,24449693322,17814615450,db],p [r,b,b1,w,e,f,i,bH,j,y,d,l,c,b9,bo,cg,jB,BV,wP] [20,h2,h9,gZ,j3,iy,85476658756,153149556852,e0,e0,cx,dC,gX,113239952020,87235986324,ha,18332586777,gL,g1],p [r,b,b1,w,e,f,i,bH,j,y,d,l,c,b9,bo,cg,wH,jP,wP] [20,h2,h9,gZ,j3,iy,85476658756,153149556852,e0,e0,cx,dC,gX,113239952020,36882725307,ha,fD,gL,g1],p [r,b1,w,e,f,B,d,c,bL,br,b9,gz,bo,dz,qX,eB,BX,bw] [4,ck,ci,116545436336,183172849048,96806580908,40,el,dl,60818125032,dl,cj,56341070041,46861997004,11580845968,91060979956,13985828085,ch],p [r,b1,w,e,f,B,d,c,bL,br,b9,gz,bo,dz,qX,eB,gC,jP] [4,ck,ci,116545436336,183172849048,96806580908,40,el,dl,60818125032,dl,cj,67235033283,46861997004,11580845968,91060979956,13985828085,ch],p [r,b,e,f,B,j,y,d,l,g,br,bo,cg,bj,r0,jR,BY,BZ,gB] [6,gc,195752346546,36606190772,23637320062,ej,ej,60,g6,fE,dE,101827593144,ry,fw,fJ,fG,53313478270,fv,q0],p [r,b,e,f,j,y,d,l,g,br,bo,cg,bc,bj,jR,D0,D1,D3,gB] [6,gc,219389666608,36606190772,ej,ej,60,g6,fE,dE,78711950942,ry,23637320062,fw,fG,61096842370,fJ,fv,q0],p [r,b,e,f,B,j,y,d,l,g,br,bo,cg,bj,r0,jR,D4,gA,gB] [6,gc,195752346546,36606190772,23637320062,ej,ej,60,g6,fE,dE,40029580540,ry,fw,fJ,fG,53313478270,fv,q0],p [r,e,f,j,y,d,l,g,br,bR,gz,bo,cP,gw,r0,jR,D5,D6,gB] [3,72677542618,24993080698,gS,gS,30,1781461545,o5,20425105078,25198630655,3080335518,3991755822,fw,18508645343,3891682050,2750267424,10633704687,1601033712,11445050610],p [r,b,w,e,i,j,y,d,l,g,b9,bo,cg,d2,jG,z,D7,x,D8] [84,86249394504,77007487872,2014026960600,577147600116,1604337344696,151325562608,840,49880923260,74679397464,425821533508,186877679226,1234303517516,726505891044,ip,-1152327424552,244975183561,108967097400,44828943936],p [r,b,b1,w,f,bH,j,d,l,c,bo,cg,d2,z,du,dv,bp,D9,Da] [24,fp,fu,fk,144000,rl,479999964000,240,14251692360,lO,22158513581,258288399056,239999982000,-282051532612,28047510705,fg,407663827272,83560744048,146163586020]]
@[reducible] def c22:List FQ.C:=[p [r,b,b1,w,e,f,j,y,d,l,c,U,br,cg,z,du,dv,jS,Db] [12,d1,cC,cA,125115184220,292327250292,eN,eN,J,dP,fd,25937669420,229769583056,113482175788,-133194754436,fw,cG,26769481939,rs],p [r,b,b1,w,e,f,j,d,l,c,b9,cg,d2,du,dv,bp,Dc,wQ,Dd] [12,d1,cC,cA,570144196018,34884869528,222557583236,J,dP,fd,34884797528,159794488422,111278791618,27933603914,cG,99177521052,146163589146,156350910753,153942027005],p [r,b,b1,w,i,j,d,l,c,b9,cg,d2,z,du,dv,bp,wQ,De,Df] [11,11294563566,14269500850,10084313888,47966695601,220000016500,110,6532025665,9779444906,47966629601,90105852695,110000008250,-66814501506,6814994135,5870456944,42946032030,48320952505,18254068556,91152136345],p [r,b,b1,w,e,f,j,d,l,c,b9,cg,d2,z,du,dv,bp,Dg,Dh] [36,g7,g8,g5,810869263504,104654608584,667672749708,360,h4,hd,rl,486610116510,333836374854,-472666057881,86209695490,fX,297532563156,9635534992,24539755451],p [r,b,b1,w,e,i,bH,j,d,l,c,cg,d2,z,du,dv,bp,Di,Dj] [8,8214228048,10377818800,7334046464,192282529436,48000,34884821528,160000012000,80,4750564120,7112323568,115250876330,80000006000,-109895699155,21529475070,4269423232,135887942424,4989128373,1301149962],p [r,b,b1,w,e,i,bH,j,d,l,c,cg,d2,z,du,dv,bp,Dk,Dl] [11,11294563566,14269500850,10084313888,221982967082,66000,47966629601,220000016500,110,6532025665,9779444906,152776383731,110000008250,-146470719529,27705171147,5870456944,186845920833,3904490025,11495918322],p [r,b,b1,w,e,f,j,d,l,c,b9,cg,d2,z,du,dv,bp,Dm,Dn] [30,od,ou,o7,806603081992,87212173820,556393958090,300,17814615450,26671213380,87211993820,430048185876,278196979045,-406158259293,80021331392,lE,247943802630,40749286428,24539755451],p [r,b,b1,w,e,f,j,d,l,c,b9,cg,d2,z,du,dv,bp,Do,Dp] [36,g7,g8,g5,772327123536,104654608584,667672749708,360,h4,hd,rl,486610116510,333836374854,-472666057881,86209695490,fX,297532563156,9635534992,34175290443],p [r,b,b1,w,e,f,bH,j,d,l,c,b9,cg,d2,z,du,dv,bp,Dq] [4,cj,ck,ci,92237814832,5204599848,9635534992,77397706076,40,dl,el,5204575848,55673713222,38698853038,-53321412125,10114162554,ch,52330243668,lR],p [r,b,b1,w,e,B,bH,j,y,d,l,c,bo,cg,z,du,dv,bp,ew] [20,h2,h9,gZ,j3,o8,g1,e0,e0,cx,dC,gX,lR,ha,l2,fD,gL,339719856060,248585868212],p [r,b,b1,w,e,f,j,y,d,l,gv,br,bo,cg,z,du,dv,cO,jT] [20,h2,h9,gZ,j3,iy,e0,e0,cx,dC,311956562796,o8,lR,ha,l2,fD,gL,gX,g1],p [r,b,e,f,i,j,y,d,l,g,D,gD,jU,cK,t,Ds,x,jV,wR] [60,61606710360,lx,ip,lT,lb,q8,600,hh,oJ,ob,78493884408,833800387812,oE,l9,lz,j9,iW,iF],p [r,b,b1,e,i,bH,j,y,d,l,c,bo,cg,z,jW,cm,jX,bp,Dt] [24,fp,fu,341364236288,320000168000,584654500584,320000024000,320000024000,240,14251692360,lO,143801806339,421849185104,-363831925636,49382784473,fk,fg,407663827272,iy],p [r,b,b1,e,i,bH,j,d,l,c,cg,d2,z,jW,cm,jX,bp,Du,Dv] [1,gJ,gO,23519090648,6000,4360602691,20000001500,10,cV,jd,14900944205,10000000750,-14478839390,2720743371,hC,hs,fV,118235949,657228409],p [r,b,b1,e,f,bH,j,d,l,c,b9,cg,d2,z,jW,cm,jX,bp,Dw] [2,lL,eK,45855821806,3310606572,3755307524,38344699714,20,db,iq,3310594572,27437169430,19172349857,-26238251953,4968542946,eI,eF,24040201890,222610519],p [r,b,b1,e,f,j,y,d,l,gv,br,bo,cg,z,jW,cm,jX,cO,jT] [20,h2,h9,j3,iy,e0,e0,cx,dC,311956562796,o8,222610519,ha,l2,fD,gZ,gL,gX,g1],p [r,b,w,e,i,bH,d,b9,bo,cg,bn,N,bz,x,bw,bW,qq,wS] [4,cj,ci,95645476716,678991781852,62121747836,40,18693694508,223005212826,40949598364,22979677348,205074518836,i7,ck,ch,dl,322514252912,iZ],p [r,b,w,e,i,B,d,bL,b9,bo,bn,N,be,bz,x,bw,qq,wT] [36,g7,g5,0xfffb2dbd48,2224060140084,203369810736,360,h4,rx,368479886842,53705801464,819548819604,243898793396,-125872452765,g8,fX,615798041640,hd],p [r,b,w,bH,d,bL,b9,bn,z,N,be,bz,x,bw,bW,A,wD,Dy] [42,43124697252,38503743936,95680867835,420,15605536947,206687483632,446012759112,1528936839405,306266588091,1808998308156,-329277280650,54483548700,22414471968,9334924683,248246038004,539821592325,430986753174],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,wU,wV] [54,gb,g9,ji,fS,540,fY,g0,gd,lF,fU,fQ,gf,g3,fR,fW,ga,oV],p [r,b,w,e,f,bH,d,b9,bn,z,be,bz,x,bw,bW,A,Dz,wS] [4,cj,ci,66849869995,46726300711,15395447125,40,18693694508,75762416723,217068085163,182055614462,i7,ck,ch,dl,141306293492,11993566327,iZ],p [r,b,w,e,d,bL,bn,z,be,bz,x,bw,bW,A,wT,DA,jY,bp] [390,400443617340,357534765120,7582432010438,3900,225128732244,2977050454508,9188586438798,7235777327442,-1463897397987,505918666500,208134382560,6461268606,0xe30286385b0,320880699516,194356043406,2101341028676,5918163108078],p [r,b,w,i,bH,d,bL,b9,bn,z,N,be,bz,x,bw,bW,DC,DD] [24,fp,fk,1708962009112,54674781620,240,8917449684,118107133504,100629693114,488091342285,637713700902,879478578282,-162452655975,fu,fg,fE,179940530775,323395515003],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DE,DF] [292,299819323752,267692695936,5166620078754,2878267511515,2920,46447291977,1395604560402,4485128545514,0xb389eada938,0x9827112755c,-1935761436218,378790386200,155833947968,126948298403,0x95a85af480e,403161604844,248193383380],p [r,b,w,e,d,bL,bn,z,be,bz,x,bw,bW,A,wW,wX,bp,jY] [30,od,o7,573297024218,300,17317594788,229003881116,706814341446,566565232542,-114268654917,ou,lE,497020662,1199999910000,24683130732,21595115934,455243316006,156658129298],p [r,b,w,e,d,bL,gv,bn,z,be,bz,x,bw,bW,A,wW,wX,jT] [702,720798511212,643562577216,0xba534d19f67,7020,264239401671,0x96e9e6c7a0c,9071488482477,23307086775510,19273298606526,-3676498552565,910653599700,374641888608,152622599859,28079997894000,13615993656,4019699102,4934731072887],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DG,DH] [54,gb,g9,ji,fS,540,fY,g0,gd,lF,fU,fQ,gf,g3,fR,fW,ga,oV],p [r,b,w,e,bH,d,b9,bn,z,be,bz,x,bw,bW,A,DI,wY,wZ] [18,18482013108,16501604544,277461264622,279547865262,180,84121625286,411020326320,1187074736433,959429167212,-171809530898,23350092300,9606202272,10688769270,635878320714,170786800249,93452601422,26752349052],p [r,b,w,e,i,B,d,bL,b9,bn,z,N,be,bz,x,bw,wY,x0] [30,od,o7,689067749936,137140438614,169474842280,300,17814615450,152079119110,187775085508,471112893782,253896596806,573393778242,-115406745867,ou,lE,42052140918,26671213380],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DK,DL] [54,gb,g9,ji,fS,540,fY,g0,gd,lF,fU,fQ,gf,g3,fR,fW,ga,oV],p [r,b,w,e,f,bH,d,b9,bn,z,be,bz,x,bw,bW,A,DM,wZ] [4,cj,ci,66849869995,46726300711,15395447125,40,18693694508,75762416723,217068085163,182055614462,i7,ck,ch,dl,141306293492,11993566327,iZ],p [r,b,w,e,d,bL,bn,z,be,bz,x,bw,bW,A,x0,DN,jY,bp] [390,400443617340,357534765120,7582432010438,3900,225128732244,2977050454508,9188586438798,7235777327442,-1463897397987,505918666500,208134382560,6461268606,0xe30286385b0,320880699516,194356043406,2101341028676,5918163108078]]
@[reducible] def c23:List FQ.C:=[p [r,b,w,i,bH,d,bL,b9,bn,z,N,be,bz,x,bw,bW,DO,DP] [24,fp,fk,1708962009112,54674781620,240,8917449684,118107133504,100629693114,488091342285,637713700902,879478578282,-162452655975,fu,fg,fE,179940530775,323395515003],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DQ,DS] [292,299819323752,267692695936,5166620078754,2878267511515,2920,46447291977,1395604560402,4485128545514,0xb389eada938,0x9827112755c,-1935761436218,378790386200,155833947968,126948298403,0x95a85af480e,403161604844,248193383380],p [r,b,w,e,d,bL,bn,z,be,bz,x,bw,bW,A,x1,x2,bp,i0] [30,od,o7,259980765622,300,17317594788,229003881116,550156212148,566565232542,-114268654917,ou,lE,497020662,1199999910000,24683130732,21595115934,455243316006,156658129298],p [r,b,w,e,d,bL,gv,bn,z,be,bz,x,bw,bW,A,x1,x2,jT] [702,720798511212,643562577216,0xba534d19f67,7020,264239401671,0x96e9e6c7a0c,9071488482477,23307086775510,19273298606526,-3676498552565,910653599700,374641888608,152622599859,28079997894000,13615993656,4019699102,4934731072887],p [r,b,w,e,i,bH,d,b9,z,N,be,bz,x,bw,bW,x3,x4,DT] [1,gJ,hC,45860464799,238686977507,15530436959,10,4673423627,3180028228,68503387720,76136082974,-13350717701,gO,hs,cV,57033748761,20414786239,1486241614],p [r,b,w,e,i,B,d,bL,b9,z,N,be,bz,x,bw,x3,x4,DU] [18,18482013108,16501604544,563660718368,1434264878826,101684905368,180,10688769270,dE,19782616558,490333111998,456701318250,-88021556071,23350092300,9606202272,187775085508,100341318754,16002728028],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DV,DW] [54,gb,g9,ji,fS,540,fY,g0,gd,lF,fU,fQ,gf,g3,fR,fW,ga,oV],p [r,b,w,e,bH,d,bL,b9,bn,z,be,bz,x,bw,bW,A,DZ,I0] [12,d1,cA,219037320030,27337390810,J,4458724842,59053566752,156600463374,401515664337,332148050970,-63294454959,cC,cG,o5,420946397248,1305621354,310900245],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,I1,jY] [234,240266170404,214520859072,4084207692970,533079120795,2340,86945134419,1151544551664,2876015995528,7823492899794,6474088891710,-1233775521333,303551199900,124880629536,52008866091,8208454746336,1865401470,325262960452],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,I2,I3] [54,gb,g9,ji,fS,540,fY,g0,gd,1754663520856,fU,fQ,gf,g3,fR,fW,ga,124096691690],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,I4,I5] [54,gb,g9,792388101246,fS,540,fY,g0,gd,1805421438414,fU,fQ,gf,g3,fR,fW,ga,225612526806],p [r,b,w,e,f,d,bL,b9,bn,z,be,bz,x,bw,bW,A,I6,I7] [54,gb,g9,792388101246,fS,540,fY,g0,gd,1805421438414,fU,fQ,gf,g3,fR,fW,ga,225612526806],p [r,b,w,i,B,d,g,bo,z,be,bz,x,bw,bg,I8,cH,cp,Ia] [12,d1,cA,2918759779932,2939311075460,J,dX,373372566774,1582177925304,3317263183692,-623042404875,cC,cG,dE,527392643852,459448668472,59533661298,111941476416],p [r,b,w,bH,d,g,bo,bn,z,be,bz,x,bw,bg,cH,cp,A,i0] [28,28749798168,25669162624,83525838228,280,237803899242,546728126,110007388300,429139558256,775033340508,-147781719855,36322365800,14942981312,212910766754,220405728140,8313487210,899594187860,120897368656],p [r,b,w,e,bH,d,g,z,be,bz,x,bw,bg,cH,Ib,qY,A,Ic] [12,d1,cA,52327226040,292327250292,J,dX,-5386375976,142134581132,-27705791895,cC,cG,dE,240000018000,dP,23518508546,239999946000,46940856316],p [r,b,w,e,f,d,c,bo,z,N,be,bz,x,bw,cp,cy,Id,bp] [4,cj,ci,130501564364,29930821112,40,el,78104018,29874968808,80188267628,lg,dV,ck,ch,db,-160753082512,17998558508,67943971212],p [r,b,w,e,i,bH,d,g,z,N,be,bz,x,bw,bg,cH,cp,jS] [4,cj,ci,70639922140,70960619176,fe,40,hf,29874968808,50257446516,lg,dV,ck,ch,iD,29930821112,db,78104018],p [r,b,w,e,f,d,g,bn,z,be,bz,x,bw,bg,gE,A,wU,wV] [18,18482013108,16501604544,573211807244,53695181718,180,152873935227,218538701004,556186014135,467578223880,-89834373676,23350092300,9606202272,136871207199,5344384635,826887638700,20672642066,25313600461],p [r,b,w,e,f,d,g,bn,z,be,bz,x,bw,bg,gE,A,Ie,i0] [78,80088723468,71506953024,2125592035580,232679120778,780,662453719317,947001037684,2476798279178,2159490072666,-411501914127,101183733300,41626876512,593108564529,23159000085,3583179767700,702936162,132614833024],p [r,b,w,e,i,d,g,bo,bc,bn,z,be,bz,x,bw,bg,gF,gG] [12,d1,cA,h3,hg,J,dX,23987132654,rJ,hb,hz,oI,-98964253695,cC,cG,dE,fh,dP],p [r,b,w,i,B,d,g,bo,bc,bn,z,be,bz,x,bw,bg,gF,gG] [12,d1,cA,hg,h3,J,dX,23987132654,rE,hb,hz,oI,-98964253695,cC,cG,dE,fh,dP],p [r,b,b1,w,e,f,d,bL,br,b9,bo,bn,z,N,be,gC,i1,bW] [60,61606710360,j9,iW,1324872968548,246887918538,600,22293624210,330602893464,185066869272,111592270985,543678839252,1534941306144,471082514316,1659703920700,316472274795,iF,13335606690],p [r,b,b1,w,e,i,bH,d,g,bo,z,N,be,gC,i1,bg,cH,cp] [4,cj,ck,ci,70639922140,70960619176,fe,40,hf,7462022419,29874968808,50257446516,lg,21111674265,ch,iD,29930821112,db],p [r,b,b1,w,e,f,d,g,br,bo,z,N,jI,be,gC,i1,bg,gE] [4,cj,ck,ci,136255826456,fe,40,24723620438,18496730336,7462022419,-11876410300,41314019566,20875689554,lg,21111674265,ch,21167458654,db],p [r,b,b1,w,i,B,d,g,bo,bc,bn,z,be,gC,i1,bg,gF,gG] [12,d1,cC,cA,hg,h3,J,dX,81768118757,rE,hb,hz,oI,qi,cG,dE,fh,dP],p [r,b,b1,w,e,i,d,g,bo,bc,bn,z,be,gC,i1,bg,gF,gG] [12,d1,cC,cA,h3,hg,J,dX,81768118757,rJ,hb,hz,oI,qi,cG,dE,fh,dP],p [r,b,b1,w,e,d,bL,g,br,b9,bo,bc,bn,z,N,be,jP,Ig] [36,g7,g8,g5,0xff8a27f9c0,360,h4,hd,79710675492,155924717768,9293343660,176799585572,232401590180,562657591312,256891228292,654430821156,fX,125872452765],p [r,b1,w,e,f,i,j,y,d,l,g,b9,bo,d2,z,bV,b2,bJ,Ih] [60,j9,iW,lx,ip,lT,lb,q8,600,hh,oJ,ob,147369788205,oE,l9,re,-61606710360,iF,lz],p [r,w,e,f,i,j,y,d,l,g,b9,bo,d2,z,bV,b2,bJ,Ii,x] [60,iW,lx,ip,lT,lb,q8,600,hh,oJ,ob,74143646154,oE,l9,re,-61606710360,iF,lz,j9],p [r,b1,w,e,f,bH,d,bL,b9,bo,bn,z,bV,b2,bJ,d0,bW,A] [12,cC,cA,217866342278,2269332276,25068058534,J,4458724842,59053566752,218848277,155844019282,401204764092,319619442068,l0,cG,63294454959,o5,420946397248],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,Ij,Ik] [154,h0,gQ,gW,1540,hu,ho,922230874213,gI,hi,gH,hA,hy,hq,gT,hn,e4,351210350083],p [r,b1,w,e,d,g,b9,N,bV,b2,bJ,d0,bg,cH,cp,Il,In,Io] [154,h0,gQ,gW,1540,hu,ho,gI,hi,gH,hA,hy,hq,gT,hn,1844461748426,e4,lm]]
@[reducible] def c24:List FQ.C:=[p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,Ip,Iq] [154,h0,gQ,gW,1540,hu,ho,922230874213,gI,hi,gH,hA,hy,hq,gT,hn,e4,351210350083],p [r,b1,w,e,d,g,b9,N,bV,b2,bJ,d0,bg,cH,cp,Ir,Is,It] [154,h0,gQ,gW,1540,hu,ho,gI,hi,gH,hA,hy,hq,gT,hn,1844461748426,e4,lm],p [r,b1,w,e,i,bH,d,g,z,N,bV,b2,bJ,bg,cp,Iu,Iv,Iw] [2,eK,eI,279040407970,rv,5966131302,20,fV,-14081385590,55059544370,l5,i5,eF,il,cV,28169889092,oA,73003150544],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,Iy,Iz] [112,ik,i9,iE,1120,iR,iL,jb,j7,iB,i4,j0,iY,iM,ie,iI,e4,iH],p [r,b1,w,e,bH,d,g,z,N,bV,b2,bJ,bg,cH,cp,IA,IB,IC] [14,18161182900,12834581312,69838179550,41762919114,140,118901949621,234603955889,104940443630,-33122408746,-14374899084,7471490656,106455383377,rv,4156743605,94561255473,295563439710,666347310038],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,ID,IE] [112,ik,i9,iE,1120,iR,iL,jb,j7,iB,i4,j0,iY,iM,ie,iI,e4,iH],p [r,b1,w,e,i,bH,d,g,bn,N,bV,b2,bJ,bg,cp,IF,IG,IH] [2,eK,eI,166430939730,55749869940,48189479832,20,fV,7040692795,33937465985,l5,i5,eF,il,cV,21129196297,oA,65962457749],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,II,IJ] [112,ik,i9,iE,1120,iR,iL,jb,j7,iB,i4,j0,iY,iM,ie,iI,e4,iH],p [r,b1,w,e,bH,d,g,z,N,bV,b2,bJ,bg,cH,cp,IK,IL,IM] [14,18161182900,12834581312,1402532799626,708110229152,140,118901949621,-98569699130,104940443630,-33122408746,-14374899084,7471490656,106455383377,rv,4156743605,427734910492,666347310038,370783870328],p [r,b1,w,e,i,B,bH,d,g,bn,N,bV,b2,bJ,bg,cp,IN,IO] [2,eK,eI,145266699369,161220631105,21094152233,27060283535,20,fV,7040692795,55031618218,l5,i5,eF,il,cV,oA,129279958512],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,IP,IQ] [112,ik,i9,iE,1120,iR,iL,jb,j7,iB,i4,j0,iY,iM,ie,iI,e4,iH],p [r,b1,w,e,d,c,U,b9,z,N,bV,b2,bJ,d0,cH,cp,IR,IS] [7126,9244042096100,6532801887808,0xd828efe81b0,71260,6335302218196,0x934a47e4b864,94329809249634,25893476569694,20373938117962,0x7b075fb6c8de,-7316823633756,3802988743904,27660164882496,0x6354768611a6,1100886891881,2029791206128,794692840154],p [r,b1,w,e,i,B,bH,d,g,bn,N,bV,b2,bJ,bg,cp,IT,IU] [2,eK,eI,145266699369,161220631105,21094152233,27060283535,20,fV,7040692795,55031618218,l5,i5,eF,il,cV,oA,129279958512],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,IV,IW] [112,ik,i9,iE,1120,iR,iL,jb,j7,iB,i4,j0,iY,iM,ie,iI,e4,iH],p [r,b1,w,e,bH,d,g,z,N,bV,b2,bJ,d0,bg,cH,IX,IY,IZ] [266,345062475100,243857044928,4959919322220,6479920714806,2660,2259137042799,374636352434,1519999658000,3865595505634,-273123082596,141958322464,817258413056,2022652284163,4560000570000,2294556497240,157956256990,812453437534],p [r,b1,w,e,i,bH,d,g,z,N,bV,b2,bJ,d0,bg,cH,cp,J0] [98,127128280300,89842069184,1729903522800,1737450772330,292340433798,980,832313647347,732091649722,1230997611790,2612302226042,-100624293588,52300434592,517119834048,745187683639,733460031170,29097205235,464741778],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,J1,J3] [154,h0,gQ,gW,1540,hu,ho,lm,gI,hi,gH,hA,hy,hq,gT,hn,e4,702420700166],p [r,b1,w,e,d,g,b9,z,N,bV,b2,bJ,d0,bg,cH,cp,J4,J5] [154,h0,gQ,gW,1540,hu,ho,lm,gI,hi,gH,hA,hy,hq,gT,hn,e4,702420700166],p [r,b1,w,e,f,d,g,bo,z,bV,b2,bJ,bg,gE,A,i0,x6,J6] [6,fJ,fG,236353313328,236437094910,60,50957978409,65650035296,-58656665594,-47020335682,-6160671036,fv,45623735733,1781461545,275629212900,40842050144,218538701004,91868655414],p [r,b1,w,e,f,d,g,z,jI,bV,b2,bJ,bg,gE,A,x6,J7,qY] [2,eK,eI,48152900168,27759802290,20,fV,-5938205150,10210512536,52396638346,i5,eF,il,cV,91876404300,21793670988,20429677542,114256822048],p [r,b1,w,e,f,d,g,bn,z,bV,b2,bJ,d0,bg,gE,A,i0,jS] [12,cC,cA,327014159320,35796787812,J,dX,145692467336,381009841096,319835803860,l0,cG,63335022795,dE,g6,551258425800,fZ,232370889],p [r,b1,w,e,i,d,g,bo,bc,bn,z,bV,b2,bJ,d0,bg,gF,gG] [12,cC,cA,h3,hg,J,dX,12108781189,rJ,hb,hz,509858368660,l0,cG,qi,dE,fh,dP],p [r,b1,w,i,B,d,g,bo,bc,bn,z,bV,b2,bJ,d0,bg,gF,gG] [12,cC,cA,hg,h3,J,dX,12108781189,rE,hb,hz,509858368660,l0,cG,qi,dE,fh,dP],p [r,b1,w,e,f,i,j,y,d,l,g,b9,gz,bo,d2,z,x7,bJ,J8] [60,j9,iW,lx,ip,lT,lb,q8,600,hh,oJ,ob,61606710360,74811477711,oE,l9,re,iF,lz],p [r,e,f,j,y,d,l,g,D,x8,gD,bm,cK,t,J9,wR,Jb,x,jV] [72,1732928976634,267209431266,1189634566845,67870382223,720,42755077080,64010912112,364989885864,73928052432,67908820968,55217089607,560882092311,-760220709354,-897793831064,38424809088,148141485897,93400369200,66006418176],p [r,b1,w,e,d,bL,g,br,b9,gz,bo,bc,bn,z,N,x7,bJ,Jc] [36,g8,g5,0xff8a27f9c0,360,h4,hd,79710675492,155924717768,g7,80123469561,176799585572,232401590180,562657591312,256891228292,617466794940,fX,125872452765],p [r,b1,w,e,f,j,y,d,l,g,b9,bo,bn,d2,z,N,Jd,Je,bJ] [24,fu,fk,643483652610,286591791618,199022874419,22623460741,240,14251692360,lO,121663295288,30045330768,51326026735,88199706839,-55884921922,98760990598,11259284616,fp,fg]]
@[reducible] def c25:List FQ.C:=[p [V,e,f,ba,j,y,d,l,c,g,D,dA,bj,x,hY,f6,x9,xa,da,i2] [2,eG,fH,fF,io,h1,20,bI,dL,dM,dJ,bA,o0,225690414,378965462,q2,bC,bD,1357364914,bY],p [V,e,f,ba,j,y,d,l,c,g,D,dA,bj,hY,Jf,f6,x9,xa,da,xb] [14,108070173764,43809364790,31576081768,11252776052,14200144476,140,1973754454,124363744401,13122318565,10862378376,2236853164,16358811834,3760818872,471772260,53309244166,3424398082,595043960,10609615036,2256904140],p [V,e,f,j,y,d,l,c,U,br,D,dA,bj,hY,f6,xc,jQ,xb,Jh,da] [3,fl,6763782727,fm,ft,30,cr,fr,5284817359,2417480812,5158048296,fB,2193490529,eR,7487502015,fI,ff,3763545190,2295946012,1289512074],p [V,e,f,j,y,d,l,c,U,D,bR,dA,bj,gw,hY,f6,xc,jQ,Ji,da] [3,16839544404,7972523133,fm,ft,30,cr,fr,9185686521,5158048296,6318349974,fB,2193490529,1208740406,eR,7487502015,fI,ff,bX,1289512074],p [r,b,e,f,i,ba,j,y,d,l,c,D,gD,jU,bj,jV,xd,Jj,Jk,i2] [10,lc,oi,lf,oB,q6,hp,hp,100,oQ,qc,oN,69816589413,ru,fD,9167558080,lq,20326415109,oK,iJ],p [r,b,e,f,i,ba,j,y,d,l,c,D,gD,jU,bj,xe,Jl,xf,Jm,i2] [10,lc,oi,lf,oB,q6,hp,hp,100,oQ,qc,oN,108987459164,ru,fD,9167558080,24131130529,lq,oK,iJ],p [r,b,e,f,i,ba,j,y,d,l,c,D,gD,jU,bj,Jn,xf,Jq,Jr,i2] [10,lc,oi,lf,oB,q6,hp,hp,100,oQ,qc,oN,122213781915,ru,fD,iJ,lq,9167558080,oK,iJ],p [r,e,f,i,ba,j,y,d,l,c,D,x8,gD,cP,jV,xd,xe,Js,Jt,i2] [10,oi,lf,oB,q6,96529580842,96529580842,100,oQ,qc,oN,lc,245735000975,100706522034,4851480091,lq,4316077989,149234516362,oK,iJ],p [r,b,b1,w,e,B,j,d,l,c,Ju,Jv,cg,d2,z,du,dv,bp,jS,ew] [20,h2,h9,gZ,459448660136,o8,386118323368,cx,dC,gX,73330347188,73330347188,ha,e0,l2,fD,gL,339719856060,lR,55526706528]]
end _F549_2
private theorem _k45:FQ.allOk 1 _F549_2.c0=true:=by decide +kernel
private theorem _k46:FQ.allOk 2 _F549_2.c1=true:=by decide +kernel
private theorem _k47:FQ.allOk 3 _F549_2.c2=true:=by decide +kernel
private theorem _k48:FQ.allOk 4 _F549_2.c3=true:=by decide +kernel
private theorem _k49:FQ.allOk 5 _F549_2.c4=true:=by decide +kernel
private theorem _k50:FQ.allOk 6 _F549_2.c5=true:=by decide +kernel
private theorem _k51:FQ.allOk 7 _F549_2.c6=true:=by decide +kernel
private theorem _k52:FQ.allOk 8 _F549_2.c7=true:=by decide +kernel
private theorem _k53:FQ.allOk 9 _F549_2.c8=true:=by decide +kernel
private theorem _k54:FQ.allOk 10 _F549_2.c9=true:=by decide +kernel
private theorem _k55:FQ.allOk 15 _F549_2.c10=true:=by decide +kernel
private theorem _k56:FQ.allOk 16 _F549_2.c11=true:=by decide +kernel
private theorem _k57:FQ.allOk 16 _F549_2.c12=true:=by decide +kernel
private theorem _k58:FQ.allOk 16 _F549_2.c13=true:=by decide +kernel
private theorem _k59:FQ.allOk 16 _F549_2.c14=true:=by decide +kernel
private theorem _k60:FQ.allOk 17 _F549_2.c15=true:=by decide +kernel
private theorem _k61:FQ.allOk 17 _F549_2.c16=true:=by decide +kernel
private theorem _k62:FQ.allOk 17 _F549_2.c17=true:=by decide +kernel
private theorem _k63:FQ.allOk 17 _F549_2.c18=true:=by decide +kernel
private theorem _k64:FQ.allOk 17 _F549_2.c19=true:=by decide +kernel
private theorem _k65:FQ.allOk 17 _F549_2.c20=true:=by decide +kernel
private theorem _k66:FQ.allOk 18 _F549_2.c21=true:=by decide +kernel
private theorem _k67:FQ.allOk 18 _F549_2.c22=true:=by decide +kernel
private theorem _k68:FQ.allOk 18 _F549_2.c23=true:=by decide +kernel
private theorem _k69:FQ.allOk 18 _F549_2.c24=true:=by decide +kernel
private theorem _k70:FQ.allOk 19 _F549_2.c25=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payDrop72x1011a0r1:Rules53 .g 256 ⟨6794611849,6443015013,-25783764946,3761771677,9130112696,-12891883973,-2568561144,0,400256246,120,234397895,40000000200,-4957413028,10,499039076,344945356,214046762⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T9:=h.q.hr;have W1:=h.q.hX;have W3:=h.limit;have W4:=h.cz;have W5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·exact FQ.g15 _k55 0 T6 h.q.hi h.q.hs W5 W4 h.pay.pos O8 un ue ezr erz m2 u2 k6 Q9
  ·rcases h.zeros60 with ⟨m1,m9⟩|⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩
   ·exact FQ.g16 _k56 0 T6 T7 W1 T2 T4 T9 W5 W4 av ez ezr erz m2 u2 m1 m9
   ·exact FQ.g16 _k56 1 T6 T7 W1 T2 W5 W4 W3 O8 un uv rb ez ezr m2 u2 m9
   ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,m5⟩|m0|m0|m0
    ·exact False.elim (FQ.f1 _k45 0 m1 m0)
    ·exact False.elim (FQ.f3 _k47 0 m9 m0)
    ·exact FQ.g16 _k56 2 T6 T7 W1 T2 T4 T9 W5 W4 O8 ut ez erz m2 u2 u0 m0
    ·exact FQ.g16 _k56 3 T6 T7 W1 T2 T4 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0
    ·exact FQ.g16 _k56 4 T6 T7 W1 T2 W5 W4 W3 O8 un ez ezr erz hz.hw m2 u2 m0
    ·exact FQ.g16 _k56 5 T6 T7 W1 T2 T9 W5 W4 O8 ut ez erz hz.hw m2 u2 u4 m0
    ·exact FQ.g16 _k56 6 T6 T7 W1 T2 W5 W4 W3 O8 un ez ezr erz hz.hw m2 u2 m0
    ·exact FQ.g16 _k56 7 T6 T7 W1 T2 W5 W4 W3 O8 un ez ezr erz hz.hw m2 u2 m0
   ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,m5⟩|m0|m0|m0
    ·exact False.elim (FQ.f1 _k45 0 m1 m0)
    ·exact False.elim (FQ.f3 _k47 0 m9 m0)
    ·exact FQ.g16 _k56 8 T6 T7 W1 T4 T5 T9 W5 W4 O8 un ezr erz m2 u2 u0 m0
    ·exact FQ.g16 _k56 3 T6 T7 W1 T2 T4 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0
    ·exact FQ.g16 _k56 9 T6 T7 W1 T4 T5 T9 W5 W4 W3 O8 ut ezr erz m2 u2 m5
    ·exact FQ.g16 _k56 10 T6 T7 W1 T5 T9 W5 W4 O8 ut ez ezr erz m2 u2 u0 m0
    ·exact FQ.g16 _k56 11 T6 T7 W1 T4 T5 T9 W5 W4 W3 O8 ut ezr erz m2 u2 m0
    ·exact FQ.g16 _k56 12 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 O8 ut erz m2 u2 m0
   ·exact FQ.g16 _k56 13 T6 T7 W1 T4 T5 T9 W5 W4 O8 ut ez erz m2 u2 u4 u0
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·rcases h.noGPay with m4|⟨m4,m6⟩|m4
     ·exact False.elim (FQ.f8 _k52 0 T2 T4 T5 h.b0 h.so az hz.hw m2 m4)
     ·exact False.elim (FQ.f1 _k45 0 m1 m4)
     ·rcases h.alignedZero73 m1 m9 with ⟨m3,alignedPay⟩|⟨⟨m3,u6⟩,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩|⟨m3,alignedPay⟩
      ·rcases alignedPay with m8|m8
       ·exact FQ.g16 _k56 14 T6 T7 W1 T9 W5 W4 O8 re ut erz m2 u2 u0 m0 m3 m8
       ·exact FQ.g16 _k56 15 T6 T7 W1 T5 T9 W5 W4 W3 O8 ut ez hz.hw m2 u2 m0 m8
      ·rcases alignedPay with m8|⟨m8,k9⟩
       ·exact FQ.g16 _k56 16 T6 T7 W1 T9 W5 W4 O8 re ut erz m2 u2 u0 m0 m3 m8
       ·exact FQ.g16 _k56 17 T6 T7 W1 T5 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0 m8
      ·exact FQ.g16 _k56 18 T6 T7 W1 T2 T4 T5 T9 W5 W4 O8 ut erz m2 u2 u0 m3
      ·rcases alignedPay with m8|m8
       ·exact FQ.g16 _k56 19 T6 T7 W1 T9 W5 W4 O8 re ut erz m2 u2 u0 m0 m3 m8
       ·exact FQ.g16 _k56 20 T6 T7 W1 T5 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0 m8
      ·rcases alignedPay with m8|m8
       ·exact FQ.g16 _k56 21 T6 T7 W1 T9 W5 W4 O8 re ut erz m2 u2 u0 m0 m3 m8
       ·exact FQ.g16 _k56 12 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 O8 ut erz m2 u2 m8
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     exact FQ.g16 _k56 22 T6 T7 W1 h.q.hi W5 W4 O8 rb m2 u2 u0 m0 m5 p3 ve vr
   ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
    ·rcases h.alignedZero73 m1 m9 with ⟨m4,alignedPay⟩|⟨⟨m4,m6⟩,alignedPay⟩|⟨m4,alignedPay⟩|⟨m4,alignedPay⟩|⟨m4,alignedPay⟩
     ·rcases alignedPay with m3|m3
      ·exact FQ.g16 _k56 23 T6 T7 W1 T9 W5 W4 O8 re ut ez erz m2 u2 u0 m0 m3
      ·exact FQ.g16 _k56 24 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 O8 ut erz m2 u2 m3
     ·rcases alignedPay with m3|⟨m3,u6⟩
      ·exact FQ.g16 _k56 23 T6 T7 W1 T9 W5 W4 O8 re ut ez erz m2 u2 u0 m0 m3
      ·exact FQ.g16 _k56 25 T6 T7 W1 T5 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0 u6
     ·exact FQ.g16 _k56 26 T6 T7 W1 T2 T4 T5 T9 W5 W4 O8 ut erz m2 u2 u0 m4
     ·rcases alignedPay with m3|m3
      ·exact FQ.g16 _k56 23 T6 T7 W1 T9 W5 W4 O8 re ut ez erz m2 u2 u0 m0 m3
      ·exact FQ.g16 _k56 20 T6 T7 W1 T5 T9 W5 W4 W3 O8 ut ez erz m2 u2 m0 m3
     ·rcases alignedPay with m3|m3
      ·exact FQ.g16 _k56 27 T6 T7 W1 T5 T9 W5 W4 O8 re ut erz m2 u2 u0 m0 m3
      ·exact FQ.g16 _k56 12 T6 T7 W1 T2 T4 T5 T9 W5 W4 W3 O8 ut erz m2 u2 m3
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     exact FQ.g16 _k56 28 T6 T7 W1 h.q.hi W5 W4 O8 m2 u2 u0 m0 m5 p3 ve vr vw
  ·exact FQ.g15 _k55 1 T6 T7 W1 T2 T4 T9 W5 W4 O8 ut rb ez erz m2 u2
  ·exact FQ.g15 _k55 2 T6 T7 W1 T2 T4 T9 W5 W4 O8 ut rb ez erz m2 u2
  ·exact FQ.g15 _k55 3 T6 T7 W1 T2 h.q.hi W5 W4 h.pay.pos O8 ut ez kz kwz m2 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T3:=h.q.he.2;have T7:=h.q.hL;have T8:=h.q.hi;have W1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·exact FQ.g16 _k56 29 T7 W1 T3 T8 h.bi h.cz T1 O8 ut uk cm hg ie u2 m1
   ·exact FQ.g17 _k60 0 T7 W1 T3 T8 h.b0 h.so h.cz T1 O8 un av cm hg ie m2 u2 m1
  ·rcases hf with m1|m1
   ·exact FQ.g16 _k56 30 T7 W1 T3 T8 h.b0 h.so h.cz T1 O8 ut cm hg ie m2 u2 m1
   ·exact FQ.g17 _k60 1 T7 W1 T3 T8 h.b0 h.so h.cz T1 O8 un av cm hg ie m2 u2 m1
  ·exact FQ.g16 _k56 31 T7 W1 T3 T8 h.q.hv.2 h.b0 h.so h.cz T1 O8 ut cm gr her m2 k6
  ·exact FQ.g17 _k60 2 T7 W1 T3 T8 h.q.hv.2 h.bi h.cz O8 h.pay.floor ut av cm gr her hw m2 k6
  ·exact FQ.g17 _k60 3 T7 W1 T3 T8 h.bi h.cz O8 h.pay.floor ut av cm ie gr her hw m2 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T3:=h.q.he.2;have T6:=h.q.hc;have W4:=h.cz;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact FQ.g18 _k66 0 T6 T3 W6 W7 W4 T1 O8 un uv av hg ie hs hL hX wax0 wax1 m1
    ·exact FQ.g17 _k60 4 T6 T3 W6 W7 W4 T1 O8 un uv hg ie hs hL hX wax0 wax1 m1
   ·rcases nu with m1|m1
    ·exact FQ.g18 _k66 1 T6 T3 W6 W7 W4 T1 O8 un uv av hg ie hs wax0 wax1 wax2 wax3 m1
    ·exact FQ.g17 _k60 5 T6 T3 W6 W7 W4 T1 O8 un uv hg ie hs wax0 wax1 wax2 wax3 m1
   ·rcases nu with m1|m1
    ·exact FQ.g18 _k66 2 T6 T3 W6 W7 W4 T1 O8 un uv av hg ie hs wax0 wax1 wax2 wax3 m1
    ·exact FQ.g17 _k60 6 T6 T3 W6 W7 W4 T1 O8 un uv hg ie hs wax0 wax1 wax2 wax3 m1
   ·rcases h.vCases with m1|⟨m1,m9,u4,u0,k7,G5⟩
    ·rcases step53 w (0) with m0|m0
     ·exact FQ.g16 _k57 0 T6 h.bi W4 T1 O8 re ut uk ue hk m7 wax0 wax1 wax2 m1 m0
     ·rcases step53 i (0) with m4|m4
      ·exact FQ.g16 _k57 1 T6 T3 h.q.hv.1 W6 W7 W4 T1 O8 ut hs m7 wax0 wax1 wax2 m0 m4
      ·rcases step53 k (-1) with m3|m3
       ·exact False.elim (FQ.f7 _k51 0 h.q.hv.1 h.q.hv.2 W6 W7 re ie hk m3)
       ·exact FQ.g16 _k57 2 T6 T3 h.bi W4 T1 O8 re ut hk m7 wax0 wax1 wax2 m1 m4 m3
    ·have vr:=hv m1
     rcases splitGap53 h.q.hp (by decide) (0) with m0|m0
     ·exact False.elim (FQ.f2 _k46 0 T3 vr m0)
     ·rcases step53 k (2) with m4|m4
      ·exact False.elim (FQ.f6 _k50 0 h.q.hi ie hk m1 u0 m0 m4)
      ·exact FQ.g16 _k57 3 T6 T3 h.q.hi h.bi W4 T1 O8 hk m7 wax0 wax1 wax2 m1 G5 m0 m4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact FQ.g18 _k66 3 T3 h.q.hi W6 W7 W4 T1 O8 un av cm ie hs hX lmu xmu m7 y m1
   ·exact FQ.g17 _k60 7 T3 h.q.hi W6 W7 W4 T1 O8 ut cm ie hs rv lmu xmu m7 y m1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W5:=h.bi;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k52 1 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k52 2 T4 T5 W0 W6 W7 hg hw high.eq wax0)
   ·exact FQ.g17 _k60 8 T6 W1 T3 T5 W6 W7 W4 T1 O8 un av hg hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (115) with m1|m1
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with m4|m4
      ·exact False.elim (FQ.f9 _k53 0 T3 T4 T5 W0 W6 W7 hg high.eq wax0 m4)
      ·exact FQ.g16 _k57 4 T6 T7 W1 T3 T8 W6 W7 W4 T1 O8 ut m7 wax0 wax1 m0 m4
     ·exact False.elim (FQ.f6 _k50 1 T3 hg high.eq wax0 m1 m5 u1)
    ·exact FQ.g16 _k57 5 T6 T7 W1 T3 T8 T5 W6 W7 W4 T1 O8 ut m7 wax0 wax1 m1
   ·exact FQ.g17 _k60 9 T6 T3 T8 T5 W6 W7 W4 T1 O8 un av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (180) with m1|m1
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·rcases step53 r (178) with m4|m4
      ·exact False.elim (FQ.f8 _k52 3 T4 T5 W0 W6 W7 hg high.eq wax0 m4)
      ·rcases step53 w (333) with m3|m3
       ·rcases step53 i (0) with m8|m8
        ·exact FQ.g17 _k60 10 T6 T7 T3 W0 W6 W4 T1 O8 ut hg la high.eq wax0 wax1 wax2 m0 m8
        ·exact FQ.g16 _k57 6 T6 T7 T3 W5 W4 T1 un ut m7 wax0 wax1 wax2 m0 m4 m3 m8
       ·exact FQ.g16 _k57 7 T6 T7 T3 T4 T5 W6 W7 W4 T1 un ut m7 wax0 wax1 wax2 m3
     ·exact False.elim (FQ.f5 _k49 0 hg high.eq wax0 m1 m5 u1)
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·exact FQ.g16 _k57 8 T6 T7 T3 T8 W6 W7 W4 T1 O8 ut m7 wax0 wax1 wax2 m1 m0
     ·exact FQ.g17 _k60 11 T6 T7 T3 T8 W5 W4 T1 O8 high.eq m7 wax0 wax1 wax2 m1 m0 m5 p3
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·exact FQ.g17 _k60 12 T6 W1 T3 T5 W5 W4 uv av lm high.eq high.w2 m7 wax0 wax1 wax2 m1 m9
    ·rcases splitGap53 h.q.hp (by decide) (84) with m0|m0
     ·exact False.elim (FQ.f6 _k50 2 T3 T4 T5 W0 hg lm m0)
     ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
      ·rcases step53 p (798) with m3|m3
       ·exact FQ.g17 _k60 13 T6 W1 T3 T4 T5 W5 W4 O8 ut high.eq m7 wax0 wax1 wax2 m9 u0 m3
       ·rcases step53 a (0) with m8|m8
        ·exact FQ.g17 _k60 14 T6 W1 W5 W4 O8 ut ie high.eq high.w2 m7 wax0 wax1 wax2 u0 m0 m4 m8
        ·exact FQ.g17 _k60 15 T6 W1 T3 T5 W5 W4 O8 ut high.eq m7 wax0 wax1 wax2 u4 m4 m3 m8
      ·exact FQ.g17 _k60 16 T6 W1 T3 T5 W5 W4 O8 high.eq high.w2 m7 wax0 wax1 wax2 u0 m4 m6 n1
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·rcases step53 b (0) with m4|m4
      ·rcases step53 i (0) with m3|m3
       ·exact FQ.g17 _k60 17 T6 W1 T3 W0 W4 O8 ut lm high.eq m7 wax0 wax1 wax2 u0 m0 m4 m3
       ·exact False.elim (FQ.f3 _k47 1 T3 m9 m0 m3)
      ·exact False.elim (FQ.f4 _k48 0 T3 W5 m9 m0 m4)
     ·exact False.elim (FQ.f6 _k50 3 T3 T8 high.w2 u4 m0 m5)
    ·exact FQ.g17 _k60 18 T6 W1 T4 T5 W5 W4 O8 ut ie lm high.eq m7 wax0 wax1 wax2 m9 u0
    ·exact FQ.g17 _k60 19 T6 W1 T3 T4 W5 W4 O8 ut ie lm high.eq m7 wax0 wax1 wax2 m9 u0
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·exact FQ.g17 _k60 20 T6 T7 W1 T3 T5 W5 W4 uv av lm high.eq high.w2 m7 wax0 y7 m1 m9
     ·exact FQ.g17 _k60 21 T6 T7 W1 T3 T4 T5 W5 W4 O8 ut high.eq high.w2 m7 wax0 y7 u4 u0
     ·exact FQ.g17 _k60 22 T6 T7 W1 T3 T5 W5 W4 O8 ut uv high.eq high.w2 high.w5 m7 wax0 y7 u0
     ·exact FQ.g17 _k60 23 T6 T7 W1 T4 T5 W5 W4 O8 ut ie lm high.eq m7 wax0 y7 m9 u0
     ·exact FQ.g17 _k60 24 T6 T7 W1 T3 T4 W5 W4 O8 ut ie lm high.eq m7 wax0 y7 m9 u0
    ·exact FQ.g17 _k60 25 T6 T7 W1 T3 T4 T5 W5 W4 O8 h.pay.floor ut lm high.eq high.w2 m7 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m7 with m1|⟨m1,m9⟩|m1
   ·exact FQ.g17 _k60 26 T7 W1 T3 T8 T5 W6 W7 W4 T1 O8 un av high.eq m7 k0 y m1
   ·exact FQ.g17 _k60 27 W1 T3 T8 T5 W6 W7 W4 T1 O8 un av high.eq m7 k0 y m1 m9
   ·rcases h.mains60 high with ⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1,p4⟩|⟨m0,m5,u3,u1,p4⟩
    ·exact FQ.g17 _k60 28 T7 W1 T3 T5 W5 W4 uv av lm high.eq high.w2 m7 k0 y m1 m0 m5
    ·rcases step53 p (373) with m4|m4
     ·exact FQ.g17 _k60 29 T7 W1 T4 T5 W5 W4 O8 ut high.eq m7 k0 y m1 m5 u3 u1 m4
     ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
      ·exact FQ.g17 _k60 30 T7 W1 T3 W0 W5 W4 O8 ut high.eq high.w2 m7 k0 y m1 u3 m4 m3
      ·exact FQ.g17 _k60 31 T7 W1 T3 T5 W5 W4 O8 high.eq high.w2 m7 k0 y m1 u1 m3 u6 Q6
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·exact FQ.g17 _k61 0 T7 W1 T3 W0 W5 W4 O8 ut lm high.eq m7 k0 y m1 m5 u1 m4
     ·exact False.elim (FQ.f6 _k50 3 T3 T8 high.w2 u3 m4 m6)
    ·exact FQ.g17 _k61 1 T7 W1 T4 T5 W5 W4 O8 ut ie lm high.eq m7 k0 y m1 m5 u1
    ·exact FQ.g17 _k61 2 T7 W1 T3 T4 W5 W4 O8 ut ie lm high.eq m7 k0 y m1 m5 u1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m7 with m1|⟨m1,m9,u4⟩|m1
   ·exact FQ.g17 _k61 3 T7 W1 T3 T8 T5 W6 W7 W4 T1 O8 un av high.eq m7 k0 y m1
   ·exact FQ.g17 _k61 4 T3 T8 T5 W5 W4 T1 O8 ut av high.eq high.w2 m7 k0 y m1 m9 u4
   ·exact FQ.g17 _k61 5 T7 W1 T3 T4 T5 W5 W4 O8 h.pay.floor ut lm high.eq high.w2 m7 k0 y m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k61 6 T7 W1 T3 T8 T5 W6 W7 W4 T1 O8 un av high.eq high.w2 m7 k0 y
theorem payDrop72x1096a1r2 {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,40000003000,-39999997000,9235263965,23390127647,-32625391211,-6404134844,0,1026778506,120,593820515,889040446,-12742277757,10,1297227350,916755808,533677904⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T2:=h.q.he.1;have T4:=h.q.hv.1;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have T9:=h.q.hr;have W0:=h.q.ha;have W1:=h.q.hX;have W2:=h.oddLimit;have W3:=h.limit;have W4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m2,u2,k6,Q9⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2⟩
  ·exact FQ.g15 _k55 12 T6 T8 h.q.hs W4 h.pay.pos O8 un ue ezr erz m2 u2 k6 Q9
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f9 _k53 5 T2 T4 h.q.hv.2 h.b0 h.so hmin az hz.hw m2 m1)
   ·rcases h.cash67 with m0|⟨m0,m5⟩
    ·exact False.elim (FQ.f1 _k45 2 m1 m0)
    ·rcases splitGap53 h.modT (by decide) (1024) with m4|m4
     ·exact FQ.g17 _k64 1 T6 T7 W1 T2 T8 T4 W0 W4 ur hmin erz az m2 u2 m5 m4
     ·rcases step53 p (4064) with m3|m3
      ·rcases splitMultiple53 h.hd (by decide) (128) with m8|m8
       ·exact FQ.g17 _k64 2 T6 T7 W1 T4 T9 W0 W4 T0 ezr erz az m2 u2 m5 m4 m8
       ·exact FQ.g17 _k64 3 T6 T7 W1 T2 T4 T9 W4 T0 av ezr erz m2 u2 m5 m3 m8
      ·rcases step53 T (4100) with m8|m8
       ·rcases splitMultiple53 h.hd (by decide) (128) with u5|u5
        ·exact FQ.g16 _k59 17 T6 T7 W1 T8 T4 T9 W4 un ezr erz m2 u2 m4 m3 u5
        ·exact FQ.g17 _k64 4 T6 T7 W1 T8 T4 W0 W4 ezr erz hz.hw m2 u2 m5 m4 m8 u5
       ·rcases step53 p (4065) with u5|u5
        ·rcases splitMultiple53 h.hd (by decide) (128) with u7|u7
         ·exact FQ.g16 _k59 18 T6 T7 W1 T8 T9 W4 un ue ezr erz m2 u2 m3 m8 u7
         ·exact FQ.g17 _k64 5 T6 T7 W1 T2 T4 T9 W4 T0 av ezr erz m2 u2 m5 u5 u7
        ·rcases splitGap53 h.modT (by decide) (1025) with u7|u7
         ·exact FQ.g17 _k64 6 T6 T7 W1 T2 T8 T4 W4 ezr erz az m2 u2 m5 m8 u5 u7
         ·rcases splitMultiple53 hwke (by decide) (256) with u8|u8
          ·exact FQ.g18 _k66 18 T6 T7 W1 T4 W4 W2 un ue yn ezr erz m2 u2 u5 u7 u8
          ·rcases splitMultiple53 h4 (by decide) (128) with k2|k2
           ·exact FQ.g16 _k59 19 T6 T7 W1 T2 T8 W4 um ezr erz m2 u2 u5 u7 u8 k2
           ·rcases splitGap53 h.modT (by decide) (1032) with k3|k3
            ·exact FQ.g17 _k64 7 T6 T7 W1 T2 T8 T4 W0 W4 ur erz az m2 u2 m5 k2 k3
            ·rcases step53 p (4096) with k5|k5
             ·rcases splitMultiple53 h.hd (by decide) (129) with p0|p0
              ·exact FQ.g17 _k64 8 T6 T7 W1 T2 T4 T9 W0 W4 T0 ezr erz m2 u2 m5 k3 p0
              ·exact FQ.g17 _k64 9 T6 T7 W1 T2 T4 T9 W4 T0 av ezr erz m2 u2 m5 k5 p0
             ·rcases step53 T (4132) with p0|p0
              ·exact FQ.g17 _k64 10 T6 T7 W1 T8 T4 W0 W4 un ezr erz hz.hw m2 u2 m5 k5 p0
              ·rcases step53 p (4097) with p1|p1
               ·rcases splitMultiple53 h.hd (by decide) (129) with p2|p2
                ·exact FQ.g16 _k59 20 T6 T7 W1 T8 T9 W4 un ue ezr erz m2 u2 k5 p0 p2
                ·exact FQ.g17 _k64 11 T6 T7 W1 T2 T4 T9 W4 T0 av ezr erz m2 u2 m5 p1 p2
               ·rcases splitGap53 h.modT (by decide) (1033) with p2|p2
                ·exact FQ.g17 _k64 12 T6 T7 W1 T2 T8 T4 W4 ezr erz az m2 u2 m5 p0 p1 p2
                ·rcases splitMultiple53 hwke (by decide) (258) with p5|p5
                 ·exact FQ.g18 _k66 19 T6 T7 W1 T4 W4 W2 un ue yn ezr erz m2 u2 p1 p2 p5
                 ·rcases splitMultiple53 h4 (by decide) (129) with p7|p7
                  ·exact FQ.g16 _k59 21 T6 T7 W1 T2 T8 W4 um ezr erz m2 u2 p1 p2 p5 p7
                  ·exact FQ.g17 _k64 13 T6 T7 W1 T2 T4 T9 W0 W4 T0 av ur erz m2 u2 m5 p7
   ·rcases h.zeros60 with ⟨m0,m5⟩|⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k45 2 m0 m4)
     ·exact FQ.g17 _k64 14 T6 T7 W1 T2 T4 T9 W4 av ur hmin ezr erz m2 u2 m1 m6
    ·exact FQ.g17 _k64 15 T6 T7 W1 h.q.he.2 T8 W4 W3 O8 un hmin ez ezr m2 u2 m1 m5
    ·exact FQ.g17 _k64 16 T6 T7 W1 T2 T8 T4 T9 W4 W3 ut hmin erz m2 u2 m0 u1
    ·rcases h.zero66 with m4|m4|m4|m4
     ·exact False.elim (FQ.f1 _k45 0 m0 m4)
     ·exact False.elim (FQ.f3 _k47 0 m5 m4)
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k45 0 m0 m3)
      ·exact False.elim (FQ.f3 _k47 0 m5 m3)
      ·exact FQ.g17 _k64 17 T6 T7 W1 T2 T8 W4 W3 ut hmin ezr erz hz.hw m2 u2 m0 m3
      ·exact FQ.g18 _k66 20 T6 T7 W1 T2 T4 W4 W3 O8 W2 ut yn hmin ezr erz m2 u2 u6
      ·exact FQ.g17 _k64 18 T6 T7 W1 T2 T4 W0 W4 ut hmin ezr erz m2 u2 m0 u1 m3
      ·exact FQ.g17 _k64 19 T6 T7 W1 T8 W4 W3 O8 un hmin ezr erz hz.hw m2 u2 m4 m3
      ·exact FQ.g17 _k64 20 T6 T7 W1 T8 W4 W3 O8 un hmin ezr erz hz.hw m2 u2 m4 m3
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u6⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k45 0 m0 m3)
      ·exact False.elim (FQ.f3 _k47 0 m5 m3)
      ·exact FQ.g17 _k64 21 T6 T7 W1 T8 T4 W4 O8 un hmin ezr erz m2 u2 u1 m4 m3
      ·exact FQ.g17 _k64 22 T6 T7 W1 T8 T4 W4 O8 un hmin ezr erz hz.hw m2 u2 m4 u6
      ·exact FQ.g17 _k64 23 T6 T7 W1 T2 T8 T4 W4 O8 un hmin ezr erz m2 u2 u1 m3
      ·exact FQ.g17 _k64 24 T6 T7 W1 T8 T4 W4 O8 un hmin ezr erz hz.hw m2 u2 m4 m3
      ·exact FQ.g17 _k64 25 T6 T7 W1 T8 T4 T9 W4 ut hmin erz hz.hw m2 u2 m0 m4 m3
    ·exact FQ.g18 _k66 21 T6 T7 W1 T4 W4 W2 re ut ue yn hmin erz m2 u2 m0 u3 u1
    ·rcases h.zero67 with m4|m4|m4|⟨m4,m6⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k45 0 m0 m4)
     ·exact False.elim (FQ.f3 _k47 0 m5 m4)
     ·exact FQ.g17 _k64 26 T6 T7 W1 T2 T8 T4 T9 W4 W3 ut hmin erz m2 u2 m0 m4
     ·exact FQ.g17 _k64 27 T6 T7 W1 T8 T4 W4 W3 O8 un hmin ezr erz hz.hw m2 u2 m6
     ·exact FQ.g17 _k64 28 T6 T7 W1 T2 T8 T4 T9 W4 ut hmin erz m2 u2 m0 u1 m4
     ·exact FQ.g17 _k64 29 T6 T7 W1 T8 T4 T9 W4 W3 ut ue hmin erz m2 u2 m0 m4
     ·exact FQ.g17 _k64 30 T6 T7 W1 T8 T4 T9 W4 W3 ut hmin erz hz.hw m2 u2 m0 m4
    ·rcases h.zero67 with m4|m4|m4|⟨m4,m6⟩|m4|m4|m4
     ·exact False.elim (FQ.f1 _k45 0 m0 m4)
     ·exact False.elim (FQ.f3 _k47 0 m5 m4)
     ·exact FQ.g17 _k64 26 T6 T7 W1 T2 T8 T4 T9 W4 W3 ut hmin erz m2 u2 m0 m4
     ·exact FQ.g17 _k64 27 T6 T7 W1 T8 T4 W4 W3 O8 un hmin ezr erz hz.hw m2 u2 m6
     ·exact FQ.g17 _k64 31 T6 T7 W1 T2 T8 T4 T9 W4 ut hmin erz m2 u2 m0 u1 m4
     ·exact FQ.g17 _k64 29 T6 T7 W1 T8 T4 T9 W4 W3 ut ue hmin erz m2 u2 m0 m4
     ·exact FQ.g17 _k64 30 T6 T7 W1 T8 T4 T9 W4 W3 ut hmin erz hz.hw m2 u2 m0 m4
  ·rcases h.noGPay with m1|⟨m1,m9⟩|m1
   ·exact False.elim (FQ.f9 _k53 6 T2 T4 h.q.hv.2 h.b0 h.so hmin az hz.hw m2 m1)
   ·exact FQ.g17 _k65 0 T6 T7 W1 T2 T4 T9 W0 W4 T0 hmin ez ezr erz m2 u2 m9
   ·exact FQ.g17 _k65 1 T6 T7 W1 T2 T4 T9 W4 O8 av hmin ez ezr erz m2 u2 m1
  ·exact FQ.g17 _k65 2 T6 T7 W1 T2 T4 T9 W0 W4 T0 rb hmin ez ezr erz m2 u2
  ·exact FQ.g16 _k59 22 T6 T7 W1 T8 W4 h.pay.pos ut uv uk hmin ez kz kwz m2 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m2,u2⟩|⟨m2,u2⟩|⟨m2,u2,k6⟩|⟨m2,u2,k6⟩|⟨m2,u2⟩
  ·rcases hf with m1|m1
   ·by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,u2,m1,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,m2,neg,aa]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,u2,m1,h.q.hK,h.q.ha,h.q.hv.1,h.q.he.1,h.q.hr,h.bi,h.q.hs,h.pay.floor,hw,un,um,ur,ue,ut,gr,re,her,ef,lf,rb,m2,neg]
   ·exact FQ.g18 _k66 22 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg m2 u2 m1
  ·rcases hf with m1|m1
   ·exact FQ.g17 _k65 3 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hmin hg m2 u2 m1
   ·exact FQ.g18 _k66 23 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg m2 u2 m1
  ·exact FQ.g17 _k65 4 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hmin gr her m2 k6
  ·exact FQ.g18 _k66 24 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm hmin gr her hw m2 k6
  ·exact FQ.g18 _k66 25 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor uv av cm hmin gr her hw m2 u2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T1:=h.pay.pos;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T6:=h.q.hc;have T8:=h.q.hi;have W4:=h.cz;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m7|m7
  ·specialize eqn m7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k70 4 T6 T3 T8 T4 h.q.ha W6 W7 W4 T1 O8 av hmin hg hs hX lmu wax0 wax1 m1
    ·exact FQ.g18 _k66 26 T6 T3 T8 h.q.hv.2 W6 W7 W4 T1 ut uv hmin hg hs lmu xmu wax0 wax1 m1
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k70 5 T6 T3 T8 T4 h.q.ha W6 W7 W4 T1 O8 av hmin hg hs xmu wax0 wax1 wax3 m1
    ·exact FQ.g18 _k66 27 T6 T3 T8 W6 W7 W4 T1 ut uv hmin hg ie hs xmu wax0 wax1 wax3 m1
   ·rcases nu with m1|m1
    ·exact FQ.g19 _k70 6 T6 T3 T8 T4 h.q.ha W6 W7 W4 T1 O8 av hmin hg hs wax0 wax1 wax2 wax3 m1
    ·exact FQ.g18 _k66 28 T6 T3 T8 h.q.hv.2 W6 W7 W4 T1 ut uv hmin hg hs lmu xmu wax0 wax3 m1
   ·rcases h.vCases with m1|⟨m1,m9,u4,u0,k7,G5⟩
    ·rcases step53 w (0) with m0|m0
     ·exact FQ.g17 _k65 5 T6 T8 W4 T1 O8 un uk ue hmin hk m7 wax0 wax1 wax2 m1 m0
     ·rcases h.uCases with m4|⟨m4,m6,u9,k8,p9⟩
      ·rcases step53 i (0) with m3|m3
       ·exact FQ.g17 _k65 6 T6 T3 T4 W6 W7 W4 T1 O8 hmin hs m7 wax0 wax1 wax2 m0 m4 m3
       ·exact FQ.g17 _k65 7 T6 T3 W6 W7 W4 T1 O8 re hmin hs m7 wax0 wax1 wax2 m1 m4 m3
      ·exact FQ.g17 _k65 8 T6 T3 T8 W4 T1 uk ur hmin hk m7 wax0 wax1 wax2 m1 m4 m6
    ·have vr:=hv m1
     rcases splitGap53 h.q.hp (by decide) (0) with m0|m0
     ·exact False.elim (FQ.f2 _k46 0 T3 vr m0)
     ·exact FQ.g17 _k65 9 T6 T3 T8 W6 W7 W4 T1 O8 hmin hs m7 wax0 wax1 wax2 m1 G5 m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m1|m1
   ·exact FQ.g19 _k70 7 T3 T8 T4 h.q.ha W6 W7 W4 T1 O8 av cm hmin hk hX lmu xmu m7 y m1
   ·exact FQ.g18 _k66 29 T3 T8 W6 W7 W4 T1 ut uv ue cm hmin hk rv lmu xmu m7 y m1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have O8:=h.pay.pole.1;have T0:=h.pay.floor;have T1:=h.pay.pos;have T2:=h.q.he.1;have T3:=h.q.he.2;have T4:=h.q.hv.1;have T5:=h.q.hv.2;have T6:=h.q.hc;have T7:=h.q.hL;have T8:=h.q.hi;have W0:=h.q.ha;have W1:=h.q.hX;have W4:=h.cz;have W6:=h.b0;have W7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m7|⟨m7,k0⟩|⟨m7,k0⟩|⟨m7,k0⟩
  ·specialize one m7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f9 _k53 7 T4 T5 W0 W6 W7 hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 _k53 8 T4 T5 W0 W6 W7 hmin hg hw high.eq wax0)
   ·exact FQ.g18 _k66 30 T6 W1 T3 T4 W6 W7 W4 T1 ut av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases h.uCases with m1|⟨m1,m9,u4,u0,k7⟩
    ·rcases splitMultiple53 hgre (by decide) (-716) with m0|m0
     ·rcases splitMultiple53 hkpe (by decide) (282) with m4|m4
      ·exact FQ.g18 _k66 31 T6 T7 W1 T8 W0 W6 W4 T1 O8 hmin hg la high.eq wax0 wax1 m1 m0 m4
      ·rcases splitMultiple53 htri (by decide) (718) with m3|m3
       ·exact False.elim (FQ.f10 _k54 0 T3 T4 T5 W0 W6 W7 hg high.eq wax0 m4 m3)
       ·rcases splitMultiple53 h.hd (by decide) (128) with m8|m8
        ·exact FQ.g17 _k65 10 T6 T7 W1 T3 T8 W6 W7 W4 T1 O8 un uv m7 wax0 wax1 m3 m8
        ·rcases splitMultiple53 hgap (by decide) (103) with u5|u5
         ·exact FQ.g18 _k67 0 T6 T7 W1 T3 T8 W6 W7 W4 T1 O8 un uv hg high.eq wax0 wax1 m8 u5
         ·rcases splitMultiple53 hkpe (by decide) (285) with u7|u7
          ·rcases step53 i (0) with u8|u8
           ·exact False.elim (FQ.f10 _k54 1 T3 T4 W0 W6 hg la high.eq wax0 u5 u7 u8)
           ·exact FQ.g19 _k70 8 T6 T7 W1 T3 T5 W6 W4 T1 O8 yn ya hg la high.eq wax0 wax1 m1 m8 u8
          ·rcases splitMultiple53 htri (by decide) (726) with u8|u8
           ·exact False.elim (FQ.f10 _k54 2 T3 T4 T5 W0 W6 W7 hg high.eq wax0 u7 u8)
           ·rcases splitGap53 h.q.hp (by decide) (934) with k2|k2
            ·exact FQ.g18 _k67 1 T6 T7 W1 T3 T8 W6 W4 T1 O8 av hg la wax0 wax1 m1 u5 u8 k2
            ·rcases splitMultiple53 hkpe (by decide) (286) with k3|k3
             ·exact FQ.g18 _k67 2 T6 T7 W1 T4 W6 W4 T1 O8 av hg la high.eq wax0 wax1 m1 u8 k2 k3
             ·rcases splitMultiple53 hgap (by decide) (104) with k5|k5
              ·exact FQ.g18 _k67 3 T6 T7 W1 T3 T8 W6 W4 T1 O8 av hg la high.eq wax0 wax1 m1 k3 k5
              ·rcases splitMultiple53 hwke (by decide) (1725) with p0|p0
               ·rcases splitMultiple53 htri (by decide) (731) with p1|p1
                ·exact FQ.g18 _k67 4 T6 T7 W1 T3 T4 W0 W6 W4 T1 O8 hg la high.eq wax0 wax1 m1 k5 p1
                ·exact False.elim (FQ.f7 _k51 2 T3 high.eq m7 wax0 k5 p0 p1)
               ·rcases splitMultiple53 hkpe (by decide) (288) with p1|p1
                ·exact FQ.g18 _k67 5 T6 T7 W1 T3 T4 W0 W6 W4 T1 O8 hg la high.eq wax0 wax1 m1 p0 p1
                ·rcases splitGap53 h.q.hp (by decide) (943) with p2|p2
                 ·exact FQ.g18 _k67 6 T6 T7 W1 T3 T8 W6 W4 T1 O8 av hg la high.eq wax0 wax1 m1 p1 p2
                 ·rcases splitMultiple53 h4 (by decide) (393) with p5|p5
                  ·exact False.elim (FQ.f7 _k51 3 high.eq m7 wax0 k5 p2 p5)
                  ·rcases splitMultiple53 hgap (by decide) (105) with p7|p7
                   ·exact FQ.g18 _k67 7 T6 T7 W1 T3 T8 W6 W4 T1 O8 av hg la high.eq wax0 wax1 m1 p5 p7
                   ·exact FQ.g18 _k67 8 T6 T7 W1 T3 T8 W0 W6 W4 T1 O8 av hg la high.eq wax0 wax1 m1 p7
     ·rcases step53 i (0) with m4|m4
      ·exact False.elim (FQ.f10 _k54 3 T3 T4 W0 W6 hmin hg la high.eq wax0 m0 m4)
      ·exact FQ.g18 _k67 9 T6 T7 W1 T3 T5 W0 W6 W7 W4 T1 O8 hmin hg high.eq wax0 wax1 m1 m4
    ·exact FQ.g18 _k67 10 T6 T7 W1 T3 T8 W6 W7 W4 T1 um uv hmin hg high.eq wax0 wax1 m9 u4
   ·exact FQ.g18 _k67 11 T6 T3 T8 T4 W6 W7 W4 T1 ut av hmin hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with m1|⟨m1,m9,u4,u0,k7⟩
    ·rcases splitMultiple53 hkpe (by decide) (333) with m0|m0
     ·exact FQ.g18 _k67 12 T6 T7 T3 T4 W0 W6 W7 W4 T1 O8 hmin hg high.eq wax0 wax1 wax2 m1 m0
     ·rcases splitMultiple53 htri (by decide) (102) with m4|m4
      ·exact FQ.g18 _k67 13 T6 T7 T3 T4 W0 W6 W4 T1 O8 hg la high.eq wax0 wax1 wax2 m1 m0 m4
      ·exact FQ.g18 _k67 14 T6 T7 T3 T8 W0 W6 W4 T1 O8 av hg la high.eq wax0 wax1 wax2 m1 m4
    ·exact FQ.g18 _k67 15 T6 T7 T3 T8 W6 W7 W4 T1 um uv hmin hg high.eq wax0 wax1 wax2 m9 u4
   ·rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
    ·rcases h.cash67 with m0|⟨m0,m5⟩
     ·exact False.elim (FQ.f1 _k45 2 m1 m0)
     ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
      ·rcases step53 r (1365) with m3|m3
       ·rcases splitGap53 h.modT (by decide) (686) with m8|m8
        ·exact FQ.g18 _k67 16 T6 W1 T3 T4 W0 W4 av hmin hg lm high.w2 wax0 wax1 wax2 m5 m3 m8
        ·exact FQ.g18 _k67 17 T6 W1 T3 T4 T5 W4 T0 av hmin lm high.w2 m7 wax0 wax1 wax2 m3 m8
       ·rcases splitMultiple53 hkpe (by decide) (427) with m8|m8
        ·exact FQ.g18 _k67 18 T6 W1 W0 W4 T0 av lm high.eq high.w2 m7 wax0 wax1 wax2 m5 m4 m3 m8
        ·rcases splitMultiple53 hgap (by decide) (342) with u5|u5
         ·exact FQ.g18 _k67 19 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 m8 u5
         ·rcases splitGap53 h.modT (by decide) (686) with u7|u7
          ·exact FQ.g18 _k67 20 T6 W1 T3 T8 W0 W4 av lm high.eq m7 wax0 wax1 wax2 m5 m4 u5 u7
          ·rcases splitMultiple53 hwke (by decide) (2227) with u8|u8
           ·rcases splitMultiple53 htri (by decide) (-1) with k2|k2
            ·rcases splitMultiple53 hwke (by decide) (2224) with k3|k3
             ·exact False.elim (FQ.f9 _k53 9 T3 T4 T5 W0 lm high.eq m7 wax0 u5 k3)
             ·rcases splitMultiple53 hkpe (by decide) (428) with k5|k5
              ·exact False.elim (FQ.f9 _k53 10 T4 W0 ie lm high.eq m7 wax0 u5 k3 k5)
              ·exact False.elim (FQ.f7 _k51 4 T3 hg high.eq wax0 u8 k2 k5)
            ·rcases h.uCases with k3|⟨k3,Y6,Y0,Y7,Y8⟩
             ·exact FQ.g18 _k67 21 T6 W1 T3 W4 T0 lm high.eq m7 wax0 wax1 wax2 m5 m4 u7 u8 k2 k3
             ·exact False.elim (FQ.f9 _k53 11 T3 T4 T5 lm high.w5 m7 wax0 u5 u8 Y0)
           ·rcases splitMultiple53 h4 (by decide) (771) with k2|k2
            ·exact False.elim (FQ.f7 _k51 5 high.eq m7 wax0 u5 u8 k2)
            ·rcases splitMultiple53 hkpe (by decide) (429) with k3|k3
             ·exact FQ.g18 _k67 22 T6 W1 T4 W0 W4 T0 av lm high.eq high.w2 m7 wax0 wax1 wax2 m5 k2 k3
             ·rcases splitGap53 h.modT (by decide) (688) with k5|k5
              ·exact FQ.g18 _k67 23 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 k3 k5
              ·rcases splitMultiple53 h4 (by decide) (773) with p0|p0
               ·rcases h.uCases with p1|⟨p1,Y9,Y1,O0,O1⟩
                ·rcases splitMultiple53 htri (by decide) (-1) with p2|p2
                 ·exact False.elim (FQ.f7 _k51 6 T3 hg high.eq wax0 k3 p0 p2)
                 ·exact FQ.g18 _k67 24 T6 W1 T3 W4 T0 lm high.eq m7 wax0 wax1 wax2 m5 m4 k5 p0 p1 p2
                ·exact FQ.g18 _k67 25 T6 W1 T3 W4 T0 um lm high.eq m7 wax0 wax1 wax2 m5 m4 k5 p0 Y1
               ·rcases splitMultiple53 hrp (by decide) (-345) with p1|p1
                ·rcases splitMultiple53 hkpe (by decide) (431) with p2|p2
                 ·rcases step53 i (0) with p5|p5
                  ·exact False.elim (FQ.f8 _k52 10 T2 W0 lm high.eq m7 wax0 p1 p2 p5)
                  ·rcases splitMultiple53 hwke (by decide) (2237) with p7|p7
                   ·exact False.elim (FQ.f9 _k53 12 T3 T4 T5 W0 lm m7 wax0 p1 p7)
                   ·rcases splitMultiple53 h.hd (by decide) (129) with p8|p8
                    ·exact False.elim (FQ.f6 _k50 9 m7 wax0 p1 p7 p8)
                    ·exact False.elim (FQ.f9 _k53 13 T2 T4 W0 ie lm high.w5 m7 wax0 p2 p8)
                 ·rcases splitMultiple53 hgap (by decide) (345) with p5|p5
                  ·exact FQ.g18 _k67 26 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 p2 p5
                  ·rcases splitMultiple53 hkpe (by decide) (432) with p7|p7
                   ·rcases splitGap53 h.modT (by decide) (694) with p8|p8
                    ·exact FQ.g18 _k67 27 T6 W1 T3 W0 W4 av lm high.eq m7 wax0 wax1 wax2 m5 m4 p5 p7 p8
                    ·exact FQ.g18 _k67 28 T6 W1 T3 T4 T5 W4 T0 av lm high.eq high.w2 m7 wax0 wax1 wax2 p7 p8
                   ·rcases splitMultiple53 hgap (by decide) (346) with p8|p8
                    ·exact FQ.g18 _k67 29 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 p7 p8
                    ·rcases splitGap53 h.modT (by decide) (694) with F7|F7
                     ·exact FQ.g18 _k67 30 T6 W1 T3 T8 W0 W4 av lm high.eq m7 wax0 wax1 wax2 m5 m4 p8 F7
                     ·rcases splitMultiple53 hwke (by decide) (2253) with Q7|Q7
                      ·rcases splitMultiple53 htri (by decide) (-1) with Q8|Q8
                       ·rcases splitMultiple53 hwke (by decide) (2250) with n2|n2
                        ·exact False.elim (FQ.f9 _k53 14 T3 T4 T5 W0 lm high.eq m7 wax0 p8 n2)
                        ·rcases splitMultiple53 hkpe (by decide) (433) with n4|n4
                         ·exact False.elim (FQ.f9 _k53 15 T4 W0 ie lm high.eq m7 wax0 p8 n2 n4)
                         ·exact False.elim (FQ.f7 _k51 7 T3 hg high.eq wax0 Q7 Q8 n4)
                       ·rcases h.uCases with n2|⟨n2,O2,Y2,O3,O4⟩
                        ·exact FQ.g18 _k67 31 T6 W1 T3 W4 T0 lm high.eq m7 wax0 wax1 wax2 m5 m4 F7 Q7 Q8 n2
                        ·exact False.elim (FQ.f9 _k53 16 T3 T4 T5 lm high.w5 m7 wax0 p8 Q7 Y2)
                      ·rcases splitMultiple53 h4 (by decide) (780) with Q8|Q8
                       ·exact False.elim (FQ.f7 _k51 8 high.eq m7 wax0 p8 Q7 Q8)
                       ·rcases splitMultiple53 hkpe (by decide) (434) with n2|n2
                        ·exact FQ.g18 _k68 0 T6 W1 T4 W0 W4 T0 av lm high.eq high.w2 m7 wax0 wax1 wax2 m5 Q8 n2
                        ·rcases splitGap53 h.modT (by decide) (696) with n4|n4
                         ·exact FQ.g18 _k68 1 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 n2 n4
                         ·rcases splitMultiple53 h4 (by decide) (782) with F1|F1
                          ·rcases h.uCases with n7|⟨n7,O5,Y3,O6,O7⟩
                           ·rcases splitMultiple53 hgre (by decide) (1) with n8|n8
                            ·exact FQ.g18 _k68 2 T6 W1 T3 W4 T0 lm high.eq m7 wax0 wax1 wax2 m5 m4 n4 F1 n7 n8
                            ·exact False.elim (FQ.f7 _k51 9 T3 hg high.eq wax0 n2 F1 n8)
                           ·exact FQ.g18 _k68 3 T6 W1 T3 W4 T0 um lm high.eq m7 wax0 wax1 wax2 m5 m4 n4 F1 Y3
                          ·rcases splitMultiple53 hrp (by decide) (-349) with n7|n7
                           ·rcases splitMultiple53 hkpe (by decide) (436) with n8|n8
                            ·rcases step53 i (0) with n5|n5
                             ·exact False.elim (FQ.f8 _k52 11 T2 W0 lm high.eq m7 wax0 n7 n8 n5)
                             ·rcases splitMultiple53 hwke (by decide) (2263) with n9|n9
                              ·exact False.elim (FQ.f9 _k53 17 T3 T4 T5 W0 lm m7 wax0 n7 n9)
                              ·rcases splitMultiple53 h.hd (by decide) (130) with n0|n0
                               ·exact False.elim (FQ.f6 _k50 10 m7 wax0 n7 n9 n0)
                               ·exact False.elim (FQ.f9 _k53 18 T4 W0 ie lm high.w5 m7 wax0 n8 n5 n0)
                            ·rcases splitMultiple53 hrp (by decide) (-350) with n5|n5
                             ·rcases splitMultiple53 hkpe (by decide) (437) with n9|n9
                              ·rcases splitGap53 h.modT (by decide) (702) with n0|n0
                               ·exact FQ.g18 _k68 4 T6 W1 T3 T4 W0 W4 av high.eq high.w2 m7 wax0 wax1 wax2 m5 n5 n9 n0
                               ·exact FQ.g18 _k68 5 T6 W1 T3 T4 T5 W4 T0 av high.eq high.w2 m7 wax0 wax1 wax2 n5 n9 n0
                              ·rcases splitMultiple53 hgap (by decide) (350) with n0|n0
                               ·exact FQ.g18 _k68 6 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 n9 n0
                               ·rcases splitMultiple53 hwke (by decide) (2278) with F2|F2
                                ·rcases splitMultiple53 htri (by decide) (-1) with n3|n3
                                 ·rcases splitMultiple53 hwke (by decide) (2276) with Q0|Q0
                                  ·exact False.elim (FQ.f9 _k53 19 T3 T4 T5 W0 lm high.eq m7 wax0 n0 Q0)
                                  ·rcases splitMultiple53 hkpe (by decide) (438) with Q1|Q1
                                   ·exact False.elim (FQ.f9 _k53 20 T4 W0 ie lm high.eq m7 wax0 n0 Q0 Q1)
                                   ·exact False.elim (FQ.f7 _k51 10 T3 hg high.eq wax0 F2 n3 Q1)
                                 ·exact False.elim (FQ.f7 _k51 11 T3 high.eq m7 wax0 n0 F2 n3)
                                ·rcases splitMultiple53 htri (by decide) (-1) with n3|n3
                                 ·rcases splitMultiple53 hgap (by decide) (351) with Q0|Q0
                                  ·exact False.elim (FQ.f9 _k53 21 T4 W0 hg ie lm high.eq wax0 F2 n3 Q0)
                                  ·rcases splitMultiple53 hkpe (by decide) (439) with Q1|Q1
                                   ·exact False.elim (FQ.f9 _k53 22 T4 T5 W0 ie lm high.eq m7 wax0 Q0 Q1)
                                   ·rcases splitMultiple53 hrp (by decide) (-353) with F5|F5
                                    ·rcases splitMultiple53 hwke (by decide) (2289) with F6|F6
                                     ·exact False.elim (FQ.f9 _k53 23 T3 T4 T5 W0 lm m7 wax0 F5 F6)
                                     ·rcases splitMultiple53 h.hd (by decide) (132) with F8|F8
                                      ·exact False.elim (FQ.f6 _k50 11 m7 wax0 F5 F6 F8)
                                      ·rcases splitMultiple53 hgap (by decide) (355) with F9|F9
                                       ·exact False.elim (FQ.f8 _k52 12 T4 W0 hg ie lm high.eq n3 F8 F9)
                                       ·exact FQ.g18 _k68 7 T6 W1 T3 W0 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 n3 F9
                                    ·exact False.elim (FQ.f7 _k51 12 T3 hg high.eq wax0 n3 Q1 F5)
                                 ·exact FQ.g18 _k68 8 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 F2 n3
                             ·exact FQ.g18 _k68 9 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 n8 n5
                           ·exact FQ.g18 _k68 10 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 F1 n7
                ·exact FQ.g18 _k68 11 T6 W1 T3 T8 W4 T0 av lm high.eq m7 wax0 wax1 wax2 m5 m4 p0 p1
      ·exact False.elim (FQ.f1 _k45 2 m1 p9)
    ·rcases step53 p (6773) with m0|m0
     ·exact FQ.g18 _k68 12 T6 W1 T4 T5 W4 ut hmin high.eq m7 wax0 wax1 wax2 m1 m9 u4 u0 m0
     ·rcases splitMultiple53 h.hd (by decide) (128) with m4|m4
      ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
       ·rcases splitMultiple53 hgre (by decide) (1) with m8|m8
        ·exact FQ.g18 _k68 13 T6 W1 W0 W4 ut hmin lm high.eq m7 wax0 wax1 wax2 m1 u4 u0 m3 m8
        ·exact FQ.g18 _k68 14 T6 W1 T3 W0 W4 ut high.eq m7 wax0 wax1 wax2 m1 u4 m0 m4 m3 m8
       ·exact FQ.g18 _k68 15 T6 W1 T3 T8 W4 O8 hmin high.eq high.w2 m7 wax0 wax1 wax2 u0 m3 u6 Q6
      ·exact FQ.g18 _k68 16 T6 W1 T3 T4 W0 W4 ut high.eq high.w2 m7 wax0 wax1 wax2 m1 u4 u0 m4
    ·rcases h.vCases with m0|⟨m0,m5,u3,u1,p4,p3⟩
     ·rcases step53 r (1365) with m4|m4
      ·exact False.elim (FQ.f7 _k51 13 T3 W0 hmin hg lm m9 m0 m4)
      ·rcases splitMultiple53 hkpe (by decide) (427) with m3|m3
       ·exact False.elim (FQ.f9 _k53 24 T8 W0 lm high.eq high.w2 m7 wax0 m9 m4 m3)
       ·rcases splitMultiple53 hgap (by decide) (342) with m8|m8
        ·exact FQ.g18 _k68 17 T6 W1 T3 T8 W4 ut lm high.eq m7 wax0 wax1 wax2 m1 u0 m0 m3 m8
        ·rcases splitMultiple53 hwke (by decide) (2226) with u5|u5
         ·rcases splitMultiple53 htri (by decide) (-1) with u7|u7
          ·exact False.elim (FQ.f6 _k50 12 T3 W0 lm m9 m0 u7)
          ·exact False.elim (FQ.f7 _k51 14 T3 high.eq m7 wax0 m8 u5 u7)
         ·rcases splitMultiple53 hgre (by decide) (1) with u7|u7
          ·exact FQ.g18 _k68 18 T6 W1 T3 T8 W4 ut lm high.eq m7 wax0 wax1 wax2 m1 u0 m0 u5 u7
          ·exact False.elim (FQ.f7 _k51 15 T3 W0 lm high.eq high.w2 m9 u7)
     ·exact False.elim (FQ.f6 _k50 3 T3 T8 high.w2 u4 m0 m5)
    ·exact FQ.g18 _k68 19 T6 W1 T3 T4 W4 ut hmin ie lm high.eq m7 wax0 wax1 wax2 m1 m9 u0
    ·exact FQ.g18 _k68 20 T6 W1 T4 T5 W4 ut hmin ie lm high.eq m7 wax0 wax1 wax2 m1 m9 u0
   ·rcases se m7 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨m1,m9⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0⟩|⟨m1,m9,u4,u0,k7⟩|⟨m1,m9,u4,u0,k7⟩
     ·rcases h.cash67 with m0|⟨m0,m5⟩
      ·exact False.elim (FQ.f1 _k45 2 m1 m0)
      ·exact FQ.g18 _k68 21 T6 T7 W1 T3 T8 W4 T0 uv av hmin lm high.eq high.w2 m7 wax0 y7 m5
     ·exact FQ.g18 _k68 22 T6 T7 W1 T3 T4 W0 W4 ut hmin high.eq high.w2 m7 wax0 y7 m1 u4 u0
     ·exact FQ.g18 _k68 23 T6 T7 W1 T3 T8 W4 ut uv hmin high.eq high.w2 high.w5 m7 wax0 y7 m1 u0
     ·exact FQ.g18 _k68 24 T6 T7 W1 T4 T5 W4 ut hmin ie lm high.eq m7 wax0 y7 m1 m9 u0
     ·exact FQ.g18 _k68 25 T6 T7 W1 T3 T4 W4 ut hmin ie lm high.eq m7 wax0 y7 m1 m9 u0
    ·exact FQ.g18 _k68 26 T6 T7 W1 T3 W4 T0 ut uv av hmin ie lm high.eq high.w2 m7 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m7 with m1|⟨m1,m9⟩|m1
   ·exact FQ.g18 _k68 27 T7 W1 T3 T8 T4 W6 W7 W4 T1 ut av hmin la high.eq m7 k0 y m1
   ·exact FQ.g18 _k68 28 W1 T3 T8 T4 W6 W7 W4 T1 ut av hmin la high.eq m7 k0 y m1 m9
   ·rcases h.mains60 high with ⟨m0,m5⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1⟩|⟨m0,m5,u3,u1,p4⟩|⟨m0,m5,u3,u1,p4⟩
    ·rcases h.cash67 with m4|⟨m4,m6⟩
     ·exact False.elim (FQ.f1 _k45 2 m0 m4)
     ·rcases h.vCases with m3|⟨m3,u6,k1,k4,F4,Q6⟩
      ·exact FQ.g18 _k68 29 T7 W1 T3 T8 W0 W4 T0 av hmin lm high.eq m7 k0 y m1 m6 m3
      ·exact False.elim (FQ.f1 _k45 2 m0 F4)
    ·rcases splitMultiple53 hkpe (by decide) (725) with m4|m4
     ·exact False.elim (FQ.f7 _k51 16 T2 W0 hmin high.eq m7 m1 m5 m4)
     ·rcases splitMultiple53 hgap (by decide) (683) with m3|m3
      ·exact FQ.g18 _k68 30 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 m4 m3
      ·rcases splitMultiple53 hkpe (by decide) (726) with m8|m8
       ·exact False.elim (FQ.f7 _k51 17 T3 W0 high.eq m7 m1 m5 m3 m8)
       ·rcases splitMultiple53 hrp (by decide) (-685) with u5|u5
        ·rcases splitMultiple53 hkpe (by decide) (727) with u7|u7
         ·exact False.elim (FQ.f9 _k53 25 T3 T4 T5 W0 lm m7 m1 m5 u5 u7)
         ·rcases splitMultiple53 hgap (by decide) (685) with u8|u8
          ·exact FQ.g18 _k68 31 T7 W1 T3 W4 ut av high.w2 m7 k0 y m1 m0 u3 u1 u5 u7 u8
          ·rcases splitMultiple53 hkpe (by decide) (728) with k2|k2
           ·exact False.elim (FQ.f7 _k51 18 T3 W0 high.eq m7 m1 m5 u8 k2)
           ·rcases splitMultiple53 hgap (by decide) (686) with k3|k3
            ·exact FQ.g18 _k69 0 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 k2 k3
            ·rcases splitMultiple53 hkpe (by decide) (729) with k5|k5
             ·exact False.elim (FQ.f7 _k51 19 T3 W0 high.eq m7 m1 m5 k3 k5)
             ·rcases splitMultiple53 hrp (by decide) (-688) with p0|p0
              ·rcases splitMultiple53 hkpe (by decide) (730) with p1|p1
               ·exact False.elim (FQ.f9 _k53 26 T3 T4 T5 W0 lm m7 m1 m5 p0 p1)
               ·rcases splitMultiple53 hgap (by decide) (688) with p2|p2
                ·exact FQ.g18 _k69 1 T7 W1 T3 W4 ut av high.w2 m7 k0 y m1 m0 u3 u1 p0 p1 p2
                ·rcases splitMultiple53 hkpe (by decide) (731) with p5|p5
                 ·exact False.elim (FQ.f7 _k51 20 T3 W0 high.eq m7 m1 m5 p2 p5)
                 ·rcases splitGap53 h.q.hp (by decide) (1376) with p7|p7
                  ·exact FQ.g18 _k69 2 T7 W1 T3 T4 W0 W4 ut high.eq high.w2 m7 k0 y m0 u1 p2 p5 p7
                  ·rcases splitMultiple53 hgap (by decide) (689) with p8|p8
                   ·exact FQ.g18 _k69 3 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 p7 p8
                   ·rcases splitMultiple53 hwke (by decide) (4221) with F7|F7
                    ·exact False.elim (FQ.f7 _k51 21 T3 W0 high.eq m7 m1 m5 p8 F7)
                    ·rcases step53 G (4136) with Q7|Q7
                     ·exact FQ.g18 _k69 4 T7 W1 T3 W0 W4 ut high.eq high.w2 m7 k0 y m0 u3 u1 p8 F7 Q7
                     ·rcases splitMultiple53 hwke (by decide) (4222) with Q8|Q8
                      ·exact False.elim (FQ.f9 _k53 27 T3 T4 T5 W0 lm m7 m1 Q7 Q8)
                      ·rcases splitGap53 h.q.hp (by decide) (1378) with n2|n2
                       ·exact False.elim (FQ.f6 _k50 13 T3 T4 T5 W0 lm Q7 n2)
                       ·rcases splitMultiple53 hgap (by decide) (690) with n4|n4
                        ·exact FQ.g18 _k69 5 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 n2 n4
                        ·rcases splitMultiple53 hwke (by decide) (4227) with F1|F1
                         ·exact False.elim (FQ.f7 _k51 22 T3 W0 high.eq m7 m1 m5 n4 F1)
                         ·rcases step53 k (2933) with n7|n7
                          ·exact False.elim (FQ.f7 _k51 23 T3 W0 high.eq m7 m1 m5 F1 n7)
                          ·rcases splitGap53 h.q.hp (by decide) (1380) with n8|n8
                           ·exact FQ.g18 _k69 6 T7 W1 T3 T4 W0 W4 ut lm high.w2 m7 k0 y m0 u1 n4 n7 n8
                           ·rcases splitMultiple53 hgap (by decide) (691) with n5|n5
                            ·exact FQ.g18 _k69 7 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 n8 n5
                            ·rcases step53 k (2937) with n9|n9
                             ·exact False.elim (FQ.f7 _k51 24 T3 W0 high.eq m7 m1 m5 n5 n9)
                             ·rcases splitMultiple53 hwke (by decide) (4234) with n0|n0
                              ·exact FQ.g18 _k69 8 T7 W1 T3 W0 W4 ut high.eq high.w2 m7 k0 y m0 u3 u1 n5 n9 n0
                              ·rcases splitGap53 h.q.hp (by decide) (1382) with F2|F2
                               ·exact FQ.g18 _k69 9 T7 W1 T3 T4 T5 W0 W4 ut lm high.w2 m7 k0 y m0 u1 n0 F2
                               ·rcases splitMultiple53 hgap (by decide) (692) with n3|n3
                                ·exact FQ.g18 _k69 10 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 F2 n3
                                ·rcases step53 p (3408) with Q0|Q0
                                 ·exact False.elim (FQ.f10 _k54 4 T3 T4 T5 high.eq m7 m1 m5 u1 n3 Q0)
                                 ·rcases splitMultiple53 hwke (by decide) (4240) with Q1|Q1
                                  ·exact FQ.g18 _k69 11 T7 W1 T3 W4 O8 un av high.eq high.w2 m7 k0 y m1 u3 u1 Q0 Q1
                                  ·rcases splitGap53 h.q.hp (by decide) (1384) with F5|F5
                                   ·exact FQ.g18 _k69 12 T7 W1 T3 T4 T5 W0 W4 ut lm high.w2 m7 k0 y m0 u1 Q1 F5
                                   ·rcases splitMultiple53 hgap (by decide) (693) with F6|F6
                                    ·exact FQ.g18 _k69 13 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 F5 F6
                                    ·rcases step53 p (3413) with F8|F8
                                     ·exact False.elim (FQ.f10 _k54 5 T3 T4 T5 high.eq m7 m1 m5 u1 F6 F8)
                                     ·rcases splitMultiple53 hwke (by decide) (4246) with F9|F9
                                      ·exact FQ.g18 _k69 14 T7 W1 T3 W0 W4 ut high.eq high.w2 m7 k0 y m1 m0 u3 F6 F8 F9
                                      ·exact FQ.g18 _k69 15 T7 W1 T3 T4 W0 W4 ut high.eq high.w2 m7 k0 y m1 m0 u3 u1 F9
              ·exact FQ.g18 _k69 16 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 k5 p0
        ·exact FQ.g18 _k69 17 T7 W1 T3 W4 ut av high.eq high.w2 m7 k0 y m1 m0 u3 u1 m8 u5
    ·rcases h.vCases with m4|⟨m4,m6,u9,k8,p9,n1⟩
     ·rcases splitMultiple53 hgre (by decide) (1) with m3|m3
      ·rcases step53 k (2901) with m8|m8
       ·exact False.elim (FQ.f9 _k53 28 T3 hmin lm high.eq m7 m1 m5 m4 m8)
       ·rcases splitMultiple53 hwke (by decide) (4181) with u5|u5
        ·exact FQ.g18 _k69 18 T7 W1 T3 T8 W4 ut hmin high.eq m7 k0 y m0 u1 m4 m3 m8 u5
        ·rcases splitMultiple53 h.hd (by decide) (128) with u7|u7
         ·exact FQ.g18 _k69 19 T7 W1 T3 T8 W4 ut high.eq high.w5 m7 k0 y m0 u1 m4 m8 u5 u7
         ·exact FQ.g18 _k69 20 T7 W1 T3 T8 W4 ut lm high.eq m7 k0 y m1 m0 u1 m4 m3 u7
      ·exact False.elim (FQ.f7 _k51 15 T3 W0 lm high.eq high.w2 m5 m3)
     ·exact False.elim (FQ.f6 _k50 3 T3 T8 high.w2 u3 m4 m6)
    ·exact FQ.g18 _k69 21 T7 W1 T3 T4 W4 ut hmin ie lm high.eq m7 k0 y m1 m0 m5 u1
    ·exact FQ.g18 _k69 22 T7 W1 T4 T5 W4 ut hmin ie lm high.eq m7 k0 y m1 m0 m5 u1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m7 with m1|⟨m1,m9,u4⟩|m1
   ·exact FQ.g18 _k69 23 T7 W1 T3 T8 T4 W6 W7 W4 T1 ut av cm hmin la high.eq m7 y m1
   ·exact FQ.g18 _k69 24 T3 T8 W6 W7 W4 T1 ut av cm hmin lm la high.eq m7 y m1 m9 u4
   ·exact FQ.g18 _k69 25 T7 W1 T3 W4 T0 ut uv av cm hmin ie lm high.eq high.w2 m7 y m1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g18 _k69 26 T7 W1 T3 T8 W6 W7 W4 T1 ut av hmin lm la high.eq high.w2 m7 k0 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F745_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def Jr:=m 4 (a (s v3 v4) v7)
def Js:=s v0 v1
def Jt:=m 3 (k 256)
def Ju:=s v4 v6
def Jv:=a (a (a (a (a (a (m 107527772848230400 Js) (m (-301280646565324800) v2)) (m 66558962283745800 v3)) (m 84081360998916600 (s v4 v5))) (m (-150640323282662400) v6)) (m (-40968810564484600) (s v7 v5))) (m 2699205161424491 v8)
def Jw:=a (a (a (a (a (a (a (m 149575262208 Js) (m 149575262208 v1)) (m (-419873515520) v2)) (m 92387985840 v3)) (m 117548771920 (s v4 v5))) (m (-209936757760) v6)) (m (-57187276368) (s v7 v5))) (m 4073727925 v8)
def Jx:=a (a (a (a (a (a (a (m 1731899392 Js) (m 300099584 v1)) (m (-4801593344) v2)) (m 1074685472 v3)) (m 1326111200 (s v4 v5))) (m (-2400796672) v6)) (m (-657213920) (s v7 v5))) (m 44119437 v8)
def Jy:=m 2 (k 256)
def Jz:=a (a (a (a (a (a (a (m 1042786304 Js) (m 1042786304 v1)) (m (-2930854912) v2)) (m 645485036 v3)) (m 819942420 (s v4 v5))) (m (-1465427456) v6)) (m (-397301268) (s v7 v5))) (m 28936558 v8)
def JA:=m 6 (k 256)
def JB:=m 2 (a (k 85) z1)
def JC:=a (a (a (a (a (a (a (m 1546240 Js) (m 1546240 v1)) (m (-4328448) v2)) (m 953496 v3)) (m 1210728 (s v4 v5))) (m (-2164224) v6)) (m (-592744) (s v7 v5))) (m 49390 v8)
def JD:=a (a (a (a (a (a (a (m 773120 Js) (m 773120 v1)) (m (-2154496) v2)) (m 479792 v3)) (m 597456 (s v4 v5))) (m (-1077248) v6)) (m (-293328) (s v7 v5))) (m 24290 v8)
def JE:=a (a (a (a (a (a (a (m 192256 Js) (m 192256 v1)) (m (-538624) v2)) (m 119084 v3)) (m 150228 (s v4 v5))) (m (-269312) v6)) (m (-73172) (s v7 v5))) (m 6590 v8)
def JF:=m 2 (k 512)
def JG:=m 3 (k 512)
def JH:=a (a (s (m 2 v4) v7) z1) v6
def JI:=m 5 (k 256)
def JJ:=s (a (m 3 v6) v2) (m 2 v0)
def JK:=m 2 (k 85)
def JL:=s v3 v4
def JM:=s (m 4 v1) (m 3 v0)
def JN:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def JO:=m 4 (a Js v2)
def JP:=m 2 (k 128)
def JQ:=m 5 (k 512)
def JR:=a (s (m 4 v5) (m 3 v6)) v7
def JS:=a z0 z1
def JT:=m 3 (k 128)
def JU:=m 2 (s (m 3 v3) (m 2 v1))
def JV:=m (-3) (k 256)
def JW:=m (-3) (k 512)
def JX:=m 4 (k 512)
def JY:=s v2 v3
def JZ:=m 2 v10
def M0:=m 4 (a (s v7 v5) v2)
def M1:=m (-12) (k 512)
def M2:=m (-12) (k 256)
def M3:=s v3 v5
def M4:=a (a (s (m 2 v1) v2) z1) v3
def M5:=m 4 (a JL v5)
def M6:=m 2 (a (k 84) z1)
def M7:=m 2 (a (k 89) z1)
def M8:=m 2 (s (m 3 v4) (m 2 v0))
def M9:=m 2 (s (m 3 v4) (m 2 v2))
def Ma:=m 2 (s (m 3 v4) (m 2 v9))
def Mb:=s v4 v5
def Mc:=s v3 v6
def Md:=a (k 170) z1
def Me:=a (k 281) z1
def Mf:=m 2 (k 115)
def Mg:=m 2 (k 230)
def Mh:=m 2 (k 179)
def Mi:=m 7 (k 256)
def Mj:=m 4 (k 256)
def Mk:=a v4 v0
def Ml:=a (m 3 (s v5 v0)) v2
def Mm:=m 4 (a (s v5 v3) v0)
def Mn:=m 4 (a (s v5 v4) v1)
def Mo:=m 4 (a (s v7 v0) v1)
def Mp:=m 4 (a (s v7 v3) v0)
def Mq:=m 4 (a (s v8 v0) v2)
def Mr:=a (s (m 2 v4) v7) v6
def Ms:=s (m 2 v0) v1
def Mt:=a (m 2 v2) v3
def Mu:=s (m 2 v5) v6
def Mv:=s (m 2 v1) v3
def Mw:=a (m 2 v7) v6
def Mx:=a v2 (m 3 v5)
def My:=s (m 4 v2) (m 3 v3)
def Mz:=a (k 114) z1
def MA:=n (k 256)
def MB:=s v12 v13
def MC:=s v13 v14
def MD:=s v1 v2
def ME:=m 4 (s (s (a v13 (m 2 v9)) v7) v4)
def h5:=L v0 z0
def gc:=L (k 2) v0
def gg:=L v1 z0
def qm:=L (s v0 (m 2 v1)) (m 4 z0)
def qw:=L v0 (a z1 Js)
def qA:=L Js (m 2 z0)
def eR:=L v1 z1
def I4:=L Md v1
def IA:=L (s v1 v0) JK
def lV:=L v0 v1
def jT:=L v1 (k 564)
def rG:=E v0 JF
def x3:=E v0 JG
def x8:=L v0 (k 564)
def t:=L v1 v0
def xn:=L JX v1
def xv:=L JX v0
def xD:=L JO (k 128)
def xL:=L JP JO
def xT:=L JO (k 256)
def y2:=L Jy JO
def fN:=L JS v0
def yd:=L (k 2) (s (a (m 3 v1) v2) (m 2 v0))
def j:=L v2 z0
def t1:=E JO (k 512)
def t4:=L v0 (k 232)
def t6:=L (k 4) (s (m 2 v0) v2)
def yQ:=L (a (k 564) z1) v1
def yW:=L JO (k 512)
def z3:=L JF JO
def l3:=L v3 z1
def zd:=L (k 2) (s (a (m 3 v3) v2) (m 2 v1))
def qp:=L (k 3) v1
def zw:=L (a (k 141) z1) v2
def fO:=L (k 256) v3
def zM:=E v4 (s (a (m 2 v3) v1) v0)
def zU:=E (m 4 (a (s v2 v0) v4)) Jt
def gh:=L (k 256) v0
def Ac:=L (a (k 213) z1) v1
def qs:=L (k 3) v2
def At:=E v3 (s (a (m 2 v0) v2) v4)
def qx:=L v4 (k 172)
def AH:=E (m 4 (a (s v1 v4) v3)) JA
def ev:=E v0 (s (a (m 2 v1) v2) v3)
def B:=L z0 v2
def Ba:=E (m 4 (a (s v4 v3) v0)) Jt
def ty:=L (a (k 140) z1) v4
def tz:=L v3 (k 230)
def fm:=L (k 256) v1
def iX:=E v0 z1
def tD:=E v1 (s (a (m 2 v2) v0) v3)
def qB:=L v3 (k 180)
def iY:=L (k 256) v2
def tE:=L (k 4) (s (m 2 v4) v1)
def Dt:=E (m 4 (a (s v4 v3) v1)) JI
def b:=L z0 v0
def DA:=L v1 (k 170)
def DC:=E v2 (s (a (m 2 v3) v0) v1)
def DF:=L z0 (s (a (s (m 2 v1) v2) v4) v0)
def DJ:=L M6 (s v1 v4)
def DN:=L z0 (s (a Ms v2) v3)
def e4:=L z0 v3
def eS:=L (k 256) v4
def tM:=L v0 (k 170)
def DR:=E v1 (s (a (m 2 v4) v3) v0)
def DT:=L M6 (s v0 v2)
def j7:=E v3 z1
def DW:=L (a (m 2 v4) v3) (a v2 v1)
def DY:=L (k 512) v4
def gp:=L (k 512) v0
def w0:=E v1 (s (a (m 2 v0) v2) v3)
def Ia:=L v3 (k 358)
def Ie:=L (a (k 332) z1) v4
def w3:=E (m 4 (a (s v4 v3) v1)) JQ
def Il:=L (s M4 v4) (s (a (m 3 v3) v5) (m 2 v0))
def In:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def qW:=E v5 z1
def hd:=E v4 z1
def Ir:=L v1 (s Mt (m 4 v0))
def Iv:=L (s (a (a (s (m 2 v2) v1) z1) v4) v5) z0
def IB:=L (a v3 v0) v4
def wk:=L (s (a (a Ms z1) v2) v3) z0
def wm:=L v1 (s (a (m 2 v0) v5) (m 4 v4))
def IE:=L (a v5 v4) v2
def wo:=L (s M4 v4) z0
def IJ:=L v2 (s (a (m 2 v1) v5) (m 4 v0))
def wp:=L (a v5 v0) v3
def r6:=L Js Mf
def IL:=E (m 4 (a (s v2 v0) v3)) Jt
def IM:=L (k 4) (s (m 2 v2) v3)
def jg:=L (k 256) v5
def IW:=E v3 (s (a (m 2 v5) v4) v0)
def ej:=L (a v0 v1) v2
def ci:=L z0 v4
def g:=L z0 v1
def hj:=L (a v0 v1) z1
def Ja:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v4 v0)) v2)
def Jd:=L v5 (k 170)
def Jh:=L (a (k 140) z1) v0
def Jn:=L MD Mf
def wS:=E (m 4 (a Js v3)) Jt
def iR:=L (k 3) v4
def wT:=E v3 (s (a (m 2 v5) v4) v1)
def jU:=L v2 z1
def iS:=E v2 (s (a (m 2 v3) v4) v0)
def wU:=L (k 4) (s (m 2 v5) v2)
def wV:=E (m 4 (a (s v5 v0) v2)) Jt
def gd:=L (a v1 v0) z1
def wW:=L v2 (k 165)
def q6:=L (a (k 178) z1) v4
def wX:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v2) v5)
def wY:=E (m 4 (a (s v2 v4) v5)) JI
def wZ:=L JY JK
def rH:=L (a v4 v5) z1
def x0:=G (m 2 (s (m 3 v2) (m 2 v0))) (a (m 3 (s v1 v4)) v3)
def y:=L z0 v5
def rI:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def bF:=L v5 z1
def x1:=L M3 (m 2 (k 84))
def x2:=L (s (a (a Ms z1) v2) v3) (s (a (m 3 v2) v4) (m 2 v5))
def q7:=L (a v2 v3) z1
def rJ:=G M8 (a (m 3 MD) v5)
def rK:=L Mb (m 2 (k 84))
def jV:=G (m 2 (s (m 3 v3) (m 2 v4))) Ml
def rL:=L v3 (k 170)
def rM:=L M6 (s v3 v2)
def x4:=L (s (a (a (s (m 2 v3) v1) z1) v4) v2) z0
def x5:=L JL JK
def x6:=L (a (k 212) z1) v5
def x7:=E (m 4 (a (s v5 v3) v1)) JA
def x9:=E JO JA
def xa:=L (a (k 212) z1) v0
def xb:=L (s v1 v3) JK
def xc:=E v2 (s (a (m 2 v4) v5) v1)
def xd:=L (s M4 v5) z0
def hK:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 JY) v4)
def q8:=L (a v3 v5) z1
def gf:=L v4 z1
def xe:=L (s v0 v4) (m 2 (k 84))
def jW:=L v0 z1
def jX:=L (a v1 v2) z1
def xf:=L (s v3 v0) (m 2 (k 255))
def xg:=G (m 2 (s (m 3 v3) (m 2 v5))) (a (m 3 (s v4 v1)) v0)
def xh:=E v5 Jt
def xi:=E (m 4 (a JY v4)) (k 512)
def xj:=L v2 (k 229)
def xk:=L (a JM v5) (s (m 2 v2) v4)
def xl:=L (a (k 562) z1) v3
def q9:=L (a JM v2) (s (m 2 v3) v4)
def xm:=L v3 (k 281)
def xo:=L (a (k 460) z1) v5
def rN:=E (m 4 (a M3 v4)) JG
def xp:=L v0 (k 280)
def xq:=L (a (k 460) z1) v1
def xr:=L (a My v4) (s (m 2 v0) v5)
def rO:=L (a v3 v2) z1
def xs:=E (m 4 (a Js v5)) JG
def xt:=L JL Mg
def cU:=E v2 z1
def xu:=L (k 4) (s (m 2 v5) v0)
def qa:=L (k 512) v1
def xw:=E Mm JG
def rP:=L JL Mh
def xx:=L (a (k 332) z1) v5
def xy:=E Mm JQ
def iT:=L (k 512) v2
def xz:=L M3 Mh
def xA:=L (m 2 Md) JY
def xB:=L (a v5 v4) v3
def xC:=G (m 2 (s (m 3 v2) (m 2 v0))) (a (m 3 (s v1 v5)) v3)
def xE:=L v2 (k 342)
def xF:=G (m 2 (s (m 3 v1) (m 2 v0))) (a (m 3 JY) v4)
def b1:=L v5 z0
def qb:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def xG:=L (s v1 v4) (m 2 (k 170))
def eP:=E v1 (s Mt v4)
def xH:=L (s v4 v0) Mh
def xI:=L (k 4) (s (m 2 v5) v1)
def xJ:=E Mn JQ
def xK:=E v4 JF
def xM:=L M3 (m 2 (k 340))
def xN:=L (a v2 v3) v0
def qc:=L (a (k 89) z1) v4
def xO:=L v5 (k 83)
def xP:=L (a (s (m 4 v3) (m 3 v2)) v1) Mu
def xQ:=E (m 4 (a (s v5 v4) v6)) (m 5 (k 128))
def xR:=E M5 (k 256)
def xS:=L v3 (k 115)
def rQ:=L (a JM v6) (s (m 2 v3) v5)
def l:=L z0 v6
def qd:=L Me v4
def xU:=L z0 (s (a (s (m 2 v2) v3) v4) v5)
def xV:=L v2 (k 170)
def xW:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v1)) v4)
def rR:=L (k 256) v6
def xX:=E v3 (s (a (m 2 v6) v5) v2)
def xY:=L v1 (k 180)
def xZ:=L (a My v0) (s (m 2 v4) v5)
def y0:=L M7 (s v1 v6)
def y1:=L (a v3 v2) v6
def y3:=L v4 (k 166)
def y4:=E (m 4 (a (s v4 v1) v5)) JI
def jY:=L v4 z0
def y5:=L v5 (k 213)
def rS:=L Mc JK
def h6:=E v1 (k 256)
def y6:=L Md v3
def y7:=G JU (a (m 3 (s v2 v4)) v6)
def y8:=E Mm JA
def rT:=L (a v1 v2) v3
def y9:=G M8 (a (m 3 (s v5 v1)) v3)
def jZ:=L (m 2 (a z1 z1)) (s v5 v6)
def ya:=L JB (s v4 v3)
def l0:=L (s v5 v6) v5
def rU:=L v3 (k 172)
def qe:=L JB (s v3 v2)
def yb:=L (m 5 v3) (a (a (s (a (m 4 v4) (m 4 v5)) (m 2 v2)) (m 5 v0)) (k 2))
def l1:=L v6 (k 213)
def rV:=E v4 (k 256)
def yc:=L (a (k 172) z1) v5
def rW:=E (m 4 (a (s v6 v5) v3)) JA
def rX:=E v3 (s (a (m 2 v4) v2) v5)
def ye:=L v3 (s (a (m 2 v5) v1) (m 4 v0))
def rY:=L (s v5 v6) JK
def f:=L v6 z1
def rZ:=L MD JK
def yf:=L JL v3
def yg:=G (m 2 (s (m 3 v1) (m 2 v5))) (a (m 3 Mc) v2)
def qf:=L (a v6 v0) z1
def yh:=L (m 2 JS) JL
def yi:=L JB Js
def yj:=L JY v2
def yk:=L v0 (k 172)
def yl:=G (m 2 (s (m 3 v0) (m 2 v4))) (a (m 3 (s v2 v5)) v1)
def ym:=L (m 2 (a z1 z1)) JY
def yn:=L (a v5 v6) v1
def yo:=L (m 2 JS) Js
def t0:=L (a v3 v4) z1
def yp:=G (m 2 (s (m 3 v5) (m 2 v2))) (a (m 3 (s v0 v3)) v6)
def yq:=L Js v0
def yr:=G (m 2 (s (m 3 v4) (m 2 v3))) Ml
def ys:=L JB (s v4 v2)
def yt:=L z0 (s (a (s (m 2 v0) v6) v4) v2)
def yu:=E v6 (s (a (m 2 v1) v2) v0)
def yv:=L v0 (s (a (m 2 v3) v4) (m 4 v5))
def t2:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 JL) v5)
def yw:=L Mc v3
def t3:=L Mk z1
def yx:=L (m 2 JS) Mc
def yy:=L (s v1 v5) JK
def iU:=L (a v2 v0) z1
def yz:=G JU (a (m 3 (s v4 v2)) v5)
def l2:=L (m 2 JS) Ju
def t5:=L Ju v4
def yA:=L M3 JK
def yB:=L v2 v3
def yC:=L (a JM v4) Mu
def yD:=E v5 Mc
def yE:=L v5 (n z1)
def yF:=L JB JY
def yG:=L v2 (k 172)
def yH:=G (m 2 (s (m 3 v2) (m 2 v1))) (a (m 3 Mb) v3)
def yI:=L (m 2 (a z1 z1)) Ju
def yJ:=L Js Jy
def yK:=E v5 (s (a (m 2 v6) v4) v0)
def yL:=E v6 Jt
def yM:=L v5 (s (a (m 2 v0) v2) (m 4 v3))
def yN:=E M5 (k 512)
def yO:=L v4 (k 564)
def yP:=L (m 2 Me) (s v4 v2)
def yR:=E (m 4 (a MD v3)) (k 128)
def yS:=L (a (s (m 4 v0) (m 3 v4)) v5) Mv
def yT:=L Mw (a v3 v2)
def yU:=L v2 (k 140)
def t7:=L (k 128) v7
def qg:=L (a v0 z1) v1
def qh:=E v1 (s Mt v0)
def iV:=L (a v5 v6) z1
def qi:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def yV:=E Mo (m 0 (k 128))
def t8:=L (k 128) v2
def yX:=E M5 (m 1 (k 128))
def qj:=L (a v4 z1) v5
def qk:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def ql:=E v5 (s (a (m 2 v7) v1) v4)
def yY:=L v0 (k 69)
def yZ:=L (a (s (m 4 v6) (m 3 v5)) v7) Ms
def eQ:=L z0 v7
def z2:=E (m 4 (a (s v0 v4) v1)) JT
def t9:=G M9 (a (m 3 M3) v6)
def ta:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) z0
def tb:=L (s v3 v7) (m 2 z0)
def tc:=L v3 (a z1 (s v3 v7))
def td:=L (a v5 v0) v6
def te:=L v4 (a z1 Mb)
def z4:=E v2 (s (a (m 2 v6) v4) v1)
def z5:=G (m 2 (s (m 3 v1) (m 2 v6))) (a (m 3 (s v4 v7)) v3)
def z6:=L (a v7 v0) v3
def z7:=L Mb (m 2 z0)
def z8:=E Mo (m 0 (k 256))
def z9:=E M5 (m 1 (k 256))
def tf:=L (k 256) v7
def za:=L (a v5 v4) z1
def l4:=L (a (s (m 4 v4) (m 3 v5)) v6) (s (m 2 v7) v0)
def zb:=L v7 (k 165)
def qn:=E Mp JI
def l5:=E v2 (s (a (m 2 v3) v4) v5)
def qo:=E v3 (k 256)
def tg:=L (a v6 v0) v1
def zc:=L v7 (k 213)
def th:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 Ju) v1)
def ze:=E M0 JA
def zf:=L (a v0 (m 3 v1)) v2
def zg:=L v5 (k 172)
def zh:=L (k 2) v7
def zi:=L (a (k 213) z1) v6
def zj:=L (s v7 (m 2 v1)) (m 4 z0)
def ti:=L v3 (a z1 JL)
def zk:=E v1 (s (a (m 2 v5) v3) v0)
def zl:=G (m 2 (s (m 3 v0) (m 2 v5))) (a (m 3 (s v3 v7)) v2)
def zm:=L (a v7 v6) v2
def zn:=L JL (m 2 z0)
def zo:=L (a v2 v1) z1
def zp:=E v4 (s (a (m 2 v5) v3) v6)
def zq:=L (a (s (m 4 v1) (m 3 v2)) v0) (s (m 2 v7) v4)
def zr:=L v6 (k 178)
def zs:=E (m 4 (a (s v7 v6) v4)) JI
def zt:=L (k 2) v5
def zu:=L (a v4 (m 3 v6)) v7
def zv:=G (m 2 (s (m 3 v1) (m 2 v0))) (a (m 3 (s v7 v3)) v2)
def zx:=L (s v5 (m 2 v6)) (m 4 z0)
def zy:=L v0 (k 212)
def tj:=L (a v5 v6) v7
def l6:=E v2 (k 256)
def zz:=G M9 (a (m 3 M3) v7)
def zA:=E (m 4 (a (s v0 v4) v1)) JA
def l7:=E v7 (s (a (m 2 v1) v2) v0)
def qq:=E (m 4 (a (s v6 v0) v7)) JA
def zB:=L v7 (k 277)
def zC:=L Mi M0
def zD:=L v6 (k 277)
def zE:=L Mi (m 4 (a (s v6 v0) v7))
def tk:=L (a JM v6) (s (m 2 v7) v2)
def zF:=L v5 (k 180)
def zG:=E M0 JI
def zH:=L (k 2) v3
def zI:=L Mb JK
def zJ:=G M8 (a (m 3 (s v6 v1)) v5)
def zK:=L (a v2 (m 3 v7)) v6
def zL:=L (s v3 (m 2 v7)) (m 4 z0)
def zN:=L v5 (k 212)
def tl:=G M9 (a (m 3 Mc) v7)
def tm:=L (a v6 v0) v7
def zO:=E Mn JA
def zP:=L v6 (k 212)
def tn:=L (a v3 v5) v4
def zQ:=G JU (a (m 3 (s v2 v4)) v5)
def zR:=L (a v4 v6) v5
def zS:=L v7 (k 212)
def zT:=L (a v4 v6) z1
def zV:=E Mp JA
def zW:=L v3 z0
def zX:=L (k 2) (s (a (m 3 v5) v0) (m 2 v4))
def zY:=E v7 (s Mt v1)
def zZ:=E (m 4 (a (s v6 v1) v7)) JA
def iW:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def A0:=E (m 4 (a M3 v4)) (k 512)
def A1:=L v5 (k 562)
def A2:=L Mw (a v4 v5)
def l8:=L (k 512) v7
def A3:=E Mo (m 0 (k 512))
def A4:=E M5 (m 1 (k 512))
def qr:=L (k 2) v4
def A5:=L Mx v6
def A6:=L v7 (k 342)
def A7:=G (m 2 (s (m 3 v7) (m 2 v0))) (a (m 3 (s v6 v1)) v3)
def A8:=L (s v4 (m 2 v5)) (m 4 z0)
def A9:=L v5 (k 724)
def Aa:=E v2 JF
def Ab:=L (m 11 (k 512)) Mn
def Ad:=L v3 (k 724)
def Ae:=E v4 (s (a (m 2 v0) v5) v6)
def Af:=G (m 2 (s (m 3 v6) (m 2 v0))) (a (m 3 (s v5 v1)) v7)
def Ag:=L (a v1 v2) v7
def Ah:=L (m 11 (k 512)) (m 4 (a Mc v4))
def Ai:=E (m 4 (a M3 v4)) JT
def tp:=L (k 2) v6
def Aj:=L (a v1 v0) v7
def Ak:=E v4 (s (a (m 2 v8) v6) v5)
def Al:=L (k 128) v8
def Am:=L (m 2 (a (k 57) z1)) (s v5 v7)
def An:=L v5 (k 116)
def qt:=L v8 z1
def Ao:=L (a v5 z1) v2
def Ap:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def Aq:=L (k 128) v3
def Ar:=E M0 JT
def As:=L Js (m 2 (k 114))
def qu:=L JR (s (m 2 v8) v2)
def qv:=L (a v6 v5) z1
def tq:=E Mq Jt
def Au:=L (m 2 Mz) Js
def Av:=L v0 (k 230)
def Aw:=L (a v6 v5) v1
def Ax:=L (a v1 v0) v5
def tr:=L v3 (k 141)
def ts:=L (k 3) v7
def Ay:=E v4 (s (a (m 2 v6) v7) v8)
def Az:=E (m 4 (a (s v3 v8) v4)) Jt
def tt:=L (a v5 v4) v8
def tu:=L (k 2) v2
def tv:=L M7 (s v3 v8)
def AA:=E v4 (s (a (m 2 v5) v6) v7)
def AB:=L (k 3) v6
def AC:=L (s v7 v8) Mf
def AD:=E (m 4 (a (s v3 v7) v4)) Jt
def AE:=L (s v4 v0) (m 2 (k 89))
def AF:=L (a v0 v5) (a (a (s (s (a (s (m 2 v6) v1) (m 3 v7)) (m 4 v8)) v5) v3) v7)
def AG:=L v7 z0
def e:=L z0 v8
def AI:=E (m 4 (a (s v6 v4) v1)) JI
def AJ:=L Js (m 2 (k 89))
def AK:=L (a v7 v5) z1
def AL:=L (a (s (m 4 v5) (m 3 v7)) v6) (s (m 2 v8) v2)
def AM:=E Mq JI
def AN:=L v2 (k 180)
def AO:=L (a (s (m 4 v0) (m 3 v3)) v4) Mu
def AP:=L (s (a (a (s (m 2 v2) v6) z1) v1) v7) (s (a (m 3 v1) v0) (m 2 v3))
def AQ:=L (k 256) v8
def AR:=E v6 (s (a (m 2 v8) v7) v2)
def AS:=E (m 4 (a (s v5 v2) v6)) JI
def tw:=E v3 (s (a (m 2 v4) v5) v6)
def AT:=L (a JM v7) (s (m 2 v8) v3)
def AU:=L M7 (s v6 v2)
def AV:=L (k 3) v5
def AW:=L v6 (k 180)
def AX:=E (m 4 (a (s v8 v6) v3)) JI
def AY:=E v2 (s (a (m 2 v3) v0) v4)
def AZ:=L Js (m 2 z1)
def B0:=L JB (s v4 v7)
def qy:=L v8 (k 213)
def B1:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v0 v5)) v7)
def B2:=E (m 4 (a (s v8 v4) v2)) JA
def B3:=L JB (s v6 v2)
def B4:=L v5 (a z1 (s v5 v7))
def B5:=G (m 2 (s (m 3 v6) (m 2 v4))) Ml
def B6:=L (s v5 v7) (m 2 z1)
def B7:=E (m 4 (a (s v8 v6) v3)) JA
def B8:=L v1 (k 213)
def B9:=L v2 (a z1 JY)
def Bb:=L JB Mb
def tx:=E v6 (k 256)
def Bc:=G (m 2 (s (m 3 v4) (m 2 v6))) (a (m 3 (s v2 v7)) v5)
def Bd:=E v8 (s (a (m 2 v6) v2) v4)
def Be:=L JY (m 2 z1)
def Bf:=L (a v7 v0) v5
def Bg:=E (m 4 (a (s v1 v4) v8)) JA
def Bh:=L v4 (k 213)
def Bi:=L v2 (a z1 (s v2 v6))
def Bj:=G JU (a (m 3 (s v2 v7)) v8)
def Bk:=L (s v2 v6) (m 2 z1)
def Bl:=L (a v7 v5) v8
def Bm:=L JB (s v3 v8)
def Bn:=E (m 4 (a (s v4 v3) v0)) JA
def Bo:=E v6 (s (a (m 2 v7) v4) v3)
def Bp:=E v7 (k 256)
def Bq:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v4 v0)) v2)
def Br:=L v8 (k 277)
def Bs:=L Mb (m 2 z1)
def Bt:=L Mi (m 4 (a (s v8 v3) v6))
def Bu:=L (a (s (m 4 v0) (m 3 v5)) v6) (s (m 2 v7) v1)
def Bv:=L v7 (k 140)
def Bw:=L (m 2 Mz) (s v4 v8)
def Bx:=L (a v5 v0) v8
def By:=E (m 4 (a (s v7 v4) v1)) Jt
def Bz:=L (s v3 v8) Mf
def BA:=L (s (a (a (s (m 2 v3) v0) z1) v8) v2) (s (a (m 3 v8) v4) (m 2 v5))
def BB:=E Mp Jt
def BC:=L (a My v4) Mu
def BD:=E v6 (s (a (m 2 v7) v8) v0)
def tA:=L (k 3) v8
def BE:=E (m 4 (a (s v5 v0) v6)) Jt
def BF:=L JB MD
def BG:=E v5 (s (a (m 2 v6) v3) v1)
def BH:=L (a v7 v0) v2
def BI:=L JL (m 2 z1)
def BJ:=G (m 2 (s (m 3 v1) (m 2 v6))) (a (m 3 (s v3 v7)) v2)
def BK:=E (m 4 (a (s v8 v1) v5)) JA
def qz:=E (m 4 (a MD v3)) (k 512)
def BL:=L (a (s (m 4 v7) (m 3 v5)) v8) Mv
def BM:=L (a (m 2 v0) v6) (a v3 v2)
def BN:=L (s v2 v4) (m 2 (k 281))
def tB:=L v7 z1
def tC:=L (a (m 2 v0) v4) (a v3 v2)
def BO:=L (a (s (m 4 v5) (m 3 v8)) v6) Mv
def BP:=L (a v8 v5) z1
def BQ:=L (s v2 v7) (m 2 (k 281))
def BR:=L JR Mv
def BS:=L (a v6 v5) v8
def BT:=L v2 (k 564)
def BU:=L (m 2 Me) (s v2 v8)
def BV:=L Js (m 2 (k 229))
def BW:=L (k 512) v3
def BX:=E Mq JG
def BY:=E v2 (s (a (m 2 v0) v3) v4)
def BZ:=E (m 4 (a (s v5 v4) v2)) JG
def D0:=L (a (s (m 4 v1) (m 3 v6)) v7) (s (m 2 v5) v2)
def D1:=L (m 2 (a (k 229) z1)) (s v4 v8)
def D2:=L v4 (k 460)
def D3:=L (a v6 v1) v8
def D4:=L (a (s (m 4 v0) (m 3 v2)) v3) (s (m 2 v4) v5)
def D5:=E v5 (s Mw v8)
def D6:=L (s v8 v1) Mg
def D7:=E (m 4 (a (s v4 v8) v5)) JG
def D8:=L JR (s (m 2 v8) v1)
def D9:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s (a (m 3 v0) v5) (m 2 v6))
def Da:=L (s v4 v0) Mg
def Db:=E (m 4 (a (s v8 v4) v1)) JG
def Dc:=L (s v5 v6) Mg
def Dd:=L (k 512) v8
def De:=E v4 (s (a (m 2 v8) v7) v5)
def Df:=E v4 (s Mw v8)
def Dg:=L (s v8 v5) (m 2 (k 178))
def Dh:=E (m 4 (a (s v3 v8) v4)) JQ
def Di:=L JR (s (m 2 v8) v0)
def Dj:=E (m 4 (a (s v8 v3) v0)) JQ
def Dk:=L (m 2 (a (k 178) z1)) Mb
def Dl:=L (a (s (m 4 v0) (m 3 v6)) v7) (s (m 2 v8) v1)
def Dm:=L v4 (k 358)
def Dn:=L (a v6 v0) v5
def Do:=E (m 4 (a (s v8 v4) v1)) JQ
def Dp:=L (k 512) v5
def Dq:=L (s v6 v7) Mh
def Dr:=E v4 (s (a (m 2 v5) v8) v6)
def Ds:=E (m 4 (a Mc v4)) JQ
def iZ:=T (a (a JE (m 7963 v9)) (m 5452 v10)) z0
def cl:=E (a JL v7) z0
def bz:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bZ:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cz:=L z0 v9
def o:=L z0 v10
def l9:=L (n (k 128)) v9
def Du:=L (m (-4) (k 128)) v10
def gi:=E Jr (k 128)
def Dv:=L (m (-8) (k 128)) v10
def tF:=E Jr JP
def Dw:=L (m (-12) (k 128)) v10
def tG:=L JT Jr
def ca:=L (a (a v6 v0) v2) z1
def h7:=L z0 (a (a v3 v7) v0)
def h8:=L (m 2 v2) (a v3 v0)
def ef:=L v5 (a v3 v0)
def tH:=L (m 3 Jr) v10
def q:=L (a v2 v5) z1
def Dx:=L Jr (n (k 128))
def j0:=T (a (a Jz (m 42053003 v9)) (m 29829564 v10)) z0
def la:=L (n (k 512)) v9
def Dy:=L (m (-4) (k 512)) v10
def ew:=E Jr (k 512)
def Dz:=L (m (-8) (k 512)) v10
def lb:=E Jr JF
def DB:=L M1 v10
def lc:=L JG Jr
def tI:=L Jr (n (k 512))
def N:=T (a (a (a (a JE (m 538624 v6)) (m (-80920) v9)) (m 7963 v10)) (m 5452 v11)) z0
def fo:=L (s (m 2 v9) v0) v4
def c:=L (a v0 v2) v6
def d:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bi:=L (n (k 128)) v10
def tJ:=L (a (m (-12) (k 128)) (m 3 Jr)) v11
def fP:=L (n v0) v3
def cA:=L (k 128) v9
def fQ:=L (m (-12) (k 128)) v11
def bA:=L (s v9 (k 128)) v8
def DD:=L (m 2 (a (k 70) z1)) Ju
def cm:=E v9 (k 128)
def ld:=L (a (k 128) v6) v4
def d9:=L v9 v4
def tK:=L (s (m 3 Jr) (m 15 (k 128))) v11
def DE:=L JP Jr
def d1:=L v7 v4
def dy:=L (m (-4) (k 128)) v11
def DG:=L (m 5 (k 128)) Jr
def eg:=L (m 7 (k 128)) Jr
def dr:=L v6 v4
def gj:=L (m 2 v5) Mk
def D:=E v3 (s v4 v7)
def DH:=L (m 4 (k 128)) v10
def qC:=L (m 9 (k 128)) v11
def DI:=L v3 (k 70)
def qD:=L (m 2 (a (k 57) z1)) Ju
def hL:=L (m (-6) (k 128)) v11
def hM:=E Jr JT
def DK:=L (a (k 70) z1) v3
def fp:=L JS v6
def hN:=L (m 0 (k 128)) v11
def hO:=E Jr (m 5 (k 128))
def DL:=L (a (k 83) z1) v3
def DM:=L (a (k 91) z1) v4
def dS:=L z1 v5
def cj:=L (m 5 v7) (a (a (s (a (m 4 v9) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def lf:=L (m 2 (a (k 43) z1)) Ju
def dT:=E Jr (m 6 (k 128))
def hP:=L (m 2 (a (k 42) z1)) Ju
def qE:=L (a (k 106) z1) v3
def dU:=L (m (-8) (k 128)) v11
def qF:=L (a (k 138) z1) v3
def qG:=E Jr (m 7 (k 128))
def j1:=T (a (a (a JD (m 30422 v9)) (m 1349 v10)) (m 21707 v11)) z0
def I:=L z0 v11
def ey:=L MA v9
def ez:=L (m (-2) (k 256)) v10
def qH:=L (m (-4) (k 256)) v11
def cH:=E Jr (k 256)
def qI:=L (m (-8) (k 256)) v11
def gk:=E Jr Jy
def qJ:=L M2 v11
def gl:=L Jt Jr
def lg:=L (m 3 Jr) v11
def lh:=L Jr MA
def j2:=T (a (a (a JC (m 60996 v9)) (m 1207 v10)) (m 43741 v11)) z0
def j3:=T (a (a (a Jw (m 5909514496 v9)) (m 117893546 v10)) (m 4237923718 v11)) z0
def J:=T (a (a (a (a Jz (m 1872544768 v6)) (m (-436678088) v9)) (m 42053003 v10)) (m 29829564 v11)) z0
def h:=L (a v0 v2) z1
def bc:=L (n (k 512)) v10
def tL:=L (a M1 (m 3 Jr)) v11
def de:=L (k 512) v9
def eT:=L M1 v11
def bg:=L (s v9 (k 512)) v8
def bB:=E v9 (k 512)
def DO:=L (a (k 230) z1) v3
def DP:=L (m 2 Me) Ju
def tN:=L (a (k 564) z1) v4
def DQ:=L (a (k 232) z1) v3
def gm:=L (a (k 512) v6) v4
def tO:=L (s (m 3 Jr) (m 15 (k 512))) v11
def tP:=L JF Jr
def ds:=L (m (-4) (k 512)) v11
def tQ:=L JQ Jr
def dV:=L (m 7 (k 512)) Jr
def tR:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def qK:=L JX v10
def j4:=L (m 9 (k 512)) v11
def eU:=L (m 2 v2) v4
def qL:=L (a (k 460) z1) v4
def hQ:=L (m (-6) (k 512)) v11
def DS:=L (a (k 280) z1) v3
def h9:=E Jr JG
def qM:=L (m 2 (a (k 230) z1)) Ju
def tS:=L v3 (k 332)
def DU:=L (m 2 (a (k 178) z1)) Ju
def j5:=L (m 0 (k 512)) v11
def eV:=E Jr JQ
def li:=L (a (k 358) z1) v4
def DV:=L Ju Mh
def j6:=L (m 2 (a (k 179) z1)) Ju
def lj:=L Ju (m 2 (k 171))
def lk:=L (a (k 342) z1) v4
def da:=E Jr (m 6 (k 512))
def qN:=L (a (k 426) z1) v3
def gn:=L (m 2 Md) Ju
def ll:=L (m 2 (a (k 171) z1)) Ju
def dz:=L (m (-8) (k 512)) v11
def qO:=L (a (k 554) z1) v3
def qP:=E Jr (m 7 (k 512))
def dA:=T (a (a (a Jv (m 21556275217216000 v9)) (m 4328095883456650 v10)) (m 3025407376533900 v11)) z0
def lm:=L (s v9 (m 2 v5)) (m 4 z0)
def fR:=L (k 2) v9
def hR:=L (m 4 JS) (s v9 (m 2 v5))
def x:=L (m 2 v5) v9
def tT:=L v3 (n z1)
def ha:=L (a (n z1) z1) v3
def qQ:=L v6 z0
def ln:=L JS v4
def j8:=L Jr z0
def eW:=L (a (m 2 v9) v12) (a v7 v4)
def bJ:=L z0 v12
def be:=L Mx v12
def DX:=L Ju (m 2 (k 70))
def hb:=L (k 3) v12
def cP:=E v8 v9
def lo:=E v9 JP
def eX:=L (m 2 v9) (m 3 v8)
def lp:=E v9 JT
def tU:=L (m 4 (k 128)) v8
def tV:=L (m 4 (k 128)) v9
def go:=L (s (m 4 v9) (m 2 Mk)) v12
def DZ:=L v12 (k 128)
def tW:=L (m (-5) (k 128)) v11
def qR:=L (s v12 (k 128)) v10
def tX:=L JP v11
def I0:=L v12 JP
def tY:=L JP v10
def I1:=L v12 JT
def I2:=L (a (m (-3) (k 128)) (m 3 v12)) v11
def lq:=L (a v6 v5) Mk
def tZ:=L JP v9
def qS:=L (a v4 z1) v7
def V:=E v7 (s (a (m 2 v9) v12) v4)
def I3:=L (m (-9) (k 128)) v11
def w1:=L (a v6 v1) (a (a JN v12) v0)
def I5:=L (a (k 69) z1) v3
def I6:=L Ju (m 2 (k 57))
def w2:=L v12 z1
def I7:=L (a (k 116) z1) v4
def j9:=L (k 2) v12
def gq:=L (m (-3) (k 128)) v11
def I8:=E Jr (m 4 (k 128))
def I9:=L v4 (k 89)
def gr:=E v12 z1
def Ib:=L v4 (k 91)
def bd:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bL:=G Ma (a (m 3 (s v12 v0)) v6)
def lr:=L Ju (m 2 (k 42))
def qT:=L v3 (k 106)
def ls:=L Ju (m 2 (k 43))
def gs:=L z0 (s Mr v12)
def qU:=L v3 (k 138)
def Ic:=L (m 8 (k 128)) Jr
def Id:=L Jr (m 9 (k 128))
def If:=E Jr (m 10 (k 128))
def Ig:=L (m 11 (k 128)) Jr
def Ih:=L Jr (m 15 (k 128))
def Ii:=L (m 17 (k 128)) Jr
def M:=T (a (a (a (a (a JD (m 2154496 v6)) (m (-321098) v9)) (m 30422 v10)) (m 1349 v11)) (m 21707 v12)) z0
def w:=L MA v10
def i:=L (m (-2) (k 256)) v11
def hS:=L (a M2 (m 3 Jr)) v12
def ba:=L (k 256) v9
def cM:=L M2 v12
def r:=L (s v9 (k 256)) v8
def A:=E v9 (k 256)
def Ij:=L (a (k 115) z1) v3
def Ik:=L (a (k 283) z1) v4
def dB:=L (a (k 256) v6) v4
def hT:=L (s (m 3 Jr) (m 15 (k 256))) v12
def lu:=L Jy Jr
def bf:=L (m (-4) (k 256)) v12
def lv:=L JI Jr
def cb:=L Mi Jr
def ja:=L Jt v11
def hU:=L Mj v10
def eA:=L (m 9 (k 256)) v12
def qV:=L Ju Mf
def w4:=L (a (k 230) z1) v4
def dg:=E Jr Jt
def e5:=L (m (-6) (k 256)) v12
def gu:=L (m 2 (a (k 115) z1)) Ju
def w5:=L (a (k 141) z1) v3
def Im:=L (a (k 232) z1) v4
def hV:=L M7 Ju
def Io:=L v3 (k 166)
def dC:=L (m 0 (k 256)) v12
def dh:=E Jr JI
def w6:=L (a (k 166) z1) v3
def bb:=E Jr JA
def dD:=L (a (k 213) z1) v3
def ct:=L JB Ju
def eY:=L (a (k 172) z1) v4
def W:=T (a (a (a (a (a JC (m 2782208 v6)) (m (-641274) v9)) (m 60996 v10)) (m 1207 v11)) (m 43741 v12)) z0
def w7:=L v3 (k 140)
def jb:=L (m 2 Mz) Ju
def hW:=L (a (k 180) z1) v4
def fq:=L Md v4
def lw:=L (a (k 212) z1) v3
def hc:=L v3 (k 213)
def bM:=L (m (-8) (k 256)) v12
def gv:=L (a (k 277) z1) v3
def gw:=E Jr Mi
def hX:=L v3 (k 277)
def dE:=T (a (a (a (a Jx (m 276301824 v9)) (m 65159508 v10)) (m 2704682 v11)) (m 48127382 v12)) z0
def fS:=L v9 z0
def Ip:=L (m 3 Jr) v12
def b2:=T (a (a (a (a (a Jw (m 144985747456 v6)) (m (-62133052084) v9)) (m 5909514496 v10)) (m 117893546 v11)) (m 4237923718 v12)) z0
def lx:=L M6 Ju
def ly:=L (m 8 (k 256)) Jr
def lz:=L (m 17 (k 256)) Jr
def eZ:=E v9 Jt
def ch:=L JV v12
def Iq:=L (a (k 229) z1) v3
def Is:=L (a (k 562) z1) v4
def lA:=E v9 JF
def lB:=E v9 JG
def qX:=L JX v8
def w8:=L JX v9
def It:=L v12 (k 512)
def w9:=L (m (-5) (k 512)) v11
def lC:=L (s v12 (k 512)) v10
def lD:=L JF v11
def Iu:=L v12 JF
def lE:=L JF v10
def wa:=L v12 JG
def Iw:=L (a JW (m 3 v12)) v11
def wb:=L JF v9
def Ix:=L (m (-9) (k 512)) v11
def Iy:=L Ju Mg
def Iz:=L Me v3
def gx:=L JW v11
def wc:=E Jr JX
def lF:=L (s v12 (m 2 v5)) (m 4 z0)
def lG:=L Ju (m 2 (k 170))
def qY:=L v3 (k 426)
def qZ:=L v3 (k 554)
def wd:=L (m 8 (k 512)) Jr
def wf:=L Jr (m 9 (k 512))
def wg:=E Jr (m 10 (k 512))
def hY:=L (m 11 (k 512)) Jr
def wh:=L Jr (m 15 (k 512))
def wi:=L (m 17 (k 512)) Jr
def wj:=L v3 (s v12 (m 2 v7))
def lH:=L (a (s v12 (m 2 v7)) z1) v3
def lI:=L (a v4 (m 2 v7)) (m 2 v12)
def b9:=T (a (a (a (a (a Jv (m 74777351141520384 v6)) (m 21556275217216000 v9)) (m (-44477084255235782) v10)) (m 4328095883456650 v11)) (m 3025407376533900 v12)) z0
def lJ:=L (s JZ v0) v4
def cn:=L (n (k 512)) v11
def wl:=L (a M1 (m 3 Jr)) v12
def dW:=L (k 512) v10
def lK:=L M1 v12
def gy:=L v10 v4
def cI:=L (s v10 (k 512)) v8
def wn:=L (s (m 3 Jr) (m 15 (k 512))) v12
def hZ:=L (m (-4) (k 512)) v12
def dt:=E v10 (k 512)
def jc:=L JX v11
def gz:=L (m 9 (k 512)) v12
def he:=L (m 0 (k 512)) v12
def gA:=L (m 4 (s (s (a v12 (m 2 v9)) v7) v4)) v13
def IC:=L v13 (k 128)
def r0:=L (s v13 (k 128)) v10
def ID:=L v13 JP
def IF:=L v13 JT
def IG:=L (a (m (-3) (k 128)) (m 3 v13)) v11
def b0:=L Mx v13
def bv:=G Ma (a (m 3 (s v13 v0)) v6)
def z:=E v7 (s (a (m 2 v9) v13) v4)
def di:=L v13 z0
def dj:=L (m 2 v5) v13
def f0:=L (k 2) JJ
def gB:=L (s JH v12) z0
def e6:=L (a (m 2 v9) v13) (a v7 v4)
def cc:=L z0 v13
def IH:=L v4 (k 281)
def dX:=E v13 z1
def jd:=L (k 3) v13
def II:=L v4 (k 283)
def dY:=E v9 Jy
def je:=L Mj v8
def lL:=L Mj v9
def fT:=L Jy v9
def eh:=L (s (m 4 v9) (m 2 Mk)) v13
def r1:=L v13 (k 256)
def bo:=L MA v11
def i0:=L (m (-5) (k 256)) v12
def f1:=L (s v13 (k 256)) v10
def i1:=L Jy v12
def r2:=L v13 Jy
def f2:=L (s v13 Jy) v11
def fU:=L Jy v10
def jf:=L v13 Jt
def r3:=L (a JV (m 3 v13)) v12
def r4:=L (m (-9) (k 256)) v12
def lM:=E Jr Mj
def f3:=L (a v6 v1) (a (a JN v13) v0)
def lN:=L (a (k 165) z1) v3
def IK:=L Ju (m 2 (k 89))
def r5:=L v13 z1
def fV:=L (k 2) v13
def lO:=L (s JH v13) JJ
def i2:=L (s v13 (m 2 v5)) (m 4 z0)
def gC:=L Ju JK
def hf:=L z0 (s Mr v13)
def lP:=L Jr (m 9 (k 256))
def lQ:=E Jr (m 10 (k 256))
def ei:=L (m 11 (k 256)) Jr
def lR:=L Jr (m 15 (k 256))
def wq:=L v3 (s v13 (m 2 v7))
def lS:=L (a (s v13 (m 2 v7)) z1) v3
def lT:=L (a v4 (m 2 v7)) (m 2 v13)
def b7:=T (a (a (a (a (a (a Jx (m 1548093440 v6)) (m 276301824 v9)) (m (-701898516) v10)) (m 65159508 v11)) (m 2704682 v12)) (m 48127382 v13)) z0
def bT:=L (m (-2) (k 256)) v12
def wr:=L (a M2 (m 3 Jr)) v13
def dF:=L (k 256) v10
def hg:=L M2 v13
def ck:=L (s v10 (k 256)) v8
def ws:=L (s (m 3 Jr) (m 15 (k 256))) v13
def fW:=L (m (-4) (k 256)) v13
def d2:=E v10 (k 256)
def i3:=L Jt v12
def i4:=L Mj v11
def fX:=L (m 9 (k 256)) v13
def IN:=L JS v1
def lU:=L (m (-6) (k 256)) v13
def wt:=L (m 0 (k 256)) v13
def hh:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def IO:=L v13 (s (m 4 v9) (k 256))
def wu:=L (a (k 140) z1) v3
def IP:=L (m 2 (a (k 255) z1)) Ju
def r7:=E Jr (m 16 (k 256))
def IQ:=L (m 2 (a (k 256) z1)) Ju
def wv:=L v13 (k 512)
def r8:=L (s v13 (k 512)) v10
def ww:=L v13 JF
def IR:=L ME v12
def IS:=L (a JW (m 3 v13)) v11
def IT:=L MB (m 2 z0)
def IU:=L v12 (a z1 MB)
def IV:=L MB (a (m 2 v4) (m 2 v0))
def fY:=L (m 2 JS) MB
def wx:=L (a JZ v13) (a v7 v4)
def i5:=L (s (m 4 v10) (m 2 Mk)) v13
def wy:=L (m (-5) (k 512)) v12
def r9:=L (s v13 (k 512)) v11
def wz:=L JF v12
def IX:=L v13 JG
def wA:=L v13 (s (m 4 v10) (k 512))
def IY:=L (a JW (m 3 v13)) v12
def co:=E v7 (s (a JZ v13) v4)
def IZ:=L (m (-9) (k 512)) v12
def J0:=L (m (-6) (k 512)) v12
def e7:=L JW v12
def J1:=L (a (k 332) z1) v3
def ek:=G (m 2 (s (m 3 v4) JZ)) (a (m 3 (s v13 v0)) v6)
def hi:=L JJ (s JH v13)
def fr:=L JJ z1
def dk:=L (s JH v13) z0
def J2:=L (m (-8) (k 512)) v12
def dG:=E v8 v10
def fZ:=E v10 JF
def J3:=L (m 2 (a (k 340) z1)) Ju
def wB:=L (a (k 724) z1) v3
def lW:=L JZ (m 3 v8)
def ra:=E v10 JG
def J4:=E Jr (m 16 (k 512))
def gD:=L MB v12
def bp:=L v14 z0
def bt:=L (m 2 v5) v14
def f4:=L ME v14
def lX:=L v14 (k 256)
def gE:=L (s v14 (k 256)) v10
def lY:=L v14 Jy
def jh:=L (s v14 Jy) v11
def wC:=L v14 Jt
def rb:=L (a JV (m 3 v14)) v12
def lZ:=L (k 2) v14
def rc:=L (s v14 (m 2 v5)) (m 4 z0)
def wD:=E v7 (s (a (m 2 v9) v14) v4)
def cp:=L Mx v14
def wE:=G Ma (a (m 3 (s v14 v0)) v6)
def wF:=L (m 4 (s (s (a v14 (m 2 v9)) v7) v4)) v13
def J5:=L MC (m 2 z0)
def J6:=L v13 (a z1 MC)
def J7:=L MC (a (m 2 v4) (m 2 v0))
def rd:=L (m 2 JS) MC
def ji:=L (a JZ v14) (a v7 v4)
def fs:=L z0 v14
def J8:=L v3 (k 114)
def J9:=L Mz v3
def wG:=E v14 z1
def i6:=L (s (m 4 v10) (m 2 Mk)) v14
def jj:=L MA v12
def wH:=L (m (-5) (k 256)) v13
def re:=L (s v14 (k 256)) v11
def wI:=L Jy v13
def rf:=L (s v14 Jy) v12
def wJ:=L Jy v11
def wK:=L v14 (s (m 4 v10) (k 256))
def Jb:=L (a JV (m 3 v14)) v13
def g0:=L (a v6 v1) (a (a JN v14) v0)
def cJ:=E v7 (s (a JZ v14) v4)
def Jc:=L (m (-9) (k 256)) v13
def eB:=L JV v13
def eC:=G (m 2 (s (m 3 v4) JZ)) (a (m 3 (s v14 v0)) v6)
def Je:=L JS v14
def wL:=L JJ (s JH v14)
def Jf:=L z0 (s Mr v14)
def o0:=L (s JH v14) z0
def Jg:=L (m (-8) (k 256)) v13
def hk:=E v10 Jy
def rg:=E v10 Jt
def jk:=L (m 4 (s (s (a v13 JZ) v7) v4)) v14
def Ji:=L v14 (k 512)
def o1:=L (s v14 (k 512)) v11
def Jj:=L v14 JF
def Jk:=L v14 JG
def Jl:=L (a JW (m 3 v14)) v12
def wM:=L MC v13
def wN:=L v15 z0
def wO:=L (m 2 v5) v15
def jl:=L (m 4 (s (s (a v14 JZ) v7) v4)) v15
def Jm:=L v15 (k 256)
def o2:=L (s v15 (k 256)) v11
def Jo:=L v15 Jy
def rh:=L (s v15 Jy) v12
def Jp:=L v15 Jt
def Jq:=L (a JV (m 3 v15)) v13
def U:Int:=773120
def b3:Int:=1546240
def b4:Int:=192256
def b5:Int:=1042786304
def b6:Int:=0x17e03f0901b9000
def b8:Int:=617984
def bh:Int:=29829564
def bj:Int:=1850368
def bk:Int:=28936558
def bl:Int:=304128
def bm:Int:=42053003
def bn:Int:=77056
def bq:Int:=1207
def br:Int:=43741
def bs:Int:=60996
def bu:Int:=49390
def bw:Int:=0x4c95516f00b200
def bx:Int:=60361495552
def bC:Int:=1349
def bD:Int:=21707
def bE:Int:=30422
def bG:Int:=117893546
def bH:Int:=4237923718
def bI:Int:=5909514496
def bK:Int:=4073727925
def bN:Int:=0xabf978bfaa98c
def bO:Int:=24290
def bP:Int:=422641152
def bQ:Int:=5452
def bR:Int:=7963
def bS:Int:=0xf606159aff08a
def bU:Int:=0x2e21240d0fd19e
def bV:Int:=0x996e9acd2966b
def bW:Int:=0xe5bff44d021600
def bX:Int:=3710464
def bY:Int:=9076222129601700
def cd:Int:=308992
def ce:Int:=359512019968
def cf:Int:=49858420736
def cg:Int:=6590
def cq:Int:=126159009
def cr:Int:=149575262208
def cs:Int:=211320576
def cu:Int:=2704682
def cv:Int:=44119437
def cw:Int:=48127382
def cx:Int:=65159508
def cy:Int:=89488692
def cB:Int:=0x2fc07e120372000
def cC:Int:=144382146
def cD:Int:=1731899392
def cE:Int:=195478524
def cF:Int:=8114046
def cG:Int:=90542243328
def cK:Int:=1384704
def cL:Int:=276301824
def cN:Int:=8097615484273473
def cO:Int:=86809674
def cQ:Int:=115584
def cR:Int:=1431799808
def cS:Int:=330659748864
def cT:Int:=884992
def cV:Int:=0x47a0bd1b052b000
def cW:Int:=16356
def cX:Int:=1853952
def cY:Int:=23889
def cZ:Int:=461568
def d0:Int:=828905472
def d3:Int:=132358311
def d4:Int:=19770
def d5:Int:=4047
def d6:Int:=4328448
def d7:Int:=65121
def d8:Int:=91266
def db:Int:=1267923456
def dc:Int:=501642752
def dd:Int:=72870
def df:Int:=1685504
def dl:Int:=131223
def dm:Int:=182988
def dn:Int:=3400192
def dp:Int:=3621
def dq:Int:=423424
def du:Int:=1077248
def dv:Int:=1381376
def dw:Int:=148170
def dx:Int:=385280
def dH:Int:=116293632
def dI:Int:=1178624
def dJ:Int:=12713771154
def dK:Int:=152064
def dL:Int:=17728543488
def dM:Int:=269312
def dN:Int:=2782208
def dO:Int:=3231744
def dP:Int:=346368
def dQ:Int:=348880896
def dR:Int:=353680638
def dZ:Int:=2458624
def e0:Int:=2563500032
def e1:Int:=27260
def e2:Int:=2930854912
def e3:Int:=407117312
def e8:Int:=0x42e5d26dc39e800
def e9:Int:=13523410
def ea:Int:=240636910
def eb:Int:=30180747776
def ec:Int:=4295399424
def ed:Int:=64951010304
def ee:Int:=912384
def el:Int:=108535
def em:Int:=1221351936
def en:Int:=3026302976
def eo:Int:=325797540
def ep:Int:=352605505789
def er:Int:=58059324159
def es:Int:=6745
def et:Int:=69290989380
def eu:Int:=8521068791746560
def eD:Int:=0xa84d91d5398c00
def eE:Int:=121450
def eF:Int:=152110
def eG:Int:=21189618590
def eH:Int:=2154496
def eI:Int:=296808
def eJ:Int:=38528
def eK:Int:=462141952
def eL:Int:=589467730
def eM:Int:=6764894208
def eN:Int:=690171768832
def eO:Int:=81780
def f5:Int:=0x386f8e2d4c5a111
def f6:Int:=119445
def f7:Int:=181084486656
def f8:Int:=20368639625
def f9:Int:=218705
def fa:Int:=220597185
def fb:Int:=231168
def fc:Int:=29547572480
def fd:Int:=3089920
def fe:Int:=310272
def ff:Int:=32950
def fg:Int:=4099341461
def fh:Int:=538624
def fi:Int:=6035
def fj:Int:=615680
def fk:Int:=7110656
def fl:Int:=75862972141142016
def ft:=-238374
def fu:=-617984
def fv:Int:=0x16ee10198e36800
def fw:Int:=0x4d7bf809e89c00
def fx:Int:=0x992aa2de016400
def fy:Int:=0xe4d94db21a2c00
def fz:Int:=160078337024
def fA:Int:=179756009984
def fB:Int:=1884416
def fC:Int:=2155264
def fD:Int:=246950
def fE:Int:=29771
def fF:Int:=304980
def fG:Int:=324755051520
def fH:Int:=325444
def fI:Int:=3700736
def fJ:Int:=39815
def fK:Int:=55024640
def fL:Int:=591884
def fM:Int:=963784704
def g1:Int:=0x34983d92a1fbc00
def g2:Int:=0x36a2cf099769e8
def g3:Int:=0x69307b2543f7800
def g4:Int:=101376
def g5:Int:=12221183775
def g6:Int:=1235968
def g7:Int:=2508213760
def g8:Int:=407741530
def g9:Int:=4132696064
def ga:Int:=448725786624
def gb:Int:=829758464
def gF:=-23096996460
def gG:Int:=0x1a4c1ec950fde00
def gH:Int:=0x2172e936e1cf400
def gI:Int:=0x3288ee9e63c0000
def gJ:Int:=140880384
def gK:Int:=153920
def gL:Int:=1765518
def gM:Int:=1841497088
def gN:Int:=2060800
def gO:Int:=230784
def gP:Int:=2522112
def gQ:Int:=2558109696
def gR:Int:=2864128
def gS:Int:=3092480
def gT:Int:=3738591232
def gU:Int:=419873515520
def gV:Int:=4201394176
def gW:Int:=506880
def gX:Int:=509087282176
def gY:Int:=7128301568
def gZ:Int:=7277151232
def h0:Int:=74330
def h1:Int:=806014104
def h2:Int:=846848
def h3:Int:=925184
def h4:Int:=98850
def hl:=-161371259
def hm:=-1685504
def hn:=-29771
def ho:Int:=0x1cb7fe89a042c00
def hp:Int:=0x3953283fe388400
def hq:Int:=0xb1594485a7ed86
def hr:Int:=0xb2977782c5693a
def hs:Int:=0xc6936fc3a9dc00
def ht:Int:=1223224590
def hu:Int:=1381509120
def hv:Int:=153856
def hw:Int:=1869295616
def hx:Int:=1973337237
def hy:Int:=238374
def hz:Int:=239742368
def hA:Int:=307712
def hB:Int:=3128358912
def hC:Int:=3371008
def hD:Int:=3532061696
def hE:Int:=3535872
def hF:Int:=3594014
def hG:Int:=3967689884
def hH:Int:=4263516160
def hI:Int:=456192
def hJ:Int:=722991192
def i7:=-119948
def i8:=-12221183775
def i9:=-8097615484273473
def ia:Int:=0x164c9b79ebdf800
def ib:Int:=0x1bd464770914911
def ic:Int:=0x396ffd134085800
def ie:Int:=0xb77080cc71b400
def ig:Int:=1114828800
def ih:Int:=119948
def ii:Int:=1324547072
def ij:Int:=1368576
def ik:Int:=144682790
def il:Int:=148186
def im:Int:=149117500
def io:Int:=149147820
def ip:Int:=1843048
def iq:Int:=210265015
def ir:Int:=2164224
def it:Int:=23096996460
def iu:Int:=2623762432
def iv:Int:=350654237308
def iw:Int:=402540544
def ix:Int:=457178
def iy:Int:=484113777
def iz:Int:=487605816
def iA:Int:=5551104
def iB:Int:=58146816
def iC:Int:=594694
def iD:Int:=603810816
def iE:Int:=610750464
def iF:Int:=6209852866
def iG:Int:=657779079
def iH:Int:=663362
def iI:Int:=712288256
def iJ:Int:=730880
def iK:Int:=7328855632
def iL:Int:=777698304
def iM:Int:=807936
def iN:Int:=826210304
def iO:Int:=852703232
def iP:Int:=89450117
def iQ:Int:=923136
def jm:=-132358311
def jn:=-3738591232
def jo:=-423424
def jp:Int:=0x1ca9941ff1c4200
def jq:Int:=0x2a1364754e6300
def jr:Int:=0x946cc27adb185b
def js:Int:=0xfb1dc23c00
def jt:Int:=105639264256
def ju:Int:=110219916288
def jv:Int:=1106393088
def jw:Int:=115535488
def jx:Int:=1155354880
def jy:Int:=1237213184
def jz:Int:=1326744
def jA:Int:=1391104
def jB:Int:=161371259
def jC:Int:=1775652
def jD:Int:=2100697088
def jE:Int:=2302171393
def jF:Int:=2310709760
def jG:Int:=2463514894
def jH:Int:=2891964768
def jI:Int:=3684364
def jJ:Int:=37279375
def jK:Int:=45268905984
def jL:Int:=4613120
def jM:Int:=4985399296
def jN:Int:=521393152
def jO:Int:=55109958144
def jP:Int:=64271027684
def jQ:Int:=668897280
def jR:Int:=9177069042152830
def jS:Int:=99325317
def o3:=-0x3b1dc181e2a482
def o4:=-0xa84d91d5398c00
def o5:=-0xb1594485a7ed86
def o6:=-268671368
def o7:=-3400192
def o8:=-422641152
def o9:=-462141952
def oa:Int:=0x243b59c3421d400
def ob:Int:=0x2b059364c1e5800
def oc:Int:=0x3b1dc181e2a482
def od:Int:=0x4b8fcaddd366bae
def oe:Int:=0x4bde063264ba5
def og:Int:=0x5ad199cb50f000
def oh:Int:=0x6458bba4a56dc00
def oi:Int:=0x653766ccda7400
def oj:Int:=0x8269fb9158d5f8
def ol:Int:=0x918cea8890fdf8
def om:Int:=0xf22eef7382800
def oo:Int:=1003345920
def op:Int:=1199190528
def oq:Int:=14296819092
def os:Int:=14654274560
def ot:Int:=150049792
def ou:Int:=1504928256
def ov:Int:=15097020928
def ow:Int:=158306780492
def ox:Int:=174440448
def oy:Int:=175770579968
def oz:Int:=1832213908
def oA:Int:=1888068608
def oB:Int:=1901885184
def oC:Int:=194853030912
def oD:Int:=2113205760
def oE:Int:=2132144128
def oF:Int:=257084110736
def oG:Int:=2634194522
def oH:Int:=270298253312
def oI:Int:=2719534336
def oJ:Int:=300099584
def oK:Int:=310645893
def oL:Int:=3155992064
def oM:Int:=3311385256
def oN:Int:=334448640
def oO:Int:=3551000064
def oP:Int:=357800468
def oQ:Int:=3762320640
def oR:Int:=3973641216
def oS:Int:=408604216
def oT:Int:=441507712
def oU:Int:=4564801536
def oV:Int:=4589514752
def oW:Int:=4621419520
def oX:Int:=494764672
def oY:Int:=5371486916
def oZ:Int:=620145152
def q0:Int:=6270534400
def q1:Int:=629810273280
def q2:Int:=74787631104
def q3:Int:=82664937216
def q4:Int:=934647808
def q5:Int:=968227554
def ri:=-0x996e9acd2966b
def rj:=-0xec7706078a9208
def rk:=-330659748864
def rl:=-484113777
def rm:=-516542374
def rn:=-806014104
def ro:=-806856295
def rp:Int:=0x20442e8b916c200
def rq:Int:=0x38c3001f129600
def rr:Int:=0x4baeaad418c800
def rs:Int:=0x537243f1b279c5b
def rt:Int:=0x726ca6d90d1600
def ru:Int:=0x73534d73f50000
def rv:Int:=0xb264dbcf5efc00
def rw:Int:=0xda8b3c265da7a
def rx:Int:=157776165631
def ry:Int:=357209848575
def rz:Int:=422160858879
def rA:Int:=569448777728
def rB:Int:=7100890659788800
def rC:Int:=75320161641331200
def rD:Int:=86225100868864000
def rE:Int:=97383643334246400
def rF:Int:=991979246592
def wP:=-0x1f8e8b57faca400
def wQ:=-0x22af439e1f56884
def wR:=-0xbc2e612f97ffa5
@[reducible] def c0:List FQ.C:=[p [h5,gc] [1,1],p [gc,h5] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gc,gg,qm] [1,2,1],p [qw,gc,qA] [1,1,1],p [qA,qw,gc] [1,1,1],p [gc,eR,qA] [1,1,1],p [h5,I4,IA] [1,1,1],p [lV,jT,rG] [1,1,-1],p [lV,jT,x3] [1,1,-1],p [x8,t,xn] [1,1,1],p [lV,jT,xv] [1,1,1],p [qm,gc,gg] [1,1,2],p [gc,qm,gg] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [xD,xL] [1,1],p [xT,y2] [1,1],p [fN,eR,yd,j] [2,3,1,1],p [t1,t4,t6,yQ] [-1,12,4,4],p [yW,z3] [1,1]]
@[reducible] def c3:List FQ.C:=[p [lV,j,l3,zd,fN] [2,1,3,1,2]]
@[reducible] def c4:List FQ.C:=[p [t4,qp,zw,fO,zM,zU] [8,4,4,8,-4,1],p [gh,Ac,qs,At,qx,AH] [8,4,4,-4,8,1],p [ev,B,Ba,ty,tz,fm] [-4,4,1,4,8,8],p [iX,tD,qB,iY,tE,Dt] [-6,-6,10,12,2,1],p [b,DA,DC,DF,fO,DJ] [2,4,-1,1,2,1],p [DN,e4,eS,tM,DR,DT] [1,2,2,4,-1,1],p [t1,jT,j7,DW,t6,DY] [1,10,-6,6,2,12],p [gp,w0,Ia,B,Ie,w3] [8,-4,8,4,4,1]]
@[reducible] def c5:List FQ.C:=[p [b,Il,In,l3,qW,hd] [1,1,1,2,-3,1],p [iX,Ir,Iv,IB,qW] [-5,1,1,1,1],p [wk,hd,wm,IE,j7] [1,-5,1,1,1],p [iX,wo,IJ,wp,hd] [-5,1,1,1,1],p [r6,IL,eR,IM,hd,jg,IW] [10,1,10,2,-6,12,-6],p [ej,fO,ci,g,hj,Ja,Jd] [1,4,3,3,2,1,6],p [Jh,Jn,wS,iR,jg,wT,jU] [4,8,1,4,8,-4,8],p [r6,iS,hd,eR,wU,fO,wV] [10,-6,-6,10,2,12,1],p [b,gd,wW,e4,q6,wX,wY] [28,12,12,4,4,4,-1],p [gh,qp,wZ,rH,x0,l3,y] [4,3,6,3,1,5,3],p [b,gd,B,rI,eS,bF,x1] [3,3,3,1,4,5,6],p [x2,y,wm,jU,hd,j7] [1,1,1,2,-3,1],p [gh,g,q7,e4,rJ,bF,rK] [4,3,3,3,1,5,6],p [ej,jV,eS,g,y,rL,rM] [3,1,4,3,3,8,2],p [gh,w0,x4,x5,x6,x7] [4,-2,2,2,4,1],p [x9,xa,xb,xc,eS,xd] [1,4,2,-2,4,2],p [gh,g,q7,e4,rK,rJ,bF] [4,3,3,3,6,1,5],p [ej,jV,rM,eS,g,rL,y] [3,1,2,4,3,8,3],p [hK,q8,B,y,fm,gf,xe] [1,3,3,3,4,5,6],p [jW,jX,xf,ci,xg,xh,B] [5,3,6,3,1,-4,3],p [hj,xi,xj,xk,y,g,xl] [12,-1,12,4,4,28,4],p [h5,g,q9,xm,xo,B,rN] [12,16,4,12,4,4,-1],p [xp,xq,xr,B,ci,rO,xs] [12,4,4,28,4,12,-1],p [ev,xt,cU,xu,gf,qa,xw] [-6,10,-6,2,10,12,1],p [ev,gf,qs,rP,qa,xx,xy] [-4,8,4,8,8,4,1],p [iX,tD,tE,bF,iT,xz,w3] [-6,-6,2,10,12,10,1],p [gp,qp,xA,ci,xB,xC,xE] [4,3,2,3,3,1,8],p [gp,xF,b1,gf,qb,B,xG] [8,2,3,19,3,6,12],p [jW,eP,j7,xH,xI,iT,xJ] [10,-6,-6,10,2,12,1],p [b,gd,B,rI,xK,bF,xM] [3,3,3,1,-4,5,6]]
@[reducible] def c6:List FQ.C:=[p [h5,g,xN,qc,e4,xO,xP,xQ] [12,4,12,4,28,12,4,-1],p [ej,xR,j,xS,rQ,l,g,qd] [12,-1,12,12,4,4,28,4],p [b,gd,xU,xV,xW,rR,xX,y] [3,3,1,9,1,6,-1,5],p [b,xY,xZ,y0,B,y1,y3,y4] [4,8,4,12,28,12,12,-1],p [ev,jY,y5,rS,h6,y6,y7,y8] [12,12,12,4,8,4,4,-3],p [gh,rT,y9,qx,jZ,B,ya,l0] [4,3,1,8,3,3,2,3],p [ej,jV,eS,rU,jZ,qe,g,l0] [3,1,4,8,3,2,3,3],p [ej,yb,l1,j,rV,yc,g,rW] [20,4,20,12,16,4,20,-5],p [iX,gd,cU,rX,eS,ye,rY,f] [-5,1,-1,-1,2,1,3,3],p [b,rZ,yf,yg,qf,jg,yh,jU] [3,6,3,1,3,4,3,5],p [yi,yj,yk,eS,yl,l,ym,yn] [2,3,8,4,1,3,3,3],p [yo,iY,t0,yp,ci,yq,f,rY] [3,4,3,1,3,3,5,6],p [ej,qe,rU,eS,g,l0,jV,jZ] [3,2,8,4,3,3,1,3],p [ej,g,fO,yr,qx,ys,jZ,l0] [3,3,4,1,8,2,3,3],p [hK,q8,yt,tM,y,fm,yu,B] [1,3,1,9,3,6,-1,5],p [ev,rH,cU,qW,fm,yv,rS,f] [-1,1,-1,-5,2,1,3,3],p [b,t2,yw,bF,t3,iY,yx,yy] [3,1,3,5,3,4,3,6],p [b,fm,iU,yz,l2,t5,bF,yA] [3,4,3,1,3,3,5,6],p [hj,yB,g,ej,ci,yC,yD,yE] [2,1,7,1,1,1,-1,3],p [b,fm,yF,yG,yH,wp,yI,t5] [3,4,2,8,1,3,3,3],p [yJ,q7,hd,yK,j7,eR,yL,yM] [3,1,-1,-1,-5,3,-2,1],p [ej,yN,tz,g,rQ,l,yO,yP] [12,-1,12,28,4,4,8,12]]
@[reducible] def c7:List FQ.C:=[p [b,yR,yS,l,t3,y,yT,yU,t7] [14,1,2,6,6,2,6,10,12],p [qg,qh,ci,iV,l,qi,e4,yV,t8] [5,-1,2,6,14,2,1,1,2],p [b,g,iU,yX,l,qj,qk,ql,t7] [14,1,6,1,2,5,2,-1,2],p [yY,eP,iV,l,e4,yZ,eQ,t8,z2] [20,-4,24,56,4,8,8,8,-1],p [b,eP,t9,ta,tb,tc,td] [3,2,1,2,1,1,3],p [b,wo,te,z4,z5,z6,z7] [3,2,1,2,1,3,1],p [b,eP,t9,td,ta,tc,tb] [3,2,1,3,2,1,1],p [qg,qh,ci,iV,l,qi,e4,z8,iY] [5,-1,2,6,14,2,1,1,2],p [b,g,iU,z9,l,qj,qk,ql,tf] [14,1,6,1,2,5,2,-1,2],p [ev,ci,za,B,l4,l,fm,zb,qn] [-4,56,24,4,8,8,8,20,-1],p [b,gg,l5,qo,tg,zc,th,ze] [12,8,12,8,12,12,4,-3],p [b,zf,rX,zg,rW,zh,zi,zj,eS] [4,4,-4,8,1,6,4,6,8],p [wk,ti,zk,l,zl,zm,zn] [2,1,2,3,1,3,1],p [b,g,zo,e4,zp,zq,jg,zr,zs] [2,14,6,6,-6,2,12,10,1],p [gh,rZ,t0,zt,zu,ci,zv,zx,jU] [8,12,6,9,6,12,2,9,10],p [zy,eP,tj,iV,l6,zz,l,zA] [12,12,4,8,8,4,12,-3],p [hK,b1,h6,gf,qb,l1,l7,qq] [4,6,8,14,6,12,12,-3],p [b,gg,l5,qo,tg,zB,th,zC] [12,8,12,8,12,12,4,3],p [hK,b1,h6,gf,qb,zD,l7,zE] [4,6,8,14,6,12,12,3],p [hj,l5,tk,iR,l,g,zF,fO,zG] [6,-6,2,6,2,14,10,12,1],p [gh,jX,zH,zI,B,zJ,zK,zL,bF] [8,6,9,12,12,2,6,9,10],p [b,eP,zN,tl,l6,qf,tm,zO] [12,12,12,4,8,8,4,-3],p [hK,q8,zP,l7,h6,y,tn,qq] [4,8,12,12,8,12,4,-3],p [ev,zQ,zR,h6,zS,zT,l,zV] [12,4,4,8,12,8,12,-3],p [hK,tn,l1,zW,l7,h6,y,qq] [4,4,12,8,12,8,4,-3],p [h5,t2,l6,jY,zX,l1,zY,zZ] [4,12,24,28,4,36,36,-9],p [iW,A0,l,gd,B,A1,A2,b,l8] [2,1,6,6,2,10,6,14,12],p [qg,qh,ci,iV,l,qi,e4,A3,iT] [5,-1,2,6,14,2,1,1,2],p [b,g,iU,A4,l,qj,qk,ql,l8] [14,1,6,1,2,5,2,-1,2],p [gp,jX,rT,qr,A5,A6,A7,B,A8] [8,4,2,9,6,12,2,12,9],p [b,eP,A9,tl,qf,Aa,tm,Ab] [12,12,12,4,8,8,4,3],p [rG,jX,Ad,Ae,Af,B,Ag,Ah] [8,8,12,12,4,12,4,3]]
@[reducible] def c8:List FQ.C:=[p [iW,Ai,tp,b,Aj,B,Ak,Al,Am,An] [2,1,6,14,6,2,-6,12,6,16],p [hj,l5,tk,qt,Ao,l,Ap,Aq,g,Ar] [2,-2,2,4,2,2,2,4,8,1],p [As,iS,eR,y,ci,qu,eQ,fO,qv,tq] [10,-6,10,14,6,2,2,12,6,1],p [Au,iS,qu,ci,Av,eQ,tq,fO,y,Aw] [6,-6,2,6,16,2,1,12,14,6],p [iW,b,Ax,tr,B,rR,ts,Ay,b1,Az] [8,56,24,20,8,8,4,-4,24,-1],p [ev,l4,ci,tt,l,qB,fm,tu,tv,qn] [-6,2,14,6,2,16,12,6,6,1],p [iW,b,AA,qt,AB,gd,B,AC,jg,AD] [2,14,-6,10,6,6,2,10,12,1],p [jW,eP,AE,AF,e4,AG,y,e,iY,AI] [8,-6,10,2,4,8,4,8,12,1],p [AJ,iS,y,iR,l,AK,AL,fO,eR,AM] [10,-6,14,6,2,6,2,12,10,1],p [ev,l4,tt,l,qB,fm,tv,tu,ci,qn] [-6,2,6,2,16,12,6,6,14,1],p [b,eR,AN,AO,ci,AP,AQ,AR,AS] [5,6,1,2,2,3,6,-3,1],p [ej,tw,AT,eQ,AU,g,eS,AV,AW,AX] [6,-6,2,2,6,14,12,6,16,1],p [qw,AY,tj,AZ,qo,B0,qy,l,B1,B2] [1,4,3,1,4,2,4,3,1,-1],p [ej,tw,B3,B4,B5,rV,B6,qy,g,B7] [3,4,2,1,1,4,1,4,3,-1],p [b,B8,B9,Bb,tx,Bc,Bd,Be,Bf,Bg] [3,4,1,2,4,1,4,1,3,-1],p [ev,Bh,y,Bi,h6,Bj,Bk,Bl,Bm,Bn] [4,4,3,1,4,1,1,3,2,-1],p [ej,g,qe,te,Bo,Bp,Bq,Br,Bs,Bt] [3,3,2,1,4,4,1,4,1,1],p [b,eP,Bu,Bv,l6,l,Bw,Bx,l3,By] [14,2,2,8,4,2,6,6,2,-1],p [ev,l4,qt,Bz,l,BA,fm,ci,BB] [-3,2,7,1,2,3,6,5,1],p [r6,BC,BD,tA,BE,ci,B,tf,rO,eR] [10,2,-6,6,1,2,14,12,6,10],p [b,BF,ti,BG,tx,BH,BI,qy,BJ,BK] [3,2,1,4,4,3,1,4,1,-1],p [gp,qz,gf,b1,l,BL,e,eQ,BM,BN] [12,1,10,6,6,2,2,8,6,10],p [gp,qz,iR,y,l,tB,tC,BO,BP,BQ] [12,1,6,14,2,10,6,2,6,10],p [gp,qz,iR,BR,eQ,tC,y,BS,BT,BU] [12,1,6,2,2,6,14,6,16,6],p [BV,iS,eR,y,ci,qu,eQ,BW,qv,BX] [10,-6,10,14,6,2,2,12,6,1],p [gp,g,BY,e4,BZ,D0,D1,D2,eQ,D3] [12,14,-6,6,1,2,6,16,2,6],p [b,eR,D4,tp,iU,e4,D5,l8,D6,D7] [14,10,2,6,6,2,-6,12,10,1],p [jW,eP,D8,y,eQ,D9,iT,Da,Db] [7,-3,2,5,2,3,6,1,1],p [hj,q9,Dc,g,rN,B,ts,Dd,De,f] [6,2,10,14,1,2,6,12,-6,10],p [hj,g,q9,bF,l,Df,B,l8,Dg,Dh] [6,14,2,10,6,-6,2,12,10,1],p [ev,rP,y,qs,qa,Di,eQ,gf,qv,Dj] [-6,10,14,6,12,2,2,10,6,1],p [b,eP,Dk,iT,e4,Dl,Dm,Dn,eQ,Do] [14,-6,6,12,6,2,16,6,2,1]]
@[reducible] def c9:List FQ.C:=[p [iW,Dp,Dq,Dr,tA,tB,gd,b,B,Ds] [2,12,10,-6,6,10,6,14,2,1]]
@[reducible] def c10:List FQ.C:=[p [iZ,cl,bz,bZ,e,y,cz,o] [1,-119084,b4,bn,cg,bn,bR,bQ],p [iZ,y,e,bz,bZ,l9,Du,gi] [1,bn,cg,b4,bn,bR,bQ,hn],p [iZ,y,e,bz,bZ,l9,Dv,tF] [1,bn,cg,b4,bn,bR,bQ,hn],p [iZ,y,e,bz,bZ,l9,Dw,tG] [1,bn,cg,b4,bn,bR,bQ,fE],p [iZ,ca,h7,e,b,h8,ef,l9,tH,q,Dx] [3,iM,fb,d4,576768,384512,b4,cY,cW,38912,63603],p [j0,cl,bz,bZ,e,y,cz,o] [1,-645485036,b5,bP,bk,bP,bm,bh],p [j0,y,e,bz,bZ,la,Dy,ew] [1,bP,bk,b5,bP,bm,bh,hl],p [j0,y,e,bz,bZ,la,Dz,lb] [1,bP,bk,b5,bP,bm,bh,hl],p [j0,y,e,bz,bZ,la,DB,lc] [1,bP,bk,b5,bP,bm,bh,jB],p [j0,ca,h7,e,b,h8,ef,la,tH,q,tI] [3,4396282368,db,cO,hB,2085572608,b5,cq,cy,225137152,346490739]]
@[reducible] def c11:List FQ.C:=[p [N,b,fo,c,f,d,e,g,ef,bi,tJ,fP,cA] [1,422828,84804,507632,238320,7748,cg,7748,bn,bR,bQ,91956,88688],p [N,d,gi,b,e,g,c,fo,q,bi,fQ,l,cA] [3,b4,6815,b4,d4,b4,fj,dq,fb,cY,cW,b4,604088],p [N,bA,gi,d,c,DD,cm,g,b,l,bi,fQ,b1] [3,d4,6815,b4,h2,dq,222990,b4,h2,384512,cY,cW,fb],p [N,d,c,ld,d9,g,l,b,e,o,tK,bF,DE] [3,b4,h2,180664,242760,b4,141752,h2,d4,cY,cW,fb,42253],p [N,d1,c,f,ld,d9,bA,b,q,bi,tK,tG] [1,b4,cZ,189530,2726,h0,cg,653824,bn,bR,bQ,46127],p [N,d1,c,f,ld,d9,bA,q,b,bi,dy,DG] [1,b4,cZ,189530,2726,h0,cg,bn,653824,bR,bQ,fE],p [N,d1,c,f,ld,d9,q,bA,b,bi,fQ,eg] [1,b4,cZ,189530,2726,h0,bn,cg,653824,bR,bQ,fE],p [N,dr,ci,g,gj,c,cm,b,d,D,bA,DH,qC] [3,38912,268928,b4,cQ,h2,222990,731264,b4,e1,d4,cY,cW],p [N,b1,DI,qD,cm,bA,d,B,g,bi,hL,c,hM] [1,bn,fj,dP,h0,cg,dM,1154304,dM,bR,bQ,fj,-49035],p [N,qD,j,b,cm,bA,DK,b1,bi,hL,l,hM] [1,bn,fh,b4,h0,cg,b4,bn,bR,bQ,dP,18293],p [N,fp,j,cm,g,bA,qc,d,b1,bi,hN,hO] [3,iM,h2,222990,b4,d4,dq,b4,fb,cY,cW,6815],p [N,l,b,qc,b1,cm,j,bA,DL,bi,hN,hO] [1,dM,b4,bn,bn,h0,fh,cg,b4,bR,bQ,18293],p [N,DM,d,q,cm,bA,l,g,dS,bi,hN,hO] [3,dq,b4,h2,222990,d4,iM,b4,fj,cY,cW,6815],p [N,bA,q,cj,cm,c,lf,b,l,o,dy,dT] [5,ff,dx,b4,1140674,2307840,577536,2307840,768,fJ,e1,-148855],p [N,hP,b,l,dT,bA,cm,j,qE,b1,o,dy] [1,bn,b4,dP,18293,cg,h0,fh,b4,bn,bR,bQ],p [N,lf,bA,cj,b,cm,c,j,bF,o,dy,dT] [5,577536,ff,b4,2308608,1140674,2308608,384512,dx,fJ,e1,-148855],p [N,bA,q,cj,cm,c,lf,b,l,bi,dU,eg] [5,ff,dx,b4,1140674,2307840,577536,2307840,768,fJ,e1,148855],p [N,qF,l,qG,bA,cm,j,hP,b1,bi,dU,b] [1,b4,dP,18293,cg,h0,fh,bn,bn,bR,bQ,b4],p [N,lf,bA,cj,b,cm,c,j,bF,bi,dU,eg] [5,577536,ff,b4,2308608,1140674,2308608,384512,dx,fJ,e1,148855],p [j1,cl,bz,bZ,e,y,cz,o,I] [1,-479792,U,bl,bO,bl,bE,bC,bD],p [j1,y,e,bz,bZ,ey,ez,qH,cH] [1,bl,bO,U,bl,bE,bC,bD,i7],p [j1,y,e,bz,bZ,ey,ez,qI,gk] [1,bl,bO,U,bl,bE,bC,bD,i7],p [j1,y,e,bz,bZ,ey,ez,qJ,gl] [1,bl,bO,U,bl,bE,bC,bD,ih],p [j1,ca,h7,e,b,h8,ef,ey,ez,lg,q,lh] [3,dO,ee,dd,2319360,b3,U,d8,d5,d7,139264,252729],p [j2,cl,bz,bZ,e,y,cz,o,I] [1,-953496,b3,b8,bu,b8,bs,bq,br],p [j2,y,e,bz,bZ,ey,ez,qH,cH] [1,b8,bu,b3,b8,bs,bq,br,ft],p [j2,y,e,bz,bZ,ey,ez,qI,gk] [1,b8,bu,b3,b8,bs,bq,br,ft],p [j2,y,e,bz,bZ,ey,ez,qJ,gl] [1,b8,bu,b3,b8,bs,bq,br,hy],p [j2,ca,h7,e,b,h8,ef,ey,ez,lg,q,lh] [3,6492672,cX,dw,4638720,gS,b3,dm,dp,dl,hA,514377],p [j3,cl,bz,bZ,e,y,cz,o,I] [1,-92387985840,cr,bx,bK,bx,bI,bG,bH],p [j3,y,e,bz,bZ,ey,ez,qH,cH] [1,bx,bK,cr,bx,bI,bG,bH,gF],p [j3,y,e,bz,bZ,ey,ez,qI,gk] [1,bx,bK,cr,bx,bI,bG,bH,gF]]
@[reducible] def c12:List FQ.C:=[p [j3,y,e,bz,bZ,ey,ez,qJ,gl] [1,bx,bK,cr,bx,bI,bG,bH,it],p [j3,ca,h7,e,b,h8,ef,ey,ez,lg,q,lh] [1,209936757760,bx,bK,cr,99716841472,cf,bI,bG,bH,10503074816,16673421826],p [J,b,fo,c,fP,d,e,g,h,q,bc,tL,de] [1,1888840108,461987652,e3,924746804,39346500,bk,39346500,1943710448,bP,bm,bh,487297216],p [J,d,ew,h,b,e,g,c,fo,q,bc,eT,de] [3,b5,jJ,oE,b5,cO,b5,em,jF,db,cq,cy,oM],p [J,bg,ew,b,l,bB,b1,j,bc,eT,DO,DP] [1,bk,jS,b5,gb,g8,bP,e2,bm,bh,b5,bP],p [J,bg,bF,j,bB,g,ew,l,bc,eT,d,tN] [3,cO,db,oW,ht,b5,jJ,em,cq,cy,b5,jF],p [J,bg,ew,b,f,c,tN,bB,DQ,q,bc,eT] [1,bk,jS,oO,2101096448,g7,bP,g8,b5,bP,bm,bh],p [J,d,c,f,gm,d9,g,bg,b,q,o,tO,tP] [3,b5,3353496064,1044658958,1087485170,ht,b5,cO,3353496064,db,cq,cy,231186701],p [J,d1,c,f,gm,d9,bg,b,q,bc,tO,lc] [1,b5,g7,2086196826,14899622,g8,bk,oO,bP,bm,bh,250859951],p [J,d1,c,f,gm,d9,bg,q,b,bc,ds,tQ] [1,b5,g7,2086196826,14899622,g8,bk,bP,oO,bm,bh,jB],p [J,d1,c,f,gm,d9,q,bg,b,bc,eT,dV] [1,b5,g7,2086196826,14899622,g8,bP,bk,oO,bm,bh,jB],p [J,c,tR,l,j,bB,D,gj,bg,qK,ci,j4] [3,633961728,jN,587390208,8158603008,ht,im,633961728,cO,cq,jx,cy],p [J,d,D,q,bB,g,b,c,cU,bg,qK,eU,j4] [3,b5,im,db,ht,b5,em,em,-2489275392,cO,cq,jF,cy],p [J,b1,fN,bg,c,bB,qL,h,bc,hQ,DS,h9] [1,bP,oR,bk,e3,g8,bP,2523737600,bm,bh,b5,jS],p [J,l,qM,b1,h9,bB,g,j,bc,hQ,d,bg] [3,hD,jF,db,jJ,ht,b5,oW,cq,cy,b5,cO],p [J,B,d,c,bB,g,tS,bg,DU,b1,bc,j5,eV] [1,2580265472,936272384,1766030848,g8,936272384,1766030848,bk,1358913536,bP,bm,bh,-134742779],p [J,d,li,bB,g,j,bg,DV,b1,bc,j5,eV] [3,b5,hD,ht,b5,oW,cO,em,db,cq,cy,jJ],p [J,j6,j,b1,bB,l,g,bg,bc,j5,d,eV] [3,jF,oW,db,ht,hD,b5,cO,cq,cy,b5,jJ],p [J,bg,lj,cj,lk,bB,bF,o,ds,j,da] [5,ik,4121159168,b5,gZ,iF,oD,iq,io,os,ro],p [J,qN,l,da,bg,bB,j,gn,b1,o,ds,b] [1,b5,gb,jS,bk,g8,e2,bP,bP,bm,bh,b5],p [J,ll,bg,j,cj,bB,b,c,bF,o,ds,da] [5,oL,ik,7377123328,b5,iF,gZ,gZ,oD,iq,io,ro],p [J,bg,lj,cj,lk,bB,bF,bc,dz,j,dV] [5,ik,4121159168,b5,gZ,iF,oD,iq,io,os,806856295],p [J,qO,l,qP,bg,bB,j,gn,b1,bc,dz,b] [1,b5,gb,jS,bk,g8,e2,bP,bP,bm,bh,b5],p [J,ll,bg,j,cj,bB,b,bF,c,bc,dz,dV] [5,oL,ik,7377123328,b5,iF,gZ,oD,gZ,iq,io,806856295],p [dA,d,e,t,B,bZ,lm,cl,o,I,ca,fR] [3,b6,cN,cB,cB,g1,0x263c3e4dd1da600,g2,bU,bY,cB,g1],p [dA,cl,ca,dr,bZ,e,t,d,y,o,I,hR] [3,g2,cB,b6,ho,cN,cB,b6,ic,bU,bY,bW],p [dA,h,dr,e,d,B,cl,x,o,I,tT] [1,cB,gH,bV,b6,0x4c5ba7c846b7800,rj,bw,bS,bN,cB],p [dA,cl,j,bZ,e,t,jY,ha,cz,dr,o,I] [1,ol,hp,bw,bV,b6,b6,b6,bw,jp,bS,bN],p [dA,ha,qQ,cl,e,t,j,ln,x,o,I] [1,b6,gH,ol,bV,b6,e8,fx,bw,bS,bN],p [dA,ca,ci,e,t,bz,h,x,bc,ds,B,ew] [1,fx,fx,bV,b6,b6,fy,bw,bS,bN,rr,o3],p [dA,ca,ci,e,t,bz,h,x,bc,dz,B,lb] [1,fx,fx,bV,b6,b6,fy,bw,bS,bN,rr,o3],p [dA,ca,ci,e,t,bz,h,x,bc,eT,B,lc] [1,fx,fx,bV,b6,b6,fy,bw,bS,bN,rr,oc]]
@[reducible] def c13:List FQ.C:=[p [dA,B,ca,h7,e,t,h8,x,bc,lg,tI] [1,fy,gH,fx,bV,b6,b6,bw,bS,bN,0x2a6f1cb5b49bda]]
@[reducible] def c14:List FQ.C:=[p [N,j8,eW,c,d,bJ,e,g,l,b,be,bi,tJ,cA] [15,447,1270272,fC,cK,cT,h4,cK,fB,cT,dx,f6,eO,jz],p [N,cA,gi,ty,h,d,e,g,be,eW,y,bi,fQ,DX] [5,442248,81929,1346560,dq,cZ,ff,cZ,dq,dq,cT,fJ,e1,1346560],p [N,cA,gi,c,hb,d,e,g,l,eW,q,bi,fQ,dS] [5,442248,81929,dq,dq,cZ,ff,cZ,iQ,dq,dq,fJ,e1,38144],p [N,b,gi,cP,bJ,eW,c,g,d,l,be,bi,fQ,lo] [15,cT,245787,-98850,cT,1270272,fC,cK,cK,fB,dx,f6,eO,-1425594],p [N,eX,l,d,bJ,eW,gi,g,c,b,be,bi,fQ,lp] [15,ff,fB,cK,cT,1270272,245787,cK,fC,cT,dx,f6,eO,-1392644],p [N,gi,l,d,bJ,tU,eW,g,c,b,be,bi,fQ,tV] [15,245787,fB,cK,cT,h4,1270272,cK,fC,cT,dx,f6,eO,jz],p [N,d,D,b,go,e,g,c,q,DZ,tW,qR,l,cA] [3,b4,e1,b4,211712,d4,b4,fj,fb,187823,cW,cY,b4,604088],p [N,d,D,b,go,e,g,c,q,tX,I0,cA,l,tY] [3,b4,e1,b4,211712,d4,b4,fj,fb,cW,211712,604088,b4,cY],p [N,d,D,b,I1,e,g,c,q,cA,go,qR,l,qC] [3,b4,e1,b4,187823,d4,b4,fj,fb,604088,211712,cY,b4,cW],p [N,d,D,b,go,c,g,l,bA,I2,lq,qR,ci,tZ] [3,b4,e1,469766,72957,h2,b4,b4,d4,cW,fb,cY,46342,68838],p [N,qS,be,y,c,d,e,g,B,cA,V,o,I3,tF] [1,hv,115456,dM,dM,hv,cg,hv,cZ,149992,-115456,bR,bQ,47157],p [N,V,w1,be,f,e,g,I5,cA,I6,y,bi,hL,hM] [1,-394432,48064,dP,dP,cg,96128,442496,707944,663744,962048,bR,bQ,104885],p [N,qD,V,b,w2,cm,hM,c,l,bi,hL,b1,bA] [1,cZ,b4,iJ,b4,458842,hn,fh,b4,bR,bQ,bn,cg],p [N,I7,c,b1,d,hM,cm,g,V,bA,bi,hL,b,j9] [1,124928,dM,bn,67328,3893,54874,67328,-9728,cg,bR,bQ,259584,9728],p [N,cA,d,V,hb,q,e,g,hM,l,c,dS,bi,hL] [5,442248,cZ,jo,dq,dq,ff,cZ,81929,iQ,dq,38144,fJ,e1],p [N,g,V,d,l,e,c,cA,be,y,o,gq,I8] [5,cZ,jo,cZ,iQ,ff,dq,442248,dq,cT,fJ,e1,81929],p [N,B,d,I9,bJ,V,e,g,cA,c,be,bi,hN,hO] [3,1115392,cZ,iQ,iJ,-807936,d4,cZ,1373112,iM,bn,cY,cW,141471],p [N,c,V,b,d,gr,e,cU,g,cA,b1,bi,hN,hO] [5,1346560,jo,iQ,cZ,jo,ff,-499712,cZ,442248,dx,fJ,e1,81929],p [N,V,d,hb,B,e,Ib,c,cA,g,bF,bi,hN,hO] [1,-269312,hv,dM,346112,cg,hA,dM,457704,hv,bn,bR,bQ,47157],p [N,e,h,bJ,cA,bd,bL,B,lr,be,o,dy,dT] [15,h4,1387008,1001728,635544,2883840,462336,5228288,4502016,dx,f6,eO,-446565],p [N,qT,bA,V,c,hP,cm,bL,B,b1,o,dy,dT] [1,fj,cg,iM,fj,bn,612954,dM,bn,bn,bR,bQ,-183691],p [N,j,bA,hb,c,ls,e,V,bL,bF,o,dy,dT] [1,384704,3864,gK,gK,gO,2726,b4,115392,bn,bR,bQ,hn],p [N,be,h,gs,bL,e,cA,f,y,o,dy,lr,dT] [3,cK,fb,576768,dM,d4,834488,1460992,3922944,cY,cW,1961472,-89313],p [N,V,bd,cU,b,cm,c,bA,q,o,dy,gr,dT] [1,38400,hv,-423168,hA,151130,dM,cg,bn,bR,bQ,38400,hn],p [N,e,h,bJ,cA,bd,lr,bL,B,be,bi,dU,eg] [15,h4,1387008,1001728,635544,2883840,4502016,462336,5228288,dx,f6,eO,446565],p [N,qU,bA,V,c,hP,cm,bL,B,b1,bi,dU,eg] [1,fj,cg,iM,fj,bn,612954,dM,bn,bn,bR,bQ,183691],p [N,j,bA,hb,c,ls,e,V,bL,bF,bi,dU,eg] [1,384704,3864,gK,gK,gO,2726,b4,115392,bn,bR,bQ,fE],p [N,bL,h,gs,be,e,cA,f,y,bi,dU,lr,eg] [3,dM,fb,576768,cK,d4,834488,1460992,3922944,cY,cW,1961472,89313],p [N,c,bd,bA,cU,cm,b,V,q,bi,dU,gr,eg] [1,dM,hv,cg,-423168,151130,hA,38400,bn,bR,bQ,38400,fE],p [N,Ic,V,bL,b,c,cm,bA,bd,be,bi,fQ,q] [1,fE,149504,55552,hA,324864,151130,cg,42752,17152,bR,bQ,25600],p [N,b,V,l,cP,bJ,Id,g,c,d,be,bi,gq,lo] [15,cT,-1270272,fB,-98850,cT,245787,cK,fC,cK,dx,f6,eO,-1425594],p [N,d,be,cP,V,l,g,lo,c,y,o,gq,If] [5,cZ,dq,-32950,jo,iQ,cZ,-475198,dq,cT,fJ,e1,81929]]
@[reducible] def c15:List FQ.C:=[p [N,Ig,b,bL,cP,c,V,lo,bd,be,bi,gq,q] [1,fE,hA,55552,-6590,324864,149504,151130,42752,17152,bR,bQ,25600],p [N,b,eX,l,Ih,bJ,V,g,c,d,be,bi,gq,lp] [15,cT,ff,fB,245787,cT,-1270272,cK,fC,cK,dx,f6,eO,-1392644],p [N,eX,b,be,l,V,bd,g,c,bJ,d,o,gq,lp] [3,cg,45912,bn,639056,-122968,163858,178626,168880,45912,178626,cY,cW,-16356],p [N,Ii,lp,b,bL,V,c,bA,bd,be,bi,gq,q] [1,fE,151130,hA,55552,149504,324864,cg,42752,17152,bR,bQ,25600],p [N,be,V,l,b,tU,bL,g,c,d,y,bi,gq,tV] [3,204897,40890,193394,491574,d4,81929,178626,696471,178626,383523,cY,cW,3176],p [M,b,fo,c,f,d,e,g,ef,w,i,hS,fP,ba] [1,1686148,336972,2023120,945872,32844,bO,32844,bl,bE,bC,bD,370460,352846],p [M,d,cH,b,e,g,c,fo,q,w,i,cM,l,ba] [3,U,26716,U,dd,U,dZ,df,ee,d8,d5,d7,U,2407714],p [M,fp,r,d,A,g,j,b1,w,I,cM,cH,qd] [3,dO,dd,U,890424,U,hC,ee,d8,d5,d7,26716,df],p [M,r,cH,j,b,c,qd,A,Ij,b1,w,I,cM] [1,bO,73332,du,bj,du,bl,eI,U,bl,bE,bC,bD],p [M,r,cH,l,Ik,A,g,q,d,w,I,cM,dS] [3,dd,26716,dO,df,890424,U,hC,U,d8,d5,d7,dZ],p [M,d,c,dB,d9,g,l,b,e,o,i,hT,bF,lu] [3,U,hC,722210,963294,U,582946,hC,dd,d8,d5,d7,ee,168647],p [M,d1,c,f,dB,d9,r,b,q,w,i,hT,gl] [1,U,bj,765800,7320,eI,bO,2623488,bl,bE,bC,bD,185069],p [M,d1,c,f,dB,d9,r,q,b,w,i,bf,lv] [1,U,bj,765800,7320,eI,bO,bl,2623488,bE,bC,bD,ih],p [M,d1,c,f,dB,d9,q,r,b,w,i,cM,cb] [1,U,bj,765800,7320,eI,bl,bO,2623488,bE,bC,bD,ih],p [M,dr,ci,g,gj,c,A,b,d,D,ja,r,hU,eA] [3,139264,1090048,U,hI,hC,890424,2914816,U,106864,d5,dd,d8,d7],p [M,qV,b1,w4,dg,A,g,j,d,r,w,i,e5] [3,dO,ee,4917248,26716,890424,U,hC,U,dd,d8,d5,d7],p [M,gu,r,b1,tr,c,A,g,d,w,i,e5,B,dg] [1,dv,bO,bl,dZ,dZ,eI,du,du,bE,bC,bD,jL,-195980],p [M,l,gu,dg,b,A,j,b1,r,w,i,e5,w5] [1,dv,bl,73332,U,eI,eH,bl,bO,bE,bC,bD,U],p [M,b,w5,q,r,A,l,Im,w,i,e5,dS,dg] [1,U,U,eH,bO,eI,du,bl,bE,bC,bD,bj,73332],p [M,b1,g,d,hV,A,r,B,Io,w,I,dC,c,dh] [1,bl,du,du,dv,eI,bO,jL,dZ,bE,bC,bD,dZ,-195980],p [M,hV,r,A,j,w6,b1,b,w,I,dC,l,dh] [1,bl,bO,eI,eH,U,bl,U,bE,bC,bD,dv,73332],p [M,l,b,bb,A,j,dD,b1,o,i,bf,ct,r] [1,dv,U,73332,eI,eH,U,bl,bE,bC,bD,bl,bO],p [M,l,b,bb,eY,q,dD,A,dS,o,i,bf,r] [1,du,U,73332,bl,eH,U,eI,bj,bE,bC,bD,bO],p [W,b,fo,c,fP,d,e,g,h,q,w,i,hS,ba] [1,2753220,685836,b8,1342684,67852,bu,67852,2821072,b8,bs,bq,br,730398],p [W,d,cH,h,b,e,g,c,fo,q,w,i,cM,ba] [3,b3,57998,gS,b3,dw,b3,cX,dn,cX,dm,dp,dl,4876562],p [W,d,c,f,dB,d9,g,r,b,q,o,i,hT,lu] [3,b3,4946432,1467940,1624540,jC,b3,dw,4946432,cX,dm,dp,dl,335671],p [W,d1,c,f,dB,d9,r,b,q,w,i,hT,gl] [1,b3,bX,3066380,26100,fL,bu,5256704,b8,bs,bq,br,369597],p [W,d1,c,f,dB,d9,r,q,b,w,i,bf,lv] [1,b3,bX,3066380,26100,fL,bu,b8,5256704,bs,bq,br,hy],p [W,d1,c,f,dB,d9,q,r,b,w,i,cM,cb] [1,b3,bX,3066380,26100,fL,b8,bu,5256704,bs,bq,br,hy],p [W,gj,D,g,eU,c,A,b,d,ja,r,hU,eA] [3,926976,231992,b3,2473216,cX,jC,926976,b3,dp,dw,dm,dl],p [W,B,d,w7,A,g,jb,r,c,b1,w,i,e5,dg] [1,3863040,jA,2627072,fL,jA,2009088,bu,2627072,b8,bs,bq,br,-199590],p [W,qV,b1,w4,dg,A,g,j,d,r,w,i,e5] [3,cX,cX,5254144,57998,jC,b3,6800384,b3,dw,dm,dp,dl]]
@[reducible] def c16:List FQ.C:=[p [W,l,gu,b1,dg,A,g,j,w,i,e5,d,r] [3,5254144,dn,cX,57998,jC,b3,6800384,dm,dp,dl,b3,dw],p [W,j,hV,A,b1,w6,r,l,w,I,dC,b,dh] [1,d6,b8,fL,b8,b3,bu,g6,bs,bq,br,b3,il],p [W,l,bF,hW,A,g,j,r,w,I,dC,d,dh] [3,cX,cX,dn,jC,b3,6800384,dw,dm,dp,dl,b3,57998],p [W,r,bF,cj,A,fp,ct,o,i,bf,j,bb] [1,bu,b8,309248,1828876,2163712,927232,bs,bq,br,d6,ft],p [W,c,A,bb,r,fq,j,fN,lw,b1,o,i,bf] [1,b8,fL,il,bu,b8,bX,ir,b3,b8,bs,bq,br],p [W,eY,r,cj,c,A,j,b1,o,i,bf,hc,bb] [1,1339392,bu,721408,gN,3477516,2267648,b8,bs,bq,br,gN,-753574],p [W,l,b,bb,A,j,dD,b1,o,i,bf,ct,r] [1,g6,b3,il,fL,d6,b3,b8,bs,bq,br,b8,bu],p [W,r,cj,eY,A,fp,bF,o,i,bf,j,bb] [1,bu,309248,927232,1828876,1236480,b8,bs,bq,br,d6,ft],p [W,l,b,bb,eY,q,dD,A,dS,o,i,bf,r] [1,b8,b3,il,b8,d6,b3,fL,bX,bs,bq,br,bu],p [W,r,bF,cj,A,fp,ct,w,i,bM,j,cb] [1,bu,b8,309248,1828876,2163712,927232,bs,bq,br,d6,hy],p [W,l,gv,gw,A,j,ct,b1,w,i,bM,b,r] [1,g6,b3,il,fL,d6,b8,b8,bs,bq,br,b3,bu],p [W,c,r,j,cj,hX,A,eY,bF,w,i,bM,cb] [1,gN,bu,2267648,721408,gN,3477516,1339392,b8,bs,bq,br,753574],p [dE,bz,d,e,t,B,bZ,lm,f,o,I,bJ,ca,fR] [1,119871184,537342736,cv,894457072,894457072,1206240016,871791376,180228400,cx,cu,cw,894457072,1148093200],p [dE,ca,cl,dr,bz,bZ,e,t,d,y,o,I,bJ,hR] [3,2863599616,-360456800,cR,900298752,2006691840,d3,2863599616,cR,3664502784,cE,cF,cC,d0],p [dE,tR,h,dr,e,d,B,cl,ef,x,o,I,bJ,tT] [1,oJ,4480391168,2400796672,cv,cR,5405997056,-1374785056,dH,cL,cx,cu,cw,4480391168],p [dE,cl,j,bz,bZ,e,t,jY,ha,cz,dr,o,I,bJ] [1,357114336,3532496896,oJ,oN,cv,cR,cR,cR,cL,1766248448,cx,cu,cw],p [dE,ha,qQ,d,cl,e,t,j,ln,fS,x,o,I,bJ] [1,1281750016,2400796672,ot,507164128,cv,1281750016,gV,818947072,iB,oN,cx,cu,cw],p [dE,ca,B,bZ,e,t,bz,h,ci,x,w,i,bf,cH] [1,iE,210298880,iB,cv,cR,cD,821049344,iE,cL,cx,cu,cw,o6],p [dE,ca,ci,bZ,e,t,bz,h,x,w,i,bM,B,gk] [1,iE,iE,iB,cv,cR,cD,821049344,cL,cx,cu,cw,210298880,o6],p [dE,ca,ci,bZ,e,t,bz,h,x,w,i,cM,B,gl] [1,iE,iE,iB,cv,cR,cD,821049344,cL,cx,cu,cw,210298880,268671368],p [dE,f,ca,h7,e,t,B,h8,ef,x,w,i,Ip,lh] [1,oJ,jD,jQ,cv,cR,530315264,1615605760,dH,cL,cx,cu,cw,187145654],p [b2,b,fo,f,fP,d,e,g,h,q,w,i,hS,ba] [1,267489565656,66693687304,ed,130578686952,6332191752,bK,6332191752,334183252960,bx,bI,bG,bH,71254322524],p [b2,d,cH,h,b,e,g,f,fo,q,w,i,cM,ba] [1,cf,oz,fz,cf,bK,cf,ed,ju,bx,bI,bG,bH,ow],p [b2,d,c,f,dB,d9,g,r,b,q,o,i,hT,lu] [1,cf,fz,172868755199,52160592129,er,cf,bK,fz,bx,bI,bG,bH,10881557246],p [b2,d1,c,f,dB,d9,r,b,q,w,i,hT,gl] [1,cr,ce,rz,jE,er,bK,gX,bx,bI,bG,bH,35810767614],p [b2,d1,c,f,dB,d9,r,q,b,w,i,bf,lv] [1,cr,ce,rz,jE,er,bK,bx,gX,bI,bG,bH,it],p [b2,d1,c,f,dB,d9,q,r,b,w,i,cM,cb] [1,cr,ce,rz,jE,er,bx,bK,gX,bI,bG,bH,it],p [b2,j,D,d,lq,A,g,ef,c,ja,r,hU,dr,eA] [1,212902400512,14875150416,42312125952,37722611200,er,42312125952,22638884352,37722611200,bG,bK,bI,ed,bH],p [b2,l2,c,b,f,A,g,d,q,ja,r,hU,D,eA] [1,ju,fz,fz,114809431040,er,cf,cf,bx,bG,bK,bI,iK,bH],p [b2,f,d,w7,A,g,jb,r,c,b1,w,i,e5,dg] [7,123997323264,rA,661319497728,406415269113,rA,rF,28516095475,661319497728,422530468864,41366601472,825254822,29665466026,-42284460788],p [b2,gu,d,b,r,A,g,dg,q,w,i,e5,h,c] [1,ju,cf,fz,bK,er,cf,oz,bx,bI,bG,bH,114809431040,jK],p [b2,r,b1,hV,A,g,j,l,w,I,dC,d,dh] [1,bK,bx,ju,er,cf,220439832576,jK,bI,bG,bH,cf,oz]]
@[reducible] def c17:List FQ.C:=[p [b2,f,bF,hW,A,g,j,r,w,I,dC,d,dh] [1,ed,bx,ju,er,cf,220439832576,bK,bI,bG,bH,cf,oz],p [b2,fN,r,j,f,lx,A,bb,lw,b1,o,i,bf] [1,cr,bK,gU,oV,bx,er,oq,cr,bx,bI,bG,bH],p [b2,f,r,cj,A,eY,j,bF,o,i,bf,bb] [5,25604527104,f8,cr,888597669627,451382739968,2099367577600,301807477760,fc,eL,eG,-115484982300],p [b2,r,b,bb,A,q,dD,f,dS,o,i,bf,ct] [1,bK,cr,oq,er,gU,cr,oV,ce,bI,bG,bH,bx],p [b2,ly,h,b,A,f,r,bd,cj,w,i,cM,q] [3,et,oy,oy,ep,jt,g5,225691369984,44606883328,dL,dR,dJ,f7],p [b2,lz,eZ,b,h,f,cj,r,bd,w,i,ch,q] [3,et,ep,oy,oy,jt,44606883328,g5,225691369984,dL,dR,dJ,f7],p [J,fP,eW,c,d,b,e,g,h,be,y,bc,tL,de] [1,771500,461987652,e3,501334152,1543000,bk,501334152,56413340,461987652,963321804,bm,bh,487297216],p [J,bg,ew,c,fN,Iq,bB,h,eW,be,bc,eT,Is] [1,bk,134545413,e3,3832760832,1183666688,125980762,2382857216,gJ,gJ,bm,bh,gJ],p [J,be,ew,cP,eW,c,g,d,h,y,bc,eT,lA] [1,eK,iP,-28936558,eK,e3,dc,dc,fK,fM,bm,bh,rm],p [J,eX,h,d,eW,ew,g,c,be,y,bc,eT,lB] [3,bk,165073920,ou,1386425856,268350351,ou,em,1386425856,2891354112,cq,cy,-1520690564],p [J,ew,h,d,qX,eW,g,c,be,y,bc,eT,w8] [1,iP,fK,dc,bk,eK,dc,e3,eK,fM,bm,bh,iz],p [J,d,D,h,b,go,e,g,c,q,It,w9,lC,de] [3,b5,im,oE,b5,jx,cO,b5,em,db,1029195871,cy,cq,oM],p [J,d,D,h,b,go,e,g,c,q,lD,Iu,de,lE] [3,b5,im,oE,b5,jx,cO,b5,em,db,cy,jx,oM,cq],p [J,d,D,h,b,wa,e,g,c,q,de,go,lC,j4] [3,b5,im,oE,b5,1029195871,cO,b5,em,db,oM,jx,cq,cy],p [J,d,D,b,go,c,g,bg,q,Iw,eU,lC,gj,wb] [3,b5,im,204408003,394625085,em,b5,cO,812535930,cy,1293765827,cq,227693763,355275750],p [J,be,y,c,d,e,g,h,de,V,o,Ix,lb] [1,eK,fM,e3,dc,bk,dc,fK,iz,o9,bm,bh,iP],p [J,h,fN,b1,bg,qL,bB,c,V,bc,hQ,w2,h9] [1,2523737600,oR,bP,bk,g7,2493314138,e3,b5,bm,bh,b5,hl],p [J,Iy,be,w1,h9,e,g,j,Iz,b,V,bc,hQ,qL] [1,484575972,gJ,77458660,134545413,bk,154917320,2480139888,1028749368,732951664,-218339044,bm,bh,547997696],p [J,qM,d,V,hb,h9,e,g,j,de,bF,bc,hQ,c] [1,34390400,oX,-441507712,oT,86011077,bk,oX,510288512,446337336,bP,bm,bh,oT],p [J,be,qM,V,b,h9,bB,c,cU,bc,hQ,gr,bg] [1,gJ,g7,b5,3958117376,hl,2493314138,2915331072,-125356544,bm,bh,1183666688,bk],p [J,g,V,d,h,e,c,de,be,y,o,gx,wc] [1,dc,o9,dc,fK,bk,e3,iz,eK,fM,bm,bh,iP],p [J,V,d,hb,g,e,j6,bF,c,j,bc,j5,de,eV] [1,-441507712,oX,oT,oX,bk,34390400,bP,oT,510288512,bm,bh,446337336,86011077],p [J,c,bg,bB,j6,b,cU,be,V,bc,j5,gr,eV] [1,2915331072,bk,2493314138,g7,3958117376,-125356544,gJ,b5,bm,bh,1183666688,hl],p [J,bg,q,cj,bB,l,ll,j9,lF,o,ds,da] [5,ik,os,b5,iF,gZ,oL,q0,q0,iq,io,ro],p [J,e,h,bJ,B,bd,lG,bL,f,be,o,ds,da] [1,bk,327508566,186628182,1708679254,b5,1275162284,109169522,758875450,gJ,bm,bh,hl],p [J,qY,bg,c,V,bB,gn,f,bL,b1,o,ds,da] [1,e2,bk,e2,oR,3056835674,bP,776549376,ii,bP,bm,bh,-894084987],p [J,j,bg,lk,lj,bB,V,bL,bF,o,ds,da] [3,8792564736,cO,hD,2264138240,3308797198,hB,b5,db,cq,cy,rl],p [J,be,h,gs,bL,e,de,f,y,o,ds,lG,da] [3,7524641280,db,hB,1465427456,cO,4551675560,11094579712,21306000384,cq,cy,10653000192,rl],p [J,cU,bd,b,V,bB,bg,c,q,o,ds,gr,da] [3,-3729565696,g7,gM,oZ,jG,cO,em,db,cq,cy,oZ,rl],p [J,bg,q,cj,bB,l,ll,j9,lF,bc,dz,dV] [5,ik,os,b5,iF,gZ,oL,q0,q0,iq,io,806856295],p [J,e,h,bJ,B,bd,lG,bL,be,f,bc,dz,dV] [1,bk,327508566,186628182,1708679254,b5,1275162284,109169522,gJ,758875450,bm,bh,jB],p [J,qZ,bg,c,V,bB,gn,f,b1,bL,bc,dz,dV] [1,e2,bk,e2,oR,3056835674,bP,776549376,bP,ii,bm,bh,894084987]]
@[reducible] def c18:List FQ.C:=[p [J,j,bg,lk,lj,bB,V,bL,bF,bc,dz,dV] [3,8792564736,cO,hD,2264138240,3308797198,hB,b5,db,cq,cy,iy],p [J,bL,h,gs,be,e,de,f,y,bc,dz,lG,dV] [3,1465427456,db,hB,7524641280,cO,4551675560,11094579712,21306000384,cq,cy,10653000192,iy],p [J,V,bd,b,cU,bB,bg,c,q,bc,dz,gr,dV] [3,oZ,g7,gM,-3729565696,jG,cO,em,db,cq,cy,oZ,iy],p [J,wd,bL,b,cj,bB,V,bg,bd,c,bc,eT,q] [3,iy,314419968,gM,152862592,jG,943259904,cO,1420786048,gM,cq,cy,db],p [J,be,V,h,cP,wf,g,c,d,y,bc,gx,lA] [1,eK,o9,fK,-28936558,iP,dc,e3,dc,fM,bm,bh,rm],p [J,d,be,cP,V,h,g,lA,c,y,o,gx,wg] [1,dc,eK,-28936558,o9,fK,dc,rm,e3,fM,bm,bh,iP],p [J,hY,b,bL,cP,c,V,lA,bd,cj,bc,gx,q] [3,iy,gM,314419968,-86809674,gM,943259904,jG,1420786048,152862592,cq,cy,db],p [J,be,eX,h,wh,V,g,c,d,y,bc,gx,lB] [3,1386425856,bk,165073920,268350351,-1386425856,ou,em,ou,2891354112,cq,cy,-1520690564],p [J,lB,b,be,l,V,bd,g,c,bg,d,o,gx,bJ] [3,-118425250,248183768,bP,302343248,-670824920,894501170,q5,919008688,cO,q5,cq,cy,248183768],p [J,wi,lB,b,bL,V,c,bg,bd,cj,bc,gx,q] [3,iy,jG,gM,314419968,943259904,gM,cO,1420786048,152862592,cq,cy,db],p [J,be,V,l,bd,qX,g,c,d,y,bc,gx,w8] [3,670824920,-670824920,550527016,894501170,cO,q5,670824920,q5,744551304,cq,cy,31615576],p [dA,cl,wj,ca,qr,h,e,t,b,x,o,I,gr] [1,-0x26a7af697a62208,b6,gH,hp,gH,bV,b6,e8,bw,bS,bN,b6],p [dA,d,lH,ca,cl,e,t,b,lI,cz,x,o,I,bZ] [3,b6,0x5f80fc2406e4000,0x5f80fc2406e4000,0x62eb2914a05a9e8,cN,cB,cB,cB,fw,0x9843fc43197a00,bU,bY,fw],p [dA,lI,ca,cl,x,e,t,b,l,d,o,I,lH] [3,g1,g3,0x6c9aa815dd6e1e8,bW,cN,cB,ic,fw,b6,bU,bY,g3],p [dA,lI,ca,cl,e,t,bz,l,x,o,I,d,lH] [1,rv,ia,0xaac72379ee95f8,bV,ia,rD,0x7ff069eca3cc00,bw,bS,bN,rB,ia],p [dA,lI,ca,cl,e,t,d,l,bz,x,o,I,lH] [1,rv,ia,0xaac72379ee95f8,bV,ia,rB,0x7ff069eca3cc00,rD,bw,bS,bN,ia],p [b9,b,lJ,f,fP,d,e,t,h,x,cn,wl,dW] [1,0x1d4e7538ad8c660,0xa9bc72d6d26f68,fl,93536006709997000,4663922046077800,bV,0x16d7220974a8498,0x3ec15e6f8f5ba60,bw,bS,bN,0xb5753985f7300a],p [b9,d,ew,h,b,e,t,f,lJ,x,cn,lK,dW] [3,b6,rw,g3,fw,cN,cB,gI,g1,bW,bU,bY,od],p [b9,d,c,f,gm,gy,t,cI,b,x,I,wn,tP] [3,b6,g3,0x82f590a80ed0511,0x18c3d91b98e72ef,ib,cB,cN,ic,bW,bU,bY,0x5313a0296a1b72],p [b9,d1,c,f,gm,gy,t,cI,b,x,cn,wn,lc] [1,b6,e8,rs,oe,jr,b6,bV,e8,bw,bS,bN,0x5b5c8825d2a126],p [b9,d1,c,f,gm,gy,t,x,cI,b,cn,hZ,tQ] [1,b6,e8,rs,oe,jr,b6,bw,bV,e8,bS,bN,oc],p [b9,d1,c,f,gm,gy,t,cI,b,x,cn,lK,dV] [1,b6,e8,rs,oe,jr,b6,bV,e8,bw,bS,bN,oc],p [b9,dr,j,f,D,dt,t,ha,x,cI,jc,gz] [1,fx,e8,0x745a55c4129c00,ol,jr,b6,b6,bw,bV,bS,bN],p [b9,ef,D,f,fR,dt,t,q,h,cI,jc,gj,dS,gz] [1,b6,ol,fl,bw,jr,b6,gH,gH,bV,bS,fx,e8,bN],p [b9,l2,c,b,f,dt,t,d,x,cI,jc,D,gz] [3,g1,g3,ic,0x67212c3105bbc00,ib,cB,b6,bW,cN,bU,g2,bY],p [b9,li,hR,d,j,dt,t,f,cI,cn,he,h,eV] [3,g1,bW,b6,ic,ib,cB,gI,cN,bU,bY,cB,rw],p [b9,j6,d,cI,fR,dt,t,q,f,dS,c,cn,he,eV] [3,g1,b6,cN,bW,ib,cB,ic,0x2db12f1dc536400,ho,cB,bU,bY,rw]]
@[reducible] def c19:List FQ.C:=[p [N,D,l,d,bJ,gA,e,g,c,b,be,IC,tW,r0,cA] [15,983148,fB,cK,cT,317568,h4,cK,fC,cT,dx,198123,eO,f6,jz],p [N,D,l,d,bJ,gA,e,g,c,b,be,tX,ID,cA,tY] [15,983148,fB,cK,cT,317568,h4,cK,fC,cT,dx,eO,317568,jz,f6],p [N,D,l,d,bJ,IF,e,g,c,b,be,cA,gA,r0,qC] [15,983148,fB,cK,cT,198123,h4,cK,fC,cT,dx,jz,317568,f6,eO],p [N,D,l,d,bJ,gA,b,g,c,bA,be,IG,o,r0,tZ] [15,983148,fB,cK,cT,317568,cT,cK,fC,h4,dx,eO,47217,72228,1425594],p [N,q,bA,ls,c,j9,b0,bv,z,lF,o,dy,e,dT] [1,gO,3864,gO,gK,307744,gK,115392,b4,307744,bR,bQ,2726,hn],p [N,V,j,l,b,cm,gs,bA,di,dj,o,dy,hP,dT] [1,96128,fh,dP,b4,266586,96128,cg,eJ,eJ,bR,bQ,173184,hn],p [N,bA,bJ,bL,cm,b,f0,j,di,dj,o,dy,V,dT] [3,d4,cQ,gO,453390,576896,346240,1962112,cQ,cQ,cY,cW,576768,-89313],p [N,l,cA,gB,j,b,e,V,qE,di,dj,o,dy,dT] [1,dP,73192,bn,fh,b4,cg,-77056,dP,eJ,eJ,bR,bQ,56821],p [N,qE,V,c,gB,dT,e,j,di,dj,o,dy,b,cA] [1,dP,-77056,dP,bn,56821,cg,b4,eJ,eJ,bR,bQ,fh,73192],p [N,q,bA,ls,c,j9,b0,bv,z,lF,bi,dU,e,eg] [1,gO,3864,gO,gK,307744,gK,115392,b4,307744,bR,bQ,2726,fE],p [N,gs,j,bA,l,cm,b,V,di,dj,bi,dU,hP,eg] [1,96128,fh,cg,dP,266586,b4,96128,eJ,eJ,bR,bQ,173184,fE],p [N,bA,bJ,bL,cm,b,f0,j,di,dj,bi,dU,V,eg] [3,d4,cQ,gO,453390,576896,346240,1962112,cQ,cQ,cY,cW,576768,89313],p [N,l,cA,gB,b,e,V,qF,di,dj,bi,dU,j,qG] [1,dP,73192,bn,b4,cg,-77056,dP,eJ,eJ,bR,bQ,fh,56821],p [N,V,c,gB,qF,e,qG,j,di,dj,bi,dU,b,cA] [1,-77056,dP,bn,dP,cg,56821,b4,eJ,eJ,bR,bQ,fh,73192],p [M,fP,e6,c,d,cc,e,g,l,b,b0,w,i,hS,ba] [1,644,336972,573856,369816,235596,bO,369816,503392,236884,g4,bE,bC,bD,352846],p [M,B,cH,c,d,cc,e,g,b0,e6,IH,w,I,cM,ba] [3,4473856,565340,dO,bj,2927616,dd,bj,bl,dO,fI,d8,d5,d7,5500194],p [M,ba,cH,cU,b,d,e,g,dX,e6,b1,w,I,cM,c] [5,gL,fH,-2015232,fI,bj,eE,bj,hm,df,1520640,eF,es,el,5386240],p [M,ba,cH,c,jd,d,e,g,B,e6,II,w,I,cM,bF] [3,5500194,565340,dO,dO,bj,dd,bj,4169728,dO,fI,d8,d5,d7,ee],p [M,b,cH,cP,cc,e6,c,g,d,l,b0,w,I,cM,dY] [5,dI,fH,-121450,dI,df,gR,bj,bj,gP,gW,eF,es,el,-1886968],p [M,eX,l,d,cc,e6,cH,g,c,b,b0,w,I,cM,eZ] [15,eE,7566336,iA,hE,5056512,976332,iA,8592384,hE,1520640,456330,20235,325605,-5539454],p [M,cH,l,d,cc,je,e6,g,c,b,b0,w,I,cM,lL] [5,fH,gP,bj,dI,eE,df,bj,gR,dI,gW,eF,es,el,gL],p [M,b,cH,r,c,cc,e6,g,d,l,b0,w,i,cM,fT] [5,dI,fH,eE,gR,dI,df,bj,bj,gP,gW,eF,es,el,1886968],p [M,d,D,b,eh,e,g,c,q,r1,bo,i0,f1,l,ba] [3,U,106864,U,842752,dd,U,dZ,ee,751486,d5,d7,d8,U,2407714],p [M,d,D,b,eh,e,g,c,q,i1,r2,ba,f2,l,fU] [3,U,106864,U,842752,dd,U,dZ,ee,d7,838705,2407714,d5,U,d8],p [M,d,D,b,jf,e,g,c,q,ba,eh,f2,f1,l,eA] [3,U,106864,U,747439,dd,U,dZ,ee,2407714,842752,d5,d8,U,d7],p [M,d,D,b,eh,c,g,l,r,r3,lq,f2,f1,ci,fT] [3,U,106864,1877272,290676,hC,U,U,dd,d7,ee,d5,d8,191768,272280],p [M,qS,b0,y,c,d,e,g,B,ba,z,o,i,r4,gk] [3,bj,dv,dO,dO,bj,dd,bj,iA,1799458,-1381376,d8,d5,d7,565340],p [M,gu,dg,q,cU,b,A,r,z,w,i,e5,dX,c] [1,bj,i7,bl,-1077248,fI,ip,bO,U,bE,bC,bD,U,2927616],p [M,ba,q,h,d,e,g,fp,jd,z,dS,w,i,e5,dg] [5,gL,df,df,bj,eE,bj,5386240,df,hm,164864,eF,es,el,fH],p [M,g,z,d,l,e,c,ba,b0,y,o,bo,ch,lM] [5,bj,hm,bj,fI,eE,df,gL,df,hE,eF,es,el,fH],p [M,f3,g,b0,lN,z,e,f,ba,IK,y,w,I,dC,dh] [1,193280,386560,dv,1767936,-1574656,bO,dv,2828214,2651904,3840000,bE,bC,bD,418676],p [M,c,z,hV,r5,r,A,l,b,w,I,dC,b1,dh] [1,eH,U,bj,U,bO,ip,U,2927616,bE,bC,bD,bl,i7]]
@[reducible] def c20:List FQ.C:=[p [M,z,b1,d,c,A,g,hW,r,fV,w,I,dC,b,dh] [1,-34816,bl,dM,du,227176,dM,503808,bO,34816,bE,bC,bD,1042432,14708],p [M,f,z,d,e,g,lO,ba,b1,w,I,dC,B,dh] [1,2293760,hm,dv,bO,dv,df,3049910,bl,bE,bC,bD,df,570740],p [M,g,z,d,jd,c,e,l,ba,dS,w,I,dC,q,dh] [5,bj,hm,bj,df,df,eE,fI,gL,164864,eF,es,el,df,fH],p [M,fV,r,l,q,b,A,dD,i2,o,i,bf,bb,eY] [1,h3,bO,du,eH,U,eI,U,h3,bE,bC,bD,73332,bl],p [M,z,r,j,fq,gC,A,bv,b0,o,i,bf,h,bb] [3,2319360,dd,5855232,4410368,4106240,2031160,874496,bl,d8,d5,d7,bl,-359844],p [M,r,z,c,A,ct,hc,B,b1,o,i,bf,bv,bb] [1,bO,dO,dZ,2451304,bl,dZ,bl,bl,bE,bC,bD,du,-734604],p [M,c,r,z,ct,bv,A,hc,B,bF,o,i,bf,bb] [1,dZ,bO,dO,bl,du,2451304,dZ,bl,bl,bE,bC,bD,-734604],p [M,c,cU,z,A,b,r,ct,q,o,i,bf,dX,bb] [1,2927616,-1077248,U,ip,fI,bO,bj,bl,bE,bC,bD,U,i7],p [M,z,r,cc,j,gC,e,c,bv,b0,w,i,bM,cb] [1,U,16970,513280,1438464,h3,7320,614656,462592,g4,bE,bC,bD,ih],p [M,r,j,l,z,A,ct,b1,w,i,bM,bv,cb] [3,dd,6463488,4917248,2319360,2436664,ee,ee,d8,d5,d7,U,359844],p [M,c,r,B,ct,z,A,bv,hX,bF,w,i,bM,cb] [1,dZ,bO,bl,bl,dO,2451304,du,dZ,bl,bE,bC,bD,734604],p [M,e,gv,gw,z,j,l,b0,dS,w,i,bM,b,r] [1,7320,h3,111348,-152064,2002432,du,dK,dK,bE,bC,bD,U,16970],p [M,cc,bd,hf,bv,B,e,r,b0,w,i,bM,gC,cb] [1,354816,545024,228096,76032,126976,7320,16970,g4,bE,bC,bD,h3,ih],p [M,ly,bv,b,b0,A,z,r,bd,c,w,i,cM,q] [27,3238596,6020096,33306624,1799168,16455672,16261120,655830,jL,35105792,821394,36423,586089,2813952],p [M,b,z,l,cP,cc,lP,g,c,d,b0,w,i,ch,dY] [5,dI,hm,gP,-121450,dI,fH,bj,gR,bj,gW,eF,es,el,-1886968],p [M,d,b0,cP,z,l,g,dY,c,y,o,i,ch,lQ] [5,bj,df,-121450,hm,fI,bj,-1886968,df,hE,eF,es,el,fH],p [M,ei,b,bv,cP,c,z,dY,bd,b0,w,i,ch,q] [27,3238596,33306624,6020096,-655830,35105792,16261120,16455672,jL,1799168,821394,36423,586089,2813952],p [M,b,eX,l,lR,cc,z,g,c,d,b0,w,i,ch,eZ] [15,hE,eE,7566336,976332,hE,-5056512,iA,8592384,iA,1520640,456330,20235,325605,-5539454],p [M,eX,b,b0,l,z,bd,g,c,cc,d,o,bo,ch,eZ] [3,bO,186464,bl,2554688,-490592,650888,719688,677056,186464,719688,d8,d5,d7,-66470],p [M,lz,eZ,b,bv,z,c,r,bd,b0,w,i,ch,q] [27,3238596,16455672,33306624,6020096,16261120,35105792,655830,jL,1799168,821394,36423,586089,2813952],p [M,b0,z,l,b,je,bv,g,c,d,y,w,i,ch,lL] [3,816036,160296,788488,1952664,dd,fH,719688,2768700,719688,1535724,d8,d5,d7,17890],p [W,j8,e6,c,d,e,g,h,b0,y,w,i,hS,ba] [5,7247,dn,fd,bX,fD,bX,fe,dn,fk,fF,fi,f9,hF],p [W,d,cH,c,h,e,g,b0,e6,y,w,I,cM,ba] [5,bX,iH,fd,fe,fD,bX,dn,dn,fk,fF,fi,f9,hF],p [W,b0,cH,r,c,e6,g,d,h,y,w,i,cM,fT] [5,dn,iH,fD,fd,dn,bX,bX,fe,fk,fF,fi,f9,3840964],p [W,d,D,h,b,eh,e,g,c,q,r1,bo,i0,f1,ba] [3,b3,231992,gS,b3,1700096,dw,b3,cX,cX,1517108,dp,dl,dm,4876562],p [W,d,D,h,b,eh,e,g,c,q,i1,r2,ba,f2,fU] [3,b3,231992,gS,b3,1700096,dw,b3,cX,cX,dl,1696475,4876562,dp,dm],p [W,d,D,h,b,jf,e,g,c,q,ba,eh,f2,f1,eA] [3,b3,231992,gS,b3,1513487,dw,b3,cX,cX,4876562,1700096,dp,dm,dl],p [W,d,D,b,eh,c,g,r,q,r3,eU,f2,f1,gj,fT] [3,b3,231992,346698,580278,cX,b3,dw,1160556,dl,1892938,dp,dm,346698,545460],p [W,b0,y,c,d,e,g,h,ba,z,o,i,r4,gk] [5,dn,fk,fd,bX,fD,bX,fe,hF,o7,fF,fi,f9,iH],p [W,gu,d,z,jd,dg,e,g,j,ba,bF,w,i,e5,c] [1,38784,734336,-656768,656768,128794,bu,734336,734336,672262,b8,bs,bq,br,656768],p [W,gu,cU,b,dg,A,r,c,q,w,i,e5,dX,z] [1,bX,fu,5874688,ft,jI,bu,d6,b8,bs,bq,br,b3,b3],p [W,g,z,d,h,e,c,ba,b0,y,o,bo,ch,lM] [5,bX,o7,bX,fe,fD,fd,hF,dn,fk,fF,fi,f9,iH]]
@[reducible] def c21:List FQ.C:=[p [W,r,z,fN,lN,c,A,q6,j,b0,w,I,dC,dh] [3,dw,fu,6492672,5256704,cX,539684,b8,10513408,b8,dm,dp,dl,599054],p [W,r,z,b1,b,hV,A,j,l,w,I,dC,r5,dh] [1,bu,b3,b8,b3,bX,jI,d6,d6,bs,bq,br,b3,ft],p [W,c,z,b,hW,A,cU,r,q,w,I,dC,dX,dh] [1,b8,b3,ir,bX,jI,gS,bu,b8,bs,bq,br,b3,ft],p [W,fV,r,l,q,b,A,dD,i2,o,i,bf,bb,eY] [1,1855232,bu,b8,d6,b3,fL,b3,1855232,bs,bq,br,il,b8],p [W,fq,cc,gC,bb,j,e,b,z,dD,b0,o,i,bf] [12,7136328,1375708,7415808,2740143,49469440,592680,18554880,-3847644,22402524,2471936,731952,14484,524892],p [W,c,cU,z,A,b,r,ct,q,o,i,bf,dX,bb] [1,d6,fu,b3,jI,5874688,bu,bX,b8,bs,bq,br,b3,ft],p [W,r,hc,cj,A,eY,j,di,dj,o,i,bf,c,bb] [1,bu,gN,721408,3477516,1339392,2267648,cd,cd,bs,bq,br,gN,-753574],p [W,cj,eY,r,A,j,hc,di,dj,o,i,bf,c,bb] [1,721408,1339392,bu,3477516,2267648,gN,cd,cd,bs,bq,br,gN,-753574],p [W,z,r,j,fq,gC,A,bv,b1,w,i,bM,cb] [3,4638720,dw,12985344,5254144,dn,4868132,b3,cX,dm,dp,dl,715122],p [W,r,j,c,z,A,hX,ct,b1,w,i,bM,bv,cb] [1,bu,1701376,2627072,4173312,3374092,2627072,b8,b8,bs,bq,br,jA,895142],p [W,e,gv,gw,z,j,l,b0,dS,w,i,bM,b,r] [1,26100,1855232,225434,-308992,4019456,b8,cd,cd,bs,bq,br,b3,23290],p [W,b,r,cU,A,c,z,ct,q,w,i,bM,dX,cb] [1,5874688,bu,fu,jI,d6,b3,bX,b8,bs,bq,br,b3,hy],p [W,ly,bv,b,cj,A,z,r,bd,c,w,i,cM,q] [3,715122,cZ,dN,233344,3632164,cK,dw,2087296,dN,dm,dp,dl,cX],p [W,b0,z,h,cP,lP,g,c,d,y,w,i,ch,dY] [5,dn,o7,fe,-246950,iH,bX,fd,bX,fk,fF,fi,f9,-3840964],p [W,d,b0,cP,z,h,g,dY,c,y,o,i,ch,lQ] [5,bX,dn,-246950,o7,fe,bX,-3840964,fd,fk,fF,fi,f9,iH],p [W,ei,b,bv,cP,c,z,dY,bd,cj,w,i,ch,q] [3,715122,dN,cZ,-148170,dN,cK,3632164,2087296,233344,dm,dp,dl,cX],p [W,b0,eX,h,lR,z,g,c,d,y,w,i,ch,eZ] [15,10200576,fD,930816,1990086,-10200576,11131392,9269760,11131392,21331968,914940,18105,656115,-11275942],p [W,eZ,b,b0,l,z,bd,g,c,r,d,o,bo,ch,cc] [3,-181820,360752,b8,514464,-978736,1326724,1430244,1339488,dw,1430244,dm,dp,dl,360752],p [W,lz,eZ,b,bv,z,c,r,bd,cj,w,i,ch,q] [3,715122,3632164,dN,cZ,cK,dN,dw,2087296,233344,dm,dp,dl,cX],p [W,b0,z,l,bd,je,g,c,d,y,w,i,ch,lL] [3,978736,-978736,875216,1326724,dw,1430244,978736,1430244,1082256,dm,dp,dl,33650],p [dE,cl,wq,ca,qr,h,e,t,b,q,x,o,I,bJ,dX] [1,-2806584864,cD,2400796672,g9,2284503040,cv,cR,jM,dH,cL,cx,cu,cw,cD],p [dE,d,lS,ca,cl,e,t,bz,lT,cz,y,o,I,bJ,bZ] [5,cR,5727199232,5727199232,3217371488,fa,5727199232,4364097536,2863599616,hu,480886784,eo,e9,ea,1912686592],p [dE,lT,ca,cl,x,e,t,b0,b,l,d,o,I,bJ,lS] [1,1181589504,2401943552,2507700704,cL,cv,841578496,38764544,1521600512,1146880,590221312,cx,cu,cw,2401943552],p [dE,lT,ca,cl,e,t,bz,l,fS,x,o,I,bJ,d,lS] [3,jD,gV,1165348256,d3,gV,4913682432,1912686592,ox,oo,cE,cF,cC,94005248,gV],p [dE,lT,ca,cl,e,l,d,t,bz,fS,x,o,I,bJ,lS] [3,jD,gV,1165348256,d3,1912686592,94005248,gV,4913682432,ox,oo,cE,cF,cC,gV],p [b7,b,lJ,f,fP,d,e,t,h,q,x,bo,bT,wr,dF] [1,2265861280,748582616,iO,1492843384,79685336,cv,1352114472,4366558368,dH,cL,cx,cu,cw,795266716],p [b7,d,cH,h,b,e,t,f,lJ,q,x,bo,bT,hg,dF] [3,cD,59935592,gY,iN,d3,e0,gQ,gT,dQ,d0,cE,cF,cC,oY],p [b7,d,c,f,dB,gy,t,ck,b,q,x,I,bT,ws,lu] [3,cD,gY,7921157269,1765253995,hx,e0,d3,oU,dQ,d0,cE,cF,cC,373210846],p [b7,d1,c,f,dB,gy,t,ck,b,q,x,bo,bT,ws,gl] [1,cD,4685299712,5526884743,11118201,iG,cR,cv,jM,dH,cL,cx,cu,cw,413053514],p [b7,d1,c,f,dB,gy,t,x,ck,q,b,bo,bT,fW,lv] [1,cD,4685299712,5526884743,11118201,iG,cR,cL,cv,dH,jM,cx,cu,cw,268671368],p [b7,d1,c,f,dB,gy,t,q,ck,b,x,bo,bT,hg,cb] [1,cD,4685299712,5526884743,11118201,iG,cR,dH,cv,jM,cL,cx,cu,cw,268671368],p [b7,dr,j,gg,D,d2,t,d,ha,ef,x,i3,ck,i4,fX] [1,iO,4066369536,183805952,473407968,iG,1064187904,183805952,1064187904,dH,cL,cu,cv,cx,cw]]
@[reducible] def c22:List FQ.C:=[p [b7,dr,ha,b1,c,d2,t,f,D,x,i3,ck,i4,IN,fX] [1,jQ,cD,dH,4801593344,iG,6533492736,jM,657213920,cL,cu,cv,cx,5101692928,cw],p [b7,ef,D,f,fR,d2,t,q,h,i3,ck,i4,gj,dS,fX] [1,cD,657213920,iO,cL,iG,cR,2700896256,jD,cu,cv,cx,jQ,5101692928,cw],p [b7,l2,c,b,f,d2,t,d,q,x,i3,ck,i4,D,fX] [3,gT,gY,oU,5947820032,hx,e0,cD,dQ,d0,cF,d3,cE,hz,cC],p [b7,hR,d,f,j,d2,b1,t,ck,jb,c,bo,bT,lU,dg] [3,d0,cD,1383018496,4913682432,hx,dQ,e0,d3,gT,e0,cE,cF,cC,59935592],p [b7,gu,d,b,ck,d2,t,dg,q,x,bo,bT,lU,h,c] [3,gT,cD,oU,d3,hx,e0,59935592,dQ,d0,cE,cF,cC,5947820032,1180481536],p [b7,f,h,hW,b,d2,t,ck,q,x,bo,bJ,wt,d,dh] [3,gQ,gY,gT,oU,hx,e0,d3,dQ,d0,cE,cF,cC,cD,59935592],p [b7,c,ck,fR,d2,t,ct,hh,q,lm,I,bT,fW,f,bb] [5,7158999040,fa,8133749760,10216492963,7158999040,5076385792,cD,16848967680,6752240640,eo,e9,ea,2882330624,-1343356840],p [b2,j8,e6,f,d,e,g,h,b0,y,w,i,hS,ba] [5,702171914,cS,fG,ce,f8,ce,cS,cS,eN,fc,eL,eG,iv],p [b2,d,cH,f,h,e,g,b0,e6,y,w,I,cM,ba] [5,ce,jP,fG,cS,f8,ce,cS,cS,eN,fc,eL,eG,iv],p [b2,b0,cH,r,f,e6,g,d,h,y,w,i,cM,fT] [5,cS,jP,f8,fG,cS,ce,ce,cS,eN,fc,eL,eG,371022876933],p [b2,d,D,h,b,eh,e,g,f,q,r1,bo,i0,f1,ba] [1,cf,iK,fz,cf,jO,bK,cf,ed,bx,49200443648,bG,bH,bI,ow],p [b2,d,D,h,b,eh,e,g,f,q,i1,r2,ba,f2,fU] [1,cf,iK,fz,cf,jO,bK,cf,ed,bx,bH,54992064598,ow,bG,bI],p [b2,d,D,h,b,jf,e,g,f,q,ba,eh,f2,f1,eA] [1,cf,iK,fz,cf,49082550102,bK,cf,ed,bx,ow,jO,bG,bI,bH],p [b2,d,D,h,eh,A,g,b,f,q,ja,r,hU,IO,eA] [1,cf,iK,fz,jO,er,cf,cf,ed,bx,bG,bK,bI,jO,bH],p [b2,d,D,h,eh,f,g,r,q,r3,eU,f2,f1,dr,fT] [1,cf,iK,37482358392,18741179196,53511441724,cf,bK,bx,bH,61297989316,bG,bI,11439568580,16905392625],p [b2,b0,d,f3,f,e,g,h,ba,z,o,i,r4,gk] [15,301807477760,388364291072,eN,284093385728,61105918875,1768707828736,1682151015424,0xf4eddd1f74,-991979246592,88642717440,1768403190,63568855770,192813083052],p [b2,z,wu,b1,dg,e,g,j,f3,b,f,w,i,e5,jb] [1,-31066526042,87442210124,bx,oq,bK,62133052084,295607411352,31066526042,25309158040,oV,bI,bG,bH,29294969510],p [b2,g,z,d,h,e,f,ba,b0,y,o,bo,ch,lM] [5,ce,rk,ce,cS,f8,fG,iv,cS,eN,fc,eL,eG,jP],p [b2,r,z,fN,lN,f,A,q6,j,b0,w,I,dC,dh] [3,g5,-60361495552,ga,gX,oC,53454981373,bx,1199259051008,bx,dL,dR,dJ,57980831164],p [b2,f,z,b,hW,A,cU,r,q,w,I,dC,dX,dh] [1,ed,cr,cr,ce,ry,ce,bK,bx,bI,bG,bH,cr,gF],p [b2,q,r,cj,eY,A,f,fV,i2,o,i,bf,bb] [5,2099367577600,f8,cr,451382739968,888597669627,25604527104,898780049920,898780049920,fc,eL,eG,-115484982300],p [b2,fV,ct,A,q,b,f,dD,i2,o,i,bf,bb,r] [1,fA,bx,er,gU,cr,oV,cr,fA,bI,bG,bH,oq,bK],p [b2,f,b,bb,cc,z,e,j,dD,b1,o,i,bf,r] [1,ed,cr,21842006036,eb,-30180747776,jE,gU,fA,bx,bI,bG,bH,1771556532],p [b2,c,f,z,A,b,r,ct,q,o,i,bf,dX,bb] [1,ce,ed,cr,ry,gX,bK,ce,bx,bI,bG,bH,cr,gF],p [b2,fq,r,j,z,A,bv,b1,w,i,bM,f,cb] [1,bx,bK,gU,cr,rx,cf,bx,bI,bG,bH,15092589568,it],p [b2,c,r,j,z,A,f,bv,jd,bF,w,i,bM,cb] [3,cG,g5,1169078303232,ga,ep,jt,fA,cG,f7,dL,dR,dJ,et],p [b2,b,r,f,A,c,z,ct,q,w,i,bM,dX,cb] [1,gX,bK,ed,ry,ce,cr,ce,bx,bI,bG,bH,cr,it],p [b2,b0,z,h,cP,lP,g,f,d,y,w,i,ch,dY] [5,cS,rk,cS,-20368639625,jP,ce,fG,ce,eN,fc,eL,eG,-371022876933],p [b2,d,b0,cP,z,h,g,dY,f,y,o,i,ch,lQ] [5,ce,cS,-20368639625,rk,cS,ce,-371022876933,fG,eN,fc,eL,eG,jP],p [b2,h,cP,z,j,dY,bv,f,y,b0,w,i,ch,ei] [3,cG,i8,ga,js,ep,fA,ov,cG,cG,dL,dR,dJ,et],p [b2,cU,bd,cP,z,b,dY,f,q,w,i,ch,dX,ei] [3,-359512019968,ce,i8,89213766656,89213766656,ep,oC,f7,dL,dR,dJ,89213766656,et],p [b2,b0,eX,h,lR,z,g,f,d,y,w,i,ch,eZ] [15,rF,f8,rF,192813083052,-991979246592,js,974265154560,js,2070515306496,88642717440,1768403190,63568855770,-0xfe69feac86]]
@[reducible] def c23:List FQ.C:=[p [b2,eZ,d,j,c,z,IP,g,r,b0,o,bo,ch,f,r7] [9,160364944119,gX,1380343537664,f7,-181084486656,eN,gX,36663551325,f7,53185630464,1061041914,38141313462,75471810560,46670672948],p [b2,IQ,eX,h,z,eZ,c,b,q,o,bo,ch,dX,r7] [3,js,bK,oC,ga,0xfa74e958b2,883683028992,1527261846528,f7,dL,dR,dJ,ga,-69290989380],p [b2,b0,z,h,bd,je,g,f,d,y,w,i,ch,lL] [3,95562205024,-95562205024,95562205024,128542055368,g5,138581978760,oC,138581978760,105602128416,dL,dR,dJ,4725253796],p [J,D,h,d,gA,e,g,c,be,y,wv,w9,r8,de] [1,oP,fK,dc,jw,bk,dc,e3,eK,fM,73482485,bh,bm,iz],p [J,D,h,d,gA,e,g,c,be,y,lD,ww,de,lE] [1,oP,fK,dc,jw,bk,dc,e3,eK,fM,bh,jw,iz,bm],p [J,D,h,d,wa,e,g,c,b0,y,de,IR,lC,j4] [1,oP,fK,dc,73482485,bk,dc,e3,eK,fM,iz,jw,bm,bh],p [J,D,l,d,eU,gA,bB,g,c,be,y,bg,r8,j4] [3,485541524,716715900,1210998316,1469649700,cq,213952518,1210998316,504636036,504636036,245984652,cO,cq,cy],p [J,D,h,d,gA,be,g,c,bg,y,IS,o,r8,wb] [1,oP,fK,dc,jw,eK,dc,e3,bk,fM,bh,16006207,26046796,516542374],p [J,b,j,l,V,bB,gs,bg,di,dj,o,ds,gn,da] [1,b5,e2,gb,jN,1450527834,jN,bk,cs,cs,bm,bh,944034304,hl],p [J,V,gn,bg,bB,b,f0,j,di,dj,o,ds,bL,da] [9,9385076736,3803770368,260429022,9926391594,7064123392,hD,29909755904,oB,oB,378477027,268466076,hB,-1452341331],p [J,l,de,gB,b,e,V,qN,di,dj,o,ds,j,da] [1,gb,oS,bP,b5,bk,o8,oA,cs,cs,bm,bh,e2,oK],p [J,qN,V,c,gB,da,e,j,di,dj,o,ds,b,de] [1,oA,o8,gb,bP,oK,bk,2101096448,cs,cs,bm,bh,1872544768,oS],p [J,gs,j,bg,l,bB,b,V,di,dj,bc,dz,gn,dV] [1,jN,e2,bk,gb,1450527834,b5,jN,cs,cs,bm,bh,944034304,jB],p [J,V,gn,bg,bB,b,f0,j,di,dj,bc,dz,bL,dV] [9,9385076736,3803770368,260429022,9926391594,7064123392,hD,29909755904,oB,oB,378477027,268466076,hB,1452341331],p [J,l,de,gB,b,e,V,qO,di,dj,bc,dz,j,qP] [1,gb,oS,bP,b5,bk,o8,oA,cs,cs,bm,bh,e2,oK],p [J,V,c,gB,qO,e,qP,j,di,dj,bc,dz,b,de] [1,o8,gb,bP,oA,bk,oK,2101096448,cs,cs,bm,bh,1872544768,oS],p [dA,wj,cl,IT,j,e,t,IU,ca,x,o,I,bz,ln] [1,rt,-98766573490645000,rt,rC,bV,b6,rt,rC,bw,bS,bN,rC,b6],p [dA,cl,bz,fp,e,t,ca,B,x,o,I,IV,fY] [1,rj,b6,b6,bV,b6,gH,fy,bw,bS,bN,bw,bw],p [b9,j8,wx,f,d,cc,e,t,h,B,x,cn,wl,dW] [1,0x5bb8406638da,eD,fl,ie,eD,bV,hs,fv,eu,bw,bS,bN,hr],p [b9,d,ew,f,h,B,e,t,b0,wx,cz,y,cn,lK,dW] [1,ie,jR,fl,fv,hs,bV,hs,eD,eD,bw,99006704056483840,bS,bN,hr],p [b9,d,D,h,b,i5,e,t,f,x,wv,wy,r9,dW] [3,b6,g2,g3,fw,gG,cN,cB,gI,bW,0x176a0c888000c62,bY,bU,od],p [b9,d,D,h,b,i5,e,t,f,x,wz,ww,dW,lD] [3,b6,g2,g3,fw,gG,cN,cB,gI,bW,bY,gG,od,bU],p [b9,d,D,h,b,IX,e,t,f,x,dW,i5,r9,gz] [3,b6,g2,g3,fw,0x176a0c888000c62,cN,cB,gI,bW,od,gG,bU,bY],p [b9,d,D,f,j,i5,dt,t,h,x,cI,jc,wA,gz] [3,b6,g2,gI,fw,gG,ib,cB,oh,bW,cN,bU,gG,bY],p [b9,d,D,h,i5,dt,t,b,f,x,cI,jc,wA,gz] [3,b6,g2,g3,gG,ib,cB,fw,gI,bW,cN,bU,gG,bY],p [b9,d,D,h,i5,f,t,cI,dr,x,IY,eU,r9,lE] [3,b6,g2,0x419c2d111f6af14,0x8edd77f8dfc78a,0x23968714f00378a,cB,cN,0xef2678973bc876,bW,bY,89124697264120950,bU,0x7e2f9872edd517],p [b9,qS,d,B,f3,f,e,x,h,dW,co,I,IZ,lb] [1,0x327471e2bb3000,rB,0x975d55a8319000,rv,0x5b201cd2b50400,bV,bw,0x1973e2981792800,0xc6c60b7710493a,-0xb264dbcf5efc00,bS,bN,0x2ab1c8de7ba57e],p [b9,f,co,d,h,f3,e,t,dW,B,x,cn,J0,h9] [1,oi,o4,om,fv,eD,bV,eu,hr,eu,bw,bS,bN,jR],p [b9,t,co,d,h,f3,e,f,dW,B,x,I,e7,wc] [1,eu,o4,om,fv,eD,bV,oi,hr,eu,bw,bS,bN,jR],p [b9,f,co,li,dt,t,j,cI,x,cn,he,r5,eV] [1,fl,b6,hp,0x39074a39b12385b,b6,e8,bV,bw,bS,bN,b6,o3],p [b9,co,h,tS,fV,e,f,li,B,x,cn,he,d,dW] [1,rj,cB,0x20f90db18ac8df8,0xec7706078a9208,bV,fl,0x3e40875f07cff0,0x4c5ba7c846b7800,bw,bS,bN,b6,88640840312255818],p [b9,x,co,f,J1,e,t,j,cI,fV,cn,he,eV] [1,bw,-0x4c95516f00b200,fl,jp,oe,b6,e8,0x4d90949ac4ac6,bw,bS,bN,0x37888efde46bfe]]
@[reducible] def c24:List FQ.C:=[p [b9,d,f,g,e,B,lO,dW,x,cn,he,co,eV] [1,ob,0x7a08caaf6537800,rD,bV,g1,g1,0x5f504062c91c93a,bw,bS,bN,-0x34983d92a1fbc00,80236696287610750],p [b9,co,j6,h,dt,t,b,c,cI,x,cn,he,dX,eV] [1,b6,hp,0x1a6af9b80156400,0x39074a39b12385b,b6,e8,0x287ad8b5c248400,bV,bw,bS,bN,b6,o3],p [b9,b0,h,bd,ek,dt,t,f,cI,co,fR,I,hZ,q,da] [9,fw,0xdbb9f6d1ae0ac00,0x4c787c9ba3b4c00,cB,0xa94eaa87e50e333,0xd6e237510f81000,0x67da4dc927ce000,0x564e37136749c3,0x8a69bab56bcc400,0x2b13fdce7064200,0x8a636c272f74da,0x60bc53ebcff5ec,cV,-0x2140bcd90f7c892],p [b9,hi,f,B,co,dt,t,cI,c,x,I,hZ,bd,da] [3,fy,0x5d8e820325a5800,hp,fy,f5,cV,cN,cV,bW,bU,bY,ob,o5],p [b9,cI,cc,ek,dt,t,f,f0,j,x,I,hZ,co,da] [3,cN,bW,jp,f5,cV,0x96da750e31ee700,0x2afe5e2feaa6300,0xf3afd5793581b00,bW,bU,bY,cV,o5],p [b9,f,fr,co,ek,dt,t,dk,cI,x,I,hZ,c,da] [3,0x53fbd7d5458f400,b6,oh,ob,f5,cV,ho,cN,bW,bU,bY,0xb0d138404922800,o5],p [b9,fr,cI,dk,co,dt,t,f,ek,x,I,hZ,c,da] [3,b6,cN,ho,oh,f5,cV,0x53fbd7d5458f400,ob,bW,bU,bY,0xb0d138404922800,o5],p [b9,ek,h,co,dt,t,f,cI,bd,x,cn,J2,hh,dV] [3,ru,cV,rE,f5,cV,oa,cN,rp,bW,bU,bY,rq,hq],p [b9,wd,ek,x,h,dt,t,f,cI,bd,hh,co,cn,lK] [3,hq,ru,bW,cV,f5,cV,oa,cN,rp,rq,rE,bU,bY],p [b9,B,co,h,dG,t,wf,f3,f,d,x,cn,e7,fZ] [1,eu,o4,fv,ri,eu,jR,eD,oi,om,bw,bS,bN,wR],p [b9,d,f3,dG,co,h,t,fZ,f,B,x,I,e7,wg] [1,om,eD,ri,o4,fv,eu,wR,oi,eu,bw,bS,bN,jR],p [b9,h,dG,fR,co,fZ,t,f,b0,q,lm,cn,e7,ek,hY] [3,0x55fcbc5fd54c600,i9,0x47b65cb98ae8f00,cV,f5,cV,98504868357979648,bW,oh,0x395a5d74bac7900,bU,bY,jp,hq],p [b9,dG,h,hR,co,j,fZ,t,ek,bd,f,cn,e7,hY] [3,i9,cV,bW,0x2ae8be9164e8400,0xe30c007c4a5800,f5,cV,fy,ho,oa,bU,bY,hq],p [b9,f,j,dG,J3,co,t,hf,fZ,x,cn,e7,hY] [1,0x745a55c4129c00,e8,ri,96876436858547200,0xbf01f8480dc800,b6,0xbf01f8480dc800,0x21270b30af6a85b,bw,bS,bN,oc],p [b9,f,bd,dG,co,cU,t,h,fZ,x,cn,e7,dX,hY] [3,gI,hp,i9,fy,-0x55ee51f626cdc00,cV,hp,f5,bW,bU,bY,fy,hq],p [b9,dG,fZ,cc,ek,gg,f,f0,j,x,cn,e7,co,hY] [3,i9,f5,bW,jp,cV,0x2b695965aa2df00,0x72dffa26810b00,0xcfdf76ebb2ec300,bW,bU,bY,cV,hq],p [b9,wB,fZ,fr,co,c,ek,t,dG,x,cn,e7,dk,f] [3,0x2c56512169fb618,0x1ae0ad6c5b07d01,0x26a7af697a62208,0x38026a833b725e8,0xa209c7dfd0795f8,0x1c3e2304493c5f8,cV,i9,bW,bU,bY,ho,0x27a586b3db93de8],p [b9,dG,co,f,ek,c,t,dk,fr,x,cn,e7,wB,fZ] [3,i9,0x38026a833b725e8,0x27a586b3db93de8,0x1c3e2304493c5f8,0xa209c7dfd0795f8,cV,ho,0x26a7af697a62208,bW,bU,bY,0x2c56512169fb618,0x1ae0ad6c5b07d01],p [b9,B,lW,h,wh,t,co,f3,f,d,x,cn,e7,ra] [3,og,bV,0x44ca304caaa3800,0x61cf7cad02a07a,og,wP,0x1f8e8b57faca400,85469661932510208,0x2d68cce5a87800,bW,bU,bY,wQ],p [b9,lW,f3,h,co,B,t,f,ra,d,x,I,e7,J4] [3,bV,0x1f8e8b57faca400,0x44ca304caaa3800,wP,og,og,85469661932510208,wQ,0x2d68cce5a87800,bW,bU,bY,0x61cf7cad02a07a],p [b9,wi,ra,ek,f,co,t,hh,cI,bd,h,x,cn,e7] [3,hq,f5,ru,oa,rE,cV,rq,cN,rp,cV,bW,bU,bY],p [b9,co,h,bd,qX,ek,f3,f,d,t,x,cn,e7,qK] [3,-0x57b804918b0218,0x4599c63e7b5c800,0xa9ac3b1fee20f4,cN,0x4e2e5ce5b7fafc,90708726863033100,0x1981d71bdd111f8,9129716562585600,0x1d5162d624fe1e8,bW,bU,bY,0xe1e7842ece3ce]]
@[reducible] def c25:List FQ.C:=[p [N,f,bA,gD,bL,qT,cm,fY,V,bp,bt,o,dy,c,dT] [3,bn,d4,cQ,iJ,1500288,1453582,cQ,2077056,cQ,cQ,cY,cW,1615872,-464385],p [N,f,qT,bL,V,cm,bA,gD,fY,bp,bt,o,dy,c,dT] [3,bn,1500288,iJ,2077056,1453582,d4,cQ,cQ,cQ,cQ,cY,cW,1615872,-464385],p [N,f,gD,V,bL,cm,qU,bA,fY,bp,bt,bi,dU,c,eg] [3,bn,cQ,2077056,iJ,1453582,1500288,d4,cQ,cQ,cQ,cY,cW,1615872,464385],p [N,f,bA,qU,bL,cm,V,gD,fY,bp,bt,bi,dU,c,eg] [3,bn,d4,1500288,iJ,1453582,2077056,cQ,cQ,cQ,cQ,cY,cW,1615872,464385],p [M,D,l,d,cc,f4,e,g,c,b,b0,lX,bo,i0,gE,ba] [5,1301776,gP,bj,dI,421376,eE,bj,gR,dI,gW,269266,es,el,eF,gL],p [M,D,l,d,cc,f4,e,g,c,b,b0,i1,lY,ba,jh,fU] [5,1301776,gP,bj,dI,421376,eE,bj,gR,dI,gW,el,414631,gL,es,eF],p [M,D,l,d,cc,wC,e,g,c,b,b0,ba,f4,jh,gE,eA] [5,1301776,gP,bj,dI,262521,eE,bj,gR,dI,gW,gL,421376,es,eF,el],p [M,D,l,d,cc,f4,b,g,c,r,b0,rb,bo,o,gE,fT] [5,1301776,gP,bj,dI,421376,dI,bj,gR,eE,gW,el,es,56339,95771,1886968],p [M,z,r,lZ,bv,A,fp,h,b0,rc,o,i,bf,q,bb] [3,2319360,dd,3003648,h3,1828408,4156928,hI,hI,3003648,d8,d5,d7,iA,-359844],p [M,z,fq,hi,r,A,bd,bp,bt,o,i,bf,gC,bb] [7,937984,8947712,937984,170030,3953624,hE,1064448,1064448,212954,9443,151949,9416704,-839636],p [M,z,j,l,b,A,hf,r,bp,bt,o,i,bf,ct,bb] [1,386560,eH,dv,U,1069928,386560,bO,dK,dK,bE,bC,bD,690688,i7],p [M,r,cc,bv,A,b,f0,j,bp,bt,o,i,bf,z,bb] [9,218610,ij,2775552,5485224,6945280,4156928,23547392,ij,ij,273798,12141,195363,6958080,-1079532],p [M,l,ba,dk,b,e,z,dD,bp,bt,o,i,bf,j,bb] [1,dv,287158,bl,U,bO,-304128,dv,dK,dK,bE,bC,bD,eH,225396],p [M,dD,z,c,dk,bb,e,j,bp,bt,o,i,bf,b,ba] [1,dv,-304128,dv,bl,225396,bO,U,dK,dK,bE,bC,bD,eH,287158],p [M,r,fV,wD,A,c,cp,hX,i2,w,i,bM,wE,cb] [1,bO,76032,2623488,ip,2002432,dK,bj,76032,bE,bC,bD,h3,582540],p [M,b0,l,z,e,q,b,lZ,gv,rc,w,i,bM,gw,r] [1,dK,du,-152064,7320,2002432,U,du,h3,du,bE,bC,bD,111348,16970],p [M,hf,b,r,hi,A,c,z,bp,bt,w,i,bM,ct,cb] [1,193280,2347776,bO,193280,1069928,1961216,386560,dK,dK,bE,bC,bD,690688,ih],p [M,r,cc,bv,A,b,f0,j,bp,bt,w,i,bM,z,cb] [9,218610,ij,2775552,5485224,6945280,4156928,23547392,ij,ij,273798,12141,195363,6958080,1079532],p [M,b,j,z,bv,A,dk,r,bp,bt,w,i,bM,c,cb] [3,fI,937984,dO,dv,1828408,ee,dd,hI,hI,d8,d5,d7,5525504,359844],p [M,b,r,dk,j,A,z,bv,bp,bt,w,i,bM,c,cb] [3,fI,dd,ee,937984,1828408,dO,dv,hI,hI,d8,d5,d7,5525504,359844],p [W,D,h,d,f4,e,g,c,b0,y,lX,bo,i0,gE,ba] [5,2653448,fe,bX,850048,fD,bX,fd,dn,fk,545068,fi,f9,fF,hF],p [W,D,h,d,f4,e,g,c,b0,y,i1,lY,ba,jh,fU] [5,2653448,fe,bX,850048,fD,bX,fd,dn,fk,f9,844013,hF,fi,fF],p [W,D,h,d,jf,e,g,c,cp,y,ba,wF,f2,f1,eA] [5,2653448,fe,bX,539033,fD,bX,fd,dn,fk,hF,850048,fi,fF,f9],p [W,D,h,d,f4,b0,g,c,r,y,rb,bo,o,gE,fT] [5,2653448,fe,bX,850048,dn,bX,fd,fD,fk,f9,fi,111047,193933,3840964],p [W,z,j,hi,fq,r,A,bp,bt,o,i,bf,gC,bb] [1,U,3555328,U,3555328,bu,2138124,cd,cd,bs,bq,br,ir,ft],p [W,z,j,l,b,A,hf,r,bp,bt,o,i,bf,ct,bb] [1,U,d6,g6,b3,2138124,U,bu,cd,cd,bs,bq,br,jA,ft],p [W,z,lO,f,ba,e,dD,j,bp,bt,o,i,bf,b,bb] [1,fu,b8,b8,iC,bu,dN,4946432,cd,cd,bs,bq,br,dN,ix],p [W,l,ba,dk,b,e,z,dD,bp,bt,o,i,bf,j,bb] [1,g6,iC,b8,b3,bu,fu,dN,cd,cd,bs,bq,br,d6,ix],p [W,dD,z,c,dk,bb,e,j,bp,bt,o,i,bf,b,ba] [1,dN,fu,g6,b8,ix,bu,gS,cd,cd,bs,bq,br,dN,iC],p [W,b0,l,z,e,q,b,lZ,gv,rc,w,i,bM,gw,r] [1,cd,b8,-308992,26100,4019456,b3,ir,1855232,ir,bs,bq,br,225434,23290],p [W,j,z,fq,hi,A,r,bp,bt,w,i,bM,gC,cb] [1,3555328,U,3555328,U,2138124,bu,cd,cd,bs,bq,br,ir,hy],p [W,hf,j,r,l,A,b,z,bp,bt,w,i,bM,ct,cb] [1,U,d6,bu,g6,2138124,b3,U,cd,cd,bs,bq,br,jA,hy]]
@[reducible] def c26:List FQ.C:=[p [W,z,lO,f,ba,e,gv,j,bp,bt,w,i,bM,b,gw] [1,fu,b8,b8,iC,bu,dN,4946432,cd,cd,bs,bq,br,dN,ix],p [W,bv,z,ct,cj,A,r,hX,bp,bt,w,i,bM,c,cb] [1,540416,1621248,1468672,850688,5075468,bu,d6,cd,cd,bs,bq,br,d6,1320486],p [W,l,ba,dk,b,e,z,gv,bp,bt,w,i,bM,j,gw] [1,g6,iC,b8,b3,bu,fu,dN,cd,cd,bs,bq,br,d6,ix],p [W,hX,bv,cj,ct,r,A,z,bp,bt,w,i,bM,c,cb] [1,d6,540416,850688,1468672,bu,5075468,1621248,cd,cd,bs,bq,br,d6,1320486],p [W,z,j,c,dk,gv,e,gw,bp,bt,w,i,bM,b,ba] [1,fu,gS,g6,b8,dN,bu,ix,cd,cd,bs,bq,br,dN,iC],p [dE,wq,cl,J5,j,e,t,J6,ca,fS,x,o,I,bJ,bz,ln] [1,381451264,-1456136736,381451264,1050348544,cv,cR,381451264,1050348544,iB,oN,cx,cu,cw,1350448128,cR],p [dE,cl,bz,fp,e,t,ca,B,lq,x,o,I,bJ,J7,rd] [1,-1074685472,cD,1548093440,cv,cR,jD,762902528,dH,cL,cx,cu,cw,cL,cL],p [b7,j8,ji,f,d,fs,e,t,h,cp,cz,B,bo,bT,wr,dF] [5,1080462,gT,hH,g9,iu,fa,en,eM,ig,hu,iw,eo,e9,ea,hG],p [b7,h,g,J8,f,fs,d,e,B,ji,cp,x,bo,bJ,hg,dF] [1,4218075968,551525312,jH,iO,1287346656,1983325120,cv,7388547648,1326111200,38764544,cL,cx,cu,cw,1950323884],p [b7,d,cH,f,fs,J9,e,t,cp,ji,cz,j,bo,bJ,hg,dF] [1,ot,229159416,iO,186507776,1691223552,cv,1281750016,222965760,409473536,cL,3978428416,cx,cu,cw,117048556],p [b7,d,cH,f,h,cp,e,t,wG,ji,cz,x,bo,bJ,hg,dF] [5,g9,hJ,hH,eM,iI,fa,en,-3026302976,gT,iL,iD,eo,e9,ea,hG],p [b7,cp,cH,ck,f,fs,ji,t,d,h,cz,B,bo,bT,hg,fU] [5,ig,hJ,fa,hH,iu,gT,en,g9,eM,hu,iw,eo,e9,ea,4188287069],p [b7,d,D,h,b,i6,e,t,f,q,x,lX,jj,wH,re,dF] [3,cD,hz,gY,iN,hw,d3,e0,gQ,dQ,d0,1673817092,cF,cC,cE,oY],p [b7,d,D,h,b,i6,e,t,f,q,x,wI,lY,dF,rf,wJ] [3,cD,hz,gY,iN,hw,d3,e0,gQ,dQ,d0,cC,1861181570,oY,cF,cE],p [b7,d,D,h,b,wC,e,t,f,q,x,dF,i6,rf,re,fX] [3,cD,hz,gY,iN,1665703046,d3,e0,gQ,dQ,d0,oY,hw,cF,cE,cC],p [b7,d,D,f,j,i6,d2,t,h,b1,x,i3,ck,i4,wK,fX] [3,cD,hz,gQ,1175091200,hw,hx,e0,6302091264,dQ,d0,cF,d3,cE,hw,cC],p [b7,d,D,h,i6,d2,t,b,f,q,x,i3,ck,i4,wK,fX] [3,cD,hz,gY,hw,hx,e0,iN,gQ,dQ,d0,cF,d3,cE,hw,cC],p [b7,d,D,h,i6,f,t,ck,dr,x,Jb,eU,rf,re,q,fU] [3,cD,hz,3836978048,636739008,1738658240,e0,d3,819451456,d0,cC,1645661760,cF,cE,dQ,573618795],p [b7,cp,d,cz,g0,f,e,x,h,dF,cJ,I,bT,Jc,gk] [5,iI,jv,iL,en,jy,fa,iD,eM,hG,jn,eo,e9,ea,hJ],p [b7,cJ,wu,f,dg,d2,t,j,g0,ck,b1,x,bo,bT,lU,jb] [1,-150049792,cR,183805952,164303480,357679495,1131700224,gV,ot,cv,dH,cL,cx,cu,cw,518847488],p [b7,dg,lZ,d,h,e,B,cJ,dF,f,x,bo,bT,lU,b1,qV] [1,447228536,e0,cR,e0,cv,3489105920,-2563500032,4425101548,3879006208,cL,cx,cu,cw,dH,en],p [b7,cJ,d,h,g0,e,f,dF,cp,cz,x,I,jj,eB,lM] [5,jn,jv,eM,en,fa,jy,hG,iI,iL,iD,eo,e9,ea,hJ],p [b7,f,cJ,lN,h,e,t,j,g0,dF,cp,x,bo,bJ,wt,dh] [1,261335040,-630132736,587927552,882636800,cv,249063424,1514719232,591368192,558366956,38764544,cL,cx,cu,cw,173994616],p [b7,ck,h,hR,cJ,j,d2,t,eC,bd,f,cp,I,bT,fW,bb] [3,d3,4411693056,d0,3421593600,2780375040,fg,ec,1179295744,1774104576,1378813952,dH,cE,cF,cC,rn],p [b7,b,fq,cp,bp,cJ,d2,t,ck,lx,cz,y,I,bT,fW,bb] [1,oJ,3279992832,4801593344,6533492736,cD,4121577863,cR,cv,iO,cL,13735882752,cx,cu,cw,o6],p [b7,Je,j,wL,lx,cJ,d2,t,Jf,ck,fS,x,I,bT,fW,bb] [1,133171712,4651543552,ot,1335089408,799363840,2256506759,cR,782485760,cv,iB,oN,cx,cu,cw,o6],p [b7,f,bd,cU,cJ,d2,t,h,ck,q,x,I,bT,fW,wG,bb] [3,gQ,g9,-5707282432,1063002112,fg,ec,3232397312,d3,dQ,d0,cE,cF,cC,1063002112,rn],p [b7,ck,fs,eC,d2,gg,f,f0,j,cp,x,I,bT,fW,cJ,bb] [3,d3,887052288,2066348032,fg,ec,1996780544,501672960,14790159360,dH,d0,cE,cF,cC,5195698176,rn],p [b7,fr,ck,o0,c,d2,t,cJ,lw,fS,x,I,bT,fW,eC,bb] [9,9854504960,397074933,6020075520,33359835136,4781008319,12886198272,10331645952,11275524096,523321344,3010037760,586435572,24342138,433146438,5450573824,400838712],p [b7,cJ,c,eC,bb,d2,t,o0,fr,fS,x,I,bT,fW,lw,ck] [9,10331645952,33359835136,5450573824,400838712,4781008319,12886198272,6020075520,9854504960,523321344,3010037760,586435572,24342138,433146438,11275524096,397074933],p [b7,eC,h,cJ,d2,t,f,ck,bd,q,x,bo,bT,Jg,hh,cb] [3,196135936,ec,588407808,fg,ec,1495107584,d3,2440124928,dQ,d0,cE,cF,cC,433433088,h1],p [b7,ly,eC,x,h,d2,t,f,ck,bd,hh,cJ,bo,bT,hg,q] [3,h1,196135936,d0,ec,fg,ec,1495107584,d3,2440124928,433433088,588407808,cE,cF,cC,dQ]]
@[reducible] def c27:List FQ.C:=[p [b7,cp,cJ,h,dG,x,lP,g0,f,d,cz,bo,bT,eB,hk] [5,iI,jn,eM,-220597185,iD,hJ,en,jy,jv,iL,eo,e9,ea,-4188287069],p [b7,d,g0,cp,dG,cJ,h,hk,f,cz,x,I,bT,eB,lQ] [5,jv,en,iI,-220597185,jn,eM,-4188287069,jy,iL,iD,eo,e9,ea,hJ],p [b7,dG,h,bd,eC,cp,t,f,hk,cJ,fR,j,bo,bT,eB,ei] [3,jm,4964296704,jQ,cD,jQ,ec,iN,fg,4526800896,d0,6095996928,cE,cF,cC,h1],p [b7,wL,dG,B,cJ,f,t,hk,c,cp,x,bo,bT,eB,bd,ei] [3,1179295744,jm,3116103680,1063002112,4611211264,ec,fg,4411693056,dH,d0,cE,cF,cC,2953400320,h1],p [b7,dG,hk,fs,eC,t,f,f0,j,cp,x,bo,bT,eB,cJ,ei] [3,jm,fg,887052288,2066348032,ec,8439879680,2649372672,16937859072,dH,d0,cE,cF,cC,5195698176,h1],p [b7,f,hk,cJ,eC,o0,fr,t,dG,fS,x,bo,bT,eB,c,ei] [3,3758508032,fg,7202390016,3069693952,2006691840,2031998976,ec,jm,ox,oo,cE,cF,cC,12372781056,h1],p [b7,dG,f,o0,cJ,fr,t,hk,eC,fS,x,bo,bT,eB,c,ei] [3,jm,3758508032,2006691840,7202390016,2031998976,ec,fg,3069693952,ox,oo,cE,cF,cC,12372781056,h1],p [b7,cp,lW,h,lR,x,cJ,g0,f,d,cz,bo,bT,eB,rg] [5,iI,73532395,eM,hJ,iD,jn,en,jy,jv,iL,eo,e9,ea,-4114754674],p [b7,lW,g0,cp,h,cJ,bd,f,rg,d,x,I,jj,eB,r7] [7,102945353,4547903488,271351808,9367158784,-4819255296,518465536,1421019136,-4931111686,926791680,1934112768,456116556,18932774,336891674,856648008],p [b7,lz,rg,eC,f,cJ,t,hh,ck,bd,h,x,bo,bT,eB,q] [3,h1,fg,196135936,1495107584,588407808,ec,433433088,d3,2440124928,ec,d0,cE,cF,cC,dQ],p [b7,cp,cJ,h,bd,je,eC,g0,f,d,t,x,bo,bT,eB,hU] [7,271351808,-1392663264,9367158784,2231761552,308836059,571098672,2834607472,2563216480,926791680,3426592032,1934112768,456116556,18932774,336891674,156431604],p [b2,D,h,d,f4,e,g,f,b0,y,lX,bo,i0,gE,ba] [5,oF,cS,ce,q3,f8,ce,fG,cS,eN,53117364736,eL,eG,fc,iv],p [b2,D,h,d,f4,e,g,f,b0,y,i1,lY,ba,jh,fU] [5,oF,cS,ce,q3,f8,ce,fG,cS,eN,eG,82075469486,iv,eL,fc],p [b2,D,h,d,jf,e,g,f,cp,y,ba,wF,f2,f1,eA] [5,oF,cS,ce,52527897006,f8,ce,fG,cS,eN,iv,q3,eL,fc,eG],p [b2,D,h,d,eU,f4,A,g,f,b0,y,r,jh,gE,eA] [1,23401943744,24109632168,57894964792,70037196008,6027408042,9840059823,57894964792,ed,24109632168,11967400952,bK,bG,bI,bH],p [b2,D,h,d,f4,b0,g,f,r,y,rb,bo,o,gE,fT] [5,oF,cS,ce,q3,cS,ce,fG,f8,eN,eG,eL,10451491034,19096081446,371022876933],p [b2,qQ,b,z,A,hf,r,c,bp,bt,o,i,bf,ct,bb] [1,424463030272,rA,q2,207634586367,q2,bK,gU,eb,eb,bI,bG,bH,135149126656,gF],p [b2,fp,j,hi,lx,z,A,r,bp,bt,o,i,bf,bb] [1,219773378560,345085884416,q2,135149126656,q2,207634586367,bK,eb,eb,bI,bG,bH,gF],p [b2,b,z,cc,dD,e,j,f,bp,bt,o,i,bf,r,bb] [1,cr,-30180747776,eb,fA,jE,gU,ed,eb,eb,bI,bG,bH,1771556532,21842006036],p [b2,j,l,bb,A,z,bv,bp,bt,o,i,bf,ct,r] [1,gU,jK,gF,rx,cr,cf,eb,eb,bI,bG,bH,bx,bK],p [b2,z,j,c,ct,b,A,bv,bp,bt,o,i,bf,r,bb] [1,cr,374604609536,jK,bx,jK,rx,cf,eb,eb,bI,bG,bH,bK,gF],p [b2,h,r,fV,wD,A,f,cp,q,i2,w,i,bM,wE,cb] [3,cG,g5,584539151616,ga,ep,ov,cG,js,584539151616,dL,dR,dJ,fA,et],p [b2,j,r,bv,hi,A,fq,z,bp,bt,w,i,bM,cb] [1,408554073344,bK,42312125952,11319442176,165322460415,71680937728,138255820032,eb,eb,bI,bG,bH,it],p [b2,h5,r,cc,bv,A,j,f,bp,bt,w,i,bM,z,cb] [3,cG,g5,cG,fA,ep,1259620546560,ov,cG,cG,dL,dR,dJ,ga,et],p [b2,f,j,z,bv,A,dk,r,bp,bt,w,i,bM,c,cb] [3,jt,897451573248,q1,oH,ep,f7,g5,cG,cG,dL,dR,dJ,362168973312,et],p [b2,f,r,dk,j,A,z,bv,bp,bt,w,i,bM,c,cb] [3,jt,g5,f7,897451573248,ep,q1,oH,cG,cG,dL,dR,dJ,362168973312,et],p [b2,h,j,cP,bv,z,f,dY,cc,bp,bt,w,i,ch,ei] [3,cG,1169078303232,i8,fA,ga,ov,ep,cG,cG,cG,dL,dR,dJ,et],p [b2,cP,dY,cc,bv,f,f0,j,bp,bt,w,i,ch,z,ei] [3,i8,ep,cG,fA,150910385920,45271121664,1304891668224,cG,cG,dL,dR,dJ,ga,et],p [b2,b,dY,z,bv,dk,fr,cP,bp,bt,w,i,ch,c,ei] [3,145133445120,ep,q1,oH,f7,250772709376,i8,cG,cG,dL,dR,dJ,0xeae4045800,et],p [b2,cP,b,dk,z,fr,dY,bv,bp,bt,w,i,ch,c,ei] [3,i8,145133445120,f7,q1,250772709376,ep,oH,cG,cG,dL,dR,dJ,0xeae4045800,et],p [J,f,gD,V,bL,bB,qY,bg,fY,bp,bt,o,ds,c,da] [1,op,cs,oQ,ii,oG,oI,bk,cs,cs,cs,bm,bh,e2,-841254843],p [J,bg,qY,bL,V,bB,f,gD,fY,bp,bt,o,ds,c,da] [1,bk,oI,ii,oQ,oG,op,cs,cs,cs,cs,bm,bh,e2,-841254843]]
@[reducible] def c28:List FQ.C:=[p [J,f,gD,V,bL,bB,qZ,bg,fY,bp,bt,bc,dz,c,dV] [1,op,cs,oQ,ii,oG,oI,bk,cs,cs,cs,bm,bh,e2,841254843],p [J,f,bg,qZ,bL,bB,V,gD,fY,bp,bt,bc,dz,c,dV] [1,op,bk,oI,ii,oG,oQ,cs,cs,cs,cs,bm,bh,e2,841254843],p [b9,D,h,d,cc,jk,e,t,f,B,x,Ji,wy,o1,dW] [1,oj,fv,ie,eD,jq,bV,hs,fl,eu,bw,7515175324119670,bN,bS,hr],p [b9,D,h,d,cc,jk,e,t,f,B,x,wz,Jj,dW,lD] [1,oj,fv,ie,eD,jq,bV,hs,fl,eu,bw,bN,jq,hr,bS],p [b9,D,h,d,cc,Jk,e,t,f,B,x,dW,jk,o1,gz] [1,oj,fv,ie,eD,7515175324119670,bV,hs,fl,eu,bw,hr,jq,bS,bN],p [b9,D,h,d,eU,jk,dt,t,f,b0,cz,y,dr,cI,o1,gz] [3,0xb1a5d9d716ee38,0x3770aebedb6a450,0x1bb8575f6db5228,0xb6b9104ba5424c,bU,0x4c3d270812bc21,0x2be865bb9775dd8,0x1c94bbc09805114,0xb88490343f4678,bW,0x5e0dc802b9a768,98871581081317100,cN,bU,bY],p [b9,D,h,d,cc,jk,B,t,f,cI,x,Jl,I,o1,lE] [1,oj,fv,ie,eD,jq,eu,hs,fl,bV,bw,bN,0x58bc388518a2e,0x9d49dd15e665c,0xbc2e612f97ffa5]]
@[reducible] def c29:List FQ.C:=[p [M,dk,wM,z,bv,A,hc,r,rd,wN,wO,o,i,bf,c,bb] [1,g4,g4,2724864,975872,ip,bj,bO,g4,dK,dK,bE,bC,bD,eH,-582540],p [M,r,hc,bv,z,A,dk,wM,rd,wN,wO,o,i,bf,c,bb] [1,bO,bj,975872,2724864,ip,g4,g4,g4,dK,dK,bE,bC,bD,eH,-582540],p [b7,D,h,d,fs,jl,e,t,f,cp,cz,B,Jm,jj,wH,o2,dF] [5,jH,eM,g9,iu,q4,fa,en,hH,ig,hu,iw,608850268,e9,ea,eo,hG],p [b7,D,h,d,fs,jl,e,t,f,cp,cz,B,wI,Jo,dF,rh,wJ] [5,jH,eM,g9,iu,q4,fa,en,hH,ig,hu,iw,ea,921124398,hG,e9,eo],p [b7,D,h,d,fs,Jp,e,t,f,cp,cz,B,dF,jl,rh,o2,fX] [5,jH,eM,g9,iu,595326858,fa,en,hH,ig,hu,iw,hG,q4,e9,eo,ea],p [b7,D,h,d,eU,jl,d2,t,f,cp,cz,y,dr,ck,rh,o2,fX] [1,260885296,1035471184,667785384,411761932,67864190,114865559,764014424,470696020,271456760,cL,145473000,382007212,cv,cu,cx,cw],p [b7,D,h,d,fs,jl,cp,t,f,ck,cz,B,Jq,jj,I,o2,fU] [5,jH,eM,g9,iu,q4,ig,en,hH,fa,hu,iw,ea,e9,113060462,212737078,4188287069]]
end _F745_0
private theorem _k0:W.ok 1 _F745_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F745_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F745_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 4 _F745_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 5 _F745_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 6 _F745_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 7 _F745_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 8 _F745_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 9 _F745_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 9 _F745_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 11 _F745_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 12 _F745_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 12 _F745_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 12 _F745_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 13 _F745_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 13 _F745_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 13 _F745_0.c16=true:=by decide +kernel
private theorem _k17:W.ok 13 _F745_0.c17=true:=by decide +kernel
private theorem _k18:W.ok 13 _F745_0.c18=true:=by decide +kernel
private theorem _k19:W.ok 14 _F745_0.c19=true:=by decide +kernel
private theorem _k20:W.ok 14 _F745_0.c20=true:=by decide +kernel
private theorem _k21:W.ok 14 _F745_0.c21=true:=by decide +kernel
private theorem _k22:W.ok 14 _F745_0.c22=true:=by decide +kernel
private theorem _k23:W.ok 14 _F745_0.c23=true:=by decide +kernel
private theorem _k24:W.ok 14 _F745_0.c24=true:=by decide +kernel
private theorem _k25:W.ok 15 _F745_0.c25=true:=by decide +kernel
private theorem _k26:W.ok 15 _F745_0.c26=true:=by decide +kernel
private theorem _k27:W.ok 15 _F745_0.c27=true:=by decide +kernel
private theorem _k28:W.ok 15 _F745_0.c28=true:=by decide +kernel
private theorem _k29:W.ok 16 _F745_0.c29=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x302:Rules53 .g 128 ⟨192256,192256,-538624,119084,150228,-269312,-73172,0,6590,538624,0,0,-80920,0,7963,0,5452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·exact W.g11 _k10 0 m7 erz ezr h.q.hc un m8 k4
  ·exact W.g11 _k10 1 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 2 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 3 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 4 ez kwz h.q.hc h.q.hi kz uk h.q.hL m8 uv m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g12 _k11 0 F1 m0 ie Q6 G0 Q9 F9 uk F0 m8 h.q.hK hg
   ·exact W.g13 _k14 0 m7 m0 ie G0 F3 Q9 F9 Q5 F1 av F0 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g12 _k11 1 G0 m7 F1 Q9 F9 ie m0 uv F0 m8 Q5 hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with m1|m1
    ·rcases step53 r (140) with m2|m2
     ·exact False.elim (W.f8 _k7 0 h.q.hv.1 m7 G0 F3 h.q.hv.2 F9 m0 m2 hg)
     ·exact W.g13 _k14 1 hg m7 m2 h.q.hv.2 G0 Q9 F9 av m0 un F0 m8 m1
    ·rcases h.bucket hg with m2|⟨m2,u5⟩|⟨m2,u5⟩|⟨m2,u5⟩
     ·rcases h.uCases with m4|⟨m4,k8,p3,p7,p9⟩
      ·exact W.g12 _k11 2 cm m7 G0 ie m1 m2 F9 F1 Q5 F0 m8 m4
      ·exact W.g13 _k14 2 hg m7 ie p3 G0 Q9 F9 Q5 m0 uv F0 m8 m4
     ·exact W.g13 _k14 3 F1 m7 u5 F3 m0 ie F9 G0 Q5 av F0 m8 m2
     ·exact W.g13 _k14 4 u5 Q5 G0 F3 m0 m7 F9 ie F1 av F0 m8 m2
     ·exact W.g13 _k14 5 m7 Q5 G0 F3 u5 m0 F9 ie F1 av F0 m8 m2
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 0 m0 m7)
   ·exact W.g12 _k11 3 G0 ie her gr F9 Q5 F1 Q9 m6 k0 um m7
   ·exact W.g12 _k11 4 hw ie Q6 her gr cm F1 uv F0 k0 m0
  ·exact W.g12 _k11 5 hw ie Q6 her gr cm uv F1 F0 k0 m7
  ·exact W.g12 _k11 6 hw ie Q6 her gr uv cm F1 F0 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g14 _k19 0 hk Q5 G0 h.q.ha m0 Q9 F9 ie F1 av wax0 wax1 lmu hg
    ·exact W.g13 _k14 6 G0 hk F1 m0 Q9 F9 ie uv wax0 wax1 lmu Q5 hg
   ·rcases nu with m0|m0
    ·exact W.g14 _k19 1 hk Q5 G0 h.q.ha m0 Q9 F9 ie F1 av wax3 wax0 hg wax1
    ·exact W.g13 _k14 7 G0 hk F1 m0 Q9 F9 ie uv wax3 wax0 hg Q5 wax1
   ·rcases nu with m0|m0
    ·exact W.g14 _k19 2 hk Q5 G0 h.q.ha wax0 Q9 F9 ie F1 av hg m0 lmu wax3
    ·exact W.g13 _k14 8 G0 hk F1 wax0 Q9 F9 ie uv hg m0 lmu Q5 wax3
   ·exact W.g12 _k11 7 re h.q.hr F9 ur ie m3 F1 G0 hk cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g14 _k19 3 hk Q5 G0 h.q.ha m0 F1 F9 ie cm av y hL lmu m3
   ·exact W.g13 _k14 9 G0 hk F1 m0 ie F9 Q5 cm y ue lmu h.q.hr m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 1 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 2 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g13 _k14 10 hw av un ie G0 Q9 F9 Q7 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with m0|m0
    ·rcases step53 k (69) with m1|m1
     ·exact False.elim (W.f8 _k7 3 m1 high.eq Q8 Q7 F3 G0 F9 hg wax0)
     ·exact W.g13 _k14 11 high.eq la av Q6 Q9 F9 m1 hg m0 un F0 wax1 wax0
    ·rcases h.uCases with m1|⟨m1,u0,u3,u4,u7⟩
     ·rcases h.highCash64 high with ⟨m2,u5⟩|m2|⟨m2,u5,k3,k5⟩|⟨m2,u5,k3,k5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 0 m2 m1 m4)
       ·rcases step53 k (70) with m5|m5
        ·exact W.g12 _k11 8 m1 m5 m0 m3 cm G0 Q7 F9 F0 wax1 ie wax0
        ·rcases h.vCases with m9|⟨m9,k9,k7,p4,p5,n8⟩
         ·exact W.g12 _k11 9 m0 m9 F1 m3 cm m5 m1 F0 wax1 Q5 wax0
         ·exact False.elim (W.f1 _k0 0 p5 m2)
      ·exact W.g13 _k14 12 m0 high.eq F1 m2 m3 wax0 ie Q5 F0 wax1 m1 cm
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 1 ay u5 m4)
       ·rcases step53 r (116) with m5|m5
        ·exact False.elim (W.f9 _k8 0 G0 wax0 u5 Q7 ie F9 high.eq hg m0 m5)
        ·exact W.g13 _k14 13 m5 ie m1 G0 wax0 m3 F9 high.eq cm F0 wax1 F1 u5
      ·exact False.elim (W.f9 _k8 1 Q8 high.eq G0 Q6 hw F9 k3 hg Q7 wax0)
     ·exact W.g13 _k14 14 hg G0 high.eq u3 uv Q9 F9 wax0 Q5 ie m1 F0 wax1
   ·exact W.g13 _k14 15 F9 high.eq G0 Q5 Q9 ie hg av un wax1 wax3 wax0
   ·rcases step53 r (89) with m0|m0
    ·exact W.g13 _k14 16 Q7 G0 m0 F3 high.eq Q9 F9 hg ie av F0 wax2 wax0
    ·rcases h.uCases with m1|⟨m1,u0,u3,u4,u7⟩
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases step53 k (83) with m4|m4
       ·rcases step53 e (0) with m5|m5
        ·exact False.elim (W.f7 _k6 0 m5 F9 ie m0 Q7 m4 G0 wax0)
        ·exact W.g12 _k11 10 m5 m2 m3 F9 cm m0 G0 m1 F0 wax2 wax0
       ·exact W.g12 _k11 11 Q5 F1 m0 m1 m3 m2 cm m4 F0 wax2 wax0
      ·exact W.g13 _k14 17 ie high.eq F1 G0 u5 Q9 m2 F9 hg m1 F0 wax2 wax0
     ·rcases step53 r (91) with m2|m2
      ·exact W.g13 _k14 18 high.eq G0 u3 Q7 Q9 m2 ie hg F9 um F0 wax2 wax0
      ·exact W.g12 _k11 12 m2 G0 uv m3 cm Q5 F9 m1 F0 wax2 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m0 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (43) with m5|m5
        ·exact W.g14 _k19 4 uv cm m5 ie m0 av lm high.eq m4 wax1 wax2 Q9 wax0
        ·exact W.g12 _k11 13 cm uv high.w5 m3 ie m5 F1 Q5 wax1 wax2 wax0
       ·rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
        ·exact W.g13 _k14 19 Q9 Q8 F3 hg high.w2 lm Q7 m5 av wax1 wax2 wax0
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·rcases step53 k (106) with u1|u1
          ·exact W.g13 _k14 20 u1 cm high.eq ie m5 m3 lm Q7 m9 wax1 wax2 wax0
          ·exact W.g12 _k11 14 m5 F1 Q5 wax0 cm m3 m2 u1 m9 wax1 wax2
         ·rcases splitGap53 h.q.hp (by decide) (43) with u1|u1
          ·exact W.g13 _k14 21 m2 cm k7 ie u1 Q9 high.eq lm um wax1 wax2 wax0
          ·exact W.g12 _k11 15 u1 cm high.w5 F1 m3 ie m2 um wax1 wax2 wax0
      ·exact False.elim (W.f1 _k0 0 k2 m0)
    ·rcases splitGap53 h.q.hp (by decide) (42) with m1|m1
     ·exact W.g13 _k14 22 av Q8 m6 lm Q9 hg Q6 un wax1 wax2 m1 wax0
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·exact W.g14 _k19 5 high.eq m2 Q5 F1 m3 m6 cm m0 ut wax1 wax2 m1 wax0
      ·exact W.g13 _k14 23 high.eq high.w2 m2 F1 m3 ie cm uv wax1 wax2 u5 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g14 _k19 6 cm F3 lm m3 F1 m6 m1 m0 ut wax1 wax2 high.eq wax0
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 4 Q7 high.eq lm m6 m2 ay ie)
      ·rcases step53 k (106) with m4|m4
       ·exact W.g15 _k25 0 Q6 cm ya lm m4 m3 m2 high.eq m0 ut wax1 wax2 ie wax0
       ·exact W.g14 _k19 7 Q5 hg m6 m1 F1 Q9 high.eq m4 m0 ut wax1 wax2 wax0
     ·exact False.elim (W.f6 _k5 1 m1 high.w2 m6 ie u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 5 Q7 m6 ay high.eq lm ie m2)
      ·rcases step53 k (106) with m4|m4
       ·exact W.g15 _k25 1 Q6 m4 lm high.eq m3 cm ya m2 m0 ut wax1 wax2 ie wax0
       ·exact W.g14 _k19 8 m4 high.eq ie m6 wax0 Q9 m1 m0 ut wax1 wax2 F1 hg
     ·exact False.elim (W.f6 _k5 2 m6 m1 high.w2 ie u0)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
     ·rcases h.cash67 with m1|⟨m1,u0⟩
      ·exact False.elim (W.f1 _k0 1 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
        ·rcases splitGap53 h.q.hp (by decide) (43) with m5|m5
         ·exact W.g14 _k19 9 uv cm m5 ie m0 av lm high.eq m4 F0 y7 Q9 wax0
         ·exact W.g12 _k11 16 cm uv high.w5 m3 ie m5 F1 Q5 F0 y7 wax0
        ·rcases splitGap53 h.q.hp (by decide) (42) with m5|m5
         ·exact W.g13 _k14 24 Q9 Q8 F3 hg high.w2 m5 lm Q7 av F0 y7 wax0
         ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
          ·rcases step53 k (138) with u1|u1
           ·exact W.g13 _k14 25 u1 cm high.eq ie m5 m3 lm Q7 m9 F0 y7 wax0
           ·exact W.g12 _k11 17 u1 Q5 eq7 cm m3 m2 m5 m9 F0 y7 F1
          ·rcases splitGap53 h.q.hp (by decide) (43) with u1|u1
           ·exact W.g13 _k14 26 m2 cm k7 ie u1 Q9 high.eq lm um F0 y7 wax0
           ·exact W.g12 _k11 18 u1 cm high.w5 F1 m3 ie m2 um F0 y7 wax0
       ·exact False.elim (W.f1 _k0 0 k2 m0)
     ·rcases splitGap53 h.q.hp (by decide) (42) with m1|m1
      ·exact W.g13 _k14 27 lm Q8 m6 av Q9 hg Q6 un F0 y7 m1 wax0
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·exact W.g14 _k19 10 m6 m2 cm Q5 m3 F1 high.eq m0 ut F0 y7 m1 wax0
       ·exact W.g13 _k14 28 ie high.w2 cm m2 m3 F1 high.eq uv F0 y7 u5 wax0
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g14 _k19 11 cm F3 lm m3 F1 m6 m1 m0 ut F0 y7 high.eq wax0
      ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
       ·rcases step53 k (138) with m4|m4
        ·exact W.g15 _k25 2 Q6 ya high.eq lm m3 m4 cm m2 m0 ut F0 y7 ie wax0
        ·exact W.g14 _k19 12 Q5 hg m6 F1 Q9 high.eq m4 m0 ut F0 y7 m1 eq7
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 5 Q7 m6 ay high.eq lm ie m2)
       ·rcases step53 k (138) with m4|m4
        ·exact W.g15 _k25 3 Q6 cm m4 lm m3 high.eq ya m2 m0 ut F0 y7 ie wax0
        ·exact W.g14 _k19 13 high.eq ie m6 m4 Q9 eq7 m1 m0 ut F0 y7 F1 hg
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·exact W.g13 _k14 29 ge8 high.eq lm F1 ie m3 cm high.w2 av F0 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g13 _k14 30 F1 high.eq Q5 u6 F3 m0 F9 ie G0 av F0 y m3
   ·exact W.g13 _k14 31 G0 av u6 high.eq Q5 F9 m3 ie un m6 y m0
   ·exact W.g13 _k15 0 m0 F1 lm u6 ie high.eq m3 high.w2 av F0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g13 _k15 1 F1 u6 Q5 m0 F3 high.eq F9 ie G0 av F0 y m3
   ·exact W.g13 _k15 2 u6 F1 av Q5 high.eq high.w2 F9 ie F3 G0 m6 y m3
   ·exact W.g13 _k15 3 m0 m3 F1 lm high.eq ie cm high.w2 av F0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g13 _k15 4 av high.eq Q5 F1 u6 lm F9 ie G0 un F0 y m3
theorem JoinG73p256x314:Rules53 .g 256 ⟨773120,773120,-2154496,479792,597456,-1077248,-293328,0,24290,2154496,0,0,-321098,0,30422,1349,21707⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·exact W.g12 _k11 19 m7 erz ezr h.q.hc un m8 k0 k4
  ·exact W.g12 _k11 20 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 21 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 22 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 23 ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX m8 uv m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g13 _k15 5 F1 m0 ie Q6 G0 Q9 F9 uk F0 F4 m8 h.q.hK hg
   ·exact W.g14 _k19 14 h.q.hK m0 ie G0 F3 Q9 F9 Q5 F1 av F0 F4 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g13 _k15 6 G0 m7 F1 Q9 F9 ie m0 uv F0 F4 m8 Q5 hg
   ·rcases h.far1 hg more m7 with m1|m1
    ·rcases step53 r (281) with m2|m2
     ·exact W.g14 _k19 15 h.q.hv.1 m7 ie G0 F3 Q9 F9 av m0 m2 F0 m1 m8 hg
     ·rcases h.bucket hg with m4|⟨m4,k8⟩|⟨m4,k8⟩|⟨m4,k8⟩
      ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
       ·rcases h.vCases with m9|⟨m9,k9,k7,p4,p5,n8⟩
        ·rcases step53 k (115) with u1|u1
         ·rcases step53 e (0) with u8|u8
          ·exact False.elim (W.f7 _k6 1 ie m7 u8 u1 G0 F9 h.q.hv.1 m2)
          ·exact W.g13 _k15 7 u8 cm G0 m4 F9 m9 m5 F0 m1 m8 m7 m2
         ·exact W.g13 _k15 8 cm m7 m9 F1 ie m2 m4 u1 m5 F0 m1 m8
        ·exact W.g14 _k19 16 hg m7 m9 F1 G0 Q9 F9 k9 m0 m5 F0 m1 m8 ie
       ·rcases step53 r (283) with m9|m9
        ·exact W.g14 _k19 17 hg m7 ie p6 G0 Q9 F9 h.q.hv.1 m0 m9 F0 m1 m8 um
        ·exact W.g13 _k15 9 cm m7 Q5 m9 m4 F9 uv G0 F0 m1 m8 m5
      ·exact W.g14 _k19 18 F1 m7 k8 F3 m0 ie F9 G0 Q5 av F0 m1 m8 m4
      ·exact W.g14 _k19 19 k8 Q5 G0 F3 m0 m7 F9 ie F1 av F0 m1 m8 m4
      ·exact W.g14 _k19 20 m7 Q5 G0 F3 k8 m0 F9 ie F1 av F0 m1 m8 m4
    ·exact W.g14 _k19 21 F1 m7 cm ie F3 m0 F9 G0 Q5 av F0 F4 m8 m1
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 1 m0 m7)
   ·exact W.g13 _k15 10 G0 ie her gr F9 Q5 F1 Q9 m6 F4 k0 um m7
   ·exact W.g13 _k15 11 hw ie Q6 her gr cm F1 uv F0 F4 k0 m0
  ·exact W.g13 _k15 12 hw ie Q6 her gr cm uv F1 F0 F4 k0 m7
  ·exact W.g13 _k15 13 hw ie Q6 her gr uv cm F1 F0 F4 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 4 hk Q5 G0 h.q.ha m0 Q9 F9 ie F1 av wax0 hX wax1 lmu hg
    ·exact W.g14 _k19 22 G0 hk F1 m0 Q9 F9 ie uv wax0 hX wax1 lmu Q5 hg
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 5 hk Q5 G0 h.q.ha m0 Q9 F9 ie F1 av wax3 wax0 hg xmu wax1
    ·exact W.g14 _k19 23 G0 hk F1 m0 Q9 F9 ie uv wax3 wax0 hg xmu Q5 wax1
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 6 hk Q5 G0 h.q.ha wax0 Q9 F9 ie F1 av hg m0 xmu lmu wax3
    ·exact W.g14 _k19 24 G0 hk F1 wax0 Q9 F9 ie uv hg m0 xmu lmu Q5 wax3
   ·exact W.g13 _k15 14 re h.q.hr F9 ur ie m3 F1 G0 hk wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g15 _k25 7 hk Q5 G0 h.q.ha m0 F1 F9 ie cm av y hX hL lmu m3
   ·exact W.g14 _k19 25 G0 hk F1 m0 ie F9 Q5 cm y ue xmu lmu h.q.hr m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 7 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 8 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g14 _k19 26 hw av un ie G0 Q9 F9 Q7 hg high.eq wax1 F4 wax2 wax0
   ·rcases step53 r (230) with m0|m0
    ·rcases splitGap53 h.q.hp (by decide) (114) with m1|m1
     ·exact False.elim (W.f9 _k8 2 m1 high.eq Q6 Q7 F3 G0 F9 hg Q8 wax0)
     ·exact False.elim (W.f9 _k8 3 m1 high.eq G0 F3 m0 F9 wax0 hg Q7 ie)
    ·rcases h.uCases with m1|⟨m1,u0,u3,u4,u7⟩
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with m4|m4
       ·exact W.g13 _k15 15 m4 m1 m0 wax0 m3 F9 m2 G0 cm F0 F4 wax1
       ·rcases step53 k (141) with m5|m5
        ·exact W.g13 _k15 16 m4 cm m1 m5 ie m3 F9 G0 F0 F4 wax1 Q7 wax0
        ·exact W.g13 _k15 17 Q5 m4 wax0 F1 m3 m2 m1 cm F0 F4 wax1 m5
      ·rcases splitGap53 h.q.hp (by decide) (115) with m4|m4
       ·exact False.elim (W.f6 _k5 4 m4 wax0 Q6 k5 u5 hg high.eq)
       ·exact W.g14 _k19 27 m4 wax0 uv m2 F1 m3 cm high.eq F0 F4 wax1 u5 ie
     ·rcases step53 k (141) with m2|m2
      ·rcases step53 e (0) with m4|m4
       ·exact False.elim (W.f9 _k8 4 G0 Q7 ie m2 F9 hg u3 high.eq m4 wax0)
       ·exact W.g14 _k19 28 hg uv Q8 G0 Q9 F9 m4 u3 high.eq m1 F0 F4 wax1 wax0
      ·rcases h.fix with m4|⟨m4,k8,p3⟩
       ·exact False.elim (W.f1 _k0 1 u0 m4)
       ·rcases h.cash67 with m5|⟨m5,p8⟩
        ·exact False.elim (W.f1 _k0 0 m5 u0)
        ·rcases step53 r (232) with m9|m9
         ·exact False.elim (W.f5 _k4 0 m9 u3 m2 hg high.eq wax0)
         ·exact W.g13 _k15 18 F1 m2 uv cm m3 Q5 m9 F0 F4 wax1 m1 wax0
   ·exact W.g14 _k19 29 F9 high.eq G0 Q5 Q9 ie hg av un wax1 wax2 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (89) with m0|m0
    ·rcases step53 k (165) with m1|m1
     ·exact False.elim (W.f8 _k7 9 high.eq Q7 Q8 F3 G0 F9 hg m1 wax0)
     ·exact W.g14 _k19 30 la F9 av m1 high.eq Q9 Q6 hg m0 un F0 wax1 wax2 wax0
    ·rcases h.uCases with m1|⟨m1,u0,u3,u4,u7⟩
     ·rcases h.highCash64 high with ⟨m2,u5⟩|m2|⟨m2,u5,k3,k5⟩|⟨m2,u5,k3,k5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 0 m2 m1 m4)
       ·rcases step53 k (166) with m5|m5
        ·exact W.g13 _k15 19 m1 F9 G0 m0 m3 cm Q7 m5 F0 wax1 wax2 ie wax0
        ·rcases h.vCases with m9|⟨m9,k9,k7,p4,p5,n8⟩
         ·exact W.g13 _k15 20 m0 cm m3 m9 m5 m1 F1 F0 wax1 wax2 Q5 wax0
         ·exact False.elim (W.f1 _k0 0 p5 m2)
      ·exact W.g14 _k19 31 ie high.eq m0 m2 cm m3 Q5 F1 F0 wax1 wax2 m1 wax0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 2 m4 ay u5)
       ·rcases step53 r (180) with m5|m5
        ·exact False.elim (W.f9 _k8 5 high.eq G0 Q7 ie F9 m5 hg u5 m0 wax0)
        ·exact W.g14 _k20 0 high.eq m1 G0 ie m3 F9 m5 cm u5 F0 wax1 wax2 F1 wax0
      ·exact W.g14 _k20 1 Q6 high.eq G0 Q9 F9 k3 hg m1 F0 wax1 wax2 Q7 wax0
     ·exact W.g14 _k20 2 F9 high.eq G0 u3 ie Q9 Q5 hg m1 F0 wax1 wax2 uv wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m0 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases step53 k (213) with m5|m5
        ·rcases step53 e (0) with m9|m9
         ·exact False.elim (W.f8 _k7 10 Q7 m9 high.eq m3 ie m5 lm wax0)
         ·exact W.g15 _k25 8 high.eq cm m0 lm m3 m9 Q8 av m4 wax1 F4 wax2 uv wax0
        ·rcases step53 r (172) with m9|m9
         ·exact False.elim (W.f8 _k7 11 Q7 av high.eq m9 wax0 m0 m5 m4 hg)
         ·exact W.g14 _k20 3 m0 cm Q5 uv F1 m3 m5 m4 wax1 F4 wax2 wax0 m9
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·rcases step53 r (170) with m9|m9
         ·exact False.elim (W.f6 _k5 5 ie hg F3 Q7 Q8 lm m9)
         ·exact W.g14 _k20 4 high.eq cm m2 m9 m5 m3 lm av wax1 F4 wax2 Q8 wax0
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·rcases step53 k (213) with u1|u1
          ·exact W.g14 _k20 5 cm high.eq ie m3 m5 u1 Q7 m9 wax1 F4 wax2 lm wax0
          ·exact W.g13 _k15 21 Q5 F1 wax0 m3 m2 u1 m9 wax1 F4 wax2 m5 cm
         ·rcases step53 k (213) with u1|u1
          ·exact W.g14 _k20 6 ie cm high.eq m5 lm m3 u1 Q7 um wax1 F4 wax2 wax0
          ·rcases step53 r (172) with u8|u8
           ·exact False.elim (W.f5 _k4 1 hg u1 k7 high.eq u8 wax0)
           ·exact W.g13 _k15 22 Q5 F1 wax0 u8 uv u1 m3 m9 wax1 F4 wax2 cm
      ·exact False.elim (W.f1 _k0 0 k2 m0)
    ·rcases splitGap53 h.q.hp (by decide) (85) with m1|m1
     ·rcases step53 r (170) with m2|m2
      ·exact False.elim (W.f7 _k6 2 Q7 Q8 m6 m2 lm hg high.eq F3)
      ·exact W.g15 _k25 9 high.eq m2 u2 cm m3 high.w2 m0 ut wax1 F4 wax2 m1 wax0
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·exact W.g15 _k25 10 high.eq m2 Q5 F1 m3 m6 cm m0 ut wax1 F4 wax2 m1 wax0
      ·exact W.g14 _k20 7 ie m2 high.eq m3 F1 cm m1 uv wax1 F4 wax2 u5 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g15 _k25 11 cm F3 lm m3 F1 m6 m1 m0 ut wax1 F4 wax2 high.eq wax0
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
      ·rcases step53 k (213) with m4|m4
       ·exact W.g16 _k29 0 m6 ya high.eq lm m3 m4 cm m2 m0 ut wax1 F4 wax2 ie wax0
       ·exact W.g15 _k25 12 Q5 hg m6 F1 Q9 high.eq m4 m0 ut wax1 F4 wax2 m1 wax0
     ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 12 m6 ay high.eq Q7 lm ie m2)
      ·rcases step53 k (213) with m4|m4
       ·exact W.g16 _k29 1 cm m4 lm high.eq m3 m6 ya m2 m0 ut wax1 F4 wax2 ie wax0
       ·exact W.g15 _k25 13 m4 high.eq ie m6 wax0 Q9 m1 m0 ut wax1 F4 wax2 F1 hg
     ·exact False.elim (W.f6 _k5 2 m6 m1 high.w2 ie u0)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
     ·rcases h.cash67 with m1|⟨m1,u0⟩
      ·exact False.elim (W.f1 _k0 1 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
        ·rcases step53 k (277) with m5|m5
         ·exact W.g15 _k25 14 cm m0 high.eq m3 ie av m5 m4 F0 F4 y7 lm wax0
         ·exact W.g15 _k25 15 av Q5 high.eq Q9 uv F1 m0 m5 m4 F0 F4 y7 eq7 cm
        ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
         ·exact W.g14 _k20 8 high.eq cm F3 m2 m5 Q9 ie lm av F0 F4 y7 wax0
         ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
          ·exact W.g14 _k20 9 cm m2 Q5 high.eq m3 m5 m9 F0 F4 y7 lm wax0
          ·rcases step53 k (277) with u1|u1
           ·exact W.g14 _k20 10 ie cm Q7 m5 high.eq m3 lm u1 um F0 F4 y7 wax0
           ·exact W.g14 _k20 11 Q9 u1 eq7 high.eq m2 Q5 av m9 F0 F4 y7 F1 cm
       ·exact False.elim (W.f1 _k0 1 m0 k2)
     ·rcases splitGap53 h.q.hp (by decide) (85) with m1|m1
      ·exact W.g14 _k20 12 F3 high.w2 m6 lm Q7 Q9 cm av F0 F4 y7 m1 wax0
      ·exact W.g15 _k25 16 m6 F1 cm u2 m3 ie high.eq m0 ut F0 F4 y7 m1 wax0
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g15 _k25 17 cm F3 lm m3 F1 m6 m1 m0 ut F0 F4 y7 high.eq wax0
      ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g15 _k25 18 F1 m1 high.eq lm m3 m6 cm m0 ut F0 F4 y7 ie wax0
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g15 _k25 19 F1 cm m6 m1 m3 high.eq lm m0 ut F0 F4 y7 ie wax0
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·exact W.g14 _k20 13 ge8 lm F1 av m3 high.eq cm high.w2 ie F0 F4 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g14 _k20 14 F1 high.eq Q5 u6 F3 m0 F9 ie G0 av F0 F4 y m3
   ·exact W.g14 _k20 15 G0 av u6 high.eq Q5 F9 m3 ie un m6 F4 y m0
   ·exact W.g14 _k20 16 m0 F1 lm u6 ie high.eq m3 high.w2 av F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g14 _k20 17 F1 u6 Q5 m0 F3 high.eq F9 ie G0 av F0 F4 y m3
   ·exact W.g14 _k20 18 u6 F1 av Q5 high.eq high.w2 F9 ie F3 G0 m6 u2 y m3
   ·exact W.g14 _k20 19 m0 m3 F1 lm high.eq ie cm high.w2 av F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g14 _k20 20 av high.eq Q5 F1 u6 lm F9 ie G0 un F0 F4 y m3
theorem JoinG73p256x316:Rules53 .g 256 ⟨1546240,1546240,-4328448,953496,1210728,-2164224,-592744,0,49390,2782208,0,0,-641274,0,60996,1207,43741⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·exact W.g12 _k11 24 m7 erz ezr h.q.hc un m8 k0 k4
  ·exact W.g12 _k11 25 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 26 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 27 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 28 ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX m8 uv m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g13 _k15 23 F1 m0 ie h.q.hK h.so h.q.hc h.b0 Q8 uv F0 F4 m8 hg
   ·exact W.g14 _k20 21 m7 m0 ie h.so h.q.hc h.b0 Q8 av un F0 F4 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g13 _k15 24 h.so m7 Q8 F1 h.q.hc h.b0 ie m0 uv F0 F4 m8 hg
   ·rcases h.far1 hg more m7 with m1|m1
    ·exact W.g14 _k20 22 h.so m7 ie Q8 h.q.hc h.b0 av m0 un F0 m1 m8 hg
    ·exact W.g14 _k20 23 av m7 cm ie m0 h.b0 h.so Q8 un F0 F4 m8 m1
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 1 m0 m7)
   ·exact W.g13 _k15 25 h.so ie Q6 her gr h.b0 cm F1 uv m6 F4 k0 m7
   ·exact W.g13 _k15 26 hw ie Q6 her gr cm F1 uv F0 F4 k0 m0
  ·exact W.g13 _k15 27 hw ie Q6 her gr cm uv F1 F0 F4 k0 m7
  ·exact W.g13 _k15 28 hw ie Q6 her gr uv cm F1 F0 F4 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 20 hk Q8 G0 m0 Q9 F9 ie av un wax0 hX wax1 lmu hg
    ·exact W.g14 _k20 24 G0 hk Q8 F1 m0 Q9 F9 ie uv wax0 hX wax1 lmu hg
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 21 hk Q8 G0 m0 Q9 F9 ie av un wax3 wax0 hg xmu wax1
    ·exact W.g14 _k20 25 G0 hk Q8 F1 m0 Q9 F9 ie uv wax3 wax0 hg xmu wax1
   ·rcases nu with m0|m0
    ·exact W.g15 _k25 22 hk Q8 G0 wax0 Q9 F9 ie av un hg m0 xmu lmu wax3
    ·exact W.g14 _k20 26 G0 hk Q8 F1 wax0 Q9 F9 ie uv hg m0 xmu lmu wax3
   ·exact W.g13 _k15 29 ur hk F9 rv ie m3 F1 G0 wax1 cm wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g15 _k25 23 hk Q8 G0 m0 av F9 ie cm un y hX hL lmu m3
   ·exact W.g14 _k20 27 G0 hk F1 m0 ie F9 cm uv y rv xmu lmu ur m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 7 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 8 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g14 _k20 28 av un ie G0 Q9 F9 Q8 hg high.eq wax1 F4 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with m2|m2
      ·exact False.elim (W.f9 _k8 2 m2 high.eq Q6 Q7 F3 G0 F9 hg Q8 wax0)
      ·rcases step53 k (140) with m4|m4
       ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
        ·exact W.g13 _k15 30 Q7 G0 m4 m3 F9 m2 cm ie m5 F0 F4 wax1 wax0
        ·exact False.elim (W.f9 _k8 6 G0 Q7 high.eq Q6 p6 Q8 F9 m0 hg wax0)
       ·rcases step53 r (230) with m5|m5
        ·exact False.elim (W.f5 _k4 2 high.eq F3 wax0 m4 m5 hg)
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·exact W.g13 _k15 31 m0 m9 m5 wax0 m3 F9 m1 G0 cm F0 F4 wax1
         ·exact False.elim (W.f6 _k5 6 m4 m0 wax0 k7 hg high.eq Q6)
     ·exact False.elim (W.f6 _k5 7 m0 high.eq u0 Q6 u4 hg wax0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.uCases with m2|⟨m2,u5,k3,k5,k2⟩
      ·exact W.g13 _k16 0 Q5 m0 m2 wax0 m3 F9 m1 F0 F4 wax1 G0 cm
      ·exact W.g14 _k20 29 m0 G0 high.eq k3 wax0 Q9 F9 m1 hg um F0 F4 wax1 ie
     ·exact W.g14 _k20 30 m0 m1 F1 wax0 m3 cm ie uv F0 F4 wax1 u0 high.eq
   ·exact W.g14 _k20 31 F9 high.eq G0 Q8 Q9 ie hg av un wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 r (178) with m2|m2
      ·exact False.elim (W.f8 _k7 13 F9 Q7 Q8 F3 high.eq G0 hg m2 wax0)
      ·rcases splitGap53 h.q.hp (by decide) (89) with m4|m4
       ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
        ·rcases step53 k (165) with m9|m9
         ·exact False.elim (W.f6 _k5 8 Q7 Q8 m9 F9 m2 G0 wax0)
         ·rcases step53 i (0) with u1|u1
          ·exact False.elim (W.f9 _k8 7 Q6 high.eq m4 la F3 u1 F9 Q7 hg wax0)
          ·exact W.g14 _k21 0 cm high.eq u1 m9 ie m3 m2 m1 av F0 wax1 wax2 wax0
        ·exact False.elim (W.f9 _k8 8 m4 high.eq Q7 p6 F9 Q8 G0 hg Q6 wax0)
       ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
        ·rcases h.highCash64 high with ⟨m9,k9⟩|m9|⟨m9,k9,k7,p4⟩|⟨m9,k9,k7,p4⟩
         ·rcases splitGap53 h.modT (by decide) (0) with u1|u1
          ·exact False.elim (W.f2 _k1 0 m9 m5 u1)
          ·rcases step53 k (166) with u8|u8
           ·exact False.elim (W.f7 _k6 3 F9 m0 G0 m4 Q7 ie u8 wax0)
           ·exact W.g13 _k16 1 m1 m4 m3 m5 u8 cm Q5 F0 wax1 wax2 F1 wax0
         ·exact W.g14 _k21 1 cm high.eq m5 F1 m4 m3 m1 Q5 F0 wax1 wax2 m9 wax0
         ·exact False.elim (W.f9 _k8 9 high.eq G0 ie F9 m0 hg m4 k9 Q7 wax0)
         ·exact False.elim (W.f9 _k8 10 Q7 Q6 m0 G0 F9 k7 hg high.eq wax0)
        ·exact False.elim (W.f9 _k8 11 ie high.eq G0 F9 m4 Q7 hg p6 m0 wax0)
     ·exact False.elim (W.f5 _k4 3 u0 high.eq m0 hg u4 wax0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g13 _k16 2 Q5 um m0 m3 F9 m1 cm F0 wax1 wax2 G0 wax0
     ·exact W.g14 _k21 2 ie high.eq F1 m0 m3 m1 cm uv F0 wax1 wax2 u0 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m0 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases step53 k (213) with m5|m5
        ·rcases step53 e (0) with m9|m9
         ·exact False.elim (W.f8 _k7 10 Q7 m9 high.eq m3 ie m5 lm wax0)
         ·rcases splitGap53 h.q.hp (by decide) (85) with u1|u1
          ·exact False.elim (W.f8 _k7 14 hg u1 Q8 m0 av Q7 lm m4 Q6)
          ·exact W.g13 _k16 3 cm um high.w5 m3 m9 u1 wax1 F4 wax2 m2 wax0
        ·rcases step53 r (172) with m9|m9
         ·exact False.elim (W.f8 _k7 11 Q7 av high.eq m9 wax0 m0 m5 m4 hg)
         ·exact W.g14 _k21 3 m0 cm Q5 uv F1 m3 m5 m4 wax1 F4 wax2 wax0 m9
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·rcases step53 r (170) with m9|m9
         ·exact False.elim (W.f6 _k5 5 ie hg F3 Q7 Q8 lm m9)
         ·rcases h.uCases with u1|⟨u1,n3,n1,n4,n5⟩
          ·rcases step53 k (213) with u8|u8
           ·rcases step53 i (0) with k6|k6
            ·exact False.elim (W.f7 _k6 4 high.eq k6 u8 m5 m3 m9 lm wax0)
            ·rcases step53 k (212) with p2|p2
             ·exact False.elim (W.f8 _k7 15 p2 high.eq ie Q8 m3 lm Q7 wax0)
             ·exact W.g13 _k16 4 ie m3 wax0 cm m9 m2 k6 p2 u1 wax1 F4 wax2
           ·exact W.g14 _k21 4 m9 F3 m5 wax0 m2 Q9 F1 high.eq u8 av wax1 F4 wax2
          ·exact False.elim (W.f6 _k5 9 hg n1 m5 Q8 lm Q6 Q7)
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·rcases step53 k (213) with u1|u1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u8|u8
           ·exact False.elim (W.f9 _k8 12 ay high.eq ie u8 m3 m5 u1 Q7 lm wax0)
           ·rcases step53 r (172) with k6|k6
            ·exact False.elim (W.f7 _k6 5 hg ie lm k6 u8 Q7 m5 ya)
            ·exact W.g13 _k16 5 k6 cm high.w5 ie m3 m2 m9 wax1 F4 wax2 u1 wax0
          ·exact W.g13 _k16 6 Q5 F1 wax0 m3 m2 u1 m9 wax1 F4 wax2 m5 cm
         ·rcases step53 k (213) with u1|u1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u8|u8
           ·exact False.elim (W.f9 _k8 13 ie high.eq m5 ay lm m3 u8 u1 Q7 wax0)
           ·rcases step53 r (172) with k6|k6
            ·exact False.elim (W.f7 _k6 6 ie lm hg k6 u8 m5 Q7 ya)
            ·rcases step53 e (0) with p2|p2
             ·exact False.elim (W.f7 _k6 7 ie high.w5 u1 p2 m3 k6 Q7 wax0)
             ·exact W.g13 _k16 7 cm high.w5 k6 m3 p2 um wax1 F4 wax2 m2 wax0
          ·rcases step53 r (172) with u8|u8
           ·exact False.elim (W.f5 _k4 1 hg u1 k7 high.eq u8 wax0)
           ·exact W.g13 _k16 8 Q5 F1 wax0 u8 uv u1 m3 m9 wax1 F4 wax2 cm
      ·exact False.elim (W.f1 _k0 0 k2 m0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
      ·rcases step53 r (170) with m4|m4
       ·exact False.elim (W.f7 _k6 2 Q7 Q8 m6 m4 lm hg high.eq F3)
       ·exact W.g15 _k25 24 high.eq m1 u2 m4 cm m3 m0 ut wax1 F4 wax2 m2 wax0
      ·exact W.g15 _k25 25 high.eq m1 Q5 F1 m3 m6 cm m0 ut wax1 F4 wax2 m2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
      ·exact False.elim (W.f7 _k6 8 m1 Q8 u0 high.eq hg high.w2 m2 Q6)
      ·exact W.g14 _k21 5 ie m1 high.eq m3 F1 cm m2 uv wax1 F4 wax2 u0 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 k (213) with m2|m2
      ·exact False.elim (W.f8 _k7 16 lm m1 m3 Q6 m6 m2 high.eq wax0)
      ·exact W.g15 _k25 26 high.eq u2 Q6 hg Q9 m2 m1 m0 ut wax1 F4 wax2 F1 wax0
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
      ·rcases step53 k (213) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f7 _k6 9 Q7 m5 ya lm Q8 hg m2 Q6)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
         ·exact False.elim (W.f9 _k8 14 Q7 m4 ay m5 m3 lm high.eq m9 ie wax0)
         ·rcases step53 r (172) with u1|u1
          ·exact False.elim (W.f7 _k6 10 m5 ya u1 hg lm Q7 m9 ie)
          ·exact W.g14 _k21 6 cm m4 high.w5 m3 u1 m1 m0 ut wax1 F4 wax2 ie wax0
       ·exact W.g15 _k25 27 Q5 hg m6 F1 Q9 high.eq m4 m0 ut wax1 F4 wax2 m1 wax0
     ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 12 m6 ay high.eq Q7 lm ie m2)
      ·rcases step53 k (213) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f7 _k6 11 m2 hg Q8 lm Q7 ya Q6 m5)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
         ·exact False.elim (W.f9 _k8 15 high.eq m4 Q7 ay m3 lm m9 ie m5 wax0)
         ·rcases step53 r (172) with u1|u1
          ·exact False.elim (W.f7 _k6 12 ie m5 u1 hg Q7 ya lm m9)
          ·exact W.g14 _k21 7 high.w5 u1 cm m3 m1 m4 m0 ut wax1 F4 wax2 ie wax0
       ·exact W.g15 _k25 28 m4 high.eq ie m6 wax0 Q9 m1 m0 ut wax1 F4 wax2 F1 hg
     ·exact False.elim (W.f6 _k5 2 m6 m1 high.w2 ie u0)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
     ·rcases h.cash67 with m1|⟨m1,u0⟩
      ·exact False.elim (W.f1 _k0 1 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
        ·rcases step53 k (277) with m5|m5
         ·rcases step53 e (0) with m9|m9
          ·exact False.elim (W.f8 _k7 17 Q7 m9 high.eq m3 ie m5 lm wax0)
          ·rcases splitGap53 h.q.hp (by decide) (85) with u1|u1
           ·exact False.elim (W.f8 _k7 14 hg u1 Q8 m0 av Q7 lm m4 Q6)
           ·exact W.g13 _k16 9 cm um high.w5 m3 m9 u1 F0 F4 y7 m2 wax0
         ·exact W.g15 _k25 29 av Q5 high.eq Q9 uv F1 m0 m5 m4 F0 F4 y7 eq7 cm
        ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
         ·rcases step53 r (170) with m9|m9
          ·exact False.elim (W.f6 _k5 5 ie hg F3 Q7 Q8 lm m9)
          ·rcases h.uCases with u1|⟨u1,n3,n1,n4,n5⟩
           ·exact W.g14 _k21 8 high.eq cm m2 m9 m5 m3 lm u1 F0 F4 y7 wax0
           ·exact False.elim (W.f6 _k5 9 hg n1 m5 Q8 lm Q6 Q7)
         ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
          ·rcases step53 k (277) with u1|u1
           ·exact W.g14 _k21 9 cm m2 ie high.eq m3 u1 m5 m9 F0 F4 y7 lm wax0
           ·exact W.g13 _k16 10 Q5 u1 eq7 m3 m2 m5 m9 F0 F4 y7 F1 cm
          ·rcases step53 k (277) with u1|u1
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u8|u8
            ·exact False.elim (W.f9 _k8 16 ie Q7 m5 ay high.eq m3 lm u1 u8 wax0)
            ·rcases step53 r (172) with k6|k6
             ·exact False.elim (W.f7 _k6 13 ie Q7 hg lm k6 m5 u8 ya)
             ·exact W.g13 _k16 11 ie cm m2 high.w5 u1 m3 k6 um F0 F4 y7 wax0
           ·exact W.g14 _k21 10 Q9 u1 eq7 high.eq m2 Q5 av m9 F0 F4 y7 F1 cm
       ·exact False.elim (W.f1 _k0 1 m0 k2)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
       ·rcases step53 r (170) with m4|m4
        ·exact False.elim (W.f7 _k6 14 lm Q8 m6 m4 Q7 hg high.eq F3)
        ·exact W.g15 _k25 30 m1 high.eq m4 u2 m3 cm m0 ut F0 F4 y7 m2 wax0
       ·exact W.g15 _k25 31 m6 m1 cm Q5 m3 F1 high.eq m0 ut F0 F4 y7 m2 wax0
      ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
       ·exact False.elim (W.f7 _k6 15 high.eq Q8 u0 m1 hg high.w2 m2 Q6)
       ·exact W.g14 _k21 11 F1 cm m1 m3 ie high.eq m2 uv F0 F4 y7 u0 wax0
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases step53 k (277) with m2|m2
       ·exact False.elim (W.f8 _k7 18 lm m1 m3 Q6 m6 m2 high.eq wax0)
       ·exact W.g15 _k26 0 high.eq u2 Q6 hg Q9 m2 m1 m0 ut F0 F4 y7 F1 eq7
      ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
       ·rcases step53 k (277) with m4|m4
        ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
         ·exact False.elim (W.f7 _k6 16 Q7 lm ya Q6 Q8 hg m2 m5)
         ·exact W.g15 _k26 1 lm high.eq m5 high.w5 m3 cm m4 m0 ut F0 F4 y7 ie wax0
        ·exact W.g15 _k26 2 Q5 hg m6 F1 Q9 high.eq m4 m0 ut F0 F4 y7 m1 eq7
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 5 Q7 m6 ay high.eq lm ie m2)
       ·rcases step53 k (277) with m4|m4
        ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
         ·exact False.elim (W.f7 _k6 17 Q7 hg Q8 lm m2 ya Q6 m5)
         ·exact W.g15 _k26 3 m4 lm high.w5 m5 cm m3 high.eq m0 ut F0 F4 y7 ie wax0
        ·exact W.g15 _k26 4 high.eq m1 ie m6 m4 Q9 eq7 m0 ut F0 F4 y7 F1 hg
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·exact W.g14 _k21 12 ge8 lm F1 high.w5 m3 high.eq cm high.w2 ie F0 F4 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g14 _k21 13 av high.eq Q8 u6 m0 F9 ie G0 un F0 F4 y m3
   ·exact W.g14 _k21 14 G0 av u6 high.eq Q8 F9 m3 ie un m6 F4 y m0
   ·exact W.g14 _k21 15 m0 F1 lm u6 ie high.eq m3 high.w2 high.w5 F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g14 _k21 16 av u6 Q8 m0 high.eq F9 ie G0 un F0 F4 y m3
   ·exact W.g14 _k21 17 m3 F1 av Q5 high.eq high.w2 F9 ie cm G0 m6 u2 y F3
   ·exact W.g14 _k21 18 m0 m3 F1 lm high.eq ie cm high.w2 high.w5 F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g14 _k21 19 av high.eq Q5 high.w2 u6 F9 ie G0 un F0 F4 y m3
theorem JoinG73p256x338:Rules53 .g 256 ⟨1731899392,300099584,-4801593344,1074685472,1326111200,-2400796672,-657213920,0,44119437,1548093440,0,276301824,-701898516,0,65159508,2704682,48127382⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·rcases h.zeros60 with ⟨m0,m6⟩|⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m1|m1
    ·exact W.g13 _k16 12 erz G0 Q9 F8 Q7 ezr m1 h.q.he.2 m8 k0 k4 ez m0
    ·exact W.g13 _k16 13 ez m7 re erz ezr Q9 F8 G0 un m8 k0 k4 m1
   ·rcases step53 k (-1) with m1|m1
    ·exact W.g13 _k16 14 h.q.hs Q8 re Q9 G0 Q7 m7 uk ut m8 k0 k4 m1
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·rcases step53 r (0) with m4|m4
      ·exact W.g13 _k16 15 m7 m2 erz ezr Q9 F8 m4 m1 h.pay.pole.1 re m8 k0 k4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
       ·exact W.g15 _k26 5 m6 m7 m5 m2 Q9 F8 ay ez m0 ut m8 k0 k4 erz m4
       ·rcases step53 e (0) with m9|m9
        ·exact W.g13 _k16 16 m1 m9 G0 m7 Q9 F8 m2 m4 m0 ut m8 k0 k4
        ·exact W.g15 _k26 6 m7 erz m9 Q9 F8 ez Q7 ue ut m8 k0 k4 h.oddLimit m5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact W.g14 _k21 20 m7 m6 ez vr Q8 Q9 F8 h.q.hi uv ut m8 k0 k4 u5
   ·exact W.g14 _k21 21 G0 m6 ez m7 Q9 F8 erz u2 h.pay.pole.1 un m8 k0 k4 ezr
   ·exact W.g14 _k21 22 u2 ez m7 ut Q9 F8 av h.q.hi Q5 G0 m8 k0 k4 m6
   ·exact W.g14 _k21 22 u2 ez m7 ut Q9 F8 av h.q.hi Q5 G0 m8 k0 k4 m6
   ·exact W.g14 _k21 23 u2 ez m7 Q9 F8 erz Q5 m0 ut m8 k0 k4 G0 m6
   ·exact W.g14 _k21 24 u2 ez m7 Q9 Q5 G0 F8 erz m0 ut m8 k0 k4 m6
  ·exact W.g13 _k16 17 ez Q7 ezr Q9 F8 erz Q8 h.q.hr ut h.q.hL h.q.hX m8 m7
  ·exact W.g13 _k16 18 ez h.q.hr ezr Q9 F8 erz Q8 ut h.q.hL h.q.hX m8 Q7 m7
  ·exact W.g13 _k16 19 ez h.q.hr ezr Q9 F8 erz Q8 ut h.q.hL h.q.hX m8 Q7 m7
  ·exact W.g13 _k16 20 h.q.he.2 ez kwz Q9 F8 Q7 kz uk ut h.q.hL h.q.hX m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g14 _k21 25 F1 m0 Q6 h.q.hK G0 Q9 F8 Q8 uv ut F0 F4 m8 hg
   ·exact W.g15 _k26 7 m7 m0 Q6 G0 h.q.ha Q9 F8 Q8 av Q1 h.q.hv.1 F0 F4 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g14 _k21 26 G0 m7 Q8 F1 Q9 F8 Q6 m0 uv ut F0 F4 m8 hg
   ·rcases h.far1 hg more m7 with m1|m1
    ·rcases step53 k (114) with m2|m2
     ·exact W.g15 _k26 8 Q8 h.b0 m2 Q6 h.q.ha G0 Q9 h.q.hv.1 m0 av ut F0 m1 m8 hg
     ·rcases h.vCases with m4|⟨m4,k8,p3,p7,p9,n6⟩
      ·exact W.g15 _k26 9 G0 m7 Q6 h.q.ha m2 Q9 F8 av m0 Q1 m4 F0 m1 m8 hg
      ·exact W.g15 _k26 10 G0 m7 Q6 Q8 av Q9 F8 k8 m0 Q1 ut F0 m1 m8 hg
    ·exact W.g15 _k26 11 av m7 cm Q6 h.q.ha m0 F8 G0 Q8 Q1 h.q.hv.1 F0 F4 m8 m1
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 1 m0 m7)
   ·exact W.g14 _k21 27 G0 ie Q6 her gr F8 cm F1 uv ut m6 F4 k0 m7
   ·exact W.g14 _k21 28 hw ie Q6 her gr F8 cm F1 uv ut F0 F4 k0 m0
  ·exact W.g14 _k21 29 hw ie Q6 her gr F8 ut cm uv F1 F0 F4 k0 m7
  ·exact W.g14 _k21 30 hw ie Q6 her gr F8 uv cm F1 ut F0 F4 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g16 _k29 2 hk Q8 G0 h.q.ha m0 Q9 F8 Q6 av Q1 Q7 wax0 hX wax1 lmu hg
    ·exact W.g15 _k26 12 G0 hk Q8 F1 m0 Q9 F8 Q6 uv ut wax0 hX wax1 lmu hg
   ·rcases nu with m0|m0
    ·exact W.g16 _k29 3 hk Q8 G0 h.q.ha m0 Q9 F8 Q6 av Q1 Q7 wax3 wax0 hg xmu wax1
    ·exact W.g15 _k26 13 G0 hk Q8 F1 m0 Q9 F8 Q6 uv ut wax3 wax0 hg xmu wax1
   ·rcases nu with m0|m0
    ·exact W.g16 _k29 4 hk Q8 G0 h.q.ha wax0 Q9 F8 Q6 av Q1 Q7 hg m0 xmu lmu wax3
    ·exact W.g15 _k26 14 G0 hk Q8 F1 wax0 Q9 F8 Q6 uv ut hg m0 xmu lmu wax3
   ·rcases nu with m0|m0
    ·exact W.g16 _k29 5 hk Q8 G0 rv m0 m3 F8 Q6 av Q1 un re cm xmu lmu wax2
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.uCases with m2|⟨m2,u5,k3,k5,k2⟩
      ·rcases nearDiv53 nuq with m4|⟨m4,k8⟩
       ·exact W.g15 _k26 15 G0 hk Q6 m1 m0 m3 F8 Q8 m2 ut wax1 cm wax0 m4 wax2
       ·rcases step53 k (-1) with m5|m5
        ·exact False.elim (W.f7 _k6 18 Q8 re Q7 ie h.b0 G0 hk m5)
        ·rcases step53 b (0) with m9|m9
         ·exact W.g14 _k21 31 re m1 m9 hk m3 F8 G0 m5 uk ut wax1 cm wax0 wax2
         ·exact W.g14 _k22 0 re m5 m2 ie m3 F8 Q6 hk ut wax1 cm wax0 m9 wax2
      ·exact W.g14 _k22 1 uk hk Q6 u5 m3 F8 uv Q8 wax1 cm wax0 ur m2 wax2
     ·have vr:=hv m1
      rcases nearDiv53 nuq with m2|⟨m2,u5⟩
      ·exact W.g15 _k26 16 G0 hk Q8 m0 m3 F8 F1 Q6 uv ut wax1 cm wax0 m2 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 3 vr Q6 m4)
       ·exact W.g14 _k22 2 m4 ie F1 Q6 m3 F8 G0 uv ut wax1 cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g16 _k29 6 hk Q8 G0 h.q.ha m0 av F8 Q6 cm Q1 Q7 y hX hL lmu m3
   ·exact W.g15 _k26 17 G0 hk Q8 m0 Q6 F8 cm re ut y rv xmu lmu uv m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q1:=h.pay.pole.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F8:=h.bi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 7 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 8 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g15 _k26 18 av G0 Q1 la Q6 h.q.hc ut Q8 hg high.eq wax1 F4 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with m2|m2
      ·exact False.elim (W.f9 _k8 2 m2 high.eq Q6 Q7 F3 G0 F9 hg Q8 wax0)
      ·rcases h.uCases with m4|⟨m4,k8,p3,p7,p9⟩
       ·rcases h.highCash64 high with ⟨m5,p8⟩|m5|⟨m5,p8,p6,n0⟩|⟨m5,p8,p6,n0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with m9|m9
         ·exact False.elim (W.f2 _k1 0 m5 m4 m9)
         ·exact W.g14 _k22 3 m9 G0 Q6 m1 m3 m4 F8 cm m2 ie F0 F4 wax1 wax0
        ·rcases step53 k (140) with m9|m9
         ·exact False.elim (W.f9 _k8 17 Q7 high.eq G0 m9 m3 F9 m2 ie m5 wax0)
         ·exact W.g15 _k26 19 high.eq m9 Q6 wax0 m3 F8 m1 la cm m4 ut F0 F4 wax1 m2
        ·exact W.g15 _k26 20 wax0 p8 G0 Q8 h.q.hc Q7 high.eq hg Q6 ut F0 F4 wax1 m4 m0
        ·exact False.elim (W.f9 _k8 18 high.eq G0 Q6 m0 F9 p6 hg Q7 wax0)
       ·exact False.elim (W.f9 _k8 19 m0 G0 high.eq p3 wax0 F9 Q7 hg Q8 Q6)
     ·exact False.elim (W.f6 _k5 7 m0 high.eq u0 Q6 u4 hg wax0)
    ·exact W.g14 _k22 4 m0 G0 F1 cm m3 F8 wax0 uv ut F0 F4 wax1 Q8 ie
   ·exact W.g15 _k26 21 high.eq G0 Q8 la h.q.hc Q6 hg av Q1 ut wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 r (178) with m2|m2
      ·exact False.elim (W.f8 _k7 13 F9 Q7 Q8 F3 high.eq G0 hg m2 wax0)
      ·rcases h.uCases with m4|⟨m4,k8,p3,p7,p9⟩
       ·rcases step53 k (165) with m5|m5
        ·exact False.elim (W.f6 _k5 8 Q7 Q8 m5 F9 m2 G0 wax0)
        ·exact W.g15 _k26 22 Q6 high.eq m5 Q8 h.q.hc F8 m1 la hg av ut F0 wax1 wax2 wax0
       ·exact False.elim (W.f8 _k7 19 Q8 high.eq G0 p3 F9 Q7 m0 hg wax0)
     ·exact False.elim (W.f5 _k4 3 u0 high.eq m0 hg u4 wax0)
    ·exact W.g14 _k22 5 Q6 Q8 m0 F1 m3 F8 cm uv ut F0 wax1 wax2 G0 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.cash67 with m2|⟨m2,u5⟩
      ·exact False.elim (W.f1 _k0 1 m0 m2)
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f8 _k7 20 hg Q8 m0 m5 Q7 lm av m4 Q6)
        ·exact W.g14 _k22 6 ie cm m0 m3 F8 m5 high.w5 uv m4 wax1 F4 wax2 Q6 wax0
       ·exact W.g15 _k26 23 cm Q8 m4 high.eq m1 m3 F8 lm high.w2 Q6 av wax1 F4 wax2 wax0
     ·exact False.elim (W.f1 _k0 1 m0 u7)
    ·rcases splitGap53 h.q.hp (by decide) (84) with m1|m1
     ·exact False.elim (W.f6 _k5 10 Q7 Q8 F3 lm hg Q6 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases step53 a (0) with m4|m4
       ·rcases step53 r (170) with m5|m5
        ·exact False.elim (W.f5 _k4 4 F3 m5 high.eq m6 hg m1)
        ·exact W.g15 _k26 24 F1 m5 av m4 high.eq m3 F8 cm m1 Q1 un wax1 F4 wax2 wax0
       ·exact W.g15 _k26 25 m4 m2 u2 m1 high.eq m3 F8 m6 cm m0 ut wax1 F4 wax2 wax0
      ·exact W.g15 _k26 26 Q6 high.w2 m2 high.eq m3 F8 Q8 cm uv ut wax1 F4 wax2 u5 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 b (0) with m2|m2
      ·exact W.g15 _k26 27 cm F3 lm m3 m2 Q6 m6 m1 av ut wax1 F4 wax2 high.eq wax0
      ·exact False.elim (W.f4 _k3 0 F8 m1 Q6 m6 m2)
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m1)
     ·rcases step53 k (212) with m2|m2
      ·exact False.elim (W.f8 _k7 21 Q7 high.eq m2 lm m3 Q8 ie wax0)
      ·exact W.g15 _k26 28 u2 cm m6 ie m3 F8 high.eq m2 m0 ut wax1 F4 wax2 lm wax0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
     ·exact False.elim (W.f8 _k7 12 m6 ay high.eq Q7 lm ie m1)
     ·rcases step53 k (212) with m2|m2
      ·exact False.elim (W.f8 _k7 22 lm Q8 m2 high.eq m3 Q7 ie wax0)
      ·exact W.g15 _k26 29 high.eq ie lm wax0 m3 F8 m6 u2 m0 ut wax1 F4 wax2 m2 cm
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g15 _k26 30 lm Q8 high.eq m3 F8 Q6 cm high.w2 uv ut F0 F4 y7 high.w5 wax0
    ·exact W.g15 _k26 31 ge8 lm ut Q8 m3 F8 Q6 cm high.w2 high.w5 high.eq F0 F4 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g15 _k27 0 av high.eq Q8 u6 ut m0 la Q6 G0 Q1 F0 F4 y m3
   ·exact W.g15 _k27 1 G0 la av u6 high.eq Q8 m3 Q6 Q1 ut m6 F4 y m0
   ·rcases h.mains60 high with ⟨m1,u0⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4,u7⟩|⟨m1,u0,u3,u4,u7⟩
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·exact W.g15 _k27 2 u6 Q8 high.w2 lm av F8 Q6 m3 high.eq m1 m2 F0 F4 y m0
     ·exact False.elim (W.f1 _k0 1 m1 k2)
    ·exact W.g15 _k27 3 u3 u6 Q7 high.eq Q6 F8 m3 ie av ut F0 F4 y high.w2 m0
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·exact W.g15 _k27 4 u6 m3 F3 lm F8 Q6 u0 m2 av ut F0 F4 y high.eq m0
     ·exact False.elim (W.f6 _k5 11 u3 F1 high.w2 Q6 m2 u5)
    ·exact W.g15 _k27 5 Q6 m3 high.eq lm u0 u3 F8 u6 m1 ut F0 F4 y ie m0
    ·exact W.g15 _k27 6 u6 Q6 u0 high.eq u3 F8 m3 lm m1 ut F0 F4 y ie m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g15 _k27 7 av u6 Q8 m0 ut high.eq la Q6 G0 Q1 F0 F4 y m3
   ·exact W.g15 _k27 8 u6 la av Q8 high.eq high.w2 Q6 m3 G0 ut m6 u2 y m0
   ·exact W.g15 _k27 9 m0 m3 lm Q6 high.eq F8 high.w5 cm high.w2 Q8 ut F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g15 _k27 10 av high.eq Q8 high.w2 u6 lm la Q6 G0 F8 ut F0 F4 y m3
theorem JoinG73p256x361:Rules53 .g 256 ⟨149575262208,149575262208,-419873515520,92387985840,117548771920,-209936757760,-57187276368,0,4073727925,144985747456,0,0,-62133052084,0,5909514496,117893546,4237923718⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·exact W.g12 _k11 29 m7 erz ezr h.q.hc un m8 k0 k4
  ·exact W.g12 _k11 30 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k11 31 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k12 0 un h.q.hc erz ezr h.q.hL h.q.hX m8 m7
  ·exact W.g12 _k12 1 ez kwz h.q.hc h.q.hi kz uk h.q.hL h.q.hX m8 uv m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g13 _k16 21 F1 m0 Q6 h.q.hK h.so h.q.hc h.b0 Q8 uv F0 F4 m8 hg
   ·exact W.g14 _k22 7 m7 m0 Q6 h.so h.q.hc h.b0 Q8 av un F0 F4 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g13 _k16 22 h.so m7 Q8 F1 h.q.hc h.b0 Q6 m0 uv F0 F4 m8 hg
   ·rcases h.far1 hg more m7 with m1|m1
    ·exact W.g14 _k22 8 h.so m7 Q6 Q8 h.q.hc h.b0 av m0 un F0 m1 m8 hg
    ·exact W.g14 _k22 9 av m7 cm Q6 m0 h.b0 h.so Q8 un F0 F4 m8 m1
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 1 m0 m7)
   ·exact W.g13 _k16 23 h.so ie Q6 her gr h.b0 cm F1 uv m6 F4 k0 m7
   ·exact W.g13 _k16 24 hw ie Q6 her gr cm F1 uv F0 F4 k0 m0
  ·exact W.g13 _k16 25 hw ie Q6 her gr cm uv F1 F0 F4 k0 m7
  ·exact W.g13 _k16 26 hw ie Q6 her gr uv cm F1 F0 F4 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g15 _k27 11 hk Q8 G0 m0 Q9 F9 Q6 av un wax0 hX wax1 lmu hg
    ·exact W.g14 _k22 10 G0 hk Q8 F1 m0 Q9 F9 Q6 uv wax0 hX wax1 lmu hg
   ·rcases nu with m0|m0
    ·exact W.g15 _k27 12 hk Q8 G0 m0 Q9 F9 Q6 av un wax3 wax0 hg xmu wax1
    ·exact W.g14 _k22 11 G0 hk Q8 F1 m0 Q9 F9 Q6 uv wax3 wax0 hg xmu wax1
   ·rcases nu with m0|m0
    ·exact W.g15 _k27 13 hk Q8 G0 wax0 Q9 F9 Q6 av un hg m0 xmu lmu wax3
    ·exact W.g14 _k22 12 G0 hk Q8 F1 wax0 Q9 F9 Q6 uv hg m0 xmu lmu wax3
   ·rcases nu with m0|m0
    ·exact W.g15 _k27 14 hk Q8 G0 rv m0 m3 F9 Q6 av un cm xmu lmu wax2
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g13 _k16 27 m1 hk G0 ue m3 F9 uk ie wax1 cm wax0 re wax2
     ·have vr:=hv m1
      rcases nearDiv53 nuq with m2|⟨m2,u5⟩
      ·exact W.g14 _k22 13 G0 hk Q8 m0 m3 F9 F1 Q6 uv wax1 cm wax0 m2 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 3 vr Q6 m4)
       ·exact W.g13 _k16 28 m4 ie F1 Q6 m3 F9 G0 uv wax1 cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g15 _k27 15 hk Q8 G0 m0 av F9 Q6 cm un y hX hL lmu m3
   ·exact W.g14 _k22 14 G0 hk Q8 m0 Q6 F9 cm uv y rv xmu lmu re m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F4:=h.q.hX;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 7 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 8 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g14 _k22 15 av G0 la Q6 Q9 F9 Q8 hg high.eq wax1 F4 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (115) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (114) with m2|m2
      ·exact False.elim (W.f9 _k8 2 m2 high.eq Q6 Q7 F3 G0 F9 hg Q8 wax0)
      ·rcases h.uCases with m4|⟨m4,k8,p3,p7,p9⟩
       ·rcases step53 k (140) with m5|m5
        ·exact W.g13 _k16 29 Q6 G0 m5 m3 F9 m2 cm ie m4 F0 F4 wax1 wax0
        ·exact W.g14 _k22 16 high.eq m5 m4 wax0 Q9 F9 m1 la F1 Q6 F0 F4 wax1 m2
       ·exact False.elim (W.f9 _k8 19 m0 G0 high.eq p3 wax0 F9 Q7 hg Q8 Q6)
     ·exact False.elim (W.f6 _k5 7 m0 high.eq u0 Q6 u4 hg wax0)
    ·exact W.g13 _k16 30 m0 G0 F1 cm m3 F9 wax0 uv F0 F4 wax1 Q8 ie
   ·exact W.g14 _k22 17 F9 high.eq G0 Q8 Q9 Q6 hg av un wax1 wax2 wax3 wax0
   ·rcases step53 r (180) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 r (178) with m2|m2
      ·exact False.elim (W.f8 _k7 13 F9 Q7 Q8 F3 high.eq G0 hg m2 wax0)
      ·rcases h.uCases with m4|⟨m4,k8,p3,p7,p9⟩
       ·rcases step53 k (165) with m5|m5
        ·exact False.elim (W.f6 _k5 8 Q7 Q8 m5 F9 m2 G0 wax0)
        ·rcases step53 i (0) with m9|m9
         ·rcases splitGap53 h.q.hp (by decide) (89) with u1|u1
          ·exact False.elim (W.f9 _k8 7 Q6 high.eq u1 la F3 m9 F9 Q7 hg wax0)
          ·exact W.g13 _k16 31 cm m4 u1 m3 F9 m1 h.q.he.1 F0 wax1 wax2 G0 wax0
         ·exact W.g14 _k22 18 cm high.eq m9 m5 Q6 m3 m2 m1 av F0 wax1 wax2 wax0
       ·exact False.elim (W.f8 _k7 19 Q8 high.eq G0 p3 F9 Q7 m0 hg wax0)
     ·exact False.elim (W.f5 _k4 3 u0 high.eq m0 hg u4 wax0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g13 _k17 0 Q6 um m0 m3 F9 m1 cm F0 wax1 wax2 G0 wax0
     ·exact W.g14 _k22 19 Q6 high.eq F1 m0 m3 m1 cm uv F0 wax1 wax2 u0 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m0 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f8 _k7 20 hg Q8 m0 m5 Q7 lm av m4 Q6)
        ·rcases step53 k (213) with m9|m9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u1|u1
          ·exact False.elim (W.f9 _k8 20 Q7 m5 ay high.eq m3 ie u1 m9 lm wax0)
          ·rcases step53 r (172) with u8|u8
           ·exact False.elim (W.f7 _k6 19 Q7 hg m5 u8 lm ie u1 ya)
           ·exact W.g14 _k22 20 uv cm high.w5 u8 m3 Q6 m0 m4 wax1 F4 wax2 wax0
         ·exact W.g14 _k22 21 m0 m5 m3 uv F1 Q6 m9 m4 wax1 F4 wax2 wax0 cm
       ·rcases splitGap53 h.q.hp (by decide) (84) with m5|m5
        ·exact False.elim (W.f6 _k5 12 hg F3 Q8 Q7 lm Q6 m5)
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·rcases step53 r (170) with u1|u1
          ·exact False.elim (W.f6 _k5 13 ie lm hg Q7 F3 u1 m5)
          ·rcases step53 k (212) with u8|u8
           ·exact False.elim (W.f8 _k7 23 high.eq lm ie m3 u8 Q8 Q7 wax0)
           ·rcases step53 i (0) with k6|k6
            ·rcases step53 k (213) with p2|p2
             ·exact False.elim (W.f8 _k7 24 lm ie p2 k6 high.eq m3 Q7 wax0)
             ·exact W.g14 _k22 22 Q6 F1 wax0 F3 high.eq Q9 m2 p2 m9 wax1 F4 wax2 cm
            ·exact W.g13 _k17 1 k6 cm m2 Q6 m5 m3 wax0 u8 m9 wax1 F4 wax2
         ·rcases splitGap53 h.q.hp (by decide) (85) with u1|u1
          ·exact False.elim (W.f6 _k5 9 hg k7 u1 Q8 lm Q6 Q7)
          ·rcases step53 k (213) with u8|u8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with k6|k6
            ·exact False.elim (W.f9 _k8 13 ie high.eq u1 ay lm m3 k6 u8 Q7 wax0)
            ·rcases step53 r (172) with p2|p2
             ·exact False.elim (W.f7 _k6 6 ie lm hg p2 k6 u1 Q7 ya)
             ·exact W.g13 _k17 2 Q6 cm high.w5 m3 p2 m2 um wax1 F4 wax2 wax0
           ·exact W.g13 _k17 3 cm F1 wax0 m3 uv u8 Q6 m9 wax1 F4 wax2 u1
      ·exact False.elim (W.f1 _k0 0 k2 m0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with m2|m2
      ·exact False.elim (W.f6 _k5 10 Q7 Q8 F3 lm hg Q6 m2)
      ·rcases step53 r (170) with m4|m4
       ·exact False.elim (W.f5 _k4 4 F3 m4 high.eq m6 hg m2)
       ·rcases step53 e (0) with m5|m5
        ·rcases splitGap53 h.q.hp (by decide) (85) with m9|m9
         ·exact False.elim (W.f2 _k1 4 m5 m4 m9)
         ·exact W.g15 _k27 16 m5 F1 high.eq m3 m6 cm ie m0 ut wax1 F4 wax2 m9 wax0
        ·exact W.g15 _k27 17 m5 m1 u2 m2 high.eq m3 cm m0 ut wax1 F4 wax2 wax0
     ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
      ·exact False.elim (W.f7 _k6 8 m1 Q8 u0 high.eq hg high.w2 m2 Q6)
      ·exact W.g14 _k22 23 ie Q6 high.eq m3 F1 cm m2 uv wax1 F4 wax2 u0 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases step53 i (0) with m2|m2
      ·rcases step53 k (213) with m4|m4
       ·exact False.elim (W.f8 _k7 25 m1 lm m3 m2 m6 m4 high.eq wax0)
       ·exact W.g15 _k27 18 F1 high.eq F3 m4 Q9 m1 Q6 m0 ut wax1 F4 wax2 cm wax0
      ·exact False.elim (W.f3 _k2 2 m2 Q6 m6 m1)
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
      ·rcases step53 k (212) with m4|m4
       ·exact False.elim (W.f8 _k7 21 Q7 high.eq m4 lm m3 Q8 ie wax0)
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f6 _k5 14 hg high.eq m6 m5 m4 wax0)
        ·exact W.g15 _k27 19 m1 h.q.he.1 wax0 m3 high.eq lm m0 ut wax1 F4 wax2 m5 cm
     ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 12 m6 ay high.eq Q7 lm ie m2)
      ·rcases step53 k (212) with m4|m4
       ·exact False.elim (W.f8 _k7 22 lm Q8 m4 high.eq m3 Q7 ie wax0)
       ·rcases splitGap53 h.q.hp (by decide) (85) with m5|m5
        ·exact False.elim (W.f6 _k5 15 wax0 m4 m5 high.eq hg m6)
        ·exact W.g15 _k27 20 high.eq m1 ie m5 F1 m3 lm m0 ut wax1 F4 wax2 cm wax0
     ·exact False.elim (W.f6 _k5 2 m6 m1 high.w2 ie u0)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
     ·rcases h.cash67 with m1|⟨m1,u0⟩
      ·exact False.elim (W.f1 _k0 1 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
        ·exact W.g15 _k27 21 Q8 cm m0 high.eq m3 Q6 av uv m4 F0 F4 y7 lm wax0
        ·rcases splitGap53 h.q.hp (by decide) (84) with m5|m5
         ·exact False.elim (W.f6 _k5 16 hg F3 Q8 Q7 m5 lm Q6)
         ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
          ·rcases step53 r (170) with u1|u1
           ·exact False.elim (W.f6 _k5 17 ie lm m5 hg Q7 u1 F3)
           ·exact W.g14 _k22 24 u1 cm m2 high.eq m3 lm m9 F0 F4 y7 Q6 wax0
          ·exact W.g14 _k22 25 ie cm m2 high.eq m3 Q6 lm k7 um F0 F4 y7 wax0
       ·exact False.elim (W.f1 _k0 1 m0 k2)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with m2|m2
       ·exact False.elim (W.f6 _k5 18 lm Q8 F3 Q7 hg Q6 m2)
       ·rcases step53 r (170) with m4|m4
        ·exact False.elim (W.f5 _k4 5 m6 F3 hg m4 high.eq m2)
        ·exact W.g15 _k27 22 m1 cm lm u2 m3 m4 high.eq m0 ut F0 F4 y7 wax0
      ·rcases splitGap53 h.q.hp (by decide) (85) with m2|m2
       ·exact False.elim (W.f7 _k6 15 high.eq Q8 u0 m1 hg high.w2 m2 Q6)
       ·exact W.g14 _k22 26 F1 cm Q6 m3 ie high.eq m2 uv F0 F4 y7 u0 wax0
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases step53 i (0) with m2|m2
       ·exact W.g15 _k27 23 m2 cm F3 lm m3 m1 Q6 m0 ut F0 F4 y7 high.eq wax0
       ·exact False.elim (W.f3 _k2 2 m2 Q6 m6 m1)
      ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g15 _k27 24 Q6 m1 high.eq lm m3 m6 cm m0 ut F0 F4 y7 ie wax0
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·exact W.g15 _k27 25 Q6 cm m6 m1 m3 high.eq lm m0 ut F0 F4 y7 ie wax0
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·exact W.g13 _k17 4 ge8 Q8 F1 m3 Q6 cm high.w2 high.w5 F0 F4 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g14 _k22 27 av high.eq Q8 u6 m0 F9 Q6 G0 un F0 F4 y m3
   ·exact W.g14 _k22 28 G0 av u6 high.eq Q8 F9 m3 Q6 un m6 F4 y m0
   ·rcases h.mains60 high with ⟨m1,u0⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4,u7⟩|⟨m1,u0,u3,u4,u7⟩
    ·rcases h.cash67 with m2|⟨m2,u5⟩
     ·exact False.elim (W.f1 _k0 1 m1 m2)
     ·rcases h.vCases with m4|⟨m4,k8,p3,p7,p9,n6⟩
      ·exact W.g14 _k22 29 Q8 u6 high.eq m4 m3 lm Q6 un av F0 F4 y m0
      ·exact False.elim (W.f1 _k0 0 p9 m1)
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·exact W.g15 _k27 26 Q8 m2 u6 lm high.eq Q6 m3 F3 m1 ut F0 F4 y m0
     ·exact W.g14 _k22 30 m2 high.w2 u6 high.eq F1 m3 Q6 uv F0 F4 y u5 m0
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·exact W.g15 _k27 27 u6 m3 F3 lm Q6 u0 m2 m1 ut F0 F4 y high.eq m0
     ·exact False.elim (W.f6 _k5 11 u3 F1 high.w2 Q6 m2 u5)
    ·exact W.g15 _k27 28 F1 m3 high.eq lm u0 u3 u6 m1 ut F0 F4 y ie m0
    ·exact W.g15 _k27 29 u6 F1 u0 high.eq u3 m3 lm m1 ut F0 F4 y ie m0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g14 _k22 31 av u6 Q8 m0 high.eq F9 Q6 G0 un F0 F4 y m3
   ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
    ·rcases splitGap53 h.q.hp (by decide) (255) with m2|m2
     ·exact False.elim (W.f6 _k5 19 Q6 Q8 m2 F3 lm m3 Q7)
     ·exact W.g14 _k23 0 m3 G0 m1 ie high.eq m2 F9 cm av m6 u2 y Q6 m0
    ·rcases splitGap53 h.q.hp (by decide) (256) with m2|m2
     ·exact False.elim (W.f7 _k6 20 m2 Q8 u0 high.eq m1 Q6 m3 high.w2)
     ·exact W.g14 _k23 1 m2 u6 Q8 high.eq m3 ie F1 uv m6 u2 y u0 m0
   ·exact W.g13 _k17 5 m0 m3 F1 Q8 Q6 high.w5 cm high.w2 F0 F4 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g14 _k23 2 av high.eq Q8 high.w2 u6 F9 Q6 G0 un F0 F4 y m3
theorem JoinG73p512x321:Rules53 .g 512 ⟨1042786304,1042786304,-2930854912,645485036,819942420,-1465427456,-397301268,0,28936558,1872544768,0,0,-436678088,0,42053003,0,29829564⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·exact W.g11 _k10 5 m7 erz ezr h.q.hc un m8 k4
  ·exact W.g11 _k10 6 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 7 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 8 un h.q.hc erz ezr h.q.hL m8 m7
  ·exact W.g11 _k10 9 ez kwz h.q.hc h.q.hi kz uk h.q.hL m8 uv m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g12 _k12 2 F1 m0 ie h.q.hK G0 h.q.hc F9 Q8 uv F0 m8 hg
   ·exact W.g13 _k17 6 h.q.hK m0 ie G0 F1 h.q.hc F9 Q8 av un F0 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g12 _k12 3 G0 m7 Q8 F1 h.q.hc F9 ie m0 uv F0 m8 hg
   ·rcases step53 r (564) with m1|m1
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·rcases step53 r (562) with m4|m4
      ·exact False.elim (W.f8 _k7 26 G0 m7 h.q.ha Q8 F9 m4 m0 Q7 hg)
      ·rcases splitGap53 h.q.hp (by decide) (281) with m5|m5
       ·rcases h.bucket hg with m9|⟨m9,k9⟩|⟨m9,k9⟩|⟨m9,k9⟩
        ·rcases h.uCases with u1|⟨u1,n3,n1,n4,n5⟩
         ·rcases step53 i (0) with u8|u8
          ·exact False.elim (W.f9 _k8 21 hg m7 Q6 u8 h.q.ha G0 F9 Q7 m0 m5)
          ·rcases step53 k (229) with k6|k6
           ·exact False.elim (W.f6 _k5 20 Q8 m7 k6 G0 F9 Q7 m4)
           ·exact W.g13 _k17 7 cm m7 ie u8 k6 m9 Q8 m0 av F0 m8 m4
         ·exact False.elim (W.f9 _k8 22 hg m7 n1 Q7 F9 Q6 m0 G0 Q8 m5)
        ·exact False.elim (W.f2 _k1 5 gr m1 m9)
        ·exact False.elim (W.f2 _k1 6 gr m1 m9)
        ·exact False.elim (W.f2 _k1 7 m1 gr m9)
       ·rcases h.bucket hg with m9|⟨m9,k9⟩|⟨m9,k9⟩|⟨m9,k9⟩
        ·rcases h.uCases with u1|⟨u1,n3,n1,n4,n5⟩
         ·rcases step53 k (230) with u8|u8
          ·exact False.elim (W.f7 _k6 21 ie m7 u8 Q7 G0 F9 m1 m5)
          ·exact W.g12 _k12 4 cm m7 F1 h.q.he.1 m9 u1 m2 F0 m8 u8 m5
         ·exact False.elim (W.f9 _k8 23 hg m7 n1 G0 F9 m0 Q7 ie m1 m5)
        ·exact False.elim (W.f2 _k1 5 gr m1 m9)
        ·exact False.elim (W.f2 _k1 6 gr m1 m9)
        ·exact False.elim (W.f2 _k1 8 gr m1 m9)
     ·exact False.elim (W.f5 _k4 6 m7 m1 u5 m0 k5 hg)
    ·rcases h.bucket hg with m2|⟨m2,u5⟩|⟨m2,u5⟩|⟨m2,u5⟩
     ·rcases h.vCases with m4|⟨m4,k8,p3,p7,p9,n6⟩
      ·exact W.g12 _k12 5 cm um m4 m2 F9 m7 h.q.he.1 F0 m8 G0 m1
      ·rcases step53 k (232) with m5|m5
       ·exact False.elim (W.f3 _k2 3 m7 m5 p7 m1)
       ·exact W.g12 _k12 6 cm m7 F1 Q6 ie m1 m2 m5 uv F0 m8
     ·exact W.g13 _k17 8 av m7 u5 m0 ie F9 G0 Q8 un F0 m8 m2
     ·exact W.g13 _k17 9 u5 Q8 G0 m0 m7 F9 ie av un F0 m8 m2
     ·exact W.g13 _k17 10 m7 Q8 G0 u5 m0 F9 ie av un F0 m8 m2
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 4 m0 m7)
   ·exact W.g12 _k12 7 G0 ie Q6 her gr F9 cm F1 uv m6 k0 m7
   ·exact W.g12 _k12 8 hw ie Q6 her gr cm F1 uv F0 k0 m0
  ·exact W.g12 _k12 9 hw ie Q6 her gr cm uv F1 F0 k0 m7
  ·exact W.g12 _k12 10 hw ie Q6 her gr uv cm F1 F0 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g14 _k23 3 hk Q8 G0 m0 Q9 F9 ie av un wax0 wax1 lmu hg
    ·exact W.g13 _k17 11 G0 hk Q8 F1 m0 Q9 F9 ie uv wax0 wax1 lmu hg
   ·rcases nu with m0|m0
    ·exact W.g14 _k23 4 hk Q8 G0 m0 Q9 F9 ie av un wax3 wax0 hg wax1
    ·exact W.g13 _k17 12 G0 hk Q8 F1 m0 Q9 F9 ie uv wax3 wax0 hg wax1
   ·rcases nu with m0|m0
    ·exact W.g14 _k23 5 hk Q8 G0 wax0 Q9 F9 ie av un hg m0 lmu wax3
    ·exact W.g13 _k17 13 G0 hk Q8 F1 wax0 Q9 F9 ie uv hg m0 lmu wax3
   ·rcases nu with m0|m0
    ·exact W.g14 _k23 6 hk h.q.he.1 G0 rv m0 m3 F9 ie av un cm lmu wax2
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g12 _k12 11 ie h.q.hs h.q.he.1 m1 m3 hk ur cm wax0 h.q.hr wax2
     ·have vr:=hv m1
      exact W.g12 _k12 12 G0 hk uv m3 F9 F1 ie m1 cm wax0 rv wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g14 _k23 7 hk Q8 G0 m0 av F9 ie cm un y hL lmu m3
   ·exact W.g13 _k17 14 G0 hk F1 m0 ie F9 cm uv y rv lmu ur m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F1:=h.q.hi;have F3:=h.q.ha;have F9:=h.b0;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 27 hw high.eq F9 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 28 Q7 F3 Q8 wax0 F9 hw G0 high.eq hg)
   ·exact W.g13 _k17 15 av un ie G0 Q9 F9 Q8 hg high.eq wax1 wax2 wax0
   ·rcases splitGap53 h.q.hp (by decide) (230) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (229) with m2|m2
      ·exact False.elim (W.f9 _k8 24 m2 high.eq Q6 Q7 F3 G0 F9 hg Q8 wax0)
      ·rcases step53 r (460) with m4|m4
       ·exact False.elim (W.f9 _k8 25 hg Q7 high.eq F3 wax0 G0 m2 m4 F9 ie)
       ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
        ·rcases step53 k (281) with m9|m9
         ·rcases step53 i (0) with u1|u1
          ·exact False.elim (W.f6 _k5 21 u1 Q7 G0 m9 m4 F9 wax0)
          ·rcases h.highCash64 high with ⟨u8,n7⟩|u8|⟨u8,n7,n9,Q0⟩|⟨u8,n7,n9,Q0⟩
           ·rcases splitGap53 h.modT (by decide) (0) with k6|k6
            ·exact False.elim (W.f2 _k1 9 k6 u8 m5)
            ·rcases step53 k (280) with p2|p2
             ·exact False.elim (W.f6 _k5 22 p2 m4 G0 Q7 F9 Q8 wax0)
             ·exact W.g12 _k12 13 m5 u1 cm ie m3 m4 Q8 F0 wax1 p2 wax0
           ·exact W.g13 _k17 16 Q8 u1 m5 cm m4 m3 ie high.eq F0 wax1 u8 wax0
           ·exact False.elim (W.f9 _k8 26 Q7 Q6 G0 n7 Q8 F9 high.eq hg m0 wax0)
           ·exact False.elim (W.f9 _k8 27 Q6 high.eq G0 Q7 F9 n9 hg m0 wax0)
         ·exact W.g13 _k17 17 m0 av la wax0 Q9 F9 m1 m9 F1 high.eq F0 wax1 m4
        ·exact False.elim (W.f9 _k8 28 Q8 G0 m0 Q7 wax0 F9 p6 hg high.eq Q6)
     ·exact False.elim (W.f6 _k5 23 high.eq m0 u0 u4 Q6 hg wax0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.uCases with m2|⟨m2,u5,k3,k5,k2⟩
      ·exact W.g12 _k12 14 Q5 m0 m2 wax0 m3 F9 m1 F0 wax1 G0 cm
      ·exact W.g13 _k17 18 m0 G0 high.eq k3 wax0 Q9 F9 m1 hg um F0 wax1 ie
     ·exact W.g13 _k17 19 av m0 high.eq F1 wax0 m3 ie m1 F0 wax1 u0 cm
   ·exact W.g13 _k17 20 F9 high.eq G0 Q8 Q9 ie hg av un wax1 wax3 wax0
   ·rcases splitGap53 h.q.hp (by decide) (179) with m0|m0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (178) with m2|m2
      ·exact False.elim (W.f9 _k8 29 Q8 Q7 G0 Q6 F3 high.eq F9 hg m2 wax0)
      ·rcases step53 k (332) with m4|m4
       ·rcases h.uCases with m5|⟨m5,p8,p6,n0,n2⟩
        ·exact W.g12 _k12 15 Q7 G0 ie m3 F9 m4 cm m2 m5 F0 wax2 wax0
        ·exact False.elim (W.f9 _k8 30 high.eq m0 Q7 p6 hg G0 F9 Q6 Q8 wax0)
       ·rcases step53 r (358) with m5|m5
        ·exact False.elim (W.f5 _k4 7 hg high.eq m5 F3 m4 wax0)
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·exact W.g12 _k12 16 G0 m5 m3 F9 m1 cm m0 m9 F0 wax2 wax0
         ·exact False.elim (W.f6 _k5 24 high.eq Q6 k7 m0 hg m4 wax0)
     ·exact False.elim (W.f6 _k5 25 u0 high.eq u4 Q6 hg m0 wax0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.uCases with m2|⟨m2,u5,k3,k5,k2⟩
      ·exact W.g12 _k12 17 m0 m1 m2 m3 Q5 F9 cm F0 wax2 G0 wax0
      ·exact W.g13 _k17 21 high.eq G0 k3 F9 Q9 m0 um ie m1 F0 wax2 hg wax0
     ·exact W.g13 _k17 22 ie cm m3 m0 F1 m1 av high.eq F0 wax2 u0 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m0 m1)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
       ·rcases splitGap53 h.q.hp (by decide) (171) with m5|m5
        ·rcases step53 r (342) with m9|m9
         ·exact False.elim (W.f8 _k7 29 hg Q8 ie m0 av m9 lm Q7 m4)
         ·exact W.g12 _k12 18 cm m5 high.w5 m9 m3 um wax1 wax2 m2 wax0
        ·exact W.g13 _k17 23 cm uv high.w5 m3 Q5 m5 m0 m4 wax1 wax2 wax0
       ·rcases splitGap53 h.q.hp (by decide) (170) with m5|m5
        ·exact W.g13 _k17 24 Q9 Q8 F3 Q7 high.w2 m5 lm Q6 av wax1 wax2 wax0
        ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
         ·rcases step53 k (426) with u1|u1
          ·exact W.g13 _k17 25 u1 cm ie high.eq m3 m5 Q6 lm m9 wax1 wax2 wax0
          ·exact W.g12 _k12 19 u1 Q5 wax0 cm m3 m2 m5 m9 wax1 wax2 F1
         ·rcases splitGap53 h.q.hp (by decide) (171) with u1|u1
          ·rcases step53 r (342) with u8|u8
           ·exact False.elim (W.f6 _k5 26 hg k7 m5 Q7 ie lm u8)
           ·exact W.g13 _k17 26 m2 cm u8 u1 m3 high.eq lm um wax1 wax2 wax0
          ·exact W.g12 _k12 20 u1 cm m2 high.w5 m3 F1 ie um wax1 wax2 wax0
      ·exact False.elim (W.f1 _k0 1 m0 k2)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with m2|m2
      ·exact W.g13 _k17 27 av Q8 m6 lm Q9 hg Q6 un wax1 wax2 m2 wax0
      ·exact W.g14 _k23 8 F1 m1 Q5 high.eq m3 m6 cm m0 ut wax1 wax2 m2 wax0
     ·exact W.g13 _k17 28 m1 high.w2 F1 high.eq m3 cm ie uv wax1 wax2 u0 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with m2|m2
      ·exact False.elim (W.f6 _k5 27 hg lm m1 Q6 m6 F3 m2)
      ·exact W.g14 _k23 9 high.eq m2 cm m3 F1 m6 m1 m0 ut wax1 wax2 lm wax0
     ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
      ·rcases step53 k (426) with m4|m4
       ·exact W.g15 _k27 30 Q6 ya high.eq lm m3 m4 cm m2 m0 ut wax1 wax2 ie wax0
       ·exact W.g14 _k23 10 Q5 hg m6 F1 Q9 high.eq m4 m0 ut wax1 wax2 m1 wax0
     ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
      ·exact False.elim (W.f8 _k7 12 m6 ay high.eq Q7 lm ie m2)
      ·rcases step53 k (426) with m4|m4
       ·exact W.g15 _k27 31 cm m4 lm high.eq m3 Q6 ya m2 m0 ut wax1 wax2 ie wax0
       ·exact W.g14 _k23 11 m4 high.eq ie m6 wax0 Q9 m1 m0 ut wax1 wax2 F1 hg
     ·exact False.elim (W.f6 _k5 2 m6 m1 high.w2 ie u0)
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
     ·rcases h.cash67 with m1|⟨m1,u0⟩
      ·exact False.elim (W.f1 _k0 1 m0 m1)
      ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m4|m4
        ·rcases splitGap53 h.q.hp (by decide) (171) with m5|m5
         ·rcases step53 r (342) with m9|m9
          ·exact False.elim (W.f8 _k7 29 hg Q8 ie m0 av m9 lm Q7 m4)
          ·exact W.g12 _k12 21 cm m5 high.w5 m9 m3 um F0 y7 m2 wax0
         ·exact W.g13 _k17 29 cm uv high.w5 m3 Q5 m5 m0 m4 F0 y7 wax0
        ·rcases splitGap53 h.q.hp (by decide) (170) with m5|m5
         ·exact W.g13 _k17 30 Q9 Q8 F3 Q7 high.w2 m5 lm av Q6 F0 y7 wax0
         ·rcases h.uCases with m9|⟨m9,k9,k7,p4,p5⟩
          ·rcases step53 k (554) with u1|u1
           ·exact W.g13 _k17 31 u1 cm ie high.eq m3 m5 Q6 m9 lm F0 y7 wax0
           ·exact W.g12 _k12 22 u1 Q5 eq7 cm m3 m2 m5 m9 F0 y7 F1
          ·rcases splitGap53 h.q.hp (by decide) (171) with u1|u1
           ·rcases step53 r (342) with u8|u8
            ·exact False.elim (W.f6 _k5 26 hg k7 m5 Q7 ie lm u8)
            ·exact W.g13 _k18 0 m2 cm u8 u1 m3 high.eq lm um F0 y7 wax0
           ·exact W.g12 _k12 23 u1 cm m2 high.w5 m3 F1 um ie F0 y7 wax0
       ·exact False.elim (W.f1 _k0 1 m0 k2)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with m2|m2
       ·exact W.g13 _k18 1 lm Q8 m6 av Q9 hg Q6 un F0 y7 m2 wax0
       ·exact W.g14 _k23 12 m6 m1 cm Q5 m3 F1 high.eq m0 ut F0 y7 m2 wax0
      ·exact W.g13 _k18 2 high.eq high.w2 F1 m1 m3 cm ie uv F0 y7 u0 wax0
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with m2|m2
       ·exact False.elim (W.f6 _k5 27 hg lm m1 Q6 m6 F3 m2)
       ·exact W.g14 _k23 13 high.eq m2 cm m3 F1 m6 m1 m0 ut F0 y7 lm wax0
      ·exact False.elim (W.f6 _k5 0 F1 u2 high.w2 Q6 m1 u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie m6 ay m2)
       ·rcases step53 k (554) with m4|m4
        ·exact W.g15 _k28 0 Q6 ya high.eq lm m3 m4 cm m2 m0 ut F0 y7 ie wax0
        ·exact W.g14 _k23 14 Q5 hg m6 F1 Q9 high.eq m4 m0 ut F0 y7 m1 eq7
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
     ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
       ·exact False.elim (W.f8 _k7 5 Q7 m6 ay high.eq lm ie m2)
       ·rcases step53 k (554) with m4|m4
        ·exact W.g15 _k28 1 Q6 cm m4 lm m3 high.eq ya m2 m0 ut F0 y7 ie wax0
        ·exact W.g14 _k23 15 high.eq ie m6 m4 Q9 eq7 m1 m0 ut F0 y7 F1 hg
      ·exact False.elim (W.f6 _k5 3 m1 m6 high.w2 ie u0)
    ·exact W.g13 _k18 3 ge8 lm F1 high.w5 m3 high.eq cm high.w2 ie F0 wax1 uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g13 _k18 4 av high.eq Q8 u6 m0 F9 ie G0 un F0 y m3
   ·exact W.g13 _k18 5 G0 av u6 high.eq Q8 F9 m3 ie un m6 y m0
   ·exact W.g13 _k18 6 m0 F1 lm u6 ie high.eq m3 high.w2 high.w5 F0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g13 _k18 7 av u6 Q8 m0 high.eq F9 ie G0 un F0 y m3
   ·exact W.g13 _k18 8 m3 F1 av Q5 high.eq high.w2 F9 ie cm G0 m6 y F3
   ·exact W.g13 _k18 9 m0 m3 F1 lm high.eq ie cm high.w2 high.w5 F0 y uv
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g13 _k18 10 av high.eq Q5 high.w2 u6 F9 ie G0 un F0 y m3
theorem JoinG73p512x338:Rules53 .g 512 ⟨107527772848230400,0,-301280646565324800,66558962283745800,84081360998916600,-150640323282662400,-40968810564484600,0,2699205161424491,74777351141520384,0,21556275217216000,-44477084255235782,0,4328095883456650,0,3025407376533900⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q5:=h.q.he.1;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m7,m8,k0,k4⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8⟩
  ·rcases h.zeros60 with ⟨m0,m6⟩|⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m1|m1
    ·exact W.g12 _k12 24 G0 Q9 F8 Q7 ezr m1 m7 m8 k4 ez m0
    ·exact W.g12 _k12 25 m7 ez re ezr Q9 F8 G0 un m8 k4 m1
   ·rcases step53 k (-1) with m1|m1
    ·exact W.g12 _k12 26 Q8 re Q9 G0 Q7 m7 ut m8 k4 m1
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·rcases step53 r (0) with m4|m4
      ·exact W.g12 _k12 27 m7 m2 ezr Q9 F8 m4 m1 h.pay.pole.1 re m8 k4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
       ·exact W.g14 _k23 16 m6 m7 m5 m2 Q9 F8 ay ez ut m8 k4 erz m4
       ·rcases step53 e (0) with m9|m9
        ·exact W.g12 _k12 28 m1 m9 m7 Q9 F8 m2 m4 ut m8 k4
        ·exact W.g14 _k23 17 m7 erz m9 Q9 F8 ez Q7 ut m8 k4 h.oddLimit m5
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m2
      exact W.g13 _k18 11 m7 m6 ez vr Q8 Q9 F8 h.q.hi ut m8 k4 u5
   ·exact W.g13 _k18 12 G0 m6 ez m7 Q9 F8 h.q.hi u2 h.pay.pole.1 ut m8 k4 ezr
   ·exact W.g13 _k18 13 u2 ez m7 ut Q9 F8 h.q.hi Q5 G0 m8 k4 m6
   ·exact W.g13 _k18 13 u2 ez m7 ut Q9 F8 h.q.hi Q5 G0 m8 k4 m6
   ·exact W.g13 _k18 14 u2 ez m7 Q9 F8 erz Q5 ut m8 k4 G0 m6
   ·exact W.g13 _k18 15 u2 ez m7 Q9 F8 G0 Q5 erz ut m8 k4 m6
  ·exact W.g12 _k12 29 ez h.q.hr Q9 F8 erz Q8 ut h.q.hL m8 Q7 m7
  ·exact W.g12 _k12 30 ez h.q.hr Q9 F8 erz Q8 ut h.q.hL m8 Q7 m7
  ·exact W.g12 _k12 31 ez h.q.hr Q9 F8 erz Q8 ut h.q.hL m8 Q7 m7
  ·exact W.g12 _k13 0 Q7 ez kwz Q9 F8 kz ut h.q.hL m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q8:=h.q.hv.2;have F0:=h.q.hL;have F1:=h.q.hi;have F8:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m7,m8⟩|⟨m7,m8⟩|⟨m7,m8,k0⟩|⟨m7,m8,k0⟩|⟨m7,m8⟩
  ·rcases hf with m0|m0
   ·exact W.g13 _k18 16 F1 m0 Q6 h.q.hK h.so h.q.hc F8 Q8 ut F0 m8 hg
   ·exact W.g14 _k23 18 m7 m0 Q6 h.so h.q.ha h.q.hc F8 Q8 h.q.hv.1 ut F0 m8 hg
  ·rcases hf with m0|m0
   ·exact W.g13 _k18 17 h.so m7 Q8 F1 h.q.hc F8 Q6 m0 ut F0 m8 hg
   ·exact W.g14 _k23 19 h.so m7 Q6 Q8 h.q.hv.1 h.q.hc F8 av m0 h.pay.pole.1 un F0 m8 hg
  ·rcases id hp with m0|⟨m0,m6⟩|m0
   ·exact False.elim (W.f3 _k2 4 m0 m7)
   ·exact W.g13 _k18 18 h.so ie Q6 her gr F8 cm F1 ut m6 k0 m7
   ·exact W.g13 _k18 19 hw ie Q6 her gr F8 cm F1 ut F0 k0 m0
  ·exact W.g13 _k18 20 hw ie Q6 her gr F8 ut cm F1 F0 k0 m7
  ·exact W.g13 _k18 21 hw ie Q6 her gr F8 cm F1 ut F0 m8 m7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F1:=h.q.hi;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m3|m3
  ·specialize eqn m3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with m0|m0
    ·exact W.g15 _k28 2 hk Q8 G0 h.q.ha m0 Q9 F8 Q6 Q7 ut wax0 wax1 lmu hg
    ·exact W.g14 _k23 20 G0 hk Q8 F1 m0 Q9 F8 Q6 ut wax0 wax1 lmu hg
   ·rcases nu with m0|m0
    ·exact W.g15 _k28 3 hk Q8 G0 h.q.ha m0 Q9 F8 Q6 Q7 ut wax3 wax0 hg wax1
    ·exact W.g14 _k23 21 G0 hk Q8 F1 m0 Q9 F8 Q6 ut wax3 wax0 hg wax1
   ·rcases nu with m0|m0
    ·exact W.g15 _k28 4 hk Q8 G0 h.q.ha wax0 Q9 F8 Q6 Q7 ut hg m0 lmu wax3
    ·exact W.g14 _k23 22 G0 hk Q8 F1 wax0 Q9 F8 Q6 ut hg m0 lmu wax3
   ·rcases nu with m0|m0
    ·exact W.g15 _k28 5 hk Q8 G0 rv m0 m3 F8 Q6 av h.pay.pole.1 un re cm lmu wax2
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·rcases h.uCases with m2|⟨m2,u5,k3,k5,k2⟩
      ·rcases nearDiv53 nuq with m4|⟨m4,k8⟩
       ·exact W.g14 _k23 23 G0 hk Q6 m1 m0 m3 F8 Q8 ut cm wax0 m4 wax2
       ·rcases step53 k (-1) with m5|m5
        ·exact False.elim (W.f7 _k6 18 Q8 re Q7 ie h.b0 G0 hk m5)
        ·exact W.g13 _k18 22 re m1 Q6 hk m3 F8 m5 ut cm wax0 wax2
      ·exact W.g13 _k18 23 uk hk Q6 u5 m3 F8 uv Q8 cm wax0 ur m2 wax2
     ·have vr:=hv m1
      rcases nearDiv53 nuq with m2|⟨m2,u5⟩
      ·exact W.g14 _k23 24 G0 hk Q8 m0 m3 F8 F1 Q6 ut cm wax0 m2 wax2
      ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
       ·exact False.elim (W.f2 _k1 3 vr Q6 m4)
       ·exact W.g13 _k18 24 m4 ie F1 Q6 m3 F8 G0 ut cm wax0 hk wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with m0|m0
   ·exact W.g15 _k28 6 hk Q8 G0 h.q.ha m0 Q7 F8 Q6 cm ut y hL lmu m3
   ·exact W.g14 _k23 25 G0 hk Q8 m0 Q6 F8 cm re ut y rv lmu m3
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q6:=h.q.he.2;have Q7:=h.q.hv.1;have Q8:=h.q.hv.2;have Q9:=h.q.hc;have F0:=h.q.hL;have F3:=h.q.ha;have F8:=h.bi;have G0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m3|⟨m3,u6⟩|⟨m3,u6⟩|⟨m3,u6⟩
  ·specialize one m3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k7 27 hw high.eq h.b0 Q8 Q7 G0 F3 wax0 hg)
   ·exact False.elim (W.f8 _k7 28 Q7 F3 Q8 wax0 h.b0 hw G0 high.eq hg)
   ·exact W.g14 _k23 26 hw G0 Q7 la Q6 Q9 ut Q8 hg high.eq wax1 wax2 wax0
   ·exact W.g14 _k23 27 Q6 high.eq G0 Q8 la Q9 F8 hg Q7 ut F0 wax1 wax0
   ·exact W.g14 _k23 28 F8 high.eq G0 Q8 la Q9 Q6 hg Q7 ut wax1 wax3 wax0
   ·rcases h.uCases with m0|⟨m0,m6,u2,u9,p1⟩
    ·rcases step53 r (358) with m1|m1
     ·rcases splitGap53 h.q.hp (by decide) (178) with m2|m2
      ·exact False.elim (W.f9 _k8 29 Q8 Q7 G0 Q6 F3 high.eq h.b0 hg m2 wax0)
      ·exact False.elim (W.f9 _k8 31 Q7 high.eq m2 hg F3 G0 m1 ie h.b0 wax0)
     ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
      ·rcases h.highCash64 high with ⟨m4,k8⟩|m4|⟨m4,k8,p3,p7⟩|⟨m4,k8,p3,p7⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m5|m5
        ·exact False.elim (W.f2 _k1 10 m4 m5 m0)
        ·exact W.g13 _k18 25 m1 m5 G0 m2 m3 F8 Q6 cm F0 wax2 Q8 wax0
       ·exact W.g14 _k23 29 Q6 high.eq m1 m3 F8 m2 cm ut F0 wax2 m4 wax0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m5|m5
        ·exact False.elim (W.f2 _k1 2 m5 ay k8)
        ·rcases step53 k (332) with m9|m9
         ·exact W.g14 _k23 30 high.eq Q8 m9 k8 Q9 Q6 m1 Q7 ut F0 wax2 G0 hg
         ·exact W.g14 _k23 31 ut high.eq Q6 m9 Q9 F8 m2 cm k8 F0 wax2 wax0
       ·exact W.g14 _k24 0 G0 Q6 h.b0 Q9 Q7 p3 hg ut F0 wax2 high.eq wax0
      ·rcases splitGap53 h.q.hp (by decide) (179) with m4|m4
       ·exact False.elim (W.f6 _k5 28 Q6 high.eq u5 m4 k5 hg wax0)
       ·exact W.g14 _k24 1 high.eq m4 Q8 m3 F8 h.q.hi ie cm ut F0 wax2 u5 wax0
    ·rcases h.cash67 with m1|⟨m1,u0⟩
     ·exact False.elim (W.f1 _k0 1 m6 m1)
     ·rcases splitGap53 h.q.hp (by decide) (179) with m2|m2
      ·exact False.elim (W.f9 _k9 0 G0 hg m2 high.eq u2 Q6 Q8 Q7 h.b0 wax0)
      ·exact W.g13 _k18 26 m2 G0 cm m6 m3 F8 uv Q6 m0 ie F0 wax2 wax0
   ·rcases h.mains60 high with ⟨m0,m6⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9⟩|⟨m0,m6,u2,u9,p1⟩|⟨m0,m6,u2,u9,p1⟩
    ·exact W.g14 _k24 2 av Q8 high.w2 lm m3 F8 Q6 cm high.eq m0 wax1 wax2 uv wax0
    ·exact W.g14 _k24 3 u2 Q6 Q7 high.eq m3 F8 cm ie ut wax1 wax2 high.w2 wax0
    ·rcases h.vCases with m1|⟨m1,u0,u3,u4,u7,k1⟩
     ·exact W.g14 _k24 4 cm F3 lm m3 F8 Q6 m6 m1 ut wax1 wax2 high.eq wax0
     ·exact False.elim (W.f6 _k5 0 h.q.hi u2 high.w2 Q6 m1 u0)
    ·exact W.g14 _k24 5 Q6 u2 high.eq lm m3 F8 m6 cm ut wax1 wax2 ie wax0
    ·exact W.g14 _k24 6 u2 cm m6 high.eq m3 F8 Q6 lm ut wax1 wax2 ie wax0
   ·rcases se m3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact W.g14 _k24 7 lm Q8 high.eq m3 F8 Q6 cm high.w2 ut F0 y7 high.w5 wax0
    ·exact W.g14 _k24 8 ge8 lm ut Q8 m3 F8 Q6 cm high.w2 high.w5 high.eq F0 wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 m3 with m0|⟨m0,m6⟩|m0
   ·exact W.g14 _k24 9 Q7 high.eq Q8 u6 F8 m0 la Q6 G0 ut F0 y m3
   ·exact W.g14 _k24 10 G0 la u6 high.eq Q8 F8 m3 Q6 Q7 ut m6 y m0
   ·rcases h.mains60 high with ⟨m1,u0⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4⟩|⟨m1,u0,u3,u4,u7⟩|⟨m1,u0,u3,u4,u7⟩
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·rcases h.cash67 with m4|⟨m4,k8⟩
      ·exact False.elim (W.f1 _k0 1 m1 m4)
      ·rcases splitGap53 h.modT (by decide) (0) with m5|m5
       ·exact W.g14 _k24 11 Q8 u6 m1 high.eq m3 F8 Q6 av uv m5 F0 y lm m0
       ·exact W.g14 _k24 12 u6 Q8 m5 high.eq m2 m3 F8 lm high.w2 Q6 F0 y m0
     ·exact False.elim (W.f1 _k0 1 m1 k2)
    ·rcases splitGap53 h.q.hp (by decide) (340) with m2|m2
     ·exact False.elim (W.f6 _k5 29 Q7 Q8 F3 lm m3 Q6 m2)
     ·rcases h.vCases with m4|⟨m4,k8,p3,p7,p9,n6⟩
      ·exact W.g14 _k24 13 Q6 m4 u6 m2 high.eq F8 u0 m3 ut F0 y m0
      ·exact W.g14 _k24 14 Q6 high.w2 u6 high.eq m4 F8 Q8 m3 ut F0 y k8 m0
    ·rcases h.vCases with m2|⟨m2,u5,k3,k5,k2,p0⟩
     ·rcases step53 b (0) with m4|m4
      ·exact W.g14 _k24 15 u6 m3 F3 lm m4 Q6 u0 m2 ut F0 y high.eq m0
      ·exact False.elim (W.f4 _k3 0 F8 m2 Q6 u0 m4)
     ·exact False.elim (W.f6 _k5 11 u3 h.q.hi high.w2 Q6 m2 u5)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
     ·exact False.elim (W.f8 _k7 6 Q7 high.eq lm ie u0 ay m2)
     ·rcases step53 k (724) with m4|m4
      ·exact False.elim (W.f8 _k7 30 Q7 high.eq m4 lm Q8 m3 ie m0)
      ·exact W.g14 _k24 16 m4 m3 u3 high.eq ie lm F8 u6 ut F0 y u0 Q6
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m2|m2
     ·exact False.elim (W.f8 _k7 12 u0 ay high.eq Q7 lm ie m2)
     ·rcases step53 k (724) with m4|m4
      ·exact False.elim (W.f8 _k7 31 m3 Q8 m4 high.eq lm Q7 ie m0)
      ·exact W.g14 _k24 17 u6 high.eq Q6 lm ie F8 u0 u3 ut F0 y m4 m3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 m3 with m0|⟨m0,m6,u2⟩|m0
   ·exact W.g14 _k24 18 Q7 u6 Q8 m0 F8 high.eq la Q6 G0 ut F0 y m3
   ·exact W.g14 _k24 19 u6 la Q8 high.eq Q7 F8 Q6 m3 G0 ut m6 y m0
   ·exact W.g14 _k24 20 m0 m3 lm Q6 high.eq F8 high.w5 cm high.w2 Q8 ut F0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact W.g14 _k24 21 high.eq Q8 high.w2 u6 lm la Q6 G0 F8 ut F0 y m3
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

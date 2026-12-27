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
namespace _F5_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def zm:=m 4 (a (s v3 v4) v7)
def zn:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def zo:=s (m 8 v3) (m 4 v7)
def zp:=s (s (s (m 5 (a (a zo v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def zq:=m 4 (a (s v0 v1) v2)
def zr:=a (a (a (a (a (a (a (m 1651725210 (s v0 v1)) (m 1203138469 v1)) (m (-1729518106) v2)) (m 346902196 v3)) (m 1023598789 (s v4 v5))) (m (-1370484985) v6)) (m (-260323979) (s v7 v5))) (m 37152691 v8)
def zs:=a (a (a (a (a (a (a (m 1634494341 (s v0 v1)) (m 1208885142 v1)) (m (-1734954671) v2)) (m 336017154 v3)) (m 1038957533 (s v4 v5))) (m (-1374958687) v6)) (m (-246754605) (s v7 v5))) (m 27748842 v8)
def zt:=a (a (a (a (a (a (a (m 1718283214 (s v0 v1)) (m 1180940685 v1)) (m (-1708518186) v2)) (m 407884523 v3)) (m 945335809 (s v4 v5))) (m 1353204332 v6)) (m (-303314041) (s v7 v5))) (m 91192342 v8)
def zu:=m 4 (a (s v3 v4) v6)
def zv:=s v10 (m 2 v5)
def zw:=m 2 (k 128)
def zx:=s (a (m 5 (a (a zo v16) v6)) (m 15 v6)) (m 42 v0)
def zy:=m 4 (a (s v3 v4) v5)
def zz:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def zA:=s v4 v6
def zB:=m 2 (k 256)
def zC:=a (a zn (k 21)) (m 15 v15)
def zD:=a (a zn (k 31)) (m 15 v15)
def zE:=s (a (m 3 v6) v2) (m 2 v0)
def zF:=m 3 (k 256)
def zG:=m 3 (k 128)
def zH:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def zI:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def zJ:=m 4 (a (s v2 v3) v5)
def zK:=m 2 (k 32)
def zL:=s (s zo (k 34)) (m 31 v0)
def zM:=m (-2) (k 256)
def zN:=m 4 v11
def zO:=m (-2) (k 128)
def zP:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def zQ:=m 3 (k 32)
def zR:=a (s (m 4 v2) (m 3 v0)) v1
def zS:=s v1 (m 2 v0)
def zT:=m (-2) (k 32)
def zU:=m 2 (a (k 10) z1)
def zV:=s (a (k 34) (m 31 v0)) z1
def zW:=a z0 z1
def zX:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def zY:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def zZ:=a (a zo v15) v6
def A0:=m 6 (k 256)
def A1:=a v4 v0
def A2:=m (-3) (k 256)
def A3:=m (-6) (k 256)
def A4:=m 2 v11
def A5:=m 5 (a (a zo v16) v6)
def A6:=m (-3) (k 128)
def A7:=m (-6) (k 128)
def A8:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def A9:=m 5 (k 32)
def Aa:=m 6 (k 32)
def Ab:=m (-3) (k 32)
def Ac:=m (-6) (k 32)
def Ad:=m 2 (a (k 85) z1)
def iO:=E (a (s v3 v4) v7) z0
def I:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def j:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eO:=L (a v6 v5) A1
def dc:=L z0 (a (a v3 v7) v0)
def h:=L z0 v0
def r:=L z0 v10
def o:=L z0 v11
def d:=L z0 v12
def V:=L z0 v13
def oR:=L z0 v14
def b5:=L z0 v5
def c:=L z0 v8
def l:=L z0 v9
def b:=L v1 v0
def W:=T (a (a (a (a (a (a zr (m 27853215 v9)) (m 41464926 v10)) (m 100 v11)) (m 53705823 v12)) (m 5737012 v13)) (m 47869960 v14)) z0
def bQ:=L (k 256) v11
def cQ:=L (m 0 (k 256)) v14
def tm:=E zu (k 256)
def gM:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) zV
def dm:=L zR (s (m 2 v3) v6)
def t:=L (a v0 v2) z1
def U:=L z0 v1
def e:=L z0 v2
def gN:=L (s (m 2 v6) (m 2 v0)) v7
def gO:=L v6 A1
def iX:=L (k 2) v0
def gP:=L v0 z0
def b9:=E zm (k 256)
def dD:=L (a (a zL v15) v6) v9
def b0:=L (a (a v6 v0) v2) z1
def fe:=L (a v2 (m 3 v5)) v15
def b3:=L (k (-256)) v12
def q:=L z0 v4
def g:=L z0 v6
def bf:=L A2 v14
def bl:=L (m (-4) (k 256)) v13
def cA:=L (s (a (a (s (m 5 zZ) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def ci:=L (s (a (s (m 5 zZ) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def es:=L (s (m 2 v7) (m 2 v0)) v15
def dF:=L v7 A1
def N:=L v15 (a (a (m 2 v4) v0) z1)
def dQ:=L v3 (s v15 (m 2 v7))
def z:=L v6 z1
def xm:=L (a (s v2 (m 2 v1)) z1) v0
def xt:=L v0 (s v2 (m 2 v1))
def cY:=L (a v4 (m 2 v7)) (m 2 v15)
def f:=L (m 2 v5) v10
def et:=L (s zp (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def i:=L v10 z0
def bB:=L v15 z1
def hP:=L z0 (a zC A8)
def ev:=L z0 (a zC zY)
def cM:=L v6 v4
def cN:=L z0 (a zC zP)
def eT:=L z0 (a (m 6 zC) zH)
def hT:=L z0 (a (m 12 zC) zI)
def fo:=L z0 (a zD A8)
def cp:=L (s zp (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def df:=L v6 z0
def fp:=L z0 (a zD zY)
def fq:=L z0 (a zD zP)
def fr:=L z0 (a (m 6 zD) zH)
def fs:=L z0 (a (m 12 zD) zI)
def hU:=L z0 (a zC zX)
def rR:=L v15 (m 2 v4)
def ey:=L (s zp (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bX:=L (s zp (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def qy:=L z0 (a zD zX)
def bV:=L (s zp (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def zh:=E zu zB
def eU:=E zm zB
def cB:=L A3 v14
def ft:=L (m (-8) (k 256)) v13
def zi:=L zF zu
def fu:=L z0 v15
def fv:=L (m (-12) (k 256)) v13
def eV:=L zF zm
def bm:=L (a v2 v5) z1
def zj:=L zM v14
def eW:=L (m 2 v2) (a v3 v0)
def eX:=L (m 3 zm) v13
def rS:=L zm (k (-256))
def cZ:=L v5 (a v3 v0)
def zk:=L (a A3 (m 1 zm)) v14
def zl:=L zm zM
def bg:=L (a (a zL v16) v6) v9
def jk:=L (a (m (-12) (k 256)) (m 3 zm)) v14
def rT:=L (a A3 (m 1 zm)) v15
def y:=L (a v0 v2) v6
def B:=L (a v2 (m 3 v5)) v16
def bp:=L (k (-256)) v13
def cj:=L (s A4 v0) v4
def d0:=L (s v11 (k 256)) v8
def J:=T (a (a (a (a (a (a (a (a zr (m 2740974970 v6)) (m 27853215 v9)) (m 41464926 v10)) (m (-553670159) v11)) (m 100 v12)) (m 53705823 v13)) (m 5737012 v14)) (m 47869960 v15)) z0
def x:=L zR (s (m 2 v3) v7)
def qz:=L z0 zm
def bZ:=L A3 v15
def bH:=L v5 z1
def cO:=L (a A4 v16) (a v7 v4)
def gH:=L zm z0
def bj:=L z0 v16
def dC:=L (m (-12) (k 256)) v14
def rU:=E v0 (k 256)
def rV:=L zB v0
def bP:=E v8 v11
def f7:=L zB v11
def hG:=E v11 zF
def cW:=L A4 (m 3 v8)
def oS:=L (m 4 (k 256)) v11
def oT:=L (m 4 (k 256)) v8
def rW:=L zB zq
def rX:=L zq (k 256)
def rY:=L zB zm
def qL:=L (s (m 3 zm) (m 15 (k 256))) v14
def dM:=L v11 v4
def rZ:=E zq zB
def t0:=L zF zq
def t1:=L (a (k 256) v6) v4
def eK:=L v7 v4
def cC:=L (m (-4) (k 256)) v14
def t2:=L (m 5 (k 256)) zm
def f8:=L (m 7 (k 256)) zm
def fJ:=L (m (-4) (k 256)) v15
def qM:=L (m (-5) (k 256)) v14
def bw:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cv:=L (m 4 (s (s (a v16 A4) v7) v4)) v17
def t3:=L v17 (k 256)
def dl:=L (s zN (m 2 A1)) v16
def t4:=L v16 (k 256)
def oU:=L (k 256) v0
def gI:=L (m 4 v0) v1
def t5:=L v1 (k 256)
def e8:=L (m 0 (k 256)) v15
def iP:=L zB v13
def qN:=L zB v14
def t6:=L v17 zB
def t7:=L v16 zB
def t8:=L v1 zB
def iQ:=L (m 9 (k 256)) v14
def t9:=L v17 zF
def bG:=E v11 (k 256)
def qO:=L v16 (s zN (k 256))
def ta:=L v1 zF
def f9:=L (m 2 v5) A1
def qP:=L A0 v15
def hH:=L (s v17 (k 256)) v13
def tb:=L (m 4 (k 256)) v13
def qQ:=L (a zM (m 2 v17)) v15
def qR:=L (a A2 (m 3 v18)) v14
def iR:=L (m 4 (s (s (a v16 A4) v7) v4)) v18
def gJ:=L (s zN (m 2 A1)) v18
def tc:=L (s v18 (k 256)) v13
def qS:=L (a zM (m 2 v18)) v15
def iS:=L (a A2 (m 3 v17)) v14
def td:=L v18 (s zN (k 256))
def qT:=L (a zM (m 2 v16)) v15
def gK:=L (s zN (m 2 A1)) v17
def te:=L (s v16 (k 256)) v13
def qU:=L zN v13
def tf:=E zy (m 0 (k 256))
def eL:=E v5 (s (a (m 2 v6) v7) v4)
def ep:=L zR (s (m 2 v3) v5)
def gL:=L (a v4 z1) v5
def eM:=L z0 v7
def qV:=L (k 256) v6
def tg:=E zy (m 1 (k 256))
def w:=E v7 (s (a A4 v16) v4)
def oV:=L (a v4 z1) v7
def cd:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def th:=L (m (-9) (k 256)) v14
def oW:=E zu zF
def fa:=E v6 (s (a (m 2 v7) v8) v4)
def oX:=L (k 256) v7
def ti:=L (s v4 v5) (m 2 (k 114))
def hI:=L (a v0 v2) v5
def tj:=L (m 2 (a (k 114) z1)) (s v4 v5)
def tk:=L v4 (k 230)
def hJ:=E zm zF
def tl:=L (a (k 230) z1) v4
def tn:=L zA (m 2 (k 115))
def bx:=L v2 z0
def be:=L v5 z0
def tp:=E (m 4 (a (s v0 v1) v3)) zF
def qW:=E v3 (s (a (m 2 v4) v5) v1)
def oY:=E v5 z1
def iT:=L (k 256) v4
def qX:=L (k 4) (s (m 2 v0) v3)
def tq:=L (s v1 v2) (m 2 (k 115))
def oZ:=L v2 z1
def qY:=L (m 2 (a (k 115) z1)) zA
def q0:=L v3 (k 141)
def qZ:=L (a (k 141) z1) v3
def q1:=L (k 3) v8
def r0:=L zW v6
def fK:=L (k 2) v10
def fb:=L (k 3) v16
def tr:=E zq zF
def iU:=E v2 (s (a (m 2 v3) v4) v1)
def ts:=L (a (k 141) z1) v0
def r1:=L (k 256) v3
def q2:=L (k 3) v4
def tt:=L v1 (k 232)
def tu:=L (a (k 232) z1) v4
def bD:=L (s (a (a (s A5 (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def tv:=E zm (m 4 (k 256))
def e9:=L zM v15
def fL:=E zm (m 5 (k 256))
def tw:=L zA (m 2 (k 89))
def tx:=L (k 2) v1
def ty:=L zS (m 4 z0)
def q3:=L (m 2 (a (k 89) z1)) zA
def r2:=L (m 4 zW) zv
def tz:=L v3 (k 166)
def tA:=L (a (k 166) z1) v3
def q4:=L v16 z1
def q5:=L (k 2) v16
def r3:=L zz zE
def hK:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def ea:=L (a v0 v1) z1
def q6:=L (a v0 v1) v3
def r4:=L v2 (k 170)
def cJ:=E zm A0
def b8:=G (m 2 (s (m 3 v4) A4)) (a (m 3 (s v16 v0)) v6)
def q7:=L (a (k 170) z1) v4
def cK:=L A2 v15
def tB:=L zv (m 4 (k 87))
def hL:=L zA (m 2 (k 85))
def r5:=L (k 3) v5
def r6:=L (s v2 v3) (m 2 (k 85))
def hM:=L v3 z1
def tC:=L (m 4 (a (k 87) z1)) zS
def eN:=L v1 z0
def tD:=E (m 4 (a (s v2 v3) v6)) A0
def r7:=E v6 (s (a (m 2 v9) v10) v3)
def tE:=E v9 (k 256)
def r8:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def r9:=L (a v0 v1) v5
def ra:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def rb:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def q8:=L v2 (k 213)
def tF:=L v7 (k 304)
def tG:=L v8 (k 340)
def fM:=L (a (k 213) z1) v3
def tH:=L v10 (k 340)
def rc:=L v9 (k 304)
def dn:=L Ad zA
def cX:=L (m 5 v7) (a (a (s (a zN (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def q9:=L v3 (k 213)
def tI:=L (a (k 304) z1) v9
def tJ:=L (s v16 v17) (m 2 z0)
def tK:=L v16 (a z1 (s v16 v17))
def rd:=L (m 2 zW) (s v16 v17)
def re:=L (s v16 v17) v16
def tL:=L v10 (k 347)
def tM:=L (a (k 347) z1) v10
def rf:=E zJ A0
def iV:=E v5 (s (a (m 2 v6) v7) v3)
def rg:=E v6 (k 256)
def iW:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def qa:=L (a v0 v1) v4
def tN:=L Ad (s v3 v4)
def tO:=L (s v7 v8) (m 2 z1)
def tP:=L v7 (a z1 (s v7 v8))
def tQ:=L (m 2 (a z1 z1)) (s v5 v6)
def tR:=L Ad (s v2 v3)
def tS:=L (s v5 v6) v5
def tT:=L v2 (k 172)
def rh:=L (a (k 172) z1) v4
def tU:=E zq A0
def tV:=L (a (k 213) z1) v0
def tW:=L v1 (k 172)
def fN:=L z1 v5
def tX:=L zA (m 2 (k 86))
def tY:=L (m 2 (a (k 86) z1)) zA
def tZ:=E v4 (s (a (m 2 v5) v6) v2)
def w0:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def w1:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def w2:=L (k 256) v5
def fO:=L zE zz
def cR:=L (s (s (s zx (k 31)) (m 15 v16)) (m 20 zz)) (m 2 v9)
def bI:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def qb:=L (s v0 v1) (m 2 z0)
def ri:=L v0 (a z1 (s v0 v1))
def dN:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def w3:=L (s (s (s zx (k 21)) (m 15 v16)) (m 20 zz)) (m 2 v9)
def w4:=L v9 (k 829)
def w5:=E v0 z1
def w6:=L (a (k 829) z1) v9
def w7:=L (s (s (s zx (k 21)) (m 15 v16)) (m 20 zE)) (m 2 v9)
def rj:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def rk:=L v4 z1
def fc:=L (k 2) zE
def eb:=L (s (s (s zx (k 31)) (m 15 v16)) (m 20 zE)) (m 2 v9)
def qc:=E v1 z1
def w8:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def w9:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def dp:=L zz z0
def dq:=L (s (s (a A5 (m 35 v6)) (k 25)) (m 21 v0)) v9
def fd:=L (m (-8) (k 256)) v14
def wa:=L v3 (k 277)
def wb:=E zm (m 7 (k 256))
def wc:=L (a (k 277) z1) v3
def iY:=L (m 8 (k 256)) zm
def gQ:=E v11 zB
def wd:=L zm (m 9 (k 256))
def wf:=E zm (m 10 (k 256))
def iZ:=L (m 11 (k 256)) zm
def wg:=L zm (m 15 (k 256))
def wh:=L (m 17 (k 256)) zm
def b1:=T (a (a (a (a (a (a zs (m 27934555 v9)) (m 40718399 v10)) (m 100 v11)) (m 55504641 v12)) (m 26109764 v13)) (m 17490347 v14)) z0
def bS:=L (k 128) v11
def dO:=L (m 0 (k 128)) v14
def bb:=E zm (k 128)
def b4:=L (k (-128)) v12
def b6:=L A6 v14
def bo:=L (m (-4) (k 128)) v13
def j0:=L (s (m 5 zL) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def wi:=E zu (k 128)
def wj:=L zv (m 4 (k 66))
def wk:=L (m 4 (a (k 66) z1)) zv
def wl:=E zu zw
def eP:=E zm zw
def cw:=L A7 v14
def ff:=L (m (-8) (k 128)) v13
def wm:=L zG zu
def fg:=L (m (-12) (k 128)) v13
def eQ:=L zG zm
def wn:=L zO v14
def rl:=L zm (k (-128))
def wo:=L (a A7 (m 1 zm)) v14
def wp:=L zm zO
def wq:=L (a (a (s (s (s (m 8 v2) (m 4 v4)) (k 34)) (m 31 v0)) v6) v3) v5
def qd:=L (n v0) v2
def wr:=L v4 (k (-1286))
def ws:=L v5 (k 5069)
def wt:=L (a (k (-1286)) z1) v5
def wu:=L zJ (m 128 (k (-49)))
def wv:=L (s v3 v4) (m 2 (k 127))
def dP:=L (a (m (-12) (k 128)) (m 3 zm)) v14
def er:=L (a A7 (m 1 zm)) v15
def b7:=L (k (-128)) v13
def qe:=L (m 128 (a (k (-49)) z1)) zm
def fh:=L (n v0) v3
def cD:=L (s v11 (k 128)) v8
def j1:=L zA (m 2 (k 127))
def D:=T (a (a (a (a (a (a (a (a zs (m 5000 v6)) (m 27934555 v9)) (m 40718399 v10)) (m (-561942521) v11)) (m 100 v12)) (m 55504641 v13)) (m 26109764 v14)) (m 17490347 v15)) z0
def ww:=L (a (s (m 5 (s (s (s (m 8 v2) (m 4 v6)) (k 34)) (m 31 v0))) (m 40 v3)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def wx:=L (s v3 v5) (m 2 (k 127))
def wy:=L v4 (a v2 v0)
def wz:=L v6 (k (-1286))
def wA:=L v7 (k 5073)
def wB:=L v8 z0
def gR:=L (a (s (m 5 zL) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def wC:=L zm (m 128 (k (-49)))
def wD:=L v7 (k (-1286))
def wE:=L (a (k 5069) z1) v9
def bT:=E v11 (k 128)
def wF:=L (m 2 (a (k 127) z1)) zA
def cL:=E v11 zw
def gS:=E v11 zG
def j2:=L (m 4 (k 128)) v11
def j3:=L (m 4 (k 128)) v8
def wG:=L (a (s A5 (m 18 v10)) (m 10 v5)) v9
def co:=L A7 v15
def dE:=L (m (-12) (k 128)) v14
def wH:=E v0 (k 128)
def wI:=L zw v0
def fi:=L zw v11
def wJ:=L zw zq
def wK:=L zq (k 128)
def j4:=L (a (k 128) v6) v4
def wL:=L zw zm
def rm:=L (s (m 3 zm) (m 15 (k 128))) v14
def wM:=E zq zw
def wN:=L zG zq
def fj:=L (m (-4) (k 128)) v14
def wO:=L (m 5 (k 128)) zm
def gT:=L (m 7 (k 128)) zm
def fk:=L (m (-4) (k 128)) v15
def rn:=L (m (-5) (k 128)) v14
def wP:=L v17 (k 128)
def wQ:=L v16 (k 128)
def qf:=L (k 128) v0
def wR:=L v1 (k 128)
def fP:=L (m 0 (k 128)) v15
def j5:=L zw v13
def ro:=L zw v14
def wS:=L v17 zw
def wT:=L v16 zw
def wU:=L v1 zw
def eR:=L (m 9 (k 128)) v14
def wV:=L v17 zG
def qg:=L v16 (s zN (k 128))
def wW:=L v1 zG
def j6:=L (m 2 v2) v4
def fQ:=L (m 6 (k 128)) v15
def hN:=L (s v17 (k 128)) v13
def qh:=E v3 (s v4 v7)
def gU:=L (m 4 (k 128)) v13
def rp:=L v7 z0
def wX:=L zW v7
def qi:=L zW v0
def gV:=E v2 z1
def wY:=L v1 z1
def wZ:=L (m 2 zW) zA
def rq:=L (a zO (m 2 v17)) v15
def rr:=L (a A6 (m 3 v18)) v14
def rs:=L (a zO (m 2 v18)) v15
def j7:=L (a A6 (m 3 v17)) v14
def x0:=L v18 (s zN (k 128))
def rt:=L (a zO (m 2 v16)) v15
def x1:=L (s v16 (k 128)) v13
def x2:=L zN v18
def x3:=L zN v16
def x4:=E zy (m 0 (k 128))
def j8:=L (k 128) v6
def x5:=E zy (m 1 (k 128))
def x6:=L (m (-9) (k 128)) v14
def qj:=E zy zG
def x7:=L v4 (k 115)
def x8:=L v4 (k 114)
def ru:=L (a (k 114) z1) v4
def x9:=L v3 (k 69)
def gW:=E zm zG
def xa:=L (a (k 69) z1) v3
def rv:=L (a (k 115) z1) v4
def xb:=E zu zG
def xc:=L (a v4 z1) v6
def xd:=L (k 128) v7
def xe:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def xf:=E zq zG
def xg:=E v4 z1
def xh:=L (k 128) v3
def xi:=L (k 4) (s (m 2 v0) v2)
def xj:=L v1 (k 116)
def rw:=E v16 z1
def xk:=L (a (k 116) z1) v4
def xl:=E zm (m 4 (k 128))
def cq:=L zO v15
def qk:=E zm (m 5 (k 128))
def xn:=L zA (m 2 (k 44))
def xo:=L (m 2 (a (k 44) z1)) zA
def fR:=E zm (m 6 (k 128))
def fS:=L A6 v15
def xp:=L zv (m 4 (k 46))
def xq:=L (m 4 (a (k 46) z1)) zv
def xr:=L v9 (k 373)
def xs:=L (a (k 373) z1) v9
def hO:=L (m (-8) (k 128)) v14
def j9:=L (m 8 (k 128)) zm
def xu:=L zm (m 9 (k 128))
def xv:=E zm (m 10 (k 128))
def rx:=E v4 zw
def xw:=L (s v2 v3) (m 2 (k 84))
def dG:=L (m 11 (k 128)) zm
def eS:=L (m 2 (a (k 84) z1)) zA
def ry:=L zv (m 4 (k 24))
def xx:=L v9 (k 30)
def ja:=L zW v1
def xy:=L zv (m 4 (k 22))
def xz:=L (m 4 (a (k 22) z1)) zv
def xA:=L (a (k 30) z1) v9
def xB:=L (m 4 (a (k 24) z1)) zS
def xC:=L v1 (k 99)
def rz:=E v6 zw
def rA:=L (m 11 (k 128)) zJ
def xD:=L v2 (k 180)
def rB:=L (a (k 180) z1) v3
def rC:=L (a (k 99) z1) v10
def xE:=L v9 (k 27)
def xF:=L (a (k 27) z1) v9
def xG:=L v16 z0
def xH:=L v9 (k 158)
def xI:=L zW v16
def xJ:=L (a (k 158) z1) v9
def xK:=L v2 (k 181)
def xL:=L (a (k 181) z1) v3
def xM:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def xN:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def xO:=L zm (m 15 (k 128))
def xP:=E zm (m 16 (k 128))
def xQ:=L (m 17 (k 128)) zm
def ba:=T (a (a (a (a (a (a zt (m 27539021 v9)) (m 39592624 v10)) (m 100 v11)) (m 63321523 v12)) (m 20029710 v13)) (m 15739381 v14)) z0
def bR:=L (k 32) v11
def cE:=L (m 0 (k 32)) v14
def bc:=E zm (k 32)
def eu:=L zZ zV
def bd:=L (k (-32)) v12
def bz:=L Ab v14
def br:=L (m (-4) (k 32)) v13
def xR:=E zJ (k 32)
def xS:=L (a (a (s (m 8 v2) (m 4 v5)) v6) v4) zV
def xT:=L (a v3 (m 2 v5)) (m 2 v6)
def xU:=L (k 2) v3
def rD:=E v15 z1
def rE:=L (k 2) v4
def xV:=L (a (s (m 5 zZ) (m 18 v10)) (m 10 v5)) v9
def jb:=E zm zK
def fl:=L Ac v14
def ql:=L (m (-8) (k 32)) v13
def rF:=L (m (-12) (k 32)) v13
def qm:=L zQ zm
def xW:=L zT v14
def rG:=L zm (k (-32))
def xX:=L (a Ac (m 1 zm)) v14
def xY:=L zm zT
def jc:=L (a (m (-12) (k 32)) (m 3 zm)) v14
def rH:=L (a Ac (m 1 zm)) v15
def bJ:=L (k (-32)) v13
def dd:=L (s v11 (k 32)) v8
def b2:=T (a (a (a (a (a (a (a (a zt (m 5000 v6)) (m 27539021 v9)) (m 39592624 v10)) (m (-527983765) v11)) (m 100 v12)) (m 63321523 v13)) (m 20029710 v14)) (m 15739381 v15)) z0
def cr:=L Ac v15
def dH:=L (m (-12) (k 32)) v14
def xZ:=E v0 (k 32)
def y0:=L zK v0
def gX:=L zK v11
def hQ:=E v11 zQ
def rI:=L (m 4 (k 32)) v11
def qn:=L (m 4 (k 32)) v8
def y1:=L zK zm
def rJ:=L (s (m 3 zm) (m 15 (k 32))) v14
def qo:=L (a (k 32) v6) v4
def de:=L (m (-4) (k 32)) v14
def y2:=L A9 zm
def hR:=L (m 7 (k 32)) zm
def hS:=L (m (-4) (k 32)) v15
def rK:=L (m (-5) (k 32)) v14
def y3:=L v17 (k 32)
def y4:=L v16 (k 32)
def ew:=L (m 0 (k 32)) v15
def jd:=L zK v13
def rL:=L zK v14
def y5:=L v17 zK
def y6:=L v16 zK
def je:=L (m 9 (k 32)) v14
def y7:=L v17 zQ
def y8:=L v16 zQ
def bU:=E v11 (k 32)
def rM:=L Aa v15
def jf:=L (s v17 (k 32)) v13
def y9:=L (m 4 (k 32)) v13
def qp:=L (a zT (m 2 v17)) v15
def qq:=L (a Ab (m 3 v18)) v14
def ya:=L (s v18 (k 32)) v13
def yb:=L (a zT (m 2 v16)) v15
def yc:=L (a Ab (m 3 v17)) v14
def yd:=L (s v16 (k 32)) v13
def ye:=E zy (m 0 (k 32))
def qr:=L (k 32) v6
def yf:=E zy (m 1 (k 32))
def yg:=L (m (-9) (k 32)) v14
def yh:=E zy zQ
def yi:=L v4 (k 28)
def qs:=E zm zQ
def yj:=L (a (k 28) z1) v4
def yk:=L zA (m 2 (k 14))
def yl:=L (m 2 (a (k 14) z1)) zA
def ym:=E zu zQ
def jg:=L (k 32) v7
def yn:=L (m 2 (a (k 14) z1)) (s v4 v5)
def yo:=L v4 (k 30)
def yp:=L (a (k 30) z1) v4
def yq:=E zm (m 4 (k 32))
def fm:=L zT v15
def qt:=E zu A9
def yr:=L (s v4 v5) (m 2 (k 10))
def ys:=L zU (s v4 v5)
def yt:=L v4 (k 22)
def gY:=E zm A9
def yu:=L (a (k 22) z1) v4
def rN:=L zA (m 2 (k 11))
def yv:=E (m 4 (a (s v0 v1) v3)) A9
def yw:=L (k 32) v4
def yx:=L (s v1 v2) (m 2 (k 11))
def qu:=L (m 2 (a (k 11) z1)) zA
def yy:=L v7 (k 42)
def qv:=L v3 (k 21)
def rO:=L (a (k 21) z1) v3
def yz:=L (a (k 42) z1) v7
def yA:=E zq A9
def yB:=L (a (k 21) z1) v0
def yC:=L (k 32) v3
def yD:=L v1 (k 24)
def yE:=L (a (k 24) z1) v4
def dr:=E zm Aa
def ds:=L Ab v15
def rP:=L zA (m 2 (k 10))
def yF:=E (m 4 (a (s v1 v2) v5)) Aa
def yG:=E v5 (s (a (m 2 v8) v9) v2)
def yH:=E v8 (k 32)
def yI:=L z0 v3
def yJ:=L zU (s v2 v4)
def yK:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def yL:=L (s v7 (m 2 v3)) (m 4 (k 10))
def yM:=L v6 (k 18)
def yN:=L v9 z1
def yO:=L (a z1 z1) v0
def yP:=E (m 4 (a (s v2 v3) v6)) Aa
def yQ:=E v9 (k 32)
def yR:=L (s v8 (m 2 v4)) (m 4 (k 10))
def yS:=L v2 (k 26)
def yT:=L v7 (k 18)
def jh:=L (a (k 26) z1) v3
def qw:=L zv (m 4 (k 10))
def yU:=L v9 (k 18)
def fT:=L zU zA
def rQ:=L v3 (k 26)
def yV:=L zv (m 4 (k 11))
def yW:=L (m 4 (a (k 11) z1)) zS
def yX:=L v1 (k 46)
def yY:=L (a (k 46) z1) v1
def yZ:=L zS (m 4 (k 11))
def z2:=L (m 4 (a (k 11) z1)) zv
def z3:=L v9 (k 79)
def z4:=E zJ Aa
def z5:=E v5 (s (a (m 2 v7) v8) v3)
def z6:=E v7 (k 32)
def z7:=E v8 z1
def z8:=L zU (s v3 v4)
def z9:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def za:=L v6 (k 79)
def zb:=L (a (k 79) z1) v9
def ji:=L (m (-8) (k 32)) v14
def jj:=L (m 8 (k 32)) zm
def qx:=E v11 zK
def zc:=L zm (m 9 (k 32))
def zd:=E zm (m 10 (k 32))
def ze:=L (m 11 (k 32)) zm
def zf:=L zm (m 15 (k 32))
def zg:=L (m 17 (k 32)) zm
def A:Int:=200
def M:Int:=400
def bh:Int:=34980694
def bi:Int:=111009282
def bk:Int:=52219528
def bn:Int:=1200
def bq:Int:=95739920
def bs:Int:=74305382
def bt:Int:=107411646
def bu:Int:=11474024
def bv:Int:=55497684
def bA:Int:=27934555
def bC:Int:=27853215
def bE:Int:=100
def bF:Int:=851218398
def bK:Int:=364769368
def bL:Int:=897173482
def bM:Int:=253286092
def bN:Int:=62957524
def bO:Int:=80118840
def bW:Int:=792202928
def bY:Int:=600
def ca:Int:=55869110
def cb:Int:=710766130
def cc:Int:=763274810
def ce:Int:=188872572
def cf:Int:=214823292
def cg:Int:=240356520
def ch:Int:=759858276
def ck:Int:=148610764
def cl:Int:=191479840
def cm:Int:=2149370116
def cn:Int:=22948048
def cs:Int:=110156084
def ct:Int:=1526549620
def cu:Int:=1794346964
def cx:Int:=1094308104
def cy:Int:=6448110348
def cz:Int:=81436798
def cF:=-447354127
def cG:Int:=1360689916
def cH:Int:=55078042
def cI:Int:=83559645
def cP:Int:=1584405856
def cS:=-451983248
def cT:Int:=156658584
def cU:Int:=158370496
def cV:Int:=82929852
def d1:Int:=1025714756
def d2:Int:=104439056
def d3:Int:=104942082
def d4:Int:=1125673040
def d5:Int:=165859704
def d6:Int:=2000
def d7:Int:=222018564
def d8:Int:=333027846
def d9:Int:=37152691
def da:Int:=69961388
def db:Int:=986460181
def dg:=-958664943
def dh:Int:=110995368
def di:Int:=1284043536
def dj:Int:=53705823
def dk:Int:=680344958
def dt:Int:=111738220
def du:Int:=1702436796
def dv:Int:=17211036
def dw:Int:=1938970640
def dx:Int:=20732463
def dy:Int:=41464926
def dz:Int:=47869960
def dA:Int:=5737012
def dB:Int:=838036650
def dI:Int:=143609880
def dJ:Int:=161117469
def dK:Int:=3053099240
def dL:Int:=550780420
def dR:Int:=1266430460
def dS:Int:=1665139230
def dT:Int:=17490347
def dU:Int:=209884164
def dV:Int:=2553655194
def dW:Int:=26109764
def dX:Int:=27539021
def dY:Int:=278532150
def dZ:Int:=3000
def e0:Int:=313317168
def e1:Int:=314787620
def e2:Int:=400594200
def e3:Int:=40718399
def e4:Int:=524710410
def e5:Int:=55504641
def e6:Int:=666055692
def e7:Int:=783292920
def ec:Int:=1221551970
def ed:Int:=166493052
def ee:Int:=1738230363
def ef:Int:=1823846840
def eg:Int:=2568087072
def eh:Int:=279345550
def ei:Int:=330468252
def ej:Int:=332986104
def ek:Int:=3377019120
def el:Int:=34422072
def em:Int:=3852130608
def en:Int:=5107310388
def eo:Int:=55706430
def ez:Int:=1421532260
def eA:Int:=2089415177
def eB:Int:=27748842
def eC:Int:=287219760
def eD:Int:=322234938
def eE:Int:=34973967
def eF:Int:=475111488
def eG:Int:=574439520
def eH:Int:=66247853
def eI:Int:=68844144
def eJ:Int:=974955553
def eY:=-903966496
def eZ:Int:=124394778
def f0:Int:=149119247
def f1:Int:=1839766412
def f2:Int:=321265676
def f3:Int:=445832292
def f4:Int:=644469876
def f5:Int:=759061194
def f6:Int:=901213558
def fw:Int:=111412860
def fx:Int:=165234126
def fy:Int:=1652341260
def fz:Int:=167119290
def fA:Int:=194257253
def fB:Int:=231351946
def fC:Int:=333141501
def fD:Int:=3353110683
def fE:Int:=412421020
def fF:Int:=467023656
def fG:Int:=791852480
def fH:Int:=813606892
def fI:Int:=948264752
def fU:Int:=10549055472
def fV:Int:=10891301956
def fW:Int:=111458073
def fX:Int:=1201105364
def fY:Int:=126643046
def fZ:Int:=13697554308
def g0:Int:=15685082824
def g1:Int:=15739381
def g2:Int:=1575345764
def g3:Int:=167607330
def g4:Int:=182384684
def g5:Int:=20029710
def g6:Int:=2086650540
def g7:Int:=2096591360
def g8:Int:=2132298390
def g9:Int:=2251346080
def ga:Int:=2376608784
def gb:Int:=2438091964
def gc:Int:=2707173532
def gd:Int:=3040131144
def gf:Int:=3041013736
def gg:Int:=3140483736
def gh:Int:=31478762
def gi:Int:=334238580
def gj:Int:=336017154
def gk:Int:=3445110120
def gl:Int:=3459036212
def gm:Int:=3516351824
def gn:Int:=39592624
def go:Int:=40059420
def gp:Int:=4100097600
def gq:Int:=4280145120
def gr:Int:=444037128
def gs:Int:=497579112
def gu:Int:=515201244
def gv:Int:=5543404874
def gw:Int:=6268910352
def gx:Int:=63321523
def gy:Int:=70563460
def gz:Int:=71019821
def gA:Int:=79185248
def gB:Int:=7922029280
def gC:Int:=824842040
def gD:Int:=832465260
def gE:Int:=91192342
def gF:Int:=92422914988
def gG:Int:=965683535
def gZ:Int:=1021797294
def h0:Int:=1117382200
def h1:Int:=1165543518
def h2:Int:=11746478676
def h3:Int:=119928911
def h4:Int:=12773596908
def h5:Int:=1318631934
def h6:Int:=138636282
def h7:Int:=139922776
def h8:Int:=159416639
def h9:Int:=1627213784
def ha:Int:=1676073300
def hb:Int:=17756283258
def hc:Int:=2050048800
def hd:Int:=208878112
def he:Int:=222825720
def hf:Int:=222916146
def hg:Int:=231372219
def hh:Int:=244310394
def hi:Int:=248789556
def hj:Int:=267537371
def hk:Int:=2859303854
def hl:Int:=2878087734
def hm:Int:=289526929
def hn:Int:=297221528
def ho:Int:=3168811712
def hp:Int:=371376200
def hq:Int:=382959680
def hr:Int:=3915492892
def hs:Int:=407884523
def ht:Int:=41248610610
def hu:Int:=429646584
def hv:Int:=4399578696
def hw:Int:=45896096
def hx:Int:=4753217568
def hy:Int:=52497352
def hz:Int:=537342529
def hA:Int:=5383040892
def hB:Int:=83803665
def hC:Int:=879087956
def hD:Int:=8878141629
def hE:Int:=9284405
def hF:Int:=9834253978
def hV:=-166493052
def hW:=-450723662
def hX:=-55497684
def hY:Int:=1186636296
def hZ:Int:=118777872
def i0:Int:=1236142815
def i1:Int:=1296312188
def i2:Int:=13124338
def i3:Int:=1319224990
def i4:Int:=1342062381
def i5:Int:=1403856996
def i6:Int:=1454668280
def i7:Int:=15844058560
def i8:Int:=159123927
def i9:Int:=162873596
def ia:Int:=166089545
def ib:Int:=1931367070
def ic:Int:=2003580168
def ie:Int:=2172160832
def ig:Int:=2371823592
def ih:Int:=2413694388
def ii:Int:=24785731
def ij:Int:=2489174996
def ik:Int:=2568796880
def il:Int:=2691520446
def im:Int:=27064186640
def io:Int:=277488420
def ip:Int:=2841616818
def iq:Int:=2885645250
def ir:Int:=28957627
def it:Int:=3404873592
def iu:Int:=3543033300
def iv:Int:=3824329350
def iw:Int:=395926240
def ix:Int:=404817450
def iy:Int:=40534992
def iz:Int:=4111469955
def iA:Int:=417798225
def iB:Int:=419018325
def iC:Int:=447354127
def iD:Int:=451983248
def iE:Int:=551687095
def iF:Int:=606696431
def iG:Int:=6154288536
def iH:Int:=659612495
def iI:Int:=666800535
def iJ:Int:=7003459250
def iK:Int:=726699677
def iL:Int:=791836114
def iM:Int:=8257675584
def iN:Int:=969485320
def jl:=-111458073
def jm:=-1738230363
def jn:=-17756283258
def jo:=-2684124762
def jp:=-37371576801
def jq:=-4971815728
def jr:=-894708254
def js:Int:=10080514620
def jt:Int:=1020517437
def ju:Int:=10345407708
def jv:Int:=10409728026
def jw:Int:=1049420820
def jx:Int:=1053139120
def jy:Int:=10648621958
def jz:Int:=10664338520
def jA:Int:=10746850580
def jB:Int:=1078767930
def jC:Int:=1097856718
def jD:Int:=1109699721
def jE:Int:=1110092820
def jF:Int:=1144912215
def jG:Int:=1181528106
def jH:Int:=1185911796
def jI:Int:=12134751084
def jJ:Int:=12362282484
def jK:Int:=125915048
def jL:Int:=126214264
def jM:Int:=1285062704
def jN:Int:=13412442732
def jO:Int:=1345760223
def jP:Int:=13532093320
def jQ:Int:=1374953687
def jR:Int:=1416798526
def jS:Int:=1447126126
def jT:Int:=1454227980
def jU:Int:=1462316089
def jV:Int:=1505041380
def jW:Int:=15143747808
def jX:Int:=1520506868
def jY:Int:=1522047240
def jZ:Int:=152396763
def l0:Int:=15456037320
def l1:Int:=1566585840
def l2:Int:=15701706268
def l3:Int:=1570241868
def l4:Int:=157393810
def l5:Int:=160237680
def l6:Int:=1630371784
def l7:Int:=16445879820
def l8:Int:=1664930520
def l9:Int:=1702482832
def la:Int:=173451098
def lb:Int:=1743233416
def lc:Int:=1795207960
def ld:Int:=1835972838
def lf:Int:=19486756146
def lg:Int:=19668507956
def lh:Int:=1988765232
def li:Int:=200297100
def lj:Int:=2039422615
def lk:Int:=2044935874
def ll:Int:=2081413176
def lm:Int:=2111935060
def ln:Int:=211680743
def lo:Int:=2140072560
def lp:Int:=221990736
def lq:Int:=2277183582
def lr:Int:=2279439252
def ls:Int:=2282697780
def lu:Int:=2351895148
def lv:Int:=241321406880
def lw:Int:=2443103940
def lx:Int:=261951797
def ly:Int:=2665132008
def lz:Int:=2721379832
def lA:Int:=2739451452
def lB:Int:=2749907374
def lC:Int:=275135643
def lD:Int:=275390210
def lE:Int:=279791736
def lF:Int:=2802141936
def lG:Int:=2875994829
def lH:Int:=298788760
def lI:Int:=30599988652
def lJ:Int:=309872825
def lK:Int:=3108638320
def lL:Int:=3134455176
def lM:Int:=3146772244
def lN:Int:=317150056
def lO:Int:=3301627716
def lP:Int:=3334002675
def lQ:Int:=346902196
def lR:Int:=349806940
def lS:Int:=3588693928
def lT:Int:=3899822212
def lU:Int:=4082069748
def lV:Int:=420311189
def lW:Int:=4254002576
def lX:Int:=4264596780
def lY:Int:=4298740232
def lZ:Int:=4425726528
def o0:Int:=448586741
def o1:Int:=4545469957
def o2:Int:=4657161900
def o3:Int:=492356032
def o4:Int:=5045255106
def o5:Int:=506572184
def o6:Int:=5086425508
def o7:Int:=522195280
def o8:Int:=550271286
def o9:Int:=551655095
def oa:Int:=560845549
def ob:Int:=561942521
def oc:Int:=568059079
def od:Int:=5718607708
def oe:Int:=579410121
def og:Int:=594443056
def oh:Int:=606664431
def oi:Int:=606852418
def oj:Int:=607226175
def ol:Int:=642021768
def om:Int:=657388050
def oo:Int:=665972208
def op:Int:=682876044
def oq:Int:=6834072744
def os:Int:=6918072424
def ot:Int:=7103462532
def ou:Int:=7107661300
def ov:Int:=729538736
def ow:Int:=7471252098
def ox:Int:=7483794538
def oy:Int:=765919360
def oz:Int:=7704261216
def oA:Int:=7938748896
def oB:Int:=8114079362
def oC:Int:=815831626
def oD:Int:=817359202
def oE:Int:=82497221220
def oF:Int:=8289485205
def oG:Int:=835596450
def oH:Int:=8396022910
def oI:Int:=840637285
def oJ:Int:=8512183980
def oK:Int:=858361923
def oL:Int:=859293168
def oM:Int:=911923420
def oN:Int:=957925659
def oO:Int:=9626824664
def oP:Int:=9868908302
def oQ:Int:=9916271156
def qA:=-10549055472
def qB:=-1807932992
def qC:=-1823846840
def qD:=-1882568871
def qE:=-2875994829
def qF:=-4473541270
def qG:=-497355618
def qH:=-5549822239
def qI:=-5918761086
def qJ:=-832465260
def qK:=-9039664960
@[reducible] def c0:List FQ.C:=[p [iX,gP] [1,1],p [rU,rV] [1,1],p [w5,iX] [1,1],p [wH,wI] [1,1],p [xZ,y0] [1,1]]
@[reducible] def c1:List FQ.C:=[p [oU,gI,t5] [4,1,1],p [oU,gI,t8] [4,1,1],p [oU,gI,ta] [4,1,1],p [tx,ty,gP] [1,1,2],p [h,tC,eN] [2,1,1],p [iX,qb,ri] [1,1,1],p [qf,gI,wR] [4,1,1],p [qf,gI,wU] [4,1,1],p [qf,gI,wW] [4,1,1],p [iX,qb,wY] [1,1,1],p [h,xB,xC] [2,1,1],p [yO,qb,ri] [1,1,1],p [h,yW,yX] [2,1,1],p [yY,yZ,gP] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [xm,xt] [1,1],p [rW,rX] [1,1],p [rZ,t0] [1,1],p [wJ,wK] [1,1],p [wM,wN] [1,1],p [qi,xM,eN,oZ] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [ja,xN,b,bx,hM] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [yA,iU,yB,q2,yC,yD] [1,-4,4,4,8,8]]
@[reducible] def c5:List FQ.C:=[p [qc,oY,h,w8,hM,w9] [-3,1,1,1,2,1],p [qj,ru,ep,t,U,e,x9] [-1,4,4,12,4,28,12],p [yv,qW,oY,yw,qX,yx,oZ] [1,-6,-6,12,2,10,10]]
@[reducible] def c6:List FQ.C:=[p [xR,qc,xS,ea,xT,q,xU,be] [-4,-62,2,62,1,2,17,22]]
@[reducible] def c7:List FQ.C:=[p [tm,gM,dm,t,U,e,b5,gN,gO] [-1,1,2,43,2,51,1,1,4],p [zh,gM,dm,t,U,e,b5,gN,gO] [-1,1,2,43,2,51,1,1,4],p [gM,dm,t,U,e,b5,zi,gN,gO] [1,2,43,2,51,1,1,1,4],p [tf,eL,ep,t,gL,U,e,eM,qV] [1,-1,2,6,5,2,14,1,2],p [tg,eL,ep,t,gL,U,e,eM,qV] [1,-1,2,6,5,2,14,1,2],p [wi,gM,dm,t,U,e,b5,gN,gO] [-1,1,2,43,2,51,1,1,4],p [wl,gM,dm,t,U,e,b5,gN,gO] [-1,1,2,43,2,51,1,1,4],p [gM,dm,t,U,e,b5,wm,gN,gO] [1,2,43,2,51,1,1,1,4],p [x4,eL,ep,t,gL,U,e,eM,j8] [1,-1,2,6,5,2,14,1,2],p [x5,eL,ep,t,gL,U,e,eM,j8] [1,-1,2,6,5,2,14,1,2],p [ye,eL,ep,t,gL,U,e,eM,qr] [1,-1,2,6,5,2,14,1,2],p [yf,eL,ep,t,gL,U,e,eM,qr] [1,-1,2,6,5,2,14,1,2],p [yh,eL,ep,t,U,e,eM,qr,yi] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [xb,fa,dm,t,xc,U,e,xd,xe,bH] [1,-2,2,2,2,2,8,4,2,4],p [ym,fa,dm,hI,U,e,q1,jg,yn,yo] [1,-6,2,6,2,14,6,12,6,16],p [qt,fa,dm,t,U,e,c,jg,yr,bH] [1,-6,2,6,2,14,6,12,10,10],p [qt,fa,dm,hI,U,e,c,jg,ys,yt] [1,-6,2,6,2,14,6,12,6,16],p [qt,fa,dm,hI,U,e,q1,jg,qv,be] [-1,-4,8,24,8,56,4,8,20,24]]
@[reducible] def c9:List FQ.C:=[p [oW,fa,dm,t,U,e,c,oX,ti,bH] [1,-6,2,6,2,14,6,12,10,10],p [oW,fa,dm,hI,U,e,c,oX,tj,tk] [1,-6,2,6,2,14,6,12,6,16],p [tp,qW,oY,iT,qX,tq,oZ] [1,-6,-6,12,2,10,10],p [oW,fa,dm,hI,U,e,oX,q1,q0,be] [-1,-4,8,24,8,56,8,4,20,24],p [tr,iU,ts,r1,q2,tt] [1,-4,4,8,4,8],p [hK,ea,q6,U,b5,iT,r4] [1,2,1,3,3,4,6],p [hK,ea,U,iT,r5,r6,hM] [1,3,3,4,3,6,5],p [tD,r7,tE,r8,r9,U,q,ra,rb,q8,tF,tG] [-139,316,584,92,292,292,80,80,8,236,8,32],p [rf,iV,rg,iW,qa,U,tN,tO,q8,tP] [-1,4,4,1,3,3,2,1,4,1],p [hK,q6,U,iT,tQ,tR,tS,tT] [1,3,3,4,3,2,3,8],p [tU,iU,tV,r1,q2,tW] [1,-4,4,8,4,8],p [tZ,w0,ea,w1,U,g,w2,r4] [-1,1,3,1,3,5,6,9],p [rf,iV,rg,iW,rj,eN,q8,rk] [-3,12,8,4,6,6,12,14],p [wq,ea,q6,U,g,qd,wr,ws] [1,38,1,39,1,8,4,1],p [wt,ea,U,wu,qd,wv,rk] [4,4,4,1,4,4,4],p [ww,ea,U,qd,wx,wy,bH,wz,wA,wB] [1,195,195,28,40,12,40,20,3,24],p [qj,eL,ep,U,e,eM,j8,gP,x7] [1,-6,2,2,8,6,12,6,10],p [qj,eL,ep,t,U,e,eM,j8,x8] [1,-6,2,6,2,14,6,12,10],p [xf,iU,xg,xh,xi,xj] [1,-6,-6,12,2,10],p [rx,hK,ea,U,b5,xw,hM] [-4,1,3,3,3,6,5],p [iV,rz,iW,ea,qa,U,rA,xD] [12,8,4,8,4,12,3,12],p [rx,hK,ea,U,r5,r6,hM] [-4,1,3,3,3,6,5],p [iV,rz,iW,rj,rA,gP,eN,xK] [36,24,12,4,9,28,4,36],p [yF,yG,yH,h,yI,q,yJ,yK,yL,yM,yN] [-10,60,120,48,2,105,bE,1,4,1,55]]
@[reducible] def c10:List FQ.C:=[p [yP,r7,yQ,r8,r9,U,q,ra,rb,yR,yS,yT] [-139,316,584,92,292,292,16,80,8,32,236,8],p [z4,qc,z5,z6,z7,ea,qa,z8,z9,za] [-10,-42,40,80,30,2,40,40,1,2]]
@[reducible] def c11:List FQ.C:=[p [iO,I,j,eO,dc,h,r,o,d,V,oR,b5,c,l,b,W] [-346886196,257532878,oj,505725932,16000,90170362,dy,bE,dj,dA,dz,257516878,d9,bC,o0,1],p [iO,I,j,eO,dc,h,r,d,V,b5,c,l,bQ,cQ,b,W] [-346886196,257532878,oj,505725932,16000,90170362,dy,dj,dA,257516878,d9,bC,bE,dz,o0,1],p [b0,bm,b3,dc,h,o,c,l,zj,eW,f,eX,rS,b,cZ,W] [16445819820,2021082748,f4,9159297720,14437469628,bn,f3,gi,eG,1143657352,gs,eI,2864263935,hA,6143056748,12],p [b0,bm,b3,dc,h,c,l,bQ,cQ,eW,f,eX,rS,b,cZ,W] [16445819820,2021082748,f4,9159297720,14437469628,f3,gi,bn,eG,1143657352,gs,eI,2864263935,hA,6143056748,12],p [b0,zk,bm,b3,dc,h,o,c,l,eW,f,eX,zl,b,cZ,W] [16445819820,eG,2021082748,f4,9159297720,14437469628,bn,f3,gi,1143657352,gs,eI,2289824415,hA,6143056748,12],p [iO,I,j,eO,dc,h,r,o,d,V,oR,b5,c,l,b,b1] [-672002308,569411153,h1,1014962703,32000,237232063,cz,A,bi,bk,bh,569379153,bv,ca,bF,2],p [iO,I,j,eO,dc,h,r,d,V,b5,c,l,bS,dO,b,b1] [-672002308,569411153,h1,1014962703,32000,237232063,cz,bi,bk,569379153,bv,ca,A,bh,bF,2],p [b0,bm,b4,dc,h,o,c,l,wn,eW,f,eX,rl,b,cZ,b1] [5499834748,821312968,d7,ho,4835476568,M,dh,dt,da,309335484,i9,d2,725640365,du,2021751552,4],p [b0,bm,b4,dc,h,c,l,bS,dO,eW,f,eX,rl,b,cZ,b1] [5499834748,821312968,d7,ho,4835476568,dh,dt,M,da,309335484,i9,d2,725640365,du,2021751552,4],p [b0,wo,bm,b4,dc,h,o,c,l,eW,f,eX,wp,b,cZ,b1] [5499834748,da,821312968,d7,ho,4835476568,M,dh,dt,309335484,i9,d2,655678977,du,2021751552,4],p [I,j,dc,h,r,o,d,V,oR,q,g,c,l,b,cZ,ba] [261694099,592564994,289250953,180491168,gn,bE,gx,g5,g1,91076716,2207463425,gE,dX,hz,118633570,1],p [I,j,dc,h,r,d,V,q,g,c,l,bR,cE,b,cZ,ba] [261694099,592564994,289250953,180491168,gn,gx,g5,91076716,2207463425,gE,dX,bE,g1,hz,118633570,1],p [t,j,bd,o,e,q,g,c,rF,fl,f,qm,j0,b,i,ba] [18046652608,jW,ch,bn,27831929992,1094896176,31382199792,cx,cg,ce,4513067112,2325214409,cs,cy,6681701640,12],p [t,bm,bd,dc,o,g,c,l,xW,eW,f,eX,rG,b,cZ,ba] [2067355764,4958057804,ch,oz,bn,16238451984,cx,ei,ce,6738402332,eF,cg,2114937867,cy,1795980436,12],p [t,bm,bd,dc,g,c,l,bR,cE,eW,f,eX,rG,b,cZ,ba] [2067355764,4958057804,ch,oz,16238451984,cx,ei,bn,ce,6738402332,eF,cg,2114937867,cy,1795980436,12],p [xX,t,bm,bd,dc,o,g,c,l,eW,f,eX,xY,b,cZ,ba] [ce,2067355764,4958057804,ch,oz,bn,16238451984,cx,ei,6738402332,eF,cg,1926065295,cy,1795980436,12]]
@[reducible] def c12:List FQ.C:=[p [b9,dD,I,b0,fe,j,b3,o,e,q,g,c,bf,bl,cA,b,W] [hW,eE,451658072,oa,h6,hl,bt,A,3899937231,520346420,1288257667,bs,bq,bu,dx,bL,2],p [b9,dD,I,b0,fe,j,b3,e,q,g,c,bQ,bl,cQ,cA,b,W] [hW,eE,451658072,oa,h6,hl,bt,3899937231,520346420,1288257667,bs,A,bu,bq,dx,bL,2],p [b9,I,b0,j,b3,o,e,q,c,bf,bl,cA,ci,es,b,dF,W] [qG,iH,oI,jB,bt,A,oK,lJ,bs,bq,bu,dx,11657989,dY,bL,jY,2],p [b9,I,b0,j,b3,e,q,c,bQ,bl,cQ,cA,ci,es,b,dF,W] [qG,iH,oI,jB,bt,oK,lJ,bs,A,bu,bq,dx,11657989,dY,bL,jY,2],p [b9,I,b0,b3,h,r,o,b5,c,bf,bl,ci,b,N,dQ,z,W] [qD,dw,gd,cf,lH,d5,M,gC,ck,cl,cn,37137620,cu,gp,o2,lN,4],p [b9,I,b0,b3,h,r,b5,c,bQ,bl,cQ,ci,b,N,dQ,z,W] [qD,dw,gd,cf,lH,d5,gC,ck,M,cn,cl,37137620,cu,gp,o2,lN,4],p [b9,b0,cY,j,b3,o,e,q,c,bf,bl,f,et,b,i,bB,W] [qB,502266774,819016097,9904548806,hu,800,4246962338,6334989571,hn,hq,hw,dK,fw,lS,lz,2752160794,8],p [b9,b0,j,b3,hP,o,e,q,g,c,bf,bl,f,b,i,N,W] [cS,fH,iq,bt,bC,A,ik,fE,2350942922,bs,bq,bu,cc,bL,dk,dY,2],p [b9,t,j,b3,ev,o,e,q,c,bf,bl,f,b,i,N,cM,W] [cS,fH,1771516650,bt,bC,A,897603980,835628450,bs,bq,bu,cc,bL,dk,dY,133856870,2],p [b9,t,cY,j,b3,cN,o,e,q,g,c,bf,bl,f,b,i,W] [cS,fH,iA,hc,bt,bC,A,i6,iE,701739580,bs,bq,bu,cc,bL,dk,2],p [b9,t,j,b3,eT,o,e,q,c,bf,bl,f,b,i,N,cM,W] [eY,h9,iu,cf,hE,M,lc,1856945000,ck,cl,cn,ct,cu,cG,hp,82025640,4],p [b9,t,j,b3,hT,o,e,q,g,c,bf,bl,f,b,i,N,W] [qB,3254427568,7828819000,hu,hE,800,5075920720,3877941280,578701120,hn,hq,hw,dK,lS,lz,hp,8],p [b9,t,j,b3,e,q,g,c,bQ,bl,cQ,f,et,b,i,N,W] [cS,fH,iq,bt,ik,fE,283941355,bs,A,bu,bq,cc,bC,bL,dk,dY,2],p [b9,I,j,b3,fo,o,q,c,bf,bl,f,cp,b,i,bB,df,W] [qK,1175716090,36309915320,2148232920,hm,4000,39616979990,1486107640,1914798400,229480480,14089780110,hj,17943469640,12431183070,10921390420,1519734685,40],p [b9,I,j,b3,fp,o,q,c,bf,bl,f,cp,b,i,bB,df,W] [qK,9861523960,24728838160,2148232920,hm,4000,36721710700,1486107640,1914798400,229480480,5403972240,hj,17943469640,3745375200,10921390420,10205542555,40],p [b9,I,j,b3,fq,o,q,c,bf,bl,f,cp,b,i,bB,df,W] [-18079329920,19723047920,49457676320,4296465840,hm,8000,67652882820,2972215280,3829596800,458960960,10807944480,824601671,35886939280,7490750400,16052242260,21858719755,80],p [b9,I,j,b3,fr,o,q,c,bf,bl,f,cp,b,i,bB,df,W] [-58757822240,69890444320,154946909460,13963513980,hm,26000,230005311680,9659699660,12446189600,1491623120,29335280980,1883756376,116632552660,18554400220,68093768440,64164574640,260],p [b9,I,j,b3,fs,o,q,c,bf,bl,f,cp,b,i,bB,df,W] [-126555309440,138061335440,346203734240,30075260880,hm,56000,502522872640,20805506960,26807177600,3212726720,75655611360,4324577052,251208574960,52435252800,141318388720,145772865060,560],p [b9,t,j,b3,hP,o,e,q,g,c,bf,bl,f,b,i,N,W] [cS,fH,iq,bt,bC,A,ik,fE,1537336030,bs,bq,bu,cc,bL,dk,dY,2],p [b9,t,j,b3,ev,hU,o,q,c,bf,bl,f,b,i,N,df,W] [-2259916240,3170430480,7062375290,537058230,94385876,44880199,1000,5745030580,371526910,478699600,57370120,3816374050,4485867410,3401724790,2290264730,2464492310,10],p [b9,t,j,b3,cN,o,e,q,c,bf,bl,f,cp,b,i,df,W] [eY,1070149484,iu,cf,bC,M,1238143660,2496034940,ck,cl,cn,ct,bC,cu,cG,406979815,4],p [b9,t,j,b3,eT,o,e,q,c,bf,bl,f,b,i,N,df,W] [eY,h9,iu,cf,hE,M,lc,dw,ck,cl,cn,ct,cu,cG,hp,82025640,4],p [b9,I,j,b3,h,r,o,e,b5,c,bf,bl,cp,b,rR,z,W] [cS,ct,om,bt,579053858,cV,A,908839128,ct,bs,bq,bu,bC,bL,oG,417766225,2],p [b9,I,b0,j,b3,r,e,b5,c,bQ,bl,cQ,cp,b,N,z,W] [cS,ct,256542592,om,bt,cV,1165381720,ct,bs,A,bu,bq,bC,bL,oG,161223633,2]]
@[reducible] def c13:List FQ.C:=[p [b9,b0,t,cY,j,b3,o,e,q,c,bf,bl,f,ey,b,i,W] [cS,o9,lx,iA,hc,bt,A,i6,iE,bs,bq,bu,cc,bC,bL,dk,2],p [b9,b0,t,cY,j,b3,e,q,c,bQ,bl,cQ,f,ey,b,i,W] [cS,o9,lx,iA,hc,bt,i6,iE,bs,A,bu,bq,cc,bC,bL,dk,2],p [b9,j,b3,fo,o,e,q,g,c,bf,bl,f,bX,b,i,bB,W] [-18079329920,83321325480,4296465840,846591229,8000,11349377900,81585392160,17349774985,2972215280,3829596800,458960960,30530992400,hj,35886939280,27213798320,29868901970,80],p [b9,b0,j,b3,ev,o,e,q,g,c,bf,bl,f,b,i,N,W] [cS,fH,1771516650,bt,bC,A,897603980,iN,679750022,bs,bq,bu,cc,bL,dk,dY,2],p [b9,b0,j,b3,cN,o,e,q,g,c,bf,bl,f,bX,b,i,W] [jq,oB,21714940350,jG,he,2200,13494561730,jz,11237434267,oD,jx,jL,oH,cI,oP,ox,22],p [b9,b0,j,b3,eT,o,e,q,g,c,bf,bl,f,b,i,N,W] [eY,h9,iu,cf,hE,M,lc,dw,1545188144,ck,cl,cn,ct,cu,cG,hp,4],p [b9,b0,j,b3,hT,o,e,q,g,c,bf,bl,f,b,i,N,W] [qB,3254427568,7828819000,hu,hE,800,5075920720,3877941280,3833128688,hn,hq,hw,dK,lS,lz,hp,8],p [b9,I,j,b3,fp,qy,o,q,c,bf,bl,f,b,i,bB,cM,W] [qK,9861523960,24728838160,2148232920,hm,hj,4000,33204602420,1486107640,1914798400,229480480,5403972240,17943469640,3745375200,10921390420,3517108280,40],p [b9,b0,t,j,b3,ev,o,e,q,c,bf,bl,f,b,i,N,W] [cS,133856870,679750022,1771516650,bt,bC,A,897603980,iN,bs,bq,bu,cc,bL,dk,dY,2],p [b9,t,j,b3,cN,o,e,q,g,c,bf,bl,f,bX,b,i,W] [jq,oB,21714940350,jG,he,2200,13494561730,jz,3123354905,oD,jx,jL,oH,cI,oP,ox,22],p [b9,b0,t,j,b3,eT,o,e,q,c,bf,bl,f,b,i,N,W] [eY,82025640,1545188144,iu,cf,hE,M,lc,dw,ck,cl,cn,ct,cu,cG,hp,4],p [b9,t,j,b3,fq,o,e,q,c,bf,bl,f,bX,b,i,dF,W] [jq,oB,18591585445,jG,he,2200,7247851920,jz,oD,jx,jL,oH,cI,oP,ox,3123354905,22],p [b9,I,j,b3,fr,o,q,c,bf,bl,f,bX,b,i,bB,cM,W] [-112995812000,140200874080,292178652420,26852911500,846591229,50000,397172836080,18576345500,23934980000,2868506000,50617828420,1883756376,224293370500,29885365420,184564159240,74125938320,500],p [b9,t,j,b3,cN,o,e,q,c,bf,bl,f,bX,b,i,dF,W] [jq,oB,18591585445,jG,he,2200,7247851920,jz,oD,jx,jL,oH,cI,oP,ox,3123354905,22],p [b9,I,j,b3,fs,o,q,c,bf,bl,f,bX,b,i,bB,cM,W] [-235031288960,256399622960,642949792160,55854055920,846591229,104000,841696777660,38638798640,49784758400,5966492480,140503278240,4324577052,466530210640,97379755200,379829813320,165695592420,1040],p [b9,I,b0,b3,h,r,b5,c,bQ,bl,cQ,ci,bX,b,N,z,W] [-873517126,dw,gd,cf,1695937330,d5,gC,ck,M,cn,cl,6089874,46571619,cu,3634381410,239530691,4],p [b9,j,b3,fo,o,e,q,g,c,bf,bl,f,bV,b,i,bB,W] [-13559497440,59815620400,3222349380,oc,6000,4498972860,66539791540,7327162105,2229161460,2872197600,344220720,22898244300,hj,26915204460,20410348740,24408206760,60],p [b9,b0,j,b3,cN,o,e,q,g,c,bf,bl,f,bV,b,i,W] [eY,h9,gp,cf,38994501,M,2909336560,dw,2278656139,ck,cl,cn,ct,16711929,cu,cG,4],p [b9,I,j,b3,fp,o,q,c,bf,bl,f,bV,b,i,bB,cM,W] [-13559497440,14792285940,37093257240,3222349380,oc,6000,51144590485,2229161460,2872197600,344220720,8105958360,hj,26915204460,5618062800,24408206760,11964096695,60],p [b9,t,j,b3,cN,o,e,q,g,c,bf,bl,f,bV,b,i,W] [eY,h9,gp,cf,38994501,M,2909336560,dw,651442355,ck,cl,cn,ct,16711929,cu,cG,4],p [b9,t,j,b3,fq,o,e,q,g,c,bf,bl,f,bV,b,i,W] [eY,h9,gp,cf,38994501,M,2909336560,dw,651442355,ck,cl,cn,ct,16711929,cu,cG,4],p [b9,I,j,b3,fr,o,q,c,bf,bl,f,bV,b,i,bB,cM,W] [-85876817120,105045659200,223562780940,20408212740,oc,38000,319181914080,14118022580,18190584800,2180064560,39976554700,1883756376,170462961580,24219882820,154585309480,69145256480,380],p [b9,I,j,b3,fs,o,q,c,bf,bl,f,bV,b,i,bB,cM,W] [-180793299200,197230479200,494576763200,42964658400,oc,80000,685714933660,29722152800,38295968000,4589609600,108079444800,4324577052,358869392800,74907504000,325442756800,155734228740,800],p [b9,I,b0,j,b3,h,r,b5,c,bQ,bl,cQ,bV,b,N,z,W] [cS,iN,1319418072,100323750,bt,505811180,cV,fE,bs,A,bu,bq,bC,bL,1949725050,212476753,2]]
@[reducible] def c14:List FQ.C:=[p [eU,dD,I,t,fe,j,b3,o,e,q,g,c,cB,ft,cA,b,W] [hW,eE,451658072,oa,h6,hl,bt,A,3899937231,520346420,727412118,bs,bq,bu,dx,bL,2],p [eU,I,b0,j,b3,o,e,q,c,cB,ft,cA,ci,es,b,dF,W] [qG,iH,oI,jB,bt,A,oK,lJ,bs,bq,bu,dx,11657989,dY,bL,jY,2],p [eU,I,b0,b3,h,r,o,b5,c,cB,ft,ci,b,N,dQ,z,W] [qD,dw,gd,cf,lH,d5,M,gC,ck,cl,cn,37137620,cu,gp,o2,lN,4],p [eU,t,j,b3,o,e,q,g,c,cB,ft,f,et,b,i,N,W] [cS,fH,iq,bt,A,ik,fE,283941355,bs,bq,bu,cc,bC,bL,dk,dY,2],p [eU,I,b0,j,b3,r,o,e,b5,c,cB,ft,cp,b,N,z,W] [cS,ct,256542592,om,bt,cV,A,1165381720,ct,bs,bq,bu,bC,bL,oG,161223633,2],p [eU,b0,t,cY,j,b3,o,e,q,c,cB,ft,f,ey,b,i,W] [cS,o9,lx,iA,hc,bt,A,i6,iE,bs,bq,bu,cc,bC,bL,dk,2],p [eU,I,b0,b3,h,r,o,b5,c,cB,ft,ci,bX,b,N,z,W] [-873517126,dw,gd,cf,1695937330,d5,M,gC,ck,cl,cn,6089874,46571619,cu,3634381410,239530691,4],p [eU,I,b0,j,b3,h,r,o,b5,c,cB,ft,bV,b,N,z,W] [cS,iN,1319418072,100323750,bt,505811180,cV,A,fE,bs,bq,bu,bC,bL,1949725050,212476753,2],p [dD,I,b0,j,b3,o,fu,e,q,c,fv,cB,eV,cA,b,dF,W] [eE,iH,oa,1381875644,bt,A,h6,1184785615,312391997,bs,bu,bq,450723662,dx,bL,1496212090,2],p [I,b0,j,b3,o,e,q,c,fv,cB,eV,cA,ci,es,b,dF,W] [iH,oI,jB,bt,A,oK,lJ,bs,bu,bq,497355618,dx,11657989,dY,bL,jY,2],p [I,b0,b3,h,r,o,b5,c,fv,cB,eV,ci,b,N,dQ,z,W] [dw,gd,cf,lH,d5,M,gC,ck,cn,cl,1882568871,37137620,cu,gp,o2,lN,4],p [t,j,b3,o,e,q,g,c,fv,cB,f,eV,et,b,i,N,W] [fH,iq,bt,A,ik,fE,283941355,bs,bu,bq,cc,iD,bC,bL,dk,dY,2],p [I,b0,j,b3,r,o,e,b5,c,fv,cB,eV,cp,b,N,z,W] [ct,256542592,om,bt,cV,A,1165381720,ct,bs,bu,bq,iD,bC,bL,oG,161223633,2],p [b0,t,cY,j,b3,o,e,q,c,fv,cB,f,eV,ey,b,i,W] [o9,lx,iA,hc,bt,A,i6,iE,bs,bu,bq,cc,iD,bC,bL,dk,2],p [I,b0,b3,h,r,o,b5,c,fv,cB,eV,ci,bX,b,N,z,W] [dw,gd,cf,1695937330,d5,M,gC,ck,cn,cl,873517126,6089874,46571619,cu,3634381410,239530691,4],p [I,b0,j,b3,h,r,o,b5,c,fv,cB,eV,bV,b,N,z,W] [iN,1319418072,100323750,bt,505811180,cV,A,fE,bs,bu,bq,iD,bC,bL,1949725050,212476753,2],p [jk,x,y,bp,qz,h,d,g,l,bQ,bZ,f,cj,d0,b,bH,J] [bu,ix,f1,bt,5464445,jV,A,f6,eo,2829699204,bq,cV,ib,bs,o3,cG,2],p [b9,x,y,bp,h,d,g,l,bQ,dC,bZ,f,cj,d0,b,bH,J] [ir,ix,f1,bt,jV,A,f6,eo,2829699204,bu,bq,cV,ib,bs,o3,cG,2],p [b9,bP,x,y,bp,h,d,g,l,dC,bZ,f7,f,cj,b,bH,J] [ir,-74305382,ix,f1,bt,jV,A,f6,eo,bu,bq,2829699204,cV,ib,o3,cG,2],p [b9,hG,x,y,bp,h,d,g,l,dC,bZ,cW,f,cj,b,bH,J] [86872881,-8414792230,1214452350,5519299236,eD,4515124140,bY,2703640674,fz,el,eC,bs,hi,5794101210,1477068096,lU,6],p [b9,x,y,bp,h,d,g,l,dC,bZ,f,oS,oT,cj,b,bH,J] [ir,ix,f1,bt,jV,A,f6,eo,bu,bq,cV,2755393822,bs,ib,o3,cG,2],p [x,y,U,d,V,g,l,bQ,bZ,rY,f,qL,d0,b,dM,bH,J] [ix,f1,3436408450,A,bt,f6,eo,898332134,bq,5464445,cV,bu,bs,3928764482,ib,cG,2],p [bG,x,y,h,r,d,b5,g,c,l,f9,bw,tb,qP,iQ,b,J] [553670159,la,919883206,723563063,dy,bE,1168092260,450606779,d9,bC,gG,ir,dj,dz,dA,lC,1],p [hJ,bG,x,y,bp,U,r,d,e,c,l,fJ,cB,qY,q0,be,J] [-3264842047,4429361272,15141960020,32212078380,hu,11553266092,331719408,800,78943773612,hn,he,hq,hw,21248158500,40568070660,6106198480,8]]
@[reducible] def c15:List FQ.C:=[p [hJ,bG,qZ,y,bp,h,r,d,e,c,l,fJ,cB,qY,b,be,J] [260323979,2214680636,2428904700,8535059180,cf,13347613056,d5,M,1616986756,ck,fw,cl,cn,dK,cu,dK,4],p [fL,bG,x,y,bp,U,d,e,c,l,cQ,e8,q3,r2,tz,be,J] [-3264842047,4429361272,15141960020,32212078380,hu,11553266092,800,78943773612,hn,he,hw,hq,21248158500,331719408,40568070660,5442759664,8],p [fL,bG,tA,y,bp,h,d,g,c,l,cQ,e8,q3,r2,b,be,J] [260323979,2214680636,2428904700,os,cf,11730626300,M,1616986756,ck,fw,cn,cl,dK,d5,cu,lz,4],p [bb,I,b0,t,b4,o,e,c,b6,bo,f,j0,b,i,N,dQ,b1] [qH,lF,13697362308,2812994396,e6,bn,1295184524,ej,dU,e0,2621504952,dt,en,4814601444,fZ,fZ,12],p [bb,b0,cY,j,b4,o,e,q,c,b6,bo,f,et,b,i,bB,b1] [-1789416508,496686850,711087863,9944291546,gr,800,4270868174,6236122613,lp,h7,hd,ho,dt,it,2843064520,2539557926,8],p [bb,b0,j,b4,hP,o,e,q,g,c,b6,bo,f,b,i,N,b1] [cF,f5,ip,bi,bA,A,ih,fF,2247488388,bv,bh,bk,bW,bF,cb,eh,2],p [bb,t,j,b4,ev,o,e,q,c,b6,bo,f,b,i,N,cM,b1] [cF,f5,1724234618,bi,bA,A,737621088,838068650,bv,bh,bk,bW,bF,cb,eh,187646106,2],p [bb,t,cY,j,b4,cN,o,e,q,g,c,b6,bo,f,b,i,b1] [cF,f5,iB,ic,bi,bA,A,i1,iF,650390544,bv,bh,bk,bW,bF,cb,2],p [bb,t,j,b4,eT,o,e,q,c,b6,bo,f,b,i,N,cM,b1] [jo,4554367164,ju,e6,bA,bn,lZ,5587103000,ej,dU,e0,hx,en,lX,h0,567185536,12],p [bb,t,j,b4,hT,o,e,q,g,c,b6,bo,f,b,i,N,b1] [-5368249524,9108734328,22925579816,1332111384,bA,2400,13320981856,12308577072,1100393328,oo,419768328,626634336,9506435136,10214620776,8529193560,h0,24],p [bb,I,j,b4,fo,o,q,g,c,b6,bo,f,cp,b,i,bB,b1] [qF,121857800,18821855300,jE,h8,d6,19729602640,15015865,554976840,lR,o7,7800171480,h3,oJ,6985803500,5192033720,20],p [bb,I,j,b4,fp,o,q,c,b6,bo,f,cp,b,i,bB,df,b1] [qF,4904356970,12445189740,jE,h8,d6,18135436250,554976840,lR,o7,3017672310,h3,oJ,2203304330,5192033720,4767483305,20],p [bb,I,j,b4,fq,o,q,c,b6,bo,f,cp,b,i,bB,df,b1] [-8947082540,9808713940,24890379480,2220185640,h8,4000,33082539720,1109953680,699613880,1044390560,6035344620,399274461,17024367960,4406608660,7195734660,10332049805,40],p [bb,I,j,b4,fr,o,q,c,b6,bo,f,cp,b,i,bB,df,b1] [-29078018255,35066653085,77705400530,7215603330,h8,13000,113097836455,3607349460,2273745110,3394269320,16426537235,859246241,55329195870,11133145365,32154052790,29793016690,130],p [bb,I,j,b4,fs,o,q,c,b6,bo,f,cp,b,i,bB,df,b1] [-62629577780,68660997580,174232656360,15541299480,h8,28000,247519441940,7769675760,4897297160,7310733920,42247412340,1997838032,119170575720,30846260620,66311806520,68338932660,280],p [bb,t,j,b4,hP,o,e,q,g,c,b6,bo,f,b,i,N,b1] [cF,f5,ip,bi,bA,A,ih,fF,1488427194,bv,bh,bk,bW,bF,cb,eh,2],p [bb,t,j,b4,ev,hU,o,q,c,b6,bo,f,b,i,N,df,b1] [-11183853175,15288424410,35729654570,2775232050,513958603,184405272,5000,29330974340,1387442100,874517350,1305488200,19805073200,21280459950,17769153250,10671744190,12067363530,50],p [bb,t,j,b4,cN,o,e,q,c,b6,bo,f,cp,b,i,df,b1] [jr,959431288,3448469236,d7,bA,M,916551076,2610120612,dh,da,d2,cP,bA,du,ez,514964987,4],p [bb,t,j,b4,eT,o,e,q,c,b6,bo,f,b,i,N,df,b1] [jo,4554367164,ju,e6,bA,bn,lZ,iG,ej,dU,e0,hx,en,lX,h0,567185536,12],p [bb,I,j,b4,h,r,o,e,b5,c,b6,bo,cp,b,rR,z,b1] [cF,cP,oi,bi,637666556,cz,A,912607206,cP,bv,bh,bk,bA,bF,dB,418986325,2],p [bb,b0,t,cY,j,b4,o,e,q,c,b6,bo,f,ey,b,i,b1] [cF,oh,jZ,iB,ic,bi,A,i1,iF,bv,bh,bk,bW,bA,bF,cb,2],p [bb,j,b4,fo,o,e,q,g,c,b6,bo,f,bX,b,i,bB,b1] [-8947082540,42440867040,2220185640,438762189,4000,6708303460,39702920880,9980273565,1109953680,699613880,1044390560,i7,h3,17024367960,14215322600,13981934770,40],p [bb,b0,j,b4,ev,o,e,q,g,c,b6,bo,f,b,i,N,b1] [cF,f5,1724234618,bi,bA,A,737621088,d1,571415088,bv,bh,bk,bW,bF,cb,eh,2],p [bb,b0,j,b4,cN,o,e,q,g,c,b6,bo,f,bX,b,i,b1] [cF,op,1927395018,bi,20316040,A,1067756738,d1,914248263,bv,bh,bk,bW,7618515,bF,cb,2]]
@[reducible] def c16:List FQ.C:=[p [bb,b0,j,b4,eT,o,e,q,g,c,b6,bo,f,b,i,N,b1] [jo,4554367164,ju,e6,bA,bn,lZ,iG,3987181628,ej,dU,e0,hx,en,lX,h0,12],p [bb,b0,j,b4,hT,o,e,q,g,c,b6,bo,f,b,i,N,b1] [-5368249524,9108734328,22925579816,1332111384,bA,2400,13320981856,12308577072,10209127656,oo,419768328,626634336,9506435136,10214620776,8529193560,h0,24],p [bb,I,j,b4,fp,qy,o,q,c,b6,bo,f,b,i,bB,cM,b1] [qF,4904356970,12445189740,jE,h8,h3,d6,16366175720,554976840,lR,o7,3017672310,oJ,2203304330,5192033720,1769260530,20],p [bb,b0,t,j,b4,ev,o,e,q,c,b6,bo,f,b,i,N,b1] [cF,187646106,571415088,1724234618,bi,bA,A,737621088,d1,bv,bh,bk,bW,bF,cb,eh,2],p [bb,t,j,b4,cN,o,e,q,g,c,b6,bo,f,bX,b,i,b1] [cF,op,1927395018,bi,20316040,A,1067756738,d1,hg,bv,bh,bk,bW,7618515,bF,cb,2],p [bb,b0,t,j,b4,eT,o,e,q,c,b6,bo,f,b,i,N,b1] [jo,567185536,3987181628,ju,e6,bA,bn,lZ,iG,ej,dU,e0,hx,en,lX,h0,12],p [bb,t,j,b4,fq,o,e,q,c,b6,bo,f,bX,b,i,dF,b1] [cF,op,1696022799,bi,20316040,A,605012300,d1,bv,bh,bk,bW,7618515,bF,cb,hg,2],p [bb,I,j,b4,fr,o,q,c,b6,bo,f,bX,b,i,bB,cM,b1] [-55919265875,70079705905,146789627970,13876160250,438762189,25000,195893343405,6937210500,4372586750,6527441000,28945660095,859246241,106402299750,18766060345,86290186840,34821668870,250],p [bb,t,j,b4,cN,o,e,q,c,b6,bo,f,bX,b,i,dF,b1] [cF,op,1696022799,bi,20316040,A,605012300,d1,bv,bh,bk,bW,7618515,bF,cb,hg,2],p [bb,I,j,b4,fs,o,q,c,b6,bo,f,bX,b,i,bB,cM,b1] [-116312073020,127513281220,323574933240,28862413320,438762189,52000,415531378560,14429397840,9094980440,13577077280,78459480060,1997838032,221316783480,57285912580,177377530120,78396237020,520],p [bb,j,b4,fo,o,e,q,g,c,b6,bo,f,bV,b,i,bB,b1] [-6710311905,30631361170,dS,299089414,dZ,3232293930,32175768880,4936715815,gD,e4,e7,11883043920,h3,12768275970,10661491950,11385917910,30],p [bb,b0,j,b4,cN,o,e,q,g,c,b6,bo,f,bV,b,i,b1] [jr,1518122388,4007160336,d7,39108377,M,2592624376,2051429512,2064670491,dh,da,d2,cP,16760733,du,ez,4],p [bb,I,j,b4,fp,r,o,e,q,b5,c,b6,bo,bV,b,bB,b1] [-6710311905,13008649025,18667784610,dS,299089414,ec,dZ,11304227140,25148908135,2251210210,gD,e4,e7,h3,12768275970,11385917910,30],p [bb,t,j,b4,cN,o,e,q,g,c,b6,bo,f,bV,b,i,b1] [jr,1518122388,4007160336,d7,39108377,M,2592624376,2051429512,546548103,dh,da,d2,cP,16760733,du,ez,4],p [bb,t,j,b4,fq,o,e,q,g,c,b6,bo,f,bV,b,i,b1] [jr,1518122388,4007160336,d7,39108377,M,2592624376,2051429512,546548103,dh,da,d2,cP,16760733,du,ez,4],p [bb,I,j,b4,fr,o,q,c,b6,bo,f,bV,b,i,bB,cM,b1] [-42498642065,52573179495,112247514250,10545881790,299089414,19000,156784006405,5272279980,3323165930,4960855160,22686098665,859246241,80865747810,14949602855,72110813430,32307342780,190],p [bb,I,j,b4,fs,o,q,c,b6,bo,f,bV,b,i,bB,cM,b1] [-44735412700,49043569700,124451897400,11100928200,149544707,20000,168656352280,5549768400,3498069400,5221952800,30176723100,998919016,85121839800,22033043300,75906119400,36683792420,A],p [bb,I,b0,t,b4,e,c,bS,bo,dO,f,j0,b,i,N,dQ,b1] [qH,lF,13697362308,2812994396,e6,1295184524,ej,bn,e0,dU,2621504952,dt,en,4814601444,fZ,fZ,12],p [bb,t,j,b4,e,q,g,c,bS,bo,dO,f,et,b,i,N,b1] [cF,f5,ip,bi,ih,fF,hg,bv,A,bk,bh,bW,bA,bF,cb,eh,2],p [bb,I,b0,j,b4,r,e,b5,c,bS,bo,dO,cp,b,N,z,b1] [cF,cP,200370094,oi,bi,cz,1112977300,cP,bv,A,bk,bh,bA,bF,dB,218616231,2],p [bb,b0,t,cY,j,b4,e,q,c,bS,bo,dO,f,ey,b,i,b1] [cF,oh,jZ,iB,ic,bi,i1,iF,bv,A,bk,bh,bW,bA,bF,cb,2],p [bb,I,b0,b4,h,b5,c,bS,bo,dO,j0,bX,b,i,N,z,b1] [-21516823380,46180439980,81134587140,5550464100,36387260472,11098468032,2774884200,10000,2610976400,1749034700,170176594,1141462859,42560919900,12398356,91317028720,4473527285,bE],p [bb,I,b0,j,b4,h,r,b5,c,bS,bo,dO,bV,b,N,z,b1] [cF,d1,1322157194,48161318,bi,563096000,cz,fF,bv,A,bk,bh,bA,bF,1955418850,214211331,2],p [bb,dD,I,fe,j,b4,o,e,q,g,c,b6,bo,cA,wj,b,b1] [-17873310419,581797446,11384821667,6332522266,112122116250,3441287742,6200,145779208498,12401670805,44592021589,1720428204,1084401514,1618805368,1150144964,2076039118,26387770338,62]]
@[reducible] def c17:List FQ.C:=[p [bb,dD,I,t,j,b4,o,fu,e,q,b5,c,b6,bo,wk,b,b1] [-279746797,ca,858075426,1150144964,ld,bi,A,ca,3068332150,502853990,294618592,bv,bh,bk,cz,bF,2],p [bb,dD,I,t,fe,j,b4,e,q,g,c,bS,bo,dO,cA,b,b1] [-885240786,gz,968896137,1038019559,274611816,5626428828,d7,7563462621,1101468311,1370102033,dh,M,d2,da,e3,du,4],p [eP,dD,I,b0,j,b4,o,e,q,c,cw,ff,cA,es,b,dF,b1] [-885240786,gz,1380813861,1038019559,2806389512,d7,M,2472607621,1238774219,dh,da,d2,e3,274611816,du,2270815684,4],p [eP,I,b0,j,b4,o,e,q,c,cw,ff,cA,ci,es,b,dF,b1] [-2939801642,4142441583,4818534381,6572653190,e6,bn,5429267875,2011846953,ej,dU,e0,122155197,gz,ha,en,8658962398,12],p [eP,I,b0,b4,h,r,o,b5,c,cw,ff,ci,b,N,dQ,z,b1] [qH,iG,8510878980,e6,604365216,488620788,bn,lF,ej,dU,e0,dt,en,12021481008,fZ,1275645628,12],p [eP,t,j,b4,o,e,q,g,c,cw,ff,f,et,b,i,N,b1] [cF,f5,ip,bi,A,ih,fF,hg,bv,bh,bk,bW,bA,bF,cb,eh,2],p [eP,I,b0,j,b4,r,o,e,b5,c,cw,ff,cp,b,N,z,b1] [cF,cP,200370094,oi,bi,cz,A,1112977300,cP,bv,bh,bk,bA,bF,dB,218616231,2],p [eP,b0,t,cY,j,b4,o,e,q,c,cw,ff,f,ey,b,i,b1] [cF,oh,jZ,iB,ic,bi,A,i1,iF,bv,bh,bk,bW,bA,bF,cb,2],p [eP,I,b0,b4,h,r,o,b5,c,cw,ff,ci,bX,b,N,z,b1] [-21516823380,51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,1749034700,2610976400,170176594,1141462859,42560919900,88764379810,8727942135,bE],p [eP,I,b0,j,b4,h,r,o,b5,c,cw,ff,bV,b,N,z,b1] [cF,d1,1322157194,48161318,bi,563096000,cz,A,fF,bv,bh,bk,bA,bF,1955418850,214211331,2],p [dD,I,b0,j,b4,o,e,q,c,fg,cw,eQ,cA,es,b,dF,b1] [gz,1380813861,1038019559,2806389512,d7,M,2472607621,1238774219,dh,d2,da,885240786,e3,274611816,du,2270815684,4],p [I,b0,j,b4,o,e,q,c,fg,cw,eQ,cA,ci,es,b,dF,b1] [4142441583,4818534381,6572653190,e6,bn,5429267875,2011846953,ej,e0,dU,2939801642,122155197,gz,ha,en,8658962398,12],p [I,b0,b4,h,r,o,b5,c,fg,cw,eQ,ci,b,N,dQ,z,b1] [iG,8510878980,e6,604365216,488620788,bn,lF,ej,e0,dU,5549822239,dt,en,12021481008,fZ,1275645628,12],p [t,j,b4,o,e,q,g,c,fg,cw,f,eQ,et,b,i,N,b1] [f5,ip,bi,A,ih,fF,hg,bv,bk,bh,bW,iC,bA,bF,cb,eh,2],p [I,b0,j,b4,r,o,e,b5,c,fg,cw,eQ,cp,b,N,z,b1] [cP,200370094,oi,bi,cz,A,1112977300,cP,bv,bk,bh,iC,bA,bF,dB,218616231,2],p [b0,t,cY,j,b4,o,e,q,c,fg,cw,f,eQ,ey,b,i,b1] [oh,jZ,iB,ic,bi,A,i1,iF,bv,bk,bh,bW,iC,bA,bF,cb,2],p [I,b0,b4,h,r,o,b5,c,fg,cw,eQ,ci,bX,b,N,z,b1] [51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,2610976400,1749034700,21516823380,170176594,1141462859,42560919900,88764379810,8727942135,bE],p [I,b0,j,b4,h,r,o,b5,c,fg,cw,eQ,bV,b,N,z,b1] [d1,1322157194,48161318,bi,563096000,cz,A,fF,bv,bk,bh,iC,bA,bF,1955418850,214211331,2],p [dP,er,gR,t,b7,d,bS,f,wC,fh,cj,cD,j1,b,i,z,D] [e0,dU,dt,20819456052,e6,bn,2207874548,5423646888,f0,fZ,4309099348,ej,1506957412,en,7616743380,18006401656,12],p [dP,er,gR,t,b7,d,bS,qe,f,cj,cD,j1,b,i,z,wD,D] [cT,d3,ca,jv,d8,bY,14801491582,1637634665,2711823444,9003326828,ed,753478706,dV,3808371690,9003200828,6848777154,6],p [wE,dP,er,t,b7,d,bS,qe,f,fh,cj,cD,j1,b,i,z,D] [dt,d2,da,6939818684,d7,M,16751769716,136523951,cP,2331087036,9444272216,dh,6275460504,du,ez,11775275252,4],p [dP,x,y,bm,b7,qz,r,d,l,bS,co,f,cj,cD,b,z,D] [dW,fA,ia,iL,e5,65204954,iy,bE,bA,1438726683,dT,183407,db,eB,fB,1541043232,1],p [bb,x,t,bm,b7,r,d,l,bS,dE,co,f,cj,cD,b,z,D] [i2,fA,ia,iL,e5,iy,bE,bA,1438726683,dW,dT,183407,db,eB,fB,jQ,1],p [bb,bP,x,t,bm,b7,r,d,l,dE,co,fi,f,cj,b,z,D] [i2,-27748842,fA,ia,iL,e5,iy,bE,bA,dW,dT,1438726683,183407,db,fB,jQ,1]]
@[reducible] def c18:List FQ.C:=[p [bb,gS,x,t,bm,b7,r,d,l,dE,co,cW,f,cj,b,z,D] [i2,-1429477069,fA,ia,iL,e5,iy,bE,bA,dW,dT,9249614,183407,db,fB,jQ,1],p [bb,x,y,bm,b7,r,d,l,dE,co,f,j2,j3,cj,b,z,D] [i2,fA,ia,iL,e5,iy,bE,bA,dW,dT,183407,1410977841,eB,db,fB,1541043232,1],p [j4,x,bm,h,r,d,V,b5,l,co,wL,rm,cD,b,dM,z,D] [452266502,fA,oN,820370636,e3,bE,e5,165722731,bA,dT,65204954,dW,eB,fB,534193679,922687185,1],p [bT,qh,eO,h,r,d,c,l,gU,fQ,eR,b,bx,cZ,cM,rp,D] [ob,-335996154,792181928,416682214,e3,bE,eB,bA,e5,dT,dW,425609199,1734954671,21000,582771759,582750759,1],p [bT,wX,x,r,d,e,c,l,bw,gU,fQ,eR,gP,b,be,z,D] [1123885042,2959380543,gj,cz,A,2029989406,bv,ca,1038957533,bi,bh,bk,1371136623,gu,cP,lB,2],p [bT,qh,qi,x,r,d,c,l,gU,fQ,eR,b,bx,be,z,cM,D] [ob,hy,820370636,fA,e3,bE,eB,bA,e5,dT,dW,fB,oN,bW,388493506,db,1],p [bT,gV,x,h,r,d,c,l,wZ,bw,gU,fQ,eR,b,be,z,D] [ob,oN,168008577,794121960,e3,bE,eB,bA,db,26248676,e5,dT,dW,257600622,bW,388493506,1],p [gW,bT,qi,ru,xa,t,b7,r,d,c,l,fk,cw,b,be,z,D] [246754605,2247770084,11775359252,ho,2331087036,6939818684,d7,i9,M,dh,dt,da,d2,du,ho,5499814748,4],p [gW,bT,rv,x,b7,h,d,c,l,fK,fk,cw,b,bx,be,z,D] [i2,ob,db,fA,e5,820370636,bE,eB,bA,e3,dT,dW,fB,oN,bW,jQ,1],p [bc,eu,I,j,bd,o,fu,e,q,g,c,l,bz,br,cA,b,ba] [jp,i5,46701457888,lv,fV,17200,oQ,282180601544,24061201584,530690281028,g0,3034228780,gc,gk,l9,gF,172],p [bc,eu,x,t,bd,o,e,g,c,l,bz,br,f,i,N,dQ,ba] [-5113006706,1179364297,1074685058,47519131174,fY,A,48400835034,3885772961,g4,cH,gh,go,ol,562836520,11171349221,12350713518,2],p [bc,cY,j,bd,o,e,q,g,c,bz,br,f,et,b,i,bB,ba] [dg,767935060,4613606656,bM,M,1291579728,3770331412,10301814194,bK,bN,bO,di,cH,cm,d4,g6,4],p [bc,t,j,bd,hP,o,e,q,g,c,bz,br,f,b,i,N,ba] [dg,g6,6149476776,bM,cH,M,6449970508,364965392,14316196204,bK,bN,bO,di,cm,d4,dL,4],p [bc,t,j,bd,ev,hU,o,q,g,c,bz,br,f,b,i,N,ba] [-23966623575,36439823560,67205997520,6332152300,590629053,786321997,10000,52389595740,243834962220,9119234200,1573938100,2002971000,32101088400,53734252900,28141826000,29495950440,bE],p [bc,t,cY,j,bd,cN,o,e,q,g,c,bz,br,f,b,i,ba] [dg,g6,826170630,4497135516,bM,cH,M,4246848828,640355602,12663854944,bK,bN,bO,di,cm,d4,4],p [bc,t,j,bd,eT,o,e,q,g,c,bz,br,f,b,i,N,ba] [qE,6259951620,11839065288,ch,dX,bn,9435863964,hv,33585321472,cx,ce,cg,em,cy,ek,1101560840,12],p [bc,t,j,bd,hT,o,e,q,g,c,bz,br,f,b,i,N,ba] [-5751989658,12519903240,25881252256,1519716552,dX,2400,23277971288,8799157392,69373764624,2188616208,377745144,480713040,oz,12896220696,6754038240,1101560840,24],p [bc,eu,I,j,bd,r,o,q,b5,g,c,bz,br,cp,b,bB,ba] [-42557095669,667251560,63966508388,82966055608,fV,6809931328,17200,185893577828,17505272680,392192739690,g0,gc,gk,2368355806,gF,70383422620,172],p [bc,t,j,bd,ev,o,e,q,g,c,bz,br,f,b,i,N,ba] [dg,g6,3946355096,bM,cH,M,3145287988,1466526232,11011513684,bK,bN,bO,di,cm,d4,dL,4],p [bc,t,j,bd,cN,o,e,q,g,c,bz,br,f,cp,b,i,ba] [dg,1535870120,3946355096,bM,dX,M,2594507568,2017306652,10873818579,bK,bN,bO,di,dX,cm,d4,4],p [bc,t,cY,j,bd,o,e,q,g,c,bz,br,f,ey,b,i,ba] [dg,g6,826170630,4497135516,bM,M,4246848828,640355602,10185343054,bK,bN,bO,di,cH,cm,d4,4],p [bc,eu,j,bd,o,q,g,c,bz,br,f,bX,b,i,bB,bx,ba] [-46963339029,2870373240,14669283528,fV,17200,430516063976,262132580902,g0,gc,gk,55213872048,2368355806,gF,48403940720,186598091240,264526560936,172],p [bc,t,j,bd,hU,o,q,g,c,bz,br,f,b,i,N,bx,ba] [dg,985089700,lb,bM,cH,M,eg,8808392004,bK,bN,bO,di,cm,d4,fy,2362516212,4],p [bc,t,j,bd,cN,o,e,q,g,c,bz,br,f,bX,b,i,ba] [-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,fx,23643071276,12382403440,44]]
@[reducible] def c19:List FQ.C:=[p [bc,t,j,bd,fq,o,e,q,g,c,bz,br,f,bX,b,i,ba] [-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,fx,23643071276,12382403440,44],p [bc,eu,j,bd,o,q,g,c,bz,br,f,bV,b,i,bB,bx,ba] [-44760217349,1768812400,48817669568,fV,17200,387555191216,295179406102,g0,gc,gk,55213872048,2368355806,gF,48403940720,164016094020,196229788856,172],p [bc,t,j,bd,cN,o,e,q,g,c,bz,br,f,bV,b,i,ba] [-4793324715,10433252700,22485677580,dR,192773147,d6,21234244140,7332631160,59601506885,ef,e1,e2,6420217680,82617063,jA,5628365200,20],p [bc,t,j,bd,fq,o,e,q,g,c,bz,br,f,bV,b,i,ba] [-4793324715,10433252700,22485677580,dR,192773147,d6,21234244140,7332631160,59601506885,ef,e1,e2,6420217680,82617063,jA,5628365200,20],p [bc,dD,I,fe,j,bd,o,e,q,g,c,l,bz,br,cA,b,ba] [jp,i5,31827051154,oQ,lv,fV,17200,262348059232,38935608318,515815874294,g0,l6,gc,gk,l9,gF,172],p [bc,I,t,fe,j,bd,o,e,q,g,c,bz,br,cA,ci,b,ba] [-3117066889,779729358,6584638392,fy,19894862688,ch,bn,29083945512,315166818,37859750690,cx,ce,cg,hZ,gy,cy,12],p [bc,I,t,bm,bd,r,o,b5,g,c,bz,br,ci,b,N,dQ,ba] [-6111151361,hv,9564634140,2138426700,ch,eF,bn,3233322876,21188811100,cx,ce,cg,cs,cy,13491406548,jW,12],p [bc,I,t,j,bd,hU,r,o,q,g,c,bz,br,f,b,N,ba] [dg,1181258106,985089700,lb,bM,cH,55585066,M,1386828966,9989650110,bK,bN,bO,102785430,cm,fy,4],p [bc,I,j,bd,h,r,o,q,b5,g,c,bz,br,cp,b,bB,ba] [dg,1673802956,lb,bM,667251560,cU,M,4198966636,779518840,9105243910,bK,bN,bO,cH,cm,fy,4],p [bc,j,bd,fo,o,e,q,g,c,bz,br,f,bX,b,i,bB,ba] [-1917329886,7691343192,o5,71759331,800,279354276,9076532944,22296928163,ov,jK,l5,eg,38396753,lY,g9,3789333550,8],p [bc,j,bd,fp,qy,o,q,g,c,bz,br,f,b,i,bB,bx,ba] [dg,2410484976,bM,16681289,38396753,M,4871892252,9475643564,bK,bN,bO,di,cm,d4,1318715480,2013102792,4],p [bc,j,bd,fr,o,q,g,c,bz,br,f,bX,b,i,bB,bx,ba] [-23966623575,57391751160,6332152300,143518662,10000,130678901240,223995112150,9119234200,1573938100,2002971000,32101088400,515839078,53734252900,28141826000,47007872720,56068316280,bE],p [bc,j,bd,fs,o,q,g,c,bz,br,f,bX,b,i,bB,bx,ba] [-24925288518,62672609376,6585438392,71759331,10400,135217167712,234964177904,9484003568,1636895624,2083089840,33385131936,570917120,55883623016,29267499040,48543742840,52340672592,104],p [bc,rD,gV,bd,h,r,o,g,c,rE,bz,br,ci,bX,b,be,ba] [-23583383355,99808598060,170851818600,6332152300,57962683080,3959262400,10000,142013568340,9119234200,236280351920,1573938100,2002971000,76648044,1261978984,53734252900,64202176800,bE],p [bc,j,bd,fo,o,q,g,c,bz,br,f,bV,b,i,bB,bx,ba] [qE,10769079728,ch,88440620,bn,15150669536,31813530242,cx,ce,cg,em,76793506,cy,ek,6259951620,732871176,12],p [bc,j,bd,fp,o,q,g,c,bz,br,f,bV,b,i,bB,bx,ba] [qE,7231454928,ch,88440620,bn,16919481936,26507093042,cx,ce,cg,em,76793506,cy,ek,6259951620,6039308376,12],p [bc,j,bd,fr,o,q,g,c,bz,br,f,bV,b,i,bB,bx,ba] [-18214633917,44030402144,4812435748,88440620,7600,107156718928,167141250766,6930617992,1196192956,1522257960,24396827184,515839078,40838032204,21387787760,39646360260,41786577848,76],p [bc,j,bd,fs,o,q,g,c,bz,br,f,bV,b,i,bB,bx,ba] [-1917329886,4820969952,o5,4422031,800,11279654624,17700875568,ov,jK,l5,eg,57091712,lY,g9,4173301080,4026205584,8],p [bc,rD,gV,bd,h,r,o,g,c,rE,bz,br,bV,b,be,rp,ba] [dg,3855462940,oq,bM,2410484976,cU,M,5688207538,bK,9819124688,bN,bO,cH,cm,eg,641672576,4],p [bc,eu,I,j,bd,fu,e,q,g,c,l,bR,br,cE,cA,b,ba] [jp,i5,46701457888,lv,fV,oQ,282180601544,24061201584,530690281028,g0,3034228780,17200,gk,gc,l9,gF,172],p [bc,eu,x,t,bd,e,g,c,l,bR,br,cE,f,i,N,dQ,ba] [-5113006706,1179364297,1074685058,47519131174,fY,48400835034,3885772961,g4,cH,A,go,gh,ol,562836520,11171349221,12350713518,2],p [bc,t,j,bd,e,q,g,c,bR,br,cE,f,et,b,i,N,ba] [dg,g6,6149476776,bM,6449970508,364965392,11837684314,bK,M,bO,bN,di,cH,cm,d4,dL,4],p [bc,I,t,j,bd,r,q,g,c,bR,br,cE,f,cp,b,N,ba] [dg,1181258106,985089700,lb,bM,55585066,1386828966,8612699060,bK,M,bO,bN,102785430,cH,cm,fy,4],p [bc,t,cY,j,bd,e,q,g,c,bR,br,cE,f,ey,b,i,ba] [dg,g6,826170630,4497135516,bM,4246848828,640355602,10185343054,bK,M,bO,bN,di,cH,cm,d4,4]]
@[reducible] def c20:List FQ.C:=[p [bc,eu,I,t,j,bd,r,b5,g,c,bR,br,cE,bX,b,N,ba] [-33003539921,1642463344,42177386504,116595434168,5453023944,7851868852,4909485376,4744073776,225607307470,11307850408,12400,2483684040,1951683244,1707419302,66630473596,134951080816,124],p [bc,eu,I,t,j,bd,r,b5,g,c,bR,br,cE,bV,b,N,ba] [-30249637821,265512294,44931288604,75837683088,23077997384,7851868852,4909485376,10251877976,244609231960,11307850408,12400,2483684040,1951683244,1707419302,66630473596,119253838846,124],p [bc,dD,I,fe,j,bd,e,q,g,c,l,bR,br,cE,cA,b,ba] [jp,i5,31827051154,oQ,lv,fV,262348059232,38935608318,515815874294,g0,l6,17200,gk,gc,l9,gF,172],p [bc,I,xV,t,j,bd,fu,e,g,c,bR,br,cE,ci,es,b,ba] [-22510634641,33481396752,237555744,103090780296,122168628864,6838724484,3057405756,229870867440,307544969732,9848772936,10800,2163208680,1699853148,912219508,11813665584,58032993132,108],p [bc,I,t,bm,bd,r,b5,g,c,bR,br,cE,ci,b,N,dQ,ba] [-6111151361,hv,9564634140,2138426700,ch,eF,3233322876,21188811100,cx,bn,cg,ce,cs,cy,13491406548,jW,12],p [bc,I,t,j,bd,r,b5,g,c,bR,br,cE,ci,bX,b,N,ba] [-314314771895,505951550040,677696892360,334077552120,87383701740,54637821120,125913060240,2794248386050,125845431960,138000,27640999800,21720345780,3284926688,14074534458,741532690020,0xfaafa82500,1380],p [bc,I,t,j,bd,r,b5,g,c,bR,br,cE,ci,bV,b,N,ba] [-14232467315,21997893480,32184799080,13165252560,3799291380,2375557440,5474480880,120412505695,5471540520,6000,1201782600,944362860,29501366,781918581,32240551740,54291780180,60],p [jb,eu,t,j,bd,o,e,g,c,l,fl,ql,f,es,b,i,ba] [-2975971595,di,53334903564,15685229616,bM,M,77871290052,22382090480,bK,cs,bN,bO,di,di,cm,d4,4],p [jb,t,j,bd,o,fu,e,q,g,c,fl,ql,f,ci,b,i,ba] [-2325214409,11216975400,jW,ch,bn,fy,21002252784,1094896176,31932980212,cx,ce,cg,em,cs,cy,ek,12],p [jb,dD,I,t,j,bd,o,fu,e,q,g,c,fl,ql,cA,b,ba] [-944937683,gy,1086080416,l6,6067113216,bM,M,268526580,9102686304,407900336,12834537540,bK,bN,bO,gn,cm,4],p [dD,I,t,j,bd,o,fu,e,q,g,c,rF,fl,qm,cA,b,ba] [gy,1086080416,l6,6067113216,bM,M,268526580,9102686304,407900336,12834537540,bK,bO,bN,944937683,gn,cm,4],p [jc,x,y,bJ,qz,h,d,g,l,bR,cr,f,cj,dd,b,bH,b2] [bO,fI,gf,bM,174108667,lu,M,ig,cs,5285537956,bN,cU,gm,bK,fX,g9,4],p [bc,x,y,bJ,h,d,g,l,bR,dH,cr,f,cj,dd,b,bH,b2] [eH,fI,gf,bM,lu,M,ig,cs,5285537956,bO,bN,cU,gm,bK,fX,g9,4],p [bc,bP,x,y,bJ,h,d,g,l,dH,cr,gX,f,cj,b,bH,b2] [eH,-364769368,fI,gf,bM,lu,M,ig,cs,bO,bN,5285537956,cU,gm,fX,g9,4],p [bc,hQ,x,y,bJ,h,d,g,l,dH,cr,cW,f,cj,b,bH,b2] [198743559,-15491844500,2844794256,9123041208,ch,7055685444,bn,7115470776,ei,cg,ce,bK,eF,fU,3603316092,6754038240,12],p [bc,x,y,bJ,h,d,g,l,dH,cr,f,rI,qn,cj,b,bH,b2] [eH,fI,gf,bM,lu,M,ig,cs,bO,bN,cU,4920768588,bK,gm,fX,g9,4],p [x,y,h,d,V,g,l,bR,cr,y1,f,rJ,dd,b,dM,bH,b2] [fI,gf,5868246972,M,bM,ig,cs,1769186132,bN,174108667,cU,bO,bK,fX,gm,g9,4],p [bU,x,y,h,r,d,b5,g,c,l,f9,bw,y9,rM,je,b,b2] [1055967530,hs,jX,jD,gA,A,2232308288,jH,g4,cH,1758175912,eH,fY,gh,go,iI,2],p [qs,bU,x,y,bJ,h,r,d,g,c,l,hS,fl,yl,b,be,b2] [eH,lm,fI,gf,bM,5868246972,cU,M,5888175416,bK,cs,bN,bO,gm,fX,eg,4],p [qs,bU,yp,x,bm,bJ,h,d,g,c,l,fN,fK,hS,fl,b,b2] [eH,lm,gm,fI,gf,bM,2827233236,M,5412837328,bK,cs,472926664,cU,bN,bO,fX,4],p [gY,bU,y,bJ,h,r,d,g,c,l,cE,ew,qu,b,be,yy,b2] [-407884523,lm,oq,bM,11557835484,cU,M,3991645912,bK,cs,bO,bN,5412881328,cm,eg,2844794256,4],p [gY,bU,x,y,bJ,U,r,d,e,c,l,cE,ew,qu,qv,be,b2] [-388360779,527983765,1856757157,3851988257,gx,1319414628,gn,bE,9570498699,gE,dX,g5,g1,2498778925,4859072907,ol,1],p [gY,bU,rO,yz,x,y,bJ,h,r,d,c,l,cE,ew,b,be,b2] [945335809,lm,4702263620,2923395926,355308854,5412837328,bM,9425982360,cU,M,bK,cs,bO,bN,1794061262,eg,4]]
@[reducible] def c21:List FQ.C:=[p [bg,jk,rT,t,y,B,bm,bp,h,r,d,l,bQ,cj,d0,b,cZ,J] [5,cn,cl,811918009,5481959945,5,624194465,cf,5624427695,d5,M,111412855,4040128568,3053099220,ck,cu,2428904760,4],p [jk,rT,cO,x,B,bp,h,r,d,e,b5,g,l,bQ,gH,d0,b,J] [dA,dz,oe,395545432,oe,dj,412047605,dy,bE,432073743,eJ,1370489985,bC,642302774,45966171,d9,53041309,1],p [jk,cO,x,B,bp,h,r,d,bj,e,g,l,bQ,bZ,gH,d0,b,J] [dv,ee,hY,cc,dJ,i0,eZ,300,eJ,f2,iz,cI,1926908322,dI,281508393,fW,i8,3],p [b9,cO,x,B,bp,h,r,d,bj,e,g,l,bQ,dC,bZ,d0,b,J] [fC,ee,hY,cc,dJ,i0,eZ,300,eJ,f2,iz,cI,1926908322,dv,dI,fW,i8,3],p [b9,bP,cO,x,B,bp,h,r,d,bj,e,g,l,dC,bZ,f7,b,J] [fC,jl,ee,hY,cc,dJ,i0,eZ,300,eJ,f2,iz,cI,dv,dI,1926908322,i8,3],p [b9,hG,cO,x,B,bp,h,r,d,bj,e,g,l,dC,bZ,cW,b,J] [fC,-1889755631,ee,hY,cc,dJ,i0,eZ,300,eJ,f2,iz,cI,dv,dI,d9,i8,3],p [b9,cO,x,B,bp,h,r,d,bj,e,g,l,dC,bZ,oS,oT,b,J] [fC,ee,hY,cc,dJ,i0,eZ,300,eJ,f2,iz,cI,dv,dI,1815450249,fW,i8,3],p [bg,t1,y,B,bm,bp,U,d,bZ,f,eV,qL,d0,b,dM,bH,eK,J] [bC,135344482,1533687682,bC,167977209,dj,1873376486,bE,dz,dy,159643015,dA,d9,2321963227,516517468,428808104,941464755,1],p [bg,y,B,bm,bp,U,d,bQ,cC,bZ,f,t2,d0,b,dM,bH,eK,J] [bC,1398343200,bC,303321691,dj,1738032004,bE,135344482,dA,dz,dy,142431979,d9,2186618745,651861950,293463622,941464755,1],p [bg,y,B,bm,bp,h,d,bQ,dC,bZ,f,f8,d0,b,dM,bH,eK,J] [bC,1398343200,bC,303321691,dj,1738032004,bE,135344482,dA,dz,dy,142431979,d9,o0,651861950,293463622,941464755,1],p [x,y,h,d,V,g,c,l,bQ,fJ,qM,f,bw,dl,b,t4,bH,J] [lQ,f1,jS,A,bt,f6,bs,eo,2755393822,bq,bu,cV,57915254,gG,o8,gG,cG,2],p [x,y,h,d,g,c,l,bQ,e8,iP,qN,f,bw,dl,b,t7,bH,J] [lQ,f1,jS,A,f6,bs,eo,2755393822,bq,bt,bu,cV,57915254,gG,o8,gG,cG,2],p [bG,x,y,h,d,g,c,l,e8,iP,f,bw,iQ,dl,b,qO,bH,J] [1107340318,lQ,f1,jS,A,f6,bs,eo,bq,bt,cV,57915254,bu,gG,o8,gG,cG,2],p [eU,w,x,y,B,oV,cd,U,r,d,V,e,c,l,bQ,bZ,th,J] [2501861901,-5312039625,2258940385,12008429915,ct,9177894495,3785490005,7138399949,hi,bY,eD,27335592459,hf,fz,7302058296,eC,el,6],p [hJ,w,tl,cd,bp,h,U,r,d,c,l,bQ,fJ,cB,tn,bx,be,J] [260323979,-1214452350,8535059180,1214452350,cf,1749091440,634557736,d5,M,ck,fw,214224064,cl,cn,6696412290,2060263024,dK,4],p [hJ,w,r0,x,bp,U,d,e,c,l,fK,bQ,fb,fJ,cB,q0,bH,J] [366673849,-2627699760,5481959940,2202300280,cf,407953316,M,1891128696,ck,fw,d5,3040718884,2627699760,cl,cn,1550296380,dK,4],p [hJ,bG,w,qZ,tu,bp,h,d,g,c,l,fJ,cB,bD,b,bx,bH,J] [831634903,5258659792,414649260,9418951260,5276899960,hu,13605740648,800,11378569140,hn,139895868,hq,hw,cV,lS,13836144848,5276899960,8],p [tv,w,x,B,cd,h,U,r,d,V,e,g,c,l,bQ,e9,bf,J] [fC,jm,ln,cc,eJ,lV,oC,eZ,300,dJ,f2,o6,fW,cI,1815450249,dI,dv,3],p [fL,w,x,y,B,bp,U,r,d,e,b5,c,l,bQ,cQ,e8,tw,J] [3612333571,-20284035330,9999884710,3572050770,20284035330,oL,2822496854,663438816,1600,36183335244,48639709030,og,445651440,31709348116,91792192,oy,18355788990,16],p [fL,bG,w,y,bp,h,r,d,g,c,l,cQ,e8,q3,b,q4,be,J] [-86725549,1768122509,oj,1729518106,dj,2932656575,dy,bE,1618699039,d9,bC,dA,dz,1977727160,o0,oj,cc,1],p [fL,w,x,y,bp,h,r,d,g,c,l,q5,bQ,cQ,e8,b,be,J] [111047167,-579410121,395545432,147336378,dj,559383983,dy,bE,1223153607,d9,bC,oe,605150083,dA,dz,53041309,cc,1],p [fL,w,bg,x,t,bp,U,r,d,e,c,bQ,cQ,e8,r3,be,z,J] [1021942171,-3008463465,bC,2328748300,125335995,dj,1880161559,dy,bE,4674494409,d9,5463256771,dA,dz,3036316680,cc,4674290160,1],p [fL,w,x,bm,bp,h,d,g,c,l,fK,bQ,fb,cQ,e8,b,bH,J] [111047167,-579410121,395545432,147336378,dj,412047605,bE,1370489985,d9,bC,dy,605150083,oe,dA,dz,53041309,615938432,1],p [cJ,bG,w,b8,bg,q7,B,d,V,c,cK,cC,bD,tB,hL,b,bx,J] [-103371381243,569502516989,648114482259,226113642142,1734542517,737300532982,67992684174,32100,17239569183,11926013811,15366257160,1841580852,7206339498,15515116746,703807167334,143996343861,487182627852,321]]
@[reducible] def c22:List FQ.C:=[p [cJ,bG,w,b8,bg,q7,t,d,V,c,cK,cC,bD,hL,b,bx,be,J] [hW,3210913850,hl,913150484,eE,5042043792,422209267,A,bt,bs,bq,bu,dx,3792766736,bL,3036826945,i3,2],p [cJ,bG,w,bg,fM,y,d,V,e,c,cK,cC,bD,b,tH,be,rc,J] [142631473691,534679657414,154944786430,66189849470,1950926477780,711363720340,40600,21804564138,9179369304,15083992546,19435203760,2329226872,17750987392,182126216846,54169189612,132379698940,72632431572,406],p [cJ,bG,w,bg,y,d,V,e,c,cK,cC,dn,cX,bD,b,q9,be,J] [-30357563857,114215070944,1109090256,lE,110384772380,1600,oL,82712482684,og,oy,91792192,35778758420,25784541972,d5,7177387856,107007098244,10553799920,16],p [cJ,bG,w,bg,fM,y,d,V,e,c,cK,cC,dn,bD,b,be,rc,J] [49308224207,228799532840,43529986068,30261209748,634279747548,502713801452,25600,13748690688,59957166316,9511088896,12254709760,1468675072,108338379224,2653755264,114838205696,168860798720,25784541972,256],p [cJ,bG,w,tI,y,d,V,e,c,cK,cC,dn,cX,bD,b,q9,be,J] [-36163242379,131562158576,829298520,lE,124094567444,1600,oL,96422277748,og,oy,91792192,40815009668,30261209748,d5,7177387856,132468146220,10553799920,16],p [cJ,bG,w,bg,rh,y,d,V,e,c,cK,cC,cX,bD,b,q9,bH,J] [-23174621773,99765089576,1663635384,419687604,35778758420,76130262520,2400,1288939752,34621827976,891664584,1148879040,137688288,20787433748,hi,10766081784,71063751316,15830699880,24],p [cJ,bG,w,bg,rh,fM,bm,h,d,V,c,fN,cK,cC,bD,tX,b,J] [234139201,1384612882,h6,eE,4128893308,lA,gl,2317242185,A,bt,bs,2139811222,bq,bu,dx,2879616252,bL,2],p [cJ,bG,w,bg,fM,bm,h,d,V,g,c,fN,cK,cC,tY,bD,b,J] [234139201,1384612882,h6,eE,lA,gl,2317242185,A,bt,4128893308,bs,2139811222,bq,bu,1249277056,dx,bL,2],p [cJ,bG,w,q7,t,d,V,c,cK,cC,f,fO,cR,hL,b,i,bI,J] [-3163882736,22760364086,7504490930,39396744830,5695248244,1400,751881522,520137674,670179440,80318168,5342923670,5554765880,194972505,30296391550,6280214374,4762414706,3240809840,14],p [cJ,bG,w,y,h,d,V,g,c,cK,cC,dn,f,cR,b,i,q4,J] [cS,5764502218,2328580950,gl,4695478120,A,bt,4351526678,bs,bq,bu,5069582920,cc,bC,bL,dk,hc,2],p [cJ,bG,w,y,dN,d,V,c,cK,cC,dn,f,w3,b,i,bx,w4,J] [-38746016678,238820735908,102246593025,65555352010,68877560385,6200,3329761026,2303466842,2967937520,355694744,49462533325,23661519110,3336903264,27812377942,21090693698,41674770562,4946907198,62],p [cJ,bG,w,w6,y,dN,h,d,V,c,q5,cK,cC,dn,f,b,i,J] [-346902196,3835091958,810205661,fw,os,1618699039,11730626300,M,cf,ck,808493378,cl,cn,3054811523,ct,cu,cG,4],p [cJ,bG,w,y,dN,h,d,V,c,cK,cC,dn,f,fO,w7,b,i,J] [eY,7428906836,2607113100,7043786963,2175763339,9768099857,M,cf,ck,cl,cn,3989019440,ct,988414061,eo,cu,cG,4],p [cJ,w,fM,h,d,V,c,fc,bQ,cK,cC,f,r3,eb,b,i,bx,J] [1635814836,-2072859510,11967058320,11130256304,bY,eD,hf,802009330,823698066,eC,el,2289824430,1237263060,cI,il,2041034874,14087573926,6],p [cJ,bG,w,b8,y,d,V,e,g,c,cK,cC,f,dp,dq,b,i,J] [-1095773097,5805427607,oF,lK,ow,300,dJ,ls,o1,fW,dI,dv,jF,jT,cI,jO,jt,3],p [bG,w,b8,bg,y,B,bp,d,bj,c,bZ,fd,f8,bD,hL,b,bI,J] [75683713350,221007833621,114837135151,2937813228,170614597948,36938299720,9022578264,16800,98210719800,6241652088,8042153280,963818016,37860787608,1741526892,186110302371,75362572488,20751536035,168],p [bG,w,b8,bg,y,bp,h,d,g,c,bZ,fd,dn,f8,bD,b,be,J] [3210913850,hl,913150484,eE,gl,bt,3036826945,A,1583007580,bs,bq,bu,1249277056,450723662,dx,bL,i3,2],p [bG,w,bg,y,bp,d,e,c,bZ,fd,dn,cX,f8,bD,b,wa,bH,J] [114215070944,1109090256,lE,110384772380,oL,1600,82712482684,og,oy,91792192,35778758420,25784541972,30357563857,d5,7177387856,107007098244,10553799920,16],p [wb,bG,w,bg,wc,bm,bp,h,d,g,c,fN,fb,bZ,fd,bD,b,J] [390298833,135335826,-486002246,eE,3364089980,gl,bt,2317242185,A,2879616252,bs,2139811222,624638528,bq,bu,dx,bL,2],p [bG,w,y,bp,d,bj,e,c,bZ,fd,f,f8,cR,hL,b,i,bI,J] [2481999638,133659501,2050618583,cf,M,423404799,13226555755,ck,cl,cn,ct,903966496,eo,3431341357,cu,cG,4523502399,4],p [bG,w,y,bp,dN,h,d,g,c,bZ,fd,dn,f,f8,cR,b,i,J] [3714453418,1303556550,gl,bt,1025024400,4695478120,A,251429078,bs,bq,bu,1994509720,cc,iD,bC,bL,dk,2],p [bG,b8,y,bp,h,d,c,fc,bZ,fd,f,cX,f8,eb,b,i,bI,J] [14308681628,557064300,7045356499,f4,7643224801,bn,f3,2739754827,eG,eI,4579648860,2473224230,2711899488,fz,hA,lU,4947750350,12],p [bG,w,b8,y,bp,d,e,g,c,bZ,fd,f,f8,dp,dq,b,i,J] [5805427607,oF,lK,ow,dJ,300,ls,o1,fW,dI,dv,jF,1095773097,jT,cI,jO,jt,3],p [bG,w,b8,bg,y,B,bp,h,d,g,c,dC,bZ,iY,bD,b,bI,J] [7134187438,7524882014,2809399386,104921901,4620358894,i3,eD,2034506103,bY,6827889248,hf,el,eC,1352170986,62197389,il,1109381188,6]]
@[reducible] def c23:List FQ.C:=[p [bG,w,y,bp,dN,d,e,g,c,dC,bZ,f,iY,cR,b,i,bI,J] [7154340814,1916159930,279693716,eD,1080563480,bY,5858662840,6862682714,hf,el,eC,2289824430,1355949744,cI,il,2041034874,3989019440,6],p [bG,b8,y,bp,h,d,c,fc,dC,bZ,f,cX,iY,eb,b,i,bI,J] [14308681628,557064300,7045356499,f4,7643224801,bn,f3,2739754827,eI,eG,4579648860,2473224230,2711899488,fz,hA,lU,4947750350,12],p [bG,w,b8,y,bp,d,e,g,c,dC,bZ,f,iY,dp,dq,b,i,J] [5805427607,oF,lK,ow,dJ,300,ls,o1,fW,dv,dI,jF,1095773097,jT,cI,jO,jt,3],p [gQ,w,bP,x,B,cd,bp,h,U,r,d,e,g,l,e9,bf,wd,J] [-1926908322,jm,jl,ln,cc,eJ,dJ,lV,oC,eZ,300,f2,o6,cI,dI,dv,fC,3],p [wf,gQ,w,bP,x,B,cd,h,U,r,d,V,e,g,l,e9,bf,J] [fC,-1926908322,jm,jl,ln,cc,eJ,lV,oC,eZ,300,dJ,f2,o6,cI,dI,dv,3],p [gQ,w,bP,b8,bg,y,B,bp,h,d,g,e9,bf,iZ,bD,b,bI,J] [6911271292,7524882014,-222916146,2809399386,104921901,4620358894,i3,eD,2034506103,bY,6827889248,eC,el,1352170986,62197389,il,1109381188,6],p [gQ,w,bP,y,bp,dN,d,e,g,e9,bf,iZ,f,cR,b,i,bI,J] [6931424668,1916159930,-222916146,279693716,eD,1080563480,bY,5858662840,6862682714,eC,el,1355949744,2289824430,cI,il,2041034874,3989019440,6],p [gQ,bP,b8,y,bp,h,d,fc,e9,bf,iZ,f,cX,eb,b,i,bI,J] [13862849336,-445832292,557064300,7045356499,f4,7643224801,bn,2739754827,eG,eI,2711899488,4579648860,2473224230,fz,hA,lU,4947750350,12],p [gQ,w,bP,b8,y,bp,d,e,g,e9,bf,iZ,f,dp,dq,b,i,J] [5693969534,oF,jl,lK,ow,dJ,300,ls,o1,dI,dv,1095773097,jF,jT,cI,jO,jt,3],p [hG,w,x,B,cd,bp,h,U,r,d,e,g,l,e9,bf,cW,wg,J] [-1889755631,jm,ln,cc,eJ,dJ,lV,oC,eZ,300,f2,o6,cI,dI,dv,d9,fC,3],p [hG,w,b8,x,B,cd,h,r,d,V,g,l,e9,bf,cW,b,bI,J] [-226001918,-650695880,524505087,343045067,ct,697661521,2391969211,hi,bY,eD,9445106518,fz,eC,el,bs,953152337,1171933166,6],p [hG,w,b8,bg,y,B,bp,r,d,bj,g,e9,bf,wh,cW,b,bI,J] [15161374935,16486442395,7229611380,584917515,17839686716,5342923670,1127822283,870763446,2100,444385590,18755131864,1005269160,120477252,2991071559,260068837,9420321561,3284317460,21],p [w,b8,x,B,cd,bp,h,r,d,g,l,e9,bf,oS,oT,b,bI,J] [-650695880,524505087,343045067,ct,697661521,eD,2391969211,hi,bY,9445106518,fz,eC,el,77391154,hf,953152337,1171933166,6],p [bg,dP,er,t,B,b7,d,bS,qe,f,fh,cj,cD,j1,b,i,z,D] [dt,d2,da,6828080464,dt,d7,M,6918806356,ii,jR,3671945676,4527790536,dh,1805931704,du,1253924930,7194008232,4],p [bT,bg,dP,er,gR,t,B,bm,b7,d,b5,c,wF,fh,b,i,z,D] [4495540168,f0,hd,h7,ii,6732152722,f0,6998365399,gr,800,810670944,lp,lW,oA,it,269110352,6596507673,8],p [cL,bP,bg,dP,er,gR,t,B,bm,b7,d,f,fh,cj,b,i,z,D] [-4234455720,-221990736,f0,hd,h7,ii,10986155298,f0,2744362823,gr,800,1721665816,oA,lW,it,1990776168,10850510249,8],p [gS,bg,dP,er,gR,t,B,bm,b7,d,cW,f,fh,cj,b,i,z,D] [-4160458808,f0,hd,h7,ii,10986155298,f0,2744362823,gr,800,73996912,1721665816,oA,lW,it,1990776168,10850510249,8],p [bg,dP,er,gR,t,B,bm,b7,d,f,j2,j3,fh,cj,b,i,z,D] [f0,hd,h7,ii,10986155298,f0,2744362823,gr,800,1721665816,4012464984,lp,oA,lW,it,1990776168,10850510249,8],p [bg,dP,er,wG,t,b7,d,bj,l,bS,fh,cj,cD,b,bx,cZ,z,D] [821531569,939951504,629652492,cz,41276426731,1998167076,3600,1228715559,102675613,27977913900,8019432604,23604443172,998958312,15321931164,21181941425,27704937428,48269617173,36],p [dP,er,cO,x,B,b7,h,r,d,bj,e,l,bS,gH,cD,b,z,D] [e7,e4,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,lf,478521513,gD,gZ,ht,30],p [dP,cO,x,B,b7,h,r,d,bj,e,l,bS,co,gH,cD,b,z,D] [e7,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,lf,e4,1003231923,gD,gZ,ht,30],p [bb,cO,x,B,b7,h,r,d,bj,e,l,bS,dE,co,cD,b,z,D] [fD,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,lf,e7,e4,gD,gZ,ht,30],p [bb,bP,cO,x,B,b7,h,r,d,bj,e,l,dE,co,fi,b,z,D] [fD,qJ,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,e7,e4,lf,gZ,ht,30],p [bb,gS,cO,x,B,b7,h,r,d,bj,e,l,dE,co,cW,b,z,D] [fD,-19209267726,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,e7,e4,io,gZ,ht,30]]
@[reducible] def c24:List FQ.C:=[p [bb,cO,x,B,b7,h,r,d,bj,e,l,dE,co,j2,j3,b,z,D] [fD,hb,h2,gB,dS,h4,ec,dZ,hF,hk,dB,e7,e4,18654290886,gD,gZ,ht,30],p [bg,j4,y,B,bm,b7,U,r,d,co,eQ,rm,cD,b,dM,z,eK,D] [ca,292542058,1997241706,ca,jR,bi,2683069580,cz,A,bh,436405381,bk,bv,3534287978,1068387358,4398737912,ld,2],p [bg,j4,t,B,bm,b7,h,r,d,fj,co,wO,cD,b,dM,z,eK,D] [ca,292542058,1997241706,ca,jR,bi,2683069580,cz,A,bk,bh,279746797,bv,bF,1068387358,2401496206,ld,2],p [bg,j4,t,B,bm,b7,U,r,d,dE,co,gT,cD,b,dM,z,eK,D] [ca,292542058,1997241706,ca,jR,bi,2683069580,cz,A,bk,bh,279746797,bv,3534287978,1068387358,2401496206,ld,2],p [x,y,bm,h,d,V,c,l,bS,fk,rn,f,bw,dl,b,wQ,z,D] [gj,494319058,ez,109642616,A,bi,bv,ca,2821955682,bh,bk,cz,hy,db,gu,db,3244226432,2],p [x,y,bm,h,d,c,l,bS,fP,j5,ro,f,bw,dl,b,wT,z,D] [gj,494319058,ez,109642616,A,bv,ca,2821955682,bh,bi,bk,cz,hy,db,gu,db,3244226432,2],p [bT,x,y,bm,h,d,c,l,fP,j5,f,bw,eR,dl,b,qg,z,D] [1123885042,gj,494319058,ez,109642616,A,bv,ca,bh,bi,cz,hy,bk,db,gu,db,3244226432,2],p [bT,qh,t,eO,d,c,l,fN,fb,gU,fQ,eR,bD,b,bx,cZ,z,D] [2247770084,1801386400,338610988,2354443732,M,dh,gz,4367006986,203591995,d7,da,d2,e3,du,6601207696,4774190976,2941779021,4],p [bT,gV,x,t,r,d,c,l,bw,gU,fQ,eR,dl,b,qg,be,z,D] [1123885042,1531174876,gj,384676442,cz,A,bv,ca,hy,bi,bh,bk,db,gu,db,cP,lB,2],p [eP,w,x,B,oV,cd,U,d,V,e,c,l,bS,co,x6,f,z,D] [760529915,-3641164430,309479122,ez,449538892,2219632170,2195088268,bY,d8,1128249402,ed,g3,3910673734,d3,cT,hh,6030089952,6],p [gW,bT,w,rv,b7,h,r,d,c,l,fk,cw,b,q4,bx,be,z,D] [-168008577,3454972078,h1,hr,bi,2417770284,cz,A,bv,ca,bh,bk,bF,h1,3469909342,cP,lB,2],p [gW,w,x,b7,h,r,d,c,l,bS,q5,fk,cw,b,bx,be,z,D] [1117703561,qI,hr,555046410,4257865636,407183990,1000,io,eh,6218096962,5918761086,174903470,261097640,340599098,1687575142,gB,13749536870,10],p [gW,bT,rw,gV,w,xk,b7,h,r,d,c,l,fk,cw,b,be,z,D] [-168008577,3454972078,h1,3469909342,h1,hr,bi,2417770284,cz,A,bv,ca,bh,bk,bF,cP,lB,2],p [gW,w,x,bm,b7,h,d,c,l,bS,fK,fb,fk,cw,b,bH,z,D] [1117703561,qI,hr,1687575142,555046410,4257865636,1000,io,eh,6218096962,407183990,5918761086,174903470,261097640,340599098,6234454138,13749536870,10],p [xl,w,x,B,cd,h,U,d,V,e,c,l,bS,cq,b6,f,z,D] [fD,jn,jC,ou,jy,lM,oO,dZ,dS,lk,gD,dB,18654290886,e4,e7,ec,lI,30],p [qk,w,B,cd,b7,U,r,d,bj,c,l,bS,dO,fP,xn,be,z,D] [962460033,-5144791974,803682640,3268988682,gr,3133103772,325747192,800,1072120652,lp,223476440,5794043780,hd,h7,682971842,3926575504,8413612656,8],p [qk,bT,w,x,bm,cd,b7,h,r,d,c,l,dO,fP,xo,be,z,D] [168173325,859658408,-694055838,314325120,2906294852,694055838,d7,2818778652,i9,M,dh,dt,d2,da,2789080994,262516860,2016677916,4],p [qk,w,x,bm,b7,h,d,c,l,bS,fK,fb,dO,fP,b,bH,z,D] [1117703561,qI,hr,1687575142,555046410,4257865636,1000,io,eh,6218096962,407183990,5918761086,261097640,174903470,340599098,6234454138,13749536870,10],p [fR,bT,w,b8,bg,B,d,V,bj,c,fS,fj,bD,xp,b,bx,z,D] [-25555002459,134288658282,159472204938,57121817058,348285618,17259512932,7800,4329361998,4135067282,2164409676,1364247066,2036561592,1830609672,4146403566,33197517522,118066951406,40623236550,78],p [fR,bT,w,b8,bg,t,B,d,V,e,c,fS,fj,xq,b,z,bI,D] [-839240391,4321741970,3932980126,1728968352,g3,4704359822,ez,bY,d8,2015917608,ed,d3,cT,hh,dV,6353146440,1574938388,6],p [fR,bT,w,t,dN,d,V,e,c,fS,fj,f,fO,cR,b,i,xr,D] [-13507091421,71883614130,34255979502,67027989002,11418701834,bY,d8,66452472954,ed,d3,cT,ga,9834211978,1300306569,dV,g8,2433005808,6],p [fR,bT,w,xs,B,r,d,V,b5,c,fS,fj,fO,cR,b,z,bI,D] [-42152545717,213453677550,-17462458366,11342543270,240579033846,17997532358,44200,24533051322,371583407362,12264988164,7730733374,11540515688,218093925280,502265020,188119265958,171541679094,77044251364,442],p [fR,bT,w,b8,d,V,bj,c,fc,fS,fj,f,eb,b,i,bx,z,D] [-1342062381,iJ,8524850454,3354474196,bY,d8,700535484,ed,1488859533,d3,cT,ga,hB,dV,g8,13574660859,12713973125,6],p [fR,bT,w,b8,y,d,V,e,c,fS,fj,f,dp,dq,b,i,z,D] [-726699677,iv,gv,g7,o4,A,bi,g2,bv,bh,bk,bW,d1,ca,bF,cb,gb,2]]
@[reducible] def c25:List FQ.C:=[p [fR,bT,w,b8,t,y,d,V,e,c,fS,fj,f,dp,dq,b,i,D] [-726699677,iv,gv,g7,gb,2607163142,A,bi,g2,bv,bh,bk,bW,d1,ca,bF,cb,2],p [bT,w,b8,bg,t,B,bm,b7,d,c,co,hO,gT,bD,b,z,bI,D] [41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,629652492,939951504,7967167074,366465591,15321931164,31766570491,9449154518,36],p [bT,w,t,b7,d,e,c,co,hO,f,gT,fO,cR,b,i,z,bI,D] [iJ,1815902062,lq,d8,bY,9065359688,ed,d3,cT,ga,i4,977865412,hB,dV,g8,6293991298,4055009680,6],p [bT,w,b8,y,b7,d,c,co,hO,f,cX,gT,eb,b,i,z,bI,D] [iJ,817278678,551771776,lq,d8,bY,ed,d3,cT,ga,1051083468,i4,hB,dV,g8,11225113592,2452154436,6],p [bT,w,b8,t,y,b7,d,e,c,co,hO,f,gT,dp,dq,b,i,D] [iv,gv,g7,gb,2607163142,bi,A,g2,bv,bh,bk,bW,iK,d1,ca,bF,cb,2],p [bT,w,b8,y,b7,d,e,c,co,hO,f,gT,dp,dq,b,i,z,D] [iv,gv,g7,o4,bi,A,g2,bv,bh,bk,bW,iK,d1,ca,bF,cb,gb,2],p [bT,w,b8,bg,t,B,bm,b7,d,c,dE,co,j9,bD,b,z,bI,D] [41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,939951504,629652492,7967167074,366465591,15321931164,31766570491,9449154518,36],p [bT,w,t,b7,d,e,c,dE,co,f,j9,fO,cR,b,i,z,bI,D] [iJ,1815902062,lq,d8,bY,9065359688,ed,cT,d3,ga,i4,977865412,hB,dV,g8,6293991298,4055009680,6],p [bT,w,b8,y,b7,d,c,dE,co,f,cX,j9,eb,b,i,z,bI,D] [iJ,817278678,551771776,lq,d8,bY,ed,cT,d3,ga,1051083468,i4,hB,dV,g8,11225113592,2452154436,6],p [bT,w,b8,y,b7,d,e,c,dE,co,f,j9,dp,dq,b,i,z,D] [iv,gv,g7,o4,bi,A,g2,bv,bk,bh,bW,iK,d1,ca,bF,cb,gb,2],p [cL,w,bP,x,B,cd,b7,h,U,d,e,l,cq,b6,f,xu,z,D] [-19486756146,jn,qJ,jC,ou,jy,dS,lM,oO,dZ,lk,dB,e4,e7,ec,fD,lI,30],p [xv,cL,w,bP,x,B,cd,h,U,d,V,e,l,cq,b6,f,z,D] [fD,-19486756146,jn,qJ,jC,ou,jy,lM,oO,dZ,dS,lk,dB,e4,e7,ec,lI,30],p [cL,w,bP,b8,bg,b7,d,cq,b6,dG,eS,bD,ry,eN,bx,be,xx,D] [1853337590272,1892765939232,-22532059704,591489888885,16955269827,45069768492,81200,14202161764,21201128368,304804027416,406676232382,20268200550,48009462212,345594669588,1408783192852,536605696460,14540611717,812],p [cL,w,bP,b8,ja,b7,d,cq,b6,dG,eS,bD,ry,b,bx,be,z,D] [13357924510,13553070354,hV,4238344568,2583428988,d8,bY,d3,cT,2180099031,3077144268,g3,426118926,5137084182,jv,3929382120,96196636,6],p [cL,w,bP,b8,b7,h,d,cq,b6,dG,eS,bD,xy,eN,bx,be,z,D] [13357924510,13553070354,hV,4238344568,d8,5137084182,bY,d3,cT,2180099031,3077144268,g3,426118926,dV,jv,3929382120,96196636,6],p [cL,w,bP,b8,bg,b7,d,cq,b6,dG,eS,xz,bD,eN,bx,be,z,D] [275742881722,227777421654,-5827256820,72998158544,5137084182,11655974610,21000,3672972870,5483050440,35206792629,148796722836,5634174318,729172368,89377931790,364340480910,147802542564,58162446868,210],p [cL,w,bP,b8,ja,xA,b7,d,cq,b6,dG,eS,bD,b,bx,be,z,D] [16773074080,14322572928,-332986104,4570598981,6658274217,213059463,e6,bn,dU,e0,2229603432,8284883166,122155197,11765584605,20819456052,8284883166,3033186112,12],p [cL,w,bP,b8,bg,rB,rC,b7,d,cq,b6,eS,eN,bx,be,z,xE,D] [14653324205,6970307757,-471730314,2092145963,693869868,11263250562,692212783,943578897,1700,297335899,443865988,12079710040,7235356383,29494229407,13467449776,8508486808,218982433,17],p [cL,w,bP,b8,bg,ja,rB,b7,d,cq,b6,eS,bD,b,bx,be,z,D] [3893234260,2085465684,-110995368,603617956,gz,2777555401,3540963144,d7,M,da,d2,2619588080,e3,4479992197,6939818684,2761627722,2001996896,4],p [cL,w,bP,b8,bg,xF,rC,b7,d,cq,b6,dG,eS,b,bx,be,z,D] [6371066954,4569967782,hV,1493507671,89444769,78162561,hh,d8,bY,d3,cT,682915269,4574328030,dV,jv,hx,2092441652,6],p [cL,w,bP,bg,t,y,b7,d,cq,b6,dG,dn,cX,bD,b,bx,bH,D] [34837259788,1373059080,-554976840,355099105,789661939,3027376776,jE,d6,lR,o7,4426203930,18449757412,5351817012,203591995,oJ,30882054705,13808138610,20],p [cL,w,bP,b8,b7,d,cq,b6,dG,eS,f,cR,b,i,xG,bx,bI,D] [3870495448,2126348647,hX,362647301,bi,A,bh,bk,iC,2387260073,bW,bA,bF,cb,f5,2843601058,156577071,2],p [cL,w,bP,t,b7,dN,d,e,cq,b6,dG,f,cR,b,i,z,xH,D] [23905707026,11418659834,hX,15786521682,bi,7084304604,A,12316612340,bh,bk,4502363807,bW,433435523,bF,cb,9834211978,811001936,2],p [cL,w,bP,xI,xJ,t,b7,d,cq,b6,dG,f,fO,b,i,bx,z,D] [2367437398,-418862338,hV,4334355230,g3,577674932,d8,bY,d3,cT,504025731,ga,hr,dV,g8,5916560202,418736338,6]]
@[reducible] def c26:List FQ.C:=[p [cL,rw,gV,w,bP,t,b7,r,d,cq,b6,dG,cR,b,be,z,bI,D] [6836966198,977865412,-11021090512,1815902062,hV,1299318170,d8,hh,bY,d3,cT,i4,hB,dV,hx,8249722122,5032875092,6],p [cL,w,bP,b8,xL,b7,h,d,bj,cq,b6,f,eb,eN,i,bx,z,D] [1086044394,1052200310,hX,521685896,1789416508,bi,1648061884,A,233511828,bh,bk,bW,bA,bF,cb,4028600442,3345603678,2],p [cL,w,bP,b8,y,b7,d,e,cq,b6,dG,f,dp,dq,b,i,z,D] [3768831666,gv,hX,g7,o4,bi,A,g2,bh,bk,iK,bW,d1,ca,bF,cb,gb,2],p [cL,w,bP,b8,t,y,b7,d,e,cq,b6,dG,f,dp,dq,b,i,D] [3768831666,gv,hX,g7,gb,2607163142,bi,A,g2,bh,bk,iK,bW,d1,ca,bF,cb,2],p [gS,w,x,B,cd,b7,h,U,d,e,l,cq,b6,cW,f,xO,z,D] [-19209267726,jn,jC,ou,jy,dS,lM,oO,dZ,lk,dB,e4,e7,io,ec,fD,lI,30],p [xP,gS,w,b8,x,B,cd,h,U,d,V,l,cq,b6,cW,f,z,D] [7433984877,-42830345144,-38934195246,1022467937,2021375361,17058387120,24943211937,8779214910,21263936907,7200,3996334152,2011287960,1259304984,1879903008,oo,2931724728,73030985590,72],p [gS,w,b8,bg,t,B,b7,r,d,bj,cq,b6,xQ,cW,b,z,bI,D] [29475226214,31888443290,14281569668,1173251310,35109309958,11090840992,2331194922,1710172758,4200,1038676032,734594574,1096610088,5874682737,388483788,17875586358,42293233876,6666986308,42],p [w,b8,x,B,cd,b7,h,d,l,cq,b6,f,j2,j3,b,z,bI,D] [-3066085246,1992819285,673791787,5686129040,3358414061,1332111384,10014383939,2400,670429320,419768328,626634336,977241576,616827128,oo,2824000867,27647655142,4955989918,24],p [bg,jc,rH,t,y,B,bJ,h,r,d,b5,l,bR,cj,dd,b,cZ,b2] [3,bO,bN,1421235410,5412837331,3,bM,6144954036,cU,M,276707229,110156081,3389008428,2568087060,bK,cm,2844794292,4],p [jc,rH,cO,x,y,B,bJ,h,r,d,e,b5,l,bR,gH,dd,b,b2] [e2,e1,fU,iM,im,fU,dR,34167649172,fG,d6,36473580728,18806731056,dL,jJ,572844957,ef,ij,20],p [jc,cO,x,B,bJ,h,r,d,bj,e,g,l,bR,cr,gH,dd,b,b2] [e2,fU,iM,gq,dR,ot,fG,d6,gw,gg,im,dL,jJ,e1,887632577,ef,ij,20],p [bc,cO,x,B,bJ,h,r,d,bj,e,g,l,bR,dH,cr,dd,b,b2] [eA,fU,iM,gq,dR,ot,fG,d6,gw,gg,im,dL,jJ,e2,e1,ef,ij,20],p [bc,bP,cO,x,B,bJ,h,r,d,bj,e,g,l,dH,cr,gX,b,b2] [eA,qC,fU,iM,gq,dR,ot,fG,d6,gw,gg,im,dL,e2,e1,jJ,ij,20],p [bc,hQ,cO,x,B,bJ,h,r,d,bj,e,g,l,dH,cr,cW,b,b2] [6268245531,-35263000612,31647166416,24773026752,12840435360,3799291380,21310387596,2375557440,6000,18806731056,9421451208,81192559920,fy,1201782600,944362860,ef,7467524988,60],p [bc,cO,x,B,bJ,h,r,d,bj,e,g,l,dH,cr,rI,qn,b,b2] [eA,fU,iM,gq,dR,ot,fG,d6,gw,gg,im,dL,e2,e1,10538435644,ef,ij,20],p [bg,qo,y,B,bm,bJ,h,d,cr,f,qm,rJ,dd,b,dM,bH,eK,b2] [cs,380297044,5903290456,cs,820626204,bM,7212214592,M,bN,cU,868553211,bO,bK,cm,1747165692,1100251624,4166667264,4],p [bg,qo,y,B,bm,bJ,h,d,de,cr,f,y2,dd,b,dM,bH,eK,b2] [cs,380297044,5903290456,cs,820626204,bM,7212214592,M,bO,bN,cU,628196691,bK,cm,1747165692,1100251624,4166667264,4],p [bg,qo,y,B,bm,bJ,U,d,dH,cr,f,hR,dd,b,dM,bH,eK,b2] [cs,380297044,5903290456,cs,820626204,bM,7212214592,M,bO,bN,cU,628196691,bK,9361584708,1747165692,1100251624,4166667264,4],p [x,y,h,d,V,g,c,l,bR,hS,rK,f,bw,dl,b,y4,bH,b2] [hs,jX,jD,A,fY,jH,g4,cH,2460384294,gh,go,gA,eH,hC,iI,hC,d4,2],p [x,y,h,d,g,c,l,bR,ew,jd,rL,f,bw,dl,b,y6,bH,b2] [hs,jX,jD,A,jH,g4,cH,2460384294,gh,fY,go,gA,eH,hC,iI,hC,d4,2],p [x,y,h,d,g,c,l,bR,ew,jd,f,bw,je,dl,b,y8,bH,b2] [hs,jX,jD,A,jH,g4,cH,2460384294,gh,fY,gA,eH,go,hC,iI,hC,d4,2],p [jb,w,x,y,B,oV,cd,U,r,d,V,e,c,l,bR,cr,yg,b2] [4919331523,-9995115700,4858941556,23665540612,eg,18328412084,7427028628,13264888464,eF,bn,ch,54875290188,cx,ei,13654426220,ce,cg,12],p [qs,w,yj,x,B,cd,bJ,U,d,e,c,l,bR,hS,fl,f,yk,b2] [4180321147,-21504542820,59272302248,952059128,6754038240,14750504580,2279574828,11108737244,3600,8057638376,3282924312,991404756,24001670100,566617716,721069560,1425334464,63466040532,36],p [yq,w,x,B,cd,h,U,r,d,V,e,g,c,l,bR,fm,bz,b2] [eA,qA,lh,gq,gw,3323727176,3779735356,fG,d6,dR,gg,33333096992,ef,dL,10538435644,e1,e2,20]]
@[reducible] def c27:List FQ.C:=[p [gY,w,yu,cd,bJ,h,U,r,d,c,l,bR,cE,ew,rN,bx,be,b2] [303314041,-1422397128,7980924400,1422397128,bM,1183544344,695424140,cU,M,bK,cs,732859196,bO,bN,6835234456,1144484232,eg,4],p [gY,w,r0,x,bJ,U,d,e,c,l,fK,fb,bR,cE,ew,qv,bH,b2] [253458292,-1822174259,4059627996,1718283214,189964569,106255627,300,1747578298,273577026,82617063,hZ,1822174259,2060397223,60089130,47218143,1199079691,1926065304,3],p [gY,bU,w,rO,yE,bJ,h,d,g,c,l,cE,ew,bD,b,bx,bH,b2] [451786381,2507861300,197963120,5022388576,ie,bM,6624208692,M,5610800448,bK,gy,bO,bN,gn,cm,oq,ie,4],p [dr,bU,b8,B,d,V,bj,e,c,l,ds,de,bD,rP,b,z,bI,b2] [-2411432289,720377196,i5,ie,bn,ch,2633299516,44314162952,cx,211690380,ce,cg,hZ,18755493288,cy,519234948,15661055088,12],p [dr,bU,w,jh,y,h,d,V,c,ds,de,cX,bD,qw,b,be,yU,b2] [6091647675,24772029460,6557409560,84983557640,34170363720,119368390396,d6,dR,ef,e1,e2,274383760,1311481912,4454075168,jA,8633766576,760701492,20],p [dr,bU,w,y,d,V,e,c,ds,de,fT,cX,bD,qw,b,rQ,be,b2] [-2546118716,9524073351,137695105,8398060527,bE,gx,6689542341,gE,g1,g5,2546806402,2180174844,dX,gy,hz,8675029501,507758478,1],p [dr,bU,w,jh,y,h,d,V,g,c,ds,de,fT,bD,qw,b,be,b2] [179099839,803373975,137695105,2225844719,1708518186,4211331879,bE,gx,149017809,gE,g1,g5,366631558,dX,gy,hz,507758478,1],p [dr,bU,w,y,d,V,e,c,l,ds,de,fT,cX,bD,b,rQ,be,b2] [-17105389703,62644402488,iw,58787432476,800,o5,45119286988,ov,141126920,jK,l5,18751491636,14407169972,gA,lY,61991072708,4344321664,8],p [dr,bU,w,jh,y,h,d,V,g,c,ds,de,fT,bD,yV,b,be,b2] [179099839,803373975,137695105,2225844719,1708518186,4211331879,bE,gx,149017809,gE,g1,g5,366631558,dX,gy,hz,507758478,1],p [dr,bU,w,bg,jh,y,h,d,V,g,c,ds,de,fT,z2,b,be,b2] [96482776,583061807,dX,dX,1014127795,1708518186,2035749220,bE,gx,259173893,gE,g1,g5,586943726,gn,hz,562836520,1],p [dr,bU,w,b8,y,bm,d,V,c,l,fN,fb,ds,de,bD,rN,b,b2] [-1607621526,653329780,10440703392,6112986781,5090542959,8577602529,800,o5,ov,141126920,4233280865,8294183191,jK,l5,gA,12244044718,lY,8],p [dr,bU,w,bg,y,bm,d,V,g,c,fN,ds,de,qu,cX,bD,b,b2] [-4724688415,36439287644,1342632900,352817300,6809226020,27361137700,d6,dR,49148522988,ef,16500333540,e1,e2,15953756196,5798586636,197963120,jA,20],p [dr,bU,w,y,d,V,bj,e,c,ds,de,f,cR,rP,b,i,bI,b2] [dg,3065707148,476886044,2160544916,M,bM,73894376,13610591740,bK,bN,bO,di,cH,3252292412,cm,d4,4571029892,4],p [dr,bU,w,y,dN,d,V,c,ds,de,fT,f,cR,b,i,bx,z3,b2] [-76167855913,471275787296,202902900218,120361785000,139379464518,12400,7851868852,11307850408,1951683244,2483684040,91943292350,39805349616,6352343570,66630473596,34895864240,91494470064,9289848536,124],p [dr,bU,w,zb,y,dN,h,d,V,g,c,ds,de,fT,f,b,i,b2] [-407884523,4956729316,1422397128,cs,oq,1422397128,11557835484,M,bM,1146851656,bK,bN,bO,3990484200,di,cm,d4,4],p [dr,bU,w,b8,h,d,V,bj,c,fc,ds,de,f,eb,b,i,bx,b2] [-8627984487,47105118804,55345290984,20648219676,12601574548,3600,2279574828,1642344264,3282924312,16511886836,566617716,721069560,11556391824,495702378,19344331044,10131057360,87932589092,36],p [dr,bU,w,b8,y,d,V,e,g,c,ds,de,f,dp,dq,b,i,b2] [-4528336089,24514192988,32762056584,11836431340,28277839092,bn,ch,7775620860,17415413008,cx,ce,cg,em,hv,ei,cy,ek,12],p [bU,w,b8,bg,y,B,bJ,h,d,g,c,cr,ji,hR,bD,b,bI,b2] [15482070108,16452559576,5939713556,211690380,11334937112,ie,ch,5077240668,bn,11648868168,cx,ce,cg,2834813049,hZ,cy,1748780072,12],p [bU,w,y,bJ,dN,d,e,g,c,cr,ji,f,hR,cR,b,i,bI,b2] [l2,4682950544,198733052,ch,3030609284,bn,9417266740,13009169648,cx,ce,cg,em,lG,fx,cy,ek,7430187980,12],p [bU,b8,y,bJ,h,d,c,fc,cr,ji,f,cX,hR,eb,b,i,bI,b2] [l2,dL,9884829647,ch,7677950761,bn,cx,2026536367,ce,cg,em,2892255692,lG,fx,cy,ek,3987151868,12],p [bU,w,b8,y,bJ,d,e,g,c,cr,ji,f,hR,dp,dq,b,i,b2] [24514192988,32762056584,11836431340,28277839092,ch,bn,7775620860,17415413008,cx,ce,cg,em,4528336089,hv,ei,cy,ek,12],p [bU,w,b8,bg,y,B,bJ,h,d,g,c,dH,cr,jj,bD,b,bI,b2] [15482070108,16452559576,5939713556,211690380,11334937112,ie,ch,5077240668,bn,11648868168,cx,cg,ce,2834813049,hZ,cy,1748780072,12],p [bU,w,y,bJ,dN,d,e,g,c,dH,cr,f,jj,cR,b,i,bI,b2] [l2,4682950544,198733052,ch,3030609284,bn,9417266740,13009169648,cx,cg,ce,em,lG,fx,cy,ek,7430187980,12],p [bU,b8,y,bJ,h,d,c,fc,dH,cr,f,cX,jj,eb,b,i,bI,b2] [l2,dL,9884829647,ch,7677950761,bn,cx,2026536367,cg,ce,em,2892255692,lG,fx,cy,ek,3987151868,12]]
@[reducible] def c28:List FQ.C:=[p [bU,w,b8,y,bJ,d,e,g,c,dH,cr,f,jj,dp,dq,b,i,b2] [24514192988,32762056584,11836431340,28277839092,ch,bn,7775620860,17415413008,cx,cg,ce,em,4528336089,hv,ei,cy,ek,12],p [qx,w,bP,x,B,cd,bJ,h,U,r,d,e,g,l,fm,bz,zc,b2] [-12362282484,qA,qC,lh,gq,gw,dR,3323727176,3779735356,fG,d6,gg,33333096992,dL,e1,e2,eA,20],p [zd,qx,w,bP,x,B,cd,h,U,r,d,V,e,g,l,fm,bz,b2] [eA,-12362282484,qA,qC,lh,gq,gw,3323727176,3779735356,fG,d6,dR,gg,33333096992,dL,e1,e2,20],p [qx,w,bP,b8,y,B,bJ,h,r,d,g,l,fm,bz,ze,b,bI,b2] [1931637148,lh,-364769368,fI,2553927624,856029024,bM,3576867084,cU,M,3807174456,cs,bN,bO,hs,cm,856029024,4],p [hQ,w,x,B,cd,bJ,h,U,r,d,e,g,l,fm,bz,cW,zf,b2] [-35263000612,-31647166416,5966295696,12840435360,18806731056,3799291380,9971181528,11339206068,2375557440,6000,9421451208,99999290976,fy,944362860,1201782600,ef,6268245531,60],p [hQ,w,b8,x,B,cd,h,r,d,V,g,l,fm,bz,cW,b,bI,b2] [-366471556,-843764298,1071302351,957722859,eg,1489584279,4026541239,eF,bn,ch,18799398614,ei,ce,cg,bK,2511218931,2036225652,12],p [hQ,w,b8,bg,y,B,bJ,r,d,b5,g,fm,bz,zg,cW,b,bI,b2] [9684675500,10761290996,4361043234,ei,10895068090,2652306958,ch,eF,bn,252659658,10034955380,ce,cg,1884590073,bK,cy,1738710796,12],p [w,b8,x,B,cd,bJ,h,r,d,g,l,fm,bz,qn,dd,b,bI,b2] [-843764298,1071302351,957722859,eg,1489584279,ch,4026541239,eF,bn,18799398614,ei,ce,cg,731240924,363067180,2511218931,2036225652,12]]
@[reducible] def c29:List FQ.C:=[p [x,B,h,r,d,V,bj,e,g,c,l,bQ,fJ,qM,bw,cv,b,t3,J] [ll,dK,lr,gs,bn,f4,lT,jM,l7,f3,gi,7261800996,eG,eI,ly,ee,lO,ee,12],p [x,B,h,r,d,bj,e,g,c,l,bQ,e8,iP,qN,bw,cv,b,t6,J] [ll,dK,lr,gs,bn,lT,jM,l7,f3,gi,7261800996,eG,f4,eI,ly,ee,lO,ee,12],p [x,B,h,r,d,bj,e,g,c,l,bQ,e8,iP,bw,cv,iQ,b,t9,J] [ll,dK,lr,gs,bn,lT,jM,l7,f3,gi,7261800996,eG,f4,ly,ee,eI,lO,ee,12],p [bG,x,y,h,r,d,bj,b5,g,c,l,f9,bw,cv,qP,iQ,hH,b,J] [124023575,la,633452150,580347535,dy,bE,cf,452014620,737037835,d9,bC,607644715,100565391,dj,dz,dA,dj,lC,1],p [qT,iS,x,y,h,d,g,l,f7,f,bw,dl,gK,d0,te,b,qO,bH,J] [bq,bu,lQ,f1,jS,A,f6,eo,300219296,cV,57915254,931261463,el,bs,bt,o8,632369977,cG,2],p [qT,iS,x,y,h,r,d,b5,g,l,f7,f9,bw,qU,dl,gK,d0,b,J] [dz,dA,la,919883206,723563063,dy,bE,716288436,450606779,bC,150109648,739781623,ir,dj,bq,dv,d9,lC,1],p [cJ,bG,w,bg,y,h,d,V,g,c,cK,cC,dn,bD,tJ,b,tK,be,J] [hW,6863515786,hl,eE,gl,5776278397,A,bt,6148760000,bs,bq,bu,6728179960,dx,lA,bL,lA,i3,2],p [cJ,bG,w,fM,y,h,d,V,c,cK,cC,rd,dn,bD,re,b,tL,be,J] [810612511,2268886780,27103072,9086573228,os,17078443580,M,cf,ck,cl,cn,529961228,879048184,fw,529961228,cu,lE,dw,4],p [cJ,bG,w,bg,fM,tM,y,h,d,V,c,cK,cC,rd,dn,re,b,be,J] [532080361,931932460,-641374088,fw,4407233108,d5,os,8276827640,M,cf,ck,cl,cn,752786948,1324699624,752786948,cu,dK,4],p [x,B,h,r,d,V,bj,e,c,l,bS,fk,rn,bw,cv,b,wP,z,D] [js,i7,jI,lw,6000,3330278460,lg,od,l8,ha,37308581772,jw,l1,jN,hD,l0,hD,oE,60],p [x,B,h,r,d,bj,e,c,l,bS,fP,j5,ro,bw,cv,b,wS,z,D] [js,i7,jI,lw,6000,lg,od,l8,ha,37308581772,jw,3330278460,l1,jN,hD,l0,hD,oE,60],p [x,B,h,r,d,bj,e,c,l,bS,fP,j5,bw,cv,eR,b,wV,z,D] [js,i7,jI,lw,6000,lg,od,l8,ha,37308581772,jw,3330278460,jN,hD,l1,l0,hD,oE,60],p [bT,x,B,eO,h,r,d,b5,c,l,j6,bw,cv,fQ,eR,hN,b,z,D] [235810786,gj,gr,792976139,351230653,cz,A,540681667,bv,ca,439882343,200509728,bi,bh,bk,bi,gu,1956931235,2],p [rt,j7,x,y,bm,r,d,l,fi,f,bw,dl,gK,cD,x1,b,qg,z,D] [bh,bk,gj,384676442,1531174876,54821308,A,ca,282129658,26615490,hy,829801597,cT,bv,bi,gu,648830927,3134583816,2],p [rt,j7,x,bm,eO,h,d,l,fi,j6,f,bw,qU,x3,gK,cD,b,z,D] [dT,dW,168008577,239951575,470814555,166648821,bE,bA,141064829,358987042,e3,26248676,e5,bh,78329292,eB,257600622,904139132,1],p [x,B,h,r,d,V,bj,e,g,c,l,bR,hS,rK,bw,cv,b,y3,b2] [lj,lo,jU,iw,1000,633215230,lL,l3,jP,oM,lD,5269217822,l4,li,eA,h5,lP,h5,10],p [x,B,h,r,d,bj,e,g,c,l,bR,ew,jd,rL,bw,cv,b,y5,b2] [lj,lo,jU,iw,1000,lL,l3,jP,oM,lD,5269217822,l4,633215230,li,eA,h5,lP,h5,10],p [x,B,h,r,d,bj,e,g,c,l,bR,ew,jd,bw,cv,je,b,y7,b2] [lj,lo,jU,iw,1000,lL,l3,jP,oM,lD,5269217822,l4,633215230,eA,h5,li,lP,h5,10],p [bU,x,y,h,r,d,bj,b5,g,c,l,f9,bw,cv,rM,je,jf,b,b2] [128469486,1223653569,2535231868,2315954795,237555744,bY,1519716552,1631203024,5584024124,547154052,fx,2741666816,705315743,379929138,94436286,120178260,379929138,2000401605,6],p [yb,yc,x,y,h,r,d,g,l,gX,j6,f9,bw,dl,gK,dd,yd,b,b2] [gh,go,hs,527313900,613103237,gA,A,2179104764,cH,365532474,496596484,ol,eH,189600570,120178260,g4,fY,iI,2]]
@[reducible] def c30:List FQ.C:=[p [qQ,qR,x,B,h,r,d,V,bj,e,g,l,f7,bw,cv,iR,d0,hH,b,J] [eG,eI,ll,dK,lr,gs,bn,261650985,lT,jM,l7,gi,7707633288,ly,1531697931,206532432,f3,382818891,lO,12],p [qQ,qR,x,B,h,r,d,bj,e,g,l,f7,bw,cv,gJ,d0,hH,tc,b,J] [2010538320,240954504,7284946116,10685847340,6931433442,1741526892,4200,12079471832,2404511584,57560579370,1169835030,29069924388,8804660058,5691329793,1308254925,1560413022,1670253153,585391413,11555697006,42],p [qS,iS,x,y,B,h,r,d,bj,g,l,f7,bw,cv,gJ,d0,hH,b,td,J] [eC,el,1040706588,1723410128,ct,1680159014,hi,bY,175454996,6499529782,fz,2602662504,741080634,425501154,1478713425,hf,eD,1650813858,904273905,6],p [qS,iS,x,y,B,h,r,d,bj,g,l,f7,f9,bw,cv,gJ,d0,hH,b,J] [dz,dA,la,488184778,53475180,480976259,dy,bE,230192256,882305207,bC,433777084,301424635,123513439,70916859,bq,d9,dj,lC,1],p [rq,rr,x,B,h,r,d,V,bj,e,l,fi,bw,cv,iR,cD,hN,b,z,D] [jw,l1,js,i7,jI,lw,6000,1250735991,lg,od,ha,38973512292,jN,4178384109,4699757520,l8,2079542469,l0,oE,60],p [rq,rr,x,B,h,r,d,b5,l,fi,j6,bw,cv,gJ,cD,hN,b,z,cM,D] [d3,cT,1008051462,2171648040,1653132216,hh,bY,1761726552,g3,3018037014,340187597,881374736,542912010,469975752,ed,d8,1545603732,7230513537,1019208585,6],p [rs,j7,x,B,h,r,d,bj,e,l,fi,bw,cv,gJ,cD,hN,b,x0,z,D] [d3,cT,1008051462,cP,987313602,hh,bY,1627608536,119537758,g3,4058403366,1228163520,803003598,282701883,ed,d8,1545603732,72817719,8249722122,6],p [rs,j7,x,B,eO,h,r,d,bj,b5,l,fi,bw,cv,x2,cD,hN,b,z,D] [dT,dW,168008577,244144683,94233961,164552267,e3,bE,291191049,34465082,bA,676400561,204693920,133833933,bh,eB,e5,257600622,1280719726,1],p [qp,qq,x,B,h,r,d,V,bj,e,g,l,gX,bw,cv,iR,dd,jf,b,b2] [l4,li,lj,lo,jU,iw,1000,230262216,lL,l3,jP,lD,6181141242,eA,717740634,600891300,oM,402953014,lP,10],p [qp,qq,x,y,B,h,r,d,bj,g,l,gX,f9,bw,cv,gJ,dd,jf,b,b2] [94436286,120178260,1223653569,751499132,776412352,1035882251,237555744,bY,1498794488,7367756860,fx,3371804262,761446776,957145839,568801710,360534780,547154052,379929138,2000401605,6],p [qp,qq,x,B,h,r,d,bj,e,g,l,gX,bw,iR,gK,dd,jf,ya,b,b2] [220351334,280415940,2855191661,2996101584,1678822979,554296736,1400,3835607928,1461499524,18944930648,385546294,9390436830,2740971475,1707927378,460524432,1276692788,19821764,866679558,4667603745,14]]
end _F5_0
private theorem _k0:FQ.allOk 1 _F5_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F5_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F5_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F5_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F5_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F5_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F5_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F5_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F5_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F5_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F5_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F5_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F5_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F5_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F5_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F5_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F5_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F5_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F5_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F5_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F5_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F5_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F5_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F5_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F5_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F5_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F5_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F5_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F5_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 18 _F5_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 19 _F5_0.c30=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG256x68p47a988ab15:MixRules62 .psi 256 ⟨1651725210,1203138469,-1729518106,346902196,1023598789,-1370484985,-260323979,0,37152691,2740974970,27853215,41464926,-553670159,100,53705823,0,5737012⟩ 47869960:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J4:=h.q.hr;have J8:=h.limit;have J9:=h.cz;have F0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m0,m3,k8,p5⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩
  ·rcases compatibleZero67x0 (mix) m0 (by decide) with ⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩
   ·exact _P fun z=>FQ.f15 _k11 0 m0 ezr erz ue kwz J3 Q3 J9 m3 p5 u8 un J1 Q6 F0 z
   ·exact _P fun z=>FQ.f15 _k11 1 m0 ezr erz ue kwz J3 Q3 m3 p5 un J1 Q6 u8 k7 F0 z
  ·rcases h.noGPay with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f8 _k7 0 m0 m2 h.so J0 h.b0 Q9 Q7 az hz.hw)
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·exact _P fun z=>FQ.f16 _k12 0 m0 Q5 ezr ez av erz J2 J9 Q9 J4 Q7 J1 m8 m3 m9 F0 z
     ·exact _P fun z=>FQ.f16 _k12 1 m0 Q5 ezr ez av erz J2 Q9 J4 Q7 J1 m8 m3 u3 m9 F0 z
   ·rcases h.zeros60 with ⟨m5,m9⟩|⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m7,u7⟩|⟨m7,u7,k0⟩
      ·exact _P fun z=>FQ.f16 _k12 2 m0 ezr ez erz J2 J9 Q9 J4 J1 u7 m3 m8 m2 az F0 hz.hw z
      ·exact _P fun z=>FQ.f16 _k12 3 m0 ezr ez erz J2 Q9 J4 J1 u7 m3 k0 m8 m2 az F0 hz.hw z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·exact _P fun z=>FQ.f16 _k12 4 m0 ezr ez J2 J3 Q3 J9 un J1 m8 m3 m2 F0 J8 m9 Q8 z
     ·exact _P fun z=>FQ.f16 _k12 5 m0 ezr ez J2 J3 Q3 un J1 m8 m3 u3 m2 F0 J8 m9 Q8 z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m5)
      ·exact False.elim (FQ.f3 _k2 0 m9 m7)
      ·exact _P fun z=>FQ.f16 _k12 6 m0 ez u6 erz J2 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 m7 z
      ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·exact _P fun z=>FQ.f16 _k12 8 m0 J0 erz J2 u7 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 re z
      ·exact _P fun z=>FQ.f16 _k12 9 m0 J0 u6 erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 z
      ·exact _P fun z=>FQ.f16 _k12 10 m0 J0 erz J2 m7 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 re z
      ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
     ·exact _P fun z=>FQ.f16 _k12 12 m0 J0 erz J2 Q9 J4 Q7 J1 m8 m3 u3 ut u5 F0 m5 J8 z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·rcases h.zero66 with m7|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m5)
      ·exact False.elim (FQ.f3 _k2 0 m9 m7)
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·rcases h.zero67 with m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m5)
        ·exact False.elim (FQ.f3 _k2 0 m9 m4)
        ·exact _P fun z=>FQ.f16 _k12 13 m0 ezr erz J2 m4 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k12 14 m0 ezr erz J2 k4 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k12 15 m0 ezr erz J2 m4 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k12 16 m0 ezr erz J2 m4 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k12 17 m0 ezr erz J2 m4 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 m7 z
       ·exact _P fun z=>FQ.f16 _k12 18 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 19 m0 J0 erz J2 k1 m6 J9 J4 J1 m8 m3 ut F0 m5 J8 m7 z
       ·exact _P fun z=>FQ.f16 _k12 20 m0 J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 m7 z
       ·exact _P fun z=>FQ.f16 _k12 21 m0 J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 m7 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·exact _P fun z=>FQ.f16 _k12 22 m0 ezr erz J2 J3 Q3 J9 Q9 un J1 m8 m3 u5 F0 m7 Q8 z
     ·exact _P fun z=>FQ.f16 _k12 23 m0 ezr ez erz J2 Q3 Q9 un J1 m8 m3 u3 u5 F0 J8 Q8 z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·exact _P fun z=>FQ.f16 _k13 0 m0 ez J0 u6 erz J2 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 z
     ·exact _P fun z=>FQ.f16 _k13 1 m0 ez J0 u6 erz J2 Q9 J4 J1 m8 m3 u3 ut u5 F0 m5 z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m5)
      ·exact False.elim (FQ.f3 _k2 0 m9 m7)
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 2 m0 erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 m6 z
       ·exact _P fun z=>FQ.f16 _k12 18 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 3 m0 ez erz J2 k1 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 4 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 5 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 6 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 7 m0 ezr erz J2 u7 m7 J9 J4 J1 m8 m3 ut F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·exact _P fun z=>FQ.f16 _k13 11 m0 J0 erz J2 m7 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 hz.hw z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 12 m0 ezr erz J2 m7 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 13 m0 J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 hz.hw z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 14 m0 ezr erz J2 m7 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
     ·exact _P fun z=>FQ.f16 _k13 15 m0 ezr ez J2 J3 Q3 un J1 m8 m3 u3 m2 u5 F0 J8 Q8 z
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m5)
      ·exact False.elim (FQ.f3 _k2 0 m9 m7)
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 16 m0 erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 m6 z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 3 m0 ez erz J2 k1 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 17 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 5 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 6 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 18 m0 ezr erz J2 u7 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 19 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·exact _P fun z=>FQ.f16 _k13 20 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 21 m0 ezr erz J2 m7 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 19 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m5)
       ·exact False.elim (FQ.f3 _k2 0 m9 m6)
       ·exact _P fun z=>FQ.f16 _k13 22 m0 ezr erz J2 m7 J9 J4 J1 m8 m3 ut u5 F0 m5 m6 re z
       ·exact _P fun z=>FQ.f16 _k12 7 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 8 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k13 19 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 z
       ·exact _P fun z=>FQ.f16 _k13 10 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m8 m3 ut F0 m5 J8 z
       ·exact _P fun z=>FQ.f16 _k12 11 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m8 m3 ut F0 m5 J8 z
     ·exact _P fun z=>FQ.f16 _k13 23 m0 ezr ez erz J2 J3 Q3 un J1 m8 m3 u3 u5 F0 J8 Q8 z
  ·rcases h.noGPay with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f8 _k7 1 m0 m2 h.so J0 h.b0 Q9 Q7 az hz.hw)
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 0 m0 Q5 ezr J0 av erz J2 J9 Q9 J4 Q7 J1 m8 m3 m9 F0 z
   ·rcases h.zeros60 with ⟨m5,m9⟩|⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·obtain ⟨m7,u7⟩:=compatibleZero67x2 (mix) m0 (by decide)
      exact _P fun z=>FQ.f16 _k14 1 m0 ezr ez erz J2 J9 Q9 J4 J1 u7 m3 m8 m2 az F0 hz.hw z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 2 m0 ezr ez J2 J3 Q3 J9 un J1 m8 m3 m2 F0 J8 m9 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 3 m0 J0 erz J2 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 J8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 4 m0 ezr ez erz J2 Q3 J9 Q9 un J1 m8 m3 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 5 m0 ez J0 u6 erz J2 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 6 m0 ezr ez J2 J3 Q3 J9 un J1 m8 m3 m2 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 7 m0 ezr ez erz J2 J3 Q3 J9 un J1 m8 m3 u5 F0 J8 Q8 z
  ·rcases h.noGPay with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f8 _k7 2 m2 h.so J0 h.b0 Q9 Q7 m0 az hz.hw)
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 8 Q5 ezr ez erz J2 J9 h.q.ha Q9 J4 J1 m3 m8 m0 m9 F0 hz.hw z
   ·rcases h.zeros60 with ⟨m5,m9⟩|⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·obtain ⟨m7,u7⟩:=compatibleZero67x3 (mix) m0 (by decide)
      exact _P fun z=>FQ.f16 _k14 9 ezr ez erz J2 J9 Q9 J4 J1 m3 u7 m0 m8 m2 az F0 hz.hw z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 10 ezr ez J2 J3 Q3 J9 un J1 m3 m8 m0 m2 F0 J8 m9 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 11 J0 erz J2 J9 Q9 J4 Q7 J1 m3 m8 ut m0 u5 F0 m5 J8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 12 ezr ez erz J2 Q3 J9 Q9 un J1 m3 m8 m0 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 13 ez J0 u6 erz J2 J9 Q9 J4 J1 m3 m8 ut m0 u5 F0 m5 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 14 ezr ez J2 J3 Q3 J9 un J1 m3 m8 m0 m2 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 15 ezr ez erz J2 J3 Q3 J9 un J1 m3 m8 m0 u5 F0 J8 Q8 z
  ·rcases compatibleZero67x4 (mix) m0 (by decide) with ⟨m2,u0,u4⟩|⟨m2,u0,u4⟩|⟨m2,u0⟩
   ·exact _P fun z=>FQ.f15 _k11 2 ez uv J2 kwz J3 J9 J1 Q6 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 3 ez uv J2 kwz J3 J1 Q6 u0 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 4 ez u0 uv J2 kwz J3 J9 J1 Q6 kz ut m3 m2 F0 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q9:=h.q.hv.1;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3,k8⟩|⟨m0,m3,k8⟩|⟨m0,m3⟩
  ·rcases hf with m2|m2
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·exact _P fun z=>FQ.f17 _k21 0 Q5 m3 m9 h.q.hv.2 ie av uv J2 J3 Q3 J9 Q6 hg m2 cm F0 uk z
    ·exact _P fun z=>FQ.f16 _k14 16 m3 F2 ie J2 m5 J3 J9 Q7 Q6 hg u6 ut m2 cm F0 um z
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·exact _P fun z=>FQ.f17 _k21 1 m3 m9 m2 F2 av J2 J3 Q3 J9 Q9 un Q7 Q6 hg m0 cm F0 z
    ·exact _P fun z=>FQ.f17 _k21 2 m3 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 hg u6 m0 cm F0 z
  ·rcases hf with m2|m2
   ·rcases h.far1 hg more m0 with m5|m5
    ·obtain ⟨m1,m8,u3⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
     exact _P fun z=>FQ.f16 _k14 17 m0 F2 ie J2 J3 J9 Q7 Q6 hg m3 u3 ut m2 cm F0 um z
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 1 m1 m5)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k14 18 m0 m8 F2 ie J2 J3 J9 Q7 Q6 m3 k0 m5 ut m2 F0 um z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k14 19 m0 m1 F2 ie J2 J3 J9 Q7 Q6 m3 k0 m8 ut m2 F0 um z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k14 20 m0 F2 ie J2 J3 J9 Q7 Q6 m3 k0 ut m1 m8 m2 F0 um z
   ·rcases h.far1 hg more m0 with m5|m5
    ·obtain ⟨m1,m8,u3⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
     exact _P fun z=>FQ.f17 _k21 3 m0 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 hg m3 u3 cm F0 z
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 1 m1 m5)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k21 4 m0 m8 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m5 F0 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k21 5 m0 m1 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m8 F0 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k21 6 m0 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m1 m8 F0 z
  ·rcases id hp with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f3 _k2 1 m0 m2)
   ·rcases compatibleFar67x2 (costs53 mix hp) m0 (by decide) with ⟨m5,m9,u6⟩|⟨m5,m9⟩
    ·exact _P fun z=>FQ.f16 _k14 21 F2 ie h.b0 J9 u0 Q7 Q6 hg u6 m0 ut k8 cm F0 gr um z
    ·exact False.elim (FQ.f3 _k2 2 m2 m5)
   ·rcases compatibleFar67x2 (costs53 mix hp) m0 (by decide) with ⟨m5,m9,u6⟩|⟨m5,m9⟩
    ·exact False.elim (FQ.f3 _k2 2 m5 m2)
    ·exact _P fun z=>FQ.f17 _k21 7 Q5 her ie av uv J2 h.b0 J9 m9 ut m2 k8 cm F0 gr um hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x3 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k21 8 Q5 ie av uv J2 h.b0 J9 hg k8 u0 ut m0 cm F0 gr um hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x4 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k21 9 Q5 ie av uv J2 J3 J9 hg m3 u0 ut m0 cm F0 gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q9:=h.q.hv.1;have J1:=h.q.hc;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u1|u1
  ·specialize eqn2 u1
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 0 F2 av J3 Q3 J9 hL J5 Q9 Q7 J1 Q6 hg m8 wax1 hs m2 F0 m1 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 10 F2 ie J3 J9 hL Q7 J1 Q6 hg u7 wax1 ut hs m2 F0 m7 um z
     ·obtain ⟨m7,u7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 0 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 1 F2 av J3 Q3 J9 J5 Q9 Q7 J1 Q6 hg u2 wax1 wax3 hs m2 F0 m1 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 11 F2 ie J3 J9 Q7 J1 Q6 hg k5 wax1 wax3 ut hs m2 F0 m7 um z
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 1 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 2 F2 av J3 Q3 J9 J5 Q9 Q7 J1 Q6 hg u2 wax1 hs m2 wax3 F0 m1 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 12 u1 F2 ie J3 J9 Q7 J1 Q6 k5 wax1 ut hs wax3 m2 F0 m5 um z
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 3 u1 F2 ie J3 Q3 J9 J5 un Q7 J1 Q6 ur hs m2 u3 wax2 lmu2 F0 z
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     exact _P fun z=>FQ.f16 _k14 22 u1 F2 ie J3 Q3 J9 un Q7 J1 Q6 ur hs wax0 u3 wax2 F0 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m2|m2
   ·rcases nu with m5|m5
    ·exact _P fun z=>FQ.f19 _k30 0 y2 y F2 av J3 Q3 J9 hL J5 Q9 Q7 Q6 u1 hs m2 m5 cm lmu2 F0 z
    ·exact _P fun z=>FQ.f19 _k30 1 y2 y F2 av J3 Q3 J9 J5 Q9 Q7 Q6 u1 hs m2 m5 cm lmu2 lmu F0 z
   ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
    ·rcases nu with m1|m1
     ·exact _P fun z=>FQ.f19 _k30 2 y2 y F2 ie av J3 Q3 J9 J5 Q7 Q6 u1 hs m1 m2 cm lmu F0 m5 z
     ·exact _P fun z=>FQ.f18 _k29 4 y2 y F2 ie J3 J9 Q7 Q6 u1 ut hs m2 m1 cm lmu2 F0 m5 um z
    ·rcases nu with m1|m1
     ·exact _P fun z=>FQ.f19 _k30 3 y2 y F2 ie av J3 Q3 J9 J5 Q7 Q6 u1 ur hs m1 m2 cm lmu F0 z
     ·exact _P fun z=>FQ.f18 _k29 5 y2 y F2 ie J3 Q3 J9 un Q7 Q6 u1 ur hs m5 m2 m1 cm F0 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F1:=h.b0;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u1|⟨u1,k3⟩|⟨u1,k3⟩|⟨u1,k3⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 13 wax0 high.eq F2 ie av hw la F1 Q3 J9 wax1 Q9 J1 Q6 hg u4 wax2 z
   ·obtain ⟨m2,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with m5|m5
    ·rcases splitGap53 h.q.hp (by decide) (114) with m1|m1
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 0 wax0 high.eq F2 J0 F1 Q9 J5 hg m1 Q8)
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 1 wax0 high.eq F2 ie F1 Q9 J5 hg m1 m5)
    ·rcases h.uCases with m1|⟨m1,m8,u3,u2,p6⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with m7|m7
      ·rcases h.vCases with m6|⟨m6,k1,p0,p3,p7,n3⟩
       ·exact _P fun z=>FQ.f17 _k21 14 wax0 high.eq m5 la J2 J3 F1 Q3 J9 J1 Q6 hg u0 wax1 m7 m6 m1 z
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 wax0 high.eq k1 hg p3 m7 Q8)
      ·rcases step53 k (141) with m6|m6
       ·exact _P fun z=>FQ.f16 _k14 23 wax0 u1 F2 ie J2 F1 Q3 J9 Q9 J1 Q6 u0 wax1 m7 m6 m1 z
       ·exact _P fun z=>FQ.f16 _k15 0 wax0 u1 m6 ie J2 J3 Q3 J9 Q9 J1 Q6 u0 wax1 m7 F0 m1 z
     ·rcases step53 k (141) with m7|m7
      ·rcases step53 e (0) with m6|m6
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 3 wax0 high.eq F2 ie F1 Q9 hg u3 m7 m6)
       ·exact _P fun z=>FQ.f17 _k21 15 wax0 high.eq m6 F2 J2 F1 J9 Q9 J1 Q6 m8 hg u3 u0 wax1 m7 um z
      ·rcases h.fix with m6|⟨m6,k1,p0⟩
       ·exact False.elim (FQ.f1 _k0 0 m8 m6)
       ·rcases h.cash67 with m4|⟨m4,k4⟩
        ·exact False.elim (FQ.f1 _k0 0 m8 m4)
        ·rcases step53 r (232) with u9|u9
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 wax0 high.eq m7 hg u3 u9)
         ·exact _P fun z=>FQ.f17 _k21 16 wax0 u1 high.eq m7 u9 J2 J3 J9 Q7 J1 Q6 u0 wax1 k4 F0 k1 um z
   ·obtain ⟨m2,u0,u4,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 17 wax0 high.eq F2 av la J3 F1 Q3 J9 wax1 Q9 Q7 J1 Q6 hg u8 wax3 z
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with m5|m5
    ·exact _P fun z=>FQ.f17 _k21 18 wax0 high.eq F2 ie av J2 F1 Q3 J9 Q9 un J1 Q6 hg wax2 u4 m5 z
    ·rcases h.uCases with m1|⟨m1,m8,u3,u2,p6⟩
     ·rcases h.highCash64 high with ⟨m7,u7⟩|m7|⟨m7,u7,k0,k5⟩|⟨m7,u7,k0,k5⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m6|m6
       ·exact False.elim (FQ.f2 _k1 3 m7 m6 m1)
       ·rcases step53 k (166) with m4|m4
        ·exact _P fun z=>FQ.f16 _k15 1 wax0 u1 F2 ie J2 F1 J9 Q9 J1 Q6 wax2 u4 m5 m6 m4 m1 z
        ·exact _P fun z=>FQ.f16 _k15 2 wax0 u1 m4 ie J2 J3 J9 Q7 J1 Q6 wax2 u4 m5 m6 F0 m1 z
      ·exact _P fun z=>FQ.f17 _k21 19 wax0 u1 high.eq ie J2 J3 Q3 J9 Q7 J1 Q6 wax2 u4 m5 F0 m7 m1 z
      ·exact _P fun z=>FQ.f17 _k21 20 wax0 high.eq F2 ie J2 J3 Q3 J9 Q7 J1 Q6 u7 hg wax2 u4 F0 m1 z
      ·exact _P fun z=>FQ.f17 _k21 21 wax0 high.eq Q5 F2 J0 J2 F1 Q3 J9 Q9 J1 hg wax2 u4 k0 m1 Q8 z
     ·exact _P fun z=>FQ.f17 _k21 22 wax0 high.eq F2 uv J2 J3 J9 Q7 J1 Q6 m8 hg u3 wax2 u4 F0 um z
   ·rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
    ·rcases h.cash67 with m5|⟨m5,m9⟩
     ·exact False.elim (FQ.f1 _k0 0 m2 m5)
     ·obtain ⟨m1,m8,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with m7|m7
      ·rcases splitGap53 h.modT (by decide) (87) with m6|m6
       ·rcases step53 r (170) with m4|m4
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 lm J0 ie Q9 J5 hg m4)
        ·rcases h.vCases with u9|⟨u9,p8,n4,n5,p9,n6⟩
         ·exact _P fun z=>FQ.f17 _k21 23 wax0 u1 high.eq lm Q5 m4 av J9 wax1 J1 u3 wax2 m9 m6 m7 F0 u9 z
         ·exact False.elim (FQ.f1 _k0 0 m2 p9)
       ·rcases step53 r (170) with m4|m4
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 lm J0 ie Q9 J5 hg m4)
        ·rcases h.vCases with u9|⟨u9,p8,n4,n5,p9,n6⟩
         ·rcases h.uCases with k2|⟨k2,Q0,n7,Q1,Q2⟩
          ·exact _P fun z=>FQ.f17 _k22 0 wax0 u1 high.eq lm Q5 m4 J0 J9 wax1 J1 u3 wax2 m9 m7 F0 u9 k2 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 lm J0 Q9 hg n7 m7 Q8)
         ·exact False.elim (FQ.f2 _k1 4 un m6 p9)
      ·rcases h.uCases with m6|⟨m6,k1,p0,p3,p7⟩
       ·rcases step53 p (304) with m4|m4
        ·rcases step53 T (340) with u9|u9
         ·rcases step53 k (213) with k2|k2
          ·exact False.elim (FQ.f11 _k9 7 wax0 high.eq u1 lm ie Q9 un high.w5 m9 k2 m4 u9)
          ·exact _P fun z=>FQ.f17 _k22 1 wax0 u1 high.eq Q5 k2 ie J9 wax1 Q9 J1 u3 wax2 m9 F0 u9 m6 m4 z
         ·rcases step53 k (213) with k2|k2
          ·exact _P fun z=>FQ.f17 _k22 2 wax0 u1 high.eq Q5 ie J9 wax1 Q9 J1 u3 wax2 m7 high.w5 m9 F0 k2 m6 z
          ·exact _P fun z=>FQ.f17 _k22 3 wax0 u1 high.eq Q5 k2 ie J9 wax1 Q9 J1 u3 wax2 m7 m9 F0 m6 m4 z
        ·rcases step53 k (213) with u9|u9
         ·exact _P fun z=>FQ.f17 _k22 4 wax0 u1 high.eq m4 ie J9 wax1 Q9 J1 u3 wax2 m7 high.w5 m9 F0 u9 m6 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k2|k2
          ·exact _P fun z=>FQ.f18 _k29 6 wax0 u1 high.eq Q5 ie J3 J9 wax1 Q7 J1 u3 wax2 m7 m9 k2 F0 ay m6 z
          ·rcases step53 T (347) with k6|k6
           ·exact _P fun z=>FQ.f18 _k29 7 wax0 u1 high.eq u9 ie J3 J9 wax1 J1 u3 wax2 k2 m7 m9 ya F0 k6 m6 z
           ·exact _P fun z=>FQ.f18 _k29 8 wax0 u1 high.eq Q5 u9 k6 ie J3 J9 wax1 J1 u3 wax2 k2 m7 ya F0 m6 z
       ·rcases step53 k (213) with m4|m4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u9|u9
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 8 wax0 high.eq u1 lm ie Q9 m7 u9 m4 ay)
         ·rcases step53 r (172) with k2|k2
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 9 lm ie Q9 hg u9 m7 ya k2)
          ·exact _P fun z=>FQ.f17 _k22 5 wax0 u1 high.eq Q5 k2 ie J9 wax1 Q9 J1 u3 wax2 high.w5 m9 F0 m4 um z
        ·rcases step53 r (172) with u9|u9
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 10 wax0 high.eq m4 hg p0 u9)
         ·rcases splitGap53 h.q.hp (by decide) (86) with k2|k2
          ·exact _P fun z=>FQ.f17 _k22 6 wax0 u1 high.eq Q5 u9 m4 uv J3 J9 wax1 J1 m6 u3 wax2 m9 k2 F0 z
          ·exact _P fun z=>FQ.f17 _k22 7 wax0 u1 high.eq Q5 m4 uv J3 J9 wax1 Q7 J1 m6 u3 wax2 k2 m9 F0 z
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with m1|m1
     ·rcases step53 r (170) with m7|m7
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 11 high.eq lm J0 u0 Q9 J5 hg m7)
      ·exact _P fun z=>FQ.f17 _k22 8 wax0 u1 high.eq m7 J0 J9 wax1 J1 u6 wax2 ut u4 u8 m1 F0 m2 high.w2 z
     ·rcases h.highCash64 high with ⟨m7,u7⟩|m7|⟨m7,u7,k0,k5⟩|⟨m7,u7,k0,k5⟩
      ·exact False.elim (FQ.f1 _k0 0 m7 m2)
      ·exact _P fun z=>FQ.f17 _k22 9 wax0 u1 high.eq ie J3 J9 wax1 Q7 J1 u6 wax2 m1 ut u8 F0 m2 m7 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m6|m6
       ·exact False.elim (FQ.f2 _k1 5 u7 m6 ay)
       ·rcases step53 p (829) with m4|m4
        ·rcases h.vCases with u9|⟨u9,p8,n4,n5,p9,n6⟩
         ·exact _P fun z=>FQ.f17 _k22 10 wax0 u1 high.eq ie u0 J9 wax1 J1 u6 wax2 m1 ut k5 F0 m2 u9 m4 z
         ·exact False.elim (FQ.f1 _k0 2 p8 u7)
        ·exact _P fun z=>FQ.f17 _k22 11 wax0 u1 high.eq m4 ie u0 J3 J9 wax1 J1 u7 u6 wax2 m1 ut F0 m2 z
      ·exact _P fun z=>FQ.f17 _k22 12 wax0 u1 high.eq ie u0 J3 J9 wax1 J1 u6 wax2 m1 ut u4 k5 F0 m2 z
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m1|⟨m1,m8,u3,u2,p6,n0⟩
     ·rcases step53 k (213) with m7|m7
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 wax0 high.eq u1 lm u0 m1 m7 Q8)
      ·exact _P fun z=>FQ.f17 _k22 13 wax0 high.eq m7 J3 J9 wax1 J1 u0 hg u6 wax2 ut u4 u8 F0 m2 m1 z
     ·exact False.elim (FQ.f6 _k5 0 m1 m8 J3 u4 Q8 high.w2)
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 14 wax0 u1 high.eq lm ie J9 wax1 Q9 Q7 J1 u6 wax2 ut u0 u8 F0 m2 z
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 14 wax0 u1 high.eq lm ie J9 wax1 Q9 Q7 J1 u6 wax2 ut u0 u8 F0 m2 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
     ·rcases h.cash67 with m5|⟨m5,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m5)
      ·obtain ⟨m1,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (85) with m7|m7
       ·exact _P fun z=>FQ.f17 _k22 15 u1 high.eq lm Q5 ie av J2 J9 J5 J1 m8 y7 wax0 m9 m7 F0 high.w2 z
       ·rcases h.uCases with m6|⟨m6,k1,p0,p3,p7⟩
        ·exact _P fun z=>FQ.f17 _k22 16 u1 high.eq lm Q5 ie J2 J3 J9 Q7 J1 m8 y7 m7 wax0 m9 F0 m6 z
        ·rcases step53 k (277) with m4|m4
         ·exact _P fun z=>FQ.f17 _k22 17 u1 high.eq Q5 ie J2 J9 Q9 J1 m8 y7 m7 high.w5 wax0 m9 F0 m4 um z
         ·exact _P fun z=>FQ.f17 _k22 18 eq7 u1 high.eq Q5 m4 uv J2 J3 J9 Q7 J1 m6 p0 m8 y7 m9 F0 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with m1|m1
      ·exact _P fun z=>FQ.f17 _k22 19 u1 high.eq ie J2 J9 J5 Q9 J1 m9 y7 ut wax0 u8 m1 F0 m2 high.w2 z
      ·exact _P fun z=>FQ.f17 _k22 20 u1 high.eq ie J2 u0 J3 J9 Q7 J1 m9 y7 m1 ut wax0 u8 F0 m2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 21 u1 lm ie J2 J3 J9 J1 u0 m9 y7 ut high.w5 wax0 u8 F0 m2 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 22 u1 high.eq lm ie J2 J9 Q9 Q7 J1 m9 y7 ut wax0 u0 u8 F0 m2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 22 u1 high.eq lm ie J2 J9 Q9 Q7 J1 m9 y7 ut wax0 u0 u8 F0 m2 z
    ·rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
     ·rcases h.cash67 with m5|⟨m5,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m5)
      ·obtain ⟨m1,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k22 23 u1 high.eq lm Q5 ie av J2 J3 J9 Q7 J1 wax1 m8 ge8 m9 F0 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 0 u1 high.eq ie J2 u0 J9 Q9 Q7 J1 wax1 m9 ut ge8 u8 F0 m2 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 1 u1 lm ie J2 J3 J9 J1 u0 wax1 m9 ut high.w5 ge8 u8 F0 m2 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 u1 high.eq lm ie J2 J9 Q9 Q7 J1 wax1 m9 ut ge8 u0 u8 F0 m2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 u1 high.eq lm ie J2 J9 Q9 Q7 J1 wax1 m9 ut ge8 u0 u8 F0 m2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u1 with m2|⟨m2,u0⟩|m2
   ·exact _P fun z=>FQ.f17 _k23 3 u1 high.eq k3 F2 av la J2 J3 F1 Q3 J9 Q9 Q7 Q6 y2 y m2 z
   ·exact _P fun z=>FQ.f17 _k23 4 m2 u1 high.eq k3 F2 av la J3 F1 Q3 J9 u0 Q9 Q7 Q6 y2 y z
   ·rcases h.mains60 high with ⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5,p4⟩|⟨m5,m9,u6,u5,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·exact _P fun z=>FQ.f17 _k23 5 u1 high.eq k3 lm Q5 ie av J2 J3 J9 Q7 y2 y m2 m8 F0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 6 u1 high.eq k3 ie J2 m9 J9 Q9 Q7 y2 y m2 ut u5 F0 m5 high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 7 u1 k3 lm ie J2 J3 J9 m9 y2 y m2 ut high.w5 u5 F0 m5 high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 8 u1 high.eq k3 lm ie J2 J9 Q9 Q7 y2 y m2 ut m9 u5 F0 m5 z
    ·exact _P fun z=>FQ.f17 _k23 8 u1 high.eq k3 lm ie J2 J9 Q9 Q7 y2 y m2 ut m9 u5 F0 m5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u1 with m2|⟨m2,u0,u4⟩|m2
   ·exact _P fun z=>FQ.f17 _k23 9 u1 high.eq F2 av la J2 J3 F1 Q3 J9 Q9 Q7 Q6 y2 y k3 m2 z
   ·exact _P fun z=>FQ.f17 _k23 10 u1 high.eq lm F2 av la J3 Q3 J9 u0 Q7 Q6 y2 y k3 F0 high.w2 z
   ·exact _P fun z=>FQ.f17 _k23 11 u1 high.eq lm Q5 ie av J2 Q3 J9 J5 Q7 y2 y m2 k3 F0 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k23 12 high.eq lm F2 av la J2 J3 Q3 J9 Q7 Q6 y2 y u1 k3 F0 high.w2 z
theorem cashG128x68pba7eeb91ab:MixRules62 .psi 128 ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J4:=h.q.hr;have J8:=h.limit;have J9:=h.cz;have F0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m0,m3,k8,p5⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩
  ·rcases compatibleZero67x0 (mix) m0 (by decide) with ⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩
   ·exact _P fun z=>FQ.f15 _k11 5 m0 ezr erz ue kwz J3 Q3 J9 m3 p5 u8 un J1 Q6 F0 z
   ·exact _P fun z=>FQ.f15 _k11 6 m0 ezr erz ue kwz J3 Q3 m3 p5 un J1 Q6 u8 k7 F0 z
  ·rcases h.fix with m2|⟨m2,u0,u4⟩
   ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f16 _k15 3 m0 ezr ez J0 J2 J9 Q9 J1 m9 m3 ut rb F0 m2 J8 m8 z
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m2)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k15 4 m0 ez u3 erz J2 J9 Q9 J4 J1 m9 m3 ut u2 F0 m2 m7 z
      ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m7 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
      ·exact _P fun z=>FQ.f16 _k15 6 m0 J0 erz J2 u7 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 re z
      ·exact _P fun z=>FQ.f16 _k15 7 m0 J0 u3 erz J2 m7 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 z
      ·exact _P fun z=>FQ.f16 _k15 8 m0 J0 erz J2 m7 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 re z
      ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
     ·rcases h.zero66 with m7|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m2)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67 with m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m2)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k15 10 m0 ezr erz J2 m4 J9 J4 Q7 J1 m9 m3 ut u2 F0 m2 m6 z
        ·exact _P fun z=>FQ.f16 _k15 11 m0 ezr erz J2 k4 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k15 12 m0 ezr erz J2 m4 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k15 13 m0 ezr erz J2 m4 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 m7 z
        ·exact _P fun z=>FQ.f16 _k15 14 m0 ezr erz J2 m4 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 m7 z
       ·exact _P fun z=>FQ.f16 _k15 15 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k15 16 m0 J0 erz J2 k1 m6 J9 J4 J1 m9 m3 ut F0 m2 J8 m7 z
       ·exact _P fun z=>FQ.f16 _k15 17 m0 J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut u2 F0 m2 m7 z
       ·exact _P fun z=>FQ.f16 _k15 18 m0 J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 m7 z
       ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
      ·exact _P fun z=>FQ.f16 _k15 19 m0 ezr erz J2 J3 Q3 J9 Q9 un J1 m9 m3 u2 F0 m7 Q8 z
     ·exact _P fun z=>FQ.f16 _k15 20 m0 ez J0 u3 erz J2 J9 Q9 J4 J1 m9 m3 ut u2 F0 m2 z
     ·rcases h.noGPay with m7|⟨m7,u7⟩|m7
      ·exact False.elim (FQ.f8 _k7 5 m0 m7 h.so J0 h.b0 Q9 Q7 az hz.hw)
      ·exact False.elim (FQ.f1 _k0 0 m7 m2)
      ·rcases h.zero67 with m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m2)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k15 21 m0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 m4 z
        ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k15 22 m0 ez erz J2 k4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k15 23 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
        ·exact _P fun z=>FQ.f16 _k16 0 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 1 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m2)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k16 2 m0 ezr erz J2 k1 m6 J9 J4 J1 m9 m3 ut F0 m2 m4 re z
        ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 4 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
        ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 6 m0 J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut u2 F0 m2 hz.hw z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m2)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k16 7 m0 ezr erz J2 m6 J9 J4 J1 m9 m3 ut u2 F0 m2 m4 re z
        ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 8 m0 J0 erz J2 m4 J9 Q9 J4 J1 m9 m3 ut u2 F0 m2 hz.hw z
        ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m2)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k16 9 m0 ezr erz J2 m6 J9 J4 J1 m9 m3 ut u2 F0 m2 m4 re z
        ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k16 4 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
        ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m4 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
        ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
     ·rcases h.zero67 with m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m2)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·exact _P fun z=>FQ.f16 _k16 10 m0 erz J2 m7 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 m6 z
       ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k15 6 m0 J0 erz J2 k1 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 re z
       ·exact _P fun z=>FQ.f16 _k16 11 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
       ·exact _P fun z=>FQ.f16 _k16 0 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 1 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·exact _P fun z=>FQ.f16 _k16 12 m0 ezr erz J2 u7 Q3 J9 Q9 J4 un J1 m9 m3 u2 F0 m6 z
       ·exact _P fun z=>FQ.f16 _k15 15 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 13 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
       ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
      ·exact _P fun z=>FQ.f16 _k16 14 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·exact _P fun z=>FQ.f16 _k16 15 m0 ezr erz J2 m7 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 re z
       ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 13 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
       ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
      ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m2)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·exact _P fun z=>FQ.f16 _k16 16 m0 ezr erz J2 m7 J9 J4 J1 m9 m3 ut u2 F0 m2 m6 re z
       ·exact _P fun z=>FQ.f16 _k15 5 m0 ez erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 3 m0 ez J0 erz J2 k1 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k16 13 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut u2 F0 m2 z
       ·exact _P fun z=>FQ.f16 _k16 5 m0 ez J0 erz J2 m6 J9 Q9 J4 J1 m9 m3 ut F0 m2 J8 z
       ·exact _P fun z=>FQ.f16 _k15 9 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 m9 m3 ut F0 m2 J8 z
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f16 _k16 17 m0 ezr ez J0 J2 Q9 J1 m9 m3 u6 ut rb F0 m2 J8 m8 z
     ·exact _P fun z=>FQ.f16 _k16 18 m0 J0 erz J2 Q9 J4 Q7 J1 m9 m3 u6 ut u2 F0 m2 J8 z
     ·exact _P fun z=>FQ.f16 _k16 19 m0 ezr ez erz J2 Q3 Q9 un J1 m9 m3 u6 u2 F0 J8 Q8 z
     ·exact _P fun z=>FQ.f16 _k16 20 m0 ez J0 u3 erz J2 Q9 J4 J1 m9 m3 u6 ut u2 F0 m2 z
     ·exact _P fun z=>FQ.f16 _k16 21 m0 ezr ez J2 J3 un J1 m9 m3 u6 rb u2 F0 m2 J8 Q8 z
     ·exact _P fun z=>FQ.f16 _k16 22 m0 ezr ez erz J2 J3 Q3 un J1 m9 m3 u6 u2 F0 J8 Q8 z
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m1,m8⟩|⟨m1,m8,u3⟩
     ·rcases splitGap53 h.modT (by decide) (66) with m7|m7
      ·exact _P fun z=>FQ.f16 _k16 23 m0 Q5 ezr av erz J2 J9 Q9 J4 Q7 J1 m8 m3 m9 m7 F0 z
      ·exact _P fun z=>FQ.f16 _k17 0 m0 Q5 ezr J0 erz J2 J9 h.q.ha Q9 J4 un J1 m8 m3 m7 F0 z
     ·exact _P fun z=>FQ.f16 _k17 1 m0 Q5 ezr J0 av erz J2 Q9 J4 Q7 J1 m8 m3 u3 m9 F0 z
  ·rcases h.noGPay with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f8 _k7 6 m0 m2 h.so J0 h.b0 Q9 Q7 az hz.hw)
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 2 m0 Q5 ezr ez erz J2 J9 Q9 J4 J1 m8 m3 m9 az F0 hz.hw z
   ·rcases h.zeros60 with ⟨m5,m9⟩|⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·obtain ⟨m7,u7⟩:=compatibleZero67x2 (mix) m0 (by decide)
      exact _P fun z=>FQ.f16 _k17 3 m0 ezr ez erz J2 J9 Q9 J4 J1 u7 m3 m8 m2 az F0 hz.hw z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 4 m0 ezr ez J2 J3 Q3 J9 un J1 m8 m3 m2 F0 J8 m9 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 5 m0 J0 erz J2 J9 Q9 J4 Q7 J1 m8 m3 ut u5 F0 m5 J8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 6 m0 ezr ez erz J2 Q3 J9 Q9 un J1 m8 m3 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 7 m0 ez J0 u6 erz J2 J9 Q9 J4 J1 m8 m3 ut u5 F0 m5 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 8 m0 ezr ez J2 J3 Q3 J9 un J1 m8 m3 m2 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x2 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 9 m0 ezr ez erz J2 J3 Q3 J9 un J1 m8 m3 u5 F0 J8 Q8 z
  ·rcases h.noGPay with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f8 _k7 7 m2 h.so J0 h.b0 Q9 Q7 m0 az hz.hw)
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 10 Q5 ezr ez erz J2 J9 Q9 J4 J1 m3 m8 m0 m9 az F0 hz.hw z
   ·rcases h.zeros60 with ⟨m5,m9⟩|⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·obtain ⟨m7,u7⟩:=compatibleZero67x3 (mix) m0 (by decide)
      exact _P fun z=>FQ.f16 _k17 11 ezr ez erz J2 J9 Q9 J4 J1 m3 u7 m0 m8 m2 az F0 hz.hw z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 12 ezr ez J2 J3 Q3 J9 un J1 m3 m8 m0 m2 F0 J8 m9 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 13 J0 erz J2 J9 Q9 J4 Q7 J1 m3 m8 ut m0 u5 F0 m5 J8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 14 ezr ez erz J2 Q3 J9 Q9 un J1 m3 m8 m0 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 15 ez J0 u6 erz J2 J9 Q9 J4 J1 m3 m8 ut m0 u5 F0 m5 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 16 ezr ez J2 J3 Q3 J9 un J1 m3 m8 m0 m2 u5 F0 J8 Q8 z
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 17 ezr ez erz J2 J3 Q3 J9 un J1 m3 m8 m0 u5 F0 J8 Q8 z
  ·rcases compatibleZero67x4 (mix) m0 (by decide) with ⟨m2,u0,u4⟩|⟨m2,u0,u4⟩|⟨m2,u0⟩
   ·exact _P fun z=>FQ.f15 _k11 7 ez uv J2 kwz J3 J9 J1 Q6 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 8 ez uv J2 kwz J3 J1 Q6 u0 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 9 ez u0 uv J2 kwz J3 J9 J1 Q6 kz ut m3 m2 F0 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3,k8⟩|⟨m0,m3,k8⟩|⟨m0,m3⟩
  ·rcases hf with m2|m2
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·rcases h.fix with m1|⟨m1,m8,u3⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with m7|m7
      ·rcases step53 p (5069) with m6|m6
       ·rcases step53 w (-1286) with m4|m4
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 Q5 J0 ie Q9 J5 h.q.hK m4 m6)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with u9|u9
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 m4 J0 Q9 u9 h.q.hK m7 Q8)
         ·exact _P fun z=>FQ.f17 _k23 13 Q5 m3 m9 J0 av J2 J9 hg u9 ut h.q.hK m2 cm m7 F0 m1 Q8 z
       ·rcases step53 w (-1286) with m4|m4
        ·rcases step53 p (5073) with u9|u9
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 15 lf J0 Q9 h.q.hK m7 uk Q8 m4 u9 m1)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with k2|k2
          ·exact _P fun z=>FQ.f16 _k17 18 m3 m9 lf J0 J2 J9 hg ut k2 h.q.hK m2 cm m7 F0 m1 Q8 z
          ·exact _P fun z=>FQ.f16 _k17 19 m3 m9 lf J0 J2 J9 hg k2 ut m2 cm m7 F0 m1 Q8 m4 z
        ·rcases splitMultiple53 hb0 (by decide) (-49) with u9|u9
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 m4 J0 Q9 u9 h.q.hK m7 Q8)
         ·exact _P fun z=>FQ.f16 _k17 20 m6 m3 m9 J0 J2 J9 hg u9 ut h.q.hK m2 cm m7 F0 m1 Q8 z
      ·rcases h.bucket hg with m6|⟨m6,k1⟩|⟨m6,k1⟩|⟨m6,k1⟩
       ·exact _P fun z=>FQ.f17 _k23 14 m6 Q5 m3 m9 lf J0 av uv J2 J9 un h.q.hc m7 h.q.hK F0 m1 Q8 z
       ·exact _P fun z=>FQ.f17 _k23 15 m6 k1 Q5 m3 m9 lf J0 av uv J2 J9 ut h.q.hK m2 F0 m1 Q8 z
       ·exact _P fun z=>FQ.f17 _k23 16 m6 Q5 m3 m9 lf J0 av uv J2 J9 k1 ut h.q.hK m2 F0 m1 Q8 z
       ·exact _P fun z=>FQ.f17 _k23 17 Q5 m3 m9 lf J0 av uv J2 J9 ut m6 k1 h.q.hK m2 F0 m1 Q8 z
     ·exact _P fun z=>FQ.f17 _k23 18 Q5 m3 m9 u3 J0 J2 J9 J5 Q6 hg h.q.hK m2 cm F0 m8 uk Q8 z
    ·exact _P fun z=>FQ.f16 _k17 21 m3 F2 ie uv J2 m5 Q3 J9 Q6 hg u6 ut m2 cm F0 Q8 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·exact _P fun z=>FQ.f17 _k23 19 m3 m9 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 hg m0 cm F0 Q8 z
    ·exact _P fun z=>FQ.f17 _k23 20 m3 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 hg u6 m0 cm F0 Q8 z
  ·rcases hf with m2|m2
   ·rcases h.far1 hg more m0 with m5|m5
    ·obtain ⟨m1,m8,u3⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
     exact _P fun z=>FQ.f16 _k17 22 m0 F2 J0 uv J2 Q3 J9 Q6 hg m3 u3 ut m2 cm F0 Q8 z
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 3 m1 m5)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k17 23 m0 m8 F2 J0 uv J2 Q3 J9 Q6 m3 k0 m5 ut m2 F0 Q8 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k18 0 m0 m1 F2 J0 uv J2 Q3 J9 Q6 m3 k0 m8 ut m2 F0 Q8 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k18 1 m0 F2 ie uv J2 Q3 J9 Q6 m3 k0 ut m1 m8 m2 F0 Q8 z
   ·rcases h.far1 hg more m0 with m5|m5
    ·obtain ⟨m1,m8,u3⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
     exact _P fun z=>FQ.f17 _k23 21 m0 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 hg m3 u3 cm F0 Q8 z
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 3 m1 m5)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k23 22 m0 m8 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 m3 k0 m5 F0 Q8 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k23 23 m0 m1 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 m3 k0 m8 F0 Q8 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k24 0 m0 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q6 m3 k0 m1 m8 F0 Q8 z
  ·rcases id hp with m2|⟨m2,u0⟩|m2
   ·exact False.elim (FQ.f3 _k2 3 m0 m2)
   ·rcases compatibleFar67x2 (costs53 mix hp) m0 (by decide) with ⟨m5,m9,u6⟩|⟨m5,m9⟩
    ·exact _P fun z=>FQ.f16 _k18 2 her F2 uv J3 Q3 J9 u0 un Q6 u6 m0 k8 cm F0 gr Q8 z
    ·exact False.elim (FQ.f3 _k2 4 m2 m5)
   ·rcases compatibleFar67x2 (costs53 mix hp) m0 (by decide) with ⟨m5,m9,u6⟩|⟨m5,m9⟩
    ·exact False.elim (FQ.f3 _k2 4 m5 m2)
    ·exact _P fun z=>FQ.f17 _k24 1 Q5 her ie av uv J2 h.b0 Q3 J9 m9 m2 k8 cm F0 gr Q8 hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x3 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k24 2 Q5 her J0 av uv J2 J3 Q3 J9 k8 u0 m0 cm F0 gr Q8 hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x4 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k24 3 Q5 her J0 av uv J2 h.b0 Q3 J9 m3 u0 m0 cm F0 gr Q8 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q6:=h.pay.pos;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J1:=h.q.hc;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u1|u1
  ·specialize eqn2 u1
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 9 F2 av J3 Q3 J9 hL J5 Q9 J1 Q6 hg m8 wax1 hs m2 F0 m1 Q8 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 4 F2 ie uv J3 J9 hL J1 Q6 hg u7 wax1 ut hs m2 F0 m7 Q8 z
     ·obtain ⟨m7,u7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 6 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 10 F2 av J3 Q3 J9 J5 Q9 J1 Q6 hg u2 wax1 wax3 hs m2 F0 m1 Q8 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 5 F2 ie uv J3 J9 J1 Q6 hg k5 wax1 wax3 ut hs m2 F0 m7 Q8 z
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 7 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 11 F2 av J3 Q3 J9 J5 Q9 J1 Q6 hg u2 wax1 hs m2 wax3 F0 m1 Q8 z
    ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 6 u1 F2 ie uv J3 J9 J1 Q6 k5 wax1 ut hs wax3 m2 F0 m5 Q8 z
     ·obtain ⟨m7,u7,k0,k5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 8 hg m9 m7)
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 12 u1 F2 av ue J3 Q3 J9 un J1 Q6 rv hs m2 u3 wax2 lmu2 F0 Q8 z
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
     ·rcases step53 w (0) with m6|m6
      ·exact _P fun z=>FQ.f16 _k18 3 u1 hk ue J3 Q3 J9 J1 Q6 wax0 u3 wax2 F0 m7 uk re m6 z
      ·rcases h.uCases with m4|⟨m4,k4,n1,n8,n9⟩
       ·rcases step53 i (0) with u9|u9
        ·exact _P fun z=>FQ.f16 _k18 4 u1 m6 F2 Q3 J9 Q9 J1 Q6 hs wax0 u3 wax2 u9 F0 m4 Q8 z
        ·exact _P fun z=>FQ.f16 _k18 5 u1 hk u9 F2 Q3 J9 J1 Q6 wax0 u3 wax2 F0 m7 m4 Q8 re z
       ·rcases h.cash67 with u9|⟨u9,p8⟩
        ·exact False.elim (FQ.f1 _k0 0 k4 u9)
        ·exact _P fun z=>FQ.f17 _k24 7 u1 hk h.q.hv.2 ue J9 J1 Q6 m4 n1 wax0 u3 wax2 p8 F0 m7 uk Q8 z
     ·have vr:=hv m7
      rcases nearDiv53 nuq2 with m6|⟨m6,k1⟩
      ·exact _P fun z=>FQ.f17 _k24 8 u1 m7 F2 h.q.hv.2 Q3 J9 J1 Q6 hs wax0 u3 wax2 m2 F0 m6 p1 Q8 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with m4|m4
       ·exact False.elim (FQ.f2 _k1 9 vr m4 Q8)
       ·exact _P fun z=>FQ.f16 _k18 6 u1 m7 F2 J3 Q3 J9 J1 Q6 m4 hs wax0 u3 wax2 F0 p1 Q8 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m2|m2
   ·rcases nu with m5|m5
    ·exact _P fun z=>FQ.f19 _k30 4 y2 y F2 av J3 Q3 J9 hL J5 Q9 Q6 u1 hs m2 m5 cm lmu2 F0 Q8 z
    ·exact _P fun z=>FQ.f19 _k30 5 y2 y F2 av J3 Q3 J9 un Q6 u1 rv hs m2 m5 cm lmu2 F0 Q8 re z
   ·rcases nearDiv53 nuq2 with m5|⟨m5,m9⟩
    ·rcases nu with m1|m1
     ·exact _P fun z=>FQ.f19 _k30 6 y2 y F2 av J3 Q3 J9 J5 Q9 Q6 u1 hs m1 m2 cm lmu F0 m5 Q8 z
     ·exact _P fun z=>FQ.f18 _k29 13 y2 y F2 ie uv Q3 J9 Q6 u1 ut hs m2 m1 cm lmu2 F0 m5 Q8 z
    ·rcases nu with m1|m1
     ·exact _P fun z=>FQ.f19 _k30 7 y2 y F2 av ue J3 Q3 J9 J5 un Q6 u1 hs m1 m9 cm lmu F0 Q8 z
     ·exact _P fun z=>FQ.f18 _k29 14 y2 y F2 uv ue J3 J9 Q6 u1 rv ut hs m5 m9 m1 cm F0 Q8 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F1:=h.b0;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u1|⟨u1,k3⟩|⟨u1,k3⟩|⟨u1,k3⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·exact False.elim (FQ.f8 _k7 9 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k24 9 wax0 high.eq F2 av hw la F1 J9 wax1 Q9 J1 Q6 hg u4 wax2 ut Q8 z
   ·obtain ⟨m2,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with m5|⟨m5,m9,u6,u5,p4⟩
    ·rcases step53 r (115) with m1|m1
     ·rcases step53 i (0) with m7|m7
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 16 wax0 high.eq F2 F1 Q9 J5 hg m7 m1)
      ·rcases step53 r (114) with m6|m6
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 17 wax0 high.eq F2 J0 F1 Q9 J5 hg m6)
       ·rcases step53 k (69) with m4|m4
        ·exact False.elim (FQ.f6 _k5 1 wax0 m6 F2 J0 F1 Q9 m4)
        ·exact _P fun z=>FQ.f16 _k18 7 m2 u1 m7 m6 m4 J0 J2 Q3 J9 J1 Q6 u0 wax1 F0 m5 Q8 z
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases h.highCash64 high with ⟨m6,k1⟩|m6|⟨m6,k1,p0,p3⟩|⟨m6,k1,p0,p3⟩
       ·exact _P fun z=>FQ.f16 _k18 8 wax0 u1 m1 F2 J2 J3 J9 J1 Q6 m6 u0 wax1 F0 m7 m5 Q8 z
       ·exact _P fun z=>FQ.f17 _k24 10 wax0 u1 high.eq m1 J2 J3 Q3 J9 J1 Q6 u0 wax1 F0 m6 m7 m5 Q8 z
       ·exact _P fun z=>FQ.f17 _k24 11 wax0 high.eq F2 J2 J3 Q3 J9 J1 Q6 hg k1 u0 wax1 F0 m7 m5 Q8 z
       ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq F2 J0 hw F1 Q9 hg p0 Q8)
      ·rcases step53 r (116) with m6|m6
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 wax0 high.eq u7 hg k5 m6)
       ·exact _P fun z=>FQ.f17 _k24 12 wax0 u1 u7 m7 high.eq m6 J2 J3 Q3 J9 J1 Q6 u0 wax1 F0 m5 Q8 z
    ·exact _P fun z=>FQ.f17 _k24 13 wax0 high.eq F2 uv J2 J3 J9 J1 Q6 hg m9 u6 u0 wax1 F0 um Q8 z
   ·obtain ⟨m2,u0,u4,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k24 14 wax0 high.eq F2 av la J3 F1 J9 wax1 Q9 J1 Q6 hg u8 wax3 ut Q8 z
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m5|⟨m5,m9,u6,u5,p4⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with m1|m1
     ·exact _P fun z=>FQ.f17 _k24 15 wax0 high.eq av la J2 F1 Q3 J9 J5 J1 Q6 hg wax2 u4 m1 m5 Q8 z
     ·exact _P fun z=>FQ.f17 _k24 16 wax0 u1 high.eq F2 uv la J2 J3 Q3 J9 J1 Q6 wax2 u4 m1 m5 Q8 z
    ·exact _P fun z=>FQ.f17 _k24 17 wax0 high.eq F2 uv J2 J3 J9 J1 Q6 hg m9 u6 wax2 u4 F0 um Q8 z
   ·rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
    ·rcases h.cash67 with m5|⟨m5,m9⟩
     ·exact False.elim (FQ.f1 _k0 0 m2 m5)
     ·obtain ⟨m1,m8,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases splitGap53 h.modT (by decide) (46) with m6|m6
       ·exact _P fun z=>FQ.f17 _k24 18 wax0 u1 high.eq lm Q5 av J9 wax1 J5 J1 u3 wax2 m9 m6 F0 m7 Q8 z
       ·exact _P fun z=>FQ.f17 _k24 19 wax0 u1 high.eq lm Q5 J0 av J9 wax1 Q9 J1 u3 wax2 m6 F0 Q8 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 m2 p2)
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with m1|m1
     ·exact _P fun z=>FQ.f17 _k24 20 wax0 u1 high.eq J0 u0 J9 wax1 Q9 J1 u6 wax2 ut u4 u8 F0 m2 m1 z
     ·exact _P fun z=>FQ.f17 _k24 21 wax0 u1 high.eq m1 av Q3 J9 wax1 un J1 u6 wax2 u4 u8 F0 Q8 high.w2 z
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m1|⟨m1,m8,u3,u2,p6,n0⟩
     ·exact _P fun z=>FQ.f17 _k24 22 wax0 u1 high.eq lm J9 wax1 J5 J1 u0 u6 wax2 ut u8 F0 m2 m1 Q8 z
     ·exact False.elim (FQ.f6 _k5 0 m1 m8 J3 u4 Q8 high.w2)
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 23 wax0 u1 high.eq lm ie J9 wax1 Q9 J1 u6 wax2 ut u0 u8 F0 m2 Q8 z
    ·obtain ⟨m5,m9,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k25 0 wax0 u1 high.eq lm J0 ie J9 wax1 Q9 J1 u6 wax2 ut u0 u8 F0 m2 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
     ·rcases h.cash67 with m5|⟨m5,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m5)
      ·obtain ⟨m1,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k25 1 u1 high.eq lm Q5 J0 av uv J2 J9 J1 m8 y7 wax0 m9 F0 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 2 u1 high.eq J0 J2 J9 Q9 J1 m9 y7 ut wax0 u4 u8 F0 m2 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 3 u1 high.eq lm ie J2 J9 J1 m9 y7 ut high.w5 wax0 u8 F0 m2 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 4 u1 high.eq lm J0 ie J2 J9 Q9 J1 m9 y7 ut wax0 u0 u8 F0 m2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 5 u1 high.eq lm ie J2 J9 Q9 J1 m9 y7 ut wax0 u0 u8 F0 m2 Q8 z
    ·rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
     ·rcases h.cash67 with m5|⟨m5,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m5)
      ·obtain ⟨m1,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k25 6 u1 high.eq lm Q5 J0 av uv J2 J9 J1 wax1 m8 ge8 m9 F0 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 7 u1 high.eq J0 J2 J9 Q9 J1 wax1 m9 ut ge8 u4 u8 F0 m2 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 8 u1 high.eq lm ie J2 J9 J1 wax1 m9 ut high.w5 ge8 u8 F0 m2 Q8 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 9 u1 high.eq lm ie J2 J9 Q9 J1 wax1 m9 ut ge8 u0 u8 F0 m2 Q8 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 9 u1 high.eq lm ie J2 J9 Q9 J1 wax1 m9 ut ge8 u0 u8 F0 m2 Q8 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u1 with m2|⟨m2,u0⟩|m2
   ·exact _P fun z=>FQ.f17 _k25 10 u1 high.eq k3 F2 av la J2 J3 F1 J9 Q9 Q6 y2 y ut m2 Q8 z
   ·exact _P fun z=>FQ.f17 _k25 11 m2 u1 high.eq k3 F2 av la J3 F1 J9 u0 Q9 Q6 y2 y ut Q8 z
   ·rcases h.mains60 high with ⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5,p4⟩|⟨m5,m9,u6,u5,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with m6|m6
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 u1 lm J0 Q9 J5 m6 Q8)
       ·rcases h.uCases with m4|⟨m4,k4,n1,n8,n9⟩
        ·rcases step53 T (99) with u9|u9
         ·rcases splitGap53 h.modT (by decide) (24) with k2|k2
          ·rcases step53 p (30) with k6|k6
           ·rcases step53 b (0) with k9|k9
            ·exact _P fun z=>FQ.f17 _k25 12 u1 high.eq k3 lm Q5 J2 J9 y2 y m2 m6 m8 k2 k9 m7 m4 k6 z
            ·exact _P fun z=>FQ.f17 _k25 13 u1 high.eq k3 lm k9 J2 J9 y2 y m2 m6 m8 k2 F0 m7 m4 Q8 z
           ·rcases step53 b (0) with k9|k9
            ·rcases splitGap53 h.modT (by decide) (22) with n2|n2
             ·exact _P fun z=>FQ.f17 _k25 14 u1 high.eq k3 lm J2 J3 J9 y2 y m2 m6 m8 n2 k9 m7 m4 Q8 z
             ·exact _P fun z=>FQ.f17 _k25 15 u1 high.eq k3 lm Q5 J2 J9 y2 y m2 m6 n2 m8 k9 m7 m4 Q8 z
            ·exact _P fun z=>FQ.f17 _k25 16 u1 high.eq k3 lm k9 k6 J2 J9 y2 y m2 m6 m8 F0 m7 m4 Q8 z
          ·exact False.elim (FQ.f2 _k1 10 un k2 u9)
         ·rcases step53 k (180) with k2|k2
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 20 high.eq u1 lm J0 ie Q9 m2 k2)
          ·rcases step53 p (27) with k6|k6
           ·rcases step53 b (0) with k9|k9
            ·exact _P fun z=>FQ.f17 _k25 17 u1 high.eq k3 lm Q5 k2 u9 J2 J9 y2 y m6 k9 m7 m4 Q8 k6 z
            ·exact _P fun z=>FQ.f17 _k25 18 u1 high.eq k3 lm Q5 k9 k2 J2 J9 y2 y m6 m8 F0 m7 m4 Q8 z
           ·exact _P fun z=>FQ.f17 _k25 19 u1 high.eq k3 lm Q5 k6 u9 J2 J9 y2 y m2 m6 F0 m7 m4 Q8 z
        ·rcases splitGap53 h.q.hp (by decide) (85) with u9|u9
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 u1 lm J0 Q9 n1 u9 Q8)
         ·exact _P fun z=>FQ.f17 _k25 20 u1 high.eq k3 Q5 J0 ie J2 J9 y2 y m2 u9 high.w5 m8 F0 m7 um z
      ·exact False.elim (FQ.f1 _k0 0 m5 p2)
    ·rcases splitGap53 h.q.hp (by decide) (84) with m1|m1
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 u1 lm J0 Q9 J5 m1 Q8)
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases step53 a (0) with m6|m6
       ·exact _P fun z=>FQ.f17 _k25 21 u1 high.eq k3 lm J2 J9 y2 y m2 m1 ut u5 F0 m5 m6 m7 high.w2 z
       ·rcases step53 p (158) with m4|m4
        ·exact _P fun z=>FQ.f17 _k25 22 u1 high.eq k3 J0 J2 m9 J9 Q9 y2 y m2 ut u5 F0 m5 Q8 m4 z
        ·exact _P fun z=>FQ.f17 _k25 23 u1 high.eq k3 m6 m4 J0 J2 J9 y2 y m2 ut u6 F0 m5 m7 Q8 z
      ·exact _P fun z=>FQ.f17 _k26 0 u1 u7 m7 high.eq k3 J0 J2 Q3 J9 y2 y m2 u5 F0 p1 Q8 high.w2 z
    ·rcases h.vCases with m1|⟨m1,m8,u3,u2,p6,n0⟩
     ·rcases step53 b (0) with m7|m7
      ·rcases step53 i (0) with m6|m6
       ·rcases step53 k (181) with m4|m4
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 high.eq u1 lm m9 m2 m6 m1 m4)
        ·exact _P fun z=>FQ.f17 _k26 1 u1 high.eq k3 lm m4 J2 J3 J9 J5 y2 y ut u5 m7 m5 m1 Q8 z
       ·exact False.elim (FQ.f3 _k2 5 m6 m9 m1 Q8)
      ·exact False.elim (FQ.f4 _k3 0 m7 m9 F0 m1 Q8)
     ·exact False.elim (FQ.f6 _k5 0 m1 m8 J3 u6 Q8 high.w2)
    ·exact _P fun z=>FQ.f17 _k26 2 u1 high.eq k3 lm ie J2 J9 Q9 y2 y m2 ut m9 u5 F0 m5 Q8 z
    ·exact _P fun z=>FQ.f17 _k26 3 u1 high.eq k3 lm J0 ie J2 J9 Q9 y2 y m2 ut m9 u5 F0 m5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u1 with m2|⟨m2,u0,u4⟩|m2
   ·exact _P fun z=>FQ.f17 _k26 4 u1 high.eq F2 av la J2 J3 F1 J9 Q9 Q6 y2 y k3 ut m2 Q8 z
   ·exact _P fun z=>FQ.f17 _k26 5 m2 u1 high.eq lm F2 av la J3 F1 J9 u0 Q6 y2 y k3 ut Q8 z
   ·exact _P fun z=>FQ.f17 _k26 6 u1 high.eq lm Q5 J0 av J2 Q3 J9 J5 y2 y m2 k3 F0 Q8 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k26 7 high.eq lm F2 av la J2 J3 J9 Q6 y2 y ut u1 k3 F0 Q8 high.w2 z
theorem cashG32x68p0e0e53e45e:MixRules62 .psi 32 ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J4:=h.q.hr;have J5:=h.q.ha;have J8:=h.limit;have J9:=h.cz;have F0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m0,m3,k8,p5⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3⟩
  ·rcases compatibleZero67x0 (mix) m0 (by decide) with ⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩
   ·exact _P fun z=>FQ.f15 _k11 10 ezr erz kwz J3 Q3 J9 m3 p5 u8 J4 Q7 J1 Q6 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 11 ezr erz kwz J3 Q3 m3 p5 J4 Q7 J1 Q6 u8 k7 F0 uk z
  ·rcases compatibleZero67x1 (mix) m0 (by decide) with ⟨m2,u0⟩|⟨m2,u0,u4⟩
   ·rcases h.noGPay with m5|⟨m5,m9⟩|m5
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·rcases h.cash67 with m7|⟨m7,u7⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m7)
      ·exact _P fun z=>FQ.f16 _k18 9 m0 m5 ezr erz J2 J9 J5 Q9 J4 Q7 J1 Q6 u0 m3 u7 F0 z
     ·exact _P fun z=>FQ.f16 _k18 10 m0 m5 h.so J0 J2 J9 Q9 Q7 J1 Q6 u0 m3 ut m1 J8 m8 z
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m1)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k18 11 m0 u3 erz J2 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m7 z
      ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 13 m0 J0 erz J2 u7 m7 J9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 14 m0 J0 u3 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 z
      ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m1)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k18 17 m0 m5 ezr erz J2 Q3 J9 J4 un Q7 J1 u0 m3 u2 F0 m7 z
      ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 u7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 19 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
      ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
     ·exact _P fun z=>FQ.f16 _k18 20 m0 J0 u3 erz J2 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases h.zero67 with m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m1)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k18 21 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 22 m0 J0 erz J2 m4 J9 J4 Q7 J1 u0 m3 ut F0 m1 J8 m7 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k18 21 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·exact _P fun z=>FQ.f16 _k19 0 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k18 21 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k18 21 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m7
       exact False.elim (FQ.f7 _k6 0 m0 m7 m5 J0 u3 Q7 vr vw)
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases h.zero67 with m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m1)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 1 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 22 m0 J0 erz J2 m4 J9 J4 Q7 J1 u0 m3 ut F0 m1 J8 m7 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 1 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·exact _P fun z=>FQ.f16 _k19 3 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 1 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 1 m0 m5 erz J2 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m7
       exact False.elim (FQ.f7 _k6 0 m0 m7 m5 J0 u3 Q7 vr vw)
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·exact _P fun z=>FQ.f16 _k19 4 m0 Q5 ezr av erz J2 J9 Q9 J4 Q7 J1 Q6 u0 m3 m8 F0 z
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·rcases h.cash67 with m7|⟨m7,u7⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m7)
      ·exact _P fun z=>FQ.f16 _k19 5 m0 ezr J0 av erz J2 J9 Q9 J4 Q7 J1 u0 m3 u7 m5 F0 z
     ·exact _P fun z=>FQ.f16 _k19 6 m0 ezr J0 uv J2 Q3 J9 un Q7 J1 u0 m3 m5 F0 J8 m8 z
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m1)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k18 11 m0 u3 erz J2 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m7 z
      ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k19 7 m0 ezr J0 erz J2 m7 Q3 J9 J4 Q7 J1 u0 m3 ut F0 J8 z
      ·exact _P fun z=>FQ.f16 _k18 14 m0 J0 u3 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 z
      ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
     ·rcases h.zero67plus with m7|m7|m7|m7|⟨m7,u7⟩|m7|m7|m7
      ·exact False.elim (FQ.f1 _k0 0 m7 m1)
      ·exact False.elim (FQ.f3 _k2 0 m8 m7)
      ·exact _P fun z=>FQ.f16 _k19 8 m0 ezr erz J2 J3 Q3 J9 J4 un Q7 J1 u0 m3 u2 F0 m7 z
      ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 u7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 19 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
      ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m7 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
     ·exact _P fun z=>FQ.f16 _k18 20 m0 J0 u3 erz J2 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases h.zero67 with m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m1)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 9 m0 erz J2 m6 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 22 m0 J0 erz J2 m4 J9 J4 Q7 J1 u0 m3 ut F0 m1 J8 m7 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 10 m0 erz J2 k1 m6 J9 J4 Q7 J1 u0 m3 ut F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·exact _P fun z=>FQ.f16 _k19 0 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 11 m0 erz J2 m6 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 12 m0 erz J2 m6 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 23 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m7
       exact _P fun z=>FQ.f16 _k19 13 m0 u7 m7 J2 J3 Q3 J9 Q7 J1 vr u0 m3 m5 u2 F0 p1 z
     ·rcases h.vCases with m7|⟨m7,u7,k0,k5,p2,p1⟩
      ·rcases h.zero67 with m6|m6|m6|⟨m6,k1⟩|m6|m6|m6
       ·exact False.elim (FQ.f1 _k0 0 m6 m1)
       ·exact False.elim (FQ.f3 _k2 0 m8 m6)
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 14 m0 erz J2 m6 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 22 m0 J0 erz J2 m4 J9 J4 Q7 J1 u0 m3 ut F0 m1 J8 m7 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 15 m0 erz J2 k1 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·exact _P fun z=>FQ.f16 _k19 3 m0 J0 erz J2 m6 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 16 m0 erz J2 m6 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
       ·rcases h.zero67plus with m4|m4|m4|m4|⟨m4,k4⟩|m4|m4|m4
        ·exact False.elim (FQ.f1 _k0 0 m4 m1)
        ·exact False.elim (FQ.f3 _k2 0 m8 m4)
        ·exact _P fun z=>FQ.f16 _k19 17 m0 erz J2 m6 J9 J4 Q7 J1 u0 m3 ut u2 F0 m1 m4 m7 z
        ·exact _P fun z=>FQ.f16 _k18 12 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 18 m0 J0 erz J2 k4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k19 2 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut u2 F0 m1 z
        ·exact _P fun z=>FQ.f16 _k18 15 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
        ·exact _P fun z=>FQ.f16 _k18 16 m0 J0 erz J2 m4 J9 Q9 J4 Q7 J1 u0 m3 ut F0 m1 J8 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m7
       exact _P fun z=>FQ.f16 _k19 18 m0 u7 m7 J2 J3 Q3 J9 Q7 J1 vr u0 m3 u2 F0 p1 vw z
   ·rcases h.noGPay with m5|⟨m5,m9⟩|m5
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·rcases h.cash67 with m7|⟨m7,u7⟩
      ·exact False.elim (FQ.f1 _k0 0 m1 m7)
      ·exact _P fun z=>FQ.f16 _k19 19 m0 m5 ezr erz J2 J5 Q9 J4 Q7 J1 Q6 u0 m3 u4 u7 F0 z
     ·exact _P fun z=>FQ.f16 _k19 20 m0 m5 h.so J0 J2 Q9 Q7 J1 Q6 u0 m3 u4 ut m1 J8 m8 z
     ·exact _P fun z=>FQ.f16 _k19 21 m0 J0 erz J2 Q9 J4 Q7 J1 u0 m3 u4 ut u2 F0 m1 J8 z
     ·exact _P fun z=>FQ.f16 _k19 22 m0 ezr J0 erz J2 Q3 J4 Q7 J1 u0 m3 u4 ut u2 F0 J8 z
     ·exact _P fun z=>FQ.f16 _k19 23 m0 J0 u3 erz J2 Q9 J4 Q7 J1 u0 m3 u4 ut u2 F0 m1 z
     ·exact _P fun z=>FQ.f16 _k20 0 m0 m5 ezr J0 erz J2 Q3 un Q7 J1 u0 m3 u4 u2 F0 J8 z
     ·exact _P fun z=>FQ.f16 _k20 1 m0 m5 ezr J0 erz J2 Q3 un Q7 J1 u0 m3 u4 u2 F0 J8 z
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·exact _P fun z=>FQ.f16 _k20 2 m0 Q5 ezr av erz J2 Q9 J4 Q7 J1 Q6 u0 m3 u4 m8 F0 z
    ·rcases h.zeros60 with ⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩|⟨m1,m8,u3,u2⟩
     ·exact _P fun z=>FQ.f16 _k20 3 m0 ezr m8 J0 erz J2 J5 Q9 Q7 J1 u0 m3 u4 m5 az F0 z
     ·exact _P fun z=>FQ.f16 _k20 4 m0 ezr J0 uv J2 Q3 un Q7 J1 u0 m3 u4 m5 F0 J8 m8 z
     ·exact _P fun z=>FQ.f16 _k19 21 m0 J0 erz J2 Q9 J4 Q7 J1 u0 m3 u4 ut u2 F0 m1 J8 z
     ·exact _P fun z=>FQ.f16 _k19 22 m0 ezr J0 erz J2 Q3 J4 Q7 J1 u0 m3 u4 ut u2 F0 J8 z
     ·exact _P fun z=>FQ.f16 _k19 23 m0 J0 u3 erz J2 Q9 J4 Q7 J1 u0 m3 u4 ut u2 F0 m1 z
     ·exact _P fun z=>FQ.f16 _k20 5 m0 ezr J0 erz J2 Q3 un Q7 J1 u0 m3 u4 m5 u2 F0 J8 z
     ·exact _P fun z=>FQ.f16 _k20 6 m0 ezr J0 erz J2 Q3 un Q7 J1 u0 m3 u4 m5 u2 F0 J8 z
  ·obtain ⟨m2,u0⟩:=compatibleZero67x2 (mix) m0 (by decide)
   rcases h.fix with m5|⟨m5,m9,u6⟩
   ·rcases h.noGPay with m1|⟨m1,m8⟩|m1
    ·exact _P fun z=>FQ.f16 _k20 7 m0 m1 J0 erz J2 J9 Q9 Q7 J1 Q6 u0 m3 ut az F0 m5 z
    ·exact False.elim (FQ.f1 _k0 0 m1 m5)
    ·exact _P fun z=>FQ.f16 _k20 8 m0 J0 erz J2 J9 J5 Q9 J4 Q7 J1 u0 m3 ut m1 F0 m5 z
   ·rcases h.cash67 with m1|⟨m1,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m5 m1)
    ·exact _P fun z=>FQ.f16 _k20 9 m0 Q5 ezr J0 erz J2 J9 J5 Q9 J4 Q7 J1 u0 m3 m8 F0 z
  ·rcases h.fix with m2|⟨m2,u0,u4⟩
   ·obtain ⟨m5,m9⟩:=compatibleZero67x3 (mix) m0 (by decide)
    exact _P fun z=>FQ.f15 _k11 12 J0 erz J2 J9 Q9 J4 Q7 J1 m3 m9 ut m0 rb F0 m2 z
   ·rcases h.cash67 with m5|⟨m5,m9⟩
    ·exact False.elim (FQ.f1 _k0 0 m2 m5)
    ·obtain ⟨m1,m8⟩:=compatibleZero67x3 (mix) m0 (by decide)
     exact _P fun z=>FQ.f16 _k20 10 Q5 ezr J0 erz J2 J9 J5 Q9 J4 Q7 J1 m3 m8 m0 m9 F0 z
  ·rcases compatibleZero67x4 (mix) m0 (by decide) with ⟨m2,u0,u4⟩|⟨m2,u0,u4⟩|⟨m2,u0⟩
   ·exact _P fun z=>FQ.f15 _k11 13 J0 uv J2 kwz J9 Q7 J1 Q6 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 14 J0 uv J2 kwz Q7 J1 Q6 u0 u4 kz ut m3 m0 F0 uk z
   ·exact _P fun z=>FQ.f15 _k11 15 u0 J0 uv J2 kwz J9 Q7 J1 Q6 kz ut m3 m2 F0 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q9:=h.q.hv.1;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m0,m3⟩|⟨m0,m3⟩|⟨m0,m3,k8⟩|⟨m0,m3,k8⟩|⟨m0,m3⟩
  ·rcases hf with m2|m2
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·exact _P fun z=>FQ.f17 _k26 8 Q5 m3 m9 h.q.hv.2 ie av J2 J3 Q3 J9 un Q6 hg m2 cm F0 uk z
    ·exact _P fun z=>FQ.f16 _k20 11 m3 F2 ie J2 m5 J3 J9 Q7 Q6 hg u6 ut m2 cm F0 um z
   ·rcases compatibleFar67x0 (costs53 mix hp) m0 (by decide) with ⟨m5,m9⟩|⟨m5,m9,u6⟩
    ·exact _P fun z=>FQ.f17 _k26 9 m3 m9 m2 F2 ie av J2 J3 Q3 J9 Q9 un Q6 hg m0 cm F0 z
    ·exact _P fun z=>FQ.f17 _k26 10 m3 m2 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 hg u6 m0 cm F0 z
  ·rcases h.far1 hg more m0 with m2|m2
   ·obtain ⟨m5,m9,u6⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
    rcases hf with m1|m1
    ·exact _P fun z=>FQ.f16 _k20 12 m0 F2 ie J2 J3 J9 Q7 Q6 hg m3 u6 ut m1 cm F0 um z
    ·exact _P fun z=>FQ.f17 _k26 11 m0 m1 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 hg m3 u6 cm F0 z
   ·rcases hf with m5|m5
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 4 m1 m2)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k20 13 m0 m8 F2 ie J2 J3 J9 Q7 Q6 m3 k0 m2 ut m5 F0 um z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k20 14 m0 m1 F2 ie J2 J3 J9 Q7 Q6 m3 k0 m8 ut m5 F0 um z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f16 _k20 15 m0 F2 ie J2 J3 J9 Q7 Q6 m3 k0 ut m1 m8 m5 F0 um z
    ·rcases h.bucket hg with m1|⟨m1,m8⟩|⟨m1,m8⟩|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 4 m1 m2)
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k26 12 m0 m8 m5 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m2 F0 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k26 13 m0 m1 m5 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m8 F0 z
     ·obtain ⟨m7,u7,k0⟩:=compatibleFar67x1 (costs53 mix hp) m0 (by decide)
      exact _P fun z=>FQ.f17 _k26 14 m0 m5 F2 av J2 J3 Q3 J9 J5 Q9 Q7 Q6 m3 k0 m1 m8 F0 z
  ·rcases compatibleFar67x2 (costs53 mix hp) m0 (by decide) with ⟨m2,u0,u4⟩|⟨m2,u0⟩
   ·exact _P fun z=>FQ.f16 _k20 16 F2 ie J3 J9 u0 Q7 Q6 hg u4 m0 ut k8 cm F0 gr um z
   ·exact _P fun z=>FQ.f17 _k26 15 Q5 her ie av uv J2 J3 J9 u0 ut m2 k8 cm F0 gr um hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x3 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k26 16 Q5 her ie av uv J2 J3 J9 k8 u0 ut m0 cm F0 gr um hw z
  ·obtain ⟨m2,u0⟩:=compatibleFar67x4 (costs53 mix hp) m0 (by decide)
   exact _P fun z=>FQ.f17 _k26 17 Q5 her ie av uv J2 h.b0 J9 m3 u0 ut m0 cm F0 gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q9:=h.q.hv.1;have J1:=h.q.hc;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u1|u1
  ·specialize eqn2 u1
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn u1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 15 F2 av J3 Q3 J9 hL J5 Q9 Q7 J1 Q6 hg m8 wax1 hs m2 F0 m1 z
    ·obtain ⟨m1,m8⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 18 F2 ie J3 J9 hL Q7 J1 Q6 hg m8 wax1 ut hs m2 F0 m1 um z
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 16 F2 av J3 Q3 J9 J5 Q9 Q7 J1 Q6 hg u2 wax1 wax3 hs m2 F0 m1 z
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 19 F2 ie J3 J9 Q7 J1 Q6 hg u2 wax1 wax3 ut hs m2 F0 m1 um z
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 17 F2 av J3 Q3 J9 J5 Q9 Q7 J1 Q6 hg u2 wax1 hs m2 wax3 F0 m1 z
    ·obtain ⟨m1,m8,u3,u2⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 20 F2 ie J3 J9 Q7 J1 Q6 hg u2 wax1 ut hs wax3 m2 F0 m1 um z
   ·rcases nu2 with m2|m2
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 18 u1 F2 ie J3 Q3 J9 J5 un Q7 J1 Q6 ur hs m2 u3 wax2 lmu2 F0 z
    ·obtain ⟨m1,m8,u3⟩:=eqn2
     exact _P fun z=>FQ.f16 _k20 17 u1 F2 ie J3 Q3 J9 un Q7 J1 Q6 ur hs wax0 u3 wax2 F0 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m2|m2
   ·rcases nu with m5|m5
    ·exact _P fun z=>FQ.f19 _k30 8 y2 y F2 av J3 Q3 J9 hL J5 Q9 Q7 Q6 u1 hs m2 m5 cm lmu2 F0 z
    ·exact _P fun z=>FQ.f19 _k30 9 y2 y F2 ie av J3 Q3 J9 J5 Q7 Q6 u1 ur hs m2 m5 cm lmu2 F0 z
   ·rcases nu with m5|m5
    ·exact _P fun z=>FQ.f19 _k30 10 y2 y F2 av J3 Q3 J9 J5 Q9 Q7 Q6 u1 hs m5 m2 cm lmu2 lmu F0 z
    ·exact _P fun z=>FQ.f18 _k29 19 y2 y F2 ie J3 Q3 J9 Q7 Q6 u1 rv ur hs m2 m5 cm lmu2 F0 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q3:=h.pay.pole.1;have Q5:=h.pay.floor;have Q6:=h.pay.pos;have Q7:=h.q.he.1;have Q8:=h.q.he.2;have Q9:=h.q.hv.1;have J0:=h.q.hv.2;have J1:=h.q.hc;have J2:=h.q.hL;have J3:=h.q.hi;have J5:=h.q.ha;have J9:=h.cz;have F0:=h.bi;have F1:=h.b0;have F2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u1|⟨u1,k3⟩|⟨u1,k3⟩|⟨u1,k3⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 10 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq F2 J0 hw F1 Q9 J5 hg)
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 21 wax0 high.eq F2 ie av hw la F1 Q3 J9 wax1 Q9 J1 Q6 hg u4 wax2 z
   ·obtain ⟨m2,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with m5|m5
    ·rcases step53 r (28) with m1|m1
     ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq F2 J0 F1 Q9 J5 hg m1)
     ·exact _P fun z=>FQ.f17 _k26 22 wax0 high.eq m1 F2 av la J2 F1 J9 Q9 J1 Q6 hg u0 wax1 ut m5 z
    ·rcases h.uCases with m1|⟨m1,m8,u3,u2,p6⟩
     ·exact _P fun z=>FQ.f16 _k20 18 wax0 u1 F2 ie J2 J3 Q3 J9 Q7 J1 Q6 u0 wax1 m5 F0 m1 z
     ·rcases step53 r (30) with m7|m7
      ·exact False.elim (FQ.f9 _k8 1 wax0 high.eq F2 ie F1 Q9 u3 hg m5 m7)
      ·exact _P fun z=>FQ.f16 _k20 19 wax0 u1 m7 F2 uv J2 J3 J9 Q7 J1 Q6 m1 m8 u0 wax1 F0 z
   ·obtain ⟨m2,u0,u4,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 23 wax0 high.eq F2 av la J3 F1 Q3 J9 wax1 Q9 Q7 J1 Q6 hg u8 wax3 z
   ·obtain ⟨m2,u0,u4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with m5|m5
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact False.elim (FQ.f9 _k8 2 wax0 high.eq F2 J0 F1 Q9 J5 hg m1 Q8)
     ·exact False.elim (FQ.f9 _k8 3 wax0 high.eq F2 ie F1 Q9 J5 hg m1 m5)
    ·rcases h.uCases with m1|⟨m1,m8,u3,u2,p6⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with m7|m7
      ·rcases h.vCases with m6|⟨m6,k1,p0,p3,p7,n3⟩
       ·exact _P fun z=>FQ.f17 _k27 0 wax0 high.eq m5 la J2 J3 F1 Q3 J9 J1 Q6 hg wax2 u4 m7 m6 m1 z
       ·exact False.elim (FQ.f6 _k5 2 wax0 high.eq k1 hg p3 m7 Q8)
      ·rcases step53 w (42) with m6|m6
       ·exact _P fun z=>FQ.f16 _k20 20 wax0 u1 ie J2 J3 Q3 J9 Q7 J1 Q6 wax2 u4 m7 F0 m1 m6 z
       ·rcases step53 k (21) with m4|m4
        ·exact _P fun z=>FQ.f16 _k20 21 wax0 u1 F2 ie J2 F1 Q3 J9 Q9 J1 Q6 wax2 u4 m7 m4 m1 z
        ·exact _P fun z=>FQ.f16 _k20 22 wax0 u1 m4 m6 F2 ie J2 J3 Q3 J9 J1 Q6 wax2 u4 F0 m1 z
     ·rcases step53 k (21) with m7|m7
      ·rcases step53 e (0) with m6|m6
       ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq F2 ie F1 Q9 u3 hg m7 m6)
       ·exact _P fun z=>FQ.f17 _k27 1 wax0 high.eq m6 F2 J2 F1 J9 Q9 J1 Q6 m8 u3 hg wax2 u4 m7 um z
      ·rcases h.fix with m6|⟨m6,k1,p0⟩
       ·exact False.elim (FQ.f1 _k0 0 m8 m6)
       ·rcases h.cash67 with m4|⟨m4,k4⟩
        ·exact False.elim (FQ.f1 _k0 0 m8 m4)
        ·rcases step53 r (24) with u9|u9
         ·exact False.elim (FQ.f5 _k4 0 wax0 high.eq m7 u3 hg u9)
         ·exact _P fun z=>FQ.f17 _k27 2 wax0 u1 high.eq m7 u9 J2 J3 J9 Q7 J1 Q6 wax2 u4 k4 F0 k1 um z
   ·obtain ⟨m2,u0,u4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5,p4⟩|⟨m5,m9,u6,u5,p4⟩
    ·rcases h.cash67 with m1|⟨m1,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m5 m1)
     ·rcases splitGap53 h.q.hp (by decide) (10) with m7|m7
      ·exact _P fun z=>FQ.f17 _k27 3 wax0 u1 lm av J9 wax1 J5 Q9 J1 Q6 u4 wax2 m8 m7 F0 Q8 high.w2 z
      ·rcases h.uCases with m6|⟨m6,k1,p0,p3,p7⟩
       ·rcases splitGap53 h.modT (by decide) (10) with m4|m4
        ·rcases step53 p (18) with u9|u9
         ·rcases step53 a (1) with k2|k2
          ·exact False.elim (FQ.f11 (x10:=0) _k9 23 wax0 high.eq u1 J3 un Q7 m7 m8 m4 u9 k2)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with k6|k6
           ·exact False.elim (FQ.f2 _k1 11 k2 k6 ay)
           ·rcases step53 k (26) with k9|k9
            ·exact False.elim (FQ.f11 _k10 0 wax0 high.eq u1 lm ie Q9 un high.w5 m8 m4 k9 u9)
            ·exact _P fun z=>FQ.f17 _k27 4 wax0 u1 high.eq k9 ie J3 J9 wax1 J1 u4 wax2 high.w5 m8 m4 F0 m6 u9 z
         ·rcases step53 k (26) with k2|k2
          ·exact _P fun z=>FQ.f17 _k27 5 wax0 u1 high.eq ie J9 wax1 Q9 J1 u4 wax2 m7 high.w5 m8 m4 F0 k2 m6 z
          ·exact _P fun z=>FQ.f17 _k27 6 wax0 u1 high.eq k2 ie J3 J9 wax1 Q7 J1 u4 wax2 m7 m8 m4 F0 m6 z
        ·rcases step53 k (26) with u9|u9
         ·exact _P fun z=>FQ.f17 _k27 7 wax0 u1 high.eq ie J9 wax1 Q9 J1 Q6 u4 wax2 m7 high.w5 m8 F0 u9 m6 z
         ·rcases step53 T (46) with k2|k2
          ·rcases splitGap53 h.modT (by decide) (11) with k6|k6
           ·exact _P fun z=>FQ.f17 _k27 8 wax0 u1 high.eq u9 ie J3 J9 wax1 Q7 J1 u4 wax2 m7 m8 k6 F0 m6 z
           ·exact False.elim (FQ.f2 _k1 12 un k6 k2)
          ·rcases splitGap53 h.modT (by decide) (11) with k6|k6
           ·exact False.elim (FQ.f2 _k1 13 k2 k6 m6)
           ·exact _P fun z=>FQ.f17 _k27 9 wax0 u1 high.eq Q5 u9 ie J3 J9 wax1 Q7 J1 u4 wax2 m7 k6 F0 m6 z
       ·rcases splitGap53 h.q.hp (by decide) (11) with m4|m4
        ·exact _P fun z=>FQ.f17 _k27 10 wax0 u1 high.eq lm ie uv J9 wax1 J1 Q6 m6 p0 u4 wax2 m8 m4 F0 z
        ·exact _P fun z=>FQ.f17 _k27 11 wax0 u1 high.eq Q5 ie uv J9 wax1 Q7 J1 m6 u4 wax2 m4 high.w5 m8 F0 z
    ·rcases splitGap53 h.q.hp (by decide) (10) with m1|m1
     ·exact _P fun z=>FQ.f17 _k27 12 wax0 u1 high.eq ie J9 wax1 J5 Q9 J1 u4 wax2 ut u5 m1 F0 m5 high.w2 z
     ·rcases step53 p (79) with m7|m7
      ·rcases h.vCases with m6|⟨m6,k1,p0,p3,p7,n3⟩
       ·exact _P fun z=>FQ.f17 _k27 13 wax0 u1 high.eq ie m9 J9 wax1 J1 u4 wax2 m1 ut u5 F0 m5 m6 m7 z
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 1 wax0 m6 high.eq u1 k1 J0 ie m1 u5 m7)
      ·exact _P fun z=>FQ.f17 _k27 14 wax0 u1 high.eq m7 ie m9 J3 J9 wax1 Q7 J1 u4 wax2 m1 ut F0 m5 z
    ·rcases h.vCases with m1|⟨m1,m8,u3,u2,p6,n0⟩
     ·exact _P fun z=>FQ.f17 _k27 15 wax0 u1 high.eq lm J3 J9 wax1 J5 J1 m9 u4 wax2 ut u5 F0 m5 m1 z
     ·exact False.elim (FQ.f6 _k5 0 m1 m8 J3 u6 Q8 high.w2)
    ·exact _P fun z=>FQ.f17 _k27 16 wax0 u1 high.eq lm ie J9 wax1 Q9 Q7 J1 u4 wax2 ut m9 u5 F0 m5 z
    ·exact _P fun z=>FQ.f17 _k27 16 wax0 u1 high.eq lm ie J9 wax1 Q9 Q7 J1 u4 wax2 ut m9 u5 F0 m5 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨m2,u0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨m5,m9⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5⟩|⟨m5,m9,u6,u5,p4⟩|⟨m5,m9,u6,u5,p4⟩
     ·rcases h.cash67 with m1|⟨m1,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m5 m1)
      ·exact _P fun z=>FQ.f17 _k27 17 u1 high.eq lm Q5 ie av J2 J3 J9 Q7 J1 u0 y7 wax0 m8 F0 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 18 u1 high.eq ie J2 m9 J9 Q9 Q7 J1 u0 y7 ut wax0 u5 F0 m5 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 19 u1 lm ie J2 J3 J9 J1 m9 u0 y7 ut high.w5 wax0 u5 F0 m5 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 20 u1 high.eq lm ie J2 J9 Q9 Q7 J1 u0 y7 ut wax0 m9 u5 F0 m5 z
     ·exact _P fun z=>FQ.f17 _k27 20 u1 high.eq lm ie J2 J9 Q9 Q7 J1 u0 y7 ut wax0 m9 u5 F0 m5 z
    ·rcases h.mains60 high with ⟨m2,u0⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8⟩|⟨m2,u0,u4,u8,k7⟩|⟨m2,u0,u4,u8,k7⟩
     ·rcases h.cash67 with m5|⟨m5,m9⟩
      ·exact False.elim (FQ.f1 _k0 0 m2 m5)
      ·obtain ⟨m1,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k27 21 u1 high.eq lm Q5 ie av J2 J3 J9 Q7 J1 wax1 m8 ge8 m9 F0 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 22 u1 high.eq ie J2 u0 J9 Q9 Q7 J1 wax1 m9 ut ge8 u8 F0 m2 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 23 u1 lm ie J2 J3 J9 J1 u0 wax1 m9 ut high.w5 ge8 u8 F0 m2 high.w2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k28 0 u1 high.eq lm ie J2 J9 Q9 Q7 J1 wax1 m9 ut ge8 u0 u8 F0 m2 z
     ·obtain ⟨m5,m9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k28 0 u1 high.eq lm ie J2 J9 Q9 Q7 J1 wax1 m9 ut ge8 u0 u8 F0 m2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u1 with m2|⟨m2,u0⟩|m2
   ·exact _P fun z=>FQ.f17 _k28 1 u1 high.eq k3 F2 av la J2 J3 F1 Q3 J9 Q9 Q7 Q6 y2 y m2 z
   ·exact _P fun z=>FQ.f17 _k28 2 m2 u1 high.eq k3 F2 av la J3 F1 Q3 J9 u0 Q9 Q7 Q6 y2 y z
   ·exact _P fun z=>FQ.f17 _k28 3 u1 high.eq k3 lm ie av J2 J3 Q3 J9 Q7 Q6 y2 y m2 F0 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u1 with m2|⟨m2,u0,u4⟩|m2
   ·exact _P fun z=>FQ.f17 _k28 4 u1 high.eq F2 av la J2 J3 F1 Q3 J9 Q9 Q7 Q6 y2 y k3 m2 z
   ·exact _P fun z=>FQ.f17 _k28 5 u1 high.eq lm F2 av la J3 Q3 J9 u0 Q7 Q6 y2 y k3 F0 high.w2 z
   ·exact _P fun z=>FQ.f17 _k28 6 u1 high.eq lm Q5 ie av J2 Q3 J9 un Q7 y2 y m2 k3 F0 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k28 7 high.eq lm F2 av la J2 J3 Q3 J9 Q7 Q6 y2 y k3 cm F0 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

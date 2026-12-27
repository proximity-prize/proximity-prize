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
namespace _F8_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def AM:=m 4 (a (s v3 v4) v7)
def AN:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def AO:=s (m 8 v3) (m 4 v7)
def AP:=s (s (s (m 5 (a (a AO v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def AQ:=a (a (a (a (a (a (a (a (m 852798490 (s v0 v1)) (m 20939660 v1)) (m (-907043819) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)
def AR:=s v10 (m 2 v5)
def AS:=a (a (s (m 2 v4) v7) z1) v6
def AT:=s (a (m 3 v6) v2) (m 2 v0)
def AU:=a (a (a (a (a (a (a (m 1641972478 (s v0 v1)) (m 1206391106 v1)) (m (-1732595221) v2)) (m 335564549 v3)) (m 1037468567 (s v4 v5))) (m (-1373017116) v6)) (m (-256374861) (s v7 v5))) (m 31747378 v8)
def AV:=a (a (a (a (a (a (a (m 1619647147 (s v0 v1)) (m 1213836835 v1)) (m (-1739639154) v2)) (m 311990426 v3)) (m 1066839082 (s v4 v5))) (m (-1378813508) v6)) (m (-246957287) (s v7 v5))) (m 30936499 v8)
def AW:=a (a (a (a (a (a (a (m 1679267813 (s v0 v1)) (m 1193952726 v1)) (m (-1720828055) v2)) (m 373218967 v3)) (m 990131050 (s v4 v5))) (m (-1363334017) v6)) (m (-280940196) (s v7 v5))) (m 44767992 v8)
def AX:=m 4 (a (s v0 v1) v2)
def AY:=s v3 v4
def AZ:=s (a (m 5 (a (a AO v16) v6)) (m 15 v6)) (m 42 v0)
def B0:=m 2 (k 1024)
def B1:=s (a (m 5 (a (a AO v8) v6)) (m 15 v6)) (m 42 v0)
def B2:=a (a AN (k 31)) (m 15 v15)
def B3:=a (a AN (k 21)) (m 15 v15)
def B4:=m 2 (k 64)
def B5:=s v4 v6
def B6:=s (s AO (k 34)) (m 31 v0)
def B7:=s v2 v3
def B8:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def B9:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def Ba:=m 3 (k 64)
def Bb:=m (-2) (k 1024)
def Bc:=m 3 (k 1024)
def Bd:=m 4 v11
def Be:=a z0 z1
def Bf:=m 4 (a AY v6)
def Bg:=m 4 (a AY v5)
def Bh:=m (-2) (k 64)
def Bi:=s v8 v9
def Bj:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def Bk:=m 2 (k 21)
def Bl:=m 5 (a (a AO v8) v6)
def Bm:=s (m 8 v2) (m 4 v6)
def Bn:=m 31 v0
def Bo:=a (s (m 4 v2) (m 3 v0)) v1
def Bp:=s v1 (m 2 v0)
def Bq:=s (a (m 3 v3) v1) (m 2 v0)
def Br:=m 2 (a (k 21) z1)
def Bs:=m 64 (a (k 2) z1)
def Bt:=m 6 (k 1024)
def Bu:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def Bv:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def Bw:=s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1
def Bx:=m (-3) (k 1024)
def By:=m (-6) (k 1024)
def Bz:=a (k 52) z1
def BA:=a v4 v0
def BB:=m 2 v11
def BC:=m 5 (a (a AO v16) v6)
def BD:=m 15 v8
def BE:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def BF:=m 4 (k 64)
def BG:=m 2 (k 22)
def BH:=s (m 2 v3) v5
def BI:=m (-3) (k 64)
def BJ:=m (-6) (k 64)
def BK:=m 2 (a AY v7)
def BL:=m 4 (k 1024)
def BM:=m 5 (k 1024)
def BN:=m 2 (a (k 341) z1)
def BO:=s v16 v17
def BP:=m 48 v0
def BQ:=s v4 v5
def BR:=m 2 v12
def BS:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def cp:=E (a AY v7) z0
def W:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def z:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cZ:=L (a v6 v5) BA
def dh:=L z0 (a (a v3 v7) v0)
def f:=L z0 v0
def g:=L z0 v10
def h:=L z0 v11
def d:=L z0 v12
def U:=L z0 v13
def qn:=L z0 v14
def q:=L z0 v5
def c:=L z0 v8
def o:=L z0 v9
def b:=L v1 v0
def bt:=T (a (a (a (a (a (a AU (m 27899254 v9)) (m 41765130 v10)) (m 386 v11)) (m 54988949 v12)) (m 5257072 v13)) (m 48322500 v14)) z0
def b3:=L (k 1024) v11
def cv:=L (m 0 (k 1024)) v14
def wr:=E Bf (k 1024)
def jv:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) Bn) z1)
def fs:=L Bo (s (m 2 v3) v6)
def x:=L (a v0 v2) z1
def b0:=L z0 v1
def e:=L z0 v2
def jx:=L (s (m 2 v6) (m 2 v0)) v7
def jy:=L v6 BA
def qB:=L (k 2) v0
def qE:=L v0 z0
def b5:=E AM (k 1024)
def dy:=L (a (a B6 v15) v6) v9
def B:=L (a (a v6 v0) v2) z1
def gO:=L (a v2 (m 3 v5)) v15
def J:=L (k (-1024)) v12
def A:=L z0 v4
def j:=L z0 v6
def bd:=L Bx v14
def bo:=L (m (-4) (k 1024)) v13
def cD:=L (s (a (a (s (m 5 (a (a AO v15) v6)) (m 4 v10)) (m 10 v5)) BP) (k 28)) v9
def ci:=L (s (a (s (m 5 (a (a AO v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) Bn))
def dH:=L (s (m 2 v7) (m 2 v0)) v15
def cr:=L v7 BA
def b2:=L v15 (a (a (m 2 v4) v0) z1)
def eF:=L v3 (s v15 (m 2 v7))
def w:=L v6 z1
def i:=L (m 2 v5) v10
def eG:=L (s AP (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def y:=L v10 z0
def e9:=L (s AP (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def ea:=L (a v4 (m 2 v7)) (m 2 v15)
def eI:=L (s AP (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def yx:=L (a (s v2 (m 2 v1)) z1) v0
def yD:=L v0 (s v2 (m 2 v1))
def gV:=L z0 (a B2 BE)
def hX:=L z0 (a B2 Bv)
def gX:=L z0 (a B2 Bj)
def di:=L (s AP (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hZ:=L z0 (a (m 6 B2) B8)
def i2:=L z0 (a (m 12 B2) B9)
def dj:=L (s AP (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def zd:=E Bf B0
def d1:=E AM B0
def bO:=L By v14
def dk:=L (m (-8) (k 1024)) v13
def zD:=L Bc Bf
def f4:=L z0 v15
def dl:=L (m (-12) (k 1024)) v13
def d2:=L Bc AM
def ba:=L (a v2 v5) z1
def w2:=L Bb v14
def en:=L (m 2 v2) (a v3 v0)
def f5:=L (m 3 AM) v13
def l2:=L AM (k (-1024))
def dA:=L v5 (a v3 v0)
def w5:=L (a By (m 1 AM)) v14
def w6:=L AM Bb
def be:=L (a (a B6 v16) v6) v9
def d3:=L (a (m (-12) (k 1024)) (m 3 AM)) v14
def dK:=L (a By (m 1 AM)) v15
def r:=L (a v0 v2) v6
def D:=L (a v2 (m 3 v5)) v16
def N:=L (k (-1024)) v13
def cj:=L (s BB v0) v4
def bH:=L (s v11 (k 1024)) v8
def V:=T (a (a (a (a (a (a (a (a AU (m 2404512491 v6)) (m 27899254 v9)) (m 41765130 v10)) (m (-557198443) v11)) (m 386 v12)) (m 54988949 v13)) (m 5257072 v14)) (m 48322500 v15)) z0
def l:=L Bo (s (m 2 v3) v7)
def r8:=L z0 AM
def bi:=L By v15
def cL:=L v5 z1
def d4:=L (a BB v16) (a v7 v4)
def bb:=L z0 v16
def h0:=L AM z0
def ck:=L (m (-12) (k 1024)) v14
def AK:=E v0 (k 1024)
def AL:=L B0 v0
def cl:=E v8 v11
def dm:=L B0 v11
def eo:=E v11 Bc
def dn:=L BB (m 3 v8)
def gb:=L BL v11
def gc:=L BL v8
def w7:=L B0 AX
def w8:=L AX (k 1024)
def rq:=L B0 AM
def jk:=L (s (m 3 AM) (m 15 (k 1024))) v14
def e4:=L v11 v4
def rr:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def w9:=E AX B0
def wa:=L Bc AX
def fV:=L (a (k 1024) v6) v4
def eX:=L v7 v4
def bW:=L (m (-4) (k 1024)) v14
def rs:=L BM AM
def ez:=L (m 7 (k 1024)) AM
def fi:=L (m (-4) (k 1024)) v15
def jl:=L (m (-5) (k 1024)) v14
def bw:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cu:=L (m 4 (s (s (a v16 BB) v7) v4)) v17
def rt:=L v17 (k 1024)
def dw:=L (s Bd (m 2 BA)) v16
def ru:=L v16 (k 1024)
def qo:=L (k 1024) v0
def gG:=L (m 4 v0) v1
def wb:=L v1 (k 1024)
def e5:=L (m 0 (k 1024)) v15
def fj:=L B0 v13
def jm:=L B0 v14
def rv:=L v17 B0
def rw:=L v16 B0
def wc:=L v1 B0
def dR:=L (m 9 (k 1024)) v14
def rx:=L v17 Bc
def b6:=E v11 (k 1024)
def hK:=L v16 (s Bd (k 1024))
def wd:=L v1 Bc
def fW:=L (m 2 v5) BA
def eY:=L Bt v15
def eA:=L (s v17 (k 1024)) v13
def fX:=L BL v13
def jn:=L (a Bb (m 2 v17)) v15
def jo:=L (a Bx (m 3 v18)) v14
def qp:=L (m 4 (s (s (a v16 BB) v7) v4)) v18
def fk:=L (s Bd (m 2 BA)) v18
def wf:=L (s v18 (k 1024)) v13
def fY:=E v3 (s v4 v7)
def jp:=L (a Bb (m 2 v18)) v15
def fl:=L (a Bx (m 3 v17)) v14
def ry:=L v18 (s Bd (k 1024))
def jq:=L (a Bb (m 2 v16)) v15
def gH:=L (s Bd (m 2 BA)) v17
def rz:=L (s v16 (k 1024)) v13
def qq:=L Bd v13
def wg:=E Bg (m 0 (k 1024))
def gI:=E v5 (s (a (m 2 v6) v7) v4)
def gJ:=L Bo BH
def jr:=L (a v4 z1) v5
def fm:=L z0 v7
def qr:=L (k 1024) v6
def wh:=E Bg (m 1 (k 1024))
def t:=E v7 (s (a BB v16) v4)
def qs:=L (a v4 z1) v7
def cY:=L (a v6 v1) (a (a Bw v16) v0)
def rA:=L (m (-9) (k 1024)) v14
def js:=E AM Bc
def wi:=L v7 (k 1126)
def wj:=L (a (k 1126) z1) v7
def br:=L v5 z0
def hL:=L (k 2) v10
def jt:=L (k 3) v16
def rB:=E AM BL
def cz:=L Bb v15
def wk:=E Bg BM
def wl:=L v4 (k 716)
def ju:=E AM BM
def wm:=L (a (k 716) z1) v4
def wn:=L B5 (m 2 (k 358))
def wo:=L (m 2 (a (k 358) z1)) B5
def wp:=E Bf BM
def rC:=E v6 (s (a (m 2 v7) v8) v4)
def rD:=L (a v0 v2) v5
def wq:=L (k 1024) v7
def rE:=L (k 3) v8
def ws:=L (m 2 (a (k 358) z1)) BQ
def wt:=L v4 (k 718)
def wu:=L (a (k 718) z1) v4
def hM:=L z1 v5
def fZ:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def bX:=L (a v0 v1) z1
def fo:=L (a v0 v1) v3
def qt:=L (k 1024) v4
def rF:=L v2 (k 682)
def cb:=E AM Bt
def bc:=G (m 2 (s (m 3 v4) BB)) (a (m 3 (s v16 v0)) v6)
def fp:=L (a (k 682) z1) v4
def cc:=L Bx v15
def bM:=L (s (a (a (s BC (m 4 v10)) (m 10 v5)) BP) (k 28)) v9
def rG:=L AR (m 4 (k 343))
def fq:=L B5 (m 2 (k 341))
def I:=L v2 z0
def jw:=L v3 (k 853)
def fr:=L (a (k 853) z1) v3
def rH:=L (k 3) v5
def rI:=L B7 (m 2 (k 341))
def df:=L v3 z1
def rJ:=L AR (m 4 (k 344))
def bY:=L v1 z0
def wv:=L v9 (k 1310)
def ft:=L Be v1
def rK:=L (a (k 1310) z1) v9
def rL:=L (m 4 (a (k 343) z1)) AR
def ww:=L (m 4 (a (k 344) z1)) Bp
def wx:=L v1 (k 1379)
def qu:=E (m 4 (a B7 v5)) Bt
def gK:=E v5 (s (a (m 2 v6) v7) v3)
def qv:=E v6 (k 1024)
def gL:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def eB:=L (a v0 v1) v4
def wy:=L v2 (k 852)
def wz:=L (a (k 1379) z1) v10
def wA:=L (a (k 852) z1) v3
def wB:=L (m 4 (a (k 343) z1)) Bp
def wC:=E (m 4 (a B7 v6)) Bt
def qw:=E v6 (s (a (m 2 v9) v10) v3)
def wD:=E v9 (k 1024)
def qx:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def fu:=L (a v0 v1) v5
def rM:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def qy:=L (s (a (a (s (m 5 (a (a Bm v10) v5)) (m 4 v8)) (m 10 v4)) BP) (k 28)) v7
def qz:=L v2 (k 853)
def wE:=L v7 (k 1328)
def wF:=L v8 (k 1364)
def dx:=L (m 5 v7) (a (a (s (a Bd (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def wG:=L v10 (k 1364)
def rN:=L v9 (k 1328)
def eC:=L BN B5
def wH:=L (a (k 1328) z1) v9
def wI:=L BO (m 2 z0)
def wJ:=L v16 (a z1 BO)
def wK:=L v10 (k 1371)
def wL:=L (a (k 1371) z1) v10
def wM:=L (m 2 Be) BO
def rO:=L BO v16
def wN:=L BN AY
def rP:=L (s v7 v8) (m 2 z1)
def rQ:=L v7 (a z1 (s v7 v8))
def rR:=L (m 2 (a z1 z1)) (s v5 v6)
def wO:=L BN B7
def qA:=L (s v5 v6) v5
def wP:=L v2 (k 684)
def rS:=L (a (k 684) z1) v4
def wQ:=E AX Bt
def wR:=E v2 (s (a (m 2 v3) v4) v1)
def wS:=L (a (k 853) z1) v0
def wT:=L (k 1024) v3
def wU:=L (k 3) v4
def wV:=L v1 (k 684)
def wW:=L B5 (m 2 (k 342))
def wX:=L (m 2 (a (k 342) z1)) B5
def rT:=E v4 (s (a (m 2 v5) v6) v2)
def wY:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def wZ:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def rU:=L (k 1024) v5
def el:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def eZ:=L AT (s AS v16)
def da:=L (s (s (s AZ (k 31)) (m 15 v16)) (m 20 (s AS v16))) (m 2 v9)
def qC:=E v1 z1
def x0:=E v6 z1
def qD:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def x1:=L v16 z1
def x2:=L (s (s (s AZ (k 21)) (m 15 v16)) (m 20 (s AS v16))) (m 2 v9)
def rV:=L (s AS v16) AT
def x3:=L (s (s (s AZ (k 21)) (m 15 v16)) (m 20 AT)) (m 2 v9)
def jz:=E v16 z1
def eD:=E v2 z1
def qF:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def f0:=L v4 z1
def e6:=L (k 2) AT
def e7:=L (s (s (s AZ (k 31)) (m 15 v16)) (m 20 AT)) (m 2 v9)
def rW:=E v5 z1
def rX:=L BS Bq
def dS:=L (s AS v16) z0
def dT:=L (s (s (a BC (m 35 v6)) (k 25)) (m 21 v0)) v9
def fv:=L (m (-8) (k 1024)) v14
def bu:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def f1:=L (m 8 (k 1024)) AM
def dF:=E v11 B0
def rY:=L AM (m 9 (k 1024))
def rZ:=E AM (m 10 (k 1024))
def f2:=L (m 11 (k 1024)) AM
def t0:=L AM (m 15 (k 1024))
def t1:=E AM (m 16 (k 1024))
def t2:=L (m 17 (k 1024)) AM
def bm:=T (a (a (a (a (a (a AV (m 28004643 v9)) (m 41451442 v10)) (m 100 v11)) (m 56066504 v12)) (m 26389885 v13)) (m 18087676 v14)) z0
def qG:=L v7 z0
def t3:=L Be v7
def x4:=L AR (m 4 (k 514))
def x5:=L (m 4 (a (k 514) z1)) AR
def x6:=L (a (a (s (s (s (m 8 v2) (m 4 v4)) (k 34)) Bn) v6) v3) v5
def gM:=L (n v0) v2
def x7:=L v4 (k (-10246))
def x8:=L v5 (k 40909)
def x9:=L (a (k (-10246)) z1) v5
def qH:=L (m 4 (a B7 v5)) (m 1024 (k (-49)))
def qI:=L AY (m 2 (k 1023))
def hN:=L (m 1024 (a (k (-49)) z1)) AM
def fw:=L (n v0) v3
def gN:=L B5 (m 2 (k 1023))
def b1:=T (a (a (a (a (a (a (a (a AV (m 5000 v6)) (m 28004643 v9)) (m 41451442 v10)) (m (-570295036) v11)) (m 100 v12)) (m 56066504 v13)) (m 26389885 v14)) (m 18087676 v15)) z0
def t4:=L (a (s (m 5 (s (s Bm (k 34)) Bn)) (m 40 v3)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def t5:=L (s v3 v5) (m 2 (k 1023))
def t6:=L v4 (a v2 v0)
def xa:=L v6 (k (-10246))
def xb:=L v7 (k 40913)
def t7:=L v8 z0
def xc:=L v6 (k (-10247))
def xd:=L v7 (k 40920)
def fx:=L (a (s (m 5 B6) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def xe:=L AM (m 1024 (k (-49)))
def xf:=L v7 (k (-10248))
def xg:=L (a (k (-10248)) z1) v5
def xh:=L v7 (k (-10247))
def xi:=L (a (k (-10247)) z1) v5
def xj:=L v7 (k (-10246))
def xk:=L (a (k 40909) z1) v9
def xl:=L (m 2 (a (k 1023) z1)) B5
def xm:=L (a (s BC (m 18 v10)) (m 10 v5)) v9
def g0:=L (m 2 v2) v4
def em:=L v6 v4
def qJ:=L Be v0
def qK:=L (s v0 v1) (m 2 z0)
def xn:=L v1 z1
def qL:=L (m 2 Be) B5
def xo:=L Bd v18
def t8:=L Bd v16
def xp:=L AR (m 4 (k 174))
def xq:=L (m 4 (a (k 174) z1)) AR
def b4:=T (a (a (a (a (a (a AW (m 27723197 v9)) (m 38736239 v10)) (m 100 v11)) (m 50365977 v12)) (m 10554982 v13)) (m 38570102 v14)) z0
def cC:=L (k 64) v11
def hO:=L (m 0 (k 64)) v14
def b9:=E AM (k 64)
def xr:=L (a (a AO v15) v6) (s (a (k 34) Bn) z1)
def b7:=L (k (-64)) v12
def b8:=L BI v14
def bg:=L (m (-4) (k 64)) v13
def eE:=L v15 z1
def t9:=L z0 (a B3 BE)
def gP:=L z0 (a B3 Bv)
def gQ:=L z0 (a B3 Bj)
def jA:=L z0 (a (m 6 B3) B8)
def qM:=L z0 (a (m 12 B3) B9)
def hP:=L v6 z0
def ta:=L z0 (a B3 Bu)
def xs:=L v15 (m 2 v4)
def xt:=L z0 (a B2 Bu)
def xu:=E v15 z1
def qN:=E v6 z0
def jB:=L (k 2) v4
def hQ:=L v7 (k (-1))
def xv:=L AR (m 4 (k 34))
def xw:=L v3 (k 15)
def xx:=L (a (k 15) z1) v3
def xy:=L (m 4 (a (k 34) z1)) AR
def qO:=L (s (m 5 B6) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def fy:=E AM B4
def dG:=L BJ v14
def g1:=L (m (-8) (k 64)) v13
def xz:=L Ba Bf
def tb:=L (m (-12) (k 64)) v13
def qP:=L Ba AM
def xA:=L Bh v14
def tc:=L AM (k (-64))
def xB:=L (a BJ (m 1 AM)) v14
def xC:=L AM Bh
def jC:=L (a (m (-12) (k 64)) (m 3 AM)) v14
def td:=L (a BJ (m 1 AM)) v15
def bC:=L (k (-64)) v13
def dg:=L (s v11 (k 64)) v8
def M:=T (a (a (a (a (a (a (a (a AW (m 1458679026 v6)) (m 27723197 v9)) (m 38736239 v10)) (m (-527873361) v11)) (m 100 v12)) (m 50365977 v13)) (m 10554982 v14)) (m 38570102 v15)) z0
def cA:=L BJ v15
def dU:=L (m (-12) (k 64)) v14
def xD:=E v0 (k 64)
def xE:=L B4 v0
def fz:=L B4 v11
def hR:=E v11 Ba
def jD:=L BF v11
def qQ:=L BF v8
def xF:=L B4 AX
def xG:=L AX (k 64)
def jE:=L (a (k 64) v6) v4
def xH:=L B4 AM
def te:=L (s (m 3 AM) (m 15 (k 64))) v14
def xI:=E AX B4
def xJ:=L Ba AX
def cq:=L (m (-4) (k 64)) v14
def xK:=L (m 5 (k 64)) AM
def hS:=L (m 7 (k 64)) AM
def g2:=L (m (-4) (k 64)) v15
def tf:=L (m (-5) (k 64)) v14
def xL:=L v17 (k 64)
def xM:=L v16 (k 64)
def qR:=L (k 64) v0
def xN:=L v1 (k 64)
def gR:=L (m 0 (k 64)) v15
def jF:=L B4 v13
def tg:=L B4 v14
def xO:=L v17 B4
def xP:=L v16 B4
def xQ:=L v1 B4
def jG:=L (m 9 (k 64)) v14
def xR:=L v17 Ba
def bN:=E v11 (k 64)
def th:=L v16 (s Bd (k 64))
def xS:=L v1 Ba
def ti:=L (m 6 (k 64)) v15
def hT:=L (s v17 (k 64)) v13
def xT:=L BF v13
def tj:=L (a Bh (m 2 v17)) v15
def tk:=L (a BI (m 3 v18)) v14
def tl:=L (a Bh (m 2 v18)) v15
def jH:=L (a BI (m 3 v17)) v14
def xU:=L v18 (s Bd (k 64))
def tm:=L (a Bh (m 2 v16)) v15
def xV:=L (s v16 (k 64)) v13
def xW:=E Bg (m 0 (k 64))
def gS:=L (k 64) v6
def xX:=E Bg (m 1 (k 64))
def xY:=L (m (-9) (k 64)) v14
def hU:=E AM Ba
def xZ:=L v4 (k 57)
def tn:=L (a (k 57) z1) v4
def y0:=L v3 (k 35)
def y1:=L (a (k 35) z1) v3
def y2:=E AM BF
def e8:=L Bh v15
def y3:=E Bg (m 5 (k 64))
def y4:=L v4 (k 44)
def tp:=E AM (m 5 (k 64))
def g3:=L (a (k 44) z1) v4
def y5:=L z0 BO
def g4:=L B5 BG
def y6:=E Bf (m 5 (k 64))
def qS:=L (k 64) v7
def y7:=L BQ BG
def qT:=L (m 2 (a (k 22) z1)) B5
def jI:=L (k 64) v4
def qU:=L v2 (k 42)
def cE:=E AM (m 6 (k 64))
def dI:=L (a (k 42) z1) v4
def cw:=L BI v15
def qV:=L AR (m 4 (k 23))
def d0:=L B5 Bk
def y8:=L v16 z0
def y9:=L Be v16
def g5:=L B7 Bk
def tq:=E (m 4 (a B7 v6)) (m 6 (k 64))
def qW:=E v9 (k 64)
def tr:=L (a (k 42) z1) v3
def ts:=L (s v3 v5) Bk
def qX:=L (s v8 (m 2 v4)) (m 4 (k 24))
def ya:=L v7 (k 27)
def yb:=L (m 4 (a (k 24) z1)) Bp
def yc:=L v1 (k 99)
def jJ:=E (m 4 (a B7 v5)) (m 6 (k 64))
def fA:=E v6 (k 64)
def jK:=L v2 (k 52)
def dz:=L Bz v3
def yd:=L (a (k 99) z1) v10
def ye:=L v9 (k 27)
def tt:=L (m 4 (a (k 23) z1)) AR
def yf:=L v7 (k 85)
def jL:=L (a (k 85) z1) v7
def tu:=L v10 (k 96)
def tv:=L (a (k 27) z1) v9
def yg:=L (a (k 96) z1) v10
def hV:=L v2 (k 53)
def yh:=L v7 (k 48)
def yi:=L v8 (k 84)
def eH:=L (a (k 53) z1) v3
def yj:=L v10 (k 84)
def tw:=L v9 (k 48)
def f3:=L Br B5
def jM:=L v3 (k 53)
def yk:=L (a (k 48) z1) v9
def jN:=L Br AY
def jO:=L Br B7
def qY:=L v2 (k 44)
def yl:=L B7 (m 2 (k 20))
def ym:=E v2 (s (a (m 2 v3) v4) v0)
def yn:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def yo:=L (k 64) v3
def yp:=L (m 2 (a (k 20) z1)) (s v0 v1)
def yq:=L v0 (k 42)
def yr:=E v5 (s (a (m 2 v7) v8) v3)
def jP:=E v7 (k 64)
def ys:=L z0 (s (a BH v4) v8)
def yt:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) BD) (m 20 (s (a (a BH z1) v4) v8))) (m 2 v6)
def tx:=L AY Bk
def yu:=L v6 (k 158)
def yv:=L (a (k 158) z1) v9
def yw:=L v9 (k 185)
def ty:=L (a (k 185) z1) v9
def yy:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def jQ:=L (m (-8) (k 64)) v14
def jR:=L (m 8 (k 64)) AM
def g6:=E v11 B4
def yz:=L AM (m 9 (k 64))
def yA:=E AM (m 10 (k 64))
def hW:=L (m 11 (k 64)) AM
def yB:=L AM (m 15 (k 64))
def yC:=L (m 17 (k 64)) AM
def tz:=L (a v2 (m 3 v5)) v8
def gT:=L (s (m 2 v7) (m 2 v0)) v8
def tA:=L AR (m 4 z0)
def bs:=L v8 (a z1 Bi)
def cB:=T (a (a AQ (m 10209092 v12)) (m 10122906 v10)) z0
def cR:=L z0 Bi
def gU:=L (m 4 Be) AR
def tB:=L v3 (k (-1))
def tC:=L (a (k (-1)) z1) v3
def tD:=L v4 z0
def jS:=L Be v6
def jT:=L v3 (s v8 (m 2 v7))
def yE:=L Be v4
def yF:=L Bi (m 2 z0)
def gW:=L (a (s v8 (m 2 v7)) z1) v3
def tE:=L (a v4 (m 2 v7)) (m 2 v8)
def tF:=L v3 z0
def g7:=L Be v3
def jU:=L Bi (m 2 z1)
def g8:=L (m 2 (a z1 z1)) Bi
def tG:=L (s (s (s (s Bl (m 42 v0)) (k 16)) BD) (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) BR
def tH:=E v8 z1
def tI:=L (s (s (s (s Bl (m 42 v0)) (k 16)) BD) (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) BR
def yG:=L v8 (k 2)
def tJ:=L (a (k 2) z1) v8
def db:=L (a (a B6 v8) v6) v12
def yH:=L (k 64) BK
def yI:=L BK (k (-64))
def eb:=L (k 64) v13
def bh:=T (a (a (a (a AQ (m 923095711 v6)) (m 10209092 v12)) (m 10122906 v10)) (m 6000 v13)) z0
def tK:=E v6 (s (a (m 2 v8) v7) v4)
def tL:=L (k 64) v8
def tM:=L (m 2 (a AY v6)) (m 64 (k 2))
def yJ:=L BQ Bk
def tN:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def tO:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def fB:=L Bs (m 2 (a B7 v5))
def gY:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def jV:=L (k 64) v5
def yK:=E v3 (s (a (m 2 v5) v4) v1)
def tP:=L (a (k 42) z1) v0
def yL:=L (m 2 (a (s v0 v1) v3)) (m 64 (k 2))
def yM:=L (s v1 v2) Bk
def qZ:=L v2 z1
def bS:=E v13 (k 64)
def bp:=E v7 (s (a (m 2 v13) v8) v4)
def eJ:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def cS:=L Bs BK
def ec:=L (s (a (a (s Bl (m 4 v10)) (m 10 v5)) BP) (k 28)) v12
def yN:=L AR (m 4 z1)
def hY:=E v10 (k 64)
def i0:=E v6 (s (a (m 2 v10) v7) v3)
def yO:=G (m 2 (s (m 3 v3) (m 2 v10))) (a (m 3 (s v7 v0)) v5)
def i1:=L Bs (m 2 (a B7 v6))
def gZ:=L (s (a (a (s (m 5 (a (a Bm v7) v5)) (m 4 v8)) (m 10 v4)) BP) (k 28)) v9
def yP:=L v8 (k 99)
def yQ:=L v9 (k 15)
def r0:=E v5 (s (a (m 2 v7) v6) v3)
def yR:=L v10 (k 99)
def yS:=L AR (m 4 (k 25))
def yT:=L (m 4 (a (k 25) z1)) AR
def yU:=L (a v0 (m 3 v1)) v2
def yV:=L (k 2) v3
def yW:=L (s v3 (m 2 v1)) (m 4 z0)
def yX:=L (m 4 Be) Bp
def yY:=L v1 (k 3)
def yZ:=L v10 (k 3)
def jW:=L v8 z1
def tQ:=L (s (s (s B1 (k 31)) BD) (m 20 (s AS v8))) BR
def z2:=L (a (k 42) z1) v2
def z3:=L (m 2 (a B7 v5)) (m 64 (k 2))
def z4:=L (s (a (a BH z1) v4) v6) (s (a (m 3 v4) v1) (m 2 v0))
def z5:=L (s (s (s B1 (k 31)) BD) (m 20 AT)) BR
def z6:=E v2 (s (a (m 2 v4) v3) v0)
def z7:=E v4 (k 64)
def z8:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def z9:=L (s v0 v1) Bk
def jX:=E v4 (s (a (m 2 v6) v5) v2)
def za:=L (k 2) v5
def zb:=L Bq BS
def zc:=E v5 B4
def ze:=E v5 Ba
def zf:=L BF v5
def zg:=L (a v6 v1) (a (a Bw v8) v0)
def g9:=L BK (m 64 (k 2))
def jY:=L B5 (m 2 (k 25))
def jZ:=L (m 2 (a (k 25) z1)) B5
def tR:=L v3 (k 38)
def tS:=L (a (k 38) z1) v3
def zh:=L v0 (a z1 (s v0 v1))
def zi:=L (k 2) v7
def zj:=L (m 2 (a (k 25) z1)) BQ
def zk:=L v4 (k 52)
def zl:=L Bz v4
def zm:=L B5 (m 2 (k 26))
def zn:=L (m 2 (a (k 26) z1)) B5
def zo:=L (s AS v8) AT
def tT:=E v5 (s (a (m 2 v8) v6) v3)
def tU:=E v8 (k 64)
def zp:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def zq:=L (s v6 v7) (m 2 z1)
def zr:=L v6 (a z1 (s v6 v7))
def zs:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def zt:=L (m 2 (a z1 z1)) BQ
def zu:=L BQ v4
def dJ:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def zv:=L AR (m 4 (k 22))
def zw:=L (a (a (s (s (s (m 8 v2) (m 4 v5)) (k 34)) Bn) v6) v4) v7
def zx:=L v6 (k 4)
def zy:=L v7 (k 23)
def r1:=L (a (a (s (s Bm (k 34)) Bn) v7) v5) v9
def zz:=L Br (s v3 v5)
def l0:=L (m 5 v6) (a (a (s (a (m 4 v10) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def zA:=L v8 (k 96)
def tV:=L v9 (k 13)
def r2:=L (a (k 4) z1) v7
def zB:=L (a (k 96) z1) v8
def r3:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def l1:=L (a (k 4) z1) v8
def r4:=L (m 4 (a (k 24) z1)) AR
def zC:=L v12 (k 13)
def r5:=L v7 (k 88)
def zE:=E v5 (k 64)
def zF:=L (a (k 88) z1) v4
def zG:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def zH:=L B7 BG
def tW:=L (s v3 v5) BG
def zI:=L (s v8 (m 2 v4)) (m 4 (k 23))
def tX:=L v9 (k 23)
def zJ:=L (m 4 (a (k 23) z1)) Bp
def zK:=L v1 (k 95)
def zL:=L (a (k 4) z1) v4
def zM:=E v5 (s (a (m 2 v9) v6) v2)
def zN:=L (a (a (s (s (s (m 8 v1) (m 4 v5)) (k 34)) Bn) v6) v4) v8
def zO:=L (a (k 44) z1) v2
def zP:=L Bz v1
def zQ:=L z0 v3
def zR:=L (m 5 v5) (a (a (s (a (m 4 v9) (m 4 v2)) (m 2 v4)) (m 5 v0)) (k 2))
def zS:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v6) v4)) (m 4 v7)) (m 10 v3)) BP) (k 28)) v8
def zT:=L (s v2 v4) BG
def zU:=L (s v7 (m 2 v3)) (m 4 (k 24))
def zV:=L v8 (k 17)
def zW:=L (a (k 95) z1) v10
def tY:=L (a (k 44) z1) v3
def zX:=L Bz v2
def zY:=L v6 (k 88)
def zZ:=L (a (k 13) z1) v12
def A0:=L (a (k 15) z1) v12
def A1:=L (a (k 23) z1) v12
def tZ:=L v12 (k 47)
def A2:=L v8 (k 6)
def A3:=L (a (k 6) z1) v7
def A4:=L v8 (k 83)
def A5:=L v9 (k 47)
def A6:=L (m 2 (a (k 22) z1)) AY
def A7:=L v12 (k 45)
def A8:=L (a (k 83) z1) v10
def A9:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def r6:=L (k 2) Bq
def Aa:=L AT (s AS v8)
def Ab:=L (s (s (s B1 (k 21)) BD) (m 20 (s AS v8))) BR
def ga:=L (s (s (s B1 (k 21)) BD) (m 20 AT)) BR
def Ac:=L v3 (k 54)
def r7:=L (a (k 54) z1) v3
def Ad:=L B5 (m 2 (k 24))
def Ae:=L (m 2 (a (k 24) z1)) B5
def Af:=L Bi (m 2 (k 6))
def w0:=E v4 (s (a (m 2 v7) v5) v2)
def Ag:=L (m 2 (a (k 6) z1)) (s v5 v6)
def w1:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def Ah:=L v2 (k 50)
def Ai:=L (a (k 50) z1) v4
def Aj:=L (m 2 (a (k 6) z1)) Bi
def Ak:=L v8 (k 14)
def Al:=L (a (k 14) z1) v6
def Am:=L v2 (k 54)
def An:=L v12 (k 74)
def Ao:=L (a (k 14) z1) v8
def Ap:=L (a (k 74) z1) v12
def Aq:=L Bi (m 2 (k 8))
def Ar:=L (m 2 (a (k 8) z1)) Bi
def As:=L Bi v8
def At:=L v7 (k 93)
def Au:=L (a (k 93) z1) v4
def Av:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def Aw:=L v5 (k 18)
def w3:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def Ax:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) Bn) v5) v3) v6
def Ay:=L (a (k 18) z1) v5
def Az:=L Bs (m 2 (a (s v1 v2) v4))
def AA:=L v6 (k 52)
def w4:=L (a (k 18) z1) v8
def AB:=L Bz v12
def AC:=L v3 (k 55)
def AD:=L (a (k 55) z1) v3
def AE:=L (s (s (a Bl (m 35 v6)) (k 25)) (m 21 v0)) v12
def AF:=E v11 v13
def AG:=E v13 B4
def AH:=E v13 Ba
def AI:=L (m 2 v13) (m 3 v11)
def AJ:=L (s v13 (k 64)) v11
def bf:Int:=400
def bj:Int:=1200
def bk:Int:=462841224
def bl:Int:=126659784
def bn:Int:=604391724
def bq:Int:=179071968
def bv:Int:=126989512
def bx:Int:=1544
def bz:Int:=193290000
def bA:Int:=21028288
def bB:Int:=219955796
def bD:Int:=154280408
def bE:Int:=201463908
def bF:Int:=42219928
def bG:Int:=579870000
def bI:Int:=1742325488
def bJ:Int:=4632
def bK:Int:=63084864
def bL:Int:=659867388
def bP:Int:=1941260348
def bQ:Int:=200
def bR:Int:=537215904
def bT:Int:=332678364
def bU:Int:=380968536
def bV:Int:=600
def bZ:Int:=36175352
def ca:Int:=5226976464
def cd:Int:=112133008
def ce:Int:=4798752
def cf:Int:=52779770
def cg:Int:=55798508
def ch:Int:=61872998
def cm:Int:=1144140108
def cn:Int:=187961480
def co:Int:=811620624
def cs:Int:=55446394
def ct:Int:=84013929
def cx:Int:=2836763416
def cy:Int:=29843316
def cF:Int:=300
def cG:Int:=464834868
def cH:=-927682907
def cI:Int:=108526056
def cJ:Int:=16121908
def cK:Int:=28004643
def cM:Int:=158339310
def cN:Int:=2434861872
def cO:Int:=2459645385
def cP:Int:=336399024
def cQ:Int:=5823781044
def cT:=-893549629
def cU:Int:=110892788
def cV:Int:=166339182
def cW:Int:=20418184
def cX:Int:=4255145124
def d5:Int:=10209092
def d6:Int:=1418381708
def d7:Int:=154944956
def d8:Int:=1673955240
def d9:Int:=334791048
def dc:Int:=167060520
def dd:Int:=185618994
def de:Int:=501181560
def dp:Int:=1395126892
def dq:Int:=1562187412
def dr:Int:=168199512
def ds:Int:=2399376
def dt:Int:=4185380676
def du:Int:=54263028
def dv:Int:=79169655
def dB:Int:=124354326
def dC:Int:=1263436752
def dD:Int:=1663717660
def dE:Int:=2210936733
def dL:Int:=111597016
def dM:Int:=167395524
def dN:Int:=27723197
def dO:Int:=3790310256
def dP:Int:=3839392724
def dQ:Int:=92809497
def dV:Int:=14921658
def dW:Int:=1554914884
def dX:Int:=23160
def dY:Int:=2505907800
def dZ:Int:=2899350000
def e0:Int:=315424320
def e1:Int:=3299336940
def e2:Int:=819881795
def e3:Int:=93980740
def ed:=-436041643
def ee:Int:=177185173
def ef:Int:=302195862
def eg:Int:=4686562236
def eh:Int:=557985080
def ei:Int:=6756366921
def ej:Int:=736978911
def ek:Int:=840139290
def ep:Int:=231420612
def er:Int:=268607952
def es:Int:=3124374824
def et:Int:=420069645
def eu:Int:=4842022032
def ev:Int:=63329892
def ew:Int:=69831886
def ey:Int:=981759012
def eK:Int:=15621874120
def eL:Int:=1639763590
def eM:Int:=168027858
def eN:Int:=19600772216
def eO:Int:=224266016
def eP:Int:=232417434
def eQ:Int:=4643388648
def eR:Int:=554463940
def eS:Int:=558947713
def eT:Int:=5984842108
def eU:Int:=6025213992
def eV:Int:=8060954
def eW:Int:=892434504
def f6:=-537215904
def f7:Int:=105559540
def f8:Int:=1108927880
def f9:Int:=123745996
def fa:Int:=1509296549
def fb:Int:=1623241248
def fc:Int:=35283565
def fd:Int:=467985639
def fe:Int:=56009286
def ff:Int:=72350704
def fg:Int:=749445297
def fh:Int:=82902884
def fC:=-4638414535
def fD:Int:=1007319540
def fE:Int:=11740882112
def fF:Int:=125295390
def fG:Int:=1301354115
def fH:Int:=1904842680
def fI:Int:=211099640
def fJ:Int:=2239313802
def fK:Int:=2367757640
def fL:Int:=329933694
def fM:Int:=3584467242
def fN:Int:=38736239
def fO:Int:=5183506608
def fP:Int:=6883312220
def fQ:Int:=6930380884
def fR:Int:=771402040
def fS:Int:=836977620
def fT:Int:=895359840
def fU:Int:=9706301740
def gd:Int:=1006693647
def gf:Int:=11320112092
def gg:Int:=1208783448
def gh:Int:=1606794585
def gi:Int:=1832966116
def gj:Int:=190484268
def gk:Int:=2119668156
def gl:Int:=250590780
def gm:Int:=271315140
def gn:Int:=280046430
def go:Int:=2859218824
def gp:Int:=289935000
def gq:Int:=3018593098
def gr:Int:=30936499
def gs:Int:=31542432
def gu:Int:=395848275
def gv:Int:=41451442
def gw:Int:=41765130
def gx:Int:=56066504
def gy:Int:=563884440
def gz:Int:=621771630
def gA:Int:=6317183760
def gB:Int:=658483223
def gC:Int:=7091908540
def gD:Int:=8370761352
def gE:Int:=840997560
def gF:Int:=90962074
def h1:=-2783048721
def h2:Int:=1258148317
def h3:Int:=133876749
def h4:Int:=1669039035
def h5:Int:=1727835536
def h6:Int:=18087676
def h7:Int:=20682127620
def h8:Int:=2263532896
def h9:Int:=23579670312
def ha:Int:=25224125736
def hb:Int:=253319568
def hc:Int:=2555212008
def hd:Int:=260892369
def he:Int:=26389885
def hf:Int:=2680648887
def hg:Int:=273823017
def hh:Int:=2783048721
def hi:Int:=278657536
def hj:Int:=2798174006
def hk:Int:=281211299
def hl:Int:=2935220528
def hm:Int:=3357121719
def hn:Int:=35222646336
def ho:Int:=37904270
def hp:Int:=4041712880
def hq:Int:=4099408975
def hr:Int:=4402830792
def hs:Int:=4527889647
def ht:Int:=48365724
def hu:Int:=494609159
def hv:Int:=4956370319
def hw:Int:=519577870
def hx:Int:=523481225
def hy:Int:=5563463450
def hz:Int:=5660056046
def hA:Int:=5813331663
def hB:Int:=61889722500
def hC:Int:=6580889199
def hD:Int:=6676156140
def hE:Int:=6858776768
def hF:Int:=706556052
def hG:Int:=831858830
def hH:Int:=89529948
def hI:Int:=9055779294
def hJ:Int:=925682448
def i3:=-3018593098
def i4:=-380968536
def i5:Int:=100731954
def i6:Int:=1057832408
def i7:Int:=1074431808
def i8:Int:=11126926900
def i9:Int:=1119656901
def ia:Int:=11647562088
def ib:Int:=1228298185
def ic:Int:=1308124929
def ie:Int:=1308318326
def ig:Int:=131949425
def ih:Int:=140023215
def ii:Int:=14396256
def ij:Int:=147482308
def ik:Int:=14765649844
def il:Int:=154682495
def im:Int:=1559685792
def io:Int:=1663391820
def ip:Int:=16674369948
def iq:Int:=1699020574
def ir:Int:=1736701734
def it:Int:=1790294913
def iu:Int:=179833844
def iv:Int:=188661425
def iw:Int:=2008404664
def ix:Int:=20725721
def iy:Int:=207257210
def iz:Int:=21109964
def iA:Int:=2159341460
def iB:Int:=247491992
def iC:Int:=2616636652
def iD:Int:=280332520
def iE:Int:=285001024
def iF:Int:=28503206
def iG:Int:=288626196
def iH:Int:=2911890522
def iI:Int:=30627276
def iJ:Int:=3207144392
def iK:Int:=3239012190
def iL:Int:=358143936
def iM:Int:=3725564532
def iN:Int:=37339524
def iO:Int:=377322850
def iP:Int:=396828881
def iQ:Int:=4136425524
def iR:Int:=4476162292
def iS:Int:=4483018813
def iT:Int:=4880971932
def iU:Int:=4944670988
def iV:Int:=4991152980
def iW:Int:=5103747627
def iX:Int:=528916204
def iY:Int:=5498898348
def iZ:Int:=5715668120
def j0:Int:=572070054
def j1:Int:=578900578
def j2:Int:=5943420292
def j3:Int:=6357747616
def j4:Int:=7017831948
def j5:Int:=72156549
def j6:Int:=7273783778
def j7:Int:=7555047852
def j8:Int:=77140204
def j9:Int:=8150622560
def ja:Int:=8198817950
def jb:Int:=83169591
def jc:Int:=8510290248
def jd:Int:=888627384
def je:Int:=89535984
def jf:Int:=90438380
def jg:Int:=9164830580
def jh:Int:=9320407972
def ji:Int:=9373124472
def jj:Int:=970630174
def l3:=-35222646336
def l4:=-5566097442
def l5:=-6676156140
def l6:=-892879621
def l7:Int:=10021180533
def l8:Int:=1009197072
def l9:Int:=1039155740
def la:Int:=1046145874
def lb:Int:=1062317196
def lc:Int:=106575872
def ld:Int:=1082251124
def lf:Int:=1090252620
def lg:Int:=109977898
def lh:Int:=11339519648
def li:Int:=1143347176
def lj:Int:=1152291652
def lk:Int:=1171363044
def ll:Int:=1171427044
def lm:Int:=12125138640
def ln:Int:=12171411064
def lo:Int:=1243543260
def lp:Int:=1251787480
def lq:Int:=12522402848
def lr:Int:=1252953900
def ls:Int:=1265950234
def lu:Int:=135817320
def lv:Int:=13799093880
def lw:Int:=138912170
def lx:Int:=14100908228
def ly:Int:=14196075980
def lz:Int:=144701408
def lA:Int:=1449675000
def lB:Int:=146463192
def lC:Int:=1471735732
def lD:Int:=15318806856
def lE:Int:=157712160
def lF:Int:=165805768
def lG:Int:=17045560208
def lH:Int:=1710885108
def lI:Int:=1718503276
def lJ:Int:=1790006858
def lK:Int:=1792233621
def lL:Int:=180570205
def lM:Int:=192647041
def lN:Int:=1958034716
def lO:Int:=1965128706
def lP:Int:=20791142652
def lQ:Int:=211119080
def lR:Int:=2148264219
def lS:Int:=2148759570
def lT:Int:=2215176669
def lU:Int:=2265659356
def lV:Int:=2449401026
def lW:Int:=248708652
def lX:Int:=2516296634
def lY:Int:=2633146216
def lZ:Int:=2639873696
def o0:Int:=2641936916
def o1:Int:=265837744
def o2:Int:=2677303512
def o3:Int:=2706723524
def o4:Int:=2712730668
def o5:Int:=273574453
def o6:Int:=279327544
def o7:Int:=29173046124
def o8:Int:=2918143223
def o9:Int:=2992421054
def oa:Int:=30121127280
def ob:Int:=308560816
def oc:Int:=30944861250
def od:Int:=309889912
def oe:Int:=3246482496
def og:Int:=325578168
def oh:Int:=32994118404
def oi:Int:=33215949792
def oj:Int:=3421641169
def ol:Int:=368495269
def om:Int:=388322748
def oo:Int:=38918228772
def op:Int:=3905895560
def oq:Int:=3916069432
def os:Int:=393197988
def ot:Int:=3947350108
def ou:Int:=3978898096
def ov:Int:=402927816
def ow:Int:=4060085286
def ox:Int:=4099410209
def oy:Int:=4117376176
def oz:Int:=41364255240
def oA:Int:=4215584756
def oB:Int:=426917024
def oC:Int:=443715632
def oD:Int:=4446440541
def oE:Int:=448532032
def oF:Int:=456123703
def oG:Int:=464047485
def oH:Int:=4679856390
def oI:Int:=475017930
def oJ:Int:=4814402886
def oK:Int:=4919290770
def oL:Int:=502592196
def oM:Int:=5033468235
def oN:Int:=529341256
def oO:Int:=5395592486
def oP:Int:=542630280
def oQ:Int:=5432990536
def oR:Int:=557802566
def oS:Int:=5711648072
def oT:Int:=5855695947
def oU:Int:=618907656
def oV:Int:=6214971462
def oW:Int:=6516123076
def oX:Int:=659569085
def oY:Int:=659601085
def oZ:Int:=6626080840
def q0:Int:=6946806936
def q1:Int:=709190854
def q2:Int:=713746812
def q3:Int:=7304585616
def q4:Int:=7494452970
def q5:Int:=7773299710
def q6:Int:=7810937060
def q7:Int:=791696550
def q8:Int:=8033972925
def q9:Int:=8058522208
def qa:Int:=81490494716
def qb:Int:=8178565528
def qc:Int:=8523109464
def qd:Int:=8740714668
def qe:Int:=878363986
def qf:Int:=8836918160
def qg:Int:=893549629
def qh:Int:=9029701922
def qi:Int:=928094970
def qj:Int:=9329984628
def qk:Int:=952421340
def ql:Int:=9800386108
def qm:Int:=9912740638
def r9:=-10204511977
def ra:=-1442592919
def rb:=-1804426239
def rc:=-185618994
def rd:=-1904842680
def re:=-2225385380
def rf:=-2957966407
def rg:=-433819553
def rh:=-5572437277
def ri:Int:=108706841970
def rj:Int:=121743093600
def rk:Int:=129560487600
def rl:Int:=158392421760
def rm:Int:=161950609500
def rn:Int:=197990527200
def ro:Int:=234964165920
def rp:Int:=260133990210
@[reducible] def c0:List FQ.C:=[p [qB,qE] [1,1],p [xD,xE] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f,wB,bY] [2,1,1],p [qB,qK,xn] [1,1,1],p [qR,gG,xN] [4,1,1],p [qR,gG,xQ] [4,1,1],p [qR,gG,xS] [4,1,1],p [f,yb,yc] [2,1,1],p [qJ,qK,bY] [1,1,1],p [f,yX,yY] [2,1,1],p [qB,qK,zh] [1,1,1],p [f,zJ,zK] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [yx,yD] [1,1],p [xF,xG] [1,1],p [xI,xJ] [1,1],p [f,w3,bY,I] [2,1,1,3],p [qJ,w3,bY,qZ] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [ft,yy,b,I,df] [2,1,2,1,3],p [yU,f,yV,yW,qZ] [2,2,3,3,2]]
@[reducible] def c4:List FQ.C:=[p [ym,yn,A,yo,yp,yq] [-1,1,2,2,1,4],p [z6,z7,tP,z8,z9,df] [1,2,4,1,1,2]]
@[reducible] def c5:List FQ.C:=[p [qC,rW,f,rX,df,qD] [-3,1,1,1,2,1],p [fZ,bX,fo,b0,q,jI,qU] [1,2,1,3,3,4,6],p [fZ,bX,b0,rH,jI,g5,df] [1,3,3,3,4,6,5],p [fZ,bX,b0,q,jI,yl,df] [1,3,3,3,4,6,5],p [gY,bX,fo,b0,A,jV,qU] [1,2,1,3,3,4,6],p [yK,tP,A,jV,yL,yM,qZ] [-2,2,2,4,1,4,4],p [gY,bX,b0,jB,jV,g5,df] [1,3,3,3,4,6,5],p [zc,gY,bX,b0,A,g5,df] [-4,1,3,3,3,6,5],p [ze,gY,bX,b0,A,g5,df] [-4,1,3,3,3,6,5],p [gY,bX,b0,A,zf,g5,df] [1,3,3,3,4,6,5],p [zE,zF,bX,b0,zG,zH,df] [4,5,5,5,1,4,2],p [gY,zL,fo,b0,jV,jO,qY] [1,3,3,3,4,2,8]]
@[reducible] def c6:List FQ.C:=[p [fZ,fo,b0,jI,rR,jO,qA,qY] [1,3,3,4,3,2,3,8],p [jX,bX,b0,za,gS,zb,g5,df] [-1,2,3,2,2,1,3,1],p [qC,jX,rW,bX,gS,g5,df,qD] [-5,-1,-1,1,2,3,3,1],p [zs,fo,b0,gS,zt,jO,zu,qY] [1,3,3,4,3,2,3,8],p [jX,fA,f,r6,jO,rX,bY,cL] [3,6,8,1,9,3,4,6]]
@[reducible] def c7:List FQ.C:=[p [wr,jv,fs,x,b0,e,q,jx,jy] [-1,1,2,43,2,51,1,1,4],p [jv,fs,x,b0,e,q,xz,jx,jy] [1,2,43,2,51,1,1,1,4],p [xW,gI,gJ,x,jr,b0,e,fm,gS] [1,-1,2,6,5,2,14,1,2],p [xX,gI,gJ,x,jr,b0,e,fm,gS] [1,-1,2,6,5,2,14,1,2],p [y3,gI,gJ,x,b0,e,fm,gS,y4] [1,-6,2,6,2,14,6,12,10],p [r0,jP,tN,bX,eB,b0,fB,jK] [6,4,2,4,2,6,3,6],p [r0,z2,f,qS,z3,z4,bY,f0,w] [-2,6,8,4,3,4,4,8,2]]
@[reducible] def c8:List FQ.C:=[p [y6,rC,fs,x,b0,e,rE,qS,y7,cL] [1,-6,2,6,2,14,6,12,10,10],p [jJ,gK,fA,gL,eB,b0,jN,rP,hV,rQ] [-1,4,4,1,3,3,2,1,4,1],p [tK,fs,x,b0,e,fm,tL,tM,yJ,cL] [-3,1,3,1,7,3,6,1,5,5],p [tK,fs,rD,b0,e,zi,tL,zj,tM,zk] [-3,1,3,1,7,3,6,3,1,8],p [tT,tU,zp,eB,b0,jN,fB,zq,hV,zr] [4,4,1,3,3,2,2,1,4,1]]
@[reducible] def c9:List FQ.C:=[p [zd,jv,fs,x,b0,e,q,jx,jy] [-1,1,2,43,2,51,1,1,4],p [jv,fs,x,b0,e,q,zD,jx,jy] [1,2,43,2,51,1,1,1,4],p [AK,AL] [1,1],p [w7,w8] [1,1],p [w9,wa] [1,1],p [qo,gG,wb] [4,1,1],p [qo,gG,wc] [4,1,1],p [qo,gG,wd] [4,1,1],p [wg,gI,gJ,x,jr,b0,e,fm,qr] [1,-1,2,6,5,2,14,1,2],p [wh,gI,gJ,x,jr,b0,e,fm,qr] [1,-1,2,6,5,2,14,1,2],p [wk,gI,gJ,x,b0,e,fm,qr,wl] [1,-6,2,6,2,14,6,12,10],p [wp,rC,fs,rD,b0,e,wq,rE,ws,wt] [1,-6,2,6,2,14,12,6,6,16],p [fZ,bX,fo,b0,q,qt,rF] [1,2,1,3,3,4,6],p [fZ,bX,b0,qt,rH,rI,df] [1,3,3,4,3,6,5],p [f,ww,wx] [2,1,1],p [qu,gK,qv,gL,bX,eB,b0,wy] [-3,12,8,4,8,4,12,12],p [wC,qw,wD,qx,fu,b0,A,rM,qy,qz,wE,wF] [-139,316,584,92,292,292,80,80,8,236,8,32],p [qu,gK,qv,gL,eB,b0,wN,rP,qz,rQ] [-1,4,4,1,3,3,2,1,4,1],p [fZ,fo,b0,qt,rR,wO,qA,wP] [1,3,3,4,3,2,3,8],p [wQ,wR,wS,wT,wU,wV] [1,-4,4,8,4,8],p [rT,wY,bX,wZ,b0,j,rU,rF] [-1,1,3,1,3,5,6,9],p [qC,rT,x0,bX,rU,rI,df,qD] [-5,-1,-1,1,2,3,3,1],p [qu,gK,qv,gL,qF,bY,qz,f0] [-3,12,8,4,6,6,12,14],p [x6,bX,fo,b0,j,gM,x7,x8] [1,38,1,39,1,8,4,1]]
@[reducible] def c10:List FQ.C:=[p [x9,bX,b0,qH,gM,qI,f0] [4,4,4,1,4,4,4],p [t4,bX,b0,gM,t5,t6,cL,xa,xb,t7] [1,195,195,28,40,12,40,20,3,24],p [t4,bX,b0,gM,t5,t6,cL,xc,xd,t7] [1,195,195,28,40,12,40,20,3,24],p [xg,bX,b0,qH,gM,qI,f0] [4,4,4,1,4,4,4],p [xi,bX,b0,qH,gM,qI,f0] [4,4,4,1,4,4,4],p [tq,qw,qW,qx,tr,fu,b0,A,qy,ts,qX,ya] [-30,180,140,55,19,21,21,6,3,49,12,3],p [jJ,gK,fA,gL,bX,eB,b0,jK] [-3,12,8,4,8,4,12,12],p [tq,qw,qW,qx,fu,b0,A,rM,qy,hV,yh,yi] [-139,316,584,92,292,292,80,80,8,236,8,32],p [jJ,yr,jP,bX,ys,b0,yt,tx,f0,yu] [-10,25,50,42,15,42,1,5,20,2],p [jJ,gK,fA,gL,qF,bY,hV,f0] [-3,12,8,4,6,6,12,14],p [tN,bX,b0,j,tO,fB,tx,qU,f0] [2,16,16,6,2,5,10,10,4],p [hY,i0,yO,tr,fu,b0,A,i1,gZ,ts,yP,yQ] [140,180,55,19,21,21,30,60,3,49,12,3],p [tT,tU,zw,bX,eB,b0,jN,fB,zx,zy] [12,24,1,10,21,31,20,4,11,1],p [hY,i0,r1,fu,b0,A,zz,l0,i1,gZ,zA,tV] [1566,145,15,812,812,260,29,319,580,26,104,41],p [hY,i0,r1,r2,zB,fu,b0,l0,i1,gZ,qX,tV] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],p [fA,bX,eB,b0,jN,r3,fB,jK] [8,4,6,10,2,2,5,10],p [hY,i0,r2,fu,b0,A,l0,i1,gZ,tW,zI,tX] [174,-15,35,63,63,8,51,80,4,59,16,4],p [zM,qW,zN,zO,zP,zQ,zR,zS,zT,zU,zV] [1015,4466,165,812,8120,340,609,170,2233,680,335],p [ft,r2,tY,zX,A,gZ,tW,qX,b,zY,tX] [48,5,5,40,2,1,5,4,48,20,1],p [fA,tY,bX,eB,b0,r3,fB,jK] [8,2,6,4,10,2,5,10],p [hY,i0,r1,A3,fu,b0,A,l0,i1,gZ,A4,A5] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],p [fA,bX,eB,b0,A6,r3,fB,hV] [8,4,6,10,2,2,5,10],p [w0,r6,qS,Ag,w1,qA,bY,Ah,df] [-10,5,12,10,2,10,5,18,11],p [r0,jP,Al,qF,tO,fB,bY,Am,f0] [-2,12,2,10,4,9,10,18,22]]
@[reducible] def c11:List FQ.C:=[p [jX,fA,Au,r6,Av,bY,df,Aw] [8,24,18,5,2,5,11,8],p [w0,jP,Ax,g7,Ay,w1,Az,qE,AA] [8,96,9,49,1,20,36,379,9]]
@[reducible] def c12:List FQ.C:=[p [cp,W,B,l,tz,h,d,e,hL,gT,tA,b,bs,cB] [1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,3499558030,1977108629,28714506,1798048733,8135852500,28792512,12],p [cp,B,l,cR,h,d,e,A,q,j,gU,tB,cB] [-558106755,1642778000,hG,ds,e3,d5,4063169501,818999124,ho,1205392499,dV,2029177374,1],p [cp,W,tC,cR,f,h,d,q,j,gU,b,tD,cB] [547504150,907043819,932798232,ce,41879320,cn,cW,1889896178,32272817,cy,dD,932763231,2],p [cp,l,x,h,d,e,q,qL,gU,gT,b,hP,bs,cB] [115086535,153866788,291592668,e3,d5,16001,ho,145805834,dV,ds,677992042,291579667,ds,1],p [cp,B,jS,l,z,h,d,e,q,gU,gT,b,bs,cB] [-176525133,437398502,437430503,eV,437417502,e3,d5,437433503,ho,dV,ds,823797876,ds,1],p [cp,B,l,g,h,d,e,A,q,j,tB,jT,bs,cB] [-562905507,1642778000,hG,dV,e3,d5,4063169501,823797876,eV,1205392499,2031576750,ds,ds,1],p [cp,W,tC,cR,f,g,h,d,q,j,b,tD,cB] [547504150,907043819,932798232,ce,41879320,cy,cn,cW,1830209546,32272817,dD,932763231,2],p [cp,W,yE,l,z,g,h,d,q,yF,b,jT,bs,cB] [-2455607537,1730328998,1749635009,32272817,19213006,59686632,375922960,40836368,3492901812,1739967503,3295162503,1749565007,1749565007,4],p [cp,l,x,g,h,d,e,q,qL,b,jT,hP,bs,cB] [114286743,154666580,288393500,dV,e3,d5,16001,eV,146605626,677192250,ds,290779875,ds,1],p [cp,B,jS,l,z,g,h,d,e,q,b,jT,bs,cB] [-178924509,434999126,437430503,eV,439816878,dV,e3,d5,439832879,eV,823797876,ds,ds,1],p [cp,B,l,gW,tE,g,h,d,e,q,b,tF,bs,cB] [963987991,874771002,458325161,879607754,442203253,cy,cn,cW,893984008,cJ,1205392499,446976003,ce,2],p [cp,g7,f,g,h,d,q,gT,jU,b,I,w,bs,cB] [hd,453539410,8079954,dV,e3,d5,eV,6429853,4030477,hG,907043819,437385501,6429853,1],p [cp,B,g7,l,g,h,d,q,g8,b,I,w,cB] [hd,4779752,427819998,12859706,dV,e3,d5,eV,ds,818999124,850825243,432605749,1],p [eD,qN,x,cR,g,h,d,q,jB,en,b,qG,cB] [350042356,437385501,171707381,ds,dV,e3,d5,eV,hd,lM,hG,273752075,1],p [cp,B,g7,z,g,h,d,q,gT,jU,b,I,bs,cB] [76319283,429305547,461613365,445465455,cy,cn,cW,cJ,12859706,eV,dD,493851181,12859706,2],p [cp,B,g7,l,z,g,h,d,q,g8,b,I,cB] [89178989,442165253,423034247,25719412,432605749,cy,cn,cW,cJ,ce,1637998248,403833239,2],p [cp,B,g7,gW,g,h,q,tG,jU,b,I,w,bs,cB] [465074209,193451272,511014723,350888367,dV,e3,eV,5104546,55075937,hG,713592547,218411499,57475313,1],p [eD,qN,tH,gW,x,cR,g,h,q,jB,en,tG,b,cB] [-243680617,823725542,580024835,236702525,943857781,ce,cy,cn,cJ,930148418,556955237,d5,dD,2],p [cp,B,l,gW,x,tE,g,h,q,tI,b,bs,yG,cB] [5967204715,2471176626,713592547,6920992907,116716100,3176759461,hH,gy,ht,iI,4277560433,ii,1562039079,6],p [cp,B,tJ,l,gW,g,h,d,e,q,b,tF,bs,cB] [1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,1787968016,32243816,2410784998,451748753,9597504,4],p [cp,B,g7,tJ,l,gW,g,h,d,q,tI,b,bs,cB] [174832098764,164264818316,96079354713,4889817699,48731133502,129097425923,5908976568,37216373040,466864400,3192137784,1787968016,280684963178,950152896,396],p [db,l,x,z,g,h,e,q,j,yH,gT,b,bs,cB] [cW,56958276,1711942548,956507740,cy,cn,2038703494,cJ,102154922,217361501,25216936,1606759384,ce,2],p [B,l,dh,cR,g,h,d,e,q,yI,b,w,cB] [865199500,310932744,285213332,ce,cy,cn,cW,294842838,cJ,hd,1352784916,9571502,2]]
@[reducible] def c13:List FQ.C:=[p [l,r,cZ,cR,f,g,h,d,A,q,eb,b,cr,bh] [lM,1043499474,72079054,ce,273148549,cy,cn,cW,94848575,88200962,12000,1471070619,354857109,2],p [bS,bp,eJ,dI,x,h,q,cS,ec,yN,d0,b,I,bs,bh] [4743301232,6473667816,2050999600,4610622376,3087142344,gy,349934724,1803032163,61254552,155488260,5271533620,iV,2355120570,ii,6],p [bS,bp,eJ,db,dI,dz,h,q,ec,d0,b,yR,I,bs,bh] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,167203624830,4171012746,182315807619,482274576,201],p [bS,bp,eJ,db,dI,dz,h,q,ec,yS,d0,b,I,bs,bh] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,167203624830,182315807619,482274576,201],p [bS,bp,eJ,db,dI,dz,x,h,q,yT,d0,b,I,bs,bh] [679592758,943765329,301979975,iI,1704300467,822959331,1792566501,281942220,113712810,44764974,1789737881,2495576490,928564956,7198128,3],p [bS,bp,ft,dI,cR,h,q,cS,ec,d0,b,yZ,I,jW,bh] [4315766544,2157889272,1021952152,4955206792,ce,cn,220303748,601010721,cW,1073511340,2685669812,51829420,1814087638,2055798352,2],p [bS,bp,db,dI,x,cR,h,q,cS,ec,d0,b,I,jW,bh] [3071860464,1535936232,12957355,3866788972,1678893,ce,cn,90730198,393693041,7460829,1021681920,dD,1812408745,1485674732,2],p [bS,bp,dI,x,cR,g,h,q,cS,tQ,d0,b,I,jW,bh] [2682311824,1341161912,3219661152,386902544,ce,cy,cn,cJ,iP,d5,971420420,dD,1427185094,1239070992,2],p [bS,bp,eJ,dI,cR,f,g,h,q,cS,z5,d0,bY,I,bh] [2682287824,4636031256,1647434672,2034355616,ii,113232372,hH,gy,ht,1190486643,iI,3336604892,iV,6054808434,6],p [bp,r,zg,cR,g,h,d,e,q,c,eb,g9,jY,b,bh] [-1481370492,2727538832,1426588396,ii,hH,gy,61254552,2991629502,ht,54782096,2962776984,848647273,1613310824,2137976188,6],p [bp,l,r,tz,h,d,e,j,hL,eb,g9,tA,b,bs,bh] [-855639996,1839877052,3470357504,879633756,939807400,102090920,2639061278,1386744596,1508971984,1711339992,876641847,1359755404,6478711248,23993760,10],p [l,r,cR,h,d,e,q,j,eb,jZ,gU,b,tR,bh] [273752075,526564490,ds,e3,d5,714528971,ho,220038089,6000,hd,dV,558106755,354857109,1],p [bS,bp,tS,l,f,h,d,q,j,g9,gU,b,I,bs,bh] [9585504,ce,879633756,cJ,9635504,cn,cW,75808540,971420420,263291745,cy,1647595752,1749600006,ce,2],p [l,r,cR,h,d,e,q,j,eb,jZ,i,b,tR,bh] [273752075,526564490,ds,e3,d5,714528971,ho,220038089,6000,hd,dV,558106755,354857109,1],p [bS,bp,tS,r,cR,f,g,h,d,q,jZ,g9,b,jW,bh] [1736749260,868386630,997209834,3628175276,9597504,3711933916,59686632,375922960,40836368,32243816,1685334436,113310835,3327435320,868386630,4],p [bS,bp,zl,l,x,g,h,d,e,q,g9,zm,b,bs,bh] [9585504,ce,1264631672,309333160,576787000,cy,cn,cW,32002,cJ,116686119,971420420,1354384500,ce,2],p [bS,bp,l,r,g,h,d,e,q,j,zn,g9,b,bs,bh] [9585504,ce,309333160,576787000,cy,cn,cW,32002,cJ,687844672,293211252,116686119,1354384500,ce,2],p [bp,db,l,x,g,h,e,q,eb,g9,zo,b,w,bs,bh] [-956507740,cW,1038682952,705000936,cy,cn,2063920430,cJ,1913027480,764363175,981724676,625034708,971610748,ce,2],p [bS,bp,eJ,db,eH,r,h,q,j,ec,jU,b,I,bs,bh] [1950595124,2245650450,635167444,38872065,2362158246,1910539011,gy,272190594,1789674193,22382487,174967362,iV,3531723903,189363618,6],p [bS,bp,g3,r,h,q,dJ,cS,ec,zv,g4,b,I,bs,bh] [1854567024,106889672,1054759904,1029047448,cn,116644908,410199920,601010721,cW,51829420,864863732,dD,785040190,ce,2],p [bp,db,l1,dz,r,h,q,eb,g8,r4,b,zC,I,r5,bh] [-260892369,16888329,277780698,327753673,502598539,e3,ho,521790738,ds,dV,hG,6679237,404445280,602197760,1],p [bp,db,l1,g3,dz,zW,h,q,eb,g8,dJ,g4,bY,I,bh] [-1108640975,51045460,1159686435,1602784104,1371598885,74608290,469903700,40304770,72045398,11996880,536316638,3552229786,4159294150,4535219095,5],p [bp,db,zZ,l1,dz,h,q,eb,g8,r4,g4,b,I,r5,bh] [-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,25787623730,28118358389,31735692574,31],p [db,A0,l1,g3,dz,h,q,eb,g8,r4,g4,b,I,r5,bh] [20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,25787623730,28118358389,8570072965,31]]
@[reducible] def c14:List FQ.C:=[p [bS,bp,g3,dz,h,q,g8,dJ,cS,ec,qV,g4,b,I,bh] [5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,8318588300,9070438190,10],p [bS,bp,A1,g3,dz,x,h,q,tt,dJ,g4,b,I,bs,bh] [1109374556,11996880,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,4159294150,3283153900,11996880,5],p [bS,bp,db,r,h,e,q,qT,cS,ec,b,tZ,bs,A2,bh] [123481246536,61740683268,3994683629,119835201379,1879614800,101694324999,907301980,105753272100,19397370726,74608290,16637176600,3865110079,47987520,57324970669,20],p [bS,bp,db,eH,r,h,q,dJ,cS,ec,b,A7,I,bs,bh] [18307637284,1768158250,757688722,21990346762,32352882674,4511075520,2177524752,3692902196,240308411,179059896,39929223840,446712202,11185220638,115170048,48],p [bS,bp,db,eH,A8,r,h,q,dJ,ec,b,tZ,I,bs,bh] [74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,8694168502,15037153544,705779484,168867342490,1804826329,48756025598,487073328,203],p [bS,bp,db,eH,r,h,q,j,qT,dJ,ec,b,I,bs,bh] [3324502112,275301260,64786775,3936930410,3475843955,939807400,453650990,3129810799,110265358,693489898,37304145,8318588300,5594594235,23993760,10],p [bS,bp,r,A9,g,h,q,j,f3,cS,tQ,b,I,bs,bh] [1448039584,724025792,386902544,617136120,cy,cn,cJ,364214128,396832372,iP,d5,dD,1427185094,ce,2],p [bS,bp,f,g,h,q,e6,f3,cS,Aa,Ab,b,I,bs,bh] [1448039584,724025792,113841904,cy,cn,cJ,867508344,396832372,iP,617136120,d5,dD,2064459862,ce,2],p [bS,bp,f,g,h,q,e6,dJ,cS,ga,bY,I,Ac,bs,bh] [1503346016,-97292168,504102800,cy,cn,cJ,470675972,424485588,636724891,d5,dD,2488945450,479792020,ce,2],p [bS,bp,r7,f,g,h,q,e6,dJ,ga,Ad,bY,I,bs,bh] [1211465476,-243230420,1984144405,3170431673,74608290,469903700,40304770,539965039,424489079,25522730,636724891,4159294150,5585638734,11996880,5],p [bS,bp,f,g,h,q,e6,Ae,cS,ga,Af,bY,I,bs,bh] [9272026512,4636031256,11903222372,hH,gy,ht,3423842992,8582358756,1190486643,iI,4927907760,iV,9478651426,4942304016,6],p [bS,bp,Ai,f,g,h,q,Aj,cS,ga,jY,bY,I,Ak,bh] [3090675504,1545343752,3423842992,1685178796,cy,cn,cJ,ce,iP,d5,563056740,dD,2018269478,1647434672,2],p [bS,bp,r7,g,h,q,dJ,ga,jY,bY,An,I,w,bs,bh] [47128901612,-28688389390,147112684760,2387465280,15036918400,1289752640,26126660098,2907228955,91452250742,133097412800,4181003190,203271590140,77774455146,383900160,160],p [bp,Ao,r7,Ap,f,g,h,q,eb,dJ,jY,bY,I,bs,bh] [-3185508745,3202304377,1348529287,71463644,867816160,104451606,657865180,56426678,2289640874,1020354654,5440680778,5823011810,6349306733,16795632,7],p [bS,bp,f,g,h,q,e6,jZ,cS,ga,Aq,bY,I,bs,bh] [9272026512,4636031256,11903222372,hH,gy,ht,3423842992,8582358756,1190486643,iI,4927907760,iV,9478651426,4942304016,6],p [bp,f,g,h,q,e6,eb,Ar,cS,ga,As,bY,I,At,bh] [-1315442500,2060549956,cy,cn,cJ,187685580,2630897000,1218150332,iP,d5,1213351580,dD,2205955058,2860786252,2],p [bS,bp,jS,w4,AB,g,h,q,dJ,cS,bY,I,AC,bs,bh] [1049065600,-157699992,1653659212,162498744,cW,cy,cn,cJ,341119396,500196419,dD,1814087638,615098756,ce,2],p [bS,bp,db,jS,w4,AD,f,g,h,q,dJ,bY,I,bs,bh] [2209653102,-46108073,91881828,5614235342,159584285,2468877993,1949445682,134294922,845826660,72548586,575480812,7486729470,8163394371,21594384,9],p [bS,bp,eJ,r,g,h,e,q,j,dJ,cS,AE,b,bs,bh] [1727969576,1056370532,316493620,2437902144,cy,cn,623814506,cJ,107346752,220303748,601010721,cW,dD,ce,2],p [bS,eD,bp,tH,db,r,cR,f,g,h,q,f3,cS,b,bh] [2355620880,-1425991698,1177816440,1157398256,cW,3240079336,ce,2648994952,cy,cn,cJ,2248240732,274319777,dD,2],p [AF,AG,bp,eJ,l,r,cR,g,d,e,q,j,b,bu,bh] [-187961480,-62687160,187929480,62643160,lM,698271871,ce,cy,cW,322482913,cJ,335791709,1471070619,166927629,2],p [AH,bp,eJ,l,r,cR,g,d,e,q,j,AI,b,bu,bh] [-100000,563788440,187929480,577941123,2094815613,ii,hH,61254552,967448739,ht,1007375127,cn,4413211857,500782887,6],p [bp,eJ,l,r,cR,g,d,e,q,j,jD,AJ,b,bu,bh] [187929480,62643160,lM,698271871,ce,cy,cW,322482913,cJ,335791709,62687160,125274320,1471070619,166927629,2]]
@[reducible] def c15:List FQ.C:=[p [cp,W,z,cZ,dh,f,g,h,d,U,qn,q,c,o,b,bt] [-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,772,lg,10514144,96645000,548684401,63494756,cg,871162744,2],p [cp,W,z,cZ,dh,f,g,d,U,q,c,o,b3,cv,b,bt] [-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,lg,10514144,548684401,63494756,cg,772,96645000,871162744,2],p [B,ba,J,dh,f,h,c,o,w2,en,i,f5,l2,b,dA,bt] [16476205392,2283304708,bL,ji,14476501272,bJ,bU,d9,bG,1015816276,de,bK,2923151109,ca,6087456644,12],p [B,ba,J,dh,f,c,o,b3,cv,en,i,f5,l2,b,dA,bt] [16476205392,2283304708,bL,ji,14476501272,bU,d9,bJ,bG,1015816276,de,bK,2923151109,ca,6087456644,12],p [B,w5,ba,J,dh,f,h,c,o,en,i,f5,w6,b,dA,bt] [16476205392,bG,2283304708,bL,ji,14476501272,bJ,bU,d9,1015816276,de,bK,2343281109,ca,6087456644,12],p [cp,W,z,cZ,dh,f,g,h,d,U,qn,q,c,o,b,bm] [-311974426,310871864,eS,508993931,16000,145879191,gv,100,gx,he,h6,310855864,gr,cK,405810312,1],p [cp,W,z,cZ,dh,f,g,d,U,q,c,o,b3,cv,b,bm] [-311974426,310871864,eS,508993931,16000,145879191,gv,gx,he,310855864,gr,cK,100,h6,405810312,1],p [B,ba,J,dh,f,h,c,o,w2,en,i,f5,l2,b,dA,bm] [8272881048,1433776084,cP,oK,7282925010,bV,dd,eM,cI,365588896,lW,cM,1125240693,cN,2988097382,6],p [B,ba,J,dh,f,c,o,b3,cv,en,i,f5,l2,b,dA,bm] [8272881048,1433776084,cP,oK,7282925010,dd,eM,bV,cI,365588896,lW,cM,1125240693,cN,2988097382,6],p [B,w5,ba,J,dh,f,h,c,o,en,i,f5,w6,b,dA,bm] [8272881048,cI,1433776084,cP,oK,7282925010,bV,dd,eM,365588896,lW,cM,1016714637,cN,2988097382,6],p [cp,W,z,cZ,dh,f,g,h,d,U,qn,q,c,o,b,b4] [-746405934,412509729,ie,1005839979,32000,73715147,77472478,bQ,i5,iz,j8,412477729,je,cs,jj,2],p [cp,W,z,cZ,dh,f,g,d,U,q,c,o,cC,hO,b,b4] [-746405934,412509729,ie,1005839979,32000,73715147,77472478,i5,iz,412477729,je,cs,bQ,j8,jj,2],p [B,ba,b7,dh,f,h,c,o,xA,en,i,f5,tc,b,dA,b4] [8180004102,625224928,ef,cX,7163620356,bV,er,cV,ep,759869650,eP,ev,1295206899,iH,3165085328,6],p [B,ba,b7,dh,f,c,o,cC,hO,en,i,f5,tc,b,dA,b4] [8180004102,625224928,ef,cX,7163620356,er,cV,bV,ep,759869650,eP,ev,1295206899,iH,3165085328,6],p [B,xB,ba,b7,dh,f,h,c,o,en,i,f5,xC,b,dA,b4] [8180004102,ep,625224928,ef,cX,7163620356,bV,er,cV,759869650,eP,ev,1063786287,iH,3165085328,6]]
@[reducible] def c16:List FQ.C:=[p [b5,dy,W,B,gO,z,J,h,e,A,j,c,bd,bo,cD,b,bt] [l6,ew,935375458,la,hi,oS,bB,bx,7688469586,1074369222,2479758476,bv,bz,bA,gw,bI,4],p [b5,dy,W,B,gO,z,J,e,A,j,c,b3,bo,cv,cD,b,bt] [l6,ew,935375458,la,hi,oS,bB,7688469586,1074369222,2479758476,bv,bx,bA,bz,gw,bI,4],p [b5,W,B,z,J,h,e,A,c,bd,bo,cD,ci,dH,b,cr,bt] [rf,ow,oJ,oZ,bL,bJ,oO,lO,bU,bG,bK,fF,ew,d8,ca,qf,12],p [b5,W,B,z,J,e,A,c,b3,bo,cv,cD,ci,dH,b,cr,bt] [rf,ow,oJ,oZ,bL,oO,lO,bU,bJ,bK,bG,fF,ew,d8,ca,qf,12],p [b5,W,B,J,f,g,h,q,c,bd,bo,ci,b,b2,eF,w,bt] [rh,eU,qd,bL,q2,de,bJ,o2,bU,bG,bK,dL,ca,lm,lv,lj,12],p [b5,W,B,J,f,g,q,c,b3,bo,cv,ci,b,b2,eF,w,bt] [rh,eU,qd,bL,q2,de,o2,bU,bJ,bK,bG,dL,ca,lm,lv,lj,12],p [b5,x,z,J,h,e,A,j,c,bd,bo,i,eG,b,y,b2,bt] [cT,im,iZ,bB,bx,iU,eW,oL,bv,bz,bA,dq,cg,bI,dp,eh,4],p [b5,x,z,J,e,A,j,c,b3,bo,cv,i,eG,b,y,b2,bt] [cT,im,iZ,bB,iU,eW,oL,bv,bx,bA,bz,dq,cg,bI,dp,eh,4],p [b5,W,B,z,J,g,h,e,q,c,bd,bo,e9,b,b2,w,bt] [cT,es,oC,lp,bB,dc,bx,lU,es,bv,bz,bA,cg,bI,d8,os,4],p [b5,W,B,z,J,g,e,q,c,b3,bo,cv,e9,b,b2,w,bt] [cT,es,oC,lp,bB,dc,lU,es,bv,bx,bA,bz,cg,bI,d8,os,4],p [b5,B,x,ea,z,J,h,e,A,c,bd,bo,i,eI,b,y,bt] [cT,lk,om,fS,hp,bB,bx,o4,ll,bv,bz,bA,dq,cg,bI,dp,4],p [b5,B,x,ea,z,J,e,A,c,b3,bo,cv,i,eI,b,y,bt] [cT,lk,om,fS,hp,bB,o4,ll,bv,bx,bA,bz,dq,cg,bI,dp,4],p [b5,x,z,J,gV,h,e,A,j,c,bd,bo,i,b,y,b2,bt] [cT,im,iZ,bB,cg,bx,iU,eW,3013525056,bv,bz,bA,dq,bI,dp,eh,4],p [b5,B,x,z,J,hX,h,e,A,c,bd,bo,i,b,y,b2,bt] [cT,334385424,1225300368,3483727800,bB,cg,bx,1596760508,iw,bv,bz,bA,dq,bI,dp,eh,4],p [b5,x,z,J,gX,h,e,A,c,bd,bo,i,di,b,y,cr,bt] [-9829045919,15482588472,37256372284,2419513756,446388064,16984,13761143316,22092451304,1396884632,2126190000,231311168,17184061532,dM,19165580368,15346395812,5528514156,44],p [b5,B,x,z,J,hZ,h,e,A,c,bd,bo,i,b,y,b2,bt] [-2680648887,445171192,4233886184,10451183400,bL,27899254,bJ,4790281524,eU,bU,bG,bK,eg,ca,dt,1115970160,12],p [b5,x,z,J,i2,h,e,A,j,c,bd,bo,i,b,y,b2,bt] [-2680648887,4679057376,11567153560,bL,13949627,bJ,7022221844,eU,670798968,bU,bG,bK,eg,ca,dt,eh,12],p [b5,W,B,J,f,g,q,c,b3,bo,cv,ci,di,b,b2,w,bt] [-12913168015,30126069960,43703573340,e1,24267374880,dY,13386517560,fH,dX,e0,dZ,98015284,689954694,26134882320,53726146260,4611533770,60],p [b5,W,B,z,J,f,g,h,q,c,bd,bo,dj,b,b2,w,bt] [cT,iw,o0,lu,bB,ld,dc,bx,eW,bv,bz,bA,cg,bI,op,oB,4],p [b5,W,B,z,J,f,g,q,c,b3,bo,cv,dj,b,b2,w,bt] [cT,iw,o0,lu,bB,ld,dc,eW,bv,bx,bA,bz,cg,bI,op,oB,4],p [d1,dy,W,B,gO,z,J,h,e,A,j,c,bO,dk,cD,b,bt] [l6,ew,935375458,la,hi,oS,bB,bx,7688469586,1074369222,2479758476,bv,bz,bA,gw,bI,4],p [d1,W,B,z,J,h,e,A,c,bO,dk,cD,ci,dH,b,cr,bt] [rf,ow,oJ,oZ,bL,bJ,oO,lO,bU,bG,bK,fF,ew,d8,ca,qf,12],p [d1,W,B,J,f,g,h,q,c,bO,dk,ci,b,b2,eF,w,bt] [rh,eU,qd,bL,q2,de,bJ,o2,bU,bG,bK,dL,ca,lm,lv,lj,12],p [d1,x,z,J,h,e,A,j,c,bO,dk,i,eG,b,y,b2,bt] [cT,im,iZ,bB,bx,iU,eW,oL,bv,bz,bA,dq,cg,bI,dp,eh,4]]
@[reducible] def c17:List FQ.C:=[p [d1,W,B,z,J,g,h,e,q,c,bO,dk,e9,b,b2,w,bt] [cT,es,oC,lp,bB,dc,bx,lU,es,bv,bz,bA,cg,bI,d8,os,4],p [d1,B,x,ea,z,J,h,e,A,c,bO,dk,i,eI,b,y,bt] [cT,lk,om,fS,hp,bB,bx,o4,ll,bv,bz,bA,dq,cg,bI,dp,4],p [d1,W,B,J,f,g,h,q,c,bO,dk,ci,di,b,b2,w,bt] [-12913168015,30126069960,43703573340,e1,24267374880,dY,dX,13386517560,fH,dZ,e0,98015284,689954694,26134882320,53726146260,4611533770,60],p [d1,W,B,z,J,f,g,h,q,c,bO,dk,dj,b,b2,w,bt] [cT,iw,o0,lu,bB,ld,dc,bx,eW,bv,bz,bA,cg,bI,op,oB,4],p [dy,W,B,z,J,h,f4,e,A,c,dl,bO,d2,cD,b,cr,bt] [ew,1353361762,la,2813903292,bB,bx,hi,2450295098,656382918,bv,bA,bz,892879621,gw,bI,2897744780,4],p [W,B,z,J,h,e,A,c,dl,bO,d2,cD,ci,dH,b,cr,bt] [ow,oJ,oZ,bL,bJ,oO,lO,bU,bK,bG,2957966407,fF,ew,d8,ca,qf,12],p [W,B,J,f,g,h,q,c,dl,bO,d2,ci,b,b2,eF,w,bt] [eU,qd,bL,q2,de,bJ,o2,bU,bK,bG,5572437277,dL,ca,lm,lv,lj,12],p [x,z,J,h,e,A,j,c,dl,bO,i,d2,eG,b,y,b2,bt] [im,iZ,bB,bx,iU,eW,oL,bv,bA,bz,dq,qg,cg,bI,dp,eh,4],p [W,B,z,J,g,h,e,q,c,dl,bO,d2,e9,b,b2,w,bt] [es,oC,lp,bB,dc,bx,lU,es,bv,bA,bz,qg,cg,bI,d8,os,4],p [B,x,ea,z,J,h,e,A,c,dl,bO,i,d2,eI,b,y,bt] [lk,om,fS,hp,bB,bx,o4,ll,bv,bA,bz,dq,qg,cg,bI,dp,4],p [W,B,J,f,g,h,q,c,dl,bO,d2,ci,di,b,b2,w,bt] [30126069960,43703573340,e1,24267374880,dY,dX,13386517560,fH,e0,dZ,12913168015,98015284,689954694,26134882320,53726146260,4611533770,60],p [W,B,z,J,f,g,h,q,c,dl,bO,d2,dj,b,b2,w,bt] [iw,o0,lu,bB,ld,dc,bx,eW,bv,bA,bz,qg,cg,bI,op,oB,4],p [d3,l,r,N,r8,f,d,j,o,b3,bi,i,cj,bH,b,cL,V] [bK,fK,gf,bL,12069419,jh,bJ,i6,d9,17176351444,bG,de,fE,bU,go,gD,12],p [b5,l,r,N,f,d,j,o,b3,ck,bi,i,cj,bH,b,cL,V] [ee,fK,gf,bL,jh,bJ,i6,d9,17176351444,bK,bG,de,fE,bU,go,gD,12],p [b5,cl,l,r,N,f,d,j,o,ck,bi,dm,i,cj,b,cL,V] [ee,i4,fK,gf,bL,jh,bJ,i6,d9,bK,bG,17176351444,de,fE,go,gD,12],p [b5,eo,l,r,N,f,d,j,o,ck,bi,dn,i,cj,b,cL,V] [ee,-17049361932,fK,gf,bL,jh,bJ,i6,d9,bK,bG,bv,de,fE,go,gD,12],p [b5,l,r,N,f,d,j,o,ck,bi,i,gb,gc,cj,b,cL,V] [ee,fK,gf,bL,jh,bJ,i6,d9,bK,bG,de,16795382908,bU,fE,go,gD,12],p [r,f,d,U,j,o,b3,bi,rq,i,jk,bH,b,e4,cL,rr,V] [2281311622,3806184719,772,lg,77648833,cg,807254987,96645000,51339854,83530260,10514144,63494756,575193039,1858157117,dp,295969705,2],p [b6,l,r,f,g,d,A,j,c,o,fW,bw,fX,eY,dR,b,V] [3343190658,gd,hz,8010178751,gl,2316,3527159938,iX,gj,dM,2343281118,ee,fL,gp,gs,gh,6],p [js,b6,wj,l,r,N,b0,g,d,e,j,c,o,fi,bO,br,V] [1037468567,2228793772,5870441056,2746066232,1670308784,bB,1003740744,dc,bx,5724192828,2455672716,bv,dL,bz,bA,es,4],p [ju,b6,l,r,N,f,g,d,j,c,o,cv,e5,wo,b,br,V] [ee,6686381316,fK,gf,bL,21061290084,de,bJ,12798714520,bU,d9,bK,bG,fE,go,ji,12],p [ju,b6,wu,l,ba,N,f,d,j,c,o,hM,hL,cv,e5,b,V] [ee,6686381316,fE,fK,gf,bL,9741177992,bJ,12377944500,bU,d9,1946987620,de,bK,bG,go,12],p [b5,dy,W,z,J,h,f4,e,A,c,bd,bo,fW,cD,b,qG,bm] [-867639106,70567130,1006250273,4231179419,eO,bf,277824340,3516302768,2074226953,f9,ff,f7,426256107,gv,fb,1338503513,4],p [b5,t3,z,J,h,f4,e,c,bd,bo,cD,dH,x4,b,br,cr,bm] [-716088073,637666812,2477580586,cd,bQ,221001959,1475882864,ch,bZ,cf,fe,59044471,141134260,co,1361939250,2520449870,2]]
@[reducible] def c18:List FQ.C:=[p [b5,dy,W,x,z,J,h,e,j,c,hM,bd,bo,cD,dH,b,bm] [rg,fc,1361939250,oF,2507017126,cd,bQ,4714758147,1250241530,ch,1291372120,bZ,cf,ix,lw,co,2],p [b5,dy,W,B,z,J,h,f4,e,A,j,c,bd,bo,x5,b,bm] [-268013785,fe,ej,1098621054,lJ,cd,bQ,fe,2673314284,678747535,923989093,ch,bZ,cf,fh,co,2],p [b5,dy,W,B,z,J,e,A,c,b3,bo,cv,cD,dH,b,cr,bm] [rg,fc,716253190,oF,1446337953,cd,1302027681,645686060,ch,bQ,cf,bZ,ix,lw,co,1060679173,2],p [b5,W,B,z,J,h,e,A,c,bd,bo,cD,ci,dH,b,cr,bm] [ra,lS,lT,oj,cP,bV,o8,lf,dd,cI,cM,62177163,fc,ek,cN,ox,6],p [b5,W,B,z,J,e,A,c,b3,bo,cv,cD,ci,dH,b,cr,bm] [ra,lS,lT,oj,cP,o8,lf,dd,bV,cM,cI,62177163,fc,ek,cN,ox,6],p [b5,W,B,J,f,g,h,q,c,bd,bo,ci,b,b2,eF,w,bm] [rb,iA,lZ,eO,lc,lF,bf,l9,f9,ff,f7,iN,fb,oq,iR,oN,4],p [b5,W,B,J,f,g,q,c,b3,bo,cv,ci,b,b2,eF,w,bm] [rb,iA,lZ,eO,lc,lF,l9,f9,bf,f7,ff,iN,fb,oq,iR,oN,4],p [b5,x,z,J,h,e,A,j,c,bd,bo,i,eG,b,y,b2,bm] [ed,hF,hj,cd,bQ,h8,hw,lL,ch,bZ,cf,e2,cK,co,ej,gn,2],p [b5,x,z,J,e,A,j,c,b3,bo,cv,i,eG,b,y,b2,bm] [ed,hF,hj,cd,h8,hw,lL,ch,bQ,cf,bZ,e2,cK,co,ej,gn,2],p [b5,W,B,z,J,g,h,e,q,c,bd,bo,e9,b,b2,w,bm] [ed,eL,lB,oR,cd,fh,bQ,lb,eL,ch,bZ,cf,cK,co,ek,o5,2],p [b5,W,B,z,J,g,e,q,c,b3,bo,cv,e9,b,b2,w,bm] [ed,eL,lB,oR,cd,fh,lb,eL,ch,bQ,cf,bZ,cK,co,ek,o5,2],p [b5,B,x,ea,z,J,h,e,A,c,bd,bo,i,eI,b,y,bm] [ed,oX,46986967,et,lN,cd,bQ,li,oY,ch,bZ,cf,e2,cK,co,ej,2],p [b5,B,x,ea,z,J,e,A,c,b3,bo,cv,i,eI,b,y,bm] [ed,oX,46986967,et,lN,cd,li,oY,ch,bQ,cf,bZ,e2,cK,co,ej,2],p [b5,x,z,J,gV,h,e,A,j,c,bd,bo,i,b,y,b2,bm] [ed,hF,hj,cd,cK,bQ,h8,hw,1440779140,ch,bZ,cf,e2,co,ej,gn,2],p [b5,B,x,z,J,hX,h,e,A,c,bd,bo,i,b,y,b2,bm] [ed,239499440,467056612,1677988286,cd,cK,bQ,583254316,1079670730,ch,bZ,cf,e2,co,ej,gn,2],p [b5,x,z,J,gX,h,e,A,c,bd,bo,i,di,b,y,cr,bm] [-4796458073,6931977282,18711970331,1233463088,224037144,2200,6083856556,11876378030,680602978,397928872,580577470,9018699745,ct,8927826864,8106768021,1986272255,22],p [b5,B,x,z,J,hZ,h,e,A,c,bd,bo,i,b,y,b2,bm] [-872083286,292301260,1120810844,3355976572,eO,9334881,bf,1166508632,iA,f9,ff,f7,eL,fb,1473957822,373395240,4],p [b5,x,z,J,i2,h,e,A,j,c,bd,bo,i,b,y,b2,bm] [-1744166572,2826224208,7458743624,oE,9334881,800,3826598224,4318682920,162187960,iB,lz,lQ,3279527180,oe,2947915644,373395240,8],p [b5,W,B,J,f,g,q,c,b3,bo,cv,ci,di,b,b2,w,bm] [-62594330680,rm,rn,16819951200,ri,12435432600,77936680500,9280949700,30000,7916965500,5426302800,562383154,hm,rj,rp,34105391335,cF],p [b5,B,z,J,gV,h,e,A,j,c,bd,bo,i,b,y,b2,bm] [ed,hF,hj,cd,cK,bQ,h8,hw,2147335192,ch,bZ,cf,e2,co,ej,gn,2],p [b5,x,z,J,gX,h,e,A,j,c,bd,bo,i,dj,b,y,bm] [-4360416430,7065560520,19580347160,1121330080,196032501,2000,11433471760,10796707300,2225771695,618729980,361753520,527797700,ja,ct,8116206240,7369789110,20],p [b5,W,B,J,f,g,q,c,b3,bo,cv,ci,dj,b,b2,w,bm] [-52313545690,rk,rl,13455960960,73536986700,9948346080,62349344400,7424759760,24000,6333572400,4341042240,2290294,hm,97394474880,ro,26165272495,240],p [d1,dy,W,B,z,J,h,e,A,c,bO,dk,cD,dH,b,cr,bm] [rg,fc,716253190,oF,1446337953,cd,bQ,1302027681,645686060,ch,bZ,cf,ix,lw,co,1060679173,2],p [d1,W,B,z,J,h,e,A,c,bO,dk,cD,ci,dH,b,cr,bm] [ra,lS,lT,oj,cP,bV,o8,lf,dd,cI,cM,62177163,fc,ek,cN,ox,6]]
@[reducible] def c19:List FQ.C:=[p [d1,W,B,J,f,g,h,q,c,bO,dk,ci,b,b2,eF,w,bm] [rb,iA,lZ,eO,lc,lF,bf,l9,f9,ff,f7,iN,fb,oq,iR,oN,4],p [d1,x,z,J,h,e,A,j,c,bO,dk,i,eG,b,y,b2,bm] [ed,hF,hj,cd,bQ,h8,hw,lL,ch,bZ,cf,e2,cK,co,ej,gn,2],p [d1,W,B,z,J,g,h,e,q,c,bO,dk,e9,b,b2,w,bm] [ed,eL,lB,oR,cd,fh,bQ,lb,eL,ch,bZ,cf,cK,co,ek,o5,2],p [d1,B,x,ea,z,J,h,e,A,c,bO,dk,i,eI,b,y,bm] [ed,oX,46986967,et,lN,cd,bQ,li,oY,ch,bZ,cf,e2,cK,co,ej,2],p [d1,W,B,J,f,g,h,q,c,bO,dk,ci,di,b,b2,w,bm] [-62594330680,rm,rn,16819951200,ri,12435432600,30000,77936680500,9280949700,5426302800,7916965500,562383154,hm,rj,rp,34105391335,cF],p [d1,W,B,J,f,g,h,q,c,bO,dk,ci,dj,b,b2,w,bm] [-52313545690,rk,rl,13455960960,73536986700,9948346080,24000,62349344400,7424759760,4341042240,6333572400,2290294,hm,97394474880,ro,26165272495,240],p [dy,W,B,z,J,h,e,A,c,dl,bO,d2,cD,dH,b,cr,bm] [fc,716253190,oF,1446337953,cd,bQ,1302027681,645686060,ch,cf,bZ,433819553,ix,lw,co,1060679173,2],p [W,B,z,J,h,e,A,c,dl,bO,d2,cD,ci,dH,b,cr,bm] [lS,lT,oj,cP,bV,o8,lf,dd,cM,cI,1442592919,62177163,fc,ek,cN,ox,6],p [W,B,J,f,g,h,q,c,dl,bO,d2,ci,b,b2,eF,w,bm] [iA,lZ,eO,lc,lF,bf,l9,f9,f7,ff,1804426239,iN,fb,oq,iR,oN,4],p [x,z,J,h,e,A,j,c,dl,bO,i,d2,eG,b,y,b2,bm] [hF,hj,cd,bQ,h8,hw,lL,ch,cf,bZ,e2,436041643,cK,co,ej,gn,2],p [W,B,z,J,g,h,e,q,c,dl,bO,d2,e9,b,b2,w,bm] [eL,lB,oR,cd,fh,bQ,lb,eL,ch,cf,bZ,436041643,cK,co,ek,o5,2],p [B,x,ea,z,J,h,e,A,c,dl,bO,i,d2,eI,b,y,bm] [oX,46986967,et,lN,cd,bQ,li,oY,ch,cf,bZ,e2,436041643,cK,co,ej,2],p [W,B,J,f,g,h,q,c,dl,bO,d2,ci,di,b,b2,w,bm] [rm,rn,16819951200,ri,12435432600,30000,77936680500,9280949700,7916965500,5426302800,62594330680,562383154,hm,rj,rp,34105391335,cF],p [W,B,J,f,g,h,q,c,dl,bO,d2,ci,dj,b,b2,w,bm] [rk,rl,13455960960,73536986700,9948346080,24000,62349344400,7424759760,6333572400,4341042240,52313545690,2290294,hm,97394474880,ro,26165272495,240],p [d3,dK,fx,x,N,d,b3,i,xe,fw,cj,bH,gN,b,y,w,b1] [f7,ff,iN,6958556616,eO,bf,942796740,1863800734,44625583,iR,1550115444,f9,510959704,fb,2594143542,6026193736,4],p [d3,dK,fx,x,N,d,b3,hN,i,cj,bH,gN,b,y,w,xf,b1] [cf,bZ,18669762,3479278308,cd,bQ,4947560662,537207495,931900367,3013138868,ch,255479852,co,1297071771,3013096868,2238081146,2],p [d3,dK,fx,x,N,d,b3,hN,i,cj,bH,gN,b,y,w,xh,b1] [cf,bZ,18669762,3479278308,cd,bQ,4947560662,537207495,931900367,3013138868,ch,255479852,co,1297071771,3013096868,2238081146,2],p [d3,dK,fx,x,N,d,b3,hN,i,cj,bH,gN,b,y,w,xj,b1] [cf,bZ,18669762,3479278308,cd,bQ,4947560662,537207495,931900367,3013138868,ch,255479852,co,1297071771,3013096868,2238081146,2],p [xk,d3,dK,x,N,d,b3,hN,i,fw,cj,bH,gN,b,y,w,b1] [112018572,f7,ff,6958556616,eO,bf,16998792060,142072037,eL,2235790852,9578113104,f9,6298585924,fb,1473957822,11813819956,4],p [d3,l,r,ba,N,r8,f,g,d,o,b3,bi,cj,bH,b,w,b1] [dv,eS,hx,cO,dr,192027928,iF,dB,cF,ct,4419110585,du,gq,dQ,gB,4659906749,3],p [b5,l,x,ba,N,f,g,d,o,b3,ck,bi,cj,bH,b,w,b1] [45481037,eS,hx,cO,dr,iF,dB,cF,ct,4419110585,dv,du,gq,dQ,gB,iQ,3],p [b5,cl,l,x,ba,N,f,g,d,o,ck,bi,dm,cj,b,w,b1] [45481037,-92809497,eS,hx,cO,dr,iF,dB,cF,ct,dv,du,4419110585,gq,gB,iQ,3],p [b5,eo,l,x,ba,N,f,g,d,o,ck,bi,dn,cj,b,w,b1] [45481037,-4388174086,eS,hx,cO,dr,iF,dB,cF,ct,dv,du,gr,gq,gB,iQ,3],p [b5,l,r,ba,N,f,g,d,o,ck,bi,gb,gc,cj,b,w,b1] [45481037,eS,hx,cO,dr,iF,dB,cF,ct,dv,du,4326301088,dQ,gq,gB,4659906749,3]]
@[reducible] def c20:List FQ.C:=[p [fV,l,ba,f,g,d,U,q,o,bi,rq,jk,bH,b,e4,w,b1] [1400517487,eS,2983126610,2523615079,dB,cF,dr,hx,ct,du,192027928,dv,dQ,gB,1618075611,2735908037,3],p [b6,fY,cZ,f,g,d,c,o,fX,eY,dR,b,I,dA,em,qG,b1] [570295036,-311969426,819860795,393955040,gv,100,gr,cK,gx,h6,he,405810312,1739639154,21000,eS,558926713,1],p [b6,t3,l,g,d,e,c,o,bw,fX,eY,dR,qE,b,br,w,b1] [570295036,fa,155995213,gv,100,1018019862,gr,cK,533419541,gx,h6,he,698412214,249815099,e2,1378808508,1],p [b6,fY,qJ,l,g,d,c,o,fX,eY,dR,b,I,br,w,em,b1] [lH,181924148,2523615079,eS,dB,cF,dQ,ct,dr,du,dv,gB,2983126610,cO,1117832426,gq,3],p [b6,eD,l,f,g,d,c,o,qL,bw,fX,eY,dR,b,br,w,b1] [lH,2983126610,fd,2432653005,dB,cF,dQ,ct,gq,gF,dr,du,dv,fg,cO,1117832426,3],p [b9,xr,x,z,b7,h,e,j,c,o,b8,bg,i,dH,b,y,b4] [-3209982383,d6,58831239192,16800453732,bE,bf,85548834436,12765499372,bq,cU,bD,bF,d6,d6,bP,dC,4],p [b9,W,B,b7,f,g,h,q,c,b8,bg,ci,b,b2,eF,w,b4] [-2927227045,2591753304,5141461722,ef,728620728,eP,bV,928361484,er,ep,ev,cs,iH,6420042708,7251738618,169557106,6],p [b9,B,ea,z,b7,h,e,A,c,b8,bg,i,eG,b,y,eE,b4] [-1855365814,511185982,1022909185,9841022214,ov,800,4208750210,6524398627,iL,ob,84439856,cx,cU,3882520696,2526873504,3154746250,8],p [b9,B,z,b7,t9,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [cH,gi,j2,bE,cs,bf,5727566600,oU,5095370040,bq,bD,bF,d6,bP,dC,eR,4],p [b9,x,z,b7,gP,h,e,A,c,b8,bg,i,b,y,b2,em,b4] [cH,gi,iM,bE,cs,bf,2400782960,1663455820,bq,bD,bF,d6,bP,dC,eR,64379716,4],p [b9,x,ea,z,b7,gQ,h,e,A,j,c,b8,bg,i,b,y,b4] [cH,gi,831695910,4280028472,bE,cs,bf,3509710840,896139626,1599012104,bq,bD,bF,d6,bP,dC,4],p [b9,x,z,b7,jA,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [h1,iY,11176693596,bn,dN,bj,7202348880,fO,361324792,bR,bk,bl,cX,cQ,dO,f8,12],p [b9,x,z,b7,qM,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [l4,10997796696,24571242952,gg,dN,2400,18840409280,10367013216,2940505344,i7,hJ,hb,jc,ia,7580620512,f8,24],p [b9,W,z,b7,f,g,h,A,q,c,b8,bg,e9,b,eE,hP,b4] [cH,1933947338,1507708772,bE,939353584,d7,bf,4229599718,1031131260,bq,bD,bF,cs,bP,io,1734447988,4],p [b9,x,z,b7,t9,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [cH,gi,j2,bE,cs,bf,5727566600,oU,3262403924,bq,bD,bF,d6,bP,dC,eR,4],p [b9,x,z,b7,gP,ta,h,A,c,b8,bg,i,b,y,b2,hP,b4] [fC,6764047620,13826256740,fD,157192822,120039148,2000,11039960640,fT,fR,fI,gC,fU,gA,5173102660,5123464500,20],p [b9,x,z,b7,gQ,h,e,A,c,b8,bg,i,e9,b,y,hP,b4] [cH,1278502176,iM,bE,dN,bf,1846319020,2282299476,bq,bD,bF,d6,dN,bP,dC,202995701,4],p [b9,W,z,b7,f,g,h,e,q,c,b8,bg,e9,b,xs,w,b4] [cH,cx,1507708772,bE,939353584,d7,bf,1805632156,cx,bq,bD,bF,cs,bP,io,831631910,4],p [b9,B,x,ea,z,b7,h,e,A,c,b8,bg,i,eI,b,y,b4] [cH,896075626,936890490,831695910,4280028472,bE,bf,3509710840,896139626,bq,bD,bF,d6,cs,bP,dC,4],p [b9,z,b7,gV,h,e,A,j,c,b8,bg,i,di,b,y,eE,b4] [fC,20128335140,fD,197325584,2000,1893597500,21424199440,3127465930,fT,fR,fI,gC,79906386,fU,gA,8365766720,20],p [b9,x,z,b7,gQ,h,e,A,j,c,b8,bg,i,di,b,y,b4] [r9,18499235456,45416921372,2216102988,443571152,4400,33616643780,19006190896,8440478134,1969791648,1697084488,464419208,15602198788,cV,21353863828,13897804272,44],p [b9,z,b7,hX,xt,h,A,c,b8,bg,i,b,y,eE,I,em,b4] [fC,12235311780,fD,117419198,159812772,2000,17058173940,fT,fR,fI,gC,fU,gA,5968575140,9945937540,6714409460,20],p [b9,B,z,b7,gP,ta,h,A,c,b8,bg,i,b,y,b2,I,b4] [cH,1243437316,2546506932,bE,25969954,29476440,bf,2317364336,bq,bD,bF,d6,bP,dC,1143992740,546861040,4],p [b9,B,z,b7,gQ,h,A,c,b8,bg,i,di,b,y,I,cr,b4] [r9,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,cV,21353863828,13897804272,20262783400,26939713590,44]]
@[reducible] def c21:List FQ.C:=[p [b9,B,z,b7,jA,h,A,c,b8,bg,i,b,y,b2,I,cr,b4] [h1,iY,5316470456,bn,dN,bj,fO,bR,bk,bl,cX,cQ,dO,f8,4518097400,5860223140,12],p [b9,B,z,b7,qM,h,A,c,b8,bg,i,b,y,b2,I,cr,b4] [l4,10997796696,10632940912,gg,dN,2400,10367013216,i7,hJ,hb,jc,ia,7580620512,f8,9036194800,13938302040,24],p [b9,B,z,b7,gX,h,A,c,b8,bg,i,di,b,y,I,cr,b4] [r9,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,cV,21353863828,13897804272,20262783400,26939713590,44],p [b9,z,b7,hZ,h,A,c,b8,bg,i,di,b,y,eE,I,em,b4] [-115960363375,290096747780,25182988500,789302336,50000,407586398970,22383996000,19285051000,5277491000,177297713500,2194985234,242657543500,157929594000,207170912160,280220531940,222734867350,500],p [b9,B,z,b7,gP,h,A,c,b8,bg,i,b,y,b2,I,cr,b4] [cH,gi,1956978132,bE,cs,bf,h5,bq,bD,bF,d6,bP,dC,eR,1136389840,1768586400,4],p [b9,z,b7,i2,h,A,c,b8,bg,i,di,b,y,eE,I,em,b4] [-60299388955,159059053140,13095154020,197325584,26000,215575718210,11639677920,10028226520,2744295320,92194811020,1236108602,126181922620,82123388880,106781711520,129297188020,110297014670,260],p [b9,xu,eD,qN,b7,f,g,h,fm,c,jB,b8,bg,di,b,br,b4] [cH,4435711520,fP,5176104098,bE,2447062356,d7,bf,710146988,bq,9889111588,bD,bF,cs,bP,cx,4],p [b9,W,b7,gV,f,g,h,A,q,j,c,b8,bg,b,b2,hQ,b4] [cH,3996120050,bE,cs,4110454176,d7,bf,2566207898,5155476684,1315103682,bq,bD,bF,bP,eR,j2,4],p [b9,W,cZ,b7,hX,g,h,A,q,j,c,b8,bg,b,b2,hQ,b4] [cH,3441656110,1892598416,bE,cs,d7,bf,119145542,5939147220,1544310278,bq,bD,bF,bP,eR,iM,4],p [b9,W,b7,gX,f,g,h,f4,A,q,j,c,b8,bg,b,hQ,b4] [cH,3441656110,bE,cs,2447062356,d7,bf,io,902816078,4046548804,760639742,bq,bD,bF,bP,j2,4],p [b9,W,cZ,b7,hZ,g,h,A,q,j,c,b8,bg,b,b2,hQ,b4] [h1,10324968330,5677795248,bn,dN,cG,bj,357436626,17817441660,5187394774,bR,bk,bl,cQ,f8,11176693596,12],p [b9,W,cZ,b7,i2,g,h,A,q,j,c,b8,bg,b,b2,hQ,b4] [l4,20649936660,13573446256,gg,dN,929669736,2400,714873252,37852739080,12592645308,i7,hJ,hb,ia,f8,24571242952,24],p [b9,z,b7,gV,h,e,A,j,c,b8,bg,i,dj,b,y,eE,b4] [fC,19062916660,fD,170690122,2000,295469780,23555036400,863451660,fT,fR,fI,gC,106541848,fU,gA,jg,20],p [b9,B,z,b7,gP,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [cH,gi,iM,bE,cs,bf,2400782960,h5,1768586400,bq,bD,bF,d6,bP,dC,eR,4],p [b9,B,z,b7,gQ,h,e,A,j,c,b8,bg,i,dj,b,y,b4] [fC,jg,21400142360,fD,194062379,2000,17548554200,8639177680,13417259505,fT,fR,fI,gC,jb,fU,gA,20],p [b9,B,z,b7,jA,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [h1,iY,11176693596,bn,dN,bj,7202348880,fO,5860223140,bR,bk,bl,cX,cQ,dO,f8,12],p [b9,B,z,b7,qM,h,e,A,j,c,b8,bg,i,b,y,b2,b4] [l4,10997796696,24571242952,gg,dN,2400,18840409280,10367013216,13938302040,i7,hJ,hb,jc,ia,7580620512,f8,24],p [b9,W,z,b7,hX,h,A,c,b8,bg,i,dj,b,y,eE,em,b4] [fC,4972968770,12235311780,fD,170690122,2000,17590883180,fT,fR,fI,2118939770,106541848,fU,1344214990,jg,4404986890,20],p [b9,B,x,z,b7,gP,h,e,A,c,b8,bg,i,b,y,b2,b4] [cH,64379716,1768586400,iM,bE,cs,bf,2400782960,h5,bq,bD,bF,d6,bP,dC,eR,4],p [b9,x,z,b7,gQ,h,e,A,c,b8,bg,i,dj,b,y,cr,b4] [fC,jg,17147713435,fD,194062379,2000,9043696350,8639177680,fT,fR,fI,gC,jb,fU,gA,4252428925,20],p [b9,x,z,b7,jA,h,e,A,c,b8,bg,i,b,y,b2,cr,b4] [h1,iY,10815368804,bn,dN,bj,6479699296,fO,bR,bk,bl,cX,cQ,dO,f8,361324792,12],p [b9,x,z,b7,gX,h,e,A,c,b8,bg,i,dj,b,y,cr,b4] [fC,jg,17147713435,fD,194062379,2000,9043696350,8639177680,fT,fR,fI,gC,jb,fU,gA,4252428925,20],p [b9,W,z,b7,hZ,h,A,c,b8,bg,i,dj,b,y,eE,em,b4] [-88129876165,104727813950,222229516500,19139071260,512070366,38000,329959527370,17011836960,14656638760,4010893160,30018448310,2194985234,184419733060,15298677490,174131781020,77720596640,380],p [b9,W,z,b7,i2,h,A,c,b8,bg,i,dj,b,y,eE,em,b4] [-92768290700,99459375400,244706235600,20146390800,256035183,40000,353524564820,17907196800,15428040800,4221992800,42378795400,2472217204,194126034800,26884299800,183296611600,86392836580,bf]]
@[reducible] def c22:List FQ.C:=[p [b9,W,gO,z,b7,h,e,A,j,c,b8,bg,cD,xv,b,xw,b4] [-844631023,160424027,277231970,5049332364,i5,bQ,7255088642,149029801,2760320327,je,j8,iz,cs,144313098,jj,414230398,2],p [b9,dy,W,xx,z,cZ,b7,h,f4,e,c,b8,bg,cD,b,em,b4] [-613487062,144313098,1465189553,4785207392,6828171768,1968422946,ov,800,531675488,2820098202,iL,ob,84439856,77472478,3882520696,113212381,8],p [b9,dy,W,x,z,b7,h,f4,e,A,q,c,b8,bg,xy,b,b4] [-595004543,cU,1395093172,2609215632,ot,bE,bf,cU,6410789972,998099092,263312840,bq,bD,bF,d7,bP,4],p [b9,dy,W,x,z,b7,f4,e,A,j,c,cC,bg,hO,qO,b,b4] [-3724972214,549148011,8742707682,18986610346,24613770384,gg,549148011,44399693158,3757106430,1185609669,i7,2400,hb,hJ,fN,ia,24],p [fy,W,B,x,b7,h,e,c,dG,g1,i,qO,b,y,b2,eF,b4] [-2927227045,928361484,7251642618,1430570714,ef,bV,213967970,er,ep,ev,1531889442,cs,iH,2630185464,7251738618,7251738618,6],p [fy,x,z,b7,h,e,A,j,c,dG,g1,i,eG,b,y,b2,b4] [cH,gi,j2,bE,bf,5727566600,oU,767316194,bq,bD,bF,d6,cs,bP,dC,eR,4],p [fy,W,B,z,b7,g,h,e,q,c,dG,g1,e9,b,b2,w,b4] [cH,cx,724038236,1507708772,bE,d7,bf,2529670392,cx,bq,bD,bF,cs,bP,io,107593674,4],p [fy,B,x,ea,z,b7,h,e,A,c,dG,g1,i,eI,b,y,b4] [cH,896075626,936890490,831695910,4280028472,bE,bf,3509710840,896139626,bq,bD,bF,d6,cs,bP,dC,4],p [fy,W,B,ba,b7,f,g,h,q,c,dG,g1,qO,di,b,b2,b4] [-67800850555,118935460380,271935398175,6442097565,15109793100,132728768707,3099107844,30000,27294880197,13430397600,11571030600,3166494600,355073494,3625869309,145594526100,290069544720,cF],p [fy,W,B,z,b7,f,g,h,q,c,dG,g1,dj,b,b2,w,b4] [cH,h5,2630079364,398780892,bE,797113248,d7,bf,oU,bq,bD,bF,cs,bP,3881247580,419408306,4],p [fy,dy,W,x,gO,z,b7,h,e,A,j,c,dG,g1,cD,b,b4] [-904894455,j5,825943897,1408392223,o1,5806689580,bE,bf,8056184701,947468543,1445135153,bq,bD,bF,fN,bP,4],p [dy,W,B,z,b7,h,f4,e,A,c,tb,dG,qP,cD,b,cr,b4] [j5,1224700513,1408392223,2554405588,bE,bf,o1,2083292205,548711927,bq,bF,bD,904894455,fN,bP,3252283992,4],p [W,B,gO,z,b7,g,h,e,A,j,c,tb,dG,qP,ci,b,b4] [1760057394,10489073808,io,14503477236,bn,cG,bj,24029598228,96665574,10947064174,bR,bl,bk,2228584781,cU,cQ,12],p [jC,td,l,x,r,ba,bC,f,g,d,o,cC,cj,dg,b,dA,M] [10554982,38570102,4,1570451327,95345009,55031703,50365977,1496399045,fN,100,dN,935276347,709190858,44767992,485315083,654159151,1],p [jC,l,x,r,ba,bC,r8,g,d,o,cC,cA,i,cj,dg,b,M] [bl,iC,jd,cm,j9,bn,191317927,iE,bj,bT,16456589372,bk,iu,i8,bR,iJ,12],p [b9,l,x,r,ba,bC,g,d,o,cC,dU,cA,i,cj,dg,b,M] [iv,iC,jd,cm,j9,bn,iE,bj,bT,16456589372,bl,bk,iu,i8,bR,iJ,12],p [b9,cl,l,x,r,ba,bC,g,d,o,dU,cA,fz,i,cj,b,M] [iv,f6,iC,jd,cm,j9,bn,iE,bj,bT,bl,bk,16456589372,iu,i8,iJ,12],p [b9,hR,l,x,r,ba,bC,g,d,o,dU,cA,dn,i,cj,b,M] [iv,-16277517404,iC,jd,cm,j9,bn,iE,bj,bT,bl,bk,bq,iu,i8,iJ,12],p [b9,l,x,r,ba,bC,g,d,o,dU,cA,i,jD,qQ,cj,b,M] [iv,iC,jd,cm,j9,bn,iE,bj,bT,bl,bk,iu,15919373468,bR,i8,iJ,12],p [jE,r,ba,f,d,U,o,cC,cA,xH,i,te,dg,b,e4,rr,M] [1408525730,3479604128,5053747008,9106270958,800,ov,221785576,1708476476,ob,345598339,od,84439856,iL,2574202370,5573319428,ie,8],p [bN,l,f,g,d,q,j,c,o,g0,fW,bw,xT,ti,jG,b,M] [3167240166,i9,1340802342,eP,bV,1780086750,j0,er,cV,2545847513,3017615937,iv,ef,ep,ev,lK,6],p [hU,bN,tn,l,r,bC,b0,g,d,e,c,o,g2,dG,y0,br,M] [-465896117,3167240166,7804370768,3549225644,j0,ef,637335122,eP,bV,4444004300,er,cV,ep,ev,6722721954,cX,6],p [hU,bN,y1,tn,bC,f,g,d,j,c,o,g2,dG,b,I,br,M] [70235049,527873361,654159163,q1,50365977,1193952726,fN,100,95345009,44767992,dN,38570102,10554982,485315087,1720828055,q1,1]]
@[reducible] def c23:List FQ.C:=[p [be,d3,dK,x,r,D,ba,N,f,g,d,o,b3,cj,bH,b,dA,V] [3,bA,bz,2047782239,4125981503,3,756617139,bB,5507195585,dc,bx,111597013,4146945364,3124374812,bv,bI,2367757676,4],p [d3,dK,d4,l,D,N,f,g,d,bb,e,j,o,b3,h0,bH,b,V] [e0,dZ,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,oo,2910743961,fH,hc,60],p [d3,d4,l,D,N,f,g,d,bb,e,j,o,b3,bi,h0,bH,b,V] [e0,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,oo,dZ,5810093961,fH,hc,60],p [b5,d4,l,D,N,f,g,d,bb,e,j,o,b3,ck,bi,bH,b,V] [ei,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,oo,e0,dZ,fH,hc,60],p [b5,cl,d4,l,D,N,f,g,d,bb,e,j,o,ck,bi,dm,b,V] [ei,rd,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,e0,dZ,oo,hc,60],p [b5,eo,d4,l,D,N,f,g,d,bb,e,j,o,ck,bi,dn,b,V] [ei,-38283281212,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,e0,dZ,634947560,hc,60],p [b5,d4,l,D,N,f,g,d,bb,e,j,o,ck,bi,gb,gc,b,V] [ei,hn,h9,eK,e1,ha,dY,dX,eN,eT,hB,d8,e0,dZ,37013386092,fH,hc,60],p [be,fV,r,D,ba,N,f,d,b3,bi,i,d2,jk,bH,b,e4,eX,V] [dL,125742616,4363321132,dL,2455462736,bB,5729378060,bx,450439884,bz,dc,621843445,bA,bv,bI,2552244144,3706921832,4],p [be,fV,r,D,ba,N,f,d,b3,bW,bi,i,rs,bH,b,e4,eX,V] [dL,125742616,4363321132,dL,2455462736,bB,5729378060,bx,450439884,bA,bz,dc,558758581,bv,bI,2552244144,3706921832,4],p [be,fV,r,D,ba,N,f,d,b3,ck,bi,i,ez,bH,b,e4,eX,V] [dL,125742616,4363321132,dL,2455462736,bB,5729378060,bx,450439884,bA,bz,dc,558758581,bv,bI,2552244144,3706921832,4],p [l,r,f,d,U,j,c,o,b3,fi,jl,i,bw,dw,b,ru,cL,V] [gd,hz,iS,2316,fL,iX,gj,dM,8397691454,gp,gs,gl,ee,hl,gh,hl,dt,6],p [l,r,f,d,j,c,o,b3,e5,fj,jm,i,bw,dw,b,rw,cL,V] [gd,hz,iS,2316,iX,gj,dM,8397691454,gp,fL,gs,gl,ee,hl,gh,hl,dt,6],p [b6,l,r,f,d,j,c,o,e5,fj,i,bw,dR,dw,b,hK,cL,V] [3343190658,gd,hz,iS,2316,iX,gj,dM,gp,fL,gl,ee,gs,hl,gh,hl,dt,6],p [d1,t,l,r,D,qs,cY,b0,g,d,U,e,c,o,b3,bi,rA,V] [4340242059,-10033497942,3784748294,19287067618,es,14944843374,6909123118,12376018066,de,bJ,bL,44395785438,bU,d9,13380614568,bG,bK,12],p [js,t,r,D,N,f,g,d,bb,q,c,o,b3,fi,bO,b,wi,V] [-335564549,-5492132464,4125981500,2804399384,bB,8951545924,dc,bx,2687733080,5288823328,bv,dL,8755471156,bz,bA,bI,7859890104,4],p [js,t,l,ba,N,f,d,j,c,o,b3,hL,jt,fi,bO,b,cL,V] [2252122307,-11740882112,7859890104,3212344004,1099778980,8408041912,7720,20629907500,634947560,eh,12337795364,835302600,fE,966450000,105141440,851737336,12409530116,20],p [rB,t,l,D,cY,f,b0,g,d,U,e,j,c,o,b3,cz,bd,V] [ei,l3,ou,eK,eN,qb,lG,dY,dX,e1,eT,qa,fH,d8,37013386092,dZ,e0,60],p [ju,t,wm,l,D,cY,N,b0,d,e,c,o,b3,cv,e5,i,wn,V] [4379218169,-23085975900,48595067884,83383672,gD,14715214548,1979602164,13832883376,13896,5191726276,1142905608,1004373144,26112807852,189254592,1739610000,1503544680,51849048048,36],p [cb,b6,t,bc,fp,d,U,c,cc,bW,bM,rG,fq,b,I,jw,br,V] [-5612074881,30398734180,32220618816,10182221192,30259334924,bJ,bL,bU,bG,bK,d9,837982632,24234120932,ca,lP,5029883016,7701179256,12],p [cb,b6,fp,fr,f,d,U,bb,c,cc,bW,bM,rG,fq,b,I,br,V] [814359941,2228793772,5576401084,9063578600,10182221192,bx,bB,eh,bv,bz,bA,dL,o6,4683966580,bI,fQ,2567059752,4],p [cb,b6,t,bc,fp,d,U,c,cc,bW,bM,rJ,fq,bY,I,br,wv,V] [-19007260527,95424542036,115106674200,35368796920,48119582452,bJ,bL,bU,bG,bK,1800056688,6699045192,56747024860,ca,lP,4770647976,1465265640,12],p [cb,b6,t,bc,ft,fp,d,U,c,cc,bW,bM,rJ,fq,b,I,br,V] [-1451534709,9015159612,9063578600,2835197840,1676627672,9527569084,bx,bB,bv,bz,bA,dL,o6,7519164420,3418953160,fQ,2567059752,4],p [cb,b6,t,bc,be,rK,fp,d,U,c,cc,bW,rL,fq,bY,I,br,V] [-4820137629,42665954332,32110158888,10403376848,900028344,104344800,74756555420,13896,1979602164,1142905608,1739610000,189254592,1503544680,48437238692,15680929392,62373427956,25112284056,36],p [cb,b6,t,bc,ft,rK,fp,d,U,c,cc,bW,rL,fq,b,I,br,V] [-1006693647,11421896596,7103272920,fK,7373420352,d9,24118826612,bJ,bL,bU,bG,bK,de,14745702140,12600396816,lP,gD,12]]
@[reducible] def c24:List FQ.C:=[p [cb,b6,t,bc,be,wz,fp,wA,d,U,c,cc,bW,fq,b,I,br,V] [-4324827,10088077268,4432961832,1366056928,d9,de,22782334852,6687803664,bJ,bL,bU,bG,bK,14078792476,ca,lP,ji,12],p [cb,b6,t,be,fr,r,d,U,c,cc,bW,dx,bM,b,wG,br,rN,V] [0xeab9d14a37,7955156428100,1837789253496,666339187636,20097265489896,7034336597260,1567160,223255132940,128894354680,196189350000,21343712320,504338060632,234290013172,1768460370320,767593624888,828340314640,787358229568,4060],p [cb,b6,t,be,r,d,U,e,c,cc,bW,eC,dx,bM,b,jw,br,V] [-27231530413,104242043264,1114630144,o6,97710001068,6176,879823184,69988477532,507958048,773160000,84113152,33542640980,23274401972,dc,6969301952,94640047716,10826894096,16],p [cb,b6,t,be,fr,r,d,U,c,cc,bW,eC,bM,b,br,w,rN,V] [46246641429,219122280656,40468533396,27521343096,591954841036,429683614808,95728,13637259352,7873349744,11983980000,1303753856,112774172296,2589438060,108024180256,167816858488,20630056116,23191766164,248],p [cb,b6,t,wH,r,d,U,e,c,cc,bW,eC,dx,bM,b,jw,br,V] [-33027576951,121560350992,835302600,o6,111397050724,6176,879823184,83675527188,507958048,773160000,84113152,38570536772,27743642676,dc,6969301952,120058854220,10826894096,16],p [cb,b6,t,be,fr,r,f,d,U,c,cc,bW,eC,bM,b,wK,br,V] [496356441,2868744652,319975440,59502410,5887487480,fQ,12411911686,bx,bB,bv,bz,bA,2484423944,52094606,bI,41317904,2603428764,4],p [cb,b6,t,be,rS,r,d,U,e,c,cc,bW,dx,bM,b,jw,cL,V] [-19883145007,89277782936,1671945216,418991316,33542640980,62708399152,9264,1319734776,21126113848,761937072,1159740000,126169728,18140282468,gl,10453952928,58103469124,16240341144,24],p [cb,b6,t,be,rS,fr,ba,f,d,U,c,hM,cc,bW,bM,wW,b,V] [465368013,2786108844,hi,ew,6971698788,oQ,fQ,4665502198,bx,bB,bv,4223657360,bz,bA,gw,4404639036,bI,4],p [cb,b6,t,be,fr,ba,f,d,U,j,c,hM,cc,bW,wX,bM,b,V] [465368013,2786108844,hi,ew,oQ,fQ,4665502198,bx,bB,6971698788,bv,4223657360,bz,bA,2567059752,gw,bI,4],p [cb,b6,t,fp,el,d,U,c,cc,bW,i,eZ,da,fq,b,y,I,V] [cT,7386476812,2578841520,9857426796,779842896,bx,bB,bv,bz,bA,dq,1241013544,cg,5828165692,bI,dp,5689367340,4],p [cb,b6,t,f,d,U,j,c,cc,bW,eC,i,da,b,y,x1,I,V] [cT,11428189692,4599697960,2482027088,bx,bB,14217811924,bv,bz,bA,10091830424,dq,cg,bI,dp,hp,fQ,4],p [cb,b6,t,el,f,d,U,j,c,cc,bW,eC,i,x2,b,y,I,V] [cT,7386476812,2578841520,2020856440,2482027088,bx,bB,6134386164,bv,bz,bA,4029261104,dq,cg,bI,dp,fQ,4],p [cb,b6,t,el,f,d,U,c,cc,bW,eC,i,rV,x3,b,y,I,V] [cT,7386476812,2578841520,4065651828,6571617864,bx,bB,bv,bz,bA,4029261104,dq,928825228,cg,bI,dp,8975176272,4],p [cb,b6,jz,eD,t,r,f,g,d,U,c,cc,bW,eC,da,b,br,V] [cT,11428189692,hp,-7287431040,4599697960,14217811924,16699839012,dc,bx,bB,bv,bz,bA,10091830424,cg,bI,es,4],p [cb,t,fr,f,d,U,c,b3,e6,cc,bW,i,rV,e7,b,y,I,V] [1121080923,-1450419584,q9,6571617864,bx,bB,bv,672045396,36390724,bz,bA,dq,eW,cg,bI,dp,8975176272,4],p [cb,b6,t,bc,r,d,U,e,j,c,cc,bW,i,dS,dT,b,y,V] [-4354604127,23028669508,oi,lq,oa,bJ,bL,qj,ly,bU,bG,bK,eg,eU,d9,ca,dt,12],p [b6,t,bc,be,r,D,N,f,d,j,c,bi,fv,ez,bM,b,bu,V] [14090188100,14847212008,5572654308,209495658,8933490296,o3,bL,3924301758,bJ,9853081120,bU,bG,bK,2678638863,fF,ca,2287732208,12],p [b6,t,r,N,el,d,e,j,c,bi,fv,i,ez,da,b,y,bu,V] [lx,3707263456,612440944,bL,2033308216,bJ,12055387124,9732195340,bU,bG,bK,eg,hf,dM,ca,dt,q9,12],p [b6,bc,r,N,f,d,c,e6,bi,fv,i,dx,ez,e7,b,y,bu,V] [lx,eh,5603364448,bL,4564292264,bJ,bU,1819992596,bG,bK,eg,2411616808,hf,dM,ca,dt,5088920320,12],p [b6,t,bc,r,N,d,e,j,c,bi,fv,i,ez,dS,dT,b,y,V] [23028669508,oi,lq,oa,bL,bJ,qj,ly,bU,bG,bK,eg,4354604127,eU,d9,ca,dt,12],p [b6,t,bc,be,r,D,N,f,d,j,c,ck,bi,f1,bM,b,bu,V] [14090188100,14847212008,5572654308,209495658,8933490296,o3,bL,3924301758,bJ,9853081120,bU,bK,bG,2678638863,fF,ca,2287732208,12],p [b6,t,r,N,el,d,e,j,c,ck,bi,i,f1,da,b,y,bu,V] [lx,3707263456,612440944,bL,2033308216,bJ,12055387124,9732195340,bU,bK,bG,eg,hf,dM,ca,dt,q9,12],p [b6,bc,r,N,f,d,c,e6,ck,bi,i,dx,f1,e7,b,y,bu,V] [lx,eh,5603364448,bL,4564292264,bJ,bU,1819992596,bK,bG,eg,2411616808,hf,dM,ca,dt,5088920320,12],p [b6,t,bc,r,N,d,e,j,c,ck,bi,i,f1,dS,dT,b,y,V] [23028669508,oi,lq,oa,bL,bJ,qj,ly,bU,bK,bG,eg,4354604127,eU,d9,ca,dt,12]]
@[reducible] def c25:List FQ.C:=[p [dF,t,cl,l,D,cY,N,f,b0,g,d,e,j,o,cz,bd,rY,V] [-38918228772,l3,rd,ou,eK,eN,e1,qb,lG,dY,dX,eT,qa,d8,dZ,e0,ei,60],p [rZ,dF,t,cl,l,D,cY,f,b0,g,d,U,e,j,o,cz,bd,V] [ei,-38918228772,l3,rd,ou,eK,eN,qb,lG,dY,dX,e1,eT,qa,d8,dZ,e0,60],p [dF,t,cl,bc,be,r,D,N,f,d,j,cz,bd,f2,bM,b,bu,V] [13709219564,14847212008,i4,5572654308,209495658,8933490296,o3,bL,3924301758,bJ,9853081120,bG,bK,2678638863,fF,ca,2287732208,12],p [dF,t,cl,r,N,el,d,e,j,cz,bd,f2,i,da,b,y,bu,V] [13719939692,3707263456,i4,612440944,bL,2033308216,bJ,12055387124,9732195340,bG,bK,hf,eg,dM,ca,dt,q9,12],p [dF,cl,bc,r,N,f,d,e6,cz,bd,f2,i,dx,e7,b,y,bu,V] [13719939692,i4,eh,5603364448,bL,4564292264,bJ,1819992596,bG,bK,hf,eg,2411616808,dM,ca,dt,5088920320,12],p [dF,t,cl,bc,r,N,d,e,j,cz,bd,f2,i,dS,dT,b,y,V] [22647700972,oi,i4,lq,oa,bL,bJ,qj,ly,bG,bK,4354604127,eg,eU,d9,ca,dt,12],p [eo,t,l,D,cY,N,f,b0,g,d,e,j,o,cz,bd,dn,t0,V] [-38283281212,l3,ou,eK,eN,e1,qb,lG,dY,dX,eT,qa,d8,dZ,e0,634947560,ei,60],p [t1,eo,t,bc,l,D,cY,f,g,d,U,j,o,cz,bd,dn,bu,V] [11078162655,-69880290800,-76477297620,17825837642,15507805596,74984995776,54969814770,117484898268,12028357440,111168,15836817312,369866320412,8034985152,13916880000,1514036736,3047748288,35522986602,288],p [eo,t,bc,be,r,D,N,g,d,bb,j,cz,bd,t2,dn,b,bu,V] [59431907052,64590972520,28694213508,2343537336,70649830988,21870623768,4619071716,3508270920,32424,1964581572,47033531356,4059090000,441594048,11733930201,888926584,36588835248,13254385952,84],p [t,bc,l,D,cY,N,f,g,d,j,o,cz,bd,gb,gc,b,bu,V] [-2680387250,2100939951,1292317133,6248749648,2734457455,1319734776,9790408189,1002363120,9264,29591286406,669582096,1159740000,126169728,391771672,761937072,3692720885,4806609326,24],p [be,d3,dK,x,D,N,d,b3,hN,i,fw,cj,bH,gN,b,y,w,b1] [112018572,f7,ff,6846538044,112018572,eO,bf,7141157724,30053465,lC,3580013716,4649295936,f9,1817843044,fb,1305929964,7221058504,4],p [b6,be,d3,dK,fx,x,D,ba,N,d,q,c,xl,fw,b,y,w,b1] [4562360288,h3,lQ,lz,30053465,6979082206,h3,6804154277,oE,800,286088584,iB,4220339464,7881310592,oe,389671624,6676251851,8],p [dF,cl,be,d3,dK,fx,x,D,ba,N,d,i,fw,cj,b,y,w,b1] [-4125810632,-247491992,h3,lQ,lz,30053465,11199421670,h3,2583814813,oE,800,1967125440,7881310592,4220339464,oe,2356797064,10896591315,8],p [eo,be,d3,dK,fx,x,D,ba,N,d,dn,i,fw,cj,b,y,w,b1] [-12129939904,401630247,633357240,434104224,90160395,33598265010,401630247,7751444439,1345596096,2400,iB,5901376320,23643931776,12661018392,9739447488,7070391192,32689773945,24],p [be,d3,dK,fx,x,D,ba,N,d,i,gb,gc,fw,cj,b,y,w,b1] [h3,lQ,lz,30053465,11199421670,h3,2583814813,oE,800,1967125440,3878318640,iB,7881310592,4220339464,oe,2356797064,10896591315,8],p [be,d3,dK,xm,x,N,d,bb,o,b3,fw,cj,bH,b,I,dA,w,b1] [864133913,950035860,651156336,fh,42957074195,2018394144,3600,1278648333,61130351,29385395244,6779181884,24401151288,1113713964,14609171232,19669935349,28686715780,48358457955,36],p [d3,dK,d4,l,D,N,f,g,d,bb,e,o,b3,h0,bH,b,w,b1] [gu,gm,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,l7,277841769,oG,hg,h7,15],p [d3,d4,l,D,N,f,g,d,bb,e,o,b3,bi,h0,bH,b,w,b1] [gu,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,l7,gm,549156909,oG,hg,h7,15],p [b5,d4,l,D,N,f,g,d,bb,e,o,b3,ck,bi,bH,b,w,b1] [ir,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,l7,gu,gm,oG,hg,h7,15],p [b5,cl,d4,l,D,N,f,g,d,bb,e,o,ck,bi,dm,b,w,b1] [ir,-464047485,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,gu,gm,l7,hg,h7,15],p [b5,eo,d4,l,D,N,f,g,d,bb,e,o,ck,bi,dn,b,w,b1] [ir,-9866498038,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,gu,gm,il,hg,h7,15],p [b5,d4,l,D,N,f,g,d,bb,e,o,ck,bi,gb,gc,b,w,b1] [ir,hI,hA,hq,gE,hC,gz,1500,hv,h2,et,gu,gm,9557133048,oG,hg,h7,15],p [be,fV,r,D,ba,N,b0,g,d,bi,d2,jk,bH,b,e4,w,eX,b1] [fe,337009372,1951533290,fe,lC,cd,2642919094,fh,bQ,bZ,426353095,cf,ch,3454539718,1078717074,4316131648,lJ,2],p [be,fV,x,D,ba,N,f,g,d,bW,bi,rs,bH,b,e4,w,eX,b1] [fe,337009372,1951533290,fe,lC,cd,2642919094,fh,bQ,cf,bZ,268013785,ch,co,1078717074,2364598358,lJ,2]]
@[reducible] def c26:List FQ.C:=[p [be,fV,x,D,ba,N,b0,g,d,ck,bi,ez,bH,b,e4,w,eX,b1] [fe,337009372,1951533290,fe,lC,cd,2642919094,fh,bQ,cf,bZ,268013785,ch,3454539718,1078717074,2364598358,lJ,2],p [l,r,ba,f,d,U,c,o,b3,fi,jl,i,bw,dw,b,ru,w,b1] [fd,772189877,dE,186249784,cF,dr,dQ,ct,4326301088,du,dv,dB,gF,fa,fg,fa,4908615401,3],p [l,r,ba,f,d,c,o,b3,e5,fj,jm,i,bw,dw,b,rw,w,b1] [fd,772189877,dE,186249784,cF,dQ,ct,4326301088,du,dr,dv,dB,gF,fa,fg,fa,4908615401,3],p [b6,l,r,ba,f,d,c,o,e5,fj,i,bw,dR,dw,b,hK,w,b1] [lH,fd,772189877,dE,186249784,cF,dQ,ct,du,dr,dB,gF,dv,fa,fg,fa,4908615401,3],p [b6,fY,x,cZ,d,c,o,hM,jt,fX,eY,dR,bM,b,I,dA,w,b1] [1140590072,908428994,164179578,1225249170,bQ,ch,fc,2154181476,103628605,cd,bZ,cf,ix,co,3315098730,2361438686,1428739241,2],p [b6,eD,l,x,g,d,c,o,bw,fX,eY,dR,dw,b,hK,br,w,b1] [lH,2397186517,fd,585940093,dB,cF,dQ,ct,gF,dr,du,dv,fa,fg,fa,cO,iQ,3],p [d1,t,l,D,qs,cY,b0,d,U,e,c,o,b3,bi,rA,i,w,b1] [909382641,-4324952169,305397063,1719617459,hu,2605334710,2675394299,700,392465528,1185070473,216555493,196032501,4657839086,126613732,184729195,290160094,7046324846,7],p [js,t,l,D,cY,N,f,b0,d,e,c,o,b3,fi,bO,i,w,b1] [j1,i3,ij,ib,it,iD,hu,iq,500,hk,il,ih,3185711016,jf,ig,iy,iW,5],p [rB,t,l,D,cY,f,b0,d,U,e,c,o,b3,cz,bd,i,w,b1] [j1,i3,ij,ib,it,hu,iq,500,iD,hk,il,ih,3185711016,jf,ig,iy,iW,5],p [ju,t,l,D,cY,N,f,b0,d,e,c,o,b3,cv,e5,i,w,b1] [j1,i3,ij,ib,it,iD,hu,iq,500,hk,il,ih,3185711016,ig,jf,iy,iW,5],p [cb,b6,t,bc,be,x,D,ba,d,U,c,cc,bW,bM,b,w,bu,b1] [-3904375977,20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1800,l8,556856982,og,oI,186531489,q3,15998176871,4821060040,18],p [cb,b6,t,x,d,U,e,c,cc,bW,i,eZ,da,b,y,w,bu,b1] [-1308124929,hE,lI,gk,bV,cP,qh,dd,cI,cM,cO,qe,ct,cN,dE,oW,oy,6],p [cb,b6,t,bc,r,d,U,c,cc,bW,i,dx,e7,b,y,w,bu,b1] [-1308124929,hE,1190522046,676887112,gk,bV,cP,dd,cI,cM,cO,940877727,ct,cN,dE,11194433798,2499611337,6],p [cb,b6,t,bc,r,d,U,e,c,cc,bW,i,dS,dT,b,y,w,b1] [-2148264219,lh,ip,j3,lD,bV,cP,iT,dd,cI,cM,cO,iK,eM,cN,dE,j6,6],p [b6,t,bc,be,x,D,ba,N,d,c,bi,fv,ez,bM,b,w,bu,b1] [20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,l8,1800,556856982,og,oI,3904375977,186531489,q3,15998176871,4821060040,18],p [b6,t,x,N,d,e,c,bi,fv,i,ez,eZ,da,b,y,w,bu,b1] [hE,lI,gk,cP,bV,qh,dd,cI,cM,cO,ic,qe,ct,cN,dE,oW,oy,6],p [b6,t,bc,r,N,d,c,bi,fv,i,dx,ez,e7,b,y,w,bu,b1] [hE,1190522046,676887112,gk,cP,bV,dd,cI,cM,cO,940877727,ic,ct,cN,dE,11194433798,2499611337,6],p [b6,t,bc,r,N,d,e,c,bi,fv,i,ez,dS,dT,b,y,w,b1] [lh,ip,j3,lD,cP,bV,iT,dd,cI,cM,cO,lR,iK,eM,cN,dE,j6,6],p [b6,t,bc,be,x,D,ba,N,d,c,ck,bi,f1,bM,b,w,bu,b1] [20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,l8,1800,556856982,oI,og,3904375977,186531489,q3,15998176871,4821060040,18],p [b6,t,x,N,d,e,c,ck,bi,i,f1,eZ,da,b,y,w,bu,b1] [hE,lI,gk,cP,bV,qh,dd,cM,cI,cO,ic,qe,ct,cN,dE,oW,oy,6],p [b6,t,bc,r,N,d,c,ck,bi,i,dx,f1,e7,b,y,w,bu,b1] [hE,1190522046,676887112,gk,cP,bV,dd,cM,cI,cO,940877727,ic,ct,cN,dE,11194433798,2499611337,6],p [b6,t,bc,r,N,d,e,c,ck,bi,i,f1,dS,dT,b,y,w,b1] [lh,ip,j3,lD,cP,bV,iT,dd,cM,cI,cO,lR,iK,eM,cN,dE,j6,6],p [b6,t,bc,x,r,N,d,e,c,ck,bi,i,f1,dS,dT,b,y,b1] [lh,ip,j3,j6,8045023078,cP,bV,iT,dd,cM,cI,cO,lR,iK,eM,cN,dE,6],p [dF,t,cl,l,D,cY,N,f,b0,d,e,o,cz,bd,i,rY,w,b1] [-3340393511,i3,-154682495,ij,ib,it,iD,hu,iq,500,hk,ih,jf,ig,iy,j1,iW,5]]
@[reducible] def c27:List FQ.C:=[p [rZ,dF,t,cl,l,D,cY,f,b0,d,U,e,o,cz,bd,i,w,b1] [j1,-3340393511,i3,-154682495,ij,ib,it,hu,iq,500,iD,hk,ih,jf,ig,iy,iW,5],p [dF,t,cl,bc,be,D,N,d,bb,cz,bd,f2,bM,xp,b,I,w,b1] [29741058250,36120349098,-556856982,13052023403,87202587,4143952808,l8,1800,1063375825,og,oI,5747171961,416880987,921397992,q3,27169551964,9594922219,18],p [dF,t,cl,bc,be,x,D,N,d,e,cz,bd,f2,xq,b,w,bu,b1] [3984712046,3734701164,rc,1680210376,eM,4601793126,1473957822,cP,bV,2179193664,cI,cM,804041355,lW,cN,6424612814,1635319410,6],p [dF,t,cl,x,N,d,e,cz,bd,f2,i,eZ,da,b,y,w,bu,b1] [6673157774,lI,rc,gk,cP,bV,qh,cI,cM,ic,cO,qe,ct,cN,dE,oW,oy,6],p [dF,t,cl,bc,N,d,bb,e6,cz,bd,f2,i,e7,b,y,I,w,b1] [13346315548,16789044036,-371237988,6676018742,672798048,bj,1558733610,2899034961,217052112,316678620,2616249858,oK,eM,4869723744,4421873466,27135261969,25287902557,12],p [dF,t,cl,bc,r,N,d,e,cz,bd,f2,i,dS,dT,b,y,w,b1] [11153900654,ip,rc,j3,lD,cP,bV,iT,cI,cM,lR,cO,iK,eM,cN,dE,j6,6],p [eo,t,l,D,cY,N,f,b0,d,e,o,cz,bd,dn,i,t0,w,b1] [-9866498038,-9055779294,442446924,3684894555,5370884739,gE,1483827477,5097061722,1500,843633897,et,gm,gu,il,gz,ir,15311242881,15],p [t1,eo,t,bc,l,D,cY,f,b0,d,U,o,cz,bd,dn,i,w,b1] [2609995995,-14886520704,-13476886194,hk,539188299,5895831288,8424688803,2711577522,7649118417,2400,1345596096,672111432,434104224,633357240,iB,994834608,24385504090,24],p [eo,t,bc,be,x,D,N,g,d,bb,cz,bd,t2,dn,b,w,bu,b1] [28326095308,30832907012,14106472064,1176195006,34557551314,11478345130,2354793168,1740960564,4200,1184359056,759682392,1108375170,5628289485,433110986,17044033104,42627290266,6757237006,42],p [t,bc,l,D,cY,N,f,d,o,cz,bd,i,gb,gc,b,w,bu,b1] [-3036902214,2021208629,539188299,5895831288,3204696813,1345596096,10360695939,2400,672111432,434104224,633357240,994834608,471558080,742475976,2790865563,27865498750,5219991990,24],p [jC,td,d4,l,r,D,bC,f,g,d,bb,e,o,cC,h0,dg,b,M] [bl,bk,hD,eu,cm,cx,bn,5787528756,cG,bj,dP,2699054992,bT,j7,458533539,bR,ey,12],p [jC,d4,l,D,bC,f,g,d,bb,e,j,o,cC,cA,h0,dg,b,M] [bl,hD,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,j7,bk,921374763,bR,ey,12],p [b9,d4,l,D,bC,f,g,d,bb,e,j,o,cC,dU,cA,dg,b,M] [fG,hD,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,j7,bl,bk,bR,ey,12],p [b9,cl,d4,l,D,bC,f,g,d,bb,e,j,o,dU,cA,fz,b,M] [fG,f6,hD,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,bl,bk,j7,ey,12],p [b9,hR,d4,l,D,bC,f,g,d,bb,e,j,o,dU,cA,dn,b,M] [fG,-7375975884,hD,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,bl,bk,bq,ey,12],p [b9,d4,l,D,bC,f,g,d,bb,e,j,o,dU,cA,jD,qQ,b,M] [fG,hD,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,bl,bk,j4,bR,ey,12],p [be,jE,x,r,D,ba,bC,f,g,d,cA,qP,te,dg,b,e4,eX,M] [cU,460770788,3315290768,953043612,cU,2504085052,bE,5606468856,d7,bf,bD,721664327,bF,bq,bP,1932421476,ot,4],p [be,jE,x,r,D,ba,bC,f,g,d,cq,cA,xK,dg,b,e4,eX,M] [cU,460770788,3315290768,953043612,cU,2504085052,bE,5606468856,d7,bf,bF,bD,595004543,bq,bP,1932421476,ot,4],p [be,jE,x,r,D,ba,bC,f,g,d,dU,cA,hS,dg,b,e4,eX,M] [cU,460770788,3315290768,953043612,cU,2504085052,bE,5606468856,d7,bf,bF,bD,595004543,bq,bP,1932421476,ot,4],p [l,x,r,ba,g,d,U,c,o,cC,g2,tf,i,bw,dw,b,xM,M] [fJ,ls,cm,q5,96339599,bj,bn,bR,bT,15919373468,bk,bl,ol,iO,hy,fM,hy,12],p [l,x,r,ba,g,d,c,o,cC,gR,jF,tg,i,bw,dw,b,xP,M] [fJ,ls,cm,q5,96339599,bj,bR,bT,15919373468,bk,bn,bl,ol,iO,hy,fM,hy,12],p [bN,l,x,r,ba,g,d,c,o,gR,jF,i,bw,jG,dw,b,th,M] [6334480332,fJ,ls,cm,q5,96339599,bj,bR,bT,bk,bn,ol,iO,bl,hy,fM,hy,12],p [fy,t,l,r,D,qs,b0,g,d,U,bb,e,c,o,cC,cA,xY,M] [2429568743,-7804370768,7098451288,cm,cx,5641073140,1274670244,cG,bj,bn,4967607352,11724772016,bR,bT,9274261204,bk,bl,12],p [hU,t,l,r,D,bC,b0,g,d,bb,e,c,o,cC,g2,dG,xZ,M] [2429568743,-13445443908,7098451288,cm,cx,bn,1274670244,cG,bj,10608680492,11724772016,bR,bT,20556407484,bk,bl,11282146280,12]]
@[reducible] def c28:List FQ.C:=[p [hU,t,l,bC,f,d,j,c,o,hL,jt,cC,g2,dG,b,I,cL,M] [433784705,re,1614007344,bE,1547796216,bf,381380036,bq,cU,d7,2225385380,2339277316,bD,bF,327253004,427282844,cx,4],p [hU,jz,eD,t,l,r,bC,f,g,d,c,o,cC,g2,dG,b,br,M] [433784705,re,45902808,re,1614007344,381380036,bE,1929176252,d7,bf,bq,cU,2339277316,bD,bF,327253004,cx,4],p [y2,t,l,D,f,g,d,U,bb,e,j,c,o,cC,e8,b8,b,M] [fG,l5,eu,cx,eQ,cG,bj,bn,dP,dW,cm,bR,bT,j4,bk,bl,ey,12],p [tp,bN,t,l,r,D,bC,f,d,j,c,o,hO,gR,qT,i,b,M] [203269003,426911108,-842291168,1152975940,1429117292,842291168,bE,3898976316,bf,1257419764,bq,cU,bF,bD,2305157020,d7,788284408,4],p [cE,bN,t,dI,f,d,U,c,cw,cq,bM,qV,d0,b,y8,I,br,M] [-1482146847,20651901308,9270203932,20095159496,10098664728,bf,bE,bq,bD,bF,cU,iG,935843976,bP,8715739992,fP,2305087928,4],p [cE,bN,t,bc,y9,dI,d,U,c,cw,cq,bM,qV,d0,b,I,br,M] [-1482146847,7187015004,9270203932,3366221576,1382924736,3264051616,bf,bE,bq,bD,bF,cU,iG,4302065552,bP,fP,2305087928,4],p [cE,bN,t,be,dI,dz,yd,d,U,c,cw,cq,d0,bY,I,br,ye,M] [13746949515,78890439268,6717071252,6717071252,93045375760,155003519984,4803293636,12400,6245381148,5551231008,4782692648,1308817768,18539852368,60179070788,213382678820,87939665896,3279394824,124],p [cE,bN,t,be,ft,dI,dz,d,U,c,cw,cq,bM,d0,b,I,br,M] [480318504,2643168932,o1,j5,4398297357,2952305708,5540851836,bf,bE,bq,bD,bF,fN,647217780,6339557705,fP,lV,4],p [cE,t,be,D,f,d,U,bb,c,cC,cw,cq,tt,d0,b,I,yf,M] [-595004543,-6832815196,cU,842291168,1338134476,bf,bE,6101416816,bq,11554136948,bD,bF,d7,492272824,bP,6041021052,10780165304,4],p [bN,t,bc,dz,jL,d,U,c,cw,cq,bM,d0,bY,tu,I,br,w,M] [8435278531,9445791762,3009981269,oD,6939579354,cF,151097931,134303976,115710306,31664946,jb,5643702702,1455945261,216469647,5162484165,1295876652,1931838451,3],p [cE,bN,t,ft,dz,jL,r,d,U,c,cw,cq,bM,b,tu,I,br,M] [1128747035,3220421324,eR,11034508704,10443575528,h5,935843976,bf,bE,bq,bD,bF,cU,12975769052,iG,5947468244,h5,4],p [bN,t,bc,tv,dz,jL,yg,d,U,c,cw,cq,d0,bY,I,br,w,M] [4942155709,5037803439,1679267813,jb,i9,4194982851,116208717,cF,151097931,134303976,115710306,31664946,2067410289,1455945261,5162484165,2127572562,102107449,3],p [cE,bN,t,ft,tv,dz,jL,r,d,U,c,cw,cq,bM,b,I,br,M] [4154205395,9995423336,774724780,28840846428,iG,28786123292,9797604104,2300244924,1600,805855632,716287872,617121632,168879712,d7,36605887820,25233003956,9797604104,16],p [cE,bN,t,be,eH,r,d,U,c,cw,cq,bM,b,yj,I,br,tw,M] [272979474831,0xe9e0a2c0f4,287931486724,100960185224,3698423594320,365351634032,81200,40897173324,36351609504,31318922824,8570645384,37394260300,394075850644,118123215132,0xf045a75a84,201920370448,115843209560,812],p [cE,bN,t,be,r,d,U,e,c,cw,cq,f3,dx,bM,b,jM,br,M] [-32910467293,138755000496,2126701952,577252392,111825682444,3200,1611711264,56759184684,1432575744,1234243264,337759424,47843115684,29402412260,od,15530082784,102685246612,19595208208,32],p [cE,bN,t,be,eH,r,d,U,c,cw,cq,f3,bM,b,I,br,tw,M] [83532577707,397130447816,63429643492,38638450532,0xf06f1183cc,348492718364,51200,25787380224,22921211904,19747892224,5404150784,236246430264,4958238592,248481324544,532571245796,313523331328,29402412260,512],p [cE,bN,t,yk,r,d,U,e,c,cw,cq,f3,dx,bM,b,jM,br,M] [-44888454427,174544648800,1549449560,577252392,140111049652,3200,1611711264,85044551892,1432575744,1234243264,337759424,58233658740,38638450532,od,15530082784,155215214284,19595208208,32],p [cE,bN,t,be,eH,f,d,U,j,c,cw,cq,f3,bM,b,I,br,M] [480318504,2643168932,o1,j5,5540851836,4398297357,bf,bE,2952305708,bq,bD,bF,2305087928,fN,bP,fP,lV,4],p [cE,bN,t,be,g3,r,d,U,c,cw,cq,dx,bM,b,I,jM,cL,M] [-6487917879,37482089792,1063350976,iG,15947705228,16043578152,1600,805855632,716287872,617121632,168879712,6727353516,d7,7765041392,11489670728,11473360236,9797604104,16],p [cE,bN,t,be,eH,f,d,U,j,c,jt,cw,cq,bM,b,I,cL,M] [768454495,338081004,-886706220,j5,6693395800,4398297357,bf,bE,647217780,bq,1152543964,bD,bF,fN,bP,fP,lV,4],p [cE,bN,t,yv,dI,d,U,c,cw,cq,i,eZ,d0,b,y,I,jM,M] [-456506265,3443652174,1193952726,cs,5190929904,bQ,i5,je,j8,iz,q1,1193952726,2578595470,jj,631718376,2247703384,1079587126,2],p [cE,bN,eH,d,U,bb,c,cw,cq,i,da,d0,b,y,I,w,yw,M] [491645343,3695113527,12538798981,700,352561839,1989921210,313375944,269990714,73884874,2482167989,198992121,2995348862,3397205609,2211014316,12045796385,2327933799,203921863,7],p [cE,bN,t,el,f,d,U,j,c,cw,cq,f3,i,da,b,y,I,M] [cH,7500449796,2694478176,2140014236,2447062356,bf,bE,2109215572,bq,bD,bF,3867849772,d6,cs,bP,dC,fP,4],p [cE,bN,t,ty,dI,d,U,c,cw,cq,i,eZ,da,d0,b,y,I,M] [-12115877036,112096019878,37044568943,916483058,142070610815,7200,3626350344,3223295424,2777047344,759958704,25530870744,31646633313,539793563,70158107274,34942686264,22741861536,92252986647,72]]
@[reducible] def c29:List FQ.C:=[p [cE,bN,t,ty,el,f,d,U,j,c,cw,cq,f3,i,b,y,I,M] [-373218967,4728130096,ie,cU,ie,4775810904,bf,bE,3218143452,bq,bD,bF,4145081742,d6,bP,dC,fP,4],p [cE,bN,jz,eD,t,x,r,g,d,U,c,cw,cq,da,b,br,bu,M] [h1,ik,2552192936,-23448338672,oA,1802565304,cm,cG,bj,bn,bR,bk,bl,cV,cQ,jc,10287892480,12],p [cE,bN,t,eH,f,d,U,bb,c,cw,cq,i,e7,bY,y,I,w,M] [387075804,191828954,-431958884,3403669030,3303089232,bQ,i5,154726914,je,j8,iz,q1,dN,jj,631718376,3996120050,918237862,2],p [cE,bN,t,bc,r,d,U,e,j,c,cw,cq,i,dS,dT,b,y,M] [-4446440541,23637072884,oh,ln,o7,bj,bn,qc,lY,bR,bk,bl,cX,fO,bT,cQ,dO,12],p [bN,t,bc,be,r,D,ba,bC,f,d,c,cA,jQ,hS,bM,b,bu,M] [129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,4165571016,1139938056,24432150285,1045878453,52414029396,23163896452,108],p [bN,t,r,bC,el,d,e,c,cA,jQ,i,hS,eZ,da,b,y,bu,M] [ik,oA,3999643084,bn,749627632,bj,16095069904,bR,bk,bl,cX,hh,1802565304,cV,cQ,dO,7735699544,12],p [bN,t,bc,r,bC,d,c,cA,jQ,i,dx,hS,e7,b,y,w,bu,M] [ik,-602857212,353511536,iY,bn,bj,bR,bk,bl,cX,2762732520,hh,cV,cQ,dO,5129348944,4619455488,12],p [bN,t,bc,r,bC,d,e,j,c,cA,jQ,i,hS,dS,dT,b,y,M] [23637072884,oh,ln,o7,bn,bj,qc,lY,bR,bk,bl,cX,oD,fO,bT,cQ,dO,12],p [bN,t,bc,be,r,D,ba,bC,f,d,c,dU,cA,jR,bM,b,bu,M] [129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,1139938056,4165571016,24432150285,1045878453,52414029396,23163896452,108],p [bN,t,r,bC,el,d,e,c,dU,cA,i,jR,eZ,da,b,y,bu,M] [ik,oA,3999643084,bn,749627632,bj,16095069904,bR,bl,bk,cX,hh,1802565304,cV,cQ,dO,7735699544,12],p [bN,t,bc,x,r,bC,d,c,dU,cA,i,dx,jR,e7,b,y,bu,M] [ik,-602857212,353511536,5129348944,369549404,bn,bj,bR,bl,bk,cX,2762732520,hh,cV,cQ,dO,4619455488,12],p [bN,t,bc,r,bC,d,e,j,c,dU,cA,i,jR,dS,dT,b,y,M] [23637072884,oh,ln,o7,bn,bj,qc,lY,bR,bl,bk,cX,oD,fO,bT,cQ,dO,12],p [g6,t,cl,l,D,bC,f,g,d,bb,e,j,o,e8,b8,yz,b,M] [-7555047852,l5,f6,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,bk,bl,fG,ey,12],p [yA,g6,t,cl,l,D,f,g,d,U,bb,e,j,o,e8,b8,b,M] [fG,-7555047852,l5,f6,eu,cx,eQ,cG,bj,bn,dP,dW,cm,bT,bk,bl,ey,12],p [g6,t,cl,bc,be,r,D,bC,d,j,e8,b8,hW,bM,b,I,bu,M] [13863818708,15403607008,f6,5685164934,216469647,5877064463,lV,bn,bj,1749753811,bk,bl,2714683365,116208717,cQ,4257624243,2016461732,12],p [g6,t,cl,x,bC,el,d,e,e8,b8,hW,i,da,b,y,w,bu,M] [14228433940,oA,f6,394512476,bn,2552192936,bj,10687373992,bk,bl,hh,cX,cV,cQ,dO,1408052828,7735699544,12],p [g6,t,cl,bc,bC,d,bb,e6,e8,b8,hW,i,e7,b,y,I,w,M] [14228433940,17830260876,f6,6807338060,bn,bj,928361484,3213629916,bk,bl,hh,cX,cV,cQ,dO,27190350216,8342978860,12],p [g6,t,cl,bc,r,bC,d,e,j,e8,b8,hW,i,dS,dT,b,y,M] [23099856980,oh,f6,ln,o7,bn,bj,qc,lY,bk,bl,oD,cX,fO,bT,cQ,dO,12],p [g6,jz,eD,t,cl,be,x,r,bC,g,d,e8,b8,hW,b,br,bu,M] [8905580116,1221479480,-26775122312,1554157844,f6,bT,4796670580,1476818472,bn,cG,bj,bk,bl,1785013629,cQ,jc,10287892480,12],p [hR,t,l,D,bC,f,g,d,bb,e,j,o,e8,b8,dn,yB,b,M] [-7375975884,l5,eu,cx,bn,eQ,cG,bj,dP,dW,cm,bT,bk,bl,bq,fG,ey,12],p [hR,t,bc,l,D,f,g,d,U,bb,j,o,e8,b8,dn,b,bu,M] [-870841208,-2164021918,2123867541,4478627604,5673526832,8898048575,929669736,2400,gg,2862097709,4412147757,665356728,hJ,hb,iL,7168934484,4427959018,24],p [hR,t,bc,be,r,D,bC,g,d,q,e8,b8,yC,dn,b,w,bu,M] [9084652084,10072038788,4258940472,bT,10532429524,3037460992,bn,cG,bj,602092728,bk,bl,1785013629,bq,cQ,4796670580,1770011536,12],p [t,l,D,bC,f,g,d,bb,e,j,o,e8,b8,jD,qQ,b,bu,M] [-1602939250,i9,d6,ef,2755479029,eP,bV,184557542,4247735082,j0,cV,ep,ev,38638334,er,lK,2168923525,6]]
@[reducible] def c30:List FQ.C:=[p [l,D,f,g,d,U,bb,e,j,c,o,b3,fi,jl,bw,cu,b,rt,V] [oM,q6,oT,lr,11580,1649668470,ql,o9,oc,qk,fS,18506693046,lA,lE,ei,hr,q8,hr,30],p [l,D,f,g,d,bb,e,j,c,o,b3,e5,fj,jm,bw,cu,b,rv,V] [oM,q6,oT,lr,11580,ql,o9,oc,qk,fS,18506693046,lA,1649668470,lE,ei,hr,q8,hr,30],p [l,D,f,g,d,bb,e,j,c,o,b3,e5,fj,bw,cu,dR,b,rx,V] [oM,q6,oT,lr,11580,ql,o9,oc,qk,fS,18506693046,lA,1649668470,ei,hr,lE,q8,hr,30],p [b6,l,r,f,g,d,bb,A,j,c,o,fW,bw,cu,eY,dR,eA,b,V] [703721106,gd,3900409678,4930797607,gl,2316,1319734776,1327601978,2288562572,gj,dM,2343281118,617096765,fL,gp,gs,fL,gh,6],p [jq,fl,l,r,f,d,j,o,dm,i,bw,dw,gH,bH,rz,b,hK,cL,V] [gp,gs,gd,hz,iS,2316,iX,dM,865017570,gl,ee,2840593232,94627296,gj,fL,gh,1930789538,dt,6],p [jq,fl,l,r,cZ,f,g,d,j,o,dm,i,bw,qq,dw,gH,bH,b,V] [gp,gs,gd,hz,4521446464,iS,168032894,2316,5050362668,dM,865017570,82557886,ee,fL,bG,94627296,gj,gh,6],p [cb,b6,t,be,r,f,d,U,j,c,cc,bW,eC,bM,wI,b,wJ,br,V] [l6,13652089916,oS,ew,fQ,11595883082,bx,bB,10907298976,bv,bz,bA,13433040824,gw,oQ,bI,oQ,o3,4],p [cb,b6,t,be,wL,fr,r,f,d,U,c,cc,bW,wM,eC,rO,b,br,V] [183059963,1121804690,3703902,cg,83530260,1849757014,3465190442,4148218906,772,lg,63494756,96645000,10514144,52094606,1346401184,52094606,871162744,dq,2],p [l,D,f,g,d,U,bb,e,c,o,b3,fi,jl,bw,cu,b,rt,w,b1] [oH,ja,oV,lo,3000,1681995120,qm,lX,qi,ek,19114266096,oP,q7,q0,hs,q4,hs,oz,30],p [l,D,f,g,d,bb,e,c,o,b3,e5,fj,jm,bw,cu,b,rv,w,b1] [oH,ja,oV,lo,3000,qm,lX,qi,ek,19114266096,oP,1681995120,q7,q0,hs,q4,hs,oz,30],p [l,D,f,g,d,bb,e,c,o,b3,e5,fj,bw,cu,dR,b,rx,w,b1] [oH,ja,oV,lo,3000,qm,lX,qi,ek,19114266096,oP,1681995120,q0,hs,q7,q4,hs,oz,30],p [b6,l,D,cZ,f,g,d,q,c,o,g0,bw,cu,eY,dR,eA,b,w,b1] [121763004,155995213,eO,396876923,189741396,gv,100,249793176,gr,cK,235544083,105076030,gx,h6,he,gx,249815099,981931585,1],p [jq,fl,l,r,ba,g,d,o,dm,i,bw,dw,gH,bH,rz,b,hK,w,b1] [du,dv,fd,585940093,2397186517,93124892,cF,ct,438862521,31229434,gF,1271787584,237508965,dQ,dr,fg,995062016,4722365617,3],p [jq,fl,l,ba,cZ,f,d,o,dm,g0,i,bw,qq,t8,gH,bH,b,w,b1] [du,dv,fd,772616580,1438320153,519314922,cF,ct,438862521,1105255015,dB,gF,dr,cI,237508965,dQ,fg,2698105371,3],p [l,D,f,g,d,U,bb,e,j,c,o,cC,g2,tf,bw,cu,b,xL,M] [fJ,cx,2040680418,cG,bj,bn,dP,dW,cm,bR,bT,j4,bk,bl,2602708230,h4,fM,h4,12],p [l,D,f,g,d,bb,e,j,c,o,cC,gR,jF,tg,bw,cu,b,xO,M] [fJ,cx,2040680418,cG,bj,dP,dW,cm,bR,bT,j4,bk,bn,bl,2602708230,h4,fM,h4,12],p [l,D,f,g,d,bb,e,j,c,o,cC,gR,jF,bw,cu,jG,b,xR,M] [fJ,cx,2040680418,cG,bj,dP,dW,cm,bR,bT,j4,bk,bn,2602708230,h4,bl,fM,h4,12],p [bN,l,D,f,g,d,q,j,c,o,g0,fW,bw,cu,ti,jG,hT,b,M] [749673270,i9,gg,736410618,eP,bV,4197653646,j0,er,cV,1135600157,2413224213,591589241,ef,ep,ev,ef,lK,6],p [tm,jH,l,x,r,ba,g,d,o,fz,i,bw,dw,gH,dg,xV,b,th,M] [bk,bl,fJ,ls,cm,q5,96339599,bj,bT,1842949668,ol,iO,5183484098,379979352,bR,bn,fM,3653409926,12],p [tm,jH,l,f,g,d,j,o,fz,g0,fW,bw,qq,t8,dw,gH,dg,b,M] [bk,bl,fJ,2681604684,cG,bj,cm,bT,1842949668,5091695026,cX,iO,bn,415618425,510064023,379979352,bR,fM,12],p [tp,t,g3,D,cY,bC,y5,b0,g,d,c,o,cC,hO,gR,rO,g4,br,M] [932829879,-4842333574,3468691008,332481936,3358535626,ov,1151316012,2834550556,od,800,iL,221785576,5461680260,84439856,ob,1151316012,4121295698,4676081024,8]]
@[reducible] def c31:List FQ.C:=[p [jn,jo,l,D,f,g,d,U,bb,e,j,o,dm,bw,cu,qp,bH,eA,b,V] [lA,lE,oM,q6,oT,lr,11580,619324158,ql,o9,oc,fS,19459114386,ei,3929694312,473136480,qk,1030344312,q8,30],p [jn,jo,l,D,f,g,d,bb,e,j,o,dm,bw,cu,fk,bH,eA,wf,b,V] [2029545000,220797024,7046855529,10935311884,7207055673,1754135460,16212,12234162572,2207552170,43322805750,1171768668,29224597446,8963454363,5792368614,1238648316,1333389876,1733278614,576257244,11247562095,42],p [fY,jp,fl,l,r,D,f,g,d,q,j,o,dm,cu,fk,bH,eA,b,ry,V] [743266493,144967500,15771216,874980070,848743403,849121980,1197939353,fF,1158,204084822,2245742722,83697762,1281630765,212280495,760008614,95242134,164966847,431764046,470073614,3],p [jp,fl,l,r,D,cZ,f,g,d,bb,j,o,dm,bw,cu,fk,bH,eA,b,V] [869805000,94627296,3020080941,7380924518,2806267780,5640883368,7246300739,751772340,6948,2288464100,16826875600,502186572,7689784590,2229799479,1273682970,1739610000,571452804,989801082,4820383755,18],p [jn,jo,l,D,f,g,d,U,bb,e,o,dm,bw,cu,qp,bH,eA,b,w,b1] [oP,q7,oH,ja,oV,lo,3000,614455683,qm,lX,ek,20042361066,q0,2152799997,2375089650,qi,1067539437,q4,oz,30],p [jn,jo,l,D,f,g,d,q,o,dm,g0,bw,cu,fk,bH,eA,b,w,em,b1] [du,dv,fd,1106902272,850732803,dB,cF,861061431,ct,1545764793,200177321,459929498,276725568,237508965,dQ,dr,fg,3637864797,498560727,3],p [jp,fl,l,D,f,g,d,bb,e,o,dm,bw,cu,fk,bH,eA,b,ry,w,b1] [du,dv,fd,e2,495949179,dB,cF,802952113,533729,ct,2061696429,631906710,405708477,156934959,dQ,dr,fg,48408903,iQ,3],p [jp,fl,l,D,cZ,f,g,d,bb,q,o,dm,bw,cu,xo,bH,eA,b,w,b1] [h6,he,155995213,273116022,104623306,165316393,gv,100,267828614,104089577,cK,687232143,210635570,135236159,bZ,gr,gx,249815099,1274185202,1],p [fY,tj,tk,l,D,f,g,d,U,bb,e,j,o,fz,cu,qp,dg,hT,b,M] [5205416460,bk,bl,eu,cx,eQ,cG,bj,241014489,dP,dW,cm,bT,j7,1289059683,379979352,bR,363377235,ey,12],p [fY,tj,tk,l,D,f,g,d,bb,j,o,fz,fW,cu,fk,dg,hT,b,dA,M] [5413443734,501411326,137214766,4869100226,2894363811,4428156629,503571107,1300,3735957601,1239485117,360401561,8626850219,4649908,1657580353,411644298,581983896,654757701,1439995905,527089853,13],p [fY,tl,jH,l,r,D,f,g,d,q,j,o,fz,cu,fk,dg,hT,b,xU,M] [1689817618,ep,ev,1964565710,497963338,1968742152,1450321744,eP,bV,1651081332,74106716,cV,2890216986,492185538,1141113265,er,ef,947324812,678272041,6],p [tl,jH,l,D,f,g,d,A,q,j,o,fz,g0,bw,cu,fk,dg,hT,b,M] [ep,ev,i9,1968742152,1463993679,eP,bV,1107562413,1651081332,j0,cV,2890216986,248981669,844908809,492185538,bk,er,ef,lK,6]]
end _F8_0
private theorem _k0:FQ.allOk 1 _F8_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F8_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F8_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F8_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F8_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F8_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F8_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F8_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F8_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _F8_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F8_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 11 _F8_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _F8_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _F8_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _F8_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _F8_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F8_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F8_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F8_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F8_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F8_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F8_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _F8_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F8_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _F8_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F8_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _F8_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _F8_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _F8_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F8_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 18 _F8_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 19 _F8_0.c31=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG1024x68p4889f8cd69:MixRules62 .psi 1024 ⟨1641972478,1206391106,-1732595221,335564549,1037468567,-1373017116,-256374861,0,31747378,2404512491,27899254,41765130,-557198443,386,54988949,0,5257072⟩ 48322500:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J6:=h.q.he.1;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F1:=h.q.hL;have F2:=h.q.hi;have F3:=h.q.hr;have F7:=h.limit;have F8:=h.cz;have F9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m7,p7,n7⟩|⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩
   ·exact _P fun z=>FQ.f15 _k15 0 m4 ezr erz ue kwz F2 J2 F8 m7 n7 u8 un F0 J5 F9 z
   ·exact _P fun z=>FQ.f15 _k15 1 m4 ezr erz ue kwz F2 J2 m7 n7 un F0 J5 u8 p2 F9 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f8 _k7 0 m4 m0 h.so J9 h.b0 J8 J6 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 0 m4 J4 ezr ez av erz F1 F8 J8 F3 J6 F0 m6 m7 m5 F9 z
     ·exact _P fun z=>FQ.f16 _k16 1 m4 J4 ezr ez av erz F1 J8 F3 J6 F0 m6 m7 u6 m5 F9 z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m3,u9⟩|⟨m3,u9,k3⟩
      ·exact _P fun z=>FQ.f16 _k16 2 m4 ezr ez erz F1 F8 J8 F3 F0 u9 m7 m6 m0 az F9 hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 3 m4 ezr ez erz F1 J8 F3 F0 u9 m7 k3 m6 m0 az F9 hz.hw z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 4 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 F9 F7 m5 J7 z
     ·exact _P fun z=>FQ.f16 _k16 5 m4 ezr ez F1 F2 J2 un F0 m6 m7 u6 m0 F9 F7 m5 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 6 m4 J9 erz F1 F8 J8 F3 J6 F0 m6 m7 ut u1 F9 m1 F7 z
     ·exact _P fun z=>FQ.f16 _k16 7 m4 J9 erz F1 J8 F3 J6 F0 m6 m7 u6 ut u1 F9 m1 F7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 8 m4 ezr ez erz F1 J2 F8 J8 un F0 m6 m7 u1 F9 F7 J7 z
     ·exact _P fun z=>FQ.f16 _k16 9 m4 ezr ez erz F1 J2 J8 un F0 m6 m7 u6 u1 F9 F7 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 10 m4 ez J9 u2 erz F1 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 z
     ·exact _P fun z=>FQ.f16 _k16 11 m4 ez J9 u2 erz F1 J8 F3 F0 m6 m7 u6 ut u1 F9 m1 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u9⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m5 m3)
      ·exact _P fun z=>FQ.f16 _k16 12 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k16 13 m4 ez J9 erz F1 u9 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k16 14 m4 J9 erz F1 m3 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 15 m4 ez J9 erz F1 m3 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k16 16 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
     ·exact _P fun z=>FQ.f16 _k16 17 m4 ezr ez F1 F2 J2 un F0 m6 m7 u6 m0 u1 F9 F7 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k16 18 m4 ezr ez erz F1 F2 J2 F8 un F0 m6 m7 u1 F9 F7 J7 z
     ·exact _P fun z=>FQ.f16 _k16 19 m4 ezr ez erz F1 F2 J2 un F0 m6 m7 u6 u1 F9 F7 J7 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 0 m4 m0 h.so J9 h.b0 J8 J6 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k16 20 m4 J4 ezr ez av erz F1 F8 J8 F3 J6 F0 m6 m7 m5 F9 z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·obtain ⟨m3,u9⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact _P fun z=>FQ.f16 _k16 21 m4 ezr ez erz F1 F8 J8 F3 F0 u9 m7 m6 m0 az F9 hz.hw z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k16 22 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 F9 F7 m5 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k16 23 m4 J9 erz F1 F8 J8 F3 J6 F0 m6 m7 ut u1 F9 m1 F7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 0 m4 ezr ez erz F1 J2 F8 J8 un F0 m6 m7 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 1 m4 ez J9 u2 erz F1 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 2 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 3 m4 ezr ez erz F1 F2 J2 F8 un F0 m6 m7 u1 F9 F7 J7 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 1 m0 h.so J9 h.b0 J8 J6 m4 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 4 J4 ezr ez erz F1 F8 h.q.ha J8 F3 F0 m7 m6 m4 m5 F9 hz.hw z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·obtain ⟨m3,u9⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact _P fun z=>FQ.f16 _k17 5 ezr ez erz F1 F8 J8 F3 F0 m7 u9 m4 m6 m0 az F9 hz.hw z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 6 ezr ez F1 F2 J2 F8 un F0 m7 m6 m4 m0 F9 F7 m5 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 7 J9 erz F1 F8 J8 F3 J6 F0 m7 m6 ut m4 u1 F9 m1 F7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 8 ezr ez erz F1 J2 F8 J8 un F0 m7 m6 m4 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 9 ez J9 u2 erz F1 F8 J8 F3 F0 m7 m6 ut m4 u1 F9 m1 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 10 ezr ez F1 F2 J2 F8 un F0 m7 m6 m4 m0 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 11 ezr ez erz F1 F2 J2 F8 un F0 m7 m6 m4 u1 F9 F7 J7 z
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,k1⟩|⟨m0,u0,k1⟩|⟨m0,u0⟩
   ·exact _P fun z=>FQ.f15 _k15 2 ez uv F1 kwz F2 F8 F0 J5 k1 kz ut m7 m4 F9 uk z
   ·exact _P fun z=>FQ.f15 _k15 3 ez uv F1 kwz F2 F0 J5 u0 k1 kz ut m7 m4 F9 uk z
   ·exact _P fun z=>FQ.f15 _k15 4 ez u0 uv F1 kwz F2 F8 F0 J5 kz ut m7 m0 F9 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J6:=h.q.he.1;have J8:=h.q.hv.1;have F1:=h.q.hL;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7,p7⟩|⟨m4,m7,p7⟩|⟨m4,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m5⟩|⟨m1,m5,u2⟩
    ·exact _P fun z=>FQ.f17 _k23 0 J4 m7 m5 h.q.hv.2 ie av uv F1 F2 J2 F8 J5 hg m0 cm F9 uk z
    ·exact _P fun z=>FQ.f16 _k17 12 m7 G1 ie F1 m1 F2 F8 J6 J5 hg u2 ut m0 cm F9 um z
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m5⟩|⟨m1,m5,u2⟩
    ·exact _P fun z=>FQ.f17 _k23 1 m7 m5 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 hg m4 cm F9 z
    ·exact _P fun z=>FQ.f17 _k23 2 m7 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 hg u2 m4 cm F9 z
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u6⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact _P fun z=>FQ.f16 _k17 13 m4 G1 ie F1 F2 F8 J6 J5 hg m7 u6 ut m0 cm F9 um z
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 m2 m1)
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k17 14 m4 m6 G1 ie F1 F2 F8 J6 J5 m7 k3 m1 ut m0 F9 um z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k17 15 m4 m2 G1 ie F1 F2 F8 J6 J5 m7 k3 m6 ut m0 F9 um z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k17 16 m4 G1 ie F1 F2 F8 J6 J5 m7 k3 ut m2 m6 m0 F9 um z
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u6⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact _P fun z=>FQ.f17 _k23 3 m4 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 hg m7 u6 cm F9 z
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 m2 m1)
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k23 4 m4 m6 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 m7 k3 m1 F9 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k23 5 m4 m2 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 m7 k3 m6 F9 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 m4 m0 G1 av F1 F2 J2 F8 F4 J8 J6 J5 m7 k3 m2 m6 F9 z
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m5,u2⟩|⟨m1,m5⟩
    ·exact _P fun z=>FQ.f16 _k17 17 ie F2 F8 u0 J6 J5 hg u2 m4 ut p7 cm F9 gr um ef z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 m0 m1)
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m5,u2⟩|⟨m1,m5⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 m1 m0)
    ·exact _P fun z=>FQ.f17 _k23 7 J4 her ie av uv F1 F2 F8 hg m5 ut m0 p7 cm F9 gr hw z
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact _P fun z=>FQ.f17 _k23 8 J4 her ie av uv F1 F2 F8 hg p7 u0 ut m4 cm F9 gr hw z
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact _P fun z=>FQ.f17 _k23 9 J4 her ie av uv F1 F2 F8 hg m7 u0 ut m4 cm F9 gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J5:=h.pay.pos;have J6:=h.q.he.1;have J8:=h.q.hv.1;have F0:=h.q.hc;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn2 m8
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 0 G1 av F2 J2 F8 hL F4 J8 J6 F0 J5 hg m6 wax1 hs m0 F9 m2 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 10 G1 ie F2 F8 hL J6 F0 J5 hg u9 wax1 ut hs m0 F9 m3 um z
     ·obtain ⟨m3,u9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6,p8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 1 G1 av F2 J2 F8 F4 J8 J6 F0 J5 hg p8 wax1 wax3 hs m0 F9 m2 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 11 G1 ie F2 F8 J6 F0 J5 hg k9 wax1 wax3 ut hs m0 F9 m3 um z
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6,p8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 2 G1 av F2 J2 F8 F4 J8 J6 F0 J5 hg p8 wax1 hs m0 wax3 F9 m2 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 12 m8 G1 ie F2 F8 J6 F0 J5 k9 wax1 ut hs wax3 m0 F9 m1 um z
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 3 m8 G1 ie F2 J2 F8 F4 h.q.hr J6 F0 J5 ur hs m0 u6 wax2 lmu2 F9 z
    ·obtain ⟨m2,m6,u6⟩:=eqn2
     exact _P fun z=>FQ.f16 _k17 18 m8 G1 ie F2 J2 F8 h.q.hr J6 F0 J5 ur hs wax0 u6 wax2 F9 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f19 _k31 0 y2 y G1 av F2 J2 F8 hL F4 J8 J6 J5 m8 hs m0 m1 cm lmu2 F9 z
    ·exact _P fun z=>FQ.f19 _k31 1 y2 y G1 av F2 J2 F8 F4 J8 J6 J5 m8 hs m0 m1 cm lmu2 lmu F9 z
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
    ·rcases nu with m2|m2
     ·exact _P fun z=>FQ.f19 _k31 2 hk y2 y G1 ie av F2 J2 F8 un J6 J5 m8 m2 m0 cm lmu F9 m1 z
     ·exact _P fun z=>FQ.f18 _k30 4 y2 y G1 ie F2 F8 J6 J5 m8 ut hs m0 m2 cm lmu2 F9 m1 um z
    ·rcases nu with m2|m2
     ·exact _P fun z=>FQ.f19 _k31 3 y2 y G1 ie av ue F2 J2 F8 F4 J6 J5 m8 hs m2 m0 cm lmu F9 z
     ·exact _P fun z=>FQ.f18 _k30 5 y2 y G1 ie ue F2 J2 F8 J6 J5 m8 ut hs m1 m0 m2 cm F9 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J6:=h.q.he.1;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F1:=h.q.hL;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G0:=h.b0;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k7⟩|⟨m8,k7⟩|⟨m8,k7⟩
  ·have extra:=mainY m8
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq G1 J9 hw G0 J8 F4 hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 wax0 high.eq G1 J9 hw G0 J8 F4 hg)
   ·obtain ⟨m0,u0,k1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 13 wax0 high.eq G1 ie av hw la G0 J2 F8 wax1 J8 F0 J5 hg k1 wax2 z
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (1126) with m1|m1
    ·exact _P fun z=>FQ.f17 _k23 14 wax0 high.eq ie av F1 F2 J2 F8 F4 un F0 J5 hg u0 wax1 F9 m1 z
    ·rcases h.uCases with m2|⟨m2,m6,u6,p8,Q1⟩
     ·exact _P fun z=>FQ.f16 _k17 19 wax0 m8 m1 G1 ie F1 G0 J2 F8 J8 J6 F0 J5 u0 wax1 m2 z
     ·exact _P fun z=>FQ.f17 _k23 15 wax0 high.eq G1 uv F1 F2 F8 J6 F0 J5 hg m6 u6 u0 wax1 F9 um z
   ·obtain ⟨m0,u0,k1,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 16 wax0 high.eq G1 av la F2 G0 J2 F8 wax1 J8 J6 F0 J5 hg u8 wax3 z
   ·obtain ⟨m0,u0,k1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with m1|m1
    ·rcases step53 r (716) with m2|m2
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 10 wax0 high.eq G1 J9 G0 J8 F4 hg m2)
     ·exact _P fun z=>FQ.f17 _k23 17 wax0 high.eq m2 G1 av la F1 G0 F8 J8 F0 J5 hg wax2 k1 ut m1 z
    ·rcases h.uCases with m2|⟨m2,m6,u6,p8,Q1⟩
     ·exact _P fun z=>FQ.f16 _k17 20 wax0 m8 G1 ie F1 F2 J2 F8 J6 F0 J5 wax2 k1 m1 F9 m2 z
     ·rcases step53 r (718) with m3|m3
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 11 wax0 high.eq G1 ie G0 J8 hg u6 m1 m3)
      ·exact _P fun z=>FQ.f16 _k17 21 wax0 m8 m3 G1 uv F1 F2 F8 J6 F0 J5 m2 m6 wax2 k1 F9 z
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
    ·rcases h.cash67 with m1|⟨m1,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m1)
     ·obtain ⟨m2,m6,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (341) with m3|m3
      ·rcases splitGap53 h.modT (by decide) (343) with m9|m9
       ·rcases step53 r (682) with u3|u3
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 12 lm J9 ie J8 F4 hg u3)
        ·rcases h.vCases with u4|⟨u4,p1,n6,n4,n8,Q7⟩
         ·rcases h.uCases with u5|⟨u5,n9,Q0,Q6,Q2⟩
          ·rcases step53 k (853) with k2|k2
           ·exact _P fun z=>FQ.f17 _k23 18 wax0 m8 high.eq lm u3 F8 wax1 F0 u6 wax2 m5 m9 m3 F9 u4 k2 u5 z
           ·exact _P fun z=>FQ.f17 _k23 19 m2 m8 u3 k2 F2 F8 wax1 F4 F0 u6 wax2 m5 m9 m3 F9 u4 u5 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm J9 J8 hg Q0 m3 J7)
         ·exact False.elim (FQ.f1 _k0 0 m0 n8)
       ·rcases step53 r (682) with u3|u3
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 12 lm J9 ie J8 F4 hg u3)
        ·rcases h.vCases with u4|⟨u4,p1,n6,n4,n8,Q7⟩
         ·rcases h.uCases with u5|⟨u5,n9,Q0,Q6,Q2⟩
          ·rcases step53 T (1379) with k2|k2
           ·rcases splitGap53 h.modT (by decide) (344) with k0|k0
            ·rcases step53 p (1310) with u7|u7
             ·rcases step53 b (0) with k5|k5
              ·exact _P fun z=>FQ.f17 _k23 20 wax0 m8 high.eq lm u3 F8 wax1 F0 u6 wax2 m5 k0 m3 k5 u4 u5 u7 z
              ·exact _P fun z=>FQ.f17 _k23 21 wax0 m8 high.eq lm k5 u3 F8 wax1 F0 u6 wax2 m5 k0 m3 F9 u4 u5 z
             ·rcases step53 b (0) with k5|k5
              ·exact _P fun z=>FQ.f17 _k23 22 wax0 m8 high.eq lm J4 u7 u3 F8 wax1 F0 u6 wax2 m9 m3 k5 u4 u5 z
              ·exact _P fun z=>FQ.f17 _k23 23 wax0 m8 high.eq lm k5 u7 u3 F8 wax1 F0 u6 wax2 m9 m3 F9 u4 u5 z
            ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 un k0 k2)
           ·rcases step53 k (852) with k0|k0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 15 wax0 high.eq m8 lm J9 ie J8 k0)
            ·exact _P fun z=>FQ.f17 _k24 0 wax0 m8 high.eq lm J4 k2 u3 k0 F8 wax1 F0 u6 wax2 m3 F9 u4 u5 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm J9 J8 hg Q0 m3 J7)
         ·exact False.elim (FQ.f2 _k1 0 un m9 n8)
      ·rcases h.uCases with m9|⟨m9,k4,p4,p3,Q3⟩
       ·rcases step53 p (1328) with u3|u3
        ·rcases step53 T (1364) with u4|u4
         ·rcases step53 k (853) with u5|u5
          ·exact False.elim (FQ.f11 _k9 16 wax0 high.eq m8 lm ie J8 un high.w5 m5 u5 u3 u4)
          ·exact _P fun z=>FQ.f17 _k24 1 wax0 m8 high.eq J4 u5 ie F8 wax1 F0 u6 wax2 high.w5 m5 F9 u4 m9 u3 z
         ·rcases step53 k (853) with u5|u5
          ·exact _P fun z=>FQ.f17 _k24 2 wax0 m8 high.eq J4 ie F8 wax1 J8 F0 u6 wax2 m3 high.w5 m5 F9 u5 m9 z
          ·exact _P fun z=>FQ.f17 _k24 3 wax0 m8 high.eq J4 u5 ie F8 wax1 F0 u6 wax2 m3 m5 F9 m9 J7 u3 z
        ·rcases step53 k (853) with u4|u4
         ·exact _P fun z=>FQ.f17 _k24 4 wax0 m8 high.eq u3 ie F8 wax1 J8 F0 u6 wax2 m3 high.w5 m5 F9 u4 m9 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u5|u5
          ·exact _P fun z=>FQ.f18 _k30 6 wax0 m8 high.eq J4 ie F2 F8 wax1 J6 F0 u6 wax2 m3 m5 u5 F9 ay m9 z
          ·rcases step53 T (1371) with k2|k2
           ·exact _P fun z=>FQ.f17 _k24 5 wax0 m8 high.eq J4 u4 ie F2 F8 wax1 F0 u6 wax2 m3 m5 F9 k2 m9 z
           ·exact _P fun z=>FQ.f18 _k30 7 wax0 m8 high.eq J4 k2 u4 ie F2 F8 wax1 F0 u6 wax2 u5 m3 ya F9 m9 z
       ·rcases step53 k (853) with u3|u3
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u4|u4
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 17 wax0 high.eq m8 lm ie J8 m3 u4 u3 ay)
         ·rcases step53 r (684) with u5|u5
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 lm ie J8 hg u4 m3 ya u5)
          ·exact _P fun z=>FQ.f17 _k24 6 wax0 m8 high.eq J4 u5 ie F8 wax1 J8 F0 u6 wax2 high.w5 m5 F9 u3 um z
        ·rcases step53 r (684) with u4|u4
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 wax0 high.eq u3 hg p4 u4)
         ·rcases splitGap53 h.q.hp (by decide) (342) with u5|u5
          ·exact _P fun z=>FQ.f17 _k24 7 wax0 m8 high.eq J4 u4 u3 uv F2 F8 wax1 F0 m9 u6 wax2 m5 u5 F9 z
          ·exact _P fun z=>FQ.f17 _k24 8 wax0 m8 high.eq J4 u3 uv F2 F8 wax1 J6 F0 m9 u6 wax2 u5 m5 F9 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (341) with m2|m2
     ·rcases step53 r (682) with m3|m3
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 20 high.eq lm J9 u0 J8 F4 hg m3)
      ·rcases h.vCases with m9|⟨m9,k4,p4,p3,Q3,J0⟩
       ·exact _P fun z=>FQ.f17 _k24 9 wax0 m8 high.eq m3 u0 F8 wax1 F0 u2 wax2 ut k1 u8 m2 F9 m0 m9 z
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 m9 high.eq k4 J9 hg m2 J7 high.w2)
     ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
      ·rcases h.highCash64 high with ⟨m9,k4⟩|m9|⟨m9,k4,p4,p3⟩|⟨m9,k4,p4,p3⟩
       ·exact False.elim (FQ.f1 _k0 0 m9 m0)
       ·exact _P fun z=>FQ.f17 _k24 10 wax0 m8 high.eq F2 F8 wax1 J6 F0 u2 wax2 m2 ut u8 F9 m0 m9 m3 z
       ·exact _P fun z=>FQ.f17 _k24 11 wax0 m8 high.eq u0 F2 F8 wax1 J6 F0 u2 wax2 m2 ut p3 F9 m0 m3 z
       ·exact _P fun z=>FQ.f17 _k24 12 wax0 m8 high.eq u0 F2 F8 wax1 F0 u2 wax2 m2 ut p4 p3 F9 m0 m3 z
      ·exact _P fun z=>FQ.f17 _k24 13 wax0 m8 u9 m3 high.eq ie F2 J2 F8 wax1 F0 u2 wax2 m2 u8 F9 p9 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m2|⟨m2,m6,u6,p8,Q1,Q8⟩
     ·rcases step53 k (853) with m3|m3
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 wax0 high.eq m8 lm u0 m2 m3 J7)
      ·exact _P fun z=>FQ.f17 _k24 14 wax0 high.eq m3 F2 F8 wax1 F0 hg u0 u2 wax2 ut k1 u8 F9 m0 m2 z
     ·exact False.elim (FQ.f6 _k5 0 m2 m6 F2 k1 J7 high.w2)
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 15 wax0 m8 high.eq lm ie F8 wax1 J8 J6 F0 u2 wax2 ut u0 u8 F9 m0 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 15 wax0 m8 high.eq lm ie F8 wax1 J8 J6 F0 u2 wax2 ut u0 u8 F9 m0 z
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
     ·rcases h.cash67 with m1|⟨m1,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 16 m8 high.eq lm J4 ie av F1 F2 F8 J6 F0 m6 y7 wax0 m5 F9 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 17 m8 high.eq ie F1 u0 F8 J8 J6 F0 m5 y7 ut wax0 u8 F9 m0 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 18 m8 lm ie F1 F2 F8 F0 u0 m5 y7 ut high.w5 wax0 u8 F9 m0 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 m8 high.eq lm ie F1 F8 J8 J6 F0 m5 y7 ut wax0 u0 u8 F9 m0 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 m8 high.eq lm ie F1 F8 J8 J6 F0 m5 y7 ut wax0 u0 u8 F9 m0 z
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
     ·rcases h.cash67 with m1|⟨m1,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 20 m8 high.eq lm J4 ie av F1 F2 F8 J6 F0 wax1 m6 ge8 m5 F9 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 21 m8 high.eq ie F1 u0 F8 J8 J6 F0 wax1 m5 ut ge8 u8 F9 m0 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 22 m8 lm ie F1 F2 F8 F0 u0 wax1 m5 ut high.w5 ge8 u8 F9 m0 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 23 m8 high.eq lm ie F1 F8 J8 J6 F0 wax1 m5 ut ge8 u0 u8 F9 m0 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 23 m8 high.eq lm ie F1 F8 J8 J6 F0 wax1 m5 ut ge8 u0 u8 F9 m0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m8 with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f17 _k25 0 m8 high.eq k7 G1 av la F1 F2 G0 J2 F8 J8 J6 J5 y2 y m0 z
   ·exact _P fun z=>FQ.f17 _k25 1 m0 m8 high.eq k7 G1 av la F2 G0 J2 F8 u0 J8 J6 J5 y2 y z
   ·rcases h.mains60 high with ⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1,Q4⟩|⟨m1,m5,u2,u1,Q4⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·exact _P fun z=>FQ.f17 _k25 2 m8 high.eq k7 lm J4 ie av F1 F2 F8 J6 y2 y m0 m6 F9 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 3 m8 high.eq k7 ie F1 m5 F8 J8 J6 y2 y m0 ut u1 F9 m1 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 4 m8 k7 lm ie F1 F2 F8 m5 y2 y m0 ut high.w5 u1 F9 m1 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 5 m8 high.eq k7 lm ie F1 F8 J8 J6 y2 y m0 ut m5 u1 F9 m1 z
    ·exact _P fun z=>FQ.f17 _k25 5 m8 high.eq k7 lm ie F1 F8 J8 J6 y2 y m0 ut m5 u1 F9 m1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m8 with m0|⟨m0,u0,k1⟩|m0
   ·exact _P fun z=>FQ.f17 _k25 6 m8 high.eq G1 av la F1 F2 G0 J2 F8 J8 J6 J5 y2 y k7 m0 z
   ·exact _P fun z=>FQ.f17 _k25 7 m0 m8 high.eq lm G1 av la F2 J2 F8 u0 J6 J5 y2 y k7 high.w2 z
   ·exact _P fun z=>FQ.f17 _k25 8 m8 high.eq lm J4 ie av F1 J2 F8 F4 J6 y2 y m0 k7 F9 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k25 9 high.eq lm G1 av la F1 F2 J2 F8 J6 J5 y2 y m8 k7 F9 high.w2 z
theorem cashG1024x68p55a5a11f93:MixRules62 .psi 1024 ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J6:=h.q.he.1;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F1:=h.q.hL;have F2:=h.q.hi;have F3:=h.q.hr;have F7:=h.limit;have F8:=h.cz;have F9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m4,m7,p7,n7⟩|⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7⟩
  ·rcases compatibleZero67x0 (mix) m4 (by decide) with ⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩
   ·exact _P fun z=>FQ.f15 _k15 5 m4 ezr erz ue kwz F2 J2 F8 m7 n7 u8 un F0 J5 F9 z
   ·exact _P fun z=>FQ.f15 _k15 6 m4 ezr erz ue kwz F2 J2 m7 n7 un F0 J5 u8 p2 F9 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f8 _k7 0 m4 m0 h.so J9 h.b0 J8 J6 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·rcases splitGap53 h.modT (by decide) (514) with m3|m3
      ·rcases step53 w (0) with m9|m9
       ·exact _P fun z=>FQ.f16 _k17 22 m4 J4 ezr erz F1 F8 h.q.ha J8 F3 F0 m6 m7 ur m5 F9 m9 z
       ·rcases h.uCases with u3|⟨u3,k8,n3,p5,Q9⟩
        ·exact _P fun z=>FQ.f16 _k17 23 m4 m9 erz F1 F8 h.q.ha J8 F0 m6 m7 m5 az m3 F9 u3 hz.hw z
        ·exact _P fun z=>FQ.f16 _k18 0 m4 J4 ezr J9 erz F1 F8 J8 J6 F0 u3 m6 m7 m5 az F9 z
      ·exact _P fun z=>FQ.f16 _k18 1 m4 J4 ezr ez erz F1 F8 h.q.ha J8 F3 J6 F0 m6 m7 m3 F9 z
     ·exact _P fun z=>FQ.f16 _k18 2 m4 J4 ezr ez erz F1 J8 F3 F0 m6 m7 u6 m5 az F9 hz.hw z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m3,u9⟩|⟨m3,u9,k3⟩
      ·exact _P fun z=>FQ.f16 _k18 3 m4 ezr ez erz F1 F8 J8 F3 F0 u9 m7 m6 m0 az F9 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 4 m4 ezr ez erz F1 J8 F3 F0 u9 m7 k3 m6 m0 az F9 hz.hw z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k18 5 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 F9 F7 m5 J7 z
     ·exact _P fun z=>FQ.f16 _k18 6 m4 ezr ez F1 F2 J2 un F0 m6 m7 u6 m0 F9 F7 m5 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k18 7 m4 J9 erz F1 F8 J8 F3 J6 F0 m6 m7 ut u1 F9 m1 F7 z
     ·exact _P fun z=>FQ.f16 _k18 8 m4 J9 erz F1 J8 F3 J6 F0 m6 m7 u6 ut u1 F9 m1 F7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k18 9 m4 ezr ez erz F1 J2 F8 J8 un F0 m6 m7 u1 F9 F7 J7 z
     ·exact _P fun z=>FQ.f16 _k18 10 m4 ezr ez erz F1 J2 J8 un F0 m6 m7 u6 u1 F9 F7 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·exact _P fun z=>FQ.f16 _k18 11 m4 ez J9 u2 erz F1 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 z
     ·exact _P fun z=>FQ.f16 _k18 12 m4 ez J9 u2 erz F1 J8 F3 F0 m6 m7 u6 ut u1 F9 m1 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u9⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m5 m3)
      ·exact _P fun z=>FQ.f16 _k18 13 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 14 m4 ez J9 erz F1 u9 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 15 m4 J9 erz F1 m3 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 16 m4 ez J9 erz F1 m3 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 17 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
     ·exact _P fun z=>FQ.f16 _k18 18 m4 ezr ez F1 F2 J2 un F0 m6 m7 u6 m0 u1 F9 F7 J7 z
    ·rcases compatibleZero67x1 (mix) m4 (by decide) with ⟨m2,m6⟩|⟨m2,m6,u6⟩
     ·rcases h.zero67 with m3|m3|m3|⟨m3,u9⟩|m3|m3|m3
      ·exact False.elim (FQ.f1 _k0 0 m3 m1)
      ·exact False.elim (FQ.f3 _k2 0 m5 m3)
      ·exact _P fun z=>FQ.f16 _k18 19 m4 ez erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 14 m4 ez J9 erz F1 u9 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 20 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut u1 F9 m1 z
      ·exact _P fun z=>FQ.f16 _k18 16 m4 ez J9 erz F1 m3 F8 J8 F3 F0 m6 m7 ut F9 m1 F7 z
      ·exact _P fun z=>FQ.f16 _k18 17 m4 J9 erz F1 m3 F8 J8 F3 J6 F0 m6 m7 ut F9 m1 F7 z
     ·exact _P fun z=>FQ.f16 _k18 21 m4 ezr ez F1 F2 J2 un F0 m6 m7 u6 m0 u1 F9 F7 J7 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 0 m4 m0 h.so J9 h.b0 J8 J6 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k18 22 m4 J4 ezr ez erz F1 F8 J8 F3 F0 m6 m7 m5 az F9 hz.hw z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·obtain ⟨m3,u9⟩:=compatibleZero67x2 (mix) m4 (by decide)
      exact _P fun z=>FQ.f16 _k18 23 m4 ezr ez erz F1 F8 J8 F3 F0 u9 m7 m6 m0 az F9 hz.hw z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 0 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 F9 F7 m5 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 1 m4 J9 erz F1 F8 J8 F3 J6 F0 m6 m7 ut u1 F9 m1 F7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 2 m4 ezr ez erz F1 J2 F8 J8 un F0 m6 m7 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 3 m4 ez J9 u2 erz F1 F8 J8 F3 F0 m6 m7 ut u1 F9 m1 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 4 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x2 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 5 m4 ezr ez F1 F2 J2 F8 un F0 m6 m7 m0 u1 F9 F7 J7 z
  ·rcases h.noGPay with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 1 m0 h.so J9 h.b0 J8 J6 m4 az hz.hw)
   ·rcases h.cash67 with m1|⟨m1,m5⟩
    ·exact False.elim (FQ.f1 _k0 0 m0 m1)
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 6 J4 ezr ez erz F1 F8 J8 F3 F0 m7 m6 m4 m5 az F9 hz.hw z
   ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·obtain ⟨m3,u9⟩:=compatibleZero67x3 (mix) m4 (by decide)
      exact _P fun z=>FQ.f16 _k19 7 ezr ez erz F1 F8 J8 F3 F0 m7 u9 m4 m6 m0 az F9 hz.hw z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 8 ezr ez F1 F2 J2 F8 un F0 m7 m6 m4 m0 F9 F7 m5 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 9 J9 erz F1 F8 J8 F3 J6 F0 m7 m6 ut m4 u1 F9 m1 F7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 10 ezr ez erz F1 J2 F8 J8 un F0 m7 m6 m4 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 11 ez J9 u2 erz F1 F8 J8 F3 F0 m7 m6 ut m4 u1 F9 m1 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 12 ezr ez F1 F2 J2 F8 un F0 m7 m6 m4 m0 u1 F9 F7 J7 z
    ·obtain ⟨m2,m6⟩:=compatibleZero67x3 (mix) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 13 ezr ez F1 F2 J2 F8 un F0 m7 m6 m4 m0 u1 F9 F7 J7 z
  ·rcases compatibleZero67x4 (mix) m4 (by decide) with ⟨m0,u0,k1⟩|⟨m0,u0,k1⟩|⟨m0,u0⟩
   ·exact _P fun z=>FQ.f15 _k15 7 ez uv F1 kwz F2 F8 F0 J5 k1 kz ut m7 m4 F9 uk z
   ·exact _P fun z=>FQ.f15 _k15 8 ez uv F1 kwz F2 F0 J5 u0 k1 kz ut m7 m4 F9 uk z
   ·exact _P fun z=>FQ.f15 _k15 9 ez u0 uv F1 kwz F2 F8 F0 J5 kz ut m7 m0 F9 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F1:=h.q.hL;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m4,m7⟩|⟨m4,m7⟩|⟨m4,m7,p7⟩|⟨m4,m7,p7⟩|⟨m4,m7⟩
  ·rcases hf with m0|m0
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m5⟩|⟨m1,m5,u2⟩
    ·rcases h.fix with m2|⟨m2,m6,u6⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with m3|m3
      ·rcases step53 p (40909) with m9|m9
       ·rcases step53 w (-10246) with u3|u3
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 23 J4 J9 ie J8 F4 h.q.hK u3 m9)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with u4|u4
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 0 u3 J9 J8 u4 h.q.hK m3 J7)
         ·exact _P fun z=>FQ.f17 _k25 10 J4 m7 m5 J9 av F1 F8 hg u4 ut h.q.hK m0 cm m3 F9 m2 J7 z
       ·rcases step53 w (-10246) with u3|u3
        ·rcases step53 p (40913) with u4|u4
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 1 lf J9 J8 h.q.hK m3 uk J7 u3 u4 m2)
         ·rcases step53 w (-10247) with u5|u5
          ·rcases step53 p (40920) with k2|k2
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 2 lf J9 J8 h.q.hK m3 uk J7 u5 k2 m2)
           ·rcases step53 w (-10248) with k0|k0
            ·rcases splitMultiple53 hb0 (by decide) (-49) with u7|u7
             ·exact _P fun z=>FQ.f16 _k19 14 m7 m5 lf J9 F1 F8 hg ut u7 h.q.hK m0 cm m3 F9 m2 J7 z
             ·exact _P fun z=>FQ.f16 _k19 15 m7 m5 lf J9 F1 F8 hg u7 ut m0 cm m3 F9 m2 J7 k0 z
            ·rcases splitMultiple53 hb0 (by decide) (-49) with u7|u7
             ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 3 k0 J9 J8 u7 h.q.hK m3 J7)
             ·exact _P fun z=>FQ.f16 _k19 16 m7 m5 lf J9 F1 F8 hg u7 ut m0 cm m3 F9 m2 J7 u5 z
          ·rcases splitMultiple53 hb0 (by decide) (-49) with k2|k2
           ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 4 u5 J9 J8 k2 h.q.hK m3 J7)
           ·exact _P fun z=>FQ.f16 _k19 17 m7 m5 lf J9 F1 F8 hg k2 ut m0 cm m3 F9 m2 J7 u3 z
        ·rcases splitMultiple53 hb0 (by decide) (-49) with u4|u4
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 0 u3 J9 J8 u4 h.q.hK m3 J7)
         ·exact _P fun z=>FQ.f16 _k19 18 m9 m7 m5 J9 F1 F8 hg u4 ut h.q.hK m0 cm m3 F9 m2 J7 z
      ·rcases h.bucket hg with m9|⟨m9,k4⟩|⟨m9,k4⟩|⟨m9,k4⟩
       ·exact _P fun z=>FQ.f17 _k25 11 m9 J4 m7 m5 lf J9 av uv F1 F8 un h.q.hc m3 h.q.hK F9 m2 J7 z
       ·exact _P fun z=>FQ.f17 _k25 12 m9 k4 J4 m7 m5 lf J9 av uv F1 F8 ut h.q.hK m0 F9 m2 J7 z
       ·exact _P fun z=>FQ.f17 _k25 13 m9 J4 m7 m5 lf J9 av uv F1 F8 k4 ut h.q.hK m0 F9 m2 J7 z
       ·exact _P fun z=>FQ.f17 _k25 14 J4 m7 m5 lf J9 av uv F1 F8 ut m9 k4 h.q.hK m0 F9 m2 J7 z
     ·exact _P fun z=>FQ.f17 _k25 15 J4 m7 m5 u6 J9 F1 F8 F4 J5 hg h.q.hK m0 cm F9 m6 uk J7 z
    ·exact _P fun z=>FQ.f16 _k19 19 m7 G1 ie uv F1 m1 F2 J2 F8 J5 hg u2 m0 cm F9 J7 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m4 (by decide) with ⟨m1,m5⟩|⟨m1,m5,u2⟩
    ·exact _P fun z=>FQ.f17 _k25 16 m7 m5 m0 G1 av F1 F2 J2 F8 F4 J8 J5 hg m4 cm F9 J7 z
    ·exact _P fun z=>FQ.f17 _k25 17 m7 m0 G1 av F1 F2 J2 F8 F4 J8 J5 hg u2 m4 cm F9 J7 z
  ·rcases hf with m0|m0
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u6⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact _P fun z=>FQ.f16 _k19 20 m4 G1 J9 uv F1 F2 J2 F8 J5 hg m7 u6 m0 cm F9 J7 z
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 m2 m1)
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k19 21 m4 m6 G1 J9 uv F1 F2 J2 F8 J5 m7 k3 m1 m0 F9 J7 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k19 22 m4 m2 G1 J9 uv F1 F2 J2 F8 J5 m7 k3 m6 m0 F9 J7 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f16 _k19 23 m4 G1 ie uv F1 F2 J2 F8 J5 m7 k3 m2 m6 m0 F9 J7 z
   ·rcases h.far1 hg more m4 with m1|m1
    ·obtain ⟨m2,m6,u6⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
     exact _P fun z=>FQ.f17 _k25 18 m4 m0 G1 av F1 F2 J2 F8 F4 J8 J5 hg m7 u6 cm F9 J7 z
    ·rcases h.bucket hg with m2|⟨m2,m6⟩|⟨m2,m6⟩|⟨m2,m6⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 m2 m1)
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k25 19 m4 m6 m0 G1 av F1 F2 J2 F8 F4 J8 J5 m7 k3 m1 F9 J7 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k25 20 m4 m2 m0 G1 av F1 F2 J2 F8 F4 J8 J5 m7 k3 m6 F9 J7 z
     ·obtain ⟨m3,u9,k3⟩:=compatibleFar67x1 (costs53 mix hp) m4 (by decide)
      exact _P fun z=>FQ.f17 _k25 21 m4 m0 G1 av F1 F2 J2 F8 F4 J8 J5 m7 k3 m2 m6 F9 J7 z
  ·rcases id hp with m0|⟨m0,u0⟩|m0
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m5,u2⟩|⟨m1,m5⟩
    ·exact _P fun z=>FQ.f16 _k20 0 her G1 uv F2 J2 F8 u0 un J5 u2 m4 p7 cm F9 gr J7 z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 m0 m1)
   ·rcases compatibleFar67x2 (costs53 mix hp) m4 (by decide) with ⟨m1,m5,u2⟩|⟨m1,m5⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 m1 m0)
    ·exact _P fun z=>FQ.f17 _k25 22 J4 her ie av uv F1 h.b0 J2 F8 m5 m0 p7 cm F9 gr J7 hw z
  ·obtain ⟨m0,u0⟩:=compatibleFar67x3 (costs53 mix hp) m4 (by decide)
   exact _P fun z=>FQ.f17 _k25 23 J4 her J9 av uv F1 F2 J2 F8 p7 u0 m4 cm F9 gr J7 hw z
  ·obtain ⟨m0,u0⟩:=compatibleFar67x4 (costs53 mix hp) m4 (by decide)
   exact _P fun z=>FQ.f17 _k26 0 J4 her J9 av uv F1 h.b0 J2 F8 m7 u0 m4 cm F9 gr J7 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J5:=h.pay.pos;have J7:=h.q.he.2;have J8:=h.q.hv.1;have F0:=h.q.hc;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with m8|m8
  ·specialize eqn2 m8
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn m8
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 8 G1 av F2 J2 F8 hL F4 J8 F0 J5 hg m6 wax1 hs m0 F9 m2 J7 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 1 G1 ie uv F2 F8 hL F0 J5 hg u9 wax1 ut hs m0 F9 m3 J7 z
     ·obtain ⟨m3,u9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6,p8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 9 G1 av F2 J2 F8 F4 J8 F0 J5 hg p8 wax1 wax3 hs m0 F9 m2 J7 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 2 G1 ie uv F2 F8 F0 J5 hg k9 wax1 wax3 ut hs m0 F9 m3 J7 z
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6,p8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 10 G1 av F2 J2 F8 F4 J8 F0 J5 hg p8 wax1 hs m0 wax3 F9 m2 J7 z
    ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 3 m8 G1 ie uv F2 F8 F0 J5 k9 wax1 ut hs wax3 m0 F9 m1 J7 z
     ·obtain ⟨m3,u9,k3,k9⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 hg m5 m3)
   ·rcases nu2 with m0|m0
    ·obtain ⟨m2,m6,u6⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 11 m8 G1 av ue F2 J2 F8 un F0 J5 rv hs m0 u6 wax2 lmu2 F9 J7 z
    ·obtain ⟨m2,m6,u6⟩:=eqn2
     rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases step53 w (0) with m9|m9
      ·exact _P fun z=>FQ.f16 _k20 1 m8 hk ue F2 J2 F8 F0 J5 wax0 u6 wax2 F9 m3 uk re m9 z
      ·rcases h.uCases with u3|⟨u3,k8,n3,p5,Q9⟩
       ·rcases step53 i (0) with u4|u4
        ·exact _P fun z=>FQ.f16 _k20 2 m8 m9 G1 J2 F8 J8 F0 J5 hs wax0 u6 wax2 u4 F9 u3 J7 z
        ·exact _P fun z=>FQ.f16 _k20 3 m8 hk u4 G1 J2 F8 F0 J5 wax0 u6 wax2 F9 m3 u3 J7 re z
       ·rcases h.cash67 with u4|⟨u4,p1⟩
        ·exact False.elim (FQ.f1 _k0 0 k8 u4)
        ·exact _P fun z=>FQ.f17 _k26 4 m8 hk h.q.hv.2 ue F8 F0 J5 u3 n3 wax0 u6 wax2 p1 F9 m3 uk J7 z
     ·have vr:=hv m3
      rcases nearDiv53 nuq2 with m9|⟨m9,k4⟩
      ·exact _P fun z=>FQ.f17 _k26 5 m8 m3 G1 h.q.hv.2 J2 F8 F0 J5 hs wax0 u6 wax2 m0 F9 m9 p9 J7 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with u3|u3
       ·exact False.elim (FQ.f2 _k1 1 vr u3 J7)
       ·exact _P fun z=>FQ.f16 _k20 4 m8 m3 G1 F2 J2 F8 F0 J5 u3 hs wax0 u6 wax2 F9 p9 J7 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m0|m0
   ·rcases nu with m1|m1
    ·exact _P fun z=>FQ.f19 _k31 4 y2 y G1 av F2 J2 F8 hL F4 J8 J5 m8 hs m0 m1 cm lmu2 F9 J7 z
    ·exact _P fun z=>FQ.f19 _k31 5 y2 y G1 av F2 J2 F8 un J5 m8 rv hs m0 m1 cm lmu2 F9 J7 re z
   ·rcases nearDiv53 nuq2 with m1|⟨m1,m5⟩
    ·rcases nu with m2|m2
     ·exact _P fun z=>FQ.f19 _k31 6 y2 y G1 av F2 J2 F8 F4 J8 J5 m8 hs m2 m0 cm lmu F9 m1 J7 z
     ·exact _P fun z=>FQ.f18 _k30 12 y2 y G1 ie uv J2 F8 J5 m8 ut hs m0 m2 cm lmu2 F9 m1 J7 z
    ·rcases nu with m2|m2
     ·exact _P fun z=>FQ.f19 _k31 7 y2 y G1 av ue F2 J2 F8 F4 un J5 m8 hs m2 m5 cm lmu F9 J7 z
     ·exact _P fun z=>FQ.f18 _k30 13 y2 y G1 uv ue F2 F8 J5 m8 rv ut hs m1 m5 m2 cm F9 J7 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J4:=h.pay.floor;have J5:=h.pay.pos;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F1:=h.q.hL;have F2:=h.q.hi;have F4:=h.q.ha;have F8:=h.cz;have F9:=h.bi;have G0:=h.b0;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with m8|⟨m8,k7⟩|⟨m8,k7⟩|⟨m8,k7⟩
  ·have extra:=mainY m8
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one m8
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq G1 J9 hw G0 J8 F4 hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 wax0 high.eq G1 J9 hw G0 J8 F4 hg)
   ·obtain ⟨m0,u0,k1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 6 wax0 high.eq G1 av hw la G0 F8 wax1 J8 F0 J5 hg k1 wax2 ut J7 z
   ·obtain ⟨m0,u0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 7 wax0 high.eq G1 av la F1 F2 G0 F8 J8 F0 J5 hg u0 wax1 ut J7 z
   ·obtain ⟨m0,u0,k1,u8⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 8 wax0 high.eq G1 av la F2 G0 F8 wax1 J8 F0 J5 hg u8 wax3 ut J7 z
   ·obtain ⟨m0,u0,k1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 9 wax0 high.eq G1 av la F1 F2 G0 F8 J8 F0 J5 hg wax2 k1 ut J7 z
   ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
    ·rcases h.cash67 with m1|⟨m1,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m1)
     ·obtain ⟨m2,m6,u6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 10 wax0 m8 high.eq lm J4 J9 av uv F8 wax1 F0 u6 wax2 m5 F9 J7 high.w2 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 11 wax0 m8 high.eq J9 F8 wax1 J8 F0 u2 wax2 ut k1 u8 F9 m0 J7 high.w2 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 12 wax0 m8 high.eq lm ie F8 wax1 F0 u2 wax2 ut high.w5 u8 F9 m0 J7 high.w2 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 13 wax0 m8 high.eq lm ie F8 wax1 J8 F0 u2 wax2 ut u0 u8 F9 m0 J7 z
    ·obtain ⟨m1,m5,u2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 13 wax0 m8 high.eq lm ie F8 wax1 J8 F0 u2 wax2 ut u0 u8 F9 m0 J7 z
   ·rcases se m8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
     ·rcases h.cash67 with m1|⟨m1,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k26 14 m8 high.eq lm J4 J9 av uv F1 F8 F0 m6 y7 wax0 m5 F9 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 15 m8 high.eq J9 F1 F8 J8 F0 m5 y7 ut wax0 k1 u8 F9 m0 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 16 m8 high.eq lm ie F1 F8 F0 m5 y7 ut high.w5 wax0 u8 F9 m0 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 17 m8 high.eq lm ie F1 F8 J8 F0 m5 y7 ut wax0 u0 u8 F9 m0 J7 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 17 m8 high.eq lm ie F1 F8 J8 F0 m5 y7 ut wax0 u0 u8 F9 m0 J7 z
    ·rcases h.mains60 high with ⟨m0,u0⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8⟩|⟨m0,u0,k1,u8,p2⟩|⟨m0,u0,k1,u8,p2⟩
     ·rcases h.cash67 with m1|⟨m1,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 m0 m1)
      ·obtain ⟨m2,m6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k26 18 m8 high.eq lm J4 J9 av uv F1 F8 F0 wax1 m6 ge8 m5 F9 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 19 m8 high.eq J9 F1 F8 J8 F0 wax1 m5 ut ge8 k1 u8 F9 m0 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 20 m8 high.eq lm ie F1 F8 F0 wax1 m5 ut high.w5 ge8 u8 F9 m0 J7 high.w2 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 21 m8 high.eq lm ie F1 F8 J8 F0 wax1 m5 ut ge8 u0 u8 F9 m0 J7 z
     ·obtain ⟨m1,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 22 m8 high.eq lm J9 ie F1 F8 J8 F0 wax1 m5 ut ge8 u0 u8 F9 m0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 m8 with m0|⟨m0,u0⟩|m0
   ·exact _P fun z=>FQ.f17 _k26 23 m8 high.eq k7 G1 av la F1 F2 G0 F8 J8 J5 y2 y ut m0 J7 z
   ·exact _P fun z=>FQ.f17 _k27 0 m0 m8 high.eq k7 G1 av la F2 G0 F8 u0 J8 J5 y2 y ut J7 z
   ·rcases h.mains60 high with ⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1,Q4⟩|⟨m1,m5,u2,u1,Q4⟩
    ·rcases h.cash67 with m2|⟨m2,m6⟩
     ·exact False.elim (FQ.f1 _k0 0 m1 m2)
     ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
      ·rcases splitGap53 h.modT (by decide) (174) with m9|m9
       ·exact _P fun z=>FQ.f17 _k27 1 m8 high.eq k7 lm J4 av F1 F8 F4 y2 y m0 m6 m9 F9 m3 J7 z
       ·exact _P fun z=>FQ.f17 _k27 2 m8 high.eq k7 lm J4 J9 av F1 F8 J8 y2 y m0 m9 F9 J7 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 m1 n1)
    ·exact _P fun z=>FQ.f17 _k27 3 m8 high.eq k7 J9 F1 F8 J8 y2 y m0 ut u2 u1 F9 m1 J7 high.w2 z
    ·rcases h.vCases with m2|⟨m2,m6,u6,p8,Q1,Q8⟩
     ·exact _P fun z=>FQ.f17 _k27 4 m8 high.eq k7 lm F1 F8 F4 m5 y2 y m0 ut u1 F9 m1 m2 J7 z
     ·exact False.elim (FQ.f6 _k5 0 m2 m6 F2 u2 J7 high.w2)
    ·exact _P fun z=>FQ.f17 _k27 5 m8 high.eq k7 lm ie F1 F8 J8 y2 y m0 ut m5 u1 F9 m1 J7 z
    ·exact _P fun z=>FQ.f17 _k27 5 m8 high.eq k7 lm ie F1 F8 J8 y2 y m0 ut m5 u1 F9 m1 J7 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 m8 with m0|⟨m0,u0,k1⟩|m0
   ·exact _P fun z=>FQ.f17 _k27 6 m8 high.eq G1 av la F1 F2 G0 F8 J8 J5 y2 y k7 ut m0 J7 z
   ·exact _P fun z=>FQ.f17 _k27 7 m0 m8 high.eq lm G1 av la F2 G0 F8 u0 J5 y2 y k7 ut J7 z
   ·exact _P fun z=>FQ.f17 _k27 8 m8 high.eq lm J4 J9 av F1 h.pay.pole.1 F8 F4 y2 y m0 k7 F9 J7 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k27 9 high.eq lm G1 av la F1 F2 F8 J5 y2 y ut m8 k7 F9 J7 high.w2 z
theorem cashE64x68p168e2824f5:EvenRules53 64 ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J5:=h.pay.pos;have J6:=h.q.he.1;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with m0|m0|m0
  ·rcases h.zeros60 with ⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩|⟨m1,m5,u2,u1⟩
   ·rcases splitGap53 h.modT (by decide) (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 0 m0 ezr ez G1 av F0 J5 J8 m1 az m2 F9 ay z
    ·rcases step53 r (0) with m3|m3
     ·rcases step53 k (-1) with m9|m9
      ·exact _P fun z=>FQ.f13 _k12 1 m0 ez G1 yn F0 J5 J8 h.q.hr un J6 m2 m9 z
      ·exact _P fun z=>FQ.f13 _k12 2 m0 ezr m9 yn h.q.hi F0 J5 un J6 m2 F9 m3 z
     ·rcases step53 e (0) with m9|m9
      ·rcases splitGap53 h.q.hp (by decide) (0) with u3|u3
       ·exact False.elim (FQ.f2 _k1 6 m3 u3 m9)
       ·exact _P fun z=>FQ.f13 _k12 3 m0 G1 J9 F0 J5 J8 un u3 m2 az F9 m9 ay z
      ·exact _P fun z=>FQ.f13 _k12 4 m0 ez m9 G1 erz F0 J5 J8 un m2 az F9 ay z
   ·rcases step53 r (0) with m2|m2
    ·rcases step53 k (-1) with m3|m3
     ·exact _P fun z=>FQ.f13 _k12 5 m0 ez G1 J2 F0 J5 J8 h.q.hr un J6 m3 m5 ay z
     ·exact _P fun z=>FQ.f13 _k12 6 m0 ezr m3 yn h.q.hi J2 F0 J5 un J6 F9 m2 z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m3|m3
     ·exact _P fun z=>FQ.f13 _k12 7 m0 ezr m2 G1 erz J2 F0 J5 un m3 F9 m5 ay z
     ·rcases step53 e (0) with m9|m9
      ·rcases splitGap53 h.q.hp (by decide) (0) with u3|u3
       ·exact False.elim (FQ.f2 _k1 6 m2 u3 m9)
       ·exact _P fun z=>FQ.f13 _k12 8 m0 G1 J9 J2 F0 J5 J8 un u3 F9 m5 m9 ay z
      ·exact _P fun z=>FQ.f13 _k12 9 m0 ez m9 G1 erz J2 F0 J5 J8 un F9 m5 ay z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 10 m0 ez G1 m5 u2 J2 F0 J5 J8 un F9 m2 ay z
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
      ·exact _P fun z=>FQ.f13 _k12 11 m0 m2 h.q.hi J2 F0 J5 un az m9 F9 m3 J7 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 m0 ez m2 G1 J2 F0 J5 un m9 F9 m3 J7 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      exact _P fun z=>FQ.f13 _k12 13 m3 ve J9 yn J2 F0 J5 un vr kz F9 vw z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 10 m0 ez G1 m5 u2 J2 F0 J5 J8 un F9 m2 ay z
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
      ·exact _P fun z=>FQ.f13 _k12 14 m0 ez m2 erz J2 F0 J5 un az m9 F9 m3 ay z
      ·exact _P fun z=>FQ.f13 _k12 15 m0 ez m2 G1 erz J2 F0 J5 un m9 F9 m3 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      exact _P fun z=>FQ.f13 _k12 13 m3 ve J9 yn J2 F0 J5 un vr kz F9 vw z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 10 m0 ez G1 m5 u2 J2 F0 J5 J8 un F9 m2 ay z
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
      ·exact _P fun z=>FQ.f13 _k12 11 m0 m2 h.q.hi J2 F0 J5 un az m9 F9 m3 J7 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 m0 ez m2 G1 J2 F0 J5 un m9 F9 m3 J7 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      exact _P fun z=>FQ.f13 _k12 13 m3 ve J9 yn J2 F0 J5 un vr kz F9 vw z
   ·rcases step53 k (0) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 10 m0 ez G1 m5 u2 J2 F0 J5 J8 un F9 m2 ay z
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m9|m9
      ·exact _P fun z=>FQ.f13 _k12 16 m0 ez m2 m5 J2 F0 un u1 m9 F9 m3 J7 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 m0 ez m2 G1 J2 F0 J5 un m9 F9 m3 J7 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m3
      exact _P fun z=>FQ.f13 _k12 17 m3 ve u9 m5 J9 yn J2 F0 un vr kz u1 F9 z
   ·rcases step53 a (2) with m2|m2
    ·exact _P fun z=>FQ.f13 _k12 18 m0 ez G1 m5 J9 u2 J2 F0 un u1 F9 ay m2 z
    ·rcases step53 k (0) with m3|m3
     ·exact _P fun z=>FQ.f13 _k12 19 m0 ez m2 G1 m5 J2 F0 J5 J8 un F9 m3 ay z
     ·exact _P fun z=>FQ.f13 _k12 20 m0 ez m3 m2 G1 m5 J2 F0 J5 un u1 F9 ay z
  ·exact _P fun z=>FQ.f13 _k12 21 h.pay.floor G1 J9 erz J2 F0 J8 un J6 m0 az F9 ay z
  ·exact _P fun z=>FQ.f13 _k12 22 ez G1 kwz yn J2 F0 J5 J8 un m0 F9 J7 z
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>FQ.f14 _k13 0 h.so ie ue yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hr un hg h.bi hw z
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have J2:=h.pay.pole.1;have J4:=h.pay.floor;have J5:=h.pay.pos;have J6:=h.q.he.1;have J7:=h.q.he.2;have J8:=h.q.hv.1;have J9:=h.q.hv.2;have F0:=h.q.hc;have F2:=h.q.hi;have F4:=h.q.ha;have F9:=h.bi;have G1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with m0|m0
  ·rcases step53 k (42) with m1|m1
   ·rcases splitMultiple53 hb0 (by decide) (2) with m2|m2
    ·exact False.elim (FQ.f9 _k8 2 high.eq G1 J9 h.b0 J8 F4 hg m2 m0 J7)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 10 lm J9 J8 F4 high.w5 m2 m0 m1 J7)
   ·rcases step53 r (42) with m2|m2
    ·exact False.elim (FQ.f6 _k5 4 lm J9 ie J8 F4 hg m2)
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases h.bucket hg with m9|⟨m9,k4⟩|⟨m9,k4⟩|⟨m9,k4⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨u3,k8⟩|u3|⟨u3,k8,n3,p5⟩|⟨u3,k8,n3,p5⟩
       ·rcases h.cash67 with u4|⟨u4,p1⟩
        ·exact False.elim (FQ.f1 _k0 0 u3 u4)
        ·rcases splitGap53 h.modT (by decide) (1) with u5|u5
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f6 _k5 5 high.eq m1 F4 hg k2 m0 J7)
          ·exact _P fun z=>FQ.f14 _k13 1 m9 high.eq lm m2 J9 F0 un k2 p1 u5 m0 F9 m3 ay z
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f6 _k5 5 high.eq m1 F4 hg k2 m0 J7)
          ·rcases step53 T (99) with k0|k0
           ·rcases step53 p (15) with u7|u7
            ·exact False.elim (FQ.f11 _k10 11 m9 high.eq lm m2 ie J8 un k2 p1 m0 k0 u7)
            ·rcases step53 k (52) with k5|k5
             ·exact False.elim (FQ.f8 _k7 5 high.eq m9 lm J9 ie J8 k2 k5)
             ·exact _P fun z=>FQ.f14 _k13 2 m9 high.eq lm J4 m2 k5 F0 un p1 m0 F9 k0 m3 ay z
           ·rcases step53 k (52) with u7|u7
            ·exact False.elim (FQ.f8 _k7 5 high.eq m9 lm J9 ie J8 k2 u7)
            ·rcases splitGap53 h.modT (by decide) (25) with k5|k5
             ·exact _P fun z=>FQ.f14 _k13 3 m9 high.eq lm J4 m2 u7 F0 un p1 k5 m0 F9 m3 ay z
             ·exact _P fun z=>FQ.f14 _k13 4 m9 high.eq lm J4 m2 u7 J9 F0 un k5 m0 F9 m3 ay z
       ·rcases h.mains60 high.toHigh53 with ⟨u4,p1⟩|⟨u4,p1,n6,n4⟩|⟨u4,p1,n6,n4⟩|⟨u4,p1,n6,n4,n8⟩|⟨u4,p1,n6,n4,n8⟩
        ·rcases h.cash67 with u5|⟨u5,n9⟩
         ·exact False.elim (FQ.f1 _k0 0 u4 u5)
         ·rcases step53 T (3) with k2|k2
          ·rcases step53 b (0) with k0|k0
           ·rcases splitGap53 h.modT (by decide) (0) with u7|u7
            ·exact False.elim (FQ.f4 _k3 1 av J8 u4 u7 u3)
            ·exact False.elim (FQ.f2 _k1 7 un u7 k2)
           ·rcases splitMultiple53 hb0 (by decide) (2) with u7|u7
            ·exact False.elim (FQ.f6 _k5 5 high.eq m1 F4 hg u7 m0 J7)
            ·exact _P fun z=>FQ.f14 _k13 5 m9 high.eq k0 m2 yn F0 un u7 n9 m0 F9 k2 m3 u3 z
          ·rcases splitMultiple53 hb0 (by decide) (2) with k0|k0
           ·exact False.elim (FQ.f6 _k5 5 high.eq m1 F4 hg k0 m0 J7)
           ·exact _P fun z=>FQ.f14 _k13 6 m9 high.eq J4 m2 J9 yn F0 un k0 n9 m0 F9 m3 u3 z
        ·rcases splitMultiple53 hb0 (by decide) (2) with u5|u5
         ·exact False.elim (FQ.f6 _k5 5 high.eq m1 F4 hg u5 m0 J7)
         ·exact _P fun z=>FQ.f14 _k13 7 m9 high.eq m2 J9 yn J2 F0 un u5 n4 m0 F9 m3 u3 z
        ·rcases step53 b (0) with u5|u5
         ·rcases splitMultiple53 hb0 (by decide) (2) with k2|k2
          ·exact False.elim (FQ.f8 _k7 6 high.eq m1 F2 hg k2 n6 m3 J7 u3)
          ·exact _P fun z=>FQ.f14 _k13 8 m9 high.eq lm m2 yn F2 J2 F0 un k2 n4 m0 u5 m3 z
         ·exact False.elim (FQ.f4 _k3 0 u5 p1 F9 m3 J7)
        ·exact False.elim (FQ.f5 _k4 1 high.eq m9 m2 p1 m0 u3)
        ·exact False.elim (FQ.f5 _k4 1 high.eq m9 m2 p1 m0 u3)
       ·exact False.elim (FQ.f7 _k6 1 high.eq J9 J8 k8 hg n3 m0 J7)
       ·exact False.elim (FQ.f6 _k5 6 lm J9 J8 k8 hg m0 J7)
      ·exact False.elim (FQ.f6 _k5 7 m9 lm J9 J8 F4 m0 J7)
      ·exact False.elim (FQ.f6 _k5 8 m9 lm J9 J8 F4 m0 J7)
      ·exact False.elim (FQ.f6 _k5 9 lm J9 J8 F4 m9 m0 J7)
     ·exact False.elim (FQ.f7 _k6 2 m3 high.eq u9 J9 hg m0 J7 high.w2)
  ·rcases h.bucket hg with m1|⟨m1,m5⟩|⟨m1,m5⟩|⟨m1,m5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with m2|m2
    ·rcases splitGap53 h.q.hp (by decide) (25) with m3|m3
     ·exact _P fun z=>FQ.f14 _k13 9 high.eq ie la yn J2 F0 J5 J8 un F4 hg m2 m3 F9 z
     ·rcases h.highCash64 high.toHigh53 with ⟨m9,k4⟩|m9|⟨m9,k4,p4,p3⟩|⟨m9,k4,p4,p3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with u3|u3
       ·exact _P fun z=>FQ.f14 _k13 10 high.eq G1 ie av F0 J5 J8 J6 m9 hg m2 u3 F9 ay z
       ·rcases step53 k (38) with u4|u4
        ·exact _P fun z=>FQ.f14 _k13 11 G1 ie yn F0 J5 J8 un J6 hg m3 u3 F9 u4 z
        ·rcases h.vCases with u5|⟨u5,n9,Q0,Q6,Q2,J1⟩
         ·exact _P fun z=>FQ.f14 _k13 12 m1 high.eq u4 G1 F2 F0 J5 un J6 m2 u3 F9 u5 ay z
         ·exact False.elim (FQ.f1 _k0 0 m9 Q2)
      ·rcases step53 k (38) with u3|u3
       ·exact _P fun z=>FQ.f14 _k13 13 G1 ie yn F0 J5 J8 un J6 hg m3 ut F9 u3 z
       ·exact _P fun z=>FQ.f14 _k13 14 m1 high.eq u3 ie yn F2 J2 F0 J5 un m3 m2 F9 m9 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u3|u3
       ·exact False.elim (FQ.f2 _k1 8 k4 u3 ay)
       ·rcases step53 r (52) with u4|u4
        ·exact False.elim (FQ.f9 _k8 3 high.eq G1 ie h.b0 J8 k4 hg m3 m2 u4)
        ·rcases splitGap53 h.q.hp (by decide) (26) with u5|u5
         ·exact _P fun z=>FQ.f14 _k13 15 m1 high.eq u4 G1 J9 J2 F0 J5 J8 un m2 u5 F9 ay z
         ·exact _P fun z=>FQ.f14 _k13 16 m1 high.eq G1 ie J2 F0 J5 J8 un J6 u5 m2 F9 ay z
      ·exact _P fun z=>FQ.f14 _k13 17 high.eq J4 G1 J9 J2 F0 J8 un hg m2 p4 F9 J7 ay z
    ·rcases h.vCases with m3|⟨m3,u9,k3,k9,n1,p9⟩
     ·rcases h.mains60 high.toHigh53 with ⟨m9,k4⟩|⟨m9,k4,p4,p3⟩|⟨m9,k4,p4,p3⟩|⟨m9,k4,p4,p3,Q3⟩|⟨m9,k4,p4,p3,Q3⟩
      ·rcases h.cash67 with u3|⟨u3,k8⟩
       ·exact False.elim (FQ.f1 _k0 0 m9 u3)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u4|u4
        ·rcases step53 k (53) with u5|u5
         ·exact False.elim (FQ.f9 _k8 4 high.eq m1 lm ie J8 m0 m2 u4 u5 ay)
         ·exact _P fun z=>FQ.f14 _k13 18 m1 high.eq lm J4 u5 ie F0 un J6 k8 u4 F9 m3 ay z
        ·rcases splitGap53 h.q.hp (by decide) (22) with u5|u5
         ·rcases splitGap53 h.modT (by decide) (22) with k2|k2
          ·rcases step53 r (44) with k0|k0
           ·exact False.elim (FQ.f7 _k6 3 lm ie J8 hg u4 m0 ya k0)
           ·exact _P fun z=>FQ.f14 _k13 19 m1 high.eq k0 ie F0 un high.w5 m2 k8 k2 u5 F9 m3 ay z
          ·rcases step53 p (23) with k0|k0
           ·rcases step53 a (4) with u7|u7
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 12 high.eq m1 J4 J9 ie J8 m0 m2 u7 k0)
            ·rcases step53 p (13) with k5|k5
             ·rcases step53 T (96) with k6|k6
              ·exact False.elim (FQ.f11 _k10 13 m1 high.eq J4 ie J8 un m0 high.w5 m2 k8 k6 k5)
              ·rcases splitGap53 h.modT (by decide) (24) with p0|p0
               ·exact False.elim (FQ.f11 _k10 14 m1 high.eq J4 u7 k6 ie J8 high.w5 m2 k8 p0 k5)
               ·rcases step53 k (52) with n2|n2
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 15 m1 J9 ie J8 m0 high.w5 m2 n2)
                ·rcases step53 w (88) with p6|p6
                 ·exact _P fun z=>FQ.f14 _k13 20 high.eq J4 u7 n2 ie F0 un hg u4 p0 F9 k5 m3 p6 z
                 ·exact False.elim (FQ.f6 _k5 10 m1 p6 J9 J8 high.w5 u5 J7)
             ·rcases step53 T (95) with k6|k6
              ·rcases splitGap53 h.modT (by decide) (23) with p0|p0
               ·exact False.elim (FQ.f11 _k10 16 m1 high.eq u7 ie J8 un high.w5 m2 k8 u5 p0 k0)
               ·exact False.elim (FQ.f2 _k1 9 un p0 k6)
              ·rcases step53 k (52) with p0|p0
               ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 15 m1 J9 ie J8 m0 high.w5 m2 p0)
               ·rcases splitGap53 h.modT (by decide) (24) with n2|n2
                ·rcases step53 r (44) with p6|p6
                 ·exact False.elim (FQ.f6 _k5 11 lm u7 ie J8 hg m0 p6)
                 ·rcases step53 p (17) with n0|n0
                  ·exact False.elim (FQ.f11 (x10:=0) _k10 17 high.eq m1 J4 p6 p0 un high.w5 k8 u5 n2 n0)
                  ·rcases step53 b (0) with n5|n5
                   ·exact _P fun z=>FQ.f14 _k13 21 high.eq J4 u7 p6 p0 k6 F0 un hg u4 high.w5 u5 n5 m3 z
                   ·rcases step53 w (88) with Q5|Q5
                    ·exact False.elim (FQ.f11 (x10:=0) _k10 18 n5 u7 p6 p0 un k8 u5 n2 F9 Q5 k0)
                    ·exact False.elim (FQ.f6 _k5 10 m1 Q5 J9 J8 high.w5 u5 J7)
                ·rcases step53 p (15) with p6|p6
                 ·rcases step53 w (88) with n0|n0
                  ·exact _P fun z=>FQ.f14 _k13 22 high.eq J4 k5 u7 p0 F0 un hg u4 n2 u5 F9 m3 n0 z
                  ·exact False.elim (FQ.f6 _k5 10 m1 n0 J9 J8 high.w5 u5 J7)
                 ·rcases step53 r (44) with n0|n0
                  ·exact False.elim (FQ.f6 _k5 11 lm u7 ie J8 hg m0 n0)
                  ·rcases step53 w (88) with n5|n5
                   ·exact _P fun z=>FQ.f14 _k13 23 J4 p6 u7 n0 p0 F0 un hg u4 n2 u5 F9 m3 n5 z
                   ·exact False.elim (FQ.f6 _k5 10 m1 n5 J9 J8 high.w5 u5 J7)
           ·rcases step53 r (44) with u7|u7
            ·exact False.elim (FQ.f7 _k6 3 lm ie J8 hg u4 m0 ya u7)
            ·rcases splitGap53 h.modT (by decide) (23) with k5|k5
             ·rcases step53 k (52) with k6|k6
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 19 m1 u7 J9 ie J8 high.w5 m2 k6)
              ·exact _P fun z=>FQ.f14 _k14 0 m1 high.eq u7 k6 F0 un u4 high.w5 m2 k8 k5 u5 F9 m3 z
             ·rcases step53 k (52) with k6|k6
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 19 m1 u7 J9 ie J8 high.w5 m2 k6)
              ·exact _P fun z=>FQ.f14 _k14 1 m1 high.eq k0 u7 k6 J9 F0 un k5 high.w5 u5 F9 m3 ay z
         ·rcases step53 p (47) with k2|k2
          ·rcases step53 a (6) with k0|k0
           ·exact _P fun z=>FQ.f14 _k14 2 m1 high.eq J4 ie F0 J8 un u5 m2 k8 F9 k2 ay k0 z
           ·rcases step53 T (83) with u7|u7
            ·exact False.elim (FQ.f11 _k10 20 m1 high.eq J4 k0 ie J8 un high.w5 m2 k8 u7 k2)
            ·rcases step53 p (45) with k5|k5
             ·rcases step53 k (53) with k6|k6
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 m1 J9 ie J8 u5 high.w5 m2 k6)
              ·exact _P fun z=>FQ.f14 _k14 3 m1 high.eq J4 k6 ie F0 un high.w5 m2 k8 F9 k5 m3 ay z
             ·rcases step53 k (53) with k6|k6
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 m1 J9 ie J8 u5 high.w5 m2 k6)
              ·exact _P fun z=>FQ.f14 _k14 4 m1 high.eq J4 k6 u7 ie F0 un high.w5 k8 F9 k2 m3 ay z
          ·rcases step53 k (53) with k0|k0
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 m1 J9 ie J8 u5 high.w5 m2 k0)
           ·exact _P fun z=>FQ.f14 _k14 5 m1 high.eq J4 k0 ie F0 un J6 u5 high.w5 k8 F9 m3 ay z
      ·exact _P fun z=>FQ.f14 _k14 6 m1 high.eq ie k4 J2 F0 un J6 m0 m2 p3 F9 m3 ay z
      ·rcases h.highCash64 high.toHigh53 with ⟨u3,k8⟩|u3|⟨u3,k8,n3,p5⟩|⟨u3,k8,n3,p5⟩
       ·exact False.elim (FQ.f1 _k0 0 u3 m9)
       ·exact False.elim (FQ.f7 _k6 4 high.eq m1 F2 k4 m0 p4 m3 u3)
       ·exact _P fun z=>FQ.f14 _k14 7 m1 high.eq F2 J2 F0 un k4 m0 m2 n3 p5 F9 m3 ay z
       ·rcases step53 b (0) with u4|u4
        ·rcases step53 a (18) with u5|u5
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with k2|k2
          ·rcases splitGap53 h.q.hp (by decide) (25) with k0|k0
           ·rcases step53 a (14) with u7|u7
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with k5|k5
             ·rcases splitGap53 h.q.hp (by decide) (24) with k6|k6
              ·rcases step53 k (54) with p0|p0
               ·exact _P fun z=>FQ.f14 _k14 8 m1 high.eq F2 J2 F0 un k4 high.w5 m2 p5 u4 m3 p0 ay z
               ·exact _P fun z=>FQ.f14 _k14 9 m1 high.eq p0 F2 J2 F0 un k4 high.w5 p5 k6 u4 m3 ay z
              ·exact _P fun z=>FQ.f14 _k14 10 m1 high.eq F2 J2 F0 un k4 k6 m2 p5 k5 u4 m3 ay z
             ·rcases step53 r (50) with k6|k6
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 22 high.eq k4 hg k5 high.w5 ya m3 k6 J7)
              ·exact _P fun z=>FQ.f14 _k14 11 m1 high.eq k6 F2 J2 F0 un k5 m2 p5 k0 u4 m3 u7 z
            ·rcases step53 k (54) with k5|k5
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 23 high.eq m1 u7 k4 high.w5 m2 m3 k5 J7)
             ·rcases step53 p (74) with k6|k6
              ·exact _P fun z=>FQ.f14 _k14 12 m1 high.eq k5 J2 F0 un high.w5 p5 k0 u4 k6 m3 J7 ay z
              ·exact _P fun z=>FQ.f14 _k14 13 high.eq u7 k5 k6 F2 J2 F0 un hg high.w5 k0 u4 m3 ay z
           ·exact _P fun z=>FQ.f14 _k14 14 m1 high.eq F2 J2 F0 un k4 k0 m2 p5 k2 u4 m3 ay z
          ·rcases step53 w (93) with k0|k0
           ·exact _P fun z=>FQ.f14 _k14 15 high.eq F2 J2 F0 un k4 hg k2 m2 p5 ya u4 m3 k0 z
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k11 0 high.eq m1 k0 k4 high.w5 m3 J7 u5)
         ·rcases step53 p (52) with k2|k2
          ·rcases step53 e (0) with k0|k0
           ·exact False.elim (FQ.f3 _k2 3 F2 k4 m3 k0)
           ·rcases step53 i (0) with u7|u7
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k11 1 high.eq m1 J4 k0 u5 high.w5 m2 u7 k2)
            ·exact False.elim (FQ.f3 _k2 4 u7 k4 m3 J7)
          ·rcases step53 e (0) with k0|k0
           ·exact False.elim (FQ.f3 _k2 3 F2 k4 m3 k0)
           ·rcases step53 k (55) with u7|u7
            ·exact _P fun z=>FQ.f14 _k14 16 m1 high.eq k0 u5 k2 J2 F0 un high.w5 m2 u4 m3 u7 ay z
            ·exact _P fun z=>FQ.f14 _k14 17 m1 high.eq J4 k0 u5 u7 F2 J2 F0 un high.w5 u4 m3 ay z
        ·exact False.elim (FQ.f4 _k3 0 u4 k4 F9 m3 J7)
      ·exact _P fun z=>FQ.f14 _k14 18 m1 high.eq lm ie J2 F0 J8 un J6 high.w5 m2 p3 F9 ay z
      ·exact _P fun z=>FQ.f14 _k14 18 m1 high.eq lm ie J2 F0 J8 un J6 high.w5 m2 p3 F9 ay z
     ·exact _P fun z=>FQ.f14 _k14 19 m1 m3 high.eq u9 J4 ie yn F2 J2 F0 un m0 m2 F9 z
   ·exact _P fun z=>FQ.f14 _k14 20 m5 m1 high.eq lm G1 ie yn J2 J5 J8 un J6 F9 high.w2 z
   ·exact _P fun z=>FQ.f14 _k14 21 m1 high.eq lm G1 ie yn J2 J5 J8 un J6 m5 F9 high.w2 z
   ·exact _P fun z=>FQ.f14 _k14 22 high.eq lm G1 ie yn J2 J5 J8 un J6 m5 cm F9 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

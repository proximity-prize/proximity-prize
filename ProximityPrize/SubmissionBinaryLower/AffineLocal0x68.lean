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
namespace _F4_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def zM:=m 4 (a (s v3 v4) v7)
def zN:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def zO:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def zP:=s (m 8 v3) (m 4 v7)
def zQ:=s (s (s (m 5 (a (a zP v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def zR:=s (s (s (m 5 (a (a zP v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def zS:=m 4 (a (s v0 v1) v2)
def zT:=a (a (a (a (a (a (a (m 1644287223 (s v0 v1)) (m 1205619114 v1)) (m (-1731864888) v2)) (m 341603337 v3)) (m 1030828795 (s v4 v5))) (m (-1372416132) v6)) (m (-255178212) (s v7 v5))) (m 29879241 v8)
def zU:=a (a (a (a (a (a (a (m 1630797852 (s v0 v1)) (m 1210117959 v1)) (m (-1736120961) v2)) (m 522369374 v3)) (m 853565044 (s v4 v5))) (m (-1375918417) v6)) (m (-53045125) (s v7 v5))) (m 252859175 v8)
def zV:=a (a (a (a (a (a (a (m 1688995814 (s v0 v1)) (m 1190708336 v1)) (m (-1717758743) v2)) (m 538204924 v3)) (m 822619383 (s v4 v5))) (m (-1360808307) v6)) (m (-71309976) (s v7 v5))) (m 273585126 v8)
def zW:=m 2 (k 512)
def zX:=a (a (s (m 2 v4) v7) z1) v6
def zY:=m 4 (a (s v3 v4) v6)
def zZ:=s z1 v6
def A0:=s v10 (m 2 v5)
def A1:=m 4 (a (s v3 v4) v5)
def A2:=m 2 (k 64)
def A3:=m 2 (k 256)
def A4:=s (a (m 3 v6) v2) (m 2 v0)
def A5:=a (a zN (k 21)) (m 15 v15)
def A6:=a (a zN (k 31)) (m 15 v15)
def A7:=m 20 (s (a (a (m 2 zZ) v4) z1) (m 2 v7))
def A8:=m 4 v11
def A9:=a (a zO (k 21)) (m 15 v16)
def Aa:=a (a zO (k 31)) (m 15 v16)
def Ab:=m 20 (s (a (m 3 zZ) v2) (m 2 v0))
def Ac:=s v4 v6
def Ad:=m 3 (k 512)
def Ae:=m 3 (k 256)
def Af:=m 5 (a (a zP v16) v6)
def Ag:=m 5 (a (a zP v17) v6)
def Ah:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 zZ)) (m 3 v6)) v0) (k 8))
def Ai:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 zZ)) (m 7 v6)) (k 16))
def Aj:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 zZ)) (m 3 v6)) v0) (k 8))
def Ak:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 zZ)) (m 7 v6)) (k 16))
def Al:=m 3 (k 64)
def Am:=m 2 v11
def An:=s (s zP (k 34)) (m 31 v0)
def Ao:=m (-4) (k 512)
def Ap:=m (-2) (k 256)
def Aq:=m (-4) (k 64)
def Ar:=m 4 (a (s v2 v3) v5)
def As:=s A8 (m 2 (a v4 v0))
def At:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 zZ)) v6) z1)
def Au:=s (s (s (a Ag (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def Av:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 zZ)) v6) z1)
def Aw:=s (s (s (a Af (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def Ax:=a (s (m 4 v2) (m 3 v0)) v1
def Ay:=s (m 2 v3) v7
def Az:=m (-6) (k 512)
def AA:=m (-2) (k 512)
def AB:=m (-3) (k 512)
def AC:=m (-3) (k 256)
def AD:=m (-6) (k 256)
def AE:=m 20 (s (a (a v15 (m 3 zZ)) v6) (m 4 v7))
def AF:=k (-512)
def AG:=m (-6) (k 64)
def AH:=m (-2) (k 64)
def AI:=m (-3) (k 64)
def AJ:=m 10 v5
def AK:=a z0 z1
def AL:=k (-64)
def hm:=E (a (s v3 v4) v7) z0
def y:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def t:=L Ax Ay
def o:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cC:=L (a v6 v5) (a v4 v0)
def i:=L z0 v0
def q:=L z0 v10
def h:=L z0 v11
def d:=L z0 v12
def b6:=L z0 v13
def cY:=L z0 v14
def jR:=L z0 v15
def I:=L z0 v5
def c:=L z0 v8
def j:=L z0 v9
def b:=L v1 v0
def B:=T (a (a (a (a (a (a (a zU (m 27952005 v9)) (m 41613811 v10)) (m 3351647455 v11)) (m 55887390 v12)) (m 50379639 v13)) (m 4420427 v14)) (m 23304822 v15)) z0
def cm:=L (k 512) v11
def cj:=L Az v15
def wq:=E zY (k 512)
def gW:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def er:=L Ax (s (m 2 v3) v6)
def r:=L (a v0 v2) z1
def bh:=L z0 v1
def f:=L z0 v2
def gY:=L (s (m 2 v6) (m 2 v0)) v7
def gZ:=L v6 (a v4 v0)
def ta:=L (k 2) v0
def g7:=L v0 z0
def bd:=E zM (k 512)
def cn:=L (a (a An v16) v6) v9
def D:=L AF v12
def cG:=L z0 v16
def w:=L z0 v4
def x:=L z0 v6
def V:=L AA v13
def bm:=L Ao v14
def b5:=L Ao v15
def ch:=L (s (a (a (s Af (m 4 v10)) AJ) (m 48 v0)) (k 28)) v9
def xB:=L A0 (m 4 (k 258))
def z:=L (a (a v6 v0) v2) z1
def xQ:=L (m 4 (a (k 258) z1)) A0
def lf:=L (s (m 2 v7) (m 2 v0)) v16
def du:=L v7 (a v4 v0)
def bA:=L (a v2 (m 3 v5)) v16
def dU:=L (s (a (s Af (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bo:=L v16 (a (a (m 2 v4) v0) z1)
def h6:=L v3 (s v16 (m 2 v7))
def g:=L v6 z1
def yx:=L (a (s v2 (m 2 v1)) z1) v0
def yB:=L v0 (s v2 (m 2 v1))
def dl:=L (a v4 (m 2 v7)) (m 2 v16)
def e:=L (m 2 v5) v10
def iG:=L (s zQ (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def l:=L v10 z0
def cu:=L v16 z1
def ls:=L z0 (a A9 Ab)
def fv:=L z0 (a A9 A7)
def bM:=L v6 v4
def eu:=L z0 (a A9 At)
def fx:=L z0 (a (m 6 A9) Ah)
def lw:=L z0 (a (m 12 A9) Ai)
def hC:=L z0 (a Aa Ab)
def dv:=L (s zQ (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def hD:=L z0 (a Aa A7)
def cS:=L v6 z0
def hE:=L z0 (a Aa At)
def hF:=L z0 (a (m 6 Aa) Ah)
def hG:=L z0 (a (m 12 Aa) Ai)
def tT:=L v16 (m 2 v4)
def iM:=L (s zQ (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cT:=L (s zQ (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cU:=L (s zQ (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def zI:=E zY zW
def fy:=E zM zW
def gh:=L (m (-8) (k 512)) v14
def zJ:=L Ad zY
def gi:=L (m (-12) (k 512)) v14
def fz:=L Ad zM
def tU:=L (a (a v4 v0) v1) z1
def tV:=L z0 (a (a v2 v5) v0)
def zK:=L Ar AF
def zL:=L (s v3 v4) (m 2 (k 63))
def rz:=E zM AF
def bw:=L AF v13
def iN:=L (m 2 (a (k 63) z1)) Ac
def bW:=L (m 3 zM) v14
def tW:=L (s v16 v17) (m 2 z0)
def tX:=L v16 (a z1 (s v16 v17))
def U:=L v2 z0
def hH:=L v7 z0
def hI:=L AK v7
def eX:=L zM AF
def gj:=L (a (s v16 (m 2 v7)) z1) v3
def hJ:=L (k 2) v10
def bq:=L v5 z0
def iO:=L z1 v5
def iP:=L (k 3) v16
def tY:=L v10 (k 10)
def d6:=L v5 (a v3 v0)
def tZ:=L (a (k 10) z1) v1
def w0:=L (s v1 (m 2 v0)) (m 4 (k 2))
def w1:=L v0 z1
def w2:=L (m 4 (a (k 2) z1)) A0
def dh:=L v5 z1
def d2:=E v2 z1
def il:=E v6 z0
def e0:=L z0 v7
def rQ:=L (k 4) Ay
def fk:=L (m 2 v2) (a v3 v0)
def rR:=L v2 (a v3 v7)
def b2:=L (a v2 v5) z1
def en:=L z0 (a (a v3 v7) v0)
def w3:=L (a Az (m 0 zM)) v15
def w4:=L zM AA
def jS:=L (a (m (-12) (k 512)) (m 3 zM)) v15
def rS:=L (a Az (m 0 zM)) v16
def bK:=L AA v14
def w5:=L (n v0) v3
def cN:=L (s Am v0) v4
def di:=L (s v11 (k 512)) v8
def J:=T (a (a (a (a (a (a (a (a (a zU (m 5000 v6)) (m 27952005 v9)) (m 41613811 v10)) (m (-764038654) v11)) (m 3351647455 v12)) (m 55887390 v13)) (m 50379639 v14)) (m 4420427 v15)) (m 23304822 v16)) z0
def qS:=L z0 zM
def bY:=L Az v16
def dQ:=L (a Am v17) (a v7 v4)
def b4:=L (a v2 (m 3 v5)) v17
def bI:=L z0 v17
def hn:=L zM z0
def dR:=L (m (-12) (k 512)) v15
def w6:=E v0 (k 512)
def w7:=L zW v0
def d3:=E v8 v11
def g3:=L zW v11
def eK:=E v11 Ad
def cO:=L Am (m 3 v8)
def qT:=L (m 4 (k 512)) v11
def jT:=L (m 4 (k 512)) v8
def w8:=L zW zS
def w9:=L zS (k 512)
def jU:=L (a (k 512) v6) v4
def wa:=L zW zM
def rT:=L (s (m 3 zM) (m 15 (k 512))) v15
def eo:=L v11 v4
def wb:=E zS zW
def wc:=L Ad zS
def dA:=L (a (a An v17) v6) v9
def fl:=L v7 v4
def wd:=L (m 5 (k 512)) zM
def im:=L (m 7 (k 512)) zM
def bf:=E v3 (s v4 v7)
def jV:=L AF v14
def io:=L AA v16
def rU:=L (m (-5) (k 512)) v15
def dj:=L (m 4 (s (s (a v17 Am) v7) v4)) v18
def wf:=L v18 (k 512)
def ba:=L (a v0 v2) v6
def ds:=L As v17
def wg:=L v17 (k 512)
def qU:=L (k 512) v0
def fm:=L (m 4 v0) v1
def wh:=L v1 (k 512)
def qV:=L (m 0 (k 512)) v16
def fo:=L zW v13
def rV:=L zW v15
def wi:=L v18 zW
def wj:=L v17 zW
def wk:=L v1 zW
def gR:=L (k 512) v14
def g4:=L Ad v16
def dt:=L (m 9 (k 512)) v15
def wl:=L v18 Ad
def bZ:=E v11 (k 512)
def qW:=L Ac (m 2 (k 127))
def ho:=L v17 (s A8 (k 512))
def eL:=L (s (a (a (s Ag (m 4 v10)) AJ) (m 48 v0)) (k 28)) v9
def dB:=L As v18
def wm:=L v10 (k 2)
def jW:=L v18 (s A8 (k 512))
def rW:=L v7 (k 170)
def rX:=L (a (k 170) z1) v7
def wn:=L (a (k 2) z1) v10
def wo:=L (m 2 (a (k 127) z1)) Ac
def wp:=L v1 Ad
def g5:=L (m 15 (k 512)) v16
def ip:=L (s v18 (k 512)) v13
def iq:=L (s v18 zW) v14
def gS:=L Ad v14
def gT:=L (m 4 (k 512)) v13
def cI:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hp:=L AK v0
def rY:=L (k 3) v17
def wr:=L (s v0 v1) (m 2 z0)
def ws:=L v1 z1
def qX:=L (m 2 AK) Ac
def rZ:=L (a AB (m 3 v19)) v15
def gU:=L (a Ao (m 2 v18)) v16
def t0:=L (m 4 (s (s (a v17 Am) v7) v4)) v19
def ir:=L As v19
def wt:=L (s v19 zW) v14
def gV:=L (a AB (m 3 v18)) v15
def t1:=L (a Ao (m 2 v19)) v16
def wu:=L v19 (s A8 (k 512))
def it:=L (a Ao (m 2 v17)) v16
def wv:=L (s v17 (k 512)) v13
def eM:=L (s v17 zW) v14
def ww:=L A8 v19
def eN:=L (m 2 v2) v4
def dS:=L A8 v13
def ep:=L A8 v17
def iu:=L (a AB (m 3 v17)) v15
def hq:=L A8 v18
def wx:=L (k 3) v19
def wy:=L (s (a (a (s (m 5 (a (a zP v19) v6)) (m 4 v10)) AJ) (m 48 v0)) (k 28)) v9
def wz:=E A1 (m 0 (k 512))
def fp:=E v5 (s (a (m 2 v6) v7) v4)
def eO:=L Ax (s (m 2 v3) v5)
def hr:=L (a v4 z1) v5
def t2:=L (k 512) v6
def wA:=E A1 (m 1 (k 512))
def bp:=E v7 (s (a Am v17) v4)
def qY:=L (a v4 z1) v7
def gX:=L (a v6 v1) (a (a (s (s (a Ay (m 3 v0)) (m 4 v2)) v1) v17) v0)
def wB:=L (m (-9) (k 512)) v15
def wC:=E zM Ad
def wD:=E zM (m 4 (k 512))
def jX:=L AB v15
def t3:=E zY (m 5 (k 512))
def jY:=E v6 (s (a (m 2 v7) v8) v4)
def t4:=L (k 512) v7
def wE:=L (s v4 v5) (m 2 (k 178))
def t5:=L (a v0 v2) v5
def wF:=L (m 2 (a (k 178) z1)) (s v4 v5)
def wG:=L v4 (k 358)
def qZ:=E zM (m 5 (k 512))
def wH:=L (a (k 358) z1) v4
def r0:=L (m 0 (k 512)) v15
def wI:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 512))
def t6:=E v3 (s (a (m 2 v4) v5) v1)
def r1:=E v5 z1
def t7:=L (k 4) (s (m 2 v0) v3)
def wJ:=L (k 512) v4
def wK:=L (s v1 v2) (m 2 (k 179))
def r2:=L v2 z1
def t8:=E v17 z1
def wL:=L (m 2 (a (k 179) z1)) Ac
def hs:=E zM (m 6 (k 512))
def cx:=G (m 2 (s (m 3 v4) Am)) (a (m 3 (s v17 v0)) v6)
def wM:=L A0 (m 4 (k 174))
def wN:=L (m 4 (a (k 174) z1)) A0
def bJ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def g6:=L A4 (s zX v17)
def eP:=L (s Au (m 20 (s zX v17))) (m 2 v9)
def wO:=L v9 (k 1653)
def wP:=L (a (k 1653) z1) v9
def t9:=L (k 2) A4
def ht:=L (s Au (m 20 A4)) (m 2 v9)
def wQ:=E v1 z1
def wR:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def hu:=L v3 z1
def wS:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def hv:=L (s zX v17) z0
def hw:=L (s (s (a Ag (m 35 v6)) (k 25)) (m 21 v0)) v9
def jZ:=L (m (-8) (k 512)) v15
def h0:=L (m 5 v7) (a (a (s (a A8 (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def l0:=L (m 8 (k 512)) zM
def wT:=E v11 zW
def r3:=L Ao v16
def M:=T (a (a (a (a (a (a zT (m 27888327 v9)) (m 41086914 v10)) (m 100 v11)) (m 55291951 v12)) (m 5504135 v13)) (m 47282147 v14)) z0
def ck:=L (k 256) v11
def d4:=L (m 0 (k 256)) v14
def wU:=E zY (k 256)
def b7:=E zM (k 256)
def l1:=L (a v2 (m 3 v5)) v15
def N:=L (k (-256)) v12
def bg:=L AC v14
def bk:=L (m (-4) (k 256)) v13
def fq:=L (s (a (a (s (m 5 (a (a zP v15) v6)) (m 4 v10)) AJ) (m 48 v0)) (k 28)) v9
def wV:=L A0 (m 4 (k 130))
def wW:=L v3 (k 63)
def iv:=L (a (a An v15) v6) v9
def wX:=L (a (k 63) z1) v3
def wY:=L (m 4 (a (k 130) z1)) A0
def es:=L (s (a (s (m 5 (a (a zP v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def l2:=L (s (m 2 v7) (m 2 v0)) v15
def cg:=L v15 (a (a (m 2 v4) v0) z1)
def l3:=L v3 (s v15 (m 2 v7))
def hx:=L (a v4 (m 2 v7)) (m 2 v15)
def l4:=L (s zR (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dC:=L v15 z1
def tb:=L z0 (a A5 Ab)
def l5:=L z0 (a A5 A7)
def h1:=L z0 (a A5 Av)
def l6:=L z0 (a (m 6 A5) Aj)
def tc:=L z0 (a (m 12 A5) Ak)
def r4:=L z0 (a A6 Ab)
def eQ:=L (s zR (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def r5:=L z0 (a A6 A7)
def r6:=L z0 (a A6 Av)
def r7:=L z0 (a (m 6 A6) Aj)
def r8:=L z0 (a (m 12 A6) Ak)
def wZ:=L z0 (a A5 AE)
def x0:=L v15 (m 2 v4)
def l7:=L (s zR (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def eR:=L (s zR (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def x1:=L z0 (a A6 AE)
def eS:=L (s zR (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def x2:=E zY A3
def fr:=E zM A3
def cP:=L AD v14
def g8:=L (m (-8) (k 256)) v13
def x3:=L Ae zY
def g9:=L (m (-12) (k 256)) v13
def fs:=L Ae zM
def x4:=L Ap v14
def r9:=L (m 3 zM) v13
def td:=L zM (k (-256))
def x5:=L (a AD (m 1 zM)) v14
def x6:=L zM Ap
def l8:=L (a (m (-12) (k 256)) (m 3 zM)) v14
def te:=L (a AD (m 1 zM)) v15
def bv:=L (k (-256)) v13
def dk:=L (s v11 (k 256)) v8
def A:=T (a (a (a (a (a (a (a (a zT (m 5000 v6)) (m 27888327 v9)) (m 41086914 v10)) (m (-554391906) v11)) (m 100 v12)) (m 55291951 v13)) (m 5504135 v14)) (m 47282147 v15)) z0
def cB:=L AD v15
def hy:=L (a Am v16) (a v7 v4)
def dT:=L (m (-12) (k 256)) v14
def x7:=E v0 (k 256)
def x8:=L A3 v0
def ga:=L A3 v11
def iw:=E v11 Ae
def ra:=L (m 4 (k 256)) v11
def rb:=L (m 4 (k 256)) v8
def x9:=L A3 zS
def xa:=L zS (k 256)
def l9:=L (a (k 256) v6) v4
def xb:=L A3 zM
def tf:=L (s (m 3 zM) (m 15 (k 256))) v14
def xc:=E zS A3
def xd:=L Ae zS
def cJ:=L (m (-4) (k 256)) v14
def xe:=L (m 5 (k 256)) zM
def ix:=L (m 7 (k 256)) zM
def iy:=L (m (-4) (k 256)) v15
def tg:=L (m (-5) (k 256)) v14
def gb:=L (m 4 (s (s (a v16 Am) v7) v4)) v17
def xf:=L v17 (k 256)
def iz:=L As v16
def xg:=L v16 (k 256)
def rc:=L (k 256) v0
def xh:=L v1 (k 256)
def et:=L (m 0 (k 256)) v15
def la:=L A3 v13
def th:=L A3 v14
def xi:=L v17 A3
def xj:=L v16 A3
def xk:=L v1 A3
def ft:=L (m 9 (k 256)) v14
def xl:=L v17 Ae
def bx:=E v11 (k 256)
def rd:=L v16 (s A8 (k 256))
def xm:=L v1 Ae
def h2:=L (m 6 (k 256)) v15
def iA:=L (s v17 (k 256)) v13
def hz:=L (m 4 (k 256)) v13
def ti:=L (a Ap (m 2 v17)) v15
def tj:=L (a AC (m 3 v18)) v14
def xn:=L (m 4 (s (s (a v16 Am) v7) v4)) v18
def xo:=L (s v18 (k 256)) v13
def tk:=L (a Ap (m 2 v18)) v15
def lb:=L (a AC (m 3 v17)) v14
def xp:=L v18 (s A8 (k 256))
def tl:=L (a Ap (m 2 v16)) v15
def xq:=L (s v16 (k 256)) v13
def xr:=L A8 v16
def xs:=E A1 (m 0 (k 256))
def lc:=L (k 256) v6
def xt:=E A1 (m 1 (k 256))
def bn:=E v7 (s (a Am v16) v4)
def gc:=L (a v6 v1) (a (a (s (s (a Ay (m 3 v0)) (m 4 v2)) v1) v16) v0)
def xu:=L (m (-9) (k 256)) v14
def tm:=E zY Ae
def tn:=L (k 256) v7
def xv:=L (s v4 v5) (m 2 (k 114))
def xw:=L (m 2 (a (k 114) z1)) (s v4 v5)
def xx:=L v4 (k 230)
def re:=E zM Ae
def xy:=L (a (k 230) z1) v4
def xz:=E (m 4 (a (s v0 v1) v3)) Ae
def rf:=L (k 256) v4
def xA:=L (s v1 v2) (m 2 (k 115))
def ld:=E v16 z1
def xC:=L (m 2 (a (k 115) z1)) Ac
def xD:=E zM (m 4 (k 256))
def e1:=L Ap v15
def rg:=E A1 (m 5 (k 256))
def tp:=L v4 (k 179)
def xE:=L v4 (k 178)
def h3:=E zM (m 5 (k 256))
def xF:=L (a (k 178) z1) v4
def xG:=L v7 (k 333)
def xH:=L (a (k 333) z1) v5
def tq:=L (a (k 179) z1) v4
def xI:=L (k 2) v16
def xJ:=L (s zX v16) A4
def xK:=E zS (m 5 (k 256))
def xL:=E v2 (s (a (m 2 v3) v4) v1)
def xM:=E v4 z1
def xN:=L (k 256) v3
def xO:=L (k 4) (s (m 2 v0) v2)
def xP:=L v1 (k 180)
def xR:=L (a (k 180) z1) v4
def rh:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def hA:=L (a v0 v1) z1
def xS:=L (s v2 v3) (m 2 (k 84))
def xT:=E (m 4 (a (s v1 v2) v4)) (m 6 (k 256))
def xU:=E v4 (s (a (m 2 v6) v7) v2)
def ri:=E v6 (k 256)
def xV:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v7 v0)) v3)
def xW:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def xX:=L z0 v3
def xY:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def xZ:=L v5 (k 286)
def cK:=E zM (m 6 (k 256))
def cQ:=G (m 2 (s (m 3 v4) Am)) (a (m 3 (s v16 v0)) v6)
def cR:=L AC v15
def eT:=L (m 2 (a (k 84) z1)) Ac
def lg:=L A0 (m 4 (k 88))
def e2:=L v1 z0
def y0:=E v10 (k 256)
def y1:=E v7 (s (a (m 2 v10) v11) v4)
def h4:=L AK v1
def y2:=L (s (a (a (s (m 5 (a (a zP v11) v6)) (m 4 v9)) AJ) (m 48 v0)) (k 28)) v8
def y3:=L (s v9 (m 2 v5)) (m 4 (k 88))
def y4:=L v11 z1
def y5:=L v8 (k 283)
def y6:=L (a z1 z1) v16
def tr:=E Ar (m 6 (k 256))
def rj:=E v5 (s (a (m 2 v6) v7) v3)
def rk:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def y7:=L (a v0 v1) v4
def y8:=L v2 (k 212)
def iB:=L (a (k 212) z1) v3
def y9:=L v9 (k 286)
def ya:=L A0 (m 4 (k 86))
def ts:=L v16 z0
def yb:=L v3 (k 213)
def tt:=L (a (k 213) z1) v3
def tu:=L AK v16
def yc:=L (a (k 286) z1) v9
def yd:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def ye:=L v1 (k 355)
def tv:=L (a (k 355) z1) v10
def yf:=L v9 (k 283)
def tw:=L (a (k 283) z1) v9
def yg:=L (k 3) v5
def yh:=L (s v2 v3) (m 2 (k 85))
def yi:=L (m 2 (a (k 85) z1)) Ac
def h5:=L (s Aw (m 20 (s zX v16))) (m 2 v9)
def tx:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def yj:=L v9 (k 798)
def yk:=L (a (k 798) z1) v9
def iC:=L A4 (s zX v16)
def ty:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def yl:=L v2 (k 213)
def lh:=L (s Aw (m 20 A4)) (m 2 v9)
def ym:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def yn:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def li:=L (s zX v16) z0
def lj:=L (s (s (a Af (m 35 v6)) (k 25)) (m 21 v0)) v9
def lk:=L (m (-8) (k 256)) v14
def ll:=L (m 8 (k 256)) zM
def h7:=E v11 A3
def yo:=L zM (m 9 (k 256))
def yp:=E zM (m 10 (k 256))
def iD:=L (m 11 (k 256)) zM
def yq:=L v9 (k 373)
def yr:=L (a (k 373) z1) v9
def ys:=L zM (m 15 (k 256))
def yt:=E zM (m 16 (k 256))
def yu:=L (m 17 (k 256)) zM
def b0:=T (a (a (a (a (a (a (a zV (m 27677275 v9)) (m 68382929 v10)) (m 149144080 v11)) (m 49597733 v12)) (m 38608008 v13)) (m 5942498 v14)) (m 24857330 v15)) z0
def cL:=L (k 64) v11
def gd:=L AG v15
def bj:=E zM (k 64)
def yv:=L (a (a zP v16) v6) (s (a (k 34) (m 31 v0)) z1)
def b3:=L AL v12
def bl:=L AH v13
def bs:=L Aq v14
def W:=L Aq v15
def yw:=L (k 2) v4
def iE:=L v7 (k (-1))
def tz:=L (s (m 5 An) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def rl:=E zM A2
def tA:=L (m (-8) (k 64)) v14
def yy:=L Al zY
def tB:=L (m (-12) (k 64)) v14
def rm:=L Al zM
def yz:=L Ar AL
def yA:=L (s v3 v4) (m 2 (k 7))
def lm:=E zM AL
def bt:=L AL v13
def iF:=L (m 2 (a (k 7) z1)) Ac
def yC:=L v4 (k 16)
def yD:=L (a (k 16) z1) v4
def eU:=L zM AL
def yE:=L (k 2) v1
def yF:=L (s v1 (m 2 v0)) (m 4 z0)
def rn:=L (m 4 AK) A0
def yG:=L (a (k 10) z1) v10
def yH:=L (a AG (m 0 zM)) v15
def yI:=L zM AH
def ln:=L (a (m (-12) (k 64)) (m 3 zM)) v15
def tC:=L (a AG (m 0 zM)) v16
def bC:=L AH v14
def d5:=L (s v11 (k 64)) v8
def b1:=T (a (a (a (a (a (a (a (a (a zV (m 1409424417 v6)) (m 27677275 v9)) (m 68382929 v10)) (m (-740551390) v11)) (m 149144080 v12)) (m 49597733 v13)) (m 38608008 v14)) (m 5942498 v15)) (m 24857330 v16)) z0
def bL:=L AG v16
def dV:=L (m (-12) (k 64)) v15
def yJ:=E v0 (k 64)
def yK:=L A2 v0
def gf:=L A2 v11
def lo:=E v11 Al
def ro:=L (m 4 (k 64)) v11
def lp:=L (m 4 (k 64)) v8
def yL:=L A2 zS
def yM:=L zS (k 64)
def tD:=L A2 zM
def rp:=L (s (m 3 zM) (m 15 (k 64))) v15
def yN:=L v6 (s (a (s (s (a Ay (m 4 v0)) (m 4 v2)) v1) v4) v7)
def yO:=E zS A2
def yP:=L Al zS
def rq:=L (a (k 64) v6) v4
def yQ:=L (m 5 (k 64)) zM
def iH:=L (m 7 (k 64)) zM
def lq:=L AL v14
def lr:=L AH v16
def tE:=L (m (-5) (k 64)) v15
def yR:=L v18 (k 64)
def yS:=L v17 (k 64)
def rr:=L (k 64) v0
def yT:=L v1 (k 64)
def rs:=L (m 0 (k 64)) v16
def eV:=L A2 v13
def tF:=L A2 v15
def yU:=L v18 A2
def yV:=L v17 A2
def yW:=L v1 A2
def gg:=L (k 64) v14
def fu:=L Al v16
def eW:=L (m 9 (k 64)) v15
def yX:=L v18 Al
def cl:=E v11 (k 64)
def tG:=L Ac (m 2 (k 15))
def tH:=L v17 (s A8 (k 64))
def yY:=L v18 (s A8 (k 64))
def yZ:=L v7 (k 21)
def z2:=L (a (k 21) z1) v4
def z3:=L (m 3 v4) (s (a (m 2 v2) (m 3 v0)) (m 4 v1))
def z4:=L (s v2 v3) (m 2 (k 15))
def iI:=L (m 2 (a (k 15) z1)) Ac
def z5:=L v3 (k 10)
def rt:=L (a (k 10) z1) v3
def z6:=L (a (s Ag (m 18 v10)) AJ) v9
def z7:=L A0 (m 4 z0)
def z8:=L v1 Al
def tI:=L (m 15 (k 64)) v16
def hB:=L (m 2 v5) (a v4 v0)
def iJ:=L (s v18 (k 64)) v13
def iK:=L (s v18 A2) v14
def z9:=L Al v14
def za:=L (m 4 (k 64)) v13
def tJ:=L (a AI (m 3 v19)) v15
def ru:=L (a Aq (m 2 v18)) v16
def zb:=L (s v19 A2) v14
def iL:=L (a AI (m 3 v18)) v15
def tK:=L (a Aq (m 2 v19)) v16
def zc:=L v19 (s A8 (k 64))
def rv:=L (a Aq (m 2 v17)) v16
def zd:=L (s v17 (k 64)) v13
def lu:=L (s v17 A2) v14
def ze:=L (a AI (m 3 v17)) v15
def zf:=E A1 (m 0 (k 64))
def rw:=L (k 64) v6
def zg:=E A1 (m 1 (k 64))
def zh:=L (m (-9) (k 64)) v15
def zi:=E zM Al
def zj:=E zM (m 4 (k 64))
def lv:=L AI v15
def zk:=E A1 (m 5 (k 64))
def zl:=L v4 (k 44)
def tL:=E zM (m 5 (k 64))
def zm:=L (a (k 44) z1) v4
def tM:=L (m 0 (k 64)) v15
def zn:=L Ac (m 2 (k 22))
def zo:=L (m 2 (a (k 22) z1)) Ac
def fw:=E zM (m 6 (k 64))
def zp:=L (k 64) v4
def zq:=L (s v2 v3) (m 2 (k 20))
def zr:=E v2 (s (a (m 2 v3) v4) v0)
def zs:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def zt:=L (k 64) v3
def zu:=L (m 2 (a (k 20) z1)) (s v0 v1)
def zv:=L v0 (k 42)
def tN:=E Ar (m 6 (k 64))
def zw:=E v5 (s (a (m 2 v7) v8) v3)
def zx:=E v7 (k 64)
def zy:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def zz:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def zA:=L (s v3 v4) (m 2 (k 21))
def tO:=L v4 z1
def zB:=L v6 (k 158)
def zC:=L (a (k 158) z1) v9
def tP:=L (a (k 42) z1) v4
def rx:=L Ac (m 2 (k 21))
def zD:=L v3 (k 53)
def tQ:=L (a (k 53) z1) v3
def zE:=L v9 (k 185)
def lx:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def tR:=L (m 2 (a (k 21) z1)) Ac
def tS:=L (a (k 185) z1) v9
def zF:=E v6 (k 64)
def zG:=L v2 (k 53)
def ly:=L (m (-8) (k 64)) v15
def lz:=L (m 8 (k 64)) zM
def zH:=E v11 A2
def ry:=L Aq v16
def b8:Int:=189128588
def b9:Int:=400
def bb:Int:=22016540
def bc:Int:=221167804
def be:Int:=119516964
def bi:Int:=27952005
def br:Int:=1754672436
def bu:Int:=27677275
def bz:Int:=800519919
def bB:Int:=46609644
def bD:Int:=100759278
def bE:Int:=111774780
def bF:Int:=505718350
def bG:Int:=6703294910
def bH:Int:=8840854
def bN:Int:=252859175
def bO:Int:=49714660
def bP:Int:=547170252
def bQ:Int:=1011436700
def bR:Int:=11884996
def bS:Int:=298288160
def bT:Int:=41613811
def bU:Int:=77216016
def bV:Int:=99195466
def bX:Int:=55776654
def ca:Int:=13406589820
def cb:Int:=17681708
def cc:Int:=201518556
def cd:Int:=223549560
def ce:Int:=841359786
def cf:Int:=93219288
def ci:Int:=751309407
def co:Int:=111553308
def cp:Int:=23304822
def cq:Int:=3351647455
def cr:Int:=4420427
def cs:Int:=55887390
def ct:Int:=996574956
def cv:Int:=1601039838
def cw:Int:=50379639
def cy:Int:=1386953510
def cz:Int:=1551301166
def cA:Int:=1682719572
def cD:=-899369877
def cE:Int:=55904010
def cF:Int:=717292297
def cH:Int:=614543549
def cM:Int:=3102602332
def cV:Int:=164347656
def cW:Int:=567385764
def cX:Int:=66049620
def cZ:Int:=1200
def d0:Int:=276772750
def d1:Int:=663503412
def d7:=-540704737
def d8:=-545875212
def d9:Int:=1434584594
def da:Int:=149143980
def db:Int:=231648048
def dc:Int:=297586398
def dd:Int:=35654988
def de:Int:=5264017308
def df:Int:=557766540
def dg:Int:=894864480
def dm:Int:=1219029800
def dn:Int:=124841433
def dp:Int:=2863443121
def dq:Int:=55354550
def dr:Int:=597584820
def dw:Int:=166063650
def dx:Int:=191804833
def dy:Int:=228875060
def dz:Int:=41086914
def dD:Int:=11008270
def dE:Int:=110082700
def dF:Int:=110583902
def dG:Int:=1105839020
def dH:Int:=1641510756
def dI:Int:=2000
def dJ:Int:=358550892
def dK:Int:=59758482
def dL:Int:=82173828
def dM:Int:=83227622
def dN:Int:=83856015
def dO:Int:=94564294
def dP:Int:=945642940
def dW:Int:=136765858
def dX:Int:=1673299620
def dY:Int:=298287960
def dZ:Int:=71309976
def e3:Int:=1094340504
def e4:Int:=13261281
def e5:Int:=1375913417
def e6:Int:=154432032
def e7:Int:=167329962
def e8:Int:=1789728960
def e9:Int:=198390932
def ea:Int:=1987069252
def eb:Int:=208069055
def ec:Int:=23769992
def ed:Int:=3283021512
def ee:Int:=463296096
def ef:Int:=56251029
def eg:Int:=595172796
def eh:Int:=596576320
def ei:Int:=609514900
def ej:Int:=6691232031
def ek:Int:=68382929
def el:Int:=83031825
def em:Int:=99429320
def ev:=-1081409474
def ew:Int:=10054942365
def ey:Int:=1502618814
def ez:Int:=151138917
def eA:Int:=1580568828
def eB:Int:=167662170
def eC:Int:=1770695068
def eD:Int:=1843630647
def eE:Int:=273585126
def eF:Int:=4160860530
def eG:Int:=4653903498
def eH:Int:=5726886242
def eI:Int:=69914466
def eJ:Int:=743137440
def eY:=-4496849385
def eZ:Int:=116524110
def f0:Int:=1264295875
def f1:Int:=139760025
def f2:Int:=1486274880
def f3:Int:=149144080
def f4:Int:=16758237275
def f5:Int:=2083999476
def f6:Int:=22102135
def f7:Int:=24857330
def f8:Int:=279436950
def f9:Int:=279520050
def fa:Int:=291696660
def fb:Int:=2976974256
def fc:Int:=38608008
def fd:Int:=3940678414
def fe:Int:=49597733
def ff:Int:=5942498
def fg:Int:=5979449736
def fh:Int:=6879567085
def fi:Int:=764038654
def fj:Int:=8773362180
def fA:Int:=1041999738
def fB:Int:=1107091000
def fC:Int:=1334199865
def fD:Int:=152050548
def fE:Int:=1642774391
def fF:Int:=168381710
def fG:Int:=1951348917
def fH:Int:=1993149912
def fI:Int:=2147891961
def fJ:Int:=2253928221
def fK:Int:=2465214840
def fL:Int:=251898195
def fM:Int:=2836928820
def fN:Int:=330248100
def fO:Int:=3317517060
def fP:Int:=334659924
def fQ:Int:=361238069
def fR:Int:=458990728
def fS:Int:=482959638
def fT:Int:=498287478
def fU:Int:=575414499
def fV:Int:=683829290
def fW:Int:=686625180
def fX:Int:=70194209
def fY:Int:=7756505830
def fZ:Int:=836649810
def g0:Int:=871536172
def g1:Int:=974577766
def g2:Int:=992324752
def gk:=-138759708
def gl:=-791169944
def gm:Int:=1042196366
def gn:Int:=1089490916
def go:Int:=115824024
def gp:Int:=148793199
def gq:Int:=1491440800
def gr:Int:=17827494
def gs:Int:=205148787
def gu:Int:=248573300
def gv:Int:=2504364690
def gw:Int:=279657864
def gx:Int:=3222521552
def gy:Int:=3502659276
def gz:Int:=3687261294
def gA:Int:=386080080
def gB:Int:=40219769460
def gC:Int:=4025726532
def gD:Int:=419280075
def gE:Int:=447432240
def gF:Int:=4507856442
def gG:Int:=486161100
def gH:Int:=495977330
def gI:Int:=496162376
def gJ:Int:=53045124
def gK:Int:=5489644528
def gL:Int:=59424980
def gM:Int:=604555668
def gN:Int:=670648680
def gO:Int:=74571990
def gP:Int:=830376928
def gQ:Int:=949073314
def h8:Int:=1229087098
def h9:Int:=15513011660
def ha:Int:=1658427828
def hb:Int:=2401559757
def hc:Int:=2565251
def hd:Int:=27888327
def he:Int:=2869169188
def hf:Int:=341603337
def hg:Int:=3978778296
def hh:Int:=535732881
def hi:Int:=6927459552
def hj:Int:=7876854724
def hk:Int:=795708732
def hl:Int:=958963704
def hK:=-207257836
def hL:=-3275251272
def hM:=-416279124
def hN:Int:=10635451800
def hO:Int:=111808020
def hP:Int:=118849960
def hQ:Int:=1717758743
def hR:Int:=1772575300
def hS:Int:=19571787916
def hT:Int:=239033928
def hU:Int:=2735851260
def hV:Int:=275900964
def hW:Int:=2982881600
def hX:Int:=371844360
def hY:Int:=372693400
def hZ:Int:=378257176
def i0:Int:=3898311064
def i1:Int:=4385599947
def i2:Int:=44033080
def i3:Int:=442335608
def i4:Int:=497146600
def i5:Int:=4982261568
def i6:Int:=540704737
def i7:Int:=5471702520
def i8:Int:=624826897
def i9:Int:=70466394
def ia:Int:=744243564
def ib:Int:=820755378
def ic:Int:=826508293
def ie:Int:=877336218
def ig:Int:=885347534
def ih:Int:=9296109
def ii:Int:=9317335
def ij:Int:=968901629
def ik:Int:=991954660
def iQ:=-2162818948
def iR:Int:=106964964
def iS:Int:=110709100
def iT:Int:=1108783812
def iU:Int:=1150419442
def iV:Int:=11694933192
def iW:Int:=1190708336
def iX:Int:=1249673814
def iY:Int:=12614890
def iZ:Int:=1345866596
def j0:Int:=139828932
def j1:Int:=14146015240
def j2:Int:=142619952
def j3:Int:=145848330
def j4:Int:=151732766
def j5:Int:=166455244
def j6:Int:=186438576
def j7:Int:=1989389148
def j8:Int:=2022873400
def j9:Int:=2133755242
def ja:Int:=23630564172
def jb:Int:=2387126196
def jc:Int:=25076018496
def jd:Int:=2550800404
def je:Int:=26813179640
def jf:Int:=2689522368
def jg:Int:=2698109631
def jh:Int:=2773960908
def ji:Int:=2879666300
def jj:Int:=29879241
def jk:Int:=3034310100
def jl:Int:=3077372552
def jm:Int:=3202079676
def jn:Int:=3365439144
def jo:Int:=3398051117
def jp:Int:=3419738196
def jq:Int:=3435517486
def jr:Int:=35084799576
def js:Int:=3509344872
def jt:Int:=35363416
def ju:Int:=403037112
def jv:Int:=4060425816
def jw:Int:=410297574
def jx:Int:=420679893
def jy:Int:=4409737432
def jz:Int:=447099120
def jA:Int:=47282147
def jB:Int:=5005027068
def jC:Int:=5048158716
def jD:Int:=5504135
def jE:Int:=55291951
def jF:Int:=5733725436
def jG:Int:=6123375068
def jH:Int:=622719663
def jI:Int:=65446281
def jJ:Int:=6550276388
def jK:Int:=667252072
def jL:Int:=6934767550
def jM:Int:=725737652
def jN:Int:=772160160
def jO:Int:=7902844140
def jP:Int:=82344667920
def jQ:Int:=965919276
def lA:=-1091750424
def lB:=-34689927
def lC:=-35084799576
def lD:=-358550892
def lE:=-9893068647
def lF:Int:=10590397195
def lG:Int:=1150355442
def lH:Int:=1190345592
def lI:Int:=11958899472
def lJ:Int:=120449779
def lK:Int:=1232607420
def lL:Int:=12399284940
def lM:Int:=12496696640
def lN:Int:=1271593116
def lO:Int:=128609570
def lP:Int:=1314686604
def lQ:Int:=1367658580
def lR:Int:=13869535100
def lS:Int:=1418464410
def lT:Int:=14675151184
def lU:Int:=1476660524
def lV:Int:=1488487128
def lW:Int:=15256488610
def lX:Int:=15712957488
def lY:Int:=158792884
def lZ:Int:=165124050
def o0:Int:=1651478802
def o1:Int:=165816459
def o2:Int:=17064312826
def o3:Int:=1709869098
def o4:Int:=172129812
def o5:Int:=1754633582
def o6:Int:=177254301
def o7:Int:=1792754460
def o8:Int:=181676024
def o9:Int:=1821677118
def oa:Int:=18525742108
def ob:Int:=18607112508
def oc:Int:=190922760
def od:Int:=19301396796
def oe:Int:=2015403610
def og:Int:=2030212908
def oh:Int:=2080414468
def oi:Int:=2084392732
def oj:Int:=2098050660
def ol:Int:=21215264476
def om:Int:=2169440570
def oo:Int:=2178981832
def op:Int:=21857761772
def oq:Int:=23070279880
def os:Int:=2309096178
def ot:Int:=2330482200
def ou:Int:=2367754014
def ov:Int:=2415299696
def ow:Int:=242181940
def ox:Int:=2432845844
def oy:Int:=25285917500
def oz:Int:=267287316
def oA:Int:=27448222640
def oB:Int:=27651761807
def oC:Int:=2773907020
def oD:Int:=2776484892
def oE:Int:=281865576
def oF:Int:=2827949298
def oG:Int:=2837141890
def oH:Int:=2897757828
def oI:Int:=290967849
def oJ:Int:=2976695266
def oK:Int:=2987924100
def oL:Int:=2989724868
def oM:Int:=30050518956
def oN:Int:=3005237628
def oO:Int:=3061687534
def oP:Int:=322712741
def oQ:Int:=33202181784
def oR:Int:=335164745500
def oS:Int:=3579457920
def oT:Int:=3725765892
def oU:Int:=4098696100
def oV:Int:=41172333960
def oW:Int:=4127740251
def oX:Int:=42067989300
def oY:Int:=430213386
def oZ:Int:=435768086
def q0:Int:=43866810900
def q1:Int:=442042700
def q2:Int:=446213232
def q3:Int:=4479898508
def q4:Int:=4537818396
def q5:Int:=456842600
def q6:Int:=4621369653
def q7:Int:=4728214700
def q8:Int:=4741706484
def q9:Int:=4919363940
def qa:Int:=493042968
def qb:Int:=4998615176
def qc:Int:=5008729380
def qd:Int:=5037963900
def qe:Int:=5124050055
def qf:Int:=550413500
def qg:Int:=5529195100
def qh:Int:=553545500
def qi:Int:=5588739000
def qj:Int:=5640060252
def qk:Int:=5846777217
def ql:Int:=591788898
def qm:Int:=5961207756
def qn:Int:=596575920
def qo:Int:=61129403444
def qp:Int:=622687661
def qq:Int:=624207165
def qr:Int:=641202656
def qs:Int:=6445043104
def qt:Int:=6566043024
def qu:Int:=6784109844
def qv:Int:=690633714
def qw:Int:=728999166
def qx:Int:=7881356828
def qy:Int:=8035993215
def qz:Int:=8051453064
def qA:Int:=820595148
def qB:Int:=821738280
def qC:Int:=823017286
def qD:Int:=830288911
def qE:Int:=8358672832
def qF:Int:=838560150
def qG:Int:=854103014
def qH:Int:=896377230
def qI:Int:=896507456
def qJ:Int:=899369877
def qK:Int:=9015712884
def qL:Int:=926592192
def qM:Int:=9268140300
def qN:Int:=9307806996
def qO:Int:=940010042
def qP:Int:=972322200
def qQ:Int:=9785893958
def qR:Int:=993534626
def rA:=-11694933192
def rB:=-1792754460
def rC:=-1798739754
def rD:=-2029517373
def rE:=-341603337
def rF:=-3517464542
def rG:=-3854529086
def rH:=-4325637896
def rI:=-4940499969
def rJ:=-5947752107
def rK:=-6550502544
def rL:=-893405265
def rM:=-933997893
def rN:=-987360457
def rO:Int:=168641742488
def rP:Int:=180431700624
@[reducible] def c0:List FQ.C:=[p [ta,g7] [1,1],p [w6,w7] [1,1],p [x7,x8] [1,1],p [yJ,yK] [1,1]]
@[reducible] def c1:List FQ.C:=[p [tZ,w0,w1] [1,1,2],p [ta,wr,ws] [1,1,1],p [rc,fm,xh] [4,1,1],p [rc,fm,xk] [4,1,1],p [rc,fm,xm] [4,1,1],p [i,yd,ye] [2,1,1],p [yE,yF,g7] [1,1,2],p [rr,fm,yT] [4,1,1],p [rr,fm,yW] [4,1,1],p [rr,fm,z8] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [yx,yB] [1,1],p [w8,w9] [1,1],p [x9,xa] [1,1],p [xc,xd] [1,1],p [hp,ym,e2,r2] [2,1,1,3],p [yL,yM] [1,1],p [yO,yP] [1,1]]
@[reducible] def c3:List FQ.C:=[p [h4,yn,b,U,hu] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [z2,hA,bh,z3,z4,hu] [3,3,7,1,2,2],p [zr,zs,w,zt,zu,zv] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [tU,tV,bh,zK,zL] [4,4,4,1,4],p [wQ,r1,i,wR,hu,wS] [-3,1,1,1,2,1],p [tU,tV,bh,yz,yA] [4,4,4,1,4],p [rh,hA,bh,I,zp,zq,hu] [1,3,3,3,4,6,5]]
@[reducible] def c6:List FQ.C:=[p [wq,gW,er,r,bh,f,I,gY,gZ] [-1,1,2,43,2,51,1,1,4],p [zI,gW,er,r,bh,f,I,gY,gZ] [-1,1,2,43,2,51,1,1,4],p [gW,er,r,bh,f,I,zJ,gY,gZ] [1,2,43,2,51,1,1,1,4],p [wz,fp,eO,r,hr,bh,f,e0,t2] [1,-1,2,6,5,2,14,1,2],p [wA,fp,eO,r,hr,bh,f,e0,t2] [1,-1,2,6,5,2,14,1,2],p [wU,gW,er,r,bh,f,I,gY,gZ] [-1,1,2,43,2,51,1,1,4],p [x2,gW,er,r,bh,f,I,gY,gZ] [-1,1,2,43,2,51,1,1,4],p [gW,er,r,bh,f,I,x3,gY,gZ] [1,2,43,2,51,1,1,1,4],p [xs,fp,eO,r,hr,bh,f,e0,lc] [1,-1,2,6,5,2,14,1,2],p [xt,fp,eO,r,hr,bh,f,e0,lc] [1,-1,2,6,5,2,14,1,2],p [gW,er,r,bh,f,I,yy,gY,gZ] [1,2,43,2,51,1,1,1,4],p [zf,fp,eO,r,hr,bh,f,e0,rw] [1,-1,2,6,5,2,14,1,2],p [zg,fp,eO,r,hr,bh,f,e0,rw] [1,-1,2,6,5,2,14,1,2],p [zk,fp,eO,r,bh,f,e0,rw,zl] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c7:List FQ.C:=[p [wb,wc] [1,1],p [qU,fm,wh] [4,1,1],p [qU,fm,wk] [4,1,1],p [qU,fm,wp] [4,1,1],p [t3,jY,er,r,bh,f,c,t4,wE,dh] [1,-6,2,6,2,14,6,12,10,10],p [t3,jY,er,t5,bh,f,c,t4,wF,wG] [1,-6,2,6,2,14,6,12,6,16],p [wI,t6,r1,t7,wJ,wK,r2] [1,-6,-6,2,12,10,10],p [tm,jY,er,r,bh,f,c,tn,xv,dh] [1,-6,2,6,2,14,6,12,10,10],p [tm,jY,er,t5,bh,f,c,tn,xw,xx] [1,-6,2,6,2,14,6,12,6,16],p [xz,t6,r1,rf,t7,xA,r2] [1,-6,-6,12,2,10,10],p [rg,fp,eO,bh,f,e0,lc,g7,tp] [1,-6,2,2,8,6,12,6,10],p [rg,fp,eO,r,bh,f,e0,lc,xE] [1,-6,2,6,2,14,6,12,10],p [rg,xH,eO,r,bh,f,tp] [1,6,2,6,2,14,4],p [xK,xL,xM,xN,xO,xP] [1,-6,-6,12,2,10],p [rh,hA,bh,I,rf,xS,hu] [1,3,3,3,4,6,5],p [xT,xU,ri,xV,xW,xX,xY,g7,xZ] [-6,6,32,1,3,16,6,126,3],p [tr,rj,ri,rk,hA,y7,bh,y8] [-3,12,8,4,8,4,12,12],p [rh,hA,bh,rf,yg,yh,hu] [1,3,3,4,3,6,5],p [tr,rj,ri,rk,ty,g7,e2,yl] [-9,36,24,12,4,28,4,36],p [tN,zw,zx,hA,zy,bh,zz,zA,tO,zB] [-10,25,50,42,15,42,1,5,20,2],p [tN,rj,zF,rk,ty,e2,zG,tO] [-3,12,8,4,6,6,12,14]]
@[reducible] def c8:List FQ.C:=[p [cK,y0,y1,h4,ba,f,I,eT,y2,y3,b,y4,y5] [-10,120,60,153,105,105,2,100,1,4,153,55,1]]
@[reducible] def c9:List FQ.C:=[p [hm,y,o,cC,en,i,q,h,d,b6,cY,I,c,j,b,M] [-341587337,269150895,596781549,506483688,16000,102337877,dz,100,jE,jD,jA,269134895,jj,hd,438668109,1],p [hm,y,o,cC,en,i,q,d,b6,I,c,j,ck,d4,b,M] [-341587337,269150895,596781549,506483688,16000,102337877,dz,jE,jD,269134895,jj,hd,100,jA,438668109,1],p [z,b2,N,en,i,h,c,j,x4,fk,e,r9,td,b,d6,M] [16468993584,2211356672,d1,qN,14467237368,cZ,dJ,fP,cW,1051014200,qa,cX,2894337525,de,6110364388,12],p [z,b2,N,en,i,c,j,ck,d4,fk,e,r9,td,b,d6,M] [16468993584,2211356672,d1,qN,14467237368,dJ,fP,cZ,cW,1051014200,qa,cX,2894337525,de,6110364388,12],p [z,x5,b2,N,en,i,h,c,j,fk,e,r9,x6,b,d6,M] [16468993584,cW,2211356672,d1,qN,14467237368,cZ,dJ,fP,1051014200,qa,cX,2326951761,de,6110364388,12]]
@[reducible] def c10:List FQ.C:=[p [hm,y,t,o,cC,i,q,h,d,b6,cY,jR,I,c,j,b,B] [-1044706746,585307964,16001,1150780995,1015747875,253675046,dM,bG,bE,bD,bH,bB,585323965,bF,cE,841343785,2],p [hm,y,t,o,cC,i,q,d,b6,cY,I,c,j,cm,cj,b,B] [-1044706746,585307964,16001,1150780995,1015747875,253675046,dM,bE,bD,bH,585323965,bF,cE,bG,bB,841343785,2],p [rz,t,D,bw,i,h,c,j,b5,iN,e,bW,b,l,U,hH,B] [-575398497,32002,cd,cc,4840407832,ca,bQ,hO,cf,5503673668,cv,cb,1682687570,d9,6944355836,2301561990,4],p [z,hI,t,D,bw,bh,h,f,c,j,b5,e,bW,eX,l,g,B] [866207550,fb,1375934418,bE,bD,534574632,bG,2897703300,bF,cE,bB,bz,bH,400259960,cF,1885629284,2],p [rz,t,D,bw,i,h,c,j,hJ,b5,iN,bW,b,U,bq,g,B] [-47951208,dx,cs,cw,ic,cq,bN,bi,bT,cp,g2,cr,dy,ij,bz,383593665,1],p [D,bw,i,h,c,j,b5,iN,bW,w2,eX,b,U,d6,dh,g,B] [cd,cc,2538813840,ca,bQ,hO,cf,jm,cb,j5,1,cA,6944483844,2301657996,567511192,2301593992,4],p [d2,il,D,bw,i,q,h,e0,c,j,rQ,b5,bW,eX,b,bq,B] [1736120961,1375918417,cs,cw,1210117959,bT,cq,lV,bN,bi,687967209,cp,cr,200129980,jx,bz,1],p [d2,il,D,bw,i,q,h,c,j,b5,fk,bW,eX,b,rR,bq,B] [-215227956,1375918417,cs,cw,634703460,bT,cq,bN,bi,cp,fU,cr,200129980,jx,bz,bz,1],p [z,b2,D,en,i,c,j,cm,V,cj,fk,e,bW,eX,b,d6,B] [4127755251,643958140,eB,hb,3630305874,758577525,dN,ew,ez,eI,218324746,dn,e4,600389940,1262039679,1507918751,3],p [z,w3,b2,D,en,i,h,c,j,V,fk,e,bW,w4,b,d6,B] [4127755251,eI,643958140,eB,hb,3630305874,ew,758577525,dN,ez,218324746,dn,e4,600389940,1262039679,1507918751,3],p [b7,y,l1,o,N,h,f,w,x,c,bg,bk,fq,wV,b,wW,M] [-865657029,219375196,278883270,5088517620,dF,200,7430939126,216392890,2841943822,dK,dO,dD,bX,140932788,ie,548355282,2],p [b7,iv,y,wX,l1,o,cC,N,h,f,c,bg,bk,fq,b,bM,M] [-272612096,i9,234302637,2483172676,hV,3214765088,1395425026,bc,b9,246576862,be,b8,bb,dz,br,369270813,4],p [b7,iv,y,z,o,N,h,jR,f,w,c,bg,bk,wY,b,du,M] [-564709953,co,cy,2361441984,1629715726,bc,b9,co,1467320904,1269435590,be,b8,bb,cV,br,2096050166,4],p [b7,iv,y,z,l1,o,N,f,w,x,c,ck,bk,d4,fq,b,M] [rL,i9,932015150,1087747650,hV,5697937764,bc,7696094890,1066983326,2503937000,be,b9,bb,b8,dz,br,4],p [b7,y,z,o,N,h,f,w,c,bg,bk,fq,es,l2,b,du,M] [rN,iZ,o0,om,bc,b9,o5,qr,be,b8,bb,dz,23488798,df,br,oJ,4],p [b7,y,z,o,N,f,w,c,ck,bk,d4,fq,es,l2,b,du,M] [rN,iZ,o0,om,bc,o5,qr,be,b9,bb,b8,dz,23488798,df,br,oJ,4],p [b7,y,z,N,i,q,h,I,c,bg,bk,es,b,cg,l3,g,M] [rM,qR,lU,dF,lO,dL,200,oZ,dK,dO,dD,18592218,ie,og,os,o8,2],p [b7,y,z,N,i,q,I,c,ck,bk,d4,es,b,cg,l3,g,M] [rM,qR,lU,dF,lO,dL,oZ,dK,200,dD,dO,18592218,ie,og,os,o8,2],p [b7,z,hx,o,N,h,f,w,c,bg,bk,e,l4,b,l,dC,M] [rC,499858110,772873233,9921704406,i3,800,4257281658,6292758203,hT,hZ,i2,cM,co,js,oC,2661279546,8],p [b7,z,o,N,tb,h,f,w,x,c,bg,bk,e,b,l,cg,M] [cD,eA,jF,bc,bX,b9,jB,g0,4613462436,be,b8,bb,cz,br,cy,df,4],p [b7,r,o,N,l5,h,f,w,c,bg,bk,e,b,l,cg,bM,M] [cD,eA,gy,bc,bX,b9,ha,1673363620,be,b8,bb,cz,br,cy,df,313705632,4],p [b7,r,hx,o,N,h1,h,f,w,x,c,bg,bk,e,b,l,M] [cD,eA,fZ,jv,bc,bX,b9,jh,iU,1359593988,be,b8,bb,cz,br,cy,4],p [b7,r,o,N,l6,h,f,w,c,bg,bk,e,b,l,cg,bM,M] [cD,eA,gy,bc,ih,b9,ha,1859285800,be,b8,bb,cz,br,cy,hX,127783452,4],p [b7,r,o,N,tc,h,f,w,x,c,bg,bk,e,b,l,cg,M] [rC,3161137656,7749007272,i3,ih,800,4804233096,3974138504,488121816,hT,hZ,i2,cM,js,oC,hX,8]]
@[reducible] def c11:List FQ.C:=[p [b7,r,o,N,f,w,x,c,ck,bk,d4,e,l4,b,l,cg,M] [cD,eA,jF,bc,jB,g0,522944178,be,b9,bb,b8,cz,bX,br,cy,df,4],p [b7,y,o,N,r4,h,w,c,bg,bk,e,eQ,b,l,dC,cS,M] [eY,388374420,18440604300,dG,151032984,dI,19774994720,dr,dP,dE,7368131410,127850286,fj,6546393130,5345838420,428443290,20],p [b7,y,o,N,r5,h,w,c,bg,bk,e,eQ,b,l,dC,cS,M] [eY,q9,lL,dG,151032984,dI,18264664880,dr,dP,dE,oG,127850286,fj,oe,5345838420,4959432810,20],p [b7,y,o,N,r6,h,w,c,bg,bk,e,eQ,b,l,dC,cS,M] [eY,q9,lL,dG,75516492,dI,16754335040,dr,dP,dE,oG,203366778,fj,oe,3835508580,5337015270,20],p [b7,y,o,N,r7,h,w,c,bg,bk,e,eQ,b,l,dC,cS,M] [-58459042005,69993050580,155149384860,14375907260,302065968,26000,228378664400,7768602660,12293358220,1431075100,30841525210,1813086702,114053708340,20158927570,66475239780,62207131770,260],p [b7,y,o,N,r8,h,w,c,bg,bk,e,eQ,b,l,dC,cS,M] [-31477945695,34435547580,86794994580,7740873140,75516492,14000,124831994480,4183093740,6619500580,770578900,19859993230,1045984986,61413535260,14107825270,34400209260,35471194590,140],p [b7,r,o,N,tb,h,f,w,x,c,bg,bk,e,b,l,cg,M] [cD,eA,jF,bc,bX,b9,jB,g0,3032893608,be,b8,bb,cz,br,cy,df,4],p [b7,r,o,N,l5,wZ,h,w,c,bg,bk,e,b,l,cg,cS,M] [-22484246925,31222081560,70982203620,qg,979809393,414606957,10000,57968870440,oK,q7,qf,38782529150,q0,34673837750,22236302640,24426919080,100],p [b7,r,o,N,h1,h,f,w,c,bg,bk,e,eQ,b,l,cS,M] [cD,1022802288,gy,bc,hd,b9,1100661288,2544835792,be,b8,bb,cz,hd,br,cy,453147267,4],p [b7,r,o,N,l6,h,f,w,c,bg,bk,e,b,l,cg,cS,M] [cD,eA,gy,bc,ih,b9,ha,ea,be,b8,bb,cz,br,cy,hX,127783452,4],p [b7,y,o,N,i,q,h,f,I,c,bg,bk,eQ,b,x0,g,M] [cD,cM,lN,bc,1208263872,cV,b9,1820931344,cM,be,b8,bb,bX,br,dX,836585810,4],p [b7,y,z,o,N,q,f,I,c,ck,bk,d4,eQ,b,cg,g,M] [cD,cM,465035748,lN,bc,cV,2285967092,cM,be,b9,bb,b8,bX,br,dX,371550062,4],p [b7,z,r,hx,o,N,h,f,w,c,bg,bk,e,l7,b,l,M] [cD,lG,oY,fZ,jv,bc,b9,jh,iU,be,b8,bb,cz,bX,br,cy,4],p [b7,z,r,hx,o,N,f,w,c,ck,bk,d4,e,l7,b,l,M] [cD,lG,oY,fZ,jv,bc,jh,iU,be,b9,bb,b8,cz,bX,br,cy,4],p [b7,o,N,r4,h,f,w,x,c,bg,bk,e,eR,b,l,dC,M] [eY,20997610020,dG,214958127,dI,3058759740,20163369140,4616819445,dr,dP,dE,fY,63925143,fj,jL,7263592710,20],p [b7,z,o,N,l5,h,f,w,x,c,bg,bk,e,b,l,cg,M] [cD,eA,gy,bc,bX,b9,ha,ea,1266863196,be,b8,bb,cz,br,cy,df,4],p [b7,z,o,N,h1,h,f,w,x,c,bg,bk,e,eR,b,l,M] [lE,lX,42991384356,ox,q2,4400,25493671128,op,21465343446,lP,oh,ow,o2,e7,od,lW,44],p [b7,z,o,N,l6,h,f,w,x,c,bg,bk,e,b,l,cg,M] [cD,eA,gy,bc,ih,b9,ha,ea,1452785376,be,b8,bb,cz,br,cy,hX,4],p [b7,z,o,N,tc,h,f,w,x,c,bg,bk,e,b,l,cg,M] [rC,3161137656,7749007272,i3,ih,800,4804233096,3974138504,3649259472,hT,hZ,i2,cM,js,oC,hX,8],p [b7,y,o,N,r5,x1,h,w,c,bg,bk,e,b,l,dC,bM,M] [eY,q9,lL,dG,151032984,127850286,dI,16501489220,dr,dP,dE,oG,fj,oe,5345838420,1763175660,20],p [b7,z,r,o,N,l5,h,f,w,c,bg,bk,e,b,l,cg,M] [cD,313705632,1266863196,gy,bc,bX,b9,ha,ea,be,b8,bb,cz,br,cy,df,4],p [b7,r,o,N,h1,h,f,w,x,c,bg,bk,e,eR,b,l,M] [lE,lX,42991384356,ox,q2,4400,25493671128,op,5752385958,lP,oh,ow,o2,e7,od,lW,44],p [b7,z,r,o,N,l6,h,f,w,c,bg,bk,e,b,l,cg,M] [cD,127783452,1452785376,gy,bc,ih,b9,ha,ea,be,b8,bb,cz,br,cy,hX,4],p [b7,r,o,N,r6,h,f,w,c,bg,bk,e,eR,b,l,du,M] [lE,lX,37238998398,ox,q2,4400,13988899212,op,lP,oh,ow,o2,e7,od,lW,5752385958,44]]
@[reducible] def c12:List FQ.C:=[p [b7,y,o,N,r7,h,w,c,bg,bk,e,eR,b,l,dC,bM,M] [-112421234625,140180748660,292785473340,27645975500,859832508,50000,394873471910,14939620500,23641073500,2752067500,53731897090,1813086702,219334054500,33188440090,179440236480,72209908890,500],p [b7,r,o,N,h1,h,f,w,c,bg,bk,e,eR,b,l,du,M] [lE,lX,37238998398,ox,q2,4400,13988899212,op,lP,oh,ow,o2,e7,od,lW,5752385958,44],p [b7,y,o,N,r8,h,w,c,bg,bk,e,eR,b,l,dC,bM,M] [-58459042005,63951731220,161190704220,14375907260,214958127,26000,209289434930,7768602660,12293358220,1431075100,36882844570,1045984986,114053708340,26200246930,92277123960,40472583150,260],p [b7,y,z,N,i,q,I,c,ck,bk,d4,es,eR,b,cg,g,M] [-21684686055,49676731300,73833026200,qg,41066921170,4108691400,21788404300,oK,10000,qf,q7,159912174,1154548089,q0,89965164510,7159554385,100],p [b7,o,N,r4,h,f,w,x,c,bg,bk,e,eS,b,l,dC,M] [eY,20145274780,dG,193649746,dI,1780256880,21868039620,2805607060,dr,dP,dE,fY,85233524,fj,jL,jO,20],p [b7,z,o,N,h1,h,f,w,x,c,bg,bk,e,eS,b,l,M] [eY,jO,20302129080,dG,195218289,dI,13869804540,9935346260,10935889935,dr,dP,dE,fY,83664981,fj,jL,20],p [b7,y,o,N,r5,h,w,c,bg,bk,e,eS,b,l,dC,bM,M] [eY,q9,lL,dG,193649746,dI,16927656840,dr,dP,dE,oG,85233524,fj,oe,jO,3894013760,20],p [b7,r,o,N,h1,h,f,w,x,c,bg,bk,e,eS,b,l,M] [eY,jO,20302129080,dG,195218289,dI,13869804540,9935346260,3033045795,dr,dP,dE,fY,83664981,fj,jL,20],p [b7,r,o,N,r6,h,f,w,x,c,bg,bk,e,eS,b,l,M] [eY,jO,20302129080,dG,195218289,dI,13869804540,9935346260,3033045795,dr,dP,dE,fY,83664981,fj,jL,20],p [b7,y,o,N,r7,h,w,c,bg,bk,e,eS,b,l,dC,bM,M] [-85440138315,105086899620,223967429100,21010941380,580949238,38000,316784236310,11354111580,17967215860,2091571300,42286711150,1813086702,166693881420,26673683830,150154038660,67208520330,380],p [b7,y,o,N,r8,h,w,c,bg,bk,e,eS,b,l,dC,bM,M] [-89936987700,98387278800,247985698800,22116780400,290474619,40000,340489634260,11951696400,18912858800,2201654000,56742837800,2091969972,175467243600,40308072200,158056882800,75943777740,b9],p [b7,y,z,o,N,i,q,I,c,ck,bk,d4,eS,b,cg,g,M] [cD,ea,2641200976,156060036,bc,1060632148,cV,g0,be,b9,bb,b8,bX,br,3904365780,426450994,4],p [fr,iv,y,r,l1,o,N,h,f,w,x,c,cP,g8,fq,b,M] [rL,i9,932015150,1087747650,hV,5697937764,bc,b9,7696094890,1066983326,1416189350,be,b8,bb,dz,br,4],p [fr,y,z,o,N,h,f,w,c,cP,g8,fq,es,l2,b,du,M] [rN,iZ,o0,om,bc,b9,o5,qr,be,b8,bb,dz,23488798,df,br,oJ,4],p [fr,y,z,N,i,q,h,I,c,cP,g8,es,b,cg,l3,g,M] [rM,qR,lU,dF,lO,dL,200,oZ,dK,dO,dD,18592218,ie,og,os,o8,2],p [fr,r,o,N,h,f,w,x,c,cP,g8,e,l4,b,l,cg,M] [cD,eA,jF,bc,b9,jB,g0,522944178,be,b8,bb,cz,bX,br,cy,df,4],p [fr,y,z,o,N,q,h,f,I,c,cP,g8,eQ,b,cg,g,M] [cD,cM,465035748,lN,bc,cV,b9,2285967092,cM,be,b8,bb,bX,br,dX,371550062,4],p [fr,z,r,hx,o,N,h,f,w,c,cP,g8,e,l7,b,l,M] [cD,lG,oY,fZ,jv,bc,b9,jh,iU,be,b8,bb,cz,bX,br,cy,4],p [fr,y,z,N,i,q,h,I,c,cP,g8,es,eR,b,cg,g,M] [-21684686055,49676731300,73833026200,qg,41066921170,4108691400,10000,21788404300,oK,q7,qf,159912174,1154548089,q0,89965164510,7159554385,100],p [fr,y,z,o,N,i,q,h,I,c,cP,g8,eS,b,cg,g,M] [cD,ea,2641200976,156060036,bc,1060632148,cV,b9,g0,be,b8,bb,bX,br,3904365780,426450994,4],p [iv,y,z,o,N,h,jR,f,w,c,g9,cP,fs,fq,b,du,M] [i9,iZ,1087747650,2780149318,bc,b9,hV,2412319926,653131880,be,bb,b8,893405265,dz,br,2917788446,4],p [y,z,o,N,h,f,w,c,g9,cP,fs,fq,es,l2,b,du,M] [iZ,o0,om,bc,b9,o5,qr,be,bb,b8,987360457,dz,23488798,df,br,oJ,4],p [y,z,N,i,q,h,I,c,g9,cP,fs,es,b,cg,l3,g,M] [qR,lU,dF,lO,dL,200,oZ,dK,dD,dO,933997893,18592218,ie,og,os,o8,2],p [r,o,N,h,f,w,x,c,g9,cP,e,fs,l4,b,l,cg,M] [eA,jF,bc,b9,jB,g0,522944178,be,bb,b8,cz,qJ,bX,br,cy,df,4]]
@[reducible] def c13:List FQ.C:=[p [y,z,o,N,q,h,f,I,c,g9,cP,fs,eQ,b,cg,g,M] [cM,465035748,lN,bc,cV,b9,2285967092,cM,be,bb,b8,qJ,bX,br,dX,371550062,4],p [z,r,hx,o,N,h,f,w,c,g9,cP,e,fs,l7,b,l,M] [lG,oY,fZ,jv,bc,b9,jh,iU,be,bb,b8,cz,qJ,bX,br,cy,4],p [y,z,N,i,q,h,I,c,g9,cP,fs,es,eR,b,cg,g,M] [49676731300,73833026200,qg,41066921170,4108691400,10000,21788404300,oK,qf,q7,21684686055,159912174,1154548089,q0,89965164510,7159554385,100],p [y,z,o,N,i,q,h,I,c,g9,cP,fs,eS,b,cg,g,M] [ea,2641200976,156060036,bc,1060632148,cV,b9,g0,be,bb,b8,qJ,bX,br,3904365780,426450994,4],p [l8,te,t,r,b2,bv,i,q,d,j,ck,cN,dk,b,d6,g,A] [jD,jA,4,1552995826,178869046,jE,1386182808,dz,100,hd,1026788509,775650587,jj,438668105,596781537,1372411132,1],p [l8,t,r,b2,bv,qS,q,d,j,ck,cB,e,cN,dk,b,g,A] [bb,hk,jK,jl,bc,9798591,j4,b9,co,5698571468,b8,iY,i0,be,hl,gK,4],p [b7,t,r,b2,bv,q,d,j,ck,dT,cB,e,cN,dk,b,g,A] [ef,hk,jK,jl,bc,j4,b9,co,5698571468,bb,b8,iY,i0,be,hl,gK,4],p [b7,d3,t,r,b2,bv,q,d,j,dT,cB,ga,e,cN,b,g,A] [ef,-119516964,hk,jK,jl,bc,j4,b9,co,bb,b8,5698571468,iY,i0,hl,gK,4],p [b7,iw,t,r,b2,bv,q,d,j,dT,cB,cO,e,cN,b,g,A] [ef,-5658732480,hk,jK,jl,bc,j4,b9,co,bb,b8,39838988,iY,i0,hl,gK,4],p [b7,t,ba,b2,bv,q,d,j,dT,cB,e,ra,rb,cN,b,g,A] [ef,hk,jK,jl,bc,j4,b9,co,bb,b8,iY,5579054504,be,i0,hl,6156896600,4],p [l9,t,r,b2,i,q,d,b6,j,cB,xb,tf,dk,b,eo,g,A] [1800260404,hk,642022292,cM,3873081284,cV,b9,bc,co,b8,9798591,bb,be,hl,oj,3689384124,4],p [bx,bf,cC,i,q,d,c,j,hz,h2,ft,b,U,d6,bM,hH,A] [554391906,-341582337,775629583,429968531,dz,100,jj,hd,jE,jA,jD,438668109,1731864888,21000,596781549,596760549,1],p [bx,hI,t,q,d,f,c,j,cI,hz,h2,ft,g7,b,bq,g,A] [iT,2923733298,hf,dL,200,2025998752,dK,bX,1030828795,dF,dO,dD,1364454831,hh,cz,2744822264,2],p [bx,bf,hp,t,q,d,c,j,hz,h2,ft,b,U,bq,g,bM,A] [554391906,ef,807764748,198927183,dz,100,jj,hd,jE,jA,jD,239740926,936156156,775650583,397833366,g1,1],p [bx,d2,t,i,q,d,c,j,qX,cI,hz,h2,ft,b,bq,g,A] [iT,1872312312,hf,1559278467,dL,200,dK,bX,1949155532,ef,dF,dO,dD,hh,cz,795666732,2],p [h3,bx,hp,xF,r,bv,q,d,c,j,d4,et,b,bq,g,xG,A] [rE,2217567624,11749936008,5489728528,hi,bc,cV,b9,be,co,bb,b8,br,cM,gK,jb,4],p [h3,bx,tq,t,bv,i,d,c,j,hJ,d4,et,b,U,bq,g,A] [ef,2217567624,i0,hk,bc,3231058992,b9,be,co,cV,bb,b8,hl,3744624624,cM,gK,4],p [hm,y,t,o,cC,i,q,h,d,b6,cY,jR,I,c,j,b,b0] [-1076377848,498744943,16000,1218981800,1003889871,158513001,dW,bS,bV,bU,bR,bO,498760943,bP,dq,996558956,2],p [hm,y,t,o,cC,i,q,d,b6,cY,I,c,j,cL,gd,b,b0] [-1076377848,498744943,16000,1218981800,1003889871,158513001,dW,bV,bU,bR,498760943,bP,dq,bS,bO,996558956,2],p [rl,z,r,o,b3,h,f,w,c,bl,gd,tA,e,tz,b,l,b0] [-1360852886,1186487442,7227580192,6978362400,dc,dg,12064239976,1186583442,dH,db,da,dd,2586055521,dq,oL,3504267147,6],p [lm,t,b3,bt,i,h,c,j,W,iF,e,bW,b,l,U,yC,b0] [-304757450,dm,dc,db,4706190416,dg,dH,dw,da,8164849842,fJ,dd,eC,eD,5430433258,2437963600,6],p [lm,b3,bt,en,i,h,c,j,W,iF,e,bW,b,l,U,hH,b0] [-304749450,bV,bU,32000,2381384672,bS,bP,dq,bO,2721616614,ci,bR,ct,cH,jq,dm,2],p [z,hI,t,b3,bt,bh,h,f,c,j,W,e,bW,eU,l,g,b0] [1408962586,eH,2721648614,e9,e6,728498702,eh,5424522070,e3,iS,em,ey,ec,ci,h8,4034270642,4],p [lm,b3,bt,en,i,h,c,j,W,iF,bW,rn,b,U,bq,hH,b0] [-152374725,fe,fc,16000,1190692336,f3,eE,bu,f7,1360808307,ff,ek,fT,hQ,cH,ei,1]]
@[reducible] def c14:List FQ.C:=[p [z,hI,t,b3,bt,bh,h,f,c,j,W,bW,rn,eU,bq,g,b0] [1408962586,eH,2721648614,e9,e6,728498702,eh,5424522070,e3,iS,em,ec,273531716,ci,2458174196,4034270642,4],p [yG,b3,bt,i,h,c,j,W,iF,bW,b,U,d6,dh,g,b0] [ek,fe,fc,581193436,f3,eE,bu,f7,ci,ff,fT,hQ,ei,141794507,609498900,1],p [d2,il,b3,bt,i,q,h,e0,c,j,rQ,W,bW,eU,b,bq,b0] [6871034972,5443233228,e9,e6,4762833344,273531716,eh,eH,e3,iS,2721648614,em,ec,ci,fH,oN,4],p [d2,il,b3,bt,i,q,h,c,j,W,fk,bW,eU,b,rR,bq,b0] [-1010321856,5443233228,e9,e6,2324773744,273531716,eh,e3,iS,em,2438059600,ec,ci,fH,oN,oN,4],p [z,b2,b3,en,i,c,j,cL,bl,gd,fk,e,bW,eU,b,d6,b0] [16329699684,1468030936,eg,qK,14288308032,ed,332127300,e8,ee,dY,1407687148,qA,dZ,fJ,fg,5906491652,12],p [z,yH,b2,b3,en,i,h,c,j,bl,fk,e,bW,yI,b,d6,b0] [16329699684,dY,1468030936,eg,qK,14288308032,e8,ed,332127300,ee,1407687148,qA,dZ,fJ,fg,5906491652,12]]
@[reducible] def c15:List FQ.C:=[p [bd,cn,y,o,D,h,cG,f,w,x,c,V,bm,b5,ch,xB,b,B] [-20638497997,598558800,21101595697,110926335138,3465018180,207802142210,6270886350,156416362088,3447093881,52991875331,15677268850,3123537618,274066474,1444898964,1134465510,1957805758,26082153366,62],p [bd,cn,y,z,o,D,h,f,I,c,V,bm,b5,xQ,lf,b,du,B] [-372992707,cE,1489231818,1134465510,72235496,bE,bG,785158216,1543879042,bF,bD,bH,bB,dM,cE,ce,1637633602,2],p [bd,cn,y,r,bA,o,D,f,w,x,c,cm,V,bm,cj,ch,b,B] [-1078895902,fX,975575887,978902879,278263264,5640817164,cd,7545468401,1113450733,1390982647,bQ,ca,cc,cb,cf,bT,cA,4],p [bd,y,z,bA,o,D,h,cG,f,x,c,V,bm,b5,ch,dU,b,B] [rF,oH,q6,qG,ob,gN,gB,qC,oB,lF,jk,gM,gJ,gw,dn,fX,jC,12],p [bd,y,z,bA,o,D,cG,f,x,c,cm,V,bm,cj,ch,dU,b,B] [rF,oH,q6,qG,ob,gN,qC,oB,lF,jk,gB,gM,gJ,gw,dn,fX,jC,12],p [bd,y,z,D,i,q,h,I,c,V,bm,b5,dU,b,bo,h6,g,B] [rD,f5,oD,cd,o4,j5,ca,jQ,bQ,cc,cb,cf,37269340,cA,hg,q4,q5,4],p [bd,y,z,D,i,q,I,c,cm,V,bm,cj,dU,b,bo,h6,g,B] [rD,f5,oD,cd,o4,j5,jQ,bQ,ca,cc,cb,cf,37269340,cA,hg,q4,q5,4],p [bd,z,dl,o,D,h,f,w,c,V,bm,b5,e,iG,b,l,cu,B] [iQ,495489802,679489879,9952817434,jz,je,4275996582,6206468589,j8,ju,jt,j6,jm,hO,jn,he,2477059958,8],p [bd,z,o,D,ls,h,f,w,x,c,V,bm,b5,e,b,l,bo,B] [d7,eJ,oF,bE,bi,bG,ou,fS,2216850154,bF,bD,bH,bB,bz,ce,cF,f9,2],p [bd,r,o,D,fv,h,f,w,c,V,bm,b5,e,b,l,bo,bM,B] [d7,eJ,o3,bE,bi,bG,qv,838592152,bF,bD,bH,bB,bz,ce,cF,f9,203407586,2],p [bd,r,dl,o,D,eu,h,f,w,x,c,V,bm,b5,e,b,l,B] [d7,eJ,gD,j7,bE,bi,bG,iX,jH,635152564,bF,bD,bH,bB,bz,ce,cF,2],p [bd,y,r,o,D,fx,h,f,w,c,V,bm,b5,e,b,l,bo,B] [ev,220468472,f2,jp,cd,ii,ca,1822204372,1863531004,bQ,cc,cb,cf,1380571366,cA,1214116122,hY,4],p [bd,r,o,D,lw,h,f,w,x,c,V,bm,b5,e,b,l,bo,B] [iQ,2972549760,7584863192,jz,ii,je,4253308456,4167998952,304449856,j8,ju,jt,j6,jm,jn,he,hY,8],p [bd,r,o,D,f,w,x,c,cm,V,bm,cj,e,iG,b,l,bo,B] [d7,eJ,oF,bE,ou,fS,215872489,bF,bG,bD,bH,bB,bz,bi,ce,cF,f9,2],p [bd,o,D,hC,h,w,x,c,V,bm,b5,e,dv,b,l,cu,du,B] [iQ,7598946654,jz,jI,je,7876938072,95722063,j8,ju,jt,j6,jm,46361739,jn,he,2045314980,3911418,8],p [bd,y,o,D,hD,h,w,c,V,bm,b5,e,dv,b,l,cu,cS,B] [iQ,1959477012,4985006832,jz,jI,je,7226386680,j8,ju,jt,j6,1242602664,46361739,jn,909692176,2045314980,1867666367,8],p [bd,y,o,D,hE,h,w,c,V,bm,b5,e,dv,b,l,cu,cS,B] [rH,3918954024,9970013664,894198240,jI,53626359280,13143847740,4045746800,806074224,70726832,372877152,2485205328,158169759,6730878288,1819384352,2781704340,4062564139,16],p [bd,y,o,D,hF,h,w,c,V,bm,b5,e,dv,b,l,cu,cS,B] [-14058323162,14045526198,31093618788,2906144280,jI,174285667660,45008124990,13148677100,2619741228,229862204,1211850744,6767991696,334074444,21875354436,4604073524,12640084560,11648984278,52],p [bd,y,o,D,hG,h,w,c,V,bm,b5,e,dv,b,l,cu,cS,B] [-30279465272,27432678168,69790095648,6259387680,jI,375384514960,98551562280,28320227600,5642519568,495087824,2610140064,17396437296,779956908,47116148016,12735690464,26016558480,26801791948,112],p [bd,y,r,o,D,ls,h,x,c,V,bm,b5,e,b,l,bo,du,B] [d7,fS,eJ,1161112653,bE,bi,bG,289835707,bF,bD,bH,bB,317560281,ce,234332659,f9,1666836645,2],p [bd,r,o,D,fv,h,f,w,c,V,bm,b5,e,b,l,bo,cS,B] [d7,eJ,o3,bE,bi,bG,qv,fA,bF,bD,bH,bB,bz,ce,cF,f9,203407586,2],p [bd,r,o,D,eu,h,f,w,c,V,bm,b5,e,dv,b,l,cS,B] [ev,927234780,jp,cd,bi,ca,822227328,2643039576,bQ,cc,cb,cf,cv,bi,cA,d9,546575197,4],p [bd,r,o,D,fx,h,f,w,c,V,bm,b5,e,b,l,bo,cS,B] [ev,f2,jp,cd,ii,ca,1381267428,f5,bQ,cc,cb,cf,cv,cA,d9,hY,220468472,4],p [bd,y,o,D,i,q,h,f,I,c,V,bm,b5,dv,b,tT,g,B] [d7,cv,ql,bE,654462810,dM,bG,913415550,cv,bF,bD,bH,bB,bi,ce,qF,419248073,2]]
@[reducible] def c16:List FQ.C:=[p [bd,y,z,o,D,q,f,I,c,cm,V,bm,cj,dv,b,bo,g,B] [d7,cv,184097340,ql,bE,dM,1097512890,cv,bF,bG,bD,bH,bB,bi,ce,qF,235150733,2],p [bd,z,r,dl,o,D,h,f,w,c,V,bm,b5,e,iM,b,l,B] [d7,qp,lJ,gD,j7,bE,bG,iX,jH,bF,bD,bH,bB,bz,bi,ce,cF,2],p [bd,z,r,dl,o,D,f,w,c,cm,V,bm,cj,e,iM,b,l,B] [d7,qp,lJ,gD,j7,bE,iX,jH,bF,bG,bD,bH,bB,bz,bi,ce,cF,2],p [bd,o,D,hC,h,f,w,x,c,V,bm,b5,e,cT,b,l,cu,B] [rH,17060185704,894198240,o6,53626359280,2797350012,15753876144,4140014777,4045746800,806074224,70726832,372877152,6404159352,46361739,6730878288,5738338376,5481482130,16],p [bd,z,o,D,fv,h,f,w,x,c,V,bm,b5,e,b,l,bo,B] [d7,eJ,o3,bE,bi,bG,qv,fA,539729854,bF,bD,bH,bB,bz,ce,cF,f9,2],p [bd,z,o,D,eu,h,f,w,x,c,V,bm,b5,e,cT,b,l,B] [rJ,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,9710549069,5562901850,1108352058,97249394,512706084,8805719109,dN,9254957646,7890215267,22],p [bd,z,o,D,fx,h,f,w,x,c,V,bm,b5,e,b,l,bo,B] [ev,f2,jp,cd,ii,ca,1381267428,f5,1265806408,bQ,cc,cb,cf,cv,cA,d9,hY,4],p [bd,z,o,D,lw,h,f,w,x,c,V,bm,b5,e,b,l,bo,B] [iQ,2972549760,7584863192,jz,ii,je,4253308456,4167998952,3276999616,j8,ju,jt,j6,jm,jn,he,hY,8],p [bd,y,o,D,hD,h,w,c,V,bm,b5,e,cT,b,l,cu,bM,B] [rH,3918954024,9970013664,894198240,o6,53626359280,12803718881,4045746800,806074224,70726832,372877152,2485205328,46361739,6730878288,1819384352,5481482130,2576289259,16],p [bd,z,r,o,D,fv,h,f,w,c,V,bm,b5,e,b,l,bo,B] [d7,203407586,539729854,o3,bE,bi,bG,qv,fA,bF,bD,bH,bB,bz,ce,cF,f9,2],p [bd,r,o,D,eu,h,f,w,x,c,V,bm,b5,e,cT,b,l,B] [rJ,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,dN,9254957646,7890215267,22],p [bd,z,r,o,D,fx,h,f,w,c,V,bm,b5,e,b,l,bo,B] [ev,220468472,1265806408,jp,cd,ii,ca,1381267428,f5,bQ,cc,cb,cf,cv,cA,d9,hY,4],p [bd,r,o,D,hE,h,f,w,x,c,V,bm,b5,e,cT,b,l,B] [rJ,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,dN,9254957646,7890215267,22],p [bd,y,o,D,hF,h,w,c,V,bm,b5,e,cT,b,l,cu,bM,B] [-27035236850,28038548670,58767499380,qi,o6,oR,78029132120,oy,qd,q1,ot,11987447280,334074444,oX,7826066180,33816127560,13664561230,100],p [bd,y,o,D,hG,h,w,c,V,bm,b5,e,cT,b,l,cu,bM,B] [-56233292648,50946402312,129610177632,11624577120,o6,697142670640,165562073948,52594708400,10478964912,919448816,4847402976,32307669264,779956908,87501417744,23651996576,69486724680,30832945852,208],p [bd,y,z,D,i,q,I,c,cm,V,bm,cj,dU,cT,b,bo,g,B] [-26158084680,52099986900,69412122300,qi,38336883270,4161381100,24147981900,oy,oR,qd,q1,ot,175430434,1134454599,oX,88124911410,9530307335,100],p [bd,o,D,hC,h,f,w,x,c,V,bm,b5,e,cU,b,l,cu,B] [ev,4110507296,cd,40450097,ca,467528808,4247547296,706608043,bQ,cc,cb,cf,cv,15453913,cA,d9,f2,4],p [bd,z,o,D,eu,h,f,w,x,c,V,bm,b5,e,cU,b,l,B] [ev,f2,hg,cd,39132807,ca,2499347628,f5,2001875873,bQ,cc,cb,cf,cv,16771203,cA,d9,4],p [bd,y,o,D,hD,h,w,c,V,bm,b5,e,cU,b,l,cu,bM,B] [ev,979738506,2492503416,cd,40450097,ca,3336151459,bQ,cc,cb,cf,621301332,15453913,cA,454846088,f2,740659271,4],p [bd,r,o,D,eu,h,f,w,x,c,V,bm,b5,e,cU,b,l,B] [ev,f2,hg,cd,39132807,ca,2499347628,f5,515600993,bQ,cc,cb,cf,cv,16771203,cA,d9,4],p [bd,r,o,D,hE,h,f,w,x,c,V,bm,b5,e,cU,b,l,B] [ev,f2,hg,cd,39132807,ca,2499347628,f5,515600993,bQ,cc,cb,cf,cv,16771203,cA,d9,4],p [bd,y,o,D,hF,h,w,c,V,bm,b5,e,cU,b,l,cu,bM,B] [-20546780006,21042037434,44930559084,4247441640,121350291,254725206580,62375625296,19217297300,3828852564,335952452,1771166472,9377719488,334074444,31971671868,6215069852,28239222720,12656772754,76],p [bd,y,o,D,hG,h,w,c,V,bm,b5,e,cU,b,l,cu,bM,B] [-43256378960,39189540240,99700136640,8941982400,121350291,536263592800,134255060300,40457468000,8060742240,707268320,3728771520,24852053280,779956908,67308782880,18193843520,59450995200,28817368900,160],p [bd,y,z,o,D,i,q,I,c,cm,V,bm,cj,cU,b,bo,g,B] [d7,fA,1322744850,32748798,bE,579607410,dM,fS,bF,bG,bD,bH,bB,bi,ce,1956640350,214583423,2]]
@[reducible] def c17:List FQ.C:=[p [fy,cn,y,z,o,D,h,f,c,V,cj,gh,ch,lf,b,bM,du,B] [-1078895902,fX,1392970783,978902879,1600954377,cd,ca,22269355,bQ,cc,cf,cb,bT,278263264,cA,1252582365,3483336259,4],p [fy,y,z,bA,o,D,h,cG,f,x,c,V,cj,gh,ch,dU,b,B] [rF,oH,q6,qG,ob,gN,gB,qC,oB,lF,jk,gM,gw,gJ,dn,fX,jC,12],p [fy,y,z,D,i,q,h,I,c,V,cj,gh,dU,b,bo,h6,g,B] [rD,f5,oD,cd,o4,j5,ca,jQ,bQ,cc,cf,cb,37269340,cA,hg,q4,q5,4],p [fy,r,o,D,h,f,w,x,c,V,cj,gh,e,iG,b,l,bo,B] [d7,eJ,oF,bE,bG,ou,fS,215872489,bF,bD,bB,bH,bz,bi,ce,cF,f9,2],p [fy,y,z,o,D,q,h,f,I,c,V,cj,gh,dv,b,bo,g,B] [d7,cv,184097340,ql,bE,dM,bG,1097512890,cv,bF,bD,bB,bH,bi,ce,qF,235150733,2],p [fy,z,r,dl,o,D,h,f,w,c,V,cj,gh,e,iM,b,l,B] [d7,qp,lJ,gD,j7,bE,bG,iX,jH,bF,bD,bB,bH,bz,bi,ce,cF,2],p [fy,y,z,D,i,q,h,I,c,V,cj,gh,dU,cT,b,bo,g,B] [-26158084680,52099986900,69412122300,qi,38336883270,4161381100,oR,24147981900,oy,qd,ot,q1,175430434,1134454599,oX,88124911410,9530307335,100],p [fy,y,z,o,D,i,q,h,I,c,V,cj,gh,cU,b,bo,g,B] [d7,fA,1322744850,32748798,bE,579607410,dM,bG,fS,bF,bD,bB,bH,bi,ce,1956640350,214583423,2],p [cn,y,z,o,D,h,f,c,gi,V,cj,fz,ch,lf,b,bM,du,B] [fX,1392970783,978902879,1600954377,cd,ca,22269355,bQ,cb,cc,cf,1078895902,bT,278263264,cA,1252582365,3483336259,4],p [y,z,bA,o,D,h,cG,f,x,c,gi,V,cj,fz,ch,dU,b,B] [oH,q6,qG,ob,gN,gB,qC,oB,lF,jk,gJ,gM,gw,3517464542,dn,fX,jC,12],p [y,z,D,i,q,h,I,c,gi,V,cj,fz,dU,b,bo,h6,g,B] [f5,oD,cd,o4,j5,ca,jQ,bQ,cb,cc,cf,2029517373,37269340,cA,hg,q4,q5,4],p [r,o,D,h,f,w,x,c,gi,V,cj,e,fz,iG,b,l,bo,B] [eJ,oF,bE,bG,ou,fS,215872489,bF,bH,bD,bB,bz,i6,bi,ce,cF,f9,2],p [y,z,o,D,q,h,f,I,c,gi,V,cj,fz,dv,b,bo,g,B] [cv,184097340,ql,bE,dM,bG,1097512890,cv,bF,bH,bD,bB,i6,bi,ce,qF,235150733,2],p [z,r,dl,o,D,h,f,w,c,gi,V,cj,e,fz,iM,b,l,B] [qp,lJ,gD,j7,bE,bG,iX,jH,bF,bH,bD,bB,bz,i6,bi,ce,cF,2],p [y,z,D,i,q,h,I,c,gi,V,cj,fz,dU,cT,b,bo,g,B] [52099986900,69412122300,qi,38336883270,4161381100,oR,24147981900,oy,q1,qd,ot,26158084680,175430434,1134454599,oX,88124911410,9530307335,100],p [y,z,o,D,i,q,h,I,c,gi,V,cj,fz,cU,b,bo,g,B] [fA,1322744850,32748798,bE,579607410,dM,bG,fS,bF,bH,bD,bB,i6,bi,ce,1956640350,214583423,2],p [cn,z,t,gj,dl,D,bw,h,c,b5,e,bW,eX,b,l,U,g,B] [hO,979940928,1177182072,8199483396,4155645708,cd,cc,ca,bQ,cf,cv,cb,1839431347,505537500,d9,1255814628,4411924720,4],p [t,gj,dl,D,bw,i,h,c,b5,e,bW,eX,dv,b,l,U,g,B] [953566032,9988411716,4155645708,cd,cc,585371352,ca,bQ,cf,cv,cb,1839431347,cE,729153540,d9,3130219716,5224153618,4],p [t,gj,dl,D,bw,i,h,c,b5,e,bW,eX,cT,b,l,U,g,B] [569956366,5460072608,1611956104,bE,bD,106338976,bG,bF,bB,bz,bH,1082769036,bi,271403420,cF,1192416458,2612076809,2],p [z,t,gj,dl,D,bw,h,c,b5,e,bW,eX,cU,b,l,U,g,B] [160015448,1326259432,10733798516,3410258908,cd,cc,ca,bQ,cf,cv,cb,2212124747,cE,356460140,d9,1479430668,5064138170,4],p [D,bw,i,h,c,iO,iP,b5,iN,bW,eX,ch,b,tY,U,d6,g,B] [cd,cc,1197117600,ca,bQ,6926139720,559040100,cf,jQ,cb,559040101,hO,cA,280776836,6944483844,9010139196,3978714292,4],p [jS,rS,t,r,b2,bw,i,q,d,j,cm,bK,w5,cN,di,b,g,J] [cr,cp,1,935601038,bz,cs,769784579,bT,cq,bi,1089860361,cw,575414496,800519920,bN,420679892,e5,1],p [jS,t,r,b2,bw,qS,i,q,d,j,cm,bK,bY,cN,di,b,g,J] [cr,dx,fF,bz,cs,47951208,hc,bT,cq,bi,1473470025,cw,cp,g2,bN,dy,e5,1],p [bd,t,r,b2,bw,i,q,d,cY,j,cm,dR,bY,cN,di,b,g,J] [lB,dx,fF,bz,cs,hc,bT,cq,cw,bi,1473470025,cr,cp,g2,bN,dy,e5,1]]
@[reducible] def c18:List FQ.C:=[p [bd,d3,t,r,b2,bw,i,q,d,j,dR,bK,bY,g3,cN,b,g,J] [lB,-252859175,dx,fF,bz,cs,hc,bT,cq,bi,cr,cw,cp,1473470025,g2,dy,e5,1],p [bd,eK,t,r,b2,bw,i,q,d,j,dR,bK,bY,cO,cN,b,g,J] [-104069781,-4167550900,fU,505145130,hb,eB,7695753,dn,ew,dN,e4,ez,eI,bN,fb,fW,oW,3],p [bd,t,r,b2,bw,i,q,d,j,dR,bK,bY,qT,jT,cN,b,g,J] [lB,dx,fF,bz,cs,hc,bT,cq,bi,cr,cw,cp,1220610850,bN,g2,dy,e5,1],p [jU,t,b2,i,q,d,b6,I,j,bK,bY,wa,rT,di,b,eo,g,J] [481145273,dx,ij,ic,bT,cq,cs,fF,bi,cw,cp,47951208,cr,bN,dy,511179479,894768144,1],p [bZ,bf,t,b2,i,q,d,I,c,j,gR,wo,fo,g4,dt,b,g,J] [fi,gk,dx,ij,ic,bT,cq,fF,bN,bi,cw,g2,cs,cp,cr,dy,383588665,1],p [bZ,bf,cC,q,d,w,I,c,j,g5,gS,gT,dt,b,U,bM,hH,J] [fi,-522369374,1210117959,bT,cq,21001,409598040,bN,bi,cp,cw,cs,cr,jx,1736120961,165795458,fU,1],p [bZ,hI,t,q,d,f,c,j,g5,gS,cI,gT,dt,g7,b,bq,g,J] [fi,lV,261184687,bT,cq,1015747875,bN,bi,cp,cw,426782522,cs,cr,592598981,159495206,bz,e5,1],p [bZ,bf,hp,t,q,d,c,j,g5,gS,gT,dt,b,U,bq,g,bM,J] [fi,gk,ic,dx,bT,cq,bN,bi,cp,cw,cs,cr,dy,ij,bz,383588665,g2,1],p [bZ,d2,bf,t,i,q,d,c,j,g5,qX,gS,gT,dt,b,bq,g,J] [fi,ij,gk,dx,ic,bT,cq,bN,bi,cp,g2,cw,cs,cr,dy,bz,383588665,1],p [qZ,bZ,wH,t,bw,i,q,d,cY,c,j,io,r0,b,U,bq,g,J] [lB,fi,g2,dx,cs,ic,bT,cq,cw,bN,bi,cp,cr,dy,ij,bz,e5,1],p [l8,te,hy,t,bA,bv,i,q,d,f,I,j,ck,hn,dk,b,g,A] [dE,dP,iV,hj,iV,dG,qE,qB,dI,8565054328,hS,df,12899613084,954519637,dr,qI,oA,20],p [l8,hy,t,bA,bv,i,q,d,cG,f,j,ck,cB,hn,dk,b,g,A] [fN,jr,ja,h9,fO,jc,fK,6000,hS,jG,dX,38698839252,fM,5700487731,o7,jf,jP,60],p [b7,hy,t,bA,bv,i,q,d,cG,f,j,ck,dT,cB,dk,b,g,A] [ej,jr,ja,h9,fO,jc,fK,6000,hS,jG,dX,38698839252,fN,fM,o7,jf,jP,60],p [b7,d3,hy,t,bA,bv,i,q,d,cG,f,j,dT,cB,ga,b,g,A] [ej,rB,jr,ja,h9,fO,jc,fK,6000,hS,jG,dX,fN,fM,38698839252,jf,jP,60],p [b7,iw,hy,t,bA,bv,i,q,d,cG,f,j,dT,cB,cO,b,g,A] [ej,-38101254432,jr,ja,h9,fO,jc,fK,6000,hS,jG,dX,fN,fM,dr,jf,jP,60],p [b7,hy,t,bA,bv,i,q,d,cG,f,j,dT,cB,ra,rb,b,g,A] [ej,jr,ja,h9,fO,jc,fK,6000,hS,jG,dX,fN,fM,36906084792,o7,jf,jP,60],p [cn,l9,r,bA,b2,bv,i,q,d,cB,fs,tf,dk,b,eo,g,fl,A] [co,558338440,4047963836,co,2767942408,bc,5412287744,cV,b9,b8,630759573,bb,be,br,oj,4819752780,oT,4],p [cn,l9,r,bA,b2,bv,i,q,d,cJ,cB,xe,dk,b,eo,g,fl,A] [co,558338440,4047963836,co,2767942408,bc,5412287744,cV,b9,bb,b8,564709953,be,br,oj,4819752780,oT,4],p [cn,l9,r,bA,b2,bv,bh,q,d,dT,cB,ix,dk,b,eo,g,fl,A] [co,558338440,4047963836,co,2767942408,bc,5412287744,cV,b9,bb,b8,564709953,be,7166960180,oj,4819752780,oT,4],p [t,ba,b2,i,d,b6,c,j,ck,iy,tg,e,cI,iz,b,xg,g,A] [hf,485358802,cy,95481737,200,dF,dK,bX,2789527252,dO,dD,dL,ef,g1,hh,g1,3230181066,2],p [t,ba,b2,i,d,c,j,ck,et,la,th,e,cI,iz,b,xj,g,A] [hf,485358802,cy,95481737,200,dK,bX,2789527252,dO,dF,dD,dL,ef,g1,hh,g1,3230181066,2],p [bx,t,ba,b2,i,d,c,j,et,la,e,cI,ft,iz,b,rd,g,A] [iT,hf,485358802,cy,95481737,200,dK,bX,dO,dF,dL,ef,dD,g1,hh,g1,3230181066,2],p [bx,bf,r,cC,d,c,j,iO,iP,hz,h2,ft,ch,b,U,d6,g,A] [iT,921225564,169278380,1140432026,200,dK,35233197,2220735948,102717285,dF,dO,dD,20543457,ie,3294451396,2426170518,1501672953,2],p [bx,d2,t,r,q,d,c,j,cI,hz,h2,ft,iz,b,rd,bq,g,A] [iT,1482435247,hf,389877065,dL,200,dK,bX,ef,dF,dO,dD,g1,hh,g1,cz,2744822264,2]]
@[reducible] def c19:List FQ.C:=[p [fr,bn,t,bA,qY,gc,bh,d,b6,f,c,j,ck,cB,xu,e,g,A] [10677780121,-50428774684,4691474852,19417349140,jJ,31011425544,29866204784,8400,4644523884,16752300132,2509856244,2342619468,54288629264,3971700348,462347340,3451300776,84271109544,84],p [re,bx,bn,xy,t,gc,bv,i,q,d,c,j,iy,cP,U,bq,g,A] [88060746,389561034,-359611389,1349803217,158113440,359611389,dF,1375788570,dL,200,dK,bX,dO,dD,1392830460,cz,2385210875,2],p [re,bx,ld,d2,bn,cn,ba,bv,i,q,d,c,iy,cP,xC,b,bq,A] [-564709953,9669099408,3614212584,2197629888,oT,co,4729829664,bc,6094153572,cV,b9,be,b8,bb,10107920884,br,cM,4],p [re,bn,t,b2,bv,i,d,c,j,hJ,ck,iP,iy,cP,b,dh,g,A] [2230410677,rA,hj,3129878864,dG,qE,dI,dr,df,qB,12302028264,iV,dP,dE,qI,12383132796,oA,20],p [xD,bn,t,bA,gc,i,bh,d,b6,f,c,j,ck,e1,bg,e,g,A] [ej,lC,ov,lR,ol,jJ,oa,6000,fO,q3,o7,dX,36906084792,fM,fN,fK,qo,60],p [h3,bx,bn,tq,bv,i,q,d,c,j,d4,et,b,cu,U,bq,g,A] [rE,6991820016,jb,hj,bc,4822476456,cV,b9,be,co,bb,b8,br,jb,hi,cM,gK,4],p [h3,bn,t,bv,i,q,d,c,j,xI,ck,d4,et,b,U,bq,g,A] [2230410677,rA,hj,dG,qE,qB,dI,dr,df,iV,12302028264,dE,dP,qI,3129878864,h9,oA,20],p [h3,bn,cn,t,r,bv,bh,q,d,f,c,ck,d4,et,xJ,bq,g,A] [4121892055,-12141146424,co,9373204016,495216240,bc,7618531580,cV,b9,18807873020,be,22064725224,bb,b8,12252699732,cM,29883490684,4],p [h3,bx,ld,d2,bn,xR,bv,i,q,d,c,j,d4,et,b,bq,g,A] [rE,6991820016,jb,hi,jb,hj,bc,4822476456,cV,b9,be,co,bb,b8,br,cM,gK,4],p [h3,bn,t,b2,bv,i,d,c,j,hJ,ck,iP,d4,et,b,dh,g,A] [2230410677,rA,hj,3129878864,dG,qE,dI,dr,df,qB,12302028264,iV,dE,dP,qI,12383132796,oA,20],p [cK,bx,bn,cQ,hp,d,b6,c,cR,cJ,eT,ch,lg,e2,U,bq,g,A] [-1457136417,9014806128,9080324676,2840852712,3409149540,b9,bc,be,b8,bb,ea,co,oE,br,hi,jd,103956024,4],p [cK,bx,bn,cQ,h4,y6,d,b6,c,cR,cJ,ch,lg,b,U,bq,g,A] [-4371409251,oq,27240974028,9516092762,1982827434,2980603878,cZ,d1,dJ,cW,cX,fP,845596728,7246844742,20782378656,7652401212,5279541202,12],p [cK,bx,bn,h4,iB,d,b6,c,cR,cJ,ch,lg,b,U,bq,g,y9,A] [14186540865,53201699560,h9,197149676496,194514390220,4000,2211678040,1195169640,1891285880,220165400,cM,10766932768,214696400856,69274595520,21533865536,39383433620,ea,40],p [cK,bx,bn,cQ,i,d,b6,c,cR,cJ,eT,ch,ya,e2,U,bq,g,A] [-1457136417,9014806128,9080324676,2840852712,3409149540,b9,bc,be,b8,bb,ea,co,oE,br,hi,jd,103956024,4],p [cK,bx,bn,cn,d,b6,f,c,cR,cJ,eT,ch,e2,ts,yb,bq,bJ,A] [-9030349665,47188701048,19159215276,oE,1600,884671216,74127962592,478067856,756514352,88066160,20854974256,cV,7018689744,18055611420,21826914420,10766932768,25459450200,16],p [cK,bx,bn,cn,tt,i,d,b6,cG,c,cR,cJ,ch,e2,U,bq,g,A] [1561907971,437138296,-1998998476,140932788,13394874004,12729725100,800,i3,jd,hT,hZ,i2,dL,js,13854919104,5383466384,10427487128,8],p [cK,bx,bn,cQ,cn,tu,yc,d,b6,c,cR,cJ,ch,e2,U,bq,g,A] [-2631546363,13791011144,16801796700,6616321282,187064466,3850535322,24334716,cZ,d1,dJ,cW,cX,123260742,de,20782378656,8075199576,9049244126,12],p [cK,bx,bn,h4,iB,d,b6,c,cR,cJ,eT,ch,lg,b,U,bq,g,A] [673503117,3333100704,df,10177035240,8522558136,b9,bc,be,b8,bb,ea,co,oE,11931707676,hi,jd,2944808736,4],p [cK,bx,bn,cn,iB,tv,d,b6,c,cR,cJ,eT,e2,U,bq,g,yf,A] [12843386241,81898894128,6577148892,6577148892,146349549888,5094777336,12400,6856201924,3705025884,5862986228,682512740,83026374508,54394845516,214751246112,96180672292,80575456968,3118996344,124],p [cK,bx,bn,cn,h4,iB,d,b6,c,cR,cJ,eT,ch,b,U,bq,g,A] [462103935,2769369552,hV,i9,4610190114,5422036800,b9,bc,be,b8,bb,jd,dz,6364862550,hi,2691733192,2662943160,4],p [cK,bx,bn,cQ,cn,tw,tv,d,b6,c,cR,cJ,eT,e2,U,bq,g,A] [-11363692773,99542126096,75269786292,24391591648,2095011348,247608120,3451300776,8400,4644523884,2509856244,3971700348,462347340,60964626276,36848121156,145476650592,65154648972,27831305816,84],p [cK,bx,bn,h4,iB,tw,d,b6,c,cR,cJ,eT,ch,b,U,bq,g,A] [818508279,5256873528,410869140,13589296656,9293812932,140932788,800,i3,hT,hZ,i2,5383466384,dL,17098641528,13854919104,5383466384,5184953532,8],p [cK,bx,bn,cn,r,ba,d,b6,c,cR,cJ,yi,h0,ch,b,U,dh,A] [rL,7106998992,hV,i9,221567766,590278920,b9,bc,be,b8,bb,3635207764,1084407360,dz,br,6115612866,2691733192,4],p [cK,bx,bn,cQ,ba,d,b6,c,cR,cJ,eT,e,h5,b,l,ts,U,A] [cD,7904885664,4618192356,887266668,181943016,b9,bc,be,b8,bb,4784320876,cz,bX,br,cy,1398625812,6745516536,4]]
@[reducible] def c20:List FQ.C:=[p [cK,bx,bn,r,tx,d,b6,f,c,cR,cJ,e,h5,b,l,g,yj,A] [-8933934197,47566348120,22674390248,31265313156,14082059388,b9,bc,24337853604,be,b8,bb,cz,859233086,br,cy,19571703916,1606912864,4],p [cK,bx,bn,tu,yk,r,d,b6,c,cR,cJ,e,iC,b,l,U,g,A] [-1024810011,5221750600,-715476136,8592330860,fP,1286280080,cZ,d1,dJ,cW,cX,eG,hj,de,eF,11619243852,715224136,12],p [cK,bx,ld,d2,bn,r,q,d,b6,c,cR,cJ,h5,b,bq,g,bJ,A] [-2698109631,j1,2073356564,-22317654800,3746656184,2668349920,qa,cZ,d1,dJ,cW,cX,e7,de,qN,16468933584,10107920884,12],p [cK,bx,bn,tt,i,d,b6,cG,c,cR,cJ,e,lh,e2,l,U,g,A] [1564890277,460996744,-1987069252,13454520124,12931191168,800,i3,g0,hT,hZ,i2,cM,co,js,oC,16085985264,15441421376,8],p [cK,bx,bn,cQ,ba,d,b6,f,c,cR,cJ,e,li,lj,b,l,g,A] [-4371409251,oq,oQ,lM,oM,cZ,d1,qM,dJ,cW,cX,eG,qm,fP,de,eF,lT,12],p [bx,bn,cQ,cn,r,bA,b2,bv,d,c,cB,lk,ix,ch,b,g,bJ,A] [42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,1702157292,198148860,8040647385,369782226,15792051924,31530660946,9398559752,36],p [bx,bn,r,bv,d,f,c,cB,lk,e,ix,iC,h5,b,l,g,bJ,A] [j1,3746656184,q8,d1,cZ,18170941672,dJ,cW,cX,eG,jg,2073356564,e7,de,eF,12322220456,8034564320,12],p [bx,bn,cQ,ba,bv,d,c,cB,lk,e,h0,ix,lh,b,l,g,bJ,A] [j1,1193311770,955537130,q8,d1,cZ,dJ,cW,cX,eG,2232209337,jg,e7,de,eF,22483882744,4846817853,12],p [bx,bn,cQ,ba,bv,d,f,c,cB,lk,e,ix,li,lj,b,l,g,A] [oq,oQ,lM,oM,d1,cZ,qM,dJ,cW,cX,eG,4371409251,qm,fP,de,eF,lT,12],p [bx,bn,cQ,cn,r,bA,b2,bv,d,c,dT,cB,ll,ch,b,g,bJ,A] [42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,198148860,1702157292,8040647385,369782226,15792051924,31530660946,9398559752,36],p [bx,bn,r,bv,d,f,c,dT,cB,e,ll,iC,h5,b,l,g,bJ,A] [j1,3746656184,q8,d1,cZ,18170941672,dJ,cX,cW,eG,jg,2073356564,e7,de,eF,12322220456,8034564320,12],p [bx,bn,cQ,ba,bv,d,c,dT,cB,e,h0,ll,lh,b,l,g,bJ,A] [j1,1193311770,955537130,q8,d1,cZ,dJ,cX,cW,eG,2232209337,jg,e7,de,eF,22483882744,4846817853,12],p [bx,bn,cQ,ba,bv,d,f,c,dT,cB,e,ll,li,lj,b,l,g,A] [oq,oQ,lM,oM,d1,cZ,qM,dJ,cX,cW,eG,4371409251,qm,fP,de,eF,lT,12],p [h7,bn,d3,t,bA,gc,bv,i,bh,d,f,j,e1,bg,e,yo,g,A] [-38698839252,lC,rB,ov,lR,ol,fO,jJ,oa,6000,q3,dX,fM,fN,fK,ej,qo,60],p [yp,h7,bn,d3,t,bA,gc,i,bh,d,b6,f,j,e1,bg,e,g,A] [ej,-38698839252,lC,rB,ov,lR,ol,jJ,oa,6000,fO,q3,dX,fM,fN,fK,qo,60],p [h7,bn,d3,cQ,cn,r,bA,bv,d,e1,bg,iD,ch,b,U,g,bJ,A] [13692030556,14824878464,lD,5562969588,211399182,5127273250,2691733192,d1,cZ,cW,cX,2680215795,123260742,de,3887632902,10078261104,2268934828,12],p [h7,bn,d3,r,bv,tx,d,f,e1,bg,iD,e,iC,h5,b,l,yq,A] [142340493468,68023170744,lD,132939347300,d1,22674474248,cZ,131728672560,cW,cX,26801802591,eG,19571703916,2577699258,de,eF,4820738592,12],p [h7,bn,d3,yr,bA,bv,q,d,I,e1,bg,iD,iC,h5,b,g,bJ,A] [404672589476,-29498303192,-26413249044,22912648156,475549622628,48878084684,36320831976,88400,740973752512,41797417948,4865655340,84197502037,437348154876,870316456,387782608356,338515130936,154517695872,884],p [h7,bn,d3,cQ,bv,d,cG,t9,e1,bg,iD,e,lh,b,l,U,g,A] [13787464348,17201176308,lD,6727260062,d1,cZ,1307304258,3024505371,cW,cX,jg,eG,e7,de,eF,27153483267,25508388115,12],p [h7,bn,d3,cQ,ba,bv,d,f,e1,bg,iD,e,li,lj,b,l,g,A] [22711728988,oQ,lD,lM,oM,d1,cZ,qM,cW,cX,4371409251,eG,qm,fP,de,eF,lT,12],p [iw,bn,t,bA,gc,bv,i,bh,d,f,j,e1,bg,cO,e,ys,g,A] [-38101254432,lC,ov,lR,ol,fO,jJ,oa,6000,q3,dX,fM,fN,dr,fK,ej,qo,60],p [yt,iw,bn,cQ,t,bA,gc,i,bh,d,b6,j,e1,bg,cO,e,g,A] [7357493661,-42137586512,-38069850834,1119974627,2226374859,16643442120,24786332595,9204301218,20214936201,7200,3981020472,2007959544,3404314584,396297720,717101784,2958257808,72907294282,72],p [iw,bn,cQ,cn,r,bA,bv,q,d,cG,e1,bg,yu,cO,b,g,bJ,A] [59866957696,65019350288,28766856372,2342619468,70871500492,21718216324,4644523884,3451300776,8400,1905621972,3971700348,462347340,11858909013,836618748,36848121156,84173059248,13221733444,84],p [bn,cQ,t,bA,gc,bv,i,d,j,e1,bg,e,ra,rb,b,g,bJ,A] [-2879958730,2008323467,742124953,5547814040,3357115091,1327006824,9806412473,2400,669319848,1134771528,132099240,986085936,487805584,717101784,3071679481,27572428610,4904995774,24]]
@[reducible] def c21:List FQ.C:=[p [bj,yv,r,o,b3,h,f,x,c,j,bl,bs,W,e,lf,b,l,b0] [-1771721276,ci,31143917629,8732123870,bV,bS,45172647883,6761816663,bP,dq,bU,bR,bO,ci,ci,ct,cH,2],p [bj,y,z,b3,i,q,h,I,c,bl,bs,W,dU,b,bo,h6,g,b0] [-1552721743,1423609971,2306056287,gp,230172645,gs,gE,593291721,ib,go,gr,gO,bu,1494862434,3074022075,3489181200,214372288,3],p [bj,r,o,b3,h,f,w,x,c,bl,bs,W,e,iG,b,l,cu,b0] [d8,553604178,ji,bV,bS,2323873792,gQ,296436061,bP,bU,bR,bO,ci,bu,ct,cH,d0,2],p [bj,z,o,b3,ls,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [d8,gP,ji,bV,bu,bS,2600646542,395527814,2372290364,bP,bU,bR,bO,ci,ct,cH,d0,2],p [bj,y,r,o,b3,fv,q,h,f,I,c,bl,bs,W,b,bo,du,b0] [d8,gQ,gP,942225050,bV,bu,dW,bS,1177456170,395527814,bP,bU,bR,bO,ct,d0,830350250,2],p [bj,r,dl,o,b3,eu,h,f,w,x,c,bl,bs,W,e,b,l,b0] [d8,gP,415159125,2049348050,bV,bu,bS,1493555542,533914189,711595186,bP,bU,bR,bO,ci,ct,cH,2],p [bj,y,r,o,b3,fx,h,f,w,c,bl,bs,W,e,b,l,bo,b0] [hL,lY,i5,hN,eg,bu,e8,5957646020,5535647000,ed,ee,dZ,dY,4349063558,fg,3528468410,fB,12],p [bj,r,o,b3,lw,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [rK,9964523136,23485085600,lH,bu,oS,15708484504,11388879768,1896596232,qt,qL,j2,qn,qK,lI,7374522588,fB,24],p [bj,y,o,b3,i,q,h,w,I,c,bl,bs,W,dv,b,cu,cS,b0] [d8,1052274443,665484300,bV,553486822,dW,bS,2110980871,601930072,bP,bU,bR,bO,bu,ct,830318250,865471496,2],p [bj,r,o,b3,ls,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [d8,gP,ji,bV,bu,bS,2600646542,395527814,1541913436,bP,bU,bR,bO,ci,ct,cH,d0,2],p [bj,r,o,b3,fv,h,f,w,c,bl,bs,W,e,b,l,bo,cS,b0] [d8,gP,hR,bV,bu,bS,qO,gQ,bP,bU,bR,bO,ci,ct,cH,d0,118723064,2],p [bj,r,o,b3,eu,h,f,w,c,bl,bs,W,e,dv,b,l,cS,b0] [lA,1107208356,3545150600,e9,bu,eh,1326474584,2451692128,e3,e6,ec,em,ey,bu,fH,h8,375832503,4],p [bj,r,o,b3,fx,h,f,w,c,bl,bs,W,e,b,l,bo,cS,b0] [hL,i5,hN,eg,bu,e8,qj,5694439884,ed,ee,dZ,dY,gF,fg,gz,fB,lY,12],p [bj,y,o,b3,i,q,h,f,I,c,bl,bs,W,dv,b,tT,g,b0] [d8,ey,665484300,bV,553486822,dW,bS,900688742,ey,bP,bU,bR,bO,bu,ct,830318250,415127125,2],p [bj,z,dl,o,b3,h,f,w,x,c,bl,bs,W,e,iM,b,l,b0] [d8,gP,415159125,2049348050,bV,bS,1493555542,533914189,296494739,bP,bU,bR,bO,ci,bu,ct,cH,2],p [bj,o,b3,hC,h,f,w,x,c,bl,bs,W,e,cT,b,l,cu,b0] [-21835008480,81970401320,3967818640,qD,11931526400,9914324980,82251266800,16004192755,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,80],p [bj,z,r,o,b3,fv,h,f,w,c,bl,bs,W,e,b,l,bo,b0] [d8,118723064,711653864,hR,bV,bu,bS,qO,gQ,bP,bU,bR,bO,ci,ct,cH,d0,2],p [bj,r,o,b3,eu,h,f,w,x,c,bl,bs,W,e,cT,b,l,b0] [-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,el,10962324516,6759979039,22],p [bj,r,o,b3,fx,h,f,w,c,bl,bs,W,e,b,l,bo,bM,b0] [hL,i5,hN,eg,bu,e8,qj,5535647000,ed,ee,dZ,dY,gF,fg,gz,fB,lY,12],p [bj,o,b3,hD,h,w,c,bl,bs,W,e,cT,b,l,cu,U,bM,b0] [-21835008480,48758844880,3967818640,qD,11931526400,65043903115,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,39903009680,33813141905,80],p [bj,z,r,o,b3,fx,h,f,w,c,bl,bs,W,e,b,l,bo,b0] [hL,lY,4823468684,hN,eg,bu,e8,qj,5694439884,ed,ee,dZ,dY,gF,fg,gz,fB,12],p [bj,r,o,b3,hE,h,f,w,x,c,bl,bs,W,e,cT,b,l,b0] [-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,el,10962324516,6759979039,22],p [bj,o,b3,hF,h,w,c,bl,bs,W,e,cT,b,l,cu,U,bM,b0] [-136468803000,288137002280,24798866500,qD,74572040000,397183644220,136792563000,19304004000,2971249000,12428665000,187827351750,1937585284,249143739000,153635887250,188218379160,282605366940,216521442600,500],p [bj,o,b3,hG,h,w,c,bl,bs,W,e,cT,b,l,cu,U,bM,b0] [-283855110240,633864983440,51581642320,qD,155109843200,841419295940,284528531040,40152328320,6180197920,25851623200,390680891640,4428716068,518218977120,319562645480,387508841880,518739125840,427116511100,1040]]
@[reducible] def c22:List FQ.C:=[p [bj,ld,d2,il,b3,i,q,h,e0,c,yw,bl,bs,W,cT,b,bq,b0] [d8,2214182000,jq,2583230239,bV,1218971122,dW,bS,441606700,bP,4935830614,bU,bR,bO,bu,ct,ey,2],p [bj,y,b3,hC,i,q,h,w,I,x,c,bl,bs,W,b,bo,iE,b0] [d8,1994531493,bV,bu,2049289372,dW,bS,1280662621,2486444172,656778629,bP,bU,bR,bO,ct,d0,ji,2],p [bj,y,cC,b3,hD,q,h,w,I,x,c,bl,bs,W,b,bo,iE,b0] [d8,hQ,942198372,bV,bu,dW,bS,61691499,2875097044,768658751,bP,bU,bR,bO,ct,d0,hR,2],p [bj,y,b3,hE,i,q,h,cG,w,I,x,c,bl,bs,W,b,iE,b0] [d8,hQ,bV,bu,1218971122,dW,bS,830318250,450344371,1932898672,380005879,bP,bU,bR,bO,ct,ji,2],p [bj,y,cC,b3,hF,q,h,w,I,x,c,bl,bs,W,b,bo,iE,b0] [hL,10306552458,5653190232,eg,bu,qA,e8,370148994,17250582264,5165498006,ed,ee,dZ,dY,fg,fB,hN,12],p [bj,y,cC,b3,hG,q,h,w,I,x,c,bl,bs,W,b,bo,iE,b0] [rK,20613104916,13520562464,lH,bu,1641190296,oS,740297988,36715346528,12545178012,qt,qL,j2,qn,lI,fB,23485085600,24],p [bj,o,b3,hC,h,f,w,x,c,bl,bs,W,e,cU,b,l,cu,b0] [-5458752120,19569926700,ik,184505387,hW,1094570800,22408163960,2040366725,i7,jN,hP,i4,7513094070,92267363,9965749560,6145435490,8303769280,20],p [bj,r,o,b3,fv,h,f,w,c,bl,bs,W,e,b,l,bo,bM,b0] [d8,gP,hR,bV,bu,bS,qO,830350250,bP,bU,bR,bO,ci,ct,cH,d0,118723064,2],p [bj,r,o,b3,eu,h,f,w,x,c,bl,bs,W,e,cU,b,l,b0] [lA,1660753856,oU,e9,38748185,eh,2987111084,1898146628,675903947,e3,e6,ec,em,ey,16606365,fH,h8,4],p [bj,z,o,b3,fx,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [hL,i5,hN,eg,bu,e8,qj,5694439884,4823468684,ed,ee,dZ,dY,gF,fg,gz,fB,12],p [bj,z,o,b3,lw,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [rK,9964523136,23485085600,lH,bu,oS,15708484504,11388879768,11861119368,qt,qL,j2,qn,qK,lI,7374522588,fB,24],p [bj,y,o,b3,hD,h,w,c,bl,bs,W,e,cU,b,l,cu,bM,b0] [-5458752120,4987876210,12189711220,ik,184505387,hW,17068315205,i7,jN,hP,i4,2525217860,92267363,9965749560,1157559280,8303769280,4042080285,20],p [bj,z,o,b3,fv,h,f,w,x,c,bl,bs,W,e,b,l,bo,b0] [d8,gP,hR,bV,bu,bS,qO,gQ,711653864,bP,bU,bR,bO,ci,ct,cH,d0,2],p [bj,z,o,b3,eu,h,f,w,x,c,bl,bs,W,e,cU,b,l,b0] [lA,1660753856,oU,e9,38748185,eh,2987111084,1898146628,2336657803,e3,e6,ec,em,ey,16606365,fH,h8,4],p [bj,z,o,b3,hE,h,f,w,x,c,bl,bs,W,e,cU,b,l,b0] [lA,1660753856,oU,e9,38748185,eh,2987111084,1898146628,2336657803,e3,e6,ec,em,ey,16606365,fH,h8,4],p [bj,y,o,b3,hF,h,w,c,bl,bs,W,e,cU,b,l,cu,bM,b0] [-103716290280,105839971210,220534189960,18847138540,553516161,56674750400,319685354220,103962347880,14671043040,2258149240,9445785400,36908816120,1937585284,189349241640,10923303100,157771616320,70341836870,380],p [bj,y,o,b3,hG,h,w,c,bl,bs,W,e,cU,b,l,cu,bM,b0] [-218350084800,199515048400,487588448800,39678186400,553516161,119315264000,686422715940,218868100800,30886406400,4753998400,19885864000,101008714400,4428716068,398629982400,46302371200,332150771200,157993103660,800],p [bj,cn,y,r,bA,o,b3,h,f,w,x,c,bl,bs,W,ch,b,b0] [-1306686556,42326171,584342945,315846757,384240816,7048949392,e9,eh,9095637275,883931419,2574299925,e3,e6,ec,em,ek,fH,4],p [bj,cn,y,z,o,b3,cG,f,w,x,c,cL,bl,bs,gd,tz,b,b0] [-4831270460,459105813,9426010458,20495237230,24240603096,lH,459105813,46602254506,2666016318,21961557229,qt,oS,qL,j2,qn,ek,lI,24],p [rl,cn,y,r,bA,o,b3,h,f,w,x,c,bl,gd,tA,ch,b,b0] [-1306686556,42326171,584342945,315846757,384240816,7048949392,e9,eh,9095637275,883931419,2574299925,e3,e6,em,ec,ek,fH,4],p [cn,y,z,bA,o,b3,h,f,c,tB,bl,gd,rm,ch,b,bM,du,b0] [42326171,584342945,315846757,384240816,3274871291,e9,eh,1547481073,e3,ec,e6,em,1306686556,ek,fH,883931419,3774078101,4],p [y,z,bA,o,b3,q,h,f,w,x,c,tB,bl,gd,rm,dU,b,b0] [504225423,2491042767,415159125,3489181200,gp,gs,gE,5739738909,89066298,2540410844,ib,gr,go,gO,680426443,bu,1494862434,3],p [t,gj,dl,b3,bt,i,h,c,j,W,e,bW,eU,b,l,U,g,b0] [dm,11453772484,eH,dc,db,4706190416,dg,dH,dw,da,fJ,dd,2558685671,eC,eD,5430433258,8164849842,6],p [t,gj,dl,b3,bt,i,h,c,W,e,bW,eU,dv,b,l,U,g,b0] [997201700,9665515156,4002439328,e9,e6,443538844,eh,e3,em,ey,ec,1751919239,dq,995948212,h8,2882228172,5166460478,4]]
@[reducible] def c23:List FQ.C:=[p [t,gj,dl,b3,bt,i,h,c,W,e,bW,eU,cT,b,l,U,g,b0] [hR,15882136484,4619795242,dc,db,111762766,dg,dH,da,fJ,dd,3112231171,el,1217149568,eD,3216251258,7749690717,6],p [z,t,gj,dl,b3,bt,h,c,W,e,bW,eU,cU,b,l,U,g,b0] [883565468,oU,31210727468,9793135984,eg,ee,e8,ed,dY,gF,dZ,6362848717,dw,1880753636,gz,3334755048,14615815966,12],p [b3,bt,i,h,c,iO,iP,W,iF,bW,eU,ch,b,tY,U,d6,g,b0] [fe,fc,249066136,f3,eE,1795614743,138386375,f7,197763907,ff,138386375,bu,fT,42326171,hQ,2270151400,1024658025,1],p [ln,tC,r,ba,b2,bt,i,d,j,cL,bC,e,cN,d5,b,d6,b1] [ff,f7,1664113984,48616110,5028649,fe,1542614123,f3,bu,1035652550,fc,ek,ci,eE,fT,ei,1],p [ln,t,r,ba,b2,bt,qS,i,d,j,cL,bC,bL,e,cN,d5,b,b1] [gr,ei,jM,j3,eD,gp,152378725,fQ,gE,el,4325987450,go,gO,gs,dp,ib,ig,3],p [bj,t,r,ba,b2,bt,q,d,cY,j,cL,dV,bL,e,cN,d5,b,b1] [-197792486,dm,qw,fa,jy,dc,fQ,dg,db,dw,8651974900,dd,da,49059505,eH,dH,eC,6],p [bj,d3,t,r,ba,b2,bt,i,d,j,dV,bC,bL,gf,e,cN,b,b1] [-98896243,-820755378,ei,jM,j3,eD,gp,fQ,gE,el,gr,go,gO,4325987450,gs,dp,ig,3],p [bj,lo,t,r,ba,b2,bt,i,d,j,dV,bC,bL,cO,e,cN,b,b1] [-98896243,-4052402324,ei,jM,j3,eD,gp,fQ,gE,el,gr,go,gO,eE,gs,dp,ig,3],p [bj,t,r,ba,b2,bt,i,d,j,dV,bC,bL,e,ro,lp,cN,b,b1] [-98896243,ei,jM,j3,eD,gp,fQ,gE,el,gr,go,gO,gs,3505232072,ib,dp,ig,3],p [t,r,ba,b2,i,d,b6,j,cL,bC,bL,tD,e,cN,rp,d5,b,b1] [ei,jM,j3,eD,fQ,gE,gp,el,4325987450,go,gO,152378725,gs,dp,gr,ib,ig,3],p [cl,bf,t,ba,bh,d,f,c,j,gg,iI,eV,e,fu,eW,z5,dh,b1] [1481102780,-2346301379,2488921331,4088772365,1492346375,bS,10608940203,bP,dq,bU,3991540145,bV,dW,bO,bR,6247734193,h8,2],p [cl,bf,rt,i,d,x,c,j,gg,iI,eV,e,fu,eW,b,l,U,b1] [1481102780,j2,dm,2381416672,bS,1599851034,bP,dq,bU,ey,bV,ci,bO,bR,ct,cH,jq,2],p [cl,bf,rt,i,d,x,c,j,gg,iI,eV,fu,rn,eW,b,U,dh,b1] [740551390,dZ,ei,iW,f3,799925517,eE,bu,fc,ci,fe,f7,ek,ff,fT,hQ,cH,1],p [cl,d2,bf,t,ba,i,q,d,c,j,gg,iI,eV,fu,eW,b,bq,b1] [2221654170,-294074822,-395584972,ei,3009291451,5362386659,gs,gE,ib,el,go,dp,gp,gO,gr,ig,fJ,3],p [cl,bf,t,i,q,d,I,x,c,j,tI,eN,hB,z9,za,eW,b,b1] [4443308340,gl,dm,1694520803,jw,dg,1515482784,fa,dH,dw,da,2715216629,3011669613,db,dc,dd,eC,6]]
@[reducible] def c24:List FQ.C:=[p [rz,t,D,bw,i,h,c,j,b5,iN,e,bW,tW,b,l,tX,U,h6,B] [-575398497,460344400,cd,cc,3919783036,ca,bQ,hO,cf,5503673668,cv,cb,920624796,1222375172,d9,920624796,5103106244,920624796,4],p [jS,rS,dQ,t,b4,bw,i,q,d,bI,f,j,cm,bK,hn,di,b,g,J] [f6,eZ,fb,fG,fC,f8,fI,eb,f4,fE,fR,f1,jo,fL,256406336,f0,fD,fh,5],p [jS,dQ,t,b4,bw,i,q,d,bI,f,j,cm,bK,bY,hn,di,b,g,J] [f6,fb,fG,fC,f8,fI,eb,f4,fE,fR,f1,jo,fL,eZ,256406336,f0,fD,fh,5],p [bd,dQ,t,b4,bw,i,q,d,cY,bI,f,j,cm,dR,bY,di,b,g,J] [oP,fb,fG,fC,f8,fI,eb,f4,fL,fE,fR,f1,jo,f6,eZ,f0,fD,fh,5],p [bd,d3,dQ,t,b4,bw,i,q,d,bI,f,j,dR,bK,bY,g3,b,g,J] [oP,-1264295875,fb,fG,fC,f8,fI,eb,f4,fE,fR,f1,f6,fL,eZ,jo,fD,fh,5],p [bd,eK,dQ,t,b4,bw,i,q,d,bI,f,j,dR,bK,bY,cO,b,g,J] [968138223,-8929857476,8930922768,5854046751,4002599595,838310850,6443675883,qq,50274711825,4928323173,1376972184,gD,66306405,755694585,349572330,f0,456151644,20638701255,15],p [bd,dQ,t,b4,bw,i,q,d,bI,f,j,dR,bK,bY,qT,jT,b,g,J] [oP,fb,fG,fC,f8,fI,eb,f4,fE,fR,f1,f6,fL,eZ,j9,f0,fD,fh,5],p [dA,jU,r,b4,b2,bw,bh,q,d,bK,bY,fz,rT,di,b,eo,g,fl,J] [cE,355064840,1983010104,cE,1433327808,bE,2670221712,dM,bG,bD,bB,399515269,bH,bF,3511581498,1022358958,2340857984,o9,2],p [dA,jU,r,b4,b2,bw,bh,q,d,bK,b5,bY,wd,di,b,eo,g,fl,J] [cE,355064840,1983010104,cE,1433327808,bE,2670221712,dM,bG,bD,bH,bB,372992707,bF,3511581498,1022358958,2340857984,o9,2],p [dA,jU,r,b4,b2,bw,bh,q,d,dR,bK,bY,im,di,b,eo,g,fl,J] [cE,355064840,1983010104,cE,1433327808,bE,2670221712,dM,bG,bH,bD,bB,372992707,bF,3511581498,1022358958,2340857984,o9,2],p [bf,t,ba,b2,jV,i,q,d,b6,c,j,cm,io,rU,ds,b,wg,g,J] [gk,dx,fF,bz,cw,hc,bT,cq,cs,bN,bi,1220610850,cp,cr,gI,dy,gI,1544295127,1],p [bf,t,ba,b2,i,q,d,cY,c,j,cm,qV,fo,rV,ds,b,wj,g,J] [gk,dx,fF,bz,hc,bT,cq,cw,bN,bi,1220610850,cp,cs,cr,gI,dy,gI,1544295127,1],p [bZ,bf,t,r,d,c,j,gR,fo,e,g4,dt,ds,qW,b,l,ho,g,J] [1528077308,-277519416,383609666,1937803258,bG,bF,cE,bD,bE,bz,bB,bH,1795409922,1606170340,457750120,cF,1795409922,4357997174,2],p [bZ,bf,rX,t,r,d,f,c,j,hJ,gR,fo,g4,dt,ds,ho,dh,g,J] [fi,318990412,fW,jx,o1,cq,112415070,bN,bi,bT,cw,cs,cp,cr,oz,oz,bz,e5,1],p [bZ,bf,rX,wn,t,ba,d,f,c,j,gR,fo,g4,dt,ds,ho,dh,g,J] [fi,318990412,fW,bT,jx,o1,cq,112415070,bN,bi,cw,cs,cp,cr,oz,oz,bz,1541729876,1],p [bZ,bf,t,r,d,c,j,g5,e,gS,gT,dt,ds,b,ho,U,dh,g,J] [fi,gk,dx,o1,cq,bN,bi,cp,bT,cw,cs,cr,gI,dy,gI,803085170,cF,e5,1],p [bZ,bf,r,cC,d,c,j,iO,rY,g5,gS,gT,dt,eL,b,U,d6,g,J] [3056154616,1044456720,330355348,2369803456,ca,bQ,fX,4382348546,eb,cf,cc,cd,cb,bT,cA,6614128496,4798486656,2925781157,4],p [bZ,d2,bf,t,r,q,d,c,j,g5,gS,gT,dt,ds,b,ho,bq,g,J] [fi,803085170,gk,dx,o1,bT,cq,bN,bi,cp,cw,cs,cr,gI,dy,gI,bz,e5,1],p [fy,bp,t,b4,qY,gX,bh,d,b6,f,c,j,cm,bK,bY,wB,e,g,J] [1666466761,-12814365124,1024492904,5021046079,1555366244,7793319045,7776853241,70384596555,1173635190,3833753694,5310042675,586992105,9583918514,1057972419,489401262,92828967,873890031,21100862712,21],p [wC,bp,t,b4,gX,bw,i,bh,d,f,c,j,cm,bK,cj,qV,e,g,J] [968138223,-8930922768,509585468,3586461485,5344461283,838310850,1555366244,4888309639,50274711825,960834074,3792887625,gD,6401265726,755694585,66306405,349572330,qq,15294239972,15],p [wD,bp,t,b4,gX,jV,i,bh,d,b6,f,c,j,cm,jX,e,g4,g,J] [968138223,-8930922768,509585468,3586461485,5344461283,755694585,1555366244,4888309639,50274711825,838310850,960834074,3792887625,gD,6401265726,66306405,qq,349572330,15294239972,15],p [qZ,bZ,t8,d2,bp,dA,ba,bw,i,q,d,cY,c,io,r0,wL,b,bq,J] [-372992707,5171431544,1765773108,1147386712,o9,cE,2324855210,bE,3012066818,dM,bG,bD,bF,bB,bH,5020778034,ce,cv,2],p [qZ,bp,t,b2,bw,i,d,cY,c,j,hJ,rY,cm,io,r0,b,dh,g,J] [oP,-2976974256,fG,875209137,f8,fI,f4,fL,f0,f1,eb,fb,j9,eZ,f6,fD,3127390458,fh,5],p [hs,bZ,bp,cx,dA,b4,d,b6,bI,c,bK,b5,bY,eL,wM,b,U,g,J] [-29132134845,148934504116,158557923234,56944089341,357078981,17434148116,261428501490,4359216420,4313162699,19723015650,3929611842,344793306,1817776116,1823177409,4046832378,32813031654,117983286842,40904191159,78]]
@[reducible] def c25:List FQ.C:=[p [hs,bZ,bp,cx,dA,r,b4,d,b6,f,c,bK,b5,bY,wN,b,g,bJ,J] [-1118978121,5472738564,3866505088,1711125884,167712030,4670269094,d9,20109884730,335324340,2082232986,1517155050,302277834,26522562,j0,249682866,2524079358,6376642588,1598526266,6],p [hs,bZ,bp,r,ba,d,b6,f,c,bK,b5,bY,e,g6,eP,b,l,wO,J] [-23070466805,122217248380,57288430920,93069036734,57288640930,33516474550,558873900,168520355604,2528591750,503796390,44204270,233048220,4002599595,35523887550,2176454337,4206798930,3586461485,4073388624,10],p [hs,bZ,bp,wP,b4,q,d,b6,I,c,bK,b5,bY,g6,eP,b,g,bJ,J] [-63080532977,299953846108,-18875619480,11283042780,241956165840,18393304462,1481428175110,24702226380,372038693322,111763755350,22267800438,1953828734,10300731324,217721829210,535871715,185940512706,172710071894,76921867428,442],p [hs,bZ,bp,cx,d,b6,bI,c,t9,bK,b5,bY,e,ht,b,l,U,g,J] [ev,5437420696,5655898596,2232632778,ca,cd,fS,bQ,984617259,cc,cb,cf,cv,cE,cA,d9,9047181303,8461033067,4],p [hs,bZ,bp,cx,r,ba,d,b6,f,c,bK,b5,bY,e,hv,hw,b,l,J] [-820224787,4209483948,5547069336,2103183008,2433781004,2629516312,bG,bE,1591055394,bF,bD,bH,bB,bz,fA,cE,ce,cF,2],p [bZ,bp,cx,dA,r,b4,b2,bw,d,c,bK,bY,jZ,im,eL,b,g,bJ,J] [48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,1813667004,838973592,159135372,9710063118,374524299,15144476148,31753201451,9561358474,36],p [bZ,bp,r,bw,d,f,c,bK,bY,jZ,e,im,g6,eP,b,l,g,bJ,J] [2718710348,595316520,eJ,bE,bG,3017876820,bF,bD,bB,bH,bz,i6,315796470,bi,ce,cF,2120233894,1357796208,2],p [bZ,bp,cx,ba,bw,d,c,bK,bY,jZ,e,h0,im,ht,b,l,g,bJ,J] [5437420696,621061230,393367110,f2,cd,ca,bQ,cc,cf,cb,cv,678153015,1081409474,cE,cA,d9,7476415808,1644072291,4],p [bZ,bp,cx,r,ba,bw,d,f,c,bK,bY,jZ,e,im,hv,hw,b,l,J] [4209483948,5547069336,2103183008,2433781004,2629516312,bE,bG,1591055394,bF,bD,bB,bH,bz,820224787,fA,cE,ce,cF,2],p [bZ,bp,cx,dA,r,b4,b2,bw,d,c,dR,bK,bY,l0,eL,b,g,bJ,J] [48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,159135372,1813667004,838973592,9710063118,374524299,15144476148,31753201451,9561358474,36],p [bZ,bp,r,bw,d,f,c,dR,bK,bY,e,l0,g6,eP,b,l,g,bJ,J] [2718710348,595316520,eJ,bE,bG,3017876820,bF,bH,bD,bB,bz,i6,315796470,bi,ce,cF,2120233894,1357796208,2],p [bZ,bp,cx,r,bw,d,c,dR,bK,bY,e,h0,l0,ht,b,l,g,bJ,J] [5437420696,621061230,393367110,f2,cd,ca,bQ,cb,cc,cf,cv,678153015,1081409474,cE,cA,d9,5990140928,1644072291,4],p [bZ,bp,cx,r,ba,bw,d,f,c,dR,bK,bY,e,l0,hv,hw,b,l,J] [4209483948,5547069336,2103183008,2433781004,2629516312,bE,bG,1591055394,bF,bH,bD,bB,bz,820224787,fA,cE,ce,cF,2],p [wT,bp,d3,cx,t,b4,gX,bw,i,bh,d,j,bK,jX,r3,e,g,bJ,J] [-4024599596,rG,-3034310100,612423793,311584967,he,2822631277,gN,4150168494,908688805,gB,335424060,gM,gJ,gw,499365732,13075905934,1356854342,12],p [eK,bp,cx,t,b4,gX,bw,i,bh,d,j,bK,jX,r3,cO,e,g,bJ,J] [-3013162896,rG,612423793,311584967,he,2822631277,gN,4150168494,908688805,gB,335424060,gM,gJ,gw,bQ,499365732,13075905934,1356854342,12],p [bp,cx,t,b4,gX,bw,i,bh,d,j,bK,jX,r3,e,qT,jT,g,bJ,J] [rG,612423793,311584967,he,2822631277,gN,4150168494,908688805,gB,335424060,gM,gJ,gw,499365732,990289496,jk,13075905934,1356854342,12],p [t,bA,i,q,d,b6,cG,f,c,j,ck,iy,tg,cI,gb,b,xf,g,A] [qe,fY,qk,lK,3000,1658758530,qQ,oO,qH,fZ,18453042396,lS,lZ,ej,i1,qy,i1,oV,30],p [t,bA,i,q,d,cG,f,c,j,ck,et,la,th,cI,gb,b,xi,g,A] [qe,fY,qk,lK,3000,qQ,oO,qH,fZ,18453042396,lS,1658758530,lZ,ej,i1,qy,i1,oV,30],p [t,bA,i,q,d,cG,f,c,j,ck,et,la,cI,gb,ft,b,xl,g,A] [qe,fY,qk,lK,3000,qQ,oO,qH,fZ,18453042396,lS,1658758530,ej,i1,lZ,qy,i1,oV,30],p [bx,t,bA,cC,i,q,d,I,c,j,eN,cI,gb,h2,ft,iA,b,g,A] [672337788,1024810011,1327006824,2375494716,975333861,246521484,600,1702611690,179275446,e7,1260293840,611088695,331751706,283692882,33024810,331751706,1607198643,5858972076,6],p [tl,lb,t,ba,b2,q,d,j,ga,e,cI,iz,ds,dk,xq,b,rd,g,A] [b8,bb,683206674,779754130,2964870494,95481737,b9,co,563847740,68865919,112502058,1883105912,cX,be,bc,1071465762,1283680932,6269398658,4],p [tl,lb,t,b2,cC,i,d,j,ga,eN,e,cI,dS,xr,ds,dk,b,g,A] [dO,dD,hf,293335836,1093617674,399611173,200,bX,281923870,789488238,dL,ef,dF,b8,33024810,dK,hh,1651204590,2],p [lm,yD,b3,bt,i,h,c,j,W,e,bW,tW,b,l,tX,U,h6,g,b0] [-609514900,fd,bV,bU,2381416672,bS,bP,dq,bO,ci,bR,dm,ct,cH,dm,jq,dm,2721616614,2],p [ln,tC,dQ,t,b4,bt,i,q,d,bI,f,x,j,cL,bC,hn,d5,b,b1] [gL,gu,eH,fd,gv,gH,gC,fV,gq,gx,gn,gG,d0,qu,gA,446551957,hU,gm,10]]
@[reducible] def c26:List FQ.C:=[p [ln,dQ,t,b4,bt,i,q,d,bI,f,x,j,cL,bC,bL,hn,d5,b,b1] [gL,eH,fd,gv,gH,gC,fV,gq,gx,gn,gG,d0,qu,gA,gu,446551957,hU,gm,10],p [bj,dQ,t,b4,bt,i,q,d,cY,bI,f,x,j,cL,dV,bL,d5,b,b1] [i8,eH,fd,gv,gH,gC,fV,gq,gA,gx,gn,gG,d0,qu,gL,gu,hU,gm,10],p [bj,d3,dQ,t,b4,bt,i,q,d,bI,f,x,j,dV,bC,bL,gf,b,b1] [i8,-2735851260,eH,fd,gv,gH,gC,fV,gq,gx,gn,gG,d0,gL,gA,gu,qu,gm,10],p [bj,lo,dQ,t,b4,bt,i,q,d,bI,f,x,j,dV,bC,bL,cO,b,b1] [i8,-5872159424,eH,fd,gv,gH,gC,fV,gq,gx,gn,gG,d0,gL,gA,gu,911950420,gm,10],p [bj,dQ,t,b4,bt,i,q,d,bI,f,x,j,dV,bC,bL,ro,lp,b,b1] [i8,eH,fd,gv,gH,gC,fV,gq,gx,gn,gG,d0,gL,gA,gu,4048258584,hU,gm,10],p [dQ,ba,b4,i,q,d,b6,I,x,j,cL,bC,bL,tD,rp,d5,b,yN,b1] [7229505056,1056403690,7229505056,5904285152,957361006,2088017120,694368262,11170183470,3564900264,387481850,7921482416,540512112,348002620,162962943,83194972,3830191764,3035346278,fd,14],p [dA,rq,r,ba,b4,b2,bt,i,d,bC,bL,e,rm,rp,d5,b,eo,fl,b1] [bu,173634043,908642316,249927428,bu,531511724,fe,1491282555,f3,fc,f7,ek,207733275,ff,eE,fT,466966264,941642200,1],p [dA,rq,r,ba,b4,b2,bt,i,d,bC,W,bL,e,yQ,d5,b,eo,fl,b1] [bu,173634043,908642316,249927428,bu,531511724,fe,1491282555,f3,fc,ff,f7,ek,189905781,eE,fT,466966264,941642200,1],p [dA,rq,r,ba,b4,b2,bt,i,d,dV,bC,bL,e,iH,d5,b,eo,fl,b1] [bu,173634043,908642316,249927428,bu,531511724,fe,1491282555,f3,ff,fc,f7,ek,189905781,eE,fT,466966264,941642200,1],p [bf,t,r,ba,b2,lq,q,d,b6,c,j,cL,lr,tE,e,ds,b,yS,b1] [gl,dm,qw,fa,jy,db,fQ,dg,dc,dH,dw,7010464144,da,dd,49059505,dp,eC,dp,6],p [bf,t,r,ba,b2,q,d,cY,c,j,cL,rs,eV,tF,e,ds,b,yV,b1] [gl,dm,qw,fa,jy,fQ,dg,db,dH,dw,7010464144,da,dc,dd,49059505,dp,eC,dp,6],p [cl,bf,t,r,d,c,j,gg,eV,e,fu,eW,ds,tG,b,l,tH,g,b1] [4443308340,gl,dm,5430433258,dg,dH,dw,db,dc,fJ,da,dd,5068311837,jy,eC,eD,5068311837,4118040772,6],p [cl,bf,rt,z6,b4,i,d,x,c,gg,iI,eV,fu,eW,z7,b,U,dh,b1] [740551390,624855476,2270151400,bu,138386375,iW,f3,384766392,eE,fc,197763907,fe,f7,ff,429808021,fT,1579372368,918993574,1],p [rl,bp,t,ba,b4,qY,bh,q,d,b6,bI,f,c,j,cL,bC,bL,zh,b1] [930304538,-3991540145,3475223848,fa,ey,2777041999,485498980,jw,dg,dc,2488921331,5388658408,dH,dw,3539771950,db,da,dd,6],p [zi,bp,t,b4,bt,i,q,d,bI,f,x,c,j,cL,bC,gd,rs,b,b1] [i8,-5726886242,fd,gv,gH,gC,fV,gq,gx,gn,gG,hU,d0,4048258584,gA,gL,gu,gm,10],p [zj,bp,t,b4,lq,i,q,d,b6,bI,f,x,c,j,cL,lv,fu,b,b1] [i8,-5726886242,fd,gv,gA,gC,fV,gq,gH,gx,gn,gG,hU,d0,4048258584,gL,gu,gm,10],p [tL,bp,zm,b4,gX,bt,bh,d,cY,bI,f,c,j,cL,lr,tM,e,zn,b1] [918878949,-7886783526,3959514036,2458174196,5066987442,eg,4154525148,e8,ee,361621888,2113019048,ed,332127300,6886950372,dY,dZ,qA,5650380762,12],p [tL,cl,bp,t,ba,b4,bt,i,d,cY,x,c,j,lr,tM,zo,e,b,b1] [21166091,5955402432,-3687261294,4886176498,7687690088,gz,892759194,19348087140,2684593440,694944144,4222623128,4924532268,498190950,447431940,iR,11035223236,1230892722,4082998106,18],p [fw,cl,bp,cx,dA,ba,b4,b2,i,d,b6,c,bC,W,bL,eL,b,bJ,b1] [-35280537012,rP,rO,59207833618,1142806617,74832875530,19356260398,4609243932,57323254725,16107560640,5356555164,29547193608,4169664864,641789784,2684591640,1846339083,53815047624,21679891096,108],p [fw,cl,bp,zC,tP,d,b6,c,bC,W,bL,e,g6,rx,b,l,U,zD,b1] [-559699180,3862519452,iW,dq,5171976042,bS,bV,bP,bU,bR,bO,ci,iW,2478648892,ct,cH,2244809150,1162386872,2],p [fw,cl,tQ,d,b6,bI,c,bC,W,bL,e,eP,rx,b,l,U,g,zE,b1] [748754748,31103158380,73227959240,6264051360,2083104786,11907083360,11490575292,1621536336,249584916,1044007860,15777497547,iW,16073338346,20928074076,12905414529,72145867206,14031461726,1218971122,42],p [fw,cl,bp,ba,lx,i,d,b6,c,bC,W,bL,tR,e,eP,b,l,U,b1] [d8,4083996330,1301446775,1046305534,1024674025,2265276656,bS,bV,bP,bU,bR,bO,1973747339,ci,bu,ct,cH,2389211952,2],p [fw,cl,bp,tS,tP,d,b6,c,bC,W,bL,e,g6,eP,rx,b,l,U,b1] [-3874905748,31566111170,9118093075,207594232,34488020581,2684593440,892759194,4924532268,694944144,iR,447431940,6761784663,7665109485,145298359,16205308950,8969174604,5530891941,23254547889,18],p [fw,cl,bp,tS,lx,i,d,b6,x,c,bC,W,bL,tR,e,b,l,U,b1] [-269102462,2700132580,ei,dq,ei,2381416672,bS,bV,1599851034,bP,bU,bR,bO,2112133714,ci,ct,cH,jq,2]]
@[reducible] def c27:List FQ.C:=[p [fw,cl,t8,d2,bp,r,ba,q,d,b6,c,bC,W,bL,eP,b,bq,bJ,b1] [-1637625636,8304494312,1100274736,-11275381246,1930592986,1099159388,fa,jw,dg,dc,dH,db,dd,da,el,oL,gF,5047769414,6],p [fw,cl,bp,tQ,i,d,b6,bI,c,bC,W,bL,e,ht,e2,l,U,g,b1] [1170702109,2128117864,-1898146628,13416811828,13290548312,1193152640,396781864,791055628,2188681008,308864064,47539984,198858640,oN,iS,3986299824,2458174196,15956251944,4039435120,8],p [fw,cl,bp,cx,ba,d,b6,f,x,c,bC,W,bL,e,hv,hw,b,l,b1] [-822647962,4244286104,5489376114,2053892226,4942705556,bS,bV,1507188070,371674204,bP,bU,bR,bO,ci,gQ,dq,ct,cH,2],p [cl,bp,cx,dA,ba,b4,b2,bt,i,d,c,bC,bL,ly,iH,eL,b,bJ,b1] [rP,rO,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,4169664864,2684591640,641789784,35280537012,1846339083,53815047624,21679891096,108],p [cl,bp,ba,bt,lx,d,f,c,bC,bL,ly,e,iH,g6,eP,b,l,bJ,b1] [8304494312,1930592986,2488900088,dc,1115348,dg,9071485730,dH,db,da,dd,fJ,1637625636,1099159388,el,oL,eD,3947494678,6],p [cl,bp,cx,ba,bt,d,c,bC,bL,ly,e,h0,iH,ht,b,l,g,bJ,b1] [16608988624,715657698,792098066,i5,eg,e8,ed,ee,dY,dZ,gF,2364862203,3275251272,dw,fg,gz,5519591776,4738029087,12],p [cl,bp,cx,ba,bt,d,f,x,c,bC,bL,ly,e,iH,hv,hw,b,l,b1] [4244286104,5489376114,2053892226,4942705556,bV,bS,1507188070,371674204,bP,bU,bO,bR,ci,822647962,gQ,dq,ct,cH,2],p [cl,bp,cx,dA,ba,b4,b2,bt,i,d,c,dV,bC,bL,lz,eL,b,bJ,b1] [rP,rO,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,641789784,4169664864,2684591640,35280537012,1846339083,53815047624,21679891096,108],p [cl,bp,ba,bt,lx,d,f,c,dV,bC,bL,e,lz,g6,eP,b,l,bJ,b1] [8304494312,1930592986,2488900088,dc,1115348,dg,9071485730,dH,dd,db,da,fJ,1637625636,1099159388,el,oL,eD,3947494678,6],p [cl,bp,cx,ba,bt,d,c,dV,bC,bL,e,h0,lz,ht,b,l,g,bJ,b1] [16608988624,715657698,792098066,i5,eg,e8,ed,dZ,ee,dY,gF,2364862203,3275251272,dw,fg,gz,5519591776,4738029087,12],p [cl,bp,cx,ba,bt,d,f,x,c,dV,bC,bL,e,lz,hv,hw,b,l,b1] [4244286104,5489376114,2053892226,4942705556,bV,bS,1507188070,371674204,bP,bR,bU,bO,ci,822647962,gQ,dq,ct,cH,2],p [zH,bp,d3,cx,t,b4,bt,i,q,d,I,x,j,bC,lv,ry,b,bJ,b1] [-7248569426,rI,-5745287646,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,4812885336,786857763,21],p [lo,bp,cx,t,b4,bt,i,q,d,I,x,j,bC,lv,ry,cO,b,bJ,b1] [-5333473544,rI,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1915095882,4812885336,786857763,21],p [bp,cx,t,b4,bt,i,q,d,I,x,j,bC,lv,ry,ro,lp,b,bJ,b1] [rI,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1503281780,5745287646,4812885336,786857763,21]]
@[reducible] def c28:List FQ.C:=[p [bf,t,b4,jV,i,q,d,b6,bI,f,c,j,cm,io,rU,dj,b,wf,g,J] [1290850964,fG,fC,fL,fI,eb,f4,f8,fE,fR,f0,f1,j9,eZ,f6,ia,fD,ia,fh,5],p [bf,t,b4,i,q,d,cY,bI,f,c,j,cm,qV,fo,rV,dj,b,wi,g,J] [1290850964,fG,fC,fI,eb,f4,fL,fE,fR,f0,f1,j9,eZ,f8,f6,ia,fD,ia,fh,5],p [bf,t,b4,i,q,d,bI,f,c,j,cm,gR,fo,g4,dj,dt,b,wl,g,J] [1290850964,fG,fC,fI,eb,f4,fE,fR,f0,f1,j9,fL,f8,eZ,ia,f6,fD,ia,fh,5],p [bZ,bf,r,b4,b2,d,c,gR,fo,g4,dt,eL,dB,qW,b,wm,jW,g,rW,J] [1528077308,-3280899148,2989282284,f9,203439588,bG,bF,bD,bE,bB,bH,cE,4046455341,3104881446,ce,140388418,4046455341,5577188230,4505069598,2],p [bZ,bf,ba,b4,b2,d,c,j,gR,fo,g4,dt,eL,dB,qW,b,jW,g,rW,J] [3056154616,-3754029936,4574680388,eb,2161734401,ca,bQ,fX,cc,cd,cf,cb,bT,5706307576,4244325040,cA,5706307576,14114590041,4798486656,4],p [bf,t,b4,cC,i,q,d,bI,I,c,j,cm,g5,dj,dt,ip,iq,b,g,J] [144619036,333494205,402144141,283877892,259251657,bT,cq,22923975,689790396,bN,bi,86097578,cp,106267029,cr,cs,cw,87185688,1092035525,1],p [bf,gV,it,t,ba,b2,i,q,d,j,g3,ds,dB,di,wv,eM,b,ho,g,J] [gk,cr,cp,dx,fF,bz,hc,bT,cq,bi,153372337,482901095,e4,bN,cs,cw,dy,330024422,1544295127,1],p [bf,d3,gV,it,t,b2,cC,i,d,j,g3,eN,e,dS,ep,dB,eM,b,g,J] [hM,-758577525,e4,eI,fU,471881843,1679995048,719962145,ew,dN,460117011,1217411522,dn,eB,oI,39783843,ez,fW,2447745203,3],p [eK,bf,gV,it,t,r,d,j,cO,e,dS,ep,dB,eM,b,jW,U,dh,g,J] [hK,hM,e4,eI,fU,497449377,ew,dN,bN,dn,eB,oI,lV,ez,fW,1448703285,2409255510,2151876891,oW,3],p [eK,bf,iu,gU,cC,q,d,w,I,j,cO,dS,ep,hq,eM,b,U,bM,hH,J] [hK,-1567108122,e4,eI,3630353877,dn,ew,63003,1228794120,dN,bN,eB,oc,j0,ez,1262039679,5208362883,497386374,1726243497,3],p [eK,hI,iu,gU,t,q,d,f,j,cO,cI,dS,ep,hq,eM,g7,b,bq,g,J] [hK,4465461384,e4,eI,783554061,dn,ew,3047243625,dN,bN,1280347566,eB,oc,j0,ez,1777796943,478485618,hb,oW,3],p [eK,bf,hp,iu,gU,t,q,d,j,cO,dS,ep,hq,eM,b,U,bq,g,bM,J] [hK,hM,2479524879,e4,eI,fU,dn,ew,dN,bN,eB,oc,j0,ez,fW,2906704887,hb,1150765995,fb,3],p [eK,d2,bf,gV,it,t,r,q,d,j,cO,dS,ep,dB,eM,b,jW,bq,g,J] [hK,2409255510,hM,e4,eI,fU,497449377,dn,ew,dN,bN,eB,oI,lV,ez,fW,1448703285,hb,oW,3],p [eK,d2,bf,iu,gU,t,i,q,d,j,qX,cO,dS,ep,hq,eM,b,bq,g,J] [hK,2906704887,hM,e4,eI,fU,2479524879,dn,ew,dN,fb,bN,eB,oc,j0,ez,fW,hb,1150765995,3],p [bf,gV,it,t,b2,cC,i,d,j,eN,e,jT,dS,ep,dB,di,eM,b,g,J] [hM,e4,eI,fU,471881843,1679995048,719962145,ew,dN,1217411522,dn,460117011,eB,oI,39783843,298460514,ez,fW,2447745203,3],p [ti,tj,t,bA,i,q,d,b6,cG,f,j,ga,cI,gb,xn,dk,iA,b,g,A] [lS,lZ,qe,fY,qk,lK,3000,605459553,qQ,oO,fZ,19349419626,ej,3890227797,495372150,qH,1053298977,qy,oV,30],p [ti,tj,t,bA,i,q,d,cG,f,j,ga,cI,gb,dB,dk,iA,xo,b,g,A] [1985850174,231173670,7173670077,10859108162,7216752819,1725650388,4200,12247148614,2348891978,1171309734,29026658046,8883357201,5776564194,1210919106,1254928122,1804863846,517398096,11250390501,57641267544,42],p [bf,tk,lb,t,r,bA,i,q,d,I,j,ga,gb,dB,dk,iA,b,xp,g,A] [743187935,141846441,16512405,883998973,797946500,861652272,1159159718,123260742,300,258005067,83664981,1284538077,215413068,743823089,89637723,165875853,432005354,460130207,4117233396,3],p [tk,lb,t,bA,cC,i,q,d,I,j,ga,eN,cI,gb,hq,dk,iA,b,g,A] [283692882,33024810,1024810011,1723304544,2177345856,777185001,246521484,600,2693355990,e7,2569076154,797946500,743187935,430826136,cW,179275446,331751706,1607198643,6057120936,6],p [bf,t,b4,lq,i,q,d,b6,bI,f,x,c,j,cL,lr,tE,dj,b,yR,b1] [qb,qx,qc,jN,qz,lQ,hW,ik,qs,oo,qP,i7,qh,8096517168,i4,hP,dp,oi,dp,20],p [bf,t,b4,i,q,d,cY,bI,f,x,c,j,cL,rs,eV,tF,dj,b,yU,b1] [qb,qx,qc,qz,lQ,hW,jN,qs,oo,qP,i7,qh,8096517168,i4,ik,hP,dp,oi,dp,20],p [bf,t,b4,i,q,d,bI,f,x,c,j,cL,gg,eV,fu,dj,eW,b,yX,b1] [qb,qx,qc,qz,lQ,hW,qs,oo,qP,i7,qh,8096517168,jN,ik,i4,dp,hP,oi,dp,20],p [cl,bf,r,b4,d,c,j,gg,eV,fu,eW,eL,dB,tG,b,yY,dh,g,yZ,b1] [5924411120,-9776273712,13058240654,fV,1193152640,2188681008,84652342,308864064,396781864,198858640,47539984,dW,14574334263,12791439750,3986299824,14574334263,2591328806,11718681580,13082070680,8],p [cl,bf,t,b4,i,q,d,I,x,c,j,tI,eN,hB,dj,eW,iJ,iK,b,b1] [69810924,206707304,641558576,705645928,447232613,dW,bS,1916452784,97232220,bP,dq,bO,81818627,651066907,176411482,bR,bV,bU,355016380,2]]
@[reducible] def c29:List FQ.C:=[p [bf,iL,rv,t,r,ba,b2,q,d,j,gf,e,ds,dB,d5,zd,lu,b,tH,b1] [gl,dd,da,dm,qw,fa,jy,fQ,dg,dw,936151896,49059505,2756478157,iR,dH,dc,db,eC,1928955751,6],p [bf,d3,iL,rv,t,i,q,d,I,x,j,gf,eN,hB,dS,ep,dB,lu,b,b1] [gl,-1641510756,dd,da,dm,1694520803,jw,dg,1087622928,fa,dw,936151896,2715216629,2797739685,dc,529936008,iR,db,eC,6],p [lo,bf,iL,rv,t,i,q,d,I,x,j,cO,eN,hB,dS,ep,dB,lu,b,b1] [-388981644,gl,dd,da,dm,1694520803,jw,dg,1087622928,fa,dw,bP,2715216629,2797739685,dc,529936008,iR,db,eC,6],p [bf,ze,ru,t,ba,i,q,d,j,eN,hB,e,lp,dS,ds,dB,d5,lu,b,b1] [gl,dd,da,dm,fa,1840369133,40085352,dg,dw,2569368299,1883715999,370212222,936151896,dc,338613012,dY,705358860,db,eC,6]]
@[reducible] def c30:List FQ.C:=[p [rZ,gU,t,b4,jV,i,q,d,bI,f,j,g3,cI,dj,t0,di,ip,iq,b,g,J] [f6,eZ,1305923435,fC,86446206,1502466479,eb,f4,fE,fR,f1,jo,645425482,677937159,66306405,f0,f8,165451989,797476030,fh,5],p [bf,rZ,gU,t,b4,i,q,d,bI,f,j,g3,dj,ir,di,ip,iq,wt,b,g,J] [238411060,cr,cp,380390217,266839973,399939693,bT,cq,298916179,52279880,bi,719128489,141439038,24698916,bN,cs,38942004,11437635,40289676,e5,1],p [gV,t1,t,b4,i,q,d,bI,I,j,g3,cI,dj,ir,di,ip,iq,b,wu,g,J] [cr,cp,261184687,331417309,222305555,bT,cq,146695931,193732008,bi,631485577,89991226,119528310,97734676,bN,cs,cw,159495206,51125032,e5,1],p [gV,t1,t,b4,cC,i,q,d,bI,I,j,g3,cI,dj,ww,di,ip,iq,b,g,J] [cr,cp,261184687,331417309,195469352,222305555,bT,cq,146695931,389201360,bi,631485577,89991226,119528310,bB,bN,cs,cw,159495206,1180444065,1],p [eK,bf,iu,gU,r,cC,d,j,iO,wx,cO,dS,ep,hq,wy,eM,b,U,d6,g,J] [-829031344,3133370160,gJ,gw,991066044,7109410368,gB,210582627,13147045638,qq,bQ,gN,763691040,559315728,dn,gM,jC,19842385488,14395459968,8777343471,12],p [bf,tJ,ru,t,b4,lq,i,q,d,bI,f,x,j,gf,dj,t0,d5,iJ,iK,b,b1] [qb,hP,i4,qx,qc,251514779,qz,lQ,hW,qs,oo,qP,qh,13568219688,2506893241,356549880,i7,ik,520645381,oi,20],p [bf,tJ,ru,t,b4,i,q,d,bI,f,x,j,gf,dj,ir,d5,iJ,iK,zb,b,b1] [3297818800,83194972,348002620,5416343868,3506110566,5334199410,957361006,2088017120,4209712438,1122863636,680625540,387481850,9900177428,1928955751,251514779,3830191764,694368262,538582249,1929863,1559680824,14],p [bf,iL,tK,t,b4,i,d,bI,I,x,j,gf,e,dj,ir,d5,iJ,iK,b,zc,b1] [301787272,bR,bO,689098560,679123246,508033938,bS,169142634,808282640,97232220,dq,1160316512,dW,212066470,247592807,bP,bV,bU,307476396,148163487,2],p [bf,iL,tK,t,b4,i,q,d,bI,I,x,j,gf,hB,dj,ir,d5,iJ,iK,b,b1] [150893636,ff,f7,344549280,339561623,254016969,ek,f3,84571317,563702436,48616110,bu,580158256,148163487,106033235,bO,eE,fe,fc,153738198,1]]
end _F4_0
private theorem _k0:FQ.allOk 1 _F4_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F4_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F4_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F4_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F4_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F4_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F4_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _F4_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 12 _F4_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _F4_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F4_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F4_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F4_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F4_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F4_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F4_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F4_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F4_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F4_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F4_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _F4_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F4_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F4_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F4_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 18 _F4_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 18 _F4_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 18 _F4_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 18 _F4_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 19 _F4_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 19 _F4_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 20 _F4_0.c30=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG512x68p279d7c6de0:MixRules62 .aux 512 ⟨1630797852,1210117959,-1736120961,522369374,853565044,-1375918417,-53045125,0,252859175,5000,27952005,41613811,-764038654,3351647455,55887390,50379639,4420427⟩ 23304822:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have J9:=h.q.hr;have F0:=h.q.ha;have F1:=h.q.hX;have F3:=h.limit;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m1,m3,k8,p7⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩
   ·exact _P fun z=>FQ.f16 _k10 0 m1 ezr F7 erz ue J8 Q8 F4 m3 k8 p7 u9 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f16 _k10 1 m1 ezr F7 erz ue J8 Q8 m3 k8 p7 un J6 J1 u9 k9 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 0 m1 m4 F7 J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases splitGap53 h.modT (by decide) (258) with m6|m6
      ·exact _P fun z=>FQ.f17 _k15 0 m1 J0 ezr erz J7 F4 F0 J4 J9 J2 J6 F1 m3 m5 m8 m6 F5 z
      ·exact _P fun z=>FQ.f17 _k15 1 m1 J0 ezr ez erz J7 F4 J4 un J6 F1 m3 m5 m6 az F5 hz.hw z
     ·exact _P fun z=>FQ.f17 _k15 2 m1 J0 ezr J5 av erz J7 J4 J9 J2 J6 m5 F1 m3 u8 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,u4⟩|⟨m6,u4,k2⟩
      ·exact _P fun z=>FQ.f17 _k15 3 m1 ezr ez av erz J7 F4 F0 J4 J2 J6 F1 m3 u4 m5 m4 F5 z
      ·exact _P fun z=>FQ.f17 _k15 4 m1 ezr ez av erz J7 F0 J4 J2 J6 u4 F1 m3 k2 m5 m4 F5 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·exact _P fun z=>FQ.f17 _k15 5 m1 ezr ez J7 J8 Q8 F4 un J6 F1 m3 m5 m4 F5 F3 m8 J3 z
     ·exact _P fun z=>FQ.f17 _k15 6 m1 ezr ez J7 J8 Q8 un J6 m5 F1 m3 u8 m4 F5 F3 m8 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·exact _P fun z=>FQ.f17 _k15 7 m1 ez u5 erz J7 F4 J4 J9 J6 F1 m3 m5 ut u2 F5 m0 m6 z
      ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f17 _k15 9 m1 J5 erz J7 u4 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f17 _k15 10 m1 J5 u5 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 z
      ·exact _P fun z=>FQ.f17 _k15 11 m1 ezr J5 erz J7 m6 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f17 _k15 13 m1 J5 erz J7 J4 J9 J2 J6 m5 F1 m3 u8 ut u2 F5 m0 F3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero66 with m6|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·rcases h.zero67 with u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 m8 u0)
        ·exact _P fun z=>FQ.f17 _k15 14 m1 erz J7 u0 F4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 m2 hz.hw z
        ·exact _P fun z=>FQ.f17 _k15 15 m1 ezr erz J7 k3 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f17 _k15 16 m1 ezr erz J7 u0 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f17 _k15 17 m1 ezr erz J7 u0 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f17 _k15 18 m1 ezr erz J7 u0 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 m6 z
       ·exact _P fun z=>FQ.f17 _k15 19 m1 ezr J5 erz J7 m2 F4 J2 J6 F1 m3 m5 ut F5 m0 F3 hz.hw z
       ·exact _P fun z=>FQ.f17 _k15 20 m1 J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 m6 z
       ·exact _P fun z=>FQ.f17 _k15 21 m1 J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut u2 F5 m0 m6 z
       ·exact _P fun z=>FQ.f17 _k15 22 m1 J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 m6 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f17 _k15 23 m1 ezr erz J7 J8 Q8 F4 J4 un J6 F1 m3 m5 u2 F5 m6 J3 z
     ·exact _P fun z=>FQ.f17 _k16 0 m1 ezr ez erz J7 Q8 J4 un J6 m5 F1 m3 u8 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·exact _P fun z=>FQ.f17 _k16 1 m1 ez J5 u5 erz J7 F4 J4 J9 J6 F1 m3 m5 ut u2 F5 m0 z
     ·exact _P fun z=>FQ.f17 _k16 2 m1 ez J5 u5 erz J7 J4 J9 J6 m5 F1 m3 u8 ut u2 F5 m0 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67 with m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 3 m1 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 4 m1 ez erz J7 k0 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 5 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 6 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 7 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 8 m1 ezr erz J7 u4 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 10 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f17 _k16 12 m1 J5 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 13 m1 ezr erz J7 m6 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 10 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 14 m1 ezr erz J7 m6 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 10 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f17 _k16 15 m1 ezr ez J7 J8 Q8 un J6 m5 F1 m3 u8 m4 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67 with m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 16 m1 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 4 m1 ez erz J7 k0 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 17 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 6 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 7 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 18 m1 ezr erz J7 u4 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f17 _k16 20 m1 J5 erz J7 m6 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 21 m1 ezr erz J7 m6 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f17 _k16 22 m1 ezr erz J7 m6 F4 J9 J6 F1 m3 m5 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f17 _k15 8 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 9 m1 ez J5 erz J7 k0 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k16 19 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f17 _k16 11 m1 ez J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m5 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k15 12 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m5 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f17 _k16 23 m1 ezr ez erz J7 J8 Q8 un J6 m5 F1 m3 u8 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 1 m1 m4 F7 J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 0 m1 J0 ezr ez erz J7 F4 J4 J6 F1 m5 m3 m8 az F5 re hz.hw z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·obtain ⟨m6,u4⟩:=compatibleZero67x2 (mix) m1 (by decide)
      exact _P fun z=>FQ.f17 _k17 1 m1 ezr ez av erz J7 F4 F0 J4 J2 J6 F1 u4 m3 m5 m4 F5 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 2 m1 ezr ez J7 J8 Q8 F4 un J6 F1 m5 m3 m4 F5 F3 m8 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 3 m1 J5 erz J7 F4 J4 J9 J2 J6 F1 m5 m3 ut u2 F5 m0 F3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 4 m1 ezr ez erz J7 Q8 F4 J4 un J6 F1 m5 m3 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 5 m1 ez J5 u5 erz J7 F4 J4 J9 J6 F1 m5 m3 ut u2 F5 m0 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 6 m1 ezr ez J7 J8 Q8 F4 un J6 F1 m5 m3 m4 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 7 m1 ezr ez erz J7 J8 Q8 F4 un J6 F1 m5 m3 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 2 m4 F7 J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 8 J0 ezr ez erz J7 F4 J4 J6 m3 F1 m5 m1 m8 az F5 re hz.hw z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·obtain ⟨m6,u4⟩:=compatibleZero67x3 (mix) m1 (by decide)
      exact _P fun z=>FQ.f17 _k17 9 ezr ez av erz J7 F4 F0 J4 J2 J6 m3 F1 u4 m1 m5 m4 F5 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 10 ezr ez J7 J8 Q8 F4 un J6 m3 F1 m5 m1 m4 F5 F3 m8 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 11 J5 erz J7 F4 J4 J9 J2 J6 m3 F1 m5 ut m1 u2 F5 m0 F3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 12 ezr ez erz J7 Q8 F4 J4 un J6 m3 F1 m5 m1 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 13 ez J5 u5 erz J7 F4 J4 J9 J6 m3 F1 m5 ut m1 u2 F5 m0 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 14 ezr ez J7 J8 Q8 F4 un J6 m3 F1 m5 m1 m4 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 15 ezr ez erz J7 J8 Q8 F4 un J6 m3 F1 m5 m1 u2 F5 F3 J3 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·rcases h.vCases with m0|⟨m0,m8,u5,u2,p8,p9⟩
    ·rcases h.fix with m7|⟨m7,m5,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with m6|m6
      ·exact False.elim (FQ.f6 _k5 0 ez kwz J4 m1 m6)
      ·rcases h.zeros60 with ⟨m2,k0⟩|⟨m2,k0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩
       ·exact False.elim (FQ.f1 _k0 0 m2 m7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
        ·exact _P fun z=>FQ.f18 _k24 0 m4 F7 J7 m9 J8 F4 J6 J1 u3 m6 ut m3 u0 F5 m7 ay m0 k0 z
        ·rcases step53 w (0) with u7|u7
         ·exact _P fun z=>FQ.f16 _k10 2 m4 F7 J7 m9 J8 F4 J6 J1 u3 m6 ut m3 F5 m7 m0 u7 z
         ·exact _P fun z=>FQ.f16 _k10 3 ez u7 F7 J7 m9 h.b0 F4 J4 J6 J1 u3 ut m3 m1 m7 J3 z
       ·exact _P fun z=>FQ.f17 _k17 16 J0 ez F7 k0 k5 J7 m9 F4 J6 u3 ut m3 m1 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k17 17 F7 k0 k5 J7 m9 J8 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k17 16 J0 ez F7 k0 k5 J7 m9 F4 J6 u3 ut m3 m1 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k17 18 F7 k0 k5 J7 m9 J8 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k17 19 ez F7 k0 k5 J7 m9 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
     ·rcases h.cash67 with m6|⟨m6,u4⟩
      ·exact False.elim (FQ.f1 _k0 0 m7 m6)
      ·rcases h.uCases with m2|⟨m2,k0,k5,p0,n8⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with u0|u0
        ·exact False.elim (FQ.f6 _k5 0 ez kwz J4 m1 u0)
        ·exact _P fun z=>FQ.f16 _k10 4 m4 F7 J7 m9 J8 F4 J6 J1 m7 u3 u0 m3 F5 m0 m2 J3 z
       ·rcases splitGap53 h.q.hp (by decide) (63) with u0|u0
        ·exact False.elim (FQ.f6 _k5 0 ez kwz J4 m1 u0)
        ·rcases step53 T (10) with u7|u7
         ·exact _P fun z=>FQ.f17 _k17 20 J7 m9 J8 F4 J6 m2 k5 u3 u0 m3 m1 u4 F5 u7 m0 uk J3 z
         ·rcases splitGap53 h.modT (by decide) (2) with u6|u6
          ·exact False.elim (FQ.f2 _k1 0 u7 u6 um)
          ·exact _P fun z=>FQ.f16 _k10 5 J7 m9 J8 F4 J6 J1 u3 u0 m3 u6 m1 F5 m0 uk um J3 z
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     rcases h.neg hz with m7|⟨m7,m5⟩
     ·exact _P fun z=>FQ.f16 _k10 6 m0 ve J7 m9 J8 Q8 F4 m7 J6 J1 u2 u3 m3 m1 F5 p9 z
     ·exact _P fun z=>FQ.f16 _k10 7 m0 ve J7 m9 J8 Q8 F4 J6 J1 u3 kz m3 m1 F5 m5 p9 z
   ·exact _P fun z=>FQ.f16 _k10 8 ez uv J7 kwz J8 J6 J1 m9 F1 u3 kz ut m3 m1 F5 uk z
   ·exact _P fun z=>FQ.f16 _k10 9 ez m9 uv J7 kwz J8 F4 J6 J1 F1 kz ut m3 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F1:=h.q.hX;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,k8⟩|⟨m1,m3,k8⟩|⟨m1,m3⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f17 _k17 21 m3 m8 F7 J5 uv J7 J8 Q8 F4 J1 hg F1 h.q.hK m4 cm F5 J3 z
    ·exact _P fun z=>FQ.f17 _k17 22 m3 F7 J5 uv J7 m0 J8 Q8 F4 J1 hg F1 u5 m4 cm F5 J3 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f18 _k24 1 m3 m8 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg F1 m1 cm F5 J3 z
    ·exact _P fun z=>FQ.f18 _k24 2 m3 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg F1 u5 m1 cm F5 J3 z
  ·rcases hf with m4|m4
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m7,m5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f17 _k17 23 m1 F7 J5 uv J7 J8 Q8 F4 m0 J1 hg m3 u8 m4 cm F5 J3 z
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 1 m7 m0)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 0 m1 m5 F7 J5 uv J7 J8 Q8 F4 J1 m3 F1 k2 m0 m4 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 1 m1 m7 F7 J5 uv J7 J8 Q8 F4 J1 m3 F1 k2 m5 m4 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 2 m1 F7 J5 uv J7 J8 Q8 F4 J1 m3 F1 k2 m7 m5 m4 F5 J3 z
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m7,m5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f18 _k24 3 m1 m4 F7 av J7 J8 Q8 F4 m0 F0 J4 J1 hg m3 u8 cm F5 J3 z
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 1 m7 m0)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k24 4 m1 m5 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 F1 k2 m0 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k24 5 m1 m7 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 F1 k2 m5 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k24 6 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 F1 k2 m7 m5 F5 J3 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 1 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·exact _P fun z=>FQ.f17 _k18 3 her F7 uv J8 Q8 F4 m9 un J1 F1 u5 m1 k8 cm F5 gr J3 z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 0 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 0 m0 m4)
    ·exact _P fun z=>FQ.f18 _k24 7 J0 her J5 av uv J7 h.b0 Q8 F4 F1 m8 m4 k8 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f18 _k24 8 J0 her J5 av uv J7 h.b0 Q8 F4 F1 k8 m9 m1 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f18 _k24 9 J0 her J5 av uv J7 h.b0 Q8 F4 m3 F1 m9 m1 cm F5 gr J3 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u1|u1
  ·specialize eqn2 u1
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn u1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 0 hk F7 av hX J8 Q8 F4 hL F0 J4 J6 J1 hg m5 wax1 m4 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4⟩:=eqn2
      exact _P fun z=>FQ.f18 _k24 10 hk F7 ie uv hX J8 Q8 F4 hL J6 J1 hg u4 wax1 m4 F5 m6 J3 z
     ·obtain ⟨m6,u4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 1 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 1 hk F7 av J8 Q8 F4 wax2 F0 J4 J6 J1 hg p1 wax1 wax3 m4 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact _P fun z=>FQ.f18 _k24 11 hk F7 ie uv J8 Q8 F4 wax2 J6 J1 hg k1 wax1 wax3 m4 F5 m6 J3 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 2 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 2 hk F7 av J8 Q8 F4 F0 J4 J6 J1 hg wax2 wax1 p1 m4 wax3 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (127) with m2|m2
      ·rcases h.cash67 with u0|⟨u0,k3⟩
       ·exact _P fun z=>FQ.f18 _k24 12 u1 hk F7 J5 F4 J6 J1 wax2 wax1 ut k1 wax3 m4 m2 F5 u0 m0 J3 z
       ·rcases step53 T (2) with u7|u7
        ·rcases step53 w (170) with u6|u6
         ·exact _P fun z=>FQ.f19 _k28 3 u1 hk J5 av uv F4 J6 wax2 wax1 k1 wax3 k3 m4 m2 F5 u7 m0 J3 u6 z
         ·exact _P fun z=>FQ.f18 _k24 13 u1 hk u6 F7 J5 F4 J4 J6 J1 u0 wax2 wax1 k1 wax3 m4 m0 um J3 z
        ·rcases step53 w (170) with u6|u6
         ·exact _P fun z=>FQ.f19 _k28 4 u1 hk ie av uv F4 J6 J1 wax2 wax1 k1 wax3 k3 m4 m2 F5 m0 J3 u6 z
         ·exact _P fun z=>FQ.f18 _k24 14 u1 hk u6 u7 F7 ie F4 J4 J6 J1 wax2 wax1 k1 wax3 m4 m0 um J3 z
      ·exact _P fun z=>FQ.f17 _k18 4 u1 hk F7 uv J8 Q8 F4 un J6 J1 wax2 m2 wax1 k1 wax3 F5 J3 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 3 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 5 hk F7 av ue J8 Q8 F4 F0 un J6 J1 hg u8 m4 wax2 lmu2 xmu2 F5 J3 z
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
     ·rcases nearDiv53 nuq2 with m2|⟨m2,k0⟩
      ·exact _P fun z=>FQ.f18 _k24 15 u1 hk F7 J5 F4 J6 J1 u8 ut wax1 wax0 wax2 m4 F5 m2 m6 um J3 z
      ·rcases step53 w (0) with u7|u7
       ·exact _P fun z=>FQ.f17 _k18 5 u1 hk ue Q8 F4 h.q.hr un J6 J1 u8 wax1 wax0 wax2 F5 m6 re u7 z
       ·rcases h.uCases with u6|⟨u6,p5,n0,Q1,Q2⟩
        ·rcases step53 i (0) with k4|k4
         ·exact _P fun z=>FQ.f17 _k18 6 u1 u7 F7 Q8 F4 J4 J6 J1 u8 wax1 hs wax0 wax2 k4 F5 u6 J3 z
         ·exact _P fun z=>FQ.f17 _k18 7 u1 hk k4 F7 Q8 F4 J6 J1 u8 wax1 wax0 wax2 F5 m6 u6 J3 re z
        ·rcases h.cash67 with k4|⟨k4,n1⟩
         ·exact False.elim (FQ.f1 _k0 0 p5 k4)
         ·exact _P fun z=>FQ.f18 _k24 16 u1 hk J5 ue F4 J6 J1 u6 n0 u8 wax1 wax0 wax2 n1 F5 m6 uk J3 z
     ·have vr:=hv m6
      rcases nearDiv53 nuq2 with m2|⟨m2,k0⟩
      ·exact _P fun z=>FQ.f18 _k24 17 u1 m6 hk F7 J5 Q8 F4 J6 J1 u8 wax1 wax0 wax2 m4 F5 m2 p2 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with u7|u7
       ·exact False.elim (FQ.f2 _k1 1 vr u7 J3)
       ·exact _P fun z=>FQ.f17 _k18 8 u1 m6 hk F7 J8 Q8 F4 J6 J1 u8 u7 wax1 wax0 wax2 F5 p2 J3 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f20 _k30 0 y y2 F7 av hX J8 Q8 F4 F0 J4 J1 u1 hs m4 m0 cm lmu2 xmu2 F5 J3 z
    ·exact _P fun z=>FQ.f20 _k30 1 hk y y2 F7 av J8 Q8 F4 F0 J4 J1 u1 m4 m0 cm lmu2 xmu2 xmu F5 J3 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f20 _k30 2 y y2 F7 av J8 Q8 F4 F0 un J1 u1 hs m7 m4 cm lmu xmu F5 m0 J3 z
     ·exact _P fun z=>FQ.f19 _k28 6 hk y y2 F7 ie uv J8 Q8 F4 J1 u1 m4 m7 cm lmu2 xmu2 F5 m0 J3 z
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f20 _k30 3 y y2 F7 av ue J8 Q8 F4 F0 un J1 u1 hs m7 m8 cm lmu xmu F5 J3 z
     ·rcases h.bucket hg with m6|⟨m6,u4⟩|⟨m6,u4⟩|⟨m6,u4⟩
      ·exact False.elim (FQ.f1 _k0 1 m6 u1)
      ·exact _P fun z=>FQ.f19 _k28 7 hk u4 y y2 F7 uv ue J8 F4 J1 u1 rv ut m0 m8 m7 xmu2 F5 J3 z
      ·rcases h.vCases with m2|⟨m2,k0,k5,p0,n8,n2⟩
       ·rcases nearDiv53 nuq with u0|⟨u0,k3⟩
        ·exact _P fun z=>FQ.f19 _k28 8 m6 hk y y2 F7 J5 F4 J1 u4 ut m0 m8 m7 xmu2 F5 u0 m2 um J3 z
        ·rcases step53 w (0) with u7|u7
         ·exact _P fun z=>FQ.f19 _k28 9 m6 hk y y2 ue Q8 F4 h.q.hr un J1 u4 u0 k3 m8 xmu F5 m2 re u7 z
         ·rcases h.uCases with u6|⟨u6,p5,n0,Q1,Q2⟩
          ·rcases step53 i (0) with k4|k4
           ·exact _P fun z=>FQ.f19 _k28 10 m6 u7 y y2 F7 Q8 F4 J4 J1 u4 hs u0 k3 m8 xmu k4 F5 u6 J3 z
           ·exact _P fun z=>FQ.f19 _k28 11 m6 hk k4 y y2 F7 Q8 F4 J1 u4 u0 k3 m8 xmu F5 m2 u6 J3 re z
          ·rcases h.cash67 with k4|⟨k4,n1⟩
           ·exact False.elim (FQ.f1 _k0 0 p5 k4)
           ·exact _P fun z=>FQ.f20 _k30 4 m6 hk y y2 J5 ue F4 J1 u6 n0 u4 u0 k3 m8 n1 xmu F5 m2 uk J3 z
       ·have vr:=hv m2
        rcases nearDiv53 nuq with u0|⟨u0,k3⟩
        ·exact _P fun z=>FQ.f19 _k28 12 m6 m2 hk y y2 F7 J5 Q8 F4 J1 u4 m0 m8 m7 xmu2 F5 u0 n2 J3 z
        ·rcases splitGap53 h.q.hp (by decide) (0) with u7|u7
         ·exact False.elim (FQ.f2 _k1 1 vr u7 J3)
         ·exact _P fun z=>FQ.f19 _k28 13 m6 m2 hk y y2 F7 J8 Q8 F4 J1 u7 u4 u0 k3 m8 xmu F5 n2 J3 z
      ·exact _P fun z=>FQ.f19 _k28 14 hk y y2 F7 uv ue J8 F4 J1 rv ut u4 m0 m8 m7 cm xmu2 F5 J3 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F1:=h.q.hX;have F4:=h.cz;have F5:=h.bi;have F6:=h.b0;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u1|⟨u1,k6⟩|⟨u1,k6⟩|⟨u1,k6⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 3 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k6 4 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 18 wax0 high.eq F7 av hw la F6 F4 wax1 J4 J6 J1 hg F1 u3 wax2 ut J3 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 19 wax0 high.eq F7 av la J7 J8 F6 F4 J4 J6 J1 hg F1 wax1 m9 ut J3 z
   ·obtain ⟨m4,m9,u3,u9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 20 wax0 high.eq F7 av la wax2 J8 F6 F4 wax1 J4 J6 J1 hg wax3 ut u9 J3 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m0|⟨m0,m8,u5,u2,p8⟩
    ·rcases step53 r (358) with m7|m7
     ·rcases splitGap53 h.q.hp (by decide) (178) with m6|m6
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 4 wax0 high.eq F7 J5 F6 J4 F0 hg m6 J3)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 5 wax0 high.eq F7 ie F6 J4 F0 hg m6 m7)
     ·rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·exact _P fun z=>FQ.f17 _k18 9 wax0 u1 m7 F7 J7 J8 Q8 F4 wax1 J6 J1 u3 wax2 F5 m6 m0 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with m2|m2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 6 wax0 high.eq u4 k1 hg m2 J3)
       ·exact _P fun z=>FQ.f18 _k24 21 wax0 u1 u4 m6 high.eq J0 ie J7 J8 Q8 F4 wax1 J6 u3 wax2 m2 F5 m0 z
    ·exact _P fun z=>FQ.f18 _k24 22 wax0 high.eq F7 uv J7 J8 F4 wax1 J6 J1 m8 u5 hg u3 wax2 F5 um J3 z
   ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
    ·rcases h.cash67 with m0|⟨m0,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m0)
     ·obtain ⟨m7,m5,u8,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·rcases splitGap53 h.modT (by decide) (174) with m2|m2
       ·exact _P fun z=>FQ.f18 _k24 23 wax0 u1 high.eq lm J0 av F4 wax1 F0 J6 F1 wax2 u8 m8 m2 F5 m6 J3 z
       ·exact _P fun z=>FQ.f18 _k25 0 wax0 u1 high.eq lm J0 J5 av F4 wax1 J4 J6 F1 wax2 u8 m2 F5 J3 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 m4 p4)
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with m7|m7
     ·exact _P fun z=>FQ.f18 _k25 1 wax0 u1 high.eq J5 ie F4 wax1 J4 J6 F1 wax2 u5 ut u3 u9 F5 m4 m7 z
     ·exact _P fun z=>FQ.f18 _k25 2 wax0 u1 high.eq m7 av Q8 F4 wax1 un J6 F1 wax2 u5 u3 u9 F5 J3 high.w2 z
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m7|⟨m7,m5,u8,p1,n5,n6⟩
     ·exact _P fun z=>FQ.f18 _k25 3 wax0 u1 high.eq lm F4 wax1 F0 J6 m9 F1 wax2 u5 ut u9 F5 m4 m7 J3 z
     ·exact False.elim (FQ.f6 _k5 1 m7 m5 J8 u3 J3 high.w2)
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f18 _k25 4 wax0 u1 high.eq lm J5 ie F4 wax1 J4 J6 F1 wax2 u5 ut m9 u9 F5 m4 z
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f18 _k25 4 wax0 u1 high.eq lm J5 ie F4 wax1 J4 J6 F1 wax2 u5 ut m9 u9 F5 m4 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k25 5 u1 high.eq lm J0 J5 av uv J7 F4 J6 F1 m5 y7 wax0 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 6 u1 high.eq J5 J7 F4 J4 J6 F1 m8 y7 ut wax0 u3 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 7 u1 high.eq lm ie J7 F4 J6 F1 m8 y7 ut high.w5 wax0 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 8 u1 high.eq lm J5 ie J7 F4 J4 J6 F1 m8 y7 ut wax0 m9 u9 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 8 u1 high.eq lm J5 ie J7 F4 J4 J6 F1 m8 y7 ut wax0 m9 u9 F5 m4 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k25 9 u1 high.eq lm J0 J5 av uv J7 F4 J6 wax1 F1 m5 ge8 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 10 u1 high.eq J5 J7 F4 J4 J6 wax1 F1 m8 ut ge8 u3 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 11 u1 high.eq lm J5 J7 F4 J6 wax1 F1 m8 ut high.w5 ge8 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 12 u1 high.eq lm J5 ie J7 F4 J4 J6 wax1 F1 m8 ut ge8 m9 u9 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 12 u1 high.eq lm J5 ie J7 F4 J4 J6 wax1 F1 m8 ut ge8 m9 u9 F5 m4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 13 u1 high.eq k6 lm F7 av la J7 J8 F6 F4 J1 F1 y y2 ut J3 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 14 u1 high.eq lm F7 av la J7 J8 F6 F4 J1 F1 y y2 k6 ut J3 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 15 high.eq lm F7 av la J7 J8 F6 F4 J1 F1 y y2 ut u1 k6 J3 high.w2 z
theorem cashG256x68p6cace8e338:MixRules62 .psi 256 ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147:=by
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
  rcases cost with ⟨m1,m3,k8,p7⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩
   ·exact _P fun z=>FQ.f15 _k9 0 m1 ezr erz ue kwz J8 Q8 F4 m3 p7 u9 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f15 _k9 1 m1 ezr erz ue kwz J8 Q8 m3 p7 un J6 J1 u9 k9 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 5 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases splitGap53 h.modT (by decide) (130) with m6|m6
      ·rcases step53 k (63) with m2|m2
       ·exact _P fun z=>FQ.f16 _k10 10 m1 ezr av erz J7 F4 J4 J9 J2 J6 m5 m3 m8 m6 F5 m2 z
       ·exact _P fun z=>FQ.f16 _k10 11 m1 J0 ezr m2 av erz ue J7 F4 J4 J6 m5 m3 m8 F5 re z
      ·exact _P fun z=>FQ.f16 _k10 12 m1 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m5 m3 m6 F5 hz.hw z
     ·exact _P fun z=>FQ.f16 _k10 13 m1 J0 ezr ez av erz J7 J4 J9 J2 J6 m5 m3 u8 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m6,u4⟩|⟨m6,u4,k2⟩
      ·exact _P fun z=>FQ.f16 _k10 14 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m3 m5 m4 az F5 hz.hw z
      ·exact _P fun z=>FQ.f16 _k10 15 m1 ezr ez erz J7 J4 J9 J6 u4 m3 k2 m5 m4 az F5 hz.hw z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·exact _P fun z=>FQ.f16 _k10 16 m1 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m4 F5 F3 m8 J3 z
     ·exact _P fun z=>FQ.f16 _k10 17 m1 ezr ez J7 J8 Q8 un J6 m5 m3 u8 m4 F5 F3 m8 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67plus with m6|m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·exact _P fun z=>FQ.f16 _k10 18 m1 ez u5 erz J7 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 m6 z
      ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k10 20 m1 J5 erz J7 u4 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k10 21 m1 J5 u5 erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 z
      ·exact _P fun z=>FQ.f16 _k10 22 m1 J5 erz J7 m6 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 re z
      ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k11 0 m1 J5 erz J7 J4 J9 J2 J6 m5 m3 u8 ut u2 F5 m0 F3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero66 with m6|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·rcases h.zero67 with u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 m8 u0)
        ·exact _P fun z=>FQ.f16 _k11 1 m1 ezr erz J7 u0 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f16 _k11 2 m1 ezr erz J7 k3 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f16 _k11 3 m1 ezr erz J7 u0 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f16 _k11 4 m1 ezr erz J7 u0 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 m6 z
        ·exact _P fun z=>FQ.f16 _k11 5 m1 ezr erz J7 u0 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 m6 z
       ·exact _P fun z=>FQ.f16 _k11 6 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 7 m1 J5 erz J7 k0 m2 F4 J9 J6 m5 m3 ut F5 m0 F3 m6 z
       ·exact _P fun z=>FQ.f16 _k11 8 m1 J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 m6 z
       ·exact _P fun z=>FQ.f16 _k11 9 m1 J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 m6 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k11 10 m1 ezr erz J7 J8 Q8 F4 J4 un J6 m5 m3 u2 F5 m6 J3 z
     ·exact _P fun z=>FQ.f16 _k11 11 m1 ezr ez erz J7 Q8 J4 un J6 m5 m3 u8 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·exact _P fun z=>FQ.f16 _k11 12 m1 ez J5 u5 erz J7 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 z
     ·exact _P fun z=>FQ.f16 _k11 13 m1 ez J5 u5 erz J7 J4 J9 J6 m5 m3 u8 ut u2 F5 m0 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67 with m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k11 14 m1 erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k11 6 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 15 m1 ez erz J7 k0 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 16 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 17 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 18 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k11 19 m1 ezr erz J7 u4 m6 F4 J9 J6 m5 m3 ut F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 21 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k11 23 m1 J5 erz J7 m6 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 hz.hw z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 0 m1 ezr erz J7 m6 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 1 m1 J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 hz.hw z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 2 m1 ezr erz J7 m6 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 21 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k12 3 m1 ezr ez J7 J8 Q8 un J6 m5 m3 u8 m4 u2 F5 F3 J3 z
    ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m7,m5⟩|⟨m7,m5,u8⟩
     ·rcases h.zero67 with m6|m6|m6|⟨m6,u4⟩|m6|m6|m6
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact False.elim (FQ.f3 _k2 0 m8 m6)
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 4 m1 erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 m2 z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 15 m1 ez erz J7 k0 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 5 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 17 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 18 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 6 m1 ezr erz J7 u4 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 7 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·exact _P fun z=>FQ.f16 _k12 8 m1 J5 erz J7 m6 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 9 m1 ezr erz J7 m6 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 7 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 m8 m2)
       ·exact _P fun z=>FQ.f16 _k12 10 m1 ezr erz J7 m6 F4 J9 J6 m5 m3 ut u2 F5 m0 m2 re z
       ·exact _P fun z=>FQ.f16 _k10 19 m1 ez erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k11 20 m1 ez J5 erz J7 k0 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k12 7 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 z
       ·exact _P fun z=>FQ.f16 _k11 22 m1 ez J5 erz J7 m2 F4 J4 J9 J6 m5 m3 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f16 _k10 23 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 m5 m3 ut F5 m0 F3 z
     ·exact _P fun z=>FQ.f16 _k12 11 m1 ezr ez erz J7 J8 Q8 un J6 m5 m3 u8 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 6 m1 m4 h.so J5 h.b0 J4 J2 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 12 m1 J0 ezr J5 av erz J7 F4 J4 J9 J2 J6 m5 m3 m8 F5 z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·obtain ⟨m6,u4⟩:=compatibleZero67x2 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k12 13 m1 ezr ez erz J7 F4 J4 J9 J6 u4 m3 m5 m4 az F5 hz.hw z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 14 m1 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m4 F5 F3 m8 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 15 m1 J5 erz J7 F4 J4 J9 J2 J6 m5 m3 ut u2 F5 m0 F3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 16 m1 ezr ez erz J7 Q8 F4 J4 un J6 m5 m3 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 17 m1 ez J5 u5 erz J7 F4 J4 J9 J6 m5 m3 ut u2 F5 m0 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 18 m1 ezr ez J7 J8 Q8 F4 un J6 m5 m3 m4 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 19 m1 ezr ez erz J7 J8 Q8 F4 un J6 m5 m3 u2 F5 F3 J3 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 7 m4 h.so J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 20 J0 ezr ez erz J7 F4 h.q.ha J4 J9 J6 m3 m5 m1 m8 F5 hz.hw z
   ·rcases h.zeros60 with ⟨m0,m8⟩|⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·obtain ⟨m6,u4⟩:=compatibleZero67x3 (mix) m1 (by decide)
      exact _P fun z=>FQ.f16 _k12 21 ezr ez erz J7 F4 J4 J9 J6 m3 u4 m1 m5 m4 az F5 hz.hw z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 22 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m1 m4 F5 F3 m8 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k12 23 J5 erz J7 F4 J4 J9 J2 J6 m3 m5 ut m1 u2 F5 m0 F3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 0 ezr ez erz J7 Q8 F4 J4 un J6 m3 m5 m1 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 1 ez J5 u5 erz J7 F4 J4 J9 J6 m3 m5 ut m1 u2 F5 m0 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 2 ezr ez J7 J8 Q8 F4 un J6 m3 m5 m1 m4 u2 F5 F3 J3 z
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 3 ezr ez erz J7 J8 Q8 F4 un J6 m3 m5 m1 u2 F5 F3 J3 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·exact _P fun z=>FQ.f15 _k9 2 ez uv J7 kwz J8 F4 J6 J1 u3 kz ut m3 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k9 3 ez uv J7 kwz J8 J6 J1 m9 u3 kz ut m3 m1 F5 uk z
   ·exact _P fun z=>FQ.f15 _k9 4 ez m9 uv J7 kwz J8 F4 J6 J1 kz ut m3 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,k8⟩|⟨m1,m3,k8⟩|⟨m1,m3⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f16 _k13 4 m3 m8 F7 J5 uv J7 J8 Q8 F4 J1 hg m4 cm F5 uk J3 z
    ·exact _P fun z=>FQ.f16 _k13 5 m3 F7 J5 uv J7 m0 Q8 F4 J1 hg u5 ut m4 cm F5 J3 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f17 _k18 10 m3 m8 m4 F7 av J7 J8 Q8 F4 J4 un J1 hg m1 cm F5 J3 z
    ·exact _P fun z=>FQ.f17 _k18 11 m3 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg u5 m1 cm F5 J3 z
  ·rcases hf with m4|m4
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m7,m5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f16 _k13 6 m1 F7 J5 uv J7 Q8 F4 J1 hg m3 u8 ut m4 cm F5 J3 z
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 2 m7 m0)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 7 m1 m5 F7 J5 uv J7 Q8 F4 J1 m3 k2 m0 ut m4 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 8 m1 m7 F7 J5 uv J7 Q8 F4 J1 m3 k2 m5 ut m4 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f16 _k13 9 m1 F7 ie uv J7 Q8 F4 J1 m3 k2 ut m7 m5 m4 F5 J3 z
   ·rcases h.far1 hg more m1 with m0|m0
    ·obtain ⟨m7,m5,u8⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
     exact _P fun z=>FQ.f17 _k18 12 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 hg m3 u8 cm F5 J3 z
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 2 m7 m0)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 13 m1 m5 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 k2 m0 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 14 m1 m7 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 k2 m5 F5 J3 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k18 15 m1 m4 F7 av J7 J8 Q8 F4 F0 J4 J1 m3 k2 m7 m5 F5 J3 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 2 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·exact _P fun z=>FQ.f16 _k13 10 her F7 J5 uv J8 Q8 F4 m9 J1 u5 m1 k8 cm F5 gr J3 z
    ·exact False.elim (FQ.f3 _k2 3 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f3 _k2 3 m0 m4)
    ·exact _P fun z=>FQ.f17 _k18 16 J0 her J5 av uv J7 J8 Q8 F4 m8 m4 k8 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k18 17 J0 her J5 av uv J7 J8 Q8 F4 k8 m9 m1 cm F5 gr J3 hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f17 _k18 18 J0 her J5 av uv J7 h.b0 Q8 F4 m3 m9 m1 cm F5 gr J3 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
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
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 16 F7 av J8 Q8 F4 hL F0 J4 J6 J1 hg m5 wax1 hs m4 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 19 F7 ie uv J8 F4 hL J6 J1 hg u4 wax1 ut hs m4 F5 m6 J3 z
     ·obtain ⟨m6,u4⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 17 F7 av J8 Q8 F4 F0 J4 J6 J1 hg p1 wax1 wax3 hs m4 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 20 F7 ie uv J8 F4 J6 J1 hg k1 wax1 wax3 ut hs m4 F5 m6 J3 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 3 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 18 F7 av J8 Q8 F4 F0 J4 J6 J1 hg p1 wax1 hs m4 wax3 F5 m7 J3 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 21 u1 F7 ie uv J8 F4 J6 J1 k1 wax1 ut hs wax3 m4 F5 m0 J3 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 4 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 19 u1 F7 av ue J8 Q8 F4 un J6 J1 rv hs m4 u8 wax2 lmu2 F5 J3 z
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
     ·rcases step53 w (0) with m2|m2
      ·exact _P fun z=>FQ.f16 _k13 11 u1 hk ue J8 Q8 F4 J6 J1 wax0 u8 wax2 F5 m6 uk re m2 z
      ·rcases h.uCases with u0|⟨u0,k3,n3,n9,Q0⟩
       ·rcases step53 i (0) with u7|u7
        ·exact _P fun z=>FQ.f16 _k13 12 u1 m2 F7 Q8 F4 J4 J6 J1 hs wax0 u8 wax2 u7 F5 u0 J3 z
        ·exact _P fun z=>FQ.f16 _k13 13 u1 hk u7 F7 Q8 F4 J6 J1 wax0 u8 wax2 F5 m6 u0 J3 re z
       ·rcases h.cash67 with u7|⟨u7,n4⟩
        ·exact False.elim (FQ.f1 _k0 0 k3 u7)
        ·exact _P fun z=>FQ.f17 _k18 22 u1 hk h.q.hv.2 ue F4 J6 J1 u0 n3 wax0 u8 wax2 n4 F5 m6 uk J3 z
     ·have vr:=hv m6
      rcases nearDiv53 nuq2 with m2|⟨m2,k0⟩
      ·exact _P fun z=>FQ.f17 _k18 23 u1 m6 F7 h.q.hv.2 Q8 F4 J6 J1 hs wax0 u8 wax2 m4 F5 m2 p2 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with u0|u0
       ·exact False.elim (FQ.f2 _k1 1 vr u0 J3)
       ·exact _P fun z=>FQ.f16 _k13 14 u1 m6 F7 J8 Q8 F4 J6 J1 u0 hs wax0 u8 wax2 F5 p2 J3 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f19 _k28 15 y2 y F7 av J8 Q8 F4 hL F0 J4 J1 u1 hs m4 m0 cm lmu2 F5 J3 z
    ·exact _P fun z=>FQ.f19 _k28 16 y2 y F7 av J8 Q8 F4 F0 J4 J1 u1 hs m4 m0 cm lmu2 lmu F5 J3 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f19 _k28 17 hk y2 y F7 h.q.hv.2 av J8 Q8 F4 un J1 u1 m7 m4 cm lmu F5 m0 J3 z
     ·exact _P fun z=>FQ.f18 _k25 20 y2 y F7 ie uv Q8 F4 J1 u1 ut hs m4 m7 cm lmu2 F5 m0 J3 z
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f19 _k28 18 y2 y F7 av ue J8 Q8 F4 un J1 u1 rv hs m7 m8 cm lmu F5 J3 z
     ·exact _P fun z=>FQ.f18 _k25 21 y2 y F7 uv ue J8 F4 J1 u1 rv ut hs m0 m8 m7 cm F5 J3 z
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
  rcases h.bucket hg with u1|⟨u1,k6⟩|⟨u1,k6⟩|⟨u1,k6⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 8 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k6 9 wax0 high.eq F7 J5 hw F6 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 0 wax0 high.eq F7 av hw la F6 F4 wax1 J4 J6 J1 hg u3 wax2 ut J3 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with m0|⟨m0,m8,u5,u2,p8⟩
    ·rcases step53 r (230) with m7|m7
     ·rcases splitGap53 h.q.hp (by decide) (114) with m6|m6
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 7 wax0 high.eq F7 J5 F6 J4 F0 hg m6 J3)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 8 wax0 high.eq F7 ie F6 J4 F0 hg m6 m7)
     ·rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·exact _P fun z=>FQ.f17 _k19 1 wax0 u1 high.eq m7 F7 la J7 J8 Q8 F4 J6 J1 m9 wax1 m6 m0 J3 z
      ·rcases splitGap53 h.q.hp (by decide) (115) with m2|m2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 9 wax0 high.eq u4 hg k1 m2 J3)
       ·exact _P fun z=>FQ.f17 _k19 2 wax0 u1 u4 m6 high.eq J0 ie J7 J8 Q8 F4 J6 m9 wax1 m2 F5 m0 z
    ·exact _P fun z=>FQ.f17 _k19 3 wax0 high.eq F7 uv J7 J8 F4 J6 J1 m8 hg u5 m9 wax1 F5 um J3 z
   ·obtain ⟨m4,m9,u3,u9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 4 wax0 high.eq F7 av la J8 F6 F4 wax1 J4 J6 J1 hg u9 wax3 ut J3 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with m0|⟨m0,m8,u5,u2,p8⟩
    ·rcases step53 r (179) with m7|m7
     ·rcases step53 i (0) with m6|m6
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 10 wax0 high.eq F7 F6 J4 F0 hg m6 m7)
      ·rcases step53 r (178) with m2|m2
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 11 wax0 high.eq F7 J5 F6 J4 F0 hg m2)
       ·rcases step53 w (333) with u0|u0
        ·exact _P fun z=>FQ.f16 _k13 15 m4 u1 m6 m2 J5 J7 Q8 F4 J6 J1 wax2 u3 F5 m0 J3 u0 z
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 12 wax0 u0 F7 J5 F6 J4 m7)
     ·rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·rcases h.highCash64 high with ⟨m2,k0⟩|m2|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩
       ·exact _P fun z=>FQ.f16 _k13 16 wax0 u1 m7 F7 J7 J8 F4 J6 J1 m2 wax2 u3 F5 m6 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k19 5 wax0 u1 high.eq m7 J7 J8 Q8 F4 J6 J1 wax2 u3 F5 m2 m6 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k19 6 wax0 high.eq F7 J7 J8 Q8 F4 J6 J1 k0 hg wax2 u3 F5 m6 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k19 7 wax0 high.eq J0 F7 J5 J7 F6 Q8 F4 J4 J6 hg wax2 u3 k5 m0 J3 z
      ·rcases step53 r (180) with m2|m2
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 13 wax0 high.eq u4 hg k1 m2)
       ·exact _P fun z=>FQ.f17 _k19 8 wax0 u1 u4 m6 high.eq m2 J7 J8 Q8 F4 J6 J1 wax2 u3 F5 m0 J3 z
    ·exact _P fun z=>FQ.f17 _k19 9 wax0 high.eq F7 uv J7 J8 F4 J6 J1 m8 hg u5 wax2 u3 F5 um J3 z
   ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
    ·rcases h.cash67 with m0|⟨m0,m8⟩
     ·exact False.elim (FQ.f1 _k0 0 m4 m0)
     ·obtain ⟨m7,m5,u8,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with m2|m2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 14 lm J5 J4 F0 hg m2 J3)
       ·rcases h.uCases with u0|⟨u0,k3,n3,n9,Q0⟩
        ·rcases step53 T (355) with u7|u7
         ·rcases splitGap53 h.modT (by decide) (88) with u6|u6
          ·rcases step53 p (286) with k4|k4
           ·rcases step53 b (0) with k7|k7
            ·rcases step53 i (0) with p3|p3
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 15 wax0 high.eq u1 lm J0 h.q.he.1 high.w5 p3 k4)
             ·exact _P fun z=>FQ.f17 _k19 10 wax0 u1 high.eq lm p3 F4 wax1 J6 u8 wax2 m2 m8 u6 k7 m6 u0 J3 z
            ·rcases step53 p (283) with p3|p3
             ·rcases step53 a (1) with p6|p6
              ·exact False.elim (FQ.f12 _k8 0 wax0 u1 high.eq k7 ie J4 un m2 m8 u6 F5 p6 p3)
              ·exact _P fun z=>FQ.f17 _k19 11 wax0 u1 high.eq lm k7 p6 F4 wax1 J6 u8 wax2 m8 u6 F5 m6 u0 J3 z
             ·rcases step53 k (212) with p6|p6
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq u1 lm J5 ie J4 p6)
              ·exact _P fun z=>FQ.f17 _k19 12 wax0 u1 high.eq k7 p6 F4 wax1 J6 u8 wax2 m8 u6 F5 m6 u0 J3 k4 z
           ·rcases step53 b (0) with k7|k7
            ·rcases splitGap53 h.modT (by decide) (86) with p3|p3
             ·exact _P fun z=>FQ.f17 _k19 13 wax0 u1 high.eq lm J8 F4 wax1 J6 u8 wax2 m2 m8 p3 k7 m6 u0 J3 z
             ·rcases step53 a (0) with p6|p6
              ·rcases step53 k (213) with n7|n7
               ·exact _P fun z=>FQ.f17 _k19 14 wax0 u1 high.eq J0 F4 wax1 J4 J6 u8 wax2 m2 m8 k7 p6 n7 u0 high.w2 z
               ·exact _P fun z=>FQ.f17 _k19 15 wax0 u1 high.eq J0 n7 J8 F4 wax1 F0 J6 u8 wax2 m8 k7 m6 u0 J3 z
              ·exact _P fun z=>FQ.f17 _k19 16 wax0 u1 high.eq lm J0 p6 k4 F4 wax1 J6 u8 wax2 m8 k7 m6 u0 J3 z
            ·rcases step53 k (212) with p3|p3
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq u1 lm J5 ie J4 p3)
             ·exact _P fun z=>FQ.f17 _k19 17 wax0 u1 high.eq k7 p3 F4 wax1 J6 u8 wax2 m2 m8 u6 F5 m6 u0 J3 z
          ·exact False.elim (FQ.f2 _k1 5 un u6 u7)
         ·rcases step53 k (212) with u6|u6
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq u1 lm J5 ie J4 u6)
          ·rcases step53 p (283) with k4|k4
           ·rcases step53 b (0) with k7|k7
            ·exact _P fun z=>FQ.f17 _k19 18 wax0 u1 high.eq J0 u6 u7 F4 wax1 J6 u8 wax2 m2 k7 m6 u0 J3 k4 z
            ·exact _P fun z=>FQ.f17 _k19 19 wax0 u1 high.eq J0 k7 u6 F4 wax1 J6 u8 wax2 m2 m8 F5 m6 u0 J3 z
           ·rcases step53 b (0) with k7|k7
            ·exact _P fun z=>FQ.f17 _k19 20 wax0 u1 high.eq lm J0 k4 u7 F4 wax1 J6 u8 wax2 m2 k7 m6 u0 J3 z
            ·exact _P fun z=>FQ.f17 _k19 21 wax0 u1 high.eq k7 u6 k4 F4 wax1 J6 u8 wax2 m2 m8 F5 m6 u0 J3 z
        ·rcases splitGap53 h.q.hp (by decide) (85) with u7|u7
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 17 lm J5 J4 hg n3 u7 J3)
         ·exact _P fun z=>FQ.f17 _k19 22 wax0 u1 high.eq J0 J5 ie F4 wax1 J6 u8 wax2 u7 high.w5 m8 F5 m6 um z
      ·exact False.elim (FQ.f1 _k0 0 m4 p4)
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with m7|m7
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 14 lm J5 J4 F0 hg m7 J3)
     ·rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·rcases step53 a (0) with m2|m2
       ·exact _P fun z=>FQ.f17 _k19 23 wax0 u1 high.eq lm ie F4 wax1 J6 u5 wax2 m7 ut u9 F5 m4 m2 m6 z
       ·rcases step53 p (798) with u0|u0
        ·exact _P fun z=>FQ.f17 _k20 0 wax0 u1 high.eq J5 m9 F4 wax1 J4 J6 u5 wax2 ut u9 F5 m4 J3 u0 z
        ·exact _P fun z=>FQ.f17 _k20 1 wax0 u1 high.eq m2 u0 J5 F4 wax1 J6 u5 wax2 ut u3 F5 m4 m6 J3 z
      ·exact _P fun z=>FQ.f17 _k20 2 wax0 u1 u4 m6 high.eq J5 Q8 F4 wax1 J6 u5 wax2 u9 F5 p2 J3 high.w2 z
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with m7|⟨m7,m5,u8,p1,n5,n6⟩
     ·rcases step53 b (0) with m6|m6
      ·rcases step53 i (0) with m2|m2
       ·rcases step53 k (213) with u0|u0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 18 wax0 high.eq u1 lm m9 m2 m7 u0)
        ·exact _P fun z=>FQ.f17 _k20 3 wax0 u1 high.eq u0 J8 F4 wax1 F0 J6 u5 wax2 ut u9 m6 m4 m7 J3 z
       ·exact False.elim (FQ.f3 _k2 4 m2 m9 m7 J3)
      ·exact False.elim (FQ.f4 _k3 0 m6 m9 F5 m7 J3)
     ·exact False.elim (FQ.f6 _k5 1 m7 m5 J8 u3 J3 high.w2)
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 4 wax0 u1 high.eq lm ie F4 wax1 J4 J6 u5 wax2 ut m9 u9 F5 m4 J3 z
    ·obtain ⟨m0,m8,u5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 4 wax0 u1 high.eq lm ie F4 wax1 J4 J6 u5 wax2 ut m9 u9 F5 m4 J3 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 5 u1 high.eq lm J0 J5 av uv J7 F4 J6 m5 y7 wax0 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 6 u1 high.eq J5 J7 F4 J4 J6 m8 y7 ut wax0 u3 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 7 u1 high.eq lm ie J7 F4 J6 m8 y7 ut high.w5 wax0 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 8 u1 high.eq lm ie J7 F4 J4 J6 m8 y7 ut wax0 m9 u9 F5 m4 J3 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 8 u1 high.eq lm ie J7 F4 J4 J6 m8 y7 ut wax0 m9 u9 F5 m4 J3 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 9 u1 high.eq lm J0 J5 av uv J7 F4 J6 wax1 m5 ge8 m8 F5 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 10 u1 high.eq J5 J7 F4 J4 J6 wax1 m8 ut ge8 u3 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 11 u1 high.eq lm ie J7 F4 J6 wax1 m8 ut high.w5 ge8 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 12 u1 high.eq lm ie J7 F4 J4 J6 wax1 m8 ut ge8 m9 u9 F5 m4 J3 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 12 u1 high.eq lm ie J7 F4 J4 J6 wax1 m8 ut ge8 m9 u9 F5 m4 J3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 u1 with m4|⟨m4,m9⟩|m4
   ·exact _P fun z=>FQ.f17 _k20 13 u1 high.eq k6 F7 av la J7 J8 F6 F4 J4 J1 y2 y ut m4 J3 z
   ·exact _P fun z=>FQ.f17 _k20 14 m4 u1 high.eq k6 F7 av la J8 F6 F4 m9 J4 J1 y2 y ut J3 z
   ·rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2,p8⟩|⟨m0,m8,u5,u2,p8⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·rcases h.vCases with m6|⟨m6,u4,k2,k1,p4,p2⟩
      ·exact _P fun z=>FQ.f17 _k20 15 u1 high.eq k6 lm J0 J5 av J7 F4 y2 y m4 m5 F5 m6 J3 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 m0 p4)
    ·rcases step53 p (373) with m7|m7
     ·exact _P fun z=>FQ.f17 _k20 16 u1 high.eq k6 J5 J7 m8 F4 J4 y2 y m4 ut u5 u2 F5 m0 m7 z
     ·exact _P fun z=>FQ.f17 _k20 17 u1 high.eq k6 m7 av J7 Q8 F4 un y2 y m4 u5 u2 F5 J3 high.w2 z
    ·rcases h.vCases with m7|⟨m7,m5,u8,p1,n5,n6⟩
     ·exact _P fun z=>FQ.f17 _k20 18 u1 high.eq k6 lm J7 F4 F0 m8 y2 y m4 ut u2 F5 m0 m7 J3 z
     ·exact False.elim (FQ.f6 _k5 1 m7 m5 J8 u5 J3 high.w2)
    ·exact _P fun z=>FQ.f17 _k20 19 u1 high.eq k6 lm ie J7 F4 J4 y2 y m4 ut m8 u2 F5 m0 J3 z
    ·exact _P fun z=>FQ.f17 _k20 19 u1 high.eq k6 lm ie J7 F4 J4 y2 y m4 ut m8 u2 F5 m0 J3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 u1 with m4|⟨m4,m9,u3⟩|m4
   ·exact _P fun z=>FQ.f17 _k20 20 u1 high.eq F7 av la J7 J8 F6 F4 J4 J1 y2 y k6 ut m4 J3 z
   ·exact _P fun z=>FQ.f17 _k20 21 m4 u1 high.eq lm F7 av la J8 F6 F4 m9 J1 y2 y k6 ut J3 z
   ·exact _P fun z=>FQ.f17 _k20 22 u1 high.eq lm J0 J5 av J7 Q8 F4 F0 y2 y m4 k6 F5 J3 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k20 23 high.eq lm F7 av la J7 J8 F4 J1 y2 y ut u1 k6 F5 J3 high.w2 z
theorem cashG64x68p81fa6ae574:MixRules62 .aux 64 ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have J9:=h.q.hr;have F1:=h.q.hX;have F3:=h.limit;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨m1,m3,k8,p7⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3⟩
  ·rcases compatibleZero67x0 (mix) m1 (by decide) with ⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩
   ·exact _P fun z=>FQ.f16 _k13 17 m1 ezr F7 erz ue J8 Q8 F4 m3 k8 p7 u9 un J6 J1 F5 z
   ·exact _P fun z=>FQ.f16 _k13 18 m1 ezr F7 erz ue J8 Q8 m3 k8 p7 un J6 J1 u9 k9 F5 z
  ·rcases compatibleZero67x1 (mix) m1 (by decide) with ⟨m4,m9⟩|⟨m4,m9,u3⟩
   ·rcases h.fix with m0|⟨m0,m8,u5⟩
    ·rcases h.noGPay with m7|⟨m7,m5⟩|m7
     ·exact _P fun z=>FQ.f17 _k21 0 m1 m7 J5 erz J7 F4 J4 J2 J6 J1 F1 m3 m9 ut az F5 m0 z
     ·exact False.elim (FQ.f1 _k0 0 m7 m0)
     ·rcases h.zeros60 with ⟨m6,u4⟩|⟨m6,u4⟩|⟨m6,u4,k2,k1⟩|⟨m6,u4,k2,k1⟩|⟨m6,u4,k2,k1⟩|⟨m6,u4,k2,k1⟩|⟨m6,u4,k2,k1⟩
      ·exact False.elim (FQ.f1 _k0 0 m6 m0)
      ·exact _P fun z=>FQ.f17 _k21 1 m1 ezr ez J7 J8 Q8 F4 un J6 F1 m3 m9 m7 F5 F3 u4 J3 z
      ·rcases h.zero67plus with m2|m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·exact _P fun z=>FQ.f17 _k21 2 m1 J5 erz J7 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 m2 z
       ·exact _P fun z=>FQ.f17 _k21 3 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k21 4 m1 ezr J5 erz J7 k0 Q8 F4 J4 un J6 F1 m3 m9 F5 F3 hz.hw z
       ·exact _P fun z=>FQ.f17 _k21 5 m1 J5 k2 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 z
       ·exact _P fun z=>FQ.f17 _k21 6 m1 ezr J5 erz J7 m2 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
      ·rcases h.zero66 with m2|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k21 8 m1 ezr erz J7 J8 Q8 F4 J9 un J6 F1 m3 m9 k1 F5 u0 m2 z
        ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k21 10 m1 J5 erz J7 k3 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 m2 z
        ·exact _P fun z=>FQ.f17 _k21 11 m1 J5 erz J7 u0 F4 J4 J9 J6 F1 m3 m9 ut k1 F5 m0 m2 z
        ·exact _P fun z=>FQ.f17 _k21 12 m1 J5 erz J7 u0 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 m2 z
        ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k21 13 m1 ezr erz J7 J8 Q8 F4 J4 un J6 F1 m3 m9 k1 F5 m2 J3 z
      ·exact _P fun z=>FQ.f17 _k21 14 m1 ez k2 erz J7 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
      ·rcases h.neg hz with m2|⟨m2,k0⟩
       ·rcases h.vCases with u0|⟨u0,k3,n3,n9,Q0,Q3⟩
        ·rcases h.zero67 with u7|u7|u7|⟨u7,n4⟩|u7|u7|u7
         ·exact False.elim (FQ.f1 _k0 0 u7 m0)
         ·exact False.elim (FQ.f3 _k2 0 u4 u7)
         ·rcases h.zero67plus with u6|u6|u6|u6|⟨u6,p5⟩|u6|u6|u6
          ·exact False.elim (FQ.f1 _k0 0 u6 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u6)
          ·exact _P fun z=>FQ.f17 _k21 15 m1 erz J7 u7 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 u6 z
          ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 16 m1 ez J5 erz J7 p5 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 17 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f17 _k21 18 m1 J5 erz J7 u6 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 re z
          ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
         ·rcases h.zero67plus with u6|u6|u6|u6|⟨u6,p5⟩|u6|u6|u6
          ·exact False.elim (FQ.f1 _k0 0 u6 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u6)
          ·exact _P fun z=>FQ.f17 _k21 19 m1 erz J7 n4 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u6 u0 re z
          ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 16 m1 ez J5 erz J7 p5 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 17 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f17 _k21 20 m1 ez J5 erz J7 u6 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
         ·exact _P fun z=>FQ.f17 _k21 21 m1 J5 erz J7 u7 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
         ·rcases h.zero67plus with u6|u6|u6|u6|⟨u6,p5⟩|u6|u6|u6
          ·exact False.elim (FQ.f1 _k0 0 u6 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u6)
          ·exact _P fun z=>FQ.f17 _k21 22 m1 erz J7 u7 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u6 u0 re z
          ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 16 m1 ez J5 erz J7 p5 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 17 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f17 _k21 20 m1 ez J5 erz J7 u6 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
         ·rcases h.zero67plus with u6|u6|u6|u6|⟨u6,p5⟩|u6|u6|u6
          ·exact False.elim (FQ.f1 _k0 0 u6 m0)
          ·exact False.elim (FQ.f3 _k2 0 u4 u6)
          ·exact _P fun z=>FQ.f17 _k21 23 m1 erz J7 u7 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u6 u0 re z
          ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 16 m1 ez J5 erz J7 p5 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 17 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
          ·exact _P fun z=>FQ.f17 _k21 20 m1 ez J5 erz J7 u6 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 z
          ·exact _P fun z=>FQ.f17 _k21 7 m1 J5 erz J7 u6 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv u0
         exact _P fun z=>FQ.f17 _k22 0 m4 k3 u0 ve J7 J8 Q8 F4 m2 J6 vr F1 m3 m9 k1 F5 Q3 z
       ·rcases h.zero67 with u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k22 1 m1 ezr J7 u0 J8 Q8 F4 J9 un J2 J6 F1 m3 m9 F5 F3 m2 z
        ·exact _P fun z=>FQ.f17 _k22 2 m1 ezr ue J7 k3 Q8 F4 J9 un J2 J6 F1 m3 m9 F5 F3 m2 z
        ·exact _P fun z=>FQ.f17 _k22 3 m1 ezr J7 u0 J8 Q8 F4 h.q.ha J9 un J2 J6 F1 m3 m9 F5 m2 z
        ·exact _P fun z=>FQ.f17 _k22 4 m1 ezr ue J7 u0 Q8 F4 J9 un J2 J6 F1 m3 m9 F5 F3 m2 z
        ·exact _P fun z=>FQ.f17 _k22 5 m1 ezr ue J7 u0 Q8 F4 J9 un J2 J6 F1 m3 m9 F5 F3 m2 z
      ·rcases h.zero67 with m2|m2|m2|⟨m2,k0⟩|m2|m2|m2
       ·exact False.elim (FQ.f1 _k0 0 m2 m0)
       ·exact False.elim (FQ.f3 _k2 0 u4 m2)
       ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k22 6 m1 erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 u0 z
        ·exact _P fun z=>FQ.f17 _k21 3 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 7 m1 J5 erz J7 k3 F4 J4 J9 J6 F1 m3 m9 ut F5 m0 F3 re z
        ·exact _P fun z=>FQ.f17 _k22 8 m1 J5 erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f17 _k22 9 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 10 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
       ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k22 11 m1 ezr erz J7 k0 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u0 re z
        ·exact _P fun z=>FQ.f17 _k21 9 m1 J5 erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 12 m1 ez erz J7 k3 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 13 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f17 _k22 9 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 10 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
       ·exact _P fun z=>FQ.f17 _k22 14 m1 ez erz J7 m2 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
       ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k22 15 m1 ezr erz J7 m2 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u0 re z
        ·exact _P fun z=>FQ.f17 _k21 3 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 12 m1 ez erz J7 k3 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 13 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f17 _k22 9 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 10 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
       ·rcases h.zero67plus with u0|u0|u0|u0|⟨u0,k3⟩|u0|u0|u0
        ·exact False.elim (FQ.f1 _k0 0 u0 m0)
        ·exact False.elim (FQ.f3 _k2 0 u4 u0)
        ·exact _P fun z=>FQ.f17 _k22 16 m1 ezr erz J7 m2 F4 J9 J6 F1 m3 m9 ut k1 F5 m0 u0 re z
        ·exact _P fun z=>FQ.f17 _k21 3 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 12 m1 ez erz J7 k3 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 13 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut k1 F5 m0 z
        ·exact _P fun z=>FQ.f17 _k22 9 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
        ·exact _P fun z=>FQ.f17 _k22 10 m1 ez erz J7 u0 F4 J4 J9 J2 J6 F1 m3 m9 ut F5 m0 F3 z
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·exact _P fun z=>FQ.f17 _k22 17 m1 J0 ezr J5 av erz J7 F4 J4 J9 J2 J6 F1 m3 m9 m5 F5 z
   ·exact _P fun z=>FQ.f17 _k22 18 m1 J0 ezr ez erz J7 h.q.ha J4 J9 J2 J6 m9 F1 m3 u3 rb F5 z
  ·rcases h.fix with m4|⟨m4,m9,u3⟩
   ·obtain ⟨m0,m8⟩:=compatibleZero67x2 (mix) m1 (by decide)
    exact _P fun z=>FQ.f16 _k13 19 m1 ez J5 erz J7 F4 J4 J9 J6 F1 m8 m3 ut rb F5 m4 z
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x2 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k22 19 m1 J0 ezr J5 av erz J7 F4 J4 J9 J2 J6 F1 m5 m3 m8 F5 z
  ·rcases h.noGPay with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f8 _k6 10 m4 F7 J5 h.b0 J4 J2 m1 az hz.hw)
   ·rcases h.cash67 with m0|⟨m0,m8⟩
    ·exact False.elim (FQ.f1 _k0 0 m4 m0)
    ·obtain ⟨m7,m5⟩:=compatibleZero67x3 (mix) m1 (by decide)
     exact _P fun z=>FQ.f17 _k22 20 J0 ezr ez av erz J7 F4 J4 J6 m3 F1 m5 m1 m8 F5 re hz.hw z
   ·obtain ⟨m0,m8⟩:=compatibleZero67x3 (mix) m1 (by decide)
    exact _P fun z=>FQ.f17 _k22 21 ezr ez av erz J7 Q8 F4 J4 J9 J2 J6 m3 F1 m8 m1 m4 F5 z
  ·rcases compatibleZero67x4 (mix) m1 (by decide) with ⟨m4,m9,u3⟩|⟨m4,m9,u3⟩|⟨m4,m9⟩
   ·rcases h.vCases with m0|⟨m0,m8,u5,u2,p8,p9⟩
    ·rcases h.fix with m7|⟨m7,m5,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with m6|m6
      ·exact False.elim (FQ.f6 _k5 2 ez kwz J4 m1 m6)
      ·rcases h.zeros60 with ⟨m2,k0⟩|⟨m2,k0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩|⟨m2,k0,k5,p0⟩
       ·exact False.elim (FQ.f1 _k0 0 m2 m7)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u0|u0
        ·rcases step53 r (16) with u7|u7
         ·exact _P fun z=>FQ.f16 _k13 20 m4 F7 J7 m9 J8 F4 J6 J1 u3 m6 ut m3 F5 m7 m0 u7 z
         ·exact _P fun z=>FQ.f18 _k25 22 m4 u7 J7 m9 J8 F4 J6 J1 u3 ut m3 u0 F5 m7 ay m0 k0 J3 z
        ·rcases step53 w (0) with u7|u7
         ·exact _P fun z=>FQ.f16 _k13 21 m4 J7 m9 kwz J8 F4 J6 J1 u3 m6 ut m3 F5 m7 m0 u7 z
         ·exact _P fun z=>FQ.f16 _k13 22 ez u7 F7 J7 m9 h.b0 F4 J4 J6 J1 u3 ut m3 m1 m7 J3 z
       ·exact _P fun z=>FQ.f17 _k22 22 F7 k0 k5 J7 m9 J8 F4 J6 J1 u3 ut m3 m1 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k22 23 F7 k0 k5 J7 m9 J8 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k22 22 F7 k0 k5 J7 m9 J8 F4 J6 J1 u3 ut m3 m1 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k23 0 F7 k0 k5 J7 m9 J8 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
       ·exact _P fun z=>FQ.f17 _k23 1 ez F7 k0 k5 J7 m9 F4 J6 u3 ut m3 m1 p0 F5 m7 m0 J3 z
     ·rcases h.uCases with m6|⟨m6,u4,k2,k1,p4⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with m2|m2
       ·exact False.elim (FQ.f6 _k5 2 ez kwz J4 m1 m2)
       ·rcases splitGap53 h.modT (by decide) (0) with u0|u0
        ·exact False.elim (FQ.f2 _k1 6 m7 u0 m6)
        ·rcases step53 w (0) with u7|u7
         ·exact _P fun z=>FQ.f16 _k13 23 m4 J7 m9 kwz J8 F4 J6 J1 u3 m2 m3 u0 F5 m0 m6 u7 z
         ·exact _P fun z=>FQ.f16 _k14 0 ez u7 F7 J7 m9 h.b0 F4 J4 J6 J1 u3 m3 u0 m1 m6 J3 z
      ·rcases h.cash67 with m2|⟨m2,k0⟩
       ·exact False.elim (FQ.f1 _k0 0 m7 m2)
       ·rcases splitGap53 h.q.hp (by decide) (7) with u0|u0
        ·exact False.elim (FQ.f6 _k5 2 ez kwz J4 m1 u0)
        ·rcases step53 T (10) with u7|u7
         ·exact _P fun z=>FQ.f17 _k23 2 J7 m9 J8 F4 J6 m6 k2 u3 u0 m3 m1 k0 F5 u7 m0 uk J3 z
         ·exact _P fun z=>FQ.f16 _k14 1 u7 J7 m9 J8 F4 J6 J1 u3 u0 m3 F5 m0 uk um J3 z
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv m0
     rcases h.neg hz with m7|⟨m7,m5⟩
     ·exact _P fun z=>FQ.f16 _k14 2 m0 ve J7 m9 J8 Q8 F4 m7 J6 J1 u2 u3 m3 m1 F5 p9 z
     ·exact _P fun z=>FQ.f16 _k14 3 m0 ve J7 m9 J8 Q8 F4 J6 J1 u3 kz m3 m1 F5 m5 p9 z
   ·exact _P fun z=>FQ.f16 _k14 4 ez uv J7 kwz J8 J6 J1 m9 F1 u3 kz ut m3 m1 F5 uk z
   ·exact _P fun z=>FQ.f16 _k14 5 ez m9 uv J7 kwz J8 F4 J6 J1 F1 kz ut m3 m4 F5 uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F1:=h.q.hX;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨m1,m3⟩|⟨m1,m3⟩|⟨m1,m3,k8⟩|⟨m1,m3,k8⟩|⟨m1,m3⟩
  ·rcases hf with m4|m4
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f17 _k23 3 m3 m8 J5 ie uv J7 J8 F4 J1 hg F1 ut m4 cm F5 uk z
    ·exact _P fun z=>FQ.f17 _k23 4 m3 F7 J5 ie uv J7 m0 J8 F4 J1 hg F1 u5 ut m4 cm F5 z
   ·rcases compatibleFar67x0 (costs53 mix hp) m1 (by decide) with ⟨m0,m8⟩|⟨m0,m8,u5⟩
    ·exact _P fun z=>FQ.f18 _k25 23 m3 m8 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 hg F1 m1 cm F5 z
    ·exact _P fun z=>FQ.f18 _k26 0 m3 m4 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 hg F1 u5 m1 cm F5 z
  ·rcases h.far1 hg more m1 with m4|m4
   ·obtain ⟨m0,m8,u5⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
    rcases hf with m7|m7
    ·exact _P fun z=>FQ.f17 _k23 5 m1 F7 J5 ie uv J7 Q8 F4 m4 J1 hg m3 u5 ut m7 cm F5 z
    ·exact _P fun z=>FQ.f18 _k26 1 m1 m7 F7 av J7 J8 Q8 F4 m4 F0 J4 J2 J1 hg m3 u5 cm F5 z
   ·rcases hf with m0|m0
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 3 m7 m4)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 m1 m5 F7 J5 ie uv J7 J8 F4 J1 m3 F1 k2 m4 ut m0 F5 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 7 m1 m7 F7 J5 ie uv J7 J8 F4 J1 m3 F1 k2 m5 ut m0 F5 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f17 _k23 8 m1 F7 J5 ie uv J7 J8 F4 J1 m3 F1 k2 ut m7 m5 m0 F5 z
    ·rcases h.bucket hg with m7|⟨m7,m5⟩|⟨m7,m5⟩|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 3 m7 m4)
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k26 2 m1 m5 m0 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m3 F1 k2 m4 F5 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k26 3 m1 m7 m0 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m3 F1 k2 m5 F5 z
     ·obtain ⟨m6,u4,k2⟩:=compatibleFar67x1 (costs53 mix hp) m1 (by decide)
      exact _P fun z=>FQ.f18 _k26 4 m1 m0 F7 av J7 J8 Q8 F4 F0 J4 J2 J1 m3 F1 k2 m7 m5 F5 z
  ·rcases id hp with m4|⟨m4,m9⟩|m4
   ·exact False.elim (FQ.f3 _k2 5 m1 m4)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·rcases hf with m7|m7
     ·exact _P fun z=>FQ.f17 _k23 9 F7 J5 ie uv J8 F4 m9 J1 hg F1 u5 m1 ut m7 k8 cm F5 z
     ·exact _P fun z=>FQ.f18 _k26 5 m7 ie av J8 Q8 F4 m9 un J2 J1 hg F1 u5 m1 k8 cm F5 ef z
    ·exact False.elim (FQ.f3 _k2 6 m4 m0)
   ·rcases compatibleFar67x2 (costs53 mix hp) m1 (by decide) with ⟨m0,m8,u5⟩|⟨m0,m8⟩
    ·exact False.elim (FQ.f3 _k2 6 m0 m4)
    ·exact _P fun z=>FQ.f18 _k26 6 J0 her J5 ie av uv J7 J8 F4 F1 m8 ut m4 k8 cm F5 gr hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x3 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f18 _k26 7 J0 her J5 ie av uv J7 J8 F4 F1 k8 m9 ut m1 cm F5 gr hw z
  ·obtain ⟨m4,m9⟩:=compatibleFar67x4 (costs53 mix hp) m1 (by decide)
   exact _P fun z=>FQ.f18 _k26 8 J0 her J5 ie av uv J7 J8 F4 m3 F1 m9 ut m1 cm F5 gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J1:=h.pay.pos;have J2:=h.q.he.1;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J8:=h.q.hi;have F0:=h.q.ha;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with u1|u1
  ·specialize eqn2 u1
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn u1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 19 hk F7 av hX J8 Q8 F4 hL F0 J4 J2 J6 J1 hg m5 wax1 m4 F5 m7 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4⟩:=eqn2
      exact _P fun z=>FQ.f18 _k26 9 hk F7 J5 ie uv hX Q8 F4 hL J6 J1 hg u4 wax1 ut m4 F5 m6 z
     ·obtain ⟨m6,u4⟩:=eqn2
      exact False.elim (FQ.f2 _k1 7 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 20 hk F7 av J8 Q8 F4 wax2 F0 J4 J2 J6 J1 hg p1 wax1 wax3 m4 F5 m7 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact _P fun z=>FQ.f18 _k26 10 hk F7 J5 ie uv Q8 F4 wax2 J6 J1 hg k1 wax1 wax3 ut m4 F5 m6 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 8 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8,p1⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 21 hk F7 av J8 Q8 F4 F0 J4 J2 J6 J1 hg wax2 wax1 p1 m4 wax3 F5 m7 z
    ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (15) with m2|m2
      ·rcases h.cash67 with u0|⟨u0,k3⟩
       ·exact _P fun z=>FQ.f18 _k26 11 u1 hk F7 J5 F4 J6 J1 wax2 wax1 ut k1 wax3 m4 m2 F5 u0 m0 h.q.he.2 z
       ·rcases step53 w (21) with u7|u7
        ·exact _P fun z=>FQ.f19 _k28 22 u1 hk J5 av F4 J6 J1 wax2 wax1 k1 wax3 k3 m4 m2 F5 m0 um h.q.he.2 u7 z
        ·exact False.elim (FQ.f5 _k4 0 u7 J5 J4 hs m2 h.q.he.2)
      ·rcases step53 k (10) with u0|u0
       ·exact _P fun z=>FQ.f17 _k23 10 u1 hk F7 ie h.b0 F4 J4 J6 J1 wax2 m2 wax1 ut k1 wax3 u0 um z
       ·rcases h.vCases with u7|⟨u7,n4,Q5,Q6,Q7,Q4⟩
        ·rcases h.fix with u6|⟨u6,p5,n0⟩
         ·exact _P fun z=>FQ.f17 _k23 11 u1 hk u0 J8 F4 J2 J6 J1 wax2 m2 wax1 ut k1 wax3 F5 u6 u7 z
         ·rcases h.cash67 with k4|⟨k4,n1⟩
          ·exact False.elim (FQ.f1 _k0 0 u6 k4)
          ·rcases splitGap53 h.modT (by decide) (0) with k7|k7
           ·exact _P fun z=>FQ.f18 _k26 12 u1 hk u0 n0 av J8 F4 J2 J6 wax2 m2 wax1 k1 wax3 k7 F5 u7 um z
           ·exact _P fun z=>FQ.f17 _k23 12 u1 hk u0 J8 F4 J2 J6 J1 wax2 m2 wax1 k1 k7 wax3 F5 u7 um z
        ·have vr:=hv u7
         exact _P fun z=>FQ.f17 _k23 13 u1 u7 hk F7 ie J8 Q8 F4 J6 J1 wax2 m2 wax1 k1 wax3 F5 Q4 z
     ·obtain ⟨m6,u4,k2,k1⟩:=eqn2
      exact False.elim (FQ.f2 _k1 9 hg m8 m6)
   ·rcases nu2 with m4|m4
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 23 u1 hk F7 av J8 Q8 F4 un J2 J6 J1 u8 rv ur m4 wax2 lmu2 xmu2 F5 z
    ·obtain ⟨m7,m5,u8⟩:=eqn2
     exact _P fun z=>FQ.f17 _k23 14 u1 hk F7 J8 Q8 F4 un J2 J6 J1 u8 rv ur wax1 wax0 wax2 F5 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with m4|m4
   ·rcases nu with m0|m0
    ·exact _P fun z=>FQ.f20 _k30 5 hk y y2 F7 av hX J8 Q8 F4 F0 J4 J2 J1 u1 m4 m0 cm lmu2 xmu2 F5 z
    ·exact _P fun z=>FQ.f20 _k30 6 hk y y2 F7 av J8 Q8 F4 F0 J4 J2 J1 u1 m4 m0 cm lmu2 xmu2 xmu F5 z
   ·rcases nearDiv53 nuq2 with m0|⟨m0,m8⟩
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f20 _k30 7 hk y y2 F7 av J8 F4 F0 un J2 J1 u1 ut m7 m4 cm lmu xmu F5 m0 z
     ·exact _P fun z=>FQ.f19 _k29 0 hk y y2 F7 J5 ie uv Q8 F4 J1 u1 ut m4 m7 cm lmu2 xmu2 F5 m0 z
    ·rcases nu with m7|m7
     ·exact _P fun z=>FQ.f20 _k30 8 hk y y2 F7 av J8 Q8 F4 F0 un J2 J1 u1 ur m7 m4 cm lmu xmu F5 z
     ·rcases h.bucket hg with m6|⟨m6,u4⟩|⟨m6,u4⟩|⟨m6,u4⟩
      ·exact False.elim (FQ.f1 _k0 3 m6 u1)
      ·exact _P fun z=>FQ.f19 _k29 1 hk u4 y y2 F7 J8 Q8 F4 un J2 J1 u1 rv ur m0 m8 m7 xmu2 F5 z
      ·exact _P fun z=>FQ.f19 _k29 2 m6 hk y y2 F7 J8 Q8 F4 un J2 J1 u4 rv ur m0 m8 m7 xmu2 F5 z
      ·exact _P fun z=>FQ.f19 _k29 3 hk y y2 F7 ie J8 Q8 F4 J1 rv ur ut u4 m0 m7 m4 cm xmu F5 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have Q8:=h.pay.pole.1;have J0:=h.pay.floor;have J1:=h.pay.pos;have J2:=h.q.he.1;have J3:=h.q.he.2;have J4:=h.q.hv.1;have J5:=h.q.hv.2;have J6:=h.q.hc;have J7:=h.q.hL;have J8:=h.q.hi;have F0:=h.q.ha;have F1:=h.q.hX;have F4:=h.cz;have F5:=h.bi;have F7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with u1|⟨u1,k6⟩|⟨u1,k6⟩|⟨u1,k6⟩
  ·have extra:=mainY u1
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one u1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 11 wax0 high.eq F7 J5 hw h.b0 J4 F0 hg)
   ·exact False.elim (FQ.f8 _k6 12 wax0 high.eq F7 J5 hw h.b0 J4 F0 hg)
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 13 wax0 high.eq F7 ie av hw h.b0 Q8 F4 wax1 F0 J4 J6 J1 hg F1 u3 wax2 z
   ·obtain ⟨m4,m9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 14 wax0 high.eq F7 av J7 J8 Q8 F4 F0 J4 J2 J6 J1 hg F1 wax1 m9 F5 z
   ·obtain ⟨m4,m9,u3,u9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 15 wax0 high.eq F7 av wax2 J8 Q8 F4 wax1 F0 J4 J2 J6 J1 hg wax3 u9 F5 z
   ·obtain ⟨m4,m9,u3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with m0|m0
    ·rcases step53 r (44) with m7|m7
     ·exact False.elim (FQ.f8 _k6 13 wax0 high.eq F7 J5 h.b0 J4 F0 hg m7)
     ·exact _P fun z=>FQ.f18 _k26 16 wax0 high.eq m7 av la J7 h.b0 F4 wax1 F0 J4 J6 J1 hg u3 wax2 ut m0 z
    ·exact _P fun z=>FQ.f18 _k26 17 wax0 u1 high.eq F7 ie av J7 J8 F4 wax1 J2 J6 J1 u3 wax2 m0 ut F5 z
   ·obtain ⟨m4,m9,u3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨m0,m8⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2⟩|⟨m0,m8,u5,u2,p8⟩|⟨m0,m8,u5,u2,p8⟩
    ·rcases h.cash67 with m7|⟨m7,m5⟩
     ·exact False.elim (FQ.f1 _k0 0 m0 m7)
     ·exact _P fun z=>FQ.f18 _k26 18 wax0 u1 high.eq lm J0 ie av uv J8 F4 wax1 J6 F1 wax2 u3 m5 F5 high.w2 z
    ·rcases splitGap53 h.q.hp (by decide) (20) with m7|m7
     ·exact False.elim (FQ.f6 _k5 3 lm J5 J4 F0 hg m7 J3)
     ·rcases step53 r (42) with m6|m6
      ·exact False.elim (FQ.f5 _k4 1 high.eq m8 F0 hg m7 m6)
      ·rcases h.vCases with m2|⟨m2,k0,k5,p0,n8,n2⟩
       ·rcases step53 p (185) with u0|u0
        ·rcases splitGap53 h.q.hp (by decide) (21) with u7|u7
         ·rcases step53 p (158) with u6|u6
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 19 wax0 high.eq u1 J5 m8 J4 u2 u7 J3 u6)
          ·rcases step53 k (53) with k4|k4
           ·exact _P fun z=>FQ.f18 _k26 19 wax0 u1 high.eq u6 m6 F4 wax1 J6 F1 wax2 u3 ut u5 u7 F5 m0 m2 k4 z
           ·exact _P fun z=>FQ.f18 _k26 20 m4 u1 k4 F4 wax1 F0 J6 F1 wax2 u3 ut u2 u7 F5 m0 m2 J3 u0 z
         ·exact _P fun z=>FQ.f18 _k26 21 wax0 u1 high.eq ie m8 J8 F4 wax1 J6 F1 wax2 u3 u7 ut u2 F5 m0 m2 z
        ·rcases splitGap53 h.q.hp (by decide) (21) with u7|u7
         ·exact _P fun z=>FQ.f18 _k26 22 wax0 u1 high.eq u0 m6 F4 wax1 J6 F1 wax2 u3 ut u5 u2 u7 F5 m0 m2 z
         ·exact _P fun z=>FQ.f18 _k26 23 wax0 u1 high.eq u0 m8 J8 F4 wax1 J2 J6 F1 wax2 u3 u7 ut F5 m0 m2 z
       ·exact _P fun z=>FQ.f18 _k27 0 wax0 u1 k0 m2 high.eq J5 ie Q8 F4 wax1 J6 F1 wax2 u3 u2 F5 n2 high.w2 z
    ·rcases h.vCases with m7|⟨m7,m5,u8,p1,n5,n6⟩
     ·rcases step53 b (0) with m6|m6
      ·rcases step53 k (53) with m2|m2
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 20 wax0 high.eq u1 lm m8 m7 m2 J3)
       ·exact _P fun z=>FQ.f18 _k27 1 wax0 u1 high.eq m2 J8 F4 wax1 F0 J6 F1 wax2 u3 ut u2 m6 m0 m7 J3 z
      ·exact False.elim (FQ.f4 _k3 0 m6 m8 F5 m7 J3)
     ·exact False.elim (FQ.f6 _k5 1 m7 m5 J8 u5 J3 high.w2)
    ·exact _P fun z=>FQ.f18 _k27 2 wax0 u1 high.eq lm ie F4 wax1 J4 J2 J6 F1 wax2 u3 ut m8 u2 F5 m0 z
    ·exact _P fun z=>FQ.f18 _k27 2 wax0 u1 high.eq lm ie F4 wax1 J4 J2 J6 F1 wax2 u3 ut m8 u2 F5 m0 z
   ·rcases se u1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k27 3 u1 high.eq lm J0 ie av uv J7 J8 F4 J6 F1 m5 y7 wax0 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 4 u1 high.eq ie J7 m9 F4 J4 J6 F1 m8 y7 ut wax0 u3 u9 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 5 u1 high.eq lm ie J7 F4 J6 F1 m8 y7 ut high.w5 wax0 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 6 u1 high.eq lm ie J7 F4 J4 J2 J6 F1 m8 y7 ut wax0 m9 u9 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 6 u1 high.eq lm ie J7 F4 J4 J2 J6 F1 m8 y7 ut wax0 m9 u9 F5 m4 z
    ·rcases h.mains60 high with ⟨m4,m9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9⟩|⟨m4,m9,u3,u9,k9⟩|⟨m4,m9,u3,u9,k9⟩
     ·rcases h.cash67 with m0|⟨m0,m8⟩
      ·exact False.elim (FQ.f1 _k0 0 m4 m0)
      ·obtain ⟨m7,m5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k27 7 u1 high.eq lm J0 ie av uv J7 J8 F4 J6 wax1 F1 m5 ge8 m8 F5 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 8 u1 high.eq ie J7 m9 F4 J4 J6 wax1 F1 m8 ut ge8 u3 u9 F5 m4 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 9 u1 high.eq lm ie J7 F4 J6 wax1 F1 m8 ut high.w5 ge8 u9 F5 m4 J3 high.w2 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 10 u1 high.eq lm ie J7 F4 J4 J2 J6 wax1 F1 m8 ut ge8 m9 u9 F5 m4 z
     ·obtain ⟨m0,m8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 10 u1 high.eq lm ie J7 F4 J4 J2 J6 wax1 F1 m8 ut ge8 m9 u9 F5 m4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 11 u1 high.eq k6 lm F7 av J7 J8 Q8 F4 un J2 J1 F1 y y2 F5 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 12 u1 high.eq lm F7 av J7 J8 Q8 F4 un J2 J1 F1 y y2 k6 F5 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 13 high.eq lm F7 av J7 J8 Q8 F4 un J2 J1 F1 y y2 u1 k6 F5 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

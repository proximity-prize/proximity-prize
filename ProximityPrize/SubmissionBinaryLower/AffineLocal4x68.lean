import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P

section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
namespace _FC8_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def bG:=E (a (s v3 v4) v7) z0
def U:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def z:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bY:=L (a v6 v5) (a v4 v0)
def d8:=L z0 (a (a v3 v7) v0)
def f:=L z0 v0
def g:=L z0 v10
def h:=L z0 v11
def d:=L z0 v12
def N:=L z0 v13
def gd:=L z0 v14
def q:=L z0 v5
def c:=L z0 v8
def o:=L z0 v9
def b:=L v1 v0
def bm:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1641972478 (s v0 v1)) (m 1206391106 v1)) (m (-1732595221) v2)) (m 335564549 v3)) (m 1037468567 (s v4 v5))) (m (-1373017116) v6)) (m (-256374861) (s v7 v5))) (m 31747378 v8)) (m 27899254 v9)) (m 41765130 v10)) (m 386 v11)) (m 54988949 v12)) (m 5257072 v13)) (m 48322500 v14)) z0
def b1:=L (k 1024) v11
def bL:=L (m 0 (k 1024)) v14
def lc:=E (m 4 (a (s v3 v4) v6)) (k 1024)
def fD:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def ee:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def x:=L (a v0 v2) z1
def V:=L z0 v1
def e:=L z0 v2
def fF:=L (s (m 2 v6) (m 2 v0)) v7
def fG:=L v6 (a v4 v0)
def gv:=L (k 2) v0
def gy:=L v0 z0
def b3:=E (m 4 (a (s v3 v4) v7)) (k 1024)
def dh:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def B:=L (a (a v6 v0) v2) z1
def eT:=L (a v2 (m 3 v5)) v15
def J:=L (k (-1024)) v12
def A:=L z0 v4
def j:=L z0 v6
def bb:=L (m (-3) (k 1024)) v14
def bh:=L (m (-4) (k 1024)) v13
def bS:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bC:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def dn:=L (s (m 2 v7) (m 2 v0)) v15
def bJ:=L v7 (a v4 v0)
def b0:=L v15 (a (a (m 2 v4) v0) z1)
def dR:=L v3 (s v15 (m 2 v7))
def w:=L v6 z1
def i:=L (m 2 v5) v10
def dS:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def y:=L v10 z0
def dB:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dC:=L (a v4 (m 2 v7)) (m 2 v15)
def dU:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ru:=L (a (s v2 (m 2 v1)) z1) v0
def rA:=L v0 (s v2 (m 2 v1))
def f0:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fk:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def f2:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def d9:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fm:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def fr:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def da:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ta:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 1024))
def d0:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 1024))
def bu:=L (m (-6) (k 1024)) v14
def db:=L (m (-8) (k 1024)) v13
def tC:=L (m 3 (k 1024)) (m 4 (a (s v3 v4) v6))
def e3:=L z0 v15
def dc:=L (m (-12) (k 1024)) v13
def d1:=L (m 3 (k 1024)) (m 4 (a (s v3 v4) v7))
def b8:=L (a v2 v5) z1
def jN:=L (m (-2) (k 1024)) v14
def dH:=L (m 2 v2) (a v3 v0)
def e4:=L (m 3 (m 4 (a (s v3 v4) v7))) v13
def gc:=L (m 4 (a (s v3 v4) v7)) (k (-1024))
def dk:=L v5 (a v3 v0)
def jR:=L (a (m (-6) (k 1024)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def jS:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 1024))
def bc:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def d2:=L (a (m (-12) (k 1024)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def dr:=L (a (m (-6) (k 1024)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def r:=L (a v0 v2) v6
def D:=L (a v2 (m 3 v5)) v16
def M:=L (k (-1024)) v13
def bD:=L (s (m 2 v11) v0) v4
def br:=L (s v11 (k 1024)) v8
def O:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1641972478 (s v0 v1)) (m 1206391106 v1)) (m (-1732595221) v2)) (m 335564549 v3)) (m 1037468567 (s v4 v5))) (m (-1373017116) v6)) (m (-256374861) (s v7 v5))) (m 31747378 v8)) (m 2404512491 v6)) (m 27899254 v9)) (m 41765130 v10)) (m (-557198443) v11)) (m 386 v12)) (m 54988949 v13)) (m 5257072 v14)) (m 48322500 v15)) z0
def l:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def h4:=L z0 (m 4 (a (s v3 v4) v7))
def bf:=L (m (-6) (k 1024)) v15
def bU:=L v5 z1
def d3:=L (a (m 2 v11) v16) (a v7 v4)
def b9:=L z0 v16
def f5:=L (m 4 (a (s v3 v4) v7)) z0
def bE:=L (m (-12) (k 1024)) v14
def wP:=E v0 (k 1024)
def wQ:=L (m 2 (k 1024)) v0
def bF:=E v8 v11
def dd:=L (m 2 (k 1024)) v11
def dJ:=E v11 (m 3 (k 1024))
def de:=L (m 2 v11) (m 3 v8)
def eH:=L (m 4 (k 1024)) v11
def eJ:=L (m 4 (k 1024)) v8
def jT:=L (m 2 (k 1024)) (m 4 (a (s v0 v1) v2))
def jU:=L (m 4 (a (s v0 v1) v2)) (k 1024)
def h5:=L (m 2 (k 1024)) (m 4 (a (s v3 v4) v7))
def fs:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 1024))) v14
def dw:=L v11 v4
def h6:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def jV:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 1024))
def jW:=L (m 3 (k 1024)) (m 4 (a (s v0 v1) v2))
def er:=L (a (k 1024) v6) v4
def dW:=L v7 v4
def bw:=L (m (-4) (k 1024)) v14
def h7:=L (m 5 (k 1024)) (m 4 (a (s v3 v4) v7))
def dK:=L (m 7 (k 1024)) (m 4 (a (s v3 v4) v7))
def e5:=L (m (-4) (k 1024)) v15
def ft:=L (m (-5) (k 1024)) v14
def bp:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bK:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def h8:=L v17 (k 1024)
def df:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def h9:=L v16 (k 1024)
def gf:=L (k 1024) v0
def eK:=L (m 4 v0) v1
def jX:=L v1 (k 1024)
def dx:=L (m 0 (k 1024)) v15
def e6:=L (m 2 (k 1024)) v13
def fu:=L (m 2 (k 1024)) v14
def ha:=L v17 (m 2 (k 1024))
def hb:=L v16 (m 2 (k 1024))
def jY:=L v1 (m 2 (k 1024))
def ds:=L (m 9 (k 1024)) v14
def hc:=L v17 (m 3 (k 1024))
def b4:=E v11 (k 1024)
def f6:=L v16 (s (m 4 v11) (k 1024))
def jZ:=L v1 (m 3 (k 1024))
def es:=L (m 2 v5) (a v4 v0)
def dX:=L (m 6 (k 1024)) v15
def dL:=L (s v17 (k 1024)) v13
def et:=L (m 4 (k 1024)) v13
def fv:=L (a (m (-2) (k 1024)) (m 2 v17)) v15
def fw:=L (a (m (-3) (k 1024)) (m 3 v18)) v14
def gg:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v18
def e7:=L (s (m 4 v11) (m 2 (a v4 v0))) v18
def l0:=L (s v18 (k 1024)) v13
def eu:=E v3 (s v4 v7)
def fx:=L (a (m (-2) (k 1024)) (m 2 v18)) v15
def e8:=L (a (m (-3) (k 1024)) (m 3 v17)) v14
def hd:=L v18 (s (m 4 v11) (k 1024))
def fy:=L (a (m (-2) (k 1024)) (m 2 v16)) v15
def eL:=L (s (m 4 v11) (m 2 (a v4 v0))) v17
def he:=L (s v16 (k 1024)) v13
def gh:=L (m 4 v11) v13
def l1:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 1024))
def eM:=E v5 (s (a (m 2 v6) v7) v4)
def eN:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def fz:=L (a v4 z1) v5
def e9:=L z0 v7
def gj:=L (k 1024) v6
def l2:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 1024))
def t:=E v7 (s (a (m 2 v11) v16) v4)
def gk:=L (a v4 z1) v7
def bX:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hf:=L (m (-9) (k 1024)) v14
def fA:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 1024))
def l3:=L v7 (k 1126)
def l4:=L (a (k 1126) z1) v7
def bk:=L v5 z0
def f7:=L (k 2) v10
def fB:=L (k 3) v16
def hg:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 1024))
def bN:=L (m (-2) (k 1024)) v15
def l5:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 1024))
def l6:=L v4 (k 716)
def fC:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 1024))
def l7:=L (a (k 716) z1) v4
def l8:=L (s v4 v6) (m 2 (k 358))
def l9:=L (m 2 (a (k 358) z1)) (s v4 v6)
def la:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 1024))
def hh:=E v6 (s (a (m 2 v7) v8) v4)
def hj:=L (a v0 v2) v5
def lb:=L (k 1024) v7
def hk:=L (k 3) v8
def ld:=L (m 2 (a (k 358) z1)) (s v4 v5)
def lf:=L v4 (k 718)
def lg:=L (a (k 718) z1) v4
def f8:=L z1 v5
def ev:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def bx:=L (a v0 v1) z1
def ea:=L (a v0 v1) v3
def gl:=L (k 1024) v4
def hl:=L v2 (k 682)
def bA:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 1024))
def ba:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def eb:=L (a (k 682) z1) v4
def bB:=L (m (-3) (k 1024)) v15
def bs:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hm:=L (s v10 (m 2 v5)) (m 4 (k 343))
def ec:=L (s v4 v6) (m 2 (k 341))
def F:=L v2 z0
def fE:=L v3 (k 853)
def ed:=L (a (k 853) z1) v3
def hn:=L (k 3) v5
def hp:=L (s v2 v3) (m 2 (k 341))
def d6:=L v3 z1
def hq:=L (s v10 (m 2 v5)) (m 4 (k 344))
def bz:=L v1 z0
def lh:=L v9 (k 1310)
def ef:=L (a z0 z1) v1
def hr:=L (a (k 1310) z1) v9
def hs:=L (m 4 (a (k 343) z1)) (s v10 (m 2 v5))
def lj:=L (m 4 (a (k 344) z1)) (s v1 (m 2 v0))
def lk:=L v1 (k 1379)
def gm:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 1024))
def eP:=E v5 (s (a (m 2 v6) v7) v3)
def gn:=E v6 (k 1024)
def eQ:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def dM:=L (a v0 v1) v4
def ll:=L v2 (k 852)
def lm:=L (a (k 1379) z1) v10
def ln:=L (a (k 852) z1) v3
def lp:=L (m 4 (a (k 343) z1)) (s v1 (m 2 v0))
def lq:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 1024))
def gp:=E v6 (s (a (m 2 v9) v10) v3)
def lr:=E v9 (k 1024)
def gq:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def eg:=L (a v0 v1) v5
def ht:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def gr:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def gs:=L v2 (k 853)
def ls:=L v7 (k 1328)
def lu:=L v8 (k 1364)
def dg:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def lv:=L v10 (k 1364)
def hu:=L v9 (k 1328)
def dN:=L (m 2 (a (k 341) z1)) (s v4 v6)
def lw:=L (a (k 1328) z1) v9
def lx:=L (s v16 v17) (m 2 z0)
def ly:=L v16 (a z1 (s v16 v17))
def lz:=L v10 (k 1371)
def lA:=L (a (k 1371) z1) v10
def lB:=L (m 2 (a z0 z1)) (s v16 v17)
def hv:=L (s v16 v17) v16
def lC:=L (m 2 (a (k 341) z1)) (s v3 v4)
def hw:=L (s v7 v8) (m 2 z1)
def hx:=L v7 (a z1 (s v7 v8))
def hy:=L (m 2 (a z1 z1)) (s v5 v6)
def lD:=L (m 2 (a (k 341) z1)) (s v2 v3)
def gu:=L (s v5 v6) v5
def lE:=L v2 (k 684)
def hz:=L (a (k 684) z1) v4
def lF:=E (m 4 (a (s v0 v1) v2)) (m 6 (k 1024))
def lG:=E v2 (s (a (m 2 v3) v4) v1)
def lH:=L (a (k 853) z1) v0
def lJ:=L (k 1024) v3
def lK:=L (k 3) v4
def lL:=L v1 (k 684)
def lM:=L (s v4 v6) (m 2 (k 342))
def lN:=L (m 2 (a (k 342) z1)) (s v4 v6)
def hA:=E v4 (s (a (m 2 v5) v6) v2)
def lP:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def lQ:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def hB:=L (k 1024) v5
def dF:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dY:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def d4:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def gw:=E v1 z1
def lR:=E v6 z1
def gx:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def lS:=L v16 z1
def lT:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def hC:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def lU:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def fH:=E v16 z1
def dP:=E v2 z1
def gz:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def dZ:=L v4 z1
def dy:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def dz:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def hD:=E v5 z1
def hE:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def dt:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def du:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def eh:=L (m (-8) (k 1024)) v14
def bn:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e0:=L (m 8 (k 1024)) (m 4 (a (s v3 v4) v7))
def dl:=E v11 (m 2 (k 1024))
def hF:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 1024))
def hG:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 1024))
def e1:=L (m 11 (k 1024)) (m 4 (a (s v3 v4) v7))
def hH:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 1024))
def hJ:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 1024))
def hK:=L (m 17 (k 1024)) (m 4 (a (s v3 v4) v7))
def bg:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1619647147 (s v0 v1)) (m 1213836835 v1)) (m (-1739639154) v2)) (m 311990426 v3)) (m 1066839082 (s v4 v5))) (m (-1378813508) v6)) (m (-246957287) (s v7 v5))) (m 30936499 v8)) (m 28004643 v9)) (m 41451442 v10)) (m 100 v11)) (m 56066504 v12)) (m 26389885 v13)) (m 18087676 v14)) z0
def gA:=L v7 z0
def hL:=L (a z0 z1) v7
def lV:=L (s v10 (m 2 v5)) (m 4 (k 514))
def lW:=L (m 4 (a (k 514) z1)) (s v10 (m 2 v5))
def lX:=L (a (a (s (s (s (m 8 v2) (m 4 v4)) (k 34)) (m 31 v0)) v6) v3) v5
def eR:=L (n v0) v2
def lY:=L v4 (k (-10246))
def lZ:=L v5 (k 40909)
def q0:=L (a (k (-10246)) z1) v5
def gB:=L (m 4 (a (s v2 v3) v5)) (m 1024 (k (-49)))
def gC:=L (s v3 v4) (m 2 (k 1023))
def f9:=L (m 1024 (a (k (-49)) z1)) (m 4 (a (s v3 v4) v7))
def ej:=L (n v0) v3
def eS:=L (s v4 v6) (m 2 (k 1023))
def W:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1619647147 (s v0 v1)) (m 1213836835 v1)) (m (-1739639154) v2)) (m 311990426 v3)) (m 1066839082 (s v4 v5))) (m (-1378813508) v6)) (m (-246957287) (s v7 v5))) (m 30936499 v8)) (m 5000 v6)) (m 28004643 v9)) (m 41451442 v10)) (m (-570295036) v11)) (m 100 v12)) (m 56066504 v13)) (m 26389885 v14)) (m 18087676 v15)) z0
def hM:=L (a (s (m 5 (s (s (s (m 8 v2) (m 4 v6)) (k 34)) (m 31 v0))) (m 40 v3)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def hN:=L (s v3 v5) (m 2 (k 1023))
def hP:=L v4 (a v2 v0)
def q1:=L v6 (k (-10246))
def q2:=L v7 (k 40913)
def hQ:=L v8 z0
def q3:=L v6 (k (-10247))
def q4:=L v7 (k 40920)
def ek:=L (a (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def q5:=L (m 4 (a (s v3 v4) v7)) (m 1024 (k (-49)))
def q6:=L v7 (k (-10248))
def q7:=L (a (k (-10248)) z1) v5
def q8:=L v7 (k (-10247))
def q9:=L (a (k (-10247)) z1) v5
def qa:=L v7 (k (-10246))
def qb:=L (a (k 40909) z1) v9
def qc:=L (m 2 (a (k 1023) z1)) (s v4 v6)
def qd:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 18 v10)) (m 10 v5)) v9
def ew:=L (m 2 v2) v4
def dG:=L v6 v4
def gD:=L (a z0 z1) v0
def gE:=L (s v0 v1) (m 2 z0)
def qe:=L v1 z1
def gF:=L (m 2 (a z0 z1)) (s v4 v6)
def qf:=L (m 4 v11) v18
def hR:=L (m 4 v11) v16
def qg:=L (s v10 (m 2 v5)) (m 4 (k 174))
def qh:=L (m 4 (a (k 174) z1)) (s v10 (m 2 v5))
def b2:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1679267813 (s v0 v1)) (m 1193952726 v1)) (m (-1720828055) v2)) (m 373218967 v3)) (m 990131050 (s v4 v5))) (m (-1363334017) v6)) (m (-280940196) (s v7 v5))) (m 44767992 v8)) (m 27723197 v9)) (m 38736239 v10)) (m 100 v11)) (m 50365977 v12)) (m 10554982 v13)) (m 38570102 v14)) z0
def bR:=L (k 64) v11
def fa:=L (m 0 (k 64)) v14
def b7:=E (m 4 (a (s v3 v4) v7)) (k 64)
def qj:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def b5:=L (k (-64)) v12
def b6:=L (m (-3) (k 64)) v14
def bd:=L (m (-4) (k 64)) v13
def dQ:=L v15 z1
def hS:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def eU:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def eV:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def fJ:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gG:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def fb:=L v6 z0
def hT:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def qk:=L v15 (m 2 v4)
def ql:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def qm:=E v15 z1
def gH:=E v6 z0
def fK:=L (k 2) v4
def fc:=L v7 (k (-1))
def qn:=L (s v10 (m 2 v5)) (m 4 (k 34))
def qp:=L v3 (k 15)
def qq:=L (a (k 15) z1) v3
def qr:=L (m 4 (a (k 34) z1)) (s v10 (m 2 v5))
def gJ:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def el:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def dm:=L (m (-6) (k 64)) v14
def ex:=L (m (-8) (k 64)) v13
def qs:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v6))
def hU:=L (m (-12) (k 64)) v13
def gK:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def qt:=L (m (-2) (k 64)) v14
def hV:=L (m 4 (a (s v3 v4) v7)) (k (-64))
def qu:=L (a (m (-6) (k 64)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def qv:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 64))
def fL:=L (a (m (-12) (k 64)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def hW:=L (a (m (-6) (k 64)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def bq:=L (k (-64)) v13
def d7:=L (s v11 (k 64)) v8
def K:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1679267813 (s v0 v1)) (m 1193952726 v1)) (m (-1720828055) v2)) (m 373218967 v3)) (m 990131050 (s v4 v5))) (m (-1363334017) v6)) (m (-280940196) (s v7 v5))) (m 44767992 v8)) (m 1458679026 v6)) (m 27723197 v9)) (m 38736239 v10)) (m (-527873361) v11)) (m 100 v12)) (m 50365977 v13)) (m 10554982 v14)) (m 38570102 v15)) z0
def bP:=L (m (-6) (k 64)) v15
def dv:=L (m (-12) (k 64)) v14
def qw:=E v0 (k 64)
def qx:=L (m 2 (k 64)) v0
def em:=L (m 2 (k 64)) v11
def fd:=E v11 (m 3 (k 64))
def fM:=L (m 4 (k 64)) v11
def gL:=L (m 4 (k 64)) v8
def qy:=L (m 2 (k 64)) (m 4 (a (s v0 v1) v2))
def qz:=L (m 4 (a (s v0 v1) v2)) (k 64)
def fN:=L (a (k 64) v6) v4
def qA:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def hX:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v14
def qB:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 64))
def qC:=L (m 3 (k 64)) (m 4 (a (s v0 v1) v2))
def bH:=L (m (-4) (k 64)) v14
def qD:=L (m 5 (k 64)) (m 4 (a (s v3 v4) v7))
def fe:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def ey:=L (m (-4) (k 64)) v15
def hY:=L (m (-5) (k 64)) v14
def qE:=L v17 (k 64)
def qF:=L v16 (k 64)
def gM:=L (k 64) v0
def qG:=L v1 (k 64)
def eW:=L (m 0 (k 64)) v15
def fP:=L (m 2 (k 64)) v13
def hZ:=L (m 2 (k 64)) v14
def qH:=L v17 (m 2 (k 64))
def qJ:=L v16 (m 2 (k 64))
def qK:=L v1 (m 2 (k 64))
def fQ:=L (m 9 (k 64)) v14
def qL:=L v17 (m 3 (k 64))
def bt:=E v11 (k 64)
def j0:=L v16 (s (m 4 v11) (k 64))
def qM:=L v1 (m 3 (k 64))
def j1:=L (m 6 (k 64)) v15
def ff:=L (s v17 (k 64)) v13
def qN:=L (m 4 (k 64)) v13
def j2:=L (a (m (-2) (k 64)) (m 2 v17)) v15
def j3:=L (a (m (-3) (k 64)) (m 3 v18)) v14
def j4:=L (a (m (-2) (k 64)) (m 2 v18)) v15
def fR:=L (a (m (-3) (k 64)) (m 3 v17)) v14
def qP:=L v18 (s (m 4 v11) (k 64))
def j5:=L (a (m (-2) (k 64)) (m 2 v16)) v15
def qQ:=L (s v16 (k 64)) v13
def qR:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def eX:=L (k 64) v6
def qS:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def qT:=L (m (-9) (k 64)) v14
def fg:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def qU:=L v4 (k 57)
def j6:=L (a (k 57) z1) v4
def qV:=L v3 (k 35)
def qW:=L (a (k 35) z1) v3
def qX:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def dA:=L (m (-2) (k 64)) v15
def qY:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def qZ:=L v4 (k 44)
def j7:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def ez:=L (a (k 44) z1) v4
def r0:=L z0 (s v16 v17)
def eA:=L (s v4 v6) (m 2 (k 22))
def r1:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 64))
def gN:=L (k 64) v7
def r2:=L (s v4 v5) (m 2 (k 22))
def gP:=L (m 2 (a (k 22) z1)) (s v4 v6)
def fS:=L (k 64) v4
def gQ:=L v2 (k 42)
def bT:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def dp:=L (a (k 42) z1) v4
def bM:=L (m (-3) (k 64)) v15
def gR:=L (s v10 (m 2 v5)) (m 4 (k 23))
def bZ:=L (s v4 v6) (m 2 (k 21))
def r3:=L v16 z0
def r4:=L (a z0 z1) v16
def eB:=L (s v2 v3) (m 2 (k 21))
def j8:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 64))
def gS:=E v9 (k 64)
def j9:=L (a (k 42) z1) v3
def ja:=L (s v3 v5) (m 2 (k 21))
def gT:=L (s v8 (m 2 v4)) (m 4 (k 24))
def r5:=L v7 (k 27)
def r6:=L (m 4 (a (k 24) z1)) (s v1 (m 2 v0))
def r7:=L v1 (k 99)
def fT:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def en:=E v6 (k 64)
def fU:=L v2 (k 52)
def dj:=L (a (k 52) z1) v3
def r8:=L (a (k 99) z1) v10
def r9:=L v9 (k 27)
def jb:=L (m 4 (a (k 23) z1)) (s v10 (m 2 v5))
def ra:=L v7 (k 85)
def fV:=L (a (k 85) z1) v7
def jc:=L v10 (k 96)
def jd:=L (a (k 27) z1) v9
def rb:=L (a (k 96) z1) v10
def fh:=L v2 (k 53)
def rc:=L v7 (k 48)
def rd:=L v8 (k 84)
def dT:=L (a (k 53) z1) v3
def re:=L v10 (k 84)
def je:=L v9 (k 48)
def e2:=L (m 2 (a (k 21) z1)) (s v4 v6)
def fW:=L v3 (k 53)
def rf:=L (a (k 48) z1) v9
def fX:=L (m 2 (a (k 21) z1)) (s v3 v4)
def fY:=L (m 2 (a (k 21) z1)) (s v2 v3)
def gU:=L v2 (k 44)
def rg:=L (s v2 v3) (m 2 (k 20))
def rh:=E v2 (s (a (m 2 v3) v4) v0)
def rj:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def rk:=L (k 64) v3
def rl:=L (m 2 (a (k 20) z1)) (s v0 v1)
def rm:=L v0 (k 42)
def rn:=E v5 (s (a (m 2 v7) v8) v3)
def fZ:=E v7 (k 64)
def rp:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def rq:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def jf:=L (s v3 v4) (m 2 (k 21))
def rr:=L v6 (k 158)
def rs:=L (a (k 158) z1) v9
def rt:=L v9 (k 185)
def jg:=L (a (k 185) z1) v9
def rv:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def g0:=L (m (-8) (k 64)) v14
def g1:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def eC:=E v11 (m 2 (k 64))
def rw:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 64))
def rx:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 64))
def fj:=L (m 11 (k 64)) (m 4 (a (s v3 v4) v7))
def ry:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 64))
def rz:=L (m 17 (k 64)) (m 4 (a (s v3 v4) v7))
def jh:=L (a v2 (m 3 v5)) v8
def eY:=L (s (m 2 v7) (m 2 v0)) v8
def jj:=L (s v10 (m 2 v5)) (m 4 z0)
def bl:=L v8 (a z1 (s v8 v9))
def bQ:=T (a (a (a (a (a (a (a (a (a (a (m 852798490 (s v0 v1)) (m 20939660 v1)) (m (-907043819) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)) (m 10209092 v12)) (m 10122906 v10)) z0
def bV:=L z0 (s v8 v9)
def eZ:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def jk:=L v3 (k (-1))
def jl:=L (a (k (-1)) z1) v3
def jm:=L v4 z0
def g2:=L (a z0 z1) v6
def g3:=L v3 (s v8 (m 2 v7))
def rB:=L (a z0 z1) v4
def rC:=L (s v8 v9) (m 2 z0)
def f1:=L (a (s v8 (m 2 v7)) z1) v3
def jn:=L (a v4 (m 2 v7)) (m 2 v8)
def jp:=L v3 z0
def eD:=L (a z0 z1) v3
def g4:=L (s v8 v9) (m 2 z1)
def eE:=L (m 2 (a z1 z1)) (s v8 v9)
def jq:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 42 v0)) (k 16)) (m 15 v8)) (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v12)
def jr:=E v8 z1
def js:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 42 v0)) (k 16)) (m 15 v8)) (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) (m 2 v12)
def rD:=L v8 (k 2)
def jt:=L (a (k 2) z1) v8
def d5:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v8) v6) v12
def rE:=L (k 64) (m 2 (a (s v3 v4) v7))
def rF:=L (m 2 (a (s v3 v4) v7)) (k (-64))
def dD:=L (k 64) v13
def be:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 852798490 (s v0 v1)) (m 20939660 v1)) (m (-907043819) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)) (m 923095711 v6)) (m 10209092 v12)) (m 10122906 v10)) (m 6000 v13)) z0
def ju:=E v6 (s (a (m 2 v8) v7) v4)
def jv:=L (k 64) v8
def jw:=L (m 2 (a (s v3 v4) v6)) (m 64 (k 2))
def rG:=L (s v4 v5) (m 2 (k 21))
def jx:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def jy:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def ep:=L (m 64 (a (k 2) z1)) (m 2 (a (s v2 v3) v5))
def f3:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def g5:=L (k 64) v5
def rH:=E v3 (s (a (m 2 v5) v4) v1)
def jz:=L (a (k 42) z1) v0
def rJ:=L (m 2 (a (s v0 v1) v3)) (m 64 (k 2))
def rK:=L (s v1 v2) (m 2 (k 21))
def gV:=L v2 z1
def bv:=E v13 (k 64)
def bj:=E v7 (s (a (m 2 v13) v8) v4)
def dV:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def bW:=L (m 64 (a (k 2) z1)) (m 2 (a (s v3 v4) v7))
def dE:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def rL:=L (s v10 (m 2 v5)) (m 4 z1)
def fl:=E v10 (k 64)
def fp:=E v6 (s (a (m 2 v10) v7) v3)
def rM:=G (m 2 (s (m 3 v3) (m 2 v10))) (a (m 3 (s v7 v0)) v5)
def fq:=L (m 64 (a (k 2) z1)) (m 2 (a (s v2 v3) v6))
def f4:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v7) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v9
def rN:=L v8 (k 99)
def rP:=L v9 (k 15)
def gW:=E v5 (s (a (m 2 v7) v6) v3)
def rQ:=L v10 (k 99)
def rR:=L (s v10 (m 2 v5)) (m 4 (k 25))
def rS:=L (m 4 (a (k 25) z1)) (s v10 (m 2 v5))
def rT:=L (a v0 (m 3 v1)) v2
def rU:=L (k 2) v3
def rV:=L (s v3 (m 2 v1)) (m 4 z0)
def rW:=L (m 4 (a z0 z1)) (s v1 (m 2 v0))
def rX:=L v1 (k 3)
def rY:=L v10 (k 3)
def g6:=L v8 z1
def jA:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v8))) (m 2 v12)
def rZ:=L (a (k 42) z1) v2
def t0:=L (m 2 (a (s v2 v3) v5)) (m 64 (k 2))
def t1:=L (s (a (a (s (m 2 v3) v5) z1) v4) v6) (s (a (m 3 v4) v1) (m 2 v0))
def t2:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v12)
def t3:=E v2 (s (a (m 2 v4) v3) v0)
def t4:=E v4 (k 64)
def t5:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def t6:=L (s v0 v1) (m 2 (k 21))
def g7:=E v4 (s (a (m 2 v6) v5) v2)
def t7:=L (k 2) v5
def t8:=L (s (a (m 3 v3) v1) (m 2 v0)) (s (a (a (s (m 2 v2) v4) z1) v3) v5)
def t9:=E v5 (m 2 (k 64))
def tb:=E v5 (m 3 (k 64))
def tc:=L (m 4 (k 64)) v5
def td:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def eF:=L (m 2 (a (s v3 v4) v7)) (m 64 (k 2))
def g8:=L (s v4 v6) (m 2 (k 25))
def g9:=L (m 2 (a (k 25) z1)) (s v4 v6)
def jB:=L v3 (k 38)
def jC:=L (a (k 38) z1) v3
def te:=L v0 (a z1 (s v0 v1))
def tf:=L (k 2) v7
def tg:=L (m 2 (a (k 25) z1)) (s v4 v5)
def th:=L v4 (k 52)
def tj:=L (a (k 52) z1) v4
def tk:=L (s v4 v6) (m 2 (k 26))
def tl:=L (m 2 (a (k 26) z1)) (s v4 v6)
def tm:=L (s (a (a (s (m 2 v4) v7) z1) v6) v8) (s (a (m 3 v6) v2) (m 2 v0))
def jD:=E v5 (s (a (m 2 v8) v6) v3)
def jE:=E v8 (k 64)
def tn:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def tp:=L (s v6 v7) (m 2 z1)
def tq:=L v6 (a z1 (s v6 v7))
def tr:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def ts:=L (m 2 (a z1 z1)) (s v4 v5)
def tt:=L (s v4 v5) v4
def dq:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def tu:=L (s v10 (m 2 v5)) (m 4 (k 22))
def tv:=L (a (a (s (s (s (m 8 v2) (m 4 v5)) (k 34)) (m 31 v0)) v6) v4) v7
def tw:=L v6 (k 4)
def tx:=L v7 (k 23)
def gX:=L (a (a (s (s (s (m 8 v2) (m 4 v6)) (k 34)) (m 31 v0)) v7) v5) v9
def ty:=L (m 2 (a (k 21) z1)) (s v3 v5)
def ga:=L (m 5 v6) (a (a (s (a (m 4 v10) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def tz:=L v8 (k 96)
def jF:=L v9 (k 13)
def gY:=L (a (k 4) z1) v7
def tA:=L (a (k 96) z1) v8
def gZ:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def gb:=L (a (k 4) z1) v8
def h0:=L (m 4 (a (k 24) z1)) (s v10 (m 2 v5))
def tB:=L v12 (k 13)
def h1:=L v7 (k 88)
def tD:=E v5 (k 64)
def tE:=L (a (k 88) z1) v4
def tF:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def tG:=L (s v2 v3) (m 2 (k 22))
def jG:=L (s v3 v5) (m 2 (k 22))
def tH:=L (s v8 (m 2 v4)) (m 4 (k 23))
def jH:=L v9 (k 23)
def tJ:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def tK:=L v1 (k 95)
def tL:=L (a (k 4) z1) v4
def tM:=E v5 (s (a (m 2 v9) v6) v2)
def tN:=L (a (a (s (s (s (m 8 v1) (m 4 v5)) (k 34)) (m 31 v0)) v6) v4) v8
def tP:=L (a (k 44) z1) v2
def tQ:=L (a (k 52) z1) v1
def tR:=L z0 v3
def tS:=L (m 5 v5) (a (a (s (a (m 4 v9) (m 4 v2)) (m 2 v4)) (m 5 v0)) (k 2))
def tT:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v6) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v8
def tU:=L (s v2 v4) (m 2 (k 22))
def tV:=L (s v7 (m 2 v3)) (m 4 (k 24))
def tW:=L v8 (k 17)
def tX:=L (a (k 95) z1) v10
def jJ:=L (a (k 44) z1) v3
def tY:=L (a (k 52) z1) v2
def tZ:=L v6 (k 88)
def w0:=L (a (k 13) z1) v12
def w1:=L (a (k 15) z1) v12
def w2:=L (a (k 23) z1) v12
def jK:=L v12 (k 47)
def w3:=L v8 (k 6)
def w4:=L (a (k 6) z1) v7
def w5:=L v8 (k 83)
def w6:=L v9 (k 47)
def w7:=L (m 2 (a (k 22) z1)) (s v3 v4)
def w8:=L v12 (k 45)
def w9:=L (a (k 83) z1) v10
def wa:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def h2:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def wb:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v8)
def wc:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v8))) (m 2 v12)
def eG:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v12)
def wd:=L v3 (k 54)
def h3:=L (a (k 54) z1) v3
def we:=L (s v4 v6) (m 2 (k 24))
def wf:=L (m 2 (a (k 24) z1)) (s v4 v6)
def wg:=L (s v8 v9) (m 2 (k 6))
def jL:=E v4 (s (a (m 2 v7) v5) v2)
def wh:=L (m 2 (a (k 6) z1)) (s v5 v6)
def jM:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def wj:=L v2 (k 50)
def wk:=L (a (k 50) z1) v4
def wl:=L (m 2 (a (k 6) z1)) (s v8 v9)
def wm:=L v8 (k 14)
def wn:=L (a (k 14) z1) v6
def wp:=L v2 (k 54)
def wq:=L v12 (k 74)
def wr:=L (a (k 14) z1) v8
def ws:=L (a (k 74) z1) v12
def wt:=L (s v8 v9) (m 2 (k 8))
def wu:=L (m 2 (a (k 8) z1)) (s v8 v9)
def wv:=L (s v8 v9) v8
def ww:=L v7 (k 93)
def wx:=L (a (k 93) z1) v4
def wy:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def wz:=L v5 (k 18)
def jP:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def wA:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v5) v3) v6
def wB:=L (a (k 18) z1) v5
def wC:=L (m 64 (a (k 2) z1)) (m 2 (a (s v1 v2) v4))
def wD:=L v6 (k 52)
def jQ:=L (a (k 18) z1) v8
def wE:=L (a (k 52) z1) v12
def wF:=L v3 (k 55)
def wG:=L (a (k 55) z1) v3
def wH:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v12
def wJ:=E v11 v13
def wK:=E v13 (m 2 (k 64))
def wL:=E v13 (m 3 (k 64))
def wM:=L (m 2 v13) (m 3 v11)
def wN:=L (s v13 (k 64)) v11
@[reducible] def c0:List FQ.C:=[p [gv,gy] [1,1],p [qw,qx] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f,lp,bz] [2,1,1],p [gv,gE,qe] [1,1,1],p [gM,eK,qG] [4,1,1],p [gM,eK,qK] [4,1,1],p [gM,eK,qM] [4,1,1],p [f,r6,r7] [2,1,1],p [gD,gE,bz] [1,1,1],p [f,rW,rX] [2,1,1],p [gv,gE,te] [1,1,1],p [f,tJ,tK] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [ru,rA] [1,1],p [qy,qz] [1,1],p [qB,qC] [1,1],p [f,jP,bz,F] [2,1,1,3],p [gD,jP,bz,gV] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [ef,rv,b,F,d6] [2,1,2,1,3],p [rT,f,rU,rV,gV] [2,2,3,3,2]]
@[reducible] def c4:List FQ.C:=[p [rh,rj,A,rk,rl,rm] [-1,1,2,2,1,4],p [t3,t4,jz,t5,t6,d6] [1,2,4,1,1,2]]
@[reducible] def c5:List FQ.C:=[p [gw,hD,f,hE,d6,gx] [-3,1,1,1,2,1],p [ev,bx,ea,V,q,fS,gQ] [1,2,1,3,3,4,6],p [ev,bx,V,hn,fS,eB,d6] [1,3,3,3,4,6,5],p [ev,bx,V,q,fS,rg,d6] [1,3,3,3,4,6,5],p [f3,bx,ea,V,A,g5,gQ] [1,2,1,3,3,4,6],p [rH,jz,A,g5,rJ,rK,gV] [-2,2,2,4,1,4,4],p [f3,bx,V,fK,g5,eB,d6] [1,3,3,3,4,6,5],p [t9,f3,bx,V,A,eB,d6] [-4,1,3,3,3,6,5],p [tb,f3,bx,V,A,eB,d6] [-4,1,3,3,3,6,5],p [f3,bx,V,A,tc,eB,d6] [1,3,3,3,4,6,5],p [tD,tE,bx,V,tF,tG,d6] [4,5,5,5,1,4,2],p [f3,tL,ea,V,g5,fY,gU] [1,3,3,3,4,2,8]]
@[reducible] def c6:List FQ.C:=[p [ev,ea,V,fS,hy,fY,gu,gU] [1,3,3,4,3,2,3,8],p [g7,bx,V,t7,eX,t8,eB,d6] [-1,2,3,2,2,1,3,1],p [gw,g7,hD,bx,eX,eB,d6,gx] [-5,-1,-1,1,2,3,3,1],p [tr,ea,V,eX,ts,fY,tt,gU] [1,3,3,4,3,2,3,8],p [g7,en,f,h2,fY,hE,bz,bU] [3,6,8,1,9,3,4,6]]
@[reducible] def c7:List FQ.C:=[p [lc,fD,ee,x,V,e,q,fF,fG] [-1,1,2,43,2,51,1,1,4],p [fD,ee,x,V,e,q,qs,fF,fG] [1,2,43,2,51,1,1,1,4],p [qR,eM,eN,x,fz,V,e,e9,eX] [1,-1,2,6,5,2,14,1,2],p [qS,eM,eN,x,fz,V,e,e9,eX] [1,-1,2,6,5,2,14,1,2],p [qY,eM,eN,x,V,e,e9,eX,qZ] [1,-6,2,6,2,14,6,12,10],p [gW,fZ,jx,bx,dM,V,ep,fU] [6,4,2,4,2,6,3,6],p [gW,rZ,f,gN,t0,t1,bz,dZ,w] [-2,6,8,4,3,4,4,8,2]]
@[reducible] def c8:List FQ.C:=[p [r1,hh,ee,x,V,e,hk,gN,r2,bU] [1,-6,2,6,2,14,6,12,10,10],p [fT,eP,en,eQ,dM,V,fX,hw,fh,hx] [-1,4,4,1,3,3,2,1,4,1],p [ju,ee,x,V,e,e9,jv,jw,rG,bU] [-3,1,3,1,7,3,6,1,5,5],p [ju,ee,hj,V,e,tf,jv,tg,jw,th] [-3,1,3,1,7,3,6,3,1,8],p [jD,jE,tn,dM,V,fX,ep,tp,fh,tq] [4,4,1,3,3,2,2,1,4,1]]
@[reducible] def c9:List FQ.C:=[p [ta,fD,ee,x,V,e,q,fF,fG] [-1,1,2,43,2,51,1,1,4],p [fD,ee,x,V,e,q,tC,fF,fG] [1,2,43,2,51,1,1,1,4],p [wP,wQ] [1,1],p [jT,jU] [1,1],p [jV,jW] [1,1],p [gf,eK,jX] [4,1,1],p [gf,eK,jY] [4,1,1],p [gf,eK,jZ] [4,1,1],p [l1,eM,eN,x,fz,V,e,e9,gj] [1,-1,2,6,5,2,14,1,2],p [l2,eM,eN,x,fz,V,e,e9,gj] [1,-1,2,6,5,2,14,1,2],p [l5,eM,eN,x,V,e,e9,gj,l6] [1,-6,2,6,2,14,6,12,10],p [la,hh,ee,hj,V,e,lb,hk,ld,lf] [1,-6,2,6,2,14,12,6,6,16],p [ev,bx,ea,V,q,gl,hl] [1,2,1,3,3,4,6],p [ev,bx,V,gl,hn,hp,d6] [1,3,3,4,3,6,5],p [f,lj,lk] [2,1,1],p [gm,eP,gn,eQ,bx,dM,V,ll] [-3,12,8,4,8,4,12,12],p [lq,gp,lr,gq,eg,V,A,ht,gr,gs,ls,lu] [-139,316,584,92,292,292,80,80,8,236,8,32],p [gm,eP,gn,eQ,dM,V,lC,hw,gs,hx] [-1,4,4,1,3,3,2,1,4,1],p [ev,ea,V,gl,hy,lD,gu,lE] [1,3,3,4,3,2,3,8],p [lF,lG,lH,lJ,lK,lL] [1,-4,4,8,4,8],p [hA,lP,bx,lQ,V,j,hB,hl] [-1,1,3,1,3,5,6,9],p [gw,hA,lR,bx,hB,hp,d6,gx] [-5,-1,-1,1,2,3,3,1],p [gm,eP,gn,eQ,gz,bz,gs,dZ] [-3,12,8,4,6,6,12,14],p [lX,bx,ea,V,j,eR,lY,lZ] [1,38,1,39,1,8,4,1]]
@[reducible] def c10:List FQ.C:=[p [q0,bx,V,gB,eR,gC,dZ] [4,4,4,1,4,4,4],p [hM,bx,V,eR,hN,hP,bU,q1,q2,hQ] [1,195,195,28,40,12,40,20,3,24],p [hM,bx,V,eR,hN,hP,bU,q3,q4,hQ] [1,195,195,28,40,12,40,20,3,24],p [q7,bx,V,gB,eR,gC,dZ] [4,4,4,1,4,4,4],p [q9,bx,V,gB,eR,gC,dZ] [4,4,4,1,4,4,4],p [j8,gp,gS,gq,j9,eg,V,A,gr,ja,gT,r5] [-30,180,140,55,19,21,21,6,3,49,12,3],p [fT,eP,en,eQ,bx,dM,V,fU] [-3,12,8,4,8,4,12,12],p [j8,gp,gS,gq,eg,V,A,ht,gr,fh,rc,rd] [-139,316,584,92,292,292,80,80,8,236,8,32],p [fT,rn,fZ,bx,rp,V,rq,jf,dZ,rr] [-10,25,50,42,15,42,1,5,20,2],p [fT,eP,en,eQ,gz,bz,fh,dZ] [-3,12,8,4,6,6,12,14],p [jx,bx,V,j,jy,ep,jf,gQ,dZ] [2,16,16,6,2,5,10,10,4],p [fl,fp,rM,j9,eg,V,A,fq,f4,ja,rN,rP] [140,180,55,19,21,21,30,60,3,49,12,3],p [jD,jE,tv,bx,dM,V,fX,ep,tw,tx] [12,24,1,10,21,31,20,4,11,1],p [fl,fp,gX,eg,V,A,ty,ga,fq,f4,tz,jF] [1566,145,15,812,812,260,29,319,580,26,104,41],p [fl,fp,gX,gY,tA,eg,V,ga,fq,f4,gT,jF] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],p [en,bx,dM,V,fX,gZ,ep,fU] [8,4,6,10,2,2,5,10],p [fl,fp,gY,eg,V,A,ga,fq,f4,jG,tH,jH] [174,-15,35,63,63,8,51,80,4,59,16,4],p [tM,gS,tN,tP,tQ,tR,tS,tT,tU,tV,tW] [1015,4466,165,812,8120,340,609,170,2233,680,335],p [ef,gY,jJ,tY,A,f4,jG,gT,b,tZ,jH] [48,5,5,40,2,1,5,4,48,20,1],p [en,jJ,bx,dM,V,gZ,ep,fU] [8,2,6,4,10,2,5,10],p [fl,fp,gX,w4,eg,V,A,ga,fq,f4,w5,w6] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],p [en,bx,dM,V,w7,gZ,ep,fh] [8,4,6,10,2,2,5,10],p [jL,h2,gN,wh,jM,gu,bz,wj,d6] [-10,5,12,10,2,10,5,18,11],p [gW,fZ,wn,gz,jy,ep,bz,wp,dZ] [-2,12,2,10,4,9,10,18,22]]
@[reducible] def c11:List FQ.C:=[p [g7,en,wx,h2,wy,bz,d6,wz] [8,24,18,5,2,5,11,8],p [jL,fZ,wA,eD,wB,jM,wC,gy,wD] [8,96,9,49,1,20,36,379,9]]
@[reducible] def c12:List FQ.C:=[p [bG,U,B,l,jh,h,d,e,f7,eY,jj,b,bl,bQ] [1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,3499558030,1977108629,28714506,1798048733,8135852500,28792512,12],p [bG,B,l,bV,h,d,e,A,q,j,eZ,jk,bQ] [-558106755,1642778000,831858830,2399376,93980740,10209092,4063169501,818999124,37904270,1205392499,14921658,2029177374,1],p [bG,U,jl,bV,f,h,d,q,j,eZ,b,jm,bQ] [547504150,907043819,932798232,4798752,41879320,187961480,20418184,1889896178,32272817,29843316,1663717660,932763231,2],p [bG,l,x,h,d,e,q,gF,eZ,eY,b,fb,bl,bQ] [115086535,153866788,291592668,93980740,10209092,16001,37904270,145805834,14921658,2399376,677992042,291579667,2399376,1],p [bG,B,g2,l,z,h,d,e,q,eZ,eY,b,bl,bQ] [-176525133,437398502,437430503,8060954,437417502,93980740,10209092,437433503,37904270,14921658,2399376,823797876,2399376,1],p [bG,B,l,g,h,d,e,A,q,j,jk,g3,bl,bQ] [-562905507,1642778000,831858830,14921658,93980740,10209092,4063169501,823797876,8060954,1205392499,2031576750,2399376,2399376,1],p [bG,U,jl,bV,f,g,h,d,q,j,b,jm,bQ] [547504150,907043819,932798232,4798752,41879320,29843316,187961480,20418184,1830209546,32272817,1663717660,932763231,2],p [bG,U,rB,l,z,g,h,d,q,rC,b,g3,bl,bQ] [-2455607537,1730328998,1749635009,32272817,19213006,59686632,375922960,40836368,3492901812,1739967503,3295162503,1749565007,1749565007,4],p [bG,l,x,g,h,d,e,q,gF,b,g3,fb,bl,bQ] [114286743,154666580,288393500,14921658,93980740,10209092,16001,8060954,146605626,677192250,2399376,290779875,2399376,1],p [bG,B,g2,l,z,g,h,d,e,q,b,g3,bl,bQ] [-178924509,434999126,437430503,8060954,439816878,14921658,93980740,10209092,439832879,8060954,823797876,2399376,2399376,1],p [bG,B,l,f1,jn,g,h,d,e,q,b,jp,bl,bQ] [963987991,874771002,458325161,879607754,442203253,29843316,187961480,20418184,893984008,16121908,1205392499,446976003,4798752,2],p [bG,eD,f,g,h,d,q,eY,g4,b,F,w,bl,bQ] [260892369,453539410,8079954,14921658,93980740,10209092,8060954,6429853,4030477,831858830,907043819,437385501,6429853,1],p [bG,B,eD,l,g,h,d,q,eE,b,F,w,bQ] [260892369,4779752,427819998,12859706,14921658,93980740,10209092,8060954,2399376,818999124,850825243,432605749,1],p [dP,gH,x,bV,g,h,d,q,fK,dH,b,gA,bQ] [350042356,437385501,171707381,2399376,14921658,93980740,10209092,8060954,260892369,192647041,831858830,273752075,1],p [bG,B,eD,z,g,h,d,q,eY,g4,b,F,bl,bQ] [76319283,429305547,461613365,445465455,29843316,187961480,20418184,16121908,12859706,8060954,1663717660,493851181,12859706,2],p [bG,B,eD,l,z,g,h,d,q,eE,b,F,bQ] [89178989,442165253,423034247,25719412,432605749,29843316,187961480,20418184,16121908,4798752,1637998248,403833239,2],p [bG,B,eD,f1,g,h,q,jq,g4,b,F,w,bl,bQ] [465074209,193451272,511014723,350888367,14921658,93980740,8060954,5104546,55075937,831858830,713592547,218411499,57475313,1],p [dP,gH,jr,f1,x,bV,g,h,q,fK,dH,jq,b,bQ] [-243680617,823725542,580024835,236702525,943857781,4798752,29843316,187961480,16121908,930148418,556955237,10209092,1663717660,2],p [bG,B,l,f1,x,jn,g,h,q,js,b,bl,rD,bQ] [5967204715,2471176626,713592547,6920992907,116716100,3176759461,89529948,563884440,48365724,30627276,4277560433,14396256,1562039079,6],p [bG,B,jt,l,f1,g,h,d,e,q,b,jp,bl,bQ] [1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,1787968016,32243816,2410784998,451748753,9597504,4],p [bG,B,eD,jt,l,f1,g,h,d,q,js,b,bl,bQ] [174832098764,164264818316,96079354713,4889817699,48731133502,129097425923,5908976568,37216373040,466864400,3192137784,1787968016,280684963178,950152896,396],p [d5,l,x,z,g,h,e,q,j,rE,eY,b,bl,bQ] [20418184,56958276,1711942548,956507740,29843316,187961480,2038703494,16121908,102154922,217361501,25216936,1606759384,4798752,2],p [B,l,d8,bV,g,h,d,e,q,rF,b,w,bQ] [865199500,310932744,285213332,4798752,29843316,187961480,20418184,294842838,16121908,260892369,1352784916,9571502,2]]
@[reducible] def c13:List FQ.C:=[p [l,r,bY,bV,f,g,h,d,A,q,dD,b,bJ,be] [192647041,1043499474,72079054,4798752,273148549,29843316,187961480,20418184,94848575,88200962,12000,1471070619,354857109,2],p [bv,bj,dV,dp,x,h,q,bW,dE,rL,bZ,b,F,bl,be] [4743301232,6473667816,2050999600,4610622376,3087142344,563884440,349934724,1803032163,61254552,155488260,5271533620,4991152980,2355120570,14396256,6],p [bv,bj,dV,d5,dp,dj,h,q,dE,bZ,b,rQ,F,bl,be] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,167203624830,4171012746,182315807619,482274576,201],p [bv,bj,dV,d5,dp,dj,h,q,dE,rR,bZ,b,F,bl,be] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,167203624830,182315807619,482274576,201],p [bv,bj,dV,d5,dp,dj,x,h,q,rS,bZ,b,F,bl,be] [679592758,943765329,301979975,30627276,1704300467,822959331,1792566501,281942220,113712810,44764974,1789737881,2495576490,928564956,7198128,3],p [bv,bj,ef,dp,bV,h,q,bW,dE,bZ,b,rY,F,g6,be] [4315766544,2157889272,1021952152,4955206792,4798752,187961480,220303748,601010721,20418184,1073511340,2685669812,51829420,1814087638,2055798352,2],p [bv,bj,d5,dp,x,bV,h,q,bW,dE,bZ,b,F,g6,be] [3071860464,1535936232,12957355,3866788972,1678893,4798752,187961480,90730198,393693041,7460829,1021681920,1663717660,1812408745,1485674732,2],p [bv,bj,dp,x,bV,g,h,q,bW,jA,bZ,b,F,g6,be] [2682311824,1341161912,3219661152,386902544,4798752,29843316,187961480,16121908,396828881,10209092,971420420,1663717660,1427185094,1239070992,2],p [bv,bj,dV,dp,bV,f,g,h,q,bW,t2,bZ,bz,F,be] [2682287824,4636031256,1647434672,2034355616,14396256,113232372,89529948,563884440,48365724,1190486643,30627276,3336604892,4991152980,6054808434,6],p [bj,r,td,bV,g,h,d,e,q,c,dD,eF,g8,b,be] [-1481370492,2727538832,1426588396,14396256,89529948,563884440,61254552,2991629502,48365724,54782096,2962776984,848647273,1613310824,2137976188,6],p [bj,l,r,jh,h,d,e,j,f7,dD,eF,jj,b,bl,be] [-855639996,1839877052,3470357504,879633756,939807400,102090920,2639061278,1386744596,1508971984,1711339992,876641847,1359755404,6478711248,23993760,10],p [l,r,bV,h,d,e,q,j,dD,g9,eZ,b,jB,be] [273752075,526564490,2399376,93980740,10209092,714528971,37904270,220038089,6000,260892369,14921658,558106755,354857109,1],p [bv,bj,jC,l,f,h,d,q,j,eF,eZ,b,F,bl,be] [9585504,4798752,879633756,16121908,9635504,187961480,20418184,75808540,971420420,263291745,29843316,1647595752,1749600006,4798752,2],p [l,r,bV,h,d,e,q,j,dD,g9,i,b,jB,be] [273752075,526564490,2399376,93980740,10209092,714528971,37904270,220038089,6000,260892369,14921658,558106755,354857109,1],p [bv,bj,jC,r,bV,f,g,h,d,q,g9,eF,b,g6,be] [1736749260,868386630,997209834,3628175276,9597504,3711933916,59686632,375922960,40836368,32243816,1685334436,113310835,3327435320,868386630,4],p [bv,bj,tj,l,x,g,h,d,e,q,eF,tk,b,bl,be] [9585504,4798752,1264631672,309333160,576787000,29843316,187961480,20418184,32002,16121908,116686119,971420420,1354384500,4798752,2],p [bv,bj,l,r,g,h,d,e,q,j,tl,eF,b,bl,be] [9585504,4798752,309333160,576787000,29843316,187961480,20418184,32002,16121908,687844672,293211252,116686119,1354384500,4798752,2],p [bj,d5,l,x,g,h,e,q,dD,eF,tm,b,w,bl,be] [-956507740,20418184,1038682952,705000936,29843316,187961480,2063920430,16121908,1913027480,764363175,981724676,625034708,971610748,4798752,2],p [bv,bj,dV,d5,dT,r,h,q,j,dE,g4,b,F,bl,be] [1950595124,2245650450,635167444,38872065,2362158246,1910539011,563884440,272190594,1789674193,22382487,174967362,4991152980,3531723903,189363618,6],p [bv,bj,ez,r,h,q,dq,bW,dE,tu,eA,b,F,bl,be] [1854567024,106889672,1054759904,1029047448,187961480,116644908,410199920,601010721,20418184,51829420,864863732,1663717660,785040190,4798752,2],p [bj,d5,gb,dj,r,h,q,dD,eE,h0,b,tB,F,h1,be] [-260892369,16888329,277780698,327753673,502598539,93980740,37904270,521790738,2399376,14921658,831858830,6679237,404445280,602197760,1],p [bj,d5,gb,ez,dj,tX,h,q,dD,eE,dq,eA,bz,F,be] [-1108640975,51045460,1159686435,1602784104,1371598885,74608290,469903700,40304770,72045398,11996880,536316638,3552229786,4159294150,4535219095,5],p [bj,d5,w0,gb,dj,h,q,dD,eE,h0,eA,b,F,h1,be] [-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,25787623730,28118358389,31735692574,31],p [d5,w1,gb,ez,dj,h,q,dD,eE,h0,eA,b,F,h1,be] [20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,25787623730,28118358389,8570072965,31]]
@[reducible] def c14:List FQ.C:=[p [bv,bj,ez,dj,h,q,eE,dq,bW,dE,gR,eA,b,F,be] [5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,8318588300,9070438190,10],p [bv,bj,w2,ez,dj,x,h,q,jb,dq,eA,b,F,bl,be] [1109374556,11996880,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,4159294150,3283153900,11996880,5],p [bv,bj,d5,r,h,e,q,gP,bW,dE,b,jK,bl,w3,be] [123481246536,61740683268,3994683629,119835201379,1879614800,101694324999,907301980,105753272100,19397370726,74608290,16637176600,3865110079,47987520,57324970669,20],p [bv,bj,d5,dT,r,h,q,dq,bW,dE,b,w8,F,bl,be] [18307637284,1768158250,757688722,21990346762,32352882674,4511075520,2177524752,3692902196,240308411,179059896,39929223840,446712202,11185220638,115170048,48],p [bv,bj,d5,dT,w9,r,h,q,dq,dE,b,jK,F,bl,be] [74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,8694168502,15037153544,705779484,168867342490,1804826329,48756025598,487073328,203],p [bv,bj,d5,dT,r,h,q,j,gP,dq,dE,b,F,bl,be] [3324502112,275301260,64786775,3936930410,3475843955,939807400,453650990,3129810799,110265358,693489898,37304145,8318588300,5594594235,23993760,10],p [bv,bj,r,wa,g,h,q,j,e2,bW,jA,b,F,bl,be] [1448039584,724025792,386902544,617136120,29843316,187961480,16121908,364214128,396832372,396828881,10209092,1663717660,1427185094,4798752,2],p [bv,bj,f,g,h,q,dy,e2,bW,wb,wc,b,F,bl,be] [1448039584,724025792,113841904,29843316,187961480,16121908,867508344,396832372,396828881,617136120,10209092,1663717660,2064459862,4798752,2],p [bv,bj,f,g,h,q,dy,dq,bW,eG,bz,F,wd,bl,be] [1503346016,-97292168,504102800,29843316,187961480,16121908,470675972,424485588,636724891,10209092,1663717660,2488945450,479792020,4798752,2],p [bv,bj,h3,f,g,h,q,dy,dq,eG,we,bz,F,bl,be] [1211465476,-243230420,1984144405,3170431673,74608290,469903700,40304770,539965039,424489079,25522730,636724891,4159294150,5585638734,11996880,5],p [bv,bj,f,g,h,q,dy,wf,bW,eG,wg,bz,F,bl,be] [9272026512,4636031256,11903222372,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,4991152980,9478651426,4942304016,6],p [bv,bj,wk,f,g,h,q,wl,bW,eG,g8,bz,F,wm,be] [3090675504,1545343752,3423842992,1685178796,29843316,187961480,16121908,4798752,396828881,10209092,563056740,1663717660,2018269478,1647434672,2],p [bv,bj,h3,g,h,q,dq,eG,g8,bz,wq,F,w,bl,be] [47128901612,-28688389390,147112684760,2387465280,15036918400,1289752640,26126660098,2907228955,91452250742,133097412800,4181003190,203271590140,77774455146,383900160,160],p [bj,wr,h3,ws,f,g,h,q,dD,dq,g8,bz,F,bl,be] [-3185508745,3202304377,1348529287,71463644,867816160,104451606,657865180,56426678,2289640874,1020354654,5440680778,5823011810,6349306733,16795632,7],p [bv,bj,f,g,h,q,dy,g9,bW,eG,wt,bz,F,bl,be] [9272026512,4636031256,11903222372,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,4991152980,9478651426,4942304016,6],p [bj,f,g,h,q,dy,dD,wu,bW,eG,wv,bz,F,ww,be] [-1315442500,2060549956,29843316,187961480,16121908,187685580,2630897000,1218150332,396828881,10209092,1213351580,1663717660,2205955058,2860786252,2],p [bv,bj,g2,jQ,wE,g,h,q,dq,bW,bz,F,wF,bl,be] [1049065600,-157699992,1653659212,162498744,20418184,29843316,187961480,16121908,341119396,500196419,1663717660,1814087638,615098756,4798752,2],p [bv,bj,d5,g2,jQ,wG,f,g,h,q,dq,bz,F,bl,be] [2209653102,-46108073,91881828,5614235342,159584285,2468877993,1949445682,134294922,845826660,72548586,575480812,7486729470,8163394371,21594384,9],p [bv,bj,dV,r,g,h,e,q,j,dq,bW,wH,b,bl,be] [1727969576,1056370532,316493620,2437902144,29843316,187961480,623814506,16121908,107346752,220303748,601010721,20418184,1663717660,4798752,2],p [bv,dP,bj,jr,d5,r,bV,f,g,h,q,e2,bW,b,be] [2355620880,-1425991698,1177816440,1157398256,20418184,3240079336,4798752,2648994952,29843316,187961480,16121908,2248240732,274319777,1663717660,2],p [wJ,wK,bj,dV,l,r,bV,g,d,e,q,j,b,bn,be] [-187961480,-62687160,187929480,62643160,192647041,698271871,4798752,29843316,20418184,322482913,16121908,335791709,1471070619,166927629,2],p [wL,bj,dV,l,r,bV,g,d,e,q,j,wM,b,bn,be] [-100000,563788440,187929480,577941123,2094815613,14396256,89529948,61254552,967448739,48365724,1007375127,187961480,4413211857,500782887,6],p [bj,dV,l,r,bV,g,d,e,q,j,fM,wN,b,bn,be] [187929480,62643160,192647041,698271871,4798752,29843316,20418184,322482913,16121908,335791709,62687160,125274320,1471070619,166927629,2]]
@[reducible] def c15:List FQ.C:=[p [bG,U,z,bY,d8,f,g,h,d,N,gd,q,c,o,b,bm] [-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,772,109977898,10514144,96645000,548684401,63494756,55798508,871162744,2],p [bG,U,z,bY,d8,f,g,d,N,q,c,o,b1,bL,b,bm] [-671097098,548716401,1183878820,1013439011,32000,215432381,83530260,109977898,10514144,548684401,63494756,55798508,772,96645000,871162744,2],p [B,b8,J,d8,f,h,c,o,jN,dH,i,e4,gc,b,dk,bm] [16476205392,2283304708,659867388,9373124472,14476501272,4632,380968536,334791048,579870000,1015816276,501181560,63084864,2923151109,5226976464,6087456644,12],p [B,b8,J,d8,f,c,o,b1,bL,dH,i,e4,gc,b,dk,bm] [16476205392,2283304708,659867388,9373124472,14476501272,380968536,334791048,4632,579870000,1015816276,501181560,63084864,2923151109,5226976464,6087456644,12],p [B,jR,b8,J,d8,f,h,c,o,dH,i,e4,jS,b,dk,bm] [16476205392,579870000,2283304708,659867388,9373124472,14476501272,4632,380968536,334791048,1015816276,501181560,63084864,2343281109,5226976464,6087456644,12],p [bG,U,z,bY,d8,f,g,h,d,N,gd,q,c,o,b,bg] [-311974426,310871864,558947713,508993931,16000,145879191,41451442,100,56066504,26389885,18087676,310855864,30936499,28004643,405810312,1],p [bG,U,z,bY,d8,f,g,d,N,q,c,o,b1,bL,b,bg] [-311974426,310871864,558947713,508993931,16000,145879191,41451442,56066504,26389885,310855864,30936499,28004643,100,18087676,405810312,1],p [B,b8,J,d8,f,h,c,o,jN,dH,i,e4,gc,b,dk,bg] [8272881048,1433776084,336399024,4919290770,7282925010,600,185618994,168027858,108526056,365588896,248708652,158339310,1125240693,2434861872,2988097382,6],p [B,b8,J,d8,f,c,o,b1,bL,dH,i,e4,gc,b,dk,bg] [8272881048,1433776084,336399024,4919290770,7282925010,185618994,168027858,600,108526056,365588896,248708652,158339310,1125240693,2434861872,2988097382,6],p [B,jR,b8,J,d8,f,h,c,o,dH,i,e4,jS,b,dk,bg] [8272881048,108526056,1433776084,336399024,4919290770,7282925010,600,185618994,168027858,365588896,248708652,158339310,1016714637,2434861872,2988097382,6],p [bG,U,z,bY,d8,f,g,h,d,N,gd,q,c,o,b,b2] [-746405934,412509729,1308318326,1005839979,32000,73715147,77472478,200,100731954,21109964,77140204,412477729,89535984,55446394,970630174,2],p [bG,U,z,bY,d8,f,g,d,N,q,c,o,bR,fa,b,b2] [-746405934,412509729,1308318326,1005839979,32000,73715147,77472478,100731954,21109964,412477729,89535984,55446394,200,77140204,970630174,2],p [B,b8,b5,d8,f,h,c,o,qt,dH,i,e4,hV,b,dk,b2] [8180004102,625224928,302195862,4255145124,7163620356,600,268607952,166339182,231420612,759869650,232417434,63329892,1295206899,2911890522,3165085328,6],p [B,b8,b5,d8,f,c,o,bR,fa,dH,i,e4,hV,b,dk,b2] [8180004102,625224928,302195862,4255145124,7163620356,268607952,166339182,600,231420612,759869650,232417434,63329892,1295206899,2911890522,3165085328,6],p [B,qu,b8,b5,d8,f,h,c,o,dH,i,e4,qv,b,dk,b2] [8180004102,231420612,625224928,302195862,4255145124,7163620356,600,268607952,166339182,759869650,232417434,63329892,1063786287,2911890522,3165085328,6]]
@[reducible] def c16:List FQ.C:=[p [b3,dh,U,B,eT,z,J,h,e,A,j,c,bb,bh,bS,b,bm] [-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,1544,7688469586,1074369222,2479758476,126989512,193290000,21028288,41765130,1742325488,4],p [b3,dh,U,B,eT,z,J,e,A,j,c,b1,bh,bL,bS,b,bm] [-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,7688469586,1074369222,2479758476,126989512,1544,21028288,193290000,41765130,1742325488,4],p [b3,U,B,z,J,h,e,A,c,bb,bh,bS,bC,dn,b,bJ,bm] [-2957966407,4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,579870000,63084864,125295390,69831886,1673955240,5226976464,8836918160,12],p [b3,U,B,z,J,e,A,c,b1,bh,bL,bS,bC,dn,b,bJ,bm] [-2957966407,4060085286,4814402886,6626080840,659867388,5395592486,1965128706,380968536,4632,63084864,579870000,125295390,69831886,1673955240,5226976464,8836918160,12],p [b3,U,B,J,f,g,h,q,c,bb,bh,bC,b,b0,dR,w,bm] [-5572437277,6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,579870000,63084864,111597016,5226976464,12125138640,13799093880,1152291652,12],p [b3,U,B,J,f,g,q,c,b1,bh,bL,bC,b,b0,dR,w,bm] [-5572437277,6025213992,8740714668,659867388,713746812,501181560,2677303512,380968536,4632,63084864,579870000,111597016,5226976464,12125138640,13799093880,1152291652,12],p [b3,x,z,J,h,e,A,j,c,bb,bh,i,dS,b,y,b0,bm] [-893549629,1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,557985080,4],p [b3,x,z,J,e,A,j,c,b1,bh,bL,i,dS,b,y,b0,bm] [-893549629,1559685792,5715668120,219955796,4944670988,892434504,502592196,126989512,1544,21028288,193290000,1562187412,55798508,1742325488,1395126892,557985080,4],p [b3,U,B,z,J,g,h,e,q,c,bb,bh,dB,b,b0,w,bm] [-893549629,3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,193290000,21028288,55798508,1742325488,1673955240,393197988,4],p [b3,U,B,z,J,g,e,q,c,b1,bh,bL,dB,b,b0,w,bm] [-893549629,3124374824,443715632,1251787480,219955796,167060520,2265659356,3124374824,126989512,1544,21028288,193290000,55798508,1742325488,1673955240,393197988,4],p [b3,B,x,dC,z,J,h,e,A,c,bb,bh,i,dU,b,y,bm] [-893549629,1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,4],p [b3,B,x,dC,z,J,e,A,c,b1,bh,bL,i,dU,b,y,bm] [-893549629,1171363044,388322748,836977620,4041712880,219955796,2712730668,1171427044,126989512,1544,21028288,193290000,1562187412,55798508,1742325488,1395126892,4],p [b3,x,z,J,f0,h,e,A,j,c,bb,bh,i,b,y,b0,bm] [-893549629,1559685792,5715668120,219955796,55798508,1544,4944670988,892434504,3013525056,126989512,193290000,21028288,1562187412,1742325488,1395126892,557985080,4],p [b3,B,x,z,J,fk,h,e,A,c,bb,bh,i,b,y,b0,bm] [-893549629,334385424,1225300368,3483727800,219955796,55798508,1544,1596760508,2008404664,126989512,193290000,21028288,1562187412,1742325488,1395126892,557985080,4],p [b3,x,z,J,f2,h,e,A,c,bb,bh,i,d9,b,y,bJ,bm] [-9829045919,15482588472,37256372284,2419513756,446388064,16984,13761143316,22092451304,1396884632,2126190000,231311168,17184061532,167395524,19165580368,15346395812,5528514156,44],p [b3,B,x,z,J,fm,h,e,A,c,bb,bh,i,b,y,b0,bm] [-2680648887,445171192,4233886184,10451183400,659867388,27899254,4632,4790281524,6025213992,380968536,579870000,63084864,4686562236,5226976464,4185380676,1115970160,12],p [b3,x,z,J,fr,h,e,A,j,c,bb,bh,i,b,y,b0,bm] [-2680648887,4679057376,11567153560,659867388,13949627,4632,7022221844,6025213992,670798968,380968536,579870000,63084864,4686562236,5226976464,4185380676,557985080,12],p [b3,U,B,J,f,g,q,c,b1,bh,bL,bC,d9,b,b0,w,bm] [-12913168015,30126069960,43703573340,3299336940,24267374880,2505907800,13386517560,1904842680,23160,315424320,2899350000,98015284,689954694,26134882320,53726146260,4611533770,60],p [b3,U,B,z,J,f,g,h,q,c,bb,bh,da,b,b0,w,bm] [-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,193290000,21028288,55798508,1742325488,3905895560,426917024,4],p [b3,U,B,z,J,f,g,q,c,b1,bh,bL,da,b,b0,w,bm] [-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,892434504,126989512,1544,21028288,193290000,55798508,1742325488,3905895560,426917024,4],p [d0,dh,U,B,eT,z,J,h,e,A,j,c,bu,db,bS,b,bm] [-892879621,69831886,935375458,1046145874,278657536,5711648072,219955796,1544,7688469586,1074369222,2479758476,126989512,193290000,21028288,41765130,1742325488,4],p [d0,U,B,z,J,h,e,A,c,bu,db,bS,bC,dn,b,bJ,bm] [-2957966407,4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,579870000,63084864,125295390,69831886,1673955240,5226976464,8836918160,12],p [d0,U,B,J,f,g,h,q,c,bu,db,bC,b,b0,dR,w,bm] [-5572437277,6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,579870000,63084864,111597016,5226976464,12125138640,13799093880,1152291652,12],p [d0,x,z,J,h,e,A,j,c,bu,db,i,dS,b,y,b0,bm] [-893549629,1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,557985080,4]]
@[reducible] def c17:List FQ.C:=[p [d0,U,B,z,J,g,h,e,q,c,bu,db,dB,b,b0,w,bm] [-893549629,3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,193290000,21028288,55798508,1742325488,1673955240,393197988,4],p [d0,B,x,dC,z,J,h,e,A,c,bu,db,i,dU,b,y,bm] [-893549629,1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,193290000,21028288,1562187412,55798508,1742325488,1395126892,4],p [d0,U,B,J,f,g,h,q,c,bu,db,bC,d9,b,b0,w,bm] [-12913168015,30126069960,43703573340,3299336940,24267374880,2505907800,23160,13386517560,1904842680,2899350000,315424320,98015284,689954694,26134882320,53726146260,4611533770,60],p [d0,U,B,z,J,f,g,h,q,c,bu,db,da,b,b0,w,bm] [-893549629,2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,193290000,21028288,55798508,1742325488,3905895560,426917024,4],p [dh,U,B,z,J,h,e3,e,A,c,dc,bu,d1,bS,b,bJ,bm] [69831886,1353361762,1046145874,2813903292,219955796,1544,278657536,2450295098,656382918,126989512,21028288,193290000,892879621,41765130,1742325488,2897744780,4],p [U,B,z,J,h,e,A,c,dc,bu,d1,bS,bC,dn,b,bJ,bm] [4060085286,4814402886,6626080840,659867388,4632,5395592486,1965128706,380968536,63084864,579870000,2957966407,125295390,69831886,1673955240,5226976464,8836918160,12],p [U,B,J,f,g,h,q,c,dc,bu,d1,bC,b,b0,dR,w,bm] [6025213992,8740714668,659867388,713746812,501181560,4632,2677303512,380968536,63084864,579870000,5572437277,111597016,5226976464,12125138640,13799093880,1152291652,12],p [x,z,J,h,e,A,j,c,dc,bu,i,d1,dS,b,y,b0,bm] [1559685792,5715668120,219955796,1544,4944670988,892434504,502592196,126989512,21028288,193290000,1562187412,893549629,55798508,1742325488,1395126892,557985080,4],p [U,B,z,J,g,h,e,q,c,dc,bu,d1,dB,b,b0,w,bm] [3124374824,443715632,1251787480,219955796,167060520,1544,2265659356,3124374824,126989512,21028288,193290000,893549629,55798508,1742325488,1673955240,393197988,4],p [B,x,dC,z,J,h,e,A,c,dc,bu,i,d1,dU,b,y,bm] [1171363044,388322748,836977620,4041712880,219955796,1544,2712730668,1171427044,126989512,21028288,193290000,1562187412,893549629,55798508,1742325488,1395126892,4],p [U,B,J,f,g,h,q,c,dc,bu,d1,bC,d9,b,b0,w,bm] [30126069960,43703573340,3299336940,24267374880,2505907800,23160,13386517560,1904842680,315424320,2899350000,12913168015,98015284,689954694,26134882320,53726146260,4611533770,60],p [U,B,z,J,f,g,h,q,c,dc,bu,d1,da,b,b0,w,bm] [2008404664,2641936916,135817320,219955796,1082251124,167060520,1544,892434504,126989512,21028288,193290000,893549629,55798508,1742325488,3905895560,426917024,4],p [d2,l,r,M,h4,f,d,j,o,b1,bf,i,bD,br,b,bU,O] [63084864,2367757640,11320112092,659867388,12069419,9320407972,4632,1057832408,334791048,17176351444,579870000,501181560,11740882112,380968536,2859218824,8370761352,12],p [b3,l,r,M,f,d,j,o,b1,bE,bf,i,bD,br,b,bU,O] [177185173,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,17176351444,63084864,579870000,501181560,11740882112,380968536,2859218824,8370761352,12],p [b3,bF,l,r,M,f,d,j,o,bE,bf,dd,i,bD,b,bU,O] [177185173,-380968536,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,17176351444,501181560,11740882112,2859218824,8370761352,12],p [b3,dJ,l,r,M,f,d,j,o,bE,bf,de,i,bD,b,bU,O] [177185173,-17049361932,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,126989512,501181560,11740882112,2859218824,8370761352,12],p [b3,l,r,M,f,d,j,o,bE,bf,i,eH,eJ,bD,b,bU,O] [177185173,2367757640,11320112092,659867388,9320407972,4632,1057832408,334791048,63084864,579870000,501181560,16795382908,380968536,11740882112,2859218824,8370761352,12],p [r,f,d,N,j,o,b1,bf,h5,i,fs,br,b,dw,bU,h6,O] [2281311622,3806184719,772,109977898,77648833,55798508,807254987,96645000,51339854,83530260,10514144,63494756,575193039,1858157117,1395126892,295969705,2],p [b4,l,r,f,g,d,A,j,c,o,es,bp,et,dX,ds,b,O] [3343190658,1006693647,5660056046,8010178751,250590780,2316,3527159938,528916204,190484268,167395524,2343281118,177185173,329933694,289935000,31542432,1606794585,6],p [fA,b4,l4,l,r,M,V,g,d,e,j,c,o,e5,bu,bk,O] [1037468567,2228793772,5870441056,2746066232,1670308784,219955796,1003740744,167060520,1544,5724192828,2455672716,126989512,111597016,193290000,21028288,3124374824,4],p [fC,b4,l,r,M,f,g,d,j,c,o,bL,dx,l9,b,bk,O] [177185173,6686381316,2367757640,11320112092,659867388,21061290084,501181560,4632,12798714520,380968536,334791048,63084864,579870000,11740882112,2859218824,9373124472,12],p [fC,b4,lg,l,b8,M,f,d,j,c,o,f8,f7,bL,dx,b,O] [177185173,6686381316,11740882112,2367757640,11320112092,659867388,9741177992,4632,12377944500,380968536,334791048,1946987620,501181560,63084864,579870000,2859218824,12],p [b3,dh,U,z,J,h,e3,e,A,c,bb,bh,es,bS,b,gA,bg] [-867639106,70567130,1006250273,4231179419,224266016,400,277824340,3516302768,2074226953,123745996,72350704,105559540,426256107,41451442,1623241248,1338503513,4],p [b3,hL,z,J,h,e3,e,c,bb,bh,bS,dn,lV,b,bk,bJ,bg] [-716088073,637666812,2477580586,112133008,200,221001959,1475882864,61872998,36175352,52779770,56009286,59044471,141134260,811620624,1361939250,2520449870,2]]
@[reducible] def c18:List FQ.C:=[p [b3,dh,U,x,z,J,h,e,j,c,f8,bb,bh,bS,dn,b,bg] [-433819553,35283565,1361939250,456123703,2507017126,112133008,200,4714758147,1250241530,61872998,1291372120,36175352,52779770,20725721,138912170,811620624,2],p [b3,dh,U,B,z,J,h,e3,e,A,j,c,bb,bh,lW,b,bg] [-268013785,56009286,736978911,1098621054,1790006858,112133008,200,56009286,2673314284,678747535,923989093,61872998,36175352,52779770,82902884,811620624,2],p [b3,dh,U,B,z,J,e,A,c,b1,bh,bL,bS,dn,b,bJ,bg] [-433819553,35283565,716253190,456123703,1446337953,112133008,1302027681,645686060,61872998,200,52779770,36175352,20725721,138912170,811620624,1060679173,2],p [b3,U,B,z,J,h,e,A,c,bb,bh,bS,bC,dn,b,bJ,bg] [-1442592919,2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,108526056,158339310,62177163,35283565,840139290,2434861872,4099410209,6],p [b3,U,B,z,J,e,A,c,b1,bh,bL,bS,bC,dn,b,bJ,bg] [-1442592919,2148759570,2215176669,3421641169,336399024,2918143223,1090252620,185618994,600,158339310,108526056,62177163,35283565,840139290,2434861872,4099410209,6],p [b3,U,B,J,f,g,h,q,c,bb,bh,bC,b,b0,dR,w,bg] [-1804426239,2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,72350704,105559540,37339524,1623241248,3916069432,4476162292,529341256,4],p [b3,U,B,J,f,g,q,c,b1,bh,bL,bC,b,b0,dR,w,bg] [-1804426239,2159341460,2639873696,224266016,106575872,165805768,1039155740,123745996,400,105559540,72350704,37339524,1623241248,3916069432,4476162292,529341256,4],p [b3,x,z,J,h,e,A,j,c,bb,bh,i,dS,b,y,b0,bg] [-436041643,706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,36175352,52779770,819881795,28004643,811620624,736978911,280046430,2],p [b3,x,z,J,e,A,j,c,b1,bh,bL,i,dS,b,y,b0,bg] [-436041643,706556052,2798174006,112133008,2263532896,519577870,180570205,61872998,200,52779770,36175352,819881795,28004643,811620624,736978911,280046430,2],p [b3,U,B,z,J,g,h,e,q,c,bb,bh,dB,b,b0,w,bg] [-436041643,1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,36175352,52779770,28004643,811620624,840139290,273574453,2],p [b3,U,B,z,J,g,e,q,c,b1,bh,bL,dB,b,b0,w,bg] [-436041643,1639763590,146463192,557802566,112133008,82902884,1062317196,1639763590,61872998,200,52779770,36175352,28004643,811620624,840139290,273574453,2],p [b3,B,x,dC,z,J,h,e,A,c,bb,bh,i,dU,b,y,bg] [-436041643,659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,36175352,52779770,819881795,28004643,811620624,736978911,2],p [b3,B,x,dC,z,J,e,A,c,b1,bh,bL,i,dU,b,y,bg] [-436041643,659569085,46986967,420069645,1958034716,112133008,1143347176,659601085,61872998,200,52779770,36175352,819881795,28004643,811620624,736978911,2],p [b3,x,z,J,f0,h,e,A,j,c,bb,bh,i,b,y,b0,bg] [-436041643,706556052,2798174006,112133008,28004643,200,2263532896,519577870,1440779140,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2],p [b3,B,x,z,J,fk,h,e,A,c,bb,bh,i,b,y,b0,bg] [-436041643,239499440,467056612,1677988286,112133008,28004643,200,583254316,1079670730,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2],p [b3,x,z,J,f2,h,e,A,c,bb,bh,i,d9,b,y,bJ,bg] [-4796458073,6931977282,18711970331,1233463088,224037144,2200,6083856556,11876378030,680602978,397928872,580577470,9018699745,84013929,8927826864,8106768021,1986272255,22],p [b3,B,x,z,J,fm,h,e,A,c,bb,bh,i,b,y,b0,bg] [-872083286,292301260,1120810844,3355976572,224266016,9334881,400,1166508632,2159341460,123745996,72350704,105559540,1639763590,1623241248,1473957822,373395240,4],p [b3,x,z,J,fr,h,e,A,j,c,bb,bh,i,b,y,b0,bg] [-1744166572,2826224208,7458743624,448532032,9334881,800,3826598224,4318682920,162187960,247491992,144701408,211119080,3279527180,3246482496,2947915644,373395240,8],p [b3,U,B,J,f,g,q,c,b1,bh,bL,bC,d9,b,b0,w,bg] [-62594330680,161950609500,197990527200,16819951200,108706841970,12435432600,77936680500,9280949700,30000,7916965500,5426302800,562383154,3357121719,121743093600,260133990210,34105391335,300],p [b3,B,z,J,f0,h,e,A,j,c,bb,bh,i,b,y,b0,bg] [-436041643,706556052,2798174006,112133008,28004643,200,2263532896,519577870,2147335192,61872998,36175352,52779770,819881795,811620624,736978911,280046430,2],p [b3,x,z,J,f2,h,e,A,j,c,bb,bh,i,da,b,y,bg] [-4360416430,7065560520,19580347160,1121330080,196032501,2000,11433471760,10796707300,2225771695,618729980,361753520,527797700,8198817950,84013929,8116206240,7369789110,20],p [b3,U,B,J,f,g,q,c,b1,bh,bL,bC,da,b,b0,w,bg] [-52313545690,129560487600,158392421760,13455960960,73536986700,9948346080,62349344400,7424759760,24000,6333572400,4341042240,2290294,3357121719,97394474880,234964165920,26165272495,240],p [d0,dh,U,B,z,J,h,e,A,c,bu,db,bS,dn,b,bJ,bg] [-433819553,35283565,716253190,456123703,1446337953,112133008,200,1302027681,645686060,61872998,36175352,52779770,20725721,138912170,811620624,1060679173,2],p [d0,U,B,z,J,h,e,A,c,bu,db,bS,bC,dn,b,bJ,bg] [-1442592919,2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,108526056,158339310,62177163,35283565,840139290,2434861872,4099410209,6]]
@[reducible] def c19:List FQ.C:=[p [d0,U,B,J,f,g,h,q,c,bu,db,bC,b,b0,dR,w,bg] [-1804426239,2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,72350704,105559540,37339524,1623241248,3916069432,4476162292,529341256,4],p [d0,x,z,J,h,e,A,j,c,bu,db,i,dS,b,y,b0,bg] [-436041643,706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,36175352,52779770,819881795,28004643,811620624,736978911,280046430,2],p [d0,U,B,z,J,g,h,e,q,c,bu,db,dB,b,b0,w,bg] [-436041643,1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,36175352,52779770,28004643,811620624,840139290,273574453,2],p [d0,B,x,dC,z,J,h,e,A,c,bu,db,i,dU,b,y,bg] [-436041643,659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,36175352,52779770,819881795,28004643,811620624,736978911,2],p [d0,U,B,J,f,g,h,q,c,bu,db,bC,d9,b,b0,w,bg] [-62594330680,161950609500,197990527200,16819951200,108706841970,12435432600,30000,77936680500,9280949700,5426302800,7916965500,562383154,3357121719,121743093600,260133990210,34105391335,300],p [d0,U,B,J,f,g,h,q,c,bu,db,bC,da,b,b0,w,bg] [-52313545690,129560487600,158392421760,13455960960,73536986700,9948346080,24000,62349344400,7424759760,4341042240,6333572400,2290294,3357121719,97394474880,234964165920,26165272495,240],p [dh,U,B,z,J,h,e,A,c,dc,bu,d1,bS,dn,b,bJ,bg] [35283565,716253190,456123703,1446337953,112133008,200,1302027681,645686060,61872998,52779770,36175352,433819553,20725721,138912170,811620624,1060679173,2],p [U,B,z,J,h,e,A,c,dc,bu,d1,bS,bC,dn,b,bJ,bg] [2148759570,2215176669,3421641169,336399024,600,2918143223,1090252620,185618994,158339310,108526056,1442592919,62177163,35283565,840139290,2434861872,4099410209,6],p [U,B,J,f,g,h,q,c,dc,bu,d1,bC,b,b0,dR,w,bg] [2159341460,2639873696,224266016,106575872,165805768,400,1039155740,123745996,105559540,72350704,1804426239,37339524,1623241248,3916069432,4476162292,529341256,4],p [x,z,J,h,e,A,j,c,dc,bu,i,d1,dS,b,y,b0,bg] [706556052,2798174006,112133008,200,2263532896,519577870,180570205,61872998,52779770,36175352,819881795,436041643,28004643,811620624,736978911,280046430,2],p [U,B,z,J,g,h,e,q,c,dc,bu,d1,dB,b,b0,w,bg] [1639763590,146463192,557802566,112133008,82902884,200,1062317196,1639763590,61872998,52779770,36175352,436041643,28004643,811620624,840139290,273574453,2],p [B,x,dC,z,J,h,e,A,c,dc,bu,i,d1,dU,b,y,bg] [659569085,46986967,420069645,1958034716,112133008,200,1143347176,659601085,61872998,52779770,36175352,819881795,436041643,28004643,811620624,736978911,2],p [U,B,J,f,g,h,q,c,dc,bu,d1,bC,d9,b,b0,w,bg] [161950609500,197990527200,16819951200,108706841970,12435432600,30000,77936680500,9280949700,7916965500,5426302800,62594330680,562383154,3357121719,121743093600,260133990210,34105391335,300],p [U,B,J,f,g,h,q,c,dc,bu,d1,bC,da,b,b0,w,bg] [129560487600,158392421760,13455960960,73536986700,9948346080,24000,62349344400,7424759760,6333572400,4341042240,52313545690,2290294,3357121719,97394474880,234964165920,26165272495,240],p [d2,dr,ek,x,M,d,b1,i,q5,ej,bD,br,eS,b,y,w,W] [105559540,72350704,37339524,6958556616,224266016,400,942796740,1863800734,44625583,4476162292,1550115444,123745996,510959704,1623241248,2594143542,6026193736,4],p [d2,dr,ek,x,M,d,b1,f9,i,bD,br,eS,b,y,w,q6,W] [52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2],p [d2,dr,ek,x,M,d,b1,f9,i,bD,br,eS,b,y,w,q8,W] [52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2],p [d2,dr,ek,x,M,d,b1,f9,i,bD,br,eS,b,y,w,qa,W] [52779770,36175352,18669762,3479278308,112133008,200,4947560662,537207495,931900367,3013138868,61872998,255479852,811620624,1297071771,3013096868,2238081146,2],p [qb,d2,dr,x,M,d,b1,f9,i,ej,bD,br,eS,b,y,w,W] [112018572,105559540,72350704,6958556616,224266016,400,16998792060,142072037,1639763590,2235790852,9578113104,123745996,6298585924,1623241248,1473957822,11813819956,4],p [d2,l,r,b8,M,h4,f,g,d,o,b1,bf,bD,br,b,w,W] [79169655,558947713,523481225,2459645385,168199512,192027928,28503206,124354326,300,84013929,4419110585,54263028,3018593098,92809497,658483223,4659906749,3],p [b3,l,x,b8,M,f,g,d,o,b1,bE,bf,bD,br,b,w,W] [45481037,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,4419110585,79169655,54263028,3018593098,92809497,658483223,4136425524,3],p [b3,bF,l,x,b8,M,f,g,d,o,bE,bf,dd,bD,b,w,W] [45481037,-92809497,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,4419110585,3018593098,658483223,4136425524,3],p [b3,dJ,l,x,b8,M,f,g,d,o,bE,bf,de,bD,b,w,W] [45481037,-4388174086,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,30936499,3018593098,658483223,4136425524,3],p [b3,l,r,b8,M,f,g,d,o,bE,bf,eH,eJ,bD,b,w,W] [45481037,558947713,523481225,2459645385,168199512,28503206,124354326,300,84013929,79169655,54263028,4326301088,92809497,3018593098,658483223,4659906749,3]]
@[reducible] def c20:List FQ.C:=[p [er,l,b8,f,g,d,N,q,o,bf,h5,fs,br,b,dw,w,W] [1400517487,558947713,2983126610,2523615079,124354326,300,168199512,523481225,84013929,54263028,192027928,79169655,92809497,658483223,1618075611,2735908037,3],p [b4,eu,bY,f,g,d,c,o,et,dX,ds,b,F,dk,dG,gA,W] [570295036,-311969426,819860795,393955040,41451442,100,30936499,28004643,56066504,18087676,26389885,405810312,1739639154,21000,558947713,558926713,1],p [b4,hL,l,g,d,e,c,o,bp,et,dX,ds,gy,b,bk,w,W] [570295036,1509296549,155995213,41451442,100,1018019862,30936499,28004643,533419541,56066504,18087676,26389885,698412214,249815099,819881795,1378808508,1],p [b4,eu,gD,l,g,d,c,o,et,dX,ds,b,F,bk,w,dG,W] [1710885108,181924148,2523615079,558947713,124354326,300,92809497,84013929,168199512,54263028,79169655,658483223,2983126610,2459645385,1117832426,3018593098,3],p [b4,dP,l,f,g,d,c,o,gF,bp,et,dX,ds,b,bk,w,W] [1710885108,2983126610,467985639,2432653005,124354326,300,92809497,84013929,3018593098,90962074,168199512,54263028,79169655,749445297,2459645385,1117832426,3],p [b7,qj,x,z,b5,h,e,j,c,o,b6,bd,i,dn,b,y,b2] [-3209982383,1418381708,58831239192,16800453732,201463908,400,85548834436,12765499372,179071968,110892788,154280408,42219928,1418381708,1418381708,1941260348,1263436752,4],p [b7,U,B,b5,f,g,h,q,c,b6,bd,bC,b,b0,dR,w,b2] [-2927227045,2591753304,5141461722,302195862,728620728,232417434,600,928361484,268607952,231420612,63329892,55446394,2911890522,6420042708,7251738618,169557106,6],p [b7,B,dC,z,b5,h,e,A,c,b6,bd,i,dS,b,y,dQ,b2] [-1855365814,511185982,1022909185,9841022214,402927816,800,4208750210,6524398627,358143936,308560816,84439856,2836763416,110892788,3882520696,2526873504,3154746250,8],p [b7,B,z,b5,hS,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-927682907,1832966116,5943420292,201463908,55446394,400,5727566600,618907656,5095370040,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4],p [b7,x,z,b5,eU,h,e,A,c,b6,bd,i,b,y,b0,dG,b2] [-927682907,1832966116,3725564532,201463908,55446394,400,2400782960,1663455820,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,64379716,4],p [b7,x,dC,z,b5,eV,h,e,A,j,c,b6,bd,i,b,y,b2] [-927682907,1832966116,831695910,4280028472,201463908,55446394,400,3509710840,896139626,1599012104,179071968,154280408,42219928,1418381708,1941260348,1263436752,4],p [b7,x,z,b5,fJ,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-2783048721,5498898348,11176693596,604391724,27723197,1200,7202348880,5183506608,361324792,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,12],p [b7,x,z,b5,gG,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-5566097442,10997796696,24571242952,1208783448,27723197,2400,18840409280,10367013216,2940505344,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,24],p [b7,U,z,b5,f,g,h,A,q,c,b6,bd,dB,b,dQ,fb,b2] [-927682907,1933947338,1507708772,201463908,939353584,154944956,400,4229599718,1031131260,179071968,154280408,42219928,55446394,1941260348,1663391820,1734447988,4],p [b7,x,z,b5,hS,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-927682907,1832966116,5943420292,201463908,55446394,400,5727566600,618907656,3262403924,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4],p [b7,x,z,b5,eU,hT,h,A,c,b6,bd,i,b,y,b0,fb,b2] [-4638414535,6764047620,13826256740,1007319540,157192822,120039148,2000,11039960640,895359840,771402040,211099640,7091908540,9706301740,6317183760,5173102660,5123464500,20],p [b7,x,z,b5,eV,h,e,A,c,b6,bd,i,dB,b,y,fb,b2] [-927682907,1278502176,3725564532,201463908,27723197,400,1846319020,2282299476,179071968,154280408,42219928,1418381708,27723197,1941260348,1263436752,202995701,4],p [b7,U,z,b5,f,g,h,e,q,c,b6,bd,dB,b,qk,w,b2] [-927682907,2836763416,1507708772,201463908,939353584,154944956,400,1805632156,2836763416,179071968,154280408,42219928,55446394,1941260348,1663391820,831631910,4],p [b7,B,x,dC,z,b5,h,e,A,c,b6,bd,i,dU,b,y,b2] [-927682907,896075626,936890490,831695910,4280028472,201463908,400,3509710840,896139626,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,4],p [b7,z,b5,f0,h,e,A,j,c,b6,bd,i,d9,b,y,dQ,b2] [-4638414535,20128335140,1007319540,197325584,2000,1893597500,21424199440,3127465930,895359840,771402040,211099640,7091908540,79906386,9706301740,6317183760,8365766720,20],p [b7,x,z,b5,eV,h,e,A,j,c,b6,bd,i,d9,b,y,b2] [-10204511977,18499235456,45416921372,2216102988,443571152,4400,33616643780,19006190896,8440478134,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,44],p [b7,z,b5,fk,ql,h,A,c,b6,bd,i,b,y,dQ,F,dG,b2] [-4638414535,12235311780,1007319540,117419198,159812772,2000,17058173940,895359840,771402040,211099640,7091908540,9706301740,6317183760,5968575140,9945937540,6714409460,20],p [b7,B,z,b5,eU,hT,h,A,c,b6,bd,i,b,y,b0,F,b2] [-927682907,1243437316,2546506932,201463908,25969954,29476440,400,2317364336,179071968,154280408,42219928,1418381708,1941260348,1263436752,1143992740,546861040,4],p [b7,B,z,b5,eV,h,A,c,b6,bd,i,d9,b,y,F,bJ,b2] [-10204511977,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,20262783400,26939713590,44]]
@[reducible] def c21:List FQ.C:=[p [b7,B,z,b5,fJ,h,A,c,b6,bd,i,b,y,b0,F,bJ,b2] [-2783048721,5498898348,5316470456,604391724,27723197,1200,5183506608,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,4518097400,5860223140,12],p [b7,B,z,b5,gG,h,A,c,b6,bd,i,b,y,b0,F,bJ,b2] [-5566097442,10997796696,10632940912,1208783448,27723197,2400,10367013216,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,9036194800,13938302040,24],p [b7,B,z,b5,f2,h,A,c,b6,bd,i,d9,b,y,F,bJ,b2] [-10204511977,18499235456,18477207782,2216102988,443571152,4400,19006190896,1969791648,1697084488,464419208,15602198788,166339182,21353863828,13897804272,20262783400,26939713590,44],p [b7,z,b5,fm,h,A,c,b6,bd,i,d9,b,y,dQ,F,dG,b2] [-115960363375,290096747780,25182988500,789302336,50000,407586398970,22383996000,19285051000,5277491000,177297713500,2194985234,242657543500,157929594000,207170912160,280220531940,222734867350,500],p [b7,B,z,b5,eU,h,A,c,b6,bd,i,b,y,b0,F,bJ,b2] [-927682907,1832966116,1956978132,201463908,55446394,400,1727835536,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,1136389840,1768586400,4],p [b7,z,b5,fr,h,A,c,b6,bd,i,d9,b,y,dQ,F,dG,b2] [-60299388955,159059053140,13095154020,197325584,26000,215575718210,11639677920,10028226520,2744295320,92194811020,1236108602,126181922620,82123388880,106781711520,129297188020,110297014670,260],p [b7,qm,dP,gH,b5,f,g,h,e9,c,fK,b6,bd,d9,b,bk,b2] [-927682907,4435711520,6883312220,5176104098,201463908,2447062356,154944956,400,710146988,179071968,9889111588,154280408,42219928,55446394,1941260348,2836763416,4],p [b7,U,b5,f0,f,g,h,A,q,j,c,b6,bd,b,b0,fc,b2] [-927682907,3996120050,201463908,55446394,4110454176,154944956,400,2566207898,5155476684,1315103682,179071968,154280408,42219928,1941260348,554463940,5943420292,4],p [b7,U,bY,b5,fk,g,h,A,q,j,c,b6,bd,b,b0,fc,b2] [-927682907,3441656110,1892598416,201463908,55446394,154944956,400,119145542,5939147220,1544310278,179071968,154280408,42219928,1941260348,554463940,3725564532,4],p [b7,U,b5,f2,f,g,h,e3,A,q,j,c,b6,bd,b,fc,b2] [-927682907,3441656110,201463908,55446394,2447062356,154944956,400,1663391820,902816078,4046548804,760639742,179071968,154280408,42219928,1941260348,5943420292,4],p [b7,U,bY,b5,fm,g,h,A,q,j,c,b6,bd,b,b0,fc,b2] [-2783048721,10324968330,5677795248,604391724,27723197,464834868,1200,357436626,17817441660,5187394774,537215904,462841224,126659784,5823781044,1108927880,11176693596,12],p [b7,U,bY,b5,fr,g,h,A,q,j,c,b6,bd,b,b0,fc,b2] [-5566097442,20649936660,13573446256,1208783448,27723197,929669736,2400,714873252,37852739080,12592645308,1074431808,925682448,253319568,11647562088,1108927880,24571242952,24],p [b7,z,b5,f0,h,e,A,j,c,b6,bd,i,da,b,y,dQ,b2] [-4638414535,19062916660,1007319540,170690122,2000,295469780,23555036400,863451660,895359840,771402040,211099640,7091908540,106541848,9706301740,6317183760,9164830580,20],p [b7,B,z,b5,eU,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-927682907,1832966116,3725564532,201463908,55446394,400,2400782960,1727835536,1768586400,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4],p [b7,B,z,b5,eV,h,e,A,j,c,b6,bd,i,da,b,y,b2] [-4638414535,9164830580,21400142360,1007319540,194062379,2000,17548554200,8639177680,13417259505,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,20],p [b7,B,z,b5,fJ,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-2783048721,5498898348,11176693596,604391724,27723197,1200,7202348880,5183506608,5860223140,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,12],p [b7,B,z,b5,gG,h,e,A,j,c,b6,bd,i,b,y,b0,b2] [-5566097442,10997796696,24571242952,1208783448,27723197,2400,18840409280,10367013216,13938302040,1074431808,925682448,253319568,8510290248,11647562088,7580620512,1108927880,24],p [b7,U,z,b5,fk,h,A,c,b6,bd,i,da,b,y,dQ,dG,b2] [-4638414535,4972968770,12235311780,1007319540,170690122,2000,17590883180,895359840,771402040,211099640,2118939770,106541848,9706301740,1344214990,9164830580,4404986890,20],p [b7,B,x,z,b5,eU,h,e,A,c,b6,bd,i,b,y,b0,b2] [-927682907,64379716,1768586400,3725564532,201463908,55446394,400,2400782960,1727835536,179071968,154280408,42219928,1418381708,1941260348,1263436752,554463940,4],p [b7,x,z,b5,eV,h,e,A,c,b6,bd,i,da,b,y,bJ,b2] [-4638414535,9164830580,17147713435,1007319540,194062379,2000,9043696350,8639177680,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,4252428925,20],p [b7,x,z,b5,fJ,h,e,A,c,b6,bd,i,b,y,b0,bJ,b2] [-2783048721,5498898348,10815368804,604391724,27723197,1200,6479699296,5183506608,537215904,462841224,126659784,4255145124,5823781044,3790310256,1108927880,361324792,12],p [b7,x,z,b5,f2,h,e,A,c,b6,bd,i,da,b,y,bJ,b2] [-4638414535,9164830580,17147713435,1007319540,194062379,2000,9043696350,8639177680,895359840,771402040,211099640,7091908540,83169591,9706301740,6317183760,4252428925,20],p [b7,U,z,b5,fm,h,A,c,b6,bd,i,da,b,y,dQ,dG,b2] [-88129876165,104727813950,222229516500,19139071260,512070366,38000,329959527370,17011836960,14656638760,4010893160,30018448310,2194985234,184419733060,15298677490,174131781020,77720596640,380],p [b7,U,z,b5,fr,h,A,c,b6,bd,i,da,b,y,dQ,dG,b2] [-92768290700,99459375400,244706235600,20146390800,256035183,40000,353524564820,17907196800,15428040800,4221992800,42378795400,2472217204,194126034800,26884299800,183296611600,86392836580,400]]
@[reducible] def c22:List FQ.C:=[p [b7,U,eT,z,b5,h,e,A,j,c,b6,bd,bS,qn,b,qp,b2] [-844631023,160424027,277231970,5049332364,100731954,200,7255088642,149029801,2760320327,89535984,77140204,21109964,55446394,144313098,970630174,414230398,2],p [b7,dh,U,qq,z,bY,b5,h,e3,e,c,b6,bd,bS,b,dG,b2] [-613487062,144313098,1465189553,4785207392,6828171768,1968422946,402927816,800,531675488,2820098202,358143936,308560816,84439856,77472478,3882520696,113212381,8],p [b7,dh,U,x,z,b5,h,e3,e,A,q,c,b6,bd,qr,b,b2] [-595004543,110892788,1395093172,2609215632,3947350108,201463908,400,110892788,6410789972,998099092,263312840,179071968,154280408,42219928,154944956,1941260348,4],p [b7,dh,U,x,z,b5,e3,e,A,j,c,bR,bd,fa,gJ,b,b2] [-3724972214,549148011,8742707682,18986610346,24613770384,1208783448,549148011,44399693158,3757106430,1185609669,1074431808,2400,253319568,925682448,38736239,11647562088,24],p [el,U,B,x,b5,h,e,c,dm,ex,i,gJ,b,y,b0,dR,b2] [-2927227045,928361484,7251642618,1430570714,302195862,600,213967970,268607952,231420612,63329892,1531889442,55446394,2911890522,2630185464,7251738618,7251738618,6],p [el,x,z,b5,h,e,A,j,c,dm,ex,i,dS,b,y,b0,b2] [-927682907,1832966116,5943420292,201463908,400,5727566600,618907656,767316194,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,554463940,4],p [el,U,B,z,b5,g,h,e,q,c,dm,ex,dB,b,b0,w,b2] [-927682907,2836763416,724038236,1507708772,201463908,154944956,400,2529670392,2836763416,179071968,154280408,42219928,55446394,1941260348,1663391820,107593674,4],p [el,B,x,dC,z,b5,h,e,A,c,dm,ex,i,dU,b,y,b2] [-927682907,896075626,936890490,831695910,4280028472,201463908,400,3509710840,896139626,179071968,154280408,42219928,1418381708,55446394,1941260348,1263436752,4],p [el,U,B,b8,b5,f,g,h,q,c,dm,ex,gJ,d9,b,b0,b2] [-67800850555,118935460380,271935398175,6442097565,15109793100,132728768707,3099107844,30000,27294880197,13430397600,11571030600,3166494600,355073494,3625869309,145594526100,290069544720,300],p [el,U,B,z,b5,f,g,h,q,c,dm,ex,da,b,b0,w,b2] [-927682907,1727835536,2630079364,398780892,201463908,797113248,154944956,400,618907656,179071968,154280408,42219928,55446394,1941260348,3881247580,419408306,4],p [el,dh,U,x,eT,z,b5,h,e,A,j,c,dm,ex,bS,b,b2] [-904894455,72156549,825943897,1408392223,265837744,5806689580,201463908,400,8056184701,947468543,1445135153,179071968,154280408,42219928,38736239,1941260348,4],p [dh,U,B,z,b5,h,e3,e,A,c,hU,dm,gK,bS,b,bJ,b2] [72156549,1224700513,1408392223,2554405588,201463908,400,265837744,2083292205,548711927,179071968,42219928,154280408,904894455,38736239,1941260348,3252283992,4],p [U,B,eT,z,b5,g,h,e,A,j,c,hU,dm,gK,bC,b,b2] [1760057394,10489073808,1663391820,14503477236,604391724,464834868,1200,24029598228,96665574,10947064174,537215904,126659784,462841224,2228584781,110892788,5823781044,12],p [fL,hW,l,x,r,b8,bq,f,g,d,o,bR,bD,d7,b,dk,K] [10554982,38570102,4,1570451327,95345009,55031703,50365977,1496399045,38736239,100,27723197,935276347,709190858,44767992,485315083,654159151,1],p [fL,l,x,r,b8,bq,h4,g,d,o,bR,bP,i,bD,d7,b,K] [126659784,2616636652,888627384,1144140108,8150622560,604391724,191317927,285001024,1200,332678364,16456589372,462841224,179833844,11126926900,537215904,3207144392,12],p [b7,l,x,r,b8,bq,g,d,o,bR,dv,bP,i,bD,d7,b,K] [188661425,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,16456589372,126659784,462841224,179833844,11126926900,537215904,3207144392,12],p [b7,bF,l,x,r,b8,bq,g,d,o,dv,bP,em,i,bD,b,K] [188661425,-537215904,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,16456589372,179833844,11126926900,3207144392,12],p [b7,fd,l,x,r,b8,bq,g,d,o,dv,bP,de,i,bD,b,K] [188661425,-16277517404,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,179071968,179833844,11126926900,3207144392,12],p [b7,l,x,r,b8,bq,g,d,o,dv,bP,i,fM,gL,bD,b,K] [188661425,2616636652,888627384,1144140108,8150622560,604391724,285001024,1200,332678364,126659784,462841224,179833844,15919373468,537215904,11126926900,3207144392,12],p [fN,r,b8,f,d,N,o,bR,bP,qA,i,hX,d7,b,dw,h6,K] [1408525730,3479604128,5053747008,9106270958,800,402927816,221785576,1708476476,308560816,345598339,309889912,84439856,358143936,2574202370,5573319428,1308318326,8],p [bt,l,f,g,d,q,j,c,o,ew,es,bp,qN,j1,fQ,b,K] [3167240166,1119656901,1340802342,232417434,600,1780086750,572070054,268607952,166339182,2545847513,3017615937,188661425,302195862,231420612,63329892,1792233621,6],p [fg,bt,j6,l,r,bq,V,g,d,e,c,o,ey,dm,qV,bk,K] [-465896117,3167240166,7804370768,3549225644,572070054,302195862,637335122,232417434,600,4444004300,268607952,166339182,231420612,63329892,6722721954,4255145124,6],p [fg,bt,qW,j6,bq,f,g,d,j,c,o,ey,dm,b,F,bk,K] [70235049,527873361,654159163,709190854,50365977,1193952726,38736239,100,95345009,44767992,27723197,38570102,10554982,485315087,1720828055,709190854,1]]
@[reducible] def c23:List FQ.C:=[p [bc,d2,dr,x,r,D,b8,M,f,g,d,o,b1,bD,br,b,dk,O] [3,21028288,193290000,2047782239,4125981503,3,756617139,219955796,5507195585,167060520,1544,111597013,4146945364,3124374812,126989512,1742325488,2367757676,4],p [d2,dr,d3,l,D,M,f,g,d,b9,e,j,o,b1,f5,br,b,O] [315424320,2899350000,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,2910743961,1904842680,2555212008,60],p [d2,d3,l,D,M,f,g,d,b9,e,j,o,b1,bf,f5,br,b,O] [315424320,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,2899350000,5810093961,1904842680,2555212008,60],p [b3,d3,l,D,M,f,g,d,b9,e,j,o,b1,bE,bf,br,b,O] [6756366921,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,38918228772,315424320,2899350000,1904842680,2555212008,60],p [b3,bF,d3,l,D,M,f,g,d,b9,e,j,o,bE,bf,dd,b,O] [6756366921,-1904842680,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,38918228772,2555212008,60],p [b3,dJ,d3,l,D,M,f,g,d,b9,e,j,o,bE,bf,de,b,O] [6756366921,-38283281212,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,634947560,2555212008,60],p [b3,d3,l,D,M,f,g,d,b9,e,j,o,bE,bf,eH,eJ,b,O] [6756366921,35222646336,23579670312,15621874120,3299336940,25224125736,2505907800,23160,19600772216,5984842108,61889722500,1673955240,315424320,2899350000,37013386092,1904842680,2555212008,60],p [bc,er,r,D,b8,M,f,d,b1,bf,i,d1,fs,br,b,dw,dW,O] [111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,193290000,167060520,621843445,21028288,126989512,1742325488,2552244144,3706921832,4],p [bc,er,r,D,b8,M,f,d,b1,bw,bf,i,h7,br,b,dw,dW,O] [111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,21028288,193290000,167060520,558758581,126989512,1742325488,2552244144,3706921832,4],p [bc,er,r,D,b8,M,f,d,b1,bE,bf,i,dK,br,b,dw,dW,O] [111597016,125742616,4363321132,111597016,2455462736,219955796,5729378060,1544,450439884,21028288,193290000,167060520,558758581,126989512,1742325488,2552244144,3706921832,4],p [l,r,f,d,N,j,c,o,b1,e5,ft,i,bp,df,b,h9,bU,O] [1006693647,5660056046,4483018813,2316,329933694,528916204,190484268,167395524,8397691454,289935000,31542432,250590780,177185173,2935220528,1606794585,2935220528,4185380676,6],p [l,r,f,d,j,c,o,b1,dx,e6,fu,i,bp,df,b,hb,bU,O] [1006693647,5660056046,4483018813,2316,528916204,190484268,167395524,8397691454,289935000,329933694,31542432,250590780,177185173,2935220528,1606794585,2935220528,4185380676,6],p [b4,l,r,f,d,j,c,o,dx,e6,i,bp,ds,df,b,f6,bU,O] [3343190658,1006693647,5660056046,4483018813,2316,528916204,190484268,167395524,289935000,329933694,250590780,177185173,31542432,2935220528,1606794585,2935220528,4185380676,6],p [d0,t,l,r,D,gk,bX,V,g,d,N,e,c,o,b1,bf,hf,O] [4340242059,-10033497942,3784748294,19287067618,3124374824,14944843374,6909123118,12376018066,501181560,4632,659867388,44395785438,380968536,334791048,13380614568,579870000,63084864,12],p [fA,t,r,D,M,f,g,d,b9,q,c,o,b1,e5,bu,b,l3,O] [-335564549,-5492132464,4125981500,2804399384,219955796,8951545924,167060520,1544,2687733080,5288823328,126989512,111597016,8755471156,193290000,21028288,1742325488,7859890104,4],p [fA,t,l,b8,M,f,d,j,c,o,b1,f7,fB,e5,bu,b,bU,O] [2252122307,-11740882112,7859890104,3212344004,1099778980,8408041912,7720,20629907500,634947560,557985080,12337795364,835302600,11740882112,966450000,105141440,851737336,12409530116,20],p [hg,t,l,D,bX,f,V,g,d,N,e,j,c,o,b1,bN,bb,O] [6756366921,-35222646336,3978898096,15621874120,19600772216,8178565528,17045560208,2505907800,23160,3299336940,5984842108,81490494716,1904842680,1673955240,37013386092,2899350000,315424320,60],p [fC,t,l7,l,D,bX,M,V,d,e,c,o,b1,bL,dx,i,l8,O] [4379218169,-23085975900,48595067884,83383672,8370761352,14715214548,1979602164,13832883376,13896,5191726276,1142905608,1004373144,26112807852,189254592,1739610000,1503544680,51849048048,36],p [bA,b4,t,ba,eb,d,N,c,bB,bw,bs,hm,ec,b,F,fE,bk,O] [-5612074881,30398734180,32220618816,10182221192,30259334924,4632,659867388,380968536,579870000,63084864,334791048,837982632,24234120932,5226976464,20791142652,5029883016,7701179256,12],p [bA,b4,eb,ed,f,d,N,b9,c,bB,bw,bs,hm,ec,b,F,bk,O] [814359941,2228793772,5576401084,9063578600,10182221192,1544,219955796,557985080,126989512,193290000,21028288,111597016,279327544,4683966580,1742325488,6930380884,2567059752,4],p [bA,b4,t,ba,eb,d,N,c,bB,bw,bs,hq,ec,bz,F,bk,lh,O] [-19007260527,95424542036,115106674200,35368796920,48119582452,4632,659867388,380968536,579870000,63084864,1800056688,6699045192,56747024860,5226976464,20791142652,4770647976,1465265640,12],p [bA,b4,t,ba,ef,eb,d,N,c,bB,bw,bs,hq,ec,b,F,bk,O] [-1451534709,9015159612,9063578600,2835197840,1676627672,9527569084,1544,219955796,126989512,193290000,21028288,111597016,279327544,7519164420,3418953160,6930380884,2567059752,4],p [bA,b4,t,ba,bc,hr,eb,d,N,c,bB,bw,hs,ec,bz,F,bk,O] [-4820137629,42665954332,32110158888,10403376848,900028344,104344800,74756555420,13896,1979602164,1142905608,1739610000,189254592,1503544680,48437238692,15680929392,62373427956,25112284056,36],p [bA,b4,t,ba,ef,hr,eb,d,N,c,bB,bw,hs,ec,b,F,bk,O] [-1006693647,11421896596,7103272920,2367757640,7373420352,334791048,24118826612,4632,659867388,380968536,579870000,63084864,501181560,14745702140,12600396816,20791142652,8370761352,12]]
@[reducible] def c24:List FQ.C:=[p [bA,b4,t,ba,bc,lm,eb,ln,d,N,c,bB,bw,ec,b,F,bk,O] [-4324827,10088077268,4432961832,1366056928,334791048,501181560,22782334852,6687803664,4632,659867388,380968536,579870000,63084864,14078792476,5226976464,20791142652,9373124472,12],p [bA,b4,t,bc,ed,r,d,N,c,bB,bw,dg,bs,b,lv,bk,hu,O] [1008139848247,7955156428100,1837789253496,666339187636,20097265489896,7034336597260,1567160,223255132940,128894354680,196189350000,21343712320,504338060632,234290013172,1768460370320,767593624888,828340314640,787358229568,4060],p [bA,b4,t,bc,r,d,N,e,c,bB,bw,dN,dg,bs,b,fE,bk,O] [-27231530413,104242043264,1114630144,279327544,97710001068,6176,879823184,69988477532,507958048,773160000,84113152,33542640980,23274401972,167060520,6969301952,94640047716,10826894096,16],p [bA,b4,t,bc,ed,r,d,N,c,bB,bw,dN,bs,b,bk,w,hu,O] [46246641429,219122280656,40468533396,27521343096,591954841036,429683614808,95728,13637259352,7873349744,11983980000,1303753856,112774172296,2589438060,108024180256,167816858488,20630056116,23191766164,248],p [bA,b4,t,lw,r,d,N,e,c,bB,bw,dN,dg,bs,b,fE,bk,O] [-33027576951,121560350992,835302600,279327544,111397050724,6176,879823184,83675527188,507958048,773160000,84113152,38570536772,27743642676,167060520,6969301952,120058854220,10826894096,16],p [bA,b4,t,bc,ed,r,f,d,N,c,bB,bw,dN,bs,b,lz,bk,O] [496356441,2868744652,319975440,59502410,5887487480,6930380884,12411911686,1544,219955796,126989512,193290000,21028288,2484423944,52094606,1742325488,41317904,2603428764,4],p [bA,b4,t,bc,hz,r,d,N,e,c,bB,bw,dg,bs,b,fE,bU,O] [-19883145007,89277782936,1671945216,418991316,33542640980,62708399152,9264,1319734776,21126113848,761937072,1159740000,126169728,18140282468,250590780,10453952928,58103469124,16240341144,24],p [bA,b4,t,bc,hz,ed,b8,f,d,N,c,f8,bB,bw,bs,lM,b,O] [465368013,2786108844,278657536,69831886,6971698788,5432990536,6930380884,4665502198,1544,219955796,126989512,4223657360,193290000,21028288,41765130,4404639036,1742325488,4],p [bA,b4,t,bc,ed,b8,f,d,N,j,c,f8,bB,bw,lN,bs,b,O] [465368013,2786108844,278657536,69831886,5432990536,6930380884,4665502198,1544,219955796,6971698788,126989512,4223657360,193290000,21028288,2567059752,41765130,1742325488,4],p [bA,b4,t,eb,dF,d,N,c,bB,bw,i,dY,d4,ec,b,y,F,O] [-893549629,7386476812,2578841520,9857426796,779842896,1544,219955796,126989512,193290000,21028288,1562187412,1241013544,55798508,5828165692,1742325488,1395126892,5689367340,4],p [bA,b4,t,f,d,N,j,c,bB,bw,dN,i,d4,b,y,lS,F,O] [-893549629,11428189692,4599697960,2482027088,1544,219955796,14217811924,126989512,193290000,21028288,10091830424,1562187412,55798508,1742325488,1395126892,4041712880,6930380884,4],p [bA,b4,t,dF,f,d,N,j,c,bB,bw,dN,i,lT,b,y,F,O] [-893549629,7386476812,2578841520,2020856440,2482027088,1544,219955796,6134386164,126989512,193290000,21028288,4029261104,1562187412,55798508,1742325488,1395126892,6930380884,4],p [bA,b4,t,dF,f,d,N,c,bB,bw,dN,i,hC,lU,b,y,F,O] [-893549629,7386476812,2578841520,4065651828,6571617864,1544,219955796,126989512,193290000,21028288,4029261104,1562187412,928825228,55798508,1742325488,1395126892,8975176272,4],p [bA,b4,fH,dP,t,r,f,g,d,N,c,bB,bw,dN,d4,b,bk,O] [-893549629,11428189692,4041712880,-7287431040,4599697960,14217811924,16699839012,167060520,1544,219955796,126989512,193290000,21028288,10091830424,55798508,1742325488,3124374824,4],p [bA,t,ed,f,d,N,c,b1,dy,bB,bw,i,hC,dz,b,y,F,O] [1121080923,-1450419584,8058522208,6571617864,1544,219955796,126989512,672045396,36390724,193290000,21028288,1562187412,892434504,55798508,1742325488,1395126892,8975176272,4],p [bA,b4,t,ba,r,d,N,e,j,c,bB,bw,i,dt,du,b,y,O] [-4354604127,23028669508,33215949792,12522402848,30121127280,4632,659867388,9329984628,14196075980,380968536,579870000,63084864,4686562236,6025213992,334791048,5226976464,4185380676,12],p [b4,t,ba,bc,r,D,M,f,d,j,c,bf,eh,dK,bs,b,bn,O] [14090188100,14847212008,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,380968536,579870000,63084864,2678638863,125295390,5226976464,2287732208,12],p [b4,t,r,M,dF,d,e,j,c,bf,eh,i,dK,d4,b,y,bn,O] [14100908228,3707263456,612440944,659867388,2033308216,4632,12055387124,9732195340,380968536,579870000,63084864,4686562236,2680648887,167395524,5226976464,4185380676,8058522208,12],p [b4,ba,r,M,f,d,c,dy,bf,eh,i,dg,dK,dz,b,y,bn,O] [14100908228,557985080,5603364448,659867388,4564292264,4632,380968536,1819992596,579870000,63084864,4686562236,2411616808,2680648887,167395524,5226976464,4185380676,5088920320,12],p [b4,t,ba,r,M,d,e,j,c,bf,eh,i,dK,dt,du,b,y,O] [23028669508,33215949792,12522402848,30121127280,659867388,4632,9329984628,14196075980,380968536,579870000,63084864,4686562236,4354604127,6025213992,334791048,5226976464,4185380676,12],p [b4,t,ba,bc,r,D,M,f,d,j,c,bE,bf,e0,bs,b,bn,O] [14090188100,14847212008,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,380968536,63084864,579870000,2678638863,125295390,5226976464,2287732208,12],p [b4,t,r,M,dF,d,e,j,c,bE,bf,i,e0,d4,b,y,bn,O] [14100908228,3707263456,612440944,659867388,2033308216,4632,12055387124,9732195340,380968536,63084864,579870000,4686562236,2680648887,167395524,5226976464,4185380676,8058522208,12],p [b4,ba,r,M,f,d,c,dy,bE,bf,i,dg,e0,dz,b,y,bn,O] [14100908228,557985080,5603364448,659867388,4564292264,4632,380968536,1819992596,63084864,579870000,4686562236,2411616808,2680648887,167395524,5226976464,4185380676,5088920320,12],p [b4,t,ba,r,M,d,e,j,c,bE,bf,i,e0,dt,du,b,y,O] [23028669508,33215949792,12522402848,30121127280,659867388,4632,9329984628,14196075980,380968536,63084864,579870000,4686562236,4354604127,6025213992,334791048,5226976464,4185380676,12]]
@[reducible] def c25:List FQ.C:=[p [dl,t,bF,l,D,bX,M,f,V,g,d,e,j,o,bN,bb,hF,O] [-38918228772,-35222646336,-1904842680,3978898096,15621874120,19600772216,3299336940,8178565528,17045560208,2505907800,23160,5984842108,81490494716,1673955240,2899350000,315424320,6756366921,60],p [hG,dl,t,bF,l,D,bX,f,V,g,d,N,e,j,o,bN,bb,O] [6756366921,-38918228772,-35222646336,-1904842680,3978898096,15621874120,19600772216,8178565528,17045560208,2505907800,23160,3299336940,5984842108,81490494716,1673955240,2899350000,315424320,60],p [dl,t,bF,ba,bc,r,D,M,f,d,j,bN,bb,e1,bs,b,bn,O] [13709219564,14847212008,-380968536,5572654308,209495658,8933490296,2706723524,659867388,3924301758,4632,9853081120,579870000,63084864,2678638863,125295390,5226976464,2287732208,12],p [dl,t,bF,r,M,dF,d,e,j,bN,bb,e1,i,d4,b,y,bn,O] [13719939692,3707263456,-380968536,612440944,659867388,2033308216,4632,12055387124,9732195340,579870000,63084864,2680648887,4686562236,167395524,5226976464,4185380676,8058522208,12],p [dl,bF,ba,r,M,f,d,dy,bN,bb,e1,i,dg,dz,b,y,bn,O] [13719939692,-380968536,557985080,5603364448,659867388,4564292264,4632,1819992596,579870000,63084864,2680648887,4686562236,2411616808,167395524,5226976464,4185380676,5088920320,12],p [dl,t,bF,ba,r,M,d,e,j,bN,bb,e1,i,dt,du,b,y,O] [22647700972,33215949792,-380968536,12522402848,30121127280,659867388,4632,9329984628,14196075980,579870000,63084864,4354604127,4686562236,6025213992,334791048,5226976464,4185380676,12],p [dJ,t,l,D,bX,M,f,V,g,d,e,j,o,bN,bb,de,hH,O] [-38283281212,-35222646336,3978898096,15621874120,19600772216,3299336940,8178565528,17045560208,2505907800,23160,5984842108,81490494716,1673955240,2899350000,315424320,634947560,6756366921,60],p [hJ,dJ,t,ba,l,D,bX,f,g,d,N,j,o,bN,bb,de,bn,O] [11078162655,-69880290800,-76477297620,17825837642,15507805596,74984995776,54969814770,117484898268,12028357440,111168,15836817312,369866320412,8034985152,13916880000,1514036736,3047748288,35522986602,288],p [dJ,t,ba,bc,r,D,M,g,d,b9,j,bN,bb,hK,de,b,bn,O] [59431907052,64590972520,28694213508,2343537336,70649830988,21870623768,4619071716,3508270920,32424,1964581572,47033531356,4059090000,441594048,11733930201,888926584,36588835248,13254385952,84],p [t,ba,l,D,bX,M,f,g,d,j,o,bN,bb,eH,eJ,b,bn,O] [-2680387250,2100939951,1292317133,6248749648,2734457455,1319734776,9790408189,1002363120,9264,29591286406,669582096,1159740000,126169728,391771672,761937072,3692720885,4806609326,24],p [bc,d2,dr,x,D,M,d,b1,f9,i,ej,bD,br,eS,b,y,w,W] [112018572,105559540,72350704,6846538044,112018572,224266016,400,7141157724,30053465,1471735732,3580013716,4649295936,123745996,1817843044,1623241248,1305929964,7221058504,4],p [b4,bc,d2,dr,ek,x,D,b8,M,d,q,c,qc,ej,b,y,w,W] [4562360288,133876749,211119080,144701408,30053465,6979082206,133876749,6804154277,448532032,800,286088584,247491992,4220339464,7881310592,3246482496,389671624,6676251851,8],p [dl,bF,bc,d2,dr,ek,x,D,b8,M,d,i,ej,bD,b,y,w,W] [-4125810632,-247491992,133876749,211119080,144701408,30053465,11199421670,133876749,2583814813,448532032,800,1967125440,7881310592,4220339464,3246482496,2356797064,10896591315,8],p [dJ,bc,d2,dr,ek,x,D,b8,M,d,de,i,ej,bD,b,y,w,W] [-12129939904,401630247,633357240,434104224,90160395,33598265010,401630247,7751444439,1345596096,2400,247491992,5901376320,23643931776,12661018392,9739447488,7070391192,32689773945,24],p [bc,d2,dr,ek,x,D,b8,M,d,i,eH,eJ,ej,bD,b,y,w,W] [133876749,211119080,144701408,30053465,11199421670,133876749,2583814813,448532032,800,1967125440,3878318640,247491992,7881310592,4220339464,3246482496,2356797064,10896591315,8],p [bc,d2,dr,qd,x,M,d,b9,o,b1,ej,bD,br,b,F,dk,w,W] [864133913,950035860,651156336,82902884,42957074195,2018394144,3600,1278648333,61130351,29385395244,6779181884,24401151288,1113713964,14609171232,19669935349,28686715780,48358457955,36],p [d2,dr,d3,l,D,M,f,g,d,b9,e,o,b1,f5,br,b,w,W] [395848275,271315140,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,277841769,464047485,273823017,20682127620,15],p [d2,d3,l,D,M,f,g,d,b9,e,o,b1,bf,f5,br,b,w,W] [395848275,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,271315140,549156909,464047485,273823017,20682127620,15],p [b3,d3,l,D,M,f,g,d,b9,e,o,b1,bE,bf,br,b,w,W] [1736701734,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,10021180533,395848275,271315140,464047485,273823017,20682127620,15],p [b3,bF,d3,l,D,M,f,g,d,b9,e,o,bE,bf,dd,b,w,W] [1736701734,-464047485,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,10021180533,273823017,20682127620,15],p [b3,dJ,d3,l,D,M,f,g,d,b9,e,o,bE,bf,de,b,w,W] [1736701734,-9866498038,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,154682495,273823017,20682127620,15],p [b3,d3,l,D,M,f,g,d,b9,e,o,bE,bf,eH,eJ,b,w,W] [1736701734,9055779294,5813331663,4099408975,840997560,6580889199,621771630,1500,4956370319,1258148317,420069645,395848275,271315140,9557133048,464047485,273823017,20682127620,15],p [bc,er,r,D,b8,M,V,g,d,bf,d1,fs,br,b,dw,w,dW,W] [56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,36175352,426353095,52779770,61872998,3454539718,1078717074,4316131648,1790006858,2],p [bc,er,x,D,b8,M,f,g,d,bw,bf,h7,br,b,dw,w,dW,W] [56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,52779770,36175352,268013785,61872998,811620624,1078717074,2364598358,1790006858,2]]
@[reducible] def c26:List FQ.C:=[p [bc,er,x,D,b8,M,V,g,d,bE,bf,dK,br,b,dw,w,dW,W] [56009286,337009372,1951533290,56009286,1471735732,112133008,2642919094,82902884,200,52779770,36175352,268013785,61872998,3454539718,1078717074,2364598358,1790006858,2],p [l,r,b8,f,d,N,c,o,b1,e5,ft,i,bp,df,b,h9,w,W] [467985639,772189877,2210936733,186249784,300,168199512,92809497,84013929,4326301088,54263028,79169655,124354326,90962074,1509296549,749445297,1509296549,4908615401,3],p [l,r,b8,f,d,c,o,b1,dx,e6,fu,i,bp,df,b,hb,w,W] [467985639,772189877,2210936733,186249784,300,92809497,84013929,4326301088,54263028,168199512,79169655,124354326,90962074,1509296549,749445297,1509296549,4908615401,3],p [b4,l,r,b8,f,d,c,o,dx,e6,i,bp,ds,df,b,f6,w,W] [1710885108,467985639,772189877,2210936733,186249784,300,92809497,84013929,54263028,168199512,124354326,90962074,79169655,1509296549,749445297,1509296549,4908615401,3],p [b4,eu,x,bY,d,c,o,f8,fB,et,dX,ds,bs,b,F,dk,w,W] [1140590072,908428994,164179578,1225249170,200,61872998,35283565,2154181476,103628605,112133008,36175352,52779770,20725721,811620624,3315098730,2361438686,1428739241,2],p [b4,dP,l,x,g,d,c,o,bp,et,dX,ds,df,b,f6,bk,w,W] [1710885108,2397186517,467985639,585940093,124354326,300,92809497,84013929,90962074,168199512,54263028,79169655,1509296549,749445297,1509296549,2459645385,4136425524,3],p [d0,t,l,D,gk,bX,V,d,N,e,c,o,b1,bf,hf,i,w,W] [909382641,-4324952169,305397063,1719617459,494609159,2605334710,2675394299,700,392465528,1185070473,216555493,196032501,4657839086,126613732,184729195,290160094,7046324846,7],p [fA,t,l,D,bX,M,f,V,d,e,c,o,b1,e5,bu,i,w,W] [578900578,-3018593098,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,154682495,140023215,3185711016,90438380,131949425,207257210,5103747627,5],p [hg,t,l,D,bX,f,V,d,N,e,c,o,b1,bN,bb,i,w,W] [578900578,-3018593098,147482308,1228298185,1790294913,494609159,1699020574,500,280332520,281211299,154682495,140023215,3185711016,90438380,131949425,207257210,5103747627,5],p [fC,t,l,D,bX,M,f,V,d,e,c,o,b1,bL,dx,i,w,W] [578900578,-3018593098,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,154682495,140023215,3185711016,131949425,90438380,207257210,5103747627,5],p [bA,b4,t,ba,bc,x,D,b8,d,N,c,bB,bw,bs,b,w,bn,W] [-3904375977,20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1800,1009197072,556856982,325578168,475017930,186531489,7304585616,15998176871,4821060040,18],p [bA,b4,t,x,d,N,e,c,bB,bw,i,dY,d4,b,y,w,bn,W] [-1308124929,6858776768,1718503276,2119668156,600,336399024,9029701922,185618994,108526056,158339310,2459645385,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6],p [bA,b4,t,ba,r,d,N,c,bB,bw,i,dg,dz,b,y,w,bn,W] [-1308124929,6858776768,1190522046,676887112,2119668156,600,336399024,185618994,108526056,158339310,2459645385,940877727,84013929,2434861872,2210936733,11194433798,2499611337,6],p [bA,b4,t,ba,r,d,N,e,c,bB,bw,i,dt,du,b,y,w,W] [-2148264219,11339519648,16674369948,6357747616,15318806856,600,336399024,4880971932,185618994,108526056,158339310,2459645385,3239012190,168027858,2434861872,2210936733,7273783778,6],p [b4,t,ba,bc,x,D,b8,M,d,c,bf,eh,dK,bs,b,w,bn,W] [20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1009197072,1800,556856982,325578168,475017930,3904375977,186531489,7304585616,15998176871,4821060040,18],p [b4,t,x,M,d,e,c,bf,eh,i,dK,dY,d4,b,y,w,bn,W] [6858776768,1718503276,2119668156,336399024,600,9029701922,185618994,108526056,158339310,2459645385,1308124929,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6],p [b4,t,ba,r,M,d,c,bf,eh,i,dg,dK,dz,b,y,w,bn,W] [6858776768,1190522046,676887112,2119668156,336399024,600,185618994,108526056,158339310,2459645385,940877727,1308124929,84013929,2434861872,2210936733,11194433798,2499611337,6],p [b4,t,ba,r,M,d,e,c,bf,eh,i,dK,dt,du,b,y,w,W] [11339519648,16674369948,6357747616,15318806856,336399024,600,4880971932,185618994,108526056,158339310,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,7273783778,6],p [b4,t,ba,bc,x,D,b8,M,d,c,bE,bf,e0,bs,b,w,bn,W] [20469669984,20242513154,7570166743,317552085,6573100402,3718196605,1737967605,1009197072,1800,556856982,475017930,325578168,3904375977,186531489,7304585616,15998176871,4821060040,18],p [b4,t,x,M,d,e,c,bE,bf,i,e0,dY,d4,b,y,w,bn,W] [6858776768,1718503276,2119668156,336399024,600,9029701922,185618994,158339310,108526056,2459645385,1308124929,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6],p [b4,t,ba,r,M,d,c,bE,bf,i,dg,e0,dz,b,y,w,bn,W] [6858776768,1190522046,676887112,2119668156,336399024,600,185618994,158339310,108526056,2459645385,940877727,1308124929,84013929,2434861872,2210936733,11194433798,2499611337,6],p [b4,t,ba,r,M,d,e,c,bE,bf,i,e0,dt,du,b,y,w,W] [11339519648,16674369948,6357747616,15318806856,336399024,600,4880971932,185618994,158339310,108526056,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,7273783778,6],p [b4,t,ba,x,r,M,d,e,c,bE,bf,i,e0,dt,du,b,y,W] [11339519648,16674369948,6357747616,7273783778,8045023078,336399024,600,4880971932,185618994,158339310,108526056,2459645385,2148264219,3239012190,168027858,2434861872,2210936733,6],p [dl,t,bF,l,D,bX,M,f,V,d,e,o,bN,bb,i,hF,w,W] [-3340393511,-3018593098,-154682495,147482308,1228298185,1790294913,280332520,494609159,1699020574,500,281211299,140023215,90438380,131949425,207257210,578900578,5103747627,5]]
@[reducible] def c27:List FQ.C:=[p [hG,dl,t,bF,l,D,bX,f,V,d,N,e,o,bN,bb,i,w,W] [578900578,-3340393511,-3018593098,-154682495,147482308,1228298185,1790294913,494609159,1699020574,500,280332520,281211299,140023215,90438380,131949425,207257210,5103747627,5],p [dl,t,bF,ba,bc,D,M,d,b9,bN,bb,e1,bs,qg,b,F,w,W] [29741058250,36120349098,-556856982,13052023403,87202587,4143952808,1009197072,1800,1063375825,325578168,475017930,5747171961,416880987,921397992,7304585616,27169551964,9594922219,18],p [dl,t,bF,ba,bc,x,D,M,d,e,bN,bb,e1,qh,b,w,bn,W] [3984712046,3734701164,-185618994,1680210376,168027858,4601793126,1473957822,336399024,600,2179193664,108526056,158339310,804041355,248708652,2434861872,6424612814,1635319410,6],p [dl,t,bF,x,M,d,e,bN,bb,e1,i,dY,d4,b,y,w,bn,W] [6673157774,1718503276,-185618994,2119668156,336399024,600,9029701922,108526056,158339310,1308124929,2459645385,878363986,84013929,2434861872,2210936733,6516123076,4117376176,6],p [dl,t,bF,ba,M,d,b9,dy,bN,bb,e1,i,dz,b,y,F,w,W] [13346315548,16789044036,-371237988,6676018742,672798048,1200,1558733610,2899034961,217052112,316678620,2616249858,4919290770,168027858,4869723744,4421873466,27135261969,25287902557,12],p [dl,t,bF,ba,r,M,d,e,bN,bb,e1,i,dt,du,b,y,w,W] [11153900654,16674369948,-185618994,6357747616,15318806856,336399024,600,4880971932,108526056,158339310,2148264219,2459645385,3239012190,168027858,2434861872,2210936733,7273783778,6],p [dJ,t,l,D,bX,M,f,V,d,e,o,bN,bb,de,i,hH,w,W] [-9866498038,-9055779294,442446924,3684894555,5370884739,840997560,1483827477,5097061722,1500,843633897,420069645,271315140,395848275,154682495,621771630,1736701734,15311242881,15],p [hJ,dJ,t,ba,l,D,bX,f,V,d,N,o,bN,bb,de,i,w,W] [2609995995,-14886520704,-13476886194,281211299,539188299,5895831288,8424688803,2711577522,7649118417,2400,1345596096,672111432,434104224,633357240,247491992,994834608,24385504090,24],p [dJ,t,ba,bc,x,D,M,g,d,b9,bN,bb,hK,de,b,w,bn,W] [28326095308,30832907012,14106472064,1176195006,34557551314,11478345130,2354793168,1740960564,4200,1184359056,759682392,1108375170,5628289485,433110986,17044033104,42627290266,6757237006,42],p [t,ba,l,D,bX,M,f,d,o,bN,bb,i,eH,eJ,b,w,bn,W] [-3036902214,2021208629,539188299,5895831288,3204696813,1345596096,10360695939,2400,672111432,434104224,633357240,994834608,471558080,742475976,2790865563,27865498750,5219991990,24],p [fL,hW,d3,l,r,D,bq,f,g,d,b9,e,o,bR,f5,d7,b,K] [126659784,462841224,6676156140,4842022032,1144140108,2836763416,604391724,5787528756,464834868,1200,3839392724,2699054992,332678364,7555047852,458533539,537215904,981759012,12],p [fL,d3,l,D,bq,f,g,d,b9,e,j,o,bR,bP,f5,d7,b,K] [126659784,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,7555047852,462841224,921374763,537215904,981759012,12],p [b7,d3,l,D,bq,f,g,d,b9,e,j,o,bR,dv,bP,d7,b,K] [1301354115,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,7555047852,126659784,462841224,537215904,981759012,12],p [b7,bF,d3,l,D,bq,f,g,d,b9,e,j,o,dv,bP,em,b,K] [1301354115,-537215904,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,7555047852,981759012,12],p [b7,fd,d3,l,D,bq,f,g,d,b9,e,j,o,dv,bP,de,b,K] [1301354115,-7375975884,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,179071968,981759012,12],p [b7,d3,l,D,bq,f,g,d,b9,e,j,o,dv,bP,fM,gL,b,K] [1301354115,6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,126659784,462841224,7017831948,537215904,981759012,12],p [bc,fN,x,r,D,b8,bq,f,g,d,bP,gK,hX,d7,b,dw,dW,K] [110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,154280408,721664327,42219928,179071968,1941260348,1932421476,3947350108,4],p [bc,fN,x,r,D,b8,bq,f,g,d,bH,bP,qD,d7,b,dw,dW,K] [110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,42219928,154280408,595004543,179071968,1941260348,1932421476,3947350108,4],p [bc,fN,x,r,D,b8,bq,f,g,d,dv,bP,fe,d7,b,dw,dW,K] [110892788,460770788,3315290768,953043612,110892788,2504085052,201463908,5606468856,154944956,400,42219928,154280408,595004543,179071968,1941260348,1932421476,3947350108,4],p [l,x,r,b8,g,d,N,c,o,bR,ey,hY,i,bp,df,b,qF,K] [2239313802,1265950234,1144140108,7773299710,96339599,1200,604391724,537215904,332678364,15919373468,462841224,126659784,368495269,377322850,5563463450,3584467242,5563463450,12],p [l,x,r,b8,g,d,c,o,bR,eW,fP,hZ,i,bp,df,b,qJ,K] [2239313802,1265950234,1144140108,7773299710,96339599,1200,537215904,332678364,15919373468,462841224,604391724,126659784,368495269,377322850,5563463450,3584467242,5563463450,12],p [bt,l,x,r,b8,g,d,c,o,eW,fP,i,bp,fQ,df,b,j0,K] [6334480332,2239313802,1265950234,1144140108,7773299710,96339599,1200,537215904,332678364,462841224,604391724,368495269,377322850,126659784,5563463450,3584467242,5563463450,12],p [el,t,l,r,D,gk,V,g,d,N,b9,e,c,o,bR,bP,qT,K] [2429568743,-7804370768,7098451288,1144140108,2836763416,5641073140,1274670244,464834868,1200,604391724,4967607352,11724772016,537215904,332678364,9274261204,462841224,126659784,12],p [fg,t,l,r,D,bq,V,g,d,b9,e,c,o,bR,ey,dm,qU,K] [2429568743,-13445443908,7098451288,1144140108,2836763416,604391724,1274670244,464834868,1200,10608680492,11724772016,537215904,332678364,20556407484,462841224,126659784,11282146280,12]]
@[reducible] def c28:List FQ.C:=[p [fg,t,l,bq,f,d,j,c,o,f7,fB,bR,ey,dm,b,F,bU,K] [433784705,-2225385380,1614007344,201463908,1547796216,400,381380036,179071968,110892788,154944956,2225385380,2339277316,154280408,42219928,327253004,427282844,2836763416,4],p [fg,fH,dP,t,l,r,bq,f,g,d,c,o,bR,ey,dm,b,bk,K] [433784705,-2225385380,45902808,-2225385380,1614007344,381380036,201463908,1929176252,154944956,400,179071968,110892788,2339277316,154280408,42219928,327253004,2836763416,4],p [qX,t,l,D,f,g,d,N,b9,e,j,c,o,bR,dA,b6,b,K] [1301354115,-6676156140,4842022032,2836763416,4643388648,464834868,1200,604391724,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,126659784,981759012,12],p [j7,bt,t,l,r,D,bq,f,d,j,c,o,fa,eW,gP,i,b,K] [203269003,426911108,-842291168,1152975940,1429117292,842291168,201463908,3898976316,400,1257419764,179071968,110892788,42219928,154280408,2305157020,154944956,788284408,4],p [bT,bt,t,dp,f,d,N,c,bM,bH,bs,gR,bZ,b,r3,F,bk,K] [-1482146847,20651901308,9270203932,20095159496,10098664728,400,201463908,179071968,154280408,42219928,110892788,288626196,935843976,1941260348,8715739992,6883312220,2305087928,4],p [bT,bt,t,ba,r4,dp,d,N,c,bM,bH,bs,gR,bZ,b,F,bk,K] [-1482146847,7187015004,9270203932,3366221576,1382924736,3264051616,400,201463908,179071968,154280408,42219928,110892788,288626196,4302065552,1941260348,6883312220,2305087928,4],p [bT,bt,t,bc,dp,dj,r8,d,N,c,bM,bH,bZ,bz,F,bk,r9,K] [13746949515,78890439268,6717071252,6717071252,93045375760,155003519984,4803293636,12400,6245381148,5551231008,4782692648,1308817768,18539852368,60179070788,213382678820,87939665896,3279394824,124],p [bT,bt,t,bc,ef,dp,dj,d,N,c,bM,bH,bs,bZ,b,F,bk,K] [480318504,2643168932,265837744,72156549,4398297357,2952305708,5540851836,400,201463908,179071968,154280408,42219928,38736239,647217780,6339557705,6883312220,2449401026,4],p [bT,t,bc,D,f,d,N,b9,c,bR,bM,bH,jb,bZ,b,F,ra,K] [-595004543,-6832815196,110892788,842291168,1338134476,400,201463908,6101416816,179071968,11554136948,154280408,42219928,154944956,492272824,1941260348,6041021052,10780165304,4],p [bt,t,ba,dj,fV,d,N,c,bM,bH,bs,bZ,bz,jc,F,bk,w,K] [8435278531,9445791762,3009981269,4446440541,6939579354,300,151097931,134303976,115710306,31664946,83169591,5643702702,1455945261,216469647,5162484165,1295876652,1931838451,3],p [bT,bt,t,ef,dj,fV,r,d,N,c,bM,bH,bs,b,jc,F,bk,K] [1128747035,3220421324,554463940,11034508704,10443575528,1727835536,935843976,400,201463908,179071968,154280408,42219928,110892788,12975769052,288626196,5947468244,1727835536,4],p [bt,t,ba,jd,dj,fV,rb,d,N,c,bM,bH,bZ,bz,F,bk,w,K] [4942155709,5037803439,1679267813,83169591,1119656901,4194982851,116208717,300,151097931,134303976,115710306,31664946,2067410289,1455945261,5162484165,2127572562,102107449,3],p [bT,bt,t,ef,jd,dj,fV,r,d,N,c,bM,bH,bs,b,F,bk,K] [4154205395,9995423336,774724780,28840846428,288626196,28786123292,9797604104,2300244924,1600,805855632,716287872,617121632,168879712,154944956,36605887820,25233003956,9797604104,16],p [bT,bt,t,bc,dT,r,d,N,c,bM,bH,bs,b,re,F,bk,je,K] [272979474831,1004496142580,287931486724,100960185224,3698423594320,365351634032,81200,40897173324,36351609504,31318922824,8570645384,37394260300,394075850644,118123215132,1031960746628,201920370448,115843209560,812],p [bT,bt,t,bc,r,d,N,e,c,bM,bH,e2,dg,bs,b,fW,bk,K] [-32910467293,138755000496,2126701952,577252392,111825682444,3200,1611711264,56759184684,1432575744,1234243264,337759424,47843115684,29402412260,309889912,15530082784,102685246612,19595208208,32],p [bT,bt,t,bc,dT,r,d,N,c,bM,bH,e2,bs,b,F,bk,je,K] [83532577707,397130447816,63429643492,38638450532,1032655569868,348492718364,51200,25787380224,22921211904,19747892224,5404150784,236246430264,4958238592,248481324544,532571245796,313523331328,29402412260,512],p [bT,bt,t,rf,r,d,N,e,c,bM,bH,e2,dg,bs,b,fW,bk,K] [-44888454427,174544648800,1549449560,577252392,140111049652,3200,1611711264,85044551892,1432575744,1234243264,337759424,58233658740,38638450532,309889912,15530082784,155215214284,19595208208,32],p [bT,bt,t,bc,dT,f,d,N,j,c,bM,bH,e2,bs,b,F,bk,K] [480318504,2643168932,265837744,72156549,5540851836,4398297357,400,201463908,2952305708,179071968,154280408,42219928,2305087928,38736239,1941260348,6883312220,2449401026,4],p [bT,bt,t,bc,ez,r,d,N,c,bM,bH,dg,bs,b,F,fW,bU,K] [-6487917879,37482089792,1063350976,288626196,15947705228,16043578152,1600,805855632,716287872,617121632,168879712,6727353516,154944956,7765041392,11489670728,11473360236,9797604104,16],p [bT,bt,t,bc,dT,f,d,N,j,c,fB,bM,bH,bs,b,F,bU,K] [768454495,338081004,-886706220,72156549,6693395800,4398297357,400,201463908,647217780,179071968,1152543964,154280408,42219928,38736239,1941260348,6883312220,2449401026,4],p [bT,bt,t,rs,dp,d,N,c,bM,bH,i,dY,bZ,b,y,F,fW,K] [-456506265,3443652174,1193952726,55446394,5190929904,200,100731954,89535984,77140204,21109964,709190854,1193952726,2578595470,970630174,631718376,2247703384,1079587126,2],p [bT,bt,dT,d,N,b9,c,bM,bH,i,d4,bZ,b,y,F,w,rt,K] [491645343,3695113527,12538798981,700,352561839,1989921210,313375944,269990714,73884874,2482167989,198992121,2995348862,3397205609,2211014316,12045796385,2327933799,203921863,7],p [bT,bt,t,dF,f,d,N,j,c,bM,bH,e2,i,d4,b,y,F,K] [-927682907,7500449796,2694478176,2140014236,2447062356,400,201463908,2109215572,179071968,154280408,42219928,3867849772,1418381708,55446394,1941260348,1263436752,6883312220,4],p [bT,bt,t,jg,dp,d,N,c,bM,bH,i,dY,d4,bZ,b,y,F,K] [-12115877036,112096019878,37044568943,916483058,142070610815,7200,3626350344,3223295424,2777047344,759958704,25530870744,31646633313,539793563,70158107274,34942686264,22741861536,92252986647,72]]
@[reducible] def c29:List FQ.C:=[p [bT,bt,t,jg,dF,f,d,N,j,c,bM,bH,e2,i,b,y,F,K] [-373218967,4728130096,1308318326,110892788,1308318326,4775810904,400,201463908,3218143452,179071968,154280408,42219928,4145081742,1418381708,1941260348,1263436752,6883312220,4],p [bT,bt,fH,dP,t,x,r,g,d,N,c,bM,bH,d4,b,bk,bn,K] [-2783048721,14765649844,2552192936,-23448338672,4215584756,1802565304,1144140108,464834868,1200,604391724,537215904,462841224,126659784,166339182,5823781044,8510290248,10287892480,12],p [bT,bt,t,dT,f,d,N,b9,c,bM,bH,i,dz,bz,y,F,w,K] [387075804,191828954,-431958884,3403669030,3303089232,200,100731954,154726914,89535984,77140204,21109964,709190854,27723197,970630174,631718376,3996120050,918237862,2],p [bT,bt,t,ba,r,d,N,e,j,c,bM,bH,i,dt,du,b,y,K] [-4446440541,23637072884,32994118404,12171411064,29173046124,1200,604391724,8523109464,2633146216,537215904,462841224,126659784,4255145124,5183506608,332678364,5823781044,3790310256,12],p [bt,t,ba,bc,r,D,b8,bq,f,d,c,bP,g0,fe,bs,b,bn,K] [129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,4165571016,1139938056,24432150285,1045878453,52414029396,23163896452,108],p [bt,t,r,bq,dF,d,e,c,bP,g0,i,fe,dY,d4,b,y,bn,K] [14765649844,4215584756,3999643084,604391724,749627632,1200,16095069904,537215904,462841224,126659784,4255145124,2783048721,1802565304,166339182,5823781044,3790310256,7735699544,12],p [bt,t,ba,r,bq,d,c,bP,g0,i,dg,fe,dz,b,y,w,bn,K] [14765649844,-602857212,353511536,5498898348,604391724,1200,537215904,462841224,126659784,4255145124,2762732520,2783048721,166339182,5823781044,3790310256,5129348944,4619455488,12],p [bt,t,ba,r,bq,d,e,j,c,bP,g0,i,fe,dt,du,b,y,K] [23637072884,32994118404,12171411064,29173046124,604391724,1200,8523109464,2633146216,537215904,462841224,126659784,4255145124,4446440541,5183506608,332678364,5823781044,3790310256,12],p [bt,t,ba,bc,r,D,b8,bq,f,d,c,dv,bP,g1,bs,b,bn,K] [129609311508,133616722208,48658613974,1948226823,66133494034,19536738802,7523611296,5439525516,15747784299,10800,4834943136,1139938056,4165571016,24432150285,1045878453,52414029396,23163896452,108],p [bt,t,r,bq,dF,d,e,c,dv,bP,i,g1,dY,d4,b,y,bn,K] [14765649844,4215584756,3999643084,604391724,749627632,1200,16095069904,537215904,126659784,462841224,4255145124,2783048721,1802565304,166339182,5823781044,3790310256,7735699544,12],p [bt,t,ba,x,r,bq,d,c,dv,bP,i,dg,g1,dz,b,y,bn,K] [14765649844,-602857212,353511536,5129348944,369549404,604391724,1200,537215904,126659784,462841224,4255145124,2762732520,2783048721,166339182,5823781044,3790310256,4619455488,12],p [bt,t,ba,r,bq,d,e,j,c,dv,bP,i,g1,dt,du,b,y,K] [23637072884,32994118404,12171411064,29173046124,604391724,1200,8523109464,2633146216,537215904,126659784,462841224,4255145124,4446440541,5183506608,332678364,5823781044,3790310256,12],p [eC,t,bF,l,D,bq,f,g,d,b9,e,j,o,dA,b6,rw,b,K] [-7555047852,-6676156140,-537215904,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,462841224,126659784,1301354115,981759012,12],p [rx,eC,t,bF,l,D,f,g,d,N,b9,e,j,o,dA,b6,b,K] [1301354115,-7555047852,-6676156140,-537215904,4842022032,2836763416,4643388648,464834868,1200,604391724,3839392724,1554914884,1144140108,332678364,462841224,126659784,981759012,12],p [eC,t,bF,ba,bc,r,D,bq,d,j,dA,b6,fj,bs,b,F,bn,K] [13863818708,15403607008,-537215904,5685164934,216469647,5877064463,2449401026,604391724,1200,1749753811,462841224,126659784,2714683365,116208717,5823781044,4257624243,2016461732,12],p [eC,t,bF,x,bq,dF,d,e,dA,b6,fj,i,d4,b,y,w,bn,K] [14228433940,4215584756,-537215904,394512476,604391724,2552192936,1200,10687373992,462841224,126659784,2783048721,4255145124,166339182,5823781044,3790310256,1408052828,7735699544,12],p [eC,t,bF,ba,bq,d,b9,dy,dA,b6,fj,i,dz,b,y,F,w,K] [14228433940,17830260876,-537215904,6807338060,604391724,1200,928361484,3213629916,462841224,126659784,2783048721,4255145124,166339182,5823781044,3790310256,27190350216,8342978860,12],p [eC,t,bF,ba,r,bq,d,e,j,dA,b6,fj,i,dt,du,b,y,K] [23099856980,32994118404,-537215904,12171411064,29173046124,604391724,1200,8523109464,2633146216,462841224,126659784,4446440541,4255145124,5183506608,332678364,5823781044,3790310256,12],p [eC,fH,dP,t,bF,bc,x,r,bq,g,d,dA,b6,fj,b,bk,bn,K] [8905580116,1221479480,-26775122312,1554157844,-537215904,332678364,4796670580,1476818472,604391724,464834868,1200,462841224,126659784,1785013629,5823781044,8510290248,10287892480,12],p [fd,t,l,D,bq,f,g,d,b9,e,j,o,dA,b6,de,ry,b,K] [-7375975884,-6676156140,4842022032,2836763416,604391724,4643388648,464834868,1200,3839392724,1554914884,1144140108,332678364,462841224,126659784,179071968,1301354115,981759012,12],p [fd,t,ba,l,D,f,g,d,N,b9,j,o,dA,b6,de,b,bn,K] [-870841208,-2164021918,2123867541,4478627604,5673526832,8898048575,929669736,2400,1208783448,2862097709,4412147757,665356728,925682448,253319568,358143936,7168934484,4427959018,24],p [fd,t,ba,bc,r,D,bq,g,d,q,dA,b6,rz,de,b,w,bn,K] [9084652084,10072038788,4258940472,332678364,10532429524,3037460992,604391724,464834868,1200,602092728,462841224,126659784,1785013629,179071968,5823781044,4796670580,1770011536,12],p [t,l,D,bq,f,g,d,b9,e,j,o,dA,b6,fM,gL,b,bn,K] [-1602939250,1119656901,1418381708,302195862,2755479029,232417434,600,184557542,4247735082,572070054,166339182,231420612,63329892,38638334,268607952,1792233621,2168923525,6]]
@[reducible] def c30:List FQ.C:=[p [l,D,f,g,d,N,b9,e,j,c,o,b1,e5,ft,bp,bK,b,h8,O] [5033468235,7810937060,5855695947,1252953900,11580,1649668470,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,157712160,6756366921,4402830792,8033972925,4402830792,30],p [l,D,f,g,d,b9,e,j,c,o,b1,dx,e6,fu,bp,bK,b,ha,O] [5033468235,7810937060,5855695947,1252953900,11580,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,1649668470,157712160,6756366921,4402830792,8033972925,4402830792,30],p [l,D,f,g,d,b9,e,j,c,o,b1,dx,e6,bp,bK,ds,b,hc,O] [5033468235,7810937060,5855695947,1252953900,11580,9800386108,2992421054,30944861250,952421340,836977620,18506693046,1449675000,1649668470,6756366921,4402830792,157712160,8033972925,4402830792,30],p [b4,l,r,f,g,d,b9,A,j,c,o,es,bp,bK,dX,ds,dL,b,O] [703721106,1006693647,3900409678,4930797607,250590780,2316,1319734776,1327601978,2288562572,190484268,167395524,2343281118,617096765,329933694,289935000,31542432,329933694,1606794585,6],p [fy,e8,l,r,f,d,j,o,dd,i,bp,df,eL,br,he,b,f6,bU,O] [289935000,31542432,1006693647,5660056046,4483018813,2316,528916204,167395524,865017570,250590780,177185173,2840593232,94627296,190484268,329933694,1606794585,1930789538,4185380676,6],p [fy,e8,l,r,bY,f,g,d,j,o,dd,i,bp,gh,df,eL,br,b,O] [289935000,31542432,1006693647,5660056046,4521446464,4483018813,168032894,2316,5050362668,167395524,865017570,82557886,177185173,329933694,579870000,94627296,190484268,1606794585,6],p [bA,b4,t,bc,r,f,d,N,j,c,bB,bw,dN,bs,lx,b,ly,bk,O] [-892879621,13652089916,5711648072,69831886,6930380884,11595883082,1544,219955796,10907298976,126989512,193290000,21028288,13433040824,41765130,5432990536,1742325488,5432990536,2706723524,4],p [bA,b4,t,bc,lA,ed,r,f,d,N,c,bB,bw,lB,dN,hv,b,bk,O] [183059963,1121804690,3703902,55798508,83530260,1849757014,3465190442,4148218906,772,109977898,63494756,96645000,10514144,52094606,1346401184,52094606,871162744,1562187412,2],p [l,D,f,g,d,N,b9,e,c,o,b1,e5,ft,bp,bK,b,h8,w,W] [4679856390,8198817950,6214971462,1243543260,3000,1681995120,9912740638,2516296634,928094970,840139290,19114266096,542630280,791696550,6946806936,4527889647,7494452970,4527889647,41364255240,30],p [l,D,f,g,d,b9,e,c,o,b1,dx,e6,fu,bp,bK,b,ha,w,W] [4679856390,8198817950,6214971462,1243543260,3000,9912740638,2516296634,928094970,840139290,19114266096,542630280,1681995120,791696550,6946806936,4527889647,7494452970,4527889647,41364255240,30],p [l,D,f,g,d,b9,e,c,o,b1,dx,e6,bp,bK,ds,b,hc,w,W] [4679856390,8198817950,6214971462,1243543260,3000,9912740638,2516296634,928094970,840139290,19114266096,542630280,1681995120,6946806936,4527889647,791696550,7494452970,4527889647,41364255240,30],p [b4,l,D,bY,f,g,d,q,c,o,ew,bp,bK,dX,ds,dL,b,w,W] [121763004,155995213,224266016,396876923,189741396,41451442,100,249793176,30936499,28004643,235544083,105076030,56066504,18087676,26389885,56066504,249815099,981931585,1],p [fy,e8,l,r,b8,g,d,o,dd,i,bp,df,eL,br,he,b,f6,w,W] [54263028,79169655,467985639,585940093,2397186517,93124892,300,84013929,438862521,31229434,90962074,1271787584,237508965,92809497,168199512,749445297,995062016,4722365617,3],p [fy,e8,l,b8,bY,f,d,o,dd,ew,i,bp,gh,hR,eL,br,b,w,W] [54263028,79169655,467985639,772616580,1438320153,519314922,300,84013929,438862521,1105255015,124354326,90962074,168199512,108526056,237508965,92809497,749445297,2698105371,3],p [l,D,f,g,d,N,b9,e,j,c,o,bR,ey,hY,bp,bK,b,qE,K] [2239313802,2836763416,2040680418,464834868,1200,604391724,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,126659784,2602708230,1669039035,3584467242,1669039035,12],p [l,D,f,g,d,b9,e,j,c,o,bR,eW,fP,hZ,bp,bK,b,qH,K] [2239313802,2836763416,2040680418,464834868,1200,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,604391724,126659784,2602708230,1669039035,3584467242,1669039035,12],p [l,D,f,g,d,b9,e,j,c,o,bR,eW,fP,bp,bK,fQ,b,qL,K] [2239313802,2836763416,2040680418,464834868,1200,3839392724,1554914884,1144140108,537215904,332678364,7017831948,462841224,604391724,2602708230,1669039035,126659784,3584467242,1669039035,12],p [bt,l,D,f,g,d,q,j,c,o,ew,es,bp,bK,j1,fQ,ff,b,K] [749673270,1119656901,1208783448,736410618,232417434,600,4197653646,572070054,268607952,166339182,1135600157,2413224213,591589241,302195862,231420612,63329892,302195862,1792233621,6],p [j5,fR,l,x,r,b8,g,d,o,em,i,bp,df,eL,d7,qQ,b,j0,K] [462841224,126659784,2239313802,1265950234,1144140108,7773299710,96339599,1200,332678364,1842949668,368495269,377322850,5183484098,379979352,537215904,604391724,3584467242,3653409926,12],p [j5,fR,l,f,g,d,j,o,em,ew,es,bp,gh,hR,df,eL,d7,b,K] [462841224,126659784,2239313802,2681604684,464834868,1200,1144140108,332678364,1842949668,5091695026,4255145124,377322850,604391724,415618425,510064023,379979352,537215904,3584467242,12],p [j7,t,ez,D,bX,bq,r0,V,g,d,c,o,bR,fa,eW,hv,eA,bk,K] [932829879,-4842333574,3468691008,332481936,3358535626,402927816,1151316012,2834550556,309889912,800,358143936,221785576,5461680260,84439856,308560816,1151316012,4121295698,4676081024,8]]
@[reducible] def c31:List FQ.C:=[p [fv,fw,l,D,f,g,d,N,b9,e,j,o,dd,bp,bK,gg,br,dL,b,O] [1449675000,157712160,5033468235,7810937060,5855695947,1252953900,11580,619324158,9800386108,2992421054,30944861250,836977620,19459114386,6756366921,3929694312,473136480,952421340,1030344312,8033972925,30],p [fv,fw,l,D,f,g,d,b9,e,j,o,dd,bp,bK,e7,br,dL,l0,b,O] [2029545000,220797024,7046855529,10935311884,7207055673,1754135460,16212,12234162572,2207552170,43322805750,1171768668,29224597446,8963454363,5792368614,1238648316,1333389876,1733278614,576257244,11247562095,42],p [eu,fx,e8,l,r,D,f,g,d,q,j,o,dd,bK,e7,br,dL,b,hd,O] [743266493,144967500,15771216,874980070,848743403,849121980,1197939353,125295390,1158,204084822,2245742722,83697762,1281630765,212280495,760008614,95242134,164966847,431764046,470073614,3],p [fx,e8,l,r,D,bY,f,g,d,b9,j,o,dd,bp,bK,e7,br,dL,b,O] [869805000,94627296,3020080941,7380924518,2806267780,5640883368,7246300739,751772340,6948,2288464100,16826875600,502186572,7689784590,2229799479,1273682970,1739610000,571452804,989801082,4820383755,18],p [fv,fw,l,D,f,g,d,N,b9,e,o,dd,bp,bK,gg,br,dL,b,w,W] [542630280,791696550,4679856390,8198817950,6214971462,1243543260,3000,614455683,9912740638,2516296634,840139290,20042361066,6946806936,2152799997,2375089650,928094970,1067539437,7494452970,41364255240,30],p [fv,fw,l,D,f,g,d,q,o,dd,ew,bp,bK,e7,br,dL,b,w,dG,W] [54263028,79169655,467985639,1106902272,850732803,124354326,300,861061431,84013929,1545764793,200177321,459929498,276725568,237508965,92809497,168199512,749445297,3637864797,498560727,3],p [fx,e8,l,D,f,g,d,b9,e,o,dd,bp,bK,e7,br,dL,b,hd,w,W] [54263028,79169655,467985639,819881795,495949179,124354326,300,802952113,533729,84013929,2061696429,631906710,405708477,156934959,92809497,168199512,749445297,48408903,4136425524,3],p [fx,e8,l,D,bY,f,g,d,b9,q,o,dd,bp,bK,qf,br,dL,b,w,W] [18087676,26389885,155995213,273116022,104623306,165316393,41451442,100,267828614,104089577,28004643,687232143,210635570,135236159,36175352,30936499,56066504,249815099,1274185202,1],p [eu,j2,j3,l,D,f,g,d,N,b9,e,j,o,em,bK,gg,d7,ff,b,K] [5205416460,462841224,126659784,4842022032,2836763416,4643388648,464834868,1200,241014489,3839392724,1554914884,1144140108,332678364,7555047852,1289059683,379979352,537215904,363377235,981759012,12],p [eu,j2,j3,l,D,f,g,d,b9,j,o,em,es,bK,e7,d7,ff,b,dk,K] [5413443734,501411326,137214766,4869100226,2894363811,4428156629,503571107,1300,3735957601,1239485117,360401561,8626850219,4649908,1657580353,411644298,581983896,654757701,1439995905,527089853,13],p [eu,j4,fR,l,r,D,f,g,d,q,j,o,em,bK,e7,d7,ff,b,qP,K] [1689817618,231420612,63329892,1964565710,497963338,1968742152,1450321744,232417434,600,1651081332,74106716,166339182,2890216986,492185538,1141113265,268607952,302195862,947324812,678272041,6],p [j4,fR,l,D,f,g,d,A,q,j,o,em,ew,bp,bK,e7,d7,ff,b,K] [231420612,63329892,1119656901,1968742152,1463993679,232417434,600,1107562413,1651081332,572070054,166339182,2890216986,248981669,844908809,492185538,462841224,268607952,302195862,1792233621,6]]
end _FC8_0
private theorem _k0:FQ.allOk 1 _FC8_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC8_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC8_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC8_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC8_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC8_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC8_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC8_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC8_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC8_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC8_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 11 _FC8_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _FC8_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _FC8_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FC8_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC8_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC8_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _FC8_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _FC8_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _FC8_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FC8_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _FC8_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _FC8_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _FC8_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _FC8_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _FC8_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _FC8_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _FC8_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _FC8_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _FC8_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 18 _FC8_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 19 _FC8_0.c31=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y9,x0,u7⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩
   ·exact _P fun z=>FQ.f15 _k15 0 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y9 u7 m0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k15 1 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 y9 u7 un h.q.hc h.pay.pos m0 m8 h.bi z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f8 _k7 0 y4 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 0 y4 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 y6 h.bi z
     ·exact _P fun z=>FQ.f16 _k16 1 y4 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 o9 y6 h.bi z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y5,o8⟩|⟨y5,o8,m2⟩
      ·exact _P fun z=>FQ.f16 _k16 2 y4 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y9 y8 y1 az h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 3 y4 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o8 y9 m2 y8 y1 az h.bi hz.hw z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 4 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 h.bi h.limit y6 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k16 5 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 y1 h.bi h.limit y6 h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 6 y4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut o7 h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k16 7 y4 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 o9 ut o7 h.bi y0 h.limit z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 8 y4 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k16 9 y4 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc y8 y9 o9 o7 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 10 y4 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 z
     ·exact _P fun z=>FQ.f16 _k16 11 y4 ez h.q.hv.2 o5 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc y8 y9 o9 ut o7 h.bi y0 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·exact False.elim (FQ.f3 _k2 0 y6 y5)
      ·exact _P fun z=>FQ.f16 _k16 12 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 13 y4 ez h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 14 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 15 y4 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 16 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k16 17 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 y1 o7 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k16 18 y4 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k16 19 y4 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 o7 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 0 y4 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k16 20 y4 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 y6 h.bi z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·obtain ⟨y5,o8⟩:=compatibleZero67x2 (mix) y4 (by decide)
      exact _P fun z=>FQ.f16 _k16 21 y4 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y9 y8 y1 az h.bi hz.hw z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k16 22 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 h.bi h.limit y6 h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k16 23 y4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut o7 h.bi y0 h.limit z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 0 y4 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 1 y4 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 2 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 3 y4 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 1 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y4 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 4 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y9 y8 y4 y6 h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·obtain ⟨y5,o8⟩:=compatibleZero67x3 (mix) y4 (by decide)
      exact _P fun z=>FQ.f16 _k17 5 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y9 o8 y4 y8 y1 az h.bi hz.hw z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 6 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 y1 h.bi h.limit y6 h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 7 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y9 y8 ut y4 o7 h.bi y0 h.limit z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 8 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y9 y8 y4 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 9 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y9 y8 ut y4 o7 h.bi y0 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 y1 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 11 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 o7 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y1,o0,o6⟩|⟨y1,o0,o6⟩|⟨y1,o0⟩
   ·exact _P fun z=>FQ.f15 _k15 2 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 3 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o0 o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 4 ez o0 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y9 y1 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9,x0⟩|⟨y4,y9,x0⟩|⟨y4,y9⟩
  ·rcases hf with y1|y1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·exact _P fun z=>FQ.f17 _k23 0 h.pay.floor y9 y6 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg y1 cm h.bi uk z
    ·exact _P fun z=>FQ.f16 _k17 12 y9 h.so ie h.q.hL y0 h.q.hi h.cz h.q.he.1 h.pay.pos hg o5 ut y1 cm h.bi um z
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·exact _P fun z=>FQ.f17 _k23 1 y9 y6 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y4 cm h.bi z
    ·exact _P fun z=>FQ.f17 _k23 2 y9 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o5 y4 cm h.bi z
  ·rcases hf with y1|y1
   ·rcases h.far1 hg more y4 with y0|y0
    ·obtain ⟨y3,y8,o9⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact _P fun z=>FQ.f16 _k17 13 y4 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg y9 o9 ut y1 cm h.bi um z
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 y3 y0)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k17 14 y4 y8 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y9 m2 y0 ut y1 h.bi um z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k17 15 y4 y3 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y9 m2 y8 ut y1 h.bi um z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k17 16 y4 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y9 m2 ut y3 y8 y1 h.bi um z
   ·rcases h.far1 hg more y4 with y0|y0
    ·obtain ⟨y3,y8,o9⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact _P fun z=>FQ.f17 _k23 3 y4 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y9 o9 cm h.bi z
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 y3 y0)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k23 4 y4 y8 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y0 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k23 5 y4 y3 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y8 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 y4 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y3 y8 h.bi z
  ·rcases id hp with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 y4 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact _P fun z=>FQ.f16 _k17 17 ie h.q.hi h.cz o0 h.q.he.1 h.pay.pos hg o5 y4 ut x0 cm h.bi gr um ef z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 y1 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 y0 y1)
    ·exact _P fun z=>FQ.f17 _k23 7 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg y6 ut y1 x0 cm h.bi gr hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k23 8 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg x0 o0 ut y4 cm h.bi gr hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k23 9 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz hg y9 o0 ut y4 cm h.bi gr hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.pay.pole.1;have n1:=h.pay.pos;have n2:=h.q.he.1;have n4:=h.q.hv.1;have n6:=h.q.hc;have n8:=h.q.hi;have fn:=h.q.ha;have yb:=h.cz;have yc:=h.bi;have ye:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 0 ye av n8 p8 yb hL fn n4 n2 n6 n1 hg y8 wax1 hs y1 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 10 ye ie n8 yb hL n2 n6 n1 hg o8 wax1 ut hs y1 yc y5 um z
     ·obtain ⟨y5,o8⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 1 ye av n8 p8 yb fn n4 n2 n6 n1 hg m7 wax1 wax3 hs y1 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 11 ye ie n8 yb n2 n6 n1 hg m4 wax1 wax3 ut hs y1 yc y5 um z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 2 ye av n8 p8 yb fn n4 n2 n6 n1 hg m7 wax1 hs y1 wax3 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k23 12 g0x0 ye ie n8 yb n2 n6 n1 m4 wax1 ut hs wax3 y1 yc y0 um z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 3 g0x0 ye ie n8 p8 yb fn h.q.hr n2 n6 n1 ur hs y1 o9 wax2 lmu2 yc z
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     exact _P fun z=>FQ.f16 _k17 18 g0x0 ye ie n8 p8 yb h.q.hr n2 n6 n1 ur hs wax0 o9 wax2 yc z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y1|y1
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f19 _k31 0 y2 y ye av n8 p8 yb hL fn n4 n2 n1 g0x0 hs y1 y0 cm lmu2 yc z
    ·exact _P fun z=>FQ.f19 _k31 1 y2 y ye av n8 p8 yb fn n4 n2 n1 g0x0 hs y1 y0 cm lmu2 lmu yc z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 2 hk y2 y ye ie av n8 p8 yb un n2 n1 g0x0 y3 y1 cm lmu yc y0 z
     ·exact _P fun z=>FQ.f18 _k30 4 y2 y ye ie n8 yb n2 n1 g0x0 ut hs y1 y3 cm lmu2 yc y0 um z
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 3 y2 y ye ie av ue n8 p8 yb fn n2 n1 g0x0 hs y3 y1 cm lmu yc z
     ·exact _P fun z=>FQ.f18 _k30 5 y2 y ye ie ue n8 p8 yb n2 n1 g0x0 ut hs y0 y1 y3 cm yc z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o6 wax2 z
   ·obtain ⟨y1,o0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 w (1126) with y0|y0
    ·exact _P fun z=>FQ.f17 _k23 14 wax0 high.eq ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha un h.q.hc h.pay.pos hg o0 wax1 h.bi y0 z
    ·rcases h.uCases with y3|⟨y3,y8,o9,m7,u8⟩
     ·exact _P fun z=>FQ.f16 _k17 19 wax0 g0x0 y0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o0 wax1 y3 z
     ·exact _P fun z=>FQ.f17 _k23 15 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos hg y8 o9 o0 wax1 h.bi um z
   ·obtain ⟨y1,o0,o6,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k23 16 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg m0 wax3 z
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (358) with y0|y0
    ·rcases step53 r (716) with y3|y3
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 10 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y3)
     ·exact _P fun z=>FQ.f17 _k23 17 wax0 high.eq y3 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 o6 ut y0 z
    ·rcases h.uCases with y3|⟨y3,y8,o9,m7,u8⟩
     ·exact _P fun z=>FQ.f16 _k17 20 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o6 y0 h.bi y3 z
     ·rcases step53 r (718) with y5|y5
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 11 wax0 high.eq h.so ie h.b0 h.q.hv.1 hg o9 y0 y5)
      ·exact _P fun z=>FQ.f16 _k17 21 wax0 g0x0 y5 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos y3 y8 wax2 o6 h.bi z
   ·rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
    ·rcases h.cash67 with y0|⟨y0,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 y0)
     ·obtain ⟨y3,y8,o9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (341) with y5|y5
      ·rcases splitGap53 h.modT (by decide) (343) with o2|o2
       ·rcases step53 r (682) with o1|o1
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 12 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o1)
        ·rcases h.vCases with o4|⟨o4,m9,k0,u9,k3,p1⟩
         ·rcases h.uCases with o3|⟨o3,u2,k1,k7,k4⟩
          ·rcases step53 k (853) with m1|m1
           ·exact _P fun z=>FQ.f17 _k23 18 wax0 g0x0 high.eq lm o1 h.cz wax1 h.q.hc o9 wax2 y6 o2 y5 h.bi o4 m1 o3 z
           ·exact _P fun z=>FQ.f17 _k23 19 y3 g0x0 o1 m1 h.q.hi h.cz wax1 h.q.ha h.q.hc o9 wax2 y6 o2 y5 h.bi o4 o3 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm h.q.hv.2 h.q.hv.1 hg k1 y5 h.q.he.2)
         ·exact False.elim (FQ.f1 _k0 0 y1 k3)
       ·rcases step53 r (682) with o1|o1
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 12 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o1)
        ·rcases h.vCases with o4|⟨o4,m9,k0,u9,k3,p1⟩
         ·rcases h.uCases with o3|⟨o3,u2,k1,k7,k4⟩
          ·rcases step53 T (1379) with m1|m1
           ·rcases splitGap53 h.modT (by decide) (344) with m3|m3
            ·rcases step53 p (1310) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact _P fun z=>FQ.f17 _k23 20 wax0 g0x0 high.eq lm o1 h.cz wax1 h.q.hc o9 wax2 y6 m3 y5 d11x0 o4 o3 d10x0 z
              ·exact _P fun z=>FQ.f17 _k23 21 wax0 g0x0 high.eq lm d11x0 o1 h.cz wax1 h.q.hc o9 wax2 y6 m3 y5 h.bi o4 o3 z
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact _P fun z=>FQ.f17 _k23 22 wax0 g0x0 high.eq lm h.pay.floor d10x0 o1 h.cz wax1 h.q.hc o9 wax2 o2 y5 d11x0 o4 o3 z
              ·exact _P fun z=>FQ.f17 _k23 23 wax0 g0x0 high.eq lm d11x0 d10x0 o1 h.cz wax1 h.q.hc o9 wax2 o2 y5 h.bi o4 o3 z
            ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 un m3 m1)
           ·rcases step53 k (852) with m3|m3
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 15 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 m3)
            ·exact _P fun z=>FQ.f17 _k24 0 wax0 g0x0 high.eq lm h.pay.floor m1 o1 m3 h.cz wax1 h.q.hc o9 wax2 y5 h.bi o4 o3 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm h.q.hv.2 h.q.hv.1 hg k1 y5 h.q.he.2)
         ·exact False.elim (FQ.f2 _k1 0 un o2 k3)
      ·rcases h.uCases with o2|⟨o2,m5,u3,u0,k5⟩
       ·rcases step53 p (1328) with o1|o1
        ·rcases step53 T (1364) with o4|o4
         ·rcases step53 k (853) with o3|o3
          ·exact False.elim (FQ.f11 _k9 16 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 y6 o3 o1 o4)
          ·exact _P fun z=>FQ.f17 _k24 1 wax0 g0x0 high.eq h.pay.floor o3 ie h.cz wax1 h.q.hc o9 wax2 high.w5 y6 h.bi o4 o2 o1 z
         ·rcases step53 k (853) with o3|o3
          ·exact _P fun z=>FQ.f17 _k24 2 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc o9 wax2 y5 high.w5 y6 h.bi o3 o2 z
          ·exact _P fun z=>FQ.f17 _k24 3 wax0 g0x0 high.eq h.pay.floor o3 ie h.cz wax1 h.q.hc o9 wax2 y5 y6 h.bi o2 h.q.he.2 o1 z
        ·rcases step53 k (853) with o4|o4
         ·exact _P fun z=>FQ.f17 _k24 4 wax0 g0x0 high.eq o1 ie h.cz wax1 h.q.hv.1 h.q.hc o9 wax2 y5 high.w5 y6 h.bi o4 o2 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o3|o3
          ·exact _P fun z=>FQ.f18 _k30 6 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o9 wax2 y5 y6 o3 h.bi ay o2 z
          ·rcases step53 T (1371) with m1|m1
           ·exact _P fun z=>FQ.f17 _k24 5 wax0 g0x0 high.eq h.pay.floor o4 ie h.q.hi h.cz wax1 h.q.hc o9 wax2 y5 y6 h.bi m1 o2 z
           ·exact _P fun z=>FQ.f18 _k30 7 wax0 g0x0 high.eq h.pay.floor m1 o4 ie h.q.hi h.cz wax1 h.q.hc o9 wax2 o3 y5 ya h.bi o2 z
       ·rcases step53 k (853) with o1|o1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o4|o4
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 17 wax0 high.eq g0x0 lm ie h.q.hv.1 y5 o4 o1 ay)
         ·rcases step53 r (684) with o3|o3
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 lm ie h.q.hv.1 hg o4 y5 ya o3)
          ·exact _P fun z=>FQ.f17 _k24 6 wax0 g0x0 high.eq h.pay.floor o3 ie h.cz wax1 h.q.hv.1 h.q.hc o9 wax2 high.w5 y6 h.bi o1 um z
        ·rcases step53 r (684) with o4|o4
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 wax0 high.eq o1 hg u3 o4)
         ·rcases splitGap53 h.q.hp (by decide) (342) with o3|o3
          ·exact _P fun z=>FQ.f17 _k24 7 wax0 g0x0 high.eq h.pay.floor o4 o1 uv h.q.hi h.cz wax1 h.q.hc o2 o9 wax2 y6 o3 h.bi z
          ·exact _P fun z=>FQ.f17 _k24 8 wax0 g0x0 high.eq h.pay.floor o1 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc o2 o9 wax2 o3 y6 h.bi z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (341) with y3|y3
     ·rcases step53 r (682) with y5|y5
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 20 high.eq lm h.q.hv.2 o0 h.q.hv.1 h.q.ha hg y5)
      ·rcases h.vCases with o2|⟨o2,m5,u3,u0,k5,p0⟩
       ·exact _P fun z=>FQ.f17 _k24 9 wax0 g0x0 high.eq y5 o0 h.cz wax1 h.q.hc o5 wax2 ut o6 m0 y3 h.bi y1 o2 z
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 o2 high.eq m5 h.q.hv.2 hg y3 h.q.he.2 high.w2)
     ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
      ·rcases h.highCash64 high with ⟨o2,m5⟩|o2|⟨o2,m5,u3,u0⟩|⟨o2,m5,u3,u0⟩
       ·exact False.elim (FQ.f1 _k0 0 o2 y1)
       ·exact _P fun z=>FQ.f17 _k24 10 wax0 g0x0 high.eq h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y3 ut m0 h.bi y1 o2 y5 z
       ·exact _P fun z=>FQ.f17 _k24 11 wax0 g0x0 high.eq o0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y3 ut u0 h.bi y1 y5 z
       ·exact _P fun z=>FQ.f17 _k24 12 wax0 g0x0 high.eq o0 h.q.hi h.cz wax1 h.q.hc o5 wax2 y3 ut u3 u0 h.bi y1 y5 z
      ·exact _P fun z=>FQ.f17 _k24 13 wax0 g0x0 o8 y5 high.eq ie h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc o5 wax2 y3 m0 h.bi u5 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y3|⟨y3,y8,o9,m7,u8,k6⟩
     ·rcases step53 k (853) with y5|y5
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 wax0 high.eq g0x0 lm o0 y3 y5 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k24 14 wax0 high.eq y5 h.q.hi h.cz wax1 h.q.hc hg o0 o5 wax2 ut o6 m0 h.bi y1 y3 z
     ·exact False.elim (FQ.f6 _k5 0 y3 y8 h.q.hi o6 h.q.he.2 high.w2)
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 15 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o5 wax2 ut o0 m0 h.bi y1 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 15 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o5 wax2 ut o0 m0 h.bi y1 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 16 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y8 y7 wax0 y6 h.bi high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 17 g0x0 high.eq ie h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc y6 y7 ut wax0 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 18 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o0 y6 y7 ut high.w5 wax0 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 z
    ·rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k24 20 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 y8 ge8 y6 h.bi high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 21 g0x0 high.eq ie h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 y6 ut ge8 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 22 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o0 wax1 y6 ut high.w5 ge8 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k24 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y1|⟨y1,o0⟩|y1
   ·exact _P fun z=>FQ.f17 _k25 0 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y y1 z
   ·exact _P fun z=>FQ.f17 _k25 1 y1 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz o0 h.q.hv.1 h.q.he.1 h.pay.pos y2 y z
   ·rcases h.mains60 high with ⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7,k2⟩|⟨y0,y6,o5,o7,k2⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·exact _P fun z=>FQ.f17 _k25 2 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y y1 y8 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 3 g0x0 high.eq g0x1 ie h.q.hL y6 h.cz h.q.hv.1 h.q.he.1 y2 y y1 ut o7 h.bi y0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 4 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz y6 y2 y y1 ut high.w5 o7 h.bi y0 high.w2 z
    ·exact _P fun z=>FQ.f17 _k25 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y1 ut y6 o7 h.bi y0 z
    ·exact _P fun z=>FQ.f17 _k25 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y1 ut y6 o7 h.bi y0 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y1|⟨y1,o0,o6⟩|y1
   ·exact _P fun z=>FQ.f17 _k25 6 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 y1 z
   ·exact _P fun z=>FQ.f17 _k25 7 y1 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz o0 h.q.he.1 h.pay.pos y2 y g0x1 high.w2 z
   ·exact _P fun z=>FQ.f17 _k25 8 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.he.1 y2 y y1 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k25 9 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 z
theorem cashG1024x68p55a5a11f93:MixRules62 .psi 1024 ⟨1619647147,1213836835,-1739639154,311990426,1066839082,-1378813508,-246957287,0,30936499,5000,28004643,41451442,-570295036,100,56066504,0,26389885⟩ 18087676:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y9,x0,u7⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩
   ·exact _P fun z=>FQ.f15 _k15 5 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y9 u7 m0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k15 6 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 y9 u7 un h.q.hc h.pay.pos m0 m8 h.bi z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f8 _k7 0 y4 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·rcases splitGap53 h.modT (by decide) (514) with y5|y5
      ·rcases step53 w (0) with o2|o2
       ·exact _P fun z=>FQ.f16 _k17 22 y4 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y8 y9 ur y6 h.bi o2 z
       ·rcases h.uCases with o1|⟨o1,m6,u6,u1,k8⟩
        ·exact _P fun z=>FQ.f16 _k17 23 y4 o2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc y8 y9 y6 az y5 h.bi o1 hz.hw z
        ·exact _P fun z=>FQ.f16 _k18 0 y4 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o1 y8 y9 y6 az h.bi z
      ·exact _P fun z=>FQ.f16 _k18 1 y4 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 y5 h.bi z
     ·exact _P fun z=>FQ.f16 _k18 2 y4 h.pay.floor ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc y8 y9 o9 y6 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y5,o8⟩|⟨y5,o8,m2⟩
      ·exact _P fun z=>FQ.f16 _k18 3 y4 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y9 y8 y1 az h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 4 y4 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o8 y9 m2 y8 y1 az h.bi hz.hw z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k18 5 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 h.bi h.limit y6 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k18 6 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 y1 h.bi h.limit y6 h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k18 7 y4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut o7 h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 8 y4 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 o9 ut o7 h.bi y0 h.limit z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k18 9 y4 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k18 10 y4 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc y8 y9 o9 o7 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·exact _P fun z=>FQ.f16 _k18 11 y4 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 z
     ·exact _P fun z=>FQ.f16 _k18 12 y4 ez h.q.hv.2 o5 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc y8 y9 o9 ut o7 h.bi y0 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·exact False.elim (FQ.f3 _k2 0 y6 y5)
      ·exact _P fun z=>FQ.f16 _k18 13 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 14 y4 ez h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 15 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 16 y4 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 17 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 18 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 y1 o7 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y3,y8⟩|⟨y3,y8,o9⟩
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o8⟩|y5|y5|y5
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·exact False.elim (FQ.f3 _k2 0 y6 y5)
      ·exact _P fun z=>FQ.f16 _k18 19 y4 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 14 y4 ez h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 20 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut o7 h.bi y0 z
      ·exact _P fun z=>FQ.f16 _k18 16 y4 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 17 y4 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 21 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y8 y9 o9 y1 o7 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 0 y4 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k18 22 y4 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 y6 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·obtain ⟨y5,o8⟩:=compatibleZero67x2 (mix) y4 (by decide)
      exact _P fun z=>FQ.f16 _k18 23 y4 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y9 y8 y1 az h.bi hz.hw z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 0 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 h.bi h.limit y6 h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 1 y4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 ut o7 h.bi y0 h.limit z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 2 y4 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y8 y9 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 3 y4 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y8 y9 ut o7 h.bi y0 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 4 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 5 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y8 y9 y1 o7 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 1 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y4 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 6 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y9 y8 y4 y6 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·obtain ⟨y5,o8⟩:=compatibleZero67x3 (mix) y4 (by decide)
      exact _P fun z=>FQ.f16 _k19 7 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y9 o8 y4 y8 y1 az h.bi hz.hw z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 8 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 y1 h.bi h.limit y6 h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 9 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y9 y8 ut y4 o7 h.bi y0 h.limit z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 10 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y9 y8 y4 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 11 ez h.q.hv.2 o5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y9 y8 ut y4 o7 h.bi y0 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 12 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 y1 o7 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 13 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y9 y8 y4 y1 o7 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y1,o0,o6⟩|⟨y1,o0,o6⟩|⟨y1,o0⟩
   ·exact _P fun z=>FQ.f15 _k15 7 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 8 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o0 o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 9 ez o0 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y9 y1 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9,x0⟩|⟨y4,y9,x0⟩|⟨y4,y9⟩
  ·rcases hf with y1|y1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·rcases h.fix with y3|⟨y3,y8,o9⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with y5|y5
      ·rcases step53 p (40909) with o2|o2
       ·rcases step53 w (-10246) with o1|o1
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 23 h.pay.floor h.q.hv.2 ie h.q.hv.1 h.q.ha h.q.hK o1 o2)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with o4|o4
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 0 o1 h.q.hv.2 h.q.hv.1 o4 h.q.hK y5 h.q.he.2)
         ·exact _P fun z=>FQ.f17 _k25 10 h.pay.floor y9 y6 h.q.hv.2 av h.q.hL h.cz hg o4 ut h.q.hK y1 cm y5 h.bi y3 h.q.he.2 z
       ·rcases step53 w (-10246) with o1|o1
        ·rcases step53 p (40913) with o4|o4
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 1 lf h.q.hv.2 h.q.hv.1 h.q.hK y5 uk h.q.he.2 o1 o4 y3)
         ·rcases step53 w (-10247) with o3|o3
          ·rcases step53 p (40920) with m1|m1
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 2 lf h.q.hv.2 h.q.hv.1 h.q.hK y5 uk h.q.he.2 o3 m1 y3)
           ·rcases step53 w (-10248) with m3|m3
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact _P fun z=>FQ.f16 _k19 14 y9 y6 lf h.q.hv.2 h.q.hL h.cz hg ut d10x0 h.q.hK y1 cm y5 h.bi y3 h.q.he.2 z
             ·exact _P fun z=>FQ.f16 _k19 15 y9 y6 lf h.q.hv.2 h.q.hL h.cz hg d10x0 ut y1 cm y5 h.bi y3 h.q.he.2 m3 z
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 3 m3 h.q.hv.2 h.q.hv.1 d10x0 h.q.hK y5 h.q.he.2)
             ·exact _P fun z=>FQ.f16 _k19 16 y9 y6 lf h.q.hv.2 h.q.hL h.cz hg d10x0 ut y1 cm y5 h.bi y3 h.q.he.2 o3 z
          ·rcases splitMultiple53 hb0 (by decide) (-49) with m1|m1
           ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 4 o3 h.q.hv.2 h.q.hv.1 m1 h.q.hK y5 h.q.he.2)
           ·exact _P fun z=>FQ.f16 _k19 17 y9 y6 lf h.q.hv.2 h.q.hL h.cz hg m1 ut y1 cm y5 h.bi y3 h.q.he.2 o1 z
        ·rcases splitMultiple53 hb0 (by decide) (-49) with o4|o4
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 0 o1 h.q.hv.2 h.q.hv.1 o4 h.q.hK y5 h.q.he.2)
         ·exact _P fun z=>FQ.f16 _k19 18 o2 y9 y6 h.q.hv.2 h.q.hL h.cz hg o4 ut h.q.hK y1 cm y5 h.bi y3 h.q.he.2 z
      ·rcases h.bucket hg with o2|⟨o2,m5⟩|⟨o2,m5⟩|⟨o2,m5⟩
       ·exact _P fun z=>FQ.f17 _k25 11 o2 h.pay.floor y9 y6 lf h.q.hv.2 av uv h.q.hL h.cz un h.q.hc y5 h.q.hK h.bi y3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k25 12 o2 m5 h.pay.floor y9 y6 lf h.q.hv.2 av uv h.q.hL h.cz ut h.q.hK y1 h.bi y3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k25 13 o2 h.pay.floor y9 y6 lf h.q.hv.2 av uv h.q.hL h.cz m5 ut h.q.hK y1 h.bi y3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k25 14 h.pay.floor y9 y6 lf h.q.hv.2 av uv h.q.hL h.cz ut o2 m5 h.q.hK y1 h.bi y3 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k25 15 h.pay.floor y9 y6 o9 h.q.hv.2 h.q.hL h.cz h.q.ha h.pay.pos hg h.q.hK y1 cm h.bi y8 uk h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k19 19 y9 h.so ie uv h.q.hL y0 h.q.hi h.pay.pole.1 h.cz h.pay.pos hg o5 y1 cm h.bi h.q.he.2 z
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·exact _P fun z=>FQ.f17 _k25 16 y9 y6 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y4 cm h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k25 17 y9 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg o5 y4 cm h.bi h.q.he.2 z
  ·rcases hf with y1|y1
   ·rcases h.far1 hg more y4 with y0|y0
    ·obtain ⟨y3,y8,o9⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact _P fun z=>FQ.f16 _k19 20 y4 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg y9 o9 y1 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 y3 y0)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k19 21 y4 y8 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y9 m2 y0 y1 h.bi h.q.he.2 z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k19 22 y4 y3 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y9 m2 y8 y1 h.bi h.q.he.2 z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k19 23 y4 h.so ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y9 m2 y3 y8 y1 h.bi h.q.he.2 z
   ·rcases h.far1 hg more y4 with y0|y0
    ·obtain ⟨y3,y8,o9⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
     exact _P fun z=>FQ.f17 _k25 18 y4 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y9 o9 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 y3 y0)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k25 19 y4 y8 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y9 m2 y0 h.bi h.q.he.2 z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k25 20 y4 y3 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y9 m2 y8 h.bi h.q.he.2 z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k25 21 y4 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y9 m2 y3 y8 h.bi h.q.he.2 z
  ·rcases id hp with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 y4 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact _P fun z=>FQ.f16 _k20 0 her h.so uv h.q.hi h.pay.pole.1 h.cz o0 un h.pay.pos o5 y4 x0 cm h.bi gr h.q.he.2 z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 y1 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 y0 y1)
    ·exact _P fun z=>FQ.f17 _k25 22 h.pay.floor her ie av uv h.q.hL h.b0 h.pay.pole.1 h.cz y6 y1 x0 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k25 23 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz x0 o0 y4 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k26 0 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz y9 o0 y4 cm h.bi gr h.q.he.2 hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.pay.pole.1;have n1:=h.pay.pos;have n3:=h.q.he.2;have n4:=h.q.hv.1;have n6:=h.q.hc;have n8:=h.q.hi;have fn:=h.q.ha;have yb:=h.cz;have yc:=h.bi;have ye:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 8 ye av n8 p8 yb hL fn n4 n6 n1 hg y8 wax1 hs y1 yc y3 n3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 1 ye ie uv n8 yb hL n6 n1 hg o8 wax1 ut hs y1 yc y5 n3 z
     ·obtain ⟨y5,o8⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 9 ye av n8 p8 yb fn n4 n6 n1 hg m7 wax1 wax3 hs y1 yc y3 n3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 2 ye ie uv n8 yb n6 n1 hg m4 wax1 wax3 ut hs y1 yc y5 n3 z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 10 ye av n8 p8 yb fn n4 n6 n1 hg m7 wax1 hs y1 wax3 yc y3 n3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k26 3 g0x0 ye ie uv n8 yb n6 n1 m4 wax1 ut hs wax3 y1 yc y0 n3 z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 7 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 11 g0x0 ye av ue n8 p8 yb un n6 n1 rv hs y1 o9 wax2 lmu2 yc n3 z
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases step53 w (0) with o2|o2
      ·exact _P fun z=>FQ.f16 _k20 1 g0x0 hk ue n8 p8 yb n6 n1 wax0 o9 wax2 yc y5 uk re o2 z
      ·rcases h.uCases with o1|⟨o1,m6,u6,u1,k8⟩
       ·rcases step53 i (0) with o4|o4
        ·exact _P fun z=>FQ.f16 _k20 2 g0x0 o2 ye p8 yb n4 n6 n1 hs wax0 o9 wax2 o4 yc o1 n3 z
        ·exact _P fun z=>FQ.f16 _k20 3 g0x0 hk o4 ye p8 yb n6 n1 wax0 o9 wax2 yc y5 o1 n3 re z
       ·rcases h.cash67 with o4|⟨o4,m9⟩
        ·exact False.elim (FQ.f1 _k0 0 m6 o4)
        ·exact _P fun z=>FQ.f17 _k26 4 g0x0 hk h.q.hv.2 ue yb n6 n1 o1 u6 wax0 o9 wax2 m9 yc y5 uk n3 z
     ·have vr:=hv y5
      rcases nearDiv53 nuq2 with o2|⟨o2,m5⟩
      ·exact _P fun z=>FQ.f17 _k26 5 g0x0 y5 ye h.q.hv.2 p8 yb n6 n1 hs wax0 o9 wax2 y1 yc o2 u5 n3 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
       ·exact False.elim (FQ.f2 _k1 1 vr o1 n3)
       ·exact _P fun z=>FQ.f16 _k20 4 g0x0 y5 ye n8 p8 yb n6 n1 o1 hs wax0 o9 wax2 yc u5 n3 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y1|y1
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f19 _k31 4 y2 y ye av n8 p8 yb hL fn n4 n1 g0x0 hs y1 y0 cm lmu2 yc n3 z
    ·exact _P fun z=>FQ.f19 _k31 5 y2 y ye av n8 p8 yb un n1 g0x0 rv hs y1 y0 cm lmu2 yc n3 re z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 6 y2 y ye av n8 p8 yb fn n4 n1 g0x0 hs y3 y1 cm lmu yc y0 n3 z
     ·exact _P fun z=>FQ.f18 _k30 12 y2 y ye ie uv p8 yb n1 g0x0 ut hs y1 y3 cm lmu2 yc y0 n3 z
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 7 y2 y ye av ue n8 p8 yb fn un n1 g0x0 hs y3 y6 cm lmu yc n3 z
     ·exact _P fun z=>FQ.f18 _k30 13 y2 y ye uv ue n8 yb n1 g0x0 rv ut hs y0 y6 y3 cm yc n3 z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 6 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o6 wax2 ut h.q.he.2 z
   ·obtain ⟨y1,o0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 7 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg o0 wax1 ut h.q.he.2 z
   ·obtain ⟨y1,o0,o6,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 8 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg m0 wax3 ut h.q.he.2 z
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 9 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 o6 ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
    ·rcases h.cash67 with y0|⟨y0,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 y0)
     ·obtain ⟨y3,y8,o9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 10 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.cz wax1 h.q.hc o9 wax2 y6 h.bi h.q.he.2 high.w2 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 11 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc o5 wax2 ut o6 m0 h.bi y1 h.q.he.2 high.w2 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 12 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc o5 wax2 ut high.w5 m0 h.bi y1 h.q.he.2 high.w2 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc o5 wax2 ut o0 m0 h.bi y1 h.q.he.2 z
    ·obtain ⟨y0,y6,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k26 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc o5 wax2 ut o0 m0 h.bi y1 h.q.he.2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k26 14 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc y8 y7 wax0 y6 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 15 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc y6 y7 ut wax0 o6 m0 h.bi y1 h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 16 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc y6 y7 ut high.w5 wax0 m0 h.bi y1 h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 h.q.he.2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 17 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 h.q.he.2 z
    ·rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k26 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 y8 ge8 y6 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 19 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 y6 ut ge8 o6 m0 h.bi y1 h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 y6 ut high.w5 ge8 m0 h.bi y1 h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 21 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 h.q.he.2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k26 22 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y1|⟨y1,o0⟩|y1
   ·exact _P fun z=>FQ.f17 _k26 23 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut y1 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k27 0 y1 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz o0 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7,k2⟩|⟨y0,y6,o5,o7,k2⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with o2|o2
       ·exact _P fun z=>FQ.f17 _k27 1 g0x0 high.eq g0x1 lm h.pay.floor av h.q.hL h.cz h.q.ha y2 y y1 y8 o2 h.bi y5 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k27 2 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 y2 y y1 o2 h.bi h.q.he.2 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 y0 u4)
    ·exact _P fun z=>FQ.f17 _k27 3 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL h.cz h.q.hv.1 y2 y y1 ut o5 o7 h.bi y0 h.q.he.2 high.w2 z
    ·rcases h.vCases with y3|⟨y3,y8,o9,m7,u8,k6⟩
     ·exact _P fun z=>FQ.f17 _k27 4 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha y6 y2 y y1 ut o7 h.bi y0 y3 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 0 y3 y8 h.q.hi o5 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k27 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y y1 ut y6 o7 h.bi y0 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k27 5 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y y1 ut y6 o7 h.bi y0 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y1|⟨y1,o0,o6⟩|y1
   ·exact _P fun z=>FQ.f17 _k27 6 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut y1 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k27 7 y1 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz o0 h.pay.pos y2 y g0x1 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k27 8 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y y1 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k27 9 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashG64x68p078beaa947:MixRules62 .psi 64 ⟨1679267813,1193952726,-1720828055,373218967,990131050,-1363334017,-280940196,0,44767992,1458679026,27723197,38736239,-527873361,100,50365977,0,10554982⟩ 38570102:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y4,y9,x0,u7⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9⟩
  ·rcases compatibleZero67x0 (mix) y4 (by decide) with ⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩
   ·exact _P fun z=>FQ.f15 _k15 10 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y9 u7 m0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k15 11 y4 ezr erz ue kwz h.q.hi h.pay.pole.1 y9 u7 un h.q.hc h.pay.pos m0 m8 h.bi z
  ·rcases compatibleZero67x1 (mix) y4 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o6⟩
   ·rcases h.fix with y0|⟨y0,y6,o5⟩
    ·rcases h.noGPay with y3|⟨y3,y8⟩|y3
     ·exact _P fun z=>FQ.f16 _k20 5 y4 y3 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o0 y9 ut az h.bi y0 z
     ·exact False.elim (FQ.f1 _k0 0 y3 y0)
     ·rcases h.zeros60 with ⟨y5,o8⟩|⟨y5,o8⟩|⟨y5,o8,m2,m4⟩|⟨y5,o8,m2,m4⟩|⟨y5,o8,m2,m4⟩|⟨y5,o8,m2,m4⟩|⟨y5,o8,m2,m4⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·exact _P fun z=>FQ.f16 _k20 6 y4 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y9 y3 h.bi h.limit o8 h.q.he.2 z
      ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
       ·exact False.elim (FQ.f1 _k0 0 o2 y0)
       ·exact False.elim (FQ.f3 _k2 0 o8 o2)
       ·exact _P fun z=>FQ.f16 _k20 7 y4 ez m2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o2 z
       ·exact _P fun z=>FQ.f16 _k20 8 y4 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k20 9 y4 h.q.hv.2 erz h.q.hL m5 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit re z
       ·exact _P fun z=>FQ.f16 _k20 10 y4 h.q.hv.2 m2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k20 11 y4 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k20 12 y4 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
      ·rcases h.zero66 with o2|o2|o2|o2
       ·exact False.elim (FQ.f1 _k0 0 o2 y0)
       ·exact False.elim (FQ.f3 _k2 0 o8 o2)
       ·rcases h.zero67plus with o1|o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k20 13 y4 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc o0 y9 m4 h.bi o1 o2 z
        ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k20 15 y4 h.q.hv.2 erz h.q.hL m6 o1 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o2 z
        ·exact _P fun z=>FQ.f16 _k20 16 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o2 z
        ·exact _P fun z=>FQ.f16 _k20 11 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k20 12 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k20 17 y4 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o0 y9 m4 h.bi o2 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k20 18 y4 ez h.q.hv.2 m2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 z
      ·rcases h.neg hz with o2|⟨o2,m5⟩
       ·rcases h.vCases with o1|⟨o1,m6,u6,u1,k8,p2⟩
        ·rcases h.zero67 with o4|o4|o4|⟨o4,m9⟩|o4|o4|o4
         ·exact False.elim (FQ.f1 _k0 0 o4 y0)
         ·exact False.elim (FQ.f3 _k2 0 o8 o4)
         ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,u2⟩|o3|o3|o3
          ·exact False.elim (FQ.f1 _k0 0 o3 y0)
          ·exact False.elim (FQ.f3 _k2 0 o8 o3)
          ·exact _P fun z=>FQ.f16 _k20 19 y4 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 o3 z
          ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f16 _k20 9 y4 h.q.hv.2 erz h.q.hL u2 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit re z
          ·exact _P fun z=>FQ.f16 _k20 20 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 z
          ·exact _P fun z=>FQ.f16 _k20 11 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f16 _k20 12 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
         ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,u2⟩|o3|o3|o3
          ·exact False.elim (FQ.f1 _k0 0 o3 y0)
          ·exact False.elim (FQ.f3 _k2 0 o8 o3)
          ·exact _P fun z=>FQ.f16 _k20 21 y4 erz h.q.hL m9 o4 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 o3 o1 re z
          ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f16 _k20 22 y4 ez erz h.q.hL u2 o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 z
          ·exact _P fun z=>FQ.f16 _k20 23 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k21 0 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k21 1 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
         ·exact _P fun z=>FQ.f16 _k21 2 y4 ez erz h.q.hL o4 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 hz.hw z
         ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,u2⟩|o3|o3|o3
          ·exact False.elim (FQ.f1 _k0 0 o3 y0)
          ·exact False.elim (FQ.f3 _k2 0 o8 o3)
          ·exact _P fun z=>FQ.f16 _k21 3 y4 erz h.q.hL o4 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o3 o1 re z
          ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f16 _k21 4 y4 ez erz h.q.hL u2 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k20 23 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k21 0 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k21 1 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
         ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,u2⟩|o3|o3|o3
          ·exact False.elim (FQ.f1 _k0 0 o3 y0)
          ·exact False.elim (FQ.f3 _k2 0 o8 o3)
          ·exact _P fun z=>FQ.f16 _k21 5 y4 erz h.q.hL o4 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o3 o1 re z
          ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f16 _k21 4 y4 ez erz h.q.hL u2 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k20 20 y4 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 z
          ·exact _P fun z=>FQ.f16 _k21 0 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
          ·exact _P fun z=>FQ.f16 _k21 1 y4 ez erz h.q.hL o3 h.cz h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit o1 hz.hw z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o1
         exact _P fun z=>FQ.f16 _k21 6 y1 m6 o1 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o2 h.q.hc vr o0 y9 m4 h.bi p2 z
       ·rcases h.zero67 with o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k21 7 y4 ezr h.q.hL o1 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o0 y9 h.bi h.limit o2 z
        ·exact _P fun z=>FQ.f16 _k21 8 y4 ezr ue h.q.hL m6 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o0 y9 h.bi h.limit o2 z
        ·exact _P fun z=>FQ.f16 _k21 9 y4 ezr h.q.hL o1 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc o0 y9 h.bi o2 z
        ·exact _P fun z=>FQ.f16 _k21 10 y4 ezr ue h.q.hL o1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o0 y9 h.bi h.limit o2 z
        ·exact _P fun z=>FQ.f16 _k21 11 y4 ezr ue h.q.hL o1 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o0 y9 h.bi h.limit o2 z
      ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
       ·exact False.elim (FQ.f1 _k0 0 o2 y0)
       ·exact False.elim (FQ.f3 _k2 0 o8 o2)
       ·rcases h.zero67plus with o1|o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k21 12 y4 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 o1 z
        ·exact _P fun z=>FQ.f16 _k20 14 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 13 y4 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 14 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 z
        ·exact _P fun z=>FQ.f16 _k21 15 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 16 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·rcases h.zero67plus with o1|o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k21 17 y4 ezr erz h.q.hL m5 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 re z
        ·exact _P fun z=>FQ.f16 _k20 8 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 18 y4 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 19 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 20 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit hz.hw z
        ·exact _P fun z=>FQ.f16 _k20 12 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 21 y4 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 hz.hw z
       ·rcases h.zero67plus with o1|o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k21 22 y4 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 re z
        ·exact _P fun z=>FQ.f16 _k20 8 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 18 y4 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 19 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 20 y4 h.q.hv.2 erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 16 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
       ·rcases h.zero67plus with o1|o1|o1|o1|⟨o1,m6⟩|o1|o1|o1
        ·exact False.elim (FQ.f1 _k0 0 o1 y0)
        ·exact False.elim (FQ.f3 _k2 0 o8 o1)
        ·exact _P fun z=>FQ.f16 _k21 23 y4 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc o0 y9 ut m4 h.bi y0 o1 re z
        ·exact _P fun z=>FQ.f16 _k20 8 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 18 y4 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 14 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut m4 h.bi y0 z
        ·exact _P fun z=>FQ.f16 _k21 15 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 16 y4 ez erz h.q.hL o1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 ut h.bi y0 h.limit z
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·rcases splitGap53 h.modT (by decide) (34) with y5|y5
      ·rcases step53 k (15) with o2|o2
       ·exact _P fun z=>FQ.f16 _k22 0 y4 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 y8 y5 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k22 1 y4 h.pay.floor ezr o2 erz ue h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc o0 y9 y8 h.bi re z
      ·exact _P fun z=>FQ.f16 _k22 2 y4 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc o0 y9 y5 h.bi z
   ·exact _P fun z=>FQ.f16 _k22 3 y4 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y9 o6 rb h.bi z
  ·rcases h.fix with y1|⟨y1,o0,o6⟩
   ·obtain ⟨y0,y6⟩:=compatibleZero67x2 (mix) y4 (by decide)
    rcases h.zeros60 with ⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y1)
    ·exact _P fun z=>FQ.f16 _k22 4 y4 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc y6 y9 ut rb h.bi y1 h.limit y8 z
    ·exact _P fun z=>FQ.f16 _k22 5 y4 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y9 ut m7 h.bi y1 h.limit z
    ·exact _P fun z=>FQ.f16 _k22 6 y4 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y6 y9 m7 h.bi h.limit h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k22 7 y4 ez h.q.hv.2 o9 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y6 y9 ut m7 h.bi y1 z
    ·exact _P fun z=>FQ.f16 _k22 8 y4 ezr ez uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y9 rb m7 h.bi h.limit z
    ·exact _P fun z=>FQ.f16 _k22 9 y4 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y9 m7 h.bi h.limit h.q.he.2 z
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x2 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k22 10 y4 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y8 y9 y6 h.bi z
  ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f8 _k7 1 y1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y4 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,y6⟩
    ·exact False.elim (FQ.f1 _k0 0 y1 y0)
    ·obtain ⟨y3,y8⟩:=compatibleZero67x3 (mix) y4 (by decide)
     exact _P fun z=>FQ.f16 _k22 11 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y9 y8 y4 y6 h.bi hz.hw z
   ·obtain ⟨y0,y6⟩:=compatibleZero67x3 (mix) y4 (by decide)
    exact _P fun z=>FQ.f16 _k22 12 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y9 y6 y4 y1 h.bi z
  ·rcases compatibleZero67x4 (mix) y4 (by decide) with ⟨y1,o0,o6⟩|⟨y1,o0,o6⟩|⟨y1,o0⟩
   ·exact _P fun z=>FQ.f15 _k15 12 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 13 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o0 o6 kz ut y9 y4 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k15 14 ez o0 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y9 y1 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y4,y9⟩|⟨y4,y9⟩|⟨y4,y9,x0⟩|⟨y4,y9,x0⟩|⟨y4,y9⟩
  ·rcases hf with y1|y1
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·exact _P fun z=>FQ.f16 _k22 13 y9 y6 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg y1 cm h.bi uk z
    ·exact _P fun z=>FQ.f16 _k22 14 y9 h.so h.q.hv.2 ie uv h.q.hL y0 h.pay.pole.1 h.cz h.pay.pos hg o5 ut y1 cm h.bi z
   ·rcases compatibleFar67x0 (costs53 mix hp) y4 (by decide) with ⟨y0,y6⟩|⟨y0,y6,o5⟩
    ·exact _P fun z=>FQ.f17 _k27 10 y9 y6 y1 h.so ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y4 cm h.bi z
    ·exact _P fun z=>FQ.f17 _k27 11 y9 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o5 y4 cm h.bi z
  ·rcases h.far1 hg more y4 with y1|y1
   ·obtain ⟨y0,y6,o5⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
    rcases hf with y3|y3
    ·exact _P fun z=>FQ.f16 _k22 15 y4 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg y9 o5 ut y3 cm h.bi z
    ·exact _P fun z=>FQ.f17 _k27 12 y4 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y9 o5 cm h.bi z
   ·rcases hf with y0|y0
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 1 y3 y1)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k22 16 y4 y8 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y9 m2 y1 ut y0 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k22 17 y4 y3 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y9 m2 y8 ut y0 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f16 _k22 18 y4 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y9 m2 ut y3 y8 y0 h.bi z
    ·rcases h.bucket hg with y3|⟨y3,y8⟩|⟨y3,y8⟩|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 1 y3 y1)
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k27 13 y4 y8 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y1 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k27 14 y4 y3 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y8 h.bi z
     ·obtain ⟨y5,o8,m2⟩:=compatibleFar67x1 (costs53 mix hp) y4 (by decide)
      exact _P fun z=>FQ.f17 _k27 15 y4 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y9 m2 y3 y8 h.bi z
  ·rcases id hp with y1|⟨y1,o0⟩|y1
   ·exact False.elim (FQ.f3 _k2 1 y4 y1)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact _P fun z=>FQ.f16 _k22 19 her ie uv h.q.hi h.cz o0 h.pay.pos hg o5 y4 ut x0 cm h.bi gr ef z
    ·exact False.elim (FQ.f3 _k2 2 y1 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y4 (by decide) with ⟨y0,y6,o5⟩|⟨y0,y6⟩
    ·exact False.elim (FQ.f3 _k2 2 y0 y1)
    ·exact _P fun z=>FQ.f17 _k27 16 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz y6 y1 x0 cm h.bi gr hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x3 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k27 17 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz x0 o0 y4 cm h.bi gr hw z
  ·obtain ⟨y1,o0⟩:=compatibleFar67x4 (costs53 mix hp) y4 (by decide)
   exact _P fun z=>FQ.f17 _k27 18 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz y9 o0 y4 cm h.bi gr hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p8:=h.pay.pole.1;have n1:=h.pay.pos;have n2:=h.q.he.1;have n4:=h.q.hv.1;have n5:=h.q.hv.2;have n6:=h.q.hc;have n8:=h.q.hi;have fn:=h.q.ha;have yb:=h.cz;have yc:=h.bi;have ye:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 14 ye av n8 p8 yb hL fn n4 n2 n6 n1 hg y8 wax1 hs y1 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8⟩:=eqn2
      exact _P fun z=>FQ.f17 _k27 19 ye n5 ie uv p8 yb hL n6 n1 hg o8 wax1 ut hs y1 yc y5 z
     ·obtain ⟨y5,o8⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 15 ye av n8 p8 yb fn n4 n2 n6 n1 hg m7 wax1 wax3 hs y1 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k27 20 ye n5 ie uv p8 yb n6 n1 hg m4 wax1 wax3 ut hs y1 yc y5 z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f2 _k1 3 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9,m7⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 16 ye av n8 p8 yb fn n4 n2 n6 n1 hg m7 wax1 hs y1 wax3 yc y3 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact _P fun z=>FQ.f17 _k27 21 g0x0 ye n5 ie uv p8 yb n6 n1 m4 wax1 ut hs wax3 y1 yc y0 z
     ·obtain ⟨y5,o8,m2,m4⟩:=eqn2
      exact False.elim (FQ.f2 _k1 4 hg y6 y5)
   ·rcases nu2 with y1|y1
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     exact _P fun z=>FQ.f18 _k30 17 g0x0 ye av n8 p8 yb un n2 n6 n1 rv ur hs y1 o9 wax2 lmu2 yc z
    ·obtain ⟨y3,y8,o9⟩:=eqn2
     exact _P fun z=>FQ.f16 _k22 20 g0x0 ye n8 p8 yb un n2 n6 n1 rv ur hs wax0 o9 wax2 yc z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y1|y1
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f19 _k31 8 hk y2 y ye av n8 p8 yb hL fn n4 n2 n1 g0x0 y1 y0 cm lmu2 yc z
    ·exact _P fun z=>FQ.f19 _k31 9 hk y2 y ye av n8 p8 yb fn n2 n1 g0x0 ur y1 y0 cm lmu2 yc uk z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,y6⟩
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 10 hk y2 y ye ie av n8 p8 yb un n2 n1 g0x0 y3 y1 cm lmu yc y0 z
     ·exact _P fun z=>FQ.f18 _k30 18 y2 y ye n5 ie uv p8 yb n1 g0x0 ut hs y1 y3 cm lmu2 yc y0 z
    ·rcases nu with y3|y3
     ·exact _P fun z=>FQ.f19 _k31 11 y2 y ye av n8 p8 yb h.q.hr un n2 n1 g0x0 rv hs y3 y1 cm lmu yc z
     ·exact _P fun z=>FQ.f18 _k30 19 y2 y ye n8 p8 yb n2 n1 g0x0 rv ur hs y0 y6 y1 y3 cm yc z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k27 22 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg o6 wax2 z
   ·obtain ⟨y1,o0⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (57) with y0|y0
    ·exact _P fun z=>FQ.f17 _k27 23 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg o0 wax1 y0 z
    ·rcases h.vCases with y3|⟨y3,y8,o9,m7,u8,k6⟩
     ·rcases h.uCases with y5|⟨y5,o8,m2,m4,u4⟩
      ·rcases step53 k (35) with o2|o2
       ·exact _P fun z=>FQ.f16 _k22 21 wax0 g0x0 y0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos o0 wax1 o2 y5 z
       ·exact _P fun z=>FQ.f16 _k22 22 wax0 g0x0 o2 y0 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos o0 wax1 h.bi y3 y5 z
      ·exact _P fun z=>FQ.f17 _k28 0 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos o8 m2 hg o0 wax1 h.bi y3 um z
     ·exact _P fun z=>FQ.f17 _k28 1 wax0 y8 y3 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg o0 wax1 h.bi k6 z
   ·obtain ⟨y1,o0,o6,m0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k28 2 wax0 high.eq h.so av h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg m0 wax3 h.bi z
   ·obtain ⟨y1,o0,o6⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y3|y3
     ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y3)
     ·rcases h.uCases with y5|⟨y5,o8,m2,m4,u4⟩
      ·exact _P fun z=>FQ.f18 _k30 20 wax0 high.eq y3 av la h.q.hL yn h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 o6 ya y0 y5 z
      ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 m2 hg y0 h.q.he.2)
    ·exact _P fun z=>FQ.f17 _k28 3 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o6 y0 ut h.bi z
   ·obtain ⟨y1,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7,k2⟩|⟨y0,y6,o5,o7,k2⟩
    ·rcases h.cash67 with y3|⟨y3,y8⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y3)
     ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with o2|o2
       ·rcases splitGap53 h.modT (by decide) (23) with o1|o1
        ·rcases step53 r (42) with o4|o4
         ·exact False.elim (FQ.f6 _k5 1 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o4)
         ·rcases h.uCases with o3|⟨o3,u2,k1,k7,k4⟩
          ·rcases step53 a (0) with m1|m1
           ·exact _P fun z=>FQ.f17 _k28 4 y1 g0x0 high.eq o4 h.q.hi h.cz wax1 h.q.hc o6 wax2 y8 o1 o2 h.bi m1 y5 o3 z
           ·exact _P fun z=>FQ.f17 _k28 5 wax0 g0x0 high.eq lm m1 o4 h.cz wax1 h.q.hc o6 wax2 y8 o1 o2 h.bi y5 o3 z
          ·exact False.elim (FQ.f6 _k5 2 lm h.q.hv.2 h.q.hv.1 k1 hg o2 h.q.he.2)
        ·rcases step53 p (27) with o4|o4
         ·rcases step53 r (42) with o3|o3
          ·exact False.elim (FQ.f6 _k5 1 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o3)
          ·rcases h.uCases with m1|⟨m1,p3,k9,p4,p5⟩
           ·rcases step53 T (99) with m3|m3
            ·rcases splitGap53 h.modT (by decide) (24) with d10x0|d10x0
             ·exact False.elim (FQ.f11 _k10 5 wax0 high.eq g0x0 lm o3 ie h.q.hv.1 un y8 o2 d10x0 o4)
             ·exact False.elim (FQ.f2 _k1 5 un d10x0 m3)
            ·rcases step53 k (52) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 6 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d10x0)
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact _P fun z=>FQ.f17 _k28 6 wax0 g0x0 high.eq h.pay.floor o3 d10x0 m3 h.cz wax1 h.q.hc o6 wax2 o2 d11x0 y5 m1 o4 z
              ·exact _P fun z=>FQ.f17 _k28 7 wax0 g0x0 high.eq h.pay.floor d11x0 o3 d10x0 h.cz wax1 h.q.hc o6 wax2 y8 o2 h.bi y5 m1 z
           ·exact False.elim (FQ.f6 _k5 2 lm h.q.hv.2 h.q.hv.1 k9 hg o2 h.q.he.2)
         ·rcases step53 w (85) with o3|o3
          ·exact _P fun z=>FQ.f17 _k28 8 wax0 high.eq h.pay.floor av h.q.hi h.cz wax1 h.q.ha h.q.hc hg o6 wax2 o1 o2 h.bi y5 o3 z
          ·rcases h.uCases with m1|⟨m1,p3,k9,p4,p5⟩
           ·rcases step53 k (52) with m3|m3
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 6 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 m3)
            ·rcases step53 T (96) with d10x0|d10x0
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact _P fun z=>FQ.f17 _k28 9 g0x0 high.eq lm m3 o3 h.cz wax1 h.q.hc o6 wax2 y8 o2 d11x0 d10x0 y5 m1 h.q.he.2 z
              ·exact _P fun z=>FQ.f17 _k28 10 y1 g0x0 high.eq d11x0 m3 o3 ie h.cz wax1 h.q.hc o6 wax2 y8 h.bi d10x0 y5 m1 z
             ·rcases step53 b (0) with d11x0|d11x0
              ·exact _P fun z=>FQ.f17 _k28 11 g0x0 high.eq lm o4 m3 o3 d10x0 h.cz wax1 h.q.hc o6 wax2 o2 d11x0 y5 m1 h.q.he.2 z
              ·exact _P fun z=>FQ.f17 _k28 12 y1 g0x0 high.eq d11x0 o4 m3 o3 ie h.cz wax1 h.q.hc o6 wax2 y8 h.bi y5 m1 z
           ·exact False.elim (FQ.f6 _k5 2 lm h.q.hv.2 h.q.hv.1 k9 hg o2 h.q.he.2)
       ·rcases h.uCases with o1|⟨o1,m6,u6,u1,k8⟩
        ·rcases step53 p (48) with o4|o4
         ·rcases step53 T (84) with o3|o3
          ·rcases step53 k (53) with m1|m1
           ·exact False.elim (FQ.f11 _k10 7 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 y8 m1 o4 o3)
           ·exact _P fun z=>FQ.f17 _k28 13 wax0 g0x0 high.eq h.pay.floor m1 ie h.cz wax1 h.q.hc o6 wax2 y8 h.bi o3 y5 o1 o4 z
          ·rcases step53 k (53) with m1|m1
           ·exact _P fun z=>FQ.f17 _k28 14 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc o6 wax2 o2 high.w5 y8 h.bi m1 o1 z
           ·exact _P fun z=>FQ.f17 _k28 15 wax0 g0x0 high.eq h.pay.floor m1 ie h.cz wax1 h.q.hc o6 wax2 o2 y8 h.bi y5 o1 o4 z
         ·rcases step53 k (53) with o3|o3
          ·exact _P fun z=>FQ.f17 _k28 16 wax0 g0x0 high.eq o4 ie h.cz wax1 h.q.hv.1 h.q.hc o6 wax2 o2 high.w5 y8 h.bi o3 o1 z
          ·exact _P fun z=>FQ.f17 _k28 17 wax0 g0x0 high.eq h.pay.floor o3 h.q.hi h.cz wax1 h.q.he.1 h.q.hc o6 wax2 o2 y8 h.bi y5 o1 z
        ·rcases step53 k (53) with o4|o4
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o3|o3
          ·exact False.elim (FQ.f9 _k8 1 wax0 high.eq g0x0 lm ie h.q.hv.1 o2 o3 o4 ay)
          ·rcases step53 r (44) with m1|m1
           ·exact False.elim (FQ.f7 _k6 0 lm ie h.q.hv.1 hg o3 o2 ya m1)
           ·exact _P fun z=>FQ.f17 _k28 18 wax0 g0x0 high.eq h.pay.floor m1 ie h.cz wax1 h.q.hc o6 wax2 high.w5 y8 h.bi y5 o4 um z
         ·exact _P fun z=>FQ.f17 _k28 19 wax0 g0x0 high.eq h.pay.floor o4 h.q.hi h.cz wax1 h.q.he.1 h.q.hc u6 o6 wax2 y8 h.bi y5 um z
      ·exact False.elim (FQ.f1 _k0 0 y0 u4)
    ·rcases splitGap53 h.q.hp (by decide) (20) with y3|y3
     ·exact False.elim (FQ.f6 _k5 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg y3 h.q.he.2)
     ·rcases step53 r (42) with y5|y5
      ·exact False.elim (FQ.f5 _k4 0 high.eq y6 h.q.ha hg y3 y5)
      ·rcases h.vCases with o2|⟨o2,m5,u3,u0,k5,p0⟩
       ·rcases step53 p (185) with o1|o1
        ·rcases splitGap53 h.q.hp (by decide) (21) with o4|o4
         ·rcases step53 p (158) with o3|o3
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 8 wax0 high.eq g0x0 h.q.hv.2 y6 h.q.hv.1 o7 o4 h.q.he.2 o3)
          ·rcases step53 k (53) with m1|m1
           ·exact _P fun z=>FQ.f17 _k28 20 wax0 g0x0 high.eq o3 y5 h.cz wax1 h.q.hc o6 wax2 ut o5 o4 h.bi y0 o2 m1 z
           ·exact _P fun z=>FQ.f17 _k28 21 y1 g0x0 m1 h.cz wax1 h.q.ha h.q.hc o6 wax2 ut o7 o4 h.bi y0 o2 h.q.he.2 o1 z
         ·exact _P fun z=>FQ.f17 _k28 22 wax0 g0x0 high.eq y6 h.q.hi h.cz wax1 h.q.he.1 h.q.hc o6 wax2 o4 ut o7 h.bi y0 o2 z
        ·rcases splitGap53 h.q.hp (by decide) (21) with o4|o4
         ·exact _P fun z=>FQ.f17 _k28 23 wax0 g0x0 high.eq o1 y5 h.cz wax1 h.q.hc o6 wax2 ut o5 o7 o4 h.bi y0 o2 z
         ·exact _P fun z=>FQ.f17 _k29 0 wax0 g0x0 high.eq o1 y6 h.q.hi h.cz wax1 h.q.he.1 h.q.hc o6 wax2 o4 ut h.bi y0 o2 z
       ·exact _P fun z=>FQ.f17 _k29 1 wax0 g0x0 m5 o2 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc o6 wax2 o7 h.bi p0 high.w2 z
    ·rcases h.vCases with y3|⟨y3,y8,o9,m7,u8,k6⟩
     ·rcases step53 b (0) with y5|y5
      ·rcases step53 k (53) with o2|o2
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 9 wax0 high.eq g0x0 lm y6 y3 o2 h.q.he.2)
       ·exact _P fun z=>FQ.f17 _k29 2 wax0 g0x0 high.eq o2 h.q.hi h.cz wax1 h.q.ha h.q.hc o6 wax2 ut o7 y5 y0 y3 h.q.he.2 z
      ·exact False.elim (FQ.f4 _k3 0 y5 y6 h.bi y3 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 0 y3 y8 h.q.hi o5 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k29 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o6 wax2 ut y6 o7 h.bi y0 z
    ·exact _P fun z=>FQ.f17 _k29 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o6 wax2 ut y6 o7 h.bi y0 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k29 4 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc y8 y7 wax0 y6 h.bi high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 5 g0x0 high.eq ie h.q.hL o0 h.cz h.q.hv.1 h.q.hc y6 y7 ut wax0 o6 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc y6 y7 ut high.w5 wax0 m0 h.bi y1 h.q.he.2 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y6 y7 ut wax0 o0 m0 h.bi y1 z
    ·rcases h.mains60 high with ⟨y1,o0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0⟩|⟨y1,o0,o6,m0,m8⟩|⟨y1,o0,o6,m0,m8⟩
     ·rcases h.cash67 with y0|⟨y0,y6⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y0)
      ·obtain ⟨y3,y8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k29 8 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 y8 ge8 y6 h.bi high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 9 g0x0 high.eq ie h.q.hL o0 h.cz h.q.hv.1 h.q.hc wax1 y6 ut ge8 o6 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hc wax1 y6 ut high.w5 ge8 m0 h.bi y1 high.w2 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 z
     ·obtain ⟨y0,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k29 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 y6 ut ge8 o0 m0 h.bi y1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y1|⟨y1,o0⟩|y1
   ·exact _P fun z=>FQ.f17 _k29 12 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y y1 h.bi z
   ·exact _P fun z=>FQ.f17 _k29 13 y1 g0x0 high.eq g0x1 h.so av h.q.hi h.pay.pole.1 h.cz o0 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y h.bi z
   ·rcases h.vCases with y0|⟨y0,y6,o5,o7,k2,p6⟩
    ·rcases h.mains60 high with ⟨y3,y8⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7⟩|⟨y3,y8,o9,m7,u8⟩|⟨y3,y8,o9,m7,u8⟩
     ·rcases h.cash67 with y5|⟨y5,o8⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y5)
      ·exact _P fun z=>FQ.f17 _k29 14 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.cz h.q.he.1 y2 y y1 o8 h.bi y0 high.w2 z
     ·exact _P fun z=>FQ.f17 _k29 15 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL y8 h.cz h.q.hv.1 y2 y y1 ut m7 h.bi y3 h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f17 _k29 16 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha y8 y2 y y1 ut m7 h.bi y3 y0 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k29 17 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y1 ut y8 m7 h.bi y3 z
     ·exact _P fun z=>FQ.f17 _k29 17 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y1 ut y8 m7 h.bi y3 z
    ·exact _P fun z=>FQ.f17 _k29 18 g0x0 y6 y0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.pay.pole.1 h.cz y2 y y1 h.bi p6 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y1|⟨y1,o0,o6⟩|y1
   ·exact _P fun z=>FQ.f17 _k29 19 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 y1 h.bi z
   ·exact _P fun z=>FQ.f17 _k29 20 g0x0 high.eq lm h.so av h.q.hi h.pay.pole.1 h.cz o0 h.q.ha h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f17 _k29 21 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un y2 y y1 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k29 22 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 z
theorem cashE64x68p168e2824f5:EvenRules53 64 ⟨852798490,20939660,-907043819,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with y1|y1|y1
  ·rcases h.zeros60 with ⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩|⟨y0,y6,o5,o7⟩
   ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 0 y1 ezr ez h.so av h.q.hc h.pay.pos h.q.hv.1 y0 az y3 h.bi ay z
    ·rcases step53 r (0) with y5|y5
     ·rcases step53 k (-1) with o2|o2
      ·exact _P fun z=>FQ.f13 _k12 1 y1 ez h.so yn h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 y3 o2 z
      ·exact _P fun z=>FQ.f13 _k12 2 y1 ezr o2 yn h.q.hi h.q.hc h.pay.pos un h.q.he.1 y3 h.bi y5 z
     ·rcases step53 e (0) with o2|o2
      ·rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
       ·exact False.elim (FQ.f2 _k1 6 y5 o1 o2)
       ·exact _P fun z=>FQ.f13 _k12 3 y1 h.so h.q.hv.2 h.q.hc h.pay.pos h.q.hv.1 un o1 y3 az h.bi o2 ay z
      ·exact _P fun z=>FQ.f13 _k12 4 y1 ez o2 h.so erz h.q.hc h.pay.pos h.q.hv.1 un y3 az h.bi ay z
   ·rcases step53 r (0) with y3|y3
    ·rcases step53 k (-1) with y5|y5
     ·exact _P fun z=>FQ.f13 _k12 5 y1 ez h.so h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 y5 y6 ay z
     ·exact _P fun z=>FQ.f13 _k12 6 y1 ezr y5 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un h.q.he.1 h.bi y3 z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
     ·exact _P fun z=>FQ.f13 _k12 7 y1 ezr y3 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un y5 h.bi y6 ay z
     ·rcases step53 e (0) with o2|o2
      ·rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
       ·exact False.elim (FQ.f2 _k1 6 y3 o1 o2)
       ·exact _P fun z=>FQ.f13 _k12 8 y1 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un o1 h.bi y6 o2 ay z
      ·exact _P fun z=>FQ.f13 _k12 9 y1 ez o2 h.so erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y6 ay z
   ·rcases step53 k (0) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 10 y1 ez h.so y6 o5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y3 ay z
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·exact _P fun z=>FQ.f13 _k12 11 y1 y3 h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un az o2 h.bi y5 h.q.he.2 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 y1 ez y3 h.so h.pay.pole.1 h.q.hc h.pay.pos un o2 h.bi y5 h.q.he.2 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      exact _P fun z=>FQ.f13 _k12 13 y5 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw z
   ·rcases step53 k (0) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 10 y1 ez h.so y6 o5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y3 ay z
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·exact _P fun z=>FQ.f13 _k12 14 y1 ez y3 erz h.pay.pole.1 h.q.hc h.pay.pos un az o2 h.bi y5 ay z
      ·exact _P fun z=>FQ.f13 _k12 15 y1 ez y3 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un o2 h.bi y5 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      exact _P fun z=>FQ.f13 _k12 13 y5 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw z
   ·rcases step53 k (0) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 10 y1 ez h.so y6 o5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y3 ay z
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·exact _P fun z=>FQ.f13 _k12 11 y1 y3 h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un az o2 h.bi y5 h.q.he.2 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 y1 ez y3 h.so h.pay.pole.1 h.q.hc h.pay.pos un o2 h.bi y5 h.q.he.2 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      exact _P fun z=>FQ.f13 _k12 13 y5 ve h.q.hv.2 yn h.pay.pole.1 h.q.hc h.pay.pos un vr kz h.bi vw z
   ·rcases step53 k (0) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 10 y1 ez h.so y6 o5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y3 ay z
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o2|o2
      ·exact _P fun z=>FQ.f13 _k12 16 y1 ez y3 y6 h.pay.pole.1 h.q.hc un o7 o2 h.bi y5 h.q.he.2 ay z
      ·exact _P fun z=>FQ.f13 _k12 12 y1 ez y3 h.so h.pay.pole.1 h.q.hc h.pay.pos un o2 h.bi y5 h.q.he.2 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
      exact _P fun z=>FQ.f13 _k12 17 y5 ve o8 y6 h.q.hv.2 yn h.pay.pole.1 h.q.hc un vr kz o7 h.bi z
   ·rcases step53 a (2) with y3|y3
    ·exact _P fun z=>FQ.f13 _k12 18 y1 ez h.so y6 h.q.hv.2 o5 h.pay.pole.1 h.q.hc un o7 h.bi ay y3 z
    ·rcases step53 k (0) with y5|y5
     ·exact _P fun z=>FQ.f13 _k12 19 y1 ez y3 h.so y6 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi y5 ay z
     ·exact _P fun z=>FQ.f13 _k12 20 y1 ez y5 y3 h.so y6 h.pay.pole.1 h.q.hc h.pay.pos un o7 h.bi ay z
  ·exact _P fun z=>FQ.f13 _k12 21 h.pay.floor h.so h.q.hv.2 erz h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 y1 az h.bi ay z
  ·exact _P fun z=>FQ.f13 _k12 22 ez h.so kwz yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un y1 h.bi h.q.he.2 z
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with y1|y1
  ·rcases step53 k (42) with y0|y0
   ·rcases splitMultiple53 hb0 (by decide) (2) with y3|y3
    ·exact False.elim (FQ.f9 _k8 2 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y3 y1 h.q.he.2)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 10 lm h.q.hv.2 h.q.hv.1 h.q.ha high.w5 y3 y1 y0 h.q.he.2)
   ·rcases step53 r (42) with y3|y3
    ·exact False.elim (FQ.f6 _k5 4 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg y3)
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases h.bucket hg with o2|⟨o2,m5⟩|⟨o2,m5⟩|⟨o2,m5⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨o1,m6⟩|o1|⟨o1,m6,u6,u1⟩|⟨o1,m6,u6,u1⟩
       ·rcases h.cash67 with o4|⟨o4,m9⟩
        ·exact False.elim (FQ.f1 _k0 0 o1 o4)
        ·rcases splitGap53 h.modT (by decide) (1) with o3|o3
         ·rcases splitMultiple53 hb0 (by decide) (2) with m1|m1
          ·exact False.elim (FQ.f6 _k5 5 high.eq y0 h.q.ha hg m1 y1 h.q.he.2)
          ·exact _P fun z=>FQ.f14 _k13 1 o2 high.eq lm y3 h.q.hv.2 h.q.hc un m1 m9 o3 y1 h.bi y5 ay z
         ·rcases splitMultiple53 hb0 (by decide) (2) with m1|m1
          ·exact False.elim (FQ.f6 _k5 5 high.eq y0 h.q.ha hg m1 y1 h.q.he.2)
          ·rcases step53 T (99) with m3|m3
           ·rcases step53 p (15) with d10x0|d10x0
            ·exact False.elim (FQ.f11 _k10 11 o2 high.eq lm y3 ie h.q.hv.1 un m1 m9 y1 m3 d10x0)
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact False.elim (FQ.f8 _k7 5 high.eq o2 lm h.q.hv.2 ie h.q.hv.1 m1 d11x0)
             ·exact _P fun z=>FQ.f14 _k13 2 o2 high.eq lm h.pay.floor y3 d11x0 h.q.hc un m9 y1 h.bi m3 y5 ay z
           ·rcases step53 k (52) with d10x0|d10x0
            ·exact False.elim (FQ.f8 _k7 5 high.eq o2 lm h.q.hv.2 ie h.q.hv.1 m1 d10x0)
            ·rcases splitGap53 h.modT (by decide) (25) with d11x0|d11x0
             ·exact _P fun z=>FQ.f14 _k13 3 o2 high.eq lm h.pay.floor y3 d10x0 h.q.hc un m9 d11x0 y1 h.bi y5 ay z
             ·exact _P fun z=>FQ.f14 _k13 4 o2 high.eq lm h.pay.floor y3 d10x0 h.q.hv.2 h.q.hc un d11x0 y1 h.bi y5 ay z
       ·rcases h.mains60 high.toHigh53 with ⟨o4,m9⟩|⟨o4,m9,k0,u9⟩|⟨o4,m9,k0,u9⟩|⟨o4,m9,k0,u9,k3⟩|⟨o4,m9,k0,u9,k3⟩
        ·rcases h.cash67 with o3|⟨o3,u2⟩
         ·exact False.elim (FQ.f1 _k0 0 o4 o3)
         ·rcases step53 T (3) with m1|m1
          ·rcases step53 b (0) with m3|m3
           ·rcases splitGap53 h.modT (by decide) (0) with d10x0|d10x0
            ·exact False.elim (FQ.f4 _k3 1 av h.q.hv.1 o4 d10x0 o1)
            ·exact False.elim (FQ.f2 _k1 7 un d10x0 m1)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f6 _k5 5 high.eq y0 h.q.ha hg d10x0 y1 h.q.he.2)
            ·exact _P fun z=>FQ.f14 _k13 5 o2 high.eq m3 y3 yn h.q.hc un d10x0 u2 y1 h.bi m1 y5 o1 z
          ·rcases splitMultiple53 hb0 (by decide) (2) with m3|m3
           ·exact False.elim (FQ.f6 _k5 5 high.eq y0 h.q.ha hg m3 y1 h.q.he.2)
           ·exact _P fun z=>FQ.f14 _k13 6 o2 high.eq h.pay.floor y3 h.q.hv.2 yn h.q.hc un m3 u2 y1 h.bi y5 o1 z
        ·rcases splitMultiple53 hb0 (by decide) (2) with o3|o3
         ·exact False.elim (FQ.f6 _k5 5 high.eq y0 h.q.ha hg o3 y1 h.q.he.2)
         ·exact _P fun z=>FQ.f14 _k13 7 o2 high.eq y3 h.q.hv.2 yn h.pay.pole.1 h.q.hc un o3 u9 y1 h.bi y5 o1 z
        ·rcases step53 b (0) with o3|o3
         ·rcases splitMultiple53 hb0 (by decide) (2) with m1|m1
          ·exact False.elim (FQ.f8 _k7 6 high.eq y0 h.q.hi hg m1 k0 y5 h.q.he.2 o1)
          ·exact _P fun z=>FQ.f14 _k13 8 o2 high.eq lm y3 yn h.q.hi h.pay.pole.1 h.q.hc un m1 u9 y1 o3 y5 z
         ·exact False.elim (FQ.f4 _k3 0 o3 m9 h.bi y5 h.q.he.2)
        ·exact False.elim (FQ.f5 _k4 1 high.eq o2 y3 m9 y1 o1)
        ·exact False.elim (FQ.f5 _k4 1 high.eq o2 y3 m9 y1 o1)
       ·exact False.elim (FQ.f7 _k6 1 high.eq h.q.hv.2 h.q.hv.1 m6 hg u6 y1 h.q.he.2)
       ·exact False.elim (FQ.f6 _k5 6 lm h.q.hv.2 h.q.hv.1 m6 hg y1 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 7 o2 lm h.q.hv.2 h.q.hv.1 h.q.ha y1 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 8 o2 lm h.q.hv.2 h.q.hv.1 h.q.ha y1 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 9 lm h.q.hv.2 h.q.hv.1 h.q.ha o2 y1 h.q.he.2)
     ·exact False.elim (FQ.f7 _k6 2 y5 high.eq o8 h.q.hv.2 hg y1 h.q.he.2 high.w2)
  ·rcases h.bucket hg with y0|⟨y0,y6⟩|⟨y0,y6⟩|⟨y0,y6⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with y3|y3
    ·rcases splitGap53 h.q.hp (by decide) (25) with y5|y5
     ·exact _P fun z=>FQ.f14 _k13 9 high.eq ie la yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.ha hg y3 y5 h.bi z
     ·rcases h.highCash64 high.toHigh53 with ⟨o2,m5⟩|o2|⟨o2,m5,u3,u0⟩|⟨o2,m5,u3,u0⟩
      ·rcases splitGap53 h.modT (by decide) (0) with o1|o1
       ·exact _P fun z=>FQ.f14 _k13 10 high.eq h.so ie av h.q.hc h.pay.pos h.q.hv.1 h.q.he.1 o2 hg y3 o1 h.bi ay z
       ·rcases step53 k (38) with o4|o4
        ·exact _P fun z=>FQ.f14 _k13 11 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg y5 o1 h.bi o4 z
        ·rcases h.vCases with o3|⟨o3,u2,k1,k7,k4,p7⟩
         ·exact _P fun z=>FQ.f14 _k13 12 y0 high.eq o4 h.so h.q.hi h.q.hc h.pay.pos un h.q.he.1 y3 o1 h.bi o3 ay z
         ·exact False.elim (FQ.f1 _k0 0 o2 k4)
      ·rcases step53 k (38) with o1|o1
       ·exact _P fun z=>FQ.f14 _k13 13 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg y5 ut h.bi o1 z
       ·exact _P fun z=>FQ.f14 _k13 14 y0 high.eq o1 ie yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un y5 y3 h.bi o2 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o1|o1
       ·exact False.elim (FQ.f2 _k1 8 m5 o1 ay)
       ·rcases step53 r (52) with o4|o4
        ·exact False.elim (FQ.f9 _k8 3 high.eq h.so ie h.b0 h.q.hv.1 m5 hg y5 y3 o4)
        ·rcases splitGap53 h.q.hp (by decide) (26) with o3|o3
         ·exact _P fun z=>FQ.f14 _k13 15 y0 high.eq o4 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un y3 o3 h.bi ay z
         ·exact _P fun z=>FQ.f14 _k13 16 y0 high.eq h.so ie h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 o3 y3 h.bi ay z
      ·exact _P fun z=>FQ.f14 _k13 17 high.eq h.pay.floor h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.q.hv.1 un hg y3 u3 h.bi h.q.he.2 ay z
    ·rcases h.vCases with y5|⟨y5,o8,m2,m4,u4,u5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨o2,m5⟩|⟨o2,m5,u3,u0⟩|⟨o2,m5,u3,u0⟩|⟨o2,m5,u3,u0,k5⟩|⟨o2,m5,u3,u0,k5⟩
      ·rcases h.cash67 with o1|⟨o1,m6⟩
       ·exact False.elim (FQ.f1 _k0 0 o2 o1)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o4|o4
        ·rcases step53 k (53) with o3|o3
         ·exact False.elim (FQ.f9 _k8 4 high.eq y0 lm ie h.q.hv.1 y1 y3 o4 o3 ay)
         ·exact _P fun z=>FQ.f14 _k13 18 y0 high.eq lm h.pay.floor o3 ie h.q.hc un h.q.he.1 m6 o4 h.bi y5 ay z
        ·rcases splitGap53 h.q.hp (by decide) (22) with o3|o3
         ·rcases splitGap53 h.modT (by decide) (22) with m1|m1
          ·rcases step53 r (44) with m3|m3
           ·exact False.elim (FQ.f7 _k6 3 lm ie h.q.hv.1 hg o4 y1 ya m3)
           ·exact _P fun z=>FQ.f14 _k13 19 y0 high.eq m3 ie h.q.hc un high.w5 y3 m6 m1 o3 h.bi y5 ay z
          ·rcases step53 p (23) with m3|m3
           ·rcases step53 a (4) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 12 high.eq y0 h.pay.floor h.q.hv.2 ie h.q.hv.1 y1 y3 d10x0 m3)
            ·rcases step53 p (13) with d11x0|d11x0
             ·rcases step53 T (96) with d12x0|d12x0
              ·exact False.elim (FQ.f11 _k10 13 y0 high.eq h.pay.floor ie h.q.hv.1 un y1 high.w5 y3 m6 d12x0 d11x0)
              ·rcases splitGap53 h.modT (by decide) (24) with d13x0|d13x0
               ·exact False.elim (FQ.f11 _k10 14 y0 high.eq h.pay.floor d10x0 d12x0 ie h.q.hv.1 high.w5 y3 m6 d13x0 d11x0)
               ·rcases step53 k (52) with d14x0|d14x0
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 15 y0 h.q.hv.2 ie h.q.hv.1 y1 high.w5 y3 d14x0)
                ·rcases step53 w (88) with d15x0|d15x0
                 ·exact _P fun z=>FQ.f14 _k13 20 high.eq h.pay.floor d10x0 d14x0 ie h.q.hc un hg o4 d13x0 h.bi d11x0 y5 d15x0 z
                 ·exact False.elim (FQ.f6 _k5 10 y0 d15x0 h.q.hv.2 h.q.hv.1 high.w5 o3 h.q.he.2)
             ·rcases step53 T (95) with d12x0|d12x0
              ·rcases splitGap53 h.modT (by decide) (23) with d13x0|d13x0
               ·exact False.elim (FQ.f11 _k10 16 y0 high.eq d10x0 ie h.q.hv.1 un high.w5 y3 m6 o3 d13x0 m3)
               ·exact False.elim (FQ.f2 _k1 9 un d13x0 d12x0)
              ·rcases step53 k (52) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 15 y0 h.q.hv.2 ie h.q.hv.1 y1 high.w5 y3 d13x0)
               ·rcases splitGap53 h.modT (by decide) (24) with d14x0|d14x0
                ·rcases step53 r (44) with d15x0|d15x0
                 ·exact False.elim (FQ.f6 _k5 11 lm d10x0 ie h.q.hv.1 hg y1 d15x0)
                 ·rcases step53 p (17) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x10:=0) _k10 17 high.eq y0 h.pay.floor d15x0 d13x0 un high.w5 m6 o3 d14x0 d16x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·exact _P fun z=>FQ.f14 _k13 21 high.eq h.pay.floor d10x0 d15x0 d13x0 d12x0 h.q.hc un hg o4 high.w5 o3 d17x0 y5 z
                   ·rcases step53 w (88) with d18x0|d18x0
                    ·exact False.elim (FQ.f11 (x10:=0) _k10 18 d17x0 d10x0 d15x0 d13x0 un m6 o3 d14x0 h.bi d18x0 m3)
                    ·exact False.elim (FQ.f6 _k5 10 y0 d18x0 h.q.hv.2 h.q.hv.1 high.w5 o3 h.q.he.2)
                ·rcases step53 p (15) with d15x0|d15x0
                 ·rcases step53 w (88) with d16x0|d16x0
                  ·exact _P fun z=>FQ.f14 _k13 22 high.eq h.pay.floor d11x0 d10x0 d13x0 h.q.hc un hg o4 d14x0 o3 h.bi y5 d16x0 z
                  ·exact False.elim (FQ.f6 _k5 10 y0 d16x0 h.q.hv.2 h.q.hv.1 high.w5 o3 h.q.he.2)
                 ·rcases step53 r (44) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 _k5 11 lm d10x0 ie h.q.hv.1 hg y1 d16x0)
                  ·rcases step53 w (88) with d17x0|d17x0
                   ·exact _P fun z=>FQ.f14 _k13 23 h.pay.floor d15x0 d10x0 d16x0 d13x0 h.q.hc un hg o4 d14x0 o3 h.bi y5 d17x0 z
                   ·exact False.elim (FQ.f6 _k5 10 y0 d17x0 h.q.hv.2 h.q.hv.1 high.w5 o3 h.q.he.2)
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact False.elim (FQ.f7 _k6 3 lm ie h.q.hv.1 hg o4 y1 ya d10x0)
            ·rcases splitGap53 h.modT (by decide) (23) with d11x0|d11x0
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 19 y0 d10x0 h.q.hv.2 ie h.q.hv.1 high.w5 y3 d12x0)
              ·exact _P fun z=>FQ.f14 _k14 0 y0 high.eq d10x0 d12x0 h.q.hc un o4 high.w5 y3 m6 d11x0 o3 h.bi y5 z
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 19 y0 d10x0 h.q.hv.2 ie h.q.hv.1 high.w5 y3 d12x0)
              ·exact _P fun z=>FQ.f14 _k14 1 y0 high.eq m3 d10x0 d12x0 h.q.hv.2 h.q.hc un d11x0 high.w5 o3 h.bi y5 ay z
         ·rcases step53 p (47) with m1|m1
          ·rcases step53 a (6) with m3|m3
           ·exact _P fun z=>FQ.f14 _k14 2 y0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un o3 y3 m6 h.bi m1 ay m3 z
           ·rcases step53 T (83) with d10x0|d10x0
            ·exact False.elim (FQ.f11 _k10 20 y0 high.eq h.pay.floor m3 ie h.q.hv.1 un high.w5 y3 m6 d10x0 m1)
            ·rcases step53 p (45) with d11x0|d11x0
             ·rcases step53 k (53) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 y0 h.q.hv.2 ie h.q.hv.1 o3 high.w5 y3 d12x0)
              ·exact _P fun z=>FQ.f14 _k14 3 y0 high.eq h.pay.floor d12x0 ie h.q.hc un high.w5 y3 m6 h.bi d11x0 y5 ay z
             ·rcases step53 k (53) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 y0 h.q.hv.2 ie h.q.hv.1 o3 high.w5 y3 d12x0)
              ·exact _P fun z=>FQ.f14 _k14 4 y0 high.eq h.pay.floor d12x0 d10x0 ie h.q.hc un high.w5 m6 h.bi m1 y5 ay z
          ·rcases step53 k (53) with m3|m3
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 21 y0 h.q.hv.2 ie h.q.hv.1 o3 high.w5 y3 m3)
           ·exact _P fun z=>FQ.f14 _k14 5 y0 high.eq h.pay.floor m3 ie h.q.hc un h.q.he.1 o3 high.w5 m6 h.bi y5 ay z
      ·exact _P fun z=>FQ.f14 _k14 6 y0 high.eq ie m5 h.pay.pole.1 h.q.hc un h.q.he.1 y1 y3 u0 h.bi y5 ay z
      ·rcases h.highCash64 high.toHigh53 with ⟨o1,m6⟩|o1|⟨o1,m6,u6,u1⟩|⟨o1,m6,u6,u1⟩
       ·exact False.elim (FQ.f1 _k0 0 o1 o2)
       ·exact False.elim (FQ.f7 _k6 4 high.eq y0 h.q.hi m5 y1 u3 y5 o1)
       ·exact _P fun z=>FQ.f14 _k14 7 y0 high.eq h.q.hi h.pay.pole.1 h.q.hc un m5 y1 y3 u6 u1 h.bi y5 ay z
       ·rcases step53 b (0) with o4|o4
        ·rcases step53 a (18) with o3|o3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with m1|m1
          ·rcases splitGap53 h.q.hp (by decide) (25) with m3|m3
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact _P fun z=>FQ.f14 _k14 8 y0 high.eq h.q.hi h.pay.pole.1 h.q.hc un m5 high.w5 y3 u1 o4 y5 d13x0 ay z
               ·exact _P fun z=>FQ.f14 _k14 9 y0 high.eq d13x0 h.q.hi h.pay.pole.1 h.q.hc un m5 high.w5 u1 d12x0 o4 y5 ay z
              ·exact _P fun z=>FQ.f14 _k14 10 y0 high.eq h.q.hi h.pay.pole.1 h.q.hc un m5 d12x0 y3 u1 d11x0 o4 y5 ay z
             ·rcases step53 r (50) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 22 high.eq m5 hg d11x0 high.w5 ya y5 d12x0 h.q.he.2)
              ·exact _P fun z=>FQ.f14 _k14 11 y0 high.eq d12x0 h.q.hi h.pay.pole.1 h.q.hc un d11x0 y3 u1 m3 o4 y5 d10x0 z
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 23 high.eq y0 d10x0 m5 high.w5 y3 y5 d11x0 h.q.he.2)
             ·rcases step53 p (74) with d12x0|d12x0
              ·exact _P fun z=>FQ.f14 _k14 12 y0 high.eq d11x0 h.pay.pole.1 h.q.hc un high.w5 u1 m3 o4 d12x0 y5 h.q.he.2 ay z
              ·exact _P fun z=>FQ.f14 _k14 13 high.eq d10x0 d11x0 d12x0 h.q.hi h.pay.pole.1 h.q.hc un hg high.w5 m3 o4 y5 ay z
           ·exact _P fun z=>FQ.f14 _k14 14 y0 high.eq h.q.hi h.pay.pole.1 h.q.hc un m5 m3 y3 u1 m1 o4 y5 ay z
          ·rcases step53 w (93) with m3|m3
           ·exact _P fun z=>FQ.f14 _k14 15 high.eq h.q.hi h.pay.pole.1 h.q.hc un m5 hg m1 y3 u1 ya o4 y5 m3 z
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k11 0 high.eq y0 m3 m5 high.w5 y5 h.q.he.2 o3)
         ·rcases step53 p (52) with m1|m1
          ·rcases step53 e (0) with m3|m3
           ·exact False.elim (FQ.f3 _k2 3 h.q.hi m5 y5 m3)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k11 1 high.eq y0 h.pay.floor m3 o3 high.w5 y3 d10x0 m1)
            ·exact False.elim (FQ.f3 _k2 4 d10x0 m5 y5 h.q.he.2)
          ·rcases step53 e (0) with m3|m3
           ·exact False.elim (FQ.f3 _k2 3 h.q.hi m5 y5 m3)
           ·rcases step53 k (55) with d10x0|d10x0
            ·exact _P fun z=>FQ.f14 _k14 16 y0 high.eq m3 o3 m1 h.pay.pole.1 h.q.hc un high.w5 y3 o4 y5 d10x0 ay z
            ·exact _P fun z=>FQ.f14 _k14 17 y0 high.eq h.pay.floor m3 o3 d10x0 h.q.hi h.pay.pole.1 h.q.hc un high.w5 o4 y5 ay z
        ·exact False.elim (FQ.f4 _k3 0 o4 m5 h.bi y5 h.q.he.2)
      ·exact _P fun z=>FQ.f14 _k14 18 y0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 y3 u0 h.bi ay z
      ·exact _P fun z=>FQ.f14 _k14 18 y0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 y3 u0 h.bi ay z
     ·exact _P fun z=>FQ.f14 _k14 19 y0 y5 high.eq o8 h.pay.floor ie yn h.q.hi h.pay.pole.1 h.q.hc un y1 y3 h.bi z
   ·exact _P fun z=>FQ.f14 _k14 20 y6 y0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f14 _k14 21 y0 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 y6 h.bi high.w2 z
   ·exact _P fun z=>FQ.f14 _k14 22 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 y6 cm h.bi high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

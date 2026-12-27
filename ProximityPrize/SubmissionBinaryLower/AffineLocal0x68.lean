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
namespace _FC4_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def eG:=E (a (s v3 v4) v7) z0
def y:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def t:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def o:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bM:=L (a v6 v5) (a v4 v0)
def i:=L z0 v0
def q:=L z0 v10
def h:=L z0 v11
def d:=L z0 v12
def b4:=L z0 v13
def d1:=L z0 v14
def fC:=L z0 v15
def F:=L z0 v5
def c:=L z0 v8
def j:=L z0 v9
def b:=L v1 v0
def B:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1630797852 (s v0 v1)) (m 1210117959 v1)) (m (-1736120961) v2)) (m 522369374 v3)) (m 853565044 (s v4 v5))) (m (-1375918417) v6)) (m (-53045125) (s v7 v5))) (m 252859175 v8)) (m 27952005 v9)) (m 41613811 v10)) (m 3351647455 v11)) (m 55887390 v12)) (m 50379639 v13)) (m 4420427 v14)) (m 23304822 v15)) z0
def bG:=L (k 512) v11
def bD:=L (m (-6) (k 512)) v15
def jP:=E (m 4 (a (s v3 v4) v6)) (k 512)
def eu:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def dx:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def r:=L (a v0 v2) z1
def ba:=L z0 v1
def f:=L z0 v2
def ew:=L (s (m 2 v6) (m 2 v0)) v7
def ex:=L v6 (a v4 v0)
def hv:=L (k 2) v0
def ea:=L v0 z0
def b7:=E (m 4 (a (s v3 v4) v7)) (k 512)
def bH:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def D:=L (k (-512)) v12
def bN:=L z0 v16
def w:=L z0 v4
def x:=L z0 v6
def O:=L (m (-2) (k 512)) v13
def be:=L (m (-4) (k 512)) v14
def b3:=L (m (-4) (k 512)) v15
def bC:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def q6:=L (s v10 (m 2 v5)) (m 4 (k 258))
def z:=L (a (a v6 v0) v2) z1
def qm:=L (m 4 (a (k 258) z1)) (s v10 (m 2 v5))
def g1:=L (s (m 2 v7) (m 2 v0)) v16
def de:=L v7 (a v4 v0)
def bq:=L (a v2 (m 3 v5)) v16
def dp:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bg:=L v16 (a (a (m 2 v4) v0) z1)
def eE:=L v3 (s v16 (m 2 v7))
def g:=L v6 z1
def r6:=L (a (s v2 (m 2 v1)) z1) v0
def ra:=L v0 (s v2 (m 2 v1))
def db:=L (a v4 (m 2 v7)) (m 2 v16)
def e:=L (m 2 v5) v10
def fs:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def l:=L v10 z0
def bJ:=L v16 z1
def gf:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def e1:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def bw:=L v6 v4
def dA:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)))
def e3:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16))) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gj:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v16))) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def eY:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def df:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def eZ:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def bY:=L v6 z0
def f0:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)))
def f1:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16))) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def f2:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16))) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jf:=L v16 (m 2 v4)
def fy:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def bZ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def d0:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)) (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def tk:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 512))
def e4:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 512))
def ek:=L (m (-8) (k 512)) v14
def tl:=L (m 3 (k 512)) (m 4 (a (s v3 v4) v6))
def el:=L (m (-12) (k 512)) v14
def e5:=L (m 3 (k 512)) (m 4 (a (s v3 v4) v7))
def jg:=L (a (a v4 v0) v1) z1
def jh:=L z0 (a (a v2 v5) v0)
def tm:=L (m 4 (a (s v2 v3) v5)) (k (-512))
def tn:=L (s v3 v4) (m 2 (k 63))
def h8:=E (m 4 (a (s v3 v4) v7)) (k (-512))
def bn:=L (k (-512)) v13
def fz:=L (m 2 (a (k 63) z1)) (s v4 v6)
def bx:=L (m 3 (m 4 (a (s v3 v4) v7))) v14
def jj:=L (s v16 v17) (m 2 z0)
def jk:=L v16 (a z1 (s v16 v17))
def N:=L v2 z0
def f3:=L v7 z0
def f4:=L (a z0 z1) v7
def dQ:=L (m 4 (a (s v3 v4) v7)) (k (-512))
def em:=L (a (s v16 (m 2 v7)) z1) v3
def f5:=L (k 2) v10
def bj:=L v5 z0
def fA:=L z1 v5
def fB:=L (k 3) v16
def jl:=L v10 (k 10)
def d6:=L v5 (a v3 v0)
def jm:=L (a (k 10) z1) v1
def jn:=L (s v1 (m 2 v0)) (m 4 (k 2))
def jp:=L v0 z1
def jq:=L (m 4 (a (k 2) z1)) (s v10 (m 2 v5))
def d7:=L v5 z1
def d2:=E v2 z1
def f6:=E v6 z0
def dr:=L z0 v7
def h9:=L (k 4) (s (m 2 v3) v7)
def dR:=L (m 2 v2) (a v3 v0)
def ha:=L v2 (a v3 v7)
def b0:=L (a v2 v5) z1
def du:=L z0 (a (a v3 v7) v0)
def jr:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def js:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 512))
def fD:=L (a (m (-12) (k 512)) (m 3 (m 4 (a (s v3 v4) v7)))) v15
def hb:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v7)))) v16
def bu:=L (m (-2) (k 512)) v14
def jt:=L (n v0) v3
def bT:=L (s (m 2 v11) v0) v4
def d8:=L (s v11 (k 512)) v8
def J:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1630797852 (s v0 v1)) (m 1210117959 v1)) (m (-1736120961) v2)) (m 522369374 v3)) (m 853565044 (s v4 v5))) (m (-1375918417) v6)) (m (-53045125) (s v7 v5))) (m 252859175 v8)) (m 5000 v6)) (m 27952005 v9)) (m 41613811 v10)) (m (-764038654) v11)) (m 3351647455 v12)) (m 55887390 v13)) (m 50379639 v14)) (m 4420427 v15)) (m 23304822 v16)) z0
def gn:=L z0 (m 4 (a (s v3 v4) v7))
def bz:=L (m (-6) (k 512)) v16
def dk:=L (a (m 2 v11) v17) (a v7 v4)
def b2:=L (a v2 (m 3 v5)) v17
def bs:=L z0 v17
def eH:=L (m 4 (a (s v3 v4) v7)) z0
def dl:=L (m (-12) (k 512)) v15
def ju:=E v0 (k 512)
def jv:=L (m 2 (k 512)) v0
def d3:=E v8 v11
def e6:=L (m 2 (k 512)) v11
def dB:=E v11 (m 3 (k 512))
def bU:=L (m 2 v11) (m 3 v8)
def gp:=L (m 4 (k 512)) v11
def fE:=L (m 4 (k 512)) v8
def jw:=L (m 2 (k 512)) (m 4 (a (s v0 v1) v2))
def jx:=L (m 4 (a (s v0 v1) v2)) (k 512)
def fF:=L (a (k 512) v6) v4
def jy:=L (m 2 (k 512)) (m 4 (a (s v3 v4) v7))
def hc:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 512))) v15
def dv:=L v11 v4
def jz:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 512))
def jA:=L (m 3 (k 512)) (m 4 (a (s v0 v1) v2))
def dg:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v17) v6) v9
def dS:=L v7 v4
def jB:=L (m 5 (k 512)) (m 4 (a (s v3 v4) v7))
def f7:=L (m 7 (k 512)) (m 4 (a (s v3 v4) v7))
def b8:=E v3 (s v4 v7)
def fG:=L (k (-512)) v14
def f8:=L (m (-2) (k 512)) v16
def hd:=L (m (-5) (k 512)) v15
def d9:=L (m 4 (s (s (a v17 (m 2 v11)) v7) v4)) v18
def jC:=L v18 (k 512)
def b6:=L (a v0 v2) v6
def dc:=L (s (m 4 v11) (m 2 (a v4 v0))) v17
def jD:=L v17 (k 512)
def gq:=L (k 512) v0
def dT:=L (m 4 v0) v1
def jE:=L v1 (k 512)
def gr:=L (m 0 (k 512)) v16
def dU:=L (m 2 (k 512)) v13
def he:=L (m 2 (k 512)) v15
def jF:=L v18 (m 2 (k 512))
def jG:=L v17 (m 2 (k 512))
def jH:=L v1 (m 2 (k 512))
def en:=L (k 512) v14
def e7:=L (m 3 (k 512)) v16
def dd:=L (m 9 (k 512)) v15
def jJ:=L v18 (m 3 (k 512))
def bA:=E v11 (k 512)
def gs:=L (s v4 v6) (m 2 (k 127))
def eJ:=L v17 (s (m 4 v11) (k 512))
def dC:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dh:=L (s (m 4 v11) (m 2 (a v4 v0))) v18
def jK:=L v10 (k 2)
def fH:=L v18 (s (m 4 v11) (k 512))
def hf:=L v7 (k 170)
def hg:=L (a (k 170) z1) v7
def jL:=L (a (k 2) z1) v10
def jM:=L (m 2 (a (k 127) z1)) (s v4 v6)
def jN:=L v1 (m 3 (k 512))
def e8:=L (m 15 (k 512)) v16
def f9:=L (s v18 (k 512)) v13
def fa:=L (s v18 (m 2 (k 512))) v14
def ep:=L (m 3 (k 512)) v14
def er:=L (m 4 (k 512)) v13
def bP:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eK:=L (a z0 z1) v0
def hh:=L (k 3) v17
def jQ:=L (s v0 v1) (m 2 z0)
def jR:=L v1 z1
def gu:=L (m 2 (a z0 z1)) (s v4 v6)
def hj:=L (a (m (-3) (k 512)) (m 3 v19)) v15
def es:=L (a (m (-4) (k 512)) (m 2 v18)) v16
def hk:=L (m 4 (s (s (a v17 (m 2 v11)) v7) v4)) v19
def fb:=L (s (m 4 v11) (m 2 (a v4 v0))) v19
def jS:=L (s v19 (m 2 (k 512))) v14
def et:=L (a (m (-3) (k 512)) (m 3 v18)) v15
def hl:=L (a (m (-4) (k 512)) (m 2 v19)) v16
def jT:=L v19 (s (m 4 v11) (k 512))
def fc:=L (a (m (-4) (k 512)) (m 2 v17)) v16
def jU:=L (s v17 (k 512)) v13
def dD:=L (s v17 (m 2 (k 512))) v14
def jV:=L (m 4 v11) v19
def dE:=L (m 2 v2) v4
def dm:=L (m 4 v11) v13
def dw:=L (m 4 v11) v17
def fd:=L (a (m (-3) (k 512)) (m 3 v17)) v15
def eL:=L (m 4 v11) v18
def jW:=L (k 3) v19
def jX:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v19) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def jY:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 512))
def dV:=E v5 (s (a (m 2 v6) v7) v4)
def dF:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def eM:=L (a v4 z1) v5
def hm:=L (k 512) v6
def jZ:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 512))
def bh:=E v7 (s (a (m 2 v11) v17) v4)
def gv:=L (a v4 z1) v7
def ev:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def l0:=L (m (-9) (k 512)) v15
def l1:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 512))
def l2:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 512))
def fJ:=L (m (-3) (k 512)) v15
def hn:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 512))
def fK:=E v6 (s (a (m 2 v7) v8) v4)
def hp:=L (k 512) v7
def l3:=L (s v4 v5) (m 2 (k 178))
def hq:=L (a v0 v2) v5
def l4:=L (m 2 (a (k 178) z1)) (s v4 v5)
def l5:=L v4 (k 358)
def gw:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 512))
def l6:=L (a (k 358) z1) v4
def gx:=L (m 0 (k 512)) v15
def l7:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 512))
def hr:=E v3 (s (a (m 2 v4) v5) v1)
def gy:=E v5 z1
def hs:=L (k 4) (s (m 2 v0) v3)
def l8:=L (k 512) v4
def l9:=L (s v1 v2) (m 2 (k 179))
def gz:=L v2 z1
def ht:=E v17 z1
def la:=L (m 2 (a (k 179) z1)) (s v4 v6)
def eN:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 512))
def bK:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v17 v0)) v6)
def lb:=L (s v10 (m 2 v5)) (m 4 (k 174))
def lc:=L (m 4 (a (k 174) z1)) (s v10 (m 2 v5))
def bt:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e9:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v17)
def dG:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v17))) (m 2 v9)
def ld:=L v9 (k 1653)
def lf:=L (a (k 1653) z1) v9
def hu:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def eP:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def lg:=E v1 z1
def lh:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def eQ:=L v3 z1
def lj:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def eR:=L (s (a (a (s (m 2 v4) v7) z1) v6) v17) z0
def eS:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def fL:=L (m (-8) (k 512)) v15
def ey:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fM:=L (m 8 (k 512)) (m 4 (a (s v3 v4) v7))
def lk:=E v11 (m 2 (k 512))
def gA:=L (m (-4) (k 512)) v16
def K:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1644287223 (s v0 v1)) (m 1205619114 v1)) (m (-1731864888) v2)) (m 341603337 v3)) (m 1030828795 (s v4 v5))) (m (-1372416132) v6)) (m (-255178212) (s v7 v5))) (m 29879241 v8)) (m 27888327 v9)) (m 41086914 v10)) (m 100 v11)) (m 55291951 v12)) (m 5504135 v13)) (m 47282147 v14)) z0
def bE:=L (k 256) v11
def d4:=L (m 0 (k 256)) v14
def ll:=E (m 4 (a (s v3 v4) v6)) (k 256)
def b5:=E (m 4 (a (s v3 v4) v7)) (k 256)
def fN:=L (a v2 (m 3 v5)) v15
def M:=L (k (-256)) v12
def b9:=L (m (-3) (k 256)) v14
def bc:=L (m (-4) (k 256)) v13
def dW:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def lm:=L (s v10 (m 2 v5)) (m 4 (k 130))
def ln:=L v3 (k 63)
def fe:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def lp:=L (a (k 63) z1) v3
def lq:=L (m 4 (a (k 130) z1)) (s v10 (m 2 v5))
def dy:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def fP:=L (s (m 2 v7) (m 2 v0)) v15
def bB:=L v15 (a (a (m 2 v4) v0) z1)
def fQ:=L v3 (s v15 (m 2 v7))
def eT:=L (a v4 (m 2 v7)) (m 2 v15)
def fR:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dj:=L v15 z1
def hw:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fS:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def ez:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def fT:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def hx:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def gB:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dH:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def gC:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def gD:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def gE:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gF:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def lr:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def ls:=L v15 (m 2 v4)
def fU:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dJ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def lu:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dK:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def lv:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 256))
def dX:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def bV:=L (m (-6) (k 256)) v14
def eb:=L (m (-8) (k 256)) v13
def lw:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v6))
def ec:=L (m (-12) (k 256)) v13
def dY:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def lx:=L (m (-2) (k 256)) v14
def gG:=L (m 3 (m 4 (a (s v3 v4) v7))) v13
def hy:=L (m 4 (a (s v3 v4) v7)) (k (-256))
def ly:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def lz:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 256))
def fV:=L (a (m (-12) (k 256)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def hz:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def bm:=L (k (-256)) v13
def da:=L (s v11 (k 256)) v8
def A:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1644287223 (s v0 v1)) (m 1205619114 v1)) (m (-1731864888) v2)) (m 341603337 v3)) (m 1030828795 (s v4 v5))) (m (-1372416132) v6)) (m (-255178212) (s v7 v5))) (m 29879241 v8)) (m 5000 v6)) (m 27888327 v9)) (m 41086914 v10)) (m (-554391906) v11)) (m 100 v12)) (m 55291951 v13)) (m 5504135 v14)) (m 47282147 v15)) z0
def bL:=L (m (-6) (k 256)) v15
def eU:=L (a (m 2 v11) v16) (a v7 v4)
def dn:=L (m (-12) (k 256)) v14
def lA:=E v0 (k 256)
def lB:=L (m 2 (k 256)) v0
def ed:=L (m 2 (k 256)) v11
def ff:=E v11 (m 3 (k 256))
def gH:=L (m 4 (k 256)) v11
def gJ:=L (m 4 (k 256)) v8
def lC:=L (m 2 (k 256)) (m 4 (a (s v0 v1) v2))
def lD:=L (m 4 (a (s v0 v1) v2)) (k 256)
def fW:=L (a (k 256) v6) v4
def lE:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def hA:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 256))) v14
def lF:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 256))
def lG:=L (m 3 (k 256)) (m 4 (a (s v0 v1) v2))
def bQ:=L (m (-4) (k 256)) v14
def lH:=L (m 5 (k 256)) (m 4 (a (s v3 v4) v7))
def fg:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def fh:=L (m (-4) (k 256)) v15
def hB:=L (m (-5) (k 256)) v14
def ee:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def lJ:=L v17 (k 256)
def fj:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def lK:=L v16 (k 256)
def gK:=L (k 256) v0
def lL:=L v1 (k 256)
def dz:=L (m 0 (k 256)) v15
def fX:=L (m 2 (k 256)) v13
def hC:=L (m 2 (k 256)) v14
def lM:=L v17 (m 2 (k 256))
def lN:=L v16 (m 2 (k 256))
def lP:=L v1 (m 2 (k 256))
def dZ:=L (m 9 (k 256)) v14
def lQ:=L v17 (m 3 (k 256))
def bp:=E v11 (k 256)
def gL:=L v16 (s (m 4 v11) (k 256))
def lR:=L v1 (m 3 (k 256))
def eA:=L (m 6 (k 256)) v15
def fk:=L (s v17 (k 256)) v13
def eV:=L (m 4 (k 256)) v13
def hD:=L (a (m (-2) (k 256)) (m 2 v17)) v15
def hE:=L (a (m (-3) (k 256)) (m 3 v18)) v14
def lS:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v18
def lT:=L (s v18 (k 256)) v13
def hF:=L (a (m (-2) (k 256)) (m 2 v18)) v15
def fY:=L (a (m (-3) (k 256)) (m 3 v17)) v14
def lU:=L v18 (s (m 4 v11) (k 256))
def hG:=L (a (m (-2) (k 256)) (m 2 v16)) v15
def lV:=L (s v16 (k 256)) v13
def lW:=L (m 4 v11) v16
def lX:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def fZ:=L (k 256) v6
def lY:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def bf:=E v7 (s (a (m 2 v11) v16) v4)
def ef:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def lZ:=L (m (-9) (k 256)) v14
def hH:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 256))
def hJ:=L (k 256) v7
def q0:=L (s v4 v5) (m 2 (k 114))
def q1:=L (m 2 (a (k 114) z1)) (s v4 v5)
def q2:=L v4 (k 230)
def gM:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def q3:=L (a (k 230) z1) v4
def q4:=E (m 4 (a (s v0 v1) v3)) (m 3 (k 256))
def gN:=L (k 256) v4
def q5:=L (s v1 v2) (m 2 (k 115))
def g0:=E v16 z1
def q7:=L (m 2 (a (k 115) z1)) (s v4 v6)
def q8:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def ds:=L (m (-2) (k 256)) v15
def gP:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 256))
def hK:=L v4 (k 179)
def q9:=L v4 (k 178)
def eB:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def qa:=L (a (k 178) z1) v4
def qb:=L v7 (k 333)
def qc:=L (a (k 333) z1) v5
def hL:=L (a (k 179) z1) v4
def qd:=L (k 2) v16
def qe:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def qf:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def qg:=E v2 (s (a (m 2 v3) v4) v1)
def qh:=E v4 z1
def qj:=L (k 256) v3
def qk:=L (k 4) (s (m 2 v0) v2)
def ql:=L v1 (k 180)
def qn:=L (a (k 180) z1) v4
def gQ:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def eW:=L (a v0 v1) z1
def qp:=L (s v2 v3) (m 2 (k 84))
def qq:=E (m 4 (a (s v1 v2) v4)) (m 6 (k 256))
def qr:=E v4 (s (a (m 2 v6) v7) v2)
def gR:=E v6 (k 256)
def qs:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v7 v0)) v3)
def qt:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def qu:=L z0 v3
def qv:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def qw:=L v5 (k 286)
def bR:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def bW:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def bX:=L (m (-3) (k 256)) v15
def dL:=L (m 2 (a (k 84) z1)) (s v4 v6)
def g2:=L (s v10 (m 2 v5)) (m 4 (k 88))
def dt:=L v1 z0
def qx:=E v10 (k 256)
def qy:=E v7 (s (a (m 2 v10) v11) v4)
def eC:=L (a z0 z1) v1
def qz:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v11) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def qA:=L (s v9 (m 2 v5)) (m 4 (k 88))
def qB:=L v11 z1
def qC:=L v8 (k 283)
def qD:=L (a z1 z1) v16
def hM:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 256))
def gS:=E v5 (s (a (m 2 v6) v7) v3)
def gT:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def qE:=L (a v0 v1) v4
def qF:=L v2 (k 212)
def fl:=L (a (k 212) z1) v3
def qG:=L v9 (k 286)
def qH:=L (s v10 (m 2 v5)) (m 4 (k 86))
def hN:=L v16 z0
def qJ:=L v3 (k 213)
def hP:=L (a (k 213) z1) v3
def hQ:=L (a z0 z1) v16
def qK:=L (a (k 286) z1) v9
def qL:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def qM:=L v1 (k 355)
def hR:=L (a (k 355) z1) v10
def qN:=L v9 (k 283)
def hS:=L (a (k 283) z1) v9
def qP:=L (k 3) v5
def qQ:=L (s v2 v3) (m 2 (k 85))
def qR:=L (m 2 (a (k 85) z1)) (s v4 v6)
def eD:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def hT:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def qS:=L v9 (k 798)
def qT:=L (a (k 798) z1) v9
def fm:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def hU:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def qU:=L v2 (k 213)
def g3:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def qV:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def qW:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def g4:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def g5:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def g6:=L (m (-8) (k 256)) v14
def g7:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def eF:=E v11 (m 2 (k 256))
def qX:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def qY:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def fp:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def qZ:=L v9 (k 373)
def r0:=L (a (k 373) z1) v9
def r1:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def r2:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 256))
def r3:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def V:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1688995814 (s v0 v1)) (m 1190708336 v1)) (m (-1717758743) v2)) (m 538204924 v3)) (m 822619383 (s v4 v5))) (m (-1360808307) v6)) (m (-71309976) (s v7 v5))) (m 273585126 v8)) (m 27677275 v9)) (m 68382929 v10)) (m 149144080 v11)) (m 49597733 v12)) (m 38608008 v13)) (m 5942498 v14)) (m 24857330 v15)) z0
def bS:=L (k 64) v11
def eg:=L (m (-6) (k 64)) v15
def bb:=E (m 4 (a (s v3 v4) v7)) (k 64)
def r4:=L (a (a (s (m 8 v3) (m 4 v7)) v16) v6) (s (a (k 34) (m 31 v0)) z1)
def b1:=L (k (-64)) v12
def bd:=L (m (-2) (k 64)) v13
def bk:=L (m (-4) (k 64)) v14
def U:=L (m (-4) (k 64)) v15
def r5:=L (k 2) v4
def fq:=L v7 (k (-1))
def hV:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def gU:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def hW:=L (m (-8) (k 64)) v14
def r7:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v6))
def hX:=L (m (-12) (k 64)) v14
def gV:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def r8:=L (m 4 (a (s v2 v3) v5)) (k (-64))
def r9:=L (s v3 v4) (m 2 (k 7))
def g8:=E (m 4 (a (s v3 v4) v7)) (k (-64))
def bl:=L (k (-64)) v13
def fr:=L (m 2 (a (k 7) z1)) (s v4 v6)
def rb:=L v4 (k 16)
def rc:=L (a (k 16) z1) v4
def dM:=L (m 4 (a (s v3 v4) v7)) (k (-64))
def rd:=L (k 2) v1
def re:=L (s v1 (m 2 v0)) (m 4 z0)
def gW:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def rf:=L (a (k 10) z1) v10
def rg:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def rh:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 64))
def g9:=L (a (m (-12) (k 64)) (m 3 (m 4 (a (s v3 v4) v7)))) v15
def hY:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v16
def br:=L (m (-2) (k 64)) v14
def d5:=L (s v11 (k 64)) v8
def W:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1688995814 (s v0 v1)) (m 1190708336 v1)) (m (-1717758743) v2)) (m 538204924 v3)) (m 822619383 (s v4 v5))) (m (-1360808307) v6)) (m (-71309976) (s v7 v5))) (m 273585126 v8)) (m 1409424417 v6)) (m 27677275 v9)) (m 68382929 v10)) (m (-740551390) v11)) (m 149144080 v12)) (m 49597733 v13)) (m 38608008 v14)) (m 5942498 v15)) (m 24857330 v16)) z0
def bv:=L (m (-6) (k 64)) v16
def dq:=L (m (-12) (k 64)) v15
def rj:=E v0 (k 64)
def rk:=L (m 2 (k 64)) v0
def eh:=L (m 2 (k 64)) v11
def ga:=E v11 (m 3 (k 64))
def gX:=L (m 4 (k 64)) v11
def gb:=L (m 4 (k 64)) v8
def rl:=L (m 2 (k 64)) (m 4 (a (s v0 v1) v2))
def rm:=L (m 4 (a (s v0 v1) v2)) (k 64)
def hZ:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def gY:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v15
def rn:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def rp:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 64))
def rq:=L (m 3 (k 64)) (m 4 (a (s v0 v1) v2))
def gZ:=L (a (k 64) v6) v4
def rr:=L (m 5 (k 64)) (m 4 (a (s v3 v4) v7))
def ft:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def gc:=L (k (-64)) v14
def gd:=L (m (-2) (k 64)) v16
def j0:=L (m (-5) (k 64)) v15
def rs:=L v18 (k 64)
def rt:=L v17 (k 64)
def h0:=L (k 64) v0
def ru:=L v1 (k 64)
def h1:=L (m 0 (k 64)) v16
def dN:=L (m 2 (k 64)) v13
def j1:=L (m 2 (k 64)) v15
def rv:=L v18 (m 2 (k 64))
def rw:=L v17 (m 2 (k 64))
def rx:=L v1 (m 2 (k 64))
def ej:=L (k 64) v14
def e0:=L (m 3 (k 64)) v16
def dP:=L (m 9 (k 64)) v15
def ry:=L v18 (m 3 (k 64))
def bF:=E v11 (k 64)
def j2:=L (s v4 v6) (m 2 (k 15))
def j3:=L v17 (s (m 4 v11) (k 64))
def rz:=L v18 (s (m 4 v11) (k 64))
def rA:=L v7 (k 21)
def rB:=L (a (k 21) z1) v4
def rC:=L (m 3 v4) (s (a (m 2 v2) (m 3 v0)) (m 4 v1))
def rD:=L (s v2 v3) (m 2 (k 15))
def fu:=L (m 2 (a (k 15) z1)) (s v4 v6)
def rE:=L v3 (k 10)
def h2:=L (a (k 10) z1) v3
def rF:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 18 v10)) (m 10 v5)) v9
def rG:=L (s v10 (m 2 v5)) (m 4 z0)
def rH:=L v1 (m 3 (k 64))
def j4:=L (m 15 (k 64)) v16
def eX:=L (m 2 v5) (a v4 v0)
def fv:=L (s v18 (k 64)) v13
def fw:=L (s v18 (m 2 (k 64))) v14
def rJ:=L (m 3 (k 64)) v14
def rK:=L (m 4 (k 64)) v13
def j5:=L (a (m (-3) (k 64)) (m 3 v19)) v15
def h3:=L (a (m (-4) (k 64)) (m 2 v18)) v16
def rL:=L (s v19 (m 2 (k 64))) v14
def fx:=L (a (m (-3) (k 64)) (m 3 v18)) v15
def j6:=L (a (m (-4) (k 64)) (m 2 v19)) v16
def rM:=L v19 (s (m 4 v11) (k 64))
def h4:=L (a (m (-4) (k 64)) (m 2 v17)) v16
def rN:=L (s v17 (k 64)) v13
def gg:=L (s v17 (m 2 (k 64))) v14
def rP:=L (a (m (-3) (k 64)) (m 3 v17)) v15
def rQ:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def h5:=L (k 64) v6
def rR:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def rS:=L (m (-9) (k 64)) v15
def rT:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def rU:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def gh:=L (m (-3) (k 64)) v15
def rV:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def rW:=L v4 (k 44)
def j7:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def rX:=L (a (k 44) z1) v4
def j8:=L (m 0 (k 64)) v15
def rY:=L (s v4 v6) (m 2 (k 22))
def rZ:=L (m 2 (a (k 22) z1)) (s v4 v6)
def e2:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def t0:=L (k 64) v4
def t1:=L (s v2 v3) (m 2 (k 20))
def t2:=E v2 (s (a (m 2 v3) v4) v0)
def t3:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def t4:=L (k 64) v3
def t5:=L (m 2 (a (k 20) z1)) (s v0 v1)
def t6:=L v0 (k 42)
def j9:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def t7:=E v5 (s (a (m 2 v7) v8) v3)
def t8:=E v7 (k 64)
def t9:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def ta:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def tb:=L (s v3 v4) (m 2 (k 21))
def ja:=L v4 z1
def tc:=L v6 (k 158)
def td:=L (a (k 158) z1) v9
def jb:=L (a (k 42) z1) v4
def h6:=L (s v4 v6) (m 2 (k 21))
def te:=L v3 (k 53)
def jc:=L (a (k 53) z1) v3
def tf:=L v9 (k 185)
def gk:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def jd:=L (m 2 (a (k 21) z1)) (s v4 v6)
def je:=L (a (k 185) z1) v9
def tg:=E v6 (k 64)
def th:=L v2 (k 53)
def gl:=L (m (-8) (k 64)) v15
def gm:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def tj:=E v11 (m 2 (k 64))
def h7:=L (m (-4) (k 64)) v16
@[reducible] def c0:List FQ.C:=[p [hv,ea] [1,1],p [ju,jv] [1,1],p [lA,lB] [1,1],p [rj,rk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [jm,jn,jp] [1,1,2],p [hv,jQ,jR] [1,1,1],p [gK,dT,lL] [4,1,1],p [gK,dT,lP] [4,1,1],p [gK,dT,lR] [4,1,1],p [i,qL,qM] [2,1,1],p [rd,re,ea] [1,1,2],p [h0,dT,ru] [4,1,1],p [h0,dT,rx] [4,1,1],p [h0,dT,rH] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [r6,ra] [1,1],p [jw,jx] [1,1],p [lC,lD] [1,1],p [lF,lG] [1,1],p [eK,qV,dt,gz] [2,1,1,3],p [rl,rm] [1,1],p [rp,rq] [1,1]]
@[reducible] def c3:List FQ.C:=[p [eC,qW,b,N,eQ] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [rB,eW,ba,rC,rD,eQ] [3,3,7,1,2,2],p [t2,t3,w,t4,t5,t6] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [jg,jh,ba,tm,tn] [4,4,4,1,4],p [lg,gy,i,lh,eQ,lj] [-3,1,1,1,2,1],p [jg,jh,ba,r8,r9] [4,4,4,1,4],p [gQ,eW,ba,F,t0,t1,eQ] [1,3,3,3,4,6,5]]
@[reducible] def c6:List FQ.C:=[p [jP,eu,dx,r,ba,f,F,ew,ex] [-1,1,2,43,2,51,1,1,4],p [tk,eu,dx,r,ba,f,F,ew,ex] [-1,1,2,43,2,51,1,1,4],p [eu,dx,r,ba,f,F,tl,ew,ex] [1,2,43,2,51,1,1,1,4],p [jY,dV,dF,r,eM,ba,f,dr,hm] [1,-1,2,6,5,2,14,1,2],p [jZ,dV,dF,r,eM,ba,f,dr,hm] [1,-1,2,6,5,2,14,1,2],p [ll,eu,dx,r,ba,f,F,ew,ex] [-1,1,2,43,2,51,1,1,4],p [lv,eu,dx,r,ba,f,F,ew,ex] [-1,1,2,43,2,51,1,1,4],p [eu,dx,r,ba,f,F,lw,ew,ex] [1,2,43,2,51,1,1,1,4],p [lX,dV,dF,r,eM,ba,f,dr,fZ] [1,-1,2,6,5,2,14,1,2],p [lY,dV,dF,r,eM,ba,f,dr,fZ] [1,-1,2,6,5,2,14,1,2],p [eu,dx,r,ba,f,F,r7,ew,ex] [1,2,43,2,51,1,1,1,4],p [rQ,dV,dF,r,eM,ba,f,dr,h5] [1,-1,2,6,5,2,14,1,2],p [rR,dV,dF,r,eM,ba,f,dr,h5] [1,-1,2,6,5,2,14,1,2],p [rV,dV,dF,r,ba,f,dr,h5,rW] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c7:List FQ.C:=[p [jz,jA] [1,1],p [gq,dT,jE] [4,1,1],p [gq,dT,jH] [4,1,1],p [gq,dT,jN] [4,1,1],p [hn,fK,dx,r,ba,f,c,hp,l3,d7] [1,-6,2,6,2,14,6,12,10,10],p [hn,fK,dx,hq,ba,f,c,hp,l4,l5] [1,-6,2,6,2,14,6,12,6,16],p [l7,hr,gy,hs,l8,l9,gz] [1,-6,-6,2,12,10,10],p [hH,fK,dx,r,ba,f,c,hJ,q0,d7] [1,-6,2,6,2,14,6,12,10,10],p [hH,fK,dx,hq,ba,f,c,hJ,q1,q2] [1,-6,2,6,2,14,6,12,6,16],p [q4,hr,gy,gN,hs,q5,gz] [1,-6,-6,12,2,10,10],p [gP,dV,dF,ba,f,dr,fZ,ea,hK] [1,-6,2,2,8,6,12,6,10],p [gP,dV,dF,r,ba,f,dr,fZ,q9] [1,-6,2,6,2,14,6,12,10],p [gP,qc,dF,r,ba,f,hK] [1,6,2,6,2,14,4],p [qf,qg,qh,qj,qk,ql] [1,-6,-6,12,2,10],p [gQ,eW,ba,F,gN,qp,eQ] [1,3,3,3,4,6,5],p [qq,qr,gR,qs,qt,qu,qv,ea,qw] [-6,6,32,1,3,16,6,126,3],p [hM,gS,gR,gT,eW,qE,ba,qF] [-3,12,8,4,8,4,12,12],p [gQ,eW,ba,gN,qP,qQ,eQ] [1,3,3,4,3,6,5],p [hM,gS,gR,gT,hU,ea,dt,qU] [-9,36,24,12,4,28,4,36],p [j9,t7,t8,eW,t9,ba,ta,tb,ja,tc] [-10,25,50,42,15,42,1,5,20,2],p [j9,gS,tg,gT,hU,dt,th,ja] [-3,12,8,4,6,6,12,14]]
@[reducible] def c8:List FQ.C:=[p [bR,qx,qy,eC,b6,f,F,dL,qz,qA,b,qB,qC] [-10,120,60,153,105,105,2,100,1,4,153,55,1]]
@[reducible] def c9:List FQ.C:=[p [eG,y,o,bM,du,i,q,h,d,b4,d1,F,c,j,b,K] [-341587337,269150895,596781549,506483688,16000,102337877,41086914,100,55291951,5504135,47282147,269134895,29879241,27888327,438668109,1],p [eG,y,o,bM,du,i,q,d,b4,F,c,j,bE,d4,b,K] [-341587337,269150895,596781549,506483688,16000,102337877,41086914,55291951,5504135,269134895,29879241,27888327,100,47282147,438668109,1],p [z,b0,M,du,i,h,c,j,lx,dR,e,gG,hy,b,d6,K] [16468993584,2211356672,663503412,9307806996,14467237368,1200,358550892,334659924,567385764,1051014200,493042968,66049620,2894337525,5264017308,6110364388,12],p [z,b0,M,du,i,c,j,bE,d4,dR,e,gG,hy,b,d6,K] [16468993584,2211356672,663503412,9307806996,14467237368,358550892,334659924,1200,567385764,1051014200,493042968,66049620,2894337525,5264017308,6110364388,12],p [z,ly,b0,M,du,i,h,c,j,dR,e,gG,lz,b,d6,K] [16468993584,567385764,2211356672,663503412,9307806996,14467237368,1200,358550892,334659924,1051014200,493042968,66049620,2326951761,5264017308,6110364388,12]]
@[reducible] def c10:List FQ.C:=[p [eG,y,t,o,bM,i,q,h,d,b4,d1,fC,F,c,j,b,B] [-1044706746,585307964,16001,1150780995,1015747875,253675046,83227622,6703294910,111774780,100759278,8840854,46609644,585323965,505718350,55904010,841343785,2],p [eG,y,t,o,bM,i,q,d,b4,d1,F,c,j,bG,bD,b,B] [-1044706746,585307964,16001,1150780995,1015747875,253675046,83227622,111774780,100759278,8840854,585323965,505718350,55904010,6703294910,46609644,841343785,2],p [h8,t,D,bn,i,h,c,j,b3,fz,e,bx,b,l,N,f3,B] [-575398497,32002,223549560,201518556,4840407832,13406589820,1011436700,111808020,93219288,5503673668,1601039838,17681708,1682687570,1434584594,6944355836,2301561990,4],p [z,f4,t,D,bn,ba,h,f,c,j,b3,e,bx,dQ,l,g,B] [866207550,2976974256,1375934418,111774780,100759278,534574632,6703294910,2897703300,505718350,55904010,46609644,800519919,8840854,400259960,717292297,1885629284,2],p [h8,t,D,bn,i,h,c,j,f5,b3,fz,bx,b,N,bj,g,B] [-47951208,191804833,55887390,50379639,826508293,3351647455,252859175,27952005,41613811,23304822,992324752,4420427,228875060,968901629,800519919,383593665,1],p [D,bn,i,h,c,j,b3,fz,bx,jq,dQ,b,N,d6,d7,g,B] [223549560,201518556,2538813840,13406589820,1011436700,111808020,93219288,3202079676,17681708,166455244,1,1682719572,6944483844,2301657996,567511192,2301593992,4],p [d2,f6,D,bn,i,q,h,dr,c,j,h9,b3,bx,dQ,b,bj,B] [1736120961,1375918417,55887390,50379639,1210117959,41613811,3351647455,1488487128,252859175,27952005,687967209,23304822,4420427,200129980,420679893,800519919,1],p [d2,f6,D,bn,i,q,h,c,j,b3,dR,bx,dQ,b,ha,bj,B] [-215227956,1375918417,55887390,50379639,634703460,41613811,3351647455,252859175,27952005,23304822,575414499,4420427,200129980,420679893,800519919,800519919,1],p [z,b0,D,du,i,c,j,bG,O,bD,dR,e,bx,dQ,b,d6,B] [4127755251,643958140,167662170,2401559757,3630305874,758577525,83856015,10054942365,151138917,69914466,218324746,124841433,13261281,600389940,1262039679,1507918751,3],p [z,jr,b0,D,du,i,h,c,j,O,dR,e,bx,js,b,d6,B] [4127755251,69914466,643958140,167662170,2401559757,3630305874,10054942365,758577525,83856015,151138917,218324746,124841433,13261281,600389940,1262039679,1507918751,3],p [b5,y,fN,o,M,h,f,w,x,c,b9,bc,dW,lm,b,ln,K] [-865657029,219375196,278883270,5088517620,110583902,200,7430939126,216392890,2841943822,59758482,94564294,11008270,55776654,140932788,877336218,548355282,2],p [b5,fe,y,lp,fN,o,bM,M,h,f,c,b9,bc,dW,b,bw,K] [-272612096,70466394,234302637,2483172676,275900964,3214765088,1395425026,221167804,400,246576862,119516964,189128588,22016540,41086914,1754672436,369270813,4],p [b5,fe,y,z,o,M,h,fC,f,w,c,b9,bc,lq,b,de,K] [-564709953,111553308,1386953510,2361441984,1629715726,221167804,400,111553308,1467320904,1269435590,119516964,189128588,22016540,164347656,1754672436,2096050166,4],p [b5,fe,y,z,fN,o,M,f,w,x,c,bE,bc,d4,dW,b,K] [-893405265,70466394,932015150,1087747650,275900964,5697937764,221167804,7696094890,1066983326,2503937000,119516964,400,22016540,189128588,41086914,1754672436,4],p [b5,y,z,o,M,h,f,w,c,b9,bc,dW,dy,fP,b,de,K] [-987360457,1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,189128588,22016540,41086914,23488798,557766540,1754672436,2976695266,4],p [b5,y,z,o,M,f,w,c,bE,bc,d4,dW,dy,fP,b,de,K] [-987360457,1345866596,1651478802,2169440570,221167804,1754633582,641202656,119516964,400,22016540,189128588,41086914,23488798,557766540,1754672436,2976695266,4],p [b5,y,z,M,i,q,h,F,c,b9,bc,dy,b,bB,fQ,g,K] [-933997893,993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,94564294,11008270,18592218,877336218,2030212908,2309096178,181676024,2],p [b5,y,z,M,i,q,F,c,bE,bc,d4,dy,b,bB,fQ,g,K] [-933997893,993534626,1476660524,110583902,128609570,82173828,435768086,59758482,200,11008270,94564294,18592218,877336218,2030212908,2309096178,181676024,2],p [b5,z,eT,o,M,h,f,w,c,b9,bc,e,fR,b,l,dj,K] [-1798739754,499858110,772873233,9921704406,442335608,800,4257281658,6292758203,239033928,378257176,44033080,3102602332,111553308,3509344872,2773907020,2661279546,8],p [b5,z,o,M,hw,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-899369877,1580568828,5733725436,221167804,55776654,400,5005027068,871536172,4613462436,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4],p [b5,r,o,M,fS,h,f,w,c,b9,bc,e,b,l,bB,bw,K] [-899369877,1580568828,3502659276,221167804,55776654,400,1658427828,1673363620,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,313705632,4],p [b5,r,eT,o,M,ez,h,f,w,x,c,b9,bc,e,b,l,K] [-899369877,1580568828,836649810,4060425816,221167804,55776654,400,2773960908,1150419442,1359593988,119516964,189128588,22016540,1551301166,1754672436,1386953510,4],p [b5,r,o,M,fT,h,f,w,c,b9,bc,e,b,l,bB,bw,K] [-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1859285800,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,127783452,4],p [b5,r,o,M,hx,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-1798739754,3161137656,7749007272,442335608,9296109,800,4804233096,3974138504,488121816,239033928,378257176,44033080,3102602332,3509344872,2773907020,371844360,8]]
@[reducible] def c11:List FQ.C:=[p [b5,r,o,M,f,w,x,c,bE,bc,d4,e,fR,b,l,bB,K] [-899369877,1580568828,5733725436,221167804,5005027068,871536172,522944178,119516964,400,22016540,189128588,1551301166,55776654,1754672436,1386953510,557766540,4],p [b5,y,o,M,gB,h,w,c,b9,bc,e,dH,b,l,dj,bY,K] [-4496849385,388374420,18440604300,1105839020,151032984,2000,19774994720,597584820,945642940,110082700,7368131410,127850286,8773362180,6546393130,5345838420,428443290,20],p [b5,y,o,M,gC,h,w,c,b9,bc,e,dH,b,l,dj,bY,K] [-4496849385,4919363940,12399284940,1105839020,151032984,2000,18264664880,597584820,945642940,110082700,2837141890,127850286,8773362180,2015403610,5345838420,4959432810,20],p [b5,y,o,M,gD,h,w,c,b9,bc,e,dH,b,l,dj,bY,K] [-4496849385,4919363940,12399284940,1105839020,75516492,2000,16754335040,597584820,945642940,110082700,2837141890,203366778,8773362180,2015403610,3835508580,5337015270,20],p [b5,y,o,M,gE,h,w,c,b9,bc,e,dH,b,l,dj,bY,K] [-58459042005,69993050580,155149384860,14375907260,302065968,26000,228378664400,7768602660,12293358220,1431075100,30841525210,1813086702,114053708340,20158927570,66475239780,62207131770,260],p [b5,y,o,M,gF,h,w,c,b9,bc,e,dH,b,l,dj,bY,K] [-31477945695,34435547580,86794994580,7740873140,75516492,14000,124831994480,4183093740,6619500580,770578900,19859993230,1045984986,61413535260,14107825270,34400209260,35471194590,140],p [b5,r,o,M,hw,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-899369877,1580568828,5733725436,221167804,55776654,400,5005027068,871536172,3032893608,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4],p [b5,r,o,M,fS,lr,h,w,c,b9,bc,e,b,l,bB,bY,K] [-22484246925,31222081560,70982203620,5529195100,979809393,414606957,10000,57968870440,2987924100,4728214700,550413500,38782529150,43866810900,34673837750,22236302640,24426919080,100],p [b5,r,o,M,ez,h,f,w,c,b9,bc,e,dH,b,l,bY,K] [-899369877,1022802288,3502659276,221167804,27888327,400,1100661288,2544835792,119516964,189128588,22016540,1551301166,27888327,1754672436,1386953510,453147267,4],p [b5,r,o,M,fT,h,f,w,c,b9,bc,e,b,l,bB,bY,K] [-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,127783452,4],p [b5,y,o,M,i,q,h,f,F,c,b9,bc,dH,b,ls,g,K] [-899369877,3102602332,1271593116,221167804,1208263872,164347656,400,1820931344,3102602332,119516964,189128588,22016540,55776654,1754672436,1673299620,836585810,4],p [b5,y,z,o,M,q,f,F,c,bE,bc,d4,dH,b,bB,g,K] [-899369877,3102602332,465035748,1271593116,221167804,164347656,2285967092,3102602332,119516964,400,22016540,189128588,55776654,1754672436,1673299620,371550062,4],p [b5,z,r,eT,o,M,h,f,w,c,b9,bc,e,fU,b,l,K] [-899369877,1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,4],p [b5,z,r,eT,o,M,f,w,c,bE,bc,d4,e,fU,b,l,K] [-899369877,1150355442,430213386,836649810,4060425816,221167804,2773960908,1150419442,119516964,400,22016540,189128588,1551301166,55776654,1754672436,1386953510,4],p [b5,o,M,gB,h,f,w,x,c,b9,bc,e,dJ,b,l,dj,K] [-4496849385,20997610020,1105839020,214958127,2000,3058759740,20163369140,4616819445,597584820,945642940,110082700,7756505830,63925143,8773362180,6934767550,7263592710,20],p [b5,z,o,M,fS,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-899369877,1580568828,3502659276,221167804,55776654,400,1658427828,1987069252,1266863196,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4],p [b5,z,o,M,ez,h,f,w,x,c,b9,bc,e,dJ,b,l,K] [-9893068647,15712957488,42991384356,2432845844,446213232,4400,25493671128,21857761772,21465343446,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,44],p [b5,z,o,M,fT,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-899369877,1580568828,3502659276,221167804,9296109,400,1658427828,1987069252,1452785376,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,4],p [b5,z,o,M,hx,h,f,w,x,c,b9,bc,e,b,l,bB,K] [-1798739754,3161137656,7749007272,442335608,9296109,800,4804233096,3974138504,3649259472,239033928,378257176,44033080,3102602332,3509344872,2773907020,371844360,8],p [b5,y,o,M,gC,lu,h,w,c,b9,bc,e,b,l,dj,bw,K] [-4496849385,4919363940,12399284940,1105839020,151032984,127850286,2000,16501489220,597584820,945642940,110082700,2837141890,8773362180,2015403610,5345838420,1763175660,20],p [b5,z,r,o,M,fS,h,f,w,c,b9,bc,e,b,l,bB,K] [-899369877,313705632,1266863196,3502659276,221167804,55776654,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,557766540,4],p [b5,r,o,M,ez,h,f,w,x,c,b9,bc,e,dJ,b,l,K] [-9893068647,15712957488,42991384356,2432845844,446213232,4400,25493671128,21857761772,5752385958,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,44],p [b5,z,r,o,M,fT,h,f,w,c,b9,bc,e,b,l,bB,K] [-899369877,127783452,1452785376,3502659276,221167804,9296109,400,1658427828,1987069252,119516964,189128588,22016540,1551301166,1754672436,1386953510,371844360,4],p [b5,r,o,M,gD,h,f,w,c,b9,bc,e,dJ,b,l,de,K] [-9893068647,15712957488,37238998398,2432845844,446213232,4400,13988899212,21857761772,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,5752385958,44]]
@[reducible] def c12:List FQ.C:=[p [b5,y,o,M,gE,h,w,c,b9,bc,e,dJ,b,l,dj,bw,K] [-112421234625,140180748660,292785473340,27645975500,859832508,50000,394873471910,14939620500,23641073500,2752067500,53731897090,1813086702,219334054500,33188440090,179440236480,72209908890,500],p [b5,r,o,M,ez,h,f,w,c,b9,bc,e,dJ,b,l,de,K] [-9893068647,15712957488,37238998398,2432845844,446213232,4400,13988899212,21857761772,1314686604,2080414468,242181940,17064312826,167329962,19301396796,15256488610,5752385958,44],p [b5,y,o,M,gF,h,w,c,b9,bc,e,dJ,b,l,dj,bw,K] [-58459042005,63951731220,161190704220,14375907260,214958127,26000,209289434930,7768602660,12293358220,1431075100,36882844570,1045984986,114053708340,26200246930,92277123960,40472583150,260],p [b5,y,z,M,i,q,F,c,bE,bc,d4,dy,dJ,b,bB,g,K] [-21684686055,49676731300,73833026200,5529195100,41066921170,4108691400,21788404300,2987924100,10000,550413500,4728214700,159912174,1154548089,43866810900,89965164510,7159554385,100],p [b5,o,M,gB,h,f,w,x,c,b9,bc,e,dK,b,l,dj,K] [-4496849385,20145274780,1105839020,193649746,2000,1780256880,21868039620,2805607060,597584820,945642940,110082700,7756505830,85233524,8773362180,6934767550,7902844140,20],p [b5,z,o,M,ez,h,f,w,x,c,b9,bc,e,dK,b,l,K] [-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,10935889935,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20],p [b5,y,o,M,gC,h,w,c,b9,bc,e,dK,b,l,dj,bw,K] [-4496849385,4919363940,12399284940,1105839020,193649746,2000,16927656840,597584820,945642940,110082700,2837141890,85233524,8773362180,2015403610,7902844140,3894013760,20],p [b5,r,o,M,ez,h,f,w,x,c,b9,bc,e,dK,b,l,K] [-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,3033045795,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20],p [b5,r,o,M,gD,h,f,w,x,c,b9,bc,e,dK,b,l,K] [-4496849385,7902844140,20302129080,1105839020,195218289,2000,13869804540,9935346260,3033045795,597584820,945642940,110082700,7756505830,83664981,8773362180,6934767550,20],p [b5,y,o,M,gE,h,w,c,b9,bc,e,dK,b,l,dj,bw,K] [-85440138315,105086899620,223967429100,21010941380,580949238,38000,316784236310,11354111580,17967215860,2091571300,42286711150,1813086702,166693881420,26673683830,150154038660,67208520330,380],p [b5,y,o,M,gF,h,w,c,b9,bc,e,dK,b,l,dj,bw,K] [-89936987700,98387278800,247985698800,22116780400,290474619,40000,340489634260,11951696400,18912858800,2201654000,56742837800,2091969972,175467243600,40308072200,158056882800,75943777740,400],p [b5,y,z,o,M,i,q,F,c,bE,bc,d4,dK,b,bB,g,K] [-899369877,1987069252,2641200976,156060036,221167804,1060632148,164347656,871536172,119516964,400,22016540,189128588,55776654,1754672436,3904365780,426450994,4],p [dX,fe,y,r,fN,o,M,h,f,w,x,c,bV,eb,dW,b,K] [-893405265,70466394,932015150,1087747650,275900964,5697937764,221167804,400,7696094890,1066983326,1416189350,119516964,189128588,22016540,41086914,1754672436,4],p [dX,y,z,o,M,h,f,w,c,bV,eb,dW,dy,fP,b,de,K] [-987360457,1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,189128588,22016540,41086914,23488798,557766540,1754672436,2976695266,4],p [dX,y,z,M,i,q,h,F,c,bV,eb,dy,b,bB,fQ,g,K] [-933997893,993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,94564294,11008270,18592218,877336218,2030212908,2309096178,181676024,2],p [dX,r,o,M,h,f,w,x,c,bV,eb,e,fR,b,l,bB,K] [-899369877,1580568828,5733725436,221167804,400,5005027068,871536172,522944178,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,557766540,4],p [dX,y,z,o,M,q,h,f,F,c,bV,eb,dH,b,bB,g,K] [-899369877,3102602332,465035748,1271593116,221167804,164347656,400,2285967092,3102602332,119516964,189128588,22016540,55776654,1754672436,1673299620,371550062,4],p [dX,z,r,eT,o,M,h,f,w,c,bV,eb,e,fU,b,l,K] [-899369877,1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,189128588,22016540,1551301166,55776654,1754672436,1386953510,4],p [dX,y,z,M,i,q,h,F,c,bV,eb,dy,dJ,b,bB,g,K] [-21684686055,49676731300,73833026200,5529195100,41066921170,4108691400,10000,21788404300,2987924100,4728214700,550413500,159912174,1154548089,43866810900,89965164510,7159554385,100],p [dX,y,z,o,M,i,q,h,F,c,bV,eb,dK,b,bB,g,K] [-899369877,1987069252,2641200976,156060036,221167804,1060632148,164347656,400,871536172,119516964,189128588,22016540,55776654,1754672436,3904365780,426450994,4],p [fe,y,z,o,M,h,fC,f,w,c,ec,bV,dY,dW,b,de,K] [70466394,1345866596,1087747650,2780149318,221167804,400,275900964,2412319926,653131880,119516964,22016540,189128588,893405265,41086914,1754672436,2917788446,4],p [y,z,o,M,h,f,w,c,ec,bV,dY,dW,dy,fP,b,de,K] [1345866596,1651478802,2169440570,221167804,400,1754633582,641202656,119516964,22016540,189128588,987360457,41086914,23488798,557766540,1754672436,2976695266,4],p [y,z,M,i,q,h,F,c,ec,bV,dY,dy,b,bB,fQ,g,K] [993534626,1476660524,110583902,128609570,82173828,200,435768086,59758482,11008270,94564294,933997893,18592218,877336218,2030212908,2309096178,181676024,2],p [r,o,M,h,f,w,x,c,ec,bV,e,dY,fR,b,l,bB,K] [1580568828,5733725436,221167804,400,5005027068,871536172,522944178,119516964,22016540,189128588,1551301166,899369877,55776654,1754672436,1386953510,557766540,4]]
@[reducible] def c13:List FQ.C:=[p [y,z,o,M,q,h,f,F,c,ec,bV,dY,dH,b,bB,g,K] [3102602332,465035748,1271593116,221167804,164347656,400,2285967092,3102602332,119516964,22016540,189128588,899369877,55776654,1754672436,1673299620,371550062,4],p [z,r,eT,o,M,h,f,w,c,ec,bV,e,dY,fU,b,l,K] [1150355442,430213386,836649810,4060425816,221167804,400,2773960908,1150419442,119516964,22016540,189128588,1551301166,899369877,55776654,1754672436,1386953510,4],p [y,z,M,i,q,h,F,c,ec,bV,dY,dy,dJ,b,bB,g,K] [49676731300,73833026200,5529195100,41066921170,4108691400,10000,21788404300,2987924100,550413500,4728214700,21684686055,159912174,1154548089,43866810900,89965164510,7159554385,100],p [y,z,o,M,i,q,h,F,c,ec,bV,dY,dK,b,bB,g,K] [1987069252,2641200976,156060036,221167804,1060632148,164347656,400,871536172,119516964,22016540,189128588,899369877,55776654,1754672436,3904365780,426450994,4],p [fV,hz,t,r,b0,bm,i,q,d,j,bE,bT,da,b,d6,g,A] [5504135,47282147,4,1552995826,178869046,55291951,1386182808,41086914,100,27888327,1026788509,775650587,29879241,438668105,596781537,1372411132,1],p [fV,t,r,b0,bm,gn,q,d,j,bE,bL,e,bT,da,b,g,A] [22016540,795708732,667252072,3077372552,221167804,9798591,151732766,400,111553308,5698571468,189128588,12614890,3898311064,119516964,958963704,5489644528,4],p [b5,t,r,b0,bm,q,d,j,bE,dn,bL,e,bT,da,b,g,A] [56251029,795708732,667252072,3077372552,221167804,151732766,400,111553308,5698571468,22016540,189128588,12614890,3898311064,119516964,958963704,5489644528,4],p [b5,d3,t,r,b0,bm,q,d,j,dn,bL,ed,e,bT,b,g,A] [56251029,-119516964,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,5698571468,12614890,3898311064,958963704,5489644528,4],p [b5,ff,t,r,b0,bm,q,d,j,dn,bL,bU,e,bT,b,g,A] [56251029,-5658732480,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,39838988,12614890,3898311064,958963704,5489644528,4],p [b5,t,b6,b0,bm,q,d,j,dn,bL,e,gH,gJ,bT,b,g,A] [56251029,795708732,667252072,3077372552,221167804,151732766,400,111553308,22016540,189128588,12614890,5579054504,119516964,3898311064,958963704,6156896600,4],p [fW,t,r,b0,i,q,d,b4,j,bL,lE,hA,da,b,dv,g,A] [1800260404,795708732,642022292,3102602332,3873081284,164347656,400,221167804,111553308,189128588,9798591,22016540,119516964,958963704,2098050660,3689384124,4],p [bp,b8,bM,i,q,d,c,j,eV,eA,dZ,b,N,d6,bw,f3,A] [554391906,-341582337,775629583,429968531,41086914,100,29879241,27888327,55291951,47282147,5504135,438668109,1731864888,21000,596781549,596760549,1],p [bp,f4,t,q,d,f,c,j,bP,eV,eA,dZ,ea,b,bj,g,A] [1108783812,2923733298,341603337,82173828,200,2025998752,59758482,55776654,1030828795,110583902,94564294,11008270,1364454831,535732881,1551301166,2744822264,2],p [bp,b8,eK,t,q,d,c,j,eV,eA,dZ,b,N,bj,g,bw,A] [554391906,56251029,807764748,198927183,41086914,100,29879241,27888327,55291951,47282147,5504135,239740926,936156156,775650583,397833366,974577766,1],p [bp,d2,t,i,q,d,c,j,gu,bP,eV,eA,dZ,b,bj,g,A] [1108783812,1872312312,341603337,1559278467,82173828,200,59758482,55776654,1949155532,56251029,110583902,94564294,11008270,535732881,1551301166,795666732,2],p [eB,bp,eK,qa,r,bm,q,d,c,j,d4,dz,b,bj,g,qb,A] [-341603337,2217567624,11749936008,5489728528,6927459552,221167804,164347656,400,119516964,111553308,22016540,189128588,1754672436,3102602332,5489644528,2387126196,4],p [eB,bp,hL,t,bm,i,d,c,j,f5,d4,dz,b,N,bj,g,A] [56251029,2217567624,3898311064,795708732,221167804,3231058992,400,119516964,111553308,164347656,22016540,189128588,958963704,3744624624,3102602332,5489644528,4],p [eG,y,t,o,bM,i,q,h,d,b4,d1,fC,F,c,j,b,V] [-1076377848,498744943,16000,1218981800,1003889871,158513001,136765858,298288160,99195466,77216016,11884996,49714660,498760943,547170252,55354550,996558956,2],p [eG,y,t,o,bM,i,q,d,b4,d1,F,c,j,bS,eg,b,V] [-1076377848,498744943,16000,1218981800,1003889871,158513001,136765858,99195466,77216016,11884996,498760943,547170252,55354550,298288160,49714660,996558956,2],p [gU,z,r,o,b1,h,f,w,c,bd,eg,hW,e,hV,b,l,V] [-1360852886,1186487442,7227580192,6978362400,297586398,894864480,12064239976,1186583442,1641510756,231648048,149143980,35654988,2586055521,55354550,2989724868,3504267147,6],p [g8,t,b1,bl,i,h,c,j,U,fr,e,bx,b,l,N,rb,V] [-304757450,1219029800,297586398,231648048,4706190416,894864480,1641510756,166063650,149143980,8164849842,2253928221,35654988,1770695068,1843630647,5430433258,2437963600,6],p [g8,b1,bl,du,i,h,c,j,U,fr,e,bx,b,l,N,f3,V] [-304749450,99195466,77216016,32000,2381384672,298288160,547170252,55354550,49714660,2721616614,751309407,11884996,996574956,614543549,3435517486,1219029800,2],p [z,f4,t,b1,bl,ba,h,f,c,j,U,e,bx,dM,l,g,V] [1408962586,5726886242,2721648614,198390932,154432032,728498702,596576320,5424522070,1094340504,110709100,99429320,1502618814,23769992,751309407,1229087098,4034270642,4],p [g8,b1,bl,du,i,h,c,j,U,fr,bx,gW,b,N,bj,f3,V] [-152374725,49597733,38608008,16000,1190692336,149144080,273585126,27677275,24857330,1360808307,5942498,68382929,498287478,1717758743,614543549,609514900,1]]
@[reducible] def c14:List FQ.C:=[p [z,f4,t,b1,bl,ba,h,f,c,j,U,bx,gW,dM,bj,g,V] [1408962586,5726886242,2721648614,198390932,154432032,728498702,596576320,5424522070,1094340504,110709100,99429320,23769992,273531716,751309407,2458174196,4034270642,4],p [rf,b1,bl,i,h,c,j,U,fr,bx,b,N,d6,d7,g,V] [68382929,49597733,38608008,581193436,149144080,273585126,27677275,24857330,751309407,5942498,498287478,1717758743,609514900,141794507,609498900,1],p [d2,f6,b1,bl,i,q,h,dr,c,j,h9,U,bx,dM,b,bj,V] [6871034972,5443233228,198390932,154432032,4762833344,273531716,596576320,5726886242,1094340504,110709100,2721648614,99429320,23769992,751309407,1993149912,3005237628,4],p [d2,f6,b1,bl,i,q,h,c,j,U,dR,bx,dM,b,ha,bj,V] [-1010321856,5443233228,198390932,154432032,2324773744,273531716,596576320,1094340504,110709100,99429320,2438059600,23769992,751309407,1993149912,3005237628,3005237628,4],p [z,b0,b1,du,i,c,j,bS,bd,eg,dR,e,bx,dM,b,d6,V] [16329699684,1468030936,595172796,9015712884,14288308032,3283021512,332127300,1789728960,463296096,298287960,1407687148,820595148,71309976,2253928221,5979449736,5906491652,12],p [z,rg,b0,b1,du,i,h,c,j,bd,dR,e,bx,rh,b,d6,V] [16329699684,298287960,1468030936,595172796,9015712884,14288308032,1789728960,3283021512,332127300,463296096,1407687148,820595148,71309976,2253928221,5979449736,5906491652,12]]
@[reducible] def c15:List FQ.C:=[p [b7,bH,y,o,D,h,bN,f,w,x,c,O,be,b3,bC,q6,b,B] [-20638497997,598558800,21101595697,110926335138,3465018180,207802142210,6270886350,156416362088,3447093881,52991875331,15677268850,3123537618,274066474,1444898964,1134465510,1957805758,26082153366,62],p [b7,bH,y,z,o,D,h,f,F,c,O,be,b3,qm,g1,b,de,B] [-372992707,55904010,1489231818,1134465510,72235496,111774780,6703294910,785158216,1543879042,505718350,100759278,8840854,46609644,83227622,55904010,841359786,1637633602,2],p [b7,bH,y,r,bq,o,D,f,w,x,c,bG,O,be,bD,bC,b,B] [-1078895902,70194209,975575887,978902879,278263264,5640817164,223549560,7545468401,1113450733,1390982647,1011436700,13406589820,201518556,17681708,93219288,41613811,1682719572,4],p [b7,y,z,bq,o,D,h,bN,f,x,c,O,be,b3,bC,dp,b,B] [-3517464542,2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,604555668,53045124,279657864,124841433,70194209,5048158716,12],p [b7,y,z,bq,o,D,bN,f,x,c,bG,O,be,bD,bC,dp,b,B] [-3517464542,2897757828,4621369653,854103014,18607112508,670648680,823017286,27651761807,10590397195,3034310100,40219769460,604555668,53045124,279657864,124841433,70194209,5048158716,12],p [b7,y,z,D,i,q,h,F,c,O,be,b3,dp,b,bg,eE,g,B] [-2029517373,2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,201518556,17681708,93219288,37269340,1682719572,3978778296,4537818396,456842600,4],p [b7,y,z,D,i,q,F,c,bG,O,be,bD,dp,b,bg,eE,g,B] [-2029517373,2083999476,2776484892,223549560,172129812,166455244,965919276,1011436700,13406589820,201518556,17681708,93219288,37269340,1682719572,3978778296,4537818396,456842600,4],p [b7,z,db,o,D,h,f,w,c,O,be,b3,e,fs,b,l,bJ,B] [-2162818948,495489802,679489879,9952817434,447099120,26813179640,4275996582,6206468589,2022873400,403037112,35363416,186438576,3202079676,111808020,3365439144,2869169188,2477059958,8],p [b7,z,o,D,gf,h,f,w,x,c,O,be,b3,e,b,l,bg,B] [-540704737,743137440,2827949298,111774780,27952005,6703294910,2367754014,482959638,2216850154,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2],p [b7,r,o,D,e1,h,f,w,c,O,be,b3,e,b,l,bg,bw,B] [-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,838592152,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,203407586,2],p [b7,r,db,o,D,dA,h,f,w,x,c,O,be,b3,e,b,l,B] [-540704737,743137440,419280075,1989389148,111774780,27952005,6703294910,1249673814,622719663,635152564,505718350,100759278,8840854,46609644,800519919,841359786,717292297,2],p [b7,y,r,o,D,e3,h,f,w,c,O,be,b3,e,b,l,bg,B] [-1081409474,220468472,1486274880,3419738196,223549560,9317335,13406589820,1822204372,1863531004,1011436700,201518556,17681708,93219288,1380571366,1682719572,1214116122,372693400,4],p [b7,r,o,D,gj,h,f,w,x,c,O,be,b3,e,b,l,bg,B] [-2162818948,2972549760,7584863192,447099120,9317335,26813179640,4253308456,4167998952,304449856,2022873400,403037112,35363416,186438576,3202079676,3365439144,2869169188,372693400,8],p [b7,r,o,D,f,w,x,c,bG,O,be,bD,e,fs,b,l,bg,B] [-540704737,743137440,2827949298,111774780,2367754014,482959638,215872489,505718350,6703294910,100759278,8840854,46609644,800519919,27952005,841359786,717292297,279520050,2],p [b7,o,D,eY,h,w,x,c,O,be,b3,e,df,b,l,bJ,de,B] [-2162818948,7598946654,447099120,65446281,26813179640,7876938072,95722063,2022873400,403037112,35363416,186438576,3202079676,46361739,3365439144,2869169188,2045314980,3911418,8],p [b7,y,o,D,eZ,h,w,c,O,be,b3,e,df,b,l,bJ,bY,B] [-2162818948,1959477012,4985006832,447099120,65446281,26813179640,7226386680,2022873400,403037112,35363416,186438576,1242602664,46361739,3365439144,909692176,2045314980,1867666367,8],p [b7,y,o,D,f0,h,w,c,O,be,b3,e,df,b,l,bJ,bY,B] [-4325637896,3918954024,9970013664,894198240,65446281,53626359280,13143847740,4045746800,806074224,70726832,372877152,2485205328,158169759,6730878288,1819384352,2781704340,4062564139,16],p [b7,y,o,D,f1,h,w,c,O,be,b3,e,df,b,l,bJ,bY,B] [-14058323162,14045526198,31093618788,2906144280,65446281,174285667660,45008124990,13148677100,2619741228,229862204,1211850744,6767991696,334074444,21875354436,4604073524,12640084560,11648984278,52],p [b7,y,o,D,f2,h,w,c,O,be,b3,e,df,b,l,bJ,bY,B] [-30279465272,27432678168,69790095648,6259387680,65446281,375384514960,98551562280,28320227600,5642519568,495087824,2610140064,17396437296,779956908,47116148016,12735690464,26016558480,26801791948,112],p [b7,y,r,o,D,gf,h,x,c,O,be,b3,e,b,l,bg,de,B] [-540704737,482959638,743137440,1161112653,111774780,27952005,6703294910,289835707,505718350,100759278,8840854,46609644,317560281,841359786,234332659,279520050,1666836645,2],p [b7,r,o,D,e1,h,f,w,c,O,be,b3,e,b,l,bg,bY,B] [-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,1041999738,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,203407586,2],p [b7,r,o,D,dA,h,f,w,c,O,be,b3,e,df,b,l,bY,B] [-1081409474,927234780,3419738196,223549560,27952005,13406589820,822227328,2643039576,1011436700,201518556,17681708,93219288,1601039838,27952005,1682719572,1434584594,546575197,4],p [b7,r,o,D,e3,h,f,w,c,O,be,b3,e,b,l,bg,bY,B] [-1081409474,1486274880,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,220468472,4],p [b7,y,o,D,i,q,h,f,F,c,O,be,b3,df,b,jf,g,B] [-540704737,1601039838,591788898,111774780,654462810,83227622,6703294910,913415550,1601039838,505718350,100759278,8840854,46609644,27952005,841359786,838560150,419248073,2]]
@[reducible] def c16:List FQ.C:=[p [b7,y,z,o,D,q,f,F,c,bG,O,be,bD,df,b,bg,g,B] [-540704737,1601039838,184097340,591788898,111774780,83227622,1097512890,1601039838,505718350,6703294910,100759278,8840854,46609644,27952005,841359786,838560150,235150733,2],p [b7,z,r,db,o,D,h,f,w,c,O,be,b3,e,fy,b,l,B] [-540704737,622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,100759278,8840854,46609644,800519919,27952005,841359786,717292297,2],p [b7,z,r,db,o,D,f,w,c,bG,O,be,bD,e,fy,b,l,B] [-540704737,622687661,120449779,419280075,1989389148,111774780,1249673814,622719663,505718350,6703294910,100759278,8840854,46609644,800519919,27952005,841359786,717292297,2],p [b7,o,D,eY,h,f,w,x,c,O,be,b3,e,bZ,b,l,bJ,B] [-4325637896,17060185704,894198240,177254301,53626359280,2797350012,15753876144,4140014777,4045746800,806074224,70726832,372877152,6404159352,46361739,6730878288,5738338376,5481482130,16],p [b7,z,o,D,e1,h,f,w,x,c,O,be,b3,e,b,l,bg,B] [-540704737,743137440,1709869098,111774780,27952005,6703294910,690633714,1041999738,539729854,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2],p [b7,z,o,D,dA,h,f,w,x,c,O,be,b3,e,bZ,b,l,B] [-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,9710549069,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22],p [b7,z,o,D,e3,h,f,w,x,c,O,be,b3,e,b,l,bg,B] [-1081409474,1486274880,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1265806408,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,4],p [b7,z,o,D,gj,h,f,w,x,c,O,be,b3,e,b,l,bg,B] [-2162818948,2972549760,7584863192,447099120,9317335,26813179640,4253308456,4167998952,3276999616,2022873400,403037112,35363416,186438576,3202079676,3365439144,2869169188,372693400,8],p [b7,y,o,D,eZ,h,w,c,O,be,b3,e,bZ,b,l,bJ,bw,B] [-4325637896,3918954024,9970013664,894198240,177254301,53626359280,12803718881,4045746800,806074224,70726832,372877152,2485205328,46361739,6730878288,1819384352,5481482130,2576289259,16],p [b7,z,r,o,D,e1,h,f,w,c,O,be,b3,e,b,l,bg,B] [-540704737,203407586,539729854,1709869098,111774780,27952005,6703294910,690633714,1041999738,505718350,100759278,8840854,46609644,800519919,841359786,717292297,279520050,2],p [b7,r,o,D,dA,h,f,w,x,c,O,be,b3,e,bZ,b,l,B] [-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22],p [b7,z,r,o,D,e3,h,f,w,c,O,be,b3,e,b,l,bg,B] [-1081409474,220468472,1265806408,3419738196,223549560,9317335,13406589820,1381267428,2083999476,1011436700,201518556,17681708,93219288,1601039838,1682719572,1434584594,372693400,4],p [b7,r,o,D,f0,h,f,w,x,c,O,be,b3,e,bZ,b,l,B] [-5947752107,7335951690,21044720478,1229522580,223616040,73736244010,11230731504,11461997118,2374597379,5562901850,1108352058,97249394,512706084,8805719109,83856015,9254957646,7890215267,22],p [b7,y,o,D,f1,h,w,c,O,be,b3,e,bZ,b,l,bJ,bw,B] [-27035236850,28038548670,58767499380,5588739000,177254301,335164745500,78029132120,25285917500,5037963900,442042700,2330482200,11987447280,334074444,42067989300,7826066180,33816127560,13664561230,100],p [b7,y,o,D,f2,h,w,c,O,be,b3,e,bZ,b,l,bJ,bw,B] [-56233292648,50946402312,129610177632,11624577120,177254301,697142670640,165562073948,52594708400,10478964912,919448816,4847402976,32307669264,779956908,87501417744,23651996576,69486724680,30832945852,208],p [b7,y,z,D,i,q,F,c,bG,O,be,bD,dp,bZ,b,bg,g,B] [-26158084680,52099986900,69412122300,5588739000,38336883270,4161381100,24147981900,25285917500,335164745500,5037963900,442042700,2330482200,175430434,1134454599,42067989300,88124911410,9530307335,100],p [b7,o,D,eY,h,f,w,x,c,O,be,b3,e,d0,b,l,bJ,B] [-1081409474,4110507296,223549560,40450097,13406589820,467528808,4247547296,706608043,1011436700,201518556,17681708,93219288,1601039838,15453913,1682719572,1434584594,1486274880,4],p [b7,z,o,D,dA,h,f,w,x,c,O,be,b3,e,d0,b,l,B] [-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,2001875873,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4],p [b7,y,o,D,eZ,h,w,c,O,be,b3,e,d0,b,l,bJ,bw,B] [-1081409474,979738506,2492503416,223549560,40450097,13406589820,3336151459,1011436700,201518556,17681708,93219288,621301332,15453913,1682719572,454846088,1486274880,740659271,4],p [b7,r,o,D,dA,h,f,w,x,c,O,be,b3,e,d0,b,l,B] [-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,515600993,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4],p [b7,r,o,D,f0,h,f,w,x,c,O,be,b3,e,d0,b,l,B] [-1081409474,1486274880,3978778296,223549560,39132807,13406589820,2499347628,2083999476,515600993,1011436700,201518556,17681708,93219288,1601039838,16771203,1682719572,1434584594,4],p [b7,y,o,D,f1,h,w,c,O,be,b3,e,d0,b,l,bJ,bw,B] [-20546780006,21042037434,44930559084,4247441640,121350291,254725206580,62375625296,19217297300,3828852564,335952452,1771166472,9377719488,334074444,31971671868,6215069852,28239222720,12656772754,76],p [b7,y,o,D,f2,h,w,c,O,be,b3,e,d0,b,l,bJ,bw,B] [-43256378960,39189540240,99700136640,8941982400,121350291,536263592800,134255060300,40457468000,8060742240,707268320,3728771520,24852053280,779956908,67308782880,18193843520,59450995200,28817368900,160],p [b7,y,z,o,D,i,q,F,c,bG,O,be,bD,d0,b,bg,g,B] [-540704737,1041999738,1322744850,32748798,111774780,579607410,83227622,482959638,505718350,6703294910,100759278,8840854,46609644,27952005,841359786,1956640350,214583423,2]]
@[reducible] def c17:List FQ.C:=[p [e4,bH,y,z,o,D,h,f,c,O,bD,ek,bC,g1,b,bw,de,B] [-1078895902,70194209,1392970783,978902879,1600954377,223549560,13406589820,22269355,1011436700,201518556,93219288,17681708,41613811,278263264,1682719572,1252582365,3483336259,4],p [e4,y,z,bq,o,D,h,bN,f,x,c,O,bD,ek,bC,dp,b,B] [-3517464542,2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,604555668,279657864,53045124,124841433,70194209,5048158716,12],p [e4,y,z,D,i,q,h,F,c,O,bD,ek,dp,b,bg,eE,g,B] [-2029517373,2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,201518556,93219288,17681708,37269340,1682719572,3978778296,4537818396,456842600,4],p [e4,r,o,D,h,f,w,x,c,O,bD,ek,e,fs,b,l,bg,B] [-540704737,743137440,2827949298,111774780,6703294910,2367754014,482959638,215872489,505718350,100759278,46609644,8840854,800519919,27952005,841359786,717292297,279520050,2],p [e4,y,z,o,D,q,h,f,F,c,O,bD,ek,df,b,bg,g,B] [-540704737,1601039838,184097340,591788898,111774780,83227622,6703294910,1097512890,1601039838,505718350,100759278,46609644,8840854,27952005,841359786,838560150,235150733,2],p [e4,z,r,db,o,D,h,f,w,c,O,bD,ek,e,fy,b,l,B] [-540704737,622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,100759278,46609644,8840854,800519919,27952005,841359786,717292297,2],p [e4,y,z,D,i,q,h,F,c,O,bD,ek,dp,bZ,b,bg,g,B] [-26158084680,52099986900,69412122300,5588739000,38336883270,4161381100,335164745500,24147981900,25285917500,5037963900,2330482200,442042700,175430434,1134454599,42067989300,88124911410,9530307335,100],p [e4,y,z,o,D,i,q,h,F,c,O,bD,ek,d0,b,bg,g,B] [-540704737,1041999738,1322744850,32748798,111774780,579607410,83227622,6703294910,482959638,505718350,100759278,46609644,8840854,27952005,841359786,1956640350,214583423,2],p [bH,y,z,o,D,h,f,c,el,O,bD,e5,bC,g1,b,bw,de,B] [70194209,1392970783,978902879,1600954377,223549560,13406589820,22269355,1011436700,17681708,201518556,93219288,1078895902,41613811,278263264,1682719572,1252582365,3483336259,4],p [y,z,bq,o,D,h,bN,f,x,c,el,O,bD,e5,bC,dp,b,B] [2897757828,4621369653,854103014,18607112508,670648680,40219769460,823017286,27651761807,10590397195,3034310100,53045124,604555668,279657864,3517464542,124841433,70194209,5048158716,12],p [y,z,D,i,q,h,F,c,el,O,bD,e5,dp,b,bg,eE,g,B] [2083999476,2776484892,223549560,172129812,166455244,13406589820,965919276,1011436700,17681708,201518556,93219288,2029517373,37269340,1682719572,3978778296,4537818396,456842600,4],p [r,o,D,h,f,w,x,c,el,O,bD,e,e5,fs,b,l,bg,B] [743137440,2827949298,111774780,6703294910,2367754014,482959638,215872489,505718350,8840854,100759278,46609644,800519919,540704737,27952005,841359786,717292297,279520050,2],p [y,z,o,D,q,h,f,F,c,el,O,bD,e5,df,b,bg,g,B] [1601039838,184097340,591788898,111774780,83227622,6703294910,1097512890,1601039838,505718350,8840854,100759278,46609644,540704737,27952005,841359786,838560150,235150733,2],p [z,r,db,o,D,h,f,w,c,el,O,bD,e,e5,fy,b,l,B] [622687661,120449779,419280075,1989389148,111774780,6703294910,1249673814,622719663,505718350,8840854,100759278,46609644,800519919,540704737,27952005,841359786,717292297,2],p [y,z,D,i,q,h,F,c,el,O,bD,e5,dp,bZ,b,bg,g,B] [52099986900,69412122300,5588739000,38336883270,4161381100,335164745500,24147981900,25285917500,442042700,5037963900,2330482200,26158084680,175430434,1134454599,42067989300,88124911410,9530307335,100],p [y,z,o,D,i,q,h,F,c,el,O,bD,e5,d0,b,bg,g,B] [1041999738,1322744850,32748798,111774780,579607410,83227622,6703294910,482959638,505718350,8840854,100759278,46609644,540704737,27952005,841359786,1956640350,214583423,2],p [bH,z,t,em,db,D,bn,h,c,b3,e,bx,dQ,b,l,N,g,B] [111808020,979940928,1177182072,8199483396,4155645708,223549560,201518556,13406589820,1011436700,93219288,1601039838,17681708,1839431347,505537500,1434584594,1255814628,4411924720,4],p [t,em,db,D,bn,i,h,c,b3,e,bx,dQ,df,b,l,N,g,B] [953566032,9988411716,4155645708,223549560,201518556,585371352,13406589820,1011436700,93219288,1601039838,17681708,1839431347,55904010,729153540,1434584594,3130219716,5224153618,4],p [t,em,db,D,bn,i,h,c,b3,e,bx,dQ,bZ,b,l,N,g,B] [569956366,5460072608,1611956104,111774780,100759278,106338976,6703294910,505718350,46609644,800519919,8840854,1082769036,27952005,271403420,717292297,1192416458,2612076809,2],p [z,t,em,db,D,bn,h,c,b3,e,bx,dQ,d0,b,l,N,g,B] [160015448,1326259432,10733798516,3410258908,223549560,201518556,13406589820,1011436700,93219288,1601039838,17681708,2212124747,55904010,356460140,1434584594,1479430668,5064138170,4],p [D,bn,i,h,c,fA,fB,b3,fz,bx,dQ,bC,b,jl,N,d6,g,B] [223549560,201518556,1197117600,13406589820,1011436700,6926139720,559040100,93219288,965919276,17681708,559040101,111808020,1682719572,280776836,6944483844,9010139196,3978714292,4],p [fD,hb,t,r,b0,bn,i,q,d,j,bG,bu,jt,bT,d8,b,g,J] [4420427,23304822,1,935601038,800519919,55887390,769784579,41613811,3351647455,27952005,1089860361,50379639,575414496,800519920,252859175,420679892,1375913417,1],p [fD,t,r,b0,bn,gn,i,q,d,j,bG,bu,bz,bT,d8,b,g,J] [4420427,191804833,168381710,800519919,55887390,47951208,2565251,41613811,3351647455,27952005,1473470025,50379639,23304822,992324752,252859175,228875060,1375913417,1],p [b7,t,r,b0,bn,i,q,d,d1,j,bG,dl,bz,bT,d8,b,g,J] [-34689927,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,50379639,27952005,1473470025,4420427,23304822,992324752,252859175,228875060,1375913417,1]]
@[reducible] def c18:List FQ.C:=[p [b7,d3,t,r,b0,bn,i,q,d,j,dl,bu,bz,e6,bT,b,g,J] [-34689927,-252859175,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,27952005,4420427,50379639,23304822,1473470025,992324752,228875060,1375913417,1],p [b7,dB,t,r,b0,bn,i,q,d,j,dl,bu,bz,bU,bT,b,g,J] [-104069781,-4167550900,575414499,505145130,2401559757,167662170,7695753,124841433,10054942365,83856015,13261281,151138917,69914466,252859175,2976974256,686625180,4127740251,3],p [b7,t,r,b0,bn,i,q,d,j,dl,bu,bz,gp,fE,bT,b,g,J] [-34689927,191804833,168381710,800519919,55887390,2565251,41613811,3351647455,27952005,4420427,50379639,23304822,1220610850,252859175,992324752,228875060,1375913417,1],p [fF,t,b0,i,q,d,b4,F,j,bu,bz,jy,hc,d8,b,dv,g,J] [481145273,191804833,968901629,826508293,41613811,3351647455,55887390,168381710,27952005,50379639,23304822,47951208,4420427,252859175,228875060,511179479,894768144,1],p [bA,b8,t,b0,i,q,d,F,c,j,en,jM,dU,e7,dd,b,g,J] [764038654,-138759708,191804833,968901629,826508293,41613811,3351647455,168381710,252859175,27952005,50379639,992324752,55887390,23304822,4420427,228875060,383588665,1],p [bA,b8,bM,q,d,w,F,c,j,e8,ep,er,dd,b,N,bw,f3,J] [764038654,-522369374,1210117959,41613811,3351647455,21001,409598040,252859175,27952005,23304822,50379639,55887390,4420427,420679893,1736120961,165795458,575414499,1],p [bA,f4,t,q,d,f,c,j,e8,ep,bP,er,dd,ea,b,bj,g,J] [764038654,1488487128,261184687,41613811,3351647455,1015747875,252859175,27952005,23304822,50379639,426782522,55887390,4420427,592598981,159495206,800519919,1375913417,1],p [bA,b8,eK,t,q,d,c,j,e8,ep,er,dd,b,N,bj,g,bw,J] [764038654,-138759708,826508293,191804833,41613811,3351647455,252859175,27952005,23304822,50379639,55887390,4420427,228875060,968901629,800519919,383588665,992324752,1],p [bA,d2,b8,t,i,q,d,c,j,e8,gu,ep,er,dd,b,bj,g,J] [764038654,968901629,-138759708,191804833,826508293,41613811,3351647455,252859175,27952005,23304822,992324752,50379639,55887390,4420427,228875060,800519919,383588665,1],p [gw,bA,l6,t,bn,i,q,d,d1,c,j,f8,gx,b,N,bj,g,J] [-34689927,764038654,992324752,191804833,55887390,826508293,41613811,3351647455,50379639,252859175,27952005,23304822,4420427,228875060,968901629,800519919,1375913417,1],p [fV,hz,eU,t,bq,bm,i,q,d,f,F,j,bE,eH,da,b,g,A] [110082700,945642940,11694933192,7876854724,11694933192,1105839020,8358672832,821738280,2000,8565054328,19571787916,557766540,12899613084,954519637,597584820,896507456,27448222640,20],p [fV,eU,t,bq,bm,i,q,d,bN,f,j,bE,bL,eH,da,b,g,A] [330248100,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,38698839252,2836928820,5700487731,1792754460,2689522368,82344667920,60],p [b5,eU,t,bq,bm,i,q,d,bN,f,j,bE,dn,bL,da,b,g,A] [6691232031,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,38698839252,330248100,2836928820,1792754460,2689522368,82344667920,60],p [b5,d3,eU,t,bq,bm,i,q,d,bN,f,j,dn,bL,ed,b,g,A] [6691232031,-1792754460,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,38698839252,2689522368,82344667920,60],p [b5,ff,eU,t,bq,bm,i,q,d,bN,f,j,dn,bL,bU,b,g,A] [6691232031,-38101254432,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,597584820,2689522368,82344667920,60],p [b5,eU,t,bq,bm,i,q,d,bN,f,j,dn,bL,gH,gJ,b,g,A] [6691232031,35084799576,23630564172,15513011660,3317517060,25076018496,2465214840,6000,19571787916,6123375068,1673299620,330248100,2836928820,36906084792,1792754460,2689522368,82344667920,60],p [bH,fW,r,bq,b0,bm,i,q,d,bL,dY,hA,da,b,dv,g,dS,A] [111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,189128588,630759573,22016540,119516964,1754672436,2098050660,4819752780,3725765892,4],p [bH,fW,r,bq,b0,bm,i,q,d,bQ,bL,lH,da,b,dv,g,dS,A] [111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,22016540,189128588,564709953,119516964,1754672436,2098050660,4819752780,3725765892,4],p [bH,fW,r,bq,b0,bm,ba,q,d,dn,bL,fg,da,b,dv,g,dS,A] [111553308,558338440,4047963836,111553308,2767942408,221167804,5412287744,164347656,400,22016540,189128588,564709953,119516964,7166960180,2098050660,4819752780,3725765892,4],p [t,b6,b0,i,d,b4,c,j,bE,fh,hB,e,bP,fj,b,lK,g,A] [341603337,485358802,1386953510,95481737,200,110583902,59758482,55776654,2789527252,94564294,11008270,82173828,56251029,974577766,535732881,974577766,3230181066,2],p [t,b6,b0,i,d,c,j,bE,dz,fX,hC,e,bP,fj,b,lN,g,A] [341603337,485358802,1386953510,95481737,200,59758482,55776654,2789527252,94564294,110583902,11008270,82173828,56251029,974577766,535732881,974577766,3230181066,2],p [bp,t,b6,b0,i,d,c,j,dz,fX,e,bP,dZ,fj,b,gL,g,A] [1108783812,341603337,485358802,1386953510,95481737,200,59758482,55776654,94564294,110583902,82173828,56251029,11008270,974577766,535732881,974577766,3230181066,2],p [bp,b8,r,bM,d,c,j,fA,fB,eV,eA,dZ,bC,b,N,d6,g,A] [1108783812,921225564,169278380,1140432026,200,59758482,35233197,2220735948,102717285,110583902,94564294,11008270,20543457,877336218,3294451396,2426170518,1501672953,2],p [bp,d2,t,r,q,d,c,j,bP,eV,eA,dZ,fj,b,gL,bj,g,A] [1108783812,1482435247,341603337,389877065,82173828,200,59758482,55776654,56251029,110583902,94564294,11008270,974577766,535732881,974577766,1551301166,2744822264,2]]
@[reducible] def c19:List FQ.C:=[p [dX,bf,t,bq,gv,ef,ba,d,b4,f,c,j,bE,bL,lZ,e,g,A] [10677780121,-50428774684,4691474852,19417349140,6550276388,31011425544,29866204784,8400,4644523884,16752300132,2509856244,2342619468,54288629264,3971700348,462347340,3451300776,84271109544,84],p [gM,bp,bf,q3,t,ef,bm,i,q,d,c,j,fh,bV,N,bj,g,A] [88060746,389561034,-359611389,1349803217,158113440,359611389,110583902,1375788570,82173828,200,59758482,55776654,94564294,11008270,1392830460,1551301166,2385210875,2],p [gM,bp,g0,d2,bf,bH,b6,bm,i,q,d,c,fh,bV,q7,b,bj,A] [-564709953,9669099408,3614212584,2197629888,3725765892,111553308,4729829664,221167804,6094153572,164347656,400,119516964,189128588,22016540,10107920884,1754672436,3102602332,4],p [gM,bf,t,b0,bm,i,d,c,j,f5,bE,fB,fh,bV,b,d7,g,A] [2230410677,-11694933192,7876854724,3129878864,1105839020,8358672832,2000,597584820,557766540,821738280,12302028264,11694933192,945642940,110082700,896507456,12383132796,27448222640,20],p [q8,bf,t,bq,ef,i,ba,d,b4,f,c,j,bE,ds,b9,e,g,A] [6691232031,-35084799576,2415299696,13869535100,21215264476,6550276388,18525742108,6000,3317517060,4479898508,1792754460,1673299620,36906084792,2836928820,330248100,2465214840,61129403444,60],p [eB,bp,bf,hL,bm,i,q,d,c,j,d4,dz,b,bJ,N,bj,g,A] [-341603337,6991820016,2387126196,7876854724,221167804,4822476456,164347656,400,119516964,111553308,22016540,189128588,1754672436,2387126196,6927459552,3102602332,5489644528,4],p [eB,bf,t,bm,i,q,d,c,j,qd,bE,d4,dz,b,N,bj,g,A] [2230410677,-11694933192,7876854724,1105839020,8358672832,821738280,2000,597584820,557766540,11694933192,12302028264,110082700,945642940,896507456,3129878864,15513011660,27448222640,20],p [eB,bf,bH,t,r,bm,ba,q,d,f,c,bE,d4,dz,qe,bj,g,A] [4121892055,-12141146424,111553308,9373204016,495216240,221167804,7618531580,164347656,400,18807873020,119516964,22064725224,22016540,189128588,12252699732,3102602332,29883490684,4],p [eB,bp,g0,d2,bf,qn,bm,i,q,d,c,j,d4,dz,b,bj,g,A] [-341603337,6991820016,2387126196,6927459552,2387126196,7876854724,221167804,4822476456,164347656,400,119516964,111553308,22016540,189128588,1754672436,3102602332,5489644528,4],p [eB,bf,t,b0,bm,i,d,c,j,f5,bE,fB,d4,dz,b,d7,g,A] [2230410677,-11694933192,7876854724,3129878864,1105839020,8358672832,2000,597584820,557766540,821738280,12302028264,11694933192,110082700,945642940,896507456,12383132796,27448222640,20],p [bR,bp,bf,bW,eK,d,b4,c,bX,bQ,dL,bC,g2,dt,N,bj,g,A] [-1457136417,9014806128,9080324676,2840852712,3409149540,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,1754672436,6927459552,2550800404,103956024,4],p [bR,bp,bf,bW,eC,qD,d,b4,c,bX,bQ,bC,g2,b,N,bj,g,A] [-4371409251,23070279880,27240974028,9516092762,1982827434,2980603878,1200,663503412,358550892,567385764,66049620,334659924,845596728,7246844742,20782378656,7652401212,5279541202,12],p [bR,bp,bf,eC,fl,d,b4,c,bX,bQ,bC,g2,b,N,bj,g,qG,A] [14186540865,53201699560,15513011660,197149676496,194514390220,4000,2211678040,1195169640,1891285880,220165400,3102602332,10766932768,214696400856,69274595520,21533865536,39383433620,1987069252,40],p [bR,bp,bf,bW,i,d,b4,c,bX,bQ,dL,bC,qH,dt,N,bj,g,A] [-1457136417,9014806128,9080324676,2840852712,3409149540,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,1754672436,6927459552,2550800404,103956024,4],p [bR,bp,bf,bH,d,b4,f,c,bX,bQ,dL,bC,dt,hN,qJ,bj,bt,A] [-9030349665,47188701048,19159215276,281865576,1600,884671216,74127962592,478067856,756514352,88066160,20854974256,164347656,7018689744,18055611420,21826914420,10766932768,25459450200,16],p [bR,bp,bf,bH,hP,i,d,b4,bN,c,bX,bQ,bC,dt,N,bj,g,A] [1561907971,437138296,-1998998476,140932788,13394874004,12729725100,800,442335608,2550800404,239033928,378257176,44033080,82173828,3509344872,13854919104,5383466384,10427487128,8],p [bR,bp,bf,bW,bH,hQ,qK,d,b4,c,bX,bQ,bC,dt,N,bj,g,A] [-2631546363,13791011144,16801796700,6616321282,187064466,3850535322,24334716,1200,663503412,358550892,567385764,66049620,123260742,5264017308,20782378656,8075199576,9049244126,12],p [bR,bp,bf,eC,fl,d,b4,c,bX,bQ,dL,bC,g2,b,N,bj,g,A] [673503117,3333100704,557766540,10177035240,8522558136,400,221167804,119516964,189128588,22016540,1987069252,111553308,281865576,11931707676,6927459552,2550800404,2944808736,4],p [bR,bp,bf,bH,fl,hR,d,b4,c,bX,bQ,dL,dt,N,bj,g,qN,A] [12843386241,81898894128,6577148892,6577148892,146349549888,5094777336,12400,6856201924,3705025884,5862986228,682512740,83026374508,54394845516,214751246112,96180672292,80575456968,3118996344,124],p [bR,bp,bf,bH,eC,fl,d,b4,c,bX,bQ,dL,bC,b,N,bj,g,A] [462103935,2769369552,275900964,70466394,4610190114,5422036800,400,221167804,119516964,189128588,22016540,2550800404,41086914,6364862550,6927459552,2691733192,2662943160,4],p [bR,bp,bf,bW,bH,hS,hR,d,b4,c,bX,bQ,dL,dt,N,bj,g,A] [-11363692773,99542126096,75269786292,24391591648,2095011348,247608120,3451300776,8400,4644523884,2509856244,3971700348,462347340,60964626276,36848121156,145476650592,65154648972,27831305816,84],p [bR,bp,bf,eC,fl,hS,d,b4,c,bX,bQ,dL,bC,b,N,bj,g,A] [818508279,5256873528,410869140,13589296656,9293812932,140932788,800,442335608,239033928,378257176,44033080,5383466384,82173828,17098641528,13854919104,5383466384,5184953532,8],p [bR,bp,bf,bH,r,b6,d,b4,c,bX,bQ,qR,ey,bC,b,N,d7,A] [-893405265,7106998992,275900964,70466394,221567766,590278920,400,221167804,119516964,189128588,22016540,3635207764,1084407360,41086914,1754672436,6115612866,2691733192,4],p [bR,bp,bf,bW,b6,d,b4,c,bX,bQ,dL,e,eD,b,l,hN,N,A] [-899369877,7904885664,4618192356,887266668,181943016,400,221167804,119516964,189128588,22016540,4784320876,1551301166,55776654,1754672436,1386953510,1398625812,6745516536,4]]
@[reducible] def c20:List FQ.C:=[p [bR,bp,bf,r,hT,d,b4,f,c,bX,bQ,e,eD,b,l,g,qS,A] [-8933934197,47566348120,22674390248,31265313156,14082059388,400,221167804,24337853604,119516964,189128588,22016540,1551301166,859233086,1754672436,1386953510,19571703916,1606912864,4],p [bR,bp,bf,hQ,qT,r,d,b4,c,bX,bQ,e,fm,b,l,N,g,A] [-1024810011,5221750600,-715476136,8592330860,334659924,1286280080,1200,663503412,358550892,567385764,66049620,4653903498,7876854724,5264017308,4160860530,11619243852,715224136,12],p [bR,bp,g0,d2,bf,r,q,d,b4,c,bX,bQ,eD,b,bj,g,bt,A] [-2698109631,14146015240,2073356564,-22317654800,3746656184,2668349920,493042968,1200,663503412,358550892,567385764,66049620,167329962,5264017308,9307806996,16468933584,10107920884,12],p [bR,bp,bf,hP,i,d,b4,bN,c,bX,bQ,e,g3,dt,l,N,g,A] [1564890277,460996744,-1987069252,13454520124,12931191168,800,442335608,871536172,239033928,378257176,44033080,3102602332,111553308,3509344872,2773907020,16085985264,15441421376,8],p [bR,bp,bf,bW,b6,d,b4,f,c,bX,bQ,e,g4,g5,b,l,g,A] [-4371409251,23070279880,33202181784,12496696640,30050518956,1200,663503412,9268140300,358550892,567385764,66049620,4653903498,5961207756,334659924,5264017308,4160860530,14675151184,12],p [bp,bf,bW,bH,r,bq,b0,bm,d,c,bL,g6,fg,bC,b,g,bt,A] [42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,1702157292,198148860,8040647385,369782226,15792051924,31530660946,9398559752,36],p [bp,bf,r,bm,d,f,c,bL,g6,e,fg,fm,eD,b,l,g,bt,A] [14146015240,3746656184,4741706484,663503412,1200,18170941672,358550892,567385764,66049620,4653903498,2698109631,2073356564,167329962,5264017308,4160860530,12322220456,8034564320,12],p [bp,bf,bW,b6,bm,d,c,bL,g6,e,ey,fg,g3,b,l,g,bt,A] [14146015240,1193311770,955537130,4741706484,663503412,1200,358550892,567385764,66049620,4653903498,2232209337,2698109631,167329962,5264017308,4160860530,22483882744,4846817853,12],p [bp,bf,bW,b6,bm,d,f,c,bL,g6,e,fg,g4,g5,b,l,g,A] [23070279880,33202181784,12496696640,30050518956,663503412,1200,9268140300,358550892,567385764,66049620,4653903498,4371409251,5961207756,334659924,5264017308,4160860530,14675151184,12],p [bp,bf,bW,bH,r,bq,b0,bm,d,c,dn,bL,g7,bC,b,g,bt,A] [42151744344,41882880124,15393031130,634197546,14085942116,6779321942,3887632902,1990510236,3600,1075652676,198148860,1702157292,8040647385,369782226,15792051924,31530660946,9398559752,36],p [bp,bf,r,bm,d,f,c,dn,bL,e,g7,fm,eD,b,l,g,bt,A] [14146015240,3746656184,4741706484,663503412,1200,18170941672,358550892,66049620,567385764,4653903498,2698109631,2073356564,167329962,5264017308,4160860530,12322220456,8034564320,12],p [bp,bf,bW,b6,bm,d,c,dn,bL,e,ey,g7,g3,b,l,g,bt,A] [14146015240,1193311770,955537130,4741706484,663503412,1200,358550892,66049620,567385764,4653903498,2232209337,2698109631,167329962,5264017308,4160860530,22483882744,4846817853,12],p [bp,bf,bW,b6,bm,d,f,c,dn,bL,e,g7,g4,g5,b,l,g,A] [23070279880,33202181784,12496696640,30050518956,663503412,1200,9268140300,358550892,66049620,567385764,4653903498,4371409251,5961207756,334659924,5264017308,4160860530,14675151184,12],p [eF,bf,d3,t,bq,ef,bm,i,ba,d,f,j,ds,b9,e,qX,g,A] [-38698839252,-35084799576,-1792754460,2415299696,13869535100,21215264476,3317517060,6550276388,18525742108,6000,4479898508,1673299620,2836928820,330248100,2465214840,6691232031,61129403444,60],p [qY,eF,bf,d3,t,bq,ef,i,ba,d,b4,f,j,ds,b9,e,g,A] [6691232031,-38698839252,-35084799576,-1792754460,2415299696,13869535100,21215264476,6550276388,18525742108,6000,3317517060,4479898508,1673299620,2836928820,330248100,2465214840,61129403444,60],p [eF,bf,d3,bW,bH,r,bq,bm,d,ds,b9,fp,bC,b,N,g,bt,A] [13692030556,14824878464,-358550892,5562969588,211399182,5127273250,2691733192,663503412,1200,567385764,66049620,2680215795,123260742,5264017308,3887632902,10078261104,2268934828,12],p [eF,bf,d3,r,bm,hT,d,f,ds,b9,fp,e,fm,eD,b,l,qZ,A] [142340493468,68023170744,-358550892,132939347300,663503412,22674474248,1200,131728672560,567385764,66049620,26801802591,4653903498,19571703916,2577699258,5264017308,4160860530,4820738592,12],p [eF,bf,d3,r0,bq,bm,q,d,F,ds,b9,fp,fm,eD,b,g,bt,A] [404672589476,-29498303192,-26413249044,22912648156,475549622628,48878084684,36320831976,88400,740973752512,41797417948,4865655340,84197502037,437348154876,870316456,387782608356,338515130936,154517695872,884],p [eF,bf,d3,bW,bm,d,bN,hu,ds,b9,fp,e,g3,b,l,N,g,A] [13787464348,17201176308,-358550892,6727260062,663503412,1200,1307304258,3024505371,567385764,66049620,2698109631,4653903498,167329962,5264017308,4160860530,27153483267,25508388115,12],p [eF,bf,d3,bW,b6,bm,d,f,ds,b9,fp,e,g4,g5,b,l,g,A] [22711728988,33202181784,-358550892,12496696640,30050518956,663503412,1200,9268140300,567385764,66049620,4371409251,4653903498,5961207756,334659924,5264017308,4160860530,14675151184,12],p [ff,bf,t,bq,ef,bm,i,ba,d,f,j,ds,b9,bU,e,r1,g,A] [-38101254432,-35084799576,2415299696,13869535100,21215264476,3317517060,6550276388,18525742108,6000,4479898508,1673299620,2836928820,330248100,597584820,2465214840,6691232031,61129403444,60],p [r2,ff,bf,bW,t,bq,ef,i,ba,d,b4,j,ds,b9,bU,e,g,A] [7357493661,-42137586512,-38069850834,1119974627,2226374859,16643442120,24786332595,9204301218,20214936201,7200,3981020472,2007959544,3404314584,396297720,717101784,2958257808,72907294282,72],p [ff,bf,bW,bH,r,bq,bm,q,d,bN,ds,b9,r3,bU,b,g,bt,A] [59866957696,65019350288,28766856372,2342619468,70871500492,21718216324,4644523884,3451300776,8400,1905621972,3971700348,462347340,11858909013,836618748,36848121156,84173059248,13221733444,84],p [bf,bW,t,bq,ef,bm,i,d,j,ds,b9,e,gH,gJ,b,g,bt,A] [-2879958730,2008323467,742124953,5547814040,3357115091,1327006824,9806412473,2400,669319848,1134771528,132099240,986085936,487805584,717101784,3071679481,27572428610,4904995774,24]]
@[reducible] def c21:List FQ.C:=[p [bb,r4,r,o,b1,h,f,x,c,j,bd,bk,U,e,g1,b,l,V] [-1771721276,751309407,31143917629,8732123870,99195466,298288160,45172647883,6761816663,547170252,55354550,77216016,11884996,49714660,751309407,751309407,996574956,614543549,2],p [bb,y,z,b1,i,q,h,F,c,bd,bk,U,dp,b,bg,eE,g,V] [-1552721743,1423609971,2306056287,148793199,230172645,205148787,447432240,593291721,820755378,115824024,17827494,74571990,27677275,1494862434,3074022075,3489181200,214372288,3],p [bb,r,o,b1,h,f,w,x,c,bd,bk,U,e,fs,b,l,bJ,V] [-545875212,553604178,2879666300,99195466,298288160,2323873792,949073314,296436061,547170252,77216016,11884996,49714660,751309407,27677275,996574956,614543549,276772750,2],p [bb,z,o,b1,gf,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-545875212,830376928,2879666300,99195466,27677275,298288160,2600646542,395527814,2372290364,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2],p [bb,y,r,o,b1,e1,q,h,f,F,c,bd,bk,U,b,bg,de,V] [-545875212,949073314,830376928,942225050,99195466,27677275,136765858,298288160,1177456170,395527814,547170252,77216016,11884996,49714660,996574956,276772750,830350250,2],p [bb,r,db,o,b1,dA,h,f,w,x,c,bd,bk,U,e,b,l,V] [-545875212,830376928,415159125,2049348050,99195466,27677275,298288160,1493555542,533914189,711595186,547170252,77216016,11884996,49714660,751309407,996574956,614543549,2],p [bb,y,r,o,b1,e3,h,f,w,c,bd,bk,U,e,b,l,bg,V] [-3275251272,158792884,4982261568,10635451800,595172796,27677275,1789728960,5957646020,5535647000,3283021512,463296096,71309976,298287960,4349063558,5979449736,3528468410,1107091000,12],p [bb,r,o,b1,gj,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-6550502544,9964523136,23485085600,1190345592,27677275,3579457920,15708484504,11388879768,1896596232,6566043024,926592192,142619952,596575920,9015712884,11958899472,7374522588,1107091000,24],p [bb,y,o,b1,i,q,h,w,F,c,bd,bk,U,df,b,bJ,bY,V] [-545875212,1052274443,665484300,99195466,553486822,136765858,298288160,2110980871,601930072,547170252,77216016,11884996,49714660,27677275,996574956,830318250,865471496,2],p [bb,r,o,b1,gf,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-545875212,830376928,2879666300,99195466,27677275,298288160,2600646542,395527814,1541913436,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2],p [bb,r,o,b1,e1,h,f,w,c,bd,bk,U,e,b,l,bg,bY,V] [-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,949073314,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,118723064,2],p [bb,r,o,b1,dA,h,f,w,c,bd,bk,U,e,df,b,l,bY,V] [-1091750424,1107208356,3545150600,198390932,27677275,596576320,1326474584,2451692128,1094340504,154432032,23769992,99429320,1502618814,27677275,1993149912,1229087098,375832503,4],p [bb,r,o,b1,e3,h,f,w,c,bd,bk,U,e,b,l,bg,bY,V] [-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5694439884,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,158792884,12],p [bb,y,o,b1,i,q,h,f,F,c,bd,bk,U,df,b,jf,g,V] [-545875212,1502618814,665484300,99195466,553486822,136765858,298288160,900688742,1502618814,547170252,77216016,11884996,49714660,27677275,996574956,830318250,415127125,2],p [bb,z,db,o,b1,h,f,w,x,c,bd,bk,U,e,fy,b,l,V] [-545875212,830376928,415159125,2049348050,99195466,298288160,1493555542,533914189,296494739,547170252,77216016,11884996,49714660,751309407,27677275,996574956,614543549,2],p [bb,o,b1,eY,h,f,w,x,c,bd,bk,U,e,bZ,b,l,bJ,V] [-21835008480,81970401320,3967818640,830288911,11931526400,9914324980,82251266800,16004192755,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,80],p [bb,z,r,o,b1,e1,h,f,w,c,bd,bk,U,e,b,l,bg,V] [-545875212,118723064,711653864,1772575300,99195466,27677275,298288160,940010042,949073314,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2],p [bb,r,o,b1,dA,h,f,w,x,c,bd,bk,U,e,bZ,b,l,V] [-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,83031825,10962324516,6759979039,22],p [bb,r,o,b1,e3,h,f,w,c,bd,bk,U,e,b,l,bg,bw,V] [-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5535647000,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,158792884,12],p [bb,o,b1,eZ,h,w,c,bd,bk,U,e,bZ,b,l,bJ,N,bw,V] [-21835008480,48758844880,3967818640,830288911,11931526400,65043903115,21886810080,3088640640,475399840,1988586400,30052376280,276802089,39862998240,24581741960,30447056230,39903009680,33813141905,80],p [bb,z,r,o,b1,e3,h,f,w,c,bd,bk,U,e,b,l,bg,V] [-3275251272,158792884,4823468684,10635451800,595172796,27677275,1789728960,5640060252,5694439884,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,12],p [bb,r,o,b1,f0,h,f,w,x,c,bd,bk,U,e,bZ,b,l,V] [-6004627332,8303827958,21712510300,1091150126,221418200,3281169760,13938156212,10439806454,3260796671,6018872772,849376176,130734956,546861260,8264403477,83031825,10962324516,6759979039,22],p [bb,o,b1,f1,h,w,c,bd,bk,U,e,bZ,b,l,bJ,N,bw,V] [-136468803000,288137002280,24798866500,830288911,74572040000,397183644220,136792563000,19304004000,2971249000,12428665000,187827351750,1937585284,249143739000,153635887250,188218379160,282605366940,216521442600,500],p [bb,o,b1,f2,h,w,c,bd,bk,U,e,bZ,b,l,bJ,N,bw,V] [-283855110240,633864983440,51581642320,830288911,155109843200,841419295940,284528531040,40152328320,6180197920,25851623200,390680891640,4428716068,518218977120,319562645480,387508841880,518739125840,427116511100,1040]]
@[reducible] def c22:List FQ.C:=[p [bb,g0,d2,f6,b1,i,q,h,dr,c,r5,bd,bk,U,bZ,b,bj,V] [-545875212,2214182000,3435517486,2583230239,99195466,1218971122,136765858,298288160,441606700,547170252,4935830614,77216016,11884996,49714660,27677275,996574956,1502618814,2],p [bb,y,b1,eY,i,q,h,w,F,x,c,bd,bk,U,b,bg,fq,V] [-545875212,1994531493,99195466,27677275,2049289372,136765858,298288160,1280662621,2486444172,656778629,547170252,77216016,11884996,49714660,996574956,276772750,2879666300,2],p [bb,y,bM,b1,eZ,q,h,w,F,x,c,bd,bk,U,b,bg,fq,V] [-545875212,1717758743,942198372,99195466,27677275,136765858,298288160,61691499,2875097044,768658751,547170252,77216016,11884996,49714660,996574956,276772750,1772575300,2],p [bb,y,b1,f0,i,q,h,bN,w,F,x,c,bd,bk,U,b,fq,V] [-545875212,1717758743,99195466,27677275,1218971122,136765858,298288160,830318250,450344371,1932898672,380005879,547170252,77216016,11884996,49714660,996574956,2879666300,2],p [bb,y,bM,b1,f1,q,h,w,F,x,c,bd,bk,U,b,bg,fq,V] [-3275251272,10306552458,5653190232,595172796,27677275,820595148,1789728960,370148994,17250582264,5165498006,3283021512,463296096,71309976,298287960,5979449736,1107091000,10635451800,12],p [bb,y,bM,b1,f2,q,h,w,F,x,c,bd,bk,U,b,bg,fq,V] [-6550502544,20613104916,13520562464,1190345592,27677275,1641190296,3579457920,740297988,36715346528,12545178012,6566043024,926592192,142619952,596575920,11958899472,1107091000,23485085600,24],p [bb,o,b1,eY,h,f,w,x,c,bd,bk,U,e,d0,b,l,bJ,V] [-5458752120,19569926700,991954660,184505387,2982881600,1094570800,22408163960,2040366725,5471702520,772160160,118849960,497146600,7513094070,92267363,9965749560,6145435490,8303769280,20],p [bb,r,o,b1,e1,h,f,w,c,bd,bk,U,e,b,l,bg,bw,V] [-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,830350250,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,118723064,2],p [bb,r,o,b1,dA,h,f,w,x,c,bd,bk,U,e,d0,b,l,V] [-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,675903947,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4],p [bb,z,o,b1,e3,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-3275251272,4982261568,10635451800,595172796,27677275,1789728960,5640060252,5694439884,4823468684,3283021512,463296096,71309976,298287960,4507856442,5979449736,3687261294,1107091000,12],p [bb,z,o,b1,gj,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-6550502544,9964523136,23485085600,1190345592,27677275,3579457920,15708484504,11388879768,11861119368,6566043024,926592192,142619952,596575920,9015712884,11958899472,7374522588,1107091000,24],p [bb,y,o,b1,eZ,h,w,c,bd,bk,U,e,d0,b,l,bJ,bw,V] [-5458752120,4987876210,12189711220,991954660,184505387,2982881600,17068315205,5471702520,772160160,118849960,497146600,2525217860,92267363,9965749560,1157559280,8303769280,4042080285,20],p [bb,z,o,b1,e1,h,f,w,x,c,bd,bk,U,e,b,l,bg,V] [-545875212,830376928,1772575300,99195466,27677275,298288160,940010042,949073314,711653864,547170252,77216016,11884996,49714660,751309407,996574956,614543549,276772750,2],p [bb,z,o,b1,dA,h,f,w,x,c,bd,bk,U,e,d0,b,l,V] [-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,2336657803,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4],p [bb,z,o,b1,f0,h,f,w,x,c,bd,bk,U,e,d0,b,l,V] [-1091750424,1660753856,4098696100,198390932,38748185,596576320,2987111084,1898146628,2336657803,1094340504,154432032,23769992,99429320,1502618814,16606365,1993149912,1229087098,4],p [bb,y,o,b1,f1,h,w,c,bd,bk,U,e,d0,b,l,bJ,bw,V] [-103716290280,105839971210,220534189960,18847138540,553516161,56674750400,319685354220,103962347880,14671043040,2258149240,9445785400,36908816120,1937585284,189349241640,10923303100,157771616320,70341836870,380],p [bb,y,o,b1,f2,h,w,c,bd,bk,U,e,d0,b,l,bJ,bw,V] [-218350084800,199515048400,487588448800,39678186400,553516161,119315264000,686422715940,218868100800,30886406400,4753998400,19885864000,101008714400,4428716068,398629982400,46302371200,332150771200,157993103660,800],p [bb,bH,y,r,bq,o,b1,h,f,w,x,c,bd,bk,U,bC,b,V] [-1306686556,42326171,584342945,315846757,384240816,7048949392,198390932,596576320,9095637275,883931419,2574299925,1094340504,154432032,23769992,99429320,68382929,1993149912,4],p [bb,bH,y,z,o,b1,bN,f,w,x,c,bS,bd,bk,eg,hV,b,V] [-4831270460,459105813,9426010458,20495237230,24240603096,1190345592,459105813,46602254506,2666016318,21961557229,6566043024,3579457920,926592192,142619952,596575920,68382929,11958899472,24],p [gU,bH,y,r,bq,o,b1,h,f,w,x,c,bd,eg,hW,bC,b,V] [-1306686556,42326171,584342945,315846757,384240816,7048949392,198390932,596576320,9095637275,883931419,2574299925,1094340504,154432032,99429320,23769992,68382929,1993149912,4],p [bH,y,z,bq,o,b1,h,f,c,hX,bd,eg,gV,bC,b,bw,de,V] [42326171,584342945,315846757,384240816,3274871291,198390932,596576320,1547481073,1094340504,23769992,154432032,99429320,1306686556,68382929,1993149912,883931419,3774078101,4],p [y,z,bq,o,b1,q,h,f,w,x,c,hX,bd,eg,gV,dp,b,V] [504225423,2491042767,415159125,3489181200,148793199,205148787,447432240,5739738909,89066298,2540410844,820755378,17827494,115824024,74571990,680426443,27677275,1494862434,3],p [t,em,db,b1,bl,i,h,c,j,U,e,bx,dM,b,l,N,g,V] [1219029800,11453772484,5726886242,297586398,231648048,4706190416,894864480,1641510756,166063650,149143980,2253928221,35654988,2558685671,1770695068,1843630647,5430433258,8164849842,6],p [t,em,db,b1,bl,i,h,c,U,e,bx,dM,df,b,l,N,g,V] [997201700,9665515156,4002439328,198390932,154432032,443538844,596576320,1094340504,99429320,1502618814,23769992,1751919239,55354550,995948212,1229087098,2882228172,5166460478,4]]
@[reducible] def c23:List FQ.C:=[p [t,em,db,b1,bl,i,h,c,U,e,bx,dM,bZ,b,l,N,g,V] [1772575300,15882136484,4619795242,297586398,231648048,111762766,894864480,1641510756,149143980,2253928221,35654988,3112231171,83031825,1217149568,1843630647,3216251258,7749690717,6],p [z,t,em,db,b1,bl,h,c,U,e,bx,dM,d0,b,l,N,g,V] [883565468,4098696100,31210727468,9793135984,595172796,463296096,1789728960,3283021512,298287960,4507856442,71309976,6362848717,166063650,1880753636,3687261294,3334755048,14615815966,12],p [b1,bl,i,h,c,fA,fB,U,fr,bx,dM,bC,b,jl,N,d6,g,V] [49597733,38608008,249066136,149144080,273585126,1795614743,138386375,24857330,197763907,5942498,138386375,27677275,498287478,42326171,1717758743,2270151400,1024658025,1],p [g9,hY,r,b6,b0,bl,i,d,j,bS,br,e,bT,d5,b,d6,W] [5942498,24857330,1664113984,48616110,5028649,49597733,1542614123,149144080,27677275,1035652550,38608008,68382929,751309407,273585126,498287478,609514900,1],p [g9,t,r,b6,b0,bl,gn,i,d,j,bS,br,bv,e,bT,d5,b,W] [17827494,609514900,725737652,145848330,1843630647,148793199,152378725,361238069,447432240,83031825,4325987450,115824024,74571990,205148787,2863443121,820755378,885347534,3],p [bb,t,r,b6,b0,bl,q,d,d1,j,bS,dq,bv,e,bT,d5,b,W] [-197792486,1219029800,728999166,291696660,4409737432,297586398,361238069,894864480,231648048,166063650,8651974900,35654988,149143980,49059505,5726886242,1641510756,1770695068,6],p [bb,d3,t,r,b6,b0,bl,i,d,j,dq,br,bv,eh,e,bT,b,W] [-98896243,-820755378,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,4325987450,205148787,2863443121,885347534,3],p [bb,ga,t,r,b6,b0,bl,i,d,j,dq,br,bv,bU,e,bT,b,W] [-98896243,-4052402324,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,273585126,205148787,2863443121,885347534,3],p [bb,t,r,b6,b0,bl,i,d,j,dq,br,bv,e,gX,gb,bT,b,W] [-98896243,609514900,725737652,145848330,1843630647,148793199,361238069,447432240,83031825,17827494,115824024,74571990,205148787,3505232072,820755378,2863443121,885347534,3],p [t,r,b6,b0,i,d,b4,j,bS,br,bv,hZ,e,bT,gY,d5,b,W] [609514900,725737652,145848330,1843630647,361238069,447432240,148793199,83031825,4325987450,115824024,74571990,152378725,205148787,2863443121,17827494,820755378,885347534,3],p [bF,b8,t,b6,ba,d,f,c,j,ej,fu,dN,e,e0,dP,rE,d7,W] [1481102780,-2346301379,2488921331,4088772365,1492346375,298288160,10608940203,547170252,55354550,77216016,3991540145,99195466,136765858,49714660,11884996,6247734193,1229087098,2],p [bF,b8,h2,i,d,x,c,j,ej,fu,dN,e,e0,dP,b,l,N,W] [1481102780,142619952,1219029800,2381416672,298288160,1599851034,547170252,55354550,77216016,1502618814,99195466,751309407,49714660,11884996,996574956,614543549,3435517486,2],p [bF,b8,h2,i,d,x,c,j,ej,fu,dN,e0,gW,dP,b,N,d7,W] [740551390,71309976,609514900,1190708336,149144080,799925517,273585126,27677275,38608008,751309407,49597733,24857330,68382929,5942498,498287478,1717758743,614543549,1],p [bF,d2,b8,t,b6,i,q,d,c,j,ej,fu,dN,e0,dP,b,bj,W] [2221654170,-294074822,-395584972,609514900,3009291451,5362386659,205148787,447432240,820755378,83031825,115824024,2863443121,148793199,74571990,17827494,885347534,2253928221,3],p [bF,b8,t,i,q,d,F,x,c,j,j4,dE,eX,rJ,rK,dP,b,W] [4443308340,-791169944,1219029800,1694520803,410297574,894864480,1515482784,291696660,1641510756,166063650,149143980,2715216629,3011669613,231648048,297586398,35654988,1770695068,6]]
@[reducible] def c24:List FQ.C:=[p [h8,t,D,bn,i,h,c,j,b3,fz,e,bx,jj,b,l,jk,N,eE,B] [-575398497,460344400,223549560,201518556,3919783036,13406589820,1011436700,111808020,93219288,5503673668,1601039838,17681708,920624796,1222375172,1434584594,920624796,5103106244,920624796,4],p [fD,hb,dk,t,b2,bn,i,q,d,bs,f,j,bG,bu,eH,d8,b,g,J] [22102135,116524110,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,3398051117,251898195,256406336,1264295875,152050548,6879567085,5],p [fD,dk,t,b2,bn,i,q,d,bs,f,j,bG,bu,bz,eH,d8,b,g,J] [22102135,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,3398051117,251898195,116524110,256406336,1264295875,152050548,6879567085,5],p [b7,dk,t,b2,bn,i,q,d,d1,bs,f,j,bG,dl,bz,d8,b,g,J] [322712741,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,251898195,1642774391,458990728,139760025,3398051117,22102135,116524110,1264295875,152050548,6879567085,5],p [b7,d3,dk,t,b2,bn,i,q,d,bs,f,j,dl,bu,bz,e6,b,g,J] [322712741,-1264295875,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,22102135,251898195,116524110,3398051117,152050548,6879567085,5],p [b7,dB,dk,t,b2,bn,i,q,d,bs,f,j,dl,bu,bz,bU,b,g,J] [968138223,-8929857476,8930922768,5854046751,4002599595,838310850,6443675883,624207165,50274711825,4928323173,1376972184,419280075,66306405,755694585,349572330,1264295875,456151644,20638701255,15],p [b7,dk,t,b2,bn,i,q,d,bs,f,j,dl,bu,bz,gp,fE,b,g,J] [322712741,2976974256,1951348917,1334199865,279436950,2147891961,208069055,16758237275,1642774391,458990728,139760025,22102135,251898195,116524110,2133755242,1264295875,152050548,6879567085,5],p [dg,fF,r,b2,b0,bn,ba,q,d,bu,bz,e5,hc,d8,b,dv,g,dS,J] [55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,100759278,46609644,399515269,8840854,505718350,3511581498,1022358958,2340857984,1821677118,2],p [dg,fF,r,b2,b0,bn,ba,q,d,bu,b3,bz,jB,d8,b,dv,g,dS,J] [55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,100759278,8840854,46609644,372992707,505718350,3511581498,1022358958,2340857984,1821677118,2],p [dg,fF,r,b2,b0,bn,ba,q,d,dl,bu,bz,f7,d8,b,dv,g,dS,J] [55904010,355064840,1983010104,55904010,1433327808,111774780,2670221712,83227622,6703294910,8840854,100759278,46609644,372992707,505718350,3511581498,1022358958,2340857984,1821677118,2],p [b8,t,b6,b0,fG,i,q,d,b4,c,j,bG,f8,hd,dc,b,jD,g,J] [-138759708,191804833,168381710,800519919,50379639,2565251,41613811,3351647455,55887390,252859175,27952005,1220610850,23304822,4420427,496162376,228875060,496162376,1544295127,1],p [b8,t,b6,b0,i,q,d,d1,c,j,bG,gr,dU,he,dc,b,jG,g,J] [-138759708,191804833,168381710,800519919,2565251,41613811,3351647455,50379639,252859175,27952005,1220610850,23304822,55887390,4420427,496162376,228875060,496162376,1544295127,1],p [bA,b8,t,r,d,c,j,en,dU,e,e7,dd,dc,gs,b,l,eJ,g,J] [1528077308,-277519416,383609666,1937803258,6703294910,505718350,55904010,100759278,111774780,800519919,46609644,8840854,1795409922,1606170340,457750120,717292297,1795409922,4357997174,2],p [bA,b8,hg,t,r,d,f,c,j,f5,en,dU,e7,dd,dc,eJ,d7,g,J] [764038654,318990412,686625180,420679893,165816459,3351647455,112415070,252859175,27952005,41613811,50379639,55887390,23304822,4420427,267287316,267287316,800519919,1375913417,1],p [bA,b8,hg,jL,t,b6,d,f,c,j,en,dU,e7,dd,dc,eJ,d7,g,J] [764038654,318990412,686625180,41613811,420679893,165816459,3351647455,112415070,252859175,27952005,50379639,55887390,23304822,4420427,267287316,267287316,800519919,1541729876,1],p [bA,b8,t,r,d,c,j,e8,e,ep,er,dd,dc,b,eJ,N,d7,g,J] [764038654,-138759708,191804833,165816459,3351647455,252859175,27952005,23304822,41613811,50379639,55887390,4420427,496162376,228875060,496162376,803085170,717292297,1375913417,1],p [bA,b8,r,bM,d,c,j,fA,hh,e8,ep,er,dd,dC,b,N,d6,g,J] [3056154616,1044456720,330355348,2369803456,13406589820,1011436700,70194209,4382348546,208069055,93219288,201518556,223549560,17681708,41613811,1682719572,6614128496,4798486656,2925781157,4],p [bA,d2,b8,t,r,q,d,c,j,e8,ep,er,dd,dc,b,eJ,bj,g,J] [764038654,803085170,-138759708,191804833,165816459,41613811,3351647455,252859175,27952005,23304822,50379639,55887390,4420427,496162376,228875060,496162376,800519919,1375913417,1],p [e4,bh,t,b2,gv,ev,ba,d,b4,f,c,j,bG,bu,bz,l0,e,g,J] [1666466761,-12814365124,1024492904,5021046079,1555366244,7793319045,7776853241,70384596555,1173635190,3833753694,5310042675,586992105,9583918514,1057972419,489401262,92828967,873890031,21100862712,21],p [l1,bh,t,b2,ev,bn,i,ba,d,f,c,j,bG,bu,bD,gr,e,g,J] [968138223,-8930922768,509585468,3586461485,5344461283,838310850,1555366244,4888309639,50274711825,960834074,3792887625,419280075,6401265726,755694585,66306405,349572330,624207165,15294239972,15],p [l2,bh,t,b2,ev,fG,i,ba,d,b4,f,c,j,bG,fJ,e,e7,g,J] [968138223,-8930922768,509585468,3586461485,5344461283,755694585,1555366244,4888309639,50274711825,838310850,960834074,3792887625,419280075,6401265726,66306405,624207165,349572330,15294239972,15],p [gw,bA,ht,d2,bh,dg,b6,bn,i,q,d,d1,c,f8,gx,la,b,bj,J] [-372992707,5171431544,1765773108,1147386712,1821677118,55904010,2324855210,111774780,3012066818,83227622,6703294910,100759278,505718350,46609644,8840854,5020778034,841359786,1601039838,2],p [gw,bh,t,b0,bn,i,d,d1,c,j,f5,hh,bG,f8,gx,b,d7,g,J] [322712741,-2976974256,1951348917,875209137,279436950,2147891961,16758237275,251898195,1264295875,139760025,208069055,2976974256,2133755242,116524110,22102135,152050548,3127390458,6879567085,5],p [eN,bA,bh,bK,dg,b2,d,b4,bs,c,bu,b3,bz,dC,lb,b,N,g,J] [-29132134845,148934504116,158557923234,56944089341,357078981,17434148116,261428501490,4359216420,4313162699,19723015650,3929611842,344793306,1817776116,1823177409,4046832378,32813031654,117983286842,40904191159,78]]
@[reducible] def c25:List FQ.C:=[p [eN,bA,bh,bK,dg,r,b2,d,b4,f,c,bu,b3,bz,lc,b,g,bt,J] [-1118978121,5472738564,3866505088,1711125884,167712030,4670269094,1434584594,20109884730,335324340,2082232986,1517155050,302277834,26522562,139828932,249682866,2524079358,6376642588,1598526266,6],p [eN,bA,bh,r,b6,d,b4,f,c,bu,b3,bz,e,e9,dG,b,l,ld,J] [-23070466805,122217248380,57288430920,93069036734,57288640930,33516474550,558873900,168520355604,2528591750,503796390,44204270,233048220,4002599595,35523887550,2176454337,4206798930,3586461485,4073388624,10],p [eN,bA,bh,lf,b2,q,d,b4,F,c,bu,b3,bz,e9,dG,b,g,bt,J] [-63080532977,299953846108,-18875619480,11283042780,241956165840,18393304462,1481428175110,24702226380,372038693322,111763755350,22267800438,1953828734,10300731324,217721829210,535871715,185940512706,172710071894,76921867428,442],p [eN,bA,bh,bK,d,b4,bs,c,hu,bu,b3,bz,e,eP,b,l,N,g,J] [-1081409474,5437420696,5655898596,2232632778,13406589820,223549560,482959638,1011436700,984617259,201518556,17681708,93219288,1601039838,55904010,1682719572,1434584594,9047181303,8461033067,4],p [eN,bA,bh,bK,r,b6,d,b4,f,c,bu,b3,bz,e,eR,eS,b,l,J] [-820224787,4209483948,5547069336,2103183008,2433781004,2629516312,6703294910,111774780,1591055394,505718350,100759278,8840854,46609644,800519919,1041999738,55904010,841359786,717292297,2],p [bA,bh,bK,dg,r,b2,b0,bn,d,c,bu,bz,fL,f7,dC,b,g,bt,J] [48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,1813667004,838973592,159135372,9710063118,374524299,15144476148,31753201451,9561358474,36],p [bA,bh,r,bn,d,f,c,bu,bz,fL,e,f7,e9,dG,b,l,g,bt,J] [2718710348,595316520,743137440,111774780,6703294910,3017876820,505718350,100759278,46609644,8840854,800519919,540704737,315796470,27952005,841359786,717292297,2120233894,1357796208,2],p [bA,bh,bK,b6,bn,d,c,bu,bz,fL,e,ey,f7,eP,b,l,g,bt,J] [5437420696,621061230,393367110,1486274880,223549560,13406589820,1011436700,201518556,93219288,17681708,1601039838,678153015,1081409474,55904010,1682719572,1434584594,7476415808,1644072291,4],p [bA,bh,bK,r,b6,bn,d,f,c,bu,bz,fL,e,f7,eR,eS,b,l,J] [4209483948,5547069336,2103183008,2433781004,2629516312,111774780,6703294910,1591055394,505718350,100759278,46609644,8840854,800519919,820224787,1041999738,55904010,841359786,717292297,2],p [bA,bh,bK,dg,r,b2,b0,bn,d,c,dl,bu,bz,fM,dC,b,g,bt,J] [48816134808,41205996002,15275312185,631747881,13430066464,7124309929,3700544307,2011946040,120659308380,9102930300,159135372,1813667004,838973592,9710063118,374524299,15144476148,31753201451,9561358474,36],p [bA,bh,r,bn,d,f,c,dl,bu,bz,e,fM,e9,dG,b,l,g,bt,J] [2718710348,595316520,743137440,111774780,6703294910,3017876820,505718350,8840854,100759278,46609644,800519919,540704737,315796470,27952005,841359786,717292297,2120233894,1357796208,2],p [bA,bh,bK,r,bn,d,c,dl,bu,bz,e,ey,fM,eP,b,l,g,bt,J] [5437420696,621061230,393367110,1486274880,223549560,13406589820,1011436700,17681708,201518556,93219288,1601039838,678153015,1081409474,55904010,1682719572,1434584594,5990140928,1644072291,4],p [bA,bh,bK,r,b6,bn,d,f,c,dl,bu,bz,e,fM,eR,eS,b,l,J] [4209483948,5547069336,2103183008,2433781004,2629516312,111774780,6703294910,1591055394,505718350,8840854,100759278,46609644,800519919,820224787,1041999738,55904010,841359786,717292297,2],p [lk,bh,d3,bK,t,b2,ev,bn,i,ba,d,j,bu,fJ,gA,e,g,bt,J] [-4024599596,-3854529086,-3034310100,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,499365732,13075905934,1356854342,12],p [dB,bh,bK,t,b2,ev,bn,i,ba,d,j,bu,fJ,gA,bU,e,g,bt,J] [-3013162896,-3854529086,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,1011436700,499365732,13075905934,1356854342,12],p [bh,bK,t,b2,ev,bn,i,ba,d,j,bu,fJ,gA,e,gp,fE,g,bt,J] [-3854529086,612423793,311584967,2869169188,2822631277,670648680,4150168494,908688805,40219769460,335424060,604555668,53045124,279657864,499365732,990289496,3034310100,13075905934,1356854342,12],p [t,bq,i,q,d,b4,bN,f,c,j,bE,fh,hB,bP,ee,b,lJ,g,A] [5124050055,7756505830,5846777217,1232607420,3000,1658758530,9785893958,3061687534,896377230,836649810,18453042396,1418464410,165124050,6691232031,4385599947,8035993215,4385599947,41172333960,30],p [t,bq,i,q,d,bN,f,c,j,bE,dz,fX,hC,bP,ee,b,lM,g,A] [5124050055,7756505830,5846777217,1232607420,3000,9785893958,3061687534,896377230,836649810,18453042396,1418464410,1658758530,165124050,6691232031,4385599947,8035993215,4385599947,41172333960,30],p [t,bq,i,q,d,bN,f,c,j,bE,dz,fX,bP,ee,dZ,b,lQ,g,A] [5124050055,7756505830,5846777217,1232607420,3000,9785893958,3061687534,896377230,836649810,18453042396,1418464410,1658758530,6691232031,4385599947,165124050,8035993215,4385599947,41172333960,30],p [bp,t,bq,bM,i,q,d,F,c,j,dE,bP,ee,eA,dZ,fk,b,g,A] [672337788,1024810011,1327006824,2375494716,975333861,246521484,600,1702611690,179275446,167329962,1260293840,611088695,331751706,283692882,33024810,331751706,1607198643,5858972076,6],p [hG,fY,t,b6,b0,q,d,j,ed,e,bP,fj,dc,da,lV,b,gL,g,A] [189128588,22016540,683206674,779754130,2964870494,95481737,400,111553308,563847740,68865919,112502058,1883105912,66049620,119516964,221167804,1071465762,1283680932,6269398658,4],p [hG,fY,t,b0,bM,i,d,j,ed,dE,e,bP,dm,lW,dc,da,b,g,A] [94564294,11008270,341603337,293335836,1093617674,399611173,200,55776654,281923870,789488238,82173828,56251029,110583902,189128588,33024810,59758482,535732881,1651204590,2],p [g8,rc,b1,bl,i,h,c,j,U,e,bx,jj,b,l,jk,N,eE,g,V] [-609514900,3940678414,99195466,77216016,2381416672,298288160,547170252,55354550,49714660,751309407,11884996,1219029800,996574956,614543549,1219029800,3435517486,1219029800,2721616614,2],p [g9,hY,dk,t,b2,bl,i,q,d,bs,f,x,j,bS,br,eH,d5,b,W] [59424980,248573300,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,6784109844,386080080,446551957,2735851260,1042196366,10]]
@[reducible] def c26:List FQ.C:=[p [g9,dk,t,b2,bl,i,q,d,bs,f,x,j,bS,br,bv,eH,d5,b,W] [59424980,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,6784109844,386080080,248573300,446551957,2735851260,1042196366,10],p [bb,dk,t,b2,bl,i,q,d,d1,bs,f,x,j,bS,dq,bv,d5,b,W] [624826897,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,386080080,3222521552,1089490916,486161100,276772750,6784109844,59424980,248573300,2735851260,1042196366,10],p [bb,d3,dk,t,b2,bl,i,q,d,bs,f,x,j,dq,br,bv,eh,b,W] [624826897,-2735851260,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,6784109844,1042196366,10],p [bb,ga,dk,t,b2,bl,i,q,d,bs,f,x,j,dq,br,bv,bU,b,W] [624826897,-5872159424,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,911950420,1042196366,10],p [bb,dk,t,b2,bl,i,q,d,bs,f,x,j,dq,br,bv,gX,gb,b,W] [624826897,5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,276772750,59424980,386080080,248573300,4048258584,2735851260,1042196366,10],p [dk,b6,b2,i,q,d,b4,F,x,j,bS,br,bv,hZ,gY,d5,b,rn,W] [7229505056,1056403690,7229505056,5904285152,957361006,2088017120,694368262,11170183470,3564900264,387481850,7921482416,540512112,348002620,162962943,83194972,3830191764,3035346278,3940678414,14],p [dg,gZ,r,b6,b2,b0,bl,i,d,br,bv,e,gV,gY,d5,b,dv,dS,W] [27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,38608008,24857330,68382929,207733275,5942498,273585126,498287478,466966264,941642200,1],p [dg,gZ,r,b6,b2,b0,bl,i,d,br,U,bv,e,rr,d5,b,dv,dS,W] [27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,38608008,5942498,24857330,68382929,189905781,273585126,498287478,466966264,941642200,1],p [dg,gZ,r,b6,b2,b0,bl,i,d,dq,br,bv,e,ft,d5,b,dv,dS,W] [27677275,173634043,908642316,249927428,27677275,531511724,49597733,1491282555,149144080,5942498,38608008,24857330,68382929,189905781,273585126,498287478,466966264,941642200,1],p [b8,t,r,b6,b0,gc,q,d,b4,c,j,bS,gd,j0,e,dc,b,rt,W] [-791169944,1219029800,728999166,291696660,4409737432,231648048,361238069,894864480,297586398,1641510756,166063650,7010464144,149143980,35654988,49059505,2863443121,1770695068,2863443121,6],p [b8,t,r,b6,b0,q,d,d1,c,j,bS,h1,dN,j1,e,dc,b,rw,W] [-791169944,1219029800,728999166,291696660,4409737432,361238069,894864480,231648048,1641510756,166063650,7010464144,149143980,297586398,35654988,49059505,2863443121,1770695068,2863443121,6],p [bF,b8,t,r,d,c,j,ej,dN,e,e0,dP,dc,j2,b,l,j3,g,W] [4443308340,-791169944,1219029800,5430433258,894864480,1641510756,166063650,231648048,297586398,2253928221,149143980,35654988,5068311837,4409737432,1770695068,1843630647,5068311837,4118040772,6],p [bF,b8,h2,rF,b2,i,d,x,c,ej,fu,dN,e0,dP,rG,b,N,d7,W] [740551390,624855476,2270151400,27677275,138386375,1190708336,149144080,384766392,273585126,38608008,197763907,49597733,24857330,5942498,429808021,498287478,1579372368,918993574,1],p [gU,bh,t,b6,b2,gv,ba,q,d,b4,bs,f,c,j,bS,br,bv,rS,W] [930304538,-3991540145,3475223848,291696660,1502618814,2777041999,485498980,410297574,894864480,297586398,2488921331,5388658408,1641510756,166063650,3539771950,231648048,149143980,35654988,6],p [rT,bh,t,b2,bl,i,q,d,bs,f,x,c,j,bS,br,eg,h1,b,W] [624826897,-5726886242,3940678414,2504364690,495977330,4025726532,683829290,1491440800,3222521552,1089490916,486161100,2735851260,276772750,4048258584,386080080,59424980,248573300,1042196366,10],p [rU,bh,t,b2,gc,i,q,d,b4,bs,f,x,c,j,bS,gh,e0,b,W] [624826897,-5726886242,3940678414,2504364690,386080080,4025726532,683829290,1491440800,495977330,3222521552,1089490916,486161100,2735851260,276772750,4048258584,59424980,248573300,1042196366,10],p [j7,bh,rX,b2,ev,bl,ba,d,d1,bs,f,c,j,bS,gd,j8,e,rY,W] [918878949,-7886783526,3959514036,2458174196,5066987442,595172796,4154525148,1789728960,463296096,361621888,2113019048,3283021512,332127300,6886950372,298287960,71309976,820595148,5650380762,12],p [j7,bF,bh,t,b6,b2,bl,i,d,d1,x,c,j,gd,j8,rZ,e,b,W] [21166091,5955402432,-3687261294,4886176498,7687690088,3687261294,892759194,19348087140,2684593440,694944144,4222623128,4924532268,498190950,447431940,106964964,11035223236,1230892722,4082998106,18],p [e2,bF,bh,bK,dg,b6,b2,b0,i,d,b4,c,br,U,bv,dC,b,bt,W] [-35280537012,180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,57323254725,16107560640,5356555164,29547193608,4169664864,641789784,2684591640,1846339083,53815047624,21679891096,108],p [e2,bF,bh,td,jb,d,b4,c,br,U,bv,e,e9,h6,b,l,N,te,W] [-559699180,3862519452,1190708336,55354550,5171976042,298288160,99195466,547170252,77216016,11884996,49714660,751309407,1190708336,2478648892,996574956,614543549,2244809150,1162386872,2],p [e2,bF,jc,d,b4,bs,c,br,U,bv,e,dG,h6,b,l,N,g,tf,W] [748754748,31103158380,73227959240,6264051360,2083104786,11907083360,11490575292,1621536336,249584916,1044007860,15777497547,1190708336,16073338346,20928074076,12905414529,72145867206,14031461726,1218971122,42],p [e2,bF,bh,b6,gk,i,d,b4,c,br,U,bv,jd,e,dG,b,l,N,W] [-545875212,4083996330,1301446775,1046305534,1024674025,2265276656,298288160,99195466,547170252,77216016,11884996,49714660,1973747339,751309407,27677275,996574956,614543549,2389211952,2],p [e2,bF,bh,je,jb,d,b4,c,br,U,bv,e,e9,dG,h6,b,l,N,W] [-3874905748,31566111170,9118093075,207594232,34488020581,2684593440,892759194,4924532268,694944144,106964964,447431940,6761784663,7665109485,145298359,16205308950,8969174604,5530891941,23254547889,18],p [e2,bF,bh,je,gk,i,d,b4,x,c,br,U,bv,jd,e,b,l,N,W] [-269102462,2700132580,609514900,55354550,609514900,2381416672,298288160,99195466,1599851034,547170252,77216016,11884996,49714660,2112133714,751309407,996574956,614543549,3435517486,2]]
@[reducible] def c27:List FQ.C:=[p [e2,bF,ht,d2,bh,r,b6,q,d,b4,c,br,U,bv,dG,b,bj,bt,W] [-1637625636,8304494312,1100274736,-11275381246,1930592986,1099159388,291696660,410297574,894864480,297586398,1641510756,231648048,35654988,149143980,83031825,2989724868,4507856442,5047769414,6],p [e2,bF,bh,jc,i,d,b4,bs,c,br,U,bv,e,eP,dt,l,N,g,W] [1170702109,2128117864,-1898146628,13416811828,13290548312,1193152640,396781864,791055628,2188681008,308864064,47539984,198858640,3005237628,110709100,3986299824,2458174196,15956251944,4039435120,8],p [e2,bF,bh,bK,b6,d,b4,f,x,c,br,U,bv,e,eR,eS,b,l,W] [-822647962,4244286104,5489376114,2053892226,4942705556,298288160,99195466,1507188070,371674204,547170252,77216016,11884996,49714660,751309407,949073314,55354550,996574956,614543549,2],p [bF,bh,bK,dg,b6,b2,b0,bl,i,d,c,br,bv,gl,ft,dC,b,bt,W] [180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,4169664864,2684591640,641789784,35280537012,1846339083,53815047624,21679891096,108],p [bF,bh,b6,bl,gk,d,f,c,br,bv,gl,e,ft,e9,dG,b,l,bt,W] [8304494312,1930592986,2488900088,297586398,1115348,894864480,9071485730,1641510756,231648048,149143980,35654988,2253928221,1637625636,1099159388,83031825,2989724868,1843630647,3947494678,6],p [bF,bh,bK,b6,bl,d,c,br,bv,gl,e,ey,ft,eP,b,l,g,bt,W] [16608988624,715657698,792098066,4982261568,595172796,1789728960,3283021512,463296096,298287960,71309976,4507856442,2364862203,3275251272,166063650,5979449736,3687261294,5519591776,4738029087,12],p [bF,bh,bK,b6,bl,d,f,x,c,br,bv,gl,e,ft,eR,eS,b,l,W] [4244286104,5489376114,2053892226,4942705556,99195466,298288160,1507188070,371674204,547170252,77216016,49714660,11884996,751309407,822647962,949073314,55354550,996574956,614543549,2],p [bF,bh,bK,dg,b6,b2,b0,bl,i,d,c,dq,br,bv,gm,dC,b,bt,W] [180431700624,168641742488,59207833618,1142806617,74832875530,19356260398,4609243932,5356555164,57323254725,16107560640,29547193608,641789784,4169664864,2684591640,35280537012,1846339083,53815047624,21679891096,108],p [bF,bh,b6,bl,gk,d,f,c,dq,br,bv,e,gm,e9,dG,b,l,bt,W] [8304494312,1930592986,2488900088,297586398,1115348,894864480,9071485730,1641510756,35654988,231648048,149143980,2253928221,1637625636,1099159388,83031825,2989724868,1843630647,3947494678,6],p [bF,bh,bK,b6,bl,d,c,dq,br,bv,e,ey,gm,eP,b,l,g,bt,W] [16608988624,715657698,792098066,4982261568,595172796,1789728960,3283021512,71309976,463296096,298287960,4507856442,2364862203,3275251272,166063650,5979449736,3687261294,5519591776,4738029087,12],p [bF,bh,bK,b6,bl,d,f,x,c,dq,br,bv,e,gm,eR,eS,b,l,W] [4244286104,5489376114,2053892226,4942705556,99195466,298288160,1507188070,371674204,547170252,11884996,77216016,49714660,751309407,822647962,949073314,55354550,996574956,614543549,2],p [tj,bh,d3,bK,t,b2,bl,i,q,d,F,x,j,br,gh,h7,b,bt,W] [-7248569426,-4940499969,-5745287646,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,4812885336,786857763,21],p [ga,bh,bK,t,b2,bl,i,q,d,F,x,j,br,gh,h7,bU,b,bt,W] [-5333473544,-4940499969,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1915095882,4812885336,786857763,21],p [bh,bK,t,b2,bl,i,q,d,F,x,j,br,gh,h7,gX,gb,b,bt,W] [-4940499969,1793465258,5651151702,10320895743,1041552393,7535318115,1436041509,3132025680,15185189682,2814403568,581222775,810768168,124792458,522003930,1503281780,5745287646,4812885336,786857763,21]]
@[reducible] def c28:List FQ.C:=[p [b8,t,b2,fG,i,q,d,b4,bs,f,c,j,bG,f8,hd,d9,b,jC,g,J] [1290850964,1951348917,1334199865,251898195,2147891961,208069055,16758237275,279436950,1642774391,458990728,1264295875,139760025,2133755242,116524110,22102135,744243564,152050548,744243564,6879567085,5],p [b8,t,b2,i,q,d,d1,bs,f,c,j,bG,gr,dU,he,d9,b,jF,g,J] [1290850964,1951348917,1334199865,2147891961,208069055,16758237275,251898195,1642774391,458990728,1264295875,139760025,2133755242,116524110,279436950,22102135,744243564,152050548,744243564,6879567085,5],p [b8,t,b2,i,q,d,bs,f,c,j,bG,en,dU,e7,d9,dd,b,jJ,g,J] [1290850964,1951348917,1334199865,2147891961,208069055,16758237275,1642774391,458990728,1264295875,139760025,2133755242,251898195,279436950,116524110,744243564,22102135,152050548,744243564,6879567085,5],p [bA,b8,r,b2,b0,d,c,en,dU,e7,dd,dC,dh,gs,b,jK,fH,g,hf,J] [1528077308,-3280899148,2989282284,279520050,203439588,6703294910,505718350,100759278,111774780,46609644,8840854,55904010,4046455341,3104881446,841359786,140388418,4046455341,5577188230,4505069598,2],p [bA,b8,b6,b2,b0,d,c,j,en,dU,e7,dd,dC,dh,gs,b,fH,g,hf,J] [3056154616,-3754029936,4574680388,208069055,2161734401,13406589820,1011436700,70194209,201518556,223549560,93219288,17681708,41613811,5706307576,4244325040,1682719572,5706307576,14114590041,4798486656,4],p [b8,t,b2,bM,i,q,d,bs,F,c,j,bG,e8,d9,dd,f9,fa,b,g,J] [144619036,333494205,402144141,283877892,259251657,41613811,3351647455,22923975,689790396,252859175,27952005,86097578,23304822,106267029,4420427,55887390,50379639,87185688,1092035525,1],p [b8,et,fc,t,b6,b0,i,q,d,j,e6,dc,dh,d8,jU,dD,b,eJ,g,J] [-138759708,4420427,23304822,191804833,168381710,800519919,2565251,41613811,3351647455,27952005,153372337,482901095,13261281,252859175,55887390,50379639,228875060,330024422,1544295127,1],p [b8,d3,et,fc,t,b0,bM,i,d,j,e6,dE,e,dm,dw,dh,dD,b,g,J] [-416279124,-758577525,13261281,69914466,575414499,471881843,1679995048,719962145,10054942365,83856015,460117011,1217411522,124841433,167662170,290967849,39783843,151138917,686625180,2447745203,3],p [dB,b8,et,fc,t,r,d,j,bU,e,dm,dw,dh,dD,b,fH,N,d7,g,J] [-207257836,-416279124,13261281,69914466,575414499,497449377,10054942365,83856015,252859175,124841433,167662170,290967849,1488487128,151138917,686625180,1448703285,2409255510,2151876891,4127740251,3],p [dB,b8,fd,es,bM,q,d,w,F,j,bU,dm,dw,eL,dD,b,N,bw,f3,J] [-207257836,-1567108122,13261281,69914466,3630353877,124841433,10054942365,63003,1228794120,83856015,252859175,167662170,190922760,139828932,151138917,1262039679,5208362883,497386374,1726243497,3],p [dB,f4,fd,es,t,q,d,f,j,bU,bP,dm,dw,eL,dD,ea,b,bj,g,J] [-207257836,4465461384,13261281,69914466,783554061,124841433,10054942365,3047243625,83856015,252859175,1280347566,167662170,190922760,139828932,151138917,1777796943,478485618,2401559757,4127740251,3],p [dB,b8,eK,fd,es,t,q,d,j,bU,dm,dw,eL,dD,b,N,bj,g,bw,J] [-207257836,-416279124,2479524879,13261281,69914466,575414499,124841433,10054942365,83856015,252859175,167662170,190922760,139828932,151138917,686625180,2906704887,2401559757,1150765995,2976974256,3],p [dB,d2,b8,et,fc,t,r,q,d,j,bU,dm,dw,dh,dD,b,fH,bj,g,J] [-207257836,2409255510,-416279124,13261281,69914466,575414499,497449377,124841433,10054942365,83856015,252859175,167662170,290967849,1488487128,151138917,686625180,1448703285,2401559757,4127740251,3],p [dB,d2,b8,fd,es,t,i,q,d,j,gu,bU,dm,dw,eL,dD,b,bj,g,J] [-207257836,2906704887,-416279124,13261281,69914466,575414499,2479524879,124841433,10054942365,83856015,2976974256,252859175,167662170,190922760,139828932,151138917,686625180,2401559757,1150765995,3],p [b8,et,fc,t,b0,bM,i,d,j,dE,e,fE,dm,dw,dh,d8,dD,b,g,J] [-416279124,13261281,69914466,575414499,471881843,1679995048,719962145,10054942365,83856015,1217411522,124841433,460117011,167662170,290967849,39783843,298460514,151138917,686625180,2447745203,3],p [hD,hE,t,bq,i,q,d,b4,bN,f,j,ed,bP,ee,lS,da,fk,b,g,A] [1418464410,165124050,5124050055,7756505830,5846777217,1232607420,3000,605459553,9785893958,3061687534,836649810,19349419626,6691232031,3890227797,495372150,896377230,1053298977,8035993215,41172333960,30],p [hD,hE,t,bq,i,q,d,bN,f,j,ed,bP,ee,dh,da,fk,lT,b,g,A] [1985850174,231173670,7173670077,10859108162,7216752819,1725650388,4200,12247148614,2348891978,1171309734,29026658046,8883357201,5776564194,1210919106,1254928122,1804863846,517398096,11250390501,57641267544,42],p [b8,hF,fY,t,r,bq,i,q,d,F,j,ed,ee,dh,da,fk,b,lU,g,A] [743187935,141846441,16512405,883998973,797946500,861652272,1159159718,123260742,300,258005067,83664981,1284538077,215413068,743823089,89637723,165875853,432005354,460130207,4117233396,3],p [hF,fY,t,bq,bM,i,q,d,F,j,ed,dE,bP,ee,eL,da,fk,b,g,A] [283692882,33024810,1024810011,1723304544,2177345856,777185001,246521484,600,2693355990,167329962,2569076154,797946500,743187935,430826136,567385764,179275446,331751706,1607198643,6057120936,6],p [b8,t,b2,gc,i,q,d,b4,bs,f,x,c,j,bS,gd,j0,d9,b,rs,W] [4998615176,7881356828,5008729380,772160160,8051453064,1367658580,2982881600,991954660,6445043104,2178981832,972322200,5471702520,553545500,8096517168,497146600,118849960,2863443121,2084392732,2863443121,20],p [b8,t,b2,i,q,d,d1,bs,f,x,c,j,bS,h1,dN,j1,d9,b,rv,W] [4998615176,7881356828,5008729380,8051453064,1367658580,2982881600,772160160,6445043104,2178981832,972322200,5471702520,553545500,8096517168,497146600,991954660,118849960,2863443121,2084392732,2863443121,20],p [b8,t,b2,i,q,d,bs,f,x,c,j,bS,ej,dN,e0,d9,dP,b,ry,W] [4998615176,7881356828,5008729380,8051453064,1367658580,2982881600,6445043104,2178981832,972322200,5471702520,553545500,8096517168,772160160,991954660,497146600,2863443121,118849960,2084392732,2863443121,20],p [bF,b8,r,b2,d,c,j,ej,dN,e0,dP,dC,dh,j2,b,rz,d7,g,rA,W] [5924411120,-9776273712,13058240654,683829290,1193152640,2188681008,84652342,308864064,396781864,198858640,47539984,136765858,14574334263,12791439750,3986299824,14574334263,2591328806,11718681580,13082070680,8],p [bF,b8,t,b2,i,q,d,F,x,c,j,j4,dE,eX,d9,dP,fv,fw,b,W] [69810924,206707304,641558576,705645928,447232613,136765858,298288160,1916452784,97232220,547170252,55354550,49714660,81818627,651066907,176411482,11884996,99195466,77216016,355016380,2]]
@[reducible] def c29:List FQ.C:=[p [b8,fx,h4,t,r,b6,b0,q,d,j,eh,e,dc,dh,d5,rN,gg,b,j3,W] [-791169944,35654988,149143980,1219029800,728999166,291696660,4409737432,361238069,894864480,166063650,936151896,49059505,2756478157,106964964,1641510756,297586398,231648048,1770695068,1928955751,6],p [b8,d3,fx,h4,t,i,q,d,F,x,j,eh,dE,eX,dm,dw,dh,gg,b,W] [-791169944,-1641510756,35654988,149143980,1219029800,1694520803,410297574,894864480,1087622928,291696660,166063650,936151896,2715216629,2797739685,297586398,529936008,106964964,231648048,1770695068,6],p [ga,b8,fx,h4,t,i,q,d,F,x,j,bU,dE,eX,dm,dw,dh,gg,b,W] [-388981644,-791169944,35654988,149143980,1219029800,1694520803,410297574,894864480,1087622928,291696660,166063650,547170252,2715216629,2797739685,297586398,529936008,106964964,231648048,1770695068,6],p [b8,rP,h3,t,b6,i,q,d,j,dE,eX,e,gb,dm,dc,dh,d5,gg,b,W] [-791169944,35654988,149143980,1219029800,291696660,1840369133,40085352,894864480,166063650,2569368299,1883715999,370212222,936151896,297586398,338613012,298287960,705358860,231648048,1770695068,6]]
@[reducible] def c30:List FQ.C:=[p [hj,es,t,b2,fG,i,q,d,bs,f,j,e6,bP,d9,hk,d8,f9,fa,b,g,J] [22102135,116524110,1305923435,1334199865,86446206,1502466479,208069055,16758237275,1642774391,458990728,139760025,3398051117,645425482,677937159,66306405,1264295875,279436950,165451989,797476030,6879567085,5],p [b8,hj,es,t,b2,i,q,d,bs,f,j,e6,d9,fb,d8,f9,fa,jS,b,g,J] [238411060,4420427,23304822,380390217,266839973,399939693,41613811,3351647455,298916179,52279880,27952005,719128489,141439038,24698916,252859175,55887390,38942004,11437635,40289676,1375913417,1],p [et,hl,t,b2,i,q,d,bs,F,j,e6,bP,d9,fb,d8,f9,fa,b,jT,g,J] [4420427,23304822,261184687,331417309,222305555,41613811,3351647455,146695931,193732008,27952005,631485577,89991226,119528310,97734676,252859175,55887390,50379639,159495206,51125032,1375913417,1],p [et,hl,t,b2,bM,i,q,d,bs,F,j,e6,bP,d9,jV,d8,f9,fa,b,g,J] [4420427,23304822,261184687,331417309,195469352,222305555,41613811,3351647455,146695931,389201360,27952005,631485577,89991226,119528310,46609644,252859175,55887390,50379639,159495206,1180444065,1],p [dB,b8,fd,es,r,bM,d,j,fA,jW,bU,dm,dw,eL,jX,dD,b,N,d6,g,J] [-829031344,3133370160,53045124,279657864,991066044,7109410368,40219769460,210582627,13147045638,624207165,1011436700,670648680,763691040,559315728,124841433,604555668,5048158716,19842385488,14395459968,8777343471,12],p [b8,j5,h3,t,b2,gc,i,q,d,bs,f,x,j,eh,d9,hk,d5,fv,fw,b,W] [4998615176,118849960,497146600,7881356828,5008729380,251514779,8051453064,1367658580,2982881600,6445043104,2178981832,972322200,553545500,13568219688,2506893241,356549880,5471702520,991954660,520645381,2084392732,20],p [b8,j5,h3,t,b2,i,q,d,bs,f,x,j,eh,d9,fb,d5,fv,fw,rL,b,W] [3297818800,83194972,348002620,5416343868,3506110566,5334199410,957361006,2088017120,4209712438,1122863636,680625540,387481850,9900177428,1928955751,251514779,3830191764,694368262,538582249,1929863,1559680824,14],p [b8,fx,j6,t,b2,i,d,bs,F,x,j,eh,e,d9,fb,d5,fv,fw,b,rM,W] [301787272,11884996,49714660,689098560,679123246,508033938,298288160,169142634,808282640,97232220,55354550,1160316512,136765858,212066470,247592807,547170252,99195466,77216016,307476396,148163487,2],p [b8,fx,j6,t,b2,i,q,d,bs,F,x,j,eh,eX,d9,fb,d5,fv,fw,b,W] [150893636,5942498,24857330,344549280,339561623,254016969,68382929,149144080,84571317,563702436,48616110,27677275,580158256,148163487,106033235,49714660,273585126,49597733,38608008,153738198,1]]
end _FC4_0
private theorem _k0:FQ.allOk 1 _FC4_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC4_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC4_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC4_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC4_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC4_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _FC4_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _FC4_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 12 _FC4_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _FC4_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _FC4_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _FC4_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _FC4_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _FC4_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _FC4_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _FC4_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _FC4_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _FC4_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _FC4_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _FC4_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 17 _FC4_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _FC4_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _FC4_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _FC4_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 18 _FC4_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 18 _FC4_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 18 _FC4_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 18 _FC4_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 19 _FC4_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 19 _FC4_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 20 _FC4_0.c30=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y1,y4,m0,m7⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩
  ·rcases compatibleZero67x0 (mix) y1 (by decide) with ⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩
   ·exact _P fun z=>FQ.f16 _k10 0 y1 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz y4 m0 m7 w0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f16 _k10 1 y1 ezr h.so erz ue h.q.hi h.pay.pole.1 y4 m0 m7 un h.q.hc h.pay.pos w0 m1 h.bi z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 0 y1 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases splitGap53 h.modT (by decide) (258) with y8|y8
      ·exact _P fun z=>FQ.f17 _k15 0 y1 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 o0 y8 h.bi z
      ·exact _P fun z=>FQ.f17 _k15 1 y1 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 un h.q.hc h.q.hX y4 y6 y8 az h.bi hz.hw z
     ·exact _P fun z=>FQ.f17 _k15 2 y1 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 h.q.hX y4 o9 o0 h.bi z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y8,o5⟩|⟨y8,o5,w4⟩
      ·exact _P fun z=>FQ.f17 _k15 3 y1 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.q.hX y4 o5 y6 y5 h.bi z
      ·exact _P fun z=>FQ.f17 _k15 4 y1 ezr ez av erz h.q.hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc o5 h.q.hX y4 w4 y6 y5 h.bi z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·exact _P fun z=>FQ.f17 _k15 5 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX y4 y6 y5 h.bi h.limit o0 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k15 6 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 h.q.hX y4 o9 y5 h.bi h.limit o0 h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·exact _P fun z=>FQ.f17 _k15 7 y1 ez o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y8 z
      ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f17 _k15 9 y1 h.q.hv.2 erz h.q.hL o5 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit re z
      ·exact _P fun z=>FQ.f17 _k15 10 y1 h.q.hv.2 o6 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 z
      ·exact _P fun z=>FQ.f17 _k15 11 y1 ezr h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f17 _k15 13 y1 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 h.q.hX y4 o9 ut o3 h.bi y0 h.limit z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero66 with y8|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·rcases h.zero67 with o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o0 o2)
        ·exact _P fun z=>FQ.f17 _k15 14 y1 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 hz.hw z
        ·exact _P fun z=>FQ.f17 _k15 15 y1 ezr erz h.q.hL w6 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f17 _k15 16 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f17 _k15 17 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f17 _k15 18 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 y8 z
       ·exact _P fun z=>FQ.f17 _k15 19 y1 ezr h.q.hv.2 erz h.q.hL y3 h.cz h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit hz.hw z
       ·exact _P fun z=>FQ.f17 _k15 20 y1 h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit y8 z
       ·exact _P fun z=>FQ.f17 _k15 21 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y8 z
       ·exact _P fun z=>FQ.f17 _k15 22 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit y8 z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f17 _k15 23 y1 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX y4 y6 o3 h.bi y8 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k16 0 y1 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc y6 h.q.hX y4 o9 o3 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·exact _P fun z=>FQ.f17 _k16 1 y1 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
     ·exact _P fun z=>FQ.f17 _k16 2 y1 ez h.q.hv.2 o6 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc y6 h.q.hX y4 o9 ut o3 h.bi y0 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67 with y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 3 y1 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 4 y1 ez erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 5 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 6 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 7 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 8 y1 ezr erz h.q.hL o5 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 10 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f17 _k16 12 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 13 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 10 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 14 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 10 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f17 _k16 15 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 h.q.hX y4 o9 y5 o3 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67 with y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 16 y1 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 4 y1 ez erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 17 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 6 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 7 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 18 y1 ezr erz h.q.hL o5 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 19 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f17 _k16 20 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 21 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 19 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f17 _k16 22 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f17 _k15 8 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 9 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k16 19 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k16 11 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k15 12 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 y6 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f17 _k16 23 y1 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 h.q.hX y4 o9 o3 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 1 y1 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 0 y1 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y6 y4 o0 az h.bi re hz.hw z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·obtain ⟨y8,o5⟩:=compatibleZero67x2 (mix) y1 (by decide)
      exact _P fun z=>FQ.f17 _k17 1 y1 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 y4 y6 y5 h.bi z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 2 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX y6 y4 y5 h.bi h.limit o0 h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 3 y1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y6 y4 ut o3 h.bi y0 h.limit z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 4 y1 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX y6 y4 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 5 y1 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y6 y4 ut o3 h.bi y0 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 6 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX y6 y4 y5 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 7 y1 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX y6 y4 o3 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 2 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 8 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hc y4 h.q.hX y6 y1 o0 az h.bi re hz.hw z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·obtain ⟨y8,o5⟩:=compatibleZero67x3 (mix) y1 (by decide)
      exact _P fun z=>FQ.f17 _k17 9 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc y4 h.q.hX o5 y1 y6 y5 h.bi z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 h.q.hX y6 y1 y5 h.bi h.limit o0 h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 11 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 h.q.hX y6 ut y1 o3 h.bi y0 h.limit z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 12 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y4 h.q.hX y6 y1 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 13 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 h.q.hX y6 ut y1 o3 h.bi y0 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 14 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 h.q.hX y6 y1 y5 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 15 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 h.q.hX y6 y1 o3 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y1 (by decide) with ⟨y5,o1,o4⟩|⟨y5,o1,o4⟩|⟨y5,o1⟩
   ·rcases h.vCases with y0|⟨y0,o0,o6,o3,m8,m9⟩
    ·rcases h.fix with y9|⟨y9,y6,o9⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with y8|y8
      ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 y1 y8)
      ·rcases h.zeros60 with ⟨y3,w1⟩|⟨y3,w1⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩
       ·exact False.elim (FQ.f1 _k0 0 y3 y9)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
        ·exact _P fun z=>FQ.f18 _k24 0 y5 h.so h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 y8 ut y4 o2 h.bi y9 ay y0 w1 z
        ·rcases step53 w (0) with o8|o8
         ·exact _P fun z=>FQ.f16 _k10 2 y5 h.so h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 y8 ut y4 h.bi y9 y0 o8 z
         ·exact _P fun z=>FQ.f16 _k10 3 ez o8 h.so h.q.hL o1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o4 ut y4 y1 y9 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k17 16 h.pay.floor ez h.so w1 w8 h.q.hL o1 h.cz h.q.hc o4 ut y4 y1 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k17 17 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k17 16 h.pay.floor ez h.so w1 w8 h.q.hL o1 h.cz h.q.hc o4 ut y4 y1 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k17 18 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k17 19 ez h.so w1 w8 h.q.hL o1 h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
     ·rcases h.cash67 with y8|⟨y8,o5⟩
      ·exact False.elim (FQ.f1 _k0 0 y9 y8)
      ·rcases h.uCases with y3|⟨y3,w1,w8,m2,u5⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with o2|o2
        ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 y1 o2)
        ·exact _P fun z=>FQ.f16 _k10 4 y5 h.so h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos y9 o4 o2 y4 h.bi y0 y3 h.q.he.2 z
       ·rcases splitGap53 h.q.hp (by decide) (63) with o2|o2
        ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 y1 o2)
        ·rcases step53 T (10) with o8|o8
         ·exact _P fun z=>FQ.f17 _k17 20 h.q.hL o1 h.q.hi h.cz h.q.hc y3 w8 o4 o2 y4 y1 o5 h.bi o8 y0 uk h.q.he.2 z
         ·rcases splitGap53 h.modT (by decide) (2) with o7|o7
          ·exact False.elim (FQ.f2 _k1 0 o8 o7 um)
          ·exact _P fun z=>FQ.f16 _k10 5 h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 o2 y4 o7 y1 h.bi y0 uk um h.q.he.2 z
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
     rcases h.neg hz with y9|⟨y9,y6⟩
     ·exact _P fun z=>FQ.f16 _k10 6 y0 ve h.q.hL o1 h.q.hi h.pay.pole.1 h.cz y9 h.q.hc h.pay.pos o3 o4 y4 y1 h.bi m9 z
     ·exact _P fun z=>FQ.f16 _k10 7 y0 ve h.q.hL o1 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos o4 kz y4 y1 h.bi y6 m9 z
   ·exact _P fun z=>FQ.f16 _k10 8 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o1 h.q.hX o4 kz ut y4 y1 h.bi uk z
   ·exact _P fun z=>FQ.f16 _k10 9 ez o1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut y4 y5 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4,m0⟩|⟨y1,y4,m0⟩|⟨y1,y4⟩
  ·rcases hf with y5|y5
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f17 _k17 21 y4 o0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX h.q.hK y5 cm h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k17 22 y4 h.so h.q.hv.2 uv h.q.hL y0 h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o6 y5 cm h.bi h.q.he.2 z
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f18 _k24 1 y4 o0 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX y1 cm h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f18 _k24 2 y4 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 y1 cm h.bi h.q.he.2 z
  ·rcases hf with y5|y5
   ·rcases h.far1 hg more y1 with y0|y0
    ·obtain ⟨y9,y6,o9⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f17 _k17 23 y1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz y0 h.pay.pos hg y4 o9 y5 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y0)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 0 y1 y6 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y4 h.q.hX w4 y0 y5 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 1 y1 y9 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y4 h.q.hX w4 y6 y5 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 2 y1 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos y4 h.q.hX w4 y9 y6 y5 h.bi h.q.he.2 z
   ·rcases h.far1 hg more y1 with y0|y0
    ·obtain ⟨y9,y6,o9⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f18 _k24 3 y1 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz y0 h.q.ha h.q.hv.1 h.pay.pos hg y4 o9 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 1 y9 y0)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k24 4 y1 y6 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 h.q.hX w4 y0 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k24 5 y1 y9 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 h.q.hX w4 y6 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k24 6 y1 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 h.q.hX w4 y9 y6 h.bi h.q.he.2 z
  ·rcases id hp with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f3 _k2 1 y1 y5)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·exact _P fun z=>FQ.f17 _k18 3 her h.so uv h.q.hi h.pay.pole.1 h.cz o1 un h.pay.pos h.q.hX o6 y1 m0 cm h.bi gr h.q.he.2 z
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 0 y5 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·exact False.elim (FQ.f11 (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 0 y0 y5)
    ·exact _P fun z=>FQ.f18 _k24 7 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hX o0 y5 m0 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x3 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f18 _k24 8 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hX m0 o1 y1 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x4 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f18 _k24 9 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz y4 h.q.hX o1 y1 cm h.bi gr h.q.he.2 hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have k8:=h.pay.pos;have p0:=h.q.he.2;have p1:=h.q.hv.1;have p2:=h.q.hv.2;have p3:=h.q.hc;have p5:=h.q.hi;have p7:=h.q.ha;have n0:=h.cz;have n1:=h.bi;have n3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 0 hk n3 av hX p5 k5 n0 hL p7 p1 p3 k8 hg y6 wax1 y5 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5⟩:=eqn2
      exact _P fun z=>FQ.f18 _k24 10 hk n3 ie uv hX p5 k5 n0 hL p3 k8 hg o5 wax1 y5 n1 y8 p0 z
     ·obtain ⟨y8,o5⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 1 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 1 hk n3 av p5 k5 n0 wax2 p7 p1 p3 k8 hg m3 wax1 wax3 y5 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact _P fun z=>FQ.f18 _k24 11 hk n3 ie uv p5 k5 n0 wax2 p3 k8 hg w3 wax1 wax3 y5 n1 y8 p0 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 2 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 2 hk n3 av p5 k5 n0 p7 p1 p3 k8 hg wax2 wax1 m3 y5 wax3 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (127) with y3|y3
      ·rcases h.cash67 with o2|⟨o2,w6⟩
       ·exact _P fun z=>FQ.f18 _k24 12 g0x0 hk n3 p2 n0 p3 k8 wax2 wax1 ut w3 wax3 y5 y3 n1 o2 y0 p0 z
       ·rcases step53 T (2) with o8|o8
        ·rcases step53 w (170) with o7|o7
         ·exact _P fun z=>FQ.f19 _k28 3 g0x0 hk p2 av uv n0 p3 wax2 wax1 w3 wax3 w6 y5 y3 n1 o8 y0 p0 o7 z
         ·exact _P fun z=>FQ.f18 _k24 13 g0x0 hk o7 n3 p2 n0 p1 p3 k8 o2 wax2 wax1 w3 wax3 y5 y0 um p0 z
        ·rcases step53 w (170) with o7|o7
         ·exact _P fun z=>FQ.f19 _k28 4 g0x0 hk ie av uv n0 p3 k8 wax2 wax1 w3 wax3 w6 y5 y3 n1 y0 p0 o7 z
         ·exact _P fun z=>FQ.f18 _k24 14 g0x0 hk o7 o8 n3 ie n0 p1 p3 k8 wax2 wax1 w3 wax3 y5 y0 um p0 z
      ·exact _P fun z=>FQ.f17 _k18 4 g0x0 hk n3 uv p5 k5 n0 un p3 k8 wax2 y3 wax1 w3 wax3 n1 p0 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 3 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 5 hk n3 av ue p5 k5 n0 p7 un p3 k8 hg o9 y5 wax2 lmu2 xmu2 n1 p0 z
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
     ·rcases nearDiv53 nuq2 with y3|⟨y3,w1⟩
      ·exact _P fun z=>FQ.f18 _k24 15 g0x0 hk n3 p2 n0 p3 k8 o9 ut wax1 wax0 wax2 y5 n1 y3 y8 um p0 z
      ·rcases step53 w (0) with o8|o8
       ·exact _P fun z=>FQ.f17 _k18 5 g0x0 hk ue k5 n0 h.q.hr un p3 k8 o9 wax1 wax0 wax2 n1 y8 re o8 z
       ·rcases h.uCases with o7|⟨o7,m6,x0,u8,u9⟩
        ·rcases step53 i (0) with w7|w7
         ·exact _P fun z=>FQ.f17 _k18 6 g0x0 o8 n3 k5 n0 p1 p3 k8 o9 wax1 hs wax0 wax2 w7 n1 o7 p0 z
         ·exact _P fun z=>FQ.f17 _k18 7 g0x0 hk w7 n3 k5 n0 p3 k8 o9 wax1 wax0 wax2 n1 y8 o7 p0 re z
        ·rcases h.cash67 with w7|⟨w7,x1⟩
         ·exact False.elim (FQ.f1 _k0 0 m6 w7)
         ·exact _P fun z=>FQ.f18 _k24 16 g0x0 hk p2 ue n0 p3 k8 o7 x0 o9 wax1 wax0 wax2 x1 n1 y8 uk p0 z
     ·have vr:=hv y8
      rcases nearDiv53 nuq2 with y3|⟨y3,w1⟩
      ·exact _P fun z=>FQ.f18 _k24 17 g0x0 y8 hk n3 p2 k5 n0 p3 k8 o9 wax1 wax0 wax2 y5 n1 y3 m4 p0 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with o8|o8
       ·exact False.elim (FQ.f2 _k1 1 vr o8 p0)
       ·exact _P fun z=>FQ.f17 _k18 8 g0x0 y8 hk n3 p5 k5 n0 p3 k8 o9 o8 wax1 wax0 wax2 n1 m4 p0 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y5|y5
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f20 _k30 0 y y2 n3 av hX p5 k5 n0 p7 p1 k8 g0x0 hs y5 y0 cm lmu2 xmu2 n1 p0 z
    ·exact _P fun z=>FQ.f20 _k30 1 hk y y2 n3 av p5 k5 n0 p7 p1 k8 g0x0 y5 y0 cm lmu2 xmu2 xmu n1 p0 z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f20 _k30 2 y y2 n3 av p5 k5 n0 p7 un k8 g0x0 hs y9 y5 cm lmu xmu n1 y0 p0 z
     ·exact _P fun z=>FQ.f19 _k28 6 hk y y2 n3 ie uv p5 k5 n0 k8 g0x0 y5 y9 cm lmu2 xmu2 n1 y0 p0 z
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f20 _k30 3 y y2 n3 av ue p5 k5 n0 p7 un k8 g0x0 hs y9 o0 cm lmu xmu n1 p0 z
     ·rcases h.bucket hg with y8|⟨y8,o5⟩|⟨y8,o5⟩|⟨y8,o5⟩
      ·exact False.elim (FQ.f1 _k0 1 y8 g0x0)
      ·exact _P fun z=>FQ.f19 _k28 7 hk o5 y y2 n3 uv ue p5 n0 k8 g0x0 rv ut y0 o0 y9 xmu2 n1 p0 z
      ·rcases h.vCases with y3|⟨y3,w1,w8,m2,u5,u0⟩
       ·rcases nearDiv53 nuq with o2|⟨o2,w6⟩
        ·exact _P fun z=>FQ.f19 _k28 8 y8 hk y y2 n3 p2 n0 k8 o5 ut y0 o0 y9 xmu2 n1 o2 y3 um p0 z
        ·rcases step53 w (0) with o8|o8
         ·exact _P fun z=>FQ.f19 _k28 9 y8 hk y y2 ue k5 n0 h.q.hr un k8 o5 o2 w6 o0 xmu n1 y3 re o8 z
         ·rcases h.uCases with o7|⟨o7,m6,x0,u8,u9⟩
          ·rcases step53 i (0) with w7|w7
           ·exact _P fun z=>FQ.f19 _k28 10 y8 o8 y y2 n3 k5 n0 p1 k8 o5 hs o2 w6 o0 xmu w7 n1 o7 p0 z
           ·exact _P fun z=>FQ.f19 _k28 11 y8 hk w7 y y2 n3 k5 n0 k8 o5 o2 w6 o0 xmu n1 y3 o7 p0 re z
          ·rcases h.cash67 with w7|⟨w7,x1⟩
           ·exact False.elim (FQ.f1 _k0 0 m6 w7)
           ·exact _P fun z=>FQ.f20 _k30 4 y8 hk y y2 p2 ue n0 k8 o7 x0 o5 o2 w6 o0 x1 xmu n1 y3 uk p0 z
       ·have vr:=hv y3
        rcases nearDiv53 nuq with o2|⟨o2,w6⟩
        ·exact _P fun z=>FQ.f19 _k28 12 y8 y3 hk y y2 n3 p2 k5 n0 k8 o5 y0 o0 y9 xmu2 n1 o2 u0 p0 z
        ·rcases splitGap53 h.q.hp (by decide) (0) with o8|o8
         ·exact False.elim (FQ.f2 _k1 1 vr o8 p0)
         ·exact _P fun z=>FQ.f19 _k28 13 y8 y3 hk y y2 n3 p5 k5 n0 k8 o8 o5 o2 w6 o0 xmu n1 u0 p0 z
      ·exact _P fun z=>FQ.f19 _k28 14 hk y y2 n3 uv ue p5 n0 k8 rv ut o5 y0 o0 y9 cm xmu2 n1 p0 z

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k6 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 18 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX o4 wax2 ut h.q.he.2 z
   ·obtain ⟨y5,o1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 19 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 o1 ut h.q.he.2 z
   ·obtain ⟨y5,o1,o4,w0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k24 20 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut w0 h.q.he.2 z
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with y0|⟨y0,o0,o6,o3,m8⟩
    ·rcases step53 r (358) with y9|y9
     ·rcases splitGap53 h.q.hp (by decide) (178) with y8|y8
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y8 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg y8 y9)
     ·rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·exact _P fun z=>FQ.f17 _k18 9 wax0 g0x0 y9 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos o4 wax2 h.bi y8 y0 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with y3|y3
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 6 wax0 high.eq o5 w3 hg y3 h.q.he.2)
       ·exact _P fun z=>FQ.f18 _k24 21 wax0 g0x0 o5 y8 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc o4 wax2 y3 h.bi y0 z
    ·exact _P fun z=>FQ.f18 _k24 22 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos o0 o6 hg o4 wax2 h.bi um h.q.he.2 z
   ·rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
    ·rcases h.cash67 with y0|⟨y0,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y5 y0)
     ·obtain ⟨y9,y6,o9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·rcases splitGap53 h.modT (by decide) (174) with y3|y3
       ·exact _P fun z=>FQ.f18 _k24 23 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 o9 o0 y3 h.bi y8 h.q.he.2 z
       ·exact _P fun z=>FQ.f18 _k25 0 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o9 y3 h.bi h.q.he.2 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 y5 m5)
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with y9|y9
     ·exact _P fun z=>FQ.f18 _k25 1 wax0 g0x0 high.eq h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o6 ut o4 w0 h.bi y5 y9 z
     ·exact _P fun z=>FQ.f18 _k25 2 wax0 g0x0 high.eq y9 av h.pay.pole.1 h.cz wax1 un h.q.hc h.q.hX wax2 o6 o4 w0 h.bi h.q.he.2 high.w2 z
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y9|⟨y9,y6,o9,m3,u3,u4⟩
     ·exact _P fun z=>FQ.f18 _k25 3 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc o1 h.q.hX wax2 o6 ut w0 h.bi y5 y9 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 1 y9 y6 h.q.hi o4 h.q.he.2 high.w2)
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f18 _k25 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o6 ut o1 w0 h.bi y5 z
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f18 _k25 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o6 ut o1 w0 h.bi y5 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k25 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc h.q.hX y6 y7 wax0 o0 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 6 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o0 y7 ut wax0 o4 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX o0 y7 ut high.w5 wax0 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 8 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o0 y7 ut wax0 o1 w0 h.bi y5 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 8 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o0 y7 ut wax0 o1 w0 h.bi y5 z
    ·rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k25 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 h.q.hX y6 ge8 o0 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 10 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX o0 ut ge8 o4 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 11 g0x0 high.eq lm h.q.hv.2 h.q.hL h.cz h.q.hc wax1 h.q.hX o0 ut high.w5 ge8 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 12 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX o0 ut ge8 o1 w0 h.bi y5 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k25 12 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX o0 ut ge8 o1 w0 h.bi y5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 13 g0x0 high.eq g0x1 lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 14 g0x0 high.eq lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 g0x1 ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k25 15 high.eq lm h.so av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.q.hX y y2 ut g0x0 g0x1 h.q.he.2 high.w2 z
theorem cashG256x68p6cace8e338:MixRules62 .psi 256 ⟨1644287223,1205619114,-1731864888,341603337,1030828795,-1372416132,-255178212,0,29879241,5000,27888327,41086914,-554391906,100,55291951,0,5504135⟩ 47282147:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y1,y4,m0,m7⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩
  ·rcases compatibleZero67x0 (mix) y1 (by decide) with ⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩
   ·exact _P fun z=>FQ.f15 _k9 0 y1 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y4 m7 w0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k9 1 y1 ezr erz ue kwz h.q.hi h.pay.pole.1 y4 m7 un h.q.hc h.pay.pos w0 m1 h.bi z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 5 y1 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases splitGap53 h.modT (by decide) (130) with y8|y8
      ·rcases step53 k (63) with y3|y3
       ·exact _P fun z=>FQ.f16 _k10 10 y1 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 o0 y8 h.bi y3 z
       ·exact _P fun z=>FQ.f16 _k10 11 y1 h.pay.floor ezr y3 av erz ue h.q.hL h.cz h.q.hv.1 h.q.hc y6 y4 o0 h.bi re z
      ·exact _P fun z=>FQ.f16 _k10 12 y1 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y6 y4 y8 h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k10 13 y1 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 o9 o0 h.bi z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y8,o5⟩|⟨y8,o5,w4⟩
      ·exact _P fun z=>FQ.f16 _k10 14 y1 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o5 y4 y6 y5 az h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k10 15 y1 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o5 y4 w4 y6 y5 az h.bi hz.hw z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·exact _P fun z=>FQ.f16 _k10 16 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y4 y5 h.bi h.limit o0 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k10 17 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 y4 o9 y5 h.bi h.limit o0 h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·exact _P fun z=>FQ.f16 _k10 18 y1 ez o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y8 z
      ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k10 20 y1 h.q.hv.2 erz h.q.hL o5 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit re z
      ·exact _P fun z=>FQ.f16 _k10 21 y1 h.q.hv.2 o6 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 z
      ·exact _P fun z=>FQ.f16 _k10 22 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit re z
      ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k11 0 y1 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 o9 ut o3 h.bi y0 h.limit z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero66 with y8|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·rcases h.zero67 with o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o0 o2)
        ·exact _P fun z=>FQ.f16 _k11 1 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f16 _k11 2 y1 ezr erz h.q.hL w6 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f16 _k11 3 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f16 _k11 4 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 y8 z
        ·exact _P fun z=>FQ.f16 _k11 5 y1 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 y8 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 7 y1 h.q.hv.2 erz h.q.hL w1 y3 h.cz h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit y8 z
       ·exact _P fun z=>FQ.f16 _k11 8 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y8 z
       ·exact _P fun z=>FQ.f16 _k11 9 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit y8 z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k11 10 y1 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y6 y4 o3 h.bi y8 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k11 11 y1 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc y6 y4 o9 o3 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·exact _P fun z=>FQ.f16 _k11 12 y1 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 z
     ·exact _P fun z=>FQ.f16 _k11 13 y1 ez h.q.hv.2 o6 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc y6 y4 o9 ut o3 h.bi y0 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67 with y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k11 14 y1 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 y3 z
       ·exact _P fun z=>FQ.f16 _k11 6 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 15 y1 ez erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 16 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 17 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 18 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k11 19 y1 ezr erz h.q.hL o5 y8 h.cz h.q.hr h.q.hc y6 y4 ut h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 21 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k11 23 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 hz.hw z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 0 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 1 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 hz.hw z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 2 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 21 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k12 3 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 y4 o9 y5 o3 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y9,y6⟩|⟨y9,y6,o9⟩
     ·rcases h.zero67 with y8|y8|y8|⟨y8,o5⟩|y8|y8|y8
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact False.elim (FQ.f3 _k2 0 o0 y8)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 4 y1 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 y3 z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 15 y1 ez erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 5 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 17 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 18 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 6 y1 ezr erz h.q.hL o5 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 7 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·exact _P fun z=>FQ.f16 _k12 8 y1 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 9 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 7 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o0 y3)
       ·exact _P fun z=>FQ.f16 _k12 10 y1 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 y3 re z
       ·exact _P fun z=>FQ.f16 _k10 19 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k11 20 y1 ez h.q.hv.2 erz h.q.hL w1 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 7 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 z
       ·exact _P fun z=>FQ.f16 _k11 22 y1 ez h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f16 _k10 23 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut h.bi y0 h.limit z
     ·exact _P fun z=>FQ.f16 _k12 11 y1 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc y6 y4 o9 o3 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 6 y1 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 12 y1 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 o0 h.bi z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·obtain ⟨y8,o5⟩:=compatibleZero67x2 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k12 13 y1 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o5 y4 y6 y5 az h.bi hz.hw z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 14 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y4 y5 h.bi h.limit o0 h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 15 y1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y6 y4 ut o3 h.bi y0 h.limit z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 16 y1 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y6 y4 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 17 y1 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y6 y4 ut o3 h.bi y0 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 18 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y4 y5 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 19 y1 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y6 y4 o3 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 7 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 20 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y4 y6 y1 o0 h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y0,o0⟩|⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·obtain ⟨y8,o5⟩:=compatibleZero67x3 (mix) y1 (by decide)
      exact _P fun z=>FQ.f16 _k12 21 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o5 y1 y6 y5 az h.bi hz.hw z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 22 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 y6 y1 y5 h.bi h.limit o0 h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k12 23 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 y6 ut y1 o3 h.bi y0 h.limit z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y4 y6 y1 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 1 ez h.q.hv.2 o6 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 y6 ut y1 o3 h.bi y0 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 2 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 y6 y1 y5 o3 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 3 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 y6 y1 o3 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y1 (by decide) with ⟨y5,o1,o4⟩|⟨y5,o1,o4⟩|⟨y5,o1⟩
   ·exact _P fun z=>FQ.f15 _k9 2 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o4 kz ut y4 y1 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k9 3 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o1 o4 kz ut y4 y1 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k9 4 ez o1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y4 y5 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4,m0⟩|⟨y1,y4,m0⟩|⟨y1,y4⟩
  ·rcases hf with y5|y5
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f16 _k13 4 y4 o0 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg y5 cm h.bi uk h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k13 5 y4 h.so h.q.hv.2 uv h.q.hL y0 h.pay.pole.1 h.cz h.pay.pos hg o6 ut y5 cm h.bi h.q.he.2 z
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f17 _k18 10 y4 o0 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg y1 cm h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k18 11 y4 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg o6 y1 cm h.bi h.q.he.2 z
  ·rcases hf with y5|y5
   ·rcases h.far1 hg more y1 with y0|y0
    ·obtain ⟨y9,y6,o9⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f16 _k13 6 y1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg y4 o9 ut y5 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 2 y9 y0)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 7 y1 y6 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w4 y0 ut y5 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 8 y1 y9 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w4 y6 ut y5 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f16 _k13 9 y1 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w4 ut y9 y6 y5 h.bi h.q.he.2 z
   ·rcases h.far1 hg more y1 with y0|y0
    ·obtain ⟨y9,y6,o9⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
     exact _P fun z=>FQ.f17 _k18 12 y1 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y4 o9 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 2 y9 y0)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 13 y1 y6 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w4 y0 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 14 y1 y9 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w4 y6 h.bi h.q.he.2 z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k18 15 y1 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w4 y9 y6 h.bi h.q.he.2 z
  ·rcases id hp with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f3 _k2 2 y1 y5)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·exact _P fun z=>FQ.f16 _k13 10 her h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz o1 h.pay.pos o6 y1 m0 cm h.bi gr h.q.he.2 z
    ·exact False.elim (FQ.f3 _k2 3 y5 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·exact False.elim (FQ.f3 _k2 3 y0 y5)
    ·exact _P fun z=>FQ.f17 _k18 16 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz o0 y5 m0 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x3 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k18 17 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz m0 o1 y1 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x4 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f17 _k18 18 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz y4 o1 y1 cm h.bi gr h.q.he.2 hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have k8:=h.pay.pos;have p0:=h.q.he.2;have p1:=h.q.hv.1;have p3:=h.q.hc;have p5:=h.q.hi;have p7:=h.q.ha;have n0:=h.cz;have n1:=h.bi;have n3:=h.so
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
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 16 n3 av p5 k5 n0 hL p7 p1 p3 k8 hg y6 wax1 hs y5 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 19 n3 ie uv p5 n0 hL p3 k8 hg o5 wax1 ut hs y5 n1 y8 p0 z
     ·obtain ⟨y8,o5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 17 n3 av p5 k5 n0 p7 p1 p3 k8 hg m3 wax1 wax3 hs y5 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 20 n3 ie uv p5 n0 p3 k8 hg w3 wax1 wax3 ut hs y5 n1 y8 p0 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f2 _k1 3 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 18 n3 av p5 k5 n0 p7 p1 p3 k8 hg m3 wax1 hs y5 wax3 n1 y9 p0 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact _P fun z=>FQ.f17 _k18 21 g0x0 n3 ie uv p5 n0 p3 k8 w3 wax1 ut hs wax3 y5 n1 y0 p0 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f2 _k1 4 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     exact _P fun z=>FQ.f18 _k25 19 g0x0 n3 av ue p5 k5 n0 un p3 k8 rv hs y5 o9 wax2 lmu2 n1 p0 z
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
     ·rcases step53 w (0) with y3|y3
      ·exact _P fun z=>FQ.f16 _k13 11 g0x0 hk ue p5 k5 n0 p3 k8 wax0 o9 wax2 n1 y8 uk re y3 z
      ·rcases h.uCases with o2|⟨o2,w6,u1,u6,u7⟩
       ·rcases step53 i (0) with o8|o8
        ·exact _P fun z=>FQ.f16 _k13 12 g0x0 y3 n3 k5 n0 p1 p3 k8 hs wax0 o9 wax2 o8 n1 o2 p0 z
        ·exact _P fun z=>FQ.f16 _k13 13 g0x0 hk o8 n3 k5 n0 p3 k8 wax0 o9 wax2 n1 y8 o2 p0 re z
       ·rcases h.cash67 with o8|⟨o8,u2⟩
        ·exact False.elim (FQ.f1 _k0 0 w6 o8)
        ·exact _P fun z=>FQ.f17 _k18 22 g0x0 hk h.q.hv.2 ue n0 p3 k8 o2 u1 wax0 o9 wax2 u2 n1 y8 uk p0 z
     ·have vr:=hv y8
      rcases nearDiv53 nuq2 with y3|⟨y3,w1⟩
      ·exact _P fun z=>FQ.f17 _k18 23 g0x0 y8 n3 h.q.hv.2 k5 n0 p3 k8 hs wax0 o9 wax2 y5 n1 y3 m4 p0 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with o2|o2
       ·exact False.elim (FQ.f2 _k1 1 vr o2 p0)
       ·exact _P fun z=>FQ.f16 _k13 14 g0x0 y8 n3 p5 k5 n0 p3 k8 o2 hs wax0 o9 wax2 n1 m4 p0 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y5|y5
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f19 _k28 15 y2 y n3 av p5 k5 n0 hL p7 p1 k8 g0x0 hs y5 y0 cm lmu2 n1 p0 z
    ·exact _P fun z=>FQ.f19 _k28 16 y2 y n3 av p5 k5 n0 p7 p1 k8 g0x0 hs y5 y0 cm lmu2 lmu n1 p0 z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 17 hk y2 y n3 h.q.hv.2 av p5 k5 n0 un k8 g0x0 y9 y5 cm lmu n1 y0 p0 z
     ·exact _P fun z=>FQ.f18 _k25 20 y2 y n3 ie uv k5 n0 k8 g0x0 ut hs y5 y9 cm lmu2 n1 y0 p0 z
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f19 _k28 18 y2 y n3 av ue p5 k5 n0 un k8 g0x0 rv hs y9 o0 cm lmu n1 p0 z
     ·exact _P fun z=>FQ.f18 _k25 21 y2 y n3 uv ue p5 n0 k8 g0x0 rv ut hs y0 o0 y9 cm n1 p0 z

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
   ·exact False.elim (FQ.f8 _k6 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k6 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 0 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o4 wax2 ut h.q.he.2 z
   ·obtain ⟨y5,o1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with y0|⟨y0,o0,o6,o3,m8⟩
    ·rcases step53 r (230) with y9|y9
     ·rcases splitGap53 h.q.hp (by decide) (114) with y8|y8
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y8 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 8 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg y8 y9)
     ·rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·exact _P fun z=>FQ.f17 _k19 1 wax0 g0x0 high.eq y9 h.so la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos o1 wax1 y8 y0 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (115) with y3|y3
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 9 wax0 high.eq o5 hg w3 y3 h.q.he.2)
       ·exact _P fun z=>FQ.f17 _k19 2 wax0 g0x0 o5 y8 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc o1 wax1 y3 h.bi y0 z
    ·exact _P fun z=>FQ.f17 _k19 3 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos o0 hg o6 o1 wax1 h.bi um h.q.he.2 z
   ·obtain ⟨y5,o1,o4,w0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k19 4 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg w0 wax3 ut h.q.he.2 z
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with y0|⟨y0,o0,o6,o3,m8⟩
    ·rcases step53 r (179) with y9|y9
     ·rcases step53 i (0) with y8|y8
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 10 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg y8 y9)
      ·rcases step53 r (178) with y3|y3
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 11 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y3)
       ·rcases step53 w (333) with o2|o2
        ·exact _P fun z=>FQ.f16 _k13 15 y5 g0x0 y8 y3 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 o4 h.bi y0 h.q.he.2 o2 z
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 12 wax0 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 y9)
     ·rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·rcases h.highCash64 high with ⟨y3,w1⟩|y3|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩
       ·exact _P fun z=>FQ.f16 _k13 16 wax0 g0x0 y9 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos y3 wax2 o4 h.bi y8 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k19 5 wax0 g0x0 high.eq y9 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 o4 h.bi y3 y8 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k19 6 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos w1 hg wax2 o4 h.bi y8 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k19 7 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc hg wax2 o4 w8 y0 h.q.he.2 z
      ·rcases step53 r (180) with y3|y3
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 13 wax0 high.eq o5 hg w3 y3)
       ·exact _P fun z=>FQ.f17 _k19 8 wax0 g0x0 o5 y8 high.eq y3 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 o4 h.bi y0 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k19 9 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos o0 hg o6 wax2 o4 h.bi um h.q.he.2 z
   ·rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
    ·rcases h.cash67 with y0|⟨y0,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y5 y0)
     ·obtain ⟨y9,y6,o9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with y3|y3
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 14 lm h.q.hv.2 h.q.hv.1 h.q.ha hg y3 h.q.he.2)
       ·rcases h.uCases with o2|⟨o2,w6,u1,u6,u7⟩
        ·rcases step53 T (355) with o8|o8
         ·rcases splitGap53 h.modT (by decide) (88) with o7|o7
          ·rcases step53 p (286) with w7|w7
           ·rcases step53 b (0) with w9|w9
            ·rcases step53 i (0) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 15 wax0 high.eq g0x0 lm h.pay.floor h.q.he.1 high.w5 d10x0 w7)
             ·exact _P fun z=>FQ.f17 _k19 10 wax0 g0x0 high.eq lm d10x0 h.cz wax1 h.q.hc o9 wax2 y3 o0 o7 w9 y8 o2 h.q.he.2 z
            ·rcases step53 p (283) with d10x0|d10x0
             ·rcases step53 a (1) with d11x0|d11x0
              ·exact False.elim (FQ.f12 _k8 0 wax0 g0x0 high.eq w9 ie h.q.hv.1 un y3 o0 o7 h.bi d11x0 d10x0)
              ·exact _P fun z=>FQ.f17 _k19 11 wax0 g0x0 high.eq lm w9 d11x0 h.cz wax1 h.q.hc o9 wax2 o0 o7 h.bi y8 o2 h.q.he.2 z
             ·rcases step53 k (212) with d11x0|d11x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d11x0)
              ·exact _P fun z=>FQ.f17 _k19 12 wax0 g0x0 high.eq w9 d11x0 h.cz wax1 h.q.hc o9 wax2 o0 o7 h.bi y8 o2 h.q.he.2 w7 z
           ·rcases step53 b (0) with w9|w9
            ·rcases splitGap53 h.modT (by decide) (86) with d10x0|d10x0
             ·exact _P fun z=>FQ.f17 _k19 13 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.hc o9 wax2 y3 o0 d10x0 w9 y8 o2 h.q.he.2 z
             ·rcases step53 a (0) with d11x0|d11x0
              ·rcases step53 k (213) with d12x0|d12x0
               ·exact _P fun z=>FQ.f17 _k19 14 wax0 g0x0 high.eq h.pay.floor h.cz wax1 h.q.hv.1 h.q.hc o9 wax2 y3 o0 w9 d11x0 d12x0 o2 high.w2 z
               ·exact _P fun z=>FQ.f17 _k19 15 wax0 g0x0 high.eq h.pay.floor d12x0 h.q.hi h.cz wax1 h.q.ha h.q.hc o9 wax2 o0 w9 y8 o2 h.q.he.2 z
              ·exact _P fun z=>FQ.f17 _k19 16 wax0 g0x0 high.eq lm h.pay.floor d11x0 w7 h.cz wax1 h.q.hc o9 wax2 o0 w9 y8 o2 h.q.he.2 z
            ·rcases step53 k (212) with d10x0|d10x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 d10x0)
             ·exact _P fun z=>FQ.f17 _k19 17 wax0 g0x0 high.eq w9 d10x0 h.cz wax1 h.q.hc o9 wax2 y3 o0 o7 h.bi y8 o2 h.q.he.2 z
          ·exact False.elim (FQ.f2 _k1 5 un o7 o8)
         ·rcases step53 k (212) with o7|o7
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 16 wax0 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 o7)
          ·rcases step53 p (283) with w7|w7
           ·rcases step53 b (0) with w9|w9
            ·exact _P fun z=>FQ.f17 _k19 18 wax0 g0x0 high.eq h.pay.floor o7 o8 h.cz wax1 h.q.hc o9 wax2 y3 w9 y8 o2 h.q.he.2 w7 z
            ·exact _P fun z=>FQ.f17 _k19 19 wax0 g0x0 high.eq h.pay.floor w9 o7 h.cz wax1 h.q.hc o9 wax2 y3 o0 h.bi y8 o2 h.q.he.2 z
           ·rcases step53 b (0) with w9|w9
            ·exact _P fun z=>FQ.f17 _k19 20 wax0 g0x0 high.eq lm h.pay.floor w7 o8 h.cz wax1 h.q.hc o9 wax2 y3 w9 y8 o2 h.q.he.2 z
            ·exact _P fun z=>FQ.f17 _k19 21 wax0 g0x0 high.eq w9 o7 w7 h.cz wax1 h.q.hc o9 wax2 y3 o0 h.bi y8 o2 h.q.he.2 z
        ·rcases splitGap53 h.q.hp (by decide) (85) with o8|o8
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 17 lm h.q.hv.2 h.q.hv.1 hg u1 o8 h.q.he.2)
         ·exact _P fun z=>FQ.f17 _k19 22 wax0 g0x0 high.eq h.pay.floor h.q.hv.2 ie h.cz wax1 h.q.hc o9 wax2 o8 high.w5 o0 h.bi y8 um z
      ·exact False.elim (FQ.f1 _k0 0 y5 m5)
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with y9|y9
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k7 14 lm h.q.hv.2 h.q.hv.1 h.q.ha hg y9 h.q.he.2)
     ·rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·rcases step53 a (0) with y3|y3
       ·exact _P fun z=>FQ.f17 _k19 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc o6 wax2 y9 ut w0 h.bi y5 y3 y8 z
       ·rcases step53 p (798) with o2|o2
        ·exact _P fun z=>FQ.f17 _k20 0 wax0 g0x0 high.eq h.q.hv.2 o1 h.cz wax1 h.q.hv.1 h.q.hc o6 wax2 ut w0 h.bi y5 h.q.he.2 o2 z
        ·exact _P fun z=>FQ.f17 _k20 1 wax0 g0x0 high.eq y3 o2 h.q.hv.2 h.cz wax1 h.q.hc o6 wax2 ut o4 h.bi y5 y8 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k20 2 wax0 g0x0 o5 y8 high.eq h.q.hv.2 h.pay.pole.1 h.cz wax1 h.q.hc o6 wax2 w0 h.bi m4 h.q.he.2 high.w2 z
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y9|⟨y9,y6,o9,m3,u3,u4⟩
     ·rcases step53 b (0) with y8|y8
      ·rcases step53 i (0) with y3|y3
       ·rcases step53 k (213) with o2|o2
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 18 wax0 high.eq g0x0 lm o1 y3 y9 o2)
        ·exact _P fun z=>FQ.f17 _k20 3 wax0 g0x0 high.eq o2 h.q.hi h.cz wax1 h.q.ha h.q.hc o6 wax2 ut w0 y8 y5 y9 h.q.he.2 z
       ·exact False.elim (FQ.f3 _k2 4 y3 o1 y9 h.q.he.2)
      ·exact False.elim (FQ.f4 _k3 0 y8 o1 h.bi y9 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 1 y9 y6 h.q.hi o4 h.q.he.2 high.w2)
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 4 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc o6 wax2 ut o1 w0 h.bi y5 h.q.he.2 z
    ·obtain ⟨y0,o0,o6,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k20 4 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc o6 wax2 ut o1 w0 h.bi y5 h.q.he.2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc y6 y7 wax0 o0 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 6 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc o0 y7 ut wax0 o4 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 7 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc o0 y7 ut high.w5 wax0 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc o0 y7 ut wax0 o1 w0 h.bi y5 h.q.he.2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc o0 y7 ut wax0 o1 w0 h.bi y5 h.q.he.2 z
    ·rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k20 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 y6 ge8 o0 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 10 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o0 ut ge8 o4 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 11 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 o0 ut high.w5 ge8 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 12 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o0 ut ge8 o1 w0 h.bi y5 h.q.he.2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k20 12 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o0 ut ge8 o1 w0 h.bi y5 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y5|⟨y5,o1⟩|y5
   ·exact _P fun z=>FQ.f17 _k20 13 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut y5 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k20 14 y5 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz o1 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3,m8⟩|⟨y0,o0,o6,o3,m8⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·rcases h.vCases with y8|⟨y8,o5,w4,w3,m5,m4⟩
      ·exact _P fun z=>FQ.f17 _k20 15 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.cz y2 y y5 y6 h.bi y8 h.q.he.2 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 y0 m5)
    ·rcases step53 p (373) with y9|y9
     ·exact _P fun z=>FQ.f17 _k20 16 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL o0 h.cz h.q.hv.1 y2 y y5 ut o6 o3 h.bi y0 y9 z
     ·exact _P fun z=>FQ.f17 _k20 17 g0x0 high.eq g0x1 y9 av h.q.hL h.pay.pole.1 h.cz un y2 y y5 o6 o3 h.bi h.q.he.2 high.w2 z
    ·rcases h.vCases with y9|⟨y9,y6,o9,m3,u3,u4⟩
     ·exact _P fun z=>FQ.f17 _k20 18 g0x0 high.eq g0x1 lm h.q.hL h.cz h.q.ha o0 y2 y y5 ut o3 h.bi y0 y9 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 1 y9 y6 h.q.hi o6 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k20 19 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y y5 ut o0 o3 h.bi y0 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k20 19 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y y5 ut o0 o3 h.bi y0 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y5|⟨y5,o1,o4⟩|y5
   ·exact _P fun z=>FQ.f17 _k20 20 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut y5 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k20 21 y5 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz o1 h.pay.pos y2 y g0x1 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k20 22 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y y5 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k20 23 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashG64x68p81fa6ae574:MixRules62 .aux 64 ⟨1688995814,1190708336,-1717758743,538204924,822619383,-1360808307,-71309976,0,273585126,1409424417,27677275,68382929,-740551390,149144080,49597733,38608008,5942498⟩ 24857330:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y1,y4,m0,m7⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4⟩
  ·rcases compatibleZero67x0 (mix) y1 (by decide) with ⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩
   ·exact _P fun z=>FQ.f16 _k13 17 y1 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz y4 m0 m7 w0 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f16 _k13 18 y1 ezr h.so erz ue h.q.hi h.pay.pole.1 y4 m0 m7 un h.q.hc h.pay.pos w0 m1 h.bi z
  ·rcases compatibleZero67x1 (mix) y1 (by decide) with ⟨y5,o1⟩|⟨y5,o1,o4⟩
   ·rcases h.fix with y0|⟨y0,o0,o6⟩
    ·rcases h.noGPay with y9|⟨y9,y6⟩|y9
     ·exact _P fun z=>FQ.f17 _k21 0 y1 y9 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX y4 o1 ut az h.bi y0 z
     ·exact False.elim (FQ.f1 _k0 0 y9 y0)
     ·rcases h.zeros60 with ⟨y8,o5⟩|⟨y8,o5⟩|⟨y8,o5,w4,w3⟩|⟨y8,o5,w4,w3⟩|⟨y8,o5,w4,w3⟩|⟨y8,o5,w4,w3⟩|⟨y8,o5,w4,w3⟩
      ·exact False.elim (FQ.f1 _k0 0 y8 y0)
      ·exact _P fun z=>FQ.f17 _k21 1 y1 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX y4 o1 y9 h.bi h.limit o5 h.q.he.2 z
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o5 y3)
       ·exact _P fun z=>FQ.f17 _k21 2 y1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 y3 z
       ·exact _P fun z=>FQ.f17 _k21 3 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k21 4 y1 ezr h.q.hv.2 erz h.q.hL w1 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX y4 o1 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f17 _k21 5 y1 h.q.hv.2 w4 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 z
       ·exact _P fun z=>FQ.f17 _k21 6 y1 ezr h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
      ·rcases h.zero66 with y3|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o5 y3)
       ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k21 8 y1 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX y4 o1 w3 h.bi o2 y3 z
        ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k21 10 y1 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit y3 z
        ·exact _P fun z=>FQ.f17 _k21 11 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 y3 z
        ·exact _P fun z=>FQ.f17 _k21 12 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit y3 z
        ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k21 13 y1 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX y4 o1 w3 h.bi y3 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k21 14 y1 ez w4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
      ·rcases h.neg hz with y3|⟨y3,w1⟩
       ·rcases h.vCases with o2|⟨o2,w6,u1,u6,u7,k0⟩
        ·rcases h.zero67 with o8|o8|o8|⟨o8,u2⟩|o8|o8|o8
         ·exact False.elim (FQ.f1 _k0 0 o8 y0)
         ·exact False.elim (FQ.f3 _k2 0 o5 o8)
         ·rcases h.zero67plus with o7|o7|o7|o7|⟨o7,m6⟩|o7|o7|o7
          ·exact False.elim (FQ.f1 _k0 0 o7 y0)
          ·exact False.elim (FQ.f3 _k2 0 o5 o7)
          ·exact _P fun z=>FQ.f17 _k21 15 y1 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o7 z
          ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 16 y1 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 17 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
          ·exact _P fun z=>FQ.f17 _k21 18 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit re z
          ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
         ·rcases h.zero67plus with o7|o7|o7|o7|⟨o7,m6⟩|o7|o7|o7
          ·exact False.elim (FQ.f1 _k0 0 o7 y0)
          ·exact False.elim (FQ.f3 _k2 0 o5 o7)
          ·exact _P fun z=>FQ.f17 _k21 19 y1 erz h.q.hL u2 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o7 o2 re z
          ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 16 y1 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 17 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
          ·exact _P fun z=>FQ.f17 _k21 20 y1 ez h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
         ·exact _P fun z=>FQ.f17 _k21 21 y1 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
         ·rcases h.zero67plus with o7|o7|o7|o7|⟨o7,m6⟩|o7|o7|o7
          ·exact False.elim (FQ.f1 _k0 0 o7 y0)
          ·exact False.elim (FQ.f3 _k2 0 o5 o7)
          ·exact _P fun z=>FQ.f17 _k21 22 y1 erz h.q.hL o8 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o7 o2 re z
          ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 16 y1 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 17 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
          ·exact _P fun z=>FQ.f17 _k21 20 y1 ez h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
         ·rcases h.zero67plus with o7|o7|o7|o7|⟨o7,m6⟩|o7|o7|o7
          ·exact False.elim (FQ.f1 _k0 0 o7 y0)
          ·exact False.elim (FQ.f3 _k2 0 o5 o7)
          ·exact _P fun z=>FQ.f17 _k21 23 y1 erz h.q.hL o8 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o7 o2 re z
          ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 16 y1 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 17 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
          ·exact _P fun z=>FQ.f17 _k21 20 y1 ez h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
          ·exact _P fun z=>FQ.f17 _k21 7 y1 h.q.hv.2 erz h.q.hL o7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
         exact _P fun z=>FQ.f17 _k22 0 y5 w6 o2 ve h.q.hL h.q.hi h.pay.pole.1 h.cz y3 h.q.hc vr h.q.hX y4 o1 w3 h.bi k0 z
       ·rcases h.zero67 with o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k22 1 y1 ezr h.q.hL o2 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX y4 o1 h.bi h.limit y3 z
        ·exact _P fun z=>FQ.f17 _k22 2 y1 ezr ue h.q.hL w6 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX y4 o1 h.bi h.limit y3 z
        ·exact _P fun z=>FQ.f17 _k22 3 y1 ezr h.q.hL o2 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc h.q.hX y4 o1 h.bi y3 z
        ·exact _P fun z=>FQ.f17 _k22 4 y1 ezr ue h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX y4 o1 h.bi h.limit y3 z
        ·exact _P fun z=>FQ.f17 _k22 5 y1 ezr ue h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX y4 o1 h.bi h.limit y3 z
      ·rcases h.zero67 with y3|y3|y3|⟨y3,w1⟩|y3|y3|y3
       ·exact False.elim (FQ.f1 _k0 0 y3 y0)
       ·exact False.elim (FQ.f3 _k2 0 o5 y3)
       ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k22 6 y1 erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o2 z
        ·exact _P fun z=>FQ.f17 _k21 3 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 7 y1 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit re z
        ·exact _P fun z=>FQ.f17 _k22 8 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
        ·exact _P fun z=>FQ.f17 _k22 9 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 10 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k22 11 y1 ezr erz h.q.hL w1 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o2 re z
        ·exact _P fun z=>FQ.f17 _k21 9 y1 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 12 y1 ez erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 13 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
        ·exact _P fun z=>FQ.f17 _k22 9 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 10 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·exact _P fun z=>FQ.f17 _k22 14 y1 ez erz h.q.hL y3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
       ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k22 15 y1 ezr erz h.q.hL y3 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o2 re z
        ·exact _P fun z=>FQ.f17 _k21 3 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 12 y1 ez erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 13 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
        ·exact _P fun z=>FQ.f17 _k22 9 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 10 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
       ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,w6⟩|o2|o2|o2
        ·exact False.elim (FQ.f1 _k0 0 o2 y0)
        ·exact False.elim (FQ.f3 _k2 0 o5 o2)
        ·exact _P fun z=>FQ.f17 _k22 16 y1 ezr erz h.q.hL y3 h.cz h.q.hr h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 o2 re z
        ·exact _P fun z=>FQ.f17 _k21 3 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 12 y1 ez erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 13 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut w3 h.bi y0 z
        ·exact _P fun z=>FQ.f17 _k22 9 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
        ·exact _P fun z=>FQ.f17 _k22 10 y1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 ut h.bi y0 h.limit z
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·exact _P fun z=>FQ.f17 _k22 17 y1 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y4 o1 y6 h.bi z
   ·exact _P fun z=>FQ.f17 _k22 18 y1 h.pay.floor ezr ez erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 h.q.hX y4 o4 rb h.bi z
  ·rcases h.fix with y5|⟨y5,o1,o4⟩
   ·obtain ⟨y0,o0⟩:=compatibleZero67x2 (mix) y1 (by decide)
    exact _P fun z=>FQ.f16 _k13 19 y1 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o0 y4 ut rb h.bi y5 z
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x2 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k22 19 y1 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX y6 y4 o0 h.bi z
  ·rcases h.noGPay with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f8 _k6 10 y5 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y1 az hz.hw)
   ·rcases h.cash67 with y0|⟨y0,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y5 y0)
    ·obtain ⟨y9,y6⟩:=compatibleZero67x3 (mix) y1 (by decide)
     exact _P fun z=>FQ.f17 _k22 20 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hc y4 h.q.hX y6 y1 o0 h.bi re hz.hw z
   ·obtain ⟨y0,o0⟩:=compatibleZero67x3 (mix) y1 (by decide)
    exact _P fun z=>FQ.f17 _k22 21 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 h.q.hX o0 y1 y5 h.bi z
  ·rcases compatibleZero67x4 (mix) y1 (by decide) with ⟨y5,o1,o4⟩|⟨y5,o1,o4⟩|⟨y5,o1⟩
   ·rcases h.vCases with y0|⟨y0,o0,o6,o3,m8,m9⟩
    ·rcases h.fix with y9|⟨y9,y6,o9⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with y8|y8
      ·exact False.elim (FQ.f6 _k5 2 ez kwz h.q.hv.1 y1 y8)
      ·rcases h.zeros60 with ⟨y3,w1⟩|⟨y3,w1⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩|⟨y3,w1,w8,m2⟩
       ·exact False.elim (FQ.f1 _k0 0 y3 y9)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o2|o2
        ·rcases step53 r (16) with o8|o8
         ·exact _P fun z=>FQ.f16 _k13 20 y5 h.so h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 y8 ut y4 h.bi y9 y0 o8 z
         ·exact _P fun z=>FQ.f18 _k25 22 y5 o8 h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 ut y4 o2 h.bi y9 ay y0 w1 h.q.he.2 z
        ·rcases step53 w (0) with o8|o8
         ·exact _P fun z=>FQ.f16 _k13 21 y5 h.q.hL o1 kwz h.q.hi h.cz h.q.hc h.pay.pos o4 y8 ut y4 h.bi y9 y0 o8 z
         ·exact _P fun z=>FQ.f16 _k13 22 ez o8 h.so h.q.hL o1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o4 ut y4 y1 y9 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k22 22 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 ut y4 y1 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k22 23 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k22 22 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 ut y4 y1 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k23 0 h.so w1 w8 h.q.hL o1 h.q.hi h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k23 1 ez h.so w1 w8 h.q.hL o1 h.cz h.q.hc o4 ut y4 y1 m2 h.bi y9 y0 h.q.he.2 z
     ·rcases h.uCases with y8|⟨y8,o5,w4,w3,m5⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with y3|y3
       ·exact False.elim (FQ.f6 _k5 2 ez kwz h.q.hv.1 y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with o2|o2
        ·exact False.elim (FQ.f2 _k1 6 y9 o2 y8)
        ·rcases step53 w (0) with o8|o8
         ·exact _P fun z=>FQ.f16 _k13 23 y5 h.q.hL o1 kwz h.q.hi h.cz h.q.hc h.pay.pos o4 y3 y4 o2 h.bi y0 y8 o8 z
         ·exact _P fun z=>FQ.f16 _k14 0 ez o8 h.so h.q.hL o1 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o4 y4 o2 y1 y8 h.q.he.2 z
      ·rcases h.cash67 with y3|⟨y3,w1⟩
       ·exact False.elim (FQ.f1 _k0 0 y9 y3)
       ·rcases splitGap53 h.q.hp (by decide) (7) with o2|o2
        ·exact False.elim (FQ.f6 _k5 2 ez kwz h.q.hv.1 y1 o2)
        ·rcases step53 T (10) with o8|o8
         ·exact _P fun z=>FQ.f17 _k23 2 h.q.hL o1 h.q.hi h.cz h.q.hc y8 w4 o4 o2 y4 y1 w1 h.bi o8 y0 uk h.q.he.2 z
         ·exact _P fun z=>FQ.f16 _k14 1 o8 h.q.hL o1 h.q.hi h.cz h.q.hc h.pay.pos o4 o2 y4 h.bi y0 uk um h.q.he.2 z
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
     rcases h.neg hz with y9|⟨y9,y6⟩
     ·exact _P fun z=>FQ.f16 _k14 2 y0 ve h.q.hL o1 h.q.hi h.pay.pole.1 h.cz y9 h.q.hc h.pay.pos o3 o4 y4 y1 h.bi m9 z
     ·exact _P fun z=>FQ.f16 _k14 3 y0 ve h.q.hL o1 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos o4 kz y4 y1 h.bi y6 m9 z
   ·exact _P fun z=>FQ.f16 _k14 4 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o1 h.q.hX o4 kz ut y4 y1 h.bi uk z
   ·exact _P fun z=>FQ.f16 _k14 5 ez o1 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut y4 y5 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y1,y4⟩|⟨y1,y4⟩|⟨y1,y4,m0⟩|⟨y1,y4,m0⟩|⟨y1,y4⟩
  ·rcases hf with y5|y5
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f17 _k23 3 y4 o0 h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut y5 cm h.bi uk z
    ·exact _P fun z=>FQ.f17 _k23 4 y4 h.so h.q.hv.2 ie uv h.q.hL y0 h.q.hi h.cz h.pay.pos hg h.q.hX o6 ut y5 cm h.bi z
   ·rcases compatibleFar67x0 (costs53 mix hp) y1 (by decide) with ⟨y0,o0⟩|⟨y0,o0,o6⟩
    ·exact _P fun z=>FQ.f18 _k25 23 y4 o0 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX y1 cm h.bi z
    ·exact _P fun z=>FQ.f18 _k26 0 y4 y5 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX o6 y1 cm h.bi z
  ·rcases h.far1 hg more y1 with y5|y5
   ·obtain ⟨y0,o0,o6⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
    rcases hf with y9|y9
    ·exact _P fun z=>FQ.f17 _k23 5 y1 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz y5 h.pay.pos hg y4 o6 ut y9 cm h.bi z
    ·exact _P fun z=>FQ.f18 _k26 1 y1 y9 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz y5 h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y4 o6 cm h.bi z
   ·rcases hf with y0|y0
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 3 y9 y5)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k23 6 y1 y6 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos y4 h.q.hX w4 y5 ut y0 h.bi z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k23 7 y1 y9 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos y4 h.q.hX w4 y6 ut y0 h.bi z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f17 _k23 8 y1 h.so h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos y4 h.q.hX w4 ut y9 y6 y0 h.bi z
    ·rcases h.bucket hg with y9|⟨y9,y6⟩|⟨y9,y6⟩|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 3 y9 y5)
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k26 2 y1 y6 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 h.q.hX w4 y5 h.bi z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k26 3 y1 y9 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 h.q.hX w4 y6 h.bi z
     ·obtain ⟨y8,o5,w4⟩:=compatibleFar67x1 (costs53 mix hp) y1 (by decide)
      exact _P fun z=>FQ.f18 _k26 4 y1 y0 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 h.q.hX w4 y9 y6 h.bi z
  ·rcases id hp with y5|⟨y5,o1⟩|y5
   ·exact False.elim (FQ.f3 _k2 5 y1 y5)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·rcases hf with y9|y9
     ·exact _P fun z=>FQ.f17 _k23 9 h.so h.q.hv.2 ie uv h.q.hi h.cz o1 h.pay.pos hg h.q.hX o6 y1 ut y9 m0 cm h.bi z
     ·exact _P fun z=>FQ.f18 _k26 5 y9 ie av h.q.hi h.pay.pole.1 h.cz o1 un h.q.he.1 h.pay.pos hg h.q.hX o6 y1 m0 cm h.bi ef z
    ·exact False.elim (FQ.f3 _k2 6 y5 y0)
   ·rcases compatibleFar67x2 (costs53 mix hp) y1 (by decide) with ⟨y0,o0,o6⟩|⟨y0,o0⟩
    ·exact False.elim (FQ.f3 _k2 6 y0 y5)
    ·exact _P fun z=>FQ.f18 _k26 6 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz h.q.hX o0 ut y5 m0 cm h.bi gr hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x3 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f18 _k26 7 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz h.q.hX m0 o1 ut y1 cm h.bi gr hw z
  ·obtain ⟨y5,o1⟩:=compatibleFar67x4 (costs53 mix hp) y1 (by decide)
   exact _P fun z=>FQ.f18 _k26 8 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.cz y4 h.q.hX o1 ut y1 cm h.bi gr hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have k5:=h.pay.pole.1;have k8:=h.pay.pos;have k9:=h.q.he.1;have p1:=h.q.hv.1;have p2:=h.q.hv.2;have p3:=h.q.hc;have p5:=h.q.hi;have p7:=h.q.ha;have n0:=h.cz;have n1:=h.bi;have n3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 19 hk n3 av hX p5 k5 n0 hL p7 p1 k9 p3 k8 hg y6 wax1 y5 n1 y9 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5⟩:=eqn2
      exact _P fun z=>FQ.f18 _k26 9 hk n3 p2 ie uv hX k5 n0 hL p3 k8 hg o5 wax1 ut y5 n1 y8 z
     ·obtain ⟨y8,o5⟩:=eqn2
      exact False.elim (FQ.f2 _k1 7 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 20 hk n3 av p5 k5 n0 wax2 p7 p1 k9 p3 k8 hg m3 wax1 wax3 y5 n1 y9 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact _P fun z=>FQ.f18 _k26 10 hk n3 p2 ie uv k5 n0 wax2 p3 k8 hg w3 wax1 wax3 ut y5 n1 y8 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f2 _k1 8 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9,m3⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 21 hk n3 av p5 k5 n0 p7 p1 k9 p3 k8 hg wax2 wax1 m3 y5 wax3 n1 y9 z
    ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
      ·rcases h.cash67 with o2|⟨o2,w6⟩
       ·exact _P fun z=>FQ.f18 _k26 11 g0x0 hk n3 p2 n0 p3 k8 wax2 wax1 ut w3 wax3 y5 y3 n1 o2 y0 h.q.he.2 z
       ·rcases step53 w (21) with o8|o8
        ·exact _P fun z=>FQ.f19 _k28 22 g0x0 hk p2 av n0 p3 k8 wax2 wax1 w3 wax3 w6 y5 y3 n1 y0 um h.q.he.2 o8 z
        ·exact False.elim (FQ.f5 _k4 0 o8 p2 p1 hs y3 h.q.he.2)
      ·rcases step53 k (10) with o2|o2
       ·exact _P fun z=>FQ.f17 _k23 10 g0x0 hk n3 ie h.b0 n0 p1 p3 k8 wax2 y3 wax1 ut w3 wax3 o2 um z
       ·rcases h.vCases with o8|⟨o8,u2,k2,k3,k4,k1⟩
        ·rcases h.fix with o7|⟨o7,m6,x0⟩
         ·exact _P fun z=>FQ.f17 _k23 11 g0x0 hk o2 p5 n0 k9 p3 k8 wax2 y3 wax1 ut w3 wax3 n1 o7 o8 z
         ·rcases h.cash67 with w7|⟨w7,x1⟩
          ·exact False.elim (FQ.f1 _k0 0 o7 w7)
          ·rcases splitGap53 h.modT (by decide) (0) with w9|w9
           ·exact _P fun z=>FQ.f18 _k26 12 g0x0 hk o2 x0 av p5 n0 k9 p3 wax2 y3 wax1 w3 wax3 w9 n1 o8 um z
           ·exact _P fun z=>FQ.f17 _k23 12 g0x0 hk o2 p5 n0 k9 p3 k8 wax2 y3 wax1 w3 w9 wax3 n1 o8 um z
        ·have vr:=hv o8
         exact _P fun z=>FQ.f17 _k23 13 g0x0 o8 hk n3 ie p5 k5 n0 p3 k8 wax2 y3 wax1 w3 wax3 n1 k1 z
     ·obtain ⟨y8,o5,w4,w3⟩:=eqn2
      exact False.elim (FQ.f2 _k1 9 hg o0 y8)
   ·rcases nu2 with y5|y5
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     exact _P fun z=>FQ.f19 _k28 23 g0x0 hk n3 av p5 k5 n0 un k9 p3 k8 o9 rv ur y5 wax2 lmu2 xmu2 n1 z
    ·obtain ⟨y9,y6,o9⟩:=eqn2
     exact _P fun z=>FQ.f17 _k23 14 g0x0 hk n3 p5 k5 n0 un k9 p3 k8 o9 rv ur wax1 wax0 wax2 n1 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y5|y5
   ·rcases nu with y0|y0
    ·exact _P fun z=>FQ.f20 _k30 5 hk y y2 n3 av hX p5 k5 n0 p7 p1 k9 k8 g0x0 y5 y0 cm lmu2 xmu2 n1 z
    ·exact _P fun z=>FQ.f20 _k30 6 hk y y2 n3 av p5 k5 n0 p7 p1 k9 k8 g0x0 y5 y0 cm lmu2 xmu2 xmu n1 z
   ·rcases nearDiv53 nuq2 with y0|⟨y0,o0⟩
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f20 _k30 7 hk y y2 n3 av p5 n0 p7 un k9 k8 g0x0 ut y9 y5 cm lmu xmu n1 y0 z
     ·exact _P fun z=>FQ.f19 _k29 0 hk y y2 n3 p2 ie uv k5 n0 k8 g0x0 ut y5 y9 cm lmu2 xmu2 n1 y0 z
    ·rcases nu with y9|y9
     ·exact _P fun z=>FQ.f20 _k30 8 hk y y2 n3 av p5 k5 n0 p7 un k9 k8 g0x0 ur y9 y5 cm lmu xmu n1 z
     ·rcases h.bucket hg with y8|⟨y8,o5⟩|⟨y8,o5⟩|⟨y8,o5⟩
      ·exact False.elim (FQ.f1 _k0 3 y8 g0x0)
      ·exact _P fun z=>FQ.f19 _k29 1 hk o5 y y2 n3 p5 k5 n0 un k9 k8 g0x0 rv ur y0 o0 y9 xmu2 n1 z
      ·exact _P fun z=>FQ.f19 _k29 2 y8 hk y y2 n3 p5 k5 n0 un k9 k8 o5 rv ur y0 o0 y9 xmu2 n1 z
      ·exact _P fun z=>FQ.f19 _k29 3 hk y y2 n3 ie p5 k5 n0 k8 rv ur ut o5 y0 y9 y5 cm xmu n1 z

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
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k6 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k6 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 13 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX o4 wax2 z
   ·obtain ⟨y5,o1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 14 wax0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg h.q.hX wax1 o1 h.bi z
   ·obtain ⟨y5,o1,o4,w0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f18 _k26 15 wax0 high.eq h.so av wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 w0 h.bi z
   ·obtain ⟨y5,o1,o4⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y9|y9
     ·exact False.elim (FQ.f8 _k6 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y9)
     ·exact _P fun z=>FQ.f18 _k26 16 wax0 high.eq y9 av la h.q.hL h.b0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg o4 wax2 ut y0 z
    ·exact _P fun z=>FQ.f18 _k26 17 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos o4 wax2 y0 ut h.bi z
   ·obtain ⟨y5,o1,o4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y0,o0⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3⟩|⟨y0,o0,o6,o3,m8⟩|⟨y0,o0,o6,o3,m8⟩
    ·rcases h.cash67 with y9|⟨y9,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 y0 y9)
     ·exact _P fun z=>FQ.f18 _k26 18 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o4 y6 h.bi high.w2 z
    ·rcases splitGap53 h.q.hp (by decide) (20) with y9|y9
     ·exact False.elim (FQ.f6 _k5 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg y9 h.q.he.2)
     ·rcases step53 r (42) with y8|y8
      ·exact False.elim (FQ.f5 _k4 1 high.eq o0 h.q.ha hg y9 y8)
      ·rcases h.vCases with y3|⟨y3,w1,w8,m2,u5,u0⟩
       ·rcases step53 p (185) with o2|o2
        ·rcases splitGap53 h.q.hp (by decide) (21) with o8|o8
         ·rcases step53 p (158) with o7|o7
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k7 19 wax0 high.eq g0x0 h.q.hv.2 o0 h.q.hv.1 o3 o8 h.q.he.2 o7)
          ·rcases step53 k (53) with w7|w7
           ·exact _P fun z=>FQ.f18 _k26 19 wax0 g0x0 high.eq o7 y8 h.cz wax1 h.q.hc h.q.hX wax2 o4 ut o6 o8 h.bi y0 y3 w7 z
           ·exact _P fun z=>FQ.f18 _k26 20 y5 g0x0 w7 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 o4 ut o3 o8 h.bi y0 y3 h.q.he.2 o2 z
         ·exact _P fun z=>FQ.f18 _k26 21 wax0 g0x0 high.eq ie o0 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o4 o8 ut o3 h.bi y0 y3 z
        ·rcases splitGap53 h.q.hp (by decide) (21) with o8|o8
         ·exact _P fun z=>FQ.f18 _k26 22 wax0 g0x0 high.eq o2 y8 h.cz wax1 h.q.hc h.q.hX wax2 o4 ut o6 o3 o8 h.bi y0 y3 z
         ·exact _P fun z=>FQ.f18 _k26 23 wax0 g0x0 high.eq o2 o0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 o4 o8 ut h.bi y0 y3 z
       ·exact _P fun z=>FQ.f18 _k27 0 wax0 g0x0 w1 y3 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc h.q.hX wax2 o4 o3 h.bi u0 high.w2 z
    ·rcases h.vCases with y9|⟨y9,y6,o9,m3,u3,u4⟩
     ·rcases step53 b (0) with y8|y8
      ·rcases step53 k (53) with y3|y3
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k7 20 wax0 high.eq g0x0 lm o0 y9 y3 h.q.he.2)
       ·exact _P fun z=>FQ.f18 _k27 1 wax0 g0x0 high.eq y3 h.q.hi h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 o4 ut o3 y8 y0 y9 h.q.he.2 z
      ·exact False.elim (FQ.f4 _k3 0 y8 o0 h.bi y9 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 1 y9 y6 h.q.hi o6 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f18 _k27 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 o4 ut o0 o3 h.bi y0 z
    ·exact _P fun z=>FQ.f18 _k27 2 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 o4 ut o0 o3 h.bi y0 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k27 3 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc h.q.hX y6 y7 wax0 o0 h.bi high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 4 g0x0 high.eq ie h.q.hL o1 h.cz h.q.hv.1 h.q.hc h.q.hX o0 y7 ut wax0 o4 w0 h.bi y5 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX o0 y7 ut high.w5 wax0 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o0 y7 ut wax0 o1 w0 h.bi y5 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 6 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o0 y7 ut wax0 o1 w0 h.bi y5 z
    ·rcases h.mains60 high with ⟨y5,o1⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0⟩|⟨y5,o1,o4,w0,m1⟩|⟨y5,o1,o4,w0,m1⟩
     ·rcases h.cash67 with y0|⟨y0,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y5 y0)
      ·obtain ⟨y9,y6⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f18 _k27 7 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 h.q.hX y6 ge8 o0 h.bi high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 8 g0x0 high.eq ie h.q.hL o1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX o0 ut ge8 o4 w0 h.bi y5 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 h.q.hX o0 ut high.w5 ge8 w0 h.bi y5 h.q.he.2 high.w2 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX o0 ut ge8 o1 w0 h.bi y5 z
     ·obtain ⟨y0,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f18 _k27 10 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX o0 ut ge8 o1 w0 h.bi y5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 11 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 12 g0x0 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact _P fun z=>FQ.f18 _k27 13 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y y2 g0x0 g0x1 h.bi high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

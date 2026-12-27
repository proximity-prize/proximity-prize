import ProximityPrize.SubmissionBinaryLower.FarkasCore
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
namespace _FC10_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def dq:=E (a (s v3 v4) v7) z0
def A:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def w:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r:=L z0 v0
def j:=L z0 v10
def e:=L z0 v11
def f:=L z0 v12
def K:=L z0 v13
def bl:=L z0 v14
def d:=L z0 v2
def l:=L z0 v4
def U:=L z0 v5
def c:=L z0 v8
def h:=L z0 v9
def b:=L v1 v0
def bN:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1734708982 (s v0 v1)) (m 1175492085 v1)) (m (-1643753933) v2)) (m 390097254 v3)) (m 958865701 (s v4 v5))) (m (-514571812) v6)) (m (-343501516) (s v7 v5))) (m 92622134 v8)) (m 27461387 v9)) (m 40756444 v10)) (m 100 v11)) (m 18872519 v12)) (m 34686396 v13)) (m 46789896 v14)) z0
def bM:=L (k 256) v11
def hq:=L (m 0 (k 256)) v14
def rp:=E (m 4 (a (s v3 v4) v6)) (k 256)
def fc:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def ew:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def i:=L (a v0 v2) z1
def b2:=L z0 v1
def fe:=L (s (m 2 v6) (m 2 v0)) v7
def ff:=L v6 (a v4 v0)
def hJ:=L (k 2) v0
def eR:=L v0 z0
def d1:=E (m 4 (a (s v3 v4) v7)) (k 256)
def dU:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def df:=L (a v2 (m 3 v5)) v15
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b0:=L (k (-256)) v12
def x:=L z0 v6
def b1:=L (m (-2) (k 256)) v13
def d4:=L (m (-3) (k 256)) v14
def dn:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bt:=L v7 (a v4 v0)
def e2:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def y:=L (a (a v6 v0) v2) z1
def bw:=L (a v2 v5) z1
def M:=L v15 (a (a (m 2 v4) v0) z1)
def eK:=L v3 (s v15 (m 2 v7))
def w9:=L (a (s v2 (m 2 v1)) z1) v0
def wa:=L v0 (s v2 (m 2 v1))
def bW:=L (a v4 (m 2 v7)) (m 2 v15)
def g:=L (m 2 v5) v10
def fl:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def o:=L v10 z0
def b3:=L v15 z1
def dg:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dP:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def d3:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def db:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dH:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def dc:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dv:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def fr:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def e4:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def bE:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def e8:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def J:=L v2 z0
def dW:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dX:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dY:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def h1:=E v15 z1
def d8:=E v2 z1
def eB:=E v6 z0
def fN:=L (k 2) v4
def V:=L v5 z0
def bC:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def b8:=L v6 v4
def fu:=L v7 z0
def fP:=L (s (m 2 v7) (m 2 v0)) v15
def h7:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def yy:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v6))
def qJ:=L (m (-6) (k 256)) v14
def qK:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def qM:=E (m 4 (a (s v3 v4) v7)) (k (-256))
def b9:=L (k (-256)) v13
def dj:=L z0 (a (a v3 v7) v0)
def b7:=L (m (-2) (k 256)) v14
def eu:=L (m 2 v2) (a v3 v0)
def d0:=L v5 (a v3 v0)
def B9:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def Bf:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 256))
def r6:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def W:=L (a v0 v2) v6
def eh:=L (s (m 2 v11) v0) v4
def dA:=L (s v11 (k 256)) v8
def q:=L v6 z1
def ba:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1734708982 (s v0 v1)) (m 1175492085 v1)) (m (-1643753933) v2)) (m 390097254 v3)) (m 958865701 (s v4 v5))) (m (-514571812) v6)) (m (-343501516) (s v7 v5))) (m 92622134 v8)) (m 5000 v6)) (m 27461387 v9)) (m 40756444 v10)) (m (-460282642) v11)) (m 100 v12)) (m 18872519 v13)) (m 34686396 v14)) (m 46789896 v15)) z0
def ej:=L (a (m 2 v11) v16) (a v7 v4)
def N:=L (a v2 (m 3 v5)) v16
def b5:=L z0 v16
def jx:=L (m 4 (a (s v3 v4) v7)) z0
def hl:=L (a (k 256) v6) v4
def bU:=L (m (-6) (k 256)) v15
def BH:=L (m 4 (a (s v3 v4) v7)) (k 256)
def f8:=L v11 v4
def gy:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def bf:=L v5 z1
def gz:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def ec:=E v16 z1
def bA:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def r8:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def hm:=L v7 v4
def ev:=L (k (-256)) v14
def jy:=L (m (-4) (k 256)) v15
def ed:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dk:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def jz:=L v17 (k 256)
def bn:=E v3 (s v4 v7)
def dd:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def jA:=L v16 (k 256)
def jB:=L (m 1 (k 256)) v15
def f2:=L (m 2 (k 256)) v13
def jC:=L v17 (m 2 (k 256))
def jD:=L v16 (m 2 (k 256))
def gA:=L (k 256) v14
def fV:=L (m 6 (k 256)) v15
def jE:=L v17 (m 3 (k 256))
def jF:=L v16 (m 3 (k 256))
def bu:=E v11 (k 256)
def dm:=L (a v6 v5) (a v4 v0)
def e5:=L (m 2 v2) v4
def dB:=L (m 2 v5) (a v4 v0)
def jG:=L (m 3 (k 256)) v14
def jH:=L (m 4 (k 256)) v13
def r9:=L (a (m (-2) (k 256)) (m 2 v17)) v15
def fW:=L (m 2 (k 256)) v11
def jJ:=L (s v17 (k 256)) v13
def jK:=L (s v17 (m 2 (k 256))) v14
def ra:=L (a (m (-2) (k 256)) (m 2 v16)) v15
def jL:=L (s v16 (k 256)) v13
def fX:=L (s v16 (m 2 (k 256))) v14
def rb:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def dJ:=E v5 (s (a (m 2 v6) v7) v4)
def dF:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def eD:=L (a v4 z1) v5
def O:=L z0 v7
def f9:=L (k 256) v6
def rc:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def jM:=E (m 4 (a (s v3 v4) v5)) (m 2 (k 256))
def rd:=L v4 (k 255)
def re:=L (a (k 255) z1) v4
def fa:=L (a v4 z1) v7
def jN:=L (k 3) v7
def jP:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def z:=E v7 (s (a (m 2 v11) v16) v4)
def da:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def fb:=L (m (-3) (k 256)) v15
def hn:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def e6:=L (m (-2) (k 256)) v15
def de:=L (k 2) v10
def dZ:=L (k 3) v16
def gB:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 256))
def jQ:=L v4 (k 179)
def rf:=L v4 (k 178)
def ee:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def fY:=L (a z0 z1) v0
def rg:=L (a (k 178) z1) v4
def eN:=L (m 0 (k 256)) v15
def rh:=L v7 (k 333)
def rj:=L (a (k 333) z1) v5
def jR:=L (a (k 179) z1) v4
def gC:=L v16 z1
def fZ:=L (k 2) v16
def hp:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def rk:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def rl:=E v2 (s (a (m 2 v3) v4) v1)
def jS:=E v4 z1
def jT:=L (k 256) v3
def jU:=L (k 4) (s (m 2 v0) v2)
def rm:=L v1 (k 180)
def rn:=L (a (k 180) z1) v4
def dT:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def bg:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def bF:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def eE:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def ek:=L (a v0 v1) z1
def g0:=L (k 256) v4
def rq:=L (s v2 v3) (m 2 (k 84))
def eF:=L v3 z1
def dC:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def d6:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hr:=L (s v10 (m 2 v5)) (m 4 (k 215))
def jV:=L v7 (k 341)
def gD:=E v4 (s (a (m 2 v5) v6) v2)
def hs:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def rr:=L (a (k 341) z1) v4
def g1:=L (a v0 v1) v3
def jW:=L (s v2 v3) (m 2 (k 85))
def ht:=L v3 z0
def eG:=L (m 2 (a (k 85) z1)) (s v4 v6)
def rs:=L (a (k 853) z1) v1
def rt:=L (s v1 (m 2 v0)) (m 4 (k 213))
def gE:=L (a (k 341) z1) v7
def ru:=L (m 4 (a (k 213) z1)) (s v10 (m 2 v5))
def d7:=L v6 z0
def hu:=L (a z0 z1) v6
def el:=L v1 z0
def eP:=L (a z0 z1) v1
def g2:=L (m 2 (a (k 84) z1)) (s v4 v6)
def rv:=L (m 2 (a (k 84) z1)) (s v2 v3)
def hv:=L v2 (k 170)
def g3:=L (a (k 170) z1) v4
def hw:=L (m 4 (a (k 215) z1)) (s v10 (m 2 v5))
def rw:=L v16 z0
def fd:=L (a z0 z1) v16
def hx:=L (s v10 (m 2 v5)) (m 4 (k 216))
def hy:=E v6 (s (a (m 2 v9) v10) v3)
def hz:=E v9 (k 256)
def rx:=L (a z0 z1) v5
def ry:=L (m 2 (a (k 84) z1)) (s v3 v5)
def jX:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v6))
def hA:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def rz:=L (s v8 (m 2 v4)) (m 4 (k 216))
def rA:=L v10 z1
def rB:=L v7 (k 795)
def rC:=L (a z1 z1) v0
def hB:=L (s v0 v1) (m 2 z0)
def hC:=L v0 (a z1 (s v0 v1))
def gF:=E v5 (s (a (m 2 v6) v7) v3)
def hD:=E v6 (k 256)
def gG:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def jY:=L (a v0 v1) v4
def hE:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v5))
def rD:=L v2 (k 276)
def eH:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 256))
def fA:=L (a (k 276) z1) v3
def hF:=L v9 (k 795)
def jZ:=L (m 4 (a (k 216) z1)) (s v10 (m 2 v5))
def rE:=L (s v10 (m 2 v5)) (m 4 (k 217))
def rF:=L (m 4 (a (k 217) z1)) (s v1 (m 2 v0))
def rG:=L v1 (k 871)
def rH:=L (a (k 871) z1) v10
def l0:=L (a (k 795) z1) v9
def l1:=L (k 3) v5
def l2:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def l3:=L (a v0 v1) v5
def rJ:=L z1 v4
def l4:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def rK:=L (s v8 (m 2 v4)) (m 4 (k 213))
def hG:=L v2 (k 277)
def rL:=L v7 (k 817)
def gH:=L (a (k 277) z1) v3
def eQ:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hH:=L (s v10 (m 2 v5)) (m 4 (k 213))
def rM:=L v9 (k 817)
def rN:=L v3 (k 277)
def rP:=L (m 2 (a (k 85) z1)) (s v3 v4)
def rQ:=L v7 (k 3)
def rR:=L (a (k 3) z1) v0
def rS:=L (s v0 v1) (m 2 z1)
def rT:=L (a (k 3) z1) v5
def rU:=L (m 2 (a (k 85) z1)) (s v2 v3)
def rV:=L v2 (k 172)
def rW:=L (a (k 172) z1) v4
def l5:=E v2 (s (a (m 2 v3) v4) v0)
def l6:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def rX:=L (m 2 (a (k 84) z1)) (s v0 v1)
def rY:=L v0 (k 170)
def eS:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def ef:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def rZ:=L v9 (k 2078)
def eJ:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def t0:=L (a (k 2078) z1) v9
def l7:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def fg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def t1:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def l8:=L v2 z1
def t2:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def l9:=E v1 z1
def la:=E v5 z1
def t3:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def lb:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def eT:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def eU:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def lc:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def gJ:=E v11 (m 2 (k 256))
def dK:=E v8 v11
def t4:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def t5:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def t6:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def fh:=E v11 (m 3 (k 256))
def d2:=L (m 2 v11) (m 3 v8)
def t7:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def t8:=E v4 (m 3 (k 256))
def t9:=L (s v2 v3) (m 2 (k 255))
def ta:=L (m 2 (a (k 255) z1)) (s v4 v6)
def ld:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 256))
def tb:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def hK:=L (m 4 (k 256)) v8
def bc:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1566444763 (s v0 v1)) (m 1231609945 v1)) (m (-1696843493) v2)) (m 363079448 v3)) (m 1029570447 (s v4 v5))) (m (-1392633895) v6)) (m (-115391810) (s v7 v5))) (m 248892663 v8)) (m 28255695 v9)) (m 41628075 v10)) (m 100 v11)) (m 54046862 v12)) (m 21477819 v13)) (m 14423976 v14)) z0
def tc:=L (k 256) (m 4 (a (s v3 v4) v6))
def bB:=L (k 256) (m 4 (a (s v3 v4) v7))
def B:=L (m (-9) (m 4 (a (s v3 v4) v7))) v14
def td:=L (s v10 (m 2 v5)) (m 4 (k 130))
def te:=L v3 (k 63)
def tf:=L (a (k 63) z1) v3
def e0:=L z0 v15
def tg:=L (m 4 (a (k 130) z1)) (s v10 (m 2 v5))
def hL:=L v15 (m 2 v4)
def gK:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def g4:=L (a (a v4 v0) v1) z1
def g5:=L z0 (a (a v2 v5) v0)
def th:=L (m 4 (a (s v2 v3) v5)) (k (-256))
def tj:=L (s v3 v4) (m 2 (k 31))
def bz:=L (m 11 (m 4 (a (s v3 v4) v7))) v14
def gL:=L (m 4 (a (s v3 v4) v7)) (m 256 (k (-2)))
def g6:=L (m 2 (a (k 31) z1)) (s v4 v6)
def g7:=L (m 256 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def hM:=L (k 4) (s (m 2 v3) v7)
def fj:=L (m 4 (a (s v3 v4) v7)) (k (-256))
def g8:=L v2 (a v3 v7)
def dL:=L v7 (k (-1))
def tk:=L (k 2) v1
def tl:=L (s v1 (m 2 v0)) (m 4 z0)
def dV:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def hN:=L (n v0) v3
def em:=L z1 v5
def ex:=L (k 3) v15
def gM:=L v10 (k 10)
def tm:=L (a (k 10) z1) v1
def tn:=L (s v1 (m 2 v0)) (m 4 (k 2))
def lf:=L v0 z1
def lg:=L (m 4 (a (k 2) z1)) (s v10 (m 2 v5))
def g9:=L (s v10 (m 2 v5)) (m 4 (k 3))
def tp:=L z1 v0
def tq:=L (m 4 (a (k 3) z1)) (s v1 (m 2 v0))
def tr:=L v1 (k 15)
def ts:=L (a (k 15) z1) v1
def tt:=L (s v1 (m 2 v0)) (m 4 (k 3))
def gN:=L (m 4 (a (k 3) z1)) (s v10 (m 2 v5))
def en:=L (a v16 (m 2 v11)) (a v3 (m 2 v7))
def fB:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 256))) v15
def bD:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1566444763 (s v0 v1)) (m 1231609945 v1)) (m (-1696843493) v2)) (m 363079448 v3)) (m 1029570447 (s v4 v5))) (m (-1392633895) v6)) (m (-115391810) (s v7 v5))) (m 248892663 v8)) (m 2245028980 v6)) (m 28255695 v9)) (m 41628075 v10)) (m (-713334192) v11)) (m 100 v12)) (m 54046862 v13)) (m 21477819 v14)) (m 14423976 v15)) z0
def fC:=L (s (a (m 2 v11) v4) v0) (a (m 2 v3) (m 2 v7))
def hP:=L z0 (m 4 (a (s v3 v4) v7))
def lh:=L (m (-15) (k 256)) v15
def lj:=L (m (-10) (k 256)) v15
def tu:=L (m 30 (k 256)) v15
def tv:=L (a (m (-6) (k 256)) (m 5 v17)) v15
def gP:=L (a (m (-6) (k 256)) (m 5 v16)) v15
def tw:=L v16 (s (m 4 v11) (k 256))
def tx:=E v0 (k 256)
def ty:=L (m 2 (k 256)) v0
def ey:=L (m 4 v11) v13
def eV:=L (m 4 v11) v16
def tz:=L (m (-13) (k 256)) v15
def tA:=L v3 (k 165)
def tB:=L (a (k 165) z1) v3
def tC:=L (s v4 v6) (m 2 (k 89))
def lk:=L (m 2 (a (k 89) z1)) (s v4 v6)
def e1:=L (m (-12) (k 256)) v15
def tD:=L (s v10 (m 2 v5)) (m 4 (k 87))
def ga:=L (s v4 v6) (m 2 (k 85))
def tE:=L (m 4 (a (k 87) z1)) (s v10 (m 2 v5))
def tF:=L (s v10 (m 2 v5)) (m 4 (k 88))
def tG:=L (m 4 (a (k 88) z1)) (s v10 (m 2 v5))
def tH:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def tJ:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 256))
def tK:=L v2 (k 213)
def tL:=L v7 (k 304)
def tM:=L v8 (k 340)
def gQ:=L (a (k 213) z1) v3
def tN:=L v10 (k 340)
def ll:=L v9 (k 304)
def hQ:=L v3 (k 213)
def tP:=L (a (k 304) z1) v9
def tQ:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def tR:=L (k 256) v5
def fD:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def tS:=L (m (-9) (k 256)) v15
def tT:=L (m 4 (k 256)) v11
def bJ:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1731242079 (s v0 v1)) (m 1176648334 v1)) (m (-1644847786) v2)) (m 389837557 v3)) (m 960025521 (s v4 v5))) (m (-1349847078) v6)) (m (-337864643) (s v7 v5))) (m 88595797 v8)) (m 27477753 v9)) (m 41094374 v10)) (m 3345678127 v11)) (m 19233006 v12)) (m 36643033 v13)) (m 46410039 v14)) z0
def dM:=L (k 512) v11
def fE:=L (m 0 (k 512)) v14
def tU:=E (m 4 (a (s v3 v4) v6)) (k 512)
def bY:=E (m 4 (a (s v3 v4) v7)) (k 512)
def bh:=L (k (-512)) v12
def bm:=L (m (-2) (k 512)) v13
def bZ:=L (m (-3) (k 512)) v14
def tV:=L (m 2 (k 512)) (m 4 (a (s v3 v4) v6))
def e3:=L (m (-6) (k 512)) v14
def lm:=L (m 2 (k 512)) (m 4 (a (s v3 v4) v7))
def ln:=E (m 4 (a (s v3 v4) v7)) (k (-512))
def dh:=L (k (-512)) v13
def bV:=L (m (-2) (k 512)) v14
def tW:=L (a (m (-6) (k 512)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def tX:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 512))
def lp:=L (a (m (-6) (k 512)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def f3:=L (s v11 (k 512)) v8
def bd:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1731242079 (s v0 v1)) (m 1176648334 v1)) (m (-1644847786) v2)) (m 389837557 v3)) (m 960025521 (s v4 v5))) (m (-1349847078) v6)) (m (-337864643) (s v7 v5))) (m 88595797 v8)) (m 5000 v6)) (m 27477753 v9)) (m 41094374 v10)) (m (-465315356) v11)) (m 3345678127 v12)) (m 19233006 v13)) (m 36643033 v14)) (m 46410039 v15)) z0
def fF:=L (a (k 512) v6) v4
def dr:=L (m (-6) (k 512)) v15
def tY:=L (m 4 (a (s v3 v4) v7)) (k 512)
def ez:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 512))
def dt:=E v11 (k 512)
def tZ:=L v3 (k 256)
def w0:=L (a (k 256) z1) v3
def w1:=L (a (m 2 v3) v4) (a v2 v0)
def w2:=L (k 3) v4
def hR:=L (k 512) v3
def lq:=L (s v0 v1) (m 2 (k 256))
def gb:=L v1 z1
def w3:=L v2 v0
def lr:=L (m 2 (a (k 256) z1)) (s v4 v6)
def gc:=E v11 (m 2 (k 512))
def dN:=E v11 (m 3 (k 512))
def ls:=L (m 4 (k 512)) v11
def hS:=L (m 4 (k 512)) v8
def w4:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 512))
def w5:=L (a (m 2 v3) v4) (a v2 v1)
def w6:=L v1 (k 513)
def w7:=L (a (k 513) z1) v0
def w8:=L (m 3 (k 512)) (m 4 (a (s v3 v4) v7))
def dG:=L (k (-512)) v14
def lu:=L (m (-4) (k 512)) v15
def lv:=L v17 (k 512)
def lw:=L v16 (k 512)
def lx:=L (m 1 (k 512)) v15
def gR:=L (m 2 (k 512)) v13
def ly:=L v17 (m 2 (k 512))
def lz:=L v16 (m 2 (k 512))
def lA:=L (k 512) v14
def fk:=L (m 6 (k 512)) v15
def lB:=L v17 (m 3 (k 512))
def lC:=L v16 (m 3 (k 512))
def fG:=L (m 3 (k 512)) v14
def gd:=L (m 4 (k 512)) v13
def hT:=L (a z0 z1) v4
def wb:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v4)
def lD:=L (a z0 z1) v3
def f4:=L (a z0 z1) v7
def hU:=L (m 2 (a z0 z1)) (s v4 v6)
def wc:=L (a (m (-2) (k 512)) (m 2 v17)) v15
def lE:=L (m 2 (k 512)) v11
def wd:=L (s v17 (k 512)) v13
def we:=L (s v17 (m 2 (k 512))) v14
def wf:=L (a (m (-2) (k 512)) (m 2 v16)) v15
def wg:=L (s v16 (k 512)) v13
def wh:=L (s v16 (m 2 (k 512))) v14
def wj:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 512))
def fH:=L (k 512) v6
def wk:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 512))
def lF:=E (m 4 (a (s v3 v4) v5)) (m 2 (k 512))
def wl:=L v4 (k 511)
def wm:=L (a (k 511) z1) v0
def wn:=L (s v0 v1) (m 2 (k 255))
def wp:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 512))
def hV:=L (a v0 v2) v5
def wq:=L (a v4 z1) v6
def wr:=L (m 2 (a (k 255) z1)) (s v4 v5)
def ws:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 512))
def wt:=L (m (-3) (k 512)) v15
def hW:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 512))
def dp:=L (m (-2) (k 512)) v15
def wu:=L (s v4 v6) (m 2 (k 204))
def wv:=L (m 2 (a (k 204) z1)) (s v4 v6)
def lG:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 512))
def hX:=E v6 (s (a (m 2 v7) v8) v4)
def lH:=L (k 512) v7
def lJ:=L (s v4 v5) (m 2 (k 178))
def lK:=L (m 2 (a (k 178) z1)) (s v4 v5)
def lL:=L v4 (k 358)
def hY:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 512))
def lM:=L (a (k 358) z1) v4
def gS:=L (m 0 (k 512)) v15
def ww:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 512))
def fm:=L (m 7 (k 512)) (m 4 (a (s v3 v4) v7))
def wx:=L (s v10 (m 2 v5)) (m 4 (k 430))
def wy:=L (m 4 (a (k 430) z1)) (s v10 (m 2 v5))
def wz:=L v9 (k 4213)
def wA:=L (a (k 4213) z1) v9
def wB:=L (m 8 (k 512)) (m 4 (a (s v3 v4) v7))
def wC:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 512))
def wD:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 512))
def wE:=L (m 11 (k 512)) (m 4 (a (s v3 v4) v7))
def wF:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 512))
def lN:=E v4 (m 3 (k 512))
def wG:=L (s v2 v3) (m 2 (k 511))
def eg:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 512))
def gT:=L (m 2 (a (k 511) z1)) (s v4 v6)
def lP:=L v4 (k 1024)
def hZ:=L (a (k 1024) z1) v4
def wH:=L (s v16 v17) (m 2 z0)
def wJ:=L v16 (a z1 (s v16 v17))
def lQ:=L (m 2 (a z0 z1)) (s v16 v17)
def lR:=L (s v16 v17) v16
def j0:=L v3 (k 1024)
def j1:=L (a (k 1024) z1) v3
def wK:=E (m 4 (a (s v3 v4) v6)) (m 16 (k 512))
def wL:=E v7 (m 3 (k 512))
def wM:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def wN:=L (m 2 (a (k 511) z1)) (s v4 v5)
def wP:=L v8 z1
def wQ:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def wR:=E (m 4 (a (s v3 v4) v5)) (m 16 (k 512))
def wS:=E v6 (m 3 (k 512))
def wT:=L (k 2) v7
def lS:=L (s v2 v3) (m 2 (k 512))
def lT:=L (m 2 (a (k 512) z1)) (s v4 v6)
def wU:=E v5 (m 3 (k 512))
def wV:=E v6 z1
def wW:=L (m 17 (k 512)) (m 4 (a (s v3 v4) v7))
def b6:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1046053521 (s v0 v1)) (m 344636632 v1)) (m (-428701581) v2)) (m 204871876 v3)) (m 499203123 (s v4 v5))) (m (-704058999) v6)) (m (-184621741) (s v7 v5))) (m 46488901 v8)) (m 15729169 v9)) (m 28317604 v10)) (m 54667214 v11)) (m 9874632 v12)) (m 8961198 v13)) (m 27725067 v14)) z0
def lU:=L v4 z0
def dD:=L (a (s v15 (m 2 v7)) z1) v3
def bS:=L (k 64) v11
def j2:=L (m 0 (k 64)) v14
def bH:=E (m 4 (a (s v3 v4) v7)) (k 64)
def lV:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def D:=L (k (-64)) v12
def F:=L (m (-2) (k 64)) v13
def bK:=L (m (-3) (k 64)) v14
def wX:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v6))
def fp:=L (m (-6) (k 64)) v14
def fq:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def lW:=E (m 4 (a (s v3 v4) v7)) (k (-64))
def bR:=L (k (-64)) v13
def bx:=L (m (-2) (k 64)) v14
def wY:=L (m 4 (a (s v2 v3) v5)) (m (-2) (k 64))
def lX:=L (s v3 v4) (m 2 (k 15))
def e7:=L (a (m (-6) (k 64)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def wZ:=L (m 4 (a (s v3 v4) v7)) (m 64 (k (-3)))
def ep:=L (m 2 (a (k 15) z1)) (s v4 v6)
def lY:=L (m 64 (a (k (-3)) z1)) (m 4 (a (s v3 v4) v7))
def eA:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 64))
def lZ:=L (s v15 v16) (m 2 z0)
def q0:=L v15 (a z1 (s v15 v16))
def x0:=E v0 z1
def x1:=L (m 2 (a z0 z1)) (s v0 v1)
def x2:=L (s v0 v1) v0
def q1:=L (a (m (-6) (k 64)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def du:=L (s v11 (k 64)) v8
def bT:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1046053521 (s v0 v1)) (m 344636632 v1)) (m (-428701581) v2)) (m 204871876 v3)) (m 499203123 (s v4 v5))) (m (-704058999) v6)) (m (-184621741) (s v7 v5))) (m 46488901 v8)) (m 531315192 v6)) (m 15729169 v9)) (m 28317604 v10)) (m (-232726524) v11)) (m 54667214 v12)) (m 9874632 v13)) (m 8961198 v14)) (m 27725067 v15)) z0
def dQ:=L (m (-6) (k 64)) v15
def q2:=L (m 4 (a (s v3 v4) v7)) (k 64)
def gU:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def j3:=L (a (k 64) v6) v4
def x3:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def eW:=L (k (-64)) v14
def q3:=L (m (-4) (k 64)) v15
def q4:=L v17 (k 64)
def q5:=L v16 (k 64)
def q6:=L (m 1 (k 64)) v15
def f5:=L (m 2 (k 64)) v13
def q7:=L v17 (m 2 (k 64))
def q8:=L v16 (m 2 (k 64))
def gV:=L (k 64) v14
def gf:=L (m 6 (k 64)) v15
def q9:=L v17 (m 3 (k 64))
def qa:=L v16 (m 3 (k 64))
def dl:=E v11 (k 64)
def qb:=L (m 3 (k 64)) v14
def qc:=L (m 4 (k 64)) v13
def x4:=L (a (m (-2) (k 64)) (m 2 v17)) v15
def gg:=L (m 2 (k 64)) v11
def qd:=L (s v17 (k 64)) v13
def qe:=L (s v17 (m 2 (k 64))) v14
def x5:=L (a (m (-2) (k 64)) (m 2 v16)) v15
def qf:=L (s v16 (k 64)) v13
def gh:=L (s v16 (m 2 (k 64))) v14
def x6:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def j4:=L (k 64) v6
def x7:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def gj:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def j5:=L (m (-3) (k 64)) v15
def qg:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def er:=L (m (-2) (k 64)) v15
def x8:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def x9:=L v4 (k 44)
def gW:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def qh:=L (a (k 44) z1) v4
def gX:=L (m 0 (k 64)) v15
def eL:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def gk:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def xa:=L (k 64) v4
def xb:=L (s v2 v3) (m 2 (k 20))
def xc:=L (m 2 (a (k 20) z1)) (s v4 v6)
def xd:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 18 v10)) (m 10 v5)) v9
def gl:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def gY:=E v11 (m 2 (k 64))
def xe:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 64))
def xf:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 64))
def xg:=L (m 11 (k 64)) (m 4 (a (s v3 v4) v7))
def fJ:=E v11 (m 3 (k 64))
def xh:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 64))
def xj:=E v4 (m 3 (k 64))
def xk:=L (s v2 v3) (m 2 (k 63))
def fK:=L (m 2 (a (k 63) z1)) (s v4 v6)
def xl:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 64))
def xm:=L (m 17 (k 64)) (m 4 (a (s v3 v4) v7))
def j6:=L (m 4 (k 64)) v8
def b4:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1640108357 (s v0 v1)) (m 1207042374 v1)) (m (-1740671180) v2)) (m 389589183 v3)) (m 983935214 (s v4 v5))) (m (-1373508397) v6)) (m (-121789568) (s v7 v5))) (m 266501138 v8)) (m 27907958 v9)) (m 80638273 v10)) (m 100 v11)) (m 48419587 v12)) (m 15050780 v13)) (m 15223696 v14)) z0
def bp:=L (k 64) (m 4 (a (s v3 v4) v7))
def xn:=L (m 4 (a (s v2 v3) v5)) (k (-64))
def xp:=L (s v3 v4) (m 2 (k 7))
def j7:=L (m 4 (a (s v3 v4) v7)) (m 64 (k (-2)))
def gm:=L (m 2 (a (k 7) z1)) (s v4 v6)
def gn:=L (m 64 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def xq:=L v4 (k 16)
def xr:=L (a (k 16) z1) v4
def e9:=L (m 4 (a (s v3 v4) v7)) (k (-64))
def qj:=L (a (k 10) z1) v10
def fL:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v15
def bP:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1640108357 (s v0 v1)) (m 1207042374 v1)) (m (-1740671180) v2)) (m 389589183 v3)) (m 983935214 (s v4 v5))) (m (-1373508397) v6)) (m (-121789568) (s v7 v5))) (m 266501138 v8)) (m 1379376942 v6)) (m 27907958 v9)) (m 80638273 v10)) (m (-695535570) v11)) (m 100 v12)) (m 48419587 v13)) (m 15050780 v14)) (m 15223696 v15)) z0
def qk:=L (m (-15) (k 64)) v15
def ql:=L (m (-10) (k 64)) v15
def xs:=L (m 30 (k 64)) v15
def xt:=L (a (m (-6) (k 64)) (m 5 v17)) v15
def gZ:=L (a (m (-6) (k 64)) (m 5 v16)) v15
def xu:=L v16 (s (m 4 v11) (k 64))
def xv:=E v0 (k 64)
def xw:=L (m 2 (k 64)) v0
def h0:=L (m (-13) (k 64)) v15
def xx:=L v4 (k 57)
def xy:=L (a (k 57) z1) v4
def xz:=L (s v4 v6) (m 2 (k 22))
def xA:=L (m 2 (a (k 22) z1)) (s v4 v6)
def eX:=L (m (-12) (k 64)) v15
def xB:=L (k 64) v3
def xC:=L (m 2 (a (k 20) z1)) (s v0 v1)
def xD:=L v0 (k 42)
def qm:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def xE:=E v5 (s (a (m 2 v7) v8) v3)
def xF:=E v7 (k 64)
def xG:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def xH:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def xJ:=L (s v3 v4) (m 2 (k 21))
def xK:=L v4 z1
def xL:=L v6 (k 158)
def xM:=L (a (k 158) z1) v9
def qn:=L (a (k 42) z1) v4
def j8:=L (s v4 v6) (m 2 (k 21))
def xN:=L v3 (k 53)
def qp:=L (a (k 53) z1) v3
def xP:=L v9 (k 185)
def qq:=L (m 2 (a (k 21) z1)) (s v4 v6)
def qr:=L (a (k 185) z1) v9
def xQ:=E v6 (k 64)
def xR:=L v2 (k 53)
def xS:=L (m (-9) (k 64)) v15
def xT:=L (m 4 (k 64)) v11
def xU:=L (s v10 (m 2 v5)) (m 4 z0)
def bb:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 713353792 (s v0 v1)) (m 3000 v1)) (m (-556301200) v2)) (m 107701964 v3)) (m 328951469 (s v4 v5))) (m (-436637433) v6)) (m (-33520483) (s v7 v5))) (m 70989115 v8)) (m 10863650 v9)) (m 27375668 v10)) (m 64197625 v11)) (m 18414465 v12)) (m 8865367 v13)) (m 4190061 v14)) z0
def qs:=L v3 (k (-1))
def qt:=L (a (k (-1)) z1) v3
def bq:=L (k (-128)) v12
def bX:=L (k 128) (m 4 (a (s v3 v4) v7))
def br:=L (m (-2) (k 128)) v13
def xV:=L (k 128) (m 4 (a (s v3 v4) v6))
def xW:=L (m 4 (a (s v2 v3) v5)) (k (-128))
def qu:=L (m 4 (a (s v3 v4) v7)) (m 128 (k (-2)))
def gp:=L (m 128 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def xX:=L v4 (k 32)
def j9:=L (a (k 32) z1) v4
def es:=L (m 4 (a (s v3 v4) v7)) (k (-128))
def xY:=L (a (k 15) z1) v10
def dw:=L (k (-128)) v13
def dx:=L (k 128) v11
def dE:=L (m (-2) (k 128)) v14
def fM:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 128))) v15
def eM:=L (s v11 (k 128)) v8
def bL:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 713353792 (s v0 v1)) (m 3000 v1)) (m (-556301200) v2)) (m 107701964 v3)) (m 328951469 (s v4 v5))) (m (-436637433) v6)) (m (-33520483) (s v7 v5))) (m 70989115 v8)) (m 357939577 v6)) (m 10863650 v9)) (m 27375668 v10)) (m (-225950254) v11)) (m 64197625 v12)) (m 18414465 v13)) (m 8865367 v14)) (m 4190061 v15)) z0
def xZ:=L (a (k 128) v6) v4
def qv:=L (m (-15) (k 128)) v15
def ja:=L (k (-128)) v14
def qw:=L (m (-10) (k 128)) v15
def y0:=L v17 (k 128)
def y1:=L v16 (k 128)
def jb:=L (m (-2) (k 128)) v15
def h2:=L (m 2 (k 128)) v13
def y2:=L v17 (m 2 (k 128))
def y3:=L v16 (m 2 (k 128))
def qx:=L (k 128) v14
def qy:=L (m 6 (k 128)) v15
def y4:=L v17 (m 3 (k 128))
def y5:=L v16 (m 3 (k 128))
def et:=E v11 (k 128)
def jc:=L (m 3 (k 128)) v14
def jd:=L (m 30 (k 128)) v15
def je:=L (m 4 (k 128)) v13
def qz:=L (a (m (-6) (k 128)) (m 5 v17)) v15
def jf:=L (m 2 (k 128)) v11
def y6:=L (s v17 (k 128)) v13
def qA:=L (s v17 (m 2 (k 128))) v14
def gq:=L (a (m (-6) (k 128)) (m 5 v16)) v15
def y7:=L (s v16 (k 128)) v13
def gr:=L (s v16 (m 2 (k 128))) v14
def y8:=L v16 (s (m 4 v11) (k 128))
def y9:=E v0 (k 128)
def ya:=L (m 2 (k 128)) v0
def h3:=E v11 (m 3 (k 128))
def yb:=L (m 4 v11) v17
def qB:=L (m 4 (k 128)) v8
def yc:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 128))
def qC:=L (k 128) v6
def yd:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def ye:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 128))
def yf:=L (m 0 (k 128)) v15
def yg:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 128))
def yh:=L (m (-13) (k 128)) v15
def yj:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 128))
def fs:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 128))
def ft:=L (m (-3) (k 128)) v15
def yk:=L v4 (k 89)
def yl:=L (a (k 89) z1) v0
def ym:=L (s v0 v1) (m 2 (k 44))
def qD:=L (a (k 89) z1) v4
def qE:=L (m 2 (a (k 44) z1)) (s v4 v6)
def gs:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 128))
def gu:=L (m (-12) (k 128)) v15
def yn:=L v9 (k 373)
def yp:=L (a (k 373) z1) v9
def yq:=L (m (-9) (k 128)) v15
def yr:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v7))
def ys:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v7))
def yt:=E v11 (m 2 (k 128))
def jg:=L (m (-6) (k 128)) v15
def yu:=L (m 4 (k 128)) v11
def qF:=E (a (s v3 v4) v14) z0
def h4:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v14)
def d5:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def be:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1575128074 (s v0 v1)) (m 1228713971 v1)) (m (-1694103795) v2)) (m 490793641 v3)) (m 899601780 (s v4 v5))) (m (-1390379421) v6)) (m 393908558 v7)) (m 28214704 v8)) (m 42004858 v9)) (m 197970351 v10)) (m 55032830 v11)) (m 37058930 v12)) (m 32995042 v13)) z0
def dR:=L (k 512) v10
def h5:=L (m (-6) (k 512)) v13
def d9:=E (m 4 (a (s v3 v4) v14)) (k 512)
def h6:=L (a (a (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)) v15) v6) v8
def bj:=L (k (-512)) v11
def bv:=L (m (-2) (k 512)) v12
def bs:=L (m (-4) (k 512)) v13
def qG:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def jh:=L (s (m 2 v14) (m 2 v0)) v15
def yv:=L (s v9 (m 2 v5)) (m 4 (k 258))
def eC:=L v14 (a v4 v0)
def yw:=L (m 4 (a (k 258) z1)) (s v9 (m 2 v5))
def ds:=E (m 4 (a (s v3 v4) v15)) (k 512)
def yx:=L (a v2 (m 3 v5)) v14
def dy:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def yz:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def qH:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def h8:=L v15 (a v4 v0)
def dz:=L v14 (a (a (m 2 v4) v0) z1)
def yA:=L v3 (s v14 (m 2 v15))
def yB:=L (a (s v1 (m 2 v2)) z1) v0
def yC:=L v0 (s v1 (m 2 v2))
def jj:=L (a v4 (m 2 v14)) (m 2 v15)
def bk:=L (m 2 v5) v9
def yD:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def bG:=L v9 z0
def jk:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fv:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v15))))
def eY:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def h9:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gv:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jl:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fw:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def ha:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v15))))
def jm:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v14))))
def jn:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def jp:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def jq:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def yE:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v8)
def fx:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def yF:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v14))))
def eZ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def qL:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def yG:=L (m 2 (k 512)) (m 4 (a (s v3 v4) v14))
def yH:=E (m 4 (a (s v2 v3) v5)) (k (-512))
def yJ:=L (s v3 v4) (m 2 (k 63))
def fQ:=E (m 4 (a (s v3 v4) v14)) (k (-512))
def yK:=L (k 4) (s (m 2 v3) v14)
def yL:=L v14 (k (-1))
def yM:=L v2 (a v3 v14)
def qN:=L (k 2) v9
def yN:=L v9 (k 10)
def yP:=L (m 4 (a (k 2) z1)) (s v9 (m 2 v5))
def qP:=L z0 (a (a v3 v14) v0)
def yQ:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v14)))) v13
def yR:=L (m 4 (a (s v3 v4) v14)) (m (-2) (k 512))
def yS:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v15)))) v14
def qQ:=L (s (m 2 v10) v0) v4
def f0:=L (s v10 (k 512)) v7
def bQ:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1575128074 (s v0 v1)) (m 1228713971 v1)) (m (-1694103795) v2)) (m 490793641 v3)) (m 899601780 (s v4 v5))) (m (-1390379421) v6)) (m 393908558 v7)) (m 5000 v6)) (m 28214704 v8)) (m 42004858 v9)) (m (-826227739) v10)) (m 197970351 v11)) (m 55032830 v12)) (m 37058930 v13)) (m 32995042 v14)) z0
def yT:=L (a (m (-6) (k 512)) (m 0 (m 4 (a (s v3 v4) v16)))) v14
def qR:=L (a (m 2 v10) v15) (a v16 v4)
def fR:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v16)
def yU:=L (m 4 (a (s v3 v4) v16)) z0
def dS:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v15)
def yV:=L z0 (m 4 (a (s v3 v4) v15))
def yW:=L (m 4 (a (s v3 v4) v16)) (k 512)
def qS:=E (m 4 (a (s v3 v4) v15)) (m 2 (k 512))
def qT:=L v10 v4
def jr:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v16) v6) v8
def yX:=L (m 3 (k 512)) (m 4 (a (s v3 v4) v15))
def yY:=L v15 v4
def hb:=E v3 (s v4 v16)
def hc:=L (m 4 (s (s (a v15 (m 2 v10)) v16) v4)) v17
def ea:=E v3 (s v4 v15)
def hd:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def he:=L (m 2 (k 512)) v12
def qU:=L (k 512) v13
def qV:=L (m 7 (k 512)) v14
def eb:=E v10 (k 512)
def hf:=L (m 15 (k 512)) v14
def hg:=L (m 3 (k 512)) v13
def hh:=L (m 4 (k 512)) v12
def qW:=L v15 z0
def qX:=L (a z0 z1) v15
def qY:=L (m 3 v15) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def yZ:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def B0:=L (a (m (-4) (k 512)) (m 2 v17)) v14
def js:=L (m 2 (k 512)) v10
def B1:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def B2:=L (s v17 (k 512)) v12
def B3:=L (s v17 (m 2 (k 512))) v13
def fy:=L (a (m (-4) (k 512)) (m 2 v16)) v14
def B4:=L (s v16 (k 512)) v12
def fz:=L (s v16 (m 2 (k 512))) v13
def B5:=L v16 (s (m 4 v10) (k 512))
def B6:=E v0 (k 512)
def B7:=L (m 2 (k 512)) v0
def qZ:=E v7 v10
def fS:=L (m 4 v10) v12
def fT:=L (m 4 v10) v16
def gw:=E v10 (m 3 (k 512))
def gx:=L (m 2 v10) (m 3 v7)
def B8:=L (k 3) v17
def Ba:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v17) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def r0:=L (m 4 (k 512)) v7
def Bb:=E (m 4 (a (s v3 v4) v7)) (m 0 (k 512))
def r1:=E v7 (s (a (m 2 v5) v6) v4)
def r2:=L (k 512) v5
def Bc:=E (m 4 (a (s v3 v4) v7)) (m 1 (k 512))
def f6:=E v15 (s (a (m 2 v10) v16) v4)
def Bd:=L (a v4 z1) v15
def hj:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def Be:=E (m 4 (a (s v3 v4) v15)) (m 3 (k 512))
def Bg:=E (m 4 (a (s v3 v4) v15)) (m 4 (k 512))
def r3:=E (m 4 (a (s v3 v4) v8)) (m 5 (k 512))
def r4:=E v8 (s (a (m 2 v6) v7) v4)
def r5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v8)
def jt:=E (m 4 (a (s v3 v4) v15)) (m 5 (k 512))
def Bh:=E (m 4 (a (s v0 v1) v4)) (m 5 (k 512))
def Bj:=E v4 (s (a (m 2 v3) v5) v1)
def Bk:=L (k 4) (s (m 2 v0) v4)
def Bl:=L (s v1 v2) (m 2 (k 179))
def Bm:=L (m 2 (a (k 179) z1)) (s v4 v6)
def hk:=E (m 4 (a (s v3 v4) v16)) (m 6 (k 512))
def f1:=E v16 (s (a (m 2 v10) v15) v4)
def f7:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def ju:=L (a (a (s (s (s (m 8 v3) (m 4 v16)) (k 34)) (m 31 v0)) v15) v6) v8
def Bn:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def Bp:=L (s v9 (m 2 v5)) (m 4 (k 174))
def r7:=E (m 4 (a (s v3 v4) v15)) (m 6 (k 512))
def Bq:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v16 v0)) v6)
def Br:=L (m 4 (a (k 174) z1)) (s v9 (m 2 v5))
def Bs:=L v15 (s (a (m 2 v4) v0) (m 4 v2))
def Bt:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def Bu:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v15) z1) v6) v16)
def Bv:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def Bw:=L v8 (k 1653)
def Bx:=L (a (k 1653) z1) v8
def By:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v16) z1) v6) v15)
def Bz:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v16) z1) v6) v15))) (m 2 v8)
def fU:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def BA:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def BB:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) z0
def BC:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def BD:=L (m 7 (k 512)) (m 4 (a (s v3 v4) v16))
def BE:=L (m 8 (k 512)) (m 4 (a (s v3 v4) v16))
def BF:=E v10 (m 2 (k 512))
def jv:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def jw:=L (m (-4) (k 512)) v14
def BG:=L (m 4 (k 512)) v10
@[reducible] def c0:List FQ.C:=[p [hJ,eR] [1,1],p [tx,ty] [1,1],p [xv,xw] [1,1],p [y9,ya] [1,1],p [B6,B7] [1,1]]
@[reducible] def c1:List FQ.C:=[p [rs,rt,eR] [1,1,2],p [rC,hB,hC] [1,1,1],p [r,rF,rG] [2,1,1],p [rR,rS,hC] [1,1,1],p [tk,tl,eR] [1,1,2],p [tm,tn,lf] [1,1,2],p [tp,tq,tr] [2,1,1],p [ts,tt,lf] [1,1,2],p [r,tH,el] [2,1,1],p [w7,lq,gb] [1,1,1],p [hJ,hB,gb] [1,1,1],p [wm,wn,gb] [1,1,1],p [hJ,hB,hC] [1,1,1],p [x0,x1,x2] [1,1,1],p [yl,ym,gb] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [w9,wa] [1,1],p [fY,t1,el,l8] [2,1,1,3],p [yB,yC] [1,1]]
@[reducible] def c3:List FQ.C:=[p [eP,t2,b,J,eF] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [l5,l6,l,jT,rX,rY] [-1,1,2,2,1,4],p [hT,wb,b2,d,eR,ht] [1,1,1,4,3,2],p [l5,l6,l,xB,xC,xD] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [l9,la,r,t3,eF,lb] [-3,1,1,1,2,1],p [g4,g5,b2,th,tj] [4,4,4,1,4],p [g4,g5,b2,wY,lX] [4,4,4,1,4],p [eE,ek,b2,U,xa,xb,eF] [1,3,3,3,4,6,5],p [xj,eE,ek,b2,U,xk,eF] [-4,1,3,3,3,6,5],p [g4,g5,b2,xn,xp] [4,4,4,1,4],p [g4,g5,b2,xW,lX] [4,4,4,1,4],p [yH,g4,g5,b2,yJ] [1,4,4,4,4]]
@[reducible] def c6:List FQ.C:=[p [gD,hs,rr,g1,b2,x,jW,ht] [2,1,2,3,3,1,4,6],p [gD,hs,g1,b2,wQ,q] [2,1,3,3,2,1]]
@[reducible] def c7:List FQ.C:=[p [rp,fc,ew,i,b2,d,U,fe,ff] [-1,1,2,43,2,51,1,1,4],p [fc,ew,i,b2,d,U,yy,fe,ff] [1,2,43,2,51,1,1,1,4],p [rb,dJ,dF,i,eD,b2,d,O,f9] [1,-1,2,6,5,2,14,1,2],p [rc,dJ,dF,i,eD,b2,d,O,f9] [1,-1,2,6,5,2,14,1,2],p [jM,dJ,dF,i,eD,b2,d,f9,jN] [1,-1,2,6,5,2,14,2,1],p [fc,ew,i,b2,d,U,tc,fe,ff] [1,2,43,2,51,1,1,1,4],p [tU,fc,ew,i,b2,d,U,fe,ff] [-1,1,2,43,2,51,1,1,4],p [fc,ew,i,b2,d,U,tV,fe,ff] [1,2,43,2,51,1,1,1,4],p [wj,dJ,dF,i,eD,b2,d,O,fH] [1,-1,2,6,5,2,14,1,2],p [wk,dJ,dF,i,eD,b2,d,O,fH] [1,-1,2,6,5,2,14,1,2],p [fc,ew,i,b2,d,U,wX,fe,ff] [1,2,43,2,51,1,1,1,4],p [x6,dJ,dF,i,eD,b2,d,O,j4] [1,-1,2,6,5,2,14,1,2],p [x7,dJ,dF,i,eD,b2,d,O,j4] [1,-1,2,6,5,2,14,1,2],p [x8,dJ,dF,i,b2,d,O,j4,x9] [1,-6,2,6,2,14,6,12,10],p [fc,ew,i,b2,d,U,xV,fe,ff] [1,2,43,2,51,1,1,1,4],p [yc,dJ,dF,i,eD,b2,d,O,qC] [1,-1,2,6,5,2,14,1,2],p [yd,dJ,dF,i,eD,b2,d,O,qC] [1,-1,2,6,5,2,14,1,2],p [Bb,r1,w,i,fa,b2,d,x,r2] [1,-1,2,6,5,2,14,1,2],p [Bc,r1,w,i,fa,b2,d,x,r2] [1,-1,2,6,5,2,14,1,2]]
@[reducible] def c8:List FQ.C:=[p [jM,dJ,dF,i,b2,d,O,f9,rd] [1,-6,2,6,2,14,6,12,10],p [gB,dJ,dF,b2,d,O,f9,eR,jQ] [1,-6,2,2,8,6,12,6,10],p [gB,dJ,dF,i,b2,d,O,f9,rf] [1,-6,2,6,2,14,6,12,10],p [gB,rj,dF,i,b2,d,jQ] [1,6,2,6,2,14,4],p [rk,rl,jS,jT,jU,rm] [1,-6,-6,12,2,10],p [eE,ek,b2,U,g0,rq,eF] [1,3,3,3,4,6,5],p [eE,g1,b2,U,g0,rv,hv] [1,3,3,3,4,2,8],p [hy,hz,eP,rx,l,ry,jX,hA,rz,b,rA,rB] [60,120,48,105,2,100,10,1,4,48,55,1],p [gF,hD,gG,ek,jY,b2,hE,rD] [12,8,4,8,4,12,3,12],p [eE,ek,b2,g0,l1,jW,eF] [1,3,3,4,3,6,5],p [hy,hz,l2,l3,b2,rJ,l4,jX,hA,rK,hG,rL] [316,584,92,292,292,16,80,139,8,32,236,8],p [gF,hD,gG,jY,b2,rP,hE,hG,rQ] [4,4,1,3,3,2,1,4,1],p [eE,rT,g1,b2,g0,rU,rV] [1,3,3,3,4,2,8],p [gF,hD,gG,l7,hE,eR,el,hG] [36,24,12,4,9,28,4,36],p [t8,eE,ek,b2,U,t9,eF] [-4,1,3,3,3,6,5],p [gB,dJ,dF,i,b2,d,O,f9,tA] [-1,-4,8,24,8,56,4,8,20],p [eE,ek,g1,b2,U,g0,hv] [1,2,1,3,3,4,6],p [tJ,hy,hz,l2,l3,b2,l,l4,hA,tK,tL,tM] [-139,316,584,92,292,292,80,80,8,236,8,32],p [gD,hs,ek,tQ,b2,x,tR,hv] [-1,1,3,1,3,5,6,9],p [w1,w2,hR,lq,gb,w3] [1,1,2,2,2,1],p [w4,jS,w5,jU,hR,w6] [1,-6,6,2,12,10],p [lF,dJ,dF,i,b2,d,O,fH,wl] [1,-6,2,6,2,14,6,12,10],p [wp,ew,i,hV,wq,b2,d,wr] [1,2,4,2,6,2,14,2],p [lF,dJ,dF,i,eD,b2,d,jN,fH] [1,-1,2,6,5,2,14,1,2]]
@[reducible] def c9:List FQ.C:=[p [lG,hX,ew,i,b2,d,c,lH,lJ,bf] [1,-6,2,6,2,14,6,12,10,10],p [lG,hX,ew,hV,b2,d,c,lH,lK,lL] [1,-6,2,6,2,14,6,12,6,16],p [lN,eE,ek,b2,U,wG,eF] [-4,1,3,3,3,6,5],p [wK,hX,wL,ew,b2,d,wM,wN,j0,wP] [-11,28,56,16,16,40,24,72,76,28],p [wR,dJ,wS,dF,b2,d,wT,eR,j0] [-1,-4,-8,8,8,32,4,24,20],p [lN,eE,ek,b2,l1,lS,eF] [-4,1,3,3,3,6,5],p [l9,gD,wU,wV,ek,lS,eF,lb] [-5,-1,-2,-1,1,3,3,1],p [qm,xE,xF,ek,xG,b2,xH,xJ,xK,xL] [-10,25,50,42,15,42,1,5,20,2],p [qm,gF,xQ,gG,l7,eR,el,xR] [-9,36,24,12,4,28,4,36],p [r3,r4,r5,i,b2,d,O,fH,lJ,bf] [1,-6,2,6,2,14,6,12,10,10],p [r3,r4,r5,hV,b2,d,O,fH,lK,lL] [1,-6,2,6,2,14,6,12,6,16],p [Bh,Bj,la,Bk,hR,Bl,l8] [1,-6,-6,2,12,10,10]]
@[reducible] def c10:List FQ.C:=[p [bj,bh,r,j,O,c,bs,fK,yP,b,J,d0,bf,q,be] [55032830,37058930,737920330,197970351,393908558,28214704,32995042,899601780,42004858,346414103,1694103795,490793641,324798423,490777641,1]]
@[reducible] def c11:List FQ.C:=[p [dq,A,w,r,j,e,f,K,bl,d,l,U,c,h,b,bN] [296905778,1543715436,733598770,2059278715,122269332,300,56617557,104059188,140369688,1090564153,1035975889,1241338317,277866402,82384161,944051921,3],p [dq,A,w,r,j,f,K,d,l,U,c,h,bM,hq,b,bN] [296905778,1543715436,733598770,2059278715,122269332,56617557,104059188,1090564153,1035975889,1241338317,277866402,82384161,300,140369688,944051921,3],p [qM,y,bw,b0,b9,dj,r,e,c,h,b7,eu,g,b,d0,bN] [2876597103,6174861744,2918748700,226470228,416236752,7384370220,4093211304,1200,1111465608,329536644,561478752,5315718376,489077328,6710602764,3487466864,12],p [qM,y,bw,b0,dj,r,c,h,bM,b1,hq,eu,g,b,d0,bN] [2876597103,6174861744,2918748700,226470228,7384370220,4093211304,1111465608,329536644,1200,416236752,561478752,5315718376,489077328,6710602764,3487466864,12],p [y,B9,bw,b0,dj,r,e,c,h,b1,eu,g,Bf,b,d0,bN] [6174861744,561478752,2918748700,226470228,7384370220,4093211304,1200,1111465608,329536644,416236752,5315718376,489077328,2315118351,6710602764,3487466864,12],p [dq,A,w,t,dm,r,j,e,f,K,bl,U,c,h,b,bc] [-726126896,739916977,16000,956894516,1088456297,417837077,83256150,200,108093724,42955638,28847952,739932977,497785326,56511390,669653636,2],p [y,b0,dj,r,e,c,h,b1,bz,eu,g,gL,b,o,q,bc] [2959603908,216187448,3656714548,2315444108,400,995570652,113022780,85911276,57695904,1913885032,1828357274,394915503,1339339272,1661844974,2610931672,4],p [w,b0,r,e,c,h,b1,bz,g6,g,g7,b,o,J,q,bc] [956942516,324281172,5475774638,600,1493355978,169534170,128866914,86543856,6442014338,2742535911,1018130330,1052066392,2492767461,6353290894,1913789032,6],p [d8,eB,b0,r,j,e,O,c,h,hM,b1,bz,fj,b,V,bc] [6787373972,5570535580,216187448,4926439780,166512300,400,6442014338,995570652,113022780,2785299790,85911276,57695904,394915503,1339339272,3656714548,4],p [y,b0,r,e,c,h,b1,bz,g6,g,g7,b,o,g8,dL,bc] [6787309972,432374896,16640189532,800,1991141304,226045560,171822552,115391808,4353761188,3656714548,298609291,2678678544,3323689948,6787437972,3827770064,8],p [y,b0,dj,e,c,h,b1,bz,dV,gL,hN,b,J,V,q,bc] [644159800,216187448,3656714548,400,995570652,113022780,85911276,57695904,166512300,394915503,1913885032,1339339272,6143214172,3323689948,4926375780,4],p [w,b0,r,e,c,h,b1,bz,g6,g7,dV,b,J,V,q,bc] [478471258,162140586,2737887319,300,746677989,84767085,64433457,43271928,3221007169,509065165,124884225,526033196,3176645447,2492767461,956894516,3],p [y,b0,e,O,c,h,em,b1,bz,lg,fj,b,J,d0,q,bc] [644159800,216187448,400,3656714548,995570652,113022780,2246909632,85911276,57695904,166512300,394915503,1339339272,6143214172,5570599580,4926375780,4],p [y,b0,dj,e,c,h,b1,bz,gN,gL,b,J,d0,bf,q,bc] [644159800,216187448,3656714548,400,995570652,113022780,85911276,57695904,166512300,394915503,1339339272,6143214172,1913885032,1409804916,4926375780,4],p [b0,r,e,c,h,b1,bz,g6,g7,gN,b,J,d0,bf,q,bc] [108093724,1506277374,200,497785326,56511390,42955638,28847952,1828357274,259631567,83256150,669669636,3393686986,956942516,704902458,956910516,2],p [dq,A,w,t,r,j,e,f,K,bl,d,c,h,b,b8,bJ] [-389821557,311080439,8000,727678200,448954134,41094374,3345678127,19233006,36643033,46410039,432701492,88595797,27477753,554585745,311088439,1],p [dq,A,w,t,r,j,f,K,d,c,h,dM,fE,b,b8,bJ] [-389821557,311080439,8000,727678200,448954134,41094374,19233006,36643033,432701492,88595797,27477753,3345678127,46410039,554585745,311088439,1],p [ln,y,w,bh,dh,dj,r,e,c,h,bV,eu,g,b,d0,bJ] [960025521,5399388312,160918864,76932024,146572132,2649562376,4706529336,13382712508,354383188,109911012,185640156,268163688,164377496,2057456116,2159888520,4],p [ln,y,w,bh,dj,r,c,h,dM,bm,fE,eu,g,b,d0,bJ] [960025521,5399388312,160918864,76932024,2649562376,4706529336,354383188,109911012,13382712508,146572132,185640156,268163688,164377496,2057456116,2159888520,4],p [y,tW,w,bh,dj,r,e,c,h,bm,eu,g,tX,b,d0,bJ] [5399388312,185640156,160918864,76932024,2649562376,4706529336,13382712508,354383188,109911012,146572132,268163688,164377496,774385365,2057456116,2159888520,4],p [dq,A,y,w,t,e,f,K,bl,d,c,h,de,b,b8,b6] [-524869658,471872073,89697970,44872985,1033861896,164001642,29623896,26883594,83175201,1994553105,139466703,47187507,84952812,2059377682,516745058,3],p [dq,w,r,e,f,K,bl,d,c,h,g,b,o,lU,b8,b6] [164371606,389493617,254922662,164001642,29623896,26883594,83175201,271869725,139466703,47187507,471872073,1714757050,386919261,778939234,2112176997,3],p [dq,y,hT,t,e,f,K,bl,d,c,h,g,b,o,q,b6] [-204871876,44856985,314581382,389493617,54667214,9874632,8961198,27725067,395142638,46488901,15729169,157290691,701416889,128973087,269708397,1],p [dq,A,y,w,t,j,f,K,d,c,h,bS,j2,b,b8,b6] [-524869658,471872073,89697970,44872985,1033861896,84952812,29623896,26883594,1994553105,139466703,47187507,164001642,83175201,2059377682,516745058,3]]
@[reducible] def c12:List FQ.C:=[p [lW,y,D,bR,dj,j,e,U,c,h,bx,eu,b,d0,q,b6] [499203123,1437753468,39498528,35844792,1258325528,113270416,218668856,161122512,185955604,62916676,110900268,138526428,2805667556,1419448040,1378482528,4],p [lW,y,D,dj,j,U,c,h,bS,F,j2,eu,b,d0,q,b6] [499203123,1437753468,39498528,1258325528,113270416,161122512,185955604,62916676,218668856,35844792,110900268,138526428,2805667556,1419448040,1378482528,4],p [y,e7,w,D,dj,j,e,d,c,h,F,wZ,b,V,q,b6] [4313260404,332700804,1557974468,118495584,5332951052,339811248,656006568,5400739304,557866812,188750028,107534376,1164908565,6859028200,3774976584,4135447584,12],p [e7,D,dj,r,e,c,h,F,ep,dV,lY,b,J,V,fu,b6] [27725067,9874632,16000,344620632,54667214,46488901,15729169,8961198,704058999,28317604,78939036,701416889,428701581,257946174,389493617,1],p [y,f4,e7,w,D,e,d,c,h,F,dV,eA,b,V,q,b6] [1437753468,2666475526,110900268,1408149998,39498528,218668856,5355547136,185955604,62916676,35844792,113270416,388302855,1397517558,1031784696,1378482528,4],p [e7,D,dj,r,j,e,c,h,F,ep,lY,b,J,V,fu,b6] [27725067,9874632,16000,344620632,28317604,54667214,46488901,15729169,8961198,704058999,78939036,701416889,428701581,314581382,389493617,1],p [d8,eB,e7,i,D,j,e,c,h,F,ep,eu,eA,b,V,b6] [-1580570552,1557910468,110900268,179427940,39498528,113270416,218668856,185955604,62916676,35844792,1258325528,1557974468,73721473,2805667556,1258325528,4],p [y,f4,e7,w,D,j,e,d,c,h,F,eA,b,ht,V,b6] [2816235996,3355716790,110900268,2097391262,39498528,113270416,218668856,9490994720,185955604,62916676,35844792,388302855,708276294,1378482528,1258325528,4],p [y,lD,f4,e7,D,r,j,e,c,h,F,eA,b,V,q,b6] [1714806324,2816299996,1258325528,110900268,39498528,3093352852,113270416,218668856,185955604,62916676,35844792,388302855,2805667556,1258325528,1101429672,4],p [y,e7,D,e,c,h,em,F,ep,lg,eA,b,J,d0,q,b6] [179427940,110900268,39498528,218668856,185955604,62916676,526189772,35844792,1258325528,113270416,73721473,2805667556,1535378384,1557974468,1378482528,4],p [dq,A,w,t,dm,r,j,e,f,K,bl,U,c,h,b,b4] [-389573183,358964839,8000,511354751,503188807,192482816,80638273,100,48419587,15050780,15223696,358972839,266501138,27907958,433057983,1],p [y,w,D,dj,e,c,h,F,bz,g,j7,b,o,J,q,b4] [998892138,1022757502,290517522,6195631378,600,1599006828,167447748,90304680,91342176,2586436938,471138885,1575638396,2102607300,5354104934,7242158244,6],p [w,D,r,e,c,h,F,bz,gm,g,gn,b,o,J,xq,b4] [2045515004,581035044,10393478480,1200,3198013656,334895496,180609360,182684352,16482100764,5172873876,2155537919,3151276792,4205214600,12705994144,4090838008,12],p [D,dj,r,e,c,h,F,bz,gm,g,gn,b,o,J,fu,b4] [193678348,64000,4828105496,400,1066004552,111631832,60203120,60894784,5494033588,1724291292,1059415807,1732263932,1401738200,6962684720,2045515004,4],p [y,f4,w,D,b2,e,d,c,h,F,bz,g,e9,o,q,b4] [840356477,3097815689,1373524397,96839174,507392431,200,2853111705,533002276,55815916,30101560,30447392,862145646,157046295,700869100,1906660317,2],p [y,D,dj,e,c,h,F,bz,dV,j7,hN,b,J,V,q,b4] [332964046,96839174,1724291292,200,533002276,55815916,30101560,30447392,161276546,157046295,1022757502,866131966,3148378314,1401738200,2414052748,2],p [D,dj,r,e,c,h,F,bz,gm,dV,gn,b,J,V,fu,b4] [193678348,64000,4828105496,400,1066004552,111631832,60203120,60894784,5494033588,322553092,1059415807,1732263932,6962684720,2803476400,2045515004,4],p [y,f4,w,D,b2,e,d,c,h,F,bz,dV,e9,V,q,b4] [840356477,3097815689,1373524397,96839174,507392431,200,2853111705,533002276,55815916,30101560,30447392,161276546,157046295,1401738200,1906660317,2],p [y,qj,D,e,O,c,h,em,F,bz,e9,b,J,d0,q,b4] [332964046,161276546,96839174,200,1724291292,533002276,55815916,1022757502,30101560,30447392,157046295,866131966,3148378314,2747048794,2414052748,2],p [D,dj,r,e,c,h,F,bz,gm,gN,b,J,d0,bf,q,b4] [48419587,548053056,147610567,100,266501138,27907958,15050780,15223696,314092590,80638273,433065983,1740671180,511378751,189490349,1059415807,1],p [d8,eB,D,r,j,e,O,c,h,hM,F,bz,e9,b,V,b4] [3481342360,2747016794,96839174,2414084748,161276546,200,3097815689,533002276,55815916,1373524397,30101560,30447392,157046295,866131966,1724291292,2],p [d8,eB,D,r,j,e,c,h,F,bz,eu,e9,b,g8,V,b4] [-288463936,2747016794,96839174,1391327246,161276546,200,533002276,55815916,30101560,30447392,1022757502,157046295,866131966,1724291292,1724291292,2],p [A,y,w,i,e,f,K,bl,d,c,h,de,xU,b,d0,bb] [328951469,107685964,33520483,13000,64197625,18414465,8865367,4190061,343382634,70989115,10863650,228942143,201566475,679830309,40660998,1],p [dq,A,y,w,e,f,K,bl,l,U,c,h,dV,b,b8,bb] [-13553666,136929653,94145298,47074149,64197625,18414465,8865367,4190061,13000,33179656,70989115,10863650,27375668,666276643,205562482,1]]
@[reducible] def c13:List FQ.C:=[p [dq,y,w,i,e,f,K,bl,d,l,c,h,g,o,qs,bb] [-679830309,436637433,713350792,990061151,64197625,18414465,8865367,4190061,3723800552,1008781778,70989115,10863650,147715493,120339825,1998829929,1],p [dq,A,qt,r,j,e,f,K,bl,U,c,h,b,lU,b8,bb] [33520483,278150600,141222447,3000,27375668,64197625,18414465,8865367,4190061,260870214,70989115,10863650,713350792,141206447,158486833,1],p [dq,A,y,hT,t,e,f,K,bl,c,h,g,b,o,q,bb] [-215403928,132636859,282438894,458225113,282444894,128395250,36828930,17730734,8380122,141978230,21727300,162794127,1426701584,108042791,175754219,2],p [y,w,i,bq,dj,e,d,c,h,br,bz,g,qu,b,o,bb] [1746549732,188296596,52000,73657860,1370020540,256790500,274583316,283956460,43454600,35461468,16760244,590861972,144588785,2665106572,481359300,4],p [w,i,bq,e,d,x,c,h,br,bz,gp,ep,g,o,qs,bb] [2853403168,5706794336,73657860,256790500,14895202208,2288577380,283956460,43454600,35461468,16760244,864192993,4035127112,590861972,481359300,7995319716,4],p [qt,bq,r,e,c,h,br,bz,gp,ep,g,b,o,J,xX,bb] [564889788,73657860,12000,256790500,283956460,43454600,35461468,16760244,150842201,1746549732,590861972,2853403168,481359300,2225204800,564825788,4],p [j9,bq,r,e,c,h,br,bz,gp,g,b,o,J,q,fu,bb] [436653433,18414465,3000,64197625,70989115,10863650,8865367,4190061,73016162,147715493,713350792,120339825,556301200,436637433,141222447,1],p [y,f4,j9,w,bq,e,d,c,h,br,bz,g,es,b,o,bb] [1746549732,2054952810,52000,873280866,73657860,256790500,3014468396,283956460,43454600,35461468,16760244,590861972,144575785,1980122302,481359300,4],p [y,w,i,bq,dj,e,d,c,h,br,bz,dV,qu,b,V,bb] [1746549732,188296596,52000,73657860,1370020540,256790500,274583316,283956460,43454600,35461468,16760244,109502672,144588785,2665106572,962718600,4],p [y,w,i,bq,e,c,h,br,bz,gp,ep,dV,b,J,V,bb] [188264596,94148298,26000,36828930,128395250,141978230,21727300,17730734,8380122,98958175,685010270,54751336,1332553286,547718612,481359300,2],p [y,xY,i,bq,e,O,c,h,br,bz,ep,b,J,d0,bf,bb] [292048648,27375668,13000,18414465,64197625,150842201,70989115,10863650,8865367,4190061,144588785,713350792,264239552,292064648,3366338,1],p [bq,r,e,c,h,br,bz,ep,gN,b,g8,J,bf,q,dL,bb] [18414465,3000,64197625,70989115,10863650,8865367,4190061,144588785,27375668,713350792,292064648,264236552,240679650,292048648,141222447,1],p [d8,eB,bq,r,j,e,O,c,h,hM,br,bz,es,b,V,bb] [2225204800,1746549732,73657860,12000,109502672,256790500,2055030810,283956460,43454600,873306866,35461468,16760244,144588785,2853403168,1181723944,4],p [d8,eB,i,bq,j,e,c,h,br,bz,eu,es,b,g8,V,bb] [-651176508,1746549732,564877788,73657860,109502672,256790500,283956460,43454600,35461468,16760244,564889788,144588785,2853403168,1181723944,1181723944,4],p [qF,A,h4,d5,dm,r,j,e,f,K,U,O,c,h,b,be] [-981555282,712532513,16000,981539282,1086687047,389169613,395940702,110065660,74117860,65990084,712548513,787817116,56429408,84009716,692812206,2],p [qF,A,h4,d5,dm,r,e,f,U,O,c,h,dR,h5,b,be] [-981555282,712532513,16000,981539282,1086687047,389169613,110065660,74117860,712548513,787817116,56429408,84009716,395940702,65990084,692812206,2],p [fQ,h4,bj,bh,r,j,O,c,bs,fK,bk,b,J,q,bG,be] [-490793641,1963174564,660393960,444707160,10818218524,2375644212,4726902696,338576448,395940504,12758395924,5397610680,2193794672,12476547284,3926157128,4893552384,12],p [fQ,d8,eB,bj,bh,r,j,bl,O,c,h,yK,bs,b,V,be] [449800890,3388207590,2780758842,110065660,74117860,2457427942,395940702,3189598981,787817116,56429408,84009716,1390395421,65990084,692828206,1799203560,2],p [fQ,y,bj,bh,r,j,O,c,bs,fK,bk,b,yL,yM,bG,be] [712532513,6776351180,440262640,296471440,16606062948,1583762808,3151268464,225717632,263960336,4346684188,3598407120,2771312824,3926349128,6776479180,3262368256,8],p [fQ,h4,bj,bh,r,j,O,c,qN,bs,fK,b,J,V,q,be] [-490793641,1963174564,660393960,444707160,10818218524,2375644212,4726902696,338576448,504058296,395940504,12758395924,2193794672,12476547284,10795221360,3926157128,12],p [fQ,y,bw,bj,qP,r,O,c,dR,bv,h5,bk,b,d0,bf,be] [224900445,1390379421,303724374,55032830,899601780,1228697971,393908558,28214704,197970351,37058930,32995042,42004858,346414103,490793641,21074049,1],p [y,yQ,bw,bj,qP,r,j,O,c,bv,bk,yR,b,d0,bf,be] [1390379421,32995042,303724374,55032830,899601780,1228697971,197970351,393908558,28214704,37058930,42004858,224900445,346414103,490793641,21074049,1]]
@[reducible] def c14:List FQ.C:=[p [d1,dU,A,i,df,t,b0,e,l,x,c,b1,d4,dn,b,bt,bN] [-467919951,34544552,308819582,846167770,136435662,843632635,37745038,200,376166140,259744255,185244268,69372792,93579792,20378222,1118433794,2260792849,2],p [d1,A,i,df,t,b0,e,l,x,c,b1,d4,dn,e2,b,bt,bN] [-1541938061,304656810,3367572558,823841610,2530897905,113235114,600,92161860,226519933,555732804,208118376,280739376,61134666,34544552,3355301382,7611447795,6],p [d1,A,y,bw,b0,j,e,U,x,c,b1,d4,e2,b,M,eK,bN] [-1529306693,1022250945,2463991461,422768448,56617557,122269332,300,621177783,2079833905,277866402,104059188,140369688,27461387,1677650691,3436558725,3848479530,3],p [d1,bW,t,b0,e,d,l,x,c,b1,d4,g,fl,b,o,b3,bN] [-469662497,409409682,2296061396,37745038,200,755387186,1909729676,1404224707,185244268,69372792,93579792,615364185,27461387,1118433794,533851297,1093433234,2],p [d1,i,t,b0,dg,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-469662497,1093433234,3114880760,37745038,27461387,200,3486459148,132272890,3458806486,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2],p [d1,A,i,t,b0,dP,j,e,U,x,c,b1,d4,b,M,bt,bN] [-469662497,1230728370,544205494,140922816,37745038,27461387,81512888,200,1230728370,1166349172,185244268,69372792,93579792,1118433794,823841610,777046984,2],p [d1,A,i,bW,t,b0,d3,e,x,c,b1,d4,g,b,o,bt,bN] [-469662497,269579825,1093433234,411920805,827457491,37745038,27461387,200,1440963042,185244268,69372792,93579792,345784360,1118433794,264271472,1463581659,2],p [d1,A,i,t,b0,db,j,e,U,x,c,b1,d4,b,M,bt,bN] [-2817974982,4089003780,6560599404,2493220116,226470228,27461387,489077328,1200,793637340,5899639552,1111465608,416236752,561478752,6710602764,1098455480,9605331564,12],p [d1,i,t,b0,dH,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-5635949964,13121198808,26394014320,452940456,27461387,2400,26459133056,8178007560,25028845632,2222931216,832473504,1122957504,7384370220,13421205528,6406215564,1098455480,24],p [d1,A,t,b0,r,j,e,l,U,x,c,b1,d4,dc,b,b3,bN] [-469662497,725784133,917969800,37745038,279636116,81512888,200,2152627457,220839896,751917244,185244268,69372792,93579792,27461387,1118433794,823841610,2],p [d1,y,t,b0,dv,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-469662497,1093433234,2016425280,37745038,27461387,200,1838775928,681500630,2904556500,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2],p [d1,y,t,b0,d3,e,d,l,x,c,b1,d4,g,dc,b,o,bN] [-939324994,1637638728,4032850560,75490076,27461387,400,3128324116,1912229000,5122578325,370488536,138745584,187159584,1230728370,27461387,2236867588,1067702594,4],p [d1,y,t,b0,db,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-2817974982,6560599404,12098551680,226470228,27461387,1200,11032655568,4089003780,17976566740,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,12],p [d1,y,bW,t,b0,e,d,l,x,c,b1,d4,g,fr,b,o,bN] [-469662497,1093433234,411920805,2291039150,37745038,200,2388003668,269579825,2492635695,185244268,69372792,93579792,615364185,27461387,1118433794,533851297,2],p [d1,t,b0,e4,e,d,l,x,c,b1,d4,g,bE,b,o,b3,bN] [-9393249940,37733034280,754900760,344522899,4000,2825453260,46382787160,35399830955,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,40],p [d1,i,t,b0,dv,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-469662497,1093433234,2016425280,37745038,27461387,200,1838775928,681500630,1811123266,185244268,69372792,93579792,615364185,1118433794,533851297,274613870,2],p [d1,i,t,b0,d3,e,d,l,x,c,b1,d4,g,bE,b,o,bN] [-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,82384161,12302771734,5872364267,22],p [d1,i,t,b0,db,e,d,l,x,c,b1,d4,g,b,o,M,bN] [-2817974982,6560599404,12098551680,226470228,27461387,1200,11032655568,4089003780,11415967336,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,12],p [d1,t,b0,e8,e,l,c,b1,d4,g,bE,b,o,b3,J,bt,bN] [-9393249940,9223661305,754900760,344522899,4000,53273245140,3704885360,1387455840,1871595840,12307283700,204704841,22368675880,10677025940,19821616270,47302834710,14728457015,40],p [d1,i,t,b0,dW,e,d,l,x,c,b1,d4,g,bE,b,o,bN] [-5166287467,11203923964,24377589040,415195418,219691096,2200,23796515518,7496506930,24453484781,2037686948,763100712,1029377712,6769006035,82384161,12302771734,5872364267,22],p [d1,t,b0,dX,e,l,c,b1,d4,g,bE,b,o,b3,J,bt,bN] [-58707812125,52910693295,4718129750,344522899,25000,331235167630,23155533500,8671599000,11697474000,76920523125,1365535981,139804224250,66731412125,123023794440,305117096660,89899588225,250],p [d1,t,b0,dY,e,l,x,c,b1,d4,g,bE,b,o,b3,J,bN] [-122112249220,311377538160,9813709880,344522899,52000,685661728840,196637784680,48163509680,18036925920,24330745920,159994688100,3005685832,290792786440,138801337220,254235782520,231996968840,520],p [d1,h1,d8,eB,b0,r,j,e,c,fN,b1,d4,e2,bE,b,V,bN] [-6954694615,30517107720,49312617990,13422671755,566175570,17422631700,1222693320,3000,2778664020,71256724890,1040591880,1403696880,18048568,384847953,16776506910,18460925550,30],p [d1,t,b0,e4,e,l,x,c,b1,d4,g,bC,b,o,b3,J,bN] [-2348312485,8750909100,188725190,69071988,1000,12960395730,7399965115,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,317160890,10]]
@[reducible] def c15:List FQ.C:=[p [d1,i,t,b0,d3,e,d,l,x,c,b1,d4,g,bC,b,o,bN] [-4696624970,10934332340,22910391500,377450380,192229709,2000,23880036680,6815006300,22642361515,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,20],p [d1,b0,e8,e,l,c,b1,d4,g,bC,b,o,b3,J,b8,bt,bN] [-2348312485,188725190,69071988,1000,11609451745,926221340,346863960,467898960,3076820925,68234947,5592168970,2669256485,5467166170,16437539330,2732383745,5988029580,10],p [d1,i,b0,dP,e,l,c,b1,d4,g,b,o,M,J,b8,bt,bN] [-469662497,544205494,37745038,27461387,200,1025426356,185244268,69372792,93579792,615364185,1118433794,533851297,823841610,2743302372,205302014,917969800,2],p [d1,i,b0,d3,e,l,c,b1,d4,g,bC,b,o,J,b8,bt,bN] [-4696624970,10934332340,377450380,192229709,2000,6546976315,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,21940746320,268029985,22910391500,20],p [d1,i,b0,db,e,l,c,b1,d4,g,b,o,M,J,b8,bt,bN] [-2817974982,6560599404,226470228,27461387,1200,3406419436,1111465608,416236752,561478752,3692185110,6710602764,3203107782,1098455480,13164447792,682584344,12098551680,12],p [d1,i,b0,dW,e,l,c,b1,d4,g,bC,b,o,J,b8,bt,bN] [-4696624970,10934332340,377450380,192229709,2000,6546976315,1852442680,693727920,935797920,6153641850,82384161,11184337940,5338512970,21940746320,268029985,22910391500,20],p [d1,b0,dX,e,l,c,b1,d4,g,bC,b,o,b3,J,b8,bt,bN] [-44617937215,3585778610,207215964,19000,222997102735,17598205460,6590415240,8890080240,58459597575,1365535981,106251210430,50715873215,103876157230,312313247270,49497771575,109628242740,190],p [d1,t,b0,dY,e,l,x,c,b1,d4,g,bC,b,o,b3,J,bN] [-23483124850,59880295800,1887251900,51803991,10000,143418354900,32901818290,9262213400,3468639600,4678989600,30768209250,751421458,55921689700,26692564850,54671661700,44614801700,100],p [d1,h1,d8,eB,b0,r,j,e,c,fN,b1,d4,bC,b,V,fu,bN] [-469662497,1922297090,3287507866,891836689,37745038,1197605916,81512888,200,185244268,4894836870,69372792,93579792,27461387,1118433794,1230728370,368742060,2],p [d1,dU,A,i,t,b0,l,c,bM,b1,hq,fP,h7,b,b8,bt,bN] [-955438969,134200989,1907227221,5309941502,369063827,113235114,228270416,555732804,600,208118376,280739376,134200989,10189111,3355301382,676938835,5985885343,6],p [dU,A,i,t,b0,e,l,x,c,b1,qJ,qK,dn,fP,b,bt,bN] [34544552,513473075,846167770,707196973,37745038,200,444383971,327962086,185244268,69372792,93579792,467919951,20378222,136435662,1118433794,2124357187,2],p [A,y,i,t,b0,j,e,c,b1,qJ,qK,e2,fP,b,b8,bt,bN] [1846092555,559058134,5192766398,209256978,113235114,244538664,600,555732804,208118376,280739376,1134373621,54922774,823841610,3355301382,198409335,5840018862,6],p [r6,w,W,bw,b9,r,j,f,h,bM,b7,eh,dA,b,d0,q,ba] [46789896,156341932,667594994,350791211,18872519,494124124,40756444,100,27461387,1175751726,34686396,771706117,92622134,402874965,264572974,1182161806,1],p [hl,w,i,bw,b9,r,j,f,h,b7,bU,BH,dA,b,f8,q,ba] [2953419602,1467197540,301548328,3692185110,113235114,4420105758,244538664,600,164768322,208118376,280739376,148452889,555732804,1888103842,2205963048,133981270,6],p [gy,w,W,bw,f,K,h,bM,b7,bU,g,eh,dA,b,bf,q,ba] [148452889,1467197540,1040825220,2952908218,600,113235114,164768322,8112802252,208118376,280739376,244538664,5159382650,555732804,1888103842,250199564,4128226092,6],p [bu,w,dm,r,j,f,c,h,e5,dB,g,jG,ed,jH,fV,b,ba] [2761695852,1170291762,3087400872,659135721,17261604,600,555732804,164768322,1996866719,75115059,227277060,208118376,296905778,113235114,280739376,2185009620,6],p [gy,bu,re,w,fa,b2,j,f,K,d,c,h,b7,bU,V,q,ba] [1149563101,2761695852,7161603074,3469417964,6006661272,114116582,244538664,600,113235114,4015148258,555732804,164768322,208118376,280739376,3692185110,3087400872,6],p [ee,bu,fY,rg,i,b9,j,f,bl,c,h,eN,b,V,q,rh,ba] [-195048627,920565284,5638492036,2697925910,3287507866,37745038,81512888,200,69372792,185244268,54922774,93579792,1118433794,1230728370,1029133624,1467197540,2],p [ee,bu,jR,w,b9,r,f,bl,c,h,de,eN,b,J,V,q,ba] [148452889,2761695852,5159382650,1467197540,113235114,4118557430,600,208118376,555732804,164768322,244538664,280739376,1888103842,3993733438,3692185110,3087400872,6],p [A,df,t,b0,e,d,l,x,c,bB,b1,B,dn,td,b,te,bc] [701151344,565113900,10351533220,216187448,400,15883109056,695107604,6047262884,995570652,1388114459,85911276,57695904,113022780,285578820,1339339272,1656281388,4],p [dU,A,tf,t,dm,b0,e,e0,d,l,c,b1,B,dB,dn,b,bc] [214184115,2765491352,4834637664,10970280312,2137229836,648562344,1200,838605240,7109421412,1686457069,2986711956,257733828,173087712,1026544427,124884225,4018017816,12],p [dU,A,y,t,b0,e,e0,d,l,x,c,bB,b1,B,tg,b,bc] [56511390,830922487,923712396,1635079196,108093724,200,56511390,2462028776,771389227,660957679,497785326,34930936,42955638,28847952,83256150,669669636,2],p [A,y,t,b0,e,d,l,c,bB,b1,B,dn,e2,fP,b,bt,bc] [1620216899,1128112107,2495075024,216187448,400,2571321981,906269849,995570652,498079412,85911276,57695904,41628075,23798235,565113900,1339339272,2214160808,4],p [A,y,b0,j,e,d,U,c,bB,b1,B,e2,b,M,eK,q,bc] [1263243374,1093246566,108093724,83256150,200,226046328,698129474,497785326,632072035,42955638,28847952,18837130,669669636,1804613366,2087170316,334592200,2]]
@[reducible] def c16:List FQ.C:=[p [y,bW,t,b0,e,d,l,c,bB,b1,B,g,fl,b,o,b3,bc] [474561630,253870617,10101395630,432374896,800,4842149346,5814585347,1991141304,817860424,171822552,115391808,3656714548,113022780,2678678544,3323689948,1637969034,8],p [y,t,b0,dg,e,d,l,x,c,bB,b1,B,g,b,o,M,bc] [528132666,2652284216,108093724,28255695,200,1873900212,698129474,1807933842,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2],p [A,t,b0,dv,dP,j,e,d,l,U,c,bB,b1,B,b,M,bc] [14718058560,4657910840,1080937240,18490617,264066333,832561500,2000,4815068940,3195701840,11152544380,4977853260,2044651060,429556380,288479520,6696696360,8106896160,20],p [i,bW,t,b0,d3,e,d,l,x,c,bB,b1,B,g,b,o,bc] [528132666,423835425,1804613366,108093724,28255695,200,743672412,839407949,432130326,497785326,204465106,42955638,28847952,914178637,669669636,830922487,2],p [A,i,t,b0,db,j,e,d,U,x,c,bB,b1,B,b,M,bc] [2526486748,1056265332,3044112832,216187448,9418565,166512300,400,5410090520,1396258948,1883777000,995570652,408930212,85911276,57695904,1339339272,376742600,4],p [A,i,t,b0,dH,j,e,d,U,x,c,bB,b1,B,b,M,bc] [5052973496,2112530664,6841710864,432374896,9418565,333024600,800,12327151440,2792517896,4521039200,1991141304,817860424,171822552,115391808,2678678544,376742600,8],p [t,b0,e4,e,l,x,c,bB,b1,B,g,dc,b,o,b3,bt,bc] [19180065140,1080937240,221163021,2000,17543948060,2692507935,4977853260,2044651060,429556380,288479520,9141786370,61393929,6696696360,8309224870,4053448080,2431262700,20],p [i,t,b0,dg,e,l,x,c,bB,b1,B,g,b,o,M,bt,bc] [528132666,1715334110,108093724,28255695,200,698129474,342851070,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,936950106,2],p [A,t,b0,dv,dP,j,e,l,U,c,bB,b1,B,b,M,d7,bc] [12310524090,4657910840,1080937240,18490617,264066333,832561500,2000,5603236310,6337475440,4977853260,2044651060,429556380,288479520,6696696360,8106896160,2407534470,20],p [A,i,t,b0,d3,e,l,c,bB,b1,B,g,dc,b,o,d7,bc] [103998438,491151432,3044112832,216187448,28255695,400,2987602210,995570652,408930212,85911276,57695904,1724358836,28255695,1339339272,1557846536,868361085,4],p [i,t,b0,db,e,d,l,c,bB,b1,B,g,b,o,M,d7,bc] [1056265332,3044112832,216187448,9418565,400,357117024,2526486748,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,642709748,4],p [i,t,b0,dH,e,d,l,c,bB,b1,B,g,b,o,M,d7,bc] [2112530664,6841710864,432374896,9418565,800,2221204448,5052973496,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,531934296,8],p [A,t,b0,e8,e,l,c,bB,b1,B,g,dc,b,o,b3,d7,bc] [4203627930,12764807000,1080937240,221163021,2000,17763580550,4977853260,2044651060,429556380,288479520,4938158440,61393929,6696696360,4105596940,4053448080,3942382695,20],p [i,t,b0,dv,dP,e,l,c,bB,b1,B,g,b,o,M,d7,bc] [12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,12174098220,50],p [A,i,t,b0,dW,e,l,c,bB,b1,B,g,dc,b,o,d7,bc] [103998438,491151432,3044112832,216187448,28255695,400,2987602210,995570652,408930212,85911276,57695904,1724358836,28255695,1339339272,1557846536,868361085,4],p [A,t,b0,dX,e,l,c,bB,b1,B,g,dc,b,o,b3,d7,bc] [31746841965,78547985080,7026092060,221163021,13000,108828382945,32356046190,13290231890,2792116470,1875116880,27674769440,509642049,43528526340,22263119690,24135782310,23966764860,130],p [i,t,b0,dg,e,d,l,x,c,bB,b1,B,g,b,o,M,bc] [528132666,2652284216,108093724,28255695,200,1873900212,698129474,1279801176,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2],p [A,t,b0,dY,e,l,c,bB,b1,B,g,dc,b,o,b3,d7,bc] [58850791020,178707298000,15133121360,221163021,28000,239843606860,69689945640,28625114840,6013789320,4038713280,69134218160,1301841048,93753749040,57478357160,47901752280,57404987940,280],p [A,t,dm,b0,r,j,e,U,c,bB,b1,B,dc,b,hL,q,bc] [1305014877,391828616,523342397,108093724,361309687,83256150,200,1305014877,497785326,204465106,42955638,28847952,28255695,669669636,847670850,423803425,2],p [y,bW,t,b0,e,d,l,c,bB,b1,B,g,fr,b,o,b8,bc] [528132666,423835425,1804613366,108093724,200,743672412,528164666,497785326,204465106,42955638,28847952,914178637,28255695,669669636,830922487,311243283,2],p [t,b0,e4,e,d,l,x,c,bB,b1,B,g,bE,b,o,b3,bc] [45678412840,2161874480,503719971,4000,13408686540,35087896120,15466025235,9955706520,4089302120,859112760,576959040,18283572740,61393929,13393392720,16618449740,9948714030,40],p [y,t,b0,dv,e,d,l,x,c,bB,b1,B,g,b,o,M,bc] [528132666,1522056416,108093724,28255695,200,178558512,1263243374,112592142,497785326,204465106,42955638,28847952,914178637,669669636,830922487,282556950,2],p [A,y,t,b0,d3,j,e,U,x,c,bB,b1,B,bE,b,bt,bc] [13895677114,4961788476,2288707071,1189030964,226045560,915817650,2200,7679424214,2234340396,5475638586,2249116166,472512018,317327472,84767085,7366365996,16714369105,22],p [A,y,t,b0,db,j,e,d,U,x,c,bB,b1,B,b,M,bc] [2526486748,1056265332,3044112832,216187448,9418565,166512300,400,5410090520,1396258948,2940042332,995570652,408930212,85911276,57695904,1339339272,376742600,4]]
@[reducible] def c17:List FQ.C:=[p [A,y,t,b0,dH,j,e,U,x,c,bB,b1,B,b,M,bt,bc] [5052973496,2112530664,678135144,432374896,9418565,333024600,800,2792517896,469994144,1991141304,817860424,171822552,115391808,2678678544,376742600,6163575720,8],p [A,t,b0,e8,gK,e,d,l,c,bB,b1,B,g,b,o,b3,bc] [6611162400,12764807000,1080937240,221163021,61393929,2000,4815068940,15356046080,4977853260,2044651060,429556380,288479520,2530623970,6696696360,1698062470,4053448080,20],p [y,t,b0,dv,dP,e,l,x,c,bB,b1,B,g,b,o,M,bc] [12310524090,36265825280,2702343100,661752747,44639628,5000,32473876910,136425870,12444633150,5111627650,1073890950,721198800,22854465925,16741740900,20773062175,7956716310,50],p [y,t,b0,d3,e,d,l,x,c,bB,b1,B,g,bE,b,o,bc] [4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,5053032387,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22],p [y,t,b0,db,e,d,l,x,c,bB,b1,B,g,b,o,M,bc] [1056265332,3044112832,216187448,9418565,400,357117024,2526486748,413555584,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,4],p [y,t,b0,dH,e,d,l,x,c,bB,b1,B,g,b,o,M,bc] [2112530664,6841710864,432374896,9418565,800,2221204448,5052973496,1580596368,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,8],p [i,t,b0,dW,e,d,l,x,c,bB,b1,B,g,bE,b,o,bc] [4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,91243911,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22],p [A,t,b0,dX,e,d,l,c,bB,b1,B,g,bE,b,o,b3,bc] [95380581225,149485688080,13511715500,503719971,25000,65521665360,184365166045,62223165750,25558138250,5369454750,3605994000,18891748400,509642049,83708704500,8484729650,60920162760,250],p [A,y,t,b0,dg,e,d,x,c,bB,b1,B,g,b,o,M,bc] [698129474,528132666,2652284216,108093724,28255695,200,3270159160,2506063316,497785326,204465106,42955638,28847952,216049163,669669636,132793013,282556950,2],p [i,t,b0,d3,e,d,l,x,c,bB,b1,B,g,bE,b,o,bc] [4961788476,19003076176,1189030964,226045560,2200,5637383982,13895677114,91243911,5475638586,2249116166,472512018,317327472,10055965007,84767085,7366365996,9140147357,22],p [y,i,t,b0,db,e,d,l,c,bB,b1,B,g,b,o,M,bc] [642709748,413555584,3044112832,216187448,9418565,400,357117024,2526486748,995570652,408930212,85911276,57695904,1828357274,1339339272,1661844974,376742600,4],p [y,i,t,b0,dH,e,d,l,c,bB,b1,B,g,b,o,M,bc] [531934296,1580596368,6841710864,432374896,9418565,800,2221204448,5052973496,1991141304,817860424,171822552,115391808,3656714548,2678678544,3323689948,376742600,8],p [A,t,b0,dY,e,l,c,bB,b1,B,g,bE,b,o,b3,b8,bc] [109294326180,331884982000,28104368240,503719971,52000,392747992840,129424184760,53160927560,11168465880,7500467520,128392119440,1301841048,174114105360,106745520440,124296082680,74993123580,520],p [A,y,t,b0,dg,e,x,c,bB,b1,B,g,b,o,M,bt,bc] [698129474,528132666,1017204636,108093724,28255695,200,870983736,497785326,204465106,42955638,28847952,216049163,669669636,132793013,282556950,1635079580,2],p [t,b0,e4,e,d,l,x,c,bB,b1,B,g,bC,b,o,b3,bc] [11214956780,540468620,120813832,1000,3045201990,9181266890,3431632645,2488926630,1022325530,214778190,144239760,4570893185,20464643,3348348180,4154612435,2640663330,10],p [y,t,b0,d3,e,d,l,x,c,bB,b1,B,g,bC,b,o,bc] [1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,1157622219,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4],p [A,t,b0,e8,e,d,l,c,bB,b1,B,g,bC,b,o,b3,bc] [3817197275,6382403500,540468620,120813832,1000,3430766620,7780346255,2488926630,1022325530,214778190,144239760,753695910,20464643,3348348180,337415160,2640663330,10],p [i,t,b0,dW,e,d,l,x,c,bB,b1,B,g,bC,b,o,bc] [1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,101356887,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4],p [A,t,b0,dX,e,d,l,c,bB,b1,B,g,bC,b,o,b3,bc] [75547094025,114016836580,10268903780,362441496,19000,56727597540,144806233045,47289605970,19424185070,4080785610,2740555440,11299876490,509642049,63618615420,3390542240,50172603270,190],p [i,t,b0,d3,e,d,l,x,c,bB,b1,B,g,bC,b,o,bc] [1056265332,3609226732,216187448,39557973,400,1487344824,2526486748,101356887,995570652,408930212,85911276,57695904,1828357274,16953417,1339339272,1661844974,4],p [A,t,b0,dY,e,l,c,bB,b1,B,g,bC,b,o,b3,b8,bc] [10509069825,31912017500,2702343100,45305187,5000,39203765855,12444633150,5111627650,1073890950,721198800,12345396100,162730131,16741740900,10263992350,13203316650,8274881970,50],p [b0,r,e,O,c,em,ex,b1,bz,fj,dn,b,gM,J,d0,q,bc] [216187448,260022440,400,1396258948,995570652,7565024032,565113900,85911276,57695904,394915503,113022780,1339339272,285578820,6787373972,10091510780,5005421680,4],p [b0,dj,r,e,c,ex,b1,bz,gL,dn,g9,b,J,bf,q,dL,bc] [216187448,10091510780,260022440,400,995570652,565113900,85911276,57695904,394915503,113022780,285578820,1339339272,6787373972,3097644388,5005421680,8695251832,4],p [b0,dj,r,e,c,ex,b1,bz,g6,g7,dn,g9,b,J,bf,dL,bc] [216187448,5086089100,5265444120,400,995570652,565113900,85911276,57695904,5005421680,856439917,113022780,285578820,1339339272,6787373972,3097644388,8695251832,4]]
@[reducible] def c18:List FQ.C:=[p [w,W,bw,b9,r,f,h,bM,b7,g,fj,fC,fB,dA,b,o,bD] [956942516,5114370510,1238920384,324281172,4148130810,600,169534170,10097379502,128866914,2123075719,2202876839,6442014338,86543856,1493355978,1052066392,1873307269,6],p [w,W,b9,f,x,h,de,bM,b7,fj,fC,fB,dA,b,J,bf,bD] [956942516,966239700,324281172,600,4148130810,169534170,249768450,10097379502,128866914,2202876839,6442014338,86543856,1493355978,1052066392,5387051194,5485071822,6],p [hl,w,W,b9,hP,r,f,h,bM,lh,b7,g,dA,b,f8,bf,bD] [619460192,478471258,3176645447,162140586,33073957,5914532766,300,84767085,1208222390,43271928,64433457,124884225,746677989,526033196,2601546977,2492767461,3],p [bu,bn,w,W,r,j,f,U,c,h,e5,dB,jG,tu,jH,b,bD] [2140002576,-132295828,478471258,2557185255,2383795501,124884225,300,3080018235,746677989,84767085,309730096,2911277073,64433457,43271928,162140586,526033196,3],p [ee,bu,w,W,b9,r,f,bl,x,c,h,fb,lk,dV,b,V,bD] [-33073957,2140002576,478471258,3176645447,162140586,5914532766,300,64433457,2601546977,746677989,84767085,43271928,3221007169,124884225,526033196,2492767461,3],p [bY,dU,A,i,df,t,bh,e,d,l,x,c,bm,bZ,dn,b,bJ] [-938414573,68816638,627417124,1656463386,274288508,6202270896,76932024,13382712508,9010736790,764072356,1704588216,354383188,146572132,185640156,41094374,2218374980,4],p [bY,A,i,df,t,bh,e,d,l,x,c,bm,bZ,dn,e2,b,bJ] [-3090510271,643551888,6620989470,1648665180,20258412000,230796072,40148137524,30335408994,227717928,5664297752,1063149564,439716396,556920468,123283122,68816638,6655124940,12],p [bY,A,y,bh,r,j,e,U,c,bm,bZ,e2,b,M,eK,q,bJ] [-2033464857,1389533392,3800324360,76932024,540202344,164377496,13382712508,290423272,354383188,146572132,185640156,36637004,2218374980,4559473980,5109029040,26345540,4],p [bY,y,bW,t,bh,e,d,l,c,bm,bZ,g,fl,b,o,b3,bJ] [-1878785234,527928458,1347492607,9721293106,153864048,26765425016,4613512142,6821544605,708766376,293144264,371280312,2488643512,109911012,4436749960,2159888520,3794095334,8],p [bY,y,t,bh,dg,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-939392617,2161011896,6208139160,76932024,54955506,13382712508,6898788952,290423272,5717538044,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4],p [bY,A,y,t,bh,dv,j,e,U,x,c,bm,bZ,b,M,bt,bJ] [-939392617,1389533392,2161011896,819656232,76932024,54955506,164377496,13382712508,290423272,619478388,354383188,146572132,185640156,2218374980,549555060,3190262688,4],p [bY,y,bW,t,bh,d3,e,l,x,c,bm,bZ,g,b,o,bt,bJ] [-939392617,2161011896,824332590,2209189624,76932024,54955506,13382712508,565200802,1718588508,354383188,146572132,185640156,1244321756,2218374980,1079944260,2350284356,4],p [bY,A,y,t,bh,db,j,e,U,x,c,bm,bZ,b,M,bt,bJ] [-939392617,1389533392,2161011896,819656232,76932024,9159251,164377496,13382712508,290423272,802663408,354383188,146572132,185640156,2218374980,366370040,3190262688,4],p [bY,A,y,t,bh,dH,j,e,U,x,c,bm,bZ,b,M,bt,bJ] [-1878785234,2779066784,4322023792,1639312464,153864048,9159251,328754992,26765425016,580846544,1605326816,708766376,293144264,371280312,4436749960,366370040,7113265456,8],p [bY,A,bh,r,j,e,d,l,U,c,bm,bZ,dc,b,b3,bt,bJ] [-939392617,5124610782,76932024,586763404,164377496,13382712508,3669830420,661363090,7760578052,354383188,146572132,185640156,54955506,2218374980,1648665180,1811698680,4],p [bY,A,i,t,bh,dP,j,e,d,U,x,c,bm,bZ,b,M,bJ] [-939392617,2488643512,1061901776,1811698680,76932024,54955506,164377496,13382712508,3083195016,2488643512,549619060,354383188,146572132,185640156,2218374980,1648665180,4],p [bY,A,i,t,bh,d3,j,e,d,U,x,c,bm,bZ,dc,b,bJ] [-939392617,1939088452,1611456836,4009918920,76932024,27477753,164377496,13382712508,6930080436,1389533392,2060895475,354383188,146572132,185640156,27477753,2218374980,4],p [bY,A,i,t,bh,db,j,e,d,U,x,c,bm,bZ,b,M,bJ] [-939392617,1389533392,2161011896,4009918920,76932024,9159251,164377496,13382712508,6380525376,290423272,1831914200,354383188,146572132,185640156,2218374980,366370040,4],p [bY,y,t,bh,dH,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-1878785234,4322023792,8752577920,153864048,9159251,26765425016,8668397344,2779066784,5939525488,708766376,293144264,371280312,2488643512,4436749960,2159888520,366370040,8],p [bY,A,y,bW,t,bh,e,d,c,bm,bZ,g,fr,b,o,bt,bJ] [-939392617,565200802,2161011896,824332590,2398398084,76932024,13382712508,1508818524,354383188,146572132,185640156,679120954,54955506,2218374980,514743458,2161075896,4],p [bY,t,bh,e4,e,d,l,x,c,bm,bZ,g,bE,b,o,b3,bJ] [-18787852340,75819078120,1538640480,696245911,267654250160,6125415140,92248941280,4657928475,7087663760,2931442640,3712803120,24886435120,402864209,44367499600,21598885200,39191595830,80],p [bY,i,t,bh,dg,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-939392617,2161011896,6208139160,76932024,54955506,13382712508,6898788952,290423272,3556526148,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4],p [bY,i,t,bh,dv,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-939392617,2161011896,4009918920,76932024,54955506,13382712508,3601458592,1389533392,259195788,354383188,146572132,185640156,1244321756,2218374980,1079944260,549555060,4],p [bY,i,t,bh,d3,e,d,l,x,c,bm,bZ,g,bE,b,o,bJ] [-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,164866518,24402124780,11879386860,44]]
@[reducible] def c19:List FQ.C:=[p [bY,i,t,bh,db,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-939392617,2161011896,4009918920,76932024,9159251,13382712508,3601458592,1389533392,442380808,354383188,146572132,185640156,1244321756,2218374980,1079944260,366370040,4],p [bY,i,t,bh,dH,e,d,l,x,c,bm,bZ,g,b,o,M,bJ] [-1878785234,4322023792,8752577920,153864048,9159251,26765425016,8668397344,2779066784,1617501696,708766376,293144264,371280312,2488643512,4436749960,2159888520,366370040,8],p [bY,t,bh,e8,e,l,c,bm,bZ,g,bE,b,o,b3,J,b8,bJ] [-18787852340,47969241680,1538640480,696245911,267654250160,69057033315,7087663760,2931442640,3712803120,24886435120,402864209,44367499600,21598885200,39191595830,35649339520,37116826185,80],p [bY,i,t,bh,dW,e,d,l,x,c,bm,bZ,g,bE,b,o,bJ] [-10333318787,22122465676,48505548600,846252264,439644048,147209837588,46760260292,15284867312,11918812158,3898215068,1612293452,2042041716,13687539316,164866518,24402124780,11879386860,44],p [bY,t,bh,dX,e,l,c,bm,bZ,g,bE,b,o,b3,J,b8,bJ] [-117424077125,285882842280,9616503000,696245911,1672839063500,423773691720,44297898500,18321516500,23205019500,155540219500,2691962784,277296872500,134993032500,243206859160,250658208440,236331700600,500],p [bY,t,bh,dY,e,l,c,bm,bZ,g,bE,b,o,b3,J,b8,bJ] [-244242080420,623600141840,20002326240,696245911,3479505252080,894260203540,92139628880,38108754320,48266440560,323523656560,5933480628,576777494800,280785507600,502528286680,463441413760,472075051740,1040],p [bY,h1,d8,eB,bh,r,j,e,c,fN,bm,bZ,e2,bE,b,V,bJ] [-4632542825,20242855380,32896955720,25655264040,384660120,11605788860,821887480,66913562540,1771915940,47433377720,732860660,928200780,12884052,255451452,11091874900,12443217560,20],p [bY,A,t,bh,e4,e,d,l,c,bm,bZ,g,bC,b,o,b3,bJ] [-14090889255,5067418085,52835666500,1153980360,421468381,200740687620,8685934390,72176572055,5315747820,2198581980,2784602340,13597408255,402864209,33275624700,11131745815,32415178440,60],p [bY,y,t,bh,dv,dP,e,l,x,c,bm,bZ,g,b,o,M,bJ] [-23484815425,36018004440,64233387080,1923300600,473523002,900364648,334567812700,52745627760,6483313220,8859579700,3664303300,4641003900,31108043900,55459374500,26998606500,31746169460,100],p [bY,y,t,bh,d3,e,d,l,x,c,bm,bZ,g,bC,b,o,bJ] [-4696963085,10805059480,22797369900,384660120,192344271,66913562540,23502843560,6947666960,16634867665,1771915940,732860660,928200780,6221608780,82433259,11091874900,5399721300,20],p [bY,A,bh,e8,j,e,d,l,U,c,bm,bZ,bC,b,b3,bt,bJ] [-14090889255,66332452205,1153980360,421468381,2465662440,200740687620,33974037250,19340905555,95335251730,5315747820,2198581980,2784602340,402864209,33275624700,32415178440,35976931260,60],p [bY,A,i,t,bh,dv,j,e,d,U,x,c,bm,bZ,b,M,bJ] [-939392617,1389533392,2161011896,4009918920,76932024,54955506,164377496,13382712508,6380525376,290423272,1648729180,354383188,146572132,185640156,2218374980,549555060,4],p [bY,A,i,t,bh,d3,j,e,d,U,x,c,bm,bZ,bC,b,bJ] [-4696963085,6947666960,10805059480,22797369900,384660120,192344271,821887480,66913562540,37398177480,1452116360,12777475145,1771915940,732860660,928200780,82433259,11091874900,20],p [bY,A,i,t,bh,dW,j,e,d,U,x,c,bm,bZ,bC,b,bJ] [-4696963085,6947666960,10805059480,22797369900,384660120,192344271,821887480,66913562540,37398177480,1452116360,12777475145,1771915940,732860660,928200780,82433259,11091874900,20],p [bY,A,bh,dX,j,e,d,l,U,c,bm,bZ,bC,b,b3,bt,bJ] [-89242298615,415188399520,7308542280,421468381,15615862120,1271357688260,205334640360,127409532960,593955665400,33666402860,13924352540,17635814820,2691962784,210745623100,205296130120,219424530360,380],p [bY,A,t,bh,dY,j,e,d,l,U,c,bm,bZ,bC,b,b3,bJ] [-187878523400,401930490060,479692416800,15386404800,421468381,32875499200,2676542501600,447367584920,740380946740,306132277720,70876637600,29314426400,37128031200,5933480628,443674996000,432202379200,800],p [bY,dU,A,y,i,df,t,bh,c,dM,bm,fE,h7,b,b8,bt,bJ] [-3822334982,536182950,6908222355,19535045510,1581404534,536182950,2003634580,461592144,2126299128,80296275048,879432792,1113840936,41094374,13310249880,3413244477,24361076060,24],p [dU,A,i,df,t,bh,e,d,l,x,c,bm,e3,lm,dn,b,bJ] [68816638,627417124,1656463386,274288508,6202270896,76932024,13382712508,9010736790,764072356,1704588216,354383188,146572132,185640156,938414573,41094374,2218374980,4],p [A,y,df,t,bh,j,e,d,c,bm,e3,lm,g,e2,b,bt,bJ] [290423272,3809677076,549555060,1116102944,76932024,34811602,13382712508,592893424,354383188,146572132,185640156,756207597,129565894,36637004,2218374980,3992926096,4],p [lp,w,i,bw,dh,r,j,f,h,dM,bV,hN,eh,f3,b,q,bd] [46410039,152224487,413788960,622160878,19233006,240574216,41094374,3345678127,27477753,1172051171,36643033,271028739,774385365,88595797,402369258,1349842078,1],p [fF,w,bw,dh,r,j,f,U,h,bV,dr,tY,f3,b,f8,q,bd] [1952034876,970269600,2698312744,76932024,2766054136,164377496,13382712508,209669232,109911012,146572132,185640156,95297243,354383188,1248105380,1506878236,3447333436,4],p [ez,w,i,bw,f,K,h,dM,bV,dr,g,eh,f3,b,bf,q,bd] [95297243,970269600,692858976,2005453768,13382712508,76932024,109911012,5410947988,146572132,185640156,164377496,3458913112,354383188,1248105380,154434752,5399368312,4],p [ez,dt,fF,w,j,f,K,d,c,h,bV,dr,b,tZ,V,gz,bd] [-389816557,1861261424,4284512048,681012272,164377496,13382712508,76932024,604083000,354383188,109911012,146572132,185640156,422506444,3591653072,2488643512,1114856264,4],p [ez,dt,w0,fF,r,j,f,K,c,h,bV,dr,b,J,V,q,bd] [337864643,1861261424,2910808800,2488643512,4706593336,164377496,13382712508,76932024,354383188,109911012,146572132,185640156,2218374980,6579391144,2488643512,2910724800,4]]
@[reducible] def c20:List FQ.C:=[p [ez,dt,r,f,K,c,h,de,bV,dr,lr,b,J,bf,q,gz,bd] [-25986457,1861261424,2523486736,13382712508,76932024,354383188,109911012,164377496,146572132,185640156,3216345712,1490672780,3668582344,2488643512,1455320400,727702200,4],p [ez,dt,d8,w,r,j,f,K,c,h,bV,dr,lr,b,V,q,bd] [95297243,1861261424,2698312744,970269600,2766054136,164377496,13382712508,76932024,354383188,109911012,146572132,185640156,3458913112,1248105380,2488643512,1940455200,4],p [dt,bn,dm,r,j,f,c,h,fG,gd,fk,b,J,d0,b8,fu,bd] [465315356,-389816557,622139878,554487456,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,554593745,1644847786,21000,727702200,727681200,1],p [dt,bn,lD,f4,r,j,f,c,h,fG,gd,fk,b,J,V,q,bd] [465315356,960025521,1349863078,622160878,1176648334,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,554593745,1644847786,622160878,1349842078,1],p [dt,bn,fY,w,j,f,c,h,fG,gd,fk,b,J,V,q,b8,bd] [465315356,95297243,691513534,242567400,41094374,3345678127,88595797,27477753,36643033,19233006,46410039,312026345,674578186,622160878,485113800,864728278,1],p [dt,d8,w,r,j,f,c,h,hU,fG,ed,gd,fk,b,V,q,bd] [930630712,1349156372,389837557,1287729825,82188748,6691356254,177191594,54955506,1729456556,73286066,95297243,38466012,92820078,719349933,1244321756,970227600,2],p [hW,dt,w,bw,dG,r,j,f,K,U,c,h,dp,wv,b,q,bd] [95297243,1861261424,970269600,2698312744,146572132,2766054136,164377496,13382712508,76932024,209669232,354383188,109911012,185640156,3458913112,1248105380,1940455200,4],p [hY,dt,lM,w,dh,r,j,f,bl,c,h,gS,b,J,V,q,bd] [95297243,1861261424,3458913112,970269600,76932024,2766054136,164377496,13382712508,146572132,354383188,109911012,185640156,1248105380,2698312744,2488643512,5399368312,4],p [eg,dN,dG,r,f,K,d,h,dp,gT,d2,dV,b,lP,V,bF,bd] [-1169512671,4875017896,439716396,5387353608,40148137524,230796072,15191532168,329733036,556920468,16198104936,354383188,493132488,6655124940,17464600800,6479665560,8732426400,12],p [eg,dN,dG,r,j,f,K,d,h,dp,gT,d2,b,lP,V,bF,bd] [-1169512671,4875017896,439716396,5387353608,493132488,40148137524,230796072,15191532168,329733036,556920468,16198104936,354383188,6655124940,17464600800,7465930536,8732426400,12],p [eg,dN,j1,dG,r,j,f,K,h,dp,gT,d2,b,J,V,q,bd] [1013593929,4875017896,8732426400,439716396,14119780008,493132488,40148137524,230796072,329733036,556920468,7465930536,354383188,6655124940,19738173432,7465930536,8732174400,12],p [eg,dN,fY,w,dG,j,f,K,h,dp,gT,d2,b,J,V,q,bd] [285891729,4875017896,8298162408,2910808800,439716396,493132488,40148137524,230796072,329733036,556920468,10376739336,354383188,3744316140,8094938232,7465930536,5821365600,12],p [eg,dN,w,dG,r,f,K,h,de,dp,lT,d2,b,J,bf,q,bd] [285891729,4875017896,2910808800,439716396,8298162408,40148137524,230796072,329733036,493132488,556920468,10376739336,354383188,3744316140,8094938232,7465930536,5821365600,12],p [dq,y,dD,bW,t,e,f,K,bl,d,c,h,g,b,o,q,b6] [424290888,44856985,629162764,314581382,389493617,54667214,9874632,8961198,27725067,395142638,46488901,15729169,157290691,701416889,128973087,269708397,1],p [dq,y,dD,bW,t,r,e,f,K,bl,d,c,h,g,b,o,b6] [424290888,314565382,629162764,314581382,389493617,269708397,54667214,9874632,8961198,27725067,664851035,46488901,15729169,157290691,701416889,128973087,1],p [dq,y,dD,bW,t,e,f,K,bl,d,c,h,g,bE,b,o,b6] [12304435752,6874826103,21841832116,7324804098,13093370873,1585349206,286364328,259874742,804026943,20629222000,1348178129,276340303,4561430039,89902799,20341089781,3740219523,29],p [dq,y,w,dD,bW,t,e,f,K,bl,d,c,g,bC,b,o,b6] [7339577500,3745252263,1143604289,9208010970,2401921825,1572636349,437337712,78997056,71689584,221800536,8035329469,371911208,1258325528,62916676,4467730823,1031784696,8],p [bH,lV,i,t,D,e,d,x,c,h,F,bK,g,fP,b,o,b6] [-365799351,157290691,6808356698,1962400527,9874632,54667214,10304456171,1415632219,46488901,15729169,8961198,27725067,157290691,157290691,701416889,128973087,1],p [bH,y,i,D,e,d,l,c,F,bK,g,e2,b,o,M,eK,b6] [-3356013379,8134124608,1086660500,118495584,656006568,4076366136,1887476304,557866812,107534376,332700804,1887488292,62916676,8417002668,1547677044,7505173824,8448923964,12],p [bH,i,t,D,e,d,l,x,c,F,bK,g,fl,b,o,b3,b6] [-259727628,1064922448,1722737374,19749264,109334428,3338410654,314579384,393265221,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,157291690,2],p [bH,dU,y,t,D,dg,e,d,x,c,F,bK,g,b,o,M,b6] [-129863481,111,611107735,861366689,9874632,7864529,54667214,1747848952,1161641986,46488901,8961198,27725067,157290691,701416889,128973087,78645179,1],p [bH,i,t,D,dP,e,d,l,c,F,bK,g,b,o,M,b8,b6] [-259727628,907630758,464403854,19749264,15729169,109334428,979035304,157323690,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,471839074,2],p [bH,i,bW,t,D,d3,e,d,l,x,c,F,bK,g,b,o,b6] [-259727628,1222214138,235937535,1250862304,19749264,15729169,109334428,2866535584,78641849,629202756,92977802,17922396,55450134,314581382,1402833778,257946174,2],p [bH,i,t,D,db,e,d,l,x,c,F,bK,g,b,o,M,b6] [-1558365768,7333284828,6561423684,118495584,15729169,656006568,15311713224,1887476304,1258549496,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,12]]
@[reducible] def c21:List FQ.C:=[p [bH,i,t,D,dH,e,d,l,x,c,F,bK,g,b,o,M,b6] [-3116731536,14666569656,14381180888,236991168,15729169,1312013136,33140093488,3774952608,3775432512,1115733624,215068752,665401608,3774976584,16834005336,3095354088,629166760,24],p [bH,y,t,D,e,d,l,c,F,bK,g,dc,b,o,b3,b8,b6] [-259727628,435755688,464403854,19749264,109334428,507160234,1143600293,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,471875070,429312611,2],p [bH,i,t,D,dg,e,d,x,c,F,bK,g,dc,b,o,M,b6] [-2597276280,12222121400,17227293820,197492640,157290691,1093344280,34956863600,11010653385,929778020,179223960,554501340,3145813820,999,14028337780,2579461740,1572936880,20],p [bH,y,t,D,dP,e,d,l,c,F,bK,g,b,o,M,bt,b6] [-259727628,907630758,28612170,19749264,15729169,109334428,107451936,629162764,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,435791684,2],p [bH,y,i,D,d3,e,d,l,c,F,bK,g,dc,b,o,bt,b6] [-519455256,1951131701,178713195,39498528,15729169,218668856,415038572,943742148,185955604,35844792,110900268,629162764,15729169,2805667556,515892348,2187141228,4],p [bH,y,D,db,e,d,l,x,c,F,bK,g,b,o,M,bt,b6] [-1558365768,7333284828,118495584,15729169,656006568,2188865856,1887476304,2030410640,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,6561423684,12],p [bH,y,i,bW,t,D,e,d,l,c,F,bK,g,fr,b,o,b6] [-259727628,78609849,1143604289,235937535,1250862304,19749264,109334428,2866535584,78641849,92977802,17922396,55450134,314581382,15729169,1402833778,257946174,2],p [bH,A,t,D,e4,j,e,l,U,c,F,bK,bE,b,b3,b8,b6] [-1298638140,1637621315,626768510,98746320,12088192,283176040,546672140,6745497785,129428810,464889010,89611980,277250670,66557653,7014168890,5445494160,3839002300,10],p [bH,i,t,D,dg,e,d,x,c,F,bK,g,bE,b,o,M,b6] [-1298638140,6111060700,8613566990,98746320,78644846,546672140,17478281950,5505224295,464889010,89611980,277250670,1572906910,999,7014168890,1289730870,786528380,10],p [bH,y,t,D,dv,e,d,l,x,c,F,bK,g,b,o,M,b6] [-259727628,1222214138,1093570614,19749264,15729169,109334428,2551952204,314579384,1379541824,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,2],p [bH,i,t,D,d3,e,d,l,x,c,F,bK,g,bE,b,o,b6] [-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,47187507,15431171558,2837407914,22],p [bH,A,t,D,gK,j,e,l,U,c,F,bK,bE,b,b3,b8,b6] [-1298638140,2000267075,143240830,98746320,24176384,283176040,546672140,6322411065,854720330,464889010,89611980,277250670,54469461,7014168890,5082848400,3899443260,10],p [bH,y,t,D,dg,gK,e,d,x,c,F,bK,g,b,o,M,b6] [-2597276280,12222121400,17227293820,197492640,157290691,999,1093344280,34956863600,23232799760,929778020,179223960,554501340,3145813820,14028337780,2579461740,1572936880,20],p [bH,y,i,t,D,dP,e,d,l,c,F,bK,g,b,o,M,b6] [-259727628,471839074,435791684,464403854,19749264,15729169,109334428,979035304,629162764,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,2],p [bH,i,t,D,db,e,d,l,c,F,bK,g,b,o,M,bt,b6] [-1558365768,7333284828,5302874188,118495584,15729169,656006568,12794614232,1887476304,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,1258549496,12],p [bH,i,t,D,dW,e,d,l,x,c,F,bK,g,bE,b,o,b6] [-2857003908,12972480448,13287610274,217241904,125833352,1202678708,30116266214,3460373224,4325917431,1022755822,197146356,609951474,3460395202,47187507,15431171558,2837407914,22],p [bH,A,t,D,dX,j,e,l,U,c,F,bK,bE,b,b3,b8,b6] [-32465953500,50973732235,2613965390,2468658000,48352768,7079401000,13666803500,156005283985,23302118970,11622225250,2240299500,6931266750,1676029517,175354222250,136016472080,104376350940,250],p [bH,i,t,D,dg,dX,e,d,x,c,F,bK,g,b,o,M,b6] [-2597276280,12222141380,17227293820,197492640,157289692,333,1093344280,34956903560,11010665040,929778020,179223960,554501340,3145813820,14028337780,2579461740,1572910240,20],p [bH,i,t,D,dv,e,d,l,c,F,bK,g,b,o,M,bt,b6] [-259727628,1222214138,936242928,19749264,15729169,109334428,2237296832,314579384,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,157327686,2],p [bH,A,t,D,dY,j,e,l,U,c,F,bK,bE,b,b3,b8,b6] [-16882295820,26003471975,1862130790,1283702160,12088192,3681288520,7106737820,81345170405,11111364290,6043557130,1164955740,3604258710,877337681,91184195570,70670542160,54440101900,130],p [bH,i,t,D,dg,dY,e,d,x,c,F,bK,g,b,o,M,b6] [-5194552560,24444282760,34454614280,394985280,314579384,333,2186688560,69913860400,22021356720,1859556040,358447920,1109002680,6291627640,28056675560,5158923480,3145807160,40],p [bH,i,t,D,dv,e,d,l,x,c,F,bK,g,b,o,M,b6] [-259727628,1222214138,1093570614,19749264,15729169,109334428,2551952204,314579384,157327686,92977802,17922396,55450134,314581382,1402833778,257946174,157291690,2],p [bH,A,D,e4,r,j,e,d,l,U,c,F,bK,b,M,dL,b6] [-259727628,621659548,19749264,15729169,500523236,56635208,109334428,71332554,1101073830,614156332,92977802,17922396,55450134,1402833778,157291690,1722737374,2],p [bH,A,y,D,e8,j,e,l,U,c,F,bK,b,M,b8,dL,b6] [-259727628,364379819,128643524,19749264,15729169,56635208,109334428,600550594,99596874,92977802,17922396,55450134,1402833778,157291690,443219585,1093570614,2]]
@[reducible] def c22:List FQ.C:=[p [bH,A,dm,D,dW,j,e,e0,l,U,c,F,bK,b,b8,dL,b6] [-259727628,428701581,28648166,19749264,15729169,56635208,109334428,471875070,471907070,256888564,92977802,17922396,55450134,1402833778,164309801,1722737374,2],p [bH,A,y,D,dX,j,e,l,U,c,F,bK,b,M,b8,dL,b6] [-1558365768,2186278914,771861144,118495584,15729169,339811248,656006568,3917886944,597581244,557866812,107534376,332700804,8417002668,629166760,2344734130,6561423684,12],p [bH,A,y,D,dY,j,e,l,U,c,F,bK,b,M,b8,dL,b6] [-3116731536,5001724588,285388768,236991168,15729169,679622496,1312013136,7835773888,2453496008,1115733624,215068752,665401608,16834005336,629166760,5318635020,14381180888,24],p [bH,A,bW,t,D,j,e,d,l,U,c,F,bK,bC,b,b3,b6] [-259727628,1300823987,60586154,28648166,19749264,56635208,109334428,1801541144,1397597519,1972485210,92977802,17922396,55450134,15729169,1402833778,1222214138,2],p [bH,i,t,D,dg,e,d,x,c,F,bK,g,bC,b,o,M,b6] [-1298638140,6111070690,8613586970,98746320,78644846,546672140,17478331900,5505244275,464889010,89611980,277250670,1572906910,999,7014168890,1289730870,786518390,10],p [bH,y,t,D,dP,e,d,l,x,c,F,bK,g,b,o,M,b6] [-259727628,907630758,464403854,19749264,15729169,109334428,979035304,629162764,435791684,92977802,17922396,55450134,314581382,1402833778,257946174,471875070,2],p [bH,i,t,D,d3,e,d,l,x,c,F,bK,g,bC,b,o,b6] [-2597276280,12222141380,12508623040,197492640,110104183,1093344280,28665355840,3145793840,4168589745,929778020,179223960,554501340,3145813820,47187507,14028337780,2579461740,20],p [bH,A,y,t,D,j,e,d,l,U,c,F,bK,bC,b,b3,b6] [-259727628,1058479371,121172308,149820474,19749264,56635208,109334428,1680368836,1458183673,1487795978,92977802,17922396,55450134,15729169,1402833778,1101041830,2],p [bH,i,t,D,dW,e,d,l,x,c,F,bK,g,bC,b,o,b6] [-2597276280,12222141380,12508623040,197492640,110104183,1093344280,28665355840,3145793840,4168589745,929778020,179223960,554501340,3145813820,47187507,14028337780,2579461740,20],p [bH,A,y,t,D,e,l,c,F,bK,g,bC,b,o,b3,b8,b6] [-259727628,218294953,121172308,149820474,19749264,109334428,1458183673,92977802,17922396,55450134,96286429,15729169,1402833778,39651221,1101041830,840184418,2],p [bH,y,i,D,db,e,d,l,c,F,bK,g,b,o,M,bt,b6] [-1558365768,5302874188,2030410640,118495584,15729169,656006568,2188865856,1887476304,557866812,107534376,332700804,1887488292,8417002668,1547677044,629166760,6561423684,12],p [bH,dU,A,i,df,t,D,e,d,l,x,c,F,bK,dn,b,b6] [-278623030,17299536,111647053,1003499642,88093546,1836109786,19749264,109334428,4129703704,165141527,627732387,92977802,17922396,55450134,14158802,1402833778,2],p [bH,dU,A,y,df,t,D,d,l,x,c,bS,F,j2,h7,b,b6] [-1048750892,146273622,1753030671,9872191996,146273622,7278734988,118495584,22937577964,587323305,10601523289,557866812,656006568,107534376,332700804,14158802,8417002668,12],p [y,i,D,e,d,l,c,F,fp,fq,g,e2,b,o,M,eK,b6] [8134124608,1086660500,118495584,656006568,4076366136,1887476304,557866812,107534376,332700804,3356013379,1887488292,62916676,8417002668,1547677044,7505173824,8448923964,12],p [i,t,D,e,d,x,c,F,fp,fq,g,e2,fl,b,o,M,b6] [3055545335,4306833445,49373160,273336070,8739255860,983152230,232444505,44805990,138625335,649317405,786453455,333,39322423,3507084445,644865435,393219235,5],p [y,t,D,e,d,l,c,F,fp,fq,g,dc,b,o,M,bt,b6] [907630758,421841395,19749264,109334428,893910386,629162764,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,471875070,42562459,2],p [y,i,bW,t,D,e,d,l,c,F,fp,fq,g,fr,b,o,b6] [78609849,1143604289,235937535,1250862304,19749264,109334428,2866535584,78641849,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,2],p [A,y,D,e,d,l,c,F,fp,fq,g,e2,bE,b,o,M,b6] [32680032245,167152697970,2962389600,16400164200,103902288160,14506875355,13946670300,2688359400,8317520100,38135329670,14507175055,164762906,2112230991,210425066700,6011893855,166507035690,300],p [y,i,t,D,e,d,l,c,F,fp,fq,g,bC,b,o,M,b6] [1179651679,42562459,149820474,19749264,109334428,664451924,314579384,92977802,17922396,55450134,259727628,314581382,15729169,1402833778,257946174,1101041830,2],p [dU,A,i,df,t,D,e,d,l,x,c,F,fp,fq,dn,b,b6] [17299536,111647053,1003499642,88093546,1836109786,19749264,109334428,4129703704,165141527,627732387,92977802,17922396,55450134,278623030,14158802,1402833778,2],p [dU,y,e7,w,dD,bW,D,j,e,d,c,F,eA,b,V,q,b6] [188750028,6215727092,332700804,2250057904,11106318836,5647534432,118495584,339811248,656006568,10071539736,557866812,107534376,2576792173,6166944764,3774976584,2044230868,12],p [y,e7,w,dD,bW,D,j,e,d,c,F,eA,dc,b,V,q,b6] [3573226700,332700804,1872557848,14126319284,5647534432,118495584,339811248,656006568,5919039120,557866812,107534376,2576792173,94375014,6544444820,3774976584,4403606218,12],p [y,e7,w,dD,bW,D,j,e,d,c,F,eA,bE,b,V,q,b6] [700398910,55450134,364523538,2616539364,679102922,19749264,56635208,109334428,1301089900,92977802,17922396,521218848,15729169,1038310240,629162764,629073243,2],p [y,e7,w,dD,bW,D,j,e,d,c,F,eA,bC,b,V,q,b6] [4831560220,332700804,2501724608,15384652804,4389200912,118495584,339811248,656006568,9694039680,557866812,107534376,3205958933,94375014,5915278060,3774976584,3145272698,12]]
@[reducible] def c23:List FQ.C:=[p [y,e7,D,e,c,h,em,ex,F,eA,dn,b,gM,J,d0,q,b6] [4672116284,554501340,197492640,1093344280,929778020,1998,23518941440,1572906910,179223960,1941514275,314581382,14028337780,691973448,3901915336,26664755260,7836156786,20],p [q1,w,i,bR,f,d,h,bS,bx,g,eh,du,b,d0,bf,q,bT] [27725067,73721473,359438367,9874632,54667214,225622678,15729169,590368087,8961198,28317604,388302855,46488901,627695416,168329198,89616976,172743807,1],p [w,i,bR,f,d,h,bS,bx,dQ,g,q2,eh,du,b,bf,q,bT] [778987234,2156630202,59247792,328003284,2700369652,94375014,4215525314,53767188,166350402,169905624,82185803,2666475526,278933406,3429514100,1547677044,1036462842,6],p [gU,w,i,f,K,d,h,bS,bx,dQ,g,eh,du,b,bf,q,bT] [82185803,778987234,2156630202,328003284,59247792,2700369652,94375014,4215525314,53767188,166350402,169905624,2666475526,278933406,3429514100,1547677044,1036462842,6],p [dl,w,W,j,f,d,l,c,h,dB,qb,ed,qc,gf,b,b8,bT] [698179572,307307814,299135214,84952812,164001642,571004939,43999055,139466703,47187507,471872073,26883594,82185803,29623896,83175201,1796942853,817366635,3],p [lV,i,t,D,e,d,x,c,h,bp,F,B,g,fP,b,o,b4] [1724291292,71361871064,19288427924,193678348,400,102976042192,15518685628,1066004552,111631832,3290118711,60203120,60894784,1724291292,1724291292,1732263932,1401738200,4],p [A,y,D,j,e,d,U,c,bp,F,B,e2,b,M,eK,q,b4] [3498396396,3528614670,290517522,483829638,600,81380382,1823918916,1599006828,1924770217,90304680,91342176,55815916,2598395898,5579988726,6417227466,934959736,6],p [i,t,D,e,d,l,x,c,bp,F,B,g,fl,b,o,b3,b4] [677932300,5394469964,193678348,400,3387869188,2332264264,179515956,1066004552,399695287,60203120,60894784,1724291292,55815916,1732263932,1401738200,558159160,4],p [y,t,D,dg,e,d,l,x,c,bp,F,B,g,b,o,M,b4] [1236091460,5394469964,193678348,55815916,400,3946028348,1215945944,3927323636,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4],p [A,i,t,D,dP,j,e,d,l,U,c,bp,F,B,b,M,b4] [2890359424,119773140,929196684,193678348,55815916,322553092,400,796200636,558223160,2332136264,1066004552,399695287,60203120,60894784,1732263932,1674477480,4],p [i,bW,t,D,d3,e,d,l,x,c,bp,F,B,g,b,o,b4] [1236091460,837238740,3719992484,193678348,55815916,400,1713391708,1495025524,1016754696,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,4],p [A,i,t,D,db,j,e,d,U,x,c,bp,F,B,b,M,b4] [6996792792,3708274380,9485499972,581035044,27907958,967659276,1200,15784805748,3647837832,5581783600,3198013656,1199085861,180609360,182684352,5196791796,1116318320,12],p [A,i,t,D,dH,j,e,d,U,x,c,bp,F,B,b,M,b4] [6996792792,3708274380,10601818292,581035044,13953979,967659276,1200,18017442388,3647837832,6698101920,3198013656,1199085861,180609360,182684352,5196791796,558159160,12],p [t,D,e4,e,l,x,c,bp,F,B,g,dc,b,o,b3,bt,b4] [7740036890,387356696,77735217,800,7376257728,808213639,2132009104,799390574,120406240,121789568,3448582584,33896615,3464527864,2803476400,1794250620,337173838,8],p [A,t,D,e8,e,l,c,bp,F,B,g,dc,b,o,b3,d7,b4] [1994882672,4967802048,387356696,77735217,800,6936079396,2132009104,799390574,120406240,121789568,1453699912,33896615,3464527864,808593728,1794250620,1523842871,8],p [A,t,D,dW,e,l,c,bp,F,B,g,dc,b,o,b3,d7,b4] [3989765344,9935604096,774713392,77735217,1600,12317454452,4264018208,1598781148,240812480,243579136,2907399824,145528447,6929055728,1617187456,2033796900,3436361827,16],p [A,t,D,dX,e,l,c,bp,F,B,g,dc,b,o,b3,d7,b4] [14521441708,30736008972,2517818524,77735217,5200,42752459564,13858059176,5196038731,782640560,791632192,7894345088,259195606,22519431116,3701154892,10885276860,9321964534,52],p [A,t,D,dY,e,l,c,bp,F,B,g,dc,b,o,b3,d7,b4] [3989765344,9935604096,774713392,11105031,1600,13427957552,4264018208,1598781148,240812480,243579136,2907399824,90003292,6929055728,1617187456,3144300000,3158736052,16],p [i,t,D,dg,e,l,x,c,bp,F,B,g,b,o,M,bt,b4] [1236091460,3421455790,193678348,55815916,400,1215945944,718218002,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,1973014174,4],p [i,t,D,dv,dP,e,l,c,bp,F,B,g,b,o,M,d7,b4] [27916919560,73075099220,4841958700,1246129553,149268347,10000,61291973540,26650113800,9992382175,1505078000,1522369600,43107282300,43306598300,35043455000,16939345940,22413803480,100],p [i,t,D,d3,e,d,l,c,bp,F,B,g,dc,b,o,d7,b4] [677932300,3161833324,193678348,27907958,400,38914228,2890423424,1066004552,399695287,60203120,60894784,1724291292,27907958,1732263932,1401738200,797262574,4],p [i,t,D,db,e,d,l,c,bp,F,B,g,b,o,M,d7,b4] [3708274380,9485499972,581035044,27907958,1200,1791220164,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,1415009192,12],p [i,t,D,dH,e,d,l,c,bp,F,B,g,b,o,M,d7,b4] [3708274380,10601818292,581035044,13953979,1200,4023856804,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,298690872,12],p [A,t,D,r,j,e,d,U,c,bp,F,B,dc,b,hL,q,b4] [3448582584,929196684,193678348,1554704340,322553092,400,1792873816,3448582584,1066004552,399695287,60203120,60894784,55815916,1732263932,1674477480,837174740,4]]
@[reducible] def c24:List FQ.C:=[p [y,bW,t,D,e,d,l,c,bp,F,B,g,fr,b,o,b8,b4] [1236091460,837238740,3719992484,193678348,400,1713391708,1236155460,1066004552,399695287,60203120,60894784,1724291292,55815916,1732263932,1401738200,258870064,4],p [t,D,e4,e,d,l,x,c,bp,F,B,g,bE,b,o,b3,b4] [17510286056,774713392,189367049,1600,3382492252,14752515456,5171987229,4264018208,1598781148,240812480,243579136,6897165168,33896615,6929055728,5606952800,4605399690,16],p [i,t,D,dg,e,d,l,x,c,bp,F,B,g,b,o,M,b4] [1236091460,5394469964,193678348,55815916,400,3946028348,1215945944,2691232176,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4],p [i,t,D,dv,e,d,l,c,bp,F,B,g,b,o,M,b8,b4] [1236091460,3161833324,193678348,55815916,400,597073388,1674541480,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,657722784,4],p [i,t,D,d3,e,d,l,x,c,bp,F,B,g,bE,b,o,b4] [11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,44],p [y,t,D,db,e,d,x,c,bp,F,B,g,b,o,M,b8,b4] [3708274380,9485499972,581035044,27907958,1200,1791220164,9290057980,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,6996792792,12],p [y,t,D,dH,e,c,bp,F,B,g,b,o,M,J,b8,bt,b4] [3708274380,195441992,581035044,13953979,1200,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,16788895796,6996792792,10406376300,12],p [t,D,e8,gK,e,l,c,bp,F,B,g,b,o,b3,J,b8,b4] [4967802048,387356696,77735217,33896615,800,6259651900,2132009104,799390574,120406240,121789568,3448582584,3464527864,2803476400,1794250620,3989765344,2671310168,8],p [y,t,D,dv,dP,e,l,c,bp,F,B,g,b,o,M,J,b4] [15649528520,41643813100,2905175220,692646571,144592169,6000,37875807340,15990068280,5995429305,903046800,913421760,25864369380,25983958980,21026073000,11264230780,5503116080,60],p [i,t,D,d3,e,d,l,c,bp,F,B,g,bE,b,o,bt,b4] [11922528580,37270764328,2130461828,446527328,4400,9874525316,25654906904,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,1974675516,44],p [y,t,D,db,e,d,l,x,c,bp,F,B,g,b,o,M,b4] [3708274380,9485499972,581035044,27907958,1200,1791220164,6996792792,2293265188,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,12],p [y,i,t,D,dH,e,d,l,c,bp,F,B,g,b,o,M,b4] [298690872,3409583508,10601818292,581035044,13953979,1200,4023856804,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,558159160,12],p [i,t,D,dW,e,d,l,x,c,bp,F,B,g,bE,b,o,b4] [11922528580,39245439844,2130461828,446527328,4400,13823876348,25654906904,1974675516,11726050072,4396648157,662234320,669842624,18967204212,167447748,19054903252,15419120200,44],p [t,D,dX,e,l,c,bp,F,B,g,bE,b,o,b3,J,b8,b4] [58310184620,4841958700,189367049,10000,75056000230,26650113800,9992382175,1505078000,1522369600,43107282300,259195606,43306598300,35043455000,28310330440,57446748760,39871267250,100],p [y,t,D,dg,e,d,x,c,bp,F,B,g,b,o,M,b8,b4] [1236091460,5394469964,193678348,55815916,400,3946028348,5143269580,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,1215945944,4],p [y,i,t,D,db,e,d,l,c,bp,F,B,g,b,o,M,b4] [1415009192,2293265188,9485499972,581035044,27907958,1200,1791220164,6996792792,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,12],p [t,D,dY,e,l,c,bp,F,B,g,bE,b,o,b3,J,b8,b4] [129162853248,10071274096,189367049,20800,159600834180,55432236704,20784154924,3130562240,3166528768,89663147184,630023044,90077724464,72890386400,57976525480,103733898944,77629958508,208],p [y,t,D,dg,e,c,bp,F,B,g,b,o,M,J,b8,bt,b4] [1236091460,251200384,193678348,55815916,400,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,6340510812,1215945944,5143269580,4],p [h1,d8,eB,D,r,j,e,O,c,fN,bp,F,B,bE,b,V,b4] [4465273280,6962684720,5214954008,193678348,2483901024,322553092,400,1303439956,1066004552,9959370868,399695287,60203120,60894784,55815916,1732263932,3448582584,4],p [A,D,e4,r,j,e,l,U,x,c,bp,F,B,b,M,dL,b4] [4039501520,193678348,55815916,4158378504,322553092,400,2570914388,4630420456,1336263732,1066004552,399695287,60203120,60894784,1732263932,558159160,5394469964,4],p [A,dm,D,e8,j,e,l,U,x,c,bp,F,B,b,M,dL,b4] [3481342360,1925741864,193678348,55815916,322553092,400,87013364,5439844000,1587528116,1066004552,399695287,60203120,60894784,1732263932,558159160,3161833324,4],p [A,D,dW,r,j,e,e0,l,U,x,c,bp,F,B,b,dL,b4] [3481342360,193678348,55815916,2483901024,322553092,400,1674477480,896436908,3514102136,778104572,1066004552,399695287,60203120,60894784,1732263932,5394469964,4],p [A,dm,D,dX,j,e,l,U,x,c,bp,F,B,b,M,dL,b4] [10444027080,5777225592,581035044,27907958,967659276,1200,261040092,16319532000,5320743508,3198013656,1199085861,180609360,182684352,5196791796,1116318320,9485499972,12],p [A,dm,D,dY,j,e,l,U,x,c,bp,F,B,b,M,dL,b4] [10444027080,6893543912,581035044,13953979,967659276,1200,261040092,17435850320,6437061828,3198013656,1199085861,180609360,182684352,5196791796,558159160,10601818292,12]]
@[reducible] def c25:List FQ.C:=[p [t,D,e4,e,d,l,x,c,bp,F,B,g,bC,b,o,b3,b4] [12793748392,581035044,133551133,1200,2028419964,11742318892,3158687353,3198013656,1199085861,180609360,182684352,5172873876,33896615,5196791796,4205214600,3708274380,12],p [A,y,t,D,dP,j,e,d,l,U,c,bp,F,B,b,M,b4] [2770586284,119773140,929196684,193678348,55815916,322553092,400,556654356,677996300,2092589984,1066004552,399695287,60203120,60894784,1732263932,1674477480,4],p [y,t,D,d3,e,d,l,x,c,bp,F,B,g,bC,b,o,b4] [6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,7496656450,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20],p [i,t,D,db,e,d,l,c,bp,F,B,g,b,o,M,b8,b4] [3708274380,9485499972,581035044,27907958,1200,1791220164,5581783600,3198013656,1199085861,180609360,182684352,5172873876,5196791796,4205214600,1116318320,1415009192,12],p [A,y,t,D,dH,j,e,U,x,c,bp,F,B,b,M,bt,b4] [6996792792,3708274380,1593097098,581035044,13953979,967659276,1200,3647837832,1397655106,3198013656,1199085861,180609360,182684352,5196791796,558159160,9008721194,12],p [A,t,D,e8,j,e,d,l,c,bp,F,B,g,bC,b,b3,b4] [4854380627,7451703072,581035044,133551133,649166027,1200,3724113238,9558960925,3198013656,1199085861,180609360,182684352,318493249,33896615,5196791796,3708274380,12],p [y,i,t,D,dv,e,d,l,c,bp,F,B,g,b,o,M,b4] [657722784,578368676,3161833324,193678348,55815916,400,597073388,2332264264,1066004552,399695287,60203120,60894784,1724291292,1732263932,1401738200,558159160,4],p [i,t,D,d3,e,d,l,c,bp,F,B,g,bC,b,o,bt,b4] [6180457300,17283763270,968391740,195355706,2000,5934560240,11661321320,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,1316199150,20],p [y,t,D,dW,e,d,l,x,c,bp,F,B,g,bC,b,o,b4] [6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,7496656450,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20],p [A,t,D,dX,e,l,c,bp,F,B,g,bC,b,o,b3,b8,b4] [1138021476,2343320884,193678348,7029007,400,3127745250,1066004552,399695287,60203120,60894784,586269816,13641874,1732263932,263716724,1236091460,538680458,4],p [i,t,D,d3,e,d,l,x,c,bp,F,B,g,bC,b,o,b4] [6180457300,18599962420,968391740,195355706,2000,8566958540,11661321320,1316199150,5330022760,1998476435,301015600,304473920,8621456460,83723874,8661319660,7008691000,20],p [A,t,D,dY,e,l,c,bp,F,B,g,bC,b,o,b3,b8,b4] [39897653440,99356040960,7747133920,133551133,16000,128343153220,42640182080,15987811480,2408124800,2435791360,29073998240,630023044,69290557280,16171874560,49443658400,23937080700,160],p [A,y,t,D,dg,e,x,c,bp,F,B,g,b,o,M,bt,b4] [1215945944,1236091460,2205509846,193678348,55815916,400,1954309462,1066004552,399695287,60203120,60894784,508345348,1732263932,185792256,558159160,3188960118,4],p [dU,A,df,t,D,e,d,l,x,c,bp,F,B,dB,dn,b,b4] [30993559,187550362,434184924,7255734092,193678348,400,8358069112,1042020347,2383435790,1066004552,709905975,60203120,60894784,482272179,80638273,1732263932,4],p [w,dD,bW,D,r,e,c,h,F,bz,g,e9,b,o,J,q,b4] [2045515004,24782525512,12391262756,581035044,10393478480,1200,3198013656,334895496,180609360,182684352,5172873876,4040093459,3151276792,4205214600,12705994144,16482100764,12],p [w,dD,bW,D,r,e,c,F,bz,g,e9,dc,b,o,J,q,b4] [867891388,10307425424,4316473972,193678348,748118248,400,1066004552,60203120,60894784,1724291292,1393211083,55815916,864372544,1401738200,3491119168,5214954008,4],p [w,dD,bW,D,r,e,c,F,bz,g,e9,bE,b,o,J,q,b4] [3161833324,33713072072,10158626116,581035044,1128036424,1200,3198013656,180609360,182684352,5172873876,5156411779,167447748,2034958472,4205214600,8240720864,15644862024,12],p [w,dD,bW,D,r,e,c,F,bz,g,e9,bC,b,o,J,q,b4] [3719992484,33154912912,10716785276,581035044,11718104,1200,3198013656,180609360,182684352,5172873876,5295951569,167447748,1476799312,4205214600,6008084224,15644862024,12],p [D,r,e,O,c,em,ex,F,bz,e9,dn,b,gM,J,d0,q,b4] [96839174,113563282,200,607972972,533002276,3813553302,279079580,30101560,30447392,157046295,55815916,866131966,61987118,3481342360,4979685434,2467937214,2],p [D,dj,r,e,c,ex,F,bz,j7,dn,g9,b,J,bf,q,dL,b4] [96839174,4979685434,113563282,200,533002276,279079580,30101560,30447392,157046295,55815916,61987118,866131966,3481342360,1290106368,2467937214,4371712462,2],p [D,dj,r,e,c,ex,F,bz,gm,gn,dn,g9,b,J,bf,dL,b4] [193678348,5023496440,5163000992,400,1066004552,558159160,60203120,60894784,4935874428,919876017,111631832,123974236,1732263932,6962684720,2580212736,8743424924,4],p [w,i,W,bw,bR,j,f,U,h,bS,bx,e9,fC,fL,du,b,bP] [2045515004,1927361736,70422540,10708209868,581035044,967659276,1200,362462116,334895496,19634112328,180609360,4040093459,12391262756,182684352,3198013656,3151276792,12],p [j3,w,W,bw,bR,hP,r,f,h,bS,qk,bx,g,du,b,f8,bP] [4225142404,2045515004,4295564944,8410429200,581035044,146010047,14689043424,1200,334895496,3017707168,182684352,180609360,967659276,3198013656,3151276792,8166120352,12],p [dl,bn,w,r,f,l,x,c,h,e5,dB,g,qb,xs,qc,b,bP] [2086606710,-146010047,511378751,1547065970,300,458262771,17605635,799503414,83723874,1588249268,1051303650,241914819,45152340,45671088,145258761,787819198,3]]
@[reducible] def c26:List FQ.C:=[p [gj,dl,xy,w,bR,r,j,f,x,c,h,h0,bx,b,J,V,bP] [-146010047,8346426840,12391262756,2045515004,581035044,10393478480,967659276,1200,70422540,3198013656,334895496,182684352,180609360,3151276792,12705994144,10345747752,12],p [dq,y,dD,bW,t,r,e,f,K,bl,c,h,g,b,o,q,bb] [483160008,273856306,590861972,295430986,141222447,132636859,64197625,18414465,8865367,4190061,70989115,10863650,147715493,713350792,120339825,21558680,1],p [dq,y,dD,bW,t,e,f,K,bl,d,c,h,g,bE,b,o,bb] [14011640232,7282071769,19190937708,7539528334,5123421223,1861731125,534019485,257095643,121511769,1396179415,2058684335,212248824,4283749297,51398513,20687172968,3489854925,29],p [dq,y,w,dD,bW,e,f,K,bl,d,c,h,g,bC,b,o,bb] [55262356518,27542247336,6578889333,63020294840,19522922695,4301240875,1233769155,593979589,280734087,16585624268,4756270705,42880280,9896938031,342492135,41215613731,8062768275,67],p [y,bq,e,d,l,x,c,bX,br,B,g,h7,b,o,M,eK,bb] [11037372364,220973580,770371500,4361757964,937895832,5797723168,851869380,1380611645,106384404,50280732,2033313516,43454600,8560209504,2747715900,4301945364,4301945364,12],p [A,y,bW,bq,j,e,d,l,U,c,bX,br,B,fl,b,b3,bb] [797235316,21721300,467131947,36828930,54751336,128395250,286316532,977749497,1003608660,141978230,87066384,17730734,8380122,10863650,1426701584,1042900394,2],p [y,t,bq,dg,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [532310847,467131947,18414465,5431825,64197625,801637041,78157986,834396611,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1],p [A,y,t,bq,dP,e,l,x,c,bX,br,B,g,b,o,M,bb] [67454959,847348694,65171894,36828930,10863650,128395250,523407013,432610181,141978230,87066384,17730734,8380122,227976027,1426701584,173224691,325909500,2],p [y,bW,t,bq,d3,e,d,l,x,c,bX,br,B,g,b,o,bb] [532310847,81477375,304177197,18414465,5431825,64197625,584364041,105317111,671441861,70989115,43533192,8865367,4190061,147715493,713350792,120339825,1],p [A,y,bq,db,e,l,x,c,bX,br,B,g,b,o,M,bt,bb] [71971059,3193865082,110486790,5431825,385185750,1048795857,1732376543,425934690,261199152,53192202,25140366,814321899,4280104752,650067891,217273000,1499153682,6],p [y,t,bq,dH,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [6387730164,3432853364,220973580,5431825,770371500,6577822492,2241533832,6753664332,851869380,522398304,106384404,50280732,1772585916,8560209504,1444077900,217273000,12],p [A,y,t,bq,e,d,l,c,bX,br,B,g,dc,b,o,b3,bb] [116172764,260719597,32585947,18414465,64197625,1935819,505167722,70989115,43533192,8865367,4190061,31542729,5431825,713350792,4167061,162954750,1],p [i,t,bq,dg,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [532310847,467131947,18414465,5431825,64197625,801637041,78157986,302085764,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1],p [y,t,bq,dv,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [532310847,249858947,18414465,5431825,64197625,475727541,186794486,508487111,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1],p [y,t,bq,d3,e,d,l,x,c,bX,br,B,g,dc,b,o,bb] [955985194,499717894,36828930,5431825,128395250,842818582,482225472,881178597,141978230,87066384,17730734,8380122,295430986,5431825,1426701584,240679650,2],p [y,t,bq,db,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [3193865082,1499153682,110486790,5431825,385185750,2854365246,1120766916,3159559166,425934690,261199152,53192202,25140366,886292958,4280104752,722038950,217273000,6],p [y,i,bW,t,bq,e,d,l,c,bX,br,B,g,fr,b,o,bb] [105301111,427009736,81477375,304177197,18414465,64197625,584364041,105317111,70989115,43533192,8865367,4190061,147715493,5431825,713350792,120339825,1],p [A,i,bq,e4,j,e,d,l,U,c,bX,br,B,bE,b,b3,bb] [13608826525,6662851960,736578600,61562351,1095026720,2567905000,10397209990,18776656755,15400413610,2839564600,1741327680,354614680,167602440,155710649,28534031680,13072475430,40],p [A,y,bq,dg,e,l,x,c,bX,br,B,g,b,o,M,bt,bb] [132626853,1064621694,36828930,10863650,128395250,23689119,867156181,141978230,87066384,17730734,8380122,162804133,1426701584,108052797,108636500,934263894,2],p [A,i,t,bq,d3,j,e,d,U,c,bX,br,B,bE,b,bt,bb] [2054739346,5692464567,494065042,202559115,43454600,301132348,706173875,4670760143,859737846,780880265,478865112,97519037,46090671,16295475,7846858712,2688929375,11],p [A,y,i,bq,db,j,e,d,U,c,bX,br,B,b,M,bt,bb] [1120766916,412692682,2781172400,110486790,5431825,164254008,385185750,2097591714,468947916,425934690,261199152,53192202,25140366,4280104752,217273000,1499153682,6],p [i,t,bq,dH,e,d,l,x,c,bX,br,B,g,b,o,M,bb] [6387730164,3432853364,220973580,5431825,770371500,6577822492,2241533832,365934168,851869380,522398304,106384404,50280732,1772585916,8560209504,1444077900,217273000,12],p [A,y,i,bq,e8,j,e,l,U,c,bX,br,B,bE,b,b3,bb] [13126702000,15014386315,3236305685,1473157200,184687053,2190053440,5135810000,45488029460,2618925120,5679129200,3482655360,709229360,335204880,249858947,57068063360,21835586290,80],p [y,i,t,bq,dv,e,d,l,c,bX,br,B,g,b,o,M,bb] [23823736,508487111,249858947,18414465,5431825,64197625,475727541,186794486,70989115,43533192,8865367,4190061,147715493,713350792,120339825,54318250,1]]
@[reducible] def c27:List FQ.C:=[p [i,t,bq,d3,e,d,l,x,c,bX,br,B,g,bE,b,o,bb] [5692464567,3182994417,202559115,43454600,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,16295475,7846858712,1323738075,11],p [y,i,t,bq,db,e,d,l,c,bX,br,B,g,b,o,M,bb] [34305916,3159559166,1499153682,110486790,5431825,385185750,2854365246,1120766916,425934690,261199152,53192202,25140366,886292958,4280104752,722038950,217273000,6],p [i,t,bq,dW,e,d,l,x,c,bX,br,B,g,bE,b,o,bb] [5692464567,3182994417,202559115,43454600,706173875,5939140201,2054739346,634190029,780880265,478865112,97519037,46090671,1624870423,16295475,7846858712,1323738075,11],p [A,y,i,bq,dX,j,e,l,U,c,bX,br,B,bE,b,b3,bb] [25637780490,29413149120,8319481900,2946314400,61562351,4380106880,10271620000,89129188390,4006603220,11358258400,6965310720,1418458720,670409760,499717894,114136126720,42439925560,160],p [A,y,i,bq,dg,e,d,c,bX,br,B,g,b,o,M,bt,bb] [78157986,86888197,445422650,18414465,5431825,64197625,23689119,70989115,43533192,8865367,4190061,69557507,713350792,42181839,54318250,467131947,1],p [A,y,i,bq,dY,j,e,l,U,c,bX,br,B,bE,b,b3,bb] [170647126000,192416716300,44842279700,19151043600,184687053,28470694720,66765530000,587650641920,34046026560,73828679600,45274519680,9219981680,4357663440,3432853364,741884823680,282015751240,1040],p [A,i,bq,e4,j,e,d,l,U,c,bX,br,B,bC,b,b3,bb] [37525555915,19771342880,1841446500,76050553,2737566800,6419762500,37671323650,46552365265,45508013230,7098911500,4353319200,886536700,419006100,467131947,71335079200,33459741820,100],p [i,t,bq,d3,e,d,l,x,c,bX,br,B,g,bC,b,o,bb] [1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,131602753,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2],p [A,i,t,bq,db,j,e,d,U,c,bX,br,B,b,M,bt,bb] [1120766916,3193865082,412692682,110486790,5431825,164254008,385185750,2922977078,468947916,425934690,261199152,53192202,25140366,4280104752,217273000,1086461000,6],p [A,i,t,bq,dH,j,e,d,U,c,bX,br,B,b,M,bt,bb] [2241533832,6387730164,825385364,220973580,5431825,328508016,770371500,5845954156,937895832,851869380,522398304,106384404,50280732,8560209504,217273000,2607468000,12],p [A,y,i,bq,e8,j,e,l,U,c,bX,br,B,bC,b,b3,bb] [9845026500,12822408155,865610845,1104867900,76050553,1642540080,3851857500,37863906300,1964193840,4259346900,2611991520,531922020,251403660,249858947,42801047520,18250631820,60],p [i,t,bq,dW,e,d,l,x,c,bX,br,B,g,bC,b,o,bb] [1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,131602753,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2],p [A,y,i,bq,dX,j,e,l,U,c,bX,br,B,bC,b,b3,bb] [58309653470,76173943400,7475181660,6629207400,76050553,9855240480,23111145000,224901921210,10264151980,25556081400,15671949120,3191532120,1508421960,1499153682,256806285120,107982779860,360],p [A,i,t,bq,dg,e,d,c,bX,br,B,g,b,o,M,bt,bb] [78157986,532310847,86888197,18414465,5431825,64197625,197465513,70989115,43533192,8865367,4190061,69557507,713350792,42181839,54318250,380243750,1],p [A,y,i,bq,dY,j,e,l,U,c,bX,br,B,bC,b,b3,bb] [131267020000,170458438380,12048481620,14731572000,76050553,21900534400,51358100000,504852084000,26189251200,56791292000,34826553600,7092293600,3352048800,3432853364,570680633600,243341757600,800],p [y,t,bq,d3,e,d,l,x,c,bX,br,B,g,bC,b,o,bb] [1064621694,608354394,36828930,7604555,128395250,1168728082,373588972,1196224447,141978230,87066384,17730734,8380122,295430986,3259095,1426701584,240679650,2],p [dU,A,i,t,bq,e,e0,d,l,x,c,bX,br,B,dn,b,bb] [4019733,113495908,396194970,600094263,18414465,64197625,38239318,1267074112,28977806,315192056,70989115,65693578,8865367,4190061,6843917,713350792,1],p [j9,bq,r,e,c,h,br,bz,gp,g,b,o,b3,J,eK,q,bb] [2311503520,73657860,12000,256790500,283956460,43454600,35461468,16760244,433287095,590861972,2853403168,481359300,564889788,2225204800,564889788,1746549732,4],p [dU,y,w,dD,bW,bq,e,d,c,h,br,bz,g,es,b,o,bb] [4109905620,201982962756,37288652268,332914627220,168512266420,8691627480,30301279000,88563405428,33506862280,1017737180,4184453224,1977708792,69721712696,59189543235,299412921556,56800397400,472],p [y,w,dD,bW,bq,e,d,c,br,bz,g,es,dc,b,o,q,bb] [2150964688,391081394,5305063120,2163667310,110486790,385185750,377483064,425934690,53192202,25140366,886292958,757800005,32590950,3889023358,722038950,305905160,6],p [y,w,dD,bW,bq,e,d,c,br,bz,g,es,bE,b,o,q,bb] [1184118844,249858947,2924122810,810242405,55243395,192592875,514651032,212967345,26596101,12570183,443146479,473956940,16295475,1890193429,361019475,44316080,3],p [y,w,dD,i,bW,bq,e,d,c,br,bz,g,es,bC,b,o,bb] [818956616,202784798,1913203040,42880280,576373770,36828930,128395250,560373688,141978230,17730734,8380122,295430986,325024335,10863650,1223916786,240679650,2],p [y,bq,r,e,c,em,ex,br,bz,ep,es,dn,b,gM,J,d0,bb] [1216644788,73657860,130311800,256790500,283956460,2424987844,217273000,35461468,16760244,312631944,66430799,43454600,2853403168,64315728,1008560012,3172165788,4],p [y,qj,bq,e,O,c,h,ex,br,bz,ep,dn,b,J,d0,bf,bb] [876080944,82075004,55243395,192592875,452266603,212967345,32577950,65000,26596101,12570183,433766355,13000,2140052376,792822656,876713944,9449014,3]]
@[reducible] def c28:List FQ.C:=[p [bq,r,e,d,c,ex,br,bz,ep,dn,g9,b,g8,bf,q,dL,bb] [18414465,521458200,64197625,170309448,70989115,54318250,8865367,4190061,144588785,10863650,16078932,713350792,726610648,218952350,237730398,793041447,1],p [w,W,dw,f,d,h,dx,dE,g,es,fC,fM,eM,b,o,q,bL] [47074149,436650433,18414465,64197625,68645829,10863650,530049131,8865367,147715493,121773480,342505135,4190061,70989115,666276643,120339825,515348289,1],p [xZ,w,i,W,bw,dw,hP,r,f,h,qv,dE,g,eM,b,f8,bL] [375087992,94148298,36957628,217692280,481359300,36828930,6776833,66359312,128395250,21727300,8380122,17730734,54751336,141978230,1332553286,309922278,2],p [et,bn,w,W,f,l,c,h,g,jc,jd,je,b,o,J,b8,bL] [225950254,-13553666,47074149,94145298,64197625,169661981,70989115,10863650,147715493,8865367,4190061,18414465,666276643,120339825,273859306,172843154,1],p [et,d8,bn,w,i,j,f,c,h,fN,jc,jd,je,b,V,q,bL] [225950254,273859306,-13553666,47074149,94145298,27375668,64197625,70989115,10863650,342505135,8865367,4190061,18414465,666276643,295430986,78697856,1],p [fs,et,qD,w,W,dw,f,bl,c,h,de,ft,qE,b,J,V,bL] [-6776833,451900508,339323962,94148298,188290596,36828930,128395250,17730734,141978230,21727300,54751336,8380122,345686308,1332553286,547718612,590861972,2],p [fs,et,qD,w,W,dw,j,f,bl,c,h,ft,qE,b,J,V,bL] [-6776833,451900508,339323962,94148298,188290596,36828930,54751336,128395250,17730734,141978230,21727300,8380122,345686308,1332553286,547718612,590861972,2],p [d9,h6,A,d5,bj,j,d,l,O,bv,bs,qG,jh,yv,b,eC,be] [-37421831607,1597375528,48665460200,112637973636,6824070920,24548323524,112537997092,40677931784,48844661192,4595307320,4091385208,1901247768,11103614368,2396388680,42955348772,59256581528,124],p [d9,h6,A,y,d5,bj,j,d,l,O,bv,bs,yw,jh,b,eC,be] [-716511273,112858816,1631184128,1901247768,1916226972,220131320,791881404,2219654788,1741505360,1575634232,148235720,131980168,168019432,112858816,1385656412,1175535752,4],p [ds,A,y,yx,dy,bj,j,bl,d,O,bv,bs,yz,qH,b,h8,be] [-1147022081,1341230800,1165928834,165298980,2726243830,220131320,791881404,398995100,2689761894,1575634232,148235720,131980168,42004858,23617986,1385656412,3174301374,4],p [ds,A,y,bj,j,d,U,O,h,bv,bs,qH,b,dz,yA,q,be] [-2883116123,3704728440,3359736324,330196980,1187822106,604570434,2011846200,2363451348,252029148,222353580,197970252,56429408,2078484618,5484085206,6330526326,995664722,6],p [d9,y,jj,d5,bj,j,d,l,O,bv,bs,bk,yD,b,b3,bG,be] [-1055087721,238686788,154127594,5040683856,220131320,791881404,2415051160,2932201742,1575634232,148235720,131980168,1799203560,56429408,1385656412,872549268,1631184128,4],p [ds,i,dy,bj,jk,j,d,l,x,O,bv,bs,bk,b,dz,bG,be] [-1055087721,1111236056,5348939044,220131320,56429408,791881404,3904110804,1341230800,2608891760,1575634232,148235720,131980168,1799203560,1385656412,564294080,1631184128,4],p [ds,A,i,dy,bj,fv,j,d,U,x,O,h,bv,bs,b,dz,be] [-1055087721,2469818960,1111236056,3091762724,220131320,56429408,791881404,5457984244,1341230800,1692946240,1575634232,168019432,148235720,131980168,1385656412,564294080,4],p [d9,i,jj,d5,bj,eY,j,d,l,x,O,bv,bs,bk,b,bG,be] [-1055087721,1111236056,846441120,3656056804,220131320,56429408,791881404,1646934484,1623377840,916009520,1575634232,148235720,131980168,1799203560,1385656412,1631184128,4],p [ds,A,i,dy,bj,h9,j,d,U,x,O,h,bv,bs,b,dz,be] [-3165263163,7409456880,3333708168,9275288172,660393960,28214704,2375644212,16373952732,4023692400,5643132800,4726902696,504058296,444707160,395940504,4156969236,1128588160,12],p [ds,A,i,dy,bj,gv,j,d,U,x,O,h,bv,bs,b,dz,be] [-3165263163,7409456880,3333708168,10403876332,660393960,14107352,2375644212,18631129052,4023692400,6771720960,4726902696,504058296,444707160,395940504,4156969236,564294080,12],p [d9,d5,bj,jl,j,l,x,O,bv,bs,bk,fw,b,eC,b3,bG,be] [-5275438605,19078830880,1100656600,213779293,3959407020,17818514560,2302045845,7878171160,741178600,659900840,8996017800,68367747,6928282060,2196444580,4188825340,8155920640,20],p [ds,i,dy,bj,jk,j,l,x,O,bv,bs,bk,b,dz,h8,bG,be] [-1055087721,1111236056,3396883642,220131320,56429408,791881404,1341230800,656836358,1575634232,148235720,131980168,1799203560,1385656412,564294080,1952055402,1631184128,4],p [ds,A,dy,bj,fv,ha,j,l,U,O,h,bv,bs,b,dz,d7,be] [-5275438605,12594584890,4346453060,1100656600,4338026,277809014,3959407020,5310690190,7197134180,7878171160,840097160,741178600,659900840,6928282060,8377650680,2402139270,20],p [d9,A,i,d5,bj,eY,j,l,O,bv,bs,bk,fw,b,d7,bG,be] [-1055087721,22973878,546941976,3091762724,220131320,28214704,791881404,3011139162,1575634232,148235720,131980168,1776229682,28214704,1385656412,894972362,1608210250,4],p [ds,i,dy,bj,h9,j,d,l,O,bv,bs,bk,b,dz,d7,bG,be] [-3165263163,3333708168,9275288172,660393960,28214704,2375644212,1555038972,7409456880,4726902696,444707160,395940504,5397610680,4156969236,1128588160,1766324080,4893552384,12],p [ds,i,dy,bj,gv,j,d,l,O,bv,bs,bk,b,dz,d7,bG,be] [-3165263163,3333708168,10403876332,660393960,14107352,2375644212,3812215292,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,637735920,4893552384,12],p [d9,A,d5,bj,jm,j,l,O,bv,bs,bk,fw,b,b3,d7,bG,be] [-5275438605,4216934210,12724103740,1100656600,213779293,3959407020,17877166210,7878171160,741178600,659900840,4779083590,68367747,6928282060,4188825340,4111332945,3938986430,20]]
@[reducible] def c29:List FQ.C:=[p [ds,i,dy,bj,fv,ha,j,l,O,bv,bs,bk,b,dz,d7,bG,be] [-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,24605281240,40779603200,100],p [ds,i,dy,bj,gv,j,l,O,bv,bs,bk,b,dz,h8,d7,bG,be] [-3165263163,3333708168,8497768686,660393960,14107352,2375644212,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,1906107646,2543843566,4893552384,12],p [d9,A,i,d5,bj,jn,j,l,O,bv,bs,bk,fw,b,d7,bG,be] [-1055087721,22973878,546941976,3091762724,220131320,28214704,791881404,3011139162,1575634232,148235720,131980168,1776229682,28214704,1385656412,894972362,1608210250,4],p [d9,A,d5,bj,jp,j,l,O,bv,bs,bk,fw,b,b3,d7,bG,be] [-5275438605,4874716650,12066321300,1100656600,32889122,3959407020,16890492550,7878171160,741178600,659900840,4121301150,84812308,6928282060,3859934120,3864664530,3281203990,20],p [ds,i,dy,bj,fv,j,d,l,O,bv,bs,bk,b,dz,d7,bG,be] [-1055087721,1111236056,3091762724,220131320,56429408,791881404,518346324,2469818960,1575634232,148235720,131980168,1799203560,1385656412,564294080,776872720,1631184128,4],p [d9,A,d5,bj,jq,j,l,O,bv,bs,bk,fw,b,b3,d7,bG,be] [-10550877210,8433868420,25448207480,2201313200,30539899,7918814040,34532736460,15756342320,1482357200,1319801680,9558167180,197815292,13856564120,7156054720,8528064880,7877972860,40],p [ds,i,dy,bj,fv,j,l,O,bv,bs,bk,b,dz,h8,d7,bG,be] [-1055087721,1111236056,2832589562,220131320,56429408,791881404,2469818960,1575634232,148235720,131980168,1799203560,1385656412,564294080,259173162,1036045882,1631184128,4],p [d9,A,d5,bj,r,j,d,U,O,h,bv,bs,fw,b,hL,q,be] [-1055087721,3598407120,834586404,220131320,1710234344,791881404,2089571868,3598407120,1575634232,168019432,148235720,131980168,56429408,1385656412,1692882240,846377120,4],p [d9,A,y,jj,d5,bj,j,d,O,bv,bs,bk,yE,b,eC,bG,be] [-1055087721,1623377840,1111236056,846441120,2544756748,220131320,791881404,2671090052,1575634232,148235720,131980168,175825720,56429408,1385656412,1111300056,7806288,4],p [d9,d5,bj,jl,j,d,l,x,O,bv,bs,bk,fx,b,b3,bG,be] [-10550877210,45285260800,2201313200,495926333,7918814040,12887843140,35637029120,14808239345,15756342320,1482357200,1319801680,17992035600,68367747,13856564120,10428683090,16311841280,40],p [ds,A,dy,bj,fv,ha,j,d,l,U,O,h,bv,bs,b,dz,be] [-5275438605,14996724160,4346453060,1100656600,4338026,277809014,3959407020,4804278540,2908550920,12001412720,7878171160,840097160,741178600,659900840,6928282060,8377650680,20],p [d9,y,d5,bj,eY,j,d,l,x,O,bv,bs,bk,fx,b,bG,be] [-11605964931,10530714376,38523742604,2421444520,451435264,8710695444,13037632604,27168008560,11295966776,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,17943025408,44],p [ds,y,dy,bj,h9,j,d,l,x,O,bv,bs,bk,b,dz,bG,be] [-3165263163,3333708168,9275288172,660393960,28214704,2375644212,1555038972,7409456880,1567384088,4726902696,444707160,395940504,5397610680,4156969236,1128588160,4893552384,12],p [ds,y,dy,bj,gv,j,d,l,x,O,bv,bs,bk,b,dz,bG,be] [-3165263163,3333708168,10403876332,660393960,14107352,2375644212,3812215292,7409456880,2695972248,4726902696,444707160,395940504,5397610680,4156969236,564294080,4893552384,12],p [d9,A,d5,bj,jm,yF,j,d,l,O,bv,bs,bk,b,b3,bG,be] [-5275438605,6619073480,12724103740,1100656600,213779293,68367747,3959407020,4804278540,15475026940,7878171160,741178600,659900840,2376944320,6928282060,4188825340,1536847160,20],p [ds,y,dy,bj,fv,ha,j,l,x,O,bv,bs,bk,b,dz,bG,be] [-26377193025,25189169780,72110604860,5503283000,1281148619,129586581,19797035100,64337205620,583888540,39390855800,3705893000,3299504200,44980089000,34641410300,16699083620,40779603200,100],p [d9,y,d5,bj,eY,j,l,x,O,bv,bs,bk,fx,b,eC,bG,be] [-11605964931,10530714376,32004926302,2421444520,451435264,8710695444,27168008560,4777150474,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,6518816302,17943025408,44],p [d9,i,d5,bj,jn,j,d,l,O,bv,bs,bk,fx,b,eC,bG,be] [-11605964931,10530714376,37758490204,2421444520,451435264,8710695444,11507127804,27168008560,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,765252400,17943025408,44],p [d9,A,d5,bj,jp,j,l,O,bv,bs,bk,fx,b,b3,b8,bG,be] [-131885965125,125260408570,298265540180,27516415000,991852666,98985175500,371444346820,196954279000,18529465000,16497521000,99640036430,1102560004,173207051500,127878906960,67780428530,78637607430,500],p [ds,y,dy,bj,jk,j,d,l,x,O,bv,bs,bk,b,dz,bG,be] [-1055087721,1111236056,5348939044,220131320,56429408,791881404,3904110804,1341230800,3720127816,1575634232,148235720,131980168,1799203560,1385656412,564294080,1631184128,4],p [d9,i,d5,bj,eY,j,d,l,x,O,bv,bs,bk,fx,b,bG,be] [-11605964931,10530714376,38523742604,2421444520,451435264,8710695444,13037632604,27168008560,765252400,17331976552,1630592920,1451781848,19791239160,169288224,15242220532,17943025408,44],p [ds,y,i,dy,bj,h9,j,d,l,O,bv,bs,bk,b,dz,bG,be] [-3165263163,1766324080,1567384088,9275288172,660393960,28214704,2375644212,1555038972,7409456880,4726902696,444707160,395940504,5397610680,4156969236,1128588160,4893552384,12],p [ds,y,i,dy,bj,gv,j,d,l,O,bv,bs,bk,b,dz,bG,be] [-3165263163,637735920,2695972248,10403876332,660393960,14107352,2375644212,3812215292,7409456880,4726902696,444707160,395940504,5397610680,4156969236,564294080,4893552384,12],p [d9,A,d5,bj,jq,j,l,O,bv,bs,bk,fx,b,b3,b8,bG,be] [-137161403730,109640289460,330826697240,28617071600,495926333,102944582520,395427165220,204832450160,19270643600,17157421840,124256173340,1384707044,180135333560,130613616840,77236243800,102413647180,520]]
@[reducible] def c30:List FQ.C:=[p [d9,d5,bj,jl,j,d,l,x,O,bv,bs,bk,eZ,b,b3,bG,be] [-5275438605,22186845420,1100656600,236568542,3959407020,5760244100,18730084520,6435576590,7878171160,741178600,659900840,8996017800,45578498,6928282060,5556180280,8155920640,20],p [d9,y,d5,bj,eY,j,d,l,x,O,bv,bs,bk,eZ,b,bG,be] [-5275438605,5556180280,18280284020,1100656600,197502928,3959407020,8234672420,12349094800,6327242840,7878171160,741178600,659900840,8996017800,84644112,6928282060,8155920640,20],p [d9,A,d5,bj,jm,j,d,l,O,bv,bs,bk,eZ,b,b3,bG,be] [-5275438605,7758535930,12724103740,1100656600,236568542,3959407020,7083203440,15702919430,7878171160,741178600,659900840,1237481870,45578498,6928282060,5556180280,397384710,20],p [d9,y,d5,bj,eY,j,l,x,O,bv,bs,bk,eZ,b,eC,bG,be] [-5275438605,5556180280,14162947810,1100656600,197502928,3959407020,12349094800,2209906630,7878171160,741178600,659900840,8996017800,84644112,6928282060,4117336210,8155920640,20],p [d9,i,d5,bj,jn,j,d,l,O,bv,bs,bk,eZ,b,eC,bG,be] [-5275438605,5556180280,17509221460,1100656600,197502928,3959407020,6692547300,12349094800,7878171160,741178600,659900840,8996017800,84644112,6928282060,771062560,8155920640,20],p [d9,A,d5,bj,jp,j,l,O,bv,bs,bk,eZ,b,b3,b8,bG,be] [-100233333495,94315862510,227563858540,20912475400,709705626,75228733380,292441255620,149685252040,14082393400,12538115960,76608475690,1102560004,131637359140,105567425320,59010533710,60646629650,380],p [d9,i,d5,bj,eY,j,d,l,O,bv,bs,bk,eZ,b,eC,bG,be] [-5275438605,5556180280,17509221460,1100656600,197502928,3959407020,6692547300,12349094800,7878171160,741178600,659900840,8996017800,84644112,6928282060,771062560,8155920640,20],p [d9,A,d5,bj,jq,j,l,O,bv,bs,bk,eZ,b,b3,b8,bG,be] [-105508772100,84338684200,254482074800,22013132000,354852813,79188140400,316424074020,157563423200,14823572000,13198016800,95581671800,1384707044,138565641200,111123605600,68466348980,78779728600,400],p [d9,i,d5,bj,eY,j,d,l,x,O,bv,bs,bk,eZ,b,bG,be] [-5275438605,5556180280,18280284020,1100656600,197502928,3959407020,8234672420,12349094800,771062560,7878171160,741178600,659900840,8996017800,84644112,6928282060,8155920640,20],p [d9,h6,A,y,d5,bj,l,O,dR,bv,h5,jh,qL,b,eC,b8,be] [-2233543535,275569161,5523625254,7509952198,886021417,660393960,970927022,4726902696,2375644212,444707160,395940504,275569161,21002429,4156969236,9019339625,2489385022,12],p [h6,A,y,df,d5,bj,j,l,O,bv,h5,yG,qL,b,eC,b8,be] [551138322,10220543025,15019904396,551138322,2323181156,1320787920,4751288424,1390715722,9453805392,889414320,791881008,4467087070,42004858,8313938472,18589817572,5254339205,24],p [fQ,bj,bh,r,j,O,em,ex,bs,fK,qG,b,J,d0,q,yN,be] [141073520,55032830,37058930,399343882,197970351,393908558,1566221141,141073520,32995042,335307700,28214704,346414103,1694103795,2183675881,913998201,70853958,1],p [yS,i,bw,bh,r,e,c,h,dR,bm,qQ,f0,b,d0,q,bQ] [32995042,1285295656,408808139,55032830,1123614206,197970351,28214704,42004858,1366884379,37058930,899601780,393908558,346414103,490793641,1390374421,1],p [dS,i,bw,bh,yV,e,c,h,dR,bm,e3,bk,qQ,f0,b,q,bQ] [1963174564,1940177400,10536369884,660393960,490793641,2375644212,338576448,374632558,20328961676,444707160,395940504,129425738,12758395924,4726902696,2193794672,16684493052,12],p [qS,fF,dS,i,bw,r,e,f,c,h,bm,e3,f0,b,qT,q,bQ] [-490793641,7570565752,1963174564,1681325924,10795221360,12499544448,2375644212,660393960,338576448,504058296,444707160,395940504,4726902696,2193794672,5187830172,9113927300,12],p [eb,ea,dm,r,e,O,c,h,hf,dB,hg,hh,b,qW,J,b8,bQ] [826227739,-490793641,899559780,329133191,197970351,393908558,28214704,42004858,32995042,21000,37058930,55032830,346414103,490793641,1694103795,490814641,1],p [eb,ea,qX,dS,e,d,O,c,h,hf,hg,qY,hh,V,q,b8,bQ] [2478683217,606103695,3253003299,1039242309,593911053,1218200911,1181725674,84644112,126014574,98985126,111176790,535885765,165098490,2698805340,3150193148,1020930115,3],p [eb,d8,ea,dS,r,e,O,c,h,hf,hU,hg,hh,b,V,q,bQ] [2478683217,3119136821,-490793641,490793641,2704554631,593911053,1181725674,84644112,126014574,98985126,3189598981,111176790,165098490,548448668,2698805340,981524282,3]]
@[reducible] def c31:List FQ.C:=[p [r6,ej,w,N,b9,r,j,f,b5,d,h,bM,b7,jx,dA,b,q,ba] [46789896,515938265,416512345,205121395,18872519,342467395,40756444,100,310816870,227416842,27461387,664216022,34686396,63941963,92622134,142704552,514566812,1],p [gy,hl,ej,N,r,j,f,K,b5,h,bM,b7,bU,dA,b,J,gz,ba] [132567717,1012937306,1246924688,820485580,1565978514,163025776,400,75490076,426439108,109845548,1023207344,138745584,187159584,370488536,1191537646,1573210384,1045329942,4],p [gy,ec,d8,ej,w,r,j,f,K,h,bM,b7,bU,dA,b,V,q,ba] [110731859,-515938265,-22295447,515938265,416512345,342467395,40756444,100,18872519,27461387,664216022,34686396,46789896,92622134,142704552,615364185,514566812,1],p [bA,hl,i,N,bw,b9,r,j,f,b7,bU,r8,dA,b,f8,q,hm,ba] [54922774,275716258,2166625044,54922774,1065960048,37745038,2815003220,81512888,200,69372792,93579792,304894175,185244268,1118433794,735321016,698494592,2126270828,2],p [bn,w,i,bw,ev,f,K,c,h,bM,jy,g,dd,b,jA,bf,q,ba] [593811556,1467197540,1040825220,2952908218,208118376,600,113235114,555732804,164768322,7557069448,280739376,244538664,2579691325,1888103842,2579691325,250199564,3087400872,6],p [bn,w,i,bw,f,bl,c,h,bM,jB,f2,g,dd,b,jD,bf,q,ba] [593811556,1467197540,1040825220,2952908218,600,208118376,555732804,164768322,7557069448,280739376,113235114,244538664,2579691325,1888103842,2579691325,250199564,3087400872,6],p [bn,w,i,bw,f,c,h,bM,gA,f2,g,fV,dd,b,jF,bf,q,ba] [593811556,1467197540,1040825220,2952908218,600,555732804,164768322,7557069448,208118376,113235114,244538664,280739376,2579691325,1888103842,2579691325,250199564,3087400872,6],p [ra,w,bw,dm,r,f,h,fW,e5,g,ed,dd,dA,jL,fX,b,q,ba] [140369688,585145881,602085445,999468446,28525138,300,82384161,662682960,697390637,122269332,148452889,441416121,277866402,56617557,104059188,1092504810,544231990,3],p [jP,z,w,N,da,b9,r,b2,f,d,c,h,bM,b7,fb,g,q,ba] [332195577,-1547814795,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,277866402,82384161,1714781664,104059188,140369688,122269332,529736938,3],p [hn,z,da,ev,r,b2,j,f,K,b5,d,c,h,bM,e6,V,q,ba] [110731859,-515938265,416512345,34686396,68659602,273807793,40756444,100,18872519,99425920,22295447,92622134,27461387,571593888,46789896,615364185,98054467,1],p [hn,z,w,ev,r,f,K,d,c,h,de,bM,dZ,e6,b,bf,q,ba] [110731859,-515938265,416512345,34686396,342467395,100,18872519,22295447,92622134,27461387,40756444,571593888,515938265,46789896,142704552,615364185,514566812,1],p [ee,bu,z,jR,b9,r,j,f,bl,c,h,eN,b,gC,J,V,q,ba] [-195048627,3854960364,1467197540,4165123450,37745038,2350984170,81512888,200,69372792,185244268,54922774,93579792,1118433794,1467197540,3287507866,1230728370,1029133624,2],p [ee,z,w,b9,r,j,f,bl,d,c,h,fZ,bM,eN,b,V,q,ba] [110731859,-515938265,416512345,18872519,342467395,40756444,100,34686396,22295447,92622134,27461387,515938265,571593888,46789896,142704552,615364185,514566812,1],p [ee,z,bA,w,i,b9,b2,j,f,bl,d,c,bM,eN,hp,V,q,ba] [925831337,-2689536873,27461387,2156556849,152268042,18872519,1597339952,40756444,100,34686396,4417743245,92622134,4918791104,46789896,2716998260,615364185,5921101945,1],p [ee,bu,ec,d8,z,rn,b9,r,j,f,bl,c,h,eN,b,V,q,ba] [-195048627,3854960364,1467197540,3287507866,1467197540,4165123450,37745038,2350984170,81512888,200,69372792,185244268,54922774,93579792,1118433794,1230728370,1029133624,2],p [ee,z,w,b9,r,f,bl,d,c,h,de,bM,dZ,eN,b,bf,q,ba] [110731859,-515938265,416512345,18872519,342467395,100,34686396,22295447,92622134,27461387,40756444,571593888,515938265,46789896,142704552,615364185,514566812,1],p [dT,bu,z,bg,bA,i,N,j,f,K,b5,c,b7,eN,b,q,bF,ba] [-2134259225,11648380240,13096188222,5246988298,384459418,12990025236,2871699530,570590216,1400,264215266,157536560,1296709876,485609544,655058544,7829036558,1572487652,1787707574,14],p [z,b9,r,f,b5,c,bM,b7,bU,dC,d6,hr,b,J,V,q,jV,ba] [-4894836870,37745038,4987277322,200,5169450740,185244268,8869108456,69372792,93579792,744276367,54922774,138178208,1118433794,3287507866,957857046,754519754,9657400850,2],p [bu,z,bg,bA,W,b9,f,x,c,b7,bU,eG,dC,d6,b,J,V,ba] [9516289468,9313276452,2967989822,103633656,2129196324,113235114,600,1034270750,555732804,208118376,280739376,2873571138,1403759853,61134666,3355301382,7733327274,3080838450,6],p [bu,z,bg,bA,gE,W,b9,f,c,b7,bU,ru,dC,b,J,V,d7,ba] [9475694248,9741460950,3192230876,164768322,3362648466,7631558100,113235114,600,555732804,208118376,280739376,244538664,914682525,3355301382,2230965498,3203107782,7361959774,6],p [bu,z,bg,bA,hu,gE,b9,f,c,b7,bU,dC,d6,hr,el,J,V,ba] [544295067640,589933089570,188581008284,2808781128,80012835506,110383830294,4869109902,25800,23896510572,8949090168,12071793168,73541402319,4276256718,6589864320,144277959426,424088514714,129181121190,258],p [bu,z,bg,eP,hu,b9,f,c,b7,bU,g2,dC,d6,hr,b,J,V,ba] [4461759764,4762563980,1495983370,499327212,1422964246,37745038,200,185244268,69372792,93579792,681500630,744276367,54922774,138178208,1617761006,3287507866,957857046,2],p [bu,z,bA,g3,b9,r,f,c,b7,bU,hw,dC,b,rw,J,V,q,ba] [5173106940,2126270828,54922774,5263578930,37745038,648378176,200,185244268,69372792,93579792,81512888,304894175,1118433794,2071348054,3287507866,1067702594,974210850,2],p [bu,z,bg,bA,fd,W,b9,f,c,b7,bU,hw,dC,b,J,V,d7,ba] [1664054320,2126270828,877263155,54922774,560441411,1983411289,37745038,200,185244268,69372792,93579792,81512888,304894175,1118433794,1304096577,1067702594,2080358984,2]]
@[reducible] def c32:List FQ.C:=[p [bu,z,bg,bA,fd,b9,f,c,b7,bU,hw,dC,eR,el,J,V,q,ba] [1664054320,2126270828,877263155,54922774,560441411,37745038,200,185244268,69372792,93579792,81512888,304894175,864977495,1118433794,3287507866,1067702594,96947695,2],p [bu,z,bg,fY,hu,b9,f,c,b7,bU,g2,dC,d6,hx,el,J,V,ba] [4461759764,4762563980,1495983370,1617761006,1422964246,37745038,200,185244268,69372792,93579792,681500630,744276367,54922774,138178208,1118433794,3287507866,957857046,2],p [eH,bu,z,eP,fA,b9,f,c,b7,bU,d6,hx,b,J,V,q,hF,ba] [2533095587,8605174616,2461456740,33033921384,32944814300,150980152,800,740977072,277491168,374319168,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8],p [eH,bu,eP,fd,fA,b9,f,c,b7,bU,g2,d6,hx,b,J,V,q,ba] [223182314,460282642,2493638661,137306935,2381281990,18872519,100,92622134,34686396,46789896,66136445,27461387,69089104,3052855558,1643753933,478928523,311123432,1],p [eH,bu,z,bA,fd,fA,b9,f,c,b7,bU,jZ,el,J,V,q,hF,ba] [47312219655,17050464760,-48549815228,13877671856,62427487084,397014372460,4680384712,24800,22970289232,8602226208,11603894208,10107598112,138685790456,407650975384,132395121656,113734897520,7067247880,248],p [eH,bu,z,eP,fA,b9,f,c,b7,bU,d6,rE,b,J,V,q,hF,ba] [2533095587,8605174616,2461456740,33033921384,32944814300,150980152,800,740977072,277491168,374319168,492291348,1643113840,37507656560,13150031464,3286227680,1655077756,272600252,8],p [eH,bu,bA,eP,fd,fA,rH,W,b9,f,c,b7,bU,g2,b,J,V,ba] [113336766,460282642,27461387,342602300,27461387,1063135414,40756444,18413212,18872519,100,92622134,34686396,46789896,505518637,901819197,1625340721,615364185,1],p [bu,z,bg,bA,fd,l0,b9,f,c,b7,bU,jZ,dC,el,J,V,q,ba] [176999401520,230392122024,99253593115,4160568717,71529226038,2594932485,4642639674,24600,22785044964,8532853416,11510314416,10026085224,32312118555,137567356662,404363467518,131327419062,23169273920,246],p [eH,bu,eP,fd,fA,l0,b9,f,c,b7,bU,g2,d6,b,J,V,q,ba] [136820934,460282642,1664569413,50945555,1344945430,17272276,18872519,100,92622134,34686396,46789896,411581965,10189111,2223786310,1643753933,513473075,52039292,1],p [eH,bu,z,gH,b9,r,f,c,b7,bU,eQ,d6,hH,b,J,bf,rM,ba] [24422729655,148941626600,34905903640,415947873140,1887251900,411268939544,10000,9262213400,3468639600,4678989600,8275388780,6981180728,23849078512,55921689700,164375393300,39422768244,4235042028,100],p [bu,z,W,b9,f,d,c,b7,bU,eG,eQ,dC,d6,hH,b,rN,bf,ba] [45193237680,1098455480,29193472692,150980152,800,16043441228,740977072,277491168,374319168,12554518916,9828516396,10774800853,219691096,552712832,4473735176,31190781540,3831428184,8],p [eH,bu,z,gH,b9,r,f,c,b7,bU,eG,d6,hH,b,J,bf,q,ba] [755422321,2939586048,549227740,8975900220,75490076,9974554644,400,370488536,138745584,187159584,1363001260,109845548,276356416,2236867588,6575015732,1915714092,146038248,4],p [eH,bu,z,bA,gH,b9,r,f,c,dZ,b7,bU,eG,d6,b,J,bf,ba] [141111195,564138762,51928060,17272276,1500284682,18872519,1129128857,100,92622134,16289771,34686396,46789896,446348981,10189111,559216897,1643753933,513473075,1],p [bu,z,bA,rW,i,W,b9,f,c,b7,bU,eQ,dC,d6,b,J,bf,ba] [17839142328,682178310,172722760,7757275052,2076170706,1472489834,188725190,1000,926221340,346863960,467898960,2967989822,2339599755,101891110,5592168970,12888878790,5134730750,10],p [bu,z,i,b9,eS,f,d,c,b7,bU,g,dC,ef,b,o,q,rZ,ba] [22031034224,10555234470,14149363806,37745038,6626580190,200,10861855940,185244268,69372792,93579792,615364185,4123702907,392865428,1118433794,533851297,7655713814,730808082,2],p [bu,z,bg,g3,b9,r,f,c,b7,bU,g,dC,eJ,ef,el,o,J,ba] [6259758822,4733125179,1261905526,1761182121,75490076,50001120,400,370488536,138745584,187159584,1230728370,939324994,398180861,54922774,2236867588,1067702594,6176834871,4],p [bu,z,eP,g3,t0,b9,eS,f,c,b7,bU,g,dC,b,o,J,q,ba] [2387762824,733598770,2350984170,1964327140,54922774,37745038,733598770,200,185244268,69372792,93579792,615364185,195048627,3469417964,533851297,3287507866,1762732394,2],p [bu,ec,d8,z,i,b9,j,f,c,b7,bU,dC,ef,b,V,q,bF,ba] [2542818704,536512840,-4287517768,811126710,556920394,37745038,81512888,200,185244268,69372792,93579792,469662497,27461387,1118433794,1230728370,1029133624,1754526310,2],p [eH,bu,z,gH,b9,r,f,b5,c,b7,bU,g,fg,el,o,J,q,ba] [1576981087,956258616,-1363001260,13822524300,150980152,13657980760,800,264545780,740977072,277491168,374319168,2461456740,109845548,4473735176,2135405188,15346942424,8510356416,8],p [bu,z,bg,i,W,b9,f,d,c,b7,bU,g,dC,eT,eU,b,o,ba] [12022278032,16332193830,5850951370,2561251094,11398785268,113235114,600,4097512764,555732804,208118376,280739376,1846092555,2232829101,2044501890,164768322,3355301382,1601553891,6],p [bu,z,bg,W,b9,f,d,c,b7,bU,g,dC,eT,eU,b,o,q,ba] [12022278032,16332193830,5850951370,13960036362,113235114,600,4097512764,555732804,208118376,280739376,1846092555,2232829101,2044501890,164768322,3355301382,1601553891,2561251094,6],p [bu,z,bg,bA,i,N,b9,j,f,b5,c,b7,bU,lc,b,q,bF,ba] [11648380240,13096188222,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,1296709876,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14],p [gJ,z,dK,w,N,da,b9,r,b2,f,d,h,b7,e6,g,t4,q,ba] [-1992648066,-1547814795,-277866402,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,82384161,104059188,140369688,122269332,332195577,529736938,3],p [t5,gJ,z,dK,w,N,da,r,b2,f,K,d,h,b7,e6,g,q,ba] [332195577,-1992648066,-1547814795,-277866402,235573537,533851297,1013963498,441552343,585849842,300,56617557,600737638,82384161,104059188,140369688,122269332,529736938,3]]
@[reducible] def c33:List FQ.C:=[p [gJ,z,dK,bg,bA,i,N,b9,j,f,b5,b7,e6,t6,b,q,bF,ba] [10351670364,13096188222,-1296709876,5246988298,384459418,12990025236,2871699530,264215266,570590216,1400,157536560,485609544,655058544,2134259225,7829036558,1572487652,1787707574,14],p [fh,z,w,N,da,b9,r,b2,f,d,h,b7,e6,d2,g,t7,q,ba] [-1900025932,-1547814795,235573537,533851297,1013963498,56617557,441552343,585849842,300,600737638,82384161,104059188,140369688,92622134,122269332,332195577,529736938,3],p [fh,z,w,ev,r,j,f,K,b5,h,e6,ta,d2,b,J,V,bF,ba] [900817436,-147393111,585145881,104059188,1763432715,122269332,300,56617557,147393111,82384161,140369688,1543700436,92622134,1092504810,219671163,1846092555,592751778,3],p [ld,fh,z,w,ev,r,f,K,d,h,de,dZ,e6,d2,b,bf,q,ba] [332195577,-1900025932,-1547814795,1249537035,104059188,1027402185,300,56617557,66886341,82384161,122269332,1547814795,140369688,92622134,428113656,1846092555,1543700436,3],p [ld,fh,ec,d8,z,ev,r,j,f,K,h,e6,d2,b,V,q,bF,ba] [-585145881,2864145656,236469170,-6797970202,236469170,208118376,2887829060,244538664,600,113235114,164768322,280739376,185244268,3355301382,3692185110,3087400872,4165123450,6],p [fh,z,bg,bA,i,N,b9,j,f,b5,b7,e6,tb,d2,b,q,bF,ba] [32351720968,39288564666,15740964894,1153378254,38970075708,8615098590,792645798,1711770648,4200,472609680,1456828632,1965175632,6402777675,1296709876,23487109674,4717462956,5363122722,42],p [z,bg,w,N,da,b9,r,f,h,b7,e6,g,hK,dA,b,q,bF,ba] [-275392310,1186223691,641925329,2135405188,1698658195,226470228,3809239921,1200,329536644,416236752,561478752,489077328,883753288,227712320,2671361045,3289919858,2056826978,12],p [w,W,en,b9,r,f,b5,x,h,bM,b7,g,fB,eh,dA,b,o,bD] [590482260,1031757946,814504264,108093724,1524182310,200,814504264,673032224,56511390,2279787482,42955638,914178637,28847952,789831006,497785326,79187376,830922487,2],p [w,W,en,b9,r,b2,f,b5,x,h,bM,b7,g,fj,fB,dA,o,bD] [7484484612,3998931412,12884028676,1080937240,12874372836,787788252,2000,12884028676,13048970288,565113900,16479226772,429556380,9141786370,1974577515,288479520,4977853260,8309224870,20],p [w,en,N,b9,r,f,b5,x,h,de,bM,b7,fB,eh,dA,b,J,bD] [885723390,1221756396,914178637,162140586,738636546,300,307577759,2557185255,84767085,124884225,3419681223,64433457,43271928,1184746509,746677989,118781064,633458282,3],p [w,en,N,b9,r,b2,f,b5,d,x,h,de,bM,b7,fj,fB,dA,bD] [22453453836,38652086028,18283572740,3242811720,26626324272,2363364756,6000,20368513288,6286778504,51143705100,1695341700,2497684500,49437680316,1288669140,5923732545,865438560,14933559780,60],p [bn,w,W,bw,ev,r,f,K,c,h,bM,lj,g,dd,b,jA,bf,bD] [-264591656,956942516,5114370510,1238920384,128866914,4148130810,600,324281172,1493355978,169534170,8604023524,86543856,249768450,3221007169,1052066392,3221007169,3746614538,6],p [bn,w,W,bw,r,f,bl,c,h,bM,e6,f2,g,dd,b,jD,bf,bD] [-264591656,956942516,5114370510,1238920384,4148130810,600,128866914,1493355978,169534170,8604023524,86543856,324281172,249768450,3221007169,1052066392,3221007169,3746614538,6],p [bn,w,W,bw,r,f,c,h,bM,gA,f2,g,fV,dd,b,jF,bf,bD] [-264591656,956942516,5114370510,1238920384,4148130810,600,1493355978,169534170,8604023524,128866914,324281172,249768450,86543856,3221007169,1052066392,3221007169,3746614538,6],p [bn,gP,w,W,bw,r,f,h,fW,g,dd,dA,jL,fX,b,tw,bf,bD] [-264591656,86543856,956942516,5114370510,1238920384,4148130810,600,169534170,756820290,249768450,3221007169,1493355978,324281172,128866914,1052066392,2335139803,3746614538,6],p [bn,dK,gP,w,W,r,j,f,U,h,fW,e5,dB,ey,eV,fX,b,bD] [-132295828,-746677989,43271928,478471258,2557185255,2383795501,124884225,300,3080018235,84767085,378410145,309730096,2911277073,162140586,280793097,64433457,526033196,3],p [fh,bn,gP,w,W,r,j,f,U,h,d2,e5,dB,ey,eV,fX,b,bD] [-129517482,-132295828,43271928,478471258,2557185255,2383795501,124884225,300,3080018235,84767085,248892663,309730096,2911277073,162140586,280793097,64433457,526033196,3],p [bn,gP,w,W,dm,r,j,f,x,h,g,hK,ey,dd,dA,fX,b,bD] [-132295828,43271928,478471258,3176645447,2659420975,2693525597,83326757,300,2039960783,84767085,41557468,378410145,162140586,280793097,368267844,64433457,526033196,3],p [gy,z,w,W,N,fa,b2,j,f,K,b5,d,c,h,bM,b7,eN,bD] [1874220676,-5161375759,4837679696,5114370510,1828357274,6480835781,2828670788,249768450,600,324281172,3333018485,16112385610,1493355978,169534170,6042746366,128866914,86543856,6],p [jP,z,w,N,b9,r,b2,j,f,b5,d,x,c,h,bM,tz,b7,bD] [2890267599,-19326043014,11226726918,9141786370,1621405860,13313162136,1181682378,1248842250,3000,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,644334570,30],p [hn,z,w,N,ev,r,b2,j,f,K,b5,d,x,c,h,bM,e6,bD] [2890267599,-19326043014,11226726918,9141786370,644334570,13313162136,1181682378,1248842250,3000,1621405860,10184256644,3143389252,25571852550,7466779890,847670850,17252060268,432719280,30],p [ee,z,tB,N,da,b9,b2,j,f,bl,b5,d,c,h,bM,fb,tC,bD] [2996036013,-15298776621,6942428850,3656714548,4699334289,648562344,5380650762,499536900,1200,257733828,6942727784,2091929788,2986711956,339068340,22037542938,173087712,14928075309,12],p [ee,bu,z,W,b9,r,j,f,bl,x,c,h,fb,lk,b,gC,V,bD] [-90769862,1670276708,478471258,1696843493,54046862,2928453438,41628075,100,21477819,1026672745,248892663,28255695,14423976,1871121153,334834818,478471258,914178637,1],p [ee,z,w,W,b9,r,b2,j,f,bl,x,c,h,fZ,bM,fb,V,bD] [963422533,-6442014338,3742242306,1999465706,540468620,6437186418,393894126,416280750,1000,214778190,6524485144,2488926630,282556950,6442014338,5750686756,144239760,9141786370,10]]
@[reducible] def c34:List FQ.C:=[p [ee,z,bA,w,i,b9,b2,j,f,bl,d,c,bM,fb,hp,V,q,bD] [2210055893,-6668059898,56511390,5009236794,197531370,108093724,4339567158,83256150,200,42955638,10116220272,497785326,11909451412,28847952,6724571288,1828357274,11687841016,2],p [ee,z,w,bw,b9,r,b2,f,bl,x,c,h,de,bM,dZ,fb,bf,bD] [963422533,-6442014338,3742242306,1999465706,540468620,4437720712,393894126,1000,214778190,8523950850,2488926630,282556950,416280750,5750686756,6442014338,144239760,7142320664,10],p [dT,bu,z,bg,bA,g3,N,f,K,c,e1,b7,d6,tD,ga,b,bF,bD] [-98438657796,465246346604,454388090598,168127527556,2674906107,416246034253,84645258117,32100,17349042702,79894544823,4630096296,6894379899,6395171988,12218075877,476397115888,107481976578,115010375784,321],p [dT,z,bA,N,r,f,K,d,U,c,bM,e1,b7,tE,ga,b,jV,bD] [-147281252,-2499346235,28255695,2527601930,355683400,100,54046862,830758437,6751883303,248892663,4285358278,14423976,21477819,41628075,880650780,334834818,3316885833,1],p [dT,bu,z,bg,gE,W,f,K,c,e1,b7,d6,tF,ga,b,J,V,bD] [-373326812,3494176356,3888706296,1249142607,1714893338,1159544516,100,54046862,248892663,14423976,21477819,28255695,71394705,1083271651,334834818,537298977,774411097,1],p [dT,bu,z,bg,bA,gE,W,f,K,c,e1,b7,tG,ga,b,J,V,bD] [-147281252,1923159714,1758226893,576657066,28255695,940687295,1374287798,100,54046862,248892663,14423976,21477819,41628075,83020048,334834818,322555695,830922487,1],p [dT,bu,z,bA,gQ,W,f,K,c,e1,b7,eQ,d6,b,tN,V,ll,bD] [33052496407,336312341120,74838559096,25122490236,781749581116,237558089020,14000,7566560680,34844972820,2019356640,3006894660,21692109012,9943213772,46876874520,33944924588,28552871460,31109906708,140],p [dT,bu,z,bA,W,f,K,d,c,e1,b7,eG,eQ,d6,b,hQ,V,bD] [-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,333024600,10714714176,190052059364,25923470384,32],p [dT,bu,z,bA,gQ,i,W,f,K,c,e1,b7,eG,d6,b,V,ll,bD] [74801523371,515128263048,80657251908,54847845408,1124551514956,46071058324,795563314204,49600,26807243552,123450760848,7154292096,10652998224,292118100136,5161881300,166078069728,401813790952,45994901988,496],p [dT,bu,z,tP,W,f,K,d,c,e1,b7,eG,eQ,d6,b,hQ,V,bD] [-66741732735,246680810432,1665123000,571157640,220258138820,3200,1729499584,165959147044,7964565216,461567232,687290208,81054437956,55130967572,333024600,10714714176,242027404604,25923470384,32],p [dT,bu,z,bA,gQ,W,r,f,K,c,e1,b7,eG,d6,b,V,bF,bD] [974975819,10237220784,838605240,214184115,14965698572,20359665260,34493105671,1200,648562344,2986711956,173087712,257733828,9292319000,124884225,4018017816,9721301394,614164,12],p [dT,bu,z,bA,W,f,K,d,c,e1,b7,eG,eQ,d6,b,hQ,bf,bD] [-54890211705,211269036752,2236280640,571157640,192271414460,3200,1729499584,137972422684,7964565216,461567232,687290208,70773600436,45992445332,333024600,10714714176,190052059364,25923470384,32],p [dT,bu,z,bA,gQ,bw,r,f,K,x,c,em,dZ,e1,b7,d6,b,bD] [1424497337,629525080,-2538574228,142789410,13075186212,13574747944,9422703050,800,432374896,7378230840,1991141304,7093880348,3097644388,115391808,171822552,83256150,2678678544,8],p [dT,bu,z,g3,i,f,K,c,e1,b7,g,eJ,ef,ga,b,o,bF,bD] [-3248676718,22648274276,6330797794,29908436966,3696928662,1400,756656068,3484497282,201935664,300689466,6399250459,4352899144,197789865,20639329478,4687687452,5816457409,3926495274,14],p [dT,bu,z,W,eS,r,f,K,c,e1,b7,eG,g,eJ,ef,b,o,bD] [-928193348,7592791300,2369727266,6574547251,1591786645,8701855209,400,216187448,995570652,57695904,85911276,4331100114,1828357274,212826721,56511390,1339339272,1661844974,4],p [dT,bu,z,bg,r,f,K,b5,c,fD,e1,b7,g,fg,b,o,J,bD] [-1392290022,7058086836,7956852648,3283905903,706803133,600,324281172,1047194211,1493355978,1669197671,86543856,128866914,2742535911,84767085,2009008908,2492767461,13545600329,6],p [dT,bu,z,bg,W,f,K,d,x,c,e1,b7,g,eT,eU,b,o,bD] [-746653624,3859666012,5610869290,2197185238,5315075014,200,108093724,1921388028,2110599368,497785326,28847952,42955638,914178637,1263243374,56511390,669669636,830922487,2],p [bu,z,bg,bA,W,N,b9,j,f,d,x,c,b7,tS,dC,b,bF,bD] [2172770058,1707974327,845795293,84767085,2214980146,914178637,162140586,124884225,300,1017206172,1272767487,746677989,64433457,43271928,441843756,1004504454,744644467,3],p [bu,z,bg,bA,W,N,b9,j,f,d,x,c,lh,b7,lc,b,bF,bD] [2172770058,1707974327,845795293,84767085,2214980146,914178637,162140586,124884225,300,1017206172,1272767487,746677989,43271928,64433457,441843756,1004504454,744644467,3],p [gJ,z,dK,bg,w,N,b9,r,j,f,U,x,h,b7,bU,b,bF,bD] [-6512855741,-3926058693,-5226745923,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,3219196974,2536952499,21],p [fh,z,bg,w,N,b9,r,j,f,U,x,h,b7,bU,d2,b,bF,bD] [-4770607100,-3926058693,2103502616,3812334204,10236566541,1134984102,9391680090,874189575,2100,11511948246,20003799401,593369595,451034199,302903496,1742248641,3219196974,2536952499,21],p [z,w,N,b9,r,j,f,b5,d,x,h,b7,bU,tT,hK,b,bF,bD] [-1161866275,544619172,914178637,162140586,1642168958,124884225,300,247687638,1855814978,2557185255,84767085,64433457,43271928,183729974,746677989,459885282,963422533,3],p [lp,ej,w,N,dh,r,j,f,b5,d,h,dM,bV,jx,f3,b,q,bd] [2784602340,31130218008,24930783336,12443217560,1153980360,20737333368,2465662440,200740687620,18687000448,13475483744,1648665180,39657262476,2198581980,3833225973,5315747820,8344841364,80990524680,60],p [ez,gc,dK,ej,w,N,r,j,f,K,b5,d,h,bV,dr,b,q,bd] [6617828313,-39657262476,-5315747820,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,8344841364,80990524680,60]]
@[reducible] def c35:List FQ.C:=[p [ez,dN,ej,w,N,r,j,f,K,b5,d,h,bV,dr,d2,b,q,bd] [6617828313,-37885346536,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,1771915940,8344841364,80990524680,60],p [ez,ej,w,N,r,j,f,K,b5,d,h,bV,dr,ls,hS,b,q,bd] [6617828313,31130218008,24930783336,12443217560,20737333368,2465662440,200740687620,1153980360,18687000448,13475483744,1648665180,2198581980,2784602340,34341514656,5315747820,8344841364,80990524680,60],p [ez,gc,ec,d8,dK,ej,w,r,j,f,K,h,bV,dr,b,V,q,bd] [2205942771,-13219087492,-10376739336,-344088728,-1771915940,10376739336,8310261112,6912444456,821887480,66913562540,384660120,549555060,732860660,928200780,2781613788,12443217560,26996841560,20],p [ez,dN,ec,d8,ej,w,r,j,f,K,h,bV,dr,d2,b,V,q,bd] [6617828313,-37885346536,-31130218008,-1032266184,31130218008,24930783336,20737333368,2465662440,200740687620,1153980360,1648665180,2198581980,2784602340,1771915940,8344841364,37329652680,80990524680,60],p [ez,ec,d8,ej,w,r,j,f,K,h,bV,dr,ls,hS,b,V,q,bd] [2205942771,-10376739336,-344088728,10376739336,8310261112,6912444456,821887480,66913562540,384660120,549555060,732860660,928200780,11447171552,1771915940,2781613788,12443217560,26996841560,20],p [bA,fF,i,N,bw,dh,r,j,f,bV,dr,w8,f3,b,f8,q,hm,bd] [109911012,542121228,4310569656,109911012,2158910476,76932024,5609921620,164377496,13382712508,146572132,185640156,609659581,354383188,2218374980,1506878236,4747336072,4229740944,4],p [bn,w,i,bw,dG,f,K,c,h,dM,lu,g,dd,b,lw,bf,q,bd] [95297243,242567400,173214744,501363442,36643033,3345678127,19233006,88595797,27477753,1264141200,46410039,41094374,432364139,312026345,432364139,38608688,1349842078,1],p [bn,w,i,bw,f,bl,c,h,dM,lx,gR,g,dd,b,lz,bf,q,bd] [95297243,242567400,173214744,501363442,3345678127,36643033,88595797,27477753,1264141200,46410039,19233006,41094374,432364139,312026345,432364139,38608688,1349842078,1],p [bn,w,i,bw,f,c,h,dM,lA,gR,g,fk,dd,b,lC,bf,q,bd] [95297243,242567400,173214744,501363442,3345678127,88595797,27477753,1264141200,36643033,19233006,41094374,46410039,432364139,312026345,432364139,38608688,1349842078,1],p [dt,bn,i,f,c,h,em,dZ,dB,fG,gd,fk,d6,b,J,d0,q,bd] [930630712,1086673026,182051992,6691356254,177191594,34408319,3316141766,102735935,833378016,73286066,38466012,92820078,20547187,1109187490,3107643580,2688235620,2596948221,2],p [wf,w,bw,dm,r,f,h,lE,e5,g,ed,dd,f3,wg,wh,b,q,bd] [92820078,389837557,413233572,666710688,26234669,6691356254,54955506,436129818,467961400,82188748,95297243,297392234,177191594,38466012,73286066,719349933,2032973468,2],p [ws,z,w,N,da,dh,r,b2,f,d,c,h,dM,bV,wt,g,q,bd] [2205942771,-10376739336,1533335976,3599814200,6776925136,384660120,2917133108,3995311348,66913562540,3943902928,1771915940,549555060,11447171552,732860660,928200780,821887480,20219916424,20],p [hW,z,w,dG,b2,j,f,K,b5,d,c,h,dM,dp,wu,V,q,bd] [764323829,-4014159516,2308322772,146572132,89947792,164377496,13382712508,76932024,4014159516,2653899944,354383188,109911012,6167057608,185640156,3231352748,2488643512,8630721060,4],p [hW,z,w,dG,r,f,K,d,c,h,de,dZ,dM,dp,b,bf,q,bd] [2205942771,-10376739336,8310261112,732860660,6912444456,66913562540,384660120,344088728,1771915940,549555060,821887480,10376739336,11447171552,928200780,2781613788,12443217560,26996841560,20],p [hY,ec,d8,z,w,dh,r,j,f,bl,c,h,dM,gS,b,V,q,bd] [2205942771,-10376739336,-344088728,-10376739336,8310261112,384660120,6912444456,821887480,66913562540,732860660,1771915940,549555060,11447171552,928200780,2781613788,12443217560,26996841560,20],p [hY,z,w,dh,r,f,bl,d,c,h,de,dZ,dM,gS,b,bf,q,bd] [2205942771,-10376739336,8310261112,384660120,6912444456,66913562540,732860660,344088728,1771915940,549555060,821887480,10376739336,11447171552,928200780,2781613788,12443217560,26996841560,20],p [ww,dt,z,bg,bA,i,N,j,f,K,d,c,bV,gS,b,q,bF,bd] [-1828978743,9945267232,10860045392,4339651956,329733036,10950077416,2488643512,493132488,40148137524,230796072,1017257256,1063149564,439716396,556920468,6655124940,11528719944,1829177440,12],p [dt,z,bg,bA,N,dh,f,b5,c,bV,dr,fm,d6,wx,b,J,q,bd] [894091177184,1064383664976,363110934844,994922268,76325874856,9001046808,1565777363436,8941517648,41462832996,17148939444,21719898252,166247500065,11864666136,28226497512,259549872660,693462888992,208296904712,468],p [dt,z,bg,bA,i,N,dh,f,d,c,bV,dr,wy,fm,b,q,bF,bd] [9945267232,10202535408,4010896964,329733036,10621322424,2159888520,230796072,40148137524,2989787208,1063149564,439716396,556920468,493132488,1828978743,6655124940,11857474936,2486687424,12],p [dt,z,i,dh,eS,f,d,c,bV,dr,g,fm,eJ,ef,b,o,wz,bd] [663188240160,317634659400,613220301352,1153980360,105878639800,200740687620,607964016432,5315747820,2198581980,2784602340,18664826340,124169000715,93434582240,11832143736,33275624700,16199163900,22015622292,60],p [dt,z,wA,N,dh,j,f,b5,U,c,bV,dr,fm,eJ,b,q,bF,bd] [6428114848,422165288,329733036,3925685672,230796072,493132488,40148137524,1461667936,4311126480,1063149564,439716396,556920468,1169512671,5809518896,6655124940,4579067144,2500742216,12],p [dt,z,bg,dh,f,b5,c,fD,bV,dr,g,fm,fg,b,o,J,q,bd] [15220995808,18624417480,6902905856,230796072,40148137524,435634908,1063149564,3459335298,439716396,556920468,3732965268,2818177851,164866518,6655124940,3239832780,26494839090,26267865694,12],p [dt,z,bg,i,W,dh,f,d,c,bV,dr,g,fm,eT,eU,b,o,bd] [24013876768,32685008736,11734981244,15114759556,12894797924,230796072,40148137524,8271384048,1063149564,439716396,556920468,3732965268,4466843031,4168600176,329733036,6655124940,3239832780,12],p [dt,z,bg,W,dh,f,d,c,bV,dr,g,fm,eT,eU,b,o,q,bd] [24013876768,32685008736,11734981244,28009557480,230796072,40148137524,8271384048,1063149564,439716396,556920468,3732965268,4466843031,4168600176,329733036,6655124940,3239832780,15114759556,12]]
@[reducible] def c36:List FQ.C:=[p [dt,z,bg,bA,i,N,dh,j,f,d,c,bV,dr,wB,b,q,bF,bd] [9945267232,10860045392,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,1063149564,439716396,556920468,1828978743,6655124940,11528719944,1829177440,12],p [gc,z,dK,w,N,da,dh,r,b2,f,d,h,bV,dp,g,wC,q,bd] [-13219087492,-10376739336,-1771915940,1533335976,3599814200,6776925136,384660120,2917133108,3995311348,66913562540,3943902928,549555060,732860660,928200780,821887480,2205942771,20219916424,20],p [wD,gc,z,dK,w,N,da,r,b2,f,K,d,h,bV,dp,g,q,bd] [2205942771,-13219087492,-10376739336,-1771915940,1533335976,3599814200,6776925136,2917133108,3995311348,66913562540,384660120,3943902928,549555060,732860660,928200780,821887480,20219916424,20],p [gc,z,dK,bg,bA,i,N,dh,j,f,d,bV,dp,wE,b,q,bF,bd] [8882117668,10860045392,-1063149564,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,439716396,556920468,1828978743,6655124940,11528719944,1829177440,12],p [dN,z,w,N,da,dh,r,b2,f,d,h,bV,dp,d2,g,wF,q,bd] [-37885346536,-31130218008,4600007928,10799442600,20330775408,1153980360,8751399324,11985934044,200740687620,11831708784,1648665180,2198581980,2784602340,1771915940,2465662440,6617828313,60659749272,60],p [eg,dN,z,hZ,dG,r,f,K,h,dp,d2,dV,b,gC,J,V,q,bd] [-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,40148137524,230796072,329733036,556920468,354383188,493132488,6655124940,8732426400,19738173432,6479665560,16198104936,12],p [eg,dN,z,hZ,dG,r,j,f,K,h,dp,d2,b,gC,J,V,q,bd] [-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,493132488,40148137524,230796072,329733036,556920468,354383188,6655124940,8732426400,19738173432,7465930536,16198104936,12],p [eg,dN,z,i,W,dG,j,f,K,h,fZ,dp,d2,eJ,b,J,V,bd] [-1169512671,5719348472,422165288,2078324928,422417288,439716396,493132488,40148137524,230796072,329733036,7888095824,556920468,354383188,8310261112,6655124940,8927170104,7465930536,12],p [eg,dN,z,j1,dG,r,j,f,K,h,fZ,dp,d2,b,J,V,q,bd] [973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,246566244,20074068762,115398036,164866518,1866482634,278460234,177191594,3327562470,9869086716,3732965268,8099052468,6],p [eg,dN,ec,d8,z,bA,W,dG,r,j,f,K,dp,lT,d2,b,V,bd] [-1828978743,30253463560,12359489796,4081101276,12689222832,329733036,15657072156,439716396,19555128048,493132488,40148137524,230796072,556920468,31525444056,354383188,6655124940,7465930536,12],p [dN,z,bg,bA,i,N,dh,j,f,d,bV,dp,wW,d2,b,q,bF,bd] [9236500856,10860045392,4339651956,329733036,10950077416,2488643512,230796072,493132488,40148137524,1017257256,439716396,556920468,1828978743,354383188,6655124940,11528719944,1829177440,12],p [z,bg,w,N,da,dh,r,f,h,bV,dp,g,hS,f3,b,q,bF,bd] [-56699252,196361638,104034811,359981420,285802746,38466012,641945659,6691356254,54955506,73286066,92820078,82188748,145405938,31785656,433547187,2217519772,342590981,2],p [y,f4,e7,w,i,D,j,e,d,c,h,F,eA,lZ,q0,eK,V,b6] [2816235996,9654063316,110900268,2805667556,1416552588,39498528,113270416,218668856,13740652484,185955604,62916676,35844792,388302855,2795035116,2795035116,2795035116,1258325528,4],p [q1,ej,w,i,N,bR,j,f,b5,d,h,bS,bx,jx,du,b,q,bT] [415876005,3999713289,3280705848,1391862216,1572906910,148119480,424764060,820008210,2426806379,9657068803,235937535,5205862233,134417970,456207384,697333515,7240547487,2591157105,15],p [ej,w,i,N,bR,j,f,b5,d,h,bS,bx,dQ,q2,du,b,q,bT] [3999713289,3280705848,1391862216,1572906910,148119480,424764060,820008210,2426806379,9657068803,235937535,5205862233,134417970,415876005,872083389,697333515,7240547487,2591157105,15],p [gU,j3,ej,W,N,j,f,K,d,x,h,bS,bx,dQ,du,b,gz,bT] [253830977,5482775522,2516651056,627094230,2516651056,679622496,1312013136,236991168,4719405206,3675954390,377500056,563599160,215068752,665401608,1115733624,13867880870,2966124466,24],p [bA,j3,i,N,bw,bR,r,j,f,bx,dQ,x3,du,b,f8,q,hm,bT] [15729169,65427083,145578537,15729169,267393875,9874632,2610930,28317604,54667214,8961198,27725067,82676307,46488901,701416889,186237623,91587555,578243645,1],p [bn,w,i,eW,f,K,d,c,h,bS,q3,g,dd,b,q5,bf,q,bT] [328743212,778987234,2156630202,53767188,328003284,59247792,2700369652,278933406,94375014,3936591908,166350402,169905624,1333237763,3429514100,1333237763,1547677044,1036462842,6],p [bn,w,i,f,bl,d,c,h,bS,q6,f5,g,dd,b,q8,bf,q,bT] [328743212,778987234,2156630202,328003284,53767188,2700369652,278933406,94375014,3936591908,166350402,59247792,169905624,1333237763,3429514100,1333237763,1547677044,1036462842,6],p [bn,w,i,f,d,c,h,bS,gV,f5,g,gf,dd,b,qa,bf,q,bT] [328743212,778987234,2156630202,328003284,2700369652,278933406,94375014,3936591908,53767188,59247792,169905624,166350402,1333237763,3429514100,1333237763,1547677044,1036462842,6],p [bn,x5,w,i,W,dm,f,h,gg,g,dd,du,qf,gh,b,d0,b8,bT] [740910335,166350402,366820111,778515049,326413993,311175675,328003284,94375014,665437398,169905624,445715784,278933406,59247792,53767188,3841681223,1236501369,1051701160,6],p [gU,z,w,i,W,N,fa,da,f,K,d,c,h,bS,bx,dQ,g,bT] [476454349,-1101980329,416182357,1160720394,325802734,257946174,1510188356,844034155,164001642,29623896,5499230607,139466703,47187507,1505781086,26883594,83175201,84952812,3],p [gj,z,w,i,W,N,da,bR,f,d,c,h,bS,bx,j5,g,b,bT] [290694463,-1333237763,190241143,424345634,39608438,429910290,903327473,49373160,273336070,3124630921,232444505,78645845,1502842906,44805990,138625335,141588020,1510188356,5],p [qg,z,w,i,W,N,da,eW,f,K,d,c,h,bS,er,g,b,bT] [290694463,-1333237763,190241143,424345634,39608438,429910290,903327473,44805990,273336070,49373160,3124630921,232444505,78645845,1502842906,138625335,141588020,1510188356,5]]
@[reducible] def c37:List FQ.C:=[p [gW,z,qh,w,da,bR,j,f,bl,d,c,h,bS,gX,b,V,q,bT] [34941189,-127461331,231977036,44856985,127461331,9874632,28317604,54667214,8961198,260571683,46488901,15729169,22196138,27725067,401637242,314581382,45282476,1],p [gW,z,w,i,bR,f,bl,d,c,h,de,dZ,bS,gX,b,bf,q,bT] [290694463,-1333237763,1093568616,463954072,49373160,273336070,44805990,2694720631,232444505,78645845,141588020,1333237763,1502842906,138625335,2413515829,1572906910,863719035,5],p [eL,dl,z,bg,bA,i,W,N,j,f,K,d,c,bx,gX,b,bF,bT] [-248028921,1351337450,1514524567,593972814,47187507,2308098731,122928900,314581382,84952812,164001642,29623896,2340329742,139466703,26883594,83175201,2104250667,220206368,3],p [dl,z,bg,bA,i,W,N,bR,f,d,c,bx,dQ,gk,d6,b,bF,bT] [2257500778,2562275915,891307656,25949304,1111679962,505216554,243787372,29623896,164001642,1342134201,139466703,26883594,83175201,417934545,21238203,2104250667,191888764,3],p [dl,z,W,bR,eS,f,c,bx,dQ,xc,g,gk,eJ,ef,b,o,bF,bT] [21460614916,8170315694,4130947262,217241904,4656704128,1202678708,1022755822,197146356,609951474,9021209192,3460395202,2857003908,1783402976,173020859,15431171558,2837407914,879271136,22],p [dl,z,bg,bR,f,c,fD,bx,dQ,g,eQ,gk,fg,b,o,J,q,bT] [4212675124,5168152182,1880009084,59247792,328003284,278933406,1833321207,53767188,166350402,943744146,11988,779182884,47187507,4208501334,773838522,5349280833,6543893683,6],p [dl,z,bg,i,W,bR,f,d,c,bx,dQ,g,gk,eT,eU,b,o,bT] [3364671082,4471600347,1569177296,1254244408,3410315231,29623896,164001642,3378454896,139466703,26883594,83175201,471872073,625528977,471869076,47187507,2104250667,386919261,3],p [dl,z,bg,bA,xd,i,W,N,bR,f,d,c,bx,dQ,gl,b,bF,bT] [13974363706,15726223799,5940425010,382211157,42476406,20418918529,1870935408,2689644418,266615064,1476014778,21105444084,1255200327,241952346,748576809,2572071537,18938256003,1925222104,27],p [dl,z,i,bR,eS,f,b5,c,bx,dQ,g,gl,eJ,ef,b,o,q,bT] [4212675124,1408157990,1686158158,59247792,1930252664,328003284,1880021072,278933406,53767188,166350402,943744146,779182884,886051328,47187507,4208501334,773838522,1194612850,6],p [dl,z,bg,i,bR,f,c,fD,bx,dQ,g,eQ,gl,fg,b,o,q,bT] [4212675124,5168152182,1880009084,3566187222,59247792,328003284,278933406,50227596,53767188,166350402,943744146,11988,779182884,47187507,4208501334,773838522,1194612850,6],p [dl,z,bg,i,W,bR,f,d,c,bx,dQ,g,gl,eT,eU,b,o,bT] [3364671082,4471600347,1569177296,1254244408,3410315231,29623896,164001642,3378454896,139466703,26883594,83175201,471872073,625528977,471869076,47187507,2104250667,386919261,3],p [gY,z,dK,w,i,W,N,da,bR,f,d,h,bx,er,g,xe,b,bT] [-1735287411,-1333237763,-232444505,190241143,424345634,39608438,429910290,903327473,49373160,273336070,3124630921,78645845,44805990,138625335,141588020,290694463,1510188356,5],p [xf,gY,z,dK,w,i,W,N,da,f,K,d,h,bx,er,g,b,bT] [290694463,-1735287411,-1333237763,-232444505,190241143,424345634,39608438,429910290,903327473,273336070,49373160,3124630921,78645845,44805990,138625335,141588020,1510188356,5],p [gY,z,dK,bg,i,N,bR,j,f,b5,h,bx,er,xg,b,q,bF,bT] [4959761373,7449205291,-976266921,3462409823,3880020863,2202069674,207367272,594669684,1148011494,735954504,330312549,188185158,582226407,1075577349,14729754669,165210124,730160666,21],p [fJ,z,w,i,W,N,da,bR,f,d,h,bx,er,d2,g,xh,b,bT] [-4973417728,-3999713289,570723429,1273036902,118825314,1289730870,2709982419,148119480,820008210,9373892763,235937535,134417970,415876005,232444505,424764060,872083389,4530565068,15],p [fJ,z,bg,w,W,eW,j,f,K,b5,x,h,er,fK,d2,b,V,bT] [463426248,246557409,158722585,307307814,56873487,26883594,84952812,164001642,29623896,229610346,375448945,47187507,83175201,791831268,46488901,1796942853,943744146,3],p [xl,fJ,z,w,i,eW,f,K,d,h,de,dZ,er,d2,b,bf,q,bT] [872083389,-4973417728,-3999713289,3280705848,1391862216,134417970,820008210,148119480,8084161893,235937535,424764060,3999713289,415876005,232444505,7240547487,4718720730,2591157105,15],p [fJ,z,bg,bA,i,W,N,bR,j,f,d,bx,er,xm,d2,b,bF,bT] [1258359648,1514524567,593972814,47187507,2308098731,122928900,314581382,29623896,84952812,164001642,2340329742,26883594,83175201,248028921,46488901,2104250667,220206368,3],p [z,bg,i,W,N,da,bR,f,d,h,bx,er,g,j6,du,b,bF,bT] [126013425,230422471,373018265,19498864,257946174,307307814,29623896,164001642,1075765752,47187507,26883594,83175201,84952812,110950165,28516538,1489635039,120543984,3],p [xr,D,r,e,c,h,F,bz,g,gn,lZ,b,o,q0,J,eK,q,b4] [3769806296,96839174,2414084748,200,533002276,55815916,30101560,30447392,862145646,785405279,1022757502,866131966,700869100,1022757502,3481342360,1022757502,2747016794,2],p [w,W,en,N,bw,bR,r,j,f,U,h,bS,bx,fL,eh,du,b,bP] [1570810558,29342725,2155537919,2155537919,235233024,242097935,1352470529,403191365,500,2391118551,139539790,5306829578,75253900,76118480,1570462950,1332505690,594519357,5],p [w,en,N,bR,r,f,b5,x,h,bS,bx,g,e9,fL,du,b,o,bP] [3769806296,6195631378,2327486616,484195870,4530811148,1000,3868144762,58685450,279079580,8100918436,150507800,819498306,785231475,152236960,2665011380,560853534,13115576,10],p [w,en,N,bR,r,f,b5,x,h,de,bS,bx,fL,eh,du,b,J,bP] [1570810558,2155537919,1436909410,242097935,1323127804,500,718628509,29342725,139539790,403191365,5306829578,75253900,76118480,1570462950,1332505690,594519357,983204258,5],p [w,W,N,bR,f,d,h,de,bS,bx,e9,d6,fC,fL,du,b,bf,bP] [65138929772,10552301700,9636808680,7553455572,15600,9200125388,2426279712,4870123644,255243460264,2347921680,52521214967,1927361736,161086415828,2374896576,41574177528,2419363576,86310677376,156]]
@[reducible] def c38:List FQ.C:=[p [w,en,N,bR,r,f,b5,d,x,h,de,bS,bx,e9,fL,du,b,bP] [3769806296,6195631378,2873818820,484195870,4530811148,1000,3321812558,546332204,58685450,279079580,806382730,8100918436,150507800,785231475,152236960,2665011380,560853534,10],p [bn,w,i,W,bw,eW,j,f,K,U,c,h,bS,ql,dd,b,q5,bP] [-292020094,1022757502,963680868,35211270,5354104934,90304680,483829638,600,290517522,181231058,1599006828,167447748,8218049336,91342176,3097815689,1575638396,3097815689,6],p [bn,w,i,W,bw,j,f,bl,U,c,h,bS,er,f5,dd,b,q8,bP] [-292020094,1022757502,963680868,35211270,5354104934,483829638,600,90304680,181231058,1599006828,167447748,8218049336,91342176,290517522,3097815689,1575638396,3097815689,6],p [bn,w,i,W,bw,j,f,U,c,h,bS,gV,f5,gf,dd,b,qa,bP] [-292020094,1022757502,963680868,35211270,5354104934,483829638,600,181231058,1599006828,167447748,8218049336,90304680,290517522,91342176,3097815689,1575638396,3097815689,6],p [bn,gZ,w,i,W,bw,j,f,U,h,gg,dd,du,qf,gh,b,xu,bP] [-292020094,91342176,1022757502,963680868,35211270,5354104934,483829638,600,181231058,167447748,775925736,3097815689,1599006828,290517522,90304680,1575638396,2260282607,6],p [bn,dK,gZ,w,r,f,l,x,h,gg,e5,dB,g,ey,eV,gh,b,bP] [-146010047,-799503414,45671088,511378751,1547065970,300,458262771,17605635,83723874,387962868,1588249268,1051303650,241914819,145258761,273507780,45152340,787819198,3],p [fJ,bn,gZ,w,r,f,l,x,h,d2,e5,dB,g,ey,eV,gh,b,bP] [-121461730,-146010047,45671088,511378751,1547065970,300,458262771,17605635,83723874,266501138,1588249268,1051303650,241914819,145258761,273507780,45152340,787819198,3],p [bn,gZ,w,r,f,x,h,e5,dB,g,j6,ey,eV,dd,du,gh,b,bP] [-292020094,91342176,1022757502,2177606398,600,35211270,167447748,3176498536,2102607300,483829638,775925736,290517522,88752789,458262771,823081092,90304680,1575638396,6],p [gU,z,w,W,N,fa,b2,j,f,K,b5,d,c,h,bS,bx,gX,bP] [2123186255,-8464827680,6583907608,70422540,3448582584,5150350132,1387115812,967659276,1200,581035044,5016245096,8966581396,3198013656,334895496,8583228520,180609360,182684352,12],p [gj,z,w,W,N,bR,b2,j,f,b5,d,c,h,bS,h0,bx,xx,bP] [2123186255,-13615177812,6583907608,70422540,3448582584,581035044,1387115812,967659276,1200,10166595228,8966581396,3198013656,334895496,18883928784,182684352,180609360,10300700264,12],p [gj,z,w,bR,r,f,x,c,h,de,dZ,bS,h0,bx,b,J,bf,bP] [1821860381,-12391262756,7539612592,968391740,9061622296,2000,117370900,5330022760,558159160,1612765460,12391262756,10871814112,304473920,301015600,1121707068,4654973232,17242912920,20],p [gj,ec,d8,z,w,W,bR,r,j,f,c,h,bS,h0,bx,b,V,bP] [1821860381,-12391262756,4537602332,-12391262756,7539612592,117370900,968391740,9178993196,1612765460,2000,5330022760,558159160,10871814112,304473920,301015600,1121707068,17242912920,20],p [qg,z,w,N,eW,r,j,f,K,b5,d,x,c,h,bS,er,b,bP] [1821860381,-12391262756,7539612592,5747637640,301015600,9061622296,1612765460,2000,968391740,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,1121707068,20],p [gW,z,qh,N,da,bR,b2,f,bl,b5,d,c,h,bS,j5,g,xz,bP] [2582789973,-17248860402,6015920064,5606952800,9840650142,1162070088,9287716692,2400,361218720,1801257460,3193445048,6396027312,669790992,17804867124,365368704,1935318552,9981495222,24],p [gW,dl,z,w,W,N,bR,r,f,bl,x,c,h,j5,xA,g,b,bP] [963708059,8218422120,-8410429200,8940021412,18493647632,8410429200,1743105132,44067130272,3600,541828080,4874026256,9594040968,1004686488,548053056,23156406268,2902977828,6650353976,36],p [eL,dl,z,bg,bA,W,N,bw,r,f,K,c,eX,bx,d6,b,bF,bP] [-33964893837,174907883232,173469900568,61787439866,836826093,74144235674,23615411978,493160124,75273165477,10800,5229315396,28782122904,1644159168,1625484240,2177233371,46771126164,22434919916,108],p [eL,dl,z,xM,qn,f,K,c,eX,bx,g,eJ,j8,b,o,J,xN,bP] [-542626403,3805155888,1207042374,55815916,5357155504,200,96839174,533002276,30447392,30101560,862145646,1207042374,2425821838,866131966,700869100,2274299986,1391327246,2],p [eL,dl,qp,f,K,b5,c,eX,bx,g,ef,j8,b,o,J,q,xP,bP] [213131744,4868748990,11626600417,700,338937109,2011737290,1865507966,106565872,105355460,3017509761,201173729,2011929638,3031461881,2453041850,12184698260,1970849823,206991752,7],p [eL,dl,z,eS,r,f,K,x,c,eX,bx,qq,g,ef,b,o,J,bP] [-947748343,7618453084,2418155402,1859996242,2483901024,400,193678348,2355738444,1066004552,60894784,60203120,4192260506,1724291292,55815916,1732263932,1401738200,6962684720,4],p [eL,dl,z,qr,qn,f,K,c,eX,bx,g,eJ,ef,j8,b,o,J,bP] [-13969241524,121681012262,35801225611,618045730,135117517435,7200,3486210264,19188081936,1096106112,1083656160,31037243256,28844589381,695663623,58111714002,31180750776,25231287600,96483735579,72],p [eL,dl,z,qr,eS,r,f,K,x,c,eX,bx,qq,g,b,o,J,bP] [-389589183,4827657284,1022757502,111631832,1022757502,4828169496,400,193678348,3472056764,1066004552,60894784,60203120,4471340086,1724291292,1732263932,1401738200,6962684720,4],p [eL,dl,ec,d8,z,i,W,j,f,K,c,eX,bx,ef,b,V,bF,bP] [-2843245029,14470838240,1387728220,-20521488928,3062205700,2250123620,70422540,967659276,1200,581035044,3198013656,182684352,180609360,167447748,5196791796,10345747752,9772249232,12],p [eL,dl,z,qp,r,f,K,b5,c,eX,bx,g,fg,el,o,J,q,bP] [692402181,449878016,-1166132132,6560602096,6448801596,400,193678348,607972972,1066004552,60894784,60203120,1724291292,55815916,1732263932,1401738200,8079003040,2209162460,4],p [eL,dl,z,bg,W,f,K,d,x,c,eX,bx,g,eT,eU,b,o,bP] [-1505907503,7800461600,11075689188,4283264764,10365893268,400,193678348,3403208548,738383220,1066004552,60894784,60203120,1724291292,2332264264,111631832,1732263932,1401738200,4]]
@[reducible] def c39:List FQ.C:=[p [dl,z,bg,bA,i,W,N,bR,j,f,d,c,bx,xS,gk,b,bF,bP] [9112510304,7376499372,3496728820,334895496,5264183084,3902046856,3448582584,581035044,967659276,1200,2841924732,3198013656,180609360,182684352,1838558541,5196791796,2778791592,12],p [dl,z,bg,bA,i,W,N,bR,j,f,d,c,qk,bx,gl,b,bF,bP] [9112510304,7376499372,3496728820,334895496,5264183084,3902046856,3448582584,581035044,967659276,1200,2841924732,3198013656,182684352,180609360,1838558541,5196791796,2778791592,12],p [gY,z,dK,w,N,bR,r,j,f,b5,d,x,h,bx,dQ,b,bF,bP] [-1945574452,-2259890522,-1599006828,1168767549,1724291292,290517522,3082858765,483829638,600,535599230,3242775932,35211270,167447748,90304680,91342176,1429628349,1821860381,6],p [fJ,z,w,N,bR,r,j,f,b5,d,x,h,bx,dQ,d2,b,bF,bP] [-1412572176,-2259890522,1168767549,1724291292,290517522,3082858765,483829638,600,535599230,3242775932,35211270,167447748,90304680,91342176,533002276,1429628349,1821860381,6],p [z,bg,w,N,bR,r,j,f,b5,x,h,bx,dQ,xT,j6,b,bF,bP] [-2898393078,810693983,2337535098,3448582584,581035044,5355023547,967659276,1200,1881892443,881116523,334895496,180609360,182684352,693135248,3198013656,2859256698,2022332796,12],p [w,W,en,dw,f,b5,d,h,dx,dE,g,fM,eh,eM,b,o,q,bL] [86657419,317900623,118749810,18414465,64197625,118749810,108229099,10863650,371716051,8865367,147715493,4190061,144588785,70989115,626693373,120339825,396598479,1],p [w,i,en,dw,f,b5,d,h,dx,dE,g,es,fM,eM,b,o,q,bL] [462300704,924589408,822012324,73657860,256790500,822012324,548587424,43454600,1024180092,35461468,590861972,144588785,16760244,283956460,2391102464,481359300,314791424,4],p [w,i,en,N,dw,f,b5,d,h,dx,de,dE,fM,eh,eM,b,q,bL] [259972257,953701869,356249430,295430986,55243395,192592875,60818444,620118283,32590950,1115148153,82127004,26596101,12570183,433766355,212967345,1880080119,236093568,3],p [w,i,N,dw,f,d,h,dx,dE,es,d6,fC,fM,eM,b,bf,q,bL] [183952489,381899097,34219585,18414465,64197625,595627438,4019733,530049131,8865367,121773480,6843917,342505135,4190061,70989115,529398303,124333061,44478271,1],p [w,i,en,N,dw,f,b5,d,h,dx,de,dE,es,fM,eM,b,q,bL] [1386902112,2773768224,2466036972,1181723944,220973580,770371500,1284313028,2827486216,130363800,3072540276,328508016,106384404,433766355,50280732,851869380,7173307392,944374272,12],p [bn,w,i,ja,f,K,d,c,h,dx,qw,g,dd,b,y1,bf,q,bL] [-27107332,94148298,873300866,17730734,128395250,36828930,137291658,141978230,21727300,918120032,8380122,54751336,342505135,1332553286,342505135,481359300,157395712,2],p [bn,w,i,f,bl,d,c,h,dx,jb,h2,g,dd,b,y3,bf,q,bL] [-27107332,94148298,873300866,128395250,17730734,137291658,141978230,21727300,918120032,8380122,36828930,54751336,342505135,1332553286,342505135,481359300,157395712,2],p [bn,w,i,f,d,c,h,dx,qx,h2,g,qy,dd,b,y5,bf,q,bL] [-27107332,94148298,873300866,128395250,137291658,141978230,21727300,918120032,17730734,36828930,54751336,8380122,342505135,1332553286,342505135,481359300,157395712,2],p [et,bn,W,N,f,c,h,de,dB,jc,jd,je,d6,b,J,d0,b8,bL] [13105114732,3518085134,10262582449,393474280,3723462250,4117368670,551396844,1273009320,1127516251,514191286,243023538,1068038970,78694856,41374345936,21609412871,12912593286,14433583817,58],p [bn,gq,w,i,f,d,h,jf,g,dd,eM,y7,gr,b,y8,bf,q,bL] [-27107332,8380122,94148298,873300866,128395250,137291658,21727300,75918818,54751336,342505135,141978230,36828930,17730734,1332553286,246044861,481359300,157395712,2],p [bn,dK,gq,w,i,W,dm,f,h,jf,e5,g,ey,eV,gr,b,b8,bL] [-13553666,-70989115,4190061,47074149,87607497,247217451,240679650,64197625,10863650,37959409,16589828,27375668,18414465,29815672,8865367,666276643,85235657,1],p [h3,bn,gq,w,W,f,l,h,d2,g,ey,eV,gr,b,o,J,b8,bL] [-42889112,-40660998,12570183,141222447,282435894,192592875,508985943,32590950,70989115,443146479,55243395,89447016,26596101,1998829929,361019475,821577918,518529462,3],p [h3,d8,bn,gq,w,i,j,f,h,fN,d2,ey,eV,gr,b,V,q,bL] [-42889112,821577918,-40660998,12570183,141222447,282435894,82127004,192592875,32590950,1027515405,70989115,55243395,89447016,26596101,1998829929,886292958,236093568,3],p [bn,gq,w,i,W,dm,f,h,e5,g,qB,ey,eV,eM,gr,b,b8,bL] [-13553666,4190061,47074149,87607497,247217451,240679650,64197625,10863650,16589828,27375668,37959409,18414465,29815672,33029706,8865367,666276643,85235657,1],p [ye,z,w,i,W,N,fa,da,f,K,d,c,h,dx,dE,yf,g,bL] [188361792,-363002776,147798340,657067762,204078370,80226550,787498475,282776226,64197625,18414465,2107369746,70989115,10863650,500055298,8865367,4190061,27375668,1],p [yg,z,i,W,N,da,dw,j,f,d,c,h,dx,yh,dE,g,b,bL] [61724194,-411006162,388540064,73754640,179855810,231150352,36828930,29104065,128395250,454149522,141978230,21727300,370111816,8380122,17730734,25647271,964400880,2],p [yj,z,i,W,N,da,ja,j,f,K,d,c,h,dx,jb,g,b,bL] [61724194,-411006162,388540064,73754640,179855810,231150352,17730734,29104065,128395250,36828930,454149522,141978230,21727300,370111816,8380122,25647271,964400880,2],p [fs,z,i,W,N,da,dw,j,f,bl,b5,d,c,h,dx,ft,yk,bL] [454236621,-2786411223,1306110756,833932620,295430986,1070026188,55243395,82127004,192592875,26596101,1420954049,5046675514,212967345,32590950,4894971684,12570183,3616503300,3],p [fs,z,w,i,dw,j,f,bl,d,c,h,dx,fZ,ft,b,V,q,bL] [30862097,-205503081,115575176,231147352,18414465,27375668,64197625,8865367,137146856,70989115,10863650,185055908,205503081,4190061,597775616,295430986,78697856,1]]
@[reducible] def c40:List FQ.C:=[p [fs,z,bA,w,dw,r,b2,j,f,bl,d,c,dx,ft,hp,V,q,bL] [710824387,-2141940010,21727300,1616259938,36828930,231716090,189558354,54751336,128395250,17730734,3188770042,141978230,3831979512,8380122,2163667310,590861972,4463003032,2],p [fs,z,w,i,dw,f,bl,d,c,h,dx,de,dZ,ft,b,bf,q,bL] [30862097,-205503081,115575176,231147352,18414465,64197625,8865367,137146856,70989115,10863650,185055908,27375668,205503081,4190061,597775616,295430986,78697856,1],p [fs,ec,d8,z,w,i,dw,j,f,bl,c,h,dx,ft,b,V,q,bL] [30862097,-205503081,-137146856,-205503081,115575176,231147352,18414465,27375668,64197625,8865367,70989115,10863650,185055908,4190061,597775616,295430986,78697856,1],p [gs,et,z,bg,bA,i,W,N,f,K,d,c,gu,dE,d6,b,bF,bL] [-310212381,1593091860,1597409371,569894411,12059199,852339975,448518797,226991816,192592875,55243395,670440660,212967345,12570183,26596101,20531751,2140052376,202873418,3],p [gs,et,z,i,eS,f,K,d,c,gu,dE,g,ef,b,o,q,yn,bL] [-7590099100,40275947960,19008222710,30747515598,11687378520,641976250,184144650,25184503598,709891150,41900610,88653670,1477154930,732084419,7133507920,1203398250,12474357080,1355532338,10],p [gs,et,bg,yp,i,f,K,b5,d,c,gu,dE,g,b,o,q,bF,bL] [-161552946,738867368,154208539,65181900,1309942299,385185750,110486790,462625617,1361473827,425934690,25140366,53192202,886292958,4280104752,722038950,317978597,847334682,6],p [gs,et,z,bg,W,f,K,c,fD,gu,dE,g,fg,b,o,q,bF,bL] [-243731223,1238525684,1166921883,443292211,1236922359,192592875,55243395,212967345,180005091,12570183,26596101,443146479,16295475,2140052376,361019475,2221557989,234473958,3],p [gs,et,z,bg,i,W,f,K,d,c,gu,dE,g,eT,eU,b,o,bL] [-135561991,702539228,979835933,370770723,427032466,913413353,64197625,18414465,784144619,70989115,4190061,8865367,147715493,186794486,10863650,713350792,120339825,1],p [et,z,bg,bA,i,W,N,dw,j,f,d,c,dE,yq,yr,b,bF,bL] [717070484,584509655,282449897,32590950,2008961948,78947279,295430986,55243395,82127004,192592875,1635432957,212967345,26596101,12570183,145958373,2140052376,230249086,3],p [et,z,bg,bA,i,W,N,dw,j,f,d,c,qv,dE,ys,b,bF,bL] [717070484,584509655,282449897,32590950,2008961948,78947279,295430986,55243395,82127004,192592875,1635432957,212967345,12570183,26596101,145958373,2140052376,230249086,3],p [yt,z,dK,bg,i,W,N,da,dw,j,f,b5,d,h,dE,jg,b,bL] [-274341517,-60991497,-212967345,154310485,706258484,79769863,295430986,161552946,55243395,82127004,192592875,66939020,58767517,32590950,26596101,12570183,1816946484,3],p [h3,z,bg,i,W,N,da,dw,j,f,b5,d,h,dE,jg,d2,b,bL] [-203352402,-60991497,154310485,706258484,79769863,295430986,161552946,55243395,82127004,192592875,66939020,58767517,32590950,26596101,12570183,70989115,1816946484,3],p [z,bg,i,N,da,dw,f,d,h,dE,jg,g,yu,qB,b,q,bF,bL] [-304372209,32620129,664337991,240679650,161552946,55243395,192592875,855848673,32590950,26596101,12570183,82127004,61374172,212967345,1816946484,41920493,243380712,3],p [yT,qR,fR,df,bh,r,b2,e,e0,d,c,h,dR,bm,yU,f0,q,bQ] [659900840,12758395924,7524756248,5997345200,1100656600,8928292736,596474188,3959407020,6761050724,2214294292,564294080,840097160,16870408228,741178600,1308409919,7878171160,27807488420,20],p [qR,fR,df,bh,r,b2,e,e0,d,c,h,dR,bm,e3,yW,f0,q,bQ] [12758395924,7524756248,5997345200,1100656600,8928292736,596474188,3959407020,6761050724,2214294292,564294080,840097160,16870408228,741178600,659900840,1308409919,7878171160,27807488420,20],p [jr,fF,i,N,bw,bh,r,e,h,bm,e3,yX,f0,b,qT,yY,q,bQ] [112858816,1417695132,3403725692,112858816,3259830672,220131320,4819958280,791881404,168019432,148235720,131980168,716511273,1575634232,1385656412,1729276724,3317480356,4030943736,4],p [ea,dS,W,bw,dh,r,e,f,O,c,dR,bV,bk,hd,b,lw,q,bQ] [-981587282,981587282,1344721258,4893552384,222353580,374632558,1187822106,330196980,2363451348,169288224,7801029490,197970252,252029148,3189598981,1096897336,3189598981,9686967784,6],p [ea,dS,W,bw,r,e,K,O,c,dR,fE,he,bk,hd,b,lz,q,bQ] [-981587282,981587282,1344721258,4893552384,374632558,1187822106,222353580,2363451348,169288224,7801029490,197970252,330196980,252029148,3189598981,1096897336,3189598981,9686967784,6],p [ea,dS,W,bw,r,e,O,c,dR,qU,he,bk,qV,hd,b,lC,q,bQ] [-981587282,981587282,1344721258,4893552384,374632558,1187822106,2363451348,169288224,7801029490,222353580,330196980,252029148,197970252,3189598981,1096897336,3189598981,9686967784,6],p [eb,ea,i,e,O,c,em,dZ,hf,dB,hg,hh,yZ,b,J,d0,q,bQ] [1652455478,420048580,155343468,395940702,787817116,35426979,3410863712,105012145,65990084,1379154980,74117860,110065660,21002429,692828206,3232864122,2241733022,2675736697,2],p [ea,fy,dS,W,bw,r,e,c,js,bk,hd,f0,B4,fz,b,B5,q,bQ] [-981587282,197970252,981587282,1344721258,4893552384,374632558,1187822106,169288224,1200049170,252029148,3189598981,2363451348,330196980,222353580,1096897336,2241107917,9686967784,6],p [ea,qZ,fy,dS,bw,dm,r,e,c,js,e5,bk,fS,fT,fz,b,q,bQ] [-490793641,-1181725674,98985126,490793641,544497081,1902279111,802275520,593911053,84644112,600024585,1287319870,126014574,165098490,309147042,111176790,548448668,2268844152,3],p [gw,ea,fy,dm,r,e,c,h,gx,dB,fS,fT,fz,b,qW,J,b8,bQ] [-206116027,-1472380923,98985126,2698679340,987399573,593911053,84644112,126014574,393908558,63000,165098490,309147042,111176790,1039242309,1472380923,5082311385,1472443923,3],p [gw,ea,qX,fy,dS,e,d,c,h,gx,qY,fS,fT,fz,V,q,b8,bQ] [-206116027,606103695,3253003299,98985126,1039242309,593911053,1218200911,84644112,126014574,393908558,535885765,165098490,309147042,111176790,2698805340,3150193148,1020930115,3]]
@[reducible] def c41:List FQ.C:=[p [gw,d8,ea,fy,dS,r,e,c,h,hU,gx,fS,fT,fz,b,V,q,bQ] [-206116027,3119136821,-490793641,98985126,490793641,2704554631,593911053,84644112,126014574,3189598981,393908558,165098490,309147042,111176790,548448668,2698805340,981524282,3],p [ea,fy,dS,bw,dm,r,e,c,e5,bk,r0,fS,fT,f0,fz,b,q,bQ] [-490793641,98985126,490793641,544497081,1902279111,802275520,593911053,84644112,1287319870,126014574,600024585,165098490,309147042,581701089,111176790,548448668,2268844152,3],p [qS,f6,dS,N,Bd,hj,b2,e,f,d,O,c,dR,bm,e3,bk,q,bQ] [6459628003,-54549569224,1819597496,22836577792,4821531716,31712991432,36146795708,16629509484,4622757720,14662214724,33088318872,2370035136,39696008372,3112950120,2771583528,3528408072,85078459932,84],p [Be,f6,dS,N,hj,bh,r,b2,e,d,O,c,dR,bm,fE,bk,q,bQ] [3925229757,-38275187772,610922252,16311841280,21963346492,3301969800,4821531716,23752769056,11878221060,4962688556,23634513480,1692882240,26976711204,2223535800,1979702520,2520291480,61459118768,60],p [Bg,f6,dS,N,hj,dh,r,b2,e,f,d,O,c,dR,bk,fG,q,bQ] [3925229757,-38275187772,610922252,16311841280,21963346492,2223535800,4821531716,23752769056,11878221060,3301969800,4962688556,23634513480,1692882240,26976711204,2520291480,1979702520,61459118768,60],p [jt,eb,f6,lM,dS,hj,bh,r,e,K,O,c,h,bV,J,V,q,bQ] [-72189769,2208013620,-548448668,3338717528,288759076,548448668,220131320,3240440396,791881404,148235720,1575634232,112858816,168019432,131980168,3427584204,3598407120,5013049016,4],p [jt,eb,f6,ec,d8,jr,W,bh,r,e,K,O,h,bV,Bm,b,V,bQ] [-716511273,9939871668,3317480356,3204621540,2443121480,112858816,4333293700,220131320,5749526288,791881404,148235720,1575634232,168019432,131980168,9781932568,1385656412,3598407120,4],p [jt,f6,dS,bw,bh,r,b2,e,K,O,c,qN,dZ,dR,bV,bf,q,bQ] [1308409919,-12758395924,7524756248,3783050908,1100656600,8928292736,596474188,3959407020,741178600,7878171160,564294080,840097160,12758395924,8992237068,659900840,14208984692,27807488420,20],p [hk,eb,f1,f7,ju,df,e,f,e0,O,bm,e3,Bn,Bp,b,J,q,bQ] [-167225427645,844740157940,888506853876,329737032916,2780280384,120282894592,92650124268,25755364440,35322636104,184349205144,17343579240,15441679656,10424201088,22038530808,162121800204,672557681468,266056910288,468],p [r7,eb,f6,Bq,jr,i,N,e,f,d,O,bm,e3,Br,b,Bs,q,bQ] [-2149533819,10255749868,6359109116,3094300308,338576448,8627535112,3262368256,2375644212,660393960,5933985636,4726902696,444707160,395940504,504058296,4156969236,3593331952,13251616296,12],p [r7,eb,f6,i,Bt,e,f,d,O,bm,e3,bk,Bu,Bv,b,Bw,bG,bQ] [-48253912225,255340147700,119407796460,235395712704,39802738820,3959407020,1100656600,235318750424,7878171160,741178600,659900840,8996017800,33805113620,4579994402,6928282060,8595694724,8155920640,20],p [hk,eb,f1,Bx,df,e,f,U,O,h,bm,e3,By,Bz,b,fU,q,bQ] [-9510649897,43875693284,-6153896484,1685168272,41775044840,13461983868,3742232440,64152213480,26785781944,2856330344,2520007240,2243662856,34453990356,116715800,23556159004,9742505716,25637479916,68],p [hk,eb,f1,f7,e,f,e0,O,fD,bm,e3,bk,BA,b,J,q,bG,bQ] [-3165263163,15672973036,16046817132,6583848524,2375644212,660393960,2011846200,4726902696,2672777184,444707160,395940504,5397610680,169288224,4156969236,26387787204,24890505040,4893552384,12],p [hk,eb,f1,f7,W,e,f,d,O,bm,e3,bk,BB,BC,b,q,bG,bQ] [-1619381801,8233892772,11204522484,4370015788,10565226616,791881404,220131320,3788811436,1575634232,148235720,131980168,1799203560,2469818960,112858816,1385656412,4772536912,1631184128,4],p [eb,f1,f7,ju,W,df,bh,e,e0,O,h,bm,e3,BD,b,fU,q,bQ] [71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84],p [eb,f1,f7,ju,W,df,bh,e,e0,O,h,bm,e3,BE,b,fU,q,bQ] [71790249076,57053812812,27930126656,2370035136,66662770284,25188849840,4622757720,16629509484,3917752452,33088318872,3528408072,3112950120,2771583528,15046736733,29098784652,12613274664,153154059856,84],p [BF,f1,qZ,f7,df,jv,bh,r,b2,e,c,h,bm,jw,bk,fU,q,bQ] [-20773666186,-14931634860,-16544159436,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4624968399,45822108704,42],p [gw,f1,f7,df,jv,bh,r,b2,e,c,h,bm,jw,gx,bk,fU,q,bQ] [-15258946374,-14931634860,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,5514719812,1752907455,4624968399,45822108704,42],p [f1,f7,df,jv,bh,r,b2,e,c,h,bm,jw,bk,BG,r0,fU,q,bQ] [-14931634860,2266950517,11425819950,10306666461,2311378860,13502893314,6063940596,8314754742,1185017568,11296581,1556475060,1385791764,1752907455,4229506750,16544159436,4624968399,45822108704,42]]
@[reducible] def c42:List FQ.C:=[p [w,N,ev,r,j,f,K,b5,d,c,h,bM,jy,ed,dk,b,jz,q,ba] [780194508,820485580,138745584,484014708,163025776,400,75490076,1243267480,909667368,370488536,109845548,2286375552,187159584,885854872,515938265,1456673080,515938265,2058267248,4],p [w,N,r,j,f,bl,b5,d,c,h,bM,jB,f2,ed,dk,b,jC,q,ba] [780194508,820485580,484014708,163025776,400,138745584,1243267480,909667368,370488536,109845548,2286375552,187159584,75490076,885854872,515938265,1456673080,515938265,2058267248,4],p [w,N,r,j,f,b5,d,c,h,bM,gA,f2,ed,dk,fV,b,jE,q,ba] [780194508,820485580,484014708,163025776,400,1243267480,909667368,370488536,109845548,2286375552,138745584,75490076,885854872,515938265,187159584,1456673080,515938265,2058267248,4],p [bn,r9,w,N,ev,r,j,f,b5,d,h,fW,dk,dA,jJ,jK,b,q,ba] [1771709744,187159584,1666049380,820485580,72616563,1369869580,163025776,400,1243267480,909667368,109845548,2656864088,515938265,370488536,75490076,66129021,570818208,2058267248,4],p [bn,w,N,ev,r,b2,j,f,K,b5,d,x,c,h,bM,lj,dk,jz,bD] [23122140792,22453453836,18283572740,1288669140,26626324272,2363364756,2497684500,6000,3242811720,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,865438560,9663021507,9663021507,60],p [bn,w,N,r,b2,j,f,bl,b5,d,x,c,h,bM,e6,f2,dk,jC,bD] [23122140792,22453453836,18283572740,26626324272,2363364756,2497684500,6000,1288669140,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,865438560,3242811720,9663021507,9663021507,60],p [bn,w,N,r,b2,j,f,b5,d,x,c,h,bM,gA,f2,dk,fV,jE,bD] [23122140792,22453453836,18283572740,26626324272,2363364756,2497684500,6000,20368513288,6286778504,51143705100,14933559780,1695341700,34504120536,1288669140,3242811720,9663021507,865438560,9663021507,60],p [tv,w,W,N,r,j,f,b5,x,h,fW,dB,ed,dk,dA,jJ,jK,b,bD] [43271928,544619172,78897800,735434671,843082352,124884225,300,1036300061,2478287455,84767085,2150144877,268115949,524430330,442933683,746677989,162140586,64433457,459885282,3],p [w,N,dG,r,j,f,K,b5,d,c,h,dM,lu,ed,dk,b,lv,q,bd] [5847563355,6221608780,1099290990,3750838371,1232831220,100370343810,576990180,9343500224,6737741872,2657873910,824332590,17170757328,1392301170,6617828313,3891277251,10790248995,3891277251,40495262340,30],p [w,N,r,j,f,bl,b5,d,c,h,dM,lx,gR,ed,dk,b,ly,q,bd] [5847563355,6221608780,3750838371,1232831220,100370343810,1099290990,9343500224,6737741872,2657873910,824332590,17170757328,1392301170,576990180,6617828313,3891277251,10790248995,3891277251,40495262340,30],p [w,N,r,j,f,b5,d,c,h,dM,lA,gR,ed,dk,fk,b,lB,q,bd] [5847563355,6221608780,3750838371,1232831220,100370343810,9343500224,6737741872,2657873910,824332590,17170757328,1099290990,576990180,6617828313,3891277251,1392301170,10790248995,3891277251,40495262340,30],p [wc,w,N,r,j,f,K,b5,d,h,lE,ed,dk,f3,wd,we,b,q,bd] [1392301170,5847563355,6221608780,3750838371,1232831220,100370343810,569606259,9343500224,6737741872,824332590,19828631238,6617828313,3891277251,2657873910,7383921,1099290990,10790248995,40495262340,30],p [eg,dN,z,hZ,dG,r,f,K,h,dp,d2,dV,wH,b,wJ,J,V,q,bd] [-1169512671,22339870696,8732426400,24930783336,439716396,14119780008,40148137524,230796072,329733036,556920468,354383188,493132488,8732426400,6655124940,8732426400,19738173432,6479665560,16198104936,12],p [eg,dN,z,bg,w,dG,f,K,d,h,dp,lQ,d2,dV,lR,j0,V,q,bd] [1825124193,-17412701656,-12501995220,539686752,13310249880,879432792,80296275048,461592144,13764652656,659466072,1113840936,14121055476,708766376,986264976,14121055476,9963901620,12959331120,31856523120,24],p [eg,dN,z,j1,dG,r,f,K,h,dp,lQ,d2,dV,lR,b,J,V,q,bd] [973417623,-1295456320,-1866482634,6232695834,219858198,7059890004,20074068762,115398036,164866518,278460234,1866482634,177191594,246566244,1866482634,3327562470,9869086716,3239832780,8099052468,6],p [bn,w,i,N,eW,j,f,K,b5,d,c,h,bS,q3,dk,b,q4,q,bT] [13953334224,13122823392,5567448864,6291627640,537671880,1699056240,3280032840,592477920,9707225516,38628275212,2789334060,943750140,18034114872,1663504020,3999713289,28962189948,3999713289,10364628420,60],p [bn,w,i,N,j,f,bl,b5,d,c,h,bS,q6,f5,dk,b,q7,q,bT] [13953334224,13122823392,5567448864,6291627640,1699056240,3280032840,537671880,9707225516,38628275212,2789334060,943750140,18034114872,1663504020,592477920,3999713289,28962189948,3999713289,10364628420,60],p [bn,w,i,N,j,f,b5,d,c,h,bS,gV,f5,dk,gf,b,q9,q,bT] [13953334224,13122823392,5567448864,6291627640,1699056240,3280032840,9707225516,38628275212,2789334060,943750140,18034114872,537671880,592477920,3999713289,1663504020,28962189948,3999713289,10364628420,60],p [bn,x4,w,W,N,eW,j,f,b5,d,h,gg,dk,du,qd,qe,b,q,bT] [13953334224,1663504020,13122823392,5567448864,6291627640,457444551,1699056240,3280032840,9707225516,38628275212,943750140,20823448932,3999713289,2789334060,592477920,80227329,28962189948,15932077284,60],p [bn,w,N,eW,r,j,f,K,b5,d,x,c,h,bS,ql,dk,b,q4,bP] [7287441524,7539612592,5747637640,301015600,9061622296,1612765460,2000,968391740,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,3097815689,1121707068,3097815689,20],p [bn,w,N,r,j,f,bl,b5,d,x,c,h,bS,er,f5,dk,b,q7,bP] [7287441524,7539612592,5747637640,9061622296,1612765460,2000,301015600,6643625116,1092664408,117370900,5330022760,558159160,10871814112,304473920,968391740,3097815689,1121707068,3097815689,20],p [bn,w,N,r,j,f,b5,d,x,c,h,bS,gV,f5,dk,gf,b,q9,bP] [7287441524,7539612592,5747637640,9061622296,1612765460,2000,6643625116,1092664408,117370900,5330022760,558159160,10871814112,301015600,968391740,3097815689,304473920,1121707068,3097815689,20],p [bn,xt,w,N,r,j,f,b5,l,U,x,h,gg,dk,du,qd,qe,b,bP] [970700729,45671088,1069734139,943076984,1481658844,241914819,300,731989180,306038749,242794014,17605635,83723874,2063029032,418766541,799503414,145258761,45152340,229463810,3],p [bn,w,i,N,ja,j,f,K,b5,d,c,h,dx,qw,dk,b,y0,q,bL] [1481380656,1386902112,2773768224,1181723944,106384404,328508016,770371500,220973580,1284313028,2827486216,851869380,130363800,2220670896,50280732,616509243,7173307392,616509243,944374272,12]]
@[reducible] def c43:List FQ.C:=[p [bn,w,i,N,j,f,bl,b5,d,c,h,dx,jb,h2,dk,b,y2,q,bL] [1481380656,1386902112,2773768224,1181723944,328508016,770371500,106384404,1284313028,2827486216,851869380,130363800,2220670896,50280732,220973580,616509243,7173307392,616509243,944374272,12],p [bn,w,i,N,j,f,b5,d,c,h,dx,qx,h2,dk,qy,b,y4,q,bL] [1481380656,1386902112,2773768224,1181723944,328508016,770371500,1284313028,2827486216,851869380,130363800,2220670896,106384404,220973580,616509243,50280732,7173307392,616509243,944374272,12],p [bn,qz,w,W,N,j,f,b5,d,h,jf,dk,eM,y6,qA,b,q,b8,bL] [345180098,12570183,334142995,668276990,295430986,82127004,192592875,283330658,631376356,32590950,692639871,144690411,212967345,55243395,26596101,1805909381,841457893,62912665,3],p [h3,bn,qz,W,N,f,h,de,d2,dB,ey,yb,d6,qA,b,J,d0,b8,bL] [-2487568496,10554255402,729070614,30787747347,1180422840,11170386750,1654190532,3819027960,4117368670,3382548753,3204116910,5187926928,236084568,1542573858,124123037808,64828238613,38737779858,43300751451,174],p [hb,fR,df,dh,r,b2,e,f,e0,d,O,c,h,dR,bV,hc,lv,q,bQ] [5233639676,7524756248,5997345200,741178600,8928292736,596474188,3959407020,1100656600,6761050724,2214294292,7878171160,564294080,840097160,8992237068,659900840,3189598981,3189598981,27807488420,20],p [hb,fR,df,r,b2,e,K,e0,d,O,c,h,dR,fE,he,hc,ly,q,bQ] [5233639676,7524756248,5997345200,8928292736,596474188,3959407020,741178600,6761050724,2214294292,7878171160,564294080,840097160,8992237068,659900840,1100656600,3189598981,3189598981,27807488420,20],p [hb,fR,df,r,b2,e,e0,d,O,c,h,dR,qU,he,hc,qV,lB,q,bQ] [5233639676,7524756248,5997345200,8928292736,596474188,3959407020,6761050724,2214294292,7878171160,564294080,840097160,8992237068,741178600,1100656600,3189598981,659900840,3189598981,27807488420,20],p [hb,B0,fR,df,dm,r,e,e0,d,c,h,js,B1,hc,f0,B2,B3,q,bQ] [1818311085,296955378,3117726927,2670843239,83886303,3984177210,1781733159,3020103145,901361288,253932336,378043722,7491020139,251636124,1422736596,3545177022,495295470,333530370,12429483486,9],p [gw,ea,fy,i,e,c,em,B8,gx,dB,fS,fT,Ba,fz,b,J,d0,q,bQ] [-412232054,1260145740,197970252,466030404,1187822106,106280937,10232591136,315036435,787817116,4137464940,330196980,618294084,63007287,222353580,2078484618,9698592366,6725199066,8027210091,6]]
end _FC10_0
private theorem _k0:FQ.allOk 1 _FC10_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC10_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC10_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC10_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC10_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC10_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC10_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC10_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _FC10_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC10_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _FC10_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _FC10_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _FC10_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _FC10_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _FC10_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _FC10_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC10_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _FC10_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _FC10_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _FC10_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FC10_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _FC10_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _FC10_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _FC10_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _FC10_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _FC10_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _FC10_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _FC10_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _FC10_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _FC10_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _FC10_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _FC10_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _FC10_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _FC10_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _FC10_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _FC10_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _FC10_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _FC10_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _FC10_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 17 _FC10_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _FC10_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _FC10_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _FC10_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _FC10_0.c43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashP256x68p6ef663506e:Rules53 .p 256 ⟨1734708982,1175492085,-1643753933,390097254,958865701,-514571812,-343501516,0,92622134,5000,27461387,40756444,-460282642,100,18872519,34686396,46789896⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m8,u8⟩|⟨o6,o5,m8,u8,k7⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k11 0 o6 ezr h.so h.q.hi h.pay.pole.1 h.cz o5 m8 u8 h.q.hv.1 h.q.hr un h.q.hc h.pay.pos h.bi z
  ·exact _P fun z=>FQ.f15 _k11 1 o6 ezr h.so h.q.hi h.pay.pole.1 o5 m8 h.q.hv.1 h.q.hr un h.q.hc h.pay.pos u8 k7 h.bi z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 0 o6 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k14 0 o6 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o7 h.bi hz.hw z
   ·rcases h.zeros60 with ⟨o3,o7⟩|⟨o3,o7⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩
    ·rcases h.cash67 with o4|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o4)
     ·exact _P fun z=>FQ.f16 _k14 1 o6 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 m2 o1 h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k14 2 o6 ezr ez uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 o1 h.bi h.limit o7 z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k14 3 o6 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o4 z
     ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k14 5 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k14 6 o6 ezr h.q.hv.2 u1 erz h.q.hL o4 h.cz h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 hz.hw z
     ·exact _P fun z=>FQ.f16 _k14 7 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k14 9 o6 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX o5 m1 h.bi o4 z
     ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k14 10 o6 ez erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k14 11 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k14 12 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
    ·exact _P fun z=>FQ.f16 _k14 13 o6 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
    ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k14 14 o6 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 16 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k14 18 o6 erz h.q.hL m5 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 16 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k14 19 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k14 20 o6 erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 16 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k14 21 o6 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 16 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
      exact _P fun z=>FQ.f16 _k14 22 o6 m2 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX o5 o1 m1 h.bi k5 z
    ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k14 23 o6 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k15 1 o6 h.q.hL m5 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 2 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o3 h.limit o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k15 3 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k15 4 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o3 h.limit o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k15 5 o6 h.q.hv.2 h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o4 re hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k15 6 o6 h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 2 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o3 h.limit o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k15 3 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k15 4 o6 h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o3 h.limit o4 re hz.hw z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k15 7 o6 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k14 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 15 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k14 17 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k14 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
      exact _P fun z=>FQ.f16 _k15 8 o6 m2 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX o5 m1 h.bi k5 vw z
  ·exact _P fun z=>FQ.f16 _k15 9 o6 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.q.hr h.q.hc o5 h.q.hX m8 az rb h.bi re hz.hw z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 1 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o6 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k15 10 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 o7 az h.bi hz.hw z
   ·exact _P fun z=>FQ.f16 _k15 11 ezr ez h.q.hv.2 erz h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX o5 o6 o1 az h.bi re hz.hw z
  ·exact _P fun z=>FQ.f15 _k11 2 o6 ez uv h.q.hL o5 kwz h.q.hi h.cz h.q.hc h.pay.pos m8 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k11 3 o6 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o5 h.q.hX m8 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k11 4 ez o5 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k15 12 o5 h.so ie uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o1 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k31 0 o5 o1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 cm h.bi h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k15 13 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX m8 o5 cm h.bi gr h.q.he.2 z
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k15 14 o6 h.so ie uv h.cz o5 h.pay.pos hg h.q.hX m8 ut o1 cm h.bi um h.q.he.2 z
   ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
    ·exact _P fun z=>FQ.f17 _k31 1 o6 her o1 av h.q.hi h.pay.pole.1 h.cz o5 h.q.ha h.pay.pos hg h.q.hX m8 cm h.bi o3 ef z
    ·exact _P fun z=>FQ.f17 _k31 2 o6 o7 o3 o1 h.so h.q.hi h.pay.pole.1 h.cz o5 h.pay.pos hg h.q.hX m8 cm h.bi k1 h.q.he.2 z
  ·exact _P fun z=>FQ.f17 _k31 3 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX o5 o6 cm h.bi gr h.q.he.2 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n5:=h.q.he.2;have n6:=h.q.hv.1;have n8:=h.q.hc;have Q0:=h.q.hi;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 0 Q8 av hX Q0 n0 Q5 hL h.q.ha n6 n8 n3 hg wax1 hs o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k31 4 hk Q8 h.q.hv.2 uv hX Q5 hL n8 n3 hg wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 1 Q8 av Q0 n0 Q5 wax2 h.q.ha n6 n8 n3 hg wax3 wax1 hs o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k31 5 hk Q8 h.q.hv.2 uv Q5 wax2 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 2 Q8 av Q0 n0 Q5 h.q.ha n6 n8 n3 hg wax2 wax1 hs o1 wax3 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k31 6 hk Q8 h.q.hv.2 uv Q5 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 um n5 z
   ·exact _P fun z=>FQ.f16 _k15 15 g0x0 Q8 ue Q0 n0 Q5 n8 n3 rv ur ut wax1 hs wax0 wax2 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k42 3 hk y Q8 av hX Q0 n0 Q5 h.q.ha n6 n3 g0x0 o1 cm lmu xmu Q6 n5 z
   ·exact _P fun z=>FQ.f17 _k31 7 y Q8 uv ue Q0 Q5 n3 g0x0 rv ut hs o1 cm lmu xmu Q6 n5 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (255) with o3|o3
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3)
     ·exact _P fun z=>FQ.f16 _k15 16 wax0 g0x0 o3 h.so hw h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.q.hX wax2 o1 h.q.he.2 z
    ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg m3)
   ·exact _P fun z=>FQ.f17 _k31 8 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·exact _P fun z=>FQ.f17 _k31 9 wax0 high.eq la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k31 10 wax0 high.eq h.so wax2 h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m0 hg m3 wax3 h.bi um h.q.he.2 z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (179) with o3|o3
     ·rcases step53 i (0) with o4|o4
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 1 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg o4 o3)
      ·rcases step53 r (178) with o2|o2
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o2)
       ·rcases step53 w (333) with o0|o0
        ·exact _P fun z=>FQ.f16 _k15 17 wax0 g0x0 o4 o2 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o1 h.q.he.2 o0 z
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 3 wax0 o0 h.so h.q.hv.2 h.b0 h.q.hv.1 o3)
     ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
      ·rcases h.highCash64 high with ⟨o2,m5⟩|o2|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩
       ·exact _P fun z=>FQ.f16 _k15 18 wax0 g0x0 o3 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos o2 wax2 h.bi o4 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k31 11 wax0 g0x0 high.eq o3 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o2 o4 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k31 12 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m5 hg wax2 h.bi o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k31 13 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 u7 o1 h.q.he.2 z
      ·rcases step53 r (180) with o2|o2
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 4 wax0 high.eq m2 hg m7 o2)
       ·exact _P fun z=>FQ.f17 _k31 14 wax0 g0x0 m2 o4 high.eq o2 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k31 15 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m0 hg m3 wax2 h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k31 16 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.pay.pole.1 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 h.bi h.q.he.2 high.w2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
     ·rcases h.cash67 with o3|⟨o3,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o3)
      ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with o2|o2
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o2 h.q.he.2)
        ·rcases h.uCases with o0|⟨o0,m4,u5,k0,p6⟩
         ·rcases splitGap53 h.modT (by decide) (215) with o8|o8
          ·rcases step53 w (341) with o9|o9
           ·exact _P fun z=>FQ.f17 _k31 17 high.eq h.q.hL h.q.hi h.cz h.q.ha h.q.hc hg h.q.hX wax1 wax0 o7 o8 h.bi o4 o0 h.q.he.2 o9 z
           ·rcases step53 e (0) with m9|m9
            ·rcases step53 T (853) with u2|u2
             ·rcases splitGap53 h.q.hp (by decide) (85) with u4|u4
              ·exact False.elim (FQ.f7 _k6 0 high.eq lm o9 ie h.q.hv.1 h.q.ha u4 m9)
              ·exact _P fun z=>FQ.f17 _k31 18 g0x0 high.eq lm h.pay.floor ie h.q.hL h.cz h.q.he.1 h.q.hc h.q.hX wax1 u4 wax0 o7 h.bi o4 o0 z
             ·rcases splitGap53 h.modT (by decide) (213) with u4|u4
              ·exact False.elim (FQ.f2 _k1 0 u2 u4 o0)
              ·exact _P fun z=>FQ.f17 _k31 19 g0x0 high.eq lm h.pay.floor o9 ie h.q.hL h.cz h.q.hc h.q.hX wax1 u4 wax0 h.bi o4 o0 m9 z
            ·rcases step53 b (0) with u2|u2
             ·exact _P fun z=>FQ.f17 _k31 20 g0x0 high.eq lm h.pay.floor m9 o9 h.q.hL h.cz h.q.hc h.q.hX wax1 wax0 o7 o8 u2 o4 o0 z
             ·exact _P fun z=>FQ.f17 _k31 21 g0x0 high.eq lm u2 m9 h.q.hL h.cz h.q.hc h.q.hX wax1 o2 wax0 o7 o8 h.bi o4 o0 z
          ·rcases step53 a (0) with o9|o9
           ·rcases step53 r (170) with m9|m9
            ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 6 lm ie h.q.hv.1 h.q.ha hg o2 m9)
            ·exact _P fun z=>FQ.f17 _k31 22 g0x0 high.eq h.pay.floor m9 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 o8 wax0 h.bi o9 o4 o0 h.q.he.2 z
           ·rcases splitGap53 h.modT (by decide) (216) with m9|m9
            ·rcases step53 e (0) with u2|u2
             ·exact _P fun z=>FQ.f17 _k31 23 g0x0 high.eq lm h.pay.floor o9 ie h.q.hL h.cz h.q.hc h.q.hX wax1 o8 wax0 h.bi o4 o0 u2 z
             ·rcases step53 b (0) with u4|u4
              ·rcases step53 i (0) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k32 0 g0x0 high.eq lm h.pay.floor o9 h.q.hL h.cz h.q.hc h.q.hX wax1 o8 wax0 d10x0 u4 o4 o0 h.q.he.2 z
               ·exact _P fun z=>FQ.f17 _k32 1 g0x0 high.eq lm d10x0 u2 h.q.hL h.cz h.q.hc h.q.hX wax1 o2 wax0 o7 m9 u4 o4 o0 z
              ·rcases step53 p (795) with d10x0|d10x0
               ·rcases step53 a (1) with d11x0|d11x0
                ·exact False.elim (FQ.f11 _k8 7 high.eq g0x0 u4 u2 un o2 wax0 o7 m9 h.bi d11x0 d10x0)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d12x0|d12x0
                 ·exact False.elim (FQ.f2 _k1 1 d11x0 d12x0 ay)
                 ·rcases step53 k (276) with d13x0|d13x0
                  ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d13x0)
                  ·exact _P fun z=>FQ.f17 _k32 2 eq7 g0x0 high.eq u4 d13x0 h.q.hL h.cz h.q.hc h.q.hX wax1 o7 m9 h.bi o4 o0 h.q.he.2 d10x0 z
               ·rcases step53 k (276) with d11x0|d11x0
                ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d11x0)
                ·exact _P fun z=>FQ.f17 _k32 3 eq7 g0x0 u4 o9 d11x0 h.q.hL h.cz h.q.hc h.q.hX wax1 o2 o7 m9 h.bi o4 o0 h.q.he.2 z
            ·rcases step53 k (276) with u2|u2
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 8 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 u2)
             ·rcases step53 p (795) with u4|u4
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k32 4 eq7 g0x0 high.eq h.pay.floor o9 u2 h.q.hL h.cz h.q.hc h.q.hX wax1 m9 d10x0 o4 o0 h.q.he.2 u4 z
               ·rcases step53 T (871) with d11x0|d11x0
                ·rcases splitGap53 h.modT (by decide) (217) with d12x0|d12x0
                 ·exact _P fun z=>FQ.f17 _k32 5 eq7 g0x0 high.eq d10x0 u2 h.q.hL h.cz h.q.hc h.q.hX wax1 o7 d12x0 h.bi o4 o0 h.q.he.2 u4 z
                 ·exact False.elim (FQ.f2 _k1 2 un d12x0 d11x0)
                ·exact _P fun z=>FQ.f17 _k32 6 eq7 g0x0 h.pay.floor d10x0 o9 u2 d11x0 ie h.q.hL h.cz h.q.hc h.q.hX wax1 o2 h.bi o4 o0 z
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k32 7 g0x0 high.eq lm h.pay.floor o9 u4 h.q.hL h.cz h.q.hc h.q.hX wax1 m9 wax0 d10x0 o4 o0 h.q.he.2 z
               ·exact _P fun z=>FQ.f17 _k32 8 eq7 g0x0 d10x0 o9 u2 u4 h.q.hL h.cz h.q.hc h.q.hX wax1 o2 o7 h.bi o4 o0 h.q.he.2 z
         ·rcases splitGap53 h.q.hp (by decide) (85) with o8|o8
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 9 lm h.q.hv.2 h.q.hv.1 hg u5 o8 h.q.he.2)
          ·rcases splitGap53 h.modT (by decide) (213) with o9|o9
           ·rcases step53 p (817) with m9|m9
            ·rcases step53 k (277) with u2|u2
             ·exact False.elim (FQ.f11 _k8 10 high.eq g0x0 lm ie h.q.hv.1 o0 high.w5 wax0 o7 o9 u2 m9)
             ·exact _P fun z=>FQ.f17 _k32 9 eq7 g0x0 high.eq u2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 high.w5 o7 o9 h.bi o4 um m9 z
            ·rcases step53 k (277) with u2|u2
             ·exact _P fun z=>FQ.f17 _k32 10 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 o8 high.w5 wax0 o7 o9 h.bi u2 um z
             ·exact _P fun z=>FQ.f17 _k32 11 eq7 g0x0 high.eq u2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 o8 o7 o9 h.bi o4 um h.q.he.2 z
           ·rcases step53 a (3) with m9|m9
            ·rcases step53 k (277) with u2|u2
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 11 high.eq g0x0 lm ie h.q.hv.1 o8 wax0 u2 m9)
             ·exact _P fun z=>FQ.f17 _k32 12 eq7 g0x0 high.eq h.pay.floor u2 h.q.hL h.q.hi h.cz h.q.hc u5 h.q.hX wax1 o8 o7 h.bi o4 um z
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with u2|u2
             ·exact False.elim (FQ.f2 _k1 3 m9 u2 ay)
             ·rcases step53 r (172) with u4|u4
              ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 12 lm m9 ie h.q.hv.1 hg o8 u4)
              ·exact _P fun z=>FQ.f17 _k32 13 g0x0 high.eq h.pay.floor u4 h.q.hv.2 ie h.q.hL h.cz h.q.hc h.q.hX wax1 high.w5 wax0 o7 h.bi o4 um z
       ·exact False.elim (FQ.f1 _k0 0 o1 u9)
     ·rcases splitGap53 h.q.hp (by decide) (84) with o3|o3
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o3 h.q.he.2)
      ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
       ·rcases step53 r (170) with o2|o2
        ·exact False.elim (FQ.f5 _k4 0 high.eq m0 h.q.ha hg o3 o2)
        ·rcases step53 p (2078) with o0|o0
         ·exact _P fun z=>FQ.f17 _k32 14 g0x0 high.eq h.q.hv.2 h.q.hL m0 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m6 h.bi o1 h.q.he.2 o0 z
         ·rcases step53 b (0) with o8|o8
          ·exact _P fun z=>FQ.f17 _k32 15 g0x0 high.eq lm o2 h.q.hL h.q.hi h.cz h.q.hc h.q.hX wax1 ut wax0 m3 m6 o8 o1 o4 z
          ·exact _P fun z=>FQ.f17 _k32 16 g0x0 high.eq o8 o2 o0 h.q.hL m0 h.cz h.q.hc h.q.hX wax1 ut wax0 h.bi o1 o4 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k32 17 g0x0 m2 o4 high.eq h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 wax0 m6 h.bi k5 h.q.he.2 high.w2 z
     ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
      ·rcases step53 b (0) with o4|o4
       ·rcases step53 i (0) with o2|o2
        ·rcases step53 k (277) with o0|o0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 13 high.eq g0x0 lm m0 wax0 o2 o3 o0)
         ·exact _P fun z=>FQ.f17 _k32 18 eq7 g0x0 high.eq o0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX wax1 ut m6 o4 o1 o3 h.q.he.2 z
        ·exact False.elim (FQ.f3 _k2 1 o2 m0 o3 h.q.he.2)
       ·exact False.elim (FQ.f4 _k3 0 o4 m0 h.bi o3 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k32 19 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 z
     ·exact _P fun z=>FQ.f17 _k32 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k32 21 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc h.q.hX wax1 ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o1|⟨o1,m0⟩|o1
   ·exact _P fun z=>FQ.f17 _k32 22 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k32 23 o1 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz m0 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k33 0 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y o1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o1|⟨o1,m0,m3⟩|o1
   ·exact _P fun z=>FQ.f17 _k33 1 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut o1 h.q.he.2 z
   ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with o2|o2
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 14 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha o2 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k33 2 g0x0 high.eq h.so m3 h.q.hi h.pay.pole.1 h.cz m0 h.q.ha h.pay.pos y o2 g0x1 h.bi o3 o4 high.w2 z
     ·exact _P fun z=>FQ.f17 _k33 3 o1 g0x0 high.eq h.so m3 h.q.hi h.cz m0 h.q.hv.1 h.pay.pos m2 u0 y g0x1 h.bi um h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k33 4 o1 g0x0 o7 o3 high.eq m3 h.q.hi h.pay.pole.1 h.cz m0 h.pay.pos y g0x1 h.bi k1 h.q.he.2 high.w2 z
   ·exact _P fun z=>FQ.f17 _k33 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y o1 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k33 6 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 z
theorem cashF256x68p3adbdd4aa1:Rules53 .f 256 ⟨1566444763,1231609945,-1696843493,363079448,1029570447,-1392633895,-115391810,0,248892663,2245028980,28255695,41628075,-713334192,100,54046862,21477819,14423976⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f15 _k11 5 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 5 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases splitGap53 h.modT (by decide) (130) with o4|o4
     ·rcases step53 k (63) with o2|o2
      ·exact _P fun z=>FQ.f16 _k15 19 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o7 o4 h.bi o2 z
      ·exact _P fun z=>FQ.f16 _k15 20 h.pay.floor ezr o2 erz ue h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc h.q.hX y0 ur o7 h.bi z
     ·exact _P fun z=>FQ.f16 _k15 21 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o4 h.bi z
   ·rcases h.zeros60 with ⟨o3,o7⟩|⟨o3,o7⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩
    ·rcases h.cash67 with o4|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o4)
     ·exact _P fun z=>FQ.f16 _k15 22 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 m2 o1 az h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k15 23 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 o1 h.bi h.limit o7 h.q.he.2 z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k16 0 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
     ·exact _P fun z=>FQ.f16 _k16 1 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k16 2 ezr erz h.q.hL m2 o4 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k16 3 h.q.hv.2 u1 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k16 4 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k16 5 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
    ·rcases h.zero66 with o4|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k16 6 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o0 hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 8 ezr erz h.q.hL m4 o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
       ·exact _P fun z=>FQ.f16 _k16 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k16 12 ezr erz h.q.hL m5 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k16 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k16 13 h.q.hv.2 erz h.q.hL m4 o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
       ·exact _P fun z=>FQ.f16 _k16 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
      ·exact _P fun z=>FQ.f16 _k16 14 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k16 15 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k16 16 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 13 h.q.hv.2 erz h.q.hL m4 o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
       ·exact _P fun z=>FQ.f16 _k16 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k16 17 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o0 o4 z
       ·exact _P fun z=>FQ.f16 _k16 16 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 13 h.q.hv.2 erz h.q.hL m4 o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 9 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o4 z
       ·exact _P fun z=>FQ.f16 _k16 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k16 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o4 z
     ·exact _P fun z=>FQ.f16 _k16 18 ezr erz ue h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc t0 h.q.hX y0 m1 h.bi o4 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k16 19 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 re z
    ·rcases h.zero67 with o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k16 20 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 21 ez erz h.q.hL m5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 22 ezr ez erz h.q.hL o2 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 m1 h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k16 23 ezr ez erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k17 0 ezr ez erz h.q.hL o2 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 1 ezr erz h.q.hL m2 o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 3 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 5 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k17 6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 7 ezr erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k17 8 ezr ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 9 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 11 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 12 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 re z
      ·exact _P fun z=>FQ.f16 _k17 13 ezr ez erz h.q.hL o2 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 9 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 11 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
    ·rcases h.zero67 with o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 14 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 2 ezr erz h.q.hL m5 o2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k17 15 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 0 ezr ez erz h.q.hL o2 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 16 ezr erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k16 7 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 15 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 4 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 5 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k17 17 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 18 ezr erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k16 1 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 19 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 11 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k17 20 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 o2 re z
      ·exact _P fun z=>FQ.f16 _k17 13 ezr ez erz h.q.hL o2 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k17 2 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 19 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k17 10 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k17 11 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with o3|o3
    ·exact False.elim (FQ.f6 _k5 1 ez kwz h.q.hv.1 tf o3)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with o4|o4
     ·exact _P fun z=>FQ.f15 _k11 6 ez h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 kz ut o4 h.bi o1 h.q.he.2 z
     ·rcases h.neg hz with o2|⟨o2,m5⟩
      ·rcases h.vCases with o0|⟨o0,m4,u5,k0,p6,p3⟩
       ·exact _P fun z=>FQ.f15 _k11 7 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o3 ut o4 h.bi o1 o0 h.q.he.2 z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
        exact _P fun z=>FQ.f15 _k11 8 o0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o2 h.q.hc h.pay.pos k0 h.q.hX y0 tf h.bi p3 z
      ·exact _P fun z=>FQ.f15 _k11 9 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o3 ut o4 h.bi o1 m5 o2 z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with o2|o2
      ·exact False.elim (FQ.f6 _k5 1 ez kwz h.q.hv.1 tf o2)
      ·rcases splitGap53 h.modT (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 4 o1 o0 o4)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with o8|o8
        ·exact _P fun z=>FQ.f15 _k11 10 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 o0 o8 h.q.hK h.bi m0 o4 h.q.he.2 z
        ·exact _P fun z=>FQ.f15 _k11 11 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o8 o0 h.bi m0 o4 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (31) with o2|o2
      ·exact False.elim (FQ.f6 _k5 1 ez kwz h.q.hv.1 tf o2)
      ·rcases step53 T (15) with o0|o0
       ·rcases h.neg hz with o8|⟨o8,u6⟩
        ·rcases step53 T (10) with o9|o9
         ·exact _P fun z=>FQ.f16 _k17 21 h.q.hL h.q.hi h.cz o8 h.q.hc o4 u0 h.q.hX y0 tf o7 h.bi o9 m0 uk h.q.he.2 z
         ·rcases splitGap53 h.modT (by decide) (2) with m9|m9
          ·exact False.elim (FQ.f2 _k1 5 o9 m9 um)
          ·exact _P fun z=>FQ.f15 _k11 12 ez h.q.hL h.cz o8 h.q.hc h.pay.pos o4 h.q.hX y0 m9 tf h.bi m0 uk h.q.he.2 z
        ·rcases splitGap53 h.modT (by decide) (3) with o9|o9
         ·rcases splitMultiple53 hb0 (by decide) (-2) with m9|m9
          ·exact _P fun z=>FQ.f16 _k17 22 h.q.hL kwz h.q.hi h.cz h.q.hc u0 h.q.hX y0 m9 o7 o9 h.bi m0 um h.q.he.2 o8 z
          ·exact _P fun z=>FQ.f16 _k17 23 h.q.hL kwz h.q.hi h.cz h.q.hc u0 h.q.hX y0 o2 m9 o7 o9 h.bi m0 um o8 z
         ·exact False.elim (FQ.f2 _k1 6 o4 o9 o0)
       ·rcases splitGap53 h.modT (by decide) (3) with o8|o8
        ·exact False.elim (FQ.f2 _k1 7 o0 o8 um)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with o9|o9
         ·exact _P fun z=>FQ.f15 _k11 13 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 o8 o9 h.bi m0 uk um h.q.he.2 z
         ·exact _P fun z=>FQ.f15 _k11 14 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o9 o8 h.bi m0 uk um h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases hf with o3|o3
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k33 7 h.so ie o4 h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut o5 o3 cm h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k18 0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut o6 o4 o5 cm h.bi o1 z
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k33 8 h.so ie o4 h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut o6 o5 cm o1 z
     ·exact _P fun z=>FQ.f16 _k18 0 h.so ie uv h.q.hL h.q.hi h.cz h.pay.pos hg h.q.hX ut o6 o4 o5 cm h.bi o1 z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases hf with o4|o4
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k33 9 h.so o2 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos o1 hg h.q.hX o5 o4 cm h.bi m0 z
      ·exact _P fun z=>FQ.f16 _k18 1 h.so ie h.q.hL h.cz h.q.he.1 h.pay.pos o1 hg h.q.hX o6 o2 o5 cm h.bi m0 um z
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k33 10 h.so o2 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos o1 hg h.q.hX o6 o5 cm z
      ·exact _P fun z=>FQ.f16 _k18 1 h.so ie h.q.hL h.cz h.q.he.1 h.pay.pos o1 hg h.q.hX o6 o2 o5 cm h.bi m0 um z
  ·exact _P fun z=>FQ.f16 _k18 2 her h.so ie h.q.hL o6 h.q.hi h.cz h.pay.pos hg o5 h.q.hX ut cm h.bi gr um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n4:=h.q.he.1;have n8:=h.q.hc;have Q0:=h.q.hi;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 4 hk Q8 av hX Q0 h.b0 n0 Q5 hL h.q.ha h.q.hv.1 n4 n8 n3 hg wax1 o1 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 11 hk Q8 ie uv hX Q0 Q5 hL n8 n3 hg wax1 ut o1 Q6 wax0 um z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 5 hk Q8 av Q0 h.b0 n0 Q5 wax2 h.q.ha h.q.hv.1 n4 n8 n3 hg wax3 wax1 o1 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 12 hk Q8 ie uv Q0 Q5 wax2 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 um z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 6 hk Q8 av Q0 h.b0 n0 Q5 h.q.ha h.q.hv.1 n4 n8 n3 hg wax2 wax1 o1 wax3 wax0 z
    ·exact _P fun z=>FQ.f17 _k33 13 hk Q8 ie uv Q0 Q5 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 um z
   ·exact _P fun z=>FQ.f16 _k18 3 g0x0 hk Q8 ie Q0 n0 Q5 un n8 n3 rv ur wax1 wax2 wax0 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k42 7 y Q8 ie av Q0 n0 Q5 h.q.ha n4 n3 g0x0 ur hs o1 cm lmu xmu Q6 z
   ·rcases nearDiv53 nuq with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f17 _k33 14 hk y Q8 ie uv Q0 Q5 n3 g0x0 ut o1 cm lmu xmu Q6 o3 um z
    ·rcases h.bucket hg with o4|⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 1 o4 g0x0)
     ·exact _P fun z=>FQ.f17 _k33 15 hk m2 y Q8 ie Q0 n0 Q5 un n3 g0x0 rv ur o3 o7 xmu Q6 z
     ·exact _P fun z=>FQ.f17 _k33 16 o4 hk y Q8 ie Q0 n0 Q5 un n3 m2 rv ur o3 o7 xmu Q6 z
     ·exact _P fun z=>FQ.f17 _k33 17 hk y Q8 ie ue Q0 n0 Q5 n4 n3 ut m2 o3 o1 cm xmu Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k33 18 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 z
   ·exact _P fun z=>FQ.f17 _k33 19 wax0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax1 h.q.hX z
   ·exact _P fun z=>FQ.f17 _k33 20 wax0 high.eq h.so av wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 z
   ·rcases splitGap53 h.q.hp (by decide) (89) with o1|o1
    ·rcases step53 k (165) with o3|o3
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 15 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3)
     ·exact _P fun z=>FQ.f17 _k33 21 wax0 high.eq o3 av la h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 o1 z
    ·rcases h.uCases with o3|⟨o3,o7,u1,m1,k3⟩
     ·rcases h.highCash64 high with ⟨o4,m2⟩|o4|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩
      ·rcases splitGap53 h.modT (by decide) (0) with o2|o2
       ·exact False.elim (FQ.f2 _k1 4 o4 o2 o3)
       ·exact _P fun z=>FQ.f16 _k18 4 wax0 g0x0 h.so ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 o1 o2 h.bi o3 z
      ·exact _P fun z=>FQ.f17 _k33 22 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 o1 h.bi o4 o3 z
      ·exact _P fun z=>FQ.f17 _k33 23 wax0 high.eq h.so ie h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos m2 hg wax2 o3 z
      ·exact _P fun z=>FQ.f17 _k34 0 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 u0 o3 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k34 1 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos o7 hg u1 wax2 um z
   ·rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
    ·rcases h.cash67 with o3|⟨o3,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·rcases splitGap53 h.q.hp (by decide) (85) with o4|o4
      ·rcases splitGap53 h.modT (by decide) (87) with o2|o2
       ·rcases step53 r (170) with o0|o0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 16 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o0)
        ·exact _P fun z=>FQ.f17 _k34 2 wax0 g0x0 high.eq lm h.pay.floor o0 av h.cz wax1 h.q.hc wax2 h.q.hX o7 o2 o4 h.bi high.w2 z
       ·rcases step53 w (341) with o0|o0
        ·exact _P fun z=>FQ.f17 _k34 3 wax0 high.eq h.pay.floor av h.q.hi h.cz wax1 h.q.hv.1 un h.q.hc hg wax2 h.q.hX o2 o4 h.bi o0 z
        ·rcases h.vCases with o8|⟨o8,u6,k8,p0,p1,p8⟩
         ·rcases h.uCases with o9|⟨o9,k4,p4,p7,p5⟩
          ·rcases splitGap53 h.modT (by decide) (88) with m9|m9
           ·exact _P fun z=>FQ.f17 _k34 4 wax0 g0x0 high.eq lm o0 ie h.cz wax1 h.q.hc wax2 h.q.hX o7 m9 o4 h.bi o8 o9 z
           ·exact _P fun z=>FQ.f17 _k34 5 wax0 g0x0 high.eq lm h.pay.floor o0 ie h.cz wax1 h.q.hc wax2 h.q.hX m9 o4 h.bi o8 o9 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 9 lm h.q.hv.2 h.q.hv.1 hg p4 o4 h.q.he.2)
         ·exact False.elim (FQ.f2 _k1 8 un o2 p1)
      ·rcases h.uCases with o2|⟨o2,m5,u7,k2,p2⟩
       ·rcases step53 p (304) with o0|o0
        ·rcases step53 T (340) with o8|o8
         ·rcases step53 k (213) with o9|o9
          ·exact False.elim (FQ.f11 _k8 17 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 o7 o9 o0 o8)
          ·exact _P fun z=>FQ.f17 _k34 6 wax0 g0x0 high.eq h.pay.floor o9 ie h.cz wax1 h.q.hc wax2 h.q.hX high.w5 o7 h.bi o8 o2 o0 z
         ·rcases step53 k (213) with o9|o9
          ·exact _P fun z=>FQ.f17 _k34 7 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX o4 high.w5 o7 h.bi o9 o2 z
          ·exact _P fun z=>FQ.f17 _k34 8 wax0 g0x0 high.eq h.pay.floor o9 h.q.hv.2 ie h.cz wax1 h.q.hc wax2 h.q.hX o4 o7 h.bi o2 o0 z
        ·rcases step53 k (213) with o8|o8
         ·exact _P fun z=>FQ.f17 _k34 9 wax0 g0x0 high.eq o0 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX o4 high.w5 o7 h.bi o8 o2 z
         ·exact _P fun z=>FQ.f17 _k34 10 wax0 g0x0 high.eq h.pay.floor o8 ie h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX o4 o7 h.bi o2 high.w2 z
       ·rcases step53 k (213) with o0|o0
        ·exact _P fun z=>FQ.f17 _k34 11 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX o4 high.w5 o7 h.bi o0 um z
        ·exact _P fun z=>FQ.f17 _k34 12 wax0 g0x0 high.eq h.pay.floor o0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc o2 u7 wax2 h.q.hX o7 h.bi z
    ·rcases splitGap53 h.q.hp (by decide) (85) with o3|o3
     ·rcases step53 r (170) with o4|o4
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 18 high.eq lm h.q.hv.2 m0 h.q.hv.1 h.q.ha hg o4)
      ·exact _P fun z=>FQ.f17 _k34 13 wax0 g0x0 high.eq o4 h.q.hv.2 h.cz wax1 h.q.hc wax2 h.q.hX ut m3 m6 o3 h.bi o1 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 14 wax0 g0x0 high.eq ie m0 h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX o3 ut m3 m6 h.bi o1 z
    ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
     ·exact _P fun z=>FQ.f17 _k34 15 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.ha h.q.hc m0 wax2 h.q.hX ut m6 h.bi o1 o3 z
     ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k34 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
    ·exact _P fun z=>FQ.f17 _k34 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k34 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k34 18 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 19 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 20 g0x0 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.he.1 h.pay.pos h.q.hX y g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k34 21 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x0 g0x1 h.bi high.w2 z
theorem cashP512x68p46387853e5:Rules53 .p 512 ⟨1731242079,1176648334,-1644847786,389837557,960025521,-1349847078,-337864643,0,88595797,5000,27477753,41094374,-465315356,3345678127,19233006,36643033,46410039⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m8,u8⟩|⟨o6,o5,m8,u8,k7⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k11 15 o6 ezr h.so erz h.q.hi h.pay.pole.1 h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos h.bi re z
  ·exact _P fun z=>FQ.f15 _k11 16 o6 ezr h.so erz h.q.hi h.pay.pole.1 o5 m8 h.q.hv.1 h.q.hc h.pay.pos u8 k7 h.bi re z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 6 o6 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k18 5 o6 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o7 h.bi z
   ·rcases h.zeros60 with ⟨o3,o7⟩|⟨o3,o7⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩
    ·rcases h.cash67 with o4|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o4)
     ·exact _P fun z=>FQ.f16 _k18 6 o6 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 m2 o1 h.bi z
    ·exact _P fun z=>FQ.f16 _k18 7 o6 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o5 o1 h.bi h.limit o7 h.q.he.2 z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k18 8 o6 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o4 z
     ·exact _P fun z=>FQ.f16 _k18 9 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 10 o6 ezr ez erz h.q.hL m2 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 11 o6 ez u1 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 12 o6 ezr ez erz h.q.hL o4 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 13 o6 ezr ez erz h.q.hL o4 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit hz.hw z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k18 14 o6 ezr h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m1 h.bi o4 hz.hw z
     ·exact _P fun z=>FQ.f16 _k18 9 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 15 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k18 16 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 m1 h.bi z
     ·exact _P fun z=>FQ.f16 _k18 17 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k18 18 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
    ·exact _P fun z=>FQ.f16 _k18 19 o6 ezr ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 hz.hw z
    ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k18 20 o6 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 z
       ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 22 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k19 2 o6 erz h.q.hL m5 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 22 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 3 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k19 4 o6 erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 22 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k19 5 o6 erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o0 o4 re z
       ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 22 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k18 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
      exact _P fun z=>FQ.f16 _k19 6 o6 m2 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX o5 o1 m1 h.bi k5 z
    ·rcases h.zero67 with o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k19 7 o6 ezr erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k18 9 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 8 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 9 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k19 10 o6 ezr h.q.hL m2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m1 h.bi o2 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 9 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 11 o6 ezr h.q.hv.2 erz h.q.hL m5 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k19 12 o6 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 m1 h.bi z
      ·exact _P fun z=>FQ.f16 _k18 17 o6 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k19 13 o6 ezr h.q.hv.2 erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 m1 h.bi z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k19 14 o6 ezr h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m1 h.bi o2 hz.hw z
      ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 11 o6 ezr h.q.hv.2 erz h.q.hL m5 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k19 12 o6 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 m1 h.bi z
      ·exact _P fun z=>FQ.f16 _k18 17 o6 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·exact _P fun z=>FQ.f16 _k19 15 o6 ezr erz h.q.hL o4 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m1 h.bi o2 z
      ·exact _P fun z=>FQ.f16 _k18 21 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 22 o6 h.q.hv.2 erz h.q.hL m5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 9 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k19 0 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 1 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 h.limit z
  ·exact _P fun z=>FQ.f16 _k19 16 o6 h.pay.floor ezr ez h.q.hv.2 av erz h.q.hL h.q.hc o5 h.q.hX m8 rb h.bi re hz.hw z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 7 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o6 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k19 17 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 o7 h.bi z
   ·exact _P fun z=>FQ.f16 _k19 18 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o5 o6 ut o1 h.bi hz.hw z
  ·exact _P fun z=>FQ.f15 _k11 17 o6 ez h.so h.q.hL o5 kwz h.q.hi h.cz h.q.hc h.pay.pos m8 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k11 18 o6 ez h.so h.q.hL kwz h.q.hi h.q.hc h.pay.pos o5 h.q.hX m8 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k11 19 ez o5 h.so h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k19 19 o5 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX h.q.hK o1 cm h.bi h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k34 22 o5 o1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 cm h.bi h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k19 20 her h.so uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos h.q.hX m8 o5 cm h.bi gr h.q.he.2 z
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k19 21 o6 h.so h.q.hv.2 uv h.cz o5 h.pay.pos hg h.q.hX m8 ut o1 cm h.bi um h.q.he.2 z
   ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
    ·rcases h.bucket hg with o4|⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2⟩
     ·rcases h.uCases with o2|⟨o2,m5,u7,k2,p2⟩
      ·rcases step53 k (256) with o0|o0
       ·exact _P fun z=>FQ.f16 _k19 22 o6 o4 her h.so h.pay.pole.1 h.cz o5 h.q.hv.1 h.q.hc h.pay.pos h.q.hX m8 h.bi o0 o2 ef z
       ·exact _P fun z=>FQ.f16 _k19 23 o6 o4 o0 her h.q.hi h.pay.pole.1 h.cz o5 h.q.hc h.pay.pos h.q.hX m8 h.bi o3 o2 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (256) with o0|o0
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 19 o1 u7 hg o0 h.q.he.2 hw)
       ·exact _P fun z=>FQ.f16 _k20 0 o6 o4 h.q.hi h.cz o5 h.q.hc h.pay.pos m5 h.q.hX m8 o0 h.bi o3 um h.q.he.2 ef z
     ·exact _P fun z=>FQ.f17 _k34 23 o6 o4 m2 o1 h.so av h.q.hi h.pay.pole.1 h.cz o5 h.q.ha h.q.hv.1 h.pay.pos h.q.hX m8 h.bi h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k35 0 o6 o4 o1 h.so av h.q.hi h.pay.pole.1 h.cz o5 h.q.ha h.q.hv.1 h.pay.pos h.q.hX m8 m2 h.bi h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k35 1 o6 o1 h.so av h.q.hi h.pay.pole.1 h.cz o5 h.q.ha h.q.hv.1 h.pay.pos h.q.hX m8 o4 m2 h.bi h.q.he.2 z
    ·rcases step53 r (513) with o4|o4
     ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 20 o6 o7 o1 m1 hg o4)
     ·rcases h.bucket hg with o2|⟨o2,m5⟩|⟨o2,m5⟩|⟨o2,m5⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with o0|o0
       ·exact False.elim (FQ.f2 _k1 9 o4 o0 h.q.he.2)
       ·exact _P fun z=>FQ.f16 _k20 1 o6 o2 o3 h.so h.q.hi h.pay.pole.1 h.cz o5 h.q.hc h.pay.pos h.q.hX m8 o0 h.bi k1 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k35 2 o6 o2 o7 o3 m5 o1 h.so h.q.hi h.pay.pole.1 h.cz o5 h.pay.pos h.q.hX m8 h.bi k1 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k35 3 o6 o2 o7 o3 o1 h.so h.q.hi h.pay.pole.1 h.cz o5 h.pay.pos h.q.hX m8 m5 h.bi k1 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k35 4 o6 o7 o3 o1 h.so h.q.hi h.pay.pole.1 h.cz o5 h.pay.pos h.q.hX m8 o2 m5 h.bi k1 h.q.he.2 z
  ·exact _P fun z=>FQ.f17 _k35 5 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX o5 o6 cm h.bi gr h.q.he.2 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n5:=h.q.he.2;have n6:=h.q.hv.1;have n7:=h.q.hv.2;have n8:=h.q.hc;have Q0:=h.q.hi;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 8 Q8 av hX Q0 n0 Q5 hL h.q.ha n6 n8 n3 hg wax1 hs o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k35 6 hk Q8 n7 uv hX Q5 hL n8 n3 hg wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 9 Q8 av Q0 n0 Q5 wax2 h.q.ha n6 n8 n3 hg wax3 wax1 hs o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k35 7 hk Q8 n7 uv Q5 wax2 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 10 Q8 av Q0 n0 Q5 h.q.ha n6 n8 n3 hg wax2 wax1 hs o1 wax3 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k35 8 hk Q8 n7 uv Q5 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 um n5 z
   ·rcases h.vCases with o1|⟨o1,m0,m3,m6,u3,k6⟩
    ·rcases step53 w (0) with o3|o3
     ·exact _P fun z=>FQ.f16 _k20 2 g0x0 hk ue Q0 n0 Q5 n8 n3 wax1 wax0 wax2 Q6 o1 uk re o3 z
     ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
      ·rcases step53 i (0) with o2|o2
       ·rcases step53 k (0) with o0|o0
        ·exact False.elim (FQ.f5 _k4 1 o3 Q8 h.b0 n6 o2 o0)
        ·exact _P fun z=>FQ.f16 _k20 3 g0x0 hk o0 o3 Q0 n0 Q5 n8 n3 wax1 wax0 wax2 Q6 o1 o4 n5 z
       ·exact _P fun z=>FQ.f16 _k20 4 g0x0 hk o2 Q8 n0 Q5 n8 n3 wax1 wax0 wax2 Q6 o1 o4 n5 re z
      ·rcases h.cash67 with o2|⟨o2,m5⟩
       ·exact False.elim (FQ.f1 _k0 0 m2 o2)
       ·exact _P fun z=>FQ.f17 _k35 9 g0x0 hk n7 Q5 n8 n3 o4 u0 ur wax1 wax0 wax2 m5 Q6 o1 uk n5 z
    ·have vr:=hv o1
     rcases splitGap53 h.q.hp (by decide) (0) with o3|o3
     ·exact False.elim (FQ.f2 _k1 10 vr o3 n5)
     ·exact _P fun z=>FQ.f16 _k20 5 g0x0 o1 Q8 Q0 n0 Q5 n8 n3 o3 wax1 hs wax0 wax2 Q6 k6 n5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k42 11 y Q8 av Q0 n0 Q5 hL h.q.ha n6 n3 g0x0 hs o1 cm lmu xmu Q6 n5 z
   ·exact _P fun z=>FQ.f17 _k35 10 y Q8 uv ue Q0 Q5 n3 g0x0 rv ut hs o1 cm lmu xmu Q6 n5 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (511) with o3|o3
     ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 21 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3)
     ·rcases splitGap53 h.q.hp (by decide) (255) with o4|o4
      ·exact False.elim (FQ.f2 _k1 11 o3 o4 h.q.he.2)
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k8 22 wax0 h.so h.q.hv.2 ie hw h.b0 h.q.hv.1 o4)
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k8 23 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 m3 hg)
   ·exact _P fun z=>FQ.f17 _k35 11 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases splitGap53 h.q.hp (by decide) (204) with o3|o3
     ·exact _P fun z=>FQ.f17 _k35 12 wax0 high.eq h.so wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 o3 o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k20 6 wax0 g0x0 h.so uv wax2 h.q.hi h.pay.pole.1 h.cz wax1 un h.q.hc h.pay.pos wax3 o3 h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k35 13 wax0 high.eq h.so wax2 h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m0 m3 hg wax3 h.bi um h.q.he.2 z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (358) with o3|o3
     ·rcases splitGap53 h.q.hp (by decide) (178) with o4|o4
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o4 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o4 o3)
     ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
      ·exact _P fun z=>FQ.f16 _k20 7 wax0 g0x0 o3 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o4 o1 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k35 14 wax0 m2 o4 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k35 15 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m0 m3 hg wax2 h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k35 16 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 h.bi h.q.he.2 high.w2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
     ·rcases h.cash67 with o3|⟨o3,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o3)
      ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
       ·rcases splitGap53 h.modT (by decide) (430) with o2|o2
        ·exact _P fun z=>FQ.f17 _k35 17 g0x0 high.eq lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hc h.q.hX wax1 wax0 o7 o2 h.bi o4 h.q.he.2 z
        ·exact _P fun z=>FQ.f17 _k35 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 o2 wax0 h.bi h.q.he.2 high.w2 z
       ·exact False.elim (FQ.f1 _k0 0 o1 u9)
     ·rcases step53 p (4213) with o3|o3
      ·exact _P fun z=>FQ.f17 _k35 19 g0x0 high.eq h.q.hv.2 h.q.hL m0 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m3 m6 h.bi o1 o3 z
      ·exact _P fun z=>FQ.f17 _k35 20 g0x0 high.eq o3 av h.q.hL h.pay.pole.1 h.cz h.q.ha un h.q.hc h.q.hX wax1 wax0 m3 h.bi h.q.he.2 high.w2 z
     ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
      ·exact _P fun z=>FQ.f17 _k35 21 g0x0 high.eq lm h.q.hL h.cz h.q.ha h.q.hc m0 h.q.hX wax1 ut wax0 m6 h.bi o1 o3 h.q.he.2 z
      ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k35 22 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 z
     ·exact _P fun z=>FQ.f17 _k35 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k36 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o1|⟨o1,m0⟩|o1
   ·exact _P fun z=>FQ.f17 _k36 1 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 2 o1 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz m0 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 3 g0x0 high.eq g0x1 lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y o1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o1|⟨o1,m0,m3⟩|o1
   ·exact _P fun z=>FQ.f17 _k36 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut o1 h.q.he.2 z
   ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with o2|o2
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha o2 h.q.he.2)
      ·rcases h.highCash64 high with ⟨o0,m4⟩|o0|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with o8|o8
        ·exact False.elim (FQ.f2 _k1 4 o0 o8 o4)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o9|o9
         ·rcases step53 r (1024) with m9|m9
          ·exact _P fun z=>FQ.f16 _k20 8 o1 g0x0 m3 h.q.hi h.cz m0 h.q.hv.1 h.pay.pos y o2 g0x1 o8 h.bi m9 o4 high.w2 z
          ·exact _P fun z=>FQ.f18 _k42 12 o1 g0x0 high.eq m9 m3 h.q.hi h.cz m0 h.pay.pos y g0x1 o8 o9 h.bi ay o3 o4 h.q.he.2 z
         ·rcases step53 k (1024) with m9|m9
          ·exact _P fun z=>FQ.f18 _k42 13 o1 g0x0 high.eq lm h.so m3 h.cz m0 h.q.hv.1 h.pay.pos y o9 g0x1 o8 ya m9 o4 h.q.he.2 z
          ·exact _P fun z=>FQ.f18 _k42 14 o1 g0x0 high.eq m9 m3 h.q.hi h.cz m0 h.pay.pos y o9 g0x1 o8 ya h.bi o3 o4 h.q.he.2 z
       ·rcases h.mains60 high with ⟨o8,u6⟩|⟨o8,u6,k8,p0⟩|⟨o8,u6,k8,p0⟩|⟨o8,u6,k8,p0,p1⟩|⟨o8,u6,k8,p0,p1⟩
        ·rcases splitGap53 h.modT (by decide) (0) with o9|o9
         ·exact False.elim (FQ.f2 _k1 4 o8 o9 o4)
         ·rcases step53 r (1024) with m9|m9
          ·exact _P fun z=>FQ.f16 _k20 8 o1 g0x0 m3 h.q.hi h.cz m0 h.q.hv.1 h.pay.pos y o2 g0x1 o9 h.bi m9 o4 high.w2 z
          ·exact _P fun z=>FQ.f17 _k36 5 o1 g0x0 high.eq m9 m3 h.q.hi h.cz m0 h.pay.pos y g0x1 o9 h.bi o0 o3 o4 h.q.he.2 z
        ·rcases step53 r (1024) with o9|o9
         ·exact _P fun z=>FQ.f16 _k20 9 o1 g0x0 m3 h.q.hi h.pay.pole.1 h.cz m0 h.q.hv.1 h.pay.pos y o2 g0x1 h.bi o9 o4 high.w2 z
         ·exact _P fun z=>FQ.f17 _k36 6 o1 g0x0 high.eq o9 m3 h.q.hi h.pay.pole.1 h.cz m0 h.pay.pos y g0x1 h.bi o0 o3 o4 h.q.he.2 z
        ·rcases step53 k (1024) with o9|o9
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 3 o1 high.eq g0x0 h.so h.b0 h.q.hv.1 u6 o2 o9 o0)
         ·exact _P fun z=>FQ.f16 _k20 10 o1 g0x0 o9 m3 h.q.hi h.pay.pole.1 h.cz m0 h.pay.pos y o2 g0x1 h.bi o3 o4 h.q.he.2 z
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie h.q.hv.1 u6 o0)
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie h.q.hv.1 u6 o0)
       ·exact _P fun z=>FQ.f17 _k36 7 o1 g0x0 high.eq h.q.hv.2 ie m3 h.pay.pole.1 h.cz m0 h.pay.pos m4 y g0x1 u5 h.bi o3 o4 z
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o8|o8
        ·exact False.elim (FQ.f2 _k1 12 m4 o8 ay)
        ·rcases step53 k (1024) with o9|o9
         ·rcases step53 i (0) with m9|m9
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 4 o1 high.eq g0x0 h.so h.b0 h.q.hv.1 m4 m9 o9)
          ·exact _P fun z=>FQ.f16 _k20 11 o1 g0x0 m9 h.so m3 h.pay.pole.1 h.cz m0 h.pay.pos y o2 g0x1 h.bi o3 o4 h.q.he.2 z
         ·exact _P fun z=>FQ.f17 _k36 8 o1 g0x0 high.eq o9 m3 h.q.hi h.pay.pole.1 h.cz m0 h.pay.pos m4 y g0x1 h.bi o3 o4 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (512) with o2|o2
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 g0x0 lm h.q.hv.2 h.q.hv.1 u0 o2 h.q.he.2)
      ·exact _P fun z=>FQ.f16 _k20 12 o1 g0x0 h.so m3 h.q.hi h.cz m0 h.pay.pos m2 y o2 g0x1 h.bi o3 um h.q.he.2 z
    ·rcases splitGap53 h.q.hp (by decide) (512) with o4|o4
     ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 o3 high.eq g0x0 o7 h.q.hv.2 o4 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k36 9 o1 g0x0 o7 o3 high.eq h.pay.floor ie m3 h.q.hi h.pay.pole.1 h.cz m0 y o4 g0x1 h.bi k1 z
   ·exact _P fun z=>FQ.f17 _k36 10 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y o1 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k36 11 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 z
theorem cashP64x68paa323b16d4:Rules53 .p 64 ⟨1046053521,344636632,-428701581,204871876,499203123,-704058999,-184621741,0,46488901,531315192,15729169,28317604,-232726524,54667214,9874632,8961198,27725067⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m8,u8⟩|⟨o6,o5,m8,u8,k7⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·rcases h.zeros60 with ⟨o1,m0⟩|⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩
   ·exact _P fun z=>FQ.f15 _k11 20 o6 ezr ez h.so erz h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos o1 h.bi re z
   ·rcases step53 r (0) with o3|o3
    ·exact _P fun z=>FQ.f15 _k11 21 o6 h.so h.q.hi h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut h.bi o1 o3 re z
    ·exact _P fun z=>FQ.f15 _k11 22 o6 ez o3 erz h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k20 13 o6 ez m0 m3 erz h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k20 14 o6 ez m0 m3 erz h.q.hi h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut h.bi o1 z
   ·exact _P fun z=>FQ.f16 _k20 14 o6 ez m0 m3 erz h.q.hi h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut h.bi o1 z
   ·exact _P fun z=>FQ.f16 _k20 15 o6 ez m0 m3 erz h.cz o5 m8 u8 h.q.hv.1 h.q.hc h.pay.pos ut m6 h.bi o1 z
   ·exact _P fun z=>FQ.f16 _k20 16 o6 ez h.so m0 m3 erz h.cz o5 m8 u8 h.q.hv.1 h.q.hc ut m6 h.bi o1 z
  ·exact _P fun z=>FQ.f15 _k11 23 o6 ezr ez h.so erz h.pay.pole.1 o5 m8 h.q.hv.1 h.q.hc h.pay.pos u8 k7 h.bi re z
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases h.noGPay with o3|⟨o3,o7⟩|o3
    ·exact _P fun z=>FQ.f16 _k20 17 o6 o3 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 ut az h.bi o1 z
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·rcases h.zeros60 with ⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·exact _P fun z=>FQ.f16 _k20 18 o6 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o3 h.bi o1 h.limit m2 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·exact _P fun z=>FQ.f16 _k20 19 o6 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 o2 z
      ·exact _P fun z=>FQ.f16 _k20 20 o6 h.pay.floor ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k20 21 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit re z
      ·exact _P fun z=>FQ.f16 _k20 22 o6 h.q.hv.2 u0 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k20 23 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·exact _P fun z=>FQ.f16 _k21 1 o6 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m7 h.bi o1 o2 re z
      ·exact _P fun z=>FQ.f16 _k21 2 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k21 3 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 4 o6 ez h.q.hv.2 h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m7 h.bi o1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 5 o6 ez h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k21 6 o6 ez h.q.hv.2 u0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m7 h.bi o1 z
     ·rcases h.neg hz with o2|⟨o2,m5⟩
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·rcases h.zero67plus with o8|o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·exact _P fun z=>FQ.f16 _k21 7 o6 ezr erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o8 re z
        ·exact _P fun z=>FQ.f16 _k21 8 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 9 o6 ez erz h.q.hL u6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 10 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
        ·exact _P fun z=>FQ.f16 _k20 23 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·rcases h.zero67plus with o8|o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·exact _P fun z=>FQ.f16 _k21 11 o6 ezr erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o8 re z
        ·exact _P fun z=>FQ.f16 _k21 12 o6 ez erz h.q.hL o8 o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 13 o6 ez h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 10 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
        ·exact _P fun z=>FQ.f16 _k21 14 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 15 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
       ·rcases h.zero67plus with o8|o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·exact _P fun z=>FQ.f16 _k21 16 o6 ezr erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o8 re z
        ·exact _P fun z=>FQ.f16 _k21 17 o6 h.q.hv.2 erz h.q.hL o8 o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 18 o6 h.q.hv.2 erz h.q.hL u6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 10 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
        ·exact _P fun z=>FQ.f16 _k21 14 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
        ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·rcases h.zero67plus with o8|o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·exact _P fun z=>FQ.f16 _k21 19 o6 ezr erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o8 re z
        ·exact _P fun z=>FQ.f16 _k21 20 o6 h.q.hv.2 erz h.q.hL o8 o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 21 o6 h.q.hv.2 erz h.q.hL u6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 10 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
        ·exact _P fun z=>FQ.f16 _k20 23 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k21 22 o6 ezr h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k21 23 o6 ezr ez h.q.hL m4 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit re o2 z
       ·exact _P fun z=>FQ.f16 _k22 0 o6 ezr ue h.q.hL o0 h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.hc h.q.hX o5 h.bi re o2 z
       ·exact _P fun z=>FQ.f16 _k22 1 o6 ezr ez h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit re o2 z
       ·exact _P fun z=>FQ.f16 _k22 2 o6 ezr ez h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit re o2 z
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k22 3 o6 ezr u0 erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k22 4 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 5 o6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 6 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k20 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k22 7 o6 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 m7 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k21 12 o6 ez erz h.q.hL o0 o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 13 o6 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 6 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k21 14 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k22 8 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k22 9 o6 ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX o5 ut m7 h.bi o1 o0 re z
       ·exact _P fun z=>FQ.f16 _k21 17 o6 h.q.hv.2 erz h.q.hL o0 o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 18 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k22 6 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k22 10 o6 ez h.q.hv.2 h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k22 9 o6 ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX o5 ut m7 h.bi o1 o0 re z
       ·exact _P fun z=>FQ.f16 _k21 20 o6 h.q.hv.2 erz h.q.hL o0 o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 21 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 6 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k20 23 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k21 0 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k22 11 o6 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o7 h.bi z
  ·exact _P fun z=>FQ.f16 _k22 12 o6 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o5 h.q.hX m8 rb h.bi z
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases h.noGPay with o3|⟨o3,o7⟩|o3
    ·exact False.elim (FQ.f8 _k7 10 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o6 az hz.hw)
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·rcases h.zeros60 with ⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·exact _P fun z=>FQ.f16 _k22 13 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o6 ut o3 h.bi o1 h.limit m2 z
     ·exact _P fun z=>FQ.f16 _k22 14 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 o6 ut o3 m7 h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k22 15 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o6 ut m7 h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 16 ez h.q.hv.2 u0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o6 ut m7 h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k22 17 ezr ez h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o6 ut o3 m7 h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k22 18 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o6 ut m7 h.bi o1 h.limit z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k22 19 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 o7 h.bi z
  ·exact _P fun z=>FQ.f15 _k12 0 o6 ez h.q.hL o5 kwz h.pay.pole.1 h.cz un h.q.hc h.pay.pos m8 kz h.bi uk h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k12 1 o6 ez h.q.hL kwz h.pay.pole.1 un h.q.hc h.pay.pos o5 h.q.hX m8 kz h.bi uk h.q.he.2 z
  ·rcases splitGap53 h.q.hp (by decide) (15) with o1|o1
   ·exact False.elim (FQ.f6 _k5 2 ez kwz h.q.hv.1 o6 o1)
   ·rcases h.uCases with o3|⟨o3,o7,u1,m1,k3⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with o4|o4
     ·exact _P fun z=>FQ.f15 _k12 2 ez o5 h.so h.q.hL kwz h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX o4 h.bi o3 h.q.he.2 z
     ·rcases h.zeros60 with ⟨o2,m5⟩|⟨o2,m5⟩|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 4 o2 o0 o3)
       ·rcases step53 w (0) with o8|o8
        ·rcases h.vCases with o9|⟨o9,k4,p4,p7,p5,p9⟩
         ·exact _P fun z=>FQ.f15 _k12 3 o5 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX o1 o0 o4 h.bi o9 o3 o8 z
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o9
          exact False.elim (FQ.f1 _k0 0 o2 p5)
        ·exact _P fun z=>FQ.f15 _k12 4 ez o8 o5 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX o0 o6 h.bi o3 h.q.he.2 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o0|o0
       ·rcases h.vCases with o8|⟨o8,u6,k8,p0,p1,p8⟩
        ·rcases step53 w (0) with o9|o9
         ·exact _P fun z=>FQ.f15 _k12 5 o5 h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX o1 o4 h.bi o8 o3 o9 z
         ·exact _P fun z=>FQ.f17 _k36 12 ez o9 o5 h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX o6 o0 ay m5 o3 z
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o8
         exact _P fun z=>FQ.f15 _k12 6 o8 ve o5 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX o1 kz o6 h.bi o3 z
       ·rcases step53 w (0) with o8|o8
        ·rcases h.vCases with o9|⟨o9,k4,p4,p7,p5,p9⟩
         ·exact _P fun z=>FQ.f15 _k12 5 o5 h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX o1 o4 h.bi o9 o3 o8 z
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o9
          exact False.elim (FQ.f2 _k1 13 k4 o0 ya)
        ·rcases step53 k (0) with o9|o9
         ·exact _P fun z=>FQ.f15 _k12 7 ez o8 o5 h.so h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX o6 h.bi o9 o3 z
         ·exact _P fun z=>FQ.f15 _k12 8 ez o9 o8 o5 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX o6 h.bi o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k22 20 h.pay.floor ez o5 h.so m5 u7 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o6 h.bi o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k22 21 ez o5 h.so m5 u7 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o6 k2 h.bi o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k22 20 h.pay.floor ez o5 h.so m5 u7 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o6 h.bi o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k22 22 ez o5 h.so m5 u7 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o6 k2 h.bi o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k22 23 ez o5 h.so m5 u7 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX o6 k2 h.bi o3 h.q.he.2 z
    ·rcases h.fix with o4|⟨o4,m2,u0⟩
     ·exact False.elim (FQ.f1 _k0 0 o7 o4)
     ·rcases h.cash67 with o2|⟨o2,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 o7 o2)
      ·rcases step53 T (10) with o0|o0
       ·exact _P fun z=>FQ.f16 _k23 0 ez o5 h.q.hL h.cz h.q.hc h.pay.pos o3 u1 h.q.hX o6 m5 h.bi o0 m2 uk h.q.he.2 z
       ·rcases splitGap53 h.modT (by decide) (2) with o8|o8
        ·exact False.elim (FQ.f2 _k1 5 o0 o8 um)
        ·exact _P fun z=>FQ.f15 _k12 9 ez o5 h.q.hL h.cz h.q.hc h.pay.pos o3 h.q.hX o1 o8 o6 h.bi m2 uk h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k23 1 o5 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut o1 cm h.bi uk um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 13 o5 o1 h.so h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 cm h.bi h.q.he.2 z
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k23 2 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX m8 ut o5 o1 cm h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 14 o1 h.so h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX m8 o5 cm h.bi h.q.he.2 z
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k23 3 o6 h.so h.q.hv.2 h.cz o5 h.q.hv.1 h.pay.pos hg h.q.hX m8 ut o1 cm h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 15 o6 her o1 ie av h.pay.pole.1 h.cz o5 h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX m8 cm h.bi ef z
  ·exact _P fun z=>FQ.f17 _k36 16 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX o5 o6 cm h.bi gr h.q.he.2 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n5:=h.q.he.2;have n6:=h.q.hv.1;have n7:=h.q.hv.2;have n8:=h.q.hc;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 15 hk Q8 n7 av hX n0 Q5 hL h.q.ha n6 n8 n3 hg wax1 o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k36 17 hk Q8 n7 hX Q5 hL n6 n8 n3 hg wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 16 hk Q8 n7 av n0 Q5 wax2 h.q.ha n6 n8 n3 hg wax3 wax1 o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k36 18 hk Q8 n7 Q5 wax2 n6 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 17 hk Q8 n7 av n0 Q5 h.q.ha n6 n8 n3 hg wax2 wax1 o1 wax3 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k36 19 hk Q8 n7 Q5 n6 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 um n5 z
   ·exact _P fun z=>FQ.f16 _k23 4 g0x0 Q8 ie n0 Q5 n6 h.q.hr n8 n3 ur wax1 hs wax0 wax2 Q6 re z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k42 18 hk y Q8 ie av hX n0 Q5 h.q.ha n6 n3 g0x0 o1 cm lmu xmu Q6 n5 z
   ·exact _P fun z=>FQ.f17 _k36 20 hk y Q8 n7 ie ue Q5 n3 g0x0 ut o1 cm lmu xmu Q6 uk re z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k36 21 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut z
   ·exact _P fun z=>FQ.f17 _k36 22 wax0 high.eq h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.bi z
   ·exact _P fun z=>FQ.f17 _k36 23 wax0 high.eq h.so h.q.hv.2 ie av la wax2 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (44) with o3|o3
     ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3)
     ·exact _P fun z=>FQ.f17 _k37 0 wax0 high.eq o3 h.so la h.q.hL h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 h.bi o1 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k37 1 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m0 m3 hg wax2 h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k37 2 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 h.bi high.w2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
     ·rcases h.cash67 with o3|⟨o3,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o3)
      ·exact _P fun z=>FQ.f17 _k37 3 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 wax0 o7 h.bi high.w2 z
     ·rcases splitGap53 h.q.hp (by decide) (20) with o3|o3
      ·exact False.elim (FQ.f6 _k5 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o3 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k37 4 g0x0 high.eq ie h.q.hL m0 h.cz h.q.hc h.q.hX wax1 o3 ut wax0 m3 m6 h.bi o1 high.w2 z
     ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
      ·exact _P fun z=>FQ.f17 _k37 5 g0x0 high.eq lm h.q.hL h.cz h.q.hc m0 h.q.hX wax1 ut high.w5 wax0 m6 h.bi o1 o3 h.q.he.2 z
      ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k37 6 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 z
     ·exact _P fun z=>FQ.f17 _k37 6 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m0 m6 h.bi o1 z
    ·rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
     ·exact _P fun z=>FQ.f17 _k37 7 g0x0 high.eq lm h.pay.floor m0 h.q.hv.2 ie av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ge8 h.bi high.w2 z
     ·exact _P fun z=>FQ.f17 _k37 8 g0x0 high.eq h.q.hv.2 h.q.hL m0 h.cz h.q.ha h.q.hc h.q.hX wax1 ut ge8 m3 m6 h.bi o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k37 9 g0x0 high.eq lm h.q.hv.2 h.q.hL h.cz h.q.hc m0 h.q.hX wax1 ut high.w5 ge8 m6 h.bi o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k37 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 m0 m6 h.bi o1 z
     ·exact _P fun z=>FQ.f17 _k37 10 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 m0 m6 h.bi o1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o1|⟨o1,m0⟩|o1
   ·exact _P fun z=>FQ.f17 _k37 11 g0x0 high.eq g0x1 h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut o1 h.bi z
   ·exact _P fun z=>FQ.f17 _k37 12 o1 g0x0 high.eq g0x1 h.so h.q.hv.2 ie av la h.cz m0 h.q.hv.1 h.pay.pos h.q.hX y ut h.bi z
   ·exact _P fun z=>FQ.f17 _k37 13 g0x0 high.eq g0x1 lm h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.pay.pos h.q.hX y o1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o1|⟨o1,m0,m3⟩|o1
   ·exact _P fun z=>FQ.f17 _k37 14 g0x0 high.eq h.so h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut o1 h.bi z
   ·rcases h.uCases with o3|⟨o3,o7,u1,m1,k3⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with o4|o4
     ·exact False.elim (FQ.f6 _k5 4 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha o4 h.q.he.2)
     ·exact _P fun z=>FQ.f17 _k37 15 g0x0 high.eq lm h.so ie m3 h.pay.pole.1 h.cz m0 h.q.ha h.q.he.1 h.pay.pos y o4 g0x1 h.bi o3 z
    ·exact _P fun z=>FQ.f17 _k37 16 o1 g0x0 high.eq h.so h.q.hv.2 m3 h.cz m0 h.q.hv.1 h.pay.pos o7 u1 y g0x1 h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k37 17 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hX y o1 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 18 high.eq lm h.q.hv.2 ie av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x1 cm h.bi high.w2 z
theorem cashF64x68p25939a5650:Rules53 .f 64 ⟨1640108357,1207042374,-1740671180,389589183,983935214,-1373508397,-121789568,0,266501138,1379376942,27907958,80638273,-695535570,100,48419587,15050780,15223696⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f15 _k12 10 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi z
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases h.noGPay with o3|⟨o3,o7⟩|o3
    ·exact _P fun z=>FQ.f16 _k23 5 o3 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos t0 h.q.hX y0 ut az h.bi o1 z
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·rcases h.zeros60 with ⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩|⟨o4,m2,u0,m7⟩
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·exact _P fun z=>FQ.f16 _k23 6 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 o3 h.bi h.limit m2 h.q.he.2 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·exact _P fun z=>FQ.f16 _k23 7 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o2 z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 9 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k23 10 h.q.hv.2 u0 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 11 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k23 12 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·rcases h.zero66 with o2|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·rcases h.zero67 with o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·exact _P fun z=>FQ.f16 _k23 13 erz h.q.hL o8 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 hz.hw z
        ·exact _P fun z=>FQ.f16 _k23 14 ezr erz h.q.hL u6 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 o2 z
        ·exact _P fun z=>FQ.f16 _k23 15 ezr erz h.q.hL o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 o2 z
        ·exact _P fun z=>FQ.f16 _k23 16 ezr erz h.q.hL o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 o2 z
        ·exact _P fun z=>FQ.f16 _k23 17 ezr erz h.q.hL o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f16 _k23 18 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 19 h.q.hv.2 erz h.q.hL m4 o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k23 20 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o2 z
       ·exact _P fun z=>FQ.f16 _k23 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k23 22 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k23 23 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 m7 h.bi o2 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k24 0 ez u0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 re z
     ·rcases h.neg hz with o2|⟨o2,m5⟩
      ·rcases h.vCases with o0|⟨o0,m4,u5,k0,p6,p3⟩
       ·rcases h.zero67 with o8|o8|o8|⟨o8,u6⟩|o8|o8|o8
        ·exact False.elim (FQ.f1 _k0 0 o8 o1)
        ·exact False.elim (FQ.f3 _k2 0 m2 o8)
        ·rcases h.zero67plus with o9|o9|o9|o9|⟨o9,k4⟩|o9|o9|o9
         ·exact False.elim (FQ.f1 _k0 0 o9 o1)
         ·exact False.elim (FQ.f3 _k2 0 m2 o9)
         ·exact _P fun z=>FQ.f16 _k24 1 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o9 z
         ·exact _P fun z=>FQ.f16 _k24 2 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
         ·exact _P fun z=>FQ.f16 _k24 3 h.q.hv.2 erz h.q.hL k4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit re z
         ·exact _P fun z=>FQ.f16 _k24 4 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
         ·exact _P fun z=>FQ.f16 _k24 5 ez erz h.q.hL o9 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit re z
         ·exact _P fun z=>FQ.f16 _k24 6 ez erz h.q.hL o9 h.cz h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o0 re hz.hw z
        ·rcases h.zero67plus with o9|o9|o9|o9|⟨o9,k4⟩|o9|o9|o9
         ·exact False.elim (FQ.f1 _k0 0 o9 o1)
         ·exact False.elim (FQ.f3 _k2 0 m2 o9)
         ·exact _P fun z=>FQ.f16 _k24 7 erz h.q.hL u6 o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 o9 o0 re z
         ·exact _P fun z=>FQ.f16 _k24 2 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz h.q.hL k4 o9 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o0 z
         ·exact _P fun z=>FQ.f16 _k24 9 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 hz.hw z
         ·exact _P fun z=>FQ.f16 _k24 10 ez erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
         ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
        ·exact _P fun z=>FQ.f16 _k24 12 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
        ·rcases h.zero67plus with o9|o9|o9|o9|⟨o9,k4⟩|o9|o9|o9
         ·exact False.elim (FQ.f1 _k0 0 o9 o1)
         ·exact False.elim (FQ.f3 _k2 0 m2 o9)
         ·exact _P fun z=>FQ.f16 _k24 13 erz h.q.hL o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o9 o0 re z
         ·exact _P fun z=>FQ.f16 _k24 14 ez erz h.q.hL o9 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit re z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz h.q.hL k4 o9 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o0 z
         ·exact _P fun z=>FQ.f16 _k24 4 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
         ·exact _P fun z=>FQ.f16 _k24 15 ez h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
         ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
        ·rcases h.zero67plus with o9|o9|o9|o9|⟨o9,k4⟩|o9|o9|o9
         ·exact False.elim (FQ.f1 _k0 0 o9 o1)
         ·exact False.elim (FQ.f3 _k2 0 m2 o9)
         ·exact _P fun z=>FQ.f16 _k24 16 erz h.q.hL o8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o9 o0 re z
         ·exact _P fun z=>FQ.f16 _k24 17 ez erz h.q.hL o9 h.cz h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o0 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k24 8 ez erz h.q.hL k4 o9 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o0 z
         ·exact _P fun z=>FQ.f16 _k24 4 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
         ·exact _P fun z=>FQ.f16 _k24 15 ez h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
         ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
        exact _P fun z=>FQ.f16 _k24 18 m4 o0 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o2 h.q.hc vr t0 h.q.hX y0 m7 h.bi p3 z
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k24 19 ezr h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k24 20 ezr ue h.q.hL m4 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k24 21 ezr h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k24 22 ezr ue h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k24 23 ezr ue h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit o2 z
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 m2 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k25 0 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 1 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
       ·exact _P fun z=>FQ.f16 _k25 2 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k25 3 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit re z
       ·exact _P fun z=>FQ.f16 _k25 4 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k25 5 ezr erz h.q.hL m5 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 6 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 hz.hw z
       ·exact _P fun z=>FQ.f16 _k24 15 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 8 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k25 9 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 re z
       ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 6 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k24 15 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 m2 o0)
       ·exact _P fun z=>FQ.f16 _k25 11 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 o0 re z
       ·exact _P fun z=>FQ.f16 _k25 12 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k25 6 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m7 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k24 15 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k24 11 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k25 13 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur o7 h.bi z
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases h.vCases with o1|⟨o1,m0,m3,m6,u3,k6⟩
   ·rcases h.fix with o3|⟨o3,o7,u1⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with o4|o4
     ·exact False.elim (FQ.f6 _k5 5 ez kwz h.q.hv.1 tf o4)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with o2|o2
      ·exact _P fun z=>FQ.f15 _k12 11 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 ut o2 h.bi o3 o1 h.q.he.2 z
      ·rcases h.zeros60 with ⟨o0,m4⟩|⟨o0,m4⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o8|o8
        ·rcases step53 r (16) with o9|o9
         ·exact _P fun z=>FQ.f15 _k12 12 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o4 ut o2 h.bi o3 o1 o9 z
         ·exact _P fun z=>FQ.f17 _k37 19 o9 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut o2 o8 h.bi o3 ay o1 m4 h.q.he.2 z
        ·rcases step53 w (0) with o9|o9
         ·exact _P fun z=>FQ.f15 _k12 13 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o4 ut o2 h.bi o3 o1 o9 z
         ·exact _P fun z=>FQ.f15 _k12 14 ez o9 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k25 14 h.so m4 u5 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi o3 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k25 15 h.so m4 u5 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k0 h.bi o3 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k25 14 h.so m4 u5 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi o3 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k25 16 h.so m4 u5 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k0 h.bi o3 o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k25 17 h.so m4 u5 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k0 h.bi o3 o1 h.q.he.2 z
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with o2|o2
      ·exact False.elim (FQ.f6 _k5 5 ez kwz h.q.hv.1 tf o2)
      ·rcases splitGap53 h.modT (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 4 o3 o0 o4)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with o8|o8
        ·exact _P fun z=>FQ.f15 _k12 15 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 o0 o8 h.q.hK h.bi o1 o4 h.q.he.2 z
        ·rcases step53 w (0) with o9|o9
         ·exact _P fun z=>FQ.f15 _k12 16 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o0 o8 h.bi o1 o4 o9 z
         ·exact _P fun z=>FQ.f15 _k12 17 ez o9 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 o0 tf o4 h.q.he.2 z
     ·rcases h.cash67 with o2|⟨o2,m5⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o2)
      ·rcases splitGap53 h.q.hp (by decide) (7) with o0|o0
       ·exact False.elim (FQ.f6 _k5 5 ez kwz h.q.hv.1 tf o0)
       ·rcases step53 T (15) with o8|o8
        ·rcases h.neg hz with o9|⟨o9,k4⟩
         ·rcases step53 T (10) with m9|m9
          ·exact _P fun z=>FQ.f16 _k25 18 h.q.hL h.q.hi h.cz o9 h.q.hc o4 u0 h.q.hX y0 tf m5 h.bi m9 o1 uk h.q.he.2 z
          ·exact _P fun z=>FQ.f15 _k12 18 ez m9 h.q.hL h.cz o9 h.q.hc h.pay.pos o4 h.q.hX y0 tf h.bi o1 uk h.q.he.2 z
         ·rcases splitGap53 h.modT (by decide) (3) with m9|m9
          ·rcases splitMultiple53 hb0 (by decide) (-2) with u2|u2
           ·exact _P fun z=>FQ.f16 _k25 19 h.q.hL kwz h.q.hi h.cz h.q.hc u0 h.q.hX y0 u2 m5 m9 h.bi o1 um h.q.he.2 o9 z
           ·exact _P fun z=>FQ.f16 _k25 20 h.q.hL kwz h.q.hi h.cz h.q.hc u0 h.q.hX y0 o0 u2 m5 m9 h.bi o1 um o9 z
          ·exact False.elim (FQ.f2 _k1 6 o4 m9 o8)
        ·rcases splitGap53 h.modT (by decide) (3) with o9|o9
         ·exact False.elim (FQ.f2 _k1 7 o8 o9 um)
         ·exact _P fun z=>FQ.f15 _k12 19 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o0 o9 h.bi o1 uk um h.q.he.2 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o1
    rcases h.neg hz with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f15 _k12 20 o1 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o3 h.q.hc h.pay.pos m6 h.q.hX y0 tf h.bi k6 z
    ·exact _P fun z=>FQ.f15 _k12 21 o1 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi o7 k6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases hf with o3|o3
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k37 20 h.so ie o4 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX o5 o3 cm h.bi z
     ·exact _P fun z=>FQ.f16 _k25 21 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX o6 o4 o5 cm h.bi z
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k37 21 h.so o4 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos hg h.q.hX ut o6 o5 cm h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k25 21 h.so h.q.hv.2 ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX o6 o4 o5 cm h.bi z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases hf with o4|o4
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k37 22 h.so o2 av h.q.hL h.q.hi h.cz h.q.ha h.q.he.1 h.pay.pos o1 hg h.q.hX o5 o4 cm h.bi m0 z
      ·exact _P fun z=>FQ.f17 _k37 23 h.so ie av h.q.hL h.cz h.q.hv.1 h.pay.pos o1 hg h.q.hX o6 o7 o2 o5 cm h.bi um z
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k38 0 h.so o2 av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos o1 hg h.q.hX o6 o5 cm h.bi z
      ·exact _P fun z=>FQ.f17 _k37 23 h.so ie av h.q.hL h.cz h.q.hv.1 h.pay.pos o1 hg h.q.hX o6 o7 o2 o5 cm h.bi um z
  ·exact _P fun z=>FQ.f16 _k25 22 her h.so ie uv h.q.hL o6 h.q.hi h.cz h.pay.pos hg o5 h.q.hX ut cm h.bi gr z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n4:=h.q.he.1;have n7:=h.q.hv.2;have n8:=h.q.hc;have Q0:=h.q.hi;have Q1:=h.q.hr;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q1;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 19 hk Q8 av hX Q0 n0 Q5 hL h.q.ha h.q.hv.1 n4 n8 n3 hg wax1 o1 Q6 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 1 hk Q8 n7 ie uv hX n0 Q5 hL un n8 n3 hg wax1 o1 Q6 wax0 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 20 hk Q8 av Q0 n0 Q5 wax2 h.q.ha h.q.hv.1 n4 n8 n3 hg wax3 wax1 o1 Q6 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 2 hk Q8 n7 ie uv n0 Q5 wax2 un n8 n3 hg wax3 wax1 o1 Q6 wax0 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 21 hk Q8 av Q0 n0 Q5 h.q.ha h.q.hv.1 n4 n8 n3 hg wax2 wax1 o1 wax3 Q6 wax0 z
    ·exact _P fun z=>FQ.f17 _k38 3 hk Q8 n7 ie uv n0 Q5 un n8 n3 hg wax2 wax1 wax3 o1 Q6 wax0 z
   ·exact _P fun z=>FQ.f16 _k25 23 g0x0 hk Q8 Q0 Q5 Q1 n4 n8 n3 rv ur ut wax1 wax2 wax0 Q6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k42 22 hk y Q8 av Q0 n0 Q5 h.q.ha Q1 un n4 n3 g0x0 o1 cm lmu xmu Q6 z
   ·rcases nearDiv53 nuq with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f17 _k38 4 hk y Q8 n7 ie uv n0 Q5 un n3 g0x0 o1 cm lmu xmu Q6 o3 z
    ·rcases h.bucket hg with o4|⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 2 o4 g0x0)
     ·exact _P fun z=>FQ.f17 _k38 5 hk m2 y Q8 Q0 Q5 Q1 n4 n3 g0x0 rv ur ut o3 o7 xmu Q6 z
     ·exact _P fun z=>FQ.f17 _k38 6 o4 hk y Q8 Q0 Q5 Q1 n4 n3 m2 rv ur ut o3 o7 xmu Q6 z
     ·exact _P fun z=>FQ.f17 _k38 7 hk y Q8 Q0 Q5 n4 n3 rv ur ut m2 o3 o7 o1 cm xmu Q6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k38 8 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 z
   ·rcases step53 r (57) with o1|o1
    ·exact _P fun z=>FQ.f17 _k38 9 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX o1 z
    ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
     ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
      ·exact _P fun z=>FQ.f16 _k26 0 wax0 g0x0 o1 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax1 h.q.hX h.bi o3 o4 z
      ·exact _P fun z=>FQ.f17 _k38 10 wax0 high.eq h.so h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos m2 u0 hg wax1 h.q.hX h.bi o3 um z
     ·exact _P fun z=>FQ.f17 _k38 11 wax0 o7 o3 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax1 h.q.hX h.bi k1 z
   ·exact _P fun z=>FQ.f17 _k38 12 wax0 high.eq h.so av wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg wax3 h.bi z
   ·rcases splitGap53 h.q.hp (by decide) (22) with o1|o1
    ·rcases step53 r (44) with o3|o3
     ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3)
     ·exact _P fun z=>FQ.f17 _k38 13 wax0 high.eq o3 av la h.q.hL h.b0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut o1 z
    ·exact _P fun z=>FQ.f17 _k38 14 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 o1 ut h.bi z
   ·rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
    ·rcases h.cash67 with o3|⟨o3,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f17 _k38 15 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX o7 h.bi high.w2 z
    ·rcases splitGap53 h.q.hp (by decide) (20) with o3|o3
     ·exact False.elim (FQ.f6 _k5 3 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o3 h.q.he.2)
     ·rcases step53 r (42) with o4|o4
      ·exact False.elim (FQ.f5 _k4 2 high.eq m0 h.q.ha hg o3 o4)
      ·rcases h.vCases with o2|⟨o2,m5,u7,k2,p2,k9⟩
       ·rcases step53 p (185) with o0|o0
        ·rcases splitGap53 h.q.hp (by decide) (21) with o8|o8
         ·rcases step53 p (158) with o9|o9
          ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 7 wax0 high.eq g0x0 h.q.hv.2 m0 h.q.hv.1 m6 o8 h.q.he.2 o9)
          ·rcases step53 k (53) with m9|m9
           ·exact _P fun z=>FQ.f17 _k38 16 wax0 g0x0 high.eq o9 o4 h.cz wax1 h.q.hc wax2 h.q.hX ut m3 o8 h.bi o1 o2 m9 z
           ·exact _P fun z=>FQ.f17 _k38 17 wax0 g0x0 m9 h.cz wax1 h.q.ha h.q.hc wax2 h.q.hX ut m6 o8 h.bi o1 o2 h.q.he.2 o0 z
         ·exact _P fun z=>FQ.f17 _k38 18 wax0 g0x0 high.eq m0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc wax2 h.q.hX o8 ut m6 h.bi o1 o2 z
        ·rcases splitGap53 h.q.hp (by decide) (21) with o8|o8
         ·exact _P fun z=>FQ.f17 _k38 19 wax0 g0x0 high.eq o0 o4 h.cz wax1 h.q.hc wax2 h.q.hX ut m3 m6 o8 h.bi o1 o2 z
         ·exact _P fun z=>FQ.f17 _k38 20 wax0 g0x0 high.eq o0 m0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc wax2 h.q.hX o8 ut h.bi o1 o2 z
       ·exact _P fun z=>FQ.f17 _k38 21 wax0 g0x0 m5 o2 high.eq h.q.hv.2 ie h.pay.pole.1 h.cz wax1 h.q.hc wax2 h.q.hX m6 h.bi k9 high.w2 z
    ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
     ·rcases step53 b (0) with o4|o4
      ·rcases step53 i (0) with o2|o2
       ·rcases step53 k (53) with o0|o0
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 high.eq g0x0 lm m0 o2 o3 o0)
        ·exact _P fun z=>FQ.f17 _k38 22 wax0 g0x0 high.eq o0 h.q.hi h.cz wax1 h.q.ha h.q.hc wax2 h.q.hX ut m6 o4 o1 o3 h.q.he.2 z
       ·exact False.elim (FQ.f3 _k2 1 o2 m0 o3 h.q.he.2)
      ·exact False.elim (FQ.f4 _k3 0 o4 m0 h.bi o3 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k38 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
    ·exact _P fun z=>FQ.f17 _k38 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k39 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k39 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 2 g0x0 high.eq g0x1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 3 g0x0 high.eq h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 4 high.eq lm h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y g0x0 g0x1 h.bi high.w2 z
theorem cashF128x68p86cb2384ee:Rules53 .f 128 ⟨713353792,3000,-556301200,107701964,328951469,-436637433,-33520483,0,70989115,357939577,10863650,27375668,-225950254,64197625,18414465,8865367,4190061⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -128 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨o1,m0⟩|⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩
   ·rcases splitGap53 h.modT (by decide) (0) with o3|o3
    ·exact _P fun z=>FQ.f15 _k12 22 ezr ez h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos o1 o3 h.bi uk z
    ·exact _P fun z=>FQ.f15 _k12 23 t0 ezr ez h.so h.cz l0 x0 y0 h.q.hr un h.q.hc h.pay.pos o3 h.bi re z
   ·rcases step53 k (-1) with o3|o3
    ·exact _P fun z=>FQ.f15 _k13 0 t0 ez h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos ut o1 o3 z
    ·rcases step53 r (0) with o4|o4
     ·exact _P fun z=>FQ.f15 _k13 1 t0 ezr o3 h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi o4 re z
     ·exact _P fun z=>FQ.f15 _k13 2 t0 ezr ez o4 erz h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k26 1 t0 ez m0 m3 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k26 1 t0 ez m0 m3 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k26 1 t0 ez m0 m3 erz h.q.hi h.cz l0 x0 y0 h.q.hc h.pay.pos ut h.bi o1 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k26 2 t0 ez m0 m3 erz h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos ut m6 h.bi o1 z
   ·exact _P fun z=>FQ.f16 _k26 3 t0 ez h.so m0 m3 h.cz l0 x0 y0 h.q.hv.1 h.q.hc h.pay.pos ut m6 h.bi o1 z
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases h.zeros60 with ⟨o3,o7⟩|⟨o3,o7⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f16 _k26 4 ez h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut rb h.bi o1 h.limit o7 z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k26 5 ezr ez u1 h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o4 z
     ·exact _P fun z=>FQ.f16 _k26 6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 7 ezr ez erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 8 ez u1 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k26 9 ezr ez h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k26 10 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o4)
     ·exact _P fun z=>FQ.f16 _k26 11 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 o4 z
     ·exact _P fun z=>FQ.f16 _k26 12 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 13 ez erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 14 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k26 15 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 10 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f16 _k26 16 ez h.q.hv.2 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
    ·rcases h.noGPay with o4|⟨o4,m2⟩|o4
     ·exact False.elim (FQ.f8 _k7 14 o4 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k26 17 ezr h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k26 18 ezr ez h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 13 ez erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 19 ezr h.q.hv.2 erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 m1 h.bi hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 20 ezr ez h.q.hv.2 h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k26 22 ezr ez h.q.hv.2 h.q.hL m5 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k26 6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 23 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 0 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k27 2 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 3 ezr ez h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k27 4 ezr ez h.q.hv.2 h.q.hL o0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 23 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 0 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 5 ezr ez h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k26 12 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 23 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 0 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·rcases h.noGPay with o4|⟨o4,m2⟩|o4
     ·exact False.elim (FQ.f8 _k7 14 o4 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o4 o1)
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 6 ezr h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k26 18 ezr ez h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 7 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 8 ezr h.q.hv.2 erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k27 9 ezr h.q.hv.2 erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 10 ezr ez h.q.hv.2 h.q.hL m5 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k26 6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 23 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 10 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k27 11 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 12 ezr ez h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k27 13 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 23 ez h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k27 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 10 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k27 14 ezr ez h.q.hv.2 h.q.hL o2 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 m1 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k27 13 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k26 13 ez erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k27 15 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m1 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k26 15 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k26 10 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k27 16 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o7 h.bi z
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with o1|⟨o1,m0,m3,m6,u3,k6⟩
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with o4|o4
     ·exact False.elim (FQ.f6 _k5 6 ez kwz h.q.hv.1 tf o4)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with o2|o2
      ·exact _P fun z=>FQ.f15 _k13 3 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut o2 h.bi o3 z
      ·rcases h.zeros60 with ⟨o0,m4⟩|⟨o0,m4⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩|⟨o0,m4,u5,k0⟩
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·rcases step53 k (-1) with o8|o8
        ·exact _P fun z=>FQ.f15 _k13 4 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX y0 o2 o4 ut o3 o8 z
        ·rcases step53 a (1) with o9|o9
         ·rcases step53 r (32) with m9|m9
          ·exact _P fun z=>FQ.f15 _k13 5 o8 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o4 ut h.bi o3 o1 m9 z
          ·exact _P fun z=>FQ.f16 _k27 17 m9 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 ut h.bi o3 o9 o1 m4 h.q.he.2 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m9|m9
          ·exact False.elim (FQ.f2 _k1 1 o9 m9 ay)
          ·rcases step53 r (32) with u2|u2
           ·exact _P fun z=>FQ.f15 _k13 5 o8 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o4 ut h.bi o3 o1 u2 z
           ·rcases step53 w (0) with u4|u4
            ·exact _P fun z=>FQ.f15 _k13 6 u2 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 ut h.bi o3 o1 h.q.he.2 u4 z
            ·exact _P fun z=>FQ.f15 _k13 7 ez u4 u2 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k27 18 h.pay.floor ez h.so m4 u5 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k27 19 ez h.so m4 u5 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf k0 h.bi o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k27 18 h.pay.floor ez h.so m4 u5 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k27 20 ez h.so m4 u5 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf k0 h.bi o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k27 21 ez h.so m4 h.q.hv.2 u5 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y0 ut tf k0 h.bi o3 z
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with o2|o2
      ·exact False.elim (FQ.f6 _k5 6 ez kwz h.q.hv.1 tf o2)
      ·rcases splitGap53 h.modT (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 4 o3 o0 o4)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with o8|o8
        ·exact _P fun z=>FQ.f15 _k13 8 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 o0 o8 h.bi o4 z
        ·exact _P fun z=>FQ.f15 _k13 9 ez h.so h.q.hv.2 h.q.hL h.cz h.q.hc h.pay.pos h.q.hX y0 o8 o2 o0 h.bi o1 o4 z
     ·rcases splitGap53 h.q.hp (by decide) (15) with o2|o2
      ·exact False.elim (FQ.f6 _k5 6 ez kwz h.q.hv.1 tf o2)
      ·rcases step53 T (15) with o0|o0
       ·rcases h.neg hz with o8|⟨o8,u6⟩
        ·rcases step53 T (10) with o9|o9
         ·exact _P fun z=>FQ.f16 _k27 22 ez h.q.hL h.q.hi h.cz h.q.hc o4 u0 h.q.hX y0 o2 tf o7 h.bi o9 o1 uk z
         ·exact _P fun z=>FQ.f16 _k27 23 ez o9 h.q.hL h.cz o8 h.q.hc h.pay.pos u0 h.q.hX y0 o2 o7 h.bi o1 uk um z
        ·rcases splitGap53 h.modT (by decide) (3) with o9|o9
         ·exact _P fun z=>FQ.f16 _k28 0 h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hc u0 h.q.hX y0 o2 o7 o9 h.bi u6 um h.q.he.2 o8 z
         ·exact False.elim (FQ.f2 _k1 6 o4 o9 o0)
       ·rcases h.neg hz with o8|⟨o8,u6⟩
        ·exact _P fun z=>FQ.f15 _k13 10 ez o0 h.q.hv.2 h.q.hL h.cz o8 h.q.hc h.pay.pos h.q.hX y0 o2 h.bi o1 uk um z
        ·rcases splitGap53 h.modT (by decide) (3) with o9|o9
         ·exact False.elim (FQ.f2 _k1 7 o0 o9 um)
         ·exact _P fun z=>FQ.f15 _k13 11 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o2 o9 h.bi u6 o1 um h.q.he.2 o8 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o1
    rcases h.neg hz with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f15 _k13 12 o1 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o3 h.q.hc h.pay.pos m6 h.q.hX y0 tf h.bi k6 z
    ·exact _P fun z=>FQ.f15 _k13 13 o1 ve h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi o7 k6 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases hf with o3|o3
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k39 5 h.so ie o4 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut o5 o3 cm h.bi o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k28 1 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut o6 o4 o5 cm h.bi o1 h.q.he.2 z
    ·rcases more (by omega) with o4|o4
     ·exact _P fun z=>FQ.f17 _k39 6 h.so h.q.hv.2 o4 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut o6 o5 cm h.bi o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k28 1 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut o6 o4 o5 cm h.bi o1 h.q.he.2 z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases hf with o4|o4
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k39 7 h.so h.q.hv.2 o2 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg o1 h.q.hX o5 o4 cm h.bi h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k39 8 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX o6 o7 o2 o5 cm h.bi um h.q.he.2 z
     ·rcases more (by omega) with o2|o2
      ·exact _P fun z=>FQ.f17 _k39 9 h.so h.q.hv.2 o2 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg o1 h.q.hX o6 o5 cm h.bi h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k39 8 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX o6 o7 o2 o5 cm h.bi um h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k28 2 her h.so h.q.hv.2 ie uv h.q.hL o6 h.q.hi h.cz h.pay.pos o5 h.q.hX ut cm h.bi gr z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n5:=h.q.he.2;have n6:=h.q.hv.1;have n7:=h.q.hv.2;have n8:=h.q.hc;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k42 23 hk Q8 n7 av hX n0 Q5 hL h.q.ha n6 n8 n3 hg wax1 o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k39 10 hk Q8 n7 hX Q5 hL n6 n8 n3 hg wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k43 0 hk Q8 n7 av n0 Q5 wax2 h.q.ha n6 n8 n3 hg wax3 wax1 o1 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k39 11 hk Q8 n7 Q5 wax2 n6 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 um n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k43 1 hk Q8 n7 av n0 Q5 h.q.ha n6 n8 n3 hg wax2 wax1 o1 wax3 Q6 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k39 12 hk Q8 n7 Q5 n6 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 um n5 z
   ·rcases h.vCases with o1|⟨o1,m0,m3,m6,u3,k6⟩
    ·rcases h.cash67 with o3|⟨o3,o7⟩
     ·exact _P fun z=>FQ.f16 _k28 3 g0x0 hk Q8 ie Q5 h.q.hr n8 n3 ut wax1 wax2 wax0 Q6 o3 o1 re z
     ·exact _P fun z=>FQ.f17 _k39 13 g0x0 hk ie av Q5 n8 n3 o3 ur wax1 wax2 wax0 o7 Q6 o1 uk re z
    ·have vr:=hv o1
     exact _P fun z=>FQ.f16 _k28 4 g0x0 o1 hk Q8 n7 n0 Q5 n8 n3 vr wax1 wax2 wax0 Q6 k6 n5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k43 2 hk y Q8 ie av n0 Q5 h.q.ha n6 n3 g0x0 o1 cm lmu xmu Q6 n5 re z
   ·rcases nearDiv53 nuq with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f17 _k39 14 hk y Q8 n7 Q5 n6 n3 g0x0 ut o1 cm lmu xmu Q6 o3 um n5 z
    ·rcases h.bucket hg with o4|⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 3 o4 g0x0)
     ·exact _P fun z=>FQ.f17 _k39 15 hk m2 y Q8 n7 ie ue Q5 n3 g0x0 rv ut o3 o7 xmu Q6 re z
     ·rcases h.vCases with o2|⟨o2,m5,u7,k2,p2,k9⟩
      ·rcases h.cash67 with o0|⟨o0,m4⟩
       ·exact _P fun z=>FQ.f17 _k39 16 o4 hk y Q8 ie Q5 h.q.hr n3 m2 ut o3 o7 xmu Q6 o0 o2 re z
       ·exact _P fun z=>FQ.f18 _k43 3 o4 hk y ie av Q5 n3 o0 m2 ur o3 o7 m4 xmu Q6 o2 uk re z
      ·have vr:=hv o2
       exact _P fun z=>FQ.f17 _k39 17 o4 o2 hk y Q8 n7 n0 Q5 n3 vr m2 o3 o7 xmu Q6 k9 n5 z
     ·exact _P fun z=>FQ.f17 _k39 18 hk y Q8 n7 ie ue Q5 n3 rv ut m2 o3 o7 cm xmu Q6 re z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 15 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 16 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k39 19 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut z
   ·exact _P fun z=>FQ.f17 _k39 20 wax0 high.eq h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.bi z
   ·exact _P fun z=>FQ.f17 _k39 21 wax0 high.eq h.q.hv.2 ie av la wax2 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi z
   ·rcases step53 r (89) with o1|o1
    ·exact _P fun z=>FQ.f17 _k39 22 wax0 high.eq h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax2 o1 z
    ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
     ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
      ·rcases h.highCash64 high with ⟨o2,m5⟩|o2|⟨o2,m5,u7,k2⟩|⟨o2,m5,u7,k2⟩
       ·rcases splitGap53 h.q.hp (by decide) (44) with o0|o0
        ·exact False.elim (FQ.f2 _k1 14 o1 o0 h.q.he.2)
        ·exact _P fun z=>FQ.f16 _k28 5 wax0 g0x0 o1 h.so ie h.q.hL h.cz wax1 h.q.hc h.pay.pos o2 wax2 o0 h.bi o3 o4 z
       ·rcases splitGap53 h.q.hp (by decide) (44) with o0|o0
        ·exact False.elim (FQ.f2 _k1 14 o1 o0 h.q.he.2)
        ·exact _P fun z=>FQ.f16 _k28 6 wax0 g0x0 o1 h.so ie h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 o0 h.bi o3 o4 z
       ·exact _P fun z=>FQ.f17 _k39 23 wax0 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg m5 wax2 h.bi o4 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k40 0 wax0 high.eq h.pay.floor h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 u7 o4 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k40 1 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg m2 u0 wax2 h.bi um h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k40 2 wax0 o7 o3 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi k1 h.q.he.2 z
   ·rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
    ·rcases h.cash67 with o3|⟨o3,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f17 _k40 3 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX o7 h.bi high.w2 z
    ·rcases step53 p (373) with o3|o3
     ·exact _P fun z=>FQ.f17 _k40 4 wax0 g0x0 high.eq h.q.hv.2 m0 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m6 h.bi o1 h.q.he.2 o3 z
     ·exact _P fun z=>FQ.f17 _k40 5 wax0 g0x0 lm o3 h.q.hv.2 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc wax2 h.q.hX ut h.bi o1 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k40 6 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc m0 wax2 h.q.hX ut m6 h.bi o1 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k40 7 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
    ·exact _P fun z=>FQ.f17 _k40 7 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m0 m6 h.bi o1 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k40 8 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k40 9 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 10 g0x0 high.eq g0x1 lm h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y h.bi z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 11 g0x0 high.eq lm h.q.hv.2 ie av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 h.bi z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 12 high.eq lm h.q.hv.2 av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashA512x68p9fc0872810:Rules53 .a 512 ⟨1575128074,1228713971,-1694103795,490793641,899601780,-1390379421,0,0,393908558,5000,28214704,42004858,-826227739,197970351,55032830,37058930,32995042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m8,u8⟩|⟨o6,o5,m8,u8,k7⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k13 14 o6 ezr h.so erz ue h.q.hi h.cz o5 m8 u8 un h.q.hc h.pay.pos h.pay.pole.1 h.bi z
  ·exact _P fun z=>FQ.f15 _k13 15 o6 ezr h.so erz ue h.q.hi o5 m8 un h.q.hc h.pay.pos h.pay.pole.1 u8 k7 h.bi z
  ·rcases h.noGPay with o1|⟨o1,m0⟩|o1
   ·exact False.elim (FQ.f8 _k7 6 o6 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases splitGap53 h.modT (by decide) (258) with o4|o4
     ·exact _P fun z=>FQ.f16 _k28 7 o6 h.pay.floor ezr erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o7 az o4 h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k28 8 o6 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 o4 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨o3,o7⟩|⟨o3,o7⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩|⟨o3,o7,u1,m1⟩
    ·rcases h.cash67 with o4|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o4)
     ·exact _P fun z=>FQ.f16 _k28 9 o6 ezr ez av erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX o5 m2 o1 h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k28 10 o6 ezr ez h.q.hL h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 o1 h.bi h.limit o7 h.q.he.2 z
    ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 2 o7 o4)
     ·exact _P fun z=>FQ.f16 _k28 11 o6 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
     ·exact _P fun z=>FQ.f16 _k28 12 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·exact _P fun z=>FQ.f16 _k28 13 o6 ezr h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k28 14 o6 h.q.hv.2 u1 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k28 15 o6 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k28 16 o6 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
    ·rcases h.zero66 with o4|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 2 o7 o4)
     ·rcases h.zero67 with o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 2 o7 o0)
       ·exact _P fun z=>FQ.f16 _k28 17 o6 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o0 o3 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o3 z
       ·exact _P fun z=>FQ.f16 _k28 19 o6 ezr erz h.q.hL m4 o0 h.cz h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 22 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 2 o7 o0)
       ·exact _P fun z=>FQ.f16 _k28 23 o6 ezr erz h.q.hL m5 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o0 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o3 z
       ·exact _P fun z=>FQ.f16 _k29 0 o6 h.q.hv.2 erz h.q.hL m4 o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k29 1 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o4 o3 z
      ·exact _P fun z=>FQ.f16 _k29 2 o6 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 2 o7 o0)
       ·exact _P fun z=>FQ.f16 _k29 3 o6 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o0 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o3 z
       ·exact _P fun z=>FQ.f16 _k29 4 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 22 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m4⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 2 o7 o0)
       ·exact _P fun z=>FQ.f16 _k29 5 o6 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o0 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 12 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k29 6 o6 h.q.hv.2 erz h.q.hL m4 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
       ·exact _P fun z=>FQ.f16 _k28 22 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o4 o3 z
     ·exact _P fun z=>FQ.f16 _k29 7 o6 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 m1 h.bi o4 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k29 8 o6 ezr ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
    ·rcases h.zero67 with o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 2 o7 o4)
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k29 9 o6 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o2 o3 z
      ·exact _P fun z=>FQ.f16 _k28 12 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 10 o6 ezr erz h.q.hL m5 o2 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k29 11 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k29 12 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 13 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k29 14 o6 ezr erz h.q.hL m2 o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o2 o3 z
      ·exact _P fun z=>FQ.f16 _k28 18 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 16 o6 ez erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
      ·exact _P fun z=>FQ.f16 _k29 12 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 13 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·exact _P fun z=>FQ.f16 _k29 17 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k29 18 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o2 re o3 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 20 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k29 21 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 22 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k29 23 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o2 re o3 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 20 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k29 21 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 22 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
    ·rcases h.zero67 with o4|o4|o4|⟨o4,m2⟩|o4|o4|o4
     ·exact False.elim (FQ.f1 _k0 0 o4 o3)
     ·exact False.elim (FQ.f3 _k2 2 o7 o4)
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k30 0 o6 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o2 o3 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 10 o6 ezr erz h.q.hL m5 o2 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k30 1 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k29 12 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 13 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k30 2 o6 ezr erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o2 o3 z
      ·exact _P fun z=>FQ.f16 _k28 12 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k30 3 o6 ez erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
      ·exact _P fun z=>FQ.f16 _k29 12 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 13 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·exact _P fun z=>FQ.f16 _k30 4 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k30 5 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o2 re o3 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k30 6 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi hz.hw o3 z
      ·exact _P fun z=>FQ.f16 _k29 21 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 22 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
     ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,m5⟩|o2|o2|o2
      ·exact False.elim (FQ.f1 _k0 0 o2 o3)
      ·exact False.elim (FQ.f3 _k2 2 o7 o2)
      ·exact _P fun z=>FQ.f16 _k30 7 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut m1 h.bi o2 re o3 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 15 o6 ez erz h.q.hL m5 o2 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k30 8 o6 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut m1 h.bi o3 z
      ·exact _P fun z=>FQ.f16 _k29 21 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k29 22 o6 ez h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 z
  ·exact _P fun z=>FQ.f16 _k30 9 o6 h.pay.floor ezr ez erz h.q.hL h.q.hr h.q.hc o5 h.q.hX m8 az rb h.bi hz.hw re z
  ·exact _P fun z=>FQ.f16 _k30 10 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX o5 o6 rb h.bi hz.hw re z
  ·rcases h.fix with o1|⟨o1,m0,m3⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with o3|o3
    ·exact False.elim (FQ.f6 _k5 7 o6 ez kwz h.q.hv.1 o3)
    ·rcases h.neg hz with o4|⟨o4,m2⟩
     ·rcases h.vCases with o2|⟨o2,m5,u7,k2,p2,k9⟩
      ·exact _P fun z=>FQ.f15 _k13 16 o6 h.so h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m8 o3 ut h.bi o2 h.q.he.2 o1 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
       exact _P fun z=>FQ.f15 _k13 17 o6 o2 ve h.q.hL o5 h.q.hi h.cz o4 h.q.hc h.pay.pos h.pay.pole.1 k2 m8 h.bi k9 z
     ·exact _P fun z=>FQ.f15 _k13 18 o6 ez h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m8 o3 ut h.bi o4 m2 o1 z
   ·rcases h.cash67 with o3|⟨o3,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with o2|o2
      ·exact False.elim (FQ.f6 _k5 7 o6 ez kwz h.q.hv.1 o2)
      ·exact _P fun z=>FQ.f15 _k13 19 o6 h.so h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos o1 m8 o2 h.bi m0 o4 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (63) with o2|o2
      ·exact False.elim (FQ.f6 _k5 7 o6 ez kwz h.q.hv.1 o2)
      ·rcases step53 T (10) with o0|o0
       ·exact _P fun z=>FQ.f16 _k30 11 o6 h.q.hL o5 h.q.hi h.cz h.q.hc o4 u0 m8 o2 o7 h.bi m0 uk h.q.he.2 o0 z
       ·rcases splitGap53 h.modT (by decide) (2) with o8|o8
        ·exact False.elim (FQ.f2 _k1 5 o0 o8 um)
        ·exact _P fun z=>FQ.f14 _k10 0 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m8 o2 o8 h.bi m0 uk um h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k13 20 o6 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o5 h.q.hX m8 ut h.bi uk um z
  ·exact _P fun z=>FQ.f15 _k13 21 ez o5 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX ut o6 h.bi uk um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m8⟩|⟨o6,o5,m8⟩|⟨o6,o5⟩
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k30 12 o5 h.q.hv.2 uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX o1 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k40 13 o5 o1 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX o6 cm h.q.he.2 z
  ·rcases hf with o1|o1
   ·exact _P fun z=>FQ.f16 _k30 13 h.so h.q.hv.2 uv h.q.hL o6 h.cz h.pay.pos h.pay.pole.1 hg h.q.hX m8 ut o1 cm h.bi h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k40 14 o1 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX m8 o5 cm h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k30 14 o6 her h.so h.q.hv.2 uv h.q.hi h.cz o5 h.pay.pos h.pay.pole.1 h.q.hX m8 cm h.bi gr h.q.he.2 z
  ·exact _P fun z=>FQ.f17 _k40 15 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.cz h.pay.pole.1 h.q.hX o5 o6 cm h.bi gr hw h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n0:=h.pay.pole.1;have n3:=h.pay.pos;have n5:=h.q.he.2;have n6:=h.q.hv.1;have n8:=h.q.hc;have Q0:=h.q.hi;have Q5:=h.cz;have Q6:=h.bi;have Q8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k43 4 hk Q8 av hX Q0 h.b0 Q5 hL h.q.ha n6 n8 n3 n0 hg wax1 o1 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k40 16 hk Q8 ie uv hX Q0 Q5 hL n8 n3 hg wax1 ut o1 Q6 wax0 n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k43 5 hk Q8 av Q0 h.b0 Q5 wax2 h.q.ha n6 n8 n3 n0 hg wax3 wax1 o1 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k40 17 hk Q8 ie uv Q0 Q5 wax2 n8 n3 hg wax3 wax1 ut o1 Q6 wax0 n5 z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f18 _k43 6 hk Q8 av Q0 h.b0 Q5 h.q.ha n6 n8 n3 n0 hg wax2 wax1 o1 wax3 wax0 n5 z
    ·exact _P fun z=>FQ.f17 _k40 18 hk Q8 ie uv Q0 Q5 n8 n3 hg wax2 wax1 ut wax3 o1 Q6 wax0 n5 z
   ·rcases h.vCases with o1|⟨o1,m0,m3,m6,u3,k6⟩
    ·rcases step53 w (0) with o3|o3
     ·exact _P fun z=>FQ.f16 _k30 15 g0x0 hk ue Q0 Q5 n8 n3 n0 wax2 ur wax1 wax0 Q6 o3 o1 re z
     ·rcases h.uCases with o4|⟨o4,m2,u0,m7,u9⟩
      ·exact _P fun z=>FQ.f16 _k30 16 g0x0 hk o3 Q8 Q5 n6 n8 n3 n0 wax2 wax1 hs wax0 o4 n5 re z
      ·rcases h.cash67 with o2|⟨o2,m5⟩
       ·exact False.elim (FQ.f1 _k0 0 m2 o2)
       ·exact _P fun z=>FQ.f17 _k40 19 g0x0 hk h.q.hv.2 Q5 n8 n3 o4 u0 wax2 ur wax1 wax0 m5 Q6 o1 uk n5 z
    ·have vr:=hv o1
     rcases splitGap53 h.q.hp (by decide) (0) with o3|o3
     ·exact False.elim (FQ.f2 _k1 10 vr o3 n5)
     ·exact _P fun z=>FQ.f16 _k30 17 g0x0 o1 hk Q8 Q0 Q5 n8 n3 n0 wax2 o3 wax1 wax0 Q6 k6 n5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o1|o1
   ·exact _P fun z=>FQ.f18 _k43 7 hk y Q8 av ue Q0 Q5 h.q.ha n6 n3 n0 g0x0 hs o1 cm lmu xmu n5 z
   ·rcases nearDiv53 nuq with o3|⟨o3,o7⟩
    ·exact _P fun z=>FQ.f17 _k40 20 hk y Q8 ie uv Q0 Q5 n3 g0x0 ut o1 cm lmu xmu Q6 o3 n5 z
    ·rcases h.bucket hg with o4|⟨o4,m2⟩|⟨o4,m2⟩|⟨o4,m2⟩
     ·exact False.elim (FQ.f1 _k0 4 o4 g0x0)
     ·exact _P fun z=>FQ.f17 _k40 21 hk m2 y Q8 uv ue Q0 Q5 n3 g0x0 rv ut o3 o7 xmu Q6 n5 z
     ·rcases h.vCases with o2|⟨o2,m5,u7,k2,p2,k9⟩
      ·rcases step53 w (0) with o0|o0
       ·exact _P fun z=>FQ.f17 _k40 22 o4 hk y ue Q0 Q5 n3 n0 m2 ur o3 o7 xmu Q6 o0 o2 re z
       ·rcases h.uCases with o8|⟨o8,u6,k8,p0,p1⟩
        ·exact _P fun z=>FQ.f17 _k40 23 o4 hk o0 y Q8 Q5 n6 n3 n0 m2 hs o3 o7 xmu o8 n5 re z
        ·rcases h.cash67 with o9|⟨o9,k4⟩
         ·exact False.elim (FQ.f1 _k0 0 u6 o9)
         ·exact _P fun z=>FQ.f18 _k43 8 o4 hk y h.q.hv.2 Q5 n3 o8 k8 m2 ur o3 o7 k4 xmu Q6 o2 uk n5 z
      ·have vr:=hv o2
       rcases splitGap53 h.q.hp (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 10 vr o0 n5)
       ·exact _P fun z=>FQ.f17 _k41 0 o4 o2 hk y Q8 Q0 Q5 n3 n0 o0 m2 o3 o7 xmu Q6 k9 n5 z
     ·exact _P fun z=>FQ.f17 _k41 1 hk y Q8 uv ue Q0 Q5 n3 rv ut m2 o3 o7 cm xmu Q6 n5 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 17 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 18 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k41 2 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k41 3 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k41 4 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg ut wax3 h.q.he.2 z
   ·rcases h.uCases with o1|⟨o1,m0,m3,m6,u3⟩
    ·rcases step53 r (358) with o3|o3
     ·rcases splitGap53 h.q.hp (by decide) (178) with o4|o4
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 9 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o4 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 10 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o4 o3)
     ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
      ·exact _P fun z=>FQ.f17 _k41 5 wax0 g0x0 high.eq o3 h.so la h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 wax2 o4 o1 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with o2|o2
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 11 wax0 high.eq m2 m7 hg o2 h.q.he.2)
       ·exact _P fun z=>FQ.f17 _k41 6 wax0 g0x0 high.eq m2 o4 h.pay.floor ie h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pole.1 wax2 o2 h.bi o1 z
    ·exact _P fun z=>FQ.f17 _k41 7 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos m0 m3 hg wax2 um h.q.he.2 z
   ·rcases h.mains60 high with ⟨o1,m0⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6⟩|⟨o1,m0,m3,m6,u3⟩|⟨o1,m0,m3,m6,u3⟩
    ·rcases h.cash67 with o3|⟨o3,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·rcases h.vCases with o4|⟨o4,m2,u0,m7,u9,k5⟩
      ·rcases splitGap53 h.modT (by decide) (174) with o2|o2
       ·exact _P fun z=>FQ.f17 _k41 8 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 o7 o2 h.bi o4 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k41 9 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o2 h.bi high.w2 h.q.he.2 z
      ·exact False.elim (FQ.f1 _k0 0 o1 u9)
    ·rcases step53 p (1653) with o3|o3
     ·exact _P fun z=>FQ.f17 _k41 10 wax0 g0x0 high.eq h.q.hv.2 m0 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m3 m6 h.bi o3 o1 z
     ·exact _P fun z=>FQ.f17 _k41 11 wax0 g0x0 high.eq o3 av h.cz wax1 un h.q.hc h.pay.pole.1 h.q.hX wax2 m3 m6 h.bi high.w2 h.q.he.2 z
    ·rcases h.vCases with o3|⟨o3,o7,u1,m1,k3,k1⟩
     ·exact _P fun z=>FQ.f17 _k41 12 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc m0 h.q.hX wax2 ut m6 h.bi o3 h.q.he.2 o1 z
     ·exact False.elim (FQ.f6 _k5 0 o3 o7 h.q.hi m3 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k41 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m0 m6 h.bi h.q.he.2 o1 z
    ·exact _P fun z=>FQ.f17 _k41 13 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m0 m6 h.bi h.q.he.2 o1 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k41 14 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc h.pay.pole.1 h.q.hX wax1 wax0 h.bi high.w2 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k41 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc h.pay.pole.1 h.q.hX wax1 ge8 h.bi high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 16 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 17 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y g0x1 ut high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 18 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut g0x0 g0x1 high.w2 h.q.he.2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

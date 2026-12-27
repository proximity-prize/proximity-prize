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
namespace _FC5_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def f8:=E (a (s v3 v4) v7) z0
def D:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def j:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dM:=L (a v6 v5) (a v4 v0)
def d7:=L z0 (a (a v3 v7) v0)
def h:=L z0 v0
def r:=L z0 v10
def o:=L z0 v11
def d:=L z0 v12
def M:=L z0 v13
def fJ:=L z0 v14
def b1:=L z0 v5
def c:=L z0 v8
def l:=L z0 v9
def b:=L v1 v0
def N:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1651725210 (s v0 v1)) (m 1203138469 v1)) (m (-1729518106) v2)) (m 346902196 v3)) (m 1023598789 (s v4 v5))) (m (-1370484985) v6)) (m (-260323979) (s v7 v5))) (m 37152691 v8)) (m 27853215 v9)) (m 41464926 v10)) (m 100 v11)) (m 53705823 v12)) (m 5737012 v13)) (m 47869960 v14)) z0
def bv:=L (k 256) v11
def d0:=L (m 0 (k 256)) v14
def je:=E (m 4 (a (s v3 v4) v6)) (k 256)
def eE:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def dc:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def t:=L (a v0 v2) z1
def K:=L z0 v1
def e:=L z0 v2
def eF:=L (s (m 2 v6) (m 2 v0)) v7
def eG:=L v6 (a v4 v0)
def fh:=L (k 2) v0
def eH:=L v0 z0
def b5:=E (m 4 (a (s v3 v4) v7)) (k 256)
def dk:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def O:=L (a (a v6 v0) v2) z1
def e4:=L (a v2 (m 3 v5)) v15
def W:=L (k (-256)) v12
def q:=L z0 v4
def g:=L z0 v6
def bb:=L (m (-3) (k 256)) v14
def be:=L (m (-4) (k 256)) v13
def bP:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bF:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def dB:=L (s (m 2 v7) (m 2 v0)) v15
def dm:=L v7 (a v4 v0)
def J:=L v15 (a (a (m 2 v4) v0) z1)
def du:=L v3 (s v15 (m 2 v7))
def z:=L v6 z1
def qn:=L (a (s v2 (m 2 v1)) z1) v0
def qv:=L v0 (s v2 (m 2 v1))
def d4:=L (a v4 (m 2 v7)) (m 2 v15)
def f:=L (m 2 v5) v10
def dC:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def i:=L v10 z0
def bn:=L v15 z1
def f2:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dE:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def bX:=L v6 v4
def bY:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dS:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def f6:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def ed:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def bJ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def da:=L v6 z0
def ee:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def ef:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def eg:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def eh:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def f7:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def hH:=L v15 (m 2 v4)
def dG:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bC:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gv:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def bB:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def tp:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 256))
def dT:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def bQ:=L (m (-6) (k 256)) v14
def ej:=L (m (-8) (k 256)) v13
def tq:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v6))
def ek:=L z0 v15
def el:=L (m (-12) (k 256)) v13
def dU:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def bf:=L (a v2 v5) z1
def tr:=L (m (-2) (k 256)) v14
def dV:=L (m 2 v2) (a v3 v0)
def dW:=L (m 3 (m 4 (a (s v3 v4) v7))) v13
def hJ:=L (m 4 (a (s v3 v4) v7)) (k (-256))
def d5:=L v5 (a v3 v0)
def ts:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def tt:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 256))
def bc:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def fH:=L (a (m (-12) (k 256)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def hK:=L (a (m (-6) (k 256)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def y:=L (a v0 v2) v6
def A:=L (a v2 (m 3 v5)) v16
def bh:=L (k (-256)) v13
def bG:=L (s (m 2 v11) v0) v4
def d6:=L (s v11 (k 256)) v8
def F:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1651725210 (s v0 v1)) (m 1203138469 v1)) (m (-1729518106) v2)) (m 346902196 v3)) (m 1023598789 (s v4 v5))) (m (-1370484985) v6)) (m (-260323979) (s v7 v5))) (m 37152691 v8)) (m 2740974970 v6)) (m 27853215 v9)) (m 41464926 v10)) (m (-553670159) v11)) (m 100 v12)) (m 53705823 v13)) (m 5737012 v14)) (m 47869960 v15)) z0
def x:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def gw:=L z0 (m 4 (a (s v3 v4) v7))
def bD:=L (m (-6) (k 256)) v15
def br:=L v5 z1
def bZ:=L (a (m 2 v11) v16) (a v7 v4)
def ez:=L (m 4 (a (s v3 v4) v7)) z0
def bd:=L z0 v16
def dj:=L (m (-12) (k 256)) v14
def hL:=E v0 (k 256)
def hM:=L (m 2 (k 256)) v0
def bu:=E v8 v11
def dX:=L (m 2 (k 256)) v11
def eT:=E v11 (m 3 (k 256))
def d2:=L (m 2 v11) (m 3 v8)
def fK:=L (m 4 (k 256)) v11
def fL:=L (m 4 (k 256)) v8
def hN:=L (m 2 (k 256)) (m 4 (a (s v0 v1) v2))
def hP:=L (m 4 (a (s v0 v1) v2)) (k 256)
def hQ:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def gx:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 256))) v14
def dq:=L v11 v4
def hR:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 256))
def hS:=L (m 3 (k 256)) (m 4 (a (s v0 v1) v2))
def hT:=L (a (k 256) v6) v4
def dH:=L v7 v4
def bR:=L (m (-4) (k 256)) v14
def hU:=L (m 5 (k 256)) (m 4 (a (s v3 v4) v7))
def dY:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def em:=L (m (-4) (k 256)) v15
def gy:=L (m (-5) (k 256)) v14
def bk:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bM:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def hV:=L v17 (k 256)
def db:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def hW:=L v16 (k 256)
def fM:=L (k 256) v0
def eA:=L (m 4 v0) v1
def hX:=L v1 (k 256)
def dv:=L (m 0 (k 256)) v15
def f9:=L (m 2 (k 256)) v13
def gz:=L (m 2 (k 256)) v14
def hY:=L v17 (m 2 (k 256))
def hZ:=L v16 (m 2 (k 256))
def j0:=L v1 (m 2 (k 256))
def fa:=L (m 9 (k 256)) v14
def j1:=L v17 (m 3 (k 256))
def bq:=E v11 (k 256)
def gA:=L v16 (s (m 4 v11) (k 256))
def j2:=L v1 (m 3 (k 256))
def dZ:=L (m 2 v5) (a v4 v0)
def gB:=L (m 6 (k 256)) v15
def eU:=L (s v17 (k 256)) v13
def j3:=L (m 4 (k 256)) v13
def gC:=L (a (m (-2) (k 256)) (m 2 v17)) v15
def gD:=L (a (m (-3) (k 256)) (m 3 v18)) v14
def fb:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v18
def eB:=L (s (m 4 v11) (m 2 (a v4 v0))) v18
def j4:=L (s v18 (k 256)) v13
def gE:=L (a (m (-2) (k 256)) (m 2 v18)) v15
def fc:=L (a (m (-3) (k 256)) (m 3 v17)) v14
def j5:=L v18 (s (m 4 v11) (k 256))
def gF:=L (a (m (-2) (k 256)) (m 2 v16)) v15
def eC:=L (s (m 4 v11) (m 2 (a v4 v0))) v17
def j6:=L (s v16 (k 256)) v13
def gG:=L (m 4 v11) v13
def j7:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def dJ:=E v5 (s (a (m 2 v6) v7) v4)
def dz:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def eD:=L (a v4 z1) v5
def dK:=L z0 v7
def gH:=L (k 256) v6
def j8:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def w:=E v7 (s (a (m 2 v11) v16) v4)
def fN:=L (a v4 z1) v7
def bE:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def j9:=L (m (-9) (k 256)) v14
def fP:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 256))
def e0:=E v6 (s (a (m 2 v7) v8) v4)
def fQ:=L (k 256) v7
def ja:=L (s v4 v5) (m 2 (k 114))
def eV:=L (a v0 v2) v5
def jb:=L (m 2 (a (k 114) z1)) (s v4 v5)
def jc:=L v4 (k 230)
def eW:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def jd:=L (a (k 230) z1) v4
def jf:=L (s v4 v6) (m 2 (k 115))
def bl:=L v2 z0
def ba:=L v5 z0
def jg:=E (m 4 (a (s v0 v1) v3)) (m 3 (k 256))
def gJ:=E v3 (s (a (m 2 v4) v5) v1)
def fR:=E v5 z1
def fd:=L (k 256) v4
def gK:=L (k 4) (s (m 2 v0) v3)
def jh:=L (s v1 v2) (m 2 (k 115))
def fS:=L v2 z1
def gL:=L (m 2 (a (k 115) z1)) (s v4 v6)
def fT:=L v3 (k 141)
def gM:=L (a (k 141) z1) v3
def fU:=L (k 3) v8
def gN:=L (a z0 z1) v6
def en:=L (k 2) v10
def e1:=L (k 3) v16
def jj:=E (m 4 (a (s v0 v1) v2)) (m 3 (k 256))
def fe:=E v2 (s (a (m 2 v3) v4) v1)
def jk:=L (a (k 141) z1) v0
def gP:=L (k 256) v3
def fV:=L (k 3) v4
def jl:=L v1 (k 232)
def jm:=L (a (k 232) z1) v4
def bp:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def jn:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def dw:=L (m (-2) (k 256)) v15
def ep:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def jp:=L (s v4 v6) (m 2 (k 89))
def jq:=L (k 2) v1
def jr:=L (s v1 (m 2 v0)) (m 4 z0)
def fW:=L (m 2 (a (k 89) z1)) (s v4 v6)
def gQ:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def js:=L v3 (k 166)
def jt:=L (a (k 166) z1) v3
def fX:=L v16 z1
def fY:=L (k 2) v16
def gR:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def eX:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def dx:=L (a v0 v1) z1
def fZ:=L (a v0 v1) v3
def gS:=L v2 (k 170)
def bU:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 256))
def b4:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def g0:=L (a (k 170) z1) v4
def bV:=L (m (-3) (k 256)) v15
def ju:=L (s v10 (m 2 v5)) (m 4 (k 87))
def eY:=L (s v4 v6) (m 2 (k 85))
def gT:=L (k 3) v5
def gU:=L (s v2 v3) (m 2 (k 85))
def eZ:=L v3 z1
def jv:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def dL:=L v1 z0
def jw:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 256))
def gV:=E v6 (s (a (m 2 v9) v10) v3)
def jx:=E v9 (k 256)
def gW:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def gX:=L (a v0 v1) v5
def gY:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def gZ:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def g1:=L v2 (k 213)
def jy:=L v7 (k 304)
def jz:=L v8 (k 340)
def er:=L (a (k 213) z1) v3
def jA:=L v10 (k 340)
def h0:=L v9 (k 304)
def dd:=L (m 2 (a (k 85) z1)) (s v4 v6)
def d3:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g2:=L v3 (k 213)
def jB:=L (a (k 304) z1) v9
def jC:=L (s v16 v17) (m 2 z0)
def jD:=L v16 (a z1 (s v16 v17))
def h1:=L (m 2 (a z0 z1)) (s v16 v17)
def h2:=L (s v16 v17) v16
def jE:=L v10 (k 347)
def jF:=L (a (k 347) z1) v10
def h3:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 256))
def ff:=E v5 (s (a (m 2 v6) v7) v3)
def h4:=E v6 (k 256)
def fg:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def g3:=L (a v0 v1) v4
def jG:=L (m 2 (a (k 85) z1)) (s v3 v4)
def jH:=L (s v7 v8) (m 2 z1)
def jJ:=L v7 (a z1 (s v7 v8))
def jK:=L (m 2 (a z1 z1)) (s v5 v6)
def jL:=L (m 2 (a (k 85) z1)) (s v2 v3)
def jM:=L (s v5 v6) v5
def jN:=L v2 (k 172)
def h5:=L (a (k 172) z1) v4
def jP:=E (m 4 (a (s v0 v1) v2)) (m 6 (k 256))
def jQ:=L (a (k 213) z1) v0
def jR:=L v1 (k 172)
def es:=L z1 v5
def jS:=L (s v4 v6) (m 2 (k 86))
def jT:=L (m 2 (a (k 86) z1)) (s v4 v6)
def jU:=E v4 (s (a (m 2 v5) v6) v2)
def jV:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def jW:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def jX:=L (k 256) v5
def et:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def d1:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def bs:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def g4:=L (s v0 v1) (m 2 z0)
def h6:=L v0 (a z1 (s v0 v1))
def dr:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def jY:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def jZ:=L v9 (k 829)
def l0:=E v0 z1
def l1:=L (a (k 829) z1) v9
def l2:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def h7:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def h8:=L v4 z1
def e2:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def dy:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def g5:=E v1 z1
def l3:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def l4:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def de:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def df:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e3:=L (m (-8) (k 256)) v14
def l5:=L v3 (k 277)
def l6:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 256))
def l7:=L (a (k 277) z1) v3
def fj:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def eJ:=E v11 (m 2 (k 256))
def l8:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def l9:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def fk:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def la:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def lb:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def U:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1634494341 (s v0 v1)) (m 1208885142 v1)) (m (-1734954671) v2)) (m 336017154 v3)) (m 1038957533 (s v4 v5))) (m (-1374958687) v6)) (m (-246754605) (s v7 v5))) (m 27748842 v8)) (m 27934555 v9)) (m 40718399 v10)) (m 100 v11)) (m 55504641 v12)) (m 26109764 v13)) (m 17490347 v14)) z0
def bx:=L (k 128) v11
def ds:=L (m 0 (k 128)) v14
def b7:=E (m 4 (a (s v3 v4) v7)) (k 128)
def b0:=L (k (-128)) v12
def b2:=L (m (-3) (k 128)) v14
def bg:=L (m (-4) (k 128)) v13
def fl:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def lc:=E (m 4 (a (s v3 v4) v6)) (k 128)
def ld:=L (s v10 (m 2 v5)) (m 4 (k 66))
def lf:=L (m 4 (a (k 66) z1)) (s v10 (m 2 v5))
def lg:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 128))
def dN:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 128))
def bN:=L (m (-6) (k 128)) v14
def e5:=L (m (-8) (k 128)) v13
def lh:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v6))
def e6:=L (m (-12) (k 128)) v13
def dP:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v7))
def lj:=L (m (-2) (k 128)) v14
def h9:=L (m 4 (a (s v3 v4) v7)) (k (-128))
def lk:=L (a (m (-6) (k 128)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def ll:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 128))
def lm:=L (a (a (s (s (s (m 8 v2) (m 4 v4)) (k 34)) (m 31 v0)) v6) v3) v5
def g6:=L (n v0) v2
def ln:=L v4 (k (-1286))
def lp:=L v5 (k 5069)
def lq:=L (a (k (-1286)) z1) v5
def lr:=L (m 4 (a (s v2 v3) v5)) (m 128 (k (-49)))
def ls:=L (s v3 v4) (m 2 (k 127))
def dt:=L (a (m (-12) (k 128)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def dA:=L (a (m (-6) (k 128)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def b3:=L (k (-128)) v13
def g7:=L (m 128 (a (k (-49)) z1)) (m 4 (a (s v3 v4) v7))
def e7:=L (n v0) v3
def bS:=L (s v11 (k 128)) v8
def fm:=L (s v4 v6) (m 2 (k 127))
def B:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1634494341 (s v0 v1)) (m 1208885142 v1)) (m (-1734954671) v2)) (m 336017154 v3)) (m 1038957533 (s v4 v5))) (m (-1374958687) v6)) (m (-246754605) (s v7 v5))) (m 27748842 v8)) (m 5000 v6)) (m 27934555 v9)) (m 40718399 v10)) (m (-561942521) v11)) (m 100 v12)) (m 55504641 v13)) (m 26109764 v14)) (m 17490347 v15)) z0
def lu:=L (a (s (m 5 (s (s (s (m 8 v2) (m 4 v6)) (k 34)) (m 31 v0))) (m 40 v3)) (k 66)) (m 3 (a (a v7 (m 8 v8)) (m 4 v4)))
def lv:=L (s v3 v5) (m 2 (k 127))
def lw:=L v4 (a v2 v0)
def lx:=L v6 (k (-1286))
def ly:=L v7 (k 5073)
def lz:=L v8 z0
def eK:=L (a (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def lA:=L (m 4 (a (s v3 v4) v7)) (m 128 (k (-49)))
def lB:=L v7 (k (-1286))
def lC:=L (a (k 5069) z1) v9
def bz:=E v11 (k 128)
def lD:=L (m 2 (a (k 127) z1)) (s v4 v6)
def bW:=E v11 (m 2 (k 128))
def eL:=E v11 (m 3 (k 128))
def fp:=L (m 4 (k 128)) v11
def fq:=L (m 4 (k 128)) v8
def lE:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 18 v10)) (m 10 v5)) v9
def bH:=L (m (-6) (k 128)) v15
def dl:=L (m (-12) (k 128)) v14
def lF:=E v0 (k 128)
def lG:=L (m 2 (k 128)) v0
def e8:=L (m 2 (k 128)) v11
def lH:=L (m 2 (k 128)) (m 4 (a (s v0 v1) v2))
def lJ:=L (m 4 (a (s v0 v1) v2)) (k 128)
def fr:=L (a (k 128) v6) v4
def lK:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v7))
def ha:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 128))) v14
def lL:=E (m 4 (a (s v0 v1) v2)) (m 2 (k 128))
def lM:=L (m 3 (k 128)) (m 4 (a (s v0 v1) v2))
def e9:=L (m (-4) (k 128)) v14
def lN:=L (m 5 (k 128)) (m 4 (a (s v3 v4) v7))
def eM:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v7))
def ea:=L (m (-4) (k 128)) v15
def hb:=L (m (-5) (k 128)) v14
def lP:=L v17 (k 128)
def lQ:=L v16 (k 128)
def g8:=L (k 128) v0
def lR:=L v1 (k 128)
def eu:=L (m 0 (k 128)) v15
def fs:=L (m 2 (k 128)) v13
def hc:=L (m 2 (k 128)) v14
def lS:=L v17 (m 2 (k 128))
def lT:=L v16 (m 2 (k 128))
def lU:=L v1 (m 2 (k 128))
def dQ:=L (m 9 (k 128)) v14
def lV:=L v17 (m 3 (k 128))
def g9:=L v16 (s (m 4 v11) (k 128))
def lW:=L v1 (m 3 (k 128))
def ft:=L (m 2 v2) v4
def ev:=L (m 6 (k 128)) v15
def f0:=L (s v17 (k 128)) v13
def ga:=E v3 (s v4 v7)
def eN:=L (m 4 (k 128)) v13
def hd:=L v7 z0
def lX:=L (a z0 z1) v7
def gb:=L (a z0 z1) v0
def eP:=E v2 z1
def lY:=L v1 z1
def lZ:=L (m 2 (a z0 z1)) (s v4 v6)
def he:=L (a (m (-2) (k 128)) (m 2 v17)) v15
def hf:=L (a (m (-3) (k 128)) (m 3 v18)) v14
def hg:=L (a (m (-2) (k 128)) (m 2 v18)) v15
def fu:=L (a (m (-3) (k 128)) (m 3 v17)) v14
def q0:=L v18 (s (m 4 v11) (k 128))
def hh:=L (a (m (-2) (k 128)) (m 2 v16)) v15
def q1:=L (s v16 (k 128)) v13
def q2:=L (m 4 v11) v18
def q3:=L (m 4 v11) v16
def q4:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 128))
def fv:=L (k 128) v6
def q5:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def q6:=L (m (-9) (k 128)) v14
def gc:=E (m 4 (a (s v3 v4) v5)) (m 3 (k 128))
def q7:=L v4 (k 115)
def q8:=L v4 (k 114)
def hj:=L (a (k 114) z1) v4
def q9:=L v3 (k 69)
def eQ:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 128))
def qa:=L (a (k 69) z1) v3
def hk:=L (a (k 115) z1) v4
def qb:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 128))
def qc:=L (a v4 z1) v6
def qd:=L (k 128) v7
def qe:=L (s (a (a (s (m 2 v4) v6) z1) v5) v8) (s (a (m 3 v5) v2) (m 2 v0))
def qf:=E (m 4 (a (s v0 v1) v2)) (m 3 (k 128))
def qg:=E v4 z1
def qh:=L (k 128) v3
def qj:=L (k 4) (s (m 2 v0) v2)
def qk:=L v1 (k 116)
def hl:=E v16 z1
def ql:=L (a (k 116) z1) v4
def qm:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 128))
def bK:=L (m (-2) (k 128)) v15
def gd:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 128))
def qp:=L (s v4 v6) (m 2 (k 44))
def qq:=L (m 2 (a (k 44) z1)) (s v4 v6)
def ew:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 128))
def ex:=L (m (-3) (k 128)) v15
def qr:=L (s v10 (m 2 v5)) (m 4 (k 46))
def qs:=L (m 4 (a (k 46) z1)) (s v10 (m 2 v5))
def qt:=L v9 (k 373)
def qu:=L (a (k 373) z1) v9
def f1:=L (m (-8) (k 128)) v14
def fw:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v7))
def qw:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 128))
def qx:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 128))
def hm:=E v4 (m 2 (k 128))
def qy:=L (s v2 v3) (m 2 (k 84))
def dn:=L (m 11 (k 128)) (m 4 (a (s v3 v4) v7))
def dR:=L (m 2 (a (k 84) z1)) (s v4 v6)
def hn:=L (s v10 (m 2 v5)) (m 4 (k 24))
def qz:=L v9 (k 30)
def fx:=L (a z0 z1) v1
def qA:=L (s v10 (m 2 v5)) (m 4 (k 22))
def qB:=L (m 4 (a (k 22) z1)) (s v10 (m 2 v5))
def qC:=L (a (k 30) z1) v9
def qD:=L (m 4 (a (k 24) z1)) (s v1 (m 2 v0))
def qE:=L v1 (k 99)
def hp:=E v6 (m 2 (k 128))
def hq:=L (m 11 (k 128)) (m 4 (a (s v2 v3) v5))
def qF:=L v2 (k 180)
def hr:=L (a (k 180) z1) v3
def hs:=L (a (k 99) z1) v10
def qG:=L v9 (k 27)
def qH:=L (a (k 27) z1) v9
def qJ:=L v16 z0
def qK:=L v9 (k 158)
def qL:=L (a z0 z1) v16
def qM:=L (a (k 158) z1) v9
def qN:=L v2 (k 181)
def qP:=L (a (k 181) z1) v3
def qQ:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def qR:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def qS:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 128))
def qT:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 128))
def qU:=L (m 17 (k 128)) (m 4 (a (s v3 v4) v7))
def b6:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1718283214 (s v0 v1)) (m 1180940685 v1)) (m (-1708518186) v2)) (m 407884523 v3)) (m 945335809 (s v4 v5))) (m 1353204332 v6)) (m (-303314041) (s v7 v5))) (m 91192342 v8)) (m 27539021 v9)) (m 39592624 v10)) (m 100 v11)) (m 63321523 v12)) (m 20029710 v13)) (m 15739381 v14)) z0
def bw:=L (k 32) v11
def bT:=L (m 0 (k 32)) v14
def b8:=E (m 4 (a (s v3 v4) v7)) (k 32)
def dD:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def b9:=L (k (-32)) v12
def bm:=L (m (-3) (k 32)) v14
def bj:=L (m (-4) (k 32)) v13
def qV:=E (m 4 (a (s v2 v3) v5)) (k 32)
def qW:=L (a (a (s (m 8 v2) (m 4 v5)) v6) v4) (s (a (k 34) (m 31 v0)) z1)
def qX:=L (a v3 (m 2 v5)) (m 2 v6)
def qY:=L (k 2) v3
def ht:=E v15 z1
def hu:=L (k 2) v4
def qZ:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def fy:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 32))
def eb:=L (m (-6) (k 32)) v14
def gf:=L (m (-8) (k 32)) v13
def hv:=L (m (-12) (k 32)) v13
def gg:=L (m 3 (k 32)) (m 4 (a (s v3 v4) v7))
def r0:=L (m (-2) (k 32)) v14
def hw:=L (m 4 (a (s v3 v4) v7)) (k (-32))
def r1:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def r2:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 32))
def fz:=L (a (m (-12) (k 32)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def hx:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def bt:=L (k (-32)) v13
def d8:=L (s v11 (k 32)) v8
def V:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1718283214 (s v0 v1)) (m 1180940685 v1)) (m (-1708518186) v2)) (m 407884523 v3)) (m 945335809 (s v4 v5))) (m 1353204332 v6)) (m (-303314041) (s v7 v5))) (m 91192342 v8)) (m 5000 v6)) (m 27539021 v9)) (m 39592624 v10)) (m (-527983765) v11)) (m 100 v12)) (m 63321523 v13)) (m 20029710 v14)) (m 15739381 v15)) z0
def bL:=L (m (-6) (k 32)) v15
def dp:=L (m (-12) (k 32)) v14
def r3:=E v0 (k 32)
def r4:=L (m 2 (k 32)) v0
def eR:=L (m 2 (k 32)) v11
def f3:=E v11 (m 3 (k 32))
def hy:=L (m 4 (k 32)) v11
def gh:=L (m 4 (k 32)) v8
def r5:=L (m 2 (k 32)) (m 4 (a (s v3 v4) v7))
def hz:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 32))) v14
def gj:=L (a (k 32) v6) v4
def d9:=L (m (-4) (k 32)) v14
def r6:=L (m 5 (k 32)) (m 4 (a (s v3 v4) v7))
def f4:=L (m 7 (k 32)) (m 4 (a (s v3 v4) v7))
def f5:=L (m (-4) (k 32)) v15
def hA:=L (m (-5) (k 32)) v14
def r7:=L v17 (k 32)
def r8:=L v16 (k 32)
def dF:=L (m 0 (k 32)) v15
def fA:=L (m 2 (k 32)) v13
def hB:=L (m 2 (k 32)) v14
def r9:=L v17 (m 2 (k 32))
def ra:=L v16 (m 2 (k 32))
def fB:=L (m 9 (k 32)) v14
def rb:=L v17 (m 3 (k 32))
def rc:=L v16 (m 3 (k 32))
def bA:=E v11 (k 32)
def hC:=L (m 6 (k 32)) v15
def fC:=L (s v17 (k 32)) v13
def rd:=L (m 4 (k 32)) v13
def gk:=L (a (m (-2) (k 32)) (m 2 v17)) v15
def gl:=L (a (m (-3) (k 32)) (m 3 v18)) v14
def re:=L (s v18 (k 32)) v13
def rf:=L (a (m (-2) (k 32)) (m 2 v16)) v15
def rg:=L (a (m (-3) (k 32)) (m 3 v17)) v14
def rh:=L (s v16 (k 32)) v13
def rj:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 32))
def gm:=L (k 32) v6
def rk:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 32))
def rl:=L (m (-9) (k 32)) v14
def rm:=E (m 4 (a (s v3 v4) v5)) (m 3 (k 32))
def rn:=L v4 (k 28)
def gn:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 32))
def rp:=L (a (k 28) z1) v4
def rq:=L (s v4 v6) (m 2 (k 14))
def rr:=L (m 2 (a (k 14) z1)) (s v4 v6)
def rs:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 32))
def fD:=L (k 32) v7
def rt:=L (m 2 (a (k 14) z1)) (s v4 v5)
def ru:=L v4 (k 30)
def rv:=L (a (k 30) z1) v4
def rw:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 32))
def ec:=L (m (-2) (k 32)) v15
def gp:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 32))
def rx:=L (s v4 v5) (m 2 (k 10))
def ry:=L (m 2 (a (k 10) z1)) (s v4 v5)
def rz:=L v4 (k 22)
def eS:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 32))
def rA:=L (a (k 22) z1) v4
def hD:=L (s v4 v6) (m 2 (k 11))
def rB:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 32))
def rC:=L (k 32) v4
def rD:=L (s v1 v2) (m 2 (k 11))
def gq:=L (m 2 (a (k 11) z1)) (s v4 v6)
def rE:=L v7 (k 42)
def gr:=L v3 (k 21)
def hE:=L (a (k 21) z1) v3
def rF:=L (a (k 42) z1) v7
def rG:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 32))
def rH:=L (a (k 21) z1) v0
def rJ:=L (k 32) v3
def rK:=L v1 (k 24)
def rL:=L (a (k 24) z1) v4
def dg:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 32))
def dh:=L (m (-3) (k 32)) v15
def hF:=L (s v4 v6) (m 2 (k 10))
def rM:=E (m 4 (a (s v1 v2) v5)) (m 6 (k 32))
def rN:=E v5 (s (a (m 2 v8) v9) v2)
def rP:=E v8 (k 32)
def rQ:=L z0 v3
def rR:=L (m 2 (a (k 10) z1)) (s v2 v4)
def rS:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def rT:=L (s v7 (m 2 v3)) (m 4 (k 10))
def rU:=L v6 (k 18)
def rV:=L v9 z1
def rW:=L (a z1 z1) v0
def rX:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 32))
def rY:=E v9 (k 32)
def rZ:=L (s v8 (m 2 v4)) (m 4 (k 10))
def t0:=L v2 (k 26)
def t1:=L v7 (k 18)
def fE:=L (a (k 26) z1) v3
def gs:=L (s v10 (m 2 v5)) (m 4 (k 10))
def t2:=L v9 (k 18)
def ey:=L (m 2 (a (k 10) z1)) (s v4 v6)
def hG:=L v3 (k 26)
def t3:=L (s v10 (m 2 v5)) (m 4 (k 11))
def t4:=L (m 4 (a (k 11) z1)) (s v1 (m 2 v0))
def t5:=L v1 (k 46)
def t6:=L (a (k 46) z1) v1
def t7:=L (s v1 (m 2 v0)) (m 4 (k 11))
def t8:=L (m 4 (a (k 11) z1)) (s v10 (m 2 v5))
def t9:=L v9 (k 79)
def ta:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 32))
def tb:=E v5 (s (a (m 2 v7) v8) v3)
def tc:=E v7 (k 32)
def td:=E v8 z1
def te:=L (m 2 (a (k 10) z1)) (s v3 v4)
def tf:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def tg:=L v6 (k 79)
def th:=L (a (k 79) z1) v9
def fF:=L (m (-8) (k 32)) v14
def fG:=L (m 8 (k 32)) (m 4 (a (s v3 v4) v7))
def gu:=E v11 (m 2 (k 32))
def tj:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 32))
def tk:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 32))
def tl:=L (m 11 (k 32)) (m 4 (a (s v3 v4) v7))
def tm:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 32))
def tn:=L (m 17 (k 32)) (m 4 (a (s v3 v4) v7))
@[reducible] def c0:List FQ.C:=[p [fh,eH] [1,1],p [hL,hM] [1,1],p [l0,fh] [1,1],p [lF,lG] [1,1],p [r3,r4] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fM,eA,hX] [4,1,1],p [fM,eA,j0] [4,1,1],p [fM,eA,j2] [4,1,1],p [jq,jr,eH] [1,1,2],p [h,jv,dL] [2,1,1],p [fh,g4,h6] [1,1,1],p [g8,eA,lR] [4,1,1],p [g8,eA,lU] [4,1,1],p [g8,eA,lW] [4,1,1],p [fh,g4,lY] [1,1,1],p [h,qD,qE] [2,1,1],p [rW,g4,h6] [1,1,1],p [h,t4,t5] [2,1,1],p [t6,t7,eH] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [qn,qv] [1,1],p [hN,hP] [1,1],p [hR,hS] [1,1],p [lH,lJ] [1,1],p [lL,lM] [1,1],p [gb,qQ,dL,fS] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [fx,qR,b,bl,eZ] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [rG,fe,rH,fV,rJ,rK] [1,-4,4,4,8,8]]
@[reducible] def c5:List FQ.C:=[p [g5,fR,h,l3,eZ,l4] [-3,1,1,1,2,1],p [gc,hj,dz,t,K,e,q9] [-1,4,4,12,4,28,12],p [rB,gJ,fR,rC,gK,rD,fS] [1,-6,-6,12,2,10,10]]
@[reducible] def c6:List FQ.C:=[p [qV,g5,qW,dx,qX,q,qY,ba] [-4,-62,2,62,1,2,17,22]]
@[reducible] def c7:List FQ.C:=[p [je,eE,dc,t,K,e,b1,eF,eG] [-1,1,2,43,2,51,1,1,4],p [tp,eE,dc,t,K,e,b1,eF,eG] [-1,1,2,43,2,51,1,1,4],p [eE,dc,t,K,e,b1,tq,eF,eG] [1,2,43,2,51,1,1,1,4],p [j7,dJ,dz,t,eD,K,e,dK,gH] [1,-1,2,6,5,2,14,1,2],p [j8,dJ,dz,t,eD,K,e,dK,gH] [1,-1,2,6,5,2,14,1,2],p [lc,eE,dc,t,K,e,b1,eF,eG] [-1,1,2,43,2,51,1,1,4],p [lg,eE,dc,t,K,e,b1,eF,eG] [-1,1,2,43,2,51,1,1,4],p [eE,dc,t,K,e,b1,lh,eF,eG] [1,2,43,2,51,1,1,1,4],p [q4,dJ,dz,t,eD,K,e,dK,fv] [1,-1,2,6,5,2,14,1,2],p [q5,dJ,dz,t,eD,K,e,dK,fv] [1,-1,2,6,5,2,14,1,2],p [rj,dJ,dz,t,eD,K,e,dK,gm] [1,-1,2,6,5,2,14,1,2],p [rk,dJ,dz,t,eD,K,e,dK,gm] [1,-1,2,6,5,2,14,1,2],p [rm,dJ,dz,t,K,e,dK,gm,rn] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [qb,e0,dc,t,qc,K,e,qd,qe,br] [1,-2,2,2,2,2,8,4,2,4],p [rs,e0,dc,eV,K,e,fU,fD,rt,ru] [1,-6,2,6,2,14,6,12,6,16],p [gp,e0,dc,t,K,e,c,fD,rx,br] [1,-6,2,6,2,14,6,12,10,10],p [gp,e0,dc,eV,K,e,c,fD,ry,rz] [1,-6,2,6,2,14,6,12,6,16],p [gp,e0,dc,eV,K,e,fU,fD,gr,ba] [-1,-4,8,24,8,56,4,8,20,24]]
@[reducible] def c9:List FQ.C:=[p [fP,e0,dc,t,K,e,c,fQ,ja,br] [1,-6,2,6,2,14,6,12,10,10],p [fP,e0,dc,eV,K,e,c,fQ,jb,jc] [1,-6,2,6,2,14,6,12,6,16],p [jg,gJ,fR,fd,gK,jh,fS] [1,-6,-6,12,2,10,10],p [fP,e0,dc,eV,K,e,fQ,fU,fT,ba] [-1,-4,8,24,8,56,8,4,20,24],p [jj,fe,jk,gP,fV,jl] [1,-4,4,8,4,8],p [eX,dx,fZ,K,b1,fd,gS] [1,2,1,3,3,4,6],p [eX,dx,K,fd,gT,gU,eZ] [1,3,3,4,3,6,5],p [jw,gV,jx,gW,gX,K,q,gY,gZ,g1,jy,jz] [-139,316,584,92,292,292,80,80,8,236,8,32],p [h3,ff,h4,fg,g3,K,jG,jH,g1,jJ] [-1,4,4,1,3,3,2,1,4,1],p [eX,fZ,K,fd,jK,jL,jM,jN] [1,3,3,4,3,2,3,8],p [jP,fe,jQ,gP,fV,jR] [1,-4,4,8,4,8],p [jU,jV,dx,jW,K,g,jX,gS] [-1,1,3,1,3,5,6,9],p [h3,ff,h4,fg,h7,dL,g1,h8] [-3,12,8,4,6,6,12,14],p [lm,dx,fZ,K,g,g6,ln,lp] [1,38,1,39,1,8,4,1],p [lq,dx,K,lr,g6,ls,h8] [4,4,4,1,4,4,4],p [lu,dx,K,g6,lv,lw,br,lx,ly,lz] [1,195,195,28,40,12,40,20,3,24],p [gc,dJ,dz,K,e,dK,fv,eH,q7] [1,-6,2,2,8,6,12,6,10],p [gc,dJ,dz,t,K,e,dK,fv,q8] [1,-6,2,6,2,14,6,12,10],p [qf,fe,qg,qh,qj,qk] [1,-6,-6,12,2,10],p [hm,eX,dx,K,b1,qy,eZ] [-4,1,3,3,3,6,5],p [ff,hp,fg,dx,g3,K,hq,qF] [12,8,4,8,4,12,3,12],p [hm,eX,dx,K,gT,gU,eZ] [-4,1,3,3,3,6,5],p [ff,hp,fg,h7,hq,eH,dL,qN] [36,24,12,4,9,28,4,36],p [rM,rN,rP,h,rQ,q,rR,rS,rT,rU,rV] [-10,60,120,48,2,105,100,1,4,1,55]]
@[reducible] def c10:List FQ.C:=[p [rX,gV,rY,gW,gX,K,q,gY,gZ,rZ,t0,t1] [-139,316,584,92,292,292,16,80,8,32,236,8],p [ta,g5,tb,tc,td,dx,g3,te,tf,tg] [-10,-42,40,80,30,2,40,40,1,2]]
@[reducible] def c11:List FQ.C:=[p [f8,D,j,dM,d7,h,r,o,d,M,fJ,b1,c,l,b,N] [-346886196,257532878,607226175,505725932,16000,90170362,41464926,100,53705823,5737012,47869960,257516878,37152691,27853215,448586741,1],p [f8,D,j,dM,d7,h,r,d,M,b1,c,l,bv,d0,b,N] [-346886196,257532878,607226175,505725932,16000,90170362,41464926,53705823,5737012,257516878,37152691,27853215,100,47869960,448586741,1],p [O,bf,W,d7,h,o,c,l,tr,dV,f,dW,hJ,b,d5,N] [16445819820,2021082748,644469876,9159297720,14437469628,1200,445832292,334238580,574439520,1143657352,497579112,68844144,2864263935,5383040892,6143056748,12],p [O,bf,W,d7,h,c,l,bv,d0,dV,f,dW,hJ,b,d5,N] [16445819820,2021082748,644469876,9159297720,14437469628,445832292,334238580,1200,574439520,1143657352,497579112,68844144,2864263935,5383040892,6143056748,12],p [O,ts,bf,W,d7,h,o,c,l,dV,f,dW,tt,b,d5,N] [16445819820,574439520,2021082748,644469876,9159297720,14437469628,1200,445832292,334238580,1143657352,497579112,68844144,2289824415,5383040892,6143056748,12],p [f8,D,j,dM,d7,h,r,o,d,M,fJ,b1,c,l,b,U] [-672002308,569411153,1165543518,1014962703,32000,237232063,81436798,200,111009282,52219528,34980694,569379153,55497684,55869110,851218398,2],p [f8,D,j,dM,d7,h,r,d,M,b1,c,l,bx,ds,b,U] [-672002308,569411153,1165543518,1014962703,32000,237232063,81436798,111009282,52219528,569379153,55497684,55869110,200,34980694,851218398,2],p [O,bf,b0,d7,h,o,c,l,lj,dV,f,dW,h9,b,d5,U] [5499834748,821312968,222018564,3168811712,4835476568,400,110995368,111738220,69961388,309335484,162873596,104439056,725640365,1702436796,2021751552,4],p [O,bf,b0,d7,h,c,l,bx,ds,dV,f,dW,h9,b,d5,U] [5499834748,821312968,222018564,3168811712,4835476568,110995368,111738220,400,69961388,309335484,162873596,104439056,725640365,1702436796,2021751552,4],p [O,lk,bf,b0,d7,h,o,c,l,dV,f,dW,ll,b,d5,U] [5499834748,69961388,821312968,222018564,3168811712,4835476568,400,110995368,111738220,309335484,162873596,104439056,655678977,1702436796,2021751552,4],p [D,j,d7,h,r,o,d,M,fJ,q,g,c,l,b,d5,b6] [261694099,592564994,289250953,180491168,39592624,100,63321523,20029710,15739381,91076716,2207463425,91192342,27539021,537342529,118633570,1],p [D,j,d7,h,r,d,M,q,g,c,l,bw,bT,b,d5,b6] [261694099,592564994,289250953,180491168,39592624,63321523,20029710,91076716,2207463425,91192342,27539021,100,15739381,537342529,118633570,1],p [t,j,b9,o,e,q,g,c,hv,eb,f,gg,fl,b,i,b6] [18046652608,15143747808,759858276,1200,27831929992,1094896176,31382199792,1094308104,240356520,188872572,4513067112,2325214409,110156084,6448110348,6681701640,12],p [t,bf,b9,d7,o,g,c,l,r0,dV,f,dW,hw,b,d5,b6] [2067355764,4958057804,759858276,7704261216,1200,16238451984,1094308104,330468252,188872572,6738402332,475111488,240356520,2114937867,6448110348,1795980436,12],p [t,bf,b9,d7,g,c,l,bw,bT,dV,f,dW,hw,b,d5,b6] [2067355764,4958057804,759858276,7704261216,16238451984,1094308104,330468252,1200,188872572,6738402332,475111488,240356520,2114937867,6448110348,1795980436,12],p [r1,t,bf,b9,d7,o,g,c,l,dV,f,dW,r2,b,d5,b6] [188872572,2067355764,4958057804,759858276,7704261216,1200,16238451984,1094308104,330468252,6738402332,475111488,240356520,1926065295,6448110348,1795980436,12]]
@[reducible] def c12:List FQ.C:=[p [b5,dk,D,O,e4,j,W,o,e,q,g,c,bb,be,bP,b,N] [-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,200,3899937231,520346420,1288257667,74305382,95739920,11474024,20732463,897173482,2],p [b5,dk,D,O,e4,j,W,e,q,g,c,bv,be,d0,bP,b,N] [-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,3899937231,520346420,1288257667,74305382,200,11474024,95739920,20732463,897173482,2],p [b5,D,O,j,W,o,e,q,c,bb,be,bP,bF,dB,b,dm,N] [-497355618,659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,95739920,11474024,20732463,11657989,278532150,897173482,1522047240,2],p [b5,D,O,j,W,e,q,c,bv,be,d0,bP,bF,dB,b,dm,N] [-497355618,659612495,840637285,1078767930,107411646,858361923,309872825,74305382,200,11474024,95739920,20732463,11657989,278532150,897173482,1522047240,2],p [b5,D,O,W,h,r,o,b1,c,bb,be,bF,b,J,du,z,N] [-1882568871,1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,191479840,22948048,37137620,1794346964,4100097600,4657161900,317150056,4],p [b5,D,O,W,h,r,b1,c,bv,be,d0,bF,b,J,du,z,N] [-1882568871,1938970640,3040131144,214823292,298788760,165859704,824842040,148610764,400,22948048,191479840,37137620,1794346964,4100097600,4657161900,317150056,4],p [b5,O,d4,j,W,o,e,q,c,bb,be,f,dC,b,i,bn,N] [-1807932992,502266774,819016097,9904548806,429646584,800,4246962338,6334989571,297221528,382959680,45896096,3053099240,111412860,3588693928,2721379832,2752160794,8],p [b5,O,j,W,f2,o,e,q,g,c,bb,be,f,b,i,J,N] [-451983248,813606892,2885645250,107411646,27853215,200,2568796880,412421020,2350942922,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2],p [b5,t,j,W,dE,o,e,q,c,bb,be,f,b,i,J,bX,N] [-451983248,813606892,1771516650,107411646,27853215,200,897603980,835628450,74305382,95739920,11474024,763274810,897173482,680344958,278532150,133856870,2],p [b5,t,d4,j,W,bY,o,e,q,g,c,bb,be,f,b,i,N] [-451983248,813606892,417798225,2050048800,107411646,27853215,200,1454668280,551687095,701739580,74305382,95739920,11474024,763274810,897173482,680344958,2],p [b5,t,j,W,dS,o,e,q,c,bb,be,f,b,i,J,bX,N] [-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1856945000,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,82025640,4],p [b5,t,j,W,f6,o,e,q,g,c,bb,be,f,b,i,J,N] [-1807932992,3254427568,7828819000,429646584,9284405,800,5075920720,3877941280,578701120,297221528,382959680,45896096,3053099240,3588693928,2721379832,371376200,8],p [b5,t,j,W,e,q,g,c,bv,be,d0,f,dC,b,i,J,N] [-451983248,813606892,2885645250,107411646,2568796880,412421020,283941355,74305382,200,11474024,95739920,763274810,27853215,897173482,680344958,278532150,2],p [b5,D,j,W,ed,o,q,c,bb,be,f,bJ,b,i,bn,da,N] [-9039664960,1175716090,36309915320,2148232920,289526929,4000,39616979990,1486107640,1914798400,229480480,14089780110,267537371,17943469640,12431183070,10921390420,1519734685,40],p [b5,D,j,W,ee,o,q,c,bb,be,f,bJ,b,i,bn,da,N] [-9039664960,9861523960,24728838160,2148232920,289526929,4000,36721710700,1486107640,1914798400,229480480,5403972240,267537371,17943469640,3745375200,10921390420,10205542555,40],p [b5,D,j,W,ef,o,q,c,bb,be,f,bJ,b,i,bn,da,N] [-18079329920,19723047920,49457676320,4296465840,289526929,8000,67652882820,2972215280,3829596800,458960960,10807944480,824601671,35886939280,7490750400,16052242260,21858719755,80],p [b5,D,j,W,eg,o,q,c,bb,be,f,bJ,b,i,bn,da,N] [-58757822240,69890444320,154946909460,13963513980,289526929,26000,230005311680,9659699660,12446189600,1491623120,29335280980,1883756376,116632552660,18554400220,68093768440,64164574640,260],p [b5,D,j,W,eh,o,q,c,bb,be,f,bJ,b,i,bn,da,N] [-126555309440,138061335440,346203734240,30075260880,289526929,56000,502522872640,20805506960,26807177600,3212726720,75655611360,4324577052,251208574960,52435252800,141318388720,145772865060,560],p [b5,t,j,W,f2,o,e,q,g,c,bb,be,f,b,i,J,N] [-451983248,813606892,2885645250,107411646,27853215,200,2568796880,412421020,1537336030,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2],p [b5,t,j,W,dE,f7,o,q,c,bb,be,f,b,i,J,da,N] [-2259916240,3170430480,7062375290,537058230,94385876,44880199,1000,5745030580,371526910,478699600,57370120,3816374050,4485867410,3401724790,2290264730,2464492310,10],p [b5,t,j,W,bY,o,e,q,c,bb,be,f,bJ,b,i,da,N] [-903966496,1070149484,3543033300,214823292,27853215,400,1238143660,2496034940,148610764,191479840,22948048,1526549620,27853215,1794346964,1360689916,406979815,4],p [b5,t,j,W,dS,o,e,q,c,bb,be,f,b,i,J,da,N] [-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1938970640,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,82025640,4],p [b5,D,j,W,h,r,o,e,b1,c,bb,be,bJ,b,hH,z,N] [-451983248,1526549620,657388050,107411646,579053858,82929852,200,908839128,1526549620,74305382,95739920,11474024,27853215,897173482,835596450,417766225,2],p [b5,D,O,j,W,r,e,b1,c,bv,be,d0,bJ,b,J,z,N] [-451983248,1526549620,256542592,657388050,107411646,82929852,1165381720,1526549620,74305382,200,11474024,95739920,27853215,897173482,835596450,161223633,2]]
@[reducible] def c13:List FQ.C:=[p [b5,O,t,d4,j,W,o,e,q,c,bb,be,f,dG,b,i,N] [-451983248,551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,95739920,11474024,763274810,27853215,897173482,680344958,2],p [b5,O,t,d4,j,W,e,q,c,bv,be,d0,f,dG,b,i,N] [-451983248,551655095,261951797,417798225,2050048800,107411646,1454668280,551687095,74305382,200,11474024,95739920,763274810,27853215,897173482,680344958,2],p [b5,j,W,ed,o,e,q,g,c,bb,be,f,bC,b,i,bn,N] [-18079329920,83321325480,4296465840,846591229,8000,11349377900,81585392160,17349774985,2972215280,3829596800,458960960,30530992400,267537371,35886939280,27213798320,29868901970,80],p [b5,O,j,W,dE,o,e,q,g,c,bb,be,f,b,i,J,N] [-451983248,813606892,1771516650,107411646,27853215,200,897603980,969485320,679750022,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2],p [b5,O,j,W,bY,o,e,q,g,c,bb,be,f,bC,b,i,N] [-4971815728,8114079362,21714940350,1181528106,222825720,2200,13494561730,10664338520,11237434267,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,22],p [b5,O,j,W,dS,o,e,q,g,c,bb,be,f,b,i,J,N] [-903966496,1627213784,3543033300,214823292,9284405,400,1795207960,1938970640,1545188144,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,4],p [b5,O,j,W,f6,o,e,q,g,c,bb,be,f,b,i,J,N] [-1807932992,3254427568,7828819000,429646584,9284405,800,5075920720,3877941280,3833128688,297221528,382959680,45896096,3053099240,3588693928,2721379832,371376200,8],p [b5,D,j,W,ee,gv,o,q,c,bb,be,f,b,i,bn,bX,N] [-9039664960,9861523960,24728838160,2148232920,289526929,267537371,4000,33204602420,1486107640,1914798400,229480480,5403972240,17943469640,3745375200,10921390420,3517108280,40],p [b5,O,t,j,W,dE,o,e,q,c,bb,be,f,b,i,J,N] [-451983248,133856870,679750022,1771516650,107411646,27853215,200,897603980,969485320,74305382,95739920,11474024,763274810,897173482,680344958,278532150,2],p [b5,t,j,W,bY,o,e,q,g,c,bb,be,f,bC,b,i,N] [-4971815728,8114079362,21714940350,1181528106,222825720,2200,13494561730,10664338520,3123354905,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,22],p [b5,O,t,j,W,dS,o,e,q,c,bb,be,f,b,i,J,N] [-903966496,82025640,1545188144,3543033300,214823292,9284405,400,1795207960,1938970640,148610764,191479840,22948048,1526549620,1794346964,1360689916,371376200,4],p [b5,t,j,W,ef,o,e,q,c,bb,be,f,bC,b,i,dm,N] [-4971815728,8114079362,18591585445,1181528106,222825720,2200,7247851920,10664338520,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,3123354905,22],p [b5,D,j,W,eg,o,q,c,bb,be,f,bC,b,i,bn,bX,N] [-112995812000,140200874080,292178652420,26852911500,846591229,50000,397172836080,18576345500,23934980000,2868506000,50617828420,1883756376,224293370500,29885365420,184564159240,74125938320,500],p [b5,t,j,W,bY,o,e,q,c,bb,be,f,bC,b,i,dm,N] [-4971815728,8114079362,18591585445,1181528106,222825720,2200,7247851920,10664338520,817359202,1053139120,126214264,8396022910,83559645,9868908302,7483794538,3123354905,22],p [b5,D,j,W,eh,o,q,c,bb,be,f,bC,b,i,bn,bX,N] [-235031288960,256399622960,642949792160,55854055920,846591229,104000,841696777660,38638798640,49784758400,5966492480,140503278240,4324577052,466530210640,97379755200,379829813320,165695592420,1040],p [b5,D,O,W,h,r,b1,c,bv,be,d0,bF,bC,b,J,z,N] [-873517126,1938970640,3040131144,214823292,1695937330,165859704,824842040,148610764,400,22948048,191479840,6089874,46571619,1794346964,3634381410,239530691,4],p [b5,j,W,ed,o,e,q,g,c,bb,be,f,bB,b,i,bn,N] [-13559497440,59815620400,3222349380,568059079,6000,4498972860,66539791540,7327162105,2229161460,2872197600,344220720,22898244300,267537371,26915204460,20410348740,24408206760,60],p [b5,O,j,W,bY,o,e,q,g,c,bb,be,f,bB,b,i,N] [-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,2278656139,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4],p [b5,D,j,W,ee,o,q,c,bb,be,f,bB,b,i,bn,bX,N] [-13559497440,14792285940,37093257240,3222349380,568059079,6000,51144590485,2229161460,2872197600,344220720,8105958360,267537371,26915204460,5618062800,24408206760,11964096695,60],p [b5,t,j,W,bY,o,e,q,g,c,bb,be,f,bB,b,i,N] [-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,651442355,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4],p [b5,t,j,W,ef,o,e,q,g,c,bb,be,f,bB,b,i,N] [-903966496,1627213784,4100097600,214823292,38994501,400,2909336560,1938970640,651442355,148610764,191479840,22948048,1526549620,16711929,1794346964,1360689916,4],p [b5,D,j,W,eg,o,q,c,bb,be,f,bB,b,i,bn,bX,N] [-85876817120,105045659200,223562780940,20408212740,568059079,38000,319181914080,14118022580,18190584800,2180064560,39976554700,1883756376,170462961580,24219882820,154585309480,69145256480,380],p [b5,D,j,W,eh,o,q,c,bb,be,f,bB,b,i,bn,bX,N] [-180793299200,197230479200,494576763200,42964658400,568059079,80000,685714933660,29722152800,38295968000,4589609600,108079444800,4324577052,358869392800,74907504000,325442756800,155734228740,800],p [b5,D,O,j,W,h,r,b1,c,bv,be,d0,bB,b,J,z,N] [-451983248,969485320,1319418072,100323750,107411646,505811180,82929852,412421020,74305382,200,11474024,95739920,27853215,897173482,1949725050,212476753,2]]
@[reducible] def c14:List FQ.C:=[p [dT,dk,D,t,e4,j,W,o,e,q,g,c,bQ,ej,bP,b,N] [-450723662,34973967,451658072,560845549,138636282,2878087734,107411646,200,3899937231,520346420,727412118,74305382,95739920,11474024,20732463,897173482,2],p [dT,D,O,j,W,o,e,q,c,bQ,ej,bP,bF,dB,b,dm,N] [-497355618,659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,95739920,11474024,20732463,11657989,278532150,897173482,1522047240,2],p [dT,D,O,W,h,r,o,b1,c,bQ,ej,bF,b,J,du,z,N] [-1882568871,1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,191479840,22948048,37137620,1794346964,4100097600,4657161900,317150056,4],p [dT,t,j,W,o,e,q,g,c,bQ,ej,f,dC,b,i,J,N] [-451983248,813606892,2885645250,107411646,200,2568796880,412421020,283941355,74305382,95739920,11474024,763274810,27853215,897173482,680344958,278532150,2],p [dT,D,O,j,W,r,o,e,b1,c,bQ,ej,bJ,b,J,z,N] [-451983248,1526549620,256542592,657388050,107411646,82929852,200,1165381720,1526549620,74305382,95739920,11474024,27853215,897173482,835596450,161223633,2],p [dT,O,t,d4,j,W,o,e,q,c,bQ,ej,f,dG,b,i,N] [-451983248,551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,95739920,11474024,763274810,27853215,897173482,680344958,2],p [dT,D,O,W,h,r,o,b1,c,bQ,ej,bF,bC,b,J,z,N] [-873517126,1938970640,3040131144,214823292,1695937330,165859704,400,824842040,148610764,191479840,22948048,6089874,46571619,1794346964,3634381410,239530691,4],p [dT,D,O,j,W,h,r,o,b1,c,bQ,ej,bB,b,J,z,N] [-451983248,969485320,1319418072,100323750,107411646,505811180,82929852,200,412421020,74305382,95739920,11474024,27853215,897173482,1949725050,212476753,2],p [dk,D,O,j,W,o,ek,e,q,c,el,bQ,dU,bP,b,dm,N] [34973967,659612495,560845549,1381875644,107411646,200,138636282,1184785615,312391997,74305382,11474024,95739920,450723662,20732463,897173482,1496212090,2],p [D,O,j,W,o,e,q,c,el,bQ,dU,bP,bF,dB,b,dm,N] [659612495,840637285,1078767930,107411646,200,858361923,309872825,74305382,11474024,95739920,497355618,20732463,11657989,278532150,897173482,1522047240,2],p [D,O,W,h,r,o,b1,c,el,bQ,dU,bF,b,J,du,z,N] [1938970640,3040131144,214823292,298788760,165859704,400,824842040,148610764,22948048,191479840,1882568871,37137620,1794346964,4100097600,4657161900,317150056,4],p [t,j,W,o,e,q,g,c,el,bQ,f,dU,dC,b,i,J,N] [813606892,2885645250,107411646,200,2568796880,412421020,283941355,74305382,11474024,95739920,763274810,451983248,27853215,897173482,680344958,278532150,2],p [D,O,j,W,r,o,e,b1,c,el,bQ,dU,bJ,b,J,z,N] [1526549620,256542592,657388050,107411646,82929852,200,1165381720,1526549620,74305382,11474024,95739920,451983248,27853215,897173482,835596450,161223633,2],p [O,t,d4,j,W,o,e,q,c,el,bQ,f,dU,dG,b,i,N] [551655095,261951797,417798225,2050048800,107411646,200,1454668280,551687095,74305382,11474024,95739920,763274810,451983248,27853215,897173482,680344958,2],p [D,O,W,h,r,o,b1,c,el,bQ,dU,bF,bC,b,J,z,N] [1938970640,3040131144,214823292,1695937330,165859704,400,824842040,148610764,22948048,191479840,873517126,6089874,46571619,1794346964,3634381410,239530691,4],p [D,O,j,W,h,r,o,b1,c,el,bQ,dU,bB,b,J,z,N] [969485320,1319418072,100323750,107411646,505811180,82929852,200,412421020,74305382,11474024,95739920,451983248,27853215,897173482,1949725050,212476753,2],p [fH,x,y,bh,gw,h,d,g,l,bv,bD,f,bG,d6,b,br,F] [11474024,404817450,1839766412,107411646,5464445,1505041380,200,901213558,55706430,2829699204,95739920,82929852,1931367070,74305382,492356032,1360689916,2],p [b5,x,y,bh,h,d,g,l,bv,dj,bD,f,bG,d6,b,br,F] [28957627,404817450,1839766412,107411646,1505041380,200,901213558,55706430,2829699204,11474024,95739920,82929852,1931367070,74305382,492356032,1360689916,2],p [b5,bu,x,y,bh,h,d,g,l,dj,bD,dX,f,bG,b,br,F] [28957627,-74305382,404817450,1839766412,107411646,1505041380,200,901213558,55706430,11474024,95739920,2829699204,82929852,1931367070,492356032,1360689916,2],p [b5,eT,x,y,bh,h,d,g,l,dj,bD,d2,f,bG,b,br,F] [86872881,-8414792230,1214452350,5519299236,322234938,4515124140,600,2703640674,167119290,34422072,287219760,74305382,248789556,5794101210,1477068096,4082069748,6],p [b5,x,y,bh,h,d,g,l,dj,bD,f,fK,fL,bG,b,br,F] [28957627,404817450,1839766412,107411646,1505041380,200,901213558,55706430,11474024,95739920,82929852,2755393822,74305382,1931367070,492356032,1360689916,2],p [x,y,K,d,M,g,l,bv,bD,hQ,f,gx,d6,b,dq,br,F] [404817450,1839766412,3436408450,200,107411646,901213558,55706430,898332134,95739920,5464445,82929852,11474024,74305382,3928764482,1931367070,1360689916,2],p [bq,x,y,h,r,d,b1,g,c,l,dZ,bk,j3,gB,fa,b,F] [553670159,173451098,919883206,723563063,41464926,100,1168092260,450606779,37152691,27853215,965683535,28957627,53705823,47869960,5737012,275135643,1],p [eW,bq,x,y,bh,K,r,d,e,c,l,em,bQ,gL,fT,ba,F] [-3264842047,4429361272,15141960020,32212078380,429646584,11553266092,331719408,800,78943773612,297221528,222825720,382959680,45896096,21248158500,40568070660,6106198480,8]]
@[reducible] def c15:List FQ.C:=[p [eW,bq,gM,y,bh,h,r,d,e,c,l,em,bQ,gL,b,ba,F] [260323979,2214680636,2428904700,8535059180,214823292,13347613056,165859704,400,1616986756,148610764,111412860,191479840,22948048,3053099240,1794346964,3053099240,4],p [ep,bq,x,y,bh,K,d,e,c,l,d0,dv,fW,gQ,js,ba,F] [-3264842047,4429361272,15141960020,32212078380,429646584,11553266092,800,78943773612,297221528,222825720,45896096,382959680,21248158500,331719408,40568070660,5442759664,8],p [ep,bq,jt,y,bh,h,d,g,c,l,d0,dv,fW,gQ,b,ba,F] [260323979,2214680636,2428904700,6918072424,214823292,11730626300,400,1616986756,148610764,111412860,22948048,191479840,3053099240,165859704,1794346964,2721379832,4],p [b7,D,O,t,b0,o,e,c,b2,bg,f,fl,b,i,J,du,U] [-5549822239,2802141936,13697362308,2812994396,666055692,1200,1295184524,332986104,209884164,313317168,2621504952,111738220,5107310388,4814601444,13697554308,13697554308,12],p [b7,O,d4,j,b0,o,e,q,c,b2,bg,f,dC,b,i,bn,U] [-1789416508,496686850,711087863,9944291546,444037128,800,4270868174,6236122613,221990736,139922776,208878112,3168811712,111738220,3404873592,2843064520,2539557926,8],p [b7,O,j,b0,f2,o,e,q,g,c,b2,bg,f,b,i,J,U] [-447354127,759061194,2841616818,111009282,27934555,200,2413694388,467023656,2247488388,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2],p [b7,t,j,b0,dE,o,e,q,c,b2,bg,f,b,i,J,bX,U] [-447354127,759061194,1724234618,111009282,27934555,200,737621088,838068650,55497684,34980694,52219528,792202928,851218398,710766130,279345550,187646106,2],p [b7,t,d4,j,b0,bY,o,e,q,g,c,b2,bg,f,b,i,U] [-447354127,759061194,419018325,2003580168,111009282,27934555,200,1296312188,606696431,650390544,55497684,34980694,52219528,792202928,851218398,710766130,2],p [b7,t,j,b0,dS,o,e,q,c,b2,bg,f,b,i,J,bX,U] [-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,5587103000,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,567185536,12],p [b7,t,j,b0,f6,o,e,q,g,c,b2,bg,f,b,i,J,U] [-5368249524,9108734328,22925579816,1332111384,27934555,2400,13320981856,12308577072,1100393328,665972208,419768328,626634336,9506435136,10214620776,8529193560,1117382200,24],p [b7,D,j,b0,ed,o,q,g,c,b2,bg,f,bJ,b,i,bn,U] [-4473541270,121857800,18821855300,1110092820,159416639,2000,19729602640,15015865,554976840,349806940,522195280,7800171480,119928911,8512183980,6985803500,5192033720,20],p [b7,D,j,b0,ee,o,q,c,b2,bg,f,bJ,b,i,bn,da,U] [-4473541270,4904356970,12445189740,1110092820,159416639,2000,18135436250,554976840,349806940,522195280,3017672310,119928911,8512183980,2203304330,5192033720,4767483305,20],p [b7,D,j,b0,ef,o,q,c,b2,bg,f,bJ,b,i,bn,da,U] [-8947082540,9808713940,24890379480,2220185640,159416639,4000,33082539720,1109953680,699613880,1044390560,6035344620,399274461,17024367960,4406608660,7195734660,10332049805,40],p [b7,D,j,b0,eg,o,q,c,b2,bg,f,bJ,b,i,bn,da,U] [-29078018255,35066653085,77705400530,7215603330,159416639,13000,113097836455,3607349460,2273745110,3394269320,16426537235,859246241,55329195870,11133145365,32154052790,29793016690,130],p [b7,D,j,b0,eh,o,q,c,b2,bg,f,bJ,b,i,bn,da,U] [-62629577780,68660997580,174232656360,15541299480,159416639,28000,247519441940,7769675760,4897297160,7310733920,42247412340,1997838032,119170575720,30846260620,66311806520,68338932660,280],p [b7,t,j,b0,f2,o,e,q,g,c,b2,bg,f,b,i,J,U] [-447354127,759061194,2841616818,111009282,27934555,200,2413694388,467023656,1488427194,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2],p [b7,t,j,b0,dE,f7,o,q,c,b2,bg,f,b,i,J,da,U] [-11183853175,15288424410,35729654570,2775232050,513958603,184405272,5000,29330974340,1387442100,874517350,1305488200,19805073200,21280459950,17769153250,10671744190,12067363530,50],p [b7,t,j,b0,bY,o,e,q,c,b2,bg,f,bJ,b,i,da,U] [-894708254,959431288,3448469236,222018564,27934555,400,916551076,2610120612,110995368,69961388,104439056,1584405856,27934555,1702436796,1421532260,514964987,4],p [b7,t,j,b0,dS,o,e,q,c,b2,bg,f,b,i,J,da,U] [-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,6154288536,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,567185536,12],p [b7,D,j,b0,h,r,o,e,b1,c,b2,bg,bJ,b,hH,z,U] [-447354127,1584405856,606852418,111009282,637666556,81436798,200,912607206,1584405856,55497684,34980694,52219528,27934555,851218398,838036650,418986325,2],p [b7,O,t,d4,j,b0,o,e,q,c,b2,bg,f,dG,b,i,U] [-447354127,606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,34980694,52219528,792202928,27934555,851218398,710766130,2],p [b7,j,b0,ed,o,e,q,g,c,b2,bg,f,bC,b,i,bn,U] [-8947082540,42440867040,2220185640,438762189,4000,6708303460,39702920880,9980273565,1109953680,699613880,1044390560,15844058560,119928911,17024367960,14215322600,13981934770,40],p [b7,O,j,b0,dE,o,e,q,g,c,b2,bg,f,b,i,J,U] [-447354127,759061194,1724234618,111009282,27934555,200,737621088,1025714756,571415088,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2],p [b7,O,j,b0,bY,o,e,q,g,c,b2,bg,f,bC,b,i,U] [-447354127,682876044,1927395018,111009282,20316040,200,1067756738,1025714756,914248263,55497684,34980694,52219528,792202928,7618515,851218398,710766130,2]]
@[reducible] def c16:List FQ.C:=[p [b7,O,j,b0,dS,o,e,q,g,c,b2,bg,f,b,i,J,U] [-2684124762,4554367164,10345407708,666055692,27934555,1200,4425726528,6154288536,3987181628,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,12],p [b7,O,j,b0,f6,o,e,q,g,c,b2,bg,f,b,i,J,U] [-5368249524,9108734328,22925579816,1332111384,27934555,2400,13320981856,12308577072,10209127656,665972208,419768328,626634336,9506435136,10214620776,8529193560,1117382200,24],p [b7,D,j,b0,ee,gv,o,q,c,b2,bg,f,b,i,bn,bX,U] [-4473541270,4904356970,12445189740,1110092820,159416639,119928911,2000,16366175720,554976840,349806940,522195280,3017672310,8512183980,2203304330,5192033720,1769260530,20],p [b7,O,t,j,b0,dE,o,e,q,c,b2,bg,f,b,i,J,U] [-447354127,187646106,571415088,1724234618,111009282,27934555,200,737621088,1025714756,55497684,34980694,52219528,792202928,851218398,710766130,279345550,2],p [b7,t,j,b0,bY,o,e,q,g,c,b2,bg,f,bC,b,i,U] [-447354127,682876044,1927395018,111009282,20316040,200,1067756738,1025714756,231372219,55497684,34980694,52219528,792202928,7618515,851218398,710766130,2],p [b7,O,t,j,b0,dS,o,e,q,c,b2,bg,f,b,i,J,U] [-2684124762,567185536,3987181628,10345407708,666055692,27934555,1200,4425726528,6154288536,332986104,209884164,313317168,4753217568,5107310388,4264596780,1117382200,12],p [b7,t,j,b0,ef,o,e,q,c,b2,bg,f,bC,b,i,dm,U] [-447354127,682876044,1696022799,111009282,20316040,200,605012300,1025714756,55497684,34980694,52219528,792202928,7618515,851218398,710766130,231372219,2],p [b7,D,j,b0,eg,o,q,c,b2,bg,f,bC,b,i,bn,bX,U] [-55919265875,70079705905,146789627970,13876160250,438762189,25000,195893343405,6937210500,4372586750,6527441000,28945660095,859246241,106402299750,18766060345,86290186840,34821668870,250],p [b7,t,j,b0,bY,o,e,q,c,b2,bg,f,bC,b,i,dm,U] [-447354127,682876044,1696022799,111009282,20316040,200,605012300,1025714756,55497684,34980694,52219528,792202928,7618515,851218398,710766130,231372219,2],p [b7,D,j,b0,eh,o,q,c,b2,bg,f,bC,b,i,bn,bX,U] [-116312073020,127513281220,323574933240,28862413320,438762189,52000,415531378560,14429397840,9094980440,13577077280,78459480060,1997838032,221316783480,57285912580,177377530120,78396237020,520],p [b7,j,b0,ed,o,e,q,g,c,b2,bg,f,bB,b,i,bn,U] [-6710311905,30631361170,1665139230,299089414,3000,3232293930,32175768880,4936715815,832465260,524710410,783292920,11883043920,119928911,12768275970,10661491950,11385917910,30],p [b7,O,j,b0,bY,o,e,q,g,c,b2,bg,f,bB,b,i,U] [-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,2064670491,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4],p [b7,D,j,b0,ee,r,o,e,q,b1,c,b2,bg,bB,b,bn,U] [-6710311905,13008649025,18667784610,1665139230,299089414,1221551970,3000,11304227140,25148908135,2251210210,832465260,524710410,783292920,119928911,12768275970,11385917910,30],p [b7,t,j,b0,bY,o,e,q,g,c,b2,bg,f,bB,b,i,U] [-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,546548103,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4],p [b7,t,j,b0,ef,o,e,q,g,c,b2,bg,f,bB,b,i,U] [-894708254,1518122388,4007160336,222018564,39108377,400,2592624376,2051429512,546548103,110995368,69961388,104439056,1584405856,16760733,1702436796,1421532260,4],p [b7,D,j,b0,eg,o,q,c,b2,bg,f,bB,b,i,bn,bX,U] [-42498642065,52573179495,112247514250,10545881790,299089414,19000,156784006405,5272279980,3323165930,4960855160,22686098665,859246241,80865747810,14949602855,72110813430,32307342780,190],p [b7,D,j,b0,eh,o,q,c,b2,bg,f,bB,b,i,bn,bX,U] [-44735412700,49043569700,124451897400,11100928200,149544707,20000,168656352280,5549768400,3498069400,5221952800,30176723100,998919016,85121839800,22033043300,75906119400,36683792420,200],p [b7,D,O,t,b0,e,c,bx,bg,ds,f,fl,b,i,J,du,U] [-5549822239,2802141936,13697362308,2812994396,666055692,1295184524,332986104,1200,313317168,209884164,2621504952,111738220,5107310388,4814601444,13697554308,13697554308,12],p [b7,t,j,b0,e,q,g,c,bx,bg,ds,f,dC,b,i,J,U] [-447354127,759061194,2841616818,111009282,2413694388,467023656,231372219,55497684,200,52219528,34980694,792202928,27934555,851218398,710766130,279345550,2],p [b7,D,O,j,b0,r,e,b1,c,bx,bg,ds,bJ,b,J,z,U] [-447354127,1584405856,200370094,606852418,111009282,81436798,1112977300,1584405856,55497684,200,52219528,34980694,27934555,851218398,838036650,218616231,2],p [b7,O,t,d4,j,b0,e,q,c,bx,bg,ds,f,dG,b,i,U] [-447354127,606664431,152396763,419018325,2003580168,111009282,1296312188,606696431,55497684,200,52219528,34980694,792202928,27934555,851218398,710766130,2],p [b7,D,O,b0,h,b1,c,bx,bg,ds,fl,bC,b,i,J,z,U] [-21516823380,46180439980,81134587140,5550464100,36387260472,11098468032,2774884200,10000,2610976400,1749034700,170176594,1141462859,42560919900,12398356,91317028720,4473527285,100],p [b7,D,O,j,b0,h,r,b1,c,bx,bg,ds,bB,b,J,z,U] [-447354127,1025714756,1322157194,48161318,111009282,563096000,81436798,467023656,55497684,200,52219528,34980694,27934555,851218398,1955418850,214211331,2],p [b7,dk,D,e4,j,b0,o,e,q,g,c,b2,bg,bP,ld,b,U] [-17873310419,581797446,11384821667,6332522266,112122116250,3441287742,6200,145779208498,12401670805,44592021589,1720428204,1084401514,1618805368,1150144964,2076039118,26387770338,62]]
@[reducible] def c17:List FQ.C:=[p [b7,dk,D,t,j,b0,o,ek,e,q,b1,c,b2,bg,lf,b,U] [-279746797,55869110,858075426,1150144964,1835972838,111009282,200,55869110,3068332150,502853990,294618592,55497684,34980694,52219528,81436798,851218398,2],p [b7,dk,D,t,e4,j,b0,e,q,g,c,bx,bg,ds,bP,b,U] [-885240786,71019821,968896137,1038019559,274611816,5626428828,222018564,7563462621,1101468311,1370102033,110995368,400,104439056,69961388,40718399,1702436796,4],p [dN,dk,D,O,j,b0,o,e,q,c,bN,e5,bP,dB,b,dm,U] [-885240786,71019821,1380813861,1038019559,2806389512,222018564,400,2472607621,1238774219,110995368,69961388,104439056,40718399,274611816,1702436796,2270815684,4],p [dN,D,O,j,b0,o,e,q,c,bN,e5,bP,bF,dB,b,dm,U] [-2939801642,4142441583,4818534381,6572653190,666055692,1200,5429267875,2011846953,332986104,209884164,313317168,122155197,71019821,1676073300,5107310388,8658962398,12],p [dN,D,O,b0,h,r,o,b1,c,bN,e5,bF,b,J,du,z,U] [-5549822239,6154288536,8510878980,666055692,604365216,488620788,1200,2802141936,332986104,209884164,313317168,111738220,5107310388,12021481008,13697554308,1275645628,12],p [dN,t,j,b0,o,e,q,g,c,bN,e5,f,dC,b,i,J,U] [-447354127,759061194,2841616818,111009282,200,2413694388,467023656,231372219,55497684,34980694,52219528,792202928,27934555,851218398,710766130,279345550,2],p [dN,D,O,j,b0,r,o,e,b1,c,bN,e5,bJ,b,J,z,U] [-447354127,1584405856,200370094,606852418,111009282,81436798,200,1112977300,1584405856,55497684,34980694,52219528,27934555,851218398,838036650,218616231,2],p [dN,O,t,d4,j,b0,o,e,q,c,bN,e5,f,dG,b,i,U] [-447354127,606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,34980694,52219528,792202928,27934555,851218398,710766130,2],p [dN,D,O,b0,h,r,o,b1,c,bN,e5,bF,bC,b,J,z,U] [-21516823380,51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,1749034700,2610976400,170176594,1141462859,42560919900,88764379810,8727942135,100],p [dN,D,O,j,b0,h,r,o,b1,c,bN,e5,bB,b,J,z,U] [-447354127,1025714756,1322157194,48161318,111009282,563096000,81436798,200,467023656,55497684,34980694,52219528,27934555,851218398,1955418850,214211331,2],p [dk,D,O,j,b0,o,e,q,c,e6,bN,dP,bP,dB,b,dm,U] [71019821,1380813861,1038019559,2806389512,222018564,400,2472607621,1238774219,110995368,104439056,69961388,885240786,40718399,274611816,1702436796,2270815684,4],p [D,O,j,b0,o,e,q,c,e6,bN,dP,bP,bF,dB,b,dm,U] [4142441583,4818534381,6572653190,666055692,1200,5429267875,2011846953,332986104,313317168,209884164,2939801642,122155197,71019821,1676073300,5107310388,8658962398,12],p [D,O,b0,h,r,o,b1,c,e6,bN,dP,bF,b,J,du,z,U] [6154288536,8510878980,666055692,604365216,488620788,1200,2802141936,332986104,313317168,209884164,5549822239,111738220,5107310388,12021481008,13697554308,1275645628,12],p [t,j,b0,o,e,q,g,c,e6,bN,f,dP,dC,b,i,J,U] [759061194,2841616818,111009282,200,2413694388,467023656,231372219,55497684,52219528,34980694,792202928,447354127,27934555,851218398,710766130,279345550,2],p [D,O,j,b0,r,o,e,b1,c,e6,bN,dP,bJ,b,J,z,U] [1584405856,200370094,606852418,111009282,81436798,200,1112977300,1584405856,55497684,52219528,34980694,447354127,27934555,851218398,838036650,218616231,2],p [O,t,d4,j,b0,o,e,q,c,e6,bN,f,dP,dG,b,i,U] [606664431,152396763,419018325,2003580168,111009282,200,1296312188,606696431,55497684,52219528,34980694,792202928,447354127,27934555,851218398,710766130,2],p [D,O,b0,h,r,o,b1,c,e6,bN,dP,bF,bC,b,J,z,U] [51285737800,70923991500,5550464100,39280262570,4071839900,10000,23351182800,2774884200,2610976400,1749034700,21516823380,170176594,1141462859,42560919900,88764379810,8727942135,100],p [D,O,j,b0,h,r,o,b1,c,e6,bN,dP,bB,b,J,z,U] [1025714756,1322157194,48161318,111009282,563096000,81436798,200,467023656,55497684,52219528,34980694,447354127,27934555,851218398,1955418850,214211331,2],p [dt,dA,eK,t,b3,d,bx,f,lA,e7,bG,bS,fm,b,i,z,B] [313317168,209884164,111738220,20819456052,666055692,1200,2207874548,5423646888,149119247,13697554308,4309099348,332986104,1506957412,5107310388,7616743380,18006401656,12],p [dt,dA,eK,t,b3,d,bx,g7,f,bG,bS,fm,b,i,z,lB,B] [156658584,104942082,55869110,10409728026,333027846,600,14801491582,1637634665,2711823444,9003326828,166493052,753478706,2553655194,3808371690,9003200828,6848777154,6],p [lC,dt,dA,t,b3,d,bx,g7,f,e7,bG,bS,fm,b,i,z,B] [111738220,104439056,69961388,6939818684,222018564,400,16751769716,136523951,1584405856,2331087036,9444272216,110995368,6275460504,1702436796,1421532260,11775275252,4],p [dt,x,y,bf,b3,gw,r,d,l,bx,bH,f,bG,bS,b,z,B] [26109764,194257253,166089545,791836114,55504641,65204954,40534992,100,27934555,1438726683,17490347,183407,986460181,27748842,231351946,1541043232,1],p [b7,x,t,bf,b3,r,d,l,bx,dl,bH,f,bG,bS,b,z,B] [13124338,194257253,166089545,791836114,55504641,40534992,100,27934555,1438726683,26109764,17490347,183407,986460181,27748842,231351946,1374953687,1],p [b7,bu,x,t,bf,b3,r,d,l,dl,bH,e8,f,bG,b,z,B] [13124338,-27748842,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,1438726683,183407,986460181,231351946,1374953687,1]]
@[reducible] def c18:List FQ.C:=[p [b7,eL,x,t,bf,b3,r,d,l,dl,bH,d2,f,bG,b,z,B] [13124338,-1429477069,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,9249614,183407,986460181,231351946,1374953687,1],p [b7,x,y,bf,b3,r,d,l,dl,bH,f,fp,fq,bG,b,z,B] [13124338,194257253,166089545,791836114,55504641,40534992,100,27934555,26109764,17490347,183407,1410977841,27748842,986460181,231351946,1541043232,1],p [fr,x,bf,h,r,d,M,b1,l,bH,lK,ha,bS,b,dq,z,B] [452266502,194257253,957925659,820370636,40718399,100,55504641,165722731,27934555,17490347,65204954,26109764,27748842,231351946,534193679,922687185,1],p [bz,ga,dM,h,r,d,c,l,eN,ev,dQ,b,bl,d5,bX,hd,B] [561942521,-335996154,792181928,416682214,40718399,100,27748842,27934555,55504641,17490347,26109764,425609199,1734954671,21000,582771759,582750759,1],p [bz,lX,x,r,d,e,c,l,bk,eN,ev,dQ,eH,b,ba,z,B] [1123885042,2959380543,336017154,81436798,200,2029989406,55497684,55869110,1038957533,111009282,34980694,52219528,1371136623,515201244,1584405856,2749907374,2],p [bz,ga,gb,x,r,d,c,l,eN,ev,dQ,b,bl,ba,z,bX,B] [561942521,52497352,820370636,194257253,40718399,100,27748842,27934555,55504641,17490347,26109764,231351946,957925659,792202928,388493506,986460181,1],p [bz,eP,x,h,r,d,c,l,lZ,bk,eN,ev,dQ,b,ba,z,B] [561942521,957925659,168008577,794121960,40718399,100,27748842,27934555,986460181,26248676,55504641,17490347,26109764,257600622,792202928,388493506,1],p [eQ,bz,gb,hj,qa,t,b3,r,d,c,l,ea,bN,b,ba,z,B] [246754605,2247770084,11775359252,3168811712,2331087036,6939818684,222018564,162873596,400,110995368,111738220,69961388,104439056,1702436796,3168811712,5499814748,4],p [eQ,bz,hk,x,b3,h,d,c,l,en,ea,bN,b,bl,ba,z,B] [13124338,561942521,986460181,194257253,55504641,820370636,100,27748842,27934555,40718399,17490347,26109764,231351946,957925659,792202928,1374953687,1],p [b8,dD,D,j,b9,o,ek,e,q,g,c,l,bm,bj,bP,b,b6] [-37371576801,1403856996,46701457888,241321406880,10891301956,17200,9916271156,282180601544,24061201584,530690281028,15685082824,3034228780,2707173532,3445110120,1702482832,92422914988,172],p [b8,dD,x,t,b9,o,e,g,c,l,bm,bj,f,i,J,du,b6] [-5113006706,1179364297,1074685058,47519131174,126643046,200,48400835034,3885772961,182384684,55078042,31478762,40059420,642021768,562836520,11171349221,12350713518,2],p [b8,d4,j,b9,o,e,q,g,c,bm,bj,f,dC,b,i,bn,b6] [-958664943,767935060,4613606656,253286092,400,1291579728,3770331412,10301814194,364769368,62957524,80118840,1284043536,55078042,2149370116,1125673040,2086650540,4],p [b8,t,j,b9,f2,o,e,q,g,c,bm,bj,f,b,i,J,b6] [-958664943,2086650540,6149476776,253286092,55078042,400,6449970508,364965392,14316196204,364769368,62957524,80118840,1284043536,2149370116,1125673040,550780420,4],p [b8,t,j,b9,dE,f7,o,q,g,c,bm,bj,f,b,i,J,b6] [-23966623575,36439823560,67205997520,6332152300,590629053,786321997,10000,52389595740,243834962220,9119234200,1573938100,2002971000,32101088400,53734252900,28141826000,29495950440,100],p [b8,t,d4,j,b9,bY,o,e,q,g,c,bm,bj,f,b,i,b6] [-958664943,2086650540,826170630,4497135516,253286092,55078042,400,4246848828,640355602,12663854944,364769368,62957524,80118840,1284043536,2149370116,1125673040,4],p [b8,t,j,b9,dS,o,e,q,g,c,bm,bj,f,b,i,J,b6] [-2875994829,6259951620,11839065288,759858276,27539021,1200,9435863964,4399578696,33585321472,1094308104,188872572,240356520,3852130608,6448110348,3377019120,1101560840,12],p [b8,t,j,b9,f6,o,e,q,g,c,bm,bj,f,b,i,J,b6] [-5751989658,12519903240,25881252256,1519716552,27539021,2400,23277971288,8799157392,69373764624,2188616208,377745144,480713040,7704261216,12896220696,6754038240,1101560840,24],p [b8,dD,D,j,b9,r,o,q,b1,g,c,bm,bj,bJ,b,bn,b6] [-42557095669,667251560,63966508388,82966055608,10891301956,6809931328,17200,185893577828,17505272680,392192739690,15685082824,2707173532,3445110120,2368355806,92422914988,70383422620,172],p [b8,t,j,b9,dE,o,e,q,g,c,bm,bj,f,b,i,J,b6] [-958664943,2086650540,3946355096,253286092,55078042,400,3145287988,1466526232,11011513684,364769368,62957524,80118840,1284043536,2149370116,1125673040,550780420,4],p [b8,t,j,b9,bY,o,e,q,g,c,bm,bj,f,bJ,b,i,b6] [-958664943,1535870120,3946355096,253286092,27539021,400,2594507568,2017306652,10873818579,364769368,62957524,80118840,1284043536,27539021,2149370116,1125673040,4],p [b8,t,d4,j,b9,o,e,q,g,c,bm,bj,f,dG,b,i,b6] [-958664943,2086650540,826170630,4497135516,253286092,400,4246848828,640355602,10185343054,364769368,62957524,80118840,1284043536,55078042,2149370116,1125673040,4],p [b8,dD,j,b9,o,q,g,c,bm,bj,f,bC,b,i,bn,bl,b6] [-46963339029,2870373240,14669283528,10891301956,17200,430516063976,262132580902,15685082824,2707173532,3445110120,55213872048,2368355806,92422914988,48403940720,186598091240,264526560936,172],p [b8,t,j,b9,f7,o,q,g,c,bm,bj,f,b,i,J,bl,b6] [-958664943,985089700,1743233416,253286092,55078042,400,2568087072,8808392004,364769368,62957524,80118840,1284043536,2149370116,1125673040,1652341260,2362516212,4],p [b8,t,j,b9,bY,o,e,q,g,c,bm,bj,f,bC,b,i,b6] [-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,165234126,23643071276,12382403440,44]]
@[reducible] def c19:List FQ.C:=[p [b8,t,j,b9,ef,o,e,q,g,c,bm,bj,f,bC,b,i,b6] [-10545314373,21300814680,47816149416,2786147012,440624336,4400,41758313328,16131788552,130214527454,4012463048,692532764,881307240,14124478896,165234126,23643071276,12382403440,44],p [b8,dD,j,b9,o,q,g,c,bm,bj,f,bB,b,i,bn,bl,b6] [-44760217349,1768812400,48817669568,10891301956,17200,387555191216,295179406102,15685082824,2707173532,3445110120,55213872048,2368355806,92422914988,48403940720,164016094020,196229788856,172],p [b8,t,j,b9,bY,o,e,q,g,c,bm,bj,f,bB,b,i,b6] [-4793324715,10433252700,22485677580,1266430460,192773147,2000,21234244140,7332631160,59601506885,1823846840,314787620,400594200,6420217680,82617063,10746850580,5628365200,20],p [b8,t,j,b9,ef,o,e,q,g,c,bm,bj,f,bB,b,i,b6] [-4793324715,10433252700,22485677580,1266430460,192773147,2000,21234244140,7332631160,59601506885,1823846840,314787620,400594200,6420217680,82617063,10746850580,5628365200,20],p [b8,dk,D,e4,j,b9,o,e,q,g,c,l,bm,bj,bP,b,b6] [-37371576801,1403856996,31827051154,9916271156,241321406880,10891301956,17200,262348059232,38935608318,515815874294,15685082824,1630371784,2707173532,3445110120,1702482832,92422914988,172],p [b8,D,t,e4,j,b9,o,e,q,g,c,bm,bj,bP,bF,b,b6] [-3117066889,779729358,6584638392,1652341260,19894862688,759858276,1200,29083945512,315166818,37859750690,1094308104,188872572,240356520,118777872,70563460,6448110348,12],p [b8,D,t,bf,b9,r,o,b1,g,c,bm,bj,bF,b,J,du,b6] [-6111151361,4399578696,9564634140,2138426700,759858276,475111488,1200,3233322876,21188811100,1094308104,188872572,240356520,110156084,6448110348,13491406548,15143747808,12],p [b8,D,t,j,b9,f7,r,o,q,g,c,bm,bj,f,b,J,b6] [-958664943,1181258106,985089700,1743233416,253286092,55078042,55585066,400,1386828966,9989650110,364769368,62957524,80118840,102785430,2149370116,1652341260,4],p [b8,D,j,b9,h,r,o,q,b1,g,c,bm,bj,bJ,b,bn,b6] [-958664943,1673802956,1743233416,253286092,667251560,158370496,400,4198966636,779518840,9105243910,364769368,62957524,80118840,55078042,2149370116,1652341260,4],p [b8,j,b9,ed,o,e,q,g,c,bm,bj,f,bC,b,i,bn,b6] [-1917329886,7691343192,506572184,71759331,800,279354276,9076532944,22296928163,729538736,125915048,160237680,2568087072,38396753,4298740232,2251346080,3789333550,8],p [b8,j,b9,ee,gv,o,q,g,c,bm,bj,f,b,i,bn,bl,b6] [-958664943,2410484976,253286092,16681289,38396753,400,4871892252,9475643564,364769368,62957524,80118840,1284043536,2149370116,1125673040,1318715480,2013102792,4],p [b8,j,b9,eg,o,q,g,c,bm,bj,f,bC,b,i,bn,bl,b6] [-23966623575,57391751160,6332152300,143518662,10000,130678901240,223995112150,9119234200,1573938100,2002971000,32101088400,515839078,53734252900,28141826000,47007872720,56068316280,100],p [b8,j,b9,eh,o,q,g,c,bm,bj,f,bC,b,i,bn,bl,b6] [-24925288518,62672609376,6585438392,71759331,10400,135217167712,234964177904,9484003568,1636895624,2083089840,33385131936,570917120,55883623016,29267499040,48543742840,52340672592,104],p [b8,ht,eP,b9,h,r,o,g,c,hu,bm,bj,bF,bC,b,ba,b6] [-23583383355,99808598060,170851818600,6332152300,57962683080,3959262400,10000,142013568340,9119234200,236280351920,1573938100,2002971000,76648044,1261978984,53734252900,64202176800,100],p [b8,j,b9,ed,o,q,g,c,bm,bj,f,bB,b,i,bn,bl,b6] [-2875994829,10769079728,759858276,88440620,1200,15150669536,31813530242,1094308104,188872572,240356520,3852130608,76793506,6448110348,3377019120,6259951620,732871176,12],p [b8,j,b9,ee,o,q,g,c,bm,bj,f,bB,b,i,bn,bl,b6] [-2875994829,7231454928,759858276,88440620,1200,16919481936,26507093042,1094308104,188872572,240356520,3852130608,76793506,6448110348,3377019120,6259951620,6039308376,12],p [b8,j,b9,eg,o,q,g,c,bm,bj,f,bB,b,i,bn,bl,b6] [-18214633917,44030402144,4812435748,88440620,7600,107156718928,167141250766,6930617992,1196192956,1522257960,24396827184,515839078,40838032204,21387787760,39646360260,41786577848,76],p [b8,j,b9,eh,o,q,g,c,bm,bj,f,bB,b,i,bn,bl,b6] [-1917329886,4820969952,506572184,4422031,800,11279654624,17700875568,729538736,125915048,160237680,2568087072,57091712,4298740232,2251346080,4173301080,4026205584,8],p [b8,ht,eP,b9,h,r,o,g,c,hu,bm,bj,bB,b,ba,hd,b6] [-958664943,3855462940,6834072744,253286092,2410484976,158370496,400,5688207538,364769368,9819124688,62957524,80118840,55078042,2149370116,2568087072,641672576,4],p [b8,dD,D,j,b9,ek,e,q,g,c,l,bw,bj,bT,bP,b,b6] [-37371576801,1403856996,46701457888,241321406880,10891301956,9916271156,282180601544,24061201584,530690281028,15685082824,3034228780,17200,3445110120,2707173532,1702482832,92422914988,172],p [b8,dD,x,t,b9,e,g,c,l,bw,bj,bT,f,i,J,du,b6] [-5113006706,1179364297,1074685058,47519131174,126643046,48400835034,3885772961,182384684,55078042,200,40059420,31478762,642021768,562836520,11171349221,12350713518,2],p [b8,t,j,b9,e,q,g,c,bw,bj,bT,f,dC,b,i,J,b6] [-958664943,2086650540,6149476776,253286092,6449970508,364965392,11837684314,364769368,400,80118840,62957524,1284043536,55078042,2149370116,1125673040,550780420,4],p [b8,D,t,j,b9,r,q,g,c,bw,bj,bT,f,bJ,b,J,b6] [-958664943,1181258106,985089700,1743233416,253286092,55585066,1386828966,8612699060,364769368,400,80118840,62957524,102785430,55078042,2149370116,1652341260,4],p [b8,t,d4,j,b9,e,q,g,c,bw,bj,bT,f,dG,b,i,b6] [-958664943,2086650540,826170630,4497135516,253286092,4246848828,640355602,10185343054,364769368,400,80118840,62957524,1284043536,55078042,2149370116,1125673040,4]]
@[reducible] def c20:List FQ.C:=[p [b8,dD,D,t,j,b9,r,b1,g,c,bw,bj,bT,bC,b,J,b6] [-33003539921,1642463344,42177386504,116595434168,5453023944,7851868852,4909485376,4744073776,225607307470,11307850408,12400,2483684040,1951683244,1707419302,66630473596,134951080816,124],p [b8,dD,D,t,j,b9,r,b1,g,c,bw,bj,bT,bB,b,J,b6] [-30249637821,265512294,44931288604,75837683088,23077997384,7851868852,4909485376,10251877976,244609231960,11307850408,12400,2483684040,1951683244,1707419302,66630473596,119253838846,124],p [b8,dk,D,e4,j,b9,e,q,g,c,l,bw,bj,bT,bP,b,b6] [-37371576801,1403856996,31827051154,9916271156,241321406880,10891301956,262348059232,38935608318,515815874294,15685082824,1630371784,17200,3445110120,2707173532,1702482832,92422914988,172],p [b8,D,qZ,t,j,b9,ek,e,g,c,bw,bj,bT,bF,dB,b,b6] [-22510634641,33481396752,237555744,103090780296,122168628864,6838724484,3057405756,229870867440,307544969732,9848772936,10800,2163208680,1699853148,912219508,11813665584,58032993132,108],p [b8,D,t,bf,b9,r,b1,g,c,bw,bj,bT,bF,b,J,du,b6] [-6111151361,4399578696,9564634140,2138426700,759858276,475111488,3233322876,21188811100,1094308104,1200,240356520,188872572,110156084,6448110348,13491406548,15143747808,12],p [b8,D,t,j,b9,r,b1,g,c,bw,bj,bT,bF,bC,b,J,b6] [-314314771895,505951550040,677696892360,334077552120,87383701740,54637821120,125913060240,2794248386050,125845431960,138000,27640999800,21720345780,3284926688,14074534458,741532690020,1076688856320,1380],p [b8,D,t,j,b9,r,b1,g,c,bw,bj,bT,bF,bB,b,J,b6] [-14232467315,21997893480,32184799080,13165252560,3799291380,2375557440,5474480880,120412505695,5471540520,6000,1201782600,944362860,29501366,781918581,32240551740,54291780180,60],p [fy,dD,t,j,b9,o,e,g,c,l,eb,gf,f,dB,b,i,b6] [-2975971595,1284043536,53334903564,15685229616,253286092,400,77871290052,22382090480,364769368,110156084,62957524,80118840,1284043536,1284043536,2149370116,1125673040,4],p [fy,t,j,b9,o,ek,e,q,g,c,eb,gf,f,bF,b,i,b6] [-2325214409,11216975400,15143747808,759858276,1200,1652341260,21002252784,1094896176,31932980212,1094308104,188872572,240356520,3852130608,110156084,6448110348,3377019120,12],p [fy,dk,D,t,j,b9,o,ek,e,q,g,c,eb,gf,bP,b,b6] [-944937683,70563460,1086080416,1630371784,6067113216,253286092,400,268526580,9102686304,407900336,12834537540,364769368,62957524,80118840,39592624,2149370116,4],p [dk,D,t,j,b9,o,ek,e,q,g,c,hv,eb,gg,bP,b,b6] [70563460,1086080416,1630371784,6067113216,253286092,400,268526580,9102686304,407900336,12834537540,364769368,80118840,62957524,944937683,39592624,2149370116,4],p [fz,x,y,bt,gw,h,d,g,l,bw,bL,f,bG,d8,b,br,V] [80118840,948264752,3041013736,253286092,174108667,2351895148,400,2371823592,110156084,5285537956,62957524,158370496,3516351824,364769368,1201105364,2251346080,4],p [b8,x,y,bt,h,d,g,l,bw,dp,bL,f,bG,d8,b,br,V] [66247853,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,5285537956,80118840,62957524,158370496,3516351824,364769368,1201105364,2251346080,4],p [b8,bu,x,y,bt,h,d,g,l,dp,bL,eR,f,bG,b,br,V] [66247853,-364769368,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,80118840,62957524,5285537956,158370496,3516351824,1201105364,2251346080,4],p [b8,f3,x,y,bt,h,d,g,l,dp,bL,d2,f,bG,b,br,V] [198743559,-15491844500,2844794256,9123041208,759858276,7055685444,1200,7115470776,330468252,240356520,188872572,364769368,475111488,10549055472,3603316092,6754038240,12],p [b8,x,y,bt,h,d,g,l,dp,bL,f,hy,gh,bG,b,br,V] [66247853,948264752,3041013736,253286092,2351895148,400,2371823592,110156084,80118840,62957524,158370496,4920768588,364769368,3516351824,1201105364,2251346080,4],p [x,y,h,d,M,g,l,bw,bL,r5,f,hz,d8,b,dq,br,V] [948264752,3041013736,5868246972,400,253286092,2371823592,110156084,1769186132,62957524,174108667,158370496,80118840,364769368,1201105364,3516351824,2251346080,4],p [bA,x,y,h,r,d,b1,g,c,l,dZ,bk,rd,hC,fB,b,V] [1055967530,407884523,1520506868,1109699721,79185248,200,2232308288,1185911796,182384684,55078042,1758175912,66247853,126643046,31478762,40059420,666800535,2],p [gn,bA,x,y,bt,h,r,d,g,c,l,f5,eb,rr,b,ba,V] [66247853,2111935060,948264752,3041013736,253286092,5868246972,158370496,400,5888175416,364769368,110156084,62957524,80118840,3516351824,1201105364,2568087072,4],p [gn,bA,rv,x,bf,bt,h,d,g,c,l,es,en,f5,eb,b,V] [66247853,2111935060,3516351824,948264752,3041013736,253286092,2827233236,400,5412837328,364769368,110156084,472926664,158370496,62957524,80118840,1201105364,4],p [eS,bA,y,bt,h,r,d,g,c,l,bT,dF,gq,b,ba,rE,V] [-407884523,2111935060,6834072744,253286092,11557835484,158370496,400,3991645912,364769368,110156084,80118840,62957524,5412881328,2149370116,2568087072,2844794256,4],p [eS,bA,x,y,bt,K,r,d,e,c,l,bT,dF,gq,gr,ba,V] [-388360779,527983765,1856757157,3851988257,63321523,1319414628,39592624,100,9570498699,91192342,27539021,20029710,15739381,2498778925,4859072907,642021768,1],p [eS,bA,hE,rF,x,y,bt,h,r,d,c,l,bT,dF,b,ba,V] [945335809,2111935060,4702263620,2923395926,355308854,5412837328,253286092,9425982360,158370496,400,364769368,110156084,80118840,62957524,1794061262,2568087072,4]]
@[reducible] def c21:List FQ.C:=[p [bc,fH,hK,t,y,A,bf,bh,h,r,d,l,bv,bG,d6,b,d5,F] [5,22948048,191479840,811918009,5481959945,5,624194465,214823292,5624427695,165859704,400,111412855,4040128568,3053099220,148610764,1794346964,2428904760,4],p [fH,hK,bZ,x,A,bh,h,r,d,e,b1,g,l,bv,ez,d6,b,F] [5737012,47869960,579410121,395545432,579410121,53705823,412047605,41464926,100,432073743,974955553,1370489985,27853215,642302774,45966171,37152691,53041309,1],p [fH,bZ,x,A,bh,h,r,d,bd,e,g,l,bv,bD,ez,d6,b,F] [17211036,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,1926908322,143609880,281508393,111458073,159123927,3],p [b5,bZ,x,A,bh,h,r,d,bd,e,g,l,bv,dj,bD,d6,b,F] [333141501,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,1926908322,17211036,143609880,111458073,159123927,3],p [b5,bu,bZ,x,A,bh,h,r,d,bd,e,g,l,dj,bD,dX,b,F] [333141501,-111458073,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,1926908322,159123927,3],p [b5,eT,bZ,x,A,bh,h,r,d,bd,e,g,l,dj,bD,d2,b,F] [333141501,-1889755631,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,37152691,159123927,3],p [b5,bZ,x,A,bh,h,r,d,bd,e,g,l,dj,bD,fK,fL,b,F] [333141501,1738230363,1186636296,763274810,161117469,1236142815,124394778,300,974955553,321265676,4111469955,83559645,17211036,143609880,1815450249,111458073,159123927,3],p [bc,hT,y,A,bf,bh,K,d,bD,f,dU,gx,d6,b,dq,br,dH,F] [27853215,135344482,1533687682,27853215,167977209,53705823,1873376486,100,47869960,41464926,159643015,5737012,37152691,2321963227,516517468,428808104,941464755,1],p [bc,y,A,bf,bh,K,d,bv,bR,bD,f,hU,d6,b,dq,br,dH,F] [27853215,1398343200,27853215,303321691,53705823,1738032004,100,135344482,5737012,47869960,41464926,142431979,37152691,2186618745,651861950,293463622,941464755,1],p [bc,y,A,bf,bh,h,d,bv,dj,bD,f,dY,d6,b,dq,br,dH,F] [27853215,1398343200,27853215,303321691,53705823,1738032004,100,135344482,5737012,47869960,41464926,142431979,37152691,448586741,651861950,293463622,941464755,1],p [x,y,h,d,M,g,c,l,bv,em,gy,f,bk,db,b,hW,br,F] [346902196,1839766412,1447126126,200,107411646,901213558,74305382,55706430,2755393822,95739920,11474024,82929852,57915254,965683535,550271286,965683535,1360689916,2],p [x,y,h,d,g,c,l,bv,dv,f9,gz,f,bk,db,b,hZ,br,F] [346902196,1839766412,1447126126,200,901213558,74305382,55706430,2755393822,95739920,107411646,11474024,82929852,57915254,965683535,550271286,965683535,1360689916,2],p [bq,x,y,h,d,g,c,l,dv,f9,f,bk,fa,db,b,gA,br,F] [1107340318,346902196,1839766412,1447126126,200,901213558,74305382,55706430,95739920,107411646,82929852,57915254,11474024,965683535,550271286,965683535,1360689916,2],p [dT,w,x,y,A,fN,bE,K,r,d,M,e,c,l,bv,bD,j9,F] [2501861901,-5312039625,2258940385,12008429915,1526549620,9177894495,3785490005,7138399949,248789556,600,322234938,27335592459,222916146,167119290,7302058296,287219760,34422072,6],p [eW,w,jd,bE,bh,h,K,r,d,c,l,bv,em,bQ,jf,bl,ba,F] [260323979,-1214452350,8535059180,1214452350,214823292,1749091440,634557736,165859704,400,148610764,111412860,214224064,191479840,22948048,6696412290,2060263024,3053099240,4],p [eW,w,gN,x,bh,K,d,e,c,l,en,bv,e1,em,bQ,fT,br,F] [366673849,-2627699760,5481959940,2202300280,214823292,407953316,400,1891128696,148610764,111412860,165859704,3040718884,2627699760,191479840,22948048,1550296380,3053099240,4],p [eW,bq,w,gM,jm,bh,h,d,g,c,l,em,bQ,bp,b,bl,br,F] [831634903,5258659792,414649260,9418951260,5276899960,429646584,13605740648,800,11378569140,297221528,139895868,382959680,45896096,82929852,3588693928,13836144848,5276899960,8],p [jn,w,x,A,bE,h,K,r,d,M,e,g,c,l,bv,dw,bb,F] [333141501,-1738230363,211680743,763274810,974955553,420311189,815831626,124394778,300,161117469,321265676,5086425508,111458073,83559645,1815450249,143609880,17211036,3],p [ep,w,x,y,A,bh,K,r,d,e,b1,c,l,bv,d0,dv,jp,F] [3612333571,-20284035330,9999884710,3572050770,20284035330,859293168,2822496854,663438816,1600,36183335244,48639709030,594443056,445651440,31709348116,91792192,765919360,18355788990,16],p [ep,bq,w,y,bh,h,r,d,g,c,l,d0,dv,fW,b,fX,ba,F] [-86725549,1768122509,607226175,1729518106,53705823,2932656575,41464926,100,1618699039,37152691,27853215,5737012,47869960,1977727160,448586741,607226175,763274810,1],p [ep,w,x,y,bh,h,r,d,g,c,l,fY,bv,d0,dv,b,ba,F] [111047167,-579410121,395545432,147336378,53705823,559383983,41464926,100,1223153607,37152691,27853215,579410121,605150083,5737012,47869960,53041309,763274810,1],p [ep,w,bc,x,t,bh,K,r,d,e,c,bv,d0,dv,gR,ba,z,F] [1021942171,-3008463465,27853215,2328748300,125335995,53705823,1880161559,41464926,100,4674494409,37152691,5463256771,5737012,47869960,3036316680,763274810,4674290160,1],p [ep,w,x,bf,bh,h,d,g,c,l,en,bv,e1,d0,dv,b,br,F] [111047167,-579410121,395545432,147336378,53705823,412047605,100,1370489985,37152691,27853215,41464926,605150083,579410121,5737012,47869960,53041309,615938432,1],p [bU,bq,w,b4,bc,g0,A,d,M,c,bV,bR,bp,ju,eY,b,bl,F] [-103371381243,569502516989,648114482259,226113642142,1734542517,737300532982,67992684174,32100,17239569183,11926013811,15366257160,1841580852,7206339498,15515116746,703807167334,143996343861,487182627852,321]]
@[reducible] def c22:List FQ.C:=[p [bU,bq,w,b4,bc,g0,t,d,M,c,bV,bR,bp,eY,b,bl,ba,F] [-450723662,3210913850,2878087734,913150484,34973967,5042043792,422209267,200,107411646,74305382,95739920,11474024,20732463,3792766736,897173482,3036826945,1319224990,2],p [bU,bq,w,bc,er,y,d,M,e,c,bV,bR,bp,b,jA,ba,h0,F] [142631473691,534679657414,154944786430,66189849470,1950926477780,711363720340,40600,21804564138,9179369304,15083992546,19435203760,2329226872,17750987392,182126216846,54169189612,132379698940,72632431572,406],p [bU,bq,w,bc,y,d,M,e,c,bV,bR,dd,d3,bp,b,g2,ba,F] [-30357563857,114215070944,1109090256,279791736,110384772380,1600,859293168,82712482684,594443056,765919360,91792192,35778758420,25784541972,165859704,7177387856,107007098244,10553799920,16],p [bU,bq,w,bc,er,y,d,M,e,c,bV,bR,dd,bp,b,ba,h0,F] [49308224207,228799532840,43529986068,30261209748,634279747548,502713801452,25600,13748690688,59957166316,9511088896,12254709760,1468675072,108338379224,2653755264,114838205696,168860798720,25784541972,256],p [bU,bq,w,jB,y,d,M,e,c,bV,bR,dd,d3,bp,b,g2,ba,F] [-36163242379,131562158576,829298520,279791736,124094567444,1600,859293168,96422277748,594443056,765919360,91792192,40815009668,30261209748,165859704,7177387856,132468146220,10553799920,16],p [bU,bq,w,bc,h5,y,d,M,e,c,bV,bR,d3,bp,b,g2,br,F] [-23174621773,99765089576,1663635384,419687604,35778758420,76130262520,2400,1288939752,34621827976,891664584,1148879040,137688288,20787433748,248789556,10766081784,71063751316,15830699880,24],p [bU,bq,w,bc,h5,er,bf,h,d,M,c,es,bV,bR,bp,jS,b,F] [234139201,1384612882,138636282,34973967,4128893308,2739451452,3459036212,2317242185,200,107411646,74305382,2139811222,95739920,11474024,20732463,2879616252,897173482,2],p [bU,bq,w,bc,er,bf,h,d,M,g,c,es,bV,bR,jT,bp,b,F] [234139201,1384612882,138636282,34973967,2739451452,3459036212,2317242185,200,107411646,4128893308,74305382,2139811222,95739920,11474024,1249277056,20732463,897173482,2],p [bU,bq,w,g0,t,d,M,c,bV,bR,f,et,d1,eY,b,i,bs,F] [-3163882736,22760364086,7504490930,39396744830,5695248244,1400,751881522,520137674,670179440,80318168,5342923670,5554765880,194972505,30296391550,6280214374,4762414706,3240809840,14],p [bU,bq,w,y,h,d,M,g,c,bV,bR,dd,f,d1,b,i,fX,F] [-451983248,5764502218,2328580950,3459036212,4695478120,200,107411646,4351526678,74305382,95739920,11474024,5069582920,763274810,27853215,897173482,680344958,2050048800,2],p [bU,bq,w,y,dr,d,M,c,bV,bR,dd,f,jY,b,i,bl,jZ,F] [-38746016678,238820735908,102246593025,65555352010,68877560385,6200,3329761026,2303466842,2967937520,355694744,49462533325,23661519110,3336903264,27812377942,21090693698,41674770562,4946907198,62],p [bU,bq,w,l1,y,dr,h,d,M,c,fY,bV,bR,dd,f,b,i,F] [-346902196,3835091958,810205661,111412860,6918072424,1618699039,11730626300,400,214823292,148610764,808493378,191479840,22948048,3054811523,1526549620,1794346964,1360689916,4],p [bU,bq,w,y,dr,h,d,M,c,bV,bR,dd,f,et,l2,b,i,F] [-903966496,7428906836,2607113100,7043786963,2175763339,9768099857,400,214823292,148610764,191479840,22948048,3989019440,1526549620,988414061,55706430,1794346964,1360689916,4],p [bU,w,er,h,d,M,c,e2,bv,bV,bR,f,gR,dy,b,i,bl,F] [1635814836,-2072859510,11967058320,11130256304,600,322234938,222916146,802009330,823698066,287219760,34422072,2289824430,1237263060,83559645,2691520446,2041034874,14087573926,6],p [bU,bq,w,b4,y,d,M,e,g,c,bV,bR,f,de,df,b,i,F] [-1095773097,5805427607,8289485205,3108638320,7471252098,300,161117469,2282697780,4545469957,111458073,143609880,17211036,1144912215,1454227980,83559645,1345760223,1020517437,3],p [bq,w,b4,bc,y,A,bh,d,bd,c,bD,e3,dY,bp,eY,b,bs,F] [75683713350,221007833621,114837135151,2937813228,170614597948,36938299720,9022578264,16800,98210719800,6241652088,8042153280,963818016,37860787608,1741526892,186110302371,75362572488,20751536035,168],p [bq,w,b4,bc,y,bh,h,d,g,c,bD,e3,dd,dY,bp,b,ba,F] [3210913850,2878087734,913150484,34973967,3459036212,107411646,3036826945,200,1583007580,74305382,95739920,11474024,1249277056,450723662,20732463,897173482,1319224990,2],p [bq,w,bc,y,bh,d,e,c,bD,e3,dd,d3,dY,bp,b,l5,br,F] [114215070944,1109090256,279791736,110384772380,859293168,1600,82712482684,594443056,765919360,91792192,35778758420,25784541972,30357563857,165859704,7177387856,107007098244,10553799920,16],p [l6,bq,w,bc,l7,bf,bh,h,d,g,c,es,e1,bD,e3,bp,b,F] [390298833,135335826,-486002246,34973967,3364089980,3459036212,107411646,2317242185,200,2879616252,74305382,2139811222,624638528,95739920,11474024,20732463,897173482,2],p [bq,w,y,bh,d,bd,e,c,bD,e3,f,dY,d1,eY,b,i,bs,F] [2481999638,133659501,2050618583,214823292,400,423404799,13226555755,148610764,191479840,22948048,1526549620,903966496,55706430,3431341357,1794346964,1360689916,4523502399,4],p [bq,w,y,bh,dr,h,d,g,c,bD,e3,dd,f,dY,d1,b,i,F] [3714453418,1303556550,3459036212,107411646,1025024400,4695478120,200,251429078,74305382,95739920,11474024,1994509720,763274810,451983248,27853215,897173482,680344958,2],p [bq,b4,y,bh,h,d,c,e2,bD,e3,f,d3,dY,dy,b,i,bs,F] [14308681628,557064300,7045356499,644469876,7643224801,1200,445832292,2739754827,574439520,68844144,4579648860,2473224230,2711899488,167119290,5383040892,4082069748,4947750350,12],p [bq,w,b4,y,bh,d,e,g,c,bD,e3,f,dY,de,df,b,i,F] [5805427607,8289485205,3108638320,7471252098,161117469,300,2282697780,4545469957,111458073,143609880,17211036,1144912215,1095773097,1454227980,83559645,1345760223,1020517437,3],p [bq,w,b4,bc,y,A,bh,h,d,g,c,dj,bD,fj,bp,b,bs,F] [7134187438,7524882014,2809399386,104921901,4620358894,1319224990,322234938,2034506103,600,6827889248,222916146,34422072,287219760,1352170986,62197389,2691520446,1109381188,6]]
@[reducible] def c23:List FQ.C:=[p [bq,w,y,bh,dr,d,e,g,c,dj,bD,f,fj,d1,b,i,bs,F] [7154340814,1916159930,279693716,322234938,1080563480,600,5858662840,6862682714,222916146,34422072,287219760,2289824430,1355949744,83559645,2691520446,2041034874,3989019440,6],p [bq,b4,y,bh,h,d,c,e2,dj,bD,f,d3,fj,dy,b,i,bs,F] [14308681628,557064300,7045356499,644469876,7643224801,1200,445832292,2739754827,68844144,574439520,4579648860,2473224230,2711899488,167119290,5383040892,4082069748,4947750350,12],p [bq,w,b4,y,bh,d,e,g,c,dj,bD,f,fj,de,df,b,i,F] [5805427607,8289485205,3108638320,7471252098,161117469,300,2282697780,4545469957,111458073,17211036,143609880,1144912215,1095773097,1454227980,83559645,1345760223,1020517437,3],p [eJ,w,bu,x,A,bE,bh,h,K,r,d,e,g,l,dw,bb,l8,F] [-1926908322,-1738230363,-111458073,211680743,763274810,974955553,161117469,420311189,815831626,124394778,300,321265676,5086425508,83559645,143609880,17211036,333141501,3],p [l9,eJ,w,bu,x,A,bE,h,K,r,d,M,e,g,l,dw,bb,F] [333141501,-1926908322,-1738230363,-111458073,211680743,763274810,974955553,420311189,815831626,124394778,300,161117469,321265676,5086425508,83559645,143609880,17211036,3],p [eJ,w,bu,b4,bc,y,A,bh,h,d,g,dw,bb,fk,bp,b,bs,F] [6911271292,7524882014,-222916146,2809399386,104921901,4620358894,1319224990,322234938,2034506103,600,6827889248,287219760,34422072,1352170986,62197389,2691520446,1109381188,6],p [eJ,w,bu,y,bh,dr,d,e,g,dw,bb,fk,f,d1,b,i,bs,F] [6931424668,1916159930,-222916146,279693716,322234938,1080563480,600,5858662840,6862682714,287219760,34422072,1355949744,2289824430,83559645,2691520446,2041034874,3989019440,6],p [eJ,bu,b4,y,bh,h,d,e2,dw,bb,fk,f,d3,dy,b,i,bs,F] [13862849336,-445832292,557064300,7045356499,644469876,7643224801,1200,2739754827,574439520,68844144,2711899488,4579648860,2473224230,167119290,5383040892,4082069748,4947750350,12],p [eJ,w,bu,b4,y,bh,d,e,g,dw,bb,fk,f,de,df,b,i,F] [5693969534,8289485205,-111458073,3108638320,7471252098,161117469,300,2282697780,4545469957,143609880,17211036,1095773097,1144912215,1454227980,83559645,1345760223,1020517437,3],p [eT,w,x,A,bE,bh,h,K,r,d,e,g,l,dw,bb,d2,la,F] [-1889755631,-1738230363,211680743,763274810,974955553,161117469,420311189,815831626,124394778,300,321265676,5086425508,83559645,143609880,17211036,37152691,333141501,3],p [eT,w,b4,x,A,bE,h,r,d,M,g,l,dw,bb,d2,b,bs,F] [-226001918,-650695880,524505087,343045067,1526549620,697661521,2391969211,248789556,600,322234938,9445106518,167119290,287219760,34422072,74305382,953152337,1171933166,6],p [eT,w,b4,bc,y,A,bh,r,d,bd,g,dw,bb,lb,d2,b,bs,F] [15161374935,16486442395,7229611380,584917515,17839686716,5342923670,1127822283,870763446,2100,444385590,18755131864,1005269160,120477252,2991071559,260068837,9420321561,3284317460,21],p [w,b4,x,A,bE,bh,h,r,d,g,l,dw,bb,fK,fL,b,bs,F] [-650695880,524505087,343045067,1526549620,697661521,322234938,2391969211,248789556,600,9445106518,167119290,287219760,34422072,77391154,222916146,953152337,1171933166,6],p [bc,dt,dA,t,A,b3,d,bx,g7,f,e7,bG,bS,fm,b,i,z,B] [111738220,104439056,69961388,6828080464,111738220,222018564,400,6918806356,24785731,1416798526,3671945676,4527790536,110995368,1805931704,1702436796,1253924930,7194008232,4],p [bz,bc,dt,dA,eK,t,A,bf,b3,d,b1,c,lD,e7,b,i,z,B] [4495540168,149119247,208878112,139922776,24785731,6732152722,149119247,6998365399,444037128,800,810670944,221990736,4254002576,7938748896,3404873592,269110352,6596507673,8],p [bW,bu,bc,dt,dA,eK,t,A,bf,b3,d,f,e7,bG,b,i,z,B] [-4234455720,-221990736,149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,1721665816,7938748896,4254002576,3404873592,1990776168,10850510249,8],p [eL,bc,dt,dA,eK,t,A,bf,b3,d,d2,f,e7,bG,b,i,z,B] [-4160458808,149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,73996912,1721665816,7938748896,4254002576,3404873592,1990776168,10850510249,8],p [bc,dt,dA,eK,t,A,bf,b3,d,f,fp,fq,e7,bG,b,i,z,B] [149119247,208878112,139922776,24785731,10986155298,149119247,2744362823,444037128,800,1721665816,4012464984,221990736,7938748896,4254002576,3404873592,1990776168,10850510249,8],p [bc,dt,dA,lE,t,b3,d,bd,l,bx,e7,bG,bS,b,bl,d5,z,B] [821531569,939951504,629652492,81436798,41276426731,1998167076,3600,1228715559,102675613,27977913900,8019432604,23604443172,998958312,15321931164,21181941425,27704937428,48269617173,36],p [dt,dA,bZ,x,A,b3,h,r,d,bd,e,l,bx,ez,bS,b,z,B] [783292920,524710410,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,478521513,832465260,1021797294,41248610610,30],p [dt,bZ,x,A,b3,h,r,d,bd,e,l,bx,bH,ez,bS,b,z,B] [783292920,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,524710410,1003231923,832465260,1021797294,41248610610,30],p [b7,bZ,x,A,b3,h,r,d,bd,e,l,bx,dl,bH,bS,b,z,B] [3353110683,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,19486756146,783292920,524710410,832465260,1021797294,41248610610,30],p [b7,bu,bZ,x,A,b3,h,r,d,bd,e,l,dl,bH,e8,b,z,B] [3353110683,-832465260,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,19486756146,1021797294,41248610610,30],p [b7,eL,bZ,x,A,b3,h,r,d,bd,e,l,dl,bH,d2,b,z,B] [3353110683,-19209267726,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,277488420,1021797294,41248610610,30]]
@[reducible] def c24:List FQ.C:=[p [b7,bZ,x,A,b3,h,r,d,bd,e,l,dl,bH,fp,fq,b,z,B] [3353110683,17756283258,11746478676,7922029280,1665139230,12773596908,1221551970,3000,9834253978,2859303854,838036650,783292920,524710410,18654290886,832465260,1021797294,41248610610,30],p [bc,fr,y,A,bf,b3,K,r,d,bH,dP,ha,bS,b,dq,z,dH,B] [55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,34980694,436405381,52219528,55497684,3534287978,1068387358,4398737912,1835972838,2],p [bc,fr,t,A,bf,b3,h,r,d,e9,bH,lN,bS,b,dq,z,dH,B] [55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,52219528,34980694,279746797,55497684,851218398,1068387358,2401496206,1835972838,2],p [bc,fr,t,A,bf,b3,K,r,d,dl,bH,eM,bS,b,dq,z,dH,B] [55869110,292542058,1997241706,55869110,1416798526,111009282,2683069580,81436798,200,52219528,34980694,279746797,55497684,3534287978,1068387358,2401496206,1835972838,2],p [x,y,bf,h,d,M,c,l,bx,ea,hb,f,bk,db,b,lQ,z,B] [336017154,494319058,1421532260,109642616,200,111009282,55497684,55869110,2821955682,34980694,52219528,81436798,52497352,986460181,515201244,986460181,3244226432,2],p [x,y,bf,h,d,c,l,bx,eu,fs,hc,f,bk,db,b,lT,z,B] [336017154,494319058,1421532260,109642616,200,55497684,55869110,2821955682,34980694,111009282,52219528,81436798,52497352,986460181,515201244,986460181,3244226432,2],p [bz,x,y,bf,h,d,c,l,eu,fs,f,bk,dQ,db,b,g9,z,B] [1123885042,336017154,494319058,1421532260,109642616,200,55497684,55869110,34980694,111009282,81436798,52497352,52219528,986460181,515201244,986460181,3244226432,2],p [bz,ga,t,dM,d,c,l,es,e1,eN,ev,dQ,bp,b,bl,d5,z,B] [2247770084,1801386400,338610988,2354443732,400,110995368,71019821,4367006986,203591995,222018564,69961388,104439056,40718399,1702436796,6601207696,4774190976,2941779021,4],p [bz,eP,x,t,r,d,c,l,bk,eN,ev,dQ,db,b,g9,ba,z,B] [1123885042,1531174876,336017154,384676442,81436798,200,55497684,55869110,52497352,111009282,34980694,52219528,986460181,515201244,986460181,1584405856,2749907374,2],p [dN,w,x,A,fN,bE,K,d,M,e,c,l,bx,bH,q6,f,z,B] [760529915,-3641164430,309479122,1421532260,449538892,2219632170,2195088268,600,333027846,1128249402,166493052,167607330,3910673734,104942082,156658584,244310394,6030089952,6],p [eQ,bz,w,hk,b3,h,r,d,c,l,ea,bN,b,fX,bl,ba,z,B] [-168008577,3454972078,1165543518,3915492892,111009282,2417770284,81436798,200,55497684,55869110,34980694,52219528,851218398,1165543518,3469909342,1584405856,2749907374,2],p [eQ,w,x,b3,h,r,d,c,l,bx,fY,ea,bN,b,bl,ba,z,B] [1117703561,-5918761086,3915492892,555046410,4257865636,407183990,1000,277488420,279345550,6218096962,5918761086,174903470,261097640,340599098,1687575142,7922029280,13749536870,10],p [eQ,bz,hl,eP,w,ql,b3,h,r,d,c,l,ea,bN,b,ba,z,B] [-168008577,3454972078,1165543518,3469909342,1165543518,3915492892,111009282,2417770284,81436798,200,55497684,55869110,34980694,52219528,851218398,1584405856,2749907374,2],p [eQ,w,x,bf,b3,h,d,c,l,bx,en,e1,ea,bN,b,br,z,B] [1117703561,-5918761086,3915492892,1687575142,555046410,4257865636,1000,277488420,279345550,6218096962,407183990,5918761086,174903470,261097640,340599098,6234454138,13749536870,10],p [qm,w,x,A,bE,h,K,d,M,e,c,l,bx,bK,b2,f,z,B] [3353110683,-17756283258,1097856718,7107661300,10648621958,3146772244,9626824664,3000,1665139230,2044935874,832465260,838036650,18654290886,524710410,783292920,1221551970,30599988652,30],p [gd,w,A,bE,b3,K,r,d,bd,c,l,bx,ds,eu,qp,ba,z,B] [962460033,-5144791974,803682640,3268988682,444037128,3133103772,325747192,800,1072120652,221990736,223476440,5794043780,208878112,139922776,682971842,3926575504,8413612656,8],p [gd,bz,w,x,bf,bE,b3,h,r,d,c,l,ds,eu,qq,ba,z,B] [168173325,859658408,-694055838,314325120,2906294852,694055838,222018564,2818778652,162873596,400,110995368,111738220,104439056,69961388,2789080994,262516860,2016677916,4],p [gd,w,x,bf,b3,h,d,c,l,bx,en,e1,ds,eu,b,br,z,B] [1117703561,-5918761086,3915492892,1687575142,555046410,4257865636,1000,277488420,279345550,6218096962,407183990,5918761086,261097640,174903470,340599098,6234454138,13749536870,10],p [ew,bz,w,b4,bc,A,d,M,bd,c,ex,e9,bp,qr,b,bl,z,B] [-25555002459,134288658282,159472204938,57121817058,348285618,17259512932,7800,4329361998,4135067282,2164409676,1364247066,2036561592,1830609672,4146403566,33197517522,118066951406,40623236550,78],p [ew,bz,w,b4,bc,t,A,d,M,e,c,ex,e9,qs,b,z,bs,B] [-839240391,4321741970,3932980126,1728968352,167607330,4704359822,1421532260,600,333027846,2015917608,166493052,104942082,156658584,244310394,2553655194,6353146440,1574938388,6],p [ew,bz,w,t,dr,d,M,e,c,ex,e9,f,et,d1,b,i,qt,B] [-13507091421,71883614130,34255979502,67027989002,11418701834,600,333027846,66452472954,166493052,104942082,156658584,2376608784,9834211978,1300306569,2553655194,2132298390,2433005808,6],p [ew,bz,w,qu,A,r,d,M,b1,c,ex,e9,et,d1,b,z,bs,B] [-42152545717,213453677550,-17462458366,11342543270,240579033846,17997532358,44200,24533051322,371583407362,12264988164,7730733374,11540515688,218093925280,502265020,188119265958,171541679094,77044251364,442],p [ew,bz,w,b4,d,M,bd,c,e2,ex,e9,f,dy,b,i,bl,z,B] [-1342062381,7003459250,8524850454,3354474196,600,333027846,700535484,166493052,1488859533,104942082,156658584,2376608784,83803665,2553655194,2132298390,13574660859,12713973125,6],p [ew,bz,w,b4,y,d,M,e,c,ex,e9,f,de,df,b,i,z,B] [-726699677,3824329350,5543404874,2096591360,5045255106,200,111009282,1575345764,55497684,34980694,52219528,792202928,1025714756,55869110,851218398,710766130,2438091964,2]]
@[reducible] def c25:List FQ.C:=[p [ew,bz,w,b4,t,y,d,M,e,c,ex,e9,f,de,df,b,i,B] [-726699677,3824329350,5543404874,2096591360,2438091964,2607163142,200,111009282,1575345764,55497684,34980694,52219528,792202928,1025714756,55869110,851218398,710766130,2],p [bz,w,b4,bc,t,A,bf,b3,d,c,bH,f1,eM,bp,b,z,bs,B] [41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,629652492,939951504,7967167074,366465591,15321931164,31766570491,9449154518,36],p [bz,w,t,b3,d,e,c,bH,f1,f,eM,et,d1,b,i,z,bs,B] [7003459250,1815902062,2277183582,333027846,600,9065359688,166493052,104942082,156658584,2376608784,1342062381,977865412,83803665,2553655194,2132298390,6293991298,4055009680,6],p [bz,w,b4,y,b3,d,c,bH,f1,f,d3,eM,dy,b,i,z,bs,B] [7003459250,817278678,551771776,2277183582,333027846,600,166493052,104942082,156658584,2376608784,1051083468,1342062381,83803665,2553655194,2132298390,11225113592,2452154436,6],p [bz,w,b4,t,y,b3,d,e,c,bH,f1,f,eM,de,df,b,i,B] [3824329350,5543404874,2096591360,2438091964,2607163142,111009282,200,1575345764,55497684,34980694,52219528,792202928,726699677,1025714756,55869110,851218398,710766130,2],p [bz,w,b4,y,b3,d,e,c,bH,f1,f,eM,de,df,b,i,z,B] [3824329350,5543404874,2096591360,5045255106,111009282,200,1575345764,55497684,34980694,52219528,792202928,726699677,1025714756,55869110,851218398,710766130,2438091964,2],p [bz,w,b4,bc,t,A,bf,b3,d,c,dl,bH,fw,bp,b,z,bs,B] [41566317036,41188704934,15260255897,639178389,13934238788,7063569101,3663942195,1998167076,3600,998958312,939951504,629652492,7967167074,366465591,15321931164,31766570491,9449154518,36],p [bz,w,t,b3,d,e,c,dl,bH,f,fw,et,d1,b,i,z,bs,B] [7003459250,1815902062,2277183582,333027846,600,9065359688,166493052,156658584,104942082,2376608784,1342062381,977865412,83803665,2553655194,2132298390,6293991298,4055009680,6],p [bz,w,b4,y,b3,d,c,dl,bH,f,d3,fw,dy,b,i,z,bs,B] [7003459250,817278678,551771776,2277183582,333027846,600,166493052,156658584,104942082,2376608784,1051083468,1342062381,83803665,2553655194,2132298390,11225113592,2452154436,6],p [bz,w,b4,y,b3,d,e,c,dl,bH,f,fw,de,df,b,i,z,B] [3824329350,5543404874,2096591360,5045255106,111009282,200,1575345764,55497684,52219528,34980694,792202928,726699677,1025714756,55869110,851218398,710766130,2438091964,2],p [bW,w,bu,x,A,bE,b3,h,K,d,e,l,bK,b2,f,qw,z,B] [-19486756146,-17756283258,-832465260,1097856718,7107661300,10648621958,1665139230,3146772244,9626824664,3000,2044935874,838036650,524710410,783292920,1221551970,3353110683,30599988652,30],p [qx,bW,w,bu,x,A,bE,h,K,d,M,e,l,bK,b2,f,z,B] [3353110683,-19486756146,-17756283258,-832465260,1097856718,7107661300,10648621958,3146772244,9626824664,3000,1665139230,2044935874,838036650,524710410,783292920,1221551970,30599988652,30],p [bW,w,bu,b4,bc,b3,d,bK,b2,dn,dR,bp,hn,dL,bl,ba,qz,B] [1853337590272,1892765939232,-22532059704,591489888885,16955269827,45069768492,81200,14202161764,21201128368,304804027416,406676232382,20268200550,48009462212,345594669588,1408783192852,536605696460,14540611717,812],p [bW,w,bu,b4,fx,b3,d,bK,b2,dn,dR,bp,hn,b,bl,ba,z,B] [13357924510,13553070354,-166493052,4238344568,2583428988,333027846,600,104942082,156658584,2180099031,3077144268,167607330,426118926,5137084182,10409728026,3929382120,96196636,6],p [bW,w,bu,b4,b3,h,d,bK,b2,dn,dR,bp,qA,dL,bl,ba,z,B] [13357924510,13553070354,-166493052,4238344568,333027846,5137084182,600,104942082,156658584,2180099031,3077144268,167607330,426118926,2553655194,10409728026,3929382120,96196636,6],p [bW,w,bu,b4,bc,b3,d,bK,b2,dn,dR,qB,bp,dL,bl,ba,z,B] [275742881722,227777421654,-5827256820,72998158544,5137084182,11655974610,21000,3672972870,5483050440,35206792629,148796722836,5634174318,729172368,89377931790,364340480910,147802542564,58162446868,210],p [bW,w,bu,b4,fx,qC,b3,d,bK,b2,dn,dR,bp,b,bl,ba,z,B] [16773074080,14322572928,-332986104,4570598981,6658274217,213059463,666055692,1200,209884164,313317168,2229603432,8284883166,122155197,11765584605,20819456052,8284883166,3033186112,12],p [bW,w,bu,b4,bc,hr,hs,b3,d,bK,b2,dR,dL,bl,ba,z,qG,B] [14653324205,6970307757,-471730314,2092145963,693869868,11263250562,692212783,943578897,1700,297335899,443865988,12079710040,7235356383,29494229407,13467449776,8508486808,218982433,17],p [bW,w,bu,b4,bc,fx,hr,b3,d,bK,b2,dR,bp,b,bl,ba,z,B] [3893234260,2085465684,-110995368,603617956,71019821,2777555401,3540963144,222018564,400,69961388,104439056,2619588080,40718399,4479992197,6939818684,2761627722,2001996896,4],p [bW,w,bu,b4,bc,qH,hs,b3,d,bK,b2,dn,dR,b,bl,ba,z,B] [6371066954,4569967782,-166493052,1493507671,89444769,78162561,244310394,333027846,600,104942082,156658584,682915269,4574328030,2553655194,10409728026,4753217568,2092441652,6],p [bW,w,bu,bc,t,y,b3,d,bK,b2,dn,dd,d3,bp,b,bl,br,B] [34837259788,1373059080,-554976840,355099105,789661939,3027376776,1110092820,2000,349806940,522195280,4426203930,18449757412,5351817012,203591995,8512183980,30882054705,13808138610,20],p [bW,w,bu,b4,b3,d,bK,b2,dn,dR,f,d1,b,i,qJ,bl,bs,B] [3870495448,2126348647,-55497684,362647301,111009282,200,34980694,52219528,447354127,2387260073,792202928,27934555,851218398,710766130,759061194,2843601058,156577071,2],p [bW,w,bu,t,b3,dr,d,e,bK,b2,dn,f,d1,b,i,z,qK,B] [23905707026,11418659834,-55497684,15786521682,111009282,7084304604,200,12316612340,34980694,52219528,4502363807,792202928,433435523,851218398,710766130,9834211978,811001936,2],p [bW,w,bu,qL,qM,t,b3,d,bK,b2,dn,f,et,b,i,bl,z,B] [2367437398,-418862338,-166493052,4334355230,167607330,577674932,333027846,600,104942082,156658584,504025731,2376608784,3915492892,2553655194,2132298390,5916560202,418736338,6]]
@[reducible] def c26:List FQ.C:=[p [bW,hl,eP,w,bu,t,b3,r,d,bK,b2,dn,d1,b,ba,z,bs,B] [6836966198,977865412,-11021090512,1815902062,-166493052,1299318170,333027846,244310394,600,104942082,156658584,1342062381,83803665,2553655194,4753217568,8249722122,5032875092,6],p [bW,w,bu,b4,qP,b3,h,d,bd,bK,b2,f,dy,dL,i,bl,z,B] [1086044394,1052200310,-55497684,521685896,1789416508,111009282,1648061884,200,233511828,34980694,52219528,792202928,27934555,851218398,710766130,4028600442,3345603678,2],p [bW,w,bu,b4,y,b3,d,e,bK,b2,dn,f,de,df,b,i,z,B] [3768831666,5543404874,-55497684,2096591360,5045255106,111009282,200,1575345764,34980694,52219528,726699677,792202928,1025714756,55869110,851218398,710766130,2438091964,2],p [bW,w,bu,b4,t,y,b3,d,e,bK,b2,dn,f,de,df,b,i,B] [3768831666,5543404874,-55497684,2096591360,2438091964,2607163142,111009282,200,1575345764,34980694,52219528,726699677,792202928,1025714756,55869110,851218398,710766130,2],p [eL,w,x,A,bE,b3,h,K,d,e,l,bK,b2,d2,f,qS,z,B] [-19209267726,-17756283258,1097856718,7107661300,10648621958,1665139230,3146772244,9626824664,3000,2044935874,838036650,524710410,783292920,277488420,1221551970,3353110683,30599988652,30],p [qT,eL,w,b4,x,A,bE,h,K,d,M,l,bK,b2,d2,f,z,B] [7433984877,-42830345144,-38934195246,1022467937,2021375361,17058387120,24943211937,8779214910,21263936907,7200,3996334152,2011287960,1259304984,1879903008,665972208,2931724728,73030985590,72],p [eL,w,b4,bc,t,A,b3,r,d,bd,bK,b2,qU,d2,b,z,bs,B] [29475226214,31888443290,14281569668,1173251310,35109309958,11090840992,2331194922,1710172758,4200,1038676032,734594574,1096610088,5874682737,388483788,17875586358,42293233876,6666986308,42],p [w,b4,x,A,bE,b3,h,d,l,bK,b2,f,fp,fq,b,z,bs,B] [-3066085246,1992819285,673791787,5686129040,3358414061,1332111384,10014383939,2400,670429320,419768328,626634336,977241576,616827128,665972208,2824000867,27647655142,4955989918,24],p [bc,fz,hx,t,y,A,bt,h,r,d,b1,l,bw,bG,d8,b,d5,V] [3,80118840,62957524,1421235410,5412837331,3,253286092,6144954036,158370496,400,276707229,110156081,3389008428,2568087060,364769368,2149370116,2844794292,4],p [fz,hx,bZ,x,y,A,bt,h,r,d,e,b1,l,bw,ez,d8,b,V] [400594200,314787620,10549055472,8257675584,27064186640,10549055472,1266430460,34167649172,791852480,2000,36473580728,18806731056,550780420,12362282484,572844957,1823846840,2489174996,20],p [fz,bZ,x,A,bt,h,r,d,bd,e,g,l,bw,bL,ez,d8,b,V] [400594200,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,12362282484,314787620,887632577,1823846840,2489174996,20],p [b8,bZ,x,A,bt,h,r,d,bd,e,g,l,bw,dp,bL,d8,b,V] [2089415177,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,12362282484,400594200,314787620,1823846840,2489174996,20],p [b8,bu,bZ,x,A,bt,h,r,d,bd,e,g,l,dp,bL,eR,b,V] [2089415177,-1823846840,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,400594200,314787620,12362282484,2489174996,20],p [b8,f3,bZ,x,A,bt,h,r,d,bd,e,g,l,dp,bL,d2,b,V] [6268245531,-35263000612,31647166416,24773026752,12840435360,3799291380,21310387596,2375557440,6000,18806731056,9421451208,81192559920,1652341260,1201782600,944362860,1823846840,7467524988,60],p [b8,bZ,x,A,bt,h,r,d,bd,e,g,l,dp,bL,hy,gh,b,V] [2089415177,10549055472,8257675584,4280145120,1266430460,7103462532,791852480,2000,6268910352,3140483736,27064186640,550780420,400594200,314787620,10538435644,1823846840,2489174996,20],p [bc,gj,y,A,bf,bt,h,d,bL,f,gg,hz,d8,b,dq,br,dH,V] [110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,62957524,158370496,868553211,80118840,364769368,2149370116,1747165692,1100251624,4166667264,4],p [bc,gj,y,A,bf,bt,h,d,d9,bL,f,r6,d8,b,dq,br,dH,V] [110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,80118840,62957524,158370496,628196691,364769368,2149370116,1747165692,1100251624,4166667264,4],p [bc,gj,y,A,bf,bt,K,d,dp,bL,f,f4,d8,b,dq,br,dH,V] [110156084,380297044,5903290456,110156084,820626204,253286092,7212214592,400,80118840,62957524,158370496,628196691,364769368,9361584708,1747165692,1100251624,4166667264,4],p [x,y,h,d,M,g,c,l,bw,f5,hA,f,bk,db,b,r8,br,V] [407884523,1520506868,1109699721,200,126643046,1185911796,182384684,55078042,2460384294,31478762,40059420,79185248,66247853,879087956,666800535,879087956,1125673040,2],p [x,y,h,d,g,c,l,bw,dF,fA,hB,f,bk,db,b,ra,br,V] [407884523,1520506868,1109699721,200,1185911796,182384684,55078042,2460384294,31478762,126643046,40059420,79185248,66247853,879087956,666800535,879087956,1125673040,2],p [x,y,h,d,g,c,l,bw,dF,fA,f,bk,fB,db,b,rc,br,V] [407884523,1520506868,1109699721,200,1185911796,182384684,55078042,2460384294,31478762,126643046,79185248,66247853,40059420,879087956,666800535,879087956,1125673040,2],p [fy,w,x,y,A,fN,bE,K,r,d,M,e,c,l,bw,bL,rl,V] [4919331523,-9995115700,4858941556,23665540612,2568087072,18328412084,7427028628,13264888464,475111488,1200,759858276,54875290188,1094308104,330468252,13654426220,188872572,240356520,12],p [gn,w,rp,x,A,bE,bt,K,d,e,c,l,bw,f5,eb,f,rq,V] [4180321147,-21504542820,59272302248,952059128,6754038240,14750504580,2279574828,11108737244,3600,8057638376,3282924312,991404756,24001670100,566617716,721069560,1425334464,63466040532,36],p [rw,w,x,A,bE,h,K,r,d,M,e,g,c,l,bw,ec,bm,V] [2089415177,-10549055472,1988765232,4280145120,6268910352,3323727176,3779735356,791852480,2000,1266430460,3140483736,33333096992,1823846840,550780420,10538435644,314787620,400594200,20]]
@[reducible] def c27:List FQ.C:=[p [eS,w,rA,bE,bt,h,K,r,d,c,l,bw,bT,dF,hD,bl,ba,V] [303314041,-1422397128,7980924400,1422397128,253286092,1183544344,695424140,158370496,400,364769368,110156084,732859196,80118840,62957524,6835234456,1144484232,2568087072,4],p [eS,w,gN,x,bt,K,d,e,c,l,en,e1,bw,bT,dF,gr,br,V] [253458292,-1822174259,4059627996,1718283214,189964569,106255627,300,1747578298,273577026,82617063,118777872,1822174259,2060397223,60089130,47218143,1199079691,1926065304,3],p [eS,bA,w,hE,rL,bt,h,d,g,c,l,bT,dF,bp,b,bl,br,V] [451786381,2507861300,197963120,5022388576,2172160832,253286092,6624208692,400,5610800448,364769368,70563460,80118840,62957524,39592624,2149370116,6834072744,2172160832,4],p [dg,bA,b4,A,d,M,bd,e,c,l,dh,d9,bp,hF,b,z,bs,V] [-2411432289,720377196,1403856996,2172160832,1200,759858276,2633299516,44314162952,1094308104,211690380,188872572,240356520,118777872,18755493288,6448110348,519234948,15661055088,12],p [dg,bA,w,fE,y,h,d,M,c,dh,d9,d3,bp,gs,b,ba,t2,V] [6091647675,24772029460,6557409560,84983557640,34170363720,119368390396,2000,1266430460,1823846840,314787620,400594200,274383760,1311481912,4454075168,10746850580,8633766576,760701492,20],p [dg,bA,w,y,d,M,e,c,dh,d9,ey,d3,bp,gs,b,hG,ba,V] [-2546118716,9524073351,137695105,8398060527,100,63321523,6689542341,91192342,15739381,20029710,2546806402,2180174844,27539021,70563460,537342529,8675029501,507758478,1],p [dg,bA,w,fE,y,h,d,M,g,c,dh,d9,ey,bp,gs,b,ba,V] [179099839,803373975,137695105,2225844719,1708518186,4211331879,100,63321523,149017809,91192342,15739381,20029710,366631558,27539021,70563460,537342529,507758478,1],p [dg,bA,w,y,d,M,e,c,l,dh,d9,ey,d3,bp,b,hG,ba,V] [-17105389703,62644402488,395926240,58787432476,800,506572184,45119286988,729538736,141126920,125915048,160237680,18751491636,14407169972,79185248,4298740232,61991072708,4344321664,8],p [dg,bA,w,fE,y,h,d,M,g,c,dh,d9,ey,bp,t3,b,ba,V] [179099839,803373975,137695105,2225844719,1708518186,4211331879,100,63321523,149017809,91192342,15739381,20029710,366631558,27539021,70563460,537342529,507758478,1],p [dg,bA,w,bc,fE,y,h,d,M,g,c,dh,d9,ey,t8,b,ba,V] [96482776,583061807,27539021,27539021,1014127795,1708518186,2035749220,100,63321523,259173893,91192342,15739381,20029710,586943726,39592624,537342529,562836520,1],p [dg,bA,w,b4,y,bf,d,M,c,l,es,e1,dh,d9,bp,hD,b,V] [-1607621526,653329780,10440703392,6112986781,5090542959,8577602529,800,506572184,729538736,141126920,4233280865,8294183191,125915048,160237680,79185248,12244044718,4298740232,8],p [dg,bA,w,bc,y,bf,d,M,g,c,es,dh,d9,gq,d3,bp,b,V] [-4724688415,36439287644,1342632900,352817300,6809226020,27361137700,2000,1266430460,49148522988,1823846840,16500333540,314787620,400594200,15953756196,5798586636,197963120,10746850580,20],p [dg,bA,w,y,d,M,bd,e,c,dh,d9,f,d1,hF,b,i,bs,V] [-958664943,3065707148,476886044,2160544916,400,253286092,73894376,13610591740,364769368,62957524,80118840,1284043536,55078042,3252292412,2149370116,1125673040,4571029892,4],p [dg,bA,w,y,dr,d,M,c,dh,d9,ey,f,d1,b,i,bl,t9,V] [-76167855913,471275787296,202902900218,120361785000,139379464518,12400,7851868852,11307850408,1951683244,2483684040,91943292350,39805349616,6352343570,66630473596,34895864240,91494470064,9289848536,124],p [dg,bA,w,th,y,dr,h,d,M,g,c,dh,d9,ey,f,b,i,V] [-407884523,4956729316,1422397128,110156084,6834072744,1422397128,11557835484,400,253286092,1146851656,364769368,62957524,80118840,3990484200,1284043536,2149370116,1125673040,4],p [dg,bA,w,b4,h,d,M,bd,c,e2,dh,d9,f,dy,b,i,bl,V] [-8627984487,47105118804,55345290984,20648219676,12601574548,3600,2279574828,1642344264,3282924312,16511886836,566617716,721069560,11556391824,495702378,19344331044,10131057360,87932589092,36],p [dg,bA,w,b4,y,d,M,e,g,c,dh,d9,f,de,df,b,i,V] [-4528336089,24514192988,32762056584,11836431340,28277839092,1200,759858276,7775620860,17415413008,1094308104,188872572,240356520,3852130608,4399578696,330468252,6448110348,3377019120,12],p [bA,w,b4,bc,y,A,bt,h,d,g,c,bL,fF,f4,bp,b,bs,V] [15482070108,16452559576,5939713556,211690380,11334937112,2172160832,759858276,5077240668,1200,11648868168,1094308104,188872572,240356520,2834813049,118777872,6448110348,1748780072,12],p [bA,w,y,bt,dr,d,e,g,c,bL,fF,f,f4,d1,b,i,bs,V] [15701706268,4682950544,198733052,759858276,3030609284,1200,9417266740,13009169648,1094308104,188872572,240356520,3852130608,2875994829,165234126,6448110348,3377019120,7430187980,12],p [bA,b4,y,bt,h,d,c,e2,bL,fF,f,d3,f4,dy,b,i,bs,V] [15701706268,550780420,9884829647,759858276,7677950761,1200,1094308104,2026536367,188872572,240356520,3852130608,2892255692,2875994829,165234126,6448110348,3377019120,3987151868,12],p [bA,w,b4,y,bt,d,e,g,c,bL,fF,f,f4,de,df,b,i,V] [24514192988,32762056584,11836431340,28277839092,759858276,1200,7775620860,17415413008,1094308104,188872572,240356520,3852130608,4528336089,4399578696,330468252,6448110348,3377019120,12],p [bA,w,b4,bc,y,A,bt,h,d,g,c,dp,bL,fG,bp,b,bs,V] [15482070108,16452559576,5939713556,211690380,11334937112,2172160832,759858276,5077240668,1200,11648868168,1094308104,240356520,188872572,2834813049,118777872,6448110348,1748780072,12],p [bA,w,y,bt,dr,d,e,g,c,dp,bL,f,fG,d1,b,i,bs,V] [15701706268,4682950544,198733052,759858276,3030609284,1200,9417266740,13009169648,1094308104,240356520,188872572,3852130608,2875994829,165234126,6448110348,3377019120,7430187980,12],p [bA,b4,y,bt,h,d,c,e2,dp,bL,f,d3,fG,dy,b,i,bs,V] [15701706268,550780420,9884829647,759858276,7677950761,1200,1094308104,2026536367,240356520,188872572,3852130608,2892255692,2875994829,165234126,6448110348,3377019120,3987151868,12]]
@[reducible] def c28:List FQ.C:=[p [bA,w,b4,y,bt,d,e,g,c,dp,bL,f,fG,de,df,b,i,V] [24514192988,32762056584,11836431340,28277839092,759858276,1200,7775620860,17415413008,1094308104,240356520,188872572,3852130608,4528336089,4399578696,330468252,6448110348,3377019120,12],p [gu,w,bu,x,A,bE,bt,h,K,r,d,e,g,l,ec,bm,tj,V] [-12362282484,-10549055472,-1823846840,1988765232,4280145120,6268910352,1266430460,3323727176,3779735356,791852480,2000,3140483736,33333096992,550780420,314787620,400594200,2089415177,20],p [tk,gu,w,bu,x,A,bE,h,K,r,d,M,e,g,l,ec,bm,V] [2089415177,-12362282484,-10549055472,-1823846840,1988765232,4280145120,6268910352,3323727176,3779735356,791852480,2000,1266430460,3140483736,33333096992,550780420,314787620,400594200,20],p [gu,w,bu,b4,y,A,bt,h,r,d,g,l,ec,bm,tl,b,bs,V] [1931637148,1988765232,-364769368,948264752,2553927624,856029024,253286092,3576867084,158370496,400,3807174456,110156084,62957524,80118840,407884523,2149370116,856029024,4],p [f3,w,x,A,bE,bt,h,K,r,d,e,g,l,ec,bm,d2,tm,V] [-35263000612,-31647166416,5966295696,12840435360,18806731056,3799291380,9971181528,11339206068,2375557440,6000,9421451208,99999290976,1652341260,944362860,1201782600,1823846840,6268245531,60],p [f3,w,b4,x,A,bE,h,r,d,M,g,l,ec,bm,d2,b,bs,V] [-366471556,-843764298,1071302351,957722859,2568087072,1489584279,4026541239,475111488,1200,759858276,18799398614,330468252,188872572,240356520,364769368,2511218931,2036225652,12],p [f3,w,b4,bc,y,A,bt,r,d,b1,g,ec,bm,tn,d2,b,bs,V] [9684675500,10761290996,4361043234,330468252,10895068090,2652306958,759858276,475111488,1200,252659658,10034955380,188872572,240356520,1884590073,364769368,6448110348,1738710796,12],p [w,b4,x,A,bE,bt,h,r,d,g,l,ec,bm,gh,d8,b,bs,V] [-843764298,1071302351,957722859,2568087072,1489584279,759858276,4026541239,475111488,1200,18799398614,330468252,188872572,240356520,731240924,363067180,2511218931,2036225652,12]]
@[reducible] def c29:List FQ.C:=[p [x,A,h,r,d,M,bd,e,g,c,l,bv,em,gy,bk,bM,b,hV,F] [2081413176,3053099240,2279439252,497579112,1200,644469876,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,68844144,2665132008,1738230363,3301627716,1738230363,12],p [x,A,h,r,d,bd,e,g,c,l,bv,dv,f9,gz,bk,bM,b,hY,F] [2081413176,3053099240,2279439252,497579112,1200,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,644469876,68844144,2665132008,1738230363,3301627716,1738230363,12],p [x,A,h,r,d,bd,e,g,c,l,bv,dv,f9,bk,bM,fa,b,j1,F] [2081413176,3053099240,2279439252,497579112,1200,3899822212,1285062704,16445879820,445832292,334238580,7261800996,574439520,644469876,2665132008,1738230363,68844144,3301627716,1738230363,12],p [bq,x,y,h,r,d,bd,b1,g,c,l,dZ,bk,bM,gB,fa,eU,b,F] [124023575,173451098,633452150,580347535,41464926,100,214823292,452014620,737037835,37152691,27853215,607644715,100565391,53705823,47869960,5737012,53705823,275135643,1],p [gF,fc,x,y,h,d,g,l,dX,f,bk,db,eC,d6,j6,b,gA,br,F] [95739920,11474024,346902196,1839766412,1447126126,200,901213558,55706430,300219296,82929852,57915254,931261463,34422072,74305382,107411646,550271286,632369977,1360689916,2],p [gF,fc,x,y,h,r,d,b1,g,l,dX,dZ,bk,gG,db,eC,d6,b,F] [47869960,5737012,173451098,919883206,723563063,41464926,100,716288436,450606779,27853215,150109648,739781623,28957627,53705823,95739920,17211036,37152691,275135643,1],p [bU,bq,w,bc,y,h,d,M,g,c,bV,bR,dd,bp,jC,b,jD,ba,F] [-450723662,6863515786,2878087734,34973967,3459036212,5776278397,200,107411646,6148760000,74305382,95739920,11474024,6728179960,20732463,2739451452,897173482,2739451452,1319224990,2],p [bU,bq,w,er,y,h,d,M,c,bV,bR,h1,dd,bp,h2,b,jE,ba,F] [810612511,2268886780,27103072,9086573228,6918072424,17078443580,400,214823292,148610764,191479840,22948048,529961228,879048184,111412860,529961228,1794346964,279791736,1938970640,4],p [bU,bq,w,bc,er,jF,y,h,d,M,c,bV,bR,h1,dd,h2,b,ba,F] [532080361,931932460,-641374088,111412860,4407233108,165859704,6918072424,8276827640,400,214823292,148610764,191479840,22948048,752786948,1324699624,752786948,1794346964,3053099240,4],p [x,A,h,r,d,M,bd,e,c,l,bx,ea,hb,bk,bM,b,lP,z,B] [10080514620,15844058560,12134751084,2443103940,6000,3330278460,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,1566585840,13412442732,8878141629,15456037320,8878141629,82497221220,60],p [x,A,h,r,d,bd,e,c,l,bx,eu,fs,hc,bk,bM,b,lS,z,B] [10080514620,15844058560,12134751084,2443103940,6000,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,3330278460,1566585840,13412442732,8878141629,15456037320,8878141629,82497221220,60],p [x,A,h,r,d,bd,e,c,l,bx,eu,fs,bk,bM,dQ,b,lV,z,B] [10080514620,15844058560,12134751084,2443103940,6000,19668507956,5718607708,1664930520,1676073300,37308581772,1049420820,3330278460,13412442732,8878141629,1566585840,15456037320,8878141629,82497221220,60],p [bz,x,A,dM,h,r,d,b1,c,l,ft,bk,bM,ev,dQ,f0,b,z,B] [235810786,336017154,444037128,792976139,351230653,81436798,200,540681667,55497684,55869110,439882343,200509728,111009282,34980694,52219528,111009282,515201244,1956931235,2],p [hh,fu,x,y,bf,r,d,l,e8,f,bk,db,eC,bS,q1,b,g9,z,B] [34980694,52219528,336017154,384676442,1531174876,54821308,200,55869110,282129658,26615490,52497352,829801597,156658584,55497684,111009282,515201244,648830927,3134583816,2],p [hh,fu,x,bf,dM,h,d,l,e8,ft,f,bk,gG,q3,eC,bS,b,z,B] [17490347,26109764,168008577,239951575,470814555,166648821,100,27934555,141064829,358987042,40718399,26248676,55504641,34980694,78329292,27748842,257600622,904139132,1],p [x,A,h,r,d,M,bd,e,g,c,l,bw,f5,hA,bk,bM,b,r7,V] [2039422615,2140072560,1462316089,395926240,1000,633215230,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,200297100,2089415177,1318631934,3334002675,1318631934,10],p [x,A,h,r,d,bd,e,g,c,l,bw,dF,fA,hB,bk,bM,b,r9,V] [2039422615,2140072560,1462316089,395926240,1000,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,633215230,200297100,2089415177,1318631934,3334002675,1318631934,10],p [x,A,h,r,d,bd,e,g,c,l,bw,dF,fA,bk,bM,fB,b,rb,V] [2039422615,2140072560,1462316089,395926240,1000,3134455176,1570241868,13532093320,911923420,275390210,5269217822,157393810,633215230,2089415177,1318631934,200297100,3334002675,1318631934,10],p [bA,x,y,h,r,d,bd,b1,g,c,l,dZ,bk,bM,hC,fB,fC,b,V] [128469486,1223653569,2535231868,2315954795,237555744,600,1519716552,1631203024,5584024124,547154052,165234126,2741666816,705315743,379929138,94436286,120178260,379929138,2000401605,6],p [rf,rg,x,y,h,r,d,g,l,eR,ft,dZ,bk,db,eC,d8,rh,b,V] [31478762,40059420,407884523,527313900,613103237,79185248,200,2179104764,55078042,365532474,496596484,642021768,66247853,189600570,120178260,182384684,126643046,666800535,2]]
@[reducible] def c30:List FQ.C:=[p [gC,gD,x,A,h,r,d,M,bd,e,g,l,dX,bk,bM,fb,d6,eU,b,F] [574439520,68844144,2081413176,3053099240,2279439252,497579112,1200,261650985,3899822212,1285062704,16445879820,334238580,7707633288,2665132008,1531697931,206532432,445832292,382818891,3301627716,12],p [gC,gD,x,A,h,r,d,bd,e,g,l,dX,bk,bM,eB,d6,eU,j4,b,F] [2010538320,240954504,7284946116,10685847340,6931433442,1741526892,4200,12079471832,2404511584,57560579370,1169835030,29069924388,8804660058,5691329793,1308254925,1560413022,1670253153,585391413,11555697006,42],p [gE,fc,x,y,A,h,r,d,bd,g,l,dX,bk,bM,eB,d6,eU,b,j5,F] [287219760,34422072,1040706588,1723410128,1526549620,1680159014,248789556,600,175454996,6499529782,167119290,2602662504,741080634,425501154,1478713425,222916146,322234938,1650813858,904273905,6],p [gE,fc,x,y,A,h,r,d,bd,g,l,dX,dZ,bk,bM,eB,d6,eU,b,F] [47869960,5737012,173451098,488184778,53475180,480976259,41464926,100,230192256,882305207,27853215,433777084,301424635,123513439,70916859,95739920,37152691,53705823,275135643,1],p [he,hf,x,A,h,r,d,M,bd,e,l,e8,bk,bM,fb,bS,f0,b,z,B] [1049420820,1566585840,10080514620,15844058560,12134751084,2443103940,6000,1250735991,19668507956,5718607708,1676073300,38973512292,13412442732,4178384109,4699757520,1664930520,2079542469,15456037320,82497221220,60],p [he,hf,x,A,h,r,d,b1,l,e8,ft,bk,bM,eB,bS,f0,b,z,bX,B] [104942082,156658584,1008051462,2171648040,1653132216,244310394,600,1761726552,167607330,3018037014,340187597,881374736,542912010,469975752,166493052,333027846,1545603732,7230513537,1019208585,6],p [hg,fu,x,A,h,r,d,bd,e,l,e8,bk,bM,eB,bS,f0,b,q0,z,B] [104942082,156658584,1008051462,1584405856,987313602,244310394,600,1627608536,119537758,167607330,4058403366,1228163520,803003598,282701883,166493052,333027846,1545603732,72817719,8249722122,6],p [hg,fu,x,A,dM,h,r,d,bd,b1,l,e8,bk,bM,q2,bS,f0,b,z,B] [17490347,26109764,168008577,244144683,94233961,164552267,40718399,100,291191049,34465082,27934555,676400561,204693920,133833933,34980694,27748842,55504641,257600622,1280719726,1],p [gk,gl,x,A,h,r,d,M,bd,e,g,l,eR,bk,bM,fb,d8,fC,b,V] [157393810,200297100,2039422615,2140072560,1462316089,395926240,1000,230262216,3134455176,1570241868,13532093320,275390210,6181141242,2089415177,717740634,600891300,911923420,402953014,3334002675,10],p [gk,gl,x,y,A,h,r,d,bd,g,l,eR,dZ,bk,bM,eB,d8,fC,b,V] [94436286,120178260,1223653569,751499132,776412352,1035882251,237555744,600,1498794488,7367756860,165234126,3371804262,761446776,957145839,568801710,360534780,547154052,379929138,2000401605,6],p [gk,gl,x,A,h,r,d,bd,e,g,l,eR,bk,fb,eC,d8,fC,re,b,V] [220351334,280415940,2855191661,2996101584,1678822979,554296736,1400,3835607928,1461499524,18944930648,385546294,9390436830,2740971475,1707927378,460524432,1276692788,19821764,866679558,4667603745,14]]
end _FC5_0
private theorem _k0:FQ.allOk 1 _FC5_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC5_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC5_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC5_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC5_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC5_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC5_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC5_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC5_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC5_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC5_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _FC5_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _FC5_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _FC5_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _FC5_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _FC5_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FC5_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _FC5_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _FC5_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _FC5_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FC5_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _FC5_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _FC5_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _FC5_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _FC5_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _FC5_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _FC5_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 17 _FC5_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 17 _FC5_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 18 _FC5_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 19 _FC5_0.c30=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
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
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y0,y4,m0,m7⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩
  ·rcases compatibleZero67x0 (mix) y0 (by decide) with ⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩
   ·exact _P fun z=>FQ.f15 _k11 0 y0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y4 m7 o9 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k11 1 y0 ezr erz ue kwz h.q.hi h.pay.pole.1 y4 m7 un h.q.hc h.pay.pos o9 w9 h.bi z
  ·rcases h.noGPay with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f8 _k7 0 y0 y3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·exact _P fun z=>FQ.f16 _k12 0 y0 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o1 h.bi z
     ·exact _P fun z=>FQ.f16 _k12 1 y0 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o4 o1 h.bi z
   ·rcases h.zeros60 with ⟨y6,o1⟩|⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y9,o8⟩|⟨y9,o8,w1⟩
      ·exact _P fun z=>FQ.f16 _k12 2 y0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y4 o0 y3 az h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k12 3 y0 ezr ez erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o8 y4 w1 o0 y3 az h.bi hz.hw z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·exact _P fun z=>FQ.f16 _k12 4 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 y3 h.bi h.limit o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k12 5 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc o0 y4 o4 y3 h.bi h.limit o1 h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y6)
      ·exact False.elim (FQ.f3 _k2 0 o1 y9)
      ·exact _P fun z=>FQ.f16 _k12 6 y0 ez o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y9 z
      ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·exact _P fun z=>FQ.f16 _k12 8 y0 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit re z
      ·exact _P fun z=>FQ.f16 _k12 9 y0 h.q.hv.2 o7 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 z
      ·exact _P fun z=>FQ.f16 _k12 10 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit re z
      ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
     ·exact _P fun z=>FQ.f16 _k12 12 y0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o4 ut o6 h.bi y6 h.limit z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·rcases h.zero66 with y9|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y6)
      ·exact False.elim (FQ.f3 _k2 0 o1 y9)
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·rcases h.zero67 with y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y6)
        ·exact False.elim (FQ.f3 _k2 0 o1 y5)
        ·exact _P fun z=>FQ.f16 _k12 13 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k12 14 y0 ezr erz h.q.hL w6 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k12 15 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k12 16 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k12 17 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 y9 z
       ·exact _P fun z=>FQ.f16 _k12 18 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 19 y0 h.q.hv.2 erz h.q.hL w3 y8 h.cz h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit y9 z
       ·exact _P fun z=>FQ.f16 _k12 20 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y9 z
       ·exact _P fun z=>FQ.f16 _k12 21 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit y9 z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·exact _P fun z=>FQ.f16 _k12 22 y0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o0 y4 o6 h.bi y9 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k12 23 y0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc o0 y4 o4 o6 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·exact _P fun z=>FQ.f16 _k13 0 y0 ez h.q.hv.2 o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 z
     ·exact _P fun z=>FQ.f16 _k13 1 y0 ez h.q.hv.2 o7 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o0 y4 o4 ut o6 h.bi y6 z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·rcases h.zero67 with y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y6)
      ·exact False.elim (FQ.f3 _k2 0 o1 y9)
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 2 y0 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 y8 z
       ·exact _P fun z=>FQ.f16 _k12 18 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 3 y0 ez erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 4 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 5 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 6 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 7 y0 ezr erz h.q.hL o8 y9 h.cz h.q.hr h.q.hc o0 y4 ut h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·exact _P fun z=>FQ.f16 _k13 11 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 hz.hw z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 12 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 13 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 hz.hw z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 14 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
     ·exact _P fun z=>FQ.f16 _k13 15 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 un h.q.hc o0 y4 o4 y3 o6 h.bi h.limit h.q.he.2 z
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·rcases h.zero67 with y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y6)
      ·exact False.elim (FQ.f3 _k2 0 o1 y9)
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 16 y0 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 y8 z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 3 y0 ez erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 17 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 5 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 6 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 18 y0 ezr erz h.q.hL o8 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 19 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·exact _P fun z=>FQ.f16 _k13 20 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 21 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 19 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y6)
       ·exact False.elim (FQ.f3 _k2 0 o1 y8)
       ·exact _P fun z=>FQ.f16 _k13 22 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 y8 re z
       ·exact _P fun z=>FQ.f16 _k12 7 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 8 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k13 19 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 z
       ·exact _P fun z=>FQ.f16 _k13 10 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut h.bi y6 h.limit z
       ·exact _P fun z=>FQ.f16 _k12 11 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut h.bi y6 h.limit z
     ·exact _P fun z=>FQ.f16 _k13 23 y0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc o0 y4 o4 o6 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f8 _k7 1 y0 y3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 0 y0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o1 h.bi z
   ·rcases h.zeros60 with ⟨y6,o1⟩|⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·obtain ⟨y9,o8⟩:=compatibleZero67x2 (mix) y0 (by decide)
      exact _P fun z=>FQ.f16 _k14 1 y0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y4 o0 y3 az h.bi hz.hw z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 2 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 y3 h.bi h.limit o1 h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 3 y0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 h.limit z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 4 y0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o0 y4 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 5 y0 ez h.q.hv.2 o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 6 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 y3 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 7 y0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 o6 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f8 _k7 2 y3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y0 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 8 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc y4 o0 y0 o1 h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y6,o1⟩|⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·obtain ⟨y9,o8⟩:=compatibleZero67x3 (mix) y0 (by decide)
      exact _P fun z=>FQ.f16 _k14 9 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o8 y0 o0 y3 az h.bi hz.hw z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 10 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 y3 h.bi h.limit o1 h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 11 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 o0 ut y0 o6 h.bi y6 h.limit z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 12 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y4 o0 y0 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 13 ez h.q.hv.2 o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o0 ut y0 o6 h.bi y6 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 14 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 y3 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 15 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 o6 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y0 (by decide) with ⟨y3,o2,o5⟩|⟨y3,o2,o5⟩|⟨y3,o2⟩
   ·exact _P fun z=>FQ.f15 _k11 2 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 3 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o2 o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 4 ez o2 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y4 y3 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,m0⟩|⟨y0,y4,m0⟩|⟨y0,y4⟩
  ·rcases hf with y3|y3
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k21 0 h.pay.floor y4 o1 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg y3 cm h.bi uk z
    ·exact _P fun z=>FQ.f16 _k14 16 y4 h.so ie h.q.hL y6 h.q.hi h.cz h.q.he.1 h.pay.pos hg o7 ut y3 cm h.bi um z
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k21 1 y4 o1 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.pay.pos hg y0 cm h.bi z
    ·exact _P fun z=>FQ.f17 _k21 2 y4 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o7 y0 cm h.bi z
  ·rcases hf with y3|y3
   ·rcases h.far1 hg more y0 with y6|y6
    ·obtain ⟨y1,o0,o4⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
     exact _P fun z=>FQ.f16 _k14 17 y0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg y4 o4 ut y3 cm h.bi um z
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y6)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k14 18 y0 o0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 y6 ut y3 h.bi um z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k14 19 y0 y1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 o0 ut y3 h.bi um z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k14 20 y0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 ut y1 o0 y3 h.bi um z
   ·rcases h.far1 hg more y0 with y6|y6
    ·obtain ⟨y1,o0,o4⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
     exact _P fun z=>FQ.f17 _k21 3 y0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y4 o4 cm h.bi z
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 1 y1 y6)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k21 4 y0 o0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 y6 h.bi z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k21 5 y0 y1 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 o0 h.bi z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k21 6 y0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 y1 o0 h.bi z
  ·rcases id hp with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f3 _k2 1 y0 y3)
   ·rcases compatibleFar67x2 (costs53 mix hp) y0 (by decide) with ⟨y6,o1,o7⟩|⟨y6,o1⟩
    ·exact _P fun z=>FQ.f16 _k14 21 h.so ie h.b0 h.cz o2 h.q.he.1 h.pay.pos hg o7 y0 ut m0 cm h.bi gr um z
    ·exact False.elim (FQ.f3 _k2 2 y3 y6)
   ·rcases compatibleFar67x2 (costs53 mix hp) y0 (by decide) with ⟨y6,o1,o7⟩|⟨y6,o1⟩
    ·exact False.elim (FQ.f3 _k2 2 y6 y3)
    ·exact _P fun z=>FQ.f17 _k21 7 h.pay.floor her ie av uv h.q.hL h.b0 h.cz o1 ut y3 m0 cm h.bi gr um hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x3 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k21 8 h.pay.floor ie av uv h.q.hL h.b0 h.cz hg m0 o2 ut y0 cm h.bi gr um hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x4 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k21 9 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg y4 o2 ut y0 cm h.bi gr um hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u9:=h.pay.pole.1;have k2:=h.pay.pos;have k3:=h.q.he.1;have k5:=h.q.hv.1;have k7:=h.q.hc;have k9:=h.q.hi;have p1:=h.q.ha;have p4:=h.cz;have p5:=h.bi;have p7:=h.so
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
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 0 p7 av k9 u9 p4 hL p1 k5 k3 k7 k2 hg o0 wax1 hs y3 p5 y1 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 10 p7 ie k9 p4 hL k3 k7 k2 hg o8 wax1 ut hs y3 p5 y9 um z
     ·obtain ⟨y9,o8⟩:=eqn2
      exact False.elim (FQ.f2 _k1 0 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 1 p7 av k9 u9 p4 p1 k5 k3 k7 k2 hg o3 wax1 wax3 hs y3 p5 y1 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 11 p7 ie k9 p4 k3 k7 k2 hg w7 wax1 wax3 ut hs y3 p5 y9 um z
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 1 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 2 p7 av k9 u9 p4 p1 k5 k3 k7 k2 hg o3 wax1 hs y3 wax3 p5 y1 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k21 12 g0x0 p7 ie k9 p4 k3 k7 k2 w7 wax1 ut hs wax3 y3 p5 y6 um z
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 2 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 3 g0x0 p7 ie k9 u9 p4 p1 un k3 k7 k2 ur hs y3 o4 wax2 lmu2 p5 z
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     exact _P fun z=>FQ.f16 _k14 22 g0x0 p7 ie k9 u9 p4 un k3 k7 k2 ur hs wax0 o4 wax2 p5 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y3|y3
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k30 0 y2 y p7 av k9 u9 p4 hL p1 k5 k3 k2 g0x0 hs y3 y6 cm lmu2 p5 z
    ·exact _P fun z=>FQ.f19 _k30 1 y2 y p7 av k9 u9 p4 p1 k5 k3 k2 g0x0 hs y3 y6 cm lmu2 lmu p5 z
   ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
    ·rcases nu with y1|y1
     ·exact _P fun z=>FQ.f19 _k30 2 y2 y p7 ie av k9 u9 p4 p1 k3 k2 g0x0 hs y1 y3 cm lmu p5 y6 z
     ·exact _P fun z=>FQ.f18 _k29 4 y2 y p7 ie k9 p4 k3 k2 g0x0 ut hs y3 y1 cm lmu2 p5 y6 um z
    ·rcases nu with y1|y1
     ·exact _P fun z=>FQ.f19 _k30 3 y2 y p7 ie av k9 u9 p4 p1 k3 k2 g0x0 ur hs y1 y3 cm lmu p5 z
     ·exact _P fun z=>FQ.f18 _k29 5 y2 y p7 ie k9 u9 p4 un k3 k2 g0x0 ur hs y6 y3 y1 cm p5 z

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
   ·exact False.elim (FQ.f8 _k7 3 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 4 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o5 wax2 z
   ·obtain ⟨y3,o2⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases step53 r (230) with y6|y6
    ·rcases splitGap53 h.q.hp (by decide) (114) with y1|y1
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y1 h.q.he.2)
     ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg y1 y6)
    ·rcases h.uCases with y1|⟨y1,o0,o4,o3,m8⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with y9|y9
      ·rcases h.vCases with y8|⟨y8,w3,m2,m5,m9,x4⟩
       ·exact _P fun z=>FQ.f17 _k21 14 wax0 high.eq y6 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg o2 wax1 y9 y8 y1 z
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 wax0 high.eq w3 hg m5 y9 h.q.he.2)
      ·rcases step53 k (141) with y8|y8
       ·exact _P fun z=>FQ.f16 _k14 23 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos o2 wax1 y9 y8 y1 z
       ·exact _P fun z=>FQ.f16 _k15 0 wax0 g0x0 y8 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos o2 wax1 y9 h.bi y1 z
     ·rcases step53 k (141) with y9|y9
      ·rcases step53 e (0) with y8|y8
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 hg o4 y9 y8)
       ·exact _P fun z=>FQ.f17 _k21 15 wax0 high.eq y8 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o0 hg o4 o2 wax1 y9 um z
      ·rcases h.fix with y8|⟨y8,w3,m2⟩
       ·exact False.elim (FQ.f1 _k0 0 o0 y8)
       ·rcases h.cash67 with y5|⟨y5,w6⟩
        ·exact False.elim (FQ.f1 _k0 0 o0 y5)
        ·rcases step53 r (232) with w0|w0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 wax0 high.eq y9 hg o4 w0)
         ·exact _P fun z=>FQ.f17 _k21 16 wax0 g0x0 high.eq y9 w0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos o2 wax1 w6 h.bi w3 um z
   ·obtain ⟨y3,o2,o5,o9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k21 17 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg o9 wax3 z
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (89) with y6|y6
    ·exact _P fun z=>FQ.f17 _k21 18 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.pay.pos hg wax2 o5 y6 z
    ·rcases h.uCases with y1|⟨y1,o0,o4,o3,m8⟩
     ·rcases h.highCash64 high with ⟨y9,o8⟩|y9|⟨y9,o8,w1,w7⟩|⟨y9,o8,w1,w7⟩
      ·rcases splitGap53 h.modT (by decide) (0) with y8|y8
       ·exact False.elim (FQ.f2 _k1 3 y9 y8 y1)
       ·rcases step53 k (166) with y5|y5
        ·exact _P fun z=>FQ.f16 _k15 1 wax0 g0x0 h.so ie h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 o5 y6 y8 y5 y1 z
        ·exact _P fun z=>FQ.f16 _k15 2 wax0 g0x0 y5 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o5 y6 y8 h.bi y1 z
      ·exact _P fun z=>FQ.f17 _k21 19 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o5 y6 h.bi y9 y1 z
      ·exact _P fun z=>FQ.f17 _k21 20 wax0 high.eq h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos o8 hg wax2 o5 h.bi y1 z
      ·exact _P fun z=>FQ.f17 _k21 21 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc hg wax2 o5 w1 y1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k21 22 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos o0 hg o4 wax2 o5 h.bi um z
   ·rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
    ·rcases h.cash67 with y6|⟨y6,o1⟩
     ·exact False.elim (FQ.f1 _k0 0 y3 y6)
     ·obtain ⟨y1,o0,o4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with y9|y9
      ·rcases splitGap53 h.modT (by decide) (87) with y8|y8
       ·rcases step53 r (170) with y5|y5
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg y5)
        ·rcases h.vCases with w0|⟨w0,x0,u0,u1,x1,u2⟩
         ·exact _P fun z=>FQ.f17 _k21 23 wax0 g0x0 high.eq lm h.pay.floor y5 av h.cz wax1 h.q.hc o4 wax2 o1 y8 y9 h.bi w0 z
         ·exact False.elim (FQ.f1 _k0 0 y3 x1)
       ·rcases step53 r (170) with y5|y5
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg y5)
        ·rcases h.vCases with w0|⟨w0,x0,u0,u1,x1,u2⟩
         ·rcases h.uCases with w4|⟨w4,u6,u3,u7,u8⟩
          ·exact _P fun z=>FQ.f17 _k22 0 wax0 g0x0 high.eq lm h.pay.floor y5 h.q.hv.2 h.cz wax1 h.q.hc o4 wax2 o1 y9 h.bi w0 w4 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 6 lm h.q.hv.2 h.q.hv.1 hg u3 y9 h.q.he.2)
         ·exact False.elim (FQ.f2 _k1 4 un y8 x1)
      ·rcases h.uCases with y8|⟨y8,w3,m2,m5,m9⟩
       ·rcases step53 p (304) with y5|y5
        ·rcases step53 T (340) with w0|w0
         ·rcases step53 k (213) with w4|w4
          ·exact False.elim (FQ.f11 _k9 7 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 o1 w4 y5 w0)
          ·exact _P fun z=>FQ.f17 _k22 1 wax0 g0x0 high.eq h.pay.floor w4 ie h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 o1 h.bi w0 y8 y5 z
         ·rcases step53 k (213) with w4|w4
          ·exact _P fun z=>FQ.f17 _k22 2 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 y9 high.w5 o1 h.bi w4 y8 z
          ·exact _P fun z=>FQ.f17 _k22 3 wax0 g0x0 high.eq h.pay.floor w4 ie h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 y9 o1 h.bi y8 y5 z
        ·rcases step53 k (213) with w0|w0
         ·exact _P fun z=>FQ.f17 _k22 4 wax0 g0x0 high.eq y5 ie h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 y9 high.w5 o1 h.bi w0 y8 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with w4|w4
          ·exact _P fun z=>FQ.f18 _k29 6 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o4 wax2 y9 o1 w4 h.bi ay y8 z
          ·rcases step53 T (347) with w8|w8
           ·exact _P fun z=>FQ.f18 _k29 7 wax0 g0x0 high.eq w0 ie h.q.hi h.cz wax1 h.q.hc o4 wax2 w4 y9 o1 ya h.bi w8 y8 z
           ·exact _P fun z=>FQ.f18 _k29 8 wax0 g0x0 high.eq h.pay.floor w0 w8 ie h.q.hi h.cz wax1 h.q.hc o4 wax2 w4 y9 ya h.bi y8 z
       ·rcases step53 k (213) with y5|y5
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with w0|w0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 8 wax0 high.eq g0x0 lm ie h.q.hv.1 y9 w0 y5 ay)
         ·rcases step53 r (172) with w4|w4
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 9 lm ie h.q.hv.1 hg w0 y9 ya w4)
          ·exact _P fun z=>FQ.f17 _k22 5 wax0 g0x0 high.eq h.pay.floor w4 ie h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 high.w5 o1 h.bi y5 um z
        ·rcases step53 r (172) with w0|w0
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 10 wax0 high.eq y5 hg m2 w0)
         ·rcases splitGap53 h.q.hp (by decide) (86) with w4|w4
          ·exact _P fun z=>FQ.f17 _k22 6 wax0 g0x0 high.eq h.pay.floor w0 y5 uv h.q.hi h.cz wax1 h.q.hc y8 o4 wax2 o1 w4 h.bi z
          ·exact _P fun z=>FQ.f17 _k22 7 wax0 g0x0 high.eq h.pay.floor y5 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc y8 o4 wax2 w4 o1 h.bi z
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (85) with y1|y1
     ·rcases step53 r (170) with y9|y9
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 11 high.eq lm h.q.hv.2 o2 h.q.hv.1 h.q.ha hg y9)
      ·exact _P fun z=>FQ.f17 _k22 8 wax0 g0x0 high.eq y9 h.q.hv.2 h.cz wax1 h.q.hc o7 wax2 ut o5 o9 y1 h.bi y3 high.w2 z
     ·rcases h.highCash64 high with ⟨y9,o8⟩|y9|⟨y9,o8,w1,w7⟩|⟨y9,o8,w1,w7⟩
      ·exact False.elim (FQ.f1 _k0 0 y9 y3)
      ·exact _P fun z=>FQ.f17 _k22 9 wax0 g0x0 high.eq ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o7 wax2 y1 ut o9 h.bi y3 y9 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
       ·exact False.elim (FQ.f2 _k1 5 o8 y8 ay)
       ·rcases step53 p (829) with y5|y5
        ·rcases h.vCases with w0|⟨w0,x0,u0,u1,x1,u2⟩
         ·exact _P fun z=>FQ.f17 _k22 10 wax0 g0x0 high.eq ie o2 h.cz wax1 h.q.hc o7 wax2 y1 ut w7 h.bi y3 w0 y5 z
         ·exact False.elim (FQ.f1 _k0 2 x0 o8)
        ·exact _P fun z=>FQ.f17 _k22 11 wax0 g0x0 high.eq y5 ie o2 h.q.hi h.cz wax1 h.q.hc o8 o7 wax2 y1 ut h.bi y3 z
      ·exact _P fun z=>FQ.f17 _k22 12 wax0 g0x0 high.eq ie o2 h.q.hi h.cz wax1 h.q.hc o7 wax2 y1 ut o5 w7 h.bi y3 z
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y1|⟨y1,o0,o4,o3,m8,x2⟩
     ·rcases step53 k (213) with y9|y9
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 wax0 high.eq g0x0 lm o2 y1 y9 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k22 13 wax0 high.eq y9 h.q.hi h.cz wax1 h.q.hc o2 hg o7 wax2 ut o5 o9 h.bi y3 y1 z
     ·exact False.elim (FQ.f6 _k5 0 y1 o0 h.q.hi o5 h.q.he.2 high.w2)
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 14 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o7 wax2 ut o2 o9 h.bi y3 z
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k22 14 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o7 wax2 ut o2 o9 h.bi y3 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
     ·rcases h.cash67 with y6|⟨y6,o1⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y6)
      ·obtain ⟨y1,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       rcases splitGap53 h.q.hp (by decide) (85) with y9|y9
       ·exact _P fun z=>FQ.f17 _k22 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc o0 y7 wax0 o1 y9 h.bi high.w2 z
       ·rcases h.uCases with y8|⟨y8,w3,m2,m5,m9⟩
        ·exact _P fun z=>FQ.f17 _k22 16 g0x0 high.eq lm h.pay.floor ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o0 y7 y9 wax0 o1 h.bi y8 z
        ·rcases step53 k (277) with y5|y5
         ·exact _P fun z=>FQ.f17 _k22 17 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc o0 y7 y9 high.w5 wax0 o1 h.bi y5 um z
         ·exact _P fun z=>FQ.f17 _k22 18 eq7 g0x0 high.eq h.pay.floor y5 uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y8 m2 o0 y7 o1 h.bi z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (85) with y1|y1
      ·exact _P fun z=>FQ.f17 _k22 19 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc o1 y7 ut wax0 o9 y1 h.bi y3 high.w2 z
      ·exact _P fun z=>FQ.f17 _k22 20 g0x0 high.eq ie h.q.hL o2 h.q.hi h.cz h.q.he.1 h.q.hc o1 y7 y1 ut wax0 o9 h.bi y3 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 21 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o2 o1 y7 ut high.w5 wax0 o9 h.bi y3 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 22 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o1 y7 ut wax0 o2 o9 h.bi y3 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k22 22 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o1 y7 ut wax0 o2 o9 h.bi y3 z
    ·rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
     ·rcases h.cash67 with y6|⟨y6,o1⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y6)
      ·obtain ⟨y1,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k22 23 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 o0 ge8 o1 h.bi high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 0 g0x0 high.eq ie h.q.hL o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o9 h.bi y3 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 1 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o2 wax1 o1 ut high.w5 ge8 o9 h.bi y3 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k23 2 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y3|⟨y3,o2⟩|y3
   ·exact _P fun z=>FQ.f17 _k23 3 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y y3 z
   ·exact _P fun z=>FQ.f17 _k23 4 y3 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz o2 h.q.hv.1 h.q.he.1 h.pay.pos y2 y z
   ·rcases h.mains60 high with ⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6,m6⟩|⟨y6,o1,o7,o6,m6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·exact _P fun z=>FQ.f17 _k23 5 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 y2 y y3 o0 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 6 g0x0 high.eq g0x1 ie h.q.hL o1 h.cz h.q.hv.1 h.q.he.1 y2 y y3 ut o6 h.bi y6 high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 7 g0x0 g0x1 lm ie h.q.hL h.q.hi h.cz o1 y2 y y3 ut high.w5 o6 h.bi y6 high.w2 z
    ·exact _P fun z=>FQ.f17 _k23 8 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y3 ut o1 o6 h.bi y6 z
    ·exact _P fun z=>FQ.f17 _k23 8 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 y2 y y3 ut o1 o6 h.bi y6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y3|⟨y3,o2,o5⟩|y3
   ·exact _P fun z=>FQ.f17 _k23 9 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 y3 z
   ·exact _P fun z=>FQ.f17 _k23 10 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz o2 h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f17 _k23 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.he.1 y2 y y3 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k23 12 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x0 g0x1 h.bi high.w2 z
theorem cashG128x68pba7eeb91ab:MixRules62 .psi 128 ⟨1634494341,1208885142,-1734954671,336017154,1038957533,-1374958687,-246754605,0,27748842,5000,27934555,40718399,-561942521,100,55504641,0,26109764⟩ 17490347:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y0,y4,m0,m7⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩
  ·rcases compatibleZero67x0 (mix) y0 (by decide) with ⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩
   ·exact _P fun z=>FQ.f15 _k11 5 y0 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz y4 m7 o9 un h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f15 _k11 6 y0 ezr erz ue kwz h.q.hi h.pay.pole.1 y4 m7 un h.q.hc h.pay.pos o9 w9 h.bi z
  ·rcases h.fix with y3|⟨y3,o2,o5⟩
   ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·exact _P fun z=>FQ.f16 _k15 3 y0 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc o1 y4 ut rb h.bi y3 h.limit o0 z
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y3)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·exact _P fun z=>FQ.f16 _k15 4 y0 ez o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y9 z
      ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
      ·exact _P fun z=>FQ.f16 _k15 6 y0 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit re z
      ·exact _P fun z=>FQ.f16 _k15 7 y0 h.q.hv.2 o4 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 z
      ·exact _P fun z=>FQ.f16 _k15 8 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit re z
      ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
     ·rcases h.zero66 with y9|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y3)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67 with y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y3)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k15 10 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 y8 z
        ·exact _P fun z=>FQ.f16 _k15 11 y0 ezr erz h.q.hL w6 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k15 12 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k15 13 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 y9 z
        ·exact _P fun z=>FQ.f16 _k15 14 y0 ezr erz h.q.hL y5 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 y9 z
       ·exact _P fun z=>FQ.f16 _k15 15 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 16 y0 h.q.hv.2 erz h.q.hL w3 y8 h.cz h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit y9 z
       ·exact _P fun z=>FQ.f16 _k15 17 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y9 z
       ·exact _P fun z=>FQ.f16 _k15 18 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit y9 z
       ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
      ·exact _P fun z=>FQ.f16 _k15 19 y0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o1 y4 o3 h.bi y9 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k15 20 y0 ez h.q.hv.2 o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 z
     ·rcases h.noGPay with y9|⟨y9,o8⟩|y9
      ·exact False.elim (FQ.f8 _k7 5 y0 y9 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
      ·exact False.elim (FQ.f1 _k0 0 y9 y3)
      ·rcases h.zero67 with y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y3)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k15 21 y0 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 y5 z
        ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k15 22 y0 ez erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k15 23 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
        ·exact _P fun z=>FQ.f16 _k16 0 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 1 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y3)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k16 2 y0 ezr erz h.q.hL w3 y8 h.cz h.q.hr h.q.hc o1 y4 ut h.bi y3 y5 re z
        ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 4 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
        ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 6 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 hz.hw z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y3)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k16 7 y0 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y5 re z
        ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 8 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 hz.hw z
        ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y3)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k16 9 y0 ezr erz h.q.hL y8 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y5 re z
        ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k16 4 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
        ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
        ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
     ·rcases h.zero67 with y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y3)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·exact _P fun z=>FQ.f16 _k16 10 y0 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 y8 z
       ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 6 y0 h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit re z
       ·exact _P fun z=>FQ.f16 _k16 11 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
       ·exact _P fun z=>FQ.f16 _k16 0 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 1 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·exact _P fun z=>FQ.f16 _k16 12 y0 ezr erz h.q.hL o8 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc o1 y4 o3 h.bi y8 z
       ·exact _P fun z=>FQ.f16 _k15 15 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 13 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
       ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
      ·exact _P fun z=>FQ.f16 _k16 14 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·exact _P fun z=>FQ.f16 _k16 15 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 re z
       ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 13 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
       ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
      ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y3)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·exact _P fun z=>FQ.f16 _k16 16 y0 ezr erz h.q.hL y9 h.cz h.q.hr h.q.hc o1 y4 ut o3 h.bi y3 y8 re z
       ·exact _P fun z=>FQ.f16 _k15 5 y0 ez erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 3 y0 ez h.q.hv.2 erz h.q.hL w3 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k16 13 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut o3 h.bi y3 z
       ·exact _P fun z=>FQ.f16 _k16 5 y0 ez h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.hc o1 y4 ut h.bi y3 h.limit z
       ·exact _P fun z=>FQ.f16 _k15 9 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 ut h.bi y3 h.limit z
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·exact False.elim (FQ.f1 _k0 0 y1 y3)
     ·exact _P fun z=>FQ.f16 _k16 17 y0 ezr ez h.q.hv.2 h.q.hL h.q.hv.1 h.q.hc o1 y4 o7 ut rb h.bi y3 h.limit o0 z
     ·exact _P fun z=>FQ.f16 _k16 18 y0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o1 y4 o7 ut o3 h.bi y3 h.limit z
     ·exact _P fun z=>FQ.f16 _k16 19 y0 ezr ez erz h.q.hL h.pay.pole.1 h.q.hv.1 un h.q.hc o1 y4 o7 o3 h.bi h.limit h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k16 20 y0 ez h.q.hv.2 o4 erz h.q.hL h.q.hv.1 h.q.hr h.q.hc o1 y4 o7 ut o3 h.bi y3 z
     ·exact _P fun z=>FQ.f16 _k16 21 y0 ezr ez h.q.hL h.q.hi un h.q.hc o1 y4 o7 rb o3 h.bi y3 h.limit h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k16 22 y0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 un h.q.hc o1 y4 o7 o3 h.bi h.limit h.q.he.2 z
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y1,o0⟩|⟨y1,o0,o4⟩
     ·rcases splitGap53 h.modT (by decide) (66) with y9|y9
      ·exact _P fun z=>FQ.f16 _k16 23 y0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o1 y9 h.bi z
      ·exact _P fun z=>FQ.f16 _k17 0 y0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr un h.q.hc o0 y4 y9 h.bi z
     ·exact _P fun z=>FQ.f16 _k17 1 y0 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 o4 o1 h.bi z
  ·rcases h.noGPay with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f8 _k7 6 y0 y3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 2 y0 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 o1 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y6,o1⟩|⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·obtain ⟨y9,o8⟩:=compatibleZero67x2 (mix) y0 (by decide)
      exact _P fun z=>FQ.f16 _k17 3 y0 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 y4 o0 y3 az h.bi hz.hw z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 4 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 y3 h.bi h.limit o1 h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 5 y0 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o0 y4 ut o6 h.bi y6 h.limit z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 6 y0 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o0 y4 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 7 y0 ez h.q.hv.2 o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o0 y4 ut o6 h.bi y6 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 8 y0 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 y3 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x2 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 9 y0 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o0 y4 o6 h.bi h.limit h.q.he.2 z
  ·rcases h.noGPay with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f8 _k7 7 y3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 y0 az hz.hw)
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 10 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o0 y0 o1 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨y6,o1⟩|⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·obtain ⟨y9,o8⟩:=compatibleZero67x3 (mix) y0 (by decide)
      exact _P fun z=>FQ.f16 _k17 11 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o8 y0 o0 y3 az h.bi hz.hw z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 12 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 y3 h.bi h.limit o1 h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 13 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 o0 ut y0 o6 h.bi y6 h.limit z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 14 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc y4 o0 y0 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 15 ez h.q.hv.2 o7 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc y4 o0 ut y0 o6 h.bi y6 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 16 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 y3 o6 h.bi h.limit h.q.he.2 z
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 17 ezr ez erz h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc y4 o0 y0 o6 h.bi h.limit h.q.he.2 z
  ·rcases compatibleZero67x4 (mix) y0 (by decide) with ⟨y3,o2,o5⟩|⟨y3,o2,o5⟩|⟨y3,o2⟩
   ·exact _P fun z=>FQ.f15 _k11 7 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 8 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o2 o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 9 ez o2 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut y4 y3 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,m0⟩|⟨y0,y4,m0⟩|⟨y0,y4⟩
  ·rcases hf with y3|y3
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·rcases h.fix with y1|⟨y1,o0,o4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with y9|y9
      ·rcases step53 p (5069) with y8|y8
       ·rcases step53 w (-1286) with y5|y5
        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 h.pay.floor h.q.hv.2 ie h.q.hv.1 h.q.ha h.q.hK y5 y8)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with w0|w0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 y5 h.q.hv.2 h.q.hv.1 w0 h.q.hK y9 h.q.he.2)
         ·exact _P fun z=>FQ.f17 _k23 13 h.pay.floor y4 o1 h.q.hv.2 av h.q.hL h.cz hg w0 ut h.q.hK y3 cm y9 h.bi y1 h.q.he.2 z
       ·rcases step53 w (-1286) with y5|y5
        ·rcases step53 p (5073) with w0|w0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 15 lf h.q.hv.2 h.q.hv.1 h.q.hK y9 uk h.q.he.2 y5 w0 y1)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with w4|w4
          ·exact _P fun z=>FQ.f16 _k17 18 y4 o1 lf h.q.hv.2 h.q.hL h.cz hg ut w4 h.q.hK y3 cm y9 h.bi y1 h.q.he.2 z
          ·exact _P fun z=>FQ.f16 _k17 19 y4 o1 lf h.q.hv.2 h.q.hL h.cz hg w4 ut y3 cm y9 h.bi y1 h.q.he.2 y5 z
        ·rcases splitMultiple53 hb0 (by decide) (-49) with w0|w0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 14 y5 h.q.hv.2 h.q.hv.1 w0 h.q.hK y9 h.q.he.2)
         ·exact _P fun z=>FQ.f16 _k17 20 y8 y4 o1 h.q.hv.2 h.q.hL h.cz hg w0 ut h.q.hK y3 cm y9 h.bi y1 h.q.he.2 z
      ·rcases h.bucket hg with y8|⟨y8,w3⟩|⟨y8,w3⟩|⟨y8,w3⟩
       ·exact _P fun z=>FQ.f17 _k23 14 y8 h.pay.floor y4 o1 lf h.q.hv.2 av uv h.q.hL h.cz un h.q.hc y9 h.q.hK h.bi y1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k23 15 y8 w3 h.pay.floor y4 o1 lf h.q.hv.2 av uv h.q.hL h.cz ut h.q.hK y3 h.bi y1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k23 16 y8 h.pay.floor y4 o1 lf h.q.hv.2 av uv h.q.hL h.cz w3 ut h.q.hK y3 h.bi y1 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k23 17 h.pay.floor y4 o1 lf h.q.hv.2 av uv h.q.hL h.cz ut y8 w3 h.q.hK y3 h.bi y1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k23 18 h.pay.floor y4 o1 o4 h.q.hv.2 h.q.hL h.cz h.q.ha h.pay.pos hg h.q.hK y3 cm h.bi o0 uk h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k17 21 y4 h.so ie uv h.q.hL y6 h.pay.pole.1 h.cz h.pay.pos hg o7 ut y3 cm h.bi h.q.he.2 z
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k23 19 y4 o1 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y0 cm h.bi h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k23 20 y4 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg o7 y0 cm h.bi h.q.he.2 z
  ·rcases hf with y3|y3
   ·rcases h.far1 hg more y0 with y6|y6
    ·obtain ⟨y1,o0,o4⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
     exact _P fun z=>FQ.f16 _k17 22 y0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg y4 o4 ut y3 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 3 y1 y6)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k17 23 y0 o0 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w1 y6 ut y3 h.bi h.q.he.2 z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k18 0 y0 y1 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w1 o0 ut y3 h.bi h.q.he.2 z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k18 1 y0 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos y4 w1 ut y1 o0 y3 h.bi h.q.he.2 z
   ·rcases h.far1 hg more y0 with y6|y6
    ·obtain ⟨y1,o0,o4⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
     exact _P fun z=>FQ.f17 _k23 21 y0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg y4 o4 cm h.bi h.q.he.2 z
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 3 y1 y6)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k23 22 y0 o0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w1 y6 h.bi h.q.he.2 z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k23 23 y0 y1 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w1 o0 h.bi h.q.he.2 z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k24 0 y0 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos y4 w1 y1 o0 h.bi h.q.he.2 z
  ·rcases id hp with y3|⟨y3,o2⟩|y3
   ·exact False.elim (FQ.f3 _k2 3 y0 y3)
   ·rcases compatibleFar67x2 (costs53 mix hp) y0 (by decide) with ⟨y6,o1,o7⟩|⟨y6,o1⟩
    ·exact _P fun z=>FQ.f16 _k18 2 her h.so uv h.q.hi h.pay.pole.1 h.cz o2 un h.pay.pos o7 y0 m0 cm h.bi gr h.q.he.2 z
    ·exact False.elim (FQ.f3 _k2 4 y3 y6)
   ·rcases compatibleFar67x2 (costs53 mix hp) y0 (by decide) with ⟨y6,o1,o7⟩|⟨y6,o1⟩
    ·exact False.elim (FQ.f3 _k2 4 y6 y3)
    ·exact _P fun z=>FQ.f17 _k24 1 h.pay.floor her ie av uv h.q.hL h.b0 h.pay.pole.1 h.cz o1 y3 m0 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x3 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k24 2 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz m0 o2 y0 cm h.bi gr h.q.he.2 hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x4 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k24 3 h.pay.floor her h.q.hv.2 av uv h.q.hL h.b0 h.pay.pole.1 h.cz y4 o2 y0 cm h.bi gr h.q.he.2 hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u9:=h.pay.pole.1;have k2:=h.pay.pos;have k4:=h.q.he.2;have k5:=h.q.hv.1;have k7:=h.q.hc;have k9:=h.q.hi;have p1:=h.q.ha;have p4:=h.cz;have p5:=h.bi;have p7:=h.so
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
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 9 p7 av k9 u9 p4 hL p1 k5 k7 k2 hg o0 wax1 hs y3 p5 y1 k4 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 4 p7 ie uv k9 p4 hL k7 k2 hg o8 wax1 ut hs y3 p5 y9 k4 z
     ·obtain ⟨y9,o8⟩:=eqn2
      exact False.elim (FQ.f2 _k1 6 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 10 p7 av k9 u9 p4 p1 k5 k7 k2 hg o3 wax1 wax3 hs y3 p5 y1 k4 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 5 p7 ie uv k9 p4 k7 k2 hg w7 wax1 wax3 ut hs y3 p5 y9 k4 z
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 7 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 11 p7 av k9 u9 p4 p1 k5 k7 k2 hg o3 wax1 hs y3 wax3 p5 y1 k4 z
    ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact _P fun z=>FQ.f17 _k24 6 g0x0 p7 ie uv k9 p4 k7 k2 w7 wax1 ut hs wax3 y3 p5 y6 k4 z
     ·obtain ⟨y9,o8,w1,w7⟩:=eqn2
      exact False.elim (FQ.f2 _k1 8 hg o1 y9)
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 12 g0x0 p7 av ue k9 u9 p4 un k7 k2 rv hs y3 o4 wax2 lmu2 p5 k4 z
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
     ·rcases step53 w (0) with y8|y8
      ·exact _P fun z=>FQ.f16 _k18 3 g0x0 hk ue k9 u9 p4 k7 k2 wax0 o4 wax2 p5 y9 uk re y8 z
      ·rcases h.uCases with y5|⟨y5,w6,x3,u4,u5⟩
       ·rcases step53 i (0) with w0|w0
        ·exact _P fun z=>FQ.f16 _k18 4 g0x0 y8 p7 u9 p4 k5 k7 k2 hs wax0 o4 wax2 w0 p5 y5 k4 z
        ·exact _P fun z=>FQ.f16 _k18 5 g0x0 hk w0 p7 u9 p4 k7 k2 wax0 o4 wax2 p5 y9 y5 k4 re z
       ·rcases h.cash67 with w0|⟨w0,x0⟩
        ·exact False.elim (FQ.f1 _k0 0 w6 w0)
        ·exact _P fun z=>FQ.f17 _k24 7 g0x0 hk h.q.hv.2 ue p4 k7 k2 y5 x3 wax0 o4 wax2 x0 p5 y9 uk k4 z
     ·have vr:=hv y9
      rcases nearDiv53 nuq2 with y8|⟨y8,w3⟩
      ·exact _P fun z=>FQ.f17 _k24 8 g0x0 y9 p7 h.q.hv.2 u9 p4 k7 k2 hs wax0 o4 wax2 y3 p5 y8 m3 k4 z
      ·rcases splitGap53 h.q.hp (by decide) (0) with y5|y5
       ·exact False.elim (FQ.f2 _k1 9 vr y5 k4)
       ·exact _P fun z=>FQ.f16 _k18 6 g0x0 y9 p7 k9 u9 p4 k7 k2 y5 hs wax0 o4 wax2 p5 m3 k4 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y3|y3
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k30 4 y2 y p7 av k9 u9 p4 hL p1 k5 k2 g0x0 hs y3 y6 cm lmu2 p5 k4 z
    ·exact _P fun z=>FQ.f19 _k30 5 y2 y p7 av k9 u9 p4 un k2 g0x0 rv hs y3 y6 cm lmu2 p5 k4 re z
   ·rcases nearDiv53 nuq2 with y6|⟨y6,o1⟩
    ·rcases nu with y1|y1
     ·exact _P fun z=>FQ.f19 _k30 6 y2 y p7 av k9 u9 p4 p1 k5 k2 g0x0 hs y1 y3 cm lmu p5 y6 k4 z
     ·exact _P fun z=>FQ.f18 _k29 13 y2 y p7 ie uv u9 p4 k2 g0x0 ut hs y3 y1 cm lmu2 p5 y6 k4 z
    ·rcases nu with y1|y1
     ·exact _P fun z=>FQ.f19 _k30 7 y2 y p7 av ue k9 u9 p4 p1 un k2 g0x0 hs y1 o1 cm lmu p5 k4 z
     ·exact _P fun z=>FQ.f18 _k29 14 y2 y p7 uv ue k9 p4 k2 g0x0 rv ut hs y6 o1 y1 cm p5 k4 z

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
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k24 9 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o5 wax2 ut h.q.he.2 z
   ·obtain ⟨y3,o2⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with y6|⟨y6,o1,o7,o6,m6⟩
    ·rcases step53 r (115) with y1|y1
     ·rcases step53 i (0) with y9|y9
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 16 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg y9 y1)
      ·rcases step53 r (114) with y8|y8
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 17 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y8)
       ·rcases step53 k (69) with y5|y5
        ·exact False.elim (FQ.f6 _k5 1 wax0 y8 h.so h.q.hv.2 h.b0 h.q.hv.1 y5)
        ·exact _P fun z=>FQ.f16 _k18 7 y3 g0x0 y9 y8 y5 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.pay.pos o2 wax1 h.bi y6 h.q.he.2 z
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases h.highCash64 high with ⟨y8,w3⟩|y8|⟨y8,w3,m2,m5⟩|⟨y8,w3,m2,m5⟩
       ·exact _P fun z=>FQ.f16 _k18 8 wax0 g0x0 y1 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos y8 o2 wax1 h.bi y9 y6 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k24 10 wax0 g0x0 high.eq y1 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos o2 wax1 h.bi y8 y9 y6 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k24 11 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg w3 o2 wax1 h.bi y9 y6 h.q.he.2 z
       ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 hg m2 h.q.he.2)
      ·rcases step53 r (116) with y8|y8
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 wax0 high.eq o8 hg w7 y8)
       ·exact _P fun z=>FQ.f17 _k24 12 wax0 g0x0 o8 y9 high.eq y8 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos o2 wax1 h.bi y6 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k24 13 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg o1 o7 o2 wax1 h.bi um h.q.he.2 z
   ·obtain ⟨y3,o2,o5,o9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k24 14 wax0 high.eq h.so av la h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o9 wax3 ut h.q.he.2 z
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with y6|⟨y6,o1,o7,o6,m6⟩
    ·rcases splitGap53 h.q.hp (by decide) (44) with y1|y1
     ·exact _P fun z=>FQ.f17 _k24 15 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg wax2 o5 y1 y6 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k24 16 wax0 g0x0 high.eq h.so uv la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 o5 y1 y6 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k24 17 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos hg o1 o7 wax2 o5 h.bi um h.q.he.2 z
   ·rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
    ·rcases h.cash67 with y6|⟨y6,o1⟩
     ·exact False.elim (FQ.f1 _k0 0 y3 y6)
     ·obtain ⟨y1,o0,o4,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases splitGap53 h.modT (by decide) (46) with y8|y8
       ·exact _P fun z=>FQ.f17 _k24 18 wax0 g0x0 high.eq lm h.pay.floor av h.cz wax1 h.q.ha h.q.hc o4 wax2 o1 y8 h.bi y9 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k24 19 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.cz wax1 h.q.hv.1 h.q.hc o4 wax2 y8 h.bi h.q.he.2 high.w2 z
      ·exact False.elim (FQ.f1 _k0 0 y3 m4)
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with y1|y1
     ·exact _P fun z=>FQ.f17 _k24 20 wax0 g0x0 high.eq h.q.hv.2 o2 h.cz wax1 h.q.hv.1 h.q.hc o7 wax2 ut o5 o9 h.bi y3 y1 z
     ·exact _P fun z=>FQ.f17 _k24 21 wax0 g0x0 high.eq y1 av h.pay.pole.1 h.cz wax1 un h.q.hc o7 wax2 o5 o9 h.bi h.q.he.2 high.w2 z
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with y1|⟨y1,o0,o4,o3,m8,x2⟩
     ·exact _P fun z=>FQ.f17 _k24 22 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc o2 o7 wax2 ut o9 h.bi y3 y1 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 0 y1 o0 h.q.hi o5 h.q.he.2 high.w2)
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k24 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc o7 wax2 ut o2 o9 h.bi y3 h.q.he.2 z
    ·obtain ⟨y6,o1,o7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact _P fun z=>FQ.f17 _k25 0 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc o7 wax2 ut o2 o9 h.bi y3 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
     ·rcases h.cash67 with y6|⟨y6,o1⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y6)
      ·obtain ⟨y1,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k25 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc o0 y7 wax0 o1 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 2 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc o1 y7 ut wax0 o5 o9 h.bi y3 h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 3 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc o1 y7 ut high.w5 wax0 o9 h.bi y3 h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 4 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc o1 y7 ut wax0 o2 o9 h.bi y3 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 5 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc o1 y7 ut wax0 o2 o9 h.bi y3 h.q.he.2 z
    ·rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
     ·rcases h.cash67 with y6|⟨y6,o1⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y6)
      ·obtain ⟨y1,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k25 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 o0 ge8 o1 h.bi h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 7 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o1 ut ge8 o5 o9 h.bi y3 h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 8 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc wax1 o1 ut high.w5 ge8 o9 h.bi y3 h.q.he.2 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 h.q.he.2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k25 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y3|⟨y3,o2⟩|y3
   ·exact _P fun z=>FQ.f17 _k25 10 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y ut y3 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k25 11 y3 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz o2 h.q.hv.1 h.pay.pos y2 y ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6,m6⟩|⟨y6,o1,o7,o6,m6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with y8|y8
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha y8 h.q.he.2)
       ·rcases h.uCases with y5|⟨y5,w6,x3,u4,u5⟩
        ·rcases step53 T (99) with w0|w0
         ·rcases splitGap53 h.modT (by decide) (24) with w4|w4
          ·rcases step53 p (30) with w8|w8
           ·rcases step53 b (0) with m1|m1
            ·exact _P fun z=>FQ.f17 _k25 12 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y y3 y8 o0 w4 m1 y9 y5 w8 z
            ·exact _P fun z=>FQ.f17 _k25 13 g0x0 high.eq g0x1 lm m1 h.q.hL h.cz y2 y y3 y8 o0 w4 h.bi y9 y5 h.q.he.2 z
           ·rcases step53 b (0) with m1|m1
            ·rcases splitGap53 h.modT (by decide) (22) with d10x0|d10x0
             ·exact _P fun z=>FQ.f17 _k25 14 g0x0 high.eq g0x1 lm h.q.hL h.q.hi h.cz y2 y y3 y8 o0 d10x0 m1 y9 y5 h.q.he.2 z
             ·exact _P fun z=>FQ.f17 _k25 15 g0x0 high.eq g0x1 lm h.pay.floor h.q.hL h.cz y2 y y3 y8 d10x0 o0 m1 y9 y5 h.q.he.2 z
            ·exact _P fun z=>FQ.f17 _k25 16 g0x0 high.eq g0x1 lm m1 w8 h.q.hL h.cz y2 y y3 y8 o0 h.bi y9 y5 h.q.he.2 z
          ·exact False.elim (FQ.f2 _k1 10 un w4 w0)
         ·rcases step53 k (180) with w4|w4
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 20 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 y3 w4)
          ·rcases step53 p (27) with w8|w8
           ·rcases step53 b (0) with m1|m1
            ·exact _P fun z=>FQ.f17 _k25 17 g0x0 high.eq g0x1 lm h.pay.floor w4 w0 h.q.hL h.cz y2 y y8 m1 y9 y5 h.q.he.2 w8 z
            ·exact _P fun z=>FQ.f17 _k25 18 g0x0 high.eq g0x1 lm h.pay.floor m1 w4 h.q.hL h.cz y2 y y8 o0 h.bi y9 y5 h.q.he.2 z
           ·exact _P fun z=>FQ.f17 _k25 19 g0x0 high.eq g0x1 lm h.pay.floor w8 w0 h.q.hL h.cz y2 y y3 y8 h.bi y9 y5 h.q.he.2 z
        ·rcases splitGap53 h.q.hp (by decide) (85) with w0|w0
         ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 g0x0 lm h.q.hv.2 h.q.hv.1 x3 w0 h.q.he.2)
         ·exact _P fun z=>FQ.f17 _k25 20 g0x0 high.eq g0x1 h.pay.floor h.q.hv.2 ie h.q.hL h.cz y2 y y3 w0 high.w5 o0 h.bi y9 um z
      ·exact False.elim (FQ.f1 _k0 0 y6 m4)
    ·rcases splitGap53 h.q.hp (by decide) (84) with y1|y1
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha y1 h.q.he.2)
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases step53 a (0) with y8|y8
       ·exact _P fun z=>FQ.f17 _k25 21 g0x0 high.eq g0x1 lm h.q.hL h.cz y2 y y3 y1 ut o6 h.bi y6 y8 y9 high.w2 z
       ·rcases step53 p (158) with y5|y5
        ·exact _P fun z=>FQ.f17 _k25 22 g0x0 high.eq g0x1 h.q.hv.2 h.q.hL o1 h.cz h.q.hv.1 y2 y y3 ut o6 h.bi y6 h.q.he.2 y5 z
        ·exact _P fun z=>FQ.f17 _k25 23 g0x0 high.eq g0x1 y8 y5 h.q.hv.2 h.q.hL h.cz y2 y y3 ut o7 h.bi y6 y9 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k26 0 g0x0 o8 y9 high.eq g0x1 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz y2 y y3 o6 h.bi m3 h.q.he.2 high.w2 z
    ·rcases h.vCases with y1|⟨y1,o0,o4,o3,m8,x2⟩
     ·rcases step53 b (0) with y9|y9
      ·rcases step53 i (0) with y8|y8
       ·rcases step53 k (181) with y5|y5
        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 high.eq g0x0 lm o1 y3 y8 y1 y5)
        ·exact _P fun z=>FQ.f17 _k26 1 g0x0 high.eq g0x1 lm y5 h.q.hL h.q.hi h.cz h.q.ha y2 y ut o6 y9 y6 y1 h.q.he.2 z
       ·exact False.elim (FQ.f3 _k2 5 y8 o1 y1 h.q.he.2)
      ·exact False.elim (FQ.f4 _k3 0 y9 o1 h.bi y1 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 0 y1 o0 h.q.hi o7 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k26 2 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.hv.1 y2 y y3 ut o1 o6 h.bi y6 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k26 3 g0x0 high.eq g0x1 lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 y2 y y3 ut o1 o6 h.bi y6 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y3|⟨y3,o2,o5⟩|y3
   ·exact _P fun z=>FQ.f17 _k26 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos y2 y g0x1 ut y3 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k26 5 y3 g0x0 high.eq lm h.so av la h.q.hi h.b0 h.cz o2 h.pay.pos y2 y g0x1 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k26 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha y2 y y3 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k26 7 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos y2 y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashG32x68p0e0e53e45e:MixRules62 .psi 32 ⟨1718283214,1180940685,-1708518186,407884523,945335809,1353204332,-303314041,0,91192342,5000,27539021,39592624,-527983765,100,63321523,0,20029710⟩ 15739381:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨y0,y4,m0,m7⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4⟩
  ·rcases compatibleZero67x0 (mix) y0 (by decide) with ⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩
   ·exact _P fun z=>FQ.f15 _k11 10 ezr erz kwz h.q.hi h.pay.pole.1 h.cz y4 m7 o9 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 11 ezr erz kwz h.q.hi h.pay.pole.1 y4 m7 h.q.hr h.q.he.1 h.q.hc h.pay.pos o9 w9 h.bi uk z
  ·rcases compatibleZero67x1 (mix) y0 (by decide) with ⟨y3,o2⟩|⟨y3,o2,o5⟩
   ·rcases h.noGPay with y6|⟨y6,o1⟩|y6
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·rcases h.cash67 with y9|⟨y9,o8⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y9)
      ·exact _P fun z=>FQ.f16 _k18 9 y0 y6 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o2 y4 o8 h.bi z
     ·exact _P fun z=>FQ.f16 _k18 10 y0 y6 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o2 y4 ut y1 h.limit o0 z
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y1)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·exact _P fun z=>FQ.f16 _k18 11 y0 o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y9 z
      ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 13 y0 h.q.hv.2 erz h.q.hL o8 y9 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 14 y0 h.q.hv.2 o4 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 z
      ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y1)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·exact _P fun z=>FQ.f16 _k18 17 y0 y6 ezr erz h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o2 y4 o3 h.bi y9 z
      ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 19 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
      ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 20 y0 h.q.hv.2 o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y1)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k18 21 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 22 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit y9 z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k18 21 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 0 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k18 21 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k18 21 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y9
       exact False.elim (FQ.f7 _k6 0 y0 y9 y6 h.q.hv.2 o4 h.q.he.1 vr vw)
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y1)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 1 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 22 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit y9 z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 1 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 3 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 1 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 1 y0 y6 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y9
       exact False.elim (FQ.f7 _k6 0 y0 y9 y6 h.q.hv.2 o4 h.q.he.1 vr vw)
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·exact _P fun z=>FQ.f16 _k19 4 y0 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o2 y4 o0 h.bi z
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·rcases h.cash67 with y9|⟨y9,o8⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y9)
      ·exact _P fun z=>FQ.f16 _k19 5 y0 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o8 y6 h.bi z
     ·exact _P fun z=>FQ.f16 _k19 6 y0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc o2 y4 y6 h.bi h.limit o0 z
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y1)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·exact _P fun z=>FQ.f16 _k18 11 y0 o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y9 z
      ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k19 7 y0 ezr h.q.hv.2 erz h.q.hL y9 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k18 14 y0 h.q.hv.2 o4 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 z
      ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
     ·rcases h.zero67plus with y9|y9|y9|y9|⟨y9,o8⟩|y9|y9|y9
      ·exact False.elim (FQ.f1 _k0 0 y9 y1)
      ·exact False.elim (FQ.f3 _k2 0 o0 y9)
      ·exact _P fun z=>FQ.f16 _k19 8 y0 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o2 y4 o3 h.bi y9 z
      ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL o8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 19 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
      ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
     ·exact _P fun z=>FQ.f16 _k18 20 y0 h.q.hv.2 o4 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y1)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 9 y0 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 22 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit y9 z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 10 y0 erz h.q.hL w3 y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 0 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 11 y0 erz h.q.hL y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 12 y0 erz h.q.hL y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 23 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y9
       exact _P fun z=>FQ.f16 _k19 13 y0 o8 y9 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr o2 y4 y6 o3 h.bi m3 z
     ·rcases h.vCases with y9|⟨y9,o8,w1,w7,m4,m3⟩
      ·rcases h.zero67 with y8|y8|y8|⟨y8,w3⟩|y8|y8|y8
       ·exact False.elim (FQ.f1 _k0 0 y8 y1)
       ·exact False.elim (FQ.f3 _k2 0 o0 y8)
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 14 y0 erz h.q.hL y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 22 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit y9 z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 15 y0 erz h.q.hL w3 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 3 y0 h.q.hv.2 erz h.q.hL y8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 16 y0 erz h.q.hL y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
       ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,w6⟩|y5|y5|y5
        ·exact False.elim (FQ.f1 _k0 0 y5 y1)
        ·exact False.elim (FQ.f3 _k2 0 o0 y5)
        ·exact _P fun z=>FQ.f16 _k19 17 y0 erz h.q.hL y8 h.cz h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 y5 y9 z
        ·exact _P fun z=>FQ.f16 _k18 12 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 18 y0 h.q.hv.2 erz h.q.hL w6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 2 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut o3 h.bi y1 z
        ·exact _P fun z=>FQ.f16 _k18 15 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
        ·exact _P fun z=>FQ.f16 _k18 16 y0 h.q.hv.2 erz h.q.hL y5 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut h.bi y1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y9
       exact _P fun z=>FQ.f16 _k19 18 y0 o8 y9 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr o2 y4 o3 h.bi m3 vw z
   ·rcases h.noGPay with y6|⟨y6,o1⟩|y6
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·rcases h.cash67 with y9|⟨y9,o8⟩
      ·exact False.elim (FQ.f1 _k0 0 y1 y9)
      ·exact _P fun z=>FQ.f16 _k19 19 y0 y6 ezr erz h.q.hL h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o2 y4 o5 o8 h.bi z
     ·exact _P fun z=>FQ.f16 _k19 20 y0 y6 h.so h.q.hv.2 h.q.hL h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o2 y4 o5 ut y1 h.limit o0 z
     ·exact _P fun z=>FQ.f16 _k19 21 y0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi y1 h.limit z
     ·exact _P fun z=>FQ.f16 _k19 22 y0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k19 23 y0 h.q.hv.2 o4 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi y1 z
     ·exact _P fun z=>FQ.f16 _k20 0 y0 y6 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc o2 y4 o5 o3 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k20 1 y0 y6 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc o2 y4 o5 o3 h.bi h.limit z
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·exact _P fun z=>FQ.f16 _k20 2 y0 h.pay.floor ezr av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o2 y4 o5 o0 h.bi z
    ·rcases h.zeros60 with ⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩|⟨y1,o0,o4,o3⟩
     ·exact _P fun z=>FQ.f16 _k20 3 y0 ezr o0 h.q.hv.2 erz h.q.hL h.q.ha h.q.hv.1 h.q.he.1 h.q.hc o2 y4 o5 y6 az h.bi z
     ·exact _P fun z=>FQ.f16 _k20 4 y0 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc o2 y4 o5 y6 h.bi h.limit o0 z
     ·exact _P fun z=>FQ.f16 _k19 21 y0 h.q.hv.2 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi y1 h.limit z
     ·exact _P fun z=>FQ.f16 _k19 22 y0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k19 23 y0 h.q.hv.2 o4 erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o5 ut o3 h.bi y1 z
     ·exact _P fun z=>FQ.f16 _k20 5 y0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc o2 y4 o5 y6 o3 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k20 6 y0 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 un h.q.he.1 h.q.hc o2 y4 o5 y6 o3 h.bi h.limit z
  ·obtain ⟨y3,o2⟩:=compatibleZero67x2 (mix) y0 (by decide)
   rcases h.fix with y6|⟨y6,o1,o7⟩
   ·rcases h.noGPay with y1|⟨y1,o0⟩|y1
    ·exact _P fun z=>FQ.f16 _k20 7 y0 y1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o2 y4 ut az h.bi y6 z
    ·exact False.elim (FQ.f1 _k0 0 y1 y6)
    ·exact _P fun z=>FQ.f16 _k20 8 y0 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 ut y1 h.bi y6 z
   ·rcases h.cash67 with y1|⟨y1,o0⟩
    ·exact False.elim (FQ.f1 _k0 0 y6 y1)
    ·exact _P fun z=>FQ.f16 _k20 9 y0 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o2 y4 o0 h.bi z
  ·rcases h.fix with y3|⟨y3,o2,o5⟩
   ·obtain ⟨y6,o1⟩:=compatibleZero67x3 (mix) y0 (by decide)
    exact _P fun z=>FQ.f15 _k11 12 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 o1 ut y0 rb h.bi y3 z
   ·rcases h.cash67 with y6|⟨y6,o1⟩
    ·exact False.elim (FQ.f1 _k0 0 y3 y6)
    ·obtain ⟨y1,o0⟩:=compatibleZero67x3 (mix) y0 (by decide)
     exact _P fun z=>FQ.f16 _k20 10 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc y4 o0 y0 o1 h.bi z
  ·rcases compatibleZero67x4 (mix) y0 (by decide) with ⟨y3,o2,o5⟩|⟨y3,o2,o5⟩|⟨y3,o2⟩
   ·exact _P fun z=>FQ.f15 _k11 13 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 14 h.q.hv.2 uv h.q.hL kwz h.q.he.1 h.q.hc h.pay.pos o2 o5 kz ut y4 y0 h.bi uk z
   ·exact _P fun z=>FQ.f15 _k11 15 o2 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos kz ut y4 y3 h.bi uk z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y0,y4⟩|⟨y0,y4⟩|⟨y0,y4,m0⟩|⟨y0,y4,m0⟩|⟨y0,y4⟩
  ·rcases hf with y3|y3
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k26 8 h.pay.floor y4 o1 h.q.hv.2 ie av h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg y3 cm h.bi uk z
    ·exact _P fun z=>FQ.f16 _k20 11 y4 h.so ie h.q.hL y6 h.q.hi h.cz h.q.he.1 h.pay.pos hg o7 ut y3 cm h.bi um z
   ·rcases compatibleFar67x0 (costs53 mix hp) y0 (by decide) with ⟨y6,o1⟩|⟨y6,o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k26 9 y4 o1 y3 h.so ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg y0 cm h.bi z
    ·exact _P fun z=>FQ.f17 _k26 10 y4 y3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o7 y0 cm h.bi z
  ·rcases h.far1 hg more y0 with y3|y3
   ·obtain ⟨y6,o1,o7⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
    rcases hf with y1|y1
    ·exact _P fun z=>FQ.f16 _k20 12 y0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg y4 o7 ut y1 cm h.bi um z
    ·exact _P fun z=>FQ.f17 _k26 11 y0 y1 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg y4 o7 cm h.bi z
   ·rcases hf with y6|y6
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 4 y1 y3)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k20 13 y0 o0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 y3 ut y6 h.bi um z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k20 14 y0 y1 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 o0 ut y6 h.bi um z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f16 _k20 15 y0 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y4 w1 ut y1 o0 y6 h.bi um z
    ·rcases h.bucket hg with y1|⟨y1,o0⟩|⟨y1,o0⟩|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 4 y1 y3)
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k26 12 y0 o0 y6 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 y3 h.bi z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k26 13 y0 y1 y6 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 o0 h.bi z
     ·obtain ⟨y9,o8,w1⟩:=compatibleFar67x1 (costs53 mix hp) y0 (by decide)
      exact _P fun z=>FQ.f17 _k26 14 y0 y6 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y4 w1 y1 o0 h.bi z
  ·rcases compatibleFar67x2 (costs53 mix hp) y0 (by decide) with ⟨y3,o2,o5⟩|⟨y3,o2⟩
   ·exact _P fun z=>FQ.f16 _k20 16 h.so ie h.q.hi h.cz o2 h.q.he.1 h.pay.pos hg o5 y0 ut m0 cm h.bi gr um z
   ·exact _P fun z=>FQ.f17 _k26 15 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz o2 ut y3 m0 cm h.bi gr um hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x3 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k26 16 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz m0 o2 ut y0 cm h.bi gr um hw z
  ·obtain ⟨y3,o2⟩:=compatibleFar67x4 (costs53 mix hp) y0 (by decide)
   exact _P fun z=>FQ.f17 _k26 17 h.pay.floor her ie av uv h.q.hL h.b0 h.cz y4 o2 ut y0 cm h.bi gr um hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have u9:=h.pay.pole.1;have k2:=h.pay.pos;have k3:=h.q.he.1;have k5:=h.q.hv.1;have k7:=h.q.hc;have k9:=h.q.hi;have p1:=h.q.ha;have p4:=h.cz;have p5:=h.bi;have p7:=h.so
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
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 15 p7 av k9 u9 p4 hL p1 k5 k3 k7 k2 hg o0 wax1 hs y3 p5 y1 z
    ·obtain ⟨y1,o0⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 18 p7 ie k9 p4 hL k3 k7 k2 hg o0 wax1 ut hs y3 p5 y1 um z
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 16 p7 av k9 u9 p4 p1 k5 k3 k7 k2 hg o3 wax1 wax3 hs y3 p5 y1 z
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 19 p7 ie k9 p4 k3 k7 k2 hg o3 wax1 wax3 ut hs y3 p5 y1 um z
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 17 p7 av k9 u9 p4 p1 k5 k3 k7 k2 hg o3 wax1 hs y3 wax3 p5 y1 z
    ·obtain ⟨y1,o0,o4,o3⟩:=eqn2
     exact _P fun z=>FQ.f17 _k26 20 p7 ie k9 p4 k3 k7 k2 hg o3 wax1 ut hs wax3 y3 p5 y1 um z
   ·rcases nu2 with y3|y3
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k29 18 g0x0 p7 ie k9 u9 p4 p1 un k3 k7 k2 ur hs y3 o4 wax2 lmu2 p5 z
    ·obtain ⟨y1,o0,o4⟩:=eqn2
     exact _P fun z=>FQ.f16 _k20 17 g0x0 p7 ie k9 u9 p4 un k3 k7 k2 ur hs wax0 o4 wax2 p5 z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with y3|y3
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k30 8 y2 y p7 av k9 u9 p4 hL p1 k5 k3 k2 g0x0 hs y3 y6 cm lmu2 p5 z
    ·exact _P fun z=>FQ.f19 _k30 9 y2 y p7 ie av k9 u9 p4 p1 k3 k2 g0x0 ur hs y3 y6 cm lmu2 p5 z
   ·rcases nu with y6|y6
    ·exact _P fun z=>FQ.f19 _k30 10 y2 y p7 av k9 u9 p4 p1 k5 k3 k2 g0x0 hs y6 y3 cm lmu2 lmu p5 z
    ·exact _P fun z=>FQ.f18 _k29 19 y2 y p7 ie k9 u9 p4 k3 k2 g0x0 rv ur hs y3 y6 cm lmu2 p5 z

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
   ·exact False.elim (FQ.f8 _k7 10 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 11 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 21 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o5 wax2 z
   ·obtain ⟨y3,o2⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with y6|y6
    ·rcases step53 r (28) with y1|y1
     ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y1)
     ·exact _P fun z=>FQ.f17 _k26 22 wax0 high.eq y1 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg o2 wax1 ut y6 z
    ·rcases h.uCases with y1|⟨y1,o0,o4,o3,m8⟩
     ·exact _P fun z=>FQ.f16 _k20 18 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos o2 wax1 y6 h.bi y1 z
     ·rcases step53 r (30) with y9|y9
      ·exact False.elim (FQ.f9 _k8 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 o4 hg y6 y9)
      ·exact _P fun z=>FQ.f16 _k20 19 wax0 g0x0 y9 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos y1 o0 o2 wax1 h.bi z
   ·obtain ⟨y3,o2,o5,o9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k26 23 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg o9 wax3 z
   ·obtain ⟨y3,o2,o5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with y6|y6
    ·rcases splitGap53 h.q.hp (by decide) (10) with y1|y1
     ·exact False.elim (FQ.f9 _k8 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg y1 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg y1 y6)
    ·rcases h.uCases with y1|⟨y1,o0,o4,o3,m8⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with y9|y9
      ·rcases h.vCases with y8|⟨y8,w3,m2,m5,m9,x4⟩
       ·exact _P fun z=>FQ.f17 _k27 0 wax0 high.eq y6 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 o5 y9 y8 y1 z
       ·exact False.elim (FQ.f6 _k5 2 wax0 high.eq w3 hg m5 y9 h.q.he.2)
      ·rcases step53 w (42) with y8|y8
       ·exact _P fun z=>FQ.f16 _k20 20 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o5 y9 h.bi y1 y8 z
       ·rcases step53 k (21) with y5|y5
        ·exact _P fun z=>FQ.f16 _k20 21 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 o5 y9 y5 y1 z
        ·exact _P fun z=>FQ.f16 _k20 22 wax0 g0x0 y5 y8 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 o5 h.bi y1 z
     ·rcases step53 k (21) with y9|y9
      ·rcases step53 e (0) with y8|y8
       ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 o4 hg y9 y8)
       ·exact _P fun z=>FQ.f17 _k27 1 wax0 high.eq y8 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o0 o4 hg wax2 o5 y9 um z
      ·rcases h.fix with y8|⟨y8,w3,m2⟩
       ·exact False.elim (FQ.f1 _k0 0 o0 y8)
       ·rcases h.cash67 with y5|⟨y5,w6⟩
        ·exact False.elim (FQ.f1 _k0 0 o0 y5)
        ·rcases step53 r (24) with w0|w0
         ·exact False.elim (FQ.f5 _k4 0 wax0 high.eq y9 o4 hg w0)
         ·exact _P fun z=>FQ.f17 _k27 2 wax0 g0x0 high.eq y9 w0 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o5 w6 h.bi w3 um z
   ·obtain ⟨y3,o2,o5,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6,m6⟩|⟨y6,o1,o7,o6,m6⟩
    ·rcases h.cash67 with y1|⟨y1,o0⟩
     ·exact False.elim (FQ.f1 _k0 0 y6 y1)
     ·rcases splitGap53 h.q.hp (by decide) (10) with y9|y9
      ·exact _P fun z=>FQ.f17 _k27 3 wax0 g0x0 lm av h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos o5 wax2 o0 y9 h.bi h.q.he.2 high.w2 z
      ·rcases h.uCases with y8|⟨y8,w3,m2,m5,m9⟩
       ·rcases splitGap53 h.modT (by decide) (10) with y5|y5
        ·rcases step53 p (18) with w0|w0
         ·rcases step53 a (1) with w4|w4
          ·exact False.elim (FQ.f11 (x10:=0) _k9 23 wax0 high.eq g0x0 h.q.hi un h.q.he.1 y9 o0 y5 w0 w4)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with w8|w8
           ·exact False.elim (FQ.f2 _k1 11 w4 w8 ay)
           ·rcases step53 k (26) with m1|m1
            ·exact False.elim (FQ.f11 _k10 0 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 o0 y5 m1 w0)
            ·exact _P fun z=>FQ.f17 _k27 4 wax0 g0x0 high.eq m1 ie h.q.hi h.cz wax1 h.q.hc o5 wax2 high.w5 o0 y5 h.bi y8 w0 z
         ·rcases step53 k (26) with w4|w4
          ·exact _P fun z=>FQ.f17 _k27 5 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc o5 wax2 y9 high.w5 o0 y5 h.bi w4 y8 z
          ·exact _P fun z=>FQ.f17 _k27 6 wax0 g0x0 high.eq w4 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y9 o0 y5 h.bi y8 z
        ·rcases step53 k (26) with w0|w0
         ·exact _P fun z=>FQ.f17 _k27 7 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos o5 wax2 y9 high.w5 o0 h.bi w0 y8 z
         ·rcases step53 T (46) with w4|w4
          ·rcases splitGap53 h.modT (by decide) (11) with w8|w8
           ·exact _P fun z=>FQ.f17 _k27 8 wax0 g0x0 high.eq w0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y9 o0 w8 h.bi y8 z
           ·exact False.elim (FQ.f2 _k1 12 un w8 w4)
          ·rcases splitGap53 h.modT (by decide) (11) with w8|w8
           ·exact False.elim (FQ.f2 _k1 13 w4 w8 y8)
           ·exact _P fun z=>FQ.f17 _k27 9 wax0 g0x0 high.eq h.pay.floor w0 ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y9 w8 h.bi y8 z
       ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
        ·exact _P fun z=>FQ.f17 _k27 10 wax0 g0x0 high.eq lm ie uv h.cz wax1 h.q.hc h.pay.pos y8 m2 o5 wax2 o0 y5 h.bi z
        ·exact _P fun z=>FQ.f17 _k27 11 wax0 g0x0 high.eq h.pay.floor ie uv h.cz wax1 h.q.he.1 h.q.hc y8 o5 wax2 y5 high.w5 o0 h.bi z
    ·rcases splitGap53 h.q.hp (by decide) (10) with y1|y1
     ·exact _P fun z=>FQ.f17 _k27 12 wax0 g0x0 high.eq ie h.cz wax1 h.q.ha h.q.hv.1 h.q.hc o5 wax2 ut o6 y1 h.bi y6 high.w2 z
     ·rcases step53 p (79) with y9|y9
      ·rcases h.vCases with y8|⟨y8,w3,m2,m5,m9,x4⟩
       ·exact _P fun z=>FQ.f17 _k27 13 wax0 g0x0 high.eq ie o1 h.cz wax1 h.q.hc o5 wax2 y1 ut o6 h.bi y6 y8 y9 z
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 1 wax0 y8 high.eq g0x0 w3 h.q.hv.2 ie y1 o6 y9)
      ·exact _P fun z=>FQ.f17 _k27 14 wax0 g0x0 high.eq y9 ie o1 h.q.hi h.cz wax1 h.q.he.1 h.q.hc o5 wax2 y1 ut h.bi y6 z
    ·rcases h.vCases with y1|⟨y1,o0,o4,o3,m8,x2⟩
     ·exact _P fun z=>FQ.f17 _k27 15 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.ha h.q.hc o1 o5 wax2 ut o6 h.bi y6 y1 z
     ·exact False.elim (FQ.f6 _k5 0 y1 o0 h.q.hi o7 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k27 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o5 wax2 ut o1 o6 h.bi y6 z
    ·exact _P fun z=>FQ.f17 _k27 16 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc o5 wax2 ut o1 o6 h.bi y6 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨y3,o2⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨y6,o1⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6⟩|⟨y6,o1,o7,o6,m6⟩|⟨y6,o1,o7,o6,m6⟩
     ·rcases h.cash67 with y1|⟨y1,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 y6 y1)
      ·exact _P fun z=>FQ.f17 _k27 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o2 y7 wax0 o0 h.bi high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 18 g0x0 high.eq ie h.q.hL o1 h.cz h.q.hv.1 h.q.he.1 h.q.hc o2 y7 ut wax0 o6 h.bi y6 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 19 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o1 o2 y7 ut high.w5 wax0 o6 h.bi y6 high.w2 z
     ·exact _P fun z=>FQ.f17 _k27 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o2 y7 ut wax0 o1 o6 h.bi y6 z
     ·exact _P fun z=>FQ.f17 _k27 20 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o2 y7 ut wax0 o1 o6 h.bi y6 z
    ·rcases h.mains60 high with ⟨y3,o2⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9⟩|⟨y3,o2,o5,o9,w9⟩|⟨y3,o2,o5,o9,w9⟩
     ·rcases h.cash67 with y6|⟨y6,o1⟩
      ·exact False.elim (FQ.f1 _k0 0 y3 y6)
      ·obtain ⟨y1,o0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k27 21 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 o0 ge8 o1 h.bi high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 22 g0x0 high.eq ie h.q.hL o2 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o9 h.bi y3 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k27 23 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o2 wax1 o1 ut high.w5 ge8 o9 h.bi y3 high.w2 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k28 0 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 z
     ·obtain ⟨y6,o1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k28 0 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 o1 ut ge8 o2 o9 h.bi y3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with y3|⟨y3,o2⟩|y3
   ·exact _P fun z=>FQ.f17 _k28 1 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y y3 z
   ·exact _P fun z=>FQ.f17 _k28 2 y3 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz o2 h.q.hv.1 h.q.he.1 h.pay.pos y2 y z
   ·exact _P fun z=>FQ.f17 _k28 3 g0x0 high.eq g0x1 lm ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y y3 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with y3|⟨y3,o2,o5⟩|y3
   ·exact _P fun z=>FQ.f17 _k28 4 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 y3 z
   ·exact _P fun z=>FQ.f17 _k28 5 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz o2 h.q.he.1 h.pay.pos y2 y g0x1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f17 _k28 6 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un h.q.he.1 y2 y y3 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k28 7 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y2 y g0x1 cm h.bi high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
namespace _FN36
open ProximityPrize.SubmissionBinaryLower.FQ.S
def l:=L z0 v7
def c:=L z0 v0
def g:=L v1 v0
def e:=L z0 v10
def b:=L z0 v8
def h:=L z0 v9
def bt:=L v6 v4
def bU:=L (m 2 v5) (a v4 v0)
def bG:=L (a v6 v5) (a v4 v0)
def U:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bn:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def fb:=E (a (s v3 v4) v14) z0
def d:=L z0 v11
def y:=L z0 v12
def ba:=L z0 v13
def bc:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1531285918 (s v0 v1)) (m 1445650281 v1)) (m (-1612933931) v2)) (m 461783318 v3)) (m 854035897 (s v4 v5))) (m (-1315803215) v6)) (m 358992334 v7)) (m 29368459 v8)) (m 79535198 v9)) (m 181655025 v10)) (m 53492838 v11)) (m 38910853 v12)) (m 30275821 v13)) z0
def bf:=L (k 128) v10
def bX:=L (m (-6) (k 128)) v13
def e6:=L v0 z0
def fD:=L (k 2) v0
def A:=L (n (k 128)) v11
def M:=L (m (-2) (k 128)) v12
def f:=L z0 v2
def V:=L (a v0 v2) z1
def bs:=L v14 (a (a (m 2 v4) v0) z1)
def D:=L (m 2 v5) v9
def fE:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def N:=L (a (a v6 v0) v2) z1
def bl:=E (m 4 (a (s v3 v4) v15)) (k 128)
def K:=L (m (-4) (k 128)) v13
def O:=L v9 z0
def gD:=L v3 (s v14 (m 2 v15))
def hY:=L (a (s v1 (m 2 v2)) z1) v0
def hZ:=L v0 (s v1 (m 2 v2))
def i:=L z0 v6
def r:=L z0 v4
def bh:=E (m 4 (a (s v3 v4) v14)) (k 128)
def gE:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def bj:=L v15 z1
def bp:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def dN:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def b0:=L z0 v5
def eh:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v15))))
def dB:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v15))))
def dh:=L v14 (a v4 v0)
def d3:=L (a v4 (m 2 v14)) (m 2 v15)
def dn:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def e7:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def ej:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def ek:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dw:=L v15 (a v4 v0)
def bY:=L v6 z0
def dP:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def eB:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v14))))
def j0:=L (a v2 (m 3 v5)) v14
def gF:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a v14 (k 3)) (m 4 v15)))) (m 2 v8)
def j1:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def el:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def fF:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def d5:=L v15 (m 2 v4)
def fc:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v14))))
def em:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def gG:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def gH:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v8)
def w:=L z0 v1
def fG:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def j2:=L (s (m 2 v6) (m 2 v0)) v7
def j3:=L v6 (a v4 v0)
def j4:=E (m 4 (a (s v3 v4) v6)) (k 128)
def j5:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def d9:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def dx:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def bQ:=L z0 v14
def f1:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v14) v6) v8
def fH:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def f2:=L (a (a (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)) v15) v6) v8
def bE:=L (a v2 (m 3 v5)) v15
def j6:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def j7:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v14))
def gJ:=L (a (a v4 v0) v1) z1
def gK:=L z0 (a (a v2 v5) v0)
def j8:=E (m 4 (a (s v2 v3) v5)) (n (k 128))
def j9:=L (s v3 v4) (m 2 (k 15))
def fd:=L z0 (a (a v3 v14) v0)
def bB:=E (m 4 (a (s v3 v4) v14)) (n (k 128))
def bd:=L (n (k 128)) v12
def F:=L v2 z0
def dy:=L (m 2 (a (k 15) z1)) (s v4 v6)
def fJ:=L v14 z0
def dp:=L (n v0) v3
def bS:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v14)
def en:=L v15 (a z1 (s v15 v16))
def fK:=L v3 (s v15 (m 2 v14))
def ep:=L (s v15 v16) (m 2 z0)
def eC:=L (a z0 z1) v14
def x:=L v6 z1
def dC:=L (a (s v15 (m 2 v14)) z1) v3
def gL:=L (k 2) v1
def gM:=L (s v1 (m 2 v0)) (m 4 z0)
def b6:=L v5 z0
def fL:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def bC:=L v5 (a v3 v0)
def f3:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def dD:=L z1 v5
def dW:=L (k 3) v15
def fM:=L v9 (k 10)
def d6:=L v5 z1
def ja:=L (a (k 10) z1) v9
def bF:=E v2 z1
def fN:=L (k 4) (s (m 2 v3) v14)
def d0:=E v6 z0
def dj:=L (m 2 v2) (a v3 v0)
def fP:=L v2 (a v3 v14)
def bm:=L (a v2 v5) z1
def gN:=L (m 4 (a (s v3 v4) v14)) (m (-2) (k 128))
def gP:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v14)))) v13
def bw:=L (m (-2) (k 128)) v13
def d4:=L (s v10 (k 128)) v7
def gQ:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v15)))) v14
def fe:=L (s (m 2 v10) v0) v4
def bx:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1531285918 (s v0 v1)) (m 1445650281 v1)) (m (-1612933931) v2)) (m 461783318 v3)) (m 854035897 (s v4 v5))) (m (-1315803215) v6)) (m 358992334 v7)) (m 1018674500 v6)) (m 29368459 v8)) (m 79535198 v9)) (m (-784835224) v10)) (m 181655025 v11)) (m 53492838 v12)) (m 38910853 v13)) (m 30275821 v14)) z0
def bH:=L z0 v15
def da:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v16)
def gR:=L (m 4 (a (s v3 v4) v16)) z0
def gS:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v16)))) v14
def ff:=L (a (m 2 v10) v15) (a v16 v4)
def bJ:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v15)
def gT:=L z0 (m 4 (a (s v3 v4) v15))
def bM:=L (m (-6) (k 128)) v14
def gU:=L (m 4 (a (s v3 v4) v16)) (k 128)
def b8:=L (a v0 v2) v6
def fg:=L v10 v4
def fh:=L (a (k 128) v6) v4
def fQ:=E (m 4 (a (s v3 v4) v15)) (m 2 (k 128))
def eD:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v16) v6) v8
def bb:=L (a v2 (m 3 v5)) v16
def gV:=L v15 v4
def gW:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v15))
def e8:=E v3 (s v4 v16)
def e9:=L (n (k 128)) v13
def gX:=L v17 (k 128)
def dq:=L (m (-2) (k 128)) v14
def ea:=L (m 4 (s (s (a v15 (m 2 v10)) v16) v4)) v17
def db:=E v3 (s v4 v15)
def gY:=L v16 (k 128)
def dX:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def gZ:=L v17 (m 2 (k 128))
def eb:=L (m 2 (k 128)) v12
def eE:=L (m 0 (k 128)) v14
def h0:=L v16 (m 2 (k 128))
def h1:=L v17 (m 3 (k 128))
def fj:=L (k 128) v13
def fk:=L (m 7 (k 128)) v14
def h2:=L v16 (m 3 (k 128))
def dz:=L (m 2 v2) v4
def d1:=E v10 (k 128)
def h3:=L (m 4 (k 128)) v12
def h4:=L (m 3 (k 128)) v13
def h5:=L (m 15 (k 128)) v14
def h6:=L (s v17 (k 128)) v12
def h7:=L (s v17 (m 2 (k 128))) v13
def eF:=L (m 2 (k 128)) v10
def h8:=L (a (m (-4) (k 128)) (m 2 v17)) v14
def h9:=L (s v16 (k 128)) v12
def ec:=L (s v16 (m 2 (k 128))) v13
def ed:=L (a (m (-4) (k 128)) (m 2 v16)) v14
def ha:=L v16 (s (m 4 v10) (k 128))
def jb:=L (m 2 (k 128)) v0
def jc:=E v0 (k 128)
def eG:=L (m 4 v10) v12
def f4:=L (m 4 v10) v16
def fl:=E v7 v10
def fm:=E v10 (m 3 (k 128))
def fp:=L (m 2 v10) (m 3 v7)
def fq:=L (m 4 (k 128)) v7
def W:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def hb:=L (k 128) v5
def f5:=L (a v4 z1) v7
def hc:=E v7 (s (a (m 2 v5) v6) v4)
def jd:=E (m 4 (a (s v3 v4) v7)) (m 0 (k 128))
def je:=E (m 4 (a (s v3 v4) v7)) (m 1 (k 128))
def hd:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def jf:=L (a v4 z1) v15
def d7:=E v15 (s (a (m 2 v10) v16) v4)
def er:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def d2:=E v16 (s (a (m 2 v10) v15) v4)
def he:=E (m 4 (a (s v3 v4) v16)) (m 3 (k 128))
def hf:=E (m 4 (a (s v3 v4) v16)) (m 4 (k 128))
def hg:=L (m 3 (k 128)) v14
def hh:=E (m 4 (a (s v3 v4) v16)) (m 5 (k 128))
def hj:=L v4 (k 89)
def fR:=L (a (k 89) z1) v4
def es:=E (m 4 (a (s v3 v4) v15)) (m 5 (k 128))
def hk:=L (k 2) v9
def fS:=L (k 3) v16
def eH:=E v16 z1
def eJ:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v16 v0)) v6)
def et:=L v15 (s (a (m 2 v4) v0) (m 4 v2))
def f6:=E (m 4 (a (s v3 v4) v15)) (m 6 (k 128))
def hl:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def hm:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v15) z1) v6) v16)
def fT:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def jg:=L v8 (k 373)
def dE:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def ee:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def eu:=E (m 4 (a (s v3 v4) v16)) (m 6 (k 128))
def jh:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v16) z1) v6) v15))) (m 2 v8)
def fU:=L (a (k 373) z1) v8
def f7:=L v1 z0
def hn:=L (a z0 z1) v1
def fV:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def hp:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def fr:=L v3 z1
def hq:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def jj:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def hr:=E v1 z1
def hs:=E v5 z1
def ht:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) z0
def hu:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def jk:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v15))
def jl:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v15))
def hv:=E v10 (m 2 (k 128))
def eK:=L (m (-4) (k 128)) v14
def hw:=L (m 4 (k 128)) v10
def hx:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def J:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eL:=E (a (s v3 v4) v7) z0
def b3:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-15855522915) v2)) (m 14347713530 v3)) (m 19809077317 (s v4 v5))) (m (-34156790447) v6)) (m (-2374622203) (s v7 v5))) (m 4802022459 v8)) (m 738121671 v9)) (m 1595821358 v10)) (m 2744012844 v11)) (m 1293585501 v12)) (m 1829341889 v13)) (m 457335472 v14)) z0
def b7:=L (k 64) v11
def bN:=L (m (-6) (k 64)) v14
def j:=L (n (k 64)) v12
def t:=L (m (-2) (k 64)) v13
def q:=L (m 2 v5) v10
def fs:=L (s (m 2 v7) (m 2 v0)) v15
def z:=E (m 4 (a (s v3 v4) v7)) (k 64)
def o:=L (m (-4) (k 64)) v14
def B:=L v10 z0
def ft:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def be:=L v15 (a (a (m 2 v4) v0) z1)
def eM:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ev:=L v3 (s v15 (m 2 v7))
def jm:=L (a (s v2 (m 2 v1)) z1) v0
def jn:=L v0 (s v2 (m 2 v1))
def fW:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dY:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def hy:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dF:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def bK:=L (a v4 (m 2 v7)) (m 2 v15)
def dc:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dS:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dT:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def dG:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def bP:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dH:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dr:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dk:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dl:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def fX:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bZ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dd:=L v7 (n z1)
def bV:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dZ:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def ew:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def jp:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def f8:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def fY:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def jq:=E (m 4 (a (s v2 v3) v5)) (n (k 64))
def jr:=L (s v3 v4) (m 2 (k 7))
def bg:=E (m 4 (a (s v3 v4) v7)) (n (k 64))
def b2:=L (n (k 64)) v13
def bW:=L (m 2 (a (k 7) z1)) (s v4 v6)
def eN:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def dU:=L v7 z0
def ef:=L (a z0 z1) v7
def fu:=L v4 (k 16)
def fv:=L (a (k 16) z1) v4
def js:=L (s v0 v1) v0
def jt:=L (m 2 (a z0 z1)) (s v0 v1)
def hz:=E v0 z1
def de:=L (a (s v15 (m 2 v7)) z1) v3
def fw:=L v10 (k 10)
def fx:=L (a (k 10) z1) v10
def f9:=L z0 (a (a v3 v7) v0)
def fZ:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 64))
def g0:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v14
def b9:=L (m (-2) (k 64)) v14
def bL:=L (s v11 (k 64)) v8
def eP:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def eQ:=L (s (m 2 v11) v0) v4
def br:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-15855522915) v2)) (m 14347713530 v3)) (m 19809077317 (s v4 v5))) (m (-34156790447) v6)) (m (-2374622203) (s v7 v5))) (m 4802022459 v8)) (m 120 v6)) (m 738121671 v9)) (m 1595821358 v10)) (m (-17522399556) v11)) (m 2744012844 v12)) (m 1293585501 v13)) (m 1829341889 v14)) (m 457335472 v15)) z0
def d8:=L z0 v16
def g1:=L (m 4 (a (s v3 v4) v7)) z0
def eR:=L (a (m 2 v11) v16) (a v7 v4)
def g2:=L z0 (m 4 (a (s v3 v4) v7))
def bq:=L (m (-6) (k 64)) v15
def g3:=L (m 4 (a (s v3 v4) v7)) (k 64)
def ju:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def eS:=L v11 v4
def eT:=L (a (k 64) v6) v4
def eU:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def ds:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def g4:=L v7 v4
def g5:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def bz:=E v3 (s v4 v7)
def e0:=L (n (k 64)) v14
def g6:=L v17 (k 64)
def dJ:=L (m (-2) (k 64)) v15
def dK:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def g7:=L v16 (k 64)
def dL:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def g8:=L v17 (m 2 (k 64))
def dM:=L (m 2 (k 64)) v13
def e1:=L (m 0 (k 64)) v15
def g9:=L v16 (m 2 (k 64))
def ga:=L v17 (m 3 (k 64))
def eV:=L (k 64) v14
def eW:=L (m 7 (k 64)) v15
def gb:=L v16 (m 3 (k 64))
def bu:=E v11 (k 64)
def ex:=L (m 4 (k 64)) v13
def ey:=L (m 3 (k 64)) v14
def ez:=L (m 15 (k 64)) v15
def dt:=L (k 2) v4
def fy:=L (a z0 z1) v0
def fz:=L (k 2) v10
def gc:=L (s v17 (k 64)) v13
def gd:=L (s v17 (m 2 (k 64))) v14
def e2:=L (m 2 (k 64)) v11
def gf:=L (a (m (-4) (k 64)) (m 2 v17)) v15
def gg:=L (s v16 (k 64)) v13
def df:=L (s v16 (m 2 (k 64))) v14
def dg:=L (a (m (-4) (k 64)) (m 2 v16)) v15
def gh:=L v16 (s (m 4 v11) (k 64))
def jv:=L (m 2 (k 64)) v0
def jw:=E v0 (k 64)
def du:=L (m 4 v11) v13
def dA:=L (m 4 v11) v16
def eX:=E v8 v11
def jx:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def jy:=L z0 (s v16 v17)
def jz:=L (s v18 (m 2 (k 64))) v14
def jA:=L (a (m (-4) (k 64)) (m 2 v18)) v15
def jB:=L (m 4 v11) v18
def dQ:=E v11 (m 3 (k 64))
def dR:=L (m 2 v11) (m 3 v8)
def eY:=L (m 4 (k 64)) v8
def gj:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def gk:=L (k 64) v6
def hA:=L (a v4 z1) v5
def gl:=E v5 (s (a (m 2 v6) v7) v4)
def jC:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def jD:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def dm:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def bk:=E v7 (s (a (m 2 v11) v16) v4)
def gm:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def gn:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def gp:=L (m 3 (k 64)) v15
def hB:=L (k 64) v7
def hC:=E v6 (s (a (m 2 v7) v8) v4)
def hD:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 64))
def jE:=L (s v4 v5) (m 2 (k 21))
def eZ:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def f0:=L (m 2 (a (k 21) z1)) (s v4 v6)
def bR:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def dv:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bT:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def gq:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fa:=L (a v0 v1) z1
def hE:=L (k 64) v4
def jF:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def jG:=L (s v2 v3) (m 2 (k 20))
def jH:=L (k 64) v3
def jJ:=E v2 (s (a (m 2 v3) v4) v0)
def jK:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def jL:=L (m 2 (a (k 20) z1)) (s v0 v1)
def jM:=L v0 (k 42)
def jN:=E v2 (s (a (m 2 v3) v4) v1)
def jP:=E v3 (k 64)
def jQ:=E (m 4 (a (s v0 v1) v2)) (m 6 (k 64))
def jR:=L v4 z0
def jS:=L v0 (k 53)
def jT:=L (a (k 42) z1) v1
def e3:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def fA:=L (a (k 53) z1) v3
def eA:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def jU:=L v9 (k 158)
def gr:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def gs:=L (a z0 z1) v16
def jV:=L (m 2 (a (k 20) z1)) (s v4 v6)
def hF:=L (a (k 158) z1) v9
def hG:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def hH:=E v5 (s (a (m 2 v6) v7) v3)
def hJ:=E v6 (k 64)
def gu:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def hK:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def hL:=L v2 (k 53)
def gv:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def hM:=L v2 z1
def jW:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def fB:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def fC:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def gw:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def gx:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def gy:=E v11 (m 2 (k 64))
def e4:=L (m (-4) (k 64)) v15
def gz:=L (m 4 (k 64)) v11
def b4:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 28656829914 (s v0 v1)) (m 25235834608 v1)) (m (-39999997000) v2)) (m 8308083378 v3)) (m 15830823148 (s v4 v5))) (m (-24138906126) v6)) (m 30270926 (s v7 v5))) (m 7857908337 v8)) (m 547032887 v9)) (m 1476703011 v10)) (m 3888662032 v11)) (m 878322637 v12)) (m 486941752 v13)) (m 648110337 v14)) z0
def dV:=E v15 z1
def e5:=L v7 (a v4 v0)
def hN:=L (k 4) (s (m 2 v3) v7)
def jX:=E (m 4 (a (s v1 v2) v4)) (n (k 64))
def jY:=E v3 z0
def jZ:=L v0 (a v1 v4)
def l0:=L (s v2 v3) (m 2 (k 8))
def l1:=L (m 2 (a (k 8) z1)) (s v4 v6)
def bv:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 28656829914 (s v0 v1)) (m 25235834608 v1)) (m (-39999997000) v2)) (m 8308083378 v3)) (m 15830823148 (s v4 v5))) (m (-24138906126) v6)) (m 30270926 (s v7 v5))) (m 7857908337 v8)) (m 40000000120 v6)) (m 547032887 v9)) (m 1476703011 v10)) (m (-14695770659) v11)) (m 3888662032 v12)) (m 878322637 v13)) (m 486941752 v14)) (m 648110337 v15)) z0
def eg:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def l2:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def l3:=L v4 (k 44)
def l4:=L (s v4 v6) (m 2 (k 22))
def l5:=L (a (k 44) z1) v4
def l6:=E v3 (s (a (m 2 v4) v5) v1)
def l7:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 64))
def l8:=L (s v1 v2) (m 2 (k 22))
def l9:=L (k 4) (s (m 2 v0) v3)
def la:=L (m 2 (a (k 22) z1)) (s v4 v6)
def lb:=L (a v0 v2) v5
def lc:=L (m 2 (a (k 22) z1)) (s v4 v5)
def ld:=L (k 3) v8
def lf:=L v4 (k 46)
def lg:=L (a (k 46) z1) v4
def hP:=L (k 64) v5
def lh:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def hQ:=E v4 (s (a (m 2 v5) v6) v2)
def lj:=L z0 (s (a (s (m 2 v2) v4) v3) v6)
def lk:=L v2 (k 42)
def gA:=L v4 z1
def ll:=E v5 (s (a (m 2 v7) v8) v3)
def lm:=E v7 (k 64)
def ln:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def lp:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def lq:=L (s v3 v4) (m 2 (k 21))
def lr:=L v6 (k 158)
def hR:=L (s v4 v6) (m 2 (k 21))
def gB:=L (a (k 42) z1) v4
def ls:=L v3 (k 53)
def lu:=L (s v2 v3) (m 2 (k 21))
def lv:=E v6 z1
def lw:=L v16 z1
def lx:=L v0 (a z1 (s v0 v1))
def ly:=L (s v0 v1) (m 2 z0)
def lz:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def lA:=L v9 (k 189)
def lB:=L (k 2) v16
def lC:=L (a (k 189) z1) v9
def hS:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def lD:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def b1:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m 7310845539 v3)) (m 16287322383 (s v4 v5))) (m (-23598151923) v6)) (m 3527081509 v7)) (m 818171517 v8)) (m 1465103235 v9)) (m 2226559285 v10)) (m 1157808507 v11)) (m 1539098281 v12)) (m 343730452 v13)) z0
def hT:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def lE:=L (s v4 v6) (m 2 (k 10))
def lF:=L v0 (k 21)
def lG:=L (m 2 (a (k 10) z1)) (s v0 v1)
def lH:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def lJ:=L (a (k 21) z1) v4
def gC:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v15))))
def lK:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 10 (a (s (s (m 7 v14) (m 12 v15)) (m 4 v4)) (k 3)))) (m 2 v8)
def lL:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def lM:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (s (m 3 v14) (m 5 v15)) (m 2 v4)) z1))) (m 2 v8)
def lN:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def lP:=L (s (m 2 v15) (m 2 v0)) v14
def lQ:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v15))
def hU:=L v4 (k 33)
def hV:=L (a (k 33) z1) v4
def lR:=L v0 z1
def lS:=L (a (k 10) z1) v1
def lT:=L (s v1 (m 2 v0)) (m 4 (k 2))
def hW:=L (m 4 (a (k 2) z1)) (s v9 (m 2 v5))
def bA:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m 7310845539 v3)) (m 16287322383 (s v4 v5))) (m (-23598151923) v6)) (m 3527081509 v7)) (m 30000005000 v6)) (m 818171517 v8)) (m 1465103235 v9)) (m (-14404479650) v10)) (m 2226559285 v11)) (m 1157808507 v12)) (m 1539098281 v13)) (m 343730452 v14)) z0
def lU:=L (a v4 z1) v16
def lV:=E (m 4 (a (s v3 v4) v16)) (m 2 (k 128))
def lW:=L v16 z0
def lX:=L v3 (k 83)
def lY:=L (a (k 83) z1) v3
def lZ:=E v7 (s (a (m 2 v6) v8) v3)
def q0:=E v6 (k 128)
def q1:=E (m 4 (a (s v2 v3) v7)) (m 6 (k 128))
def q2:=L z0 (s (a (s (m 2 v3) v7) v4) v8)
def q3:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v7)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v7) z1) v4) v8))) (m 2 v5)
def q4:=L (s v3 v4) (m 2 (k 42))
def q5:=L v5 (k 373)
def q6:=L (s v4 v6) (m 2 (k 42))
def q7:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def q8:=L (m 2 (a (k 42) z1)) (s v4 v6)
def q9:=L (m 5 v16) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hX:=L (a (a (s (s (s (m 8 v3) (m 4 v16)) (k 34)) (m 31 v0)) v15) v6) v8
def qa:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v16))
def qb:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v16))
def b5:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1197589063 (s v0 v1)) (m 1008973608 v1)) (m (-1202757534) v2)) (m 342029668 v3)) (m 634894335 (s v4 v5))) (m (-976908003) v6)) (m 2984285 (s v7 v5))) (m 278904382 v8)) (m 23202853 v9)) (m 59152591 v10)) (m 140218744 v11)) (m 38806904 v12)) (m 26435584 v13)) (m 23369774 v14)) z0
def qc:=L v2 (a v3 v7)
def bD:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1197589063 (s v0 v1)) (m 1008973608 v1)) (m (-1202757534) v2)) (m 342029668 v3)) (m 634894335 (s v4 v5))) (m (-976908003) v6)) (m 2984285 (s v7 v5))) (m 278904382 v8)) (m 714577672 v6)) (m 23202853 v9)) (m 59152591 v10)) (m (-585074977) v11)) (m 140218744 v12)) (m 38806904 v13)) (m 26435584 v14)) (m 23369774 v15)) z0
def qd:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
@[reducible] def c0:List FQ.C:=[p [e6,fD] [1,1],p [fD,e6] [1,1],p [jb,jc] [1,1],p [jv,jw] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gL,e6,gM] [1,2,1],p [e6,gL,gM] [2,1,1],p [js,jt,hz] [1,1,1],p [lx,fD,ly] [1,1,1],p [w,lF,lG] [1,1,1],p [lR,lS,lT] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [hY,hZ] [1,1],p [jm,jn] [1,1],p [hM,jW,f7,fy] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [fr,g,qd,F,hn] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [r,jH,jJ,jK,jL,jM] [2,2,-1,1,1,4],p [jN,jP,jQ,jR,jS,jT] [4,8,-1,4,4,8],p [jX,hz,jY,jZ,l0] [1,-4,4,4,4]]
@[reducible] def c5:List FQ.C:=[p [w,gJ,gK,j8,j9] [4,4,4,1,4],p [fr,c,hq,jj,hr,hs] [2,1,1,1,-3,1],p [w,gJ,gK,jq,jr] [4,4,4,1,4],p [fr,w,fa,b0,hE,jF,jG] [5,3,3,3,4,1,6],p [hM,hE,l6,l7,l8,hs,l9] [10,12,-6,1,10,-6,2]]
@[reducible] def c6:List FQ.C:=[p [w,fa,i,hP,lh,hQ,lj,lk] [3,3,5,6,1,-1,1,9],p [fr,fa,hP,hQ,hq,lu,hr,lv] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c7:List FQ.C:=[p [b0,f,V,w,fG,j2,j3,j4,j5] [1,51,43,2,2,1,4,-1,1],p [f,V,i,w,W,hb,f5,hc,jd] [14,6,1,2,2,2,5,-1,1],p [f,V,i,w,W,hb,f5,hc,je] [14,6,1,2,2,2,5,-1,1],p [f,V,l,w,gj,gk,hA,gl,jC] [14,6,1,2,2,2,5,-1,1],p [f,V,l,w,gj,gk,hA,gl,jD] [14,6,1,2,2,2,5,-1,1],p [hG,hH,hJ,gu,hK,f7,e6,hL] [12,36,24,-9,4,4,28,36],p [f,V,l,w,gj,gk,gl,l2,l3] [14,6,6,2,2,12,-6,1,10],p [gA,hG,hH,hJ,gu,hK,f7,hL] [14,4,12,8,-3,6,6,12]]
@[reducible] def c8:List FQ.C:=[p [d6,f,V,b,w,fG,hB,hC,hD,jE] [10,14,6,6,2,2,12,-6,1,10],p [f,w,fG,hB,lb,hC,hD,lc,ld,lf] [14,2,2,12,6,-6,1,6,6,16],p [gA,w,fa,ll,lm,gu,ln,lp,lq,lr] [20,42,42,25,50,-10,15,1,5,2],p [gA,w,fa,lZ,q0,q1,q2,q3,q4,q5] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [l,A,x,c,g,e,b,d6,bC,bd,K,F,dy,ja,bc] [358992334,53492838,461767318,983866963,85635637,181655025,29368459,392252579,461783318,38910853,30275821,1612933931,854035897,79535198,1],p [l,A,x,c,e,b,d6,bC,bd,K,F,dy,hW,b1] [3527081509,1157808507,7310829540,22689157461,2226559285,818171517,6046270374,7310845539,1539098281,343730452,29999997000,16287322383,1465103235,1],p [l,A,M,x,c,b,d6,bC,bf,bX,F,dy,hW,b1] [3527081509,1157808507,1539098281,7310829540,22689157461,818171517,6046270374,7310845539,2226559285,343730452,29999997000,16287322383,1465103235,1]]
@[reducible] def c10:List FQ.C:=[p [l,c,g,e,b,h,bt,bU,bG,U,bn,fb,d,y,ba,bc] [717984668,1638428722,171271274,363310050,58736918,159070396,689399295,32000,329273204,689367295,923566636,-923566636,106985676,77821706,60551642,2],p [l,c,g,b,h,bt,bU,bG,U,bn,fb,d,y,bf,bX,bc] [717984668,1638428722,171271274,58736918,159070396,689399295,32000,329273204,689367295,923566636,-923566636,106985676,77821706,363310050,60551642,2],p [l,A,c,g,e,b,D,fd,bB,bd,K,F,O,dy,fJ,bc] [717984668,106985676,2891268562,171271274,363310050,58736918,854035897,32000,-230883659,77821706,60551642,3225867862,694965501,2631606430,923566636,2],p [l,A,x,f,w,bS,e,b,D,N,bB,bd,K,O,eC,bc] [1435969336,213971352,3493441242,5844589614,2289095882,2631638430,726620100,117473836,1708071794,1769771618,854035897,155643412,121103284,1389931002,6047782018,4],p [l,A,x,c,w,bS,e,b,bB,bd,K,F,b6,dy,fL,bc] [2153954004,320957028,1847037272,6417015600,409752814,923566636,1089930150,176210754,-230891659,233465118,181654926,5983337042,4169793006,6047782018,477211188,6],p [l,A,c,g,e,b,h,bB,bd,K,bF,fN,b6,d0,bQ,bc] [1435969336,213971352,5782601124,342542548,726620100,117473836,318140792,854035897,155643412,121103284,6451735724,2631638430,3416143588,5263212860,6047782018,4],p [l,A,c,g,e,b,h,dj,bB,bd,K,bF,b6,d0,fP,bc] [1435969336,213971352,3935467852,342542548,726620100,117473836,318140792,1847133272,854035897,155643412,121103284,-658674408,3416143588,5263212860,3416143588,4],p [l,A,M,c,g,b,D,bm,bC,N,dj,fd,bB,bf,bX,bc] [4307908008,641914056,466930236,17347611372,1027627644,352421508,954422376,3053980328,5285605684,15789638580,255794132,10248430764,2562107691,2179860300,363309852,12],p [l,A,M,c,g,e,b,D,bm,bC,N,dj,fd,gN,gP,bc] [4307908008,641914056,466930236,17347611372,1027627644,2179860300,352421508,954422376,3053980328,5285605684,15789638580,255794132,10248430764,2562107691,363309852,12],p [b,c,f,hx,d,h,e,b0,bG,J,eL,y,ba,bQ,b3] [4802022459,5843212073,17589147591,80,2744012844,738121671,1595821358,80,17434455194,16722335253,-14347713210,1293585501,1829341889,457335472,1],p [b,c,f,hx,h,e,b0,bG,J,eL,y,ba,b7,bN,b3] [4802022459,5843212073,17589147591,80,738121671,1595821358,80,17434455194,16722335253,-14347713210,1293585501,1829341889,2744012844,457335472,1],p [b,j,c,w,W,d,h,N,bg,b2,o,bW,b6,eN,dU,b3] [57624269508,15523026012,448288984570,31711046630,31711046630,32928154128,8857460052,63422088460,-27187617275,21952102668,5488025664,346459396904,170913748776,19149856296,105534888906,12],p [b,j,x,f,w,W,d,h,N,bg,b2,o,b6,eN,ef,b3] [19208089836,5174342004,91686428706,254772968198,68313581694,68313581694,10976051376,2952486684,44940733082,19809077317,7317367556,1829341888,56971249592,6383285432,138051402150,4],p [b,j,c,dp,d,h,e,bg,b2,o,bW,b6,F,fu,b3] [19208089836,5174342004,93110669068,66889342932,10976051376,2952486684,6383285432,2374622203,7317367556,1829341888,136627161788,69737820456,63422091660,66889341332,4],p [b,j,c,d,h,e,dj,bg,b2,o,bW,b6,bF,d0,b3] [19208089836,5174342004,93110669068,10976051376,2952486684,6383285432,66889342932,2374622203,7317367556,1829341888,69737820456,69737820456,-70356594204,66889341332,4],p [b,j,c,dp,d,h,e,bg,b2,o,bW,b6,dU,F,b3] [9604044918,2587171002,80000005200,800,5488025688,1476243342,3191642716,-7173856565,3658683778,914670944,68313580894,34868910228,33444670666,31711045830,2],p [b,j,x,f,w,W,d,h,e,N,bg,b2,o,b6,ef,b3] [19208089836,5174342004,91686428706,254772968198,68313581694,68313581694,10976051376,2952486684,6383285432,44940733082,19809077317,7317367556,1829341888,69737820456,138051402150,4],p [b,j,x,c,d,h,d6,bC,bg,b2,o,bW,F,fx,b3] [19208089836,5174342004,66889341332,93110669068,10976051376,2952486684,2848477524,66889342932,2374622203,7317367556,1829341888,69737820456,63422091660,6383285432,4],p [b,j,t,c,w,W,h,N,bg,b7,bN,bW,b6,eN,dU,b3] [57624269508,15523026012,21952102668,448288984570,31711046630,31711046630,8857460052,63422088460,-27187617275,32928154128,5488025664,346459396904,170913748776,19149856296,105534888906,12],p [b,j,t,x,f,w,W,h,N,bg,b7,bN,b6,eN,ef,b3] [19208089836,5174342004,7317367556,91686428706,254772968198,68313581694,68313581694,2952486684,44940733082,19809077317,10976051376,1829341888,56971249592,6383285432,138051402150,4],p [b,j,t,c,dp,h,e,bg,b7,bN,bW,b6,F,fu,b3] [19208089836,5174342004,7317367556,93110669068,66889342932,2952486684,6383285432,2374622203,10976051376,1829341888,136627161788,69737820456,63422091660,66889341332,4],p [b,j,t,c,h,e,dj,bg,b7,bN,bW,b6,bF,d0,b3] [19208089836,5174342004,7317367556,93110669068,2952486684,6383285432,66889342932,2374622203,10976051376,1829341888,69737820456,69737820456,-70356594204,66889341332,4],p [b,j,t,c,dp,h,e,bg,b7,bN,bW,b6,dU,F,b3] [9604044918,2587171002,3658683778,80000005200,800,1476243342,3191642716,-7173856565,5488025688,914670944,68313580894,34868910228,33444670666,31711045830,2],p [b,j,t,x,f,w,W,h,e,N,bg,b7,bN,b6,ef,b3] [19208089836,5174342004,7317367556,91686428706,254772968198,68313581694,68313581694,2952486684,6383285432,44940733082,19809077317,10976051376,1829341888,69737820456,138051402150,4],p [b,j,t,x,c,h,d6,bC,bg,b7,bN,bW,F,fx,b3] [19208089836,5174342004,7317367556,66889341332,93110669068,2952486684,2848477524,66889342932,2374622203,10976051376,1829341888,69737820456,63422091660,6383285432,4],p [b,j,t,x,c,d,h,e,q,bC,N,f9,fZ,g0,b3] [19208089836,5174342004,7317367556,73205070128,86794940272,10976051376,2952486684,4959046670,1424238762,66889342932,63422091660,69737820456,19809077317,1829341888,4],p [b,c,dp,g,d,h,e,b0,bG,U,J,eL,y,ba,bQ,b4] [7857908337,12819114530,400,3420995306,3888662032,547032887,1476703011,11722186448,4138907626,11722186448,8277812052,-8308082978,878322637,486941752,648110337,1],p [b,c,dp,g,h,e,b0,bG,U,J,eL,y,ba,b7,bN,b4] [7857908337,12819114530,400,3420995306,547032887,1476703011,11722186448,4138907626,11722186448,8277812052,-8308082978,878322637,486941752,3888662032,648110337,1],p [b,j,c,dp,g,d,h,q,bg,b2,o,F,B,bW,fu,b4] [15715816674,1756645274,33916044312,16555624904,6841990612,7777324064,1094065774,15861094074,-15135463,973883504,1296220674,79999994000,12907688052,48277812252,16555624104,2],p [b,j,c,dp,g,d,h,q,bg,b2,o,F,B,bW,dU,b4] [15715816674,1756645274,50471668416,800,6841990612,7777324064,1094065774,15861094074,-4154041489,973883504,1296220674,79999994000,12907688052,48277812252,16555624104,2],p [b,j,x,f,w,W,d,h,q,N,bg,b2,o,B,ef,b4] [7857908337,878322637,16587376251,15829345927,8648457957,12069453263,3888662032,547032887,7930547037,7551529875,3957705787,486941752,648110337,6453844026,27930547337,1],p [b,j,x,c,g,W,d,h,bg,b2,o,F,b6,bW,eN,b4] [47147450022,5269935822,33111247408,118303757840,3970346932,16555624904,23331972192,3282197322,-4184312615,2921650512,3888662022,173777482384,77446128312,111722189348,8860218066,6]]
@[reducible] def c11:List FQ.C:=[p [b,j,x,c,g,d,h,d6,bC,bg,b2,o,F,bW,fx,b4] [15715816674,1756645274,16555624104,33916044312,6841990612,7777324064,1094065774,15166563244,16555624904,-15135463,973883504,1296220674,79999994000,31722188148,2953406022,2],p [b,j,c,g,d,h,e,bg,b2,o,bF,hN,b6,d0,l,b4] [7857908337,878322637,25235834608,3420995306,3888662032,547032887,1476703011,3957705787,486941752,648110337,39999997000,12069453263,15861094074,24138906126,27930547337,1],p [b,j,i,c,g,d,h,e,bg,b2,o,bF,b6,dd,l1,b4] [15715816674,1756645274,800,50471669216,6841990612,7777324064,1094065774,2953406022,-4154041689,973883504,1296220674,79999994000,31722188148,16555624904,48277813052,2],p [b,j,t,c,g,h,q,bm,bC,N,dj,f9,bg,b7,bN,b4] [23573725011,2634967911,1460825256,75707502624,10262985918,1641098661,4430109033,25120842074,13602222082,72416718378,11231215274,47583282222,11873117361,11665986096,1944331011,3],p [b,j,t,c,g,d,h,q,bm,bC,N,dj,f9,fZ,g0,b4] [23573725011,2634967911,1460825256,75707502624,10262985918,11665986096,1641098661,4430109033,25120842074,13602222082,72416718378,11231215274,47583282222,11873117361,1944331011,3],p [l,c,w,bS,e,b,h,b0,bG,U,bn,fb,d,y,ba,b1] [7054163018,28181976078,15999,15999,4453118570,1636343034,2930206470,15378337920,17196338844,15378321921,14621643081,-14621659080,2315617014,3078196562,687460904,2],p [l,c,w,bS,b,h,b0,bG,U,bn,fb,d,y,bf,bX,b1] [7054163018,28181976078,15999,15999,1636343034,2930206470,15378337920,17196338844,15378321921,14621643081,-14621659080,2315617014,3078196562,4453118570,687460904,2],p [l,A,c,dp,e,b,D,bB,bd,K,F,O,dy,fJ,b1] [7054163018,2315617014,59999974002,31998,4453118570,1636343034,16287322383,-3655414770,3078196562,687460904,59999994000,13357115913,47196303846,14621659080,2],p [l,A,x,f,w,bS,e,b,D,N,bB,bd,K,O,eC,b1] [14108326036,4631234028,72803612160,90374350908,47196335844,47196335844,8906237140,3272686068,32574644766,21588995532,16287322383,6156393124,1374921808,26714231826,112345625376,4],p [l,A,x,c,w,bS,e,b,bB,bd,K,F,b6,dy,fL,b1] [14108326036,4631234028,19495524108,90756629844,9747794052,9747794052,8906237140,3272686068,-2436948513,6156393124,1374921808,81008811792,53428463652,74897083584,5860412940,4],p [l,A,c,e,b,h,bB,bd,K,bF,fN,b6,d0,bQ,b1] [14108326036,4631234028,120000012000,8906237140,3272686068,5860412940,16287322383,6156393124,1374921808,119999988000,47196335844,65149289532,94392607692,112345625376,4],p [l,A,c,e,b,h,dj,bB,bd,K,bF,b6,d0,fP,b1] [14108326036,4631234028,90756629844,8906237140,3272686068,5860412940,29243382156,16287322383,6156393124,1374921808,-3636065844,65149289532,94392607692,65149289532,4],p [l,A,M,c,dp,b,D,bB,bf,bX,F,O,dy,fJ,b1] [7054163018,2315617014,3078196562,59999974002,31998,1636343034,16287322383,-3655414770,4453118570,687460904,59999994000,13357115913,47196303846,14621659080,2],p [l,A,M,x,f,w,bS,b,D,N,bB,bf,bX,O,eC,b1] [14108326036,4631234028,6156393124,72803612160,90374350908,47196335844,47196335844,3272686068,32574644766,21588995532,16287322383,8906237140,1374921808,26714231826,112345625376,4],p [l,A,M,x,c,w,bS,b,bB,bf,bX,F,b6,dy,fL,b1] [14108326036,4631234028,6156393124,19495524108,90756629844,9747794052,9747794052,3272686068,-2436948513,8906237140,1374921808,81008811792,53428463652,74897083584,5860412940,4],p [l,A,M,c,b,h,bB,bf,bX,bF,fN,b6,d0,bQ,b1] [14108326036,4631234028,6156393124,120000012000,3272686068,5860412940,16287322383,8906237140,1374921808,119999988000,47196335844,65149289532,94392607692,112345625376,4],p [l,A,M,c,b,h,dj,bB,bf,bX,bF,b6,d0,fP,b1] [14108326036,4631234028,6156393124,90756629844,3272686068,5860412940,29243382156,16287322383,8906237140,1374921808,-3636065844,65149289532,94392607692,65149289532,4],p [l,A,M,c,e,b,D,bm,bC,N,dj,fd,gN,gP,b1] [14108326036,4631234028,6156393124,119999948004,8906237140,3272686068,5860412940,24659181100,28769282552,94392607692,474099604,65149289532,16287322383,1374921808,4],p [b,c,g,d,h,e,b0,bG,U,J,dj,eL,y,ba,bQ,b5] [278904382,294382989,188615455,140218744,23202853,59152591,262333384,375545236,262333384,339029383,16000,-342013668,38806904,26435584,23369774,1],p [b,c,g,h,e,b0,bG,U,J,dj,eL,y,ba,b7,bN,b5] [278904382,294382989,188615455,23202853,59152591,262333384,375545236,262333384,339029383,16000,-342013668,38806904,26435584,140218744,23369774,1],p [b,j,c,g,W,d,h,q,bg,b2,o,F,B,bW,fu,b5] [1673426292,232841424,4697660116,453601964,678090766,841312464,139217118,1913635860,-173999119,158613504,140218644,4504182140,1558720314,5861448018,1356085532,6],p [b,j,c,dp,g,d,h,q,bg,b2,o,F,B,bW,dU,b5] [278904382,38806904,1008957608,16000,188615455,140218744,23202853,318939310,-85503417,26435584,23369774,1202757534,259786719,976908003,339029383,1],p [b,j,x,f,w,W,d,h,q,N,bg,b2,o,B,ef,b5] [1115617528,155227616,2836444246,4075549654,1199386186,1953848006,560874976,92811412,1275757240,1071187766,634894335,105742336,93479096,1039146876,4505362486,4],p [b,j,x,c,g,W,d,h,bg,b2,o,F,b6,bW,eN,b5] [1673426292,232841424,1356085532,4697660116,453601964,678090766,841312464,139217118,-173999119,158613504,140218644,4504182140,3117440628,4505362486,354915546,6],p [b,j,x,c,g,d,h,d6,bC,bg,b2,o,F,bW,fx,b5] [1115617528,155227616,1356117532,2679712900,754461820,560874976,92811412,1195332948,1356181532,-2984285,105742336,93479096,4811030136,2551514480,236610364,4],p [b,j,c,g,d,h,e,bg,b2,o,bF,hN,b6,d0,l,b5] [1115617528,155227616,4035894432,754461820,560874976,92811412,236610364,634894335,105742336,93479096,4811030136,1953848006,2551514480,3907632012,4505362486,4],p [b,j,c,g,d,h,e,dj,bg,b2,o,bF,b6,d0,qc,b5] [1115617528,155227616,2679712900,754461820,560874976,92811412,236610364,1356181532,634894335,105742336,93479096,-452847408,2551514480,3907632012,2551514480,4],p [b,j,t,c,g,h,q,bm,bC,N,dj,f9,bg,b7,bN,b5] [3346852584,465682848,317227008,12107491296,2263385460,278434236,709831092,2347622564,3887258692,11722896036,181285904,7654543440,1904683005,1682624928,280437288,12],p [b,j,t,c,g,d,h,q,bm,bC,N,dj,f9,fZ,g0,b5] [3346852584,465682848,317227008,12107491296,2263385460,1682624928,278434236,709831092,2347622564,3887258692,11722896036,181285904,7654543440,1904683005,280437288,12]]
@[reducible] def c12:List FQ.C:=[p [l,A,M,f,V,g,e,bs,D,fE,N,U,bl,K,O,gD,bc] [2153954004,320957028,233465118,247632610,430416604,513813822,1089930150,6294914988,1314528897,58736918,6294818988,1600000302,-2853772904,181654926,2247003741,6294914988,6],p [l,A,M,i,c,f,r,g,e,D,bn,bh,K,O,gE,bj,bc] [717984668,106985676,77821706,200910041,146889468,1558111310,1120702614,171271274,363310050,854035897,2685674176,-524576249,60551642,694965501,29368459,293684590,2],p [l,A,M,i,f,V,r,g,e,bs,D,bp,bl,K,O,dN,bc] [717984668,106985676,77821706,1522490696,1704906432,146795122,533333434,171271274,363310050,293684590,854035897,2685674176,-524576249,60551642,694965501,29368459,2],p [l,A,M,i,f,g,e,bs,h,b0,U,bp,bl,K,eh,dB,bc] [7179846680,1069856760,778217060,7342906480,17438187540,1712712740,3633100500,4404797120,1590703960,8269236780,12674977360,12173455720,-5245762490,605516420,73397561,220287029,20],p [l,A,M,i,V,r,g,e,D,bn,dh,bh,K,O,d3,dn,bc] [717984668,106985676,77821706,376352890,146795122,680175729,171271274,363310050,854035897,1539536370,265084036,-524576249,60551642,694965501,440526885,29368459,2],p [l,A,M,i,f,V,g,e,bs,h,b0,U,bp,bl,K,e7,bc] [4307908008,641914056,466930236,5873883800,13105224720,880770732,1027627644,2179860300,1174738360,954422376,3200000604,6724215684,9065614896,-3147457494,363309852,29368459,12],p [l,A,M,i,f,V,g,e,bs,h,b0,U,bp,bl,K,ej,bc] [8615816016,1283828112,933860472,14097244320,30909402880,1761541464,2055255288,4359720600,1174738360,1908844752,6400001208,13448431368,20480706512,-6294914988,726619704,29368459,24],p [l,A,M,i,c,r,g,e,D,bn,dh,bh,K,O,ek,bj,bc] [717984668,106985676,77821706,743435041,146889468,1120702614,171271274,363310050,854035897,1906618521,779055655,-524576249,60551642,694965501,29368459,293684590,2],p [l,A,M,i,V,r,g,e,bs,D,bp,dw,bl,K,O,dN,bc] [717984668,106985676,77821706,670037480,146795122,533333434,171271274,363310050,293684590,854035897,1833220960,852453216,-524576249,60551642,694965501,29368459,2],p [l,A,M,r,g,e,bs,D,U,bp,bl,K,O,bY,eh,dB,bc] [7179846680,1069856760,778217060,8719093770,1712712740,3633100500,4404797120,4584475380,3955883590,12173455720,-5245762490,605516420,2993771420,1376187290,73397561,220287029,20],p [l,A,M,i,f,r,g,e,D,bn,bh,K,O,d3,dP,dn,bc] [7179846680,1069856760,778217060,1643527795,897827060,10471635340,1712712740,3633100500,8540358970,16578252840,-5245762490,605516420,6949655010,2203342020,73397561,220287029,20],p [l,A,M,V,r,g,e,bs,D,U,bp,bl,K,O,bY,e7,bc] [4307908008,641914056,466930236,880770732,6552612360,1027627644,2179860300,1174738360,4952612058,171603324,9065614896,-3147457494,363309852,3998189682,678728560,29368459,12],p [l,A,M,i,f,V,r,g,e,bs,D,bp,bl,K,O,ej,bc] [8615816016,1283828112,933860472,648812952,4012540144,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,20480706512,-6294914988,726619704,8339586012,29368459,24],p [l,A,M,c,r,g,e,D,U,bn,bh,K,O,bY,eB,bj,bc] [717984668,106985676,77821706,146889468,1606073679,171271274,363310050,752037782,101998115,1510935816,-524576249,60551642,592967386,137618729,29368459,293684590,2],p [l,A,M,V,r,g,e,bs,D,U,bp,bl,K,O,bY,dB,bc] [717984668,106985676,77821706,146795122,1092102060,171271274,363310050,293684590,825435343,28600554,1510935816,-524576249,60551642,666364947,211016290,29368459,2],p [l,A,M,c,r,g,e,D,j0,bp,bl,K,O,gF,bY,j1,bc] [7897831348,1176842436,856038766,799799228,14130285634,1883984014,3996410550,8476411832,611988690,17436278896,-5770338739,666068062,6726637476,151326713,2168441469,171726336,22],p [l,A,M,c,r,g,e,D,U,bn,bh,K,O,bY,el,bj,bc] [4307908008,641914056,466930236,293967628,8461703714,1027627644,2179860300,4512226692,611988690,9065614896,-3147457494,363309852,3557804316,238343194,29368459,1174738360,12],p [l,A,M,V,r,g,e,bs,D,bp,dw,bl,K,O,bY,ej,bc] [8615816016,1283828112,933860472,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,18474436440,2006270072,-6294914988,726619704,8339586012,1357457120,29368459,24],p [l,A,M,i,f,V,r,g,e,bs,D,bp,bl,K,O,fF,bc] [8615816016,1283828112,933860472,648812952,4012540144,1761541464,13448431368,2055255288,4359720600,1174738360,10248430764,20480706512,-6294914988,726619704,8339586012,29368459,24],p [l,A,M,c,f,g,e,h,b0,U,bn,bh,K,dP,d5,ek,bc] [12205739356,1818756492,1322969002,18943713996,19951339466,2911611658,6176270850,2704196732,21989302338,25513261418,12763274912,-8917796233,1029377914,411164826,13215934550,88098977,34],p [l,A,M,i,c,f,g,e,h,b0,U,bn,bh,K,d5,fc,bc] [717984668,106985676,77821706,293716590,1321627828,862670638,171271274,363310050,159070396,1708071794,1708071794,336197456,-524576249,60551642,881053770,29368459,2],p [l,A,M,i,c,f,g,e,h,b0,U,bn,bh,K,dP,em,bc] [1435969336,213971352,155643412,2202698425,293778936,5249556356,342542548,726620100,318140792,2241405228,2828774408,3021871632,-1049152498,121103284,29368459,29368459,4],p [l,A,M,i,c,f,g,e,h,b0,U,bn,bh,K,d5,el,bc] [4307908008,641914056,466930236,5873883800,293967628,12224453988,1027627644,2179860300,954422376,3200000604,6724215684,9065614896,-3147457494,363309852,1174738360,29368459,12],p [l,A,M,i,f,r,g,e,D,bn,bh,K,O,d3,d5,gG,bc] [8615816016,1283828112,933860472,62009848,1077392472,13155029816,2055255288,4359720600,10248430764,19893903408,-6294914988,726619704,8339586012,293401552,1761541464,29368459,24],p [l,A,M,f,r,g,e,bt,D,N,bn,bh,K,O,d3,gH,bc] [717984668,106985676,77821706,530168072,146827122,171271274,363310050,533348607,854035897,146795122,1804620406,-524576249,60551642,694965501,440526885,29368459,2],p [l,A,M,i,c,f,r,g,e,D,bn,bh,K,O,ek,bj,bc] [717984668,106985676,77821706,1522490696,146889468,1558111310,1120702614,171271274,363310050,854035897,2685674176,-524576249,60551642,694965501,29368459,293684590,2],p [l,A,M,f,r,g,e,bs,D,U,bp,bl,K,O,eh,dB,bc] [7179846680,1069856760,778217060,2752374580,7342906480,1712712740,3633100500,4404797120,3208288090,5332070880,12173455720,-5245762490,605516420,1617584130,73397561,220287029,20],p [l,A,M,i,f,V,r,g,e,D,bn,bh,K,O,d9,dn,bc] [7897831348,1176842436,856038766,2210010451,3188687482,733692572,12327728754,1883984014,3996410550,9394394867,18969770696,-5770338739,666068062,7644620511,88105377,234947672,22],p [l,A,M,i,r,g,e,bs,D,N,U,bp,bl,K,O,e7,bc] [4307908008,641914056,466930236,202042172,6552612360,1027627644,2179860300,1174738360,4952612058,880770732,171603324,9065614896,-3147457494,363309852,3998189682,29368459,12],p [l,A,M,i,f,r,g,e,bs,D,N,bp,bl,K,O,ej,bc] [8615816016,1283828112,933860472,2410354416,4012540144,13448431368,2055255288,4359720600,1174738360,10248430764,1761541464,20480706512,-6294914988,726619704,8339586012,29368459,24],p [l,A,M,c,f,r,g,e,D,U,bn,bh,K,O,eB,bj,bc] [717984668,106985676,77821706,146889468,275237458,1468454950,171271274,363310050,614419053,239616844,1510935816,-524576249,60551642,455348657,29368459,293684590,2],p [l,A,M,f,r,g,e,bs,D,N,U,bp,bl,K,O,dB,bc] [717984668,106985676,77821706,128442336,1027880892,171271274,363310050,293684590,761214175,146795122,92821722,1510935816,-524576249,60551642,602143779,29368459,2]]
@[reducible] def c13:List FQ.C:=[p [l,A,M,f,V,r,g,e,bs,D,U,bp,bl,K,O,e7,bc] [4307908008,641914056,466930236,1357457120,880770732,5873883800,1027627644,2179860300,1174738360,4273883498,850331884,9065614896,-3147457494,363309852,3319461122,29368459,12],p [l,A,M,i,V,r,g,e,D,bn,dh,bh,K,O,d9,em,bc] [7897831348,1176842436,856038766,615666710,733692572,12327728754,1883984014,3996410550,9394394867,17375426955,1594343741,-5770338739,666068062,7644620511,88105377,234947672,22],p [l,A,M,c,f,r,g,e,D,U,bn,bh,K,O,el,bj,bc] [4307908008,641914056,466930236,293967628,476686388,8223360520,1027627644,2179860300,4273883498,850331884,9065614896,-3147457494,363309852,3319461122,29368459,1174738360,12],p [l,A,M,i,r,g,e,bs,D,N,bp,dw,bl,K,O,dN,bc] [717984668,106985676,77821706,816832602,533333434,171271274,363310050,293684590,854035897,146795122,1833220960,852453216,-524576249,60551642,694965501,29368459,2],p [l,A,M,f,V,r,g,e,bs,D,U,bp,bl,K,O,dB,bc] [717984668,106985676,77821706,422032580,146795122,881085770,171271274,363310050,293684590,614419053,239616844,1510935816,-524576249,60551642,455348657,29368459,2],p [l,A,M,i,V,r,g,e,D,bn,dh,bh,K,O,d9,dn,bc] [7897831348,1176842436,856038766,615666710,733692572,12327728754,1883984014,3996410550,9394394867,17375426955,1594343741,-5770338739,666068062,7644620511,88105377,234947672,22],p [l,A,M,i,f,r,g,e,D,N,bn,bh,K,O,dx,dn,bc] [7179846680,1069856760,778217060,3917578515,5301680720,11207026140,1712712740,3633100500,8540358970,1467951220,18046204060,-5245762490,605516420,6949655010,88105377,205579213,20],p [l,A,M,i,f,V,r,g,e,D,bn,bh,K,O,dx,dn,bc] [7179846680,1069856760,778217060,2449627295,5301680720,1467951220,11207026140,1712712740,3633100500,8540358970,18046204060,-5245762490,605516420,6949655010,88105377,205579213,20],p [l,A,M,i,f,V,r,g,e,D,bn,bh,K,O,dx,em,bc] [7179846680,1069856760,778217060,2449627295,5301680720,1467951220,11207026140,1712712740,3633100500,8540358970,18046204060,-5245762490,605516420,6949655010,88105377,205579213,20],p [l,A,M,i,c,f,r,bQ,g,e,f1,bU,bp,bl,K,fH,bc] [717984668,106985676,77821706,1123455288,19644119,3848640946,181644636,217807314,171271274,363310050,18969319,655197902,3537254404,-666506287,60551642,39767599,2],p [l,A,M,i,f,r,bQ,g,f1,fE,N,U,bp,bl,bf,bX,bc] [4307908008,641914056,466930236,7298916197,19587930158,1567079004,233118711,1027627644,233118711,39767599,6767734802,5362820976,10724880288,-2249263366,2179860300,363309852,12],p [l,A,M,i,f,r,g,e,f2,bE,j6,N,U,bn,j7,bX,bc] [8615816016,1283828112,933860472,13898476261,38243385472,3833514141,2055255288,4359720600,466237422,466237422,79535198,13535469604,10026285819,21449760576,4498526732,726619704,24],p [l,A,x,w,bS,e,f2,D,N,bB,bd,K,F,O,dC,d3,bc] [4307908008,641914056,13469544936,2111717824,3139345468,2179860300,352421508,5124215382,1967672136,5732840995,466930236,363309852,4830153164,4169793006,25013444924,12682933216,12],p [l,A,x,c,w,bS,e,D,bB,bd,K,F,O,dC,d3,dP,bc] [4307908008,641914056,14908584810,3671071992,1406874808,2434502452,2179860300,5124215382,5732840995,466930236,363309852,9617197364,4169793006,30652189052,12682933216,176210754,12],p [l,A,x,c,w,bS,e,D,bB,bd,K,F,O,dC,d3,d9,bc] [717984668,106985676,2484764135,318160742,332373998,503645272,363310050,854035897,1126789510,77821706,60551642,1211286774,694965501,5598172492,1624347886,29368459,2],p [l,A,x,c,w,bS,e,D,bB,bd,K,F,O,dC,d3,dx,bc] [4307908008,641914056,14908584810,146856912,2581613168,3609240812,2179860300,5124215382,6907579355,466930236,363309852,4918243924,4169793006,33001665772,10333456496,176210754,12],p [l,A,x,c,g,e,bC,bB,bd,K,F,f3,dD,dW,dy,fM,bc] [358992334,53492838,902294203,631445455,85635637,181655025,2223890858,146842295,38910853,30275821,1612933931,29368459,1663539551,146842295,266666717,37938638,1],p [bd,bw,x,c,dp,g,d,b,h,b0,bm,d4,bf,gQ,fe,bx] [53492838,38910853,297128715,129831066,461783318,85635637,181655025,29368459,79535198,758898034,1612933931,358992334,1282228904,30275821,854035897,1],p [bd,bw,x,c,w,bJ,d,b,h,b0,bm,d4,bf,gT,bM,fe,bx] [320957028,233465118,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,2153954004,9540506696,230891659,181654926,6047782018,6],p [bw,c,w,bJ,d,b,h,D,bm,d4,b8,fg,fh,fQ,y,bM,bx] [233465118,8126967988,409752814,923566636,1089930150,176210754,51795824,425415364,4273384654,2153954004,1709952388,2555057340,3492724678,-230891659,320957028,181654926,6],p [l,c,w,bJ,d,b,h,D,bU,bG,db,dz,d1,h3,h4,h5,bx] [2153954004,3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,-923566636,2991668521,4709011344,320957028,233465118,181654926,6],p [b,j,t,i,f,V,d,h,q,J,fs,z,o,B,ft,b3] [9604044918,2587171002,3658683778,156910096826,1086993634750,703126235368,5488025688,1476243342,17434455114,207789222606,17434455114,-42042766993,914670944,14242812398,17434455114,2],p [b,j,t,x,f,d,be,e,b0,N,U,z,o,eM,ev,b3] [19208089836,5174342004,7317367556,48789678636,59707533968,10976051376,111176643192,6383285432,10688086776,42703718396,40212953616,-55674104963,1829341888,984162228,125939076612,4],p [b,j,t,i,c,f,r,d,q,J,z,o,B,fW,bj,b3] [9604044918,2587171002,3658683778,13108999187,791790932,108990464202,20106476808,5488025688,17434455114,77731971726,-14555073475,914670944,14242812398,738121671,7381216710,2],p [b,j,t,i,f,V,r,d,be,q,J,z,o,B,dY,b3] [9604044918,2587171002,3658683778,46324474382,115579889980,6589425778,5344043388,5488025688,7381216710,17434455114,77731971726,-14555073475,914670944,14242812398,738121671,2],p [b,j,t,f,r,d,be,bt,q,J,z,o,B,hy,dF,b3] [96040449180,25871710020,36586837780,383454608300,155542251520,54880256880,139706424880,111416774340,174344551140,350282533300,-145550734750,9146709440,142428123980,3294712889,4086503821,20],p [b,j,t,i,f,V,r,d,q,J,z,o,B,bK,dc,b3] [9604044918,2587171002,3658683778,24180824252,86055023140,6589425778,9034651743,5488025688,17434455114,55588321596,-14555073475,914670944,14242812398,11071825065,738121671,2],p [b,j,t,i,f,V,r,d,be,q,J,z,o,B,dS,b3] [19208089836,5174342004,7317367556,8995159384,142585179440,13178851556,40212953616,10976051376,9841622280,34868910228,96414209772,-29110146950,1829341888,28485624796,246040557,4],p [b,j,t,i,f,V,r,d,be,q,J,z,o,B,dT,b3] [38416179672,10348684008,14634735112,37673563328,324536848000,26357703112,80425907232,21952102752,9841622280,69737820456,212511664104,-58220293900,3658683776,56971249592,246040557,8],p [b,j,t,i,c,f,r,d,q,J,z,o,B,dG,bj,b3] [9604044918,2587171002,3658683778,46324474382,791790932,108990464202,20106476808,5488025688,17434455114,77731971726,-14555073475,914670944,14242812398,738121671,7381216710,2],p [b,j,t,i,f,V,r,d,be,q,J,z,o,B,dF,b3] [9604044918,2587171002,3658683778,2037174122,71292589720,6589425778,20106476808,5488025688,7381216710,17434455114,48207104886,-14555073475,914670944,14242812398,738121671,2],p [b,j,t,i,f,r,d,q,J,z,o,B,bK,bP,dc,b3] [96040449180,25871710020,36586837780,27651904735,662867458060,255082161880,54880256880,174344551140,489988958180,-145550734750,9146709440,142428123980,11876863980,3294712889,4086503821,20]]
@[reducible] def c14:List FQ.C:=[p [b,j,t,i,c,f,r,d,q,J,z,o,B,dH,bj,b3] [9604044918,2587171002,3658683778,2037174122,791790932,64703163942,34868910228,5488025688,17434455114,48207104886,-14555073475,914670944,14242812398,738121671,7381216710,2],p [b,j,t,f,r,d,be,q,J,z,o,B,bY,hy,dF,b3] [96040449180,25871710020,36586837780,383454608300,266959025860,54880256880,139706424880,174344551140,350282533300,-145550734750,9146709440,142428123980,111416774340,3294712889,4086503821,20],p [b,j,t,i,c,f,r,d,q,J,z,o,B,bP,dr,b3] [19208089836,5174342004,7317367556,383739889,1583581864,129406327884,54975387036,10976051376,34868910228,96414209772,-29110146950,1829341888,28485624796,738121671,738121671,4],p [b,j,t,i,f,r,d,q,J,z,o,B,bP,dk,bj,b3] [624262919670,168166115130,237814445570,121309679585,4005471899670,2113487904520,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,7579164443,378254236430,130],p [b,j,t,i,f,r,d,q,J,z,o,B,bP,dl,bj,b3] [1344566288520,362203940280,512215728920,389545169680,9280144412840,4412204758480,768323596320,2440823715960,6859845414520,-2037710286500,128053932160,1993993735720,12387060624,7579164443,674778396440,280],p [b,j,t,c,f,d,e,b0,U,J,z,o,bP,d5,dG,b3] [163268763606,43981907034,62197624226,426808588004,1414513153386,93296436696,54257926172,415622285636,504196879756,494747235022,-247436249075,15549406048,10333703554,332154755150,2214364853,34],p [b,j,t,i,c,f,r,d,q,J,z,o,B,d5,dH,b3] [9604044918,2587171002,3658683778,2037174122,791790932,64703163942,20106476808,5488025688,17434455114,48207104886,-14555073475,914670944,14242812398,7381216710,738121671,2],p [b,j,t,i,f,r,d,q,J,z,o,B,bP,d5,dk,b3] [624262919670,168166115130,237814445570,121309679585,4005471899670,1356979431660,356721669720,1133239582410,3033344939310,-946079775875,59453611360,925782805870,2502921957,378254236430,7579164443,130],p [b,j,t,i,f,r,d,q,J,z,o,B,bK,d5,dl,b3] [38416179672,10348684008,14634735112,21157482496,265146983224,72167866816,21952102752,69737820456,195995583272,-58220293900,3658683776,56971249592,8258040416,26357703112,246040557,8],p [b,j,t,f,r,d,bt,q,N,J,z,o,B,bK,fX,b3] [9604044918,2587171002,3658683778,86055023140,6589426578,5488025688,2445225165,17434455114,6589425778,55588321596,-14555073475,914670944,14242812398,11071825065,738121671,2],p [b,j,t,i,f,r,d,be,q,N,J,z,o,B,dF,b3] [9604044918,2587171002,3658683778,8626599900,71292589720,20106476808,5488025688,7381216710,17434455114,6589425778,48207104886,-14555073475,914670944,14242812398,738121671,2],p [b,j,t,i,f,V,r,d,q,J,z,o,B,bZ,dc,b3] [105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,2214365013,5904973368,22],p [b,j,t,i,f,r,d,be,q,N,J,z,o,B,dS,b3] [19208089836,5174342004,7317367556,22174010940,142585179440,40212953616,10976051376,9841622280,34868910228,13178851556,96414209772,-29110146950,1829341888,28485624796,246040557,4],p [b,j,t,i,f,r,d,be,q,N,J,z,o,B,dT,b3] [38416179672,10348684008,14634735112,64031266440,324536848000,80425907232,21952102752,9841622280,69737820456,26357703112,212511664104,-58220293900,3658683776,56971249592,246040557,8],p [b,j,t,i,f,r,d,be,q,N,J,z,o,B,dY,b3] [9604044918,2587171002,3658683778,52913900160,115579889980,5344043388,5488025688,7381216710,17434455114,6589425778,77731971726,-14555073475,914670944,14242812398,738121671,2],p [b,j,t,i,f,V,r,d,q,J,z,o,B,bZ,dr,b3] [105644494098,28458881022,40245521558,144198991057,880174304150,50340033428,221171244888,60368282568,191779006254,589327887426,-160105808225,10061380384,156670936378,2214365013,5904973368,22],p [b,j,t,i,f,r,d,q,J,z,o,B,bZ,dk,bj,b3] [1200505614750,323396375250,457335472250,291047582825,7687427979630,4110607606360,686003211000,2179306889250,5825654354190,-1819384184375,114333868000,1780351549750,2502921957,14960381153,798649002680,250],p [b,j,t,i,f,r,d,q,J,z,o,B,bZ,dl,bj,b3] [2497051678680,672664460520,951257782280,1024269644560,17234553909560,8406444162160,1426886678880,4532958329640,12739712912680,-3784319103500,237814445440,3703131223480,12387060624,14960381153,1589380096040,520],p [b,j,t,c,f,r,d,be,e,b0,U,z,o,dd,dG,b3] [9604044918,2587171002,3658683778,71142545948,16341515438,51668517770,5488025688,7381216710,3191642716,27946084460,31407497344,-14555073475,914670944,77731971726,738121671,2],p [b,j,t,i,r,d,be,e,b0,bG,U,z,o,dd,dH,b3] [9604044918,2587171002,3658683778,11303271259,10840379671,5488025688,7381216710,3191642716,38459814710,41617679108,15855522915,-14555073475,914670944,48207104886,738121671,2],p [b,j,t,c,r,bH,d,e,b0,bG,U,z,o,dd,dr,b3] [9604044918,2587171002,3658683778,33446921389,22143650930,22143650130,5488025688,3191642716,12394110031,15551974429,15855522915,-14555073475,914670944,77731971726,738121671,2],p [b,j,t,i,r,d,be,e,b0,bG,U,z,o,dd,dk,b3] [19208089836,5174342004,7317367556,27527353658,21680759342,10976051376,9841622280,6383285432,76919629420,83235358216,31711045830,-29110146950,1829341888,96414209772,246040557,4],p [b,j,t,c,r,d,be,e,b0,bG,U,z,o,dd,dl,b3] [38416179672,10348684008,14634735112,74737951876,118099470560,21952102752,9841622280,12766570864,98784551524,111416009116,63422091660,-58220293900,3658683776,212511664104,246040557,8],p [b,j,t,i,f,r,d,q,N,J,z,o,B,bV,dc,b3] [96040449180,25871710020,36586837780,208056074715,860550231400,201064768080,54880256880,174344551140,65894257780,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697,20],p [b,j,t,i,f,V,r,d,q,J,z,o,B,bV,dc,b3] [96040449180,25871710020,36586837780,142161816935,860550231400,65894257780,201064768080,54880256880,174344551140,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697,20],p [b,j,t,i,f,V,r,d,q,J,z,o,B,bV,dr,b3] [96040449180,25871710020,36586837780,142161816935,860550231400,65894257780,201064768080,54880256880,174344551140,555883215960,-145550734750,9146709440,142428123980,2214365013,5166851697,20],p [b,j,t,i,f,r,d,q,J,z,o,B,bV,dk,bj,b3] [912384267210,245781245190,347574958910,206178631205,5846449939650,3162106194580,521362440360,1656273235830,4429499646750,-1382731980125,86893739680,1353067177810,2502921957,11269772798,625995448910,190],p [b,j,t,i,f,r,d,q,J,z,o,B,bV,dl,bj,b3] [960404491800,258717100200,365868377800,353453703560,6628674580600,3328532836400,548802568800,1743445511400,4899889581800,-1455507347500,91467094400,1424281239800,6193530312,5634886399,658942577800,200],p [b,j,t,i,f,r,bH,d,dZ,bE,bU,J,z,o,ew,b3] [28812134754,7761513006,10976051334,77440827978,452888287166,25155792357,2738058490,16464077064,2034997989,11265599684,23436305631,268377912486,-49528886643,2744012832,2393732037,6],p [b,j,t,i,f,V,h,q,J,fs,z,b7,bN,B,ft,b3] [9604044918,2587171002,3658683778,156910096826,1086993634750,703126235368,1476243342,17434455114,207789222606,17434455114,-42042766993,5488025688,914670944,14242812398,17434455114,2],p [b,j,t,f,V,r,bH,q,N,J,z,b7,bN,B,eM,b3] [9604044918,2587171002,3658683778,122961106690,25849438890,5344043388,7381216710,17434455114,2883637018,62969538306,-12094667905,5488025688,914670944,14242812398,492081114,2],p [b,j,t,i,f,V,r,bH,dZ,U,J,z,b7,bN,jp,b3] [86436404262,23284539018,32928154002,90813986014,1265971190264,179437125634,86211300776,19669475510,11690368720,148930989236,537035749314,-103903661905,49392231192,8232038496,1595821358,18]]
@[reducible] def c15:List FQ.C:=[p [b,j,t,i,f,r,d,dZ,bE,f8,N,U,J,fY,bN,b3] [115248539016,31046052024,43904205336,385094689057,1675937126728,71570611665,65856308256,12927456030,12927456030,1595821358,340318186852,199397205471,652214811432,127899406820,10976051328,24],p [b,j,x,c,f,w,W,d,h,e,bg,b2,o,b6,de,bK,b3] [9604044918,2587171002,68313580894,46555334534,12881849458,11148223822,11148223822,5488025688,1476243342,3191642716,21408822171,3658683778,914670944,34868910228,92034268100,46017134050,2],p [b,j,x,c,f,w,W,d,e,bg,b2,o,b6,de,bK,bP,b3] [19208089836,5174342004,129245945078,16346015284,45446943476,27217258784,27217258784,10976051376,6383285432,44047847127,7317367556,1829341888,69737820456,238197458740,96955079240,1476243342,4],p [b,j,x,c,f,w,W,d,e,bg,b2,o,b6,de,bK,bZ,b3] [9604044918,2587171002,64622972539,791790932,32565094018,16069034962,16069034962,5488025688,3191642716,26329633311,3658683778,914670944,34868910228,131400757220,36175511770,738121671,2],p [b,j,x,f,w,W,d,e,N,bg,b2,o,b6,de,bK,bV,b3] [19208089836,5174342004,116067093522,97992284152,37058881064,37058881064,10976051376,6383285432,13178851556,53889469407,7317367556,1829341888,69737820456,257880703300,77271834680,1476243342,4],p [b,j,x,c,d,bC,bg,b2,o,bW,dD,dW,F,ew,fw,b3] [19208089836,5174342004,111176641592,57680828860,10976051376,244038543972,17137055623,7317367556,1829341888,10688086776,203825590356,14762433420,63422091660,2952486684,5426661304,4],p [b,j,t,x,c,f,w,W,h,e,bg,b7,bN,b6,de,bK,b3] [9604044918,2587171002,3658683778,68313580894,46555334534,12881849458,11148223822,11148223822,1476243342,3191642716,21408822171,5488025688,914670944,34868910228,92034268100,46017134050,2],p [b,j,t,x,c,f,w,W,e,bg,b7,bN,b6,de,bK,bP,b3] [19208089836,5174342004,7317367556,129245945078,16346015284,45446943476,27217258784,27217258784,6383285432,44047847127,10976051376,1829341888,69737820456,238197458740,96955079240,1476243342,4],p [b,j,t,x,c,f,w,W,e,bg,b7,bN,b6,de,bK,bZ,b3] [9604044918,2587171002,3658683778,64622972539,791790932,32565094018,16069034962,16069034962,3191642716,26329633311,5488025688,914670944,34868910228,131400757220,36175511770,738121671,2],p [b,j,t,x,f,w,W,e,N,bg,b7,bN,b6,de,bK,bV,b3] [19208089836,5174342004,7317367556,116067093522,97992284152,37058881064,37058881064,6383285432,13178851556,53889469407,10976051376,1829341888,69737820456,257880703300,77271834680,1476243342,4],p [b,j,t,x,c,bC,bg,b7,bN,bW,dD,dW,F,ew,fw,b3] [19208089836,5174342004,7317367556,111176641592,57680828860,244038543972,17137055623,10976051376,1829341888,10688086776,203825590356,14762433420,63422091660,2952486684,5426661304,4],p [b2,b9,x,c,w,W,y,h,q,bm,bC,bL,b7,b8,eP,eQ,br] [1293585501,1829341889,35869481156,5181280779,2374622203,2374622203,2744012844,738121671,1595821358,4644343274,9598469124,4802022459,26897777537,1712690829,457335472,19809077317,1],p [b2,b9,x,c,f,w,W,y,h,d6,q,bL,b7,g2,bq,eQ,br] [1293585501,1829341889,34156790327,269100242,6440924729,5574111911,5574111911,2744012844,738121671,14242812398,1595821358,4802022459,33296756953,799872427,457335472,23008567025,1],p [b9,x,c,f,w,y,h,d6,q,bL,ju,eS,eT,eU,ba,bq,br] [14634735112,168652355548,186221338136,6934502544,33444671466,21952102752,5904973368,113942499184,12766570864,38416179672,33444671466,101763016776,71157295602,-11973091327,10348684008,3658683776,8],p [b,x,c,y,h,e,bz,bu,ex,ey,ez,dU,bF,b6,dt,br] [4802022459,34156790327,40000003000,2744012844,738121671,1595821358,-14347713530,17522399556,1293585501,1829341889,457335472,16722335733,15855522915,17434455114,34156790847,1],p [b,x,f,w,W,y,h,e,bz,bu,ex,ey,ez,ef,b6,e6,br] [9604044918,68313580654,104916117558,34156790847,34156790847,5488025688,1476243342,3191642716,39618154634,35044799112,2587171002,3658683778,914670944,69025701075,34868910228,22470366541,2],p [b,x,f,w,W,y,h,e,bt,bz,bu,ex,ey,ez,b6,fy,br] [4802022459,11148223302,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,23008567025,-3199489708,17522399556,1293585501,1829341889,457335472,17434455114,23277667267,1],p [b,x,c,y,h,bm,bC,bU,bz,bu,ex,ey,ez,dD,fz,br] [4802022459,34156790327,5843212153,2744012844,738121671,15855522915,16722335733,17434455114,2374622203,17522399556,1293585501,1829341889,457335472,50012313762,1595821358,1],p [b,j,t,i,f,V,g,d,h,q,J,fs,z,o,B,ft,b4] [15715816674,1756645274,973883504,142749847466,918444138158,648111000870,6841990612,7777324064,1094065774,15861094074,175166565644,15861094074,-35876229837,1296220674,12907688052,15861094074,2],p [b,j,t,c,g,d,be,e,b0,bm,N,U,z,o,eM,ev,b4] [47147450022,5269935822,2921650512,27785572786,20525971836,23331972192,98899834542,8860218066,67814900894,38292282890,77018516662,62344591224,-52230488095,3888662022,1094065774,115310821152,6],p [b,j,t,i,c,f,g,d,e,b0,U,J,z,o,fW,bj,b4] [15715816674,1756645274,973883504,24616480715,5318,49377605324,6841990612,7777324064,2953406022,9840872668,20781530408,49377598124,-9624370559,1296220674,547032887,5470328870,2],p [b,j,t,i,f,V,g,d,be,q,U,J,z,o,B,dY,b4] [15715816674,1756645274,973883504,38292302890,32966613396,5470323552,6841990612,7777324064,5470328870,6020221406,9840872668,49377598124,-9624370559,1296220674,3066815384,547032887,2],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dF,b4] [15715816674,1756645274,973883504,21881310962,22025955656,6841990612,7777324064,5470328870,2953406022,9840872668,5470323552,20781530408,27496282644,-9624370559,1296220674,547032887,2],p [b,j,t,i,f,g,d,q,N,U,J,z,o,B,bK,dc,b4] [15715816674,1756645274,973883504,30086804267,16555626786,6841990612,7777324064,3285056971,5470323552,12576037103,32966611514,-9624370559,1296220674,331650949,8205493305,547032887,2],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dS,b4] [94294900044,10539871644,5843301024,142228523512,132155733936,41051943672,46663944384,21881315480,17720436132,59045236008,32821941312,124689182448,164977695864,-57746223354,7777324044,547032887,12],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dT,b4] [188589800088,21079743288,11686602048,328219677984,351836729792,82103887344,93327888768,21881315480,35440872264,118090472016,65643882624,249378364896,373718022688,-115492446708,15554648088,547032887,24],p [b,j,t,i,c,f,r,g,d,q,J,z,o,B,dG,bj,b4] [15715816674,1756645274,973883504,28451430222,5318,7814544508,20781530408,6841990612,7777324064,15861094074,49377598124,-9624370559,1296220674,12907688052,547032887,5470328870,2],p [b,j,t,i,f,r,g,d,be,q,N,J,z,o,B,dY,b4] [15715816674,1756645274,973883504,33921753774,13284868060,9840872668,6841990612,7777324064,5470328870,15861094074,5470323552,49377598124,-9624370559,1296220674,12907688052,547032887,2],p [b,j,t,i,r,g,d,be,q,N,J,z,o,B,F,dF,b4] [15715816674,1756645274,973883504,1099780554,20781530408,6841990612,7777324064,5470328870,15861094074,5470323552,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887,2],p [b,j,t,r,g,d,q,J,z,o,B,bK,bP,bY,F,dc,b4] [78579083370,8783226370,4869417520,131259229915,34209953060,38886620320,79305470370,137481439810,-48121852795,6481103370,64538440260,39885,1367580888,28690539660,125037090380,1367583547,10],p [b,j,t,i,r,g,d,be,q,N,J,z,o,B,F,dS,b4] [94294900044,10539871644,5843301024,17539341064,124689182448,41051943672,46663944384,21881315480,95166564444,32821941312,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887,12],p [b,j,t,i,r,g,d,be,q,N,J,z,o,B,F,dT,b4] [188589800088,21079743288,11686602048,78841313088,249378364896,82103887344,93327888768,21881315480,190333128888,65643882624,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887,24]]
@[reducible] def c16:List FQ.C:=[p [b,j,t,c,r,g,d,q,J,z,o,B,bY,F,dH,bj,b4] [15715816674,1756645274,973883504,5318,31722188148,6841990612,7777324064,15861094074,27496282644,-9624370559,1296220674,12907688052,4370542998,25007428712,547032887,5470328870,2],p [b,j,t,c,r,g,d,q,J,z,o,B,bP,bY,F,dr,b4] [31431633348,3513290548,1947767008,10636,52503718556,13683981224,15554648128,31722188148,54992565288,-19248741118,2592441348,25815376104,547032887,11476250431,50014857424,547032887,4],p [b,j,t,r,g,d,q,J,z,o,B,bP,bY,F,dk,bj,b4] [2043056167620,228363885620,126604855520,4014476818240,889458779560,1011052128320,2061942229620,3355704227080,-1251168172670,168508687620,1677999446760,5470312916,704927721300,3688590765840,10940660399,601735803440,260],p [b,j,t,r,g,d,q,J,z,o,B,bP,bY,F,dl,bj,b4] [4400428668720,491860676720,272687381120,8444584031920,1915757371360,2177650737920,4441106340720,7698960629360,-2694823756520,362941788720,3614152654560,21881283572,1333156223740,7002077061280,10940660399,1094064923120,560],p [b,j,t,c,g,d,e,z,o,bP,bY,bF,dV,b6,dt,dU,b4] [15715816674,1756645274,973883504,27496287962,6841990612,7777324064,2953406022,-9624370559,1296220674,547032887,45542647817,79999994000,16410986610,31722188148,70159128532,5614967164,2],p [b,j,t,i,c,f,g,d,q,U,J,z,o,B,d5,dG,b4] [15715816674,1756645274,973883504,38292302890,5318,27496289844,6841990612,7777324064,6020221406,9840872668,49377598124,-9624370559,1296220674,3066815384,5470328870,547032887,2],p [b,j,t,i,c,r,g,d,q,U,J,z,o,B,d5,dH,b4] [15715816674,1756645274,973883504,8133171358,5318,8277816052,6841990612,7777324064,3357379718,12503714356,27496282644,-9624370559,1296220674,403973696,5470328870,547032887,2],p [b,j,t,i,c,f,g,d,e,b0,U,J,z,o,bP,dr,b4] [31431633348,3513290548,1947767008,41027468125,10636,54992579688,13683981224,15554648128,5906812044,41563060816,52503718556,54992565288,-19248741118,2592441348,547032887,547032887,4],p [b,j,t,i,r,g,d,e,q,U,J,z,o,bP,d5,dk,b4] [2043056167620,228363885620,126604855520,1139367661620,966709828440,889458779560,1011052128320,166295936160,217646846700,1844295382920,3355704227080,-1251168172670,168508687620,5470312916,601735803440,10940660399,260],p [b,j,t,i,r,g,d,q,U,J,z,o,B,bK,d5,dl,b4] [188589800088,21079743288,11686602048,119479371776,77452572868,82103887344,93327888768,40288620432,150044508456,329955455544,-115492446708,15554648088,4847748168,21881283572,65643882624,547032887,24],p [b,j,t,i,f,V,g,d,q,U,J,z,o,B,bK,fX,b4] [15715816674,1756645274,973883504,800,16555626786,5470323552,6841990612,7777324064,3285056971,12576037103,32966611514,-9624370559,1296220674,331650949,8205493305,547032887,2],p [b,j,t,c,g,d,bt,q,J,e5,z,o,B,F,dG,bj,b4] [15715816674,1756645274,973883504,5318,6841990612,7777324064,20781530408,15861094074,144637494,49232960630,-9624370559,1296220674,12907688052,90651376752,547032887,5470328870,2],p [b,j,t,i,f,g,d,be,bt,q,N,J,z,o,B,dY,b4] [15715816674,1756645274,973883504,43762626442,13284868060,6841990612,7777324064,5470328870,9840872668,15861094074,5470323552,49377598124,-9624370559,1296220674,12907688052,547032887,2],p [b,j,t,i,g,d,be,bt,q,N,J,z,o,B,F,dF,b4] [15715816674,1756645274,973883504,21881310962,6841990612,7777324064,5470328870,20781530408,15861094074,5470323552,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887,2],p [b,j,t,i,g,d,bt,q,N,J,z,o,B,bZ,F,dc,b4] [172873983414,19323098014,10712718544,314543860327,75261896732,85550564704,228596834488,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096,22],p [b,j,t,i,g,d,be,bt,q,N,J,z,o,B,F,dS,b4] [94294900044,10539871644,5843301024,142228523512,41051943672,46663944384,21881315480,124689182448,95166564444,32821941312,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887,12],p [b,j,t,i,g,d,be,bt,q,N,J,z,o,B,F,dT,b4] [188589800088,21079743288,11686602048,328219677984,82103887344,93327888768,21881315480,249378364896,190333128888,65643882624,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887,24],p [b,j,t,r,g,d,bt,q,bG,J,z,o,B,F,dH,bj,b4] [15715816674,1756645274,973883504,27351645150,6841990612,7777324064,4370537680,15861091415,5318,27496282644,-9624370559,1296220674,12907685393,25007428712,547032887,5470328870,2],p [b,j,t,i,r,g,d,q,N,J,z,o,B,bZ,F,dc,b4] [172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096,22],p [b,j,t,i,r,g,d,q,N,J,z,o,B,bZ,F,dr,b4] [172873983414,19323098014,10712718544,85947025839,228596834488,75261896732,85550564704,174472034814,43762572462,346221740044,-105868076149,14258427414,141984568572,1641098661,143793881450,4376263096,22],p [b,j,t,r,g,d,bt,q,J,z,o,B,bZ,F,dk,bj,b4] [3928954168500,439161318500,243470876000,6591745876780,1710497653000,1944331016000,1229392242900,3965273518500,6436445627720,-2406092639750,324055168500,3226922013000,5470312916,7127107244560,21881318139,1312877758840,500],p [b,j,t,r,g,d,bt,q,J,z,o,B,bZ,F,dl,bj,b4] [8172224670480,913455542480,506419422080,14113447677460,3557835118240,4044208513280,1944458957340,8247768918480,14298069740240,-5004672690680,674034750480,6711997787040,21881283572,13003857399520,21881318139,2625755411320,1040],p [b,j,t,c,r,g,d,be,bt,q,z,o,B,F,dd,dG,b4] [15715816674,1756645274,973883504,43907274572,38292302890,6841990612,7777324064,5470328870,20926167902,15861094074,-9624370559,1296220674,12907688052,90940651740,49377598124,547032887,2],p [b,j,t,c,r,g,d,be,bt,q,z,o,B,F,dd,dH,b4] [15715816674,1756645274,973883504,22025959092,16410987410,6841990612,7777324064,5470328870,31866825642,15861094074,-9624370559,1296220674,12907688052,79999994000,27496282644,547032887,2],p [b,j,t,i,c,bH,g,d,bt,q,z,o,B,F,dd,dr,b4] [15715816674,1756645274,973883504,16410987410,27496287962,16410986610,6841990612,7777324064,37337155312,15861094074,-9624370559,1296220674,12907688052,79999994000,49377598124,547032887,2],p [b,j,t,i,c,g,d,be,bt,q,z,o,B,F,dd,dk,b4] [94294900044,10539871644,5843301024,109406582200,132155754552,41051943672,46663944384,21881315480,289666878312,95166564444,-57746223354,7777324044,77446128312,479999964000,164977695864,547032887,12],p [b,j,t,r,g,d,be,bt,q,bG,z,o,B,F,dd,dl,b4] [188589800088,21079743288,11686602048,262575795360,82103887344,93327888768,21881315480,52446452160,36296058856,308074140064,-115492446708,15554648088,855186592,959999928000,373718022688,547032887,24],p [b,j,t,c,g,d,e,z,o,eM,bZ,bF,dV,b6,d0,dt,b4] [1178686250550,131748395550,73041262800,1818226372410,513149295900,583299304800,221505451650,-681161921135,97216550550,8133174158,28827705288,5999999550000,2184218810670,2379164111100,3436031521670,5927052401940,150],p [b,j,t,i,f,V,r,g,d,be,q,J,z,o,B,dY,b4] [15715816674,1756645274,973883504,28451430222,13284868060,5470323552,9840872668,6841990612,7777324064,5470328870,15861094074,49377598124,-9624370559,1296220674,12907688052,547032887,2],p [b,j,t,V,r,g,d,be,bt,q,J,z,o,B,F,dF,b4] [15715816674,1756645274,973883504,5470323552,16410987410,6841990612,7777324064,5470328870,4370542998,15861094074,27496282644,-9624370559,1296220674,12907688052,19537105160,547032887,2],p [b,j,t,i,g,d,bt,q,N,J,z,o,B,bV,F,dc,b4] [157158166740,17566452740,9738835040,309073535975,68419906120,77773240640,207815304080,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209,20],p [b,j,t,V,r,g,d,be,bt,q,J,z,o,B,F,dS,b4] [94294900044,10539871644,5843301024,32821941312,109406582200,41051943672,46663944384,21881315480,15282600248,95166564444,164977695864,-57746223354,7777324044,77446128312,117222630960,547032887,12]]
@[reducible] def c17:List FQ.C:=[p [b,j,t,i,V,r,g,d,be,q,J,z,o,B,F,dT,b4] [188589800088,21079743288,11686602048,13197430464,65643882624,249378364896,82103887344,93327888768,21881315480,190333128888,373718022688,-115492446708,15554648088,154892256624,146920000000,547032887,24],p [b,j,t,i,r,g,d,q,N,J,z,o,B,bV,F,dc,b4] [157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209,20],p [b,j,t,i,r,g,d,q,N,J,z,o,B,bV,F,dr,b4] [157158166740,17566452740,9738835040,101258231895,207815304080,68419906120,77773240640,158610940740,54703235520,329666115140,-96243705590,12962206740,129076880520,1641098661,85964474200,3829230209,20],p [b,j,t,r,g,d,bt,q,J,z,o,B,bV,F,dk,bj,b4] [2986005168060,333762602060,185037865760,5060053745180,1299978216280,1477691572160,967159982100,3013607874060,4896074927400,-1828630406210,246281928060,2452460729880,5470312916,5407849005200,16410989269,1039361474880,380],p [b,j,t,r,g,d,bt,q,J,z,o,B,bV,F,dl,bj,b4] [6286326669600,702658109600,389553401600,11050063414260,2736796244800,3110929625600,1638807590540,6344437629600,10998515184800,-3849748223600,518488269600,5163075220800,21881283572,10002967230400,16410989269,2188129420800,800],p [b,j,t,c,g,d,e,z,o,eM,bV,bF,dV,b6,d0,dt,b4] [78579083370,8783226370,4869417520,130824326590,34209953060,38886620320,14767030110,-47012333925,6481103370,221903774,2402308774,399999970000,164833057570,158610940740,228267998520,433573767180,10],p [b,j,t,i,c,f,bH,g,d,dZ,bG,U,J,z,o,ew,b4] [31431633348,3513290548,1947767008,72854493928,6068367731,135726646340,8094943592,13683981224,15554648128,711428537,13451857670,17612744258,130250572912,-24497970562,2592441348,1476703011,4],p [b,j,t,i,f,V,r,g,dZ,bE,f8,U,J,z,b7,bN,b4] [125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,5799120170,5799120170,984468674,124096884381,261102561712,-54675260592,62218592512,10369765392,16],p [b,j,t,i,f,V,r,g,d,dZ,bE,f8,U,J,fY,bN,b4] [125726533392,14053162192,7791068032,4776068247,325892638080,189694577724,47416019683,54735924896,62218592512,5799120170,5799120170,984468674,124096884381,261102561712,54675260592,10369765392,16],p [b,j,x,c,g,W,d,h,q,bg,b2,o,F,B,de,bK,b4] [47147450022,5269935822,144833436756,118303757840,3970346932,16555624904,23331972192,3282197322,47583282222,51676782059,2921650512,3888662022,173777482384,38723064156,223444378696,111722189348,6],p [b,j,x,c,w,W,d,q,bg,b2,o,F,B,de,bK,bP,b4] [94294900044,10539871644,273255886902,73873948800,2999963876,44051907548,46663944384,95166564444,106088728553,5843301024,7777324044,303792333808,77446128312,567235992532,234385036436,3282197322,12],p [b,j,x,c,w,W,d,q,bg,b2,o,F,B,de,bK,bZ,b4] [15715816674,1756645274,45542647817,6841995930,2323436936,9165427548,7777324064,15861094074,20872479933,973883504,1296220674,43338283808,12907688052,103656546872,29946957956,547032887,2],p [b,j,x,w,g,W,d,q,bg,b2,o,F,B,de,bK,bV,b4] [94294900044,10539871644,273255886902,33111281716,8230002360,65933223028,46663944384,95166564444,127970044033,5843301024,7777324044,216267071888,77446128312,610998623492,190622405476,3282197322,12],p [b,j,x,c,g,d,bC,bg,b2,o,F,ew,dD,dW,bW,fw,b4] [15715816674,1756645274,32966610714,20787255024,6841990612,7777324064,82199571344,5455193407,973883504,1296220674,79999994000,1094065774,61418040936,5470328870,9840872668,1422857074,2],p [b2,b9,c,g,W,y,h,e,q,bm,bL,b7,b8,g2,bq,eQ,bv] [5269935822,2921650512,101748132456,3970346932,16555624904,23331972192,3282197322,582395054,8277823012,78610918420,47147450022,182417204764,95166563964,4184312615,3888662022,111722189348,6],p [b9,c,g,W,y,h,q,bm,bL,b7,b8,eS,eT,eU,ba,bq,bv] [2921650512,214635111912,3970346932,16555624904,23331972192,3282197322,8860218066,77446128312,47147450022,69530225308,96331354072,110557399240,1164790108,-4184312615,5269935822,3888662022,6],p [b,c,r,g,y,h,e,bC,bU,b8,bz,dz,bu,ex,ey,ez,bv] [7857908337,29027475339,1760,3420995306,3888662032,547032887,1476703011,8277812452,3791640811,15861093994,-30270926,12069451503,14695770659,878322637,486941752,648110337,1],p [b,b2,i,c,g,W,y,h,e,b8,bu,eZ,bQ,dJ,la,b6,bv] [47147450022,5269935822,33111270928,292081240224,3970346932,16555624904,23331972192,3282197322,8860218066,173777482384,88174623954,-4184312615,2921650512,3888662022,111722189348,95166564444,6],p [b,b2,i,c,g,W,y,h,bm,bu,eZ,bQ,dJ,dD,fz,lg,bv] [47147450022,5269935822,95166563964,118303757840,3970346932,16555624904,23331972192,3282197322,173777482384,88174623954,-4184312615,2921650512,3888662022,78610917940,8860218066,111722189348,6],p [l,A,M,f,V,e,bs,h,D,N,U,bl,K,hT,gD,b1] [7054163018,2315617014,3078196562,2315899494,1635613612,4453118570,39166836588,2854098513,76107957,28257851030,16211214426,-20947037489,687460904,545447678,47348551758,2],p [l,A,M,i,f,r,e,D,bn,bh,K,O,d3,gE,bj,b1] [14108326036,4631234028,6156393124,30516433410,80727803184,48467386248,8906237140,32574644766,116727325932,-23674275879,1374921808,26714231826,5348319132,1636343034,27060068604,4],p [l,A,M,i,f,V,e,bs,D,bp,bl,K,O,dN,lE,b1] [14108326036,4631234028,6156393124,114544076376,129181148316,27060068604,8906237140,16363430340,32574644766,127423964196,-23674275879,1374921808,26714231826,1636343034,304431828,4],p [l,A,M,i,f,e,f2,D,N,bn,bh,K,O,lH,lJ,b1] [14108326036,4631234028,6156393124,43727994768,74636380516,8906237140,2727238390,32574644766,43423498944,78333673176,-15492560709,1374921808,26714231826,272723839,48785859192,4],p [l,A,M,i,e,bs,h,b0,U,bp,dw,bl,K,eh,dB,b1] [70541630180,23156170140,30781965620,73488386640,44531185700,217117494720,29302064700,269078526900,297412487280,2587482720,36663045420,-118371379395,6874609040,6765017151,1416698019,20],p [l,A,M,i,f,V,r,e,D,bn,bh,K,O,d3,dn,b1] [14108326036,4631234028,6156393124,65758217184,63727426956,27060068604,7877283342,8906237140,32574644766,78333673176,-23674275879,1374921808,26714231826,24545145510,1636343034,4],p [l,A,M,i,f,V,r,e,bs,D,bp,bl,K,O,e7,b1] [14108326036,4631234028,6156393124,22122402944,31000566276,27060068604,32422428852,8906237140,10908953560,32574644766,61970242836,-23674275879,1374921808,26714231826,272723839,4],p [l,A,M,i,f,V,r,e,bs,D,bp,bl,K,O,ej,b1] [28216652072,9262468056,12312786248,66062713008,105636946792,54120137208,64844857704,17812474280,10908953560,65149289532,145758392792,-47348551758,2749843616,53428463652,272723839,8],p [l,A,M,i,f,r,e,D,bn,bh,K,O,dP,ek,bj,b1] [70541630180,23156170140,30781965620,407107568145,323414228940,269078526900,44531185700,162873223830,530153438340,-118371379395,6874609040,133571159130,1337079783,6844635387,108558747360,20],p [l,A,M,i,f,e,bs,D,N,bp,bl,K,O,gF,dN,b1] [141083260360,46312340280,61563931240,1408050114315,1279634210040,89062371400,165156462540,325746447660,269078526900,1268151005400,-236742758790,13749218080,267142318260,76107957,16287322383,40],p [l,A,M,i,f,r,e,D,N,bn,bh,K,O,dP,dn,b1] [14108326036,4631234028,6156393124,23273706843,14637135936,48785859192,8906237140,32574644766,10696638264,61970242836,-23674275879,1374921808,26714231826,818171517,818171517,4],p [l,A,M,i,f,r,e,bs,D,N,bp,bl,K,O,e7,b1] [14108326036,4631234028,6156393124,49182471548,31000566276,32422428852,8906237140,10908953560,32574644766,27060068604,61970242836,-23674275879,1374921808,26714231826,272723839,4],p [l,A,M,i,f,r,e,bs,D,N,bp,bl,K,O,ej,b1] [28216652072,9262468056,12312786248,120182850216,105636946792,64844857704,17812474280,10908953560,65149289532,54120137208,145758392792,-47348551758,2749843616,53428463652,272723839,8]]
@[reducible] def c18:List FQ.C:=[p [l,A,M,i,r,e,h,b0,U,dh,bh,K,fc,eB,bj,b1] [70541630180,23156170140,30781965620,73488386640,105971264640,44531185700,29302064700,274253492340,299999970000,256368022860,-118371379395,6874609040,1337079783,6844635387,108558747360,20],p [l,A,M,i,e,bs,D,N,bp,dw,bl,K,O,gC,dN,b1] [141083260360,46312340280,61563931240,770135708220,89062371400,165156462540,325746447660,269078526900,628333900380,639817105020,-236742758790,13749218080,267142318260,76107957,16287322383,40],p [l,A,M,i,V,e,bs,h,D,U,bp,dw,bl,K,dB,b1] [14108326036,4631234028,6156393124,1167643026,27060068604,8906237140,16363430340,5708197026,152215914,32422428852,14047530846,47922711990,-23674275879,1374921808,1636343034,4],p [l,A,M,i,V,e,h,b0,U,bn,dh,bh,K,fc,dn,b1] [14108326036,4631234028,6156393124,25712788536,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517,4],p [l,A,M,i,V,e,bs,h,D,U,bp,dw,bl,K,e7,b1] [14108326036,4631234028,6156393124,6622119806,27060068604,8906237140,10908953560,5708197026,152215914,32422428852,14047530846,47922711990,-23674275879,1374921808,272723839,4],p [l,A,M,i,V,e,h,b0,U,bn,dh,bh,K,dP,em,b1] [14108326036,4631234028,6156393124,5258500611,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517,4],p [l,A,M,i,r,e,D,U,bn,bh,K,O,dP,el,bj,b1] [917041192340,301030211820,400165553060,623467627650,4299732614280,578905414100,1276351181490,841000728300,3058998881700,-1538827932135,89369917520,895424340390,24226672566,13689270774,1274371007940,260],p [l,A,M,i,V,e,h,b0,U,bn,dh,bh,K,dP,dn,b1] [14108326036,4631234028,6156393124,5258500611,10696638264,8906237140,5860412940,32422428852,48785859192,5865815676,56104427160,-23674275879,1374921808,818171517,818171517,4],p [l,A,M,i,f,r,e,bs,D,N,bp,bl,K,O,fF,b1] [28216652072,9262468056,12312786248,120182850216,105636946792,64844857704,17812474280,10908953560,65149289532,54120137208,145758392792,-47348551758,2749843616,53428463652,272723839,8],p [l,A,M,f,e,D,N,U,bn,dh,bh,K,O,d3,gH,b1] [14108326036,4631234028,6156393124,25361728440,8906237140,24697361424,27060068604,7877283342,51273540576,27060132600,-23674275879,1374921808,18836948484,24545145510,1636343034,4],p [l,A,M,i,f,r,e,D,bn,bh,K,O,d9,ek,bj,b1] [141083260360,46312340280,61563931240,927866917845,727053244860,538157053800,89062371400,325746447660,1113790068000,-236742758790,13749218080,267142318260,1337079783,15026350557,257229888210,40],p [l,A,M,i,f,V,e,bs,D,bp,bl,K,O,lK,dN,b1] [70541630180,23156170140,30781965620,561684728115,628400911470,134539263450,44531185700,87144708690,162873223830,627986866140,-118371379395,6874609040,133571159130,76107957,8105607213,20],p [l,A,M,r,e,bs,bt,D,dw,bl,K,O,F,eh,dB,b1] [70541630180,23156170140,30781965620,70900903920,44531185700,217117494720,226511583360,162873223830,39250528140,-118371379395,6874609040,133571159130,599999940000,6765017151,1416698019,20],p [l,A,M,i,f,V,r,e,D,bn,bh,K,O,d9,dn,b1] [155191586396,50943574308,67720324364,453343788414,553730823456,248570463624,356646717372,97968608540,358321092426,812580113916,-260417034669,15124139888,293856550086,4909029102,13090744272,44],p [l,A,M,r,e,D,bn,dh,bh,K,O,F,fc,eB,bj,b1] [70541630180,23156170140,30781965620,405971234640,44531185700,162873223830,226511583360,29856439500,-118371379395,6874609040,133571159130,146976773280,1337079783,6844635387,108558747360,20],p [l,A,M,V,e,bs,D,bp,dw,bl,K,O,F,gC,dN,b1] [141083260360,46312340280,61563931240,269078526900,89062371400,165156462540,325746447660,127276719060,1140874286340,-236742758790,13749218080,267142318260,1002114362640,76107957,16287322383,40],p [l,A,M,r,e,bs,D,N,bp,bl,K,O,F,eh,dB,b1] [70541630180,23156170140,30781965620,234992135540,44531185700,154697142980,162873223830,62420351740,164091231620,-118371379395,6874609040,133571159130,209397125020,3643999564,4537715606,20],p [l,A,M,r,e,D,N,bn,dh,bh,K,O,d9,F,dn,b1] [155191586396,50943574308,67720324364,356646717372,97968608540,358321092426,248570463624,110665861878,701914252038,-260417034669,15124139888,293856550086,4909029102,850097680620,13090744272,44],p [l,A,M,r,e,bs,D,N,bp,dw,bl,K,O,F,e7,b1] [14108326036,4631234028,6156393124,32422428852,8906237140,10908953560,32574644766,27060068604,12787771288,49182471548,-23674275879,1374921808,26714231826,67364376820,272723839,4],p [l,A,M,r,e,bs,D,N,bp,dw,bl,K,O,F,ej,b1] [28216652072,9262468056,12312786248,64844857704,17812474280,10908953560,65149289532,54120137208,25575542576,120182850216,-47348551758,2749843616,53428463652,134728753640,272723839,8],p [l,A,M,r,e,D,N,bn,dh,bh,K,O,d9,F,em,b1] [155191586396,50943574308,67720324364,356646717372,97968608540,358321092426,248570463624,110665861878,701914252038,-260417034669,15124139888,293856550086,4909029102,850097680620,13090744272,44],p [l,A,M,i,r,e,D,bn,bh,K,O,d9,F,el,bj,b1] [1763540754500,578904253500,769549140500,140744173350,10333287306180,1113279642500,4071830595750,5808146549220,-2959284484875,171865226000,3339278978250,24226672566,3383705401560,30052701114,3140241849840,500],p [l,A,M,i,f,V,e,bs,D,bp,bl,K,O,lL,dN,b1] [141083260360,46312340280,61563931240,1139859513580,1282678528320,270600686040,89062371400,163126917020,325746447660,1268151005400,-236742758790,13749218080,267142318260,25369319,16211214426,40],p [l,A,M,r,e,bs,D,N,bp,dw,bl,K,O,F,dB,b1] [14108326036,4631234028,6156393124,32422428852,8906237140,16363430340,32574644766,27060068604,18242248068,43727994768,-23674275879,1374921808,26714231826,56455423260,1636343034,4],p [l,A,M,r,e,bs,D,N,bp,dw,bl,K,O,F,fF,b1] [28216652072,9262468056,12312786248,64844857704,17812474280,10908953560,65149289532,54120137208,25575542576,120182850216,-47348551758,2749843616,53428463652,134728753640,272723839,8],p [l,A,M,c,e,h,bh,K,d9,bF,dV,b6,d0,dt,ek,b1] [141083260360,46312340280,61563931240,742526712000,89062371400,58604129400,-236742758790,13749218080,10618663683,1314895213140,906940761210,651492895320,603594425655,2023210477800,5744766657,40],p [l,A,M,c,e,h,bh,K,d9,bF,dV,b6,d0,dt,eB,b1] [282166520720,92624680560,123127862480,1025472091440,178124742800,117208258800,-473485517580,27498436160,15492560709,2399999760000,1411747856430,1302985790640,1293360351165,3471944289900,17234299971,80],p [l,A,M,c,e,h,bh,K,d9,bF,dV,b6,d0,dt,em,b1] [141083260360,46312340280,61563931240,512736045720,89062371400,58604129400,-236742758790,13749218080,10618663683,1199999880000,677150094930,651492895320,603594425655,1678524478380,5744766657,40],p [l,A,M,c,e,h,bh,K,d9,bF,dV,b6,d0,dt,el,b1] [564333041440,185249361120,246255724960,1936048849740,356249485600,234416517600,-946971035160,54996872320,30985121418,4799999520000,2708600379720,2605971581280,2471825369190,6714097913520,5744766657,160],p [l,A,M,c,e,h,bh,K,d9,bF,dV,b6,d0,dt,gG,b1] [3668164769360,1204120847280,1600662212240,13331137188720,2315621656400,1523707364400,-6155311728540,357479670080,218637589188,31199996880000,18180379133880,16938815278320,16555170065580,44790589769280,17234299971,1040],p [l,A,M,i,f,r,e,D,bn,bh,K,O,dx,ek,bj,b1] [70541630180,23156170140,30781965620,444991495330,350155824600,286906257340,44531185700,162873223830,547981168780,-118371379395,6874609040,133571159130,891386522,7290328648,135300343020,20],p [l,A,M,i,f,V,e,bs,D,bp,bl,K,O,lM,dN,b1] [70541630180,23156170140,30781965620,563206887255,632206309320,135300343020,44531185700,86383629120,162873223830,629509025280,-118371379395,6874609040,133571159130,76107957,8105607213,20]]
@[reducible] def c19:List FQ.C:=[p [l,A,M,V,r,e,bs,D,bp,bl,K,O,F,eh,dB,b1] [141083260360,46312340280,61563931240,187261055220,407563919340,89062371400,246973934220,325746447660,453023166720,-236742758790,13749218080,267142318260,106692491340,4166981541,12196448799,40],p [l,A,M,i,f,V,r,e,D,bn,bh,K,O,dx,dn,b1] [70541630180,23156170140,30781965620,218337931125,318637134780,135300343020,162112144260,44531185700,162873223830,391668365880,-118371379395,6874609040,133571159130,2454514551,5727200619,20],p [l,A,M,r,e,D,bn,dh,bh,K,O,dx,F,eB,bj,b1] [70541630180,23156170140,30781965620,432712830300,44531185700,162873223830,248796246410,7571776450,-118371379395,6874609040,133571159130,891386522,102407447180,7290328648,135300343020,20],p [l,A,M,i,f,V,e,bs,D,bp,bl,K,O,gC,dN,b1] [141083260360,46312340280,61563931240,1140874286340,1279634210040,269078526900,89062371400,165156462540,325746447660,1268151005400,-236742758790,13749218080,267142318260,76107957,16287322383,40],p [l,A,M,r,e,D,N,bn,dh,bh,K,O,dx,F,dn,b1] [70541630180,23156170140,30781965620,162112144260,44531185700,162873223830,135300343020,38030091735,353638274145,-118371379395,6874609040,133571159130,2454514551,388639413510,5727200619,20],p [l,A,M,r,e,D,N,bn,dh,bh,K,O,dx,F,em,b1] [70541630180,23156170140,30781965620,162112144260,44531185700,162873223830,135300343020,38030091735,353638274145,-118371379395,6874609040,133571159130,2454514551,388639413510,5727200619,20],p [l,A,M,r,e,bt,D,bn,bh,K,O,dx,F,el,bj,b1] [1340290973420,439967232660,584857346780,8183149312050,846092528300,38394463650,3094591252770,4433572715460,-2249056208505,130617571760,2537852023470,24226672566,2532853429080,21870985944,2570706517380,380],p [l,A,M,w,g,e,h,bh,K,lN,dx,bF,dV,b6,d0,dt,b1] [282166520720,92624680560,123127862480,844420395420,844420395420,178124742800,117208258800,-443310234910,27498436160,6035056534,23674275879,2399999760000,1566673463520,1302985790640,1739305491775,3781795504080,80],p [l,A,M,i,f,V,r,bQ,e,f1,U,bp,bl,K,fH,b1] [14108326036,4631234028,6156393124,78830190159,212730080481,4550670795,3367764909,9133099008,8906237140,1807582833,25249128591,138840570252,-25577043555,1374921808,1465103235,4],p [l,A,M,i,f,V,bQ,D,bp,lP,bl,bf,bX,O,hT,b1] [14108326036,4631234028,6156393124,5454540776,144935715000,76150359624,16211214426,32574644766,94392671688,152215914,-18219799099,8906237140,1374921808,26714231826,1090895356,4],p [l,A,M,i,f,V,r,bQ,f1,U,bp,bl,bf,bX,fH,b1] [14108326036,4631234028,6156393124,78830190159,212730080481,4550670795,3367764909,9133099008,1807582833,25249128591,138840570252,-25577043555,8906237140,1374921808,1465103235,4],p [l,A,M,i,f,V,r,bQ,e,f1,fE,U,bp,lQ,bX,b1] [28216652072,9262468056,12312786248,33126605343,335600495882,141937368230,12595942758,5080268901,17812474280,5080268901,488367745,68079496002,148752055824,29665906330,2749843616,8],p [l,A,x,f,w,bS,e,f2,D,N,bB,bd,K,O,dC,d3,b1] [7054163018,2315617014,22211868306,6843384442,10873821484,10873821484,4453118570,1636343034,16287322383,23348092506,18187606237,3078196562,687460904,13357115913,78715217330,40175780182,2],p [l,A,x,c,w,bS,e,D,bB,bd,K,F,O,dC,d3,dP,b1] [7054163018,2315617014,43105446261,2833396038,7601135416,7601135416,4453118570,16287322383,18187606237,3078196562,687460904,29595452336,13357115913,104896705874,40175780182,818171517,2],p [l,A,x,w,bS,e,D,N,bB,bd,K,F,O,dC,d3,d9,b1] [14108326036,4631234028,75514254258,20656747612,20656747612,8906237140,32574644766,10696638264,45920546839,6156393124,1374921808,26676359288,26714231826,237065795648,53079176464,1636343034,4],p [l,A,x,f,w,bS,e,D,N,bB,bd,K,O,dC,d3,dx,b1] [7054163018,2315617014,29575411959,5752489086,13055612196,13055612196,4453118570,16287322383,13530034302,23642083017,3078196562,687460904,13357115913,115805659434,29266826622,818171517,2],p [l,A,x,c,e,bC,bB,bd,K,F,f3,dD,dW,fM,hU,b1] [3527081509,1157808507,19507294338,12871099257,2226559285,56401136559,4090857585,1539098281,343730452,29999997000,818171517,48295529346,4090857585,1807582833,76107957,1],p [l,A,x,c,e,b,bC,bB,bd,K,F,f3,dD,dW,hV,b1] [14108326036,4631234028,87067091517,73175391024,8906237140,1807582833,117149576256,7325516175,6156393124,1374921808,119999988000,1465103235,66651319074,7325516175,35847224832,4],p [l,A,M,x,f,w,bS,f2,D,N,bB,bf,bX,O,dC,d3,b1] [7054163018,2315617014,3078196562,22211868306,6843384442,10873821484,10873821484,1636343034,16287322383,23348092506,18187606237,4453118570,687460904,13357115913,78715217330,40175780182,2],p [l,A,M,x,c,w,bS,D,bB,bf,bX,F,O,dC,d3,dP,b1] [7054163018,2315617014,3078196562,43105446261,2833396038,7601135416,7601135416,16287322383,18187606237,4453118570,687460904,29595452336,13357115913,104896705874,40175780182,818171517,2],p [l,A,M,x,w,bS,D,N,bB,bf,bX,F,O,dC,d3,d9,b1] [14108326036,4631234028,6156393124,75514254258,20656747612,20656747612,32574644766,10696638264,45920546839,8906237140,1374921808,26676359288,26714231826,237065795648,53079176464,1636343034,4],p [l,A,M,x,f,w,bS,D,N,bB,bf,bX,O,dC,d3,dx,b1] [7054163018,2315617014,3078196562,29575411959,5752489086,13055612196,13055612196,16287322383,13530034302,23642083017,4453118570,687460904,13357115913,115805659434,29266826622,818171517,2],p [l,A,M,x,c,bC,bB,bf,bX,F,f3,dD,dW,fM,hU,b1] [3527081509,1157808507,1539098281,19507294338,12871099257,56401136559,4090857585,2226559285,343730452,29999997000,818171517,48295529346,4090857585,1807582833,76107957,1],p [l,A,M,x,c,b,bC,bB,bf,bX,F,f3,dD,dW,hV,b1] [14108326036,4631234028,6156393124,87067091517,73175391024,1807582833,117149576256,7325516175,8906237140,1374921808,119999988000,1465103235,66651319074,7325516175,35847224832,4],p [bd,bw,c,dp,d,b,h,b0,bm,d4,bf,b8,gQ,fe,bA] [1157808507,1539098281,12803688155,7310845539,2226559285,818171517,1465103235,7310821540,23598143923,3527081509,21697246625,6401853077,343730452,16287322383,1],p [bd,bw,c,w,bJ,d,b,h,D,bm,d4,bf,b8,gT,bM,fe,bA] [4631234028,6156393124,41466958568,9747794052,9747794052,8906237140,3272686068,986467916,4873945024,55401399484,14108326036,106284574604,25607412308,2436948513,1374921808,74897083584,4],p [bw,c,w,bJ,d,b,D,bm,d4,bf,b8,fg,fh,fQ,y,bM,bA] [6156393124,118336977984,9747794052,9747794052,8906237140,3272686068,5860412940,53428463652,14108326036,29414555188,27580348140,72924147752,1972935832,-2436948513,4631234028,1374921808,4],p [l,i,c,w,bJ,d,b,h,b0,bU,db,dz,d1,h3,h4,h5,bA] [3527081509,6401853077,14090988039,2436948513,2436948513,2226559285,818171517,1465103235,909016461,8598169422,-2436948513,10126101474,14404479650,1157808507,1539098281,343730452,1],p [l,bd,f,w,bJ,d,b,h,b8,d1,es,ba,dq,fR,b6,lX,bA] [42324978108,13893702084,299251970156,145607424308,145607424308,26718711420,9818058204,17581238820,76822236924,172853755800,-36401856077,18469179372,4124765424,341055292904,195447868596,349092126456,12],p [b,j,t,i,f,g,d,h,q,N,J,fs,z,o,B,ft,b5] [278904382,38806904,26435584,15914931895,18898581537,188615455,140218744,23202853,318939310,13044462105,3528438483,318939310,-723386037,23369774,259786719,318939310,1],p [b,j,t,x,f,g,d,be,e,b0,N,U,z,o,eM,ev,b5] [3346852584,465682848,317227008,1619801740,76147908,2263385460,1682624928,8245058136,709831092,2085858720,4768836156,4870201080,-4363510453,280437288,92811412,9637229316,12],p [b,j,t,i,f,V,r,g,d,q,J,z,o,B,fW,bj,b5] [557808764,77613808,52871168,232460205,1369672200,98720436,811700180,377230910,280437488,637878620,2070261946,-403043364,46739548,519573438,23202853,232028530,2]]
@[reducible] def c20:List FQ.C:=[p [b,j,t,i,f,V,r,g,d,be,q,J,z,o,B,dY,b5] [557808764,77613808,52871168,1276588590,1601700730,330748966,347643120,377230910,280437488,232028530,637878620,2070261946,-403043364,46739548,519573438,23202853,2],p [b,j,t,i,f,r,g,d,be,q,N,J,z,o,B,dF,b5] [557808764,77613808,52871168,215166376,209529550,811700180,377230910,280437488,232028530,637878620,330748966,1142147826,-403043364,46739548,519573438,23202853,2],p [b,j,t,i,f,r,g,d,q,N,J,z,o,B,bK,dc,b5] [557808764,77613808,52871168,911251966,673586610,463657385,377230910,280437488,637878620,330748966,1374176356,-403043364,46739548,519573438,348042795,23202853,2],p [b,j,t,i,f,r,g,d,be,q,N,J,z,o,B,dS,b5] [3346852584,465682848,317227008,1755055316,1257177300,4870201080,2263385460,1682624928,928114120,3827271720,1984493796,6852886956,-2418260184,280437288,3117440628,23202853,12],p [b,j,t,i,f,r,g,d,be,q,N,J,z,o,B,dT,b5] [6693705168,931365696,634454016,5366338872,6226811080,9740402160,4526770920,3365249856,928114120,7654543440,3968987592,15562002152,-4836520368,560874576,6234881256,23202853,24],p [b,j,t,i,f,r,g,d,q,J,z,o,B,bP,dG,bj,b5] [5578087640,776138080,528711680,9680872275,9254302380,10091410520,3772309100,2804374880,6378786200,18728210740,-4030433640,467395480,5195734380,24680109,207348421,2813887480,20],p [b,j,t,f,V,r,g,d,be,q,J,z,o,B,bY,dF,b5] [557808764,77613808,52871168,209529550,330748966,811700180,377230910,280437488,232028530,637878620,1142147826,-403043364,46739548,519573438,115582590,23202853,2],p [b,j,t,V,r,g,d,q,U,J,z,o,B,bP,bY,dc,b5] [1115617528,155227616,105742336,197440872,2064958440,754461820,560874976,1253258260,22498980,2284295652,-806086728,93479096,1016647896,23202853,324680465,23202853,4],p [b,j,t,f,V,r,g,d,be,q,J,z,o,B,bY,dS,b5] [3346852584,465682848,317227008,1257177300,1984493796,4870201080,2263385460,1682624928,928114120,3827271720,6852886956,-2418260184,280437288,3117440628,229438480,23202853,12],p [b,j,t,i,f,V,r,g,d,be,q,J,z,o,B,dT,b5] [6693705168,931365696,634454016,1397351280,6226811080,3968987592,9740402160,4526770920,3365249856,928114120,7654543440,15562002152,-4836520368,560874576,6234881256,23202853,24],p [b,j,t,r,g,d,q,U,J,z,o,B,bP,bY,dH,bj,b5] [5578087640,776138080,528711680,12645077500,3772309100,2804374880,4785484760,1593301440,10434273900,-4030433640,467395480,3602432940,24680109,1166731545,207348421,2813887480,20],p [b,j,t,V,r,g,d,q,U,J,z,o,B,bP,bY,dr,b5] [1115617528,155227616,105742336,197440872,2064958440,754461820,560874976,1253258260,22498980,2284295652,-806086728,93479096,1016647896,23202853,324680465,23202853,4],p [b,j,t,r,g,d,q,U,J,z,o,B,bP,bY,dk,bj,b5] [36257569660,5044897520,3436625920,75972551120,24520009150,18228436720,26958682520,14503427780,63675811930,-26197818660,3038070620,19268845690,264094919,6028641885,207348421,16216784410,130],p [b,j,t,r,g,d,q,U,J,z,o,B,bP,bY,dl,bj,b5] [11156175280,1552276160,1057423360,24105306880,7544618200,5608749760,9570969520,3186602880,20868547800,-8060867280,934790960,7204865880,108602624,2629675120,29621203,4442926840,40],p [b,j,t,i,f,r,g,d,q,J,z,o,B,bK,d5,dG,b5] [557808764,77613808,52871168,1177868154,1073510892,298282902,377230910,280437488,637878620,1971541510,-403043364,46739548,519573438,49360218,330748966,23202853,2],p [b,j,t,i,f,g,d,e,b0,U,J,z,o,bP,d5,dH,b5] [5578087640,776138080,528711680,5850570995,14034605080,3772309100,2804374880,1183051820,4463635560,8610603980,10434273900,-4030433640,467395480,24680109,2813887480,207348421,20],p [b,j,t,c,f,g,d,e,b0,U,J,z,o,bP,d5,dr,b5] [11713984044,1629889968,1110294528,11849094644,20407662384,7921849110,5889187248,2484408822,24006815680,25398858860,10062880546,-8463910644,981530508,417657754,10441667850,69602159,42],p [b,j,t,i,f,g,d,e,b0,U,J,z,o,bP,d5,dk,b5] [36257569660,5044897520,3436625920,37510340415,87077964600,24520009150,18228436720,7689836830,33160599560,58042410080,63675811930,-26197818660,3038070620,264094919,16216784410,207348421,130],p [b,j,t,i,f,g,d,e,b0,U,J,z,o,bK,d5,dl,b5] [6693705168,931365696,634454016,6576443232,12616007392,4526770920,3365249856,1419662184,1130843968,8219965424,12521128680,-4836520368,560874576,1520436736,3968987592,23202853,24],p [b,j,t,f,r,g,d,q,N,U,J,z,o,B,bK,fX,b5] [557808764,77613808,52871168,939339448,330780966,377230910,280437488,505002201,330748966,132876419,1374176356,-403043364,46739548,386697019,348042795,23202853,2],p [b,j,t,r,g,d,bt,q,e5,z,o,B,bZ,F,dG,bj,b5] [11156175280,1552276160,1057423360,3198749015,7544618200,5608749760,16984072025,12757572400,38443625840,-8060867280,934790960,10391468760,24680109,56897840380,439376951,6368178230,40],p [b,j,t,i,f,g,d,be,bt,q,N,J,z,o,B,dY,b5] [557808764,77613808,52871168,1954980676,1601700730,377230910,280437488,232028530,347643120,637878620,330748966,2070261946,-403043364,46739548,519573438,23202853,2],p [b,j,t,i,f,g,d,be,bt,q,N,J,z,o,B,dF,b5] [557808764,77613808,52871168,1026866556,209529550,377230910,280437488,232028530,811700180,637878620,330748966,1142147826,-403043364,46739548,519573438,23202853,2],p [b,j,t,i,f,g,d,bt,q,N,J,z,o,B,bZ,dc,b5] [6135896404,853751888,581582848,14427917271,5321195940,4149540010,3084812368,8928701980,7016664820,2942153036,14419854326,-4433477004,514135028,5715307818,69608559,185622824,22],p [b,j,t,i,f,g,d,be,bt,q,N,J,z,o,B,dS,b5] [3346852584,465682848,317227008,6625256396,1257177300,2263385460,1682624928,928114120,4870201080,3827271720,1984493796,6852886956,-2418260184,280437288,3117440628,23202853,12],p [b,j,t,r,g,d,bt,q,e5,z,o,B,bZ,F,dH,bj,b5] [11156175280,1552276160,1057423360,3198749015,7544618200,5608749760,25771611045,12757572400,20868547800,-8060867280,934790960,10391468760,24680109,48110301360,439376951,6368178230,40],p [b,j,t,i,f,g,d,be,bt,q,N,J,z,o,B,dT,b5] [6693705168,931365696,634454016,15106741032,6226811080,4526770920,3365249856,928114120,9740402160,7654543440,3968987592,15562002152,-4836520368,560874576,6234881256,23202853,24],p [b,j,t,i,f,g,d,bt,q,N,J,z,o,B,bZ,dr,b5] [6135896404,853751888,581582848,14427917271,5321195940,4149540010,3084812368,8928701980,7016664820,2942153036,14419854326,-4433477004,514135028,5715307818,69608559,185622824,22],p [b,j,t,r,g,d,bt,q,e5,z,o,B,bZ,F,dk,bj,b5] [69726095500,9701726000,6608896000,23836729665,47153863750,35054686000,155031135955,79734827500,121640884730,-50380420500,5842443500,64946679750,264094919,300689383500,439376951,38702671560,250],p [b,j,t,r,g,d,bt,q,e5,z,o,B,bZ,F,dl,bj,b5] [11156175280,1552276160,1057423360,3029757880,7544618200,5608749760,25264637640,12757572400,20868547800,-8060867280,934790960,10391468760,58478336,48110301360,33798227,6030195960,40],p [b,j,t,c,g,d,e,z,o,bZ,l,bF,dV,b6,d0,dt,b5] [557808764,77613808,52871168,1043427390,377230910,280437488,118305182,-403043364,46739548,23202853,714080414,2405515068,1856228240,1275757240,1837801741,3810076246,2],p [b,j,t,i,c,r,g,d,be,e,b0,U,z,o,dd,dG,b5] [557808764,77613808,52871168,641112708,1739512980,983119002,377230910,280437488,232028530,118305182,1593814888,1434786064,-403043364,46739548,2070261946,23202853,2]]
@[reducible] def c21:List FQ.C:=[p [b,j,t,c,f,r,g,d,be,e,b0,U,z,o,dd,dH,b5] [557808764,77613808,52871168,811398860,109945764,696117590,377230910,280437488,232028530,118305182,1239703592,1257730416,-403043364,46739548,1142147826,23202853,2],p [b,j,t,i,c,r,bH,g,d,e,b0,U,z,o,dd,dr,b5] [557808764,77613808,52871168,409084178,1043427390,287033412,696085590,377230910,280437488,118305182,1129757828,1202757534,-403043364,46739548,2070261946,23202853,2],p [b,j,t,i,c,r,g,d,be,e,b0,U,z,o,dd,dk,b5] [3346852584,465682848,317227008,134219768,4868393160,4506542832,2263385460,1682624928,928114120,709831092,6778546968,7216545204,-2418260184,280437288,6852886956,23202853,12],p [b,j,t,i,c,r,g,d,be,e,b0,U,z,o,dd,dl,b5] [6693705168,931365696,634454016,268439536,11593014560,10869313904,4526770920,3365249856,928114120,1419662184,13557093936,14433090408,-4836520368,560874576,15562002152,23202853,24],p [b,j,t,i,g,d,e,b0,U,J,e5,z,o,bV,dG,bj,b5] [2789043820,388069040,264355840,2753094875,1886154550,1402187440,591525910,4041692440,5210239320,1881423970,7647215460,-2015216820,233697740,8226703,107787562,1653744830,10],p [b,j,t,i,f,r,g,d,q,N,J,z,o,B,bV,dc,b5] [5578087640,776138080,528711680,5980134505,6735866100,8117001800,3772309100,2804374880,6378786200,3307489660,13741763560,-4030433640,467395480,5195734380,69608559,162419971,20],p [b,j,t,f,r,g,d,e,b0,U,e5,z,o,bV,dH,bj,b5] [2789043820,388069040,264355840,961063970,871670905,1886154550,1402187440,591525910,6609853110,6494319655,5217136950,-2015216820,233697740,8226703,107787562,1653744830,10],p [b,j,t,i,f,r,g,d,be,q,N,J,z,o,B,dY,b5] [557808764,77613808,52871168,1607337556,1601700730,347643120,377230910,280437488,232028530,637878620,330748966,2070261946,-403043364,46739548,519573438,23202853,2],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dF,b5] [557808764,77613808,52871168,1026866556,1832929910,377230910,280437488,232028530,118305182,347643120,330748966,811700180,1142147826,-403043364,46739548,23202853,2],p [b,j,t,i,f,g,d,e,b0,N,U,J,z,o,bV,dc,b5] [5578087640,776138080,528711680,14097136305,22969869700,3772309100,2804374880,1183051820,3476431200,3307489660,8117001800,13741763560,-4030433640,467395480,69608559,162419971,20],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dS,b5] [3346852584,465682848,317227008,6625256396,10997579460,2263385460,1682624928,928114120,709831092,2085858720,1984493796,4870201080,6852886956,-2418260184,280437288,23202853,12],p [b,j,t,i,f,g,d,be,e,b0,N,U,J,z,o,dT,b5] [6693705168,931365696,634454016,15106741032,25707615400,4526770920,3365249856,928114120,1419662184,4171717440,3968987592,9740402160,15562002152,-4836520368,560874576,23202853,24],p [b,j,t,i,f,g,d,e,b0,N,U,J,z,o,bV,dr,b5] [5578087640,776138080,528711680,14097136305,22969869700,3772309100,2804374880,1183051820,3476431200,3307489660,8117001800,13741763560,-4030433640,467395480,69608559,162419971,20],p [b,j,t,f,r,g,d,e,b0,U,e5,z,o,bV,dk,bj,b5] [52991832580,7373311760,5022760960,10715086090,20334311865,35836936450,26641561360,11238992290,118042079750,119619508775,92658348330,-38289119580,4440257060,264094919,323362686,31421151770,190],p [b,j,t,f,r,g,d,e,b0,U,e5,z,o,bV,dl,bj,b5] [55780876400,7761380800,5287116800,17065528160,18511293720,37723091000,28043748800,11830518200,130041310960,128808517480,104342739000,-40304336400,4673954800,380109184,161681343,33074896600,200],p [b,j,t,i,f,bH,g,d,dZ,bE,bG,U,J,z,o,ew,b5] [3346852584,465682848,317227008,8894579952,21704902205,973379005,2263385460,1682624928,100976463,14886323,1567657515,2133824613,15927728532,-3002619660,280437288,177457773,12],p [b,j,t,i,f,r,g,dZ,bE,f8,N,U,J,z,b7,bN,b5] [13387410336,1862731392,1268908032,27134648653,63652903120,5603891373,9053541840,758821398,758821398,118305182,25908379444,14880685875,32478346080,-6805050632,6730499712,1121749152,48],p [b,j,t,i,f,r,g,d,dZ,bE,f8,N,U,J,fY,bN,b5] [13387410336,1862731392,1268908032,27134648653,63652903120,5603891373,9053541840,6730499712,758821398,758821398,118305182,25908379444,14880685875,32478346080,6805050632,1121749152,48],p [b,j,x,c,g,W,d,h,q,bg,b2,o,F,B,de,bK,b5] [836713146,116420712,2930724009,2348830058,226800982,339045383,420656232,69608559,956817930,1039341062,79306752,70109322,2252091070,779360157,4505362486,2252681243,3],p [b,j,x,c,g,W,d,q,bg,b2,o,F,B,de,bK,bP,b5] [3346852584,465682848,11026810446,2620087156,443146868,1820238592,1682624928,3827271720,4273378513,317227008,280437288,7152136040,3117440628,23126077604,9474782032,139217118,12],p [b,j,x,c,w,W,d,q,bg,b2,o,F,B,de,bK,bZ,b5] [557808764,77613808,1837801741,278510474,3485032,380715942,280437488,637878620,847579728,52871168,46739548,882651300,519573438,4241060484,1192416122,23202853,2],p [b,j,x,c,w,W,d,q,bg,b2,o,F,B,de,bK,bV,b5] [3346852584,465682848,11026810446,278891664,484967252,2748352712,1682624928,3827271720,5201492633,317227008,280437288,3439679560,3117440628,24982305844,7618553792,139217118,12],p [b,j,x,c,g,d,bC,bg,b2,o,F,ew,dD,dW,bW,fw,b5] [1115617528,155227616,2748288712,1565975956,754461820,560874976,6924866252,461072775,105742336,93479096,4811030136,92811412,5301465892,464057060,695286240,134635284,4],p [b2,b9,x,c,g,W,y,h,e,b0,bm,bL,b7,g2,bq,eQ,bD] [232841424,158613504,1573981986,192297630,453601964,678090766,841312464,139217118,354915546,676910420,4504182140,1673426292,7173701402,173999119,140218644,4505362486,6],p [b9,c,g,W,y,h,e,q,bm,bL,b8,eS,eT,eU,ba,bq,bD] [158613504,5792017046,453601964,678090766,841312464,139217118,146192291,208723255,3409825210,1673426292,1094356930,1837023570,2668338916,-173999119,232841424,140218644,6],p [b,c,r,g,y,h,e,bC,bU,bG,bz,bu,ex,ey,ez,F,bD] [278904382,389346441,357296836,188615455,140218744,23202853,59152591,339045383,18251453,262330331,-2984285,585074977,38806904,26435584,23369774,1202757534,1],p [b,x,c,g,W,y,h,e,bz,bu,ex,ey,ez,bF,b6,dt,bD] [836713146,786990993,2348830058,226800982,339045383,420656232,69608559,177457773,-347998238,1755224931,116420712,79306752,70109322,2252091070,1913635860,2252681243,3]]
@[reducible] def c22:List FQ.C:=[p [l,A,dp,bS,e,b,D,en,N,bd,K,F,O,dy,fK,ep,eC,bc] [717984668,106985676,3472292650,171271274,363310050,58736918,854035897,2891268562,923534636,77821706,60551642,1617248130,694965501,1708071794,2891268562,2891268562,5953808398,2],p [bd,bw,x,c,f,bH,w,da,d,b,h,bE,d4,bf,gR,gS,ff,bx] [802392570,583662795,4456930725,6970865973,1407400916,4801493542,4048273044,5332807599,2724825375,440526885,1193027970,4270179485,5384885010,11755702704,934716357,454137315,9071673027,15],p [bd,bw,x,c,f,bH,w,da,d,b,h,bE,d4,bf,gU,bM,ff,bx] [802392570,583662795,4456930725,6970865973,1407400916,4801493542,4048273044,5332807599,2724825375,440526885,1193027970,4270179485,5384885010,11755702704,934716357,454137315,9071673027,15],p [bd,bw,c,V,g,d,h,eD,bm,bb,d4,b8,fg,fh,gV,gW,bM,bx] [106985676,77821706,2705726008,1549352074,171271274,363310050,159070396,58736918,1531861040,58736918,717984668,85917830,851685780,621438342,1628409652,348365495,60551642,2],p [l,x,c,w,bJ,d,b,h,b0,bm,bf,db,y,e9,gY,dq,dX,bx] [2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,-923566636,320957028,233465118,3023891009,181654926,3023891009,6],p [l,x,c,w,bJ,d,b,h,b0,bm,bf,db,h0,eb,ba,eE,dX,bx] [2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,-923566636,3023891009,320957028,233465118,181654926,3023891009,6],p [l,x,c,w,bJ,d,b,h,b0,bm,bf,db,h2,eb,fj,fk,dX,bx] [2153954004,1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,7386552692,-923566636,3023891009,320957028,233465118,181654926,3023891009,6],p [x,c,w,bJ,d,b,h,b0,bm,d4,db,h9,ec,eF,ed,dX,ha,bx] [1782772290,369233582,409752814,923566636,1089930150,176210754,477211188,859121660,5983337042,2153954004,-923566636,320957028,233465118,1115870652,181654926,3023891009,2106159011,6],p [c,w,bJ,d,b,h,D,bU,bG,db,dz,ec,eF,ed,eG,f4,fl,bx] [3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,-923566636,2991668521,233465118,1115870652,181654926,320957028,596774970,-2153954004,6],p [c,w,bJ,d,b,h,D,bU,bG,db,dz,ec,ed,eG,f4,fm,fp,bx] [3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,-923566636,2991668521,233465118,181654926,320957028,596774970,-397885984,717984668,6],p [c,w,bJ,d,b,h,D,bU,bG,d4,db,dz,ec,ed,eG,f4,fq,bx] [3360902103,409752814,923566636,1089930150,176210754,79830849,397380339,1273341207,1782772290,1038083352,-923566636,2991668521,233465118,181654926,320957028,596774970,1115870652,6],p [l,bw,f,w,bJ,d,b,D,bb,bf,b8,hd,jf,d7,fQ,y,bM,bx] [1076977002,116732559,1104573321,2180417238,30990257,544965075,88105377,238605594,694965501,1441759222,311780801,1203166946,418989208,-1898132447,270741113,160478514,90827463,3],p [l,bd,bw,i,c,f,w,d,b,h,D,bE,bf,er,d2,he,eE,bx] [3589923340,534928380,389108530,583917916,1092038916,584057906,6254053762,1816550250,293684590,264037923,531314057,2492576952,4247211796,3555205066,-6047782018,623144238,302758210,10],p [l,i,c,f,w,d,b,h,D,bE,bf,er,d2,hf,y,e9,hg,bx] [3589923340,583917916,1092038916,584057906,6254053762,1816550250,293684590,264037923,531314057,2492576952,4247211796,3555205066,-6047782018,623144238,534928380,389108530,302758210,10],p [l,bd,f,w,d,b,h,b0,bE,bf,b8,er,d2,hh,ba,dq,hj,bx] [1076977002,160478514,1523562529,2211407495,544965075,88105377,238605594,686785665,1082964452,2279737638,342771058,1234157203,-2317121655,270741113,116732559,90827463,837978416,3],p [l,bd,x,c,w,d,b,h,hd,d7,d1,ba,dq,fR,F,b6,bx] [358992334,53492838,66237056,607719282,376147681,181655025,29368459,79535198,230891659,-230891659,323051906,38910853,30275821,623144238,689367295,854035897,1],p [l,bd,x,c,w,bJ,d,b,d6,bf,d7,es,ba,dq,F,hk,fS,bx] [1794961670,267464190,1485643575,2323621991,1349424348,1777602533,908275125,146842295,4270179485,2123605898,-3023891009,311572119,194554265,151379105,954259523,397675990,3023891009,5],p [l,bd,x,c,w,bJ,d,b,h,bf,d7,es,ba,dq,bF,eH,b6,bx] [1794961670,267464190,1485643575,2323621991,1349424348,1777602533,908275125,146842295,397675990,2123605898,-3023891009,311572119,194554265,151379105,954259523,-3023891009,4270179485,5],p [l,bw,c,g,d,eD,bm,bb,b8,eJ,d7,et,d1,f6,y,bM,hl,bx] [19385586036,2101186062,32360288229,4624324398,9809371350,512171613,4058558526,10440709394,18699465578,28863618710,82030944214,13474924694,90988515684,-17995669749,2888613252,1634894334,1073725173,54],p [l,bw,f,V,g,d,D,b8,d7,d1,f6,y,bM,O,hm,fT,jg,bx] [3589923340,389108530,165118302394,79648699044,856356370,1816550250,4270179485,66742199390,56555294390,120958941020,-22853009415,534928380,302758210,3474827505,34856743270,2169855112,4046025634,10],p [l,bw,bH,d,D,dE,d2,ee,d1,eu,y,bM,O,jh,fU,F,f7,bx] [59592727444,6459201598,38946858128,30154734150,70884979451,49323366690,128271932702,25378861126,189533045828,-38412698457,8879811108,5025786286,57682136583,1924869076,1025426042,166231588042,14215515742,166],p [l,bw,x,bH,g,d,D,dE,d2,d1,eu,y,bM,O,fU,F,hn,bx] [2153954004,233465118,5169757,2562107691,3854907909,1089930150,2562107691,1777602533,2770699908,3140001028,-692674977,320957028,181654926,2084896503,176210754,9677603586,3341094087,6],p [l,bw,x,c,g,d,h,d7,et,d1,f6,y,bM,fT,bF,eH,b6,bx] [2153954004,233465118,1782772290,243532426,513813822,1089930150,477211188,1564971562,4729943426,7838954468,-1573728747,320957028,181654926,88105377,-9242170118,683917792,5124215382,6],p [l,bw,x,bH,g,d,D,dE,d2,d1,eu,y,bM,O,fV,hp,F,bx] [4307908008,466930236,7843080325,1600000302,1027627644,2179860300,5124215382,6492050966,16114045056,15677908936,-3147457494,641914056,363309852,4169793006,1240385517,176210754,24119807769,12],p [l,bw,i,f,g,d,D,b8,dE,d2,d1,eu,y,bM,O,ht,hu,bx] [717984668,77821706,270078952,1511809208,171271274,363310050,854035897,4737677070,2131834118,5568484330,4179302636,-818260839,106985676,60551642,694965501,1120702614,58736918,2],p [l,bd,bw,x,f,V,g,d,eD,D,bb,eJ,d7,et,d1,jk,bM,bx] [2153954004,320957028,233465118,237555758,2567635788,2887580892,513813822,1089930150,176210754,477211188,1389931002,1369005778,2893297086,1991931870,5019582404,1045096485,181654926,6],p [l,bd,bw,x,f,V,g,d,eD,D,bb,eJ,d7,et,d1,bM,jl,bx] [2153954004,320957028,233465118,237555758,2567635788,2887580892,513813822,1089930150,176210754,477211188,1389931002,1369005778,2893297086,1991931870,5019582404,181654926,1045096485,6],p [bd,bw,x,c,w,d,b,h,D,bE,dE,er,d2,ee,hv,fl,eK,bx] [374449866,272375971,114452957,2450825317,2633033767,1271585175,205579213,272435232,284311154,1803209657,349206435,1616241613,-2371831965,755590352,-3159589440,-2512946338,211930747,7],p [bd,bw,x,c,w,d,b,h,D,bE,dE,er,d2,ee,fm,fp,eK,bx] [1123349598,817127913,343358871,7352475951,7899101301,3814755525,616737639,817305696,852933462,5409628971,1047619305,4848724839,-7115495895,2266771056,-6965821982,2512946338,635792241,21],p [bd,bw,x,c,w,d,b,h,D,bE,dE,er,d2,ee,hw,fq,eK,bx] [374449866,272375971,114452957,2450825317,2633033767,1271585175,205579213,272435232,284311154,1803209657,349206435,1616241613,-2371831965,755590352,646643102,2512946338,211930747,7],p [b,j,x,c,d,h,e,en,bg,b2,o,b6,ev,ep,F,fv,b3] [19208089836,5174342004,136627161788,160000012000,10976051376,2952486684,6383285432,66889342932,-31070049263,7317367556,1829341888,69737820456,66889342932,66889342932,63422091660,203516506320,4],p [b,j,t,x,c,h,e,en,bg,b7,bN,b6,ev,ep,F,fv,b3] [19208089836,5174342004,7317367556,136627161788,160000012000,2952486684,6383285432,66889342932,-31070049263,10976051376,1829341888,69737820456,66889342932,66889342932,63422091660,203516506320,4]]
@[reducible] def c23:List FQ.C:=[p [b2,b9,x,c,f,d8,w,W,y,h,e,bb,bL,b7,g1,eP,eR,br] [2587171002,3658683778,68313580654,18945054104,61318526774,15987310354,20351650632,20351650632,5488025688,1476243342,3191642716,11622970076,9604044918,29779806666,3001968551,914670944,27610280430,2],p [b2,b9,x,c,f,d8,w,W,y,h,e,bb,bL,b7,g3,bq,eR,br] [2587171002,3658683778,68313580654,18945054104,61318526774,15987310354,20351650632,20351650632,5488025688,1476243342,3191642716,11622970076,9604044918,29779806666,3001968551,914670944,27610280430,2],p [b2,b9,x,c,y,ds,q,bm,bb,bL,b8,eS,eT,g4,g5,bq,br] [2587171002,3658683778,69492062364,40414370116,5488025688,1476243342,3191642716,24056894770,1476243342,9604044918,6177907718,25440754194,3523182666,51159591570,10126343449,914670944,2],p [b,x,c,f,w,W,y,h,d6,q,b7,bz,ba,e0,g7,dJ,dL,br] [9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,2587171002,3658683778,23008567025,914670944,23008567025,2],p [b,x,c,f,w,W,y,h,d6,q,b7,bz,g9,dM,bQ,e1,dL,br] [9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,23008567025,2587171002,3658683778,914670944,23008567025,2],p [b,x,c,f,w,W,y,h,d6,q,b7,bz,gb,dM,eV,eW,dL,br] [9604044918,68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,56989468988,-6398979416,23008567025,2587171002,3658683778,914670944,23008567025,2],p [x,c,f,w,W,y,h,d6,q,bL,bz,gg,df,e2,dg,dL,gh,br] [68313580654,538200484,12881849458,11148223822,11148223822,5488025688,1476243342,28485624796,3191642716,9604044918,-6398979416,2587171002,3658683778,6860032478,914670944,23008567025,14933370357,2],p [x,c,f,w,W,y,h,e,b0,bG,bz,df,e2,dg,du,dA,eX,br] [11148223302,269100242,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,5574111911,23008567025,-3199489708,1829341889,3430016239,457335472,1293585501,2744012833,-4802022459,1],p [x,c,y,h,e,bz,df,dg,du,dA,dQ,dR,dU,bF,b6,dt,br] [34156790327,40000003000,2744012844,738121671,1595821358,-14347713530,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,16722335733,15855522915,17434455114,34156790847,1],p [x,f,w,W,y,h,e,bz,df,dg,du,dA,dQ,dR,ef,b6,e6,br] [68313580654,104916117558,34156790847,34156790847,5488025688,1476243342,3191642716,39618154634,3658683778,914670944,2587171002,5488025666,-3658684172,3201348306,69025701075,34868910228,22470366541,2],p [x,f,w,W,y,h,e,bt,bz,df,dg,du,dA,dQ,dR,b6,fy,br] [11148223302,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,23008567025,-3199489708,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,17434455114,23277667267,1],p [x,c,y,h,bm,bC,bU,bz,df,dg,du,dA,dQ,dR,dD,fz,br] [34156790327,5843212153,2744012844,738121671,15855522915,16722335733,17434455114,2374622203,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,50012313762,1595821358,1],p [x,c,f,w,W,y,h,e,b0,bG,bL,bz,df,dg,du,dA,eY,br] [11148223302,269100242,6440924729,5574111911,5574111911,2744012844,738121671,1595821358,5574111911,23008567025,1372006220,-3199489708,1829341889,457335472,1293585501,2744012833,3430016239,1],p [b,b9,x,f,w,W,y,h,q,bb,b7,dm,f5,bk,eU,ba,bq,br] [201684943278,76832359338,1051678732458,1262925630774,815271016184,49458093632,115248539448,31001110182,67024497036,199399373572,428670888344,382906461276,12449729090,-582305834848,65531285389,54330591042,19208089824,42],p [b,b2,b9,x,c,f,w,W,y,h,q,bb,b7,dm,bk,gm,e1,br] [28812134754,7761513006,10976051334,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,28485624796,60527285244,54345216494,-82830841290,9005905653,2744012832,6],p [b,x,c,f,w,W,y,h,q,bb,b7,dm,bk,gn,ba,e0,gp,br] [28812134754,150595525468,2489945818,177572294890,115400168390,6709735402,16464077064,4428730026,9574928148,28485624796,60527285244,54345216494,-82830841290,9005905653,7761513006,10976051334,2744012832,6],p [b,b2,x,f,d8,w,y,h,e,b7,dm,bk,eZ,bQ,dJ,b6,f0,br] [9604044918,2587171002,46555333494,48288960170,6555331534,40000003000,5488025688,1476243342,3191642716,18065866956,20000001500,-26555333034,2826143985,3658683778,914670944,34868910228,1758245660,2],p [b,b2,x,c,f,w,W,y,h,d6,b7,bk,eZ,bQ,dJ,fz,fS,br] [9604044918,2587171002,68313580654,18945054104,49695556698,20351650632,20351650632,5488025688,1476243342,34868910228,20175761748,-27610280430,3001968551,3658683778,914670944,3191642716,27610280430,2],p [b,b9,x,c,y,ds,b0,bb,bR,bk,dv,bu,bT,ba,bq,gq,br] [201684943278,76832359338,710487106718,50815226781,115248539448,14244985923,69107687364,211264519854,626072479798,1764978526758,113666860644,1761607915676,-346702206501,54330591042,19208089824,16756124259,42],p [b,b9,x,c,d8,y,q,bk,bu,bT,ba,bq,B,e3,F,fA,br] [9604044918,3658683778,68313580654,48998895818,10053238404,5488025688,17434455114,-2672021694,29700755724,1855316525,2587171002,914670944,14242812398,738121671,31711045830,65641560000,2],p [b,b9,x,f,V,y,q,bk,bu,bT,ba,bq,B,eA,e3,jU,br] [48020224590,18293418890,1199048271350,1608277071212,1766832300362,27440128440,87172275570,1373392827690,2922009650940,-551781743435,12935855010,4573354720,71214061990,857480368080,51591245961,95801275212,10],p [b,b9,f,y,q,bk,bu,bT,ba,bq,B,eA,gr,e3,gs,e6,br] [28812134754,10976051334,16941483164,16464077064,52303365342,57625494918,220385387172,-43665220425,7761513006,2744012832,42728437194,19208499346,112074620654,2214365013,95801275212,77152553854,6],p [b,b9,x,y,q,bu,bT,ba,bq,B,eA,jV,F,gs,hF,fy,br] [9604044918,3658683778,100334013358,5488025688,17434455114,35044799112,-7173856765,2587171002,914670944,14242812398,33444671466,1424238762,31711045830,33444671466,1476243342,80000006000,2],p [b,b9,x,c,y,e,bk,dv,bu,bT,ba,bq,e3,bF,eH,b6,br] [9604044918,3658683778,68313580654,5237855818,5488025688,3191642716,19208498306,43761040000,73461795724,-14555073475,2587171002,914670944,738121671,-143333114170,11827281596,34868910228,2],p [b,b9,x,c,d8,y,q,bk,bu,bT,ba,bq,B,gv,F,fA,br] [19208089836,7317367556,195676894988,157047525316,5344043388,10976051376,34868910228,-20106476808,29876644608,14782458115,5174342004,1829341888,28485624796,1476243342,92946958500,175570420260,4],p [b,b9,f,V,y,q,b8,bR,bk,bu,bT,ba,bq,B,fB,fC,br] [9604044918,3658683778,74141067244,43392480276,5488025688,17434455114,62459632798,51617002964,142125748794,112828284844,-21936290185,2587171002,914670944,14242812398,20106476808,1476243342,2],p [b,b9,x,f,y,q,b8,bR,bk,bu,bT,ba,bq,B,fB,fC,br] [9604044918,3658683778,43392480276,74141067244,5488025688,17434455114,105852113074,51617002964,142125748794,112828284844,-21936290185,2587171002,914670944,14242812398,20106476808,1476243342,2],p [b,b2,b9,x,f,V,y,e,ds,bb,bR,bk,dv,bu,gw,bq,br] [9604044918,2587171002,3658683778,49292059008,41663713720,27069855906,5488025688,3191642716,1476243342,11622970076,17545278304,42489108178,8670483392,49841902252,10126343449,914670944,2],p [b,b2,b9,x,f,V,y,e,ds,bb,bR,bk,dv,bu,bq,gx,br] [9604044918,2587171002,3658683778,49292059008,41663713720,27069855906,5488025688,3191642716,1476243342,11622970076,17545278304,42489108178,8670483392,49841902252,914670944,10126343449,2],p [b2,b9,x,c,f,w,y,h,e,q,bb,bR,dm,bk,gy,eX,e4,br] [15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-82615846364,-57624269508,5488025664,12],p [b2,b9,x,c,f,w,y,h,e,q,bb,bR,dm,bk,dQ,dR,e4,br] [15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,-63407756528,19208089836,5488025664,12],p [b2,b9,x,c,f,w,y,h,e,q,bb,bR,dm,bk,gz,eY,e4,br] [15523026012,21952102668,293775517234,45595854750,215642439834,172172562360,32928154128,8857460052,6888510753,12261345543,61563590094,30019685510,86086281180,-57590814744,24991576856,57624269508,5488025664,12]]
@[reducible] def c24:List FQ.C:=[p [b,j,x,c,g,d,h,q,en,bg,b2,o,F,B,ev,ep,fv,b4] [15715816674,1756645274,48277812252,50471669216,6841990612,7777324064,1094065774,15861094074,16555624904,-8292947915,973883504,1296220674,79999994000,12907688052,16555624904,16555624904,64833437956,2],p [b2,b9,c,V,g,y,h,e,ds,bm,bb,bC,bL,b7,b8,eP,eQ,bv] [1756645274,973883504,66648900345,33308003787,6841990612,7777324064,1078930311,2953406022,15135463,14939531299,15135463,16737250460,15715816674,49647567948,31737323451,1296220674,31661646296,2],p [b2,b9,i,c,w,W,y,h,e,b0,bb,bL,b7,b8,g1,eP,eR,bv] [8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,78579083370,155065755476,28944028828,11646510533,6481103370,111722189348,10],p [b2,b9,i,c,w,W,y,h,e,b0,bb,bL,b7,b8,g3,bq,eR,bv] [8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,78579083370,155065755476,28944028828,11646510533,6481103370,111722189348,10],p [b2,b9,c,V,g,y,e,ds,bm,bb,bL,b8,eS,eT,g4,g5,bq,bv] [1756645274,973883504,67021567622,3979483230,6841990612,7777324064,2953406022,1094065774,28439990826,1094065774,15715816674,46486454170,13675724644,13670200408,29684414192,6342173237,1296220674,2],p [b,c,g,W,y,h,e,q,bm,b7,b8,bz,ba,e0,g7,dJ,dL,bv] [23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,2634967911,1460825256,27930547337,1944331011,27930547337,3],p [b,c,g,W,y,h,e,q,bm,b7,b8,bz,g9,dM,bQ,e1,dL,bv] [23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,27930547337,2634967911,1460825256,1944331011,27930547337,3],p [b,c,g,W,y,h,e,q,bm,b7,b8,bz,gb,dM,eV,eW,dL,bv] [23573725011,50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,67634877371,47583281982,-8368625230,27930547337,2634967911,1460825256,1944331011,27930547337,3],p [c,g,W,y,h,e,q,bm,bL,b8,bz,gg,df,e2,dg,dL,gh,bv] [50874066228,1985173466,8277812452,11665986096,1641098661,291197527,4138911506,39305459210,23573725011,47583281982,-8368625230,2634967911,1460825256,11424233790,1944331011,27930547337,19946092148,3],p [e2,dg,df,c,dz,b8,bC,eX,bU,dA,y,du,g,e,h,bz,r,bv] [3808077930,648110337,486941752,29027475339,12069451503,15861093994,8277812452,-7857908337,3791640811,1783162426,3888662032,878322637,3420995306,1476703011,547032887,-30270926,1760,1],p [c,r,g,y,h,e,bC,bU,b8,bz,dz,df,dg,du,dA,dQ,dR,bv] [29027475339,1760,3420995306,3888662032,547032887,1476703011,8277812452,3791640811,15861093994,-30270926,12069451503,486941752,648110337,878322637,1783162426,-1188775151,2619302779,1],p [c,g,W,y,h,e,b0,bC,bG,bL,b8,bz,df,dg,du,dA,eY,bv] [172373389682,8827167598,8277808932,19443310160,2735164435,7383515055,24833444396,16555635464,87583279302,20249152035,166888749272,-8429163562,2434708760,3240551685,4391613185,8915812130,19040389650,5],p [b,b9,f,w,W,y,h,e,b0,bb,b7,b8,f5,bk,eU,ba,bq,bv] [47147450022,2921650512,303411179358,68509875980,89035847816,23331972192,3282197322,8860218066,181137053946,92101206130,96027788306,95166563964,125339462606,-92101206130,32055798841,5269935822,3888662022,6],p [b,b2,b9,i,c,w,W,y,h,e,b0,bb,b7,b8,bk,gm,e1,bv] [78579083370,8783226370,4869417520,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,-111722189348,11646510533,6481103370,10],p [b,i,c,w,W,y,h,e,b0,bb,b7,b8,bk,gn,ba,e0,gp,bv] [78579083370,129666911112,121012014100,30623484896,64833437956,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,-111722189348,11646510533,8783226370,4869417520,6481103370,10],p [b,b2,c,w,y,h,q,bb,b7,dm,bk,eZ,bQ,dJ,l4,l5,F,bv] [15715816674,1756645274,6992159284,18318759660,7777324064,1094065774,2953406022,8605125368,12979459690,12580375136,-21185500504,2136145879,973883504,1296220674,44302563124,46234125400,21073368088,2],p [b,b9,i,c,g,y,ds,bb,b8,bR,bk,dv,bu,bT,ba,bq,gq,bv] [31431633348,1947767008,28169642380,95951892917,13683981224,15554648128,711428537,16225782062,84562505986,41192828798,115447647924,14802924988,124907063292,-24497970562,3513290548,2592441348,1476703011,4],p [b,b9,g,y,q,bk,bu,bT,ba,bq,B,gr,hR,gB,F,hF,ls,bv] [15715816674,973883504,6841990612,7777324064,15861094074,25235834608,79863210534,-12633052767,1756645274,1296220674,12907688052,25235834608,82193857204,139151879960,54764159392,1094065774,33916044312,2],p [b,b9,c,d8,g,y,q,bk,bu,ba,bq,B,e3,hR,gB,F,fA,bv] [15715816674,973883504,27496287962,5530870722,6841990612,7777324064,15861094074,-60541852,29270457614,1756645274,1296220674,12907688052,547032887,31722187988,41441976952,79999994000,38497482236,2],p [b,b9,i,c,g,y,q,bk,bu,bT,ba,bq,B,e3,f0,F,lw,bv] [15715816674,973883504,118436941424,27496287962,6841990612,7777324064,15861094074,38436940384,106265422086,-9624370559,1756645274,1296220674,12907688052,547032887,86714753436,79999994000,32966611514,2],p [b,b9,g,y,q,b8,bk,bu,bT,ba,bq,B,eA,f0,F,lz,lA,bv] [487190316894,30190388624,212101708972,241097045984,491693916294,827615206696,1680562752912,4272263286682,-698355519119,54456003494,40182840894,400138329612,1110982526152,955209905220,1652384607304,56958022676,80000006358,62],p [b,b9,i,c,g,y,q,bu,bT,ba,bq,B,eA,f0,F,lB,lC,bv] [15715816674,973883504,30333126328,50471669216,6841990612,7777324064,15861094074,29391541318,-4154041689,1756645274,1296220674,12907688052,16555624904,15166563244,79999994000,16555624904,1094065774,2],p [b,b9,c,g,y,q,bk,bu,bT,ba,bq,B,eA,f0,F,hS,lD,bv] [47147450022,2921650512,187496300678,20525971836,23331972192,47583282222,65860903881,219896431716,-28873111677,5269935822,3888662022,38723064156,101953635667,111794508495,292503700396,19681745176,1641098661,6],p [b,b9,c,g,y,e,b8,bk,bu,bT,ba,bq,e3,f0,bF,eH,b6,bv] [15715816674,973883504,145933229386,6841990612,7777324064,2953406022,118436941424,38436940384,106265422086,-9624370559,1756645274,1296220674,547032887,86714753436,-38436947424,32966611514,31722188148,2],p [b,b9,c,d8,g,y,q,bk,bu,bT,ba,bq,B,hS,gv,F,fA,bv] [62863266696,3895534016,236873903800,9840872828,27367962448,31109296256,63444376296,-51403933324,14758298624,28651535473,7026581096,5184882696,51630752208,19681745016,2188131548,383444351976,268596070836,8],p [b,b9,i,f,g,y,q,b8,bR,bk,bu,bT,ba,bq,B,fB,fC,bv] [47147450022,2921650512,134703305374,32388063984,20525971836,23331972192,47583282222,272388045984,118292303290,308943305256,232892021306,-45284098287,5269935822,3888662022,38723064156,62344591224,3282197322,6],p [b,b2,b9,i,c,g,y,ds,q,bb,b8,bR,bk,dv,bu,gw,bq,bv] [15715816674,1756645274,973883504,19007164560,1459801612,6841990612,7777324064,1094065774,2953406022,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,6342173237,1296220674,2],p [b,b2,b9,i,c,g,y,ds,q,bb,b8,bR,bk,dv,bu,bq,gx,bv] [15715816674,1756645274,973883504,19007164560,1459801612,6841990612,7777324064,1094065774,2953406022,8605125368,22099645176,8290555974,17360608328,12323805864,30950534078,1296220674,6342173237,2],p [b2,b9,i,c,w,W,y,h,e,b0,bb,b8,bR,bk,gy,eX,e4,bv] [5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,-55770619580,-47147450022,3888662022,6],p [b2,b9,i,c,w,W,y,h,e,b0,bb,b8,bR,bk,dQ,dR,e4,bv] [5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,-40054802906,15715816674,3888662022,6],p [b2,b9,i,c,w,W,y,h,e,b0,bb,b8,bR,bk,gz,eY,e4,bv] [5269935822,2921650512,26555500322,142486271658,4398278298,24924250134,23331972192,3282197322,8860218066,84969657423,60045407289,80257574175,11646510533,-25105875690,8623169558,47147450022,3888662022,6],p [l,A,f,w,bS,e,b,D,en,bB,bd,K,O,dy,fK,ep,eC,b1] [7054163018,2315617014,20000014000,20000002000,20000002000,4453118570,1636343034,16287322383,39999972002,-3655414770,3078196562,687460904,13357115913,47196303846,39999972002,39999972002,85378286924,2]]
@[reducible] def c25:List FQ.C:=[p [l,A,M,f,w,bS,b,D,en,bB,bf,bX,O,dy,fK,ep,eC,b1] [7054163018,2315617014,3078196562,20000014000,20000002000,20000002000,1636343034,16287322383,39999972002,-3655414770,4453118570,687460904,13357115913,47196303846,39999972002,39999972002,85378286924,2],p [bd,bw,i,c,f,bH,w,da,d,b,h,bE,d4,bf,gR,gS,ff,bA] [23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,70541630180,231834538684,25263799227,6874609040,224691250752,20],p [bd,bw,i,c,f,bH,w,da,d,b,h,bE,d4,bf,gU,bM,ff,bA] [23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,70541630180,231834538684,25263799227,6874609040,224691250752,20],p [bd,bw,x,c,d,h,eD,bm,bb,d4,b8,fg,fh,gV,gW,bM,bA] [4631234028,6156393124,23967019532,79942814496,8906237140,5860412940,3272686068,55331231328,3272686068,14108326036,61396070604,43509592564,8548952696,68515614972,13856217675,1374921808,4],p [l,c,w,bJ,d,b,h,D,bm,bf,b8,db,y,e9,gY,dq,dX,bA] [3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,1157808507,1539098281,9362135448,343730452,9362135448,1],p [l,c,w,bJ,d,b,h,D,bm,bf,b8,db,h0,eb,ba,eE,dX,bA] [3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,9362135448,1157808507,1539098281,343730452,9362135448,1],p [l,c,w,bJ,d,b,h,D,bm,bf,b8,db,h2,eb,fj,fk,dX,bA] [3527081509,10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,23044062142,6401853077,-2436948513,9362135448,1157808507,1539098281,343730452,9362135448,1],p [c,w,bJ,d,b,h,D,bm,d4,b8,db,h9,ec,eF,ed,dX,ha,bA] [10366739642,2436948513,2436948513,2226559285,818171517,246616979,1218486256,13850349871,3527081509,6401853077,-2436948513,1157808507,1539098281,2660072627,343730452,9362135448,5977767756,1],p [i,c,w,bJ,d,b,h,b0,bU,db,dz,ec,eF,ed,eG,f4,fl,bA] [6401853077,14090988039,2436948513,2436948513,2226559285,818171517,1465103235,909016461,8598169422,-2436948513,10126101474,1539098281,2660072627,343730452,1157808507,2226559185,-3527081509,1],p [i,c,w,bJ,d,b,h,b0,bU,db,dz,ec,ed,eG,f4,fm,fp,bA] [19205559231,42272964117,7310845539,7310845539,6679677855,2454514551,4395309705,2727049383,25794508266,-7310845539,30378304422,4617294843,1031191356,3473425521,6679677555,-4453136372,3527081509,3],p [c,w,bJ,d,b,h,D,bU,d4,b8,db,dz,ec,ed,dX,eG,fq,bA] [34583829155,4873897026,4873897026,4453118570,1636343034,1334839268,1595367202,14691955181,1734017764,12803706154,-4873897026,13850349871,3078196562,687460904,4453118370,2315617014,5320145254,2],p [l,bw,f,bH,w,da,d,b,h,bE,bf,b8,lU,d2,lV,y,bM,bA] [42324978108,18469179372,364401259688,105378356920,145607424308,145607424308,26718711420,9818058204,17581238820,65149289532,168201537104,76822236924,178564480004,-170527646452,50871175537,13893702084,4124765424,12],p [l,bd,bw,i,c,f,bH,w,da,d,b,h,bE,bf,d2,he,eE,bA] [70541630180,23156170140,30781965620,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,161292908504,-224691250752,25263799227,6874609040,20],p [l,i,c,f,bH,w,da,d,b,h,bE,bf,d2,hf,y,e9,hg,bA] [70541630180,128037061540,229091898468,3126424596,116109101532,123636053844,123636053844,44531185700,16363430340,29302064700,108582149220,161292908504,-224691250752,25263799227,23156170140,30781965620,6874609040,20],p [l,bd,f,w,d,b,h,b0,bE,bf,b8,er,d2,hh,ba,dq,hj,bA] [42324978108,13893702084,648344096612,291214848616,26718711420,9818058204,17581238820,415006237848,203484702148,525330497112,222429661232,145607424308,-349092126456,50871175537,18469179372,4124765424,357128960008,12],p [l,bd,i,c,d,b,h,d7,d1,es,ba,dq,fR,F,b6,lW,bA] [14108326036,4631234028,25607412308,120000012000,8906237140,3272686068,5860412940,29243382156,116104682912,-7310845539,6156393124,1374921808,123636053844,119999988000,65149289532,29243382156,4],p [l,bd,i,c,d,b,h,bf,d7,es,ba,dq,F,b6,gs,lY,bA] [28216652072,9262468056,51214824616,240000024000,17812474280,6545372136,11720825880,15062741864,-65149289532,16287322383,12312786248,2749843616,239999976000,130298579064,65149289532,123636053844,8],p [l,bd,i,c,w,bJ,d,b,d6,bf,d7,es,ba,dq,F,hk,fS,bA] [70541630180,23156170140,128037061540,229091898468,123636053844,123636053844,44531185700,16363430340,325746447660,161292908504,-224691250752,25263799227,30781965620,6874609040,105455724624,29302064700,224691250752,20],p [l,bd,c,w,bJ,d,b,h,bf,b8,d7,es,ba,dq,bF,eH,b6,bA] [70541630180,23156170140,357128960008,123636053844,123636053844,44531185700,16363430340,29302064700,161292908504,128037061540,-224691250752,25263799227,30781965620,6874609040,-22581336916,-224691250752,325746447660,20],p [l,bw,i,c,d,eD,bb,b8,eJ,d7,et,d1,f6,y,bM,hl,bA] [14108326036,6156393124,28884501592,38046564513,8906237140,1807582833,16832752394,50296888694,44440878970,125622983524,13217586728,131100369768,-25577043555,4631234028,1374921808,1465103235,4],p [l,bw,x,bH,d,D,bf,dE,d2,ee,eu,y,bM,O,q6,fU,bA] [14108326036,6156393124,90756549848,90756629844,8906237140,32574644766,63895331088,30000005000,-756614844,29999997000,-7310845539,4631234028,1374921808,26714231826,146363967156,3272686068,4],p [l,bw,c,d,D,b8,d7,d1,f6,y,bM,O,q7,hm,fT,q8,bA] [14108326036,6156393124,124795982442,8906237140,32574644766,104507451290,55530266928,168678452456,-23674275879,4631234028,1374921808,26714231826,23674299878,15492536710,1636343034,71589265440,4],p [l,bw,x,d,D,dE,d2,q9,d1,eu,y,bM,O,fV,hp,F,bA] [14108326036,6156393124,32405803170,8906237140,32574644766,47421745132,125901805056,304431828,120952275496,-23674275879,4631234028,1374921808,26714231826,13530034302,1636343034,166256882982,4],p [l,bw,i,f,d,D,b8,dE,d2,d1,eu,y,bM,O,ht,hu,bA] [14108326036,6156393124,57486906052,102812381028,8906237140,32574644766,222812369028,91361991200,258026975088,208223903976,-40037706219,4631234028,1374921808,26714231826,32422428852,3272686068,4],p [l,bd,bw,V,bH,d,h,hX,bE,b8,dE,d2,ee,d1,qa,bM,bA] [98758282252,32418638196,43094751868,109221579600,30813287532,62343659980,41022890580,22908802476,152015008908,400480011924,198319323292,435038475912,44570828892,480125088856,96993523725,9624452656,28],p [l,bd,bw,V,bH,d,h,hX,bE,b8,dE,d2,ee,d1,bM,qb,bA] [98758282252,32418638196,43094751868,109221579600,30813287532,62343659980,41022890580,22908802476,152015008908,400480011924,198319323292,435038475912,44570828892,480125088856,9624452656,96993523725,28],p [bd,bw,i,c,w,bJ,d,b,h,b0,bb,eJ,d7,et,hv,fl,eK,bA] [16209319098,21547375934,108286508818,188862855078,51175918773,51175918773,31171829990,11454401238,20511445290,158333534766,128785349376,18660565740,-72803652156,21627733383,-67965993298,-49379141126,4812226328,14],p [bd,bw,i,c,w,bJ,d,b,h,b0,bb,eJ,d7,et,fm,fp,eK,bA] [48627957294,64642127802,324859526454,566588565234,153527756319,153527756319,93515489970,34363203714,61534335870,475000604298,386356048128,55981697220,-218410956468,64883200149,-154518838768,49379141126,14436678984,42],p [bd,bw,i,c,f,bH,w,da,d,b,h,bE,d2,ee,hw,fq,eK,bA] [2315617014,3078196562,12803706154,29646202974,13786668714,4873897026,7310845539,7310845539,4453118570,1636343034,2930206470,10858214922,-15732111948,8421266409,2655264596,7054163018,687460904,2],p [b,j,x,c,g,d,h,q,en,bg,b2,o,F,B,ev,ep,fv,b5] [1115617528,155227616,3907632012,4035894432,754461820,560874976,92811412,1275757240,1356181532,-681075051,105742336,93479096,4811030136,1039146876,1356181532,1356181532,5263877544,4],p [b2,b9,x,c,g,y,h,e,ds,b0,bm,bb,bC,bL,b7,eP,eQ,bD] [155227616,105742336,1046337039,11811305,754461820,560874976,89827127,236610364,2984285,3657477178,4808045851,2984285,1391992952,1115617528,3854472300,93479096,2539577340,4],p [b2,b9,x,c,f,w,W,y,h,e,b0,bb,bL,b7,g1,eP,eR,bD] [194034520,132177920,1311651655,2040037157,1502771117,372892111,1315969386,701093720,116014265,295762955,3568650629,2252681243,1394521910,2974509511,230447608,116848870,2252681243,5]]
@[reducible] def c26:List FQ.C:=[p [b2,b9,x,c,f,w,W,y,h,e,b0,bb,bL,b7,g3,bq,eR,bD] [194034520,132177920,1311651655,2040037157,1502771117,372892111,1315969386,701093720,116014265,295762955,3568650629,2252681243,1394521910,2974509511,230447608,116848870,2252681243,5],p [b2,b9,x,c,V,g,y,e,ds,bm,bb,bL,eS,eT,g4,g5,bq,bD] [38806904,26435584,230865,900969785,611284620,188615455,140218744,59152591,23202853,568270061,23202853,278904382,306170595,238896613,617479619,131913123,23369774,1],p [b,x,c,g,W,y,h,e,b0,bm,b7,bz,ba,e0,g7,dJ,dL,bD] [1673426292,1573981986,192297630,453601964,678090766,841312464,139217118,354915546,676910420,4504182140,5500275110,-695996476,232841424,158613504,2252681243,140218644,2252681243,6],p [b,x,c,g,W,y,h,e,b0,bm,b7,bz,g9,dM,bQ,e1,dL,bD] [1673426292,1573981986,192297630,453601964,678090766,841312464,139217118,354915546,676910420,4504182140,5500275110,-695996476,2252681243,232841424,158613504,140218644,2252681243,6],p [b,x,c,g,W,y,h,e,b0,bm,b7,bz,gb,dM,eV,eW,dL,bD] [1673426292,1573981986,192297630,453601964,678090766,841312464,139217118,354915546,676910420,4504182140,5500275110,-695996476,2252681243,232841424,158613504,140218644,2252681243,6],p [x,c,g,W,y,h,e,b0,bm,bL,bz,gg,df,e2,dg,dL,gh,bD] [1573981986,192297630,453601964,678090766,841312464,139217118,354915546,676910420,4504182140,1673426292,-695996476,232841424,158613504,850545294,140218644,2252681243,1580789027,6],p [c,g,W,y,h,q,bm,bU,bG,bz,dz,df,e2,dg,du,dA,eX,bD] [4796337509,907203928,1356181532,1682624928,278434236,709831092,184879782,1451018751,3147963972,-1391992952,4411742249,317227008,1701090588,280437288,465682848,878101584,-3346852584,12],p [c,r,g,y,h,e,bC,bU,bG,bz,df,dg,du,dA,dQ,dR,F,bD] [1168039323,1071890508,565846365,420656232,69608559,177457773,1017136149,54754359,786990993,-8952855,79306752,70109322,116420712,219525396,-146368265,278904382,3608272602,3],p [x,c,g,W,y,h,e,bz,df,dg,du,dA,dQ,dR,bF,b6,dt,bD] [786990993,2348830058,226800982,339045383,420656232,69608559,177457773,-347998238,79306752,70109322,116420712,219525396,-146368265,278904382,2252091070,1913635860,2252681243,3],p [c,g,W,y,h,q,bm,bU,bG,bL,bz,dz,df,dg,du,dA,eY,bD] [4796337509,907203928,1356181532,1682624928,278434236,709831092,184879782,1451018751,3147963972,1645761996,-1391992952,4411742249,317227008,280437288,465682848,878101584,1701090588,12],p [b,b9,f,w,W,y,h,e,q,bb,b7,dm,f5,bk,eU,ba,bq,bD] [1673426292,158613504,1540437258,2312806720,296535478,841312464,139217118,353648595,1266951,1274912606,2187339322,1573981986,728385502,-2848894592,422214230,232841424,140218644,6],p [b,b2,b9,c,f,w,W,y,h,e,q,bb,b7,dm,bk,gm,e1,bD] [1394521910,194034520,132177920,728385502,191119462,1684543766,4317731,701093720,116014265,112610787,183152168,941029588,1579987601,1311651655,-2252681243,230447608,116848870,5],p [b,c,f,w,W,y,h,e,q,bb,b7,dm,bk,gn,ba,e0,gp,bD] [1394521910,728385502,191119462,1684543766,4317731,701093720,116014265,112610787,183152168,941029588,1579987601,1311651655,-2252681243,230447608,194034520,132177920,116848870,5],p [b,b2,c,f,w,W,y,h,e,q,bb,b7,dm,bk,eZ,bQ,dJ,bD] [1394521910,194034520,728385502,191119462,1684543766,4317731,701093720,116014265,112610787,183152168,941029588,1579987601,1311651655,-2252681243,230447608,132177920,116848870,5],p [b,b9,c,g,y,ds,bm,bb,b8,bR,bk,dv,bu,bT,ba,bq,gq,bD] [30121673256,2855043072,31350369051,20370469140,15143624352,908788167,7660557588,15086377934,23433441398,42870729194,122420197600,20929359188,136545575940,-27023576940,4191145632,2523935592,1597119957,108],p [b,b9,g,y,q,bR,bk,bu,bT,ba,bq,B,eA,gr,e3,F,gB,bD] [2231235056,211484672,1508923640,1121749952,2551514480,706784490,4736643567,11326748990,-1612173456,310455232,186958192,2078293752,661497932,1026678045,92811412,8595382227,4934976697,8],p [b,b9,x,V,g,y,e,bk,dv,bu,bT,ba,bq,e3,bF,eH,b6,bD] [1673426292,158613504,1573981986,429770722,1131692730,841312464,354915546,1258561766,3560052892,6027573394,-1209130092,232841424,140218644,69608559,-7453437086,562476176,3827271720,6],p [b,b9,x,d8,y,q,bR,bk,bu,bT,ba,bq,B,fV,gv,F,f7,bD] [1673426292,158613504,2455240582,521464680,841312464,1913635860,2476112036,6210785838,6027573394,-1209130092,232841424,140218644,1558720314,191009424,69608559,8799725808,1131692730,6],p [b,b9,x,f,g,y,q,b8,bR,bk,bu,bT,ba,bq,B,fB,fC,bD] [836713146,79306752,73762234,2107293747,565846365,420656232,956817930,5715566349,2426902478,6411199959,4870014937,-952607841,116420712,70109322,779360157,1217550270,69608559,3],p [b,b2,b9,x,f,V,g,y,ds,q,bb,bR,bk,dv,bu,gw,bq,bD] [836713146,116420712,79306752,195005144,1285736541,1433348241,565846365,420656232,69608559,177457773,519573438,522377290,1117166991,735271866,1900049753,395739369,70109322,3],p [b,b2,b9,x,f,V,g,y,ds,q,bb,bR,bk,dv,bu,bq,gx,bD] [836713146,116420712,79306752,195005144,1285736541,1433348241,565846365,420656232,69608559,177457773,519573438,522377290,1117166991,735271866,1900049753,70109322,395739369,3],p [b2,b9,x,c,w,y,h,e,q,bb,bR,dm,bk,dv,gy,eX,e4,bD] [814944984,555147264,1160291096,6800523414,3221698473,2944593624,487259913,613885158,628319253,4046270838,757334341,3591311514,-5365579329,1711597830,-7330913527,-5856992022,490765254,21],p [b2,b9,x,c,w,y,h,e,q,bb,bR,dm,bk,dv,dQ,dR,e4,bD] [814944984,555147264,1160291096,6800523414,3221698473,2944593624,487259913,613885158,628319253,4046270838,757334341,3591311514,-5365579329,1711597830,-5378582853,1952330674,490765254,21],p [b2,b9,x,c,w,y,h,e,q,bb,bR,dm,bk,dv,gz,eY,e4,bD] [814944984,555147264,1160291096,6800523414,3221698473,2944593624,487259913,613885158,628319253,4046270838,757334341,3591311514,-5365579329,1711597830,1473921505,5856992022,490765254,21]]
@[reducible] def c27:List FQ.C:=[p [l,x,c,f,bH,w,da,d,b,h,bE,bf,e8,y,e9,gX,dq,ea,bx] [21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,3209570280,2334651180,9071673027,1816549260,9071673027,60],p [l,x,c,f,bH,w,da,d,b,h,bE,bf,e8,gZ,eb,ba,eE,ea,bx] [21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,9071673027,3209570280,2334651180,1816549260,9071673027,60],p [l,x,c,f,bH,w,da,d,b,h,bE,bf,e8,h1,eb,fj,fk,ea,bx] [21539540040,17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,25483270776,14955461712,9071673027,3209570280,2334651180,1816549260,9071673027,60],p [x,c,f,bH,w,da,d,b,h,bE,d4,e8,e9,h6,h7,eF,h8,ea,bx] [17827722900,27883463892,5629603664,19205974168,16193092176,21331230396,10899301500,1762107540,4772111880,17080717940,21539540040,14955461712,105646953,3209570280,2229004227,47022810816,1816549260,9071673027,60],p [b,x,c,f,d8,w,W,y,h,e,bb,b7,bz,ba,e0,g6,dJ,dK,br] [19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,5174342004,7317367556,13805140215,1829341888,13805140215,4],p [b,x,c,f,d8,w,W,y,h,e,bb,b7,bz,g8,dM,bQ,e1,dK,br] [19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,13805140215,5174342004,7317367556,1829341888,13805140215,4],p [b,x,c,f,d8,w,W,y,h,e,bb,b7,bz,ga,dM,eV,eW,dK,br] [19208089836,136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,40351523496,24015748408,13805140215,5174342004,7317367556,1829341888,13805140215,4],p [x,c,f,d8,w,W,y,h,e,bb,bL,bz,ba,gc,gd,e2,gf,dK,br] [136627161308,37890108208,122637053548,31974620708,40703301264,40703301264,10976051376,2952486684,6383285432,23245940152,19208089836,24015748408,2345253121,2829088883,7317367556,59559613332,1829341888,13805140215,4],p [b,i,c,w,W,y,h,e,b0,bb,b7,b8,eg,ba,e0,g6,dJ,dK,bv] [78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,8783226370,4869417520,27930547337,6481103370,27930547337,10],p [b,i,c,w,W,y,h,e,b0,bb,b7,b8,eg,g8,dM,bQ,e1,dK,bv] [78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,27930547337,8783226370,4869417520,6481103370,27930547337,10],p [b,i,c,w,W,y,h,e,b0,bb,b7,b8,eg,ga,dM,eV,eW,dK,bv] [78579083370,129666911112,121012014100,7330463830,41540416890,38886620320,5470328870,14767030110,176555627304,111722189348,76486672106,28944028828,23293021066,27930547337,8783226370,4869417520,6481103370,27930547337,10],p [i,c,d8,w,W,y,h,e,bb,bU,bL,b8,eg,gc,gd,e2,gf,dK,bv] [5795044532,18921995534,5943662986,733046383,4154041689,3888662032,547032887,1476703011,4702277266,877131138,7857908337,10066049462,2153875879,878322637,486941752,14454018182,648110337,2661485063,1],p [l,i,c,f,bH,w,da,d,b,h,bE,bf,e8,y,e9,gX,dq,ea,bA] [17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,5789042535,7695491405,14043203172,1718652260,14043203172,5],p [l,i,c,f,bH,w,da,d,b,h,bE,bf,e8,gZ,eb,ba,eE,ea,bA] [17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,14043203172,5789042535,7695491405,1718652260,14043203172,5],p [l,i,c,f,bH,w,da,d,b,h,bE,bf,e8,h1,eb,fj,fk,ea,bA] [17635407545,32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,40323227126,25263799227,14043203172,5789042535,7695491405,1718652260,14043203172,5],p [i,c,f,bH,w,da,d,b,h,bE,d4,e8,e9,h6,h7,eF,h8,ea,bA] [32009265385,57272974617,781606149,29027275383,30909013461,30909013461,11132796425,4090857585,7325516175,27145537305,17635407545,25263799227,2878635288,5789042535,4816856117,57958634671,1718652260,14043203172,5],p [b,x,c,f,d8,g,W,y,h,e,bb,b7,eg,ba,e0,g6,dJ,dK,bD] [16734262920,15739819860,23424408624,3758650888,14274602516,1056037260,10260890040,8413124640,1392171180,3549155460,12757572400,18959851212,5530742592,2328414240,1586135040,6758043729,1402186440,6758043729,60],p [b,x,c,f,d8,g,W,y,h,e,bb,b7,eg,g8,dM,bQ,e1,dK,bD] [16734262920,15739819860,23424408624,3758650888,14274602516,1056037260,10260890040,8413124640,1392171180,3549155460,12757572400,18959851212,5530742592,6758043729,2328414240,1586135040,1402186440,6758043729,60],p [b,x,c,f,d8,g,W,y,h,e,bb,b7,eg,ga,dM,eV,eW,dK,bD] [16734262920,15739819860,23424408624,3758650888,14274602516,1056037260,10260890040,8413124640,1392171180,3549155460,12757572400,18959851212,5530742592,6758043729,2328414240,1586135040,1402186440,6758043729,60],p [x,c,f,d8,g,W,y,h,e,bb,bG,bL,eg,gc,gd,e2,gf,dK,bD] [773950470,1166004222,173153285,710252653,52801863,513044502,420656232,69608559,177457773,633531779,13040523,836713146,273929025,116420712,79306752,1769057079,70109322,335946108,3]]
@[reducible] def c28:List FQ.C:=[p [c,y,h,e,jx,bt,bG,jy,bz,jz,jA,du,jB,dQ,dR,dU,F,br] [22565547366,2744012844,738121671,1595821358,260,16722335213,17434455114,260,-14347713530,1829341889,457335472,1293585501,2744012833,-1829342086,1600674153,16722335733,15855522915,1]]
end _FN36
private theorem _k0:FQ.allOk 1 _FN36.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FN36.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FN36.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FN36.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FN36.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FN36.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FN36.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FN36.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FN36.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _FN36.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _FN36.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _FN36.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _FN36.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _FN36.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _FN36.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _FN36.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _FN36.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _FN36.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _FN36.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _FN36.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FN36.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _FN36.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _FN36.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _FN36.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 17 _FN36.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _FN36.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 17 _FN36.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 18 _FN36.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 19 _FN36.c28=true:=by decide +kernel
private abbrev _E:=@False.elim
end _FQCerts

set_option linter.all false

section
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A128x108q3:Rules53 .a 128 ⟨1531285918,1445650281,-1612933931,461783318,854035897,-1315803215,0,0,358992334,1018674500,29368459,79535198,-784835224,181655025,53492838,38910853,30275821⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y1,y2,o1,t6⟩|⟨y1,y2,o1,t6,w4⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·exact FQ.l15 _k10 0 h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re ur ue ezr erz y1 y2 o1 t6
  ·exact FQ.l15 _k10 1 h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re ur ue ezr erz y1 y2 o1 t6 w4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.zeros60 with ⟨y6,o4⟩|⟨y6,o4⟩|⟨y6,o4,t4,t3⟩|⟨y6,o4,t4,t3⟩|⟨y6,o4,t4,t3⟩|⟨y6,o4,t4,t3⟩|⟨y6,o4,t4,t3⟩
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·exact FQ.l16 _k12 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut rb ez ezr y1 y2 y0 o4
    ·rcases h.zero67plus with y8|y8|y8|y8|⟨y8,y9⟩|y8|y8|y8
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact _E (FQ.f3 _k2 0 o4 y8)
     ·exact FQ.l16 _k12 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y8
     ·exact FQ.l16 _k12 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y8
     ·exact FQ.l16 _k12 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz y1 y2 y8 y9
     ·exact FQ.l16 _k12 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw y1 y2 y0 t4 y8
     ·exact FQ.l16 _k12 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz y1 y2 y8
     ·exact FQ.l16 _k12 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr erz y1 y2 y8
    ·rcases h.zero66 with y8|y8|y8|y8
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact _E (FQ.f3 _k2 0 o4 y8)
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 o4 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw y1 y2 y0 y5 y3
       ·exact FQ.l16 _k12 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k12 9 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 y3 o5
       ·exact FQ.l16 _k12 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 t4 t3 y3
       ·exact FQ.l16 _k12 11 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 y3
       ·exact FQ.l16 _k12 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 13 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 y8 o3 y3
       ·exact FQ.l16 _k12 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k12 14 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 o5
       ·exact FQ.l16 _k12 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 t4 t3 y3
       ·exact FQ.l16 _k12 11 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 y3
       ·exact FQ.l16 _k12 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
      ·exact FQ.l16 _k12 15 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut av erz y1 y2 y0 t3 y8 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 16 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 y8 y5 y3
       ·exact FQ.l16 _k12 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k12 14 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 o5
       ·exact FQ.l16 _k12 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 t4 t3 y3
       ·exact FQ.l16 _k12 11 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y8 y3
       ·exact FQ.l16 _k12 17 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y8 y3
      ·exact FQ.l16 _k12 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 o4 y5)
      ·exact FQ.l16 _k12 19 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 t3 y8 y5
      ·exact FQ.l16 _k12 20 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 y8 y5
      ·exact FQ.l16 _k12 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 t3 y5
      ·exact FQ.l16 _k12 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 y8 y5
      ·exact FQ.l16 _k12 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 t4 y8 y5
    ·exact FQ.l16 _k12 24 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz y1 y2 y0 t4 t3
    ·rcases h.noGPay with y8|⟨y8,y9⟩|y8
     ·exact _E (FQ.f8 _k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw y1 y8)
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 o4 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k12 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 26 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3 o5
       ·exact FQ.l16 _k12 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y3
       ·exact FQ.l16 _k12 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 30 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o3 y3
       ·exact FQ.l16 _k12 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k12 31 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz y1 y2 y0 o5
       ·exact FQ.l16 _k12 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y3
       ·exact FQ.l16 _k13 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
      ·exact FQ.l16 _k13 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw y1 y2 y0 t3 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k13 2 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k13 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k13 4 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 o5
       ·exact FQ.l16 _k13 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw y1 y2 y0 t3 y3
       ·exact FQ.l16 _k13 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
      ·exact FQ.l16 _k12 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5
    ·rcases h.noGPay with y8|⟨y8,y9⟩|y8
     ·exact _E (FQ.f8 _k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw y1 y8)
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 o4 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k12 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 26 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3 o5
       ·exact FQ.l16 _k13 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 t3 y3
       ·exact FQ.l16 _k12 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k12 30 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o3 y3
       ·exact FQ.l16 _k12 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k12 31 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz y1 y2 y0 o5
       ·exact FQ.l16 _k13 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y3
       ·exact FQ.l16 _k13 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
      ·exact FQ.l16 _k13 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 o4 y3)
       ·exact FQ.l16 _k13 2 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k13 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw y1 y2 y0 y3
       ·exact FQ.l16 _k13 4 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 o5
       ·exact FQ.l16 _k13 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 t3 y3
       ·exact FQ.l16 _k13 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz y1 y2 y0 y3
       ·exact FQ.l16 _k12 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
      ·exact FQ.l16 _k12 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k13 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur erz y1 y2 o4
  ·exact FQ.l16 _k13 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor rb ez ezr erz y1 y2 o1
  ·exact FQ.l16 _k13 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av rb ez ezr erz y1 y2
  ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
   ·rcases h.fix with y6|⟨y6,o4,t4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with y8|y8
     ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y8)
     ·rcases h.zeros60 with ⟨y5,o3⟩|⟨y5,o3⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
      ·exact _E (FQ.f1 _k0 0 y6 y5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k10 2 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut kwz y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l17 _k22 0 h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos ut ay ez y2 o1 y0 y6 y8 o3 y3 y4
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k10 2 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut kwz y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l15 _k10 3 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez y1 y2 o1 y6 y4
      ·exact FQ.l16 _k13 12 h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k13 13 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k13 12 h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz h.pay.floor ut ez y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k13 14 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k13 15 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
    ·rcases h.cash67 with y8|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 1 y6 y8)
     ·rcases h.uCases with y5|⟨y5,o3,o7,t1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
        ·exact _E (FQ.f2 _k1 0 y6 y5 y4)
        ·exact FQ.l15 _k10 4 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y1 y2 o1 y0 y5 y3 y4
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases step53 T (10) with y4|y4
        ·exact FQ.l16 _k13 16 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk y1 y2 o1 y0 y9 y5 o7 y3 y4
        ·exact FQ.l14 _k9 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y2 o1 y0 y3 y4
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
    rcases h.neg hz with y6|⟨y6,o4⟩
    ·exact FQ.l15 _k10 5 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 o9 t8 ve y6
    ·exact FQ.l15 _k10 6 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 t8 ve o4
  ·exact FQ.l15 _k10 7 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz y1 y2 o1
  ·exact FQ.l15 _k10 8 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k13 17 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg y2 y0
   ·exact FQ.l17 _k22 1 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y1 y2 y0
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k13 18 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg y1 o1 y0
   ·exact FQ.l17 _k22 2 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y2 o1 y0
  ·exact FQ.l16 _k13 19 h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie gr her y1 y2 o1
  ·exact FQ.l17 _k22 3 h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 0 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk hL hX wax0 wax1 y0
    ·exact FQ.l17 _k22 4 x4 x1 x6 u3 u4 u1 m9 m6 un uv hg hk hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 1 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k22 5 x4 x1 x6 u3 u4 u1 m9 m6 un uv hg hk wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 2 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k22 6 x4 x1 x6 u3 u4 u1 m9 m6 un uv hg hk wax0 wax1 wax2 wax3 y0
   ·exact FQ.l16 _k13 20 x4 x6 u3 u4 u1 m9 m6 ut ur ue hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.l18 _k27 3 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av cm hk hX lmu xmu g0x0 y y0
   ·rcases nearDiv53 nuq with y6|⟨y6,o4⟩
    ·exact FQ.l17 _k22 7 x1 x6 u3 u4 u1 m9 m6 un uv cm hk lmu xmu g0x0 y y0 y6
    ·rcases h.bucket hg with y8|⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 2 g0x0 y8)
     ·exact FQ.l17 _k22 8 x6 u3 u4 u1 m9 m6 ut ur ue hk rv xmu g0x0 y y6 o4 y9
     ·exact FQ.l17 _k22 9 x6 u3 u4 u1 m9 m6 ut ur ue hk rv xmu y y6 o4 y8 y9
     ·exact FQ.l17 _k22 10 x6 u3 u4 u1 m9 m6 ut ur ue cm hk rv xmu y y6 o4 y9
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
   ·exact _E (FQ.f8 _k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l17 _k22 11 h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k22 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact FQ.l17 _k22 13 h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with y0|y0
    ·exact FQ.l17 _k22 14 h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 y0
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·rcases h.uCases with y8|⟨y8,y9,o6,o2,w8⟩
      ·exact FQ.l17 _k22 15 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax1 wax2 y0 y6 y8
      ·exact FQ.l17 _k22 16 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 y6 y9 o6
     ·exact FQ.l17 _k22 17 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 y6 o4 w3
   ·rcases h.mains60 high with ⟨y0,o8⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9,t7⟩|⟨y0,o8,t2,o9,t7⟩
    ·rcases h.cash67 with y6|⟨y6,o4⟩
     ·exact _E (FQ.f1 _k0 1 y0 y6)
     ·exact FQ.l17 _k22 18 h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 o4
    ·rcases step53 p (373) with y6|y6
     ·exact FQ.l17 _k22 19 h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 y0 t2 o9 y6
     ·rcases h.vCases with y8|⟨y8,y9,o6,o2,w8,w6⟩
      ·rcases step53 b (0) with y5|y5
       ·exact FQ.l17 _k22 20 h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 y0 o9 y6 y8 y5
       ·exact FQ.l17 _k22 21 h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 y0 y6 y8 y5
      ·exact FQ.l17 _k22 22 h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 o9 y8 y9 w6
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·exact FQ.l17 _k22 23 h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9 y6
     ·exact _E (FQ.f6 _k5 1 h.q.he.2 h.q.hi high.w2 t2 y6 o4)
    ·exact FQ.l17 _k22 24 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
    ·exact FQ.l17 _k22 24 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l17 _k22 25 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact FQ.l17 _k22 26 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k22 27 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k22 28 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k22 29 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x151tr1:Rules53 .a 64 ⟨40000003000,40000003000,-15855522915,14347713530,19809077317,-34156790447,-2374622203,0,4802022459,120,738121671,1595821358,-17522399556,2744012844,1293585501,1829341889,457335472⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y1,y2,o1,t6⟩|⟨y1,y2,o1,t6,w4⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·exact FQ.l15 _k10 9 h.q.hc h.q.hi h.q.hv.1 h.q.hs h.cz h.pay.pos h.pay.pole.1 un ue erz y1 y2 o1 t6
  ·exact FQ.l15 _k10 10 h.q.hc h.q.hi h.q.hv.1 h.q.hs h.pay.pos h.pay.pole.1 un ue erz y1 y2 o1 t6 w4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact FQ.l16 _k13 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.pos ut erz az y1 y2 y0 y6
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact FQ.l16 _k13 22 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ez ezr y1 y2 y6 y9
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·exact FQ.l16 _k13 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5
      ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5
      ·exact FQ.l16 _k13 25 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit re ut erz y1 y2 y0 y5 o3
      ·exact FQ.l16 _k13 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o6 y5
      ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5
      ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5
     ·rcases h.zero66 with y5|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k13 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 y3 y4
        ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 t0
        ·exact FQ.l16 _k13 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o5 y4
        ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k14 1 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k13 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·exact FQ.l16 _k14 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k14 1 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k13 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k14 1 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k13 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k14 5 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y5 y3
       ·exact FQ.l16 _k14 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 y5 o5
       ·exact FQ.l16 _k14 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k14 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5 y3
       ·exact FQ.l16 _k14 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 y5 y3
     ·exact FQ.l16 _k14 9 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.cz re ut ez erz y1 y2 y0 o6 o2
     ·rcases h.neg hz with y5|⟨y5,o3⟩
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k13 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 y3 y4
        ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k14 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 t0
        ·exact FQ.l16 _k14 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k14 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y4
        ·exact FQ.l16 _k14 13 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o5 y4
        ·exact FQ.l16 _k14 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 t0
        ·exact FQ.l16 _k14 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·exact FQ.l16 _k14 15 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 16 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k14 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 t0
        ·exact FQ.l16 _k14 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k14 17 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k14 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 t0
        ·exact FQ.l16 _k14 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k14 18 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz h.limit h.pay.pole.1 un ezr y1 y2 y5 y3
       ·exact FQ.l16 _k14 19 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr y1 y2 y5 o5
       ·exact FQ.l16 _k14 20 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.q.ha h.cz h.pay.pole.1 un ue ezr y1 y2 y5 y3
       ·exact FQ.l16 _k14 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr y1 y2 y5 y3
       ·exact FQ.l16 _k14 22 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.cz h.limit h.pay.pole.1 un ue ezr y1 y2 y5 y3
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k13 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k14 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 o5
       ·exact FQ.l16 _k14 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k14 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k14 13 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k14 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o3 y3
       ·exact FQ.l16 _k13 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 o5
       ·exact FQ.l16 _k14 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
      ·exact FQ.l16 _k14 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k14 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5 y3
       ·exact FQ.l16 _k14 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 o5
       ·exact FQ.l16 _k14 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k14 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5 y3
       ·exact FQ.l16 _k14 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 o5
       ·exact FQ.l16 _k14 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k13 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k13 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y3
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k14 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor av ur erz y1 y2 o4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact FQ.l16 _k14 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.pos ut erz az y1 y2 o1 y0 y6
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·exact FQ.l16 _k14 30 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha ut ez erz y1 y2 o1 y0 y6
   ·exact FQ.l16 _k14 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz y1 y2 o1 t2
  ·exact FQ.l16 _k15 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av rb ez ezr erz y1 y2
  ·rcases splitGap53 h.q.hp (by decide) (7) with y0|y0
   ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y0)
   ·rcases h.uCases with y6|⟨y6,o4,t4,t3,w0⟩
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with y5|y5
      ·exact _E (FQ.f2 _k1 1 y6 y8 y5)
      ·rcases step53 w (0) with y3|y3
       ·exact FQ.l15 _k10 11 h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos ez y1 y2 o1 y0 y6 y5 y3
       ·exact FQ.l15 _k10 12 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez y1 y2 o1 y6 y5 y3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
      ·rcases h.vCases with y3|⟨y3,o5,w9,m0,m1,w7⟩
       ·rcases step53 r (16) with y4|y4
        ·exact FQ.l15 _k10 13 h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 y6 y3 y4
        ·exact FQ.l17 _k22 30 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ay y1 y2 o1 y6 y9 y5 y3 y4
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact FQ.l15 _k10 14 h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 y6 y3 ve
      ·rcases step53 w (0) with y3|y3
       ·rcases h.vCases with y4|⟨y4,t0,m2,m3,m4,m5⟩
        ·exact FQ.l15 _k10 15 h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 y6 y3 y4
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y4
         exact _E (FQ.f2 _k1 2 ya y5 t0)
       ·exact FQ.l15 _k10 16 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez y1 y2 o1 y6 y3
     ·exact FQ.l16 _k15 1 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y6 y9 o6
     ·exact FQ.l16 _k15 2 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 y1 y2 o1 y6 y9 o6 o2
     ·exact FQ.l16 _k15 1 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y6 y9 o6
     ·exact FQ.l16 _k15 3 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 y1 y2 o1 y6 y9 o6 o2
     ·exact FQ.l16 _k15 4 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ez y1 y2 o1 y6 y9 o6 o2
    ·rcases h.fix with y8|⟨y8,y9,o6⟩
     ·exact _E (FQ.f1 _k0 1 o4 y8)
     ·rcases h.cash67 with y5|⟨y5,o3⟩
      ·exact _E (FQ.f1 _k0 1 o4 y5)
      ·rcases step53 T (10) with y3|y3
       ·exact FQ.l16 _k15 5 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk y1 y2 o1 y0 y6 t4 y9 o3 y3
       ·exact FQ.l15 _k10 17 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk y1 y2 o1 y0 y9 y3
  ·rcases splitGap53 h.q.hp (by decide) (7) with y0|y0
   ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y0)
   ·rcases h.uCases with y6|⟨y6,o4,t4,t3,w0⟩
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with y5|y5
      ·exact _E (FQ.f2 _k1 1 y6 y8 y5)
      ·rcases step53 w (0) with y3|y3
       ·exact FQ.l15 _k10 18 h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.pay.pos ez y1 y2 o1 y0 y6 y5 y3
       ·exact FQ.l15 _k10 19 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ez y1 y2 o1 y6 y5 y3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y5|y5
      ·rcases h.vCases with y3|⟨y3,o5,w9,m0,m1,w7⟩
       ·rcases step53 r (16) with y4|y4
        ·exact FQ.l15 _k10 20 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 y1 y2 o1 y0 y6 y3 y4
        ·exact FQ.l17 _k22 31 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ay y1 y2 o1 y6 y9 y5 y3 y4
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact FQ.l15 _k10 21 h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 y6 y3 ve
      ·rcases step53 w (0) with y3|y3
       ·rcases h.vCases with y4|⟨y4,t0,m2,m3,m4,m5⟩
        ·exact FQ.l15 _k10 22 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos h.pay.pole.1 y1 y2 o1 y0 y6 y3 y4
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y4
         exact _E (FQ.f2 _k1 2 ya y5 t0)
       ·exact FQ.l15 _k10 23 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ez y1 y2 o1 y6 y3
     ·exact FQ.l16 _k15 6 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 y1 y2 o1 y6 y9 o6
     ·exact FQ.l16 _k15 7 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 y1 y2 o1 y6 y9 o6 o2
     ·exact FQ.l16 _k15 6 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 y1 y2 o1 y6 y9 o6
     ·exact FQ.l16 _k15 8 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 y1 y2 o1 y6 y9 o6 o2
     ·exact FQ.l16 _k15 9 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ez y1 y2 o1 y6 y9 o6 o2
    ·rcases h.fix with y8|⟨y8,y9,o6⟩
     ·exact _E (FQ.f1 _k0 1 o4 y8)
     ·rcases h.cash67 with y5|⟨y5,o3⟩
      ·exact _E (FQ.f1 _k0 1 o4 y5)
      ·rcases step53 T (10) with y3|y3
       ·exact FQ.l16 _k15 10 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi uk y1 y2 o1 y0 y6 t4 y9 o3 y3
       ·exact FQ.l15 _k10 24 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos um uk y1 y2 o1 y0 y9 y3
  ·exact FQ.l15 _k10 25 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk ez kwz y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k15 11 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv uk cm hg ie y2 y0
   ·exact FQ.l17 _k23 0 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y1 y2 y0
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k15 12 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut cm hg y1 o1 y0
   ·exact FQ.l17 _k23 1 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y2 o1 y0
  ·exact FQ.l16 _k15 13 h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos um ut cm ef gr her y1 y2 o1
  ·exact FQ.l17 _k23 2 h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor ut uv av cm ie gr her hw y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 4 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk hL hX wax0 wax1 y0
    ·exact FQ.l17 _k23 3 x4 x1 x6 x2 u3 u4 u1 m9 um ut hg hk hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 5 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k23 4 x4 x1 x6 x2 u3 u4 u1 m9 um ut hg hk wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 6 x4 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k23 5 x4 x1 x6 x2 u3 u4 u1 m9 um ut hg hk wax0 wax1 wax2 wax3 y0
   ·rcases step53 w (0) with y0|y0
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·linarith only[x4,x6,u1,m9,m6,h.oddLimit,re,ue,yn,hk,g0x0,wax0,wax1,wax2,y0,y6]
     ·have vr:=hv y6
      exact FQ.l16 _k15 14 x4 x1 x6 u1 m9 m6 hk g0x0 wax0 wax1 wax2 y0 y6 w3 vr
    ·rcases h.uCases with y6|⟨y6,o4,t4,t3,w0⟩
     ·rcases step53 i (0) with y8|y8
      ·exact FQ.l16 _k15 15 x4 x1 x2 u3 u4 u1 m9 m6 hk g0x0 wax0 wax1 wax2 y0 y6 y8
      ·exact FQ.l16 _k15 16 x4 x1 x2 u3 u4 u1 m9 m6 re hk g0x0 wax0 wax1 wax2 y6 y8
     ·exact FQ.l16 _k15 17 x4 x1 x6 u1 m9 uv uk ur hk g0x0 wax0 wax1 wax2 y6 o4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.l18 _k27 7 x1 x6 x2 h.q.ha u3 u4 u1 m9 m6 av cm hk hL lmu xmu g0x0 y y0
   ·rcases nearDiv53 nuq with y6|⟨y6,o4⟩
    ·exact FQ.l17 _k23 6 x1 x6 x2 u3 u4 u1 m9 um ut cm hk lmu xmu g0x0 y y0 y6
    ·rcases h.bucket hg with y8|⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 3 g0x0 y8)
     ·exact FQ.l17 _k23 7 x1 x6 x2 u3 u4 u1 m9 m6 un ue hk xmu g0x0 y y6 o4 y9
     ·rcases step53 w (0) with y5|y5
      ·rcases h.vCases with y3|⟨y3,o5,w9,m0,m1,w7⟩
       ·exact FQ.l19 _k28 0 x6 u1 m9 m6 h.oddLimit re ue yn hk xmu y y6 o4 y8 y9 y5 y3
       ·have vr:=hv y3
        exact FQ.l17 _k23 8 x1 x6 u1 m9 m6 hk xmu y y6 o4 y8 y9 y5 y3 w7 vr
      ·rcases h.uCases with y3|⟨y3,o5,w9,m0,m1⟩
       ·rcases step53 i (0) with y4|y4
        ·exact FQ.l17 _k23 9 x1 x2 u3 u4 u1 m9 m6 hk xmu y y6 o4 y8 y9 y5 y3 y4
        ·exact FQ.l17 _k23 10 x1 x2 u3 u4 u1 m9 m6 re hk xmu y y6 o4 y8 y9 y3 y4
       ·exact FQ.l17 _k23 11 x1 x6 u1 m9 uv uk ur hk xmu y y6 o4 y8 y9 y3 o5
     ·exact FQ.l17 _k23 12 x1 x6 x2 u3 u4 u1 m9 m6 un ue cm hk xmu y y6 o4 y9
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
   ·exact _E (FQ.f8 _k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l17 _k23 13 h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k23 14 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1
   ·exact FQ.l17 _k23 15 h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases h.uCases with y0|⟨y0,o8,t2,o9,t7⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with y6|y6
     ·exact _E (FQ.f9 _k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 y6)
     ·exact FQ.l17 _k23 16 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 y0 y6
    ·exact FQ.l17 _k23 17 h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 o8 t2
   ·rcases h.mains60 high with ⟨y0,o8⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9,t7⟩|⟨y0,o8,t2,o9,t7⟩
    ·rcases h.cash67 with y6|⟨y6,o4⟩
     ·exact _E (FQ.f1 _k0 1 y0 y6)
     ·exact FQ.l17 _k23 18 h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.floor un av lm high.eq high.w2 g0x0 wax0 wax1 wax2 o4
    ·rcases splitGap53 h.q.hp (by decide) (20) with y6|y6
     ·exact _E (FQ.f6 _k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm y6)
     ·rcases h.vCases with y8|⟨y8,y9,o6,o2,w8,w6⟩
      ·rcases step53 a (0) with y5|y5
       ·rcases step53 k (53) with y3|y3
        ·rcases step53 r (42) with y4|y4
         ·exact _E (FQ.f5 _k4 0 h.q.ha hg high.eq o8 y6 y4)
         ·exact _E (FQ.f5 _k4 1 high.eq g0x0 wax0 y5 y3 y4)
        ·exact FQ.l17 _k23 19 h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o9 y8 y3
       ·rcases step53 p (158) with y3|y3
        ·exact FQ.l17 _k23 20 h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o8 o9 y3
        ·rcases step53 i (0) with y4|y4
         ·exact FQ.l17 _k23 21 h.q.hc h.q.hX h.q.hv.1 h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o8 t2 o9 y5 y4
         ·exact FQ.l17 _k23 22 h.q.hc h.q.hX h.q.he.2 h.cz ut g0x0 wax0 wax1 wax2 y0 o8 y6 y8 y5 y3 y4
      ·exact FQ.l17 _k23 23 h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 o9 y8 y9 w6
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·rcases step53 i (0) with y8|y8
      ·rcases step53 k (53) with y5|y5
       ·exact _E (FQ.f8 _k7 5 lm high.eq g0x0 wax0 o8 y6 y8 y5)
       ·exact FQ.l17 _k23 24 h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o9 y6 y5
      ·exact _E (FQ.f3 _k2 2 h.q.he.2 o8 y6 y8)
     ·exact _E (FQ.f6 _k5 1 h.q.he.2 h.q.hi high.w2 t2 y6 o4)
    ·exact FQ.l17 _k23 25 h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
    ·exact FQ.l17 _k23 26 h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l17 _k23 27 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact FQ.l17 _k23 28 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.pole.1 h.pay.floor av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k23 29 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k23 30 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k23 31 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x145tr9:Rules53 .a 64 ⟨28656829914,25235834608,-39999997000,8308083378,15830823148,-24138906126,30270926,0,7857908337,40000000120,547032887,1476703011,-14695770659,3888662032,878322637,486941752,648110337⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y1,y2,o1,t6⟩|⟨y1,y2,o1,t6,w4⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·exact FQ.l15 _k10 26 h.q.hc h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz y1 y2 o1 t6
  ·exact FQ.l15 _k10 27 h.q.hc h.q.hi h.q.hK h.bi h.pay.pos h.pay.pole.1 un ue ezr erz y1 y2 o1 t6 w4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact FQ.l16 _k15 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos ut erz az y1 y2 y0 y6
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact FQ.l16 _k15 19 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr y1 y2 y6 y9
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·exact FQ.l16 _k15 20 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y5
      ·exact FQ.l16 _k15 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut ezr erz y1 y2 y0 y5
      ·exact FQ.l16 _k15 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 o3
      ·exact FQ.l16 _k15 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ez ezr erz y1 y2 y0 o6 y5
      ·exact FQ.l16 _k15 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y5
      ·exact FQ.l16 _k15 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y5
     ·rcases h.zero66 with y5|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·rcases h.vCases with y3|⟨y3,o5,w9,m0,m1,w7⟩
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k15 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 y4 o0
         ·exact FQ.l16 _k15 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 t5
         ·exact FQ.l16 _k15 29 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o6 o2 y5 y3 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 0 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut erz y1 y2 y0 y5 y3 t0 o0
         ·exact FQ.l16 _k15 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 t5
         ·exact FQ.l16 _k15 29 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o6 o2 y5 y3 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
        ·exact FQ.l16 _k16 1 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut erz y1 y2 y0 o2 y5 y3 y4
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 2 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o2 y5 y3 y4 o0
         ·exact FQ.l16 _k15 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 t5
         ·exact FQ.l16 _k15 29 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o6 o2 y5 y3 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 3 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o2 y5 y3 y4 o0
         ·exact FQ.l16 _k15 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 t5
         ·exact FQ.l16 _k15 29 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut erz y1 y2 y0 o6 o2 y5 y3 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3 o0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact FQ.l16 _k16 4 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 y1 y2 o2 y5 y3 o5 w7 vr vw
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k16 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut ezr erz y1 y2 y0 y5 y3
       ·exact FQ.l16 _k16 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 y5 o5
       ·exact FQ.l16 _k16 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y3
       ·exact FQ.l16 _k16 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 ut ezr erz y1 y2 o2 y5 y3
       ·exact FQ.l16 _k16 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o6 y5 y3
     ·exact FQ.l16 _k16 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz ut ezr erz y1 y2 y0 o6 o2
     ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
      ·rcases h.neg hz with y3|⟨y3,o5⟩
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 11 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut erz hz.hw y1 y2 y0 y5 y4 o0
         ·exact FQ.l16 _k16 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k16 13 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 y5 t5
         ·exact FQ.l16 _k16 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 y5 o0
         ·exact FQ.l16 _k16 15 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 y5 o0
         ·exact FQ.l16 _k16 16 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 y5 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 17 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz y1 y2 y0 y5 t0 o0
         ·exact FQ.l16 _k16 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t5
         ·exact FQ.l16 _k16 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
        ·exact FQ.l16 _k16 19 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 y4
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 20 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz y1 y2 y0 o2 y5 y4 o0
         ·exact FQ.l16 _k16 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t5
         ·exact FQ.l16 _k16 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k16 21 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz y1 y2 y0 o2 y5 y4 o0
         ·exact FQ.l16 _k16 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t5
         ·exact FQ.l16 _k16 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 o0
         ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
         ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 o0
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k16 22 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit re ut y1 y2 y0 y5 y3 y4
        ·exact FQ.l16 _k16 23 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz h.limit re ut y1 y2 y0 y5 y3 t0
        ·exact FQ.l16 _k16 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz re ut y1 y2 y0 y5 y3 y4
        ·exact FQ.l16 _k16 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit re ut y1 y2 y0 y5 y3 y4
        ·exact FQ.l16 _k16 26 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ue y1 y2 y0 y5 y3 y4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.l16 _k16 27 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 y1 y2 y6 o2 y5 o3 t9 ve vr
     ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k16 11 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz re ut erz hz.hw y1 y2 y0 y5 y3 y4
        ·exact FQ.l16 _k16 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k16 29 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k16 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k16 31 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k17 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k16 17 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz y1 y2 y0 y5 o5 y4
        ·exact FQ.l16 _k16 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k17 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
       ·exact FQ.l16 _k17 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k17 3 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k16 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k17 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k17 4 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k16 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k15 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k17 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k15 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k15 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5 y4
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.l16 _k17 5 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 y1 y2 y6 o2 y5 o3 t9 ve vr
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k17 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor ue ezr erz y1 y2 o4
  ·exact FQ.l16 _k17 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av rb ezr erz y1 y2 o1
  ·exact FQ.l16 _k17 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av rb ezr erz y1 y2
  ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
   ·rcases h.fix with y6|⟨y6,o4,t4⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with y8|y8
     ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y8)
     ·rcases h.zeros60 with ⟨y5,o3⟩|⟨y5,o3⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
      ·exact _E (FQ.f1 _k0 0 y6 y5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
       ·rcases step53 r (16) with y4|y4
        ·exact FQ.l15 _k10 28 h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l17 _k24 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay y1 y2 o1 y0 y6 o3 y3 y4
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k10 29 h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l15 _k10 30 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez y1 y2 o1 y6 y4
      ·exact FQ.l16 _k17 9 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k17 10 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k17 9 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k17 11 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k17 12 h.q.hc h.q.hL h.q.he.2 h.b0 h.bi h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
    ·rcases h.cash67 with y8|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 1 y6 y8)
     ·rcases h.uCases with y5|⟨y5,o3,o7,t1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with y3|y3
       ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
        ·exact _E (FQ.f2 _k1 0 y6 y5 y4)
        ·exact FQ.l15 _k10 31 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos y1 y2 o1 y0 y5 y3 y4
      ·rcases splitGap53 h.q.hp (by decide) (7) with y3|y3
       ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y3)
       ·rcases step53 T (10) with y4|y4
        ·exact FQ.l16 _k17 13 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk y1 y2 o1 y0 y9 y5 o7 y3 y4
        ·exact FQ.l15 _k11 0 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y1 y2 o1 y0 y3 y4
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
    rcases h.neg hz with y6|⟨y6,o4⟩
    ·exact FQ.l15 _k11 1 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 o9 t8 ve y6
    ·rcases splitGap53 h.q.hp (by decide) (8) with y8|y8
     ·exact _E (FQ.f5 _k4 2 y1 y0 ve o4 y8)
     ·exact FQ.l15 _k11 2 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 t8 y6 y8
  ·exact FQ.l15 _k11 3 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz y1 y2 o1
  ·exact FQ.l15 _k11 4 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·rcases hf with y0|y0
   ·exact FQ.l17 _k24 1 h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg ie y2 y0
   ·exact FQ.l17 _k24 2 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie y1 y2 y0
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k17 14 h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie y1 o1 y0
   ·exact FQ.l17 _k24 3 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie y2 o1 y0
  ·exact FQ.l16 _k17 15 h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos ut uv cm hg ie gr her y1 y2 o1
  ·exact FQ.l17 _k24 4 h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x0:=h.q.he.1;have x4:=h.q.hc;have x6:=h.q.hi;have u1:=h.cz;have u2:=h.bi;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 8 x4 x0 x6 h.b0 u4 u1 m9 m6 un av hg ie hs hL hX wax0 wax1 y0
    ·exact FQ.l17 _k24 5 x4 x6 u2 u4 u1 m9 m6 ut uv hg ie hk hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 9 x4 x0 x6 h.b0 u4 u1 m9 m6 un av hg ie hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k24 6 x4 x6 u2 u4 u1 m9 m6 ut uv hg ie hk wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 10 x4 x0 x6 h.b0 u4 u1 m9 m6 un av hg ie hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k24 7 x4 x6 u2 u4 u1 m9 m6 ut uv hg ie hk wax0 wax1 wax2 wax3 y0
   ·exact FQ.l16 _k17 16 x4 x6 h.q.hr u2 u1 m9 m6 uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.l18 _k27 11 x0 x6 h.q.ha h.b0 u4 u1 m9 m6 av ur cm ie hs lmu xmu g0x0 y y0
   ·rcases nearDiv53 nuq with y6|⟨y6,o4⟩
    ·exact FQ.l17 _k24 8 x6 u2 u4 u1 m9 m6 ut uv cm ie hk lmu xmu g0x0 y y0 y6
    ·rcases h.bucket hg with y8|⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 3 g0x0 y8)
     ·exact FQ.l17 _k24 9 g0x0 y xmu x6 rv ie uk y9 ur o4 u1 y6 u2 m6 m9 hk h.q.hr
     ·exact FQ.l17 _k24 10 x6 h.q.hr u2 u1 m9 m6 uk ur ie hk rv xmu y y6 o4 y8 y9
     ·exact FQ.l17 _k24 11 x6 u2 u4 u1 m9 m6 un uk ue cm ie hk xmu y y6 o4 y9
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
   ·exact _E (FQ.f8 _k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l17 _k24 12 h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k24 13 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1
   ·exact FQ.l17 _k24 14 h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with y0|y0
    ·rcases step53 r (44) with y6|y6
     ·exact _E (FQ.f8 _k7 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 y6)
     ·rcases h.vCases with y8|⟨y8,y9,o6,o2,w8,w6⟩
      ·exact FQ.l17 _k24 15 h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 y0 y6 y8
      ·exact _E (FQ.f6 _k5 4 h.q.he.2 hg high.eq wax0 y0 y9 o2)
    ·rcases h.uCases with y6|⟨y6,o4,t4,t3,w0⟩
     ·exact FQ.l16 _k17 17 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 y0 y6
     ·rcases step53 r (46) with y8|y8
      ·exact _E (FQ.f9 _k8 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 y0 t4 y8)
      ·exact FQ.l16 _k17 18 h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos uv g0x0 wax0 wax1 wax2 y6 o4 y8
   ·rcases h.mains60 high with ⟨y0,o8⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9,t7⟩|⟨y0,o8,t2,o9,t7⟩
    ·rcases h.cash67 with y6|⟨y6,o4⟩
     ·exact _E (FQ.f1 _k0 1 y0 y6)
     ·exact FQ.l17 _k24 16 h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 o4
    ·rcases splitGap53 h.q.hp (by decide) (21) with y6|y6
     ·rcases step53 r (42) with y8|y8
      ·exact _E (FQ.f7 _k6 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq o8 y8)
      ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
       ·rcases step53 p (158) with y3|y3
        ·exact _E (FQ.f9 _k8 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 o8 o9 y6 y3)
        ·rcases step53 k (53) with y4|y4
         ·exact FQ.l17 _k24 17 h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 t2 y6 y8 y5 y3 y4
         ·exact FQ.l17 _k24 18 h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax1 wax2 y0 o9 y6 y8 y5 y4
       ·exact _E (FQ.f7 _k6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 y6 y5 o3)
     ·rcases h.vCases with y8|⟨y8,y9,o6,o2,w8,w6⟩
      ·rcases h.highCash64 high with ⟨y5,o3⟩|y5|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
       ·exact _E (FQ.f1 _k0 0 y0 y5)
       ·exact FQ.l17 _k24 19 h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o9 y6 y8 y5
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
        ·exact _E (FQ.f2 _k1 3 ay o3 y3)
        ·rcases step53 p (189) with y4|y4
         ·exact FQ.l17 _k24 20 h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 y0 o8 y6 y8 t1 y4
         ·exact FQ.l17 _k24 21 h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut g0x0 wax0 wax1 wax2 y0 o8 y6 y8 o3 y4
       ·exact FQ.l17 _k24 22 h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 o8 y6 y8 o7 t1
      ·exact FQ.l17 _k24 23 h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 o9 y6 y8 y9 w6
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·rcases step53 k (53) with y8|y8
      ·exact _E (FQ.f8 _k7 7 h.q.he.2 lm high.eq g0x0 wax0 o8 y6 y8)
      ·exact FQ.l17 _k24 24 h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 y0 t2 o9 y6 y8
     ·exact _E (FQ.f6 _k5 1 h.q.he.2 h.q.hi high.w2 t2 y6 o4)
    ·exact FQ.l17 _k24 25 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
    ·exact FQ.l17 _k24 25 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l17 _k24 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact FQ.l17 _k24 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k24 28 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k24 29 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k24 30 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

section
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofA6463x179:Rules53 .a 128 ⟨30000003000,30000003000,-29999997000,7310845539,16287322383,-23598151923,0,0,3527081509,30000005000,818171517,1465103235,-14404479650,2226559285,1157808507,1539098281,343730452⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y1,y2,o1,t6⟩|⟨y1,y2,o1,t6,w4⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·exact FQ.l15 _k11 5 h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz y1 y2 o1 t6
  ·exact FQ.l15 _k11 6 h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz y1 y2 o1 t6 w4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact _E (FQ.f8 _k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw y1 y6)
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact FQ.l16 _k17 19 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ez ezr y1 y2 y6 y9
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 y9 y5)
      ·exact FQ.l16 _k17 20 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o6 o2 y5
      ·rcases step53 r (21) with y3|y3
       ·rcases splitGap53 h.q.hp (by decide) (10) with y4|y4
        ·exact FQ.l16 _k17 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 y5 y4
        ·exact _E (FQ.f2 _k1 4 h.q.he.1 y3 y4)
       ·exact FQ.l16 _k17 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut ez erz y1 y2 y0 y5 y3
      ·exact FQ.l16 _k17 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ezr erz hz.hw y1 y2 y5 o3
      ·exact FQ.l16 _k17 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o6 y5
      ·exact FQ.l16 _k17 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5
      ·exact FQ.l16 _k17 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 0 y9 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·exact FQ.l16 _k17 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5 y3
       ·exact FQ.l16 _k17 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k17 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ezr erz hz.hw y1 y2 y3 o5
       ·exact FQ.l16 _k17 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k17 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k17 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·exact FQ.l16 _k18 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.pay.pole.1 un ezr hz.hw y1 y2 y5 o3 y3
       ·exact FQ.l16 _k18 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y3
       ·exact FQ.l16 _k18 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw y1 y2 o5
       ·exact FQ.l16 _k18 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw y1 y2 y5 y3
       ·exact FQ.l16 _k18 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw y1 y2 y3
       ·exact FQ.l16 _k17 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
      ·exact FQ.l16 _k18 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw y1 y2 o2 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·exact FQ.l16 _k18 6 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ezr erz y1 y2 y0 o2 y5 y3
       ·exact FQ.l16 _k17 28 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut ez erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k18 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw y1 y2 o5
       ·exact FQ.l16 _k18 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.pay.pole.1 un ezr erz hz.hw y1 y2 o2 y3
       ·exact FQ.l16 _k18 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw y1 y2 y3
       ·exact FQ.l16 _k17 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y3
      ·exact FQ.l16 _k18 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y5
     ·exact FQ.l16 _k18 9 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz ut ez ezr erz hz.hw y1 y2 y0 o6 o2
     ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k18 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k18 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k18 12 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut hz.hw y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k18 13 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k17 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k17 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k18 14 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw y1 y2 y0 y5 y3 o5 y4
        ·exact FQ.l16 _k18 15 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit ut erz hz.hw y1 y2 y0 y5 y3 y4
        ·exact FQ.l16 _k18 16 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k18 17 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k18 18 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
        ·exact FQ.l16 _k18 19 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
       ·exact FQ.l16 _k18 20 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k18 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k18 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 y3 y4
        ·exact FQ.l16 _k18 23 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 t0
        ·exact FQ.l16 _k18 17 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k18 18 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
        ·exact FQ.l16 _k18 19 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
       ·exact FQ.l16 _k18 24 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·exact FQ.l16 _k18 25 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 y1 y2 o2 y5 o3 t9 ve vr y3
       ·exact FQ.l16 _k18 26 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 y1 y2 o2 y5 o3 t9 ve vr o5
       ·exact FQ.l16 _k18 27 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 y1 y2 o2 y5 o3 t9 ve vr y3
       ·exact FQ.l16 _k18 28 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 y1 y2 o2 y5 o3 t9 ve vr y3
       ·exact FQ.l16 _k18 29 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 y1 y2 o2 y5 o3 t9 ve vr y3
     ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 0 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k18 30 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k18 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k19 0 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k19 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz y1 y2 y0 o2 y4
        ·exact FQ.l16 _k17 25 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k17 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k19 2 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut erz hz.hw y1 y2 y0 o2 y5 o5 y4
        ·exact FQ.l16 _k19 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 y3 y4
        ·exact FQ.l16 _k18 16 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz y1 y2 y0 y5 y4 t0
        ·exact FQ.l16 _k19 4 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k18 18 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
        ·exact FQ.l16 _k18 19 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
       ·exact FQ.l16 _k19 5 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 0 y9 y4)
        ·exact FQ.l16 _k19 6 h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k18 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit ut erz y1 y2 y0 y3 y4
        ·exact FQ.l16 _k18 23 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 t0
        ·exact FQ.l16 _k19 4 h.q.hc h.q.hL h.q.hX h.q.hr h.cz ut ez erz hz.hw y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k18 18 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
        ·exact FQ.l16 _k18 19 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y4
       ·exact FQ.l16 _k18 24 h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit ut ez erz hz.hw y1 y2 y0 y5 y3
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y5
       exact FQ.l16 _k19 7 h.q.hc h.q.hL h.q.hX h.b0 h.bi h.cz h.pay.pole.1 y1 y2 y6 o2 y5 o3 t9 ve vr
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k19 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz y1 y2 o4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact _E (FQ.f8 _k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw y1 y6)
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·exact FQ.l16 _k19 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha ut erz az y1 y2 o1 y0 y6
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k19 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz y1 y2 o1 o4
  ·exact FQ.l16 _k19 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor rb ezr erz y1 y2
  ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
   ·rcases h.fix with y6|⟨y6,o4,t4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with y8|y8
     ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y8)
     ·rcases h.zeros60 with ⟨y5,o3⟩|⟨y5,o3⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
      ·exact _E (FQ.f1 _k0 0 y6 y5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k11 7 h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l17 _k24 31 h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ay y1 y2 o1 y6 y8 o3 y3 y4
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k11 7 h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l15 _k11 8 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez y1 y2 o1 y6 y4
      ·exact FQ.l16 _k19 12 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez y1 y2 o1 y6 o3 o7
      ·exact FQ.l16 _k19 13 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k19 12 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.floor ut ez y1 y2 o1 y6 o3 o7
      ·exact FQ.l16 _k19 14 h.q.hc h.q.hL h.q.he.2 h.b0 h.so h.cz ut ez y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k19 15 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut ez y1 y2 o1 y6 o3 o7 t1
    ·rcases h.cash67 with y8|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 1 y6 y8)
     ·rcases h.uCases with y5|⟨y5,o3,o7,t1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
        ·exact _E (FQ.f2 _k1 0 y6 y5 y4)
        ·exact FQ.l15 _k11 9 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y1 y2 o1 y0 y5 y3 y4
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases step53 T (10) with y4|y4
        ·rcases step53 r (33) with o0|o0
         ·exact FQ.l16 _k19 16 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz uk y1 y2 o1 y0 y9 y5 o7 y4 o0
         ·exact FQ.l16 _k19 17 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk y1 y2 o1 y0 y9 y5 o7 o0
        ·rcases splitGap53 h.modT (by decide) (2) with o0|o0
         ·exact _E (FQ.f2 _k1 5 um y4 o0)
         ·exact FQ.l14 _k9 1 h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos um uk y2 o1 y0 y3 o0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
    rcases h.neg hz with y6|⟨y6,o4⟩
    ·exact FQ.l15 _k11 10 h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 o9 t8 ve y6
    ·exact FQ.l15 _k11 11 h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 t8 ve o4
  ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
   ·rcases h.fix with y6|⟨y6,o4,t4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with y8|y8
     ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y8)
     ·rcases h.zeros60 with ⟨y5,o3⟩|⟨y5,o3⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
      ·exact _E (FQ.f1 _k0 0 y6 y5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k11 12 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l17 _k25 0 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.pay.pos ut ay y1 y2 o1 y6 y8 o3 y3 y4
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k11 12 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l15 _k11 13 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos ut ez y1 y2 o1 y6 y4
      ·exact FQ.l16 _k19 18 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.floor ut ez y1 y2 o1 y6 o3 o7
      ·exact FQ.l16 _k19 19 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k19 18 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.floor ut ez y1 y2 o1 y6 o3 o7
      ·exact FQ.l16 _k19 20 h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so ut ez y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k19 21 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so ut ez y1 y2 o1 y6 o3 o7 t1
    ·rcases h.cash67 with y8|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 1 y6 y8)
     ·rcases h.uCases with y5|⟨y5,o3,o7,t1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
        ·exact _E (FQ.f2 _k1 0 y6 y5 y4)
        ·exact FQ.l15 _k11 14 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos y1 y2 o1 y0 y5 y3 y4
      ·rcases splitGap53 h.q.hp (by decide) (15) with y3|y3
       ·exact _E (FQ.f6 _k5 0 h.q.hv.1 ez kwz y1 y3)
       ·rcases step53 T (10) with y4|y4
        ·rcases step53 r (33) with o0|o0
         ·exact FQ.l16 _k19 22 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi uk y1 y2 o1 y0 y9 y5 o7 y4 o0
         ·exact FQ.l16 _k19 23 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos uk y1 y2 o1 y0 y9 y5 o7 o0
        ·rcases splitGap53 h.modT (by decide) (2) with o0|o0
         ·exact _E (FQ.f2 _k1 5 um y4 o0)
         ·exact FQ.l14 _k9 2 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.pay.pos um uk y2 o1 y0 y3 o0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
    rcases h.neg hz with y6|⟨y6,o4⟩
    ·exact FQ.l15 _k11 15 h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 y1 y2 o1 y0 o9 t8 ve y6
    ·exact FQ.l15 _k11 16 h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 t8 ve o4
  ·exact FQ.l15 _k11 17 h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k19 24 h.q.hL h.q.hX h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie y2 y0
   ·exact FQ.l17 _k25 1 h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y1 y2 y0
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k19 25 h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie y1 o1 y0
   ·exact FQ.l17 _k25 2 h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg y2 o1 y0
  ·exact FQ.l16 _k19 26 h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her y1 y2 o1
  ·exact FQ.l17 _k25 3 h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x0:=h.q.he.1;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have u1:=h.cz;have u3:=h.b0;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 12 x4 x0 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk hL hX wax0 wax1 y0
    ·exact FQ.l17 _k25 4 x4 x6 u3 u4 u1 m9 m6 ut uv hg ie hk hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 13 x4 x0 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k25 5 x4 x6 u3 u4 u1 m9 m6 ut uv hg ie hk wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 14 x4 x0 x6 x2 h.q.ha u3 u4 u1 m9 m6 av hg hk wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k25 6 x4 x6 u3 u4 u1 m9 m6 ut uv hg ie hk wax0 wax1 wax2 wax3 y0
   ·exact FQ.l16 _k19 27 x4 x0 x6 u3 u4 u1 m9 m6 un ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.l18 _k27 15 x0 x6 x2 h.q.ha u3 u4 u1 m9 m6 av cm hk hX lmu xmu g0x0 y y0
   ·rcases nearDiv53 nuq with y6|⟨y6,o4⟩
    ·exact FQ.l17 _k25 7 x6 u3 u4 u1 m9 m6 ut uv cm ie hk lmu xmu g0x0 y y0 y6
    ·rcases h.bucket hg with y8|⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 2 g0x0 y8)
     ·exact FQ.l17 _k25 8 x0 x6 u3 u4 u1 m9 m6 un ur hk rv xmu g0x0 y y6 o4 y9
     ·exact FQ.l17 _k25 9 x0 x6 u3 u4 u1 m9 m6 un ur hk rv xmu y y6 o4 y8 y9
     ·exact FQ.l17 _k25 10 x6 u3 u4 u1 m9 m6 ut ur cm ie hk rv xmu y y0 y6 y9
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
   ·exact _E (FQ.f8 _k7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l17 _k25 11 h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k25 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact FQ.l17 _k25 13 h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with y0|y0
    ·exact FQ.l17 _k25 14 h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 y0
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·rcases h.uCases with y8|⟨y8,y9,o6,o2,w8⟩
      ·rcases step53 a (0) with y5|y5
       ·exact FQ.l17 _k25 15 h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 y0 y6 y8 y5
       ·rcases step53 k (83) with y3|y3
        ·exact FQ.l16 _k19 28 h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 y0 y8 y3
        ·exact FQ.l17 _k25 16 h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 y6 y8 y5 y3
      ·exact FQ.l17 _k25 17 h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 y6 y9 o6
     ·exact FQ.l17 _k25 18 h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 y6 o4 w3
   ·rcases h.mains60 high with ⟨y0,o8⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9,t7⟩|⟨y0,o8,t2,o9,t7⟩
    ·rcases h.cash67 with y6|⟨y6,o4⟩
     ·exact _E (FQ.f1 _k0 1 y0 y6)
     ·exact FQ.l17 _k25 19 h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 o4
    ·rcases splitGap53 h.q.hp (by decide) (42) with y6|y6
     ·rcases step53 p (373) with y8|y8
      ·exact _E (FQ.f9 _k8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 o8 o9 y6 y8)
      ·exact FQ.l17 _k25 20 h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 y0 y6 y8
     ·exact FQ.l17 _k25 21 h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 y0 o8 t2 o9 y6
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·exact FQ.l17 _k25 22 h.q.hc h.q.hX h.q.he.2 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 y0 o8 o9 y6
     ·exact _E (FQ.f6 _k5 1 h.q.he.2 h.q.hi high.w2 t2 y6 o4)
    ·exact FQ.l17 _k25 23 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
    ·exact FQ.l17 _k25 23 h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l17 _k25 24 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact FQ.l17 _k25 25 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k25 26 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k25 27 h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k25 28 h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cost70A64x89q3:Rules53 .a 64 ⟨1197589063,1008973608,-1202757534,342029668,634894335,-976908003,2984285,0,278904382,714577672,23202853,59152591,-585074977,140218744,38806904,26435584,23369774⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨y1,y2,o1,t6⟩|⟨y1,y2,o1,t6,w4⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·exact FQ.l15 _k11 18 h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz y1 y2 o1 t6
  ·exact FQ.l15 _k11 19 h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz y1 y2 o1 t6 w4
  ·rcases h.fix with y0|⟨y0,o8,t2⟩
   ·rcases h.noGPay with y6|⟨y6,o4⟩|y6
    ·exact FQ.l16 _k19 29 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos ut ez erz az y1 y2 y0 y6
    ·exact _E (FQ.f1 _k0 0 y0 y6)
    ·rcases h.zeros60 with ⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩|⟨y8,y9,o6,o2⟩
     ·exact _E (FQ.f1 _k0 0 y0 y8)
     ·exact FQ.l16 _k19 30 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr y1 y2 y6 y9
     ·rcases h.zero67plus with y5|y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·exact FQ.l16 _k19 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz y1 y2 y0 o2 y5
      ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5
      ·exact FQ.l16 _k20 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o3
      ·exact FQ.l16 _k20 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o6 y5
      ·exact FQ.l16 _k20 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5
      ·exact FQ.l16 _k20 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y5
     ·rcases h.zero66 with y5|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k20 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 o2 y3 y4
        ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k20 6 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k20 7 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k20 8 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k20 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k20 10 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 o5 y4
        ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k20 6 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k20 7 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k20 8 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k20 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
       ·exact FQ.l16 _k20 11 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y3
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k20 12 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k20 6 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k20 7 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k20 8 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k20 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
       ·rcases h.zero67plus with y4|y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·exact FQ.l16 _k20 13 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y3 y4
        ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
        ·exact FQ.l16 _k20 6 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 t0
        ·exact FQ.l16 _k20 7 h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz ut ezr erz y1 y2 y0 o2 y5 y4
        ·exact FQ.l16 _k20 8 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y5 y4
        ·exact FQ.l16 _k20 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y4
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k20 14 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz y1 y2 y0 o6 y5 y3
       ·exact FQ.l16 _k20 15 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y5 o5
       ·exact FQ.l16 _k20 16 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y5 y3
       ·exact FQ.l16 _k20 17 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o2 y5 y3
       ·exact FQ.l16 _k20 18 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz y1 y2 o6 y5 y3
     ·exact FQ.l16 _k20 19 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz y1 y2 y0 o6 o2
     ·rcases h.neg hz with y5|⟨y5,o3⟩
      ·rcases h.vCases with y3|⟨y3,o5,w9,m0,m1,w7⟩
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t0⟩|y4|y4|y4
        ·exact _E (FQ.f1 _k0 0 y0 y4)
        ·exact _E (FQ.f3 _k2 1 y9 y4)
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k20 20 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut hz.hw y1 y2 y0 o2 y3 y4 o0
         ·exact FQ.l16 _k20 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 t5
         ·exact FQ.l16 _k20 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 o0
         ·exact FQ.l16 _k20 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k20 25 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut hz.hw y1 y2 y0 o2 y3 t0 o0
         ·exact FQ.l16 _k20 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 t5
         ·exact FQ.l16 _k20 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 o0
         ·exact FQ.l16 _k20 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
        ·exact FQ.l16 _k20 27 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 y4
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k20 28 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut hz.hw y1 y2 y0 o2 y3 y4 o0
         ·exact FQ.l16 _k20 21 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 t5
         ·exact FQ.l16 _k20 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 o0
         ·exact FQ.l16 _k20 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
        ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,t5⟩|o0|o0|o0
         ·exact _E (FQ.f1 _k0 0 y0 o0)
         ·exact _E (FQ.f3 _k2 1 y9 o0)
         ·exact FQ.l16 _k20 29 h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut hz.hw y1 y2 y0 o2 y3 y4 o0
         ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 22 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 t5
         ·exact FQ.l16 _k20 23 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz re ut ez erz y1 y2 y0 o2 o0
         ·exact FQ.l16 _k20 24 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
         ·exact FQ.l16 _k20 26 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit re ut ez erz y1 y2 y0 o0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
        exact FQ.l16 _k20 30 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 y1 y2 o2 y5 y3 o5 w7 ve vr
      ·rcases h.zero67 with y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k20 31 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr y1 y2 y5 y3
       ·exact FQ.l16 _k21 0 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr y1 y2 y5 o5
       ·exact FQ.l16 _k21 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.q.ha h.bi h.cz h.pay.pole.1 un ezr y1 y2 y5 y3
       ·exact FQ.l16 _k21 2 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr y1 y2 y5 y3
       ·exact FQ.l16 _k21 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr y1 y2 y5 y3
     ·rcases h.zero67 with y5|y5|y5|⟨y5,o3⟩|y5|y5|y5
      ·exact _E (FQ.f1 _k0 0 y0 y5)
      ·exact _E (FQ.f3 _k2 1 y9 y5)
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k21 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw y1 y2 o2 y5 y3
       ·exact FQ.l16 _k20 0 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz y1 y2 y0 y3
       ·exact FQ.l16 _k20 1 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 o5
       ·exact FQ.l16 _k21 5 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz y1 y2 y0 o2 y3
       ·exact FQ.l16 _k20 3 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k20 4 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k21 6 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw y1 y2 o2 o3 y3
       ·exact FQ.l16 _k21 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k21 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 o5
       ·exact FQ.l16 _k21 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz y1 y2 o2 y3
       ·exact FQ.l16 _k21 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
       ·exact FQ.l16 _k21 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
      ·exact FQ.l16 _k21 12 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz y1 y2 o2 y5
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k21 13 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw y1 y2 o2 y5 y3
       ·exact FQ.l16 _k21 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k21 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 o5
       ·exact FQ.l16 _k21 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz y1 y2 o2 y3
       ·exact FQ.l16 _k21 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
       ·exact FQ.l16 _k21 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
      ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o5⟩|y3|y3|y3
       ·exact _E (FQ.f1 _k0 0 y0 y3)
       ·exact _E (FQ.f3 _k2 1 y9 y3)
       ·exact FQ.l16 _k21 14 h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw y1 y2 o2 y5 y3
       ·exact FQ.l16 _k21 7 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz y1 y2 y0 y3
       ·exact FQ.l16 _k21 8 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 o5
       ·exact FQ.l16 _k21 9 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 un ez ezr erz y1 y2 o2 y3
       ·exact FQ.l16 _k21 10 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
       ·exact FQ.l16 _k21 11 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz y1 y2 y3
   ·rcases h.cash67 with y6|⟨y6,o4⟩
    ·exact _E (FQ.f1 _k0 1 y0 y6)
    ·exact FQ.l16 _k21 15 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor av ue ezr erz y1 y2 o4
  ·exact FQ.l16 _k21 16 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.floor av rb ez ezr erz y1 y2 o1
  ·exact FQ.l16 _k21 17 h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av rb ez ezr erz y1 y2
  ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
   ·rcases h.fix with y6|⟨y6,o4,t4⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with y8|y8
     ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y8)
     ·rcases h.zeros60 with ⟨y5,o3⟩|⟨y5,o3⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩|⟨y5,o3,o7,t1⟩
      ·exact _E (FQ.f1 _k0 0 y6 y5)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
       ·rcases step53 r (16) with y4|y4
        ·exact FQ.l15 _k11 20 h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l17 _k25 29 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay y1 y2 o1 y0 y6 o3 y3 y4
       ·rcases step53 w (0) with y4|y4
        ·exact FQ.l15 _k11 21 h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y1 y2 o1 y0 y6 y8 y4
        ·exact FQ.l15 _k11 22 h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez y1 y2 o1 y6 y4
      ·exact FQ.l16 _k21 18 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k21 19 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k21 18 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut y1 y2 o1 y0 y6 o3 o7
      ·exact FQ.l16 _k21 20 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
      ·exact FQ.l16 _k21 21 h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut y1 y2 o1 y0 y6 o3 o7 t1
    ·rcases h.cash67 with y8|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 1 y6 y8)
     ·rcases h.uCases with y5|⟨y5,o3,o7,t1,w1⟩
      ·rcases splitGap53 h.q.hp (by decide) (7) with y3|y3
       ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y3)
       ·rcases splitGap53 h.modT (by decide) (0) with y4|y4
        ·exact _E (FQ.f2 _k1 0 y6 y5 y4)
        ·exact FQ.l15 _k11 23 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos y1 y2 o1 y0 y5 y3 y4
      ·rcases splitGap53 h.q.hp (by decide) (7) with y3|y3
       ·exact _E (FQ.f6 _k5 2 h.q.hv.1 ez kwz y1 y3)
       ·rcases step53 T (10) with y4|y4
        ·exact FQ.l16 _k21 22 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk y1 y2 o1 y0 y9 y5 o7 y3 y4
        ·exact FQ.l15 _k11 24 h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y1 y2 o1 y0 y3 y4
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y0
    rcases h.neg hz with y6|⟨y6,o4⟩
    ·exact FQ.l15 _k11 25 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 y1 y2 o1 y0 o9 t8 ve y6
    ·exact FQ.l15 _k11 26 h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz y1 y2 o1 y0 t8 ve o4
  ·exact FQ.l15 _k11 27 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz y1 y2 o1
  ·exact FQ.l15 _k11 28 h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨y1,y2⟩|⟨y1,y2,o1⟩|⟨y1,y2,o1⟩|⟨y1,y2⟩
  ·rcases hf with y0|y0
   ·exact FQ.l17 _k25 30 h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un uv av uk cm hg y2 y0
   ·exact FQ.l17 _k25 31 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg y1 y2 y0
  ·rcases hf with y0|y0
   ·exact FQ.l16 _k21 23 h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg y1 o1 y0
   ·exact FQ.l17 _k26 0 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg y2 o1 y0
  ·exact FQ.l16 _k21 24 h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm ie gr her y1 y2 o1
  ·exact FQ.l17 _k26 1 h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw y1 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pole.1;have m9:=h.pay.pos;have x1:=h.q.he.2;have x2:=h.q.hv.1;have x4:=h.q.hc;have x6:=h.q.hi;have u1:=h.cz;have u2:=h.bi;have u4:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 16 x4 x1 x6 x2 h.q.ha u2 u4 u1 m9 m6 av hg hs hL hX wax0 wax1 y0
    ·exact FQ.l17 _k26 2 x4 x1 x6 u2 u4 u1 m9 m6 un uv hg hk hL hX wax0 wax1 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 17 x4 x1 x6 x2 h.q.ha u2 u4 u1 m9 m6 av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k26 3 x4 x1 x6 u2 u4 u1 m9 m6 un uv hg hk wax0 wax1 wax2 wax3 y0
   ·rcases nu with y0|y0
    ·exact FQ.l18 _k27 18 x4 x1 x6 x2 h.q.ha u2 u4 u1 m9 m6 av hg hs wax0 wax1 wax2 wax3 y0
    ·exact FQ.l17 _k26 4 x4 x1 x6 u2 u4 u1 m9 m6 un uv hg hk wax0 wax1 wax2 wax3 y0
   ·rcases h.vCases with y0|⟨y0,o8,t2,o9,t7,t8⟩
    ·exact FQ.l16 _k21 25 x4 x6 h.q.hr u2 u1 m9 m6 uk ur ue hk g0x0 wax0 wax1 wax2 y0
    ·have vr:=hv y0
     exact FQ.l16 _k21 26 x4 x1 x6 u2 u4 u1 m9 m6 hk g0x0 wax0 wax1 wax2 y0 t8 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with y0|y0
   ·exact FQ.l18 _k27 19 x1 x6 x2 h.q.ha u2 u4 u1 m9 m6 av ue cm hs lmu xmu g0x0 y y0
   ·rcases nearDiv53 nuq with y6|⟨y6,o4⟩
    ·exact FQ.l17 _k26 5 x1 x6 u2 u4 u1 m9 m6 un uv cm hk lmu xmu g0x0 y y0 y6
    ·rcases h.bucket hg with y8|⟨y8,y9⟩|⟨y8,y9⟩|⟨y8,y9⟩
     ·exact _E (FQ.f1 _k0 3 g0x0 y8)
     ·exact FQ.l17 _k26 6 x6 u2 u4 u1 m9 ut uv ur ue hk rv xmu g0x0 y y6 o4 y9
     ·rcases h.vCases with y5|⟨y5,o3,o7,t1,w1,t9⟩
      ·exact FQ.l17 _k26 7 x6 h.q.hr u2 u1 m9 m6 uk ur ue hk xmu y y6 o4 y8 y9 y5
      ·have vr:=hv y5
       exact FQ.l17 _k26 8 x1 x6 u2 u4 u1 m9 m6 hk xmu y y6 o4 y8 y9 y5 t9 vr
     ·exact FQ.l17 _k26 9 x6 u2 u4 u1 m9 ut uv ur ue cm hk rv xmu y y6 o4 y9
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
   ·exact _E (FQ.f8 _k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact _E (FQ.f8 _k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact FQ.l17 _k26 10 h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact FQ.l17 _k26 11 h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact FQ.l17 _k26 12 h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.l17 _k26 13 h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨y0,o8⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9⟩|⟨y0,o8,t2,o9,t7⟩|⟨y0,o8,t2,o9,t7⟩
    ·rcases h.cash67 with y6|⟨y6,o4⟩
     ·exact _E (FQ.f1 _k0 1 y0 y6)
     ·exact FQ.l17 _k26 14 h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 o4
    ·rcases splitGap53 h.q.hp (by decide) (20) with y6|y6
     ·exact _E (FQ.f6 _k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm y6)
     ·rcases h.vCases with y8|⟨y8,y9,o6,o2,w8,w6⟩
      ·rcases step53 r (42) with y5|y5
       ·exact _E (FQ.f5 _k4 0 h.q.ha hg high.eq o8 y6 y5)
       ·exact FQ.l17 _k26 15 h.q.hc h.q.hX h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 y0 o8 t2 o9 y8 y5
      ·exact FQ.l17 _k26 16 h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 o9 y8 y9 w6
    ·rcases h.vCases with y6|⟨y6,o4,t4,t3,w0,w3⟩
     ·rcases step53 b (0) with y8|y8
      ·exact FQ.l17 _k26 17 h.q.hc h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9 y6 y8
      ·exact _E (FQ.f4 _k3 0 h.q.he.2 h.bi o8 y6 y8)
     ·exact _E (FQ.f6 _k5 1 h.q.he.2 h.q.hi high.w2 t2 y6 o4)
    ·exact FQ.l17 _k26 18 h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
    ·exact FQ.l17 _k26 18 h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 y0 o8 o9
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.l17 _k26 19 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact FQ.l17 _k26 20 h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k26 21 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k26 22 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.l17 _k26 23 h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

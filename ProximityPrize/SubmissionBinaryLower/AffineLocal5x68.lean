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
namespace _FC9_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gm:=E (a (s v3 v4) v7) z0
def F:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def da:=L (a v6 v5) (a v4 v0)
def dL:=L z0 (a (a v3 v7) v0)
def g:=L z0 v0
def i:=L z0 v10
def f:=L z0 v11
def d:=L z0 v12
def U:=L z0 v13
def dd:=L z0 v14
def V:=L z0 v5
def b:=L z0 v8
def j:=L z0 v9
def bz:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1833653422 (s v0 v1)) (m 1833653422 v1)) (m (-1722762757) v2)) (m 437384641 v3)) (m 985830724 (s v4 v5))) (m (-1423199365) v6)) (m (-315404317) (s v7 v5))) (m 58134158 v8)) (m 25892654 v9)) (m 33750900 v10)) (m 100 v11)) (m 53073984 v12)) (m 17371865 v13)) (m 27150301 v14)) z0
def bM:=L (k 32) v11
def e3:=L (m 0 (k 32)) v14
def hZ:=L (k 2) v0
def e4:=L v0 z0
def O:=E (m 4 (a (s v3 v4) v7)) (k 32)
def dZ:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def bd:=L (a v2 (m 3 v5)) v15
def K:=L (k (-32)) v12
def e:=L z0 v2
def o:=L z0 v4
def bm:=L (m (-3) (k 32)) v14
def b5:=L (m (-4) (k 32)) v13
def bJ:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bQ:=L v7 (a v4 v0)
def M:=L (a (a v6 v0) v2) z1
def t:=L (a v0 v2) z1
def h:=L (m 2 v5) v10
def q:=L v10 z0
def bp:=L v15 (a (a (m 2 v4) v0) z1)
def gG:=L v3 (s v15 (m 2 v7))
def l:=L z0 v6
def hh:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def e1:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def e2:=L (a v4 (m 2 v7)) (m 2 v15)
def hk:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bK:=L v6 v4
def wk:=L (a (s v2 (m 2 v1)) z1) v0
def wp:=L v0 (s v2 (m 2 v1))
def f4:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def f5:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def ek:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def dx:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eM:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def eN:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def x1:=E (m 4 (a (s v2 v3) v5)) (k 32)
def gP:=E v1 z1
def xe:=L (a (a (s (m 8 v2) (m 4 v5)) v6) v4) (s (a (k 34) (m 31 v0)) z1)
def dM:=L (a v0 v1) z1
def xs:=L (a v3 (m 2 v5)) (m 2 v6)
def xv:=L (k 2) v3
def D:=L v5 z0
def f6:=L v15 (m 2 v4)
def dn:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bN:=L z0 v15
def qv:=L (s v10 (m 2 v5)) (m 4 (k 16))
def xT:=L (m 4 (a (k 16) z1)) (s v1 (m 2 v0))
def y0:=L v1 (k 65)
def bU:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def yb:=L (a (k 65) z1) v10
def gV:=L (s (m 2 v7) (m 2 v0)) v15
def yl:=L (m 4 (a (k 16) z1)) (s v10 (m 2 v5))
def fb:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def x:=L v6 z1
def dg:=L v6 z0
def jG:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def e7:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 32))
def eB:=L (m (-6) (k 32)) v14
def en:=L (m (-8) (k 32)) v13
def dV:=L (m 2 v5) (a v4 v0)
def hD:=L (m (-12) (k 32)) v13
def g9:=L (m 3 (k 32)) (m 4 (a (s v3 v4) v7))
def hE:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def BB:=L (m (-2) (k 32)) v14
def fC:=L (m 2 v2) (a v3 v0)
def gW:=L (m 3 (m 4 (a (s v3 v4) v7))) v13
def jQ:=L (m 4 (a (s v3 v4) v7)) (k (-32))
def d8:=L v5 (a v3 v0)
def D1:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def Da:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 32))
def d5:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def gb:=L (a (m (-12) (k 32)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def rn:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def z:=L (a v0 v2) v6
def b3:=L (a v2 (m 3 v5)) v16
def W:=L (a v2 v5) z1
def b0:=L (k (-32)) v13
def jY:=L (n v0) v3
def ed:=L (s (m 2 v11) v0) v4
def d6:=L (s v11 (k 32)) v8
def b4:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1833653422 (s v0 v1)) (m 1833653422 v1)) (m (-1722762757) v2)) (m 437384641 v3)) (m 985830724 (s v4 v5))) (m (-1423199365) v6)) (m (-315404317) (s v7 v5))) (m 58134158 v8)) (m 1519145907 v6)) (m 25892654 v9)) (m 33750900 v10)) (m (-531538527) v11)) (m 100 v12)) (m 53073984 v13)) (m 17371865 v14)) (m 27150301 v15)) z0
def y:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def rx:=L z0 (m 4 (a (s v3 v4) v7))
def A:=L z0 v1
def db:=L (m (-6) (k 32)) v15
def fJ:=L (a (m 2 v11) v16) (a v7 v4)
def bR:=L z0 v16
def gn:=L (m 4 (a (s v3 v4) v7)) z0
def de:=L (m (-12) (k 32)) v14
def rD:=E v0 (k 32)
def rE:=L (m 2 (k 32)) v0
def dF:=E v8 v11
def eE:=L (m 2 (k 32)) v11
def eS:=E v11 (m 3 (k 32))
def d1:=L (m 2 v11) (m 3 v8)
def l5:=L (m 4 (k 32)) v11
def h0:=L (m 4 (k 32)) v8
def fK:=L (a (k 32) v6) v4
def l6:=L (m 2 (k 32)) (m 4 (a (s v3 v4) v7))
def h1:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 32))) v14
def dr:=L v11 v4
def hX:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def er:=L v7 v4
def dv:=L (m (-4) (k 32)) v14
def l7:=L (m 5 (k 32)) (m 4 (a (s v3 v4) v7))
def dw:=L (m 7 (k 32)) (m 4 (a (s v3 v4) v7))
def h2:=L (m (-4) (k 32)) v15
def h3:=L (m (-5) (k 32)) v14
def bS:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dP:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def rF:=L v17 (k 32)
def e8:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def l8:=L v16 (k 32)
def eT:=L (m 0 (k 32)) v15
def eU:=L (m 2 (k 32)) v13
def h4:=L (m 2 (k 32)) v14
def rG:=L v17 (m 2 (k 32))
def l9:=L v16 (m 2 (k 32))
def ff:=L (m 9 (k 32)) v14
def rH:=L v17 (m 3 (k 32))
def la:=L v16 (m 3 (k 32))
def bk:=E v11 (k 32)
def e9:=L (m 2 v2) v4
def lb:=L (m 6 (k 32)) v15
def h5:=L (s v17 (k 32)) v13
def lc:=L (m 4 (k 32)) v13
def rJ:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bX:=E v3 (s v4 v7)
def ld:=L (a (m (-2) (k 32)) (m 2 v17)) v15
def lf:=L (a (m (-3) (k 32)) (m 3 v18)) v14
def rK:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v18
def lg:=L (s (m 4 v11) (m 2 (a v4 v0))) v18
def rL:=L (a (m (-2) (k 32)) (m 2 v18)) v15
def lh:=L (a (m (-3) (k 32)) (m 3 v17)) v14
def rM:=L (a (m (-2) (k 32)) (m 2 v16)) v15
def rN:=L (s (m 4 v11) (m 2 (a v4 v0))) v17
def lj:=L (s v16 (k 32)) v13
def rP:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 32))
def dX:=E v5 (s (a (m 2 v6) v7) v4)
def dQ:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def eV:=L (a v4 z1) v5
def B:=L z0 v7
def hY:=L (k 32) v6
def rQ:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 32))
def J:=E v7 (s (a (m 2 v11) v16) v4)
def fg:=L (a v4 z1) v7
def dj:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def lk:=L (m (-9) (k 32)) v14
def rR:=E (m 4 (a (s v3 v4) v5)) (m 3 (k 32))
def rS:=L v4 (k 28)
def gp:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 32))
def ll:=L (a (k 28) z1) v4
def lm:=L (s v4 v6) (m 2 (k 14))
def ln:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 32))
def eF:=E v6 (s (a (m 2 v7) v8) v4)
def dR:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def h6:=L (k 3) v8
def gq:=L (k 32) v7
def rT:=L (s v4 v5) (m 2 (k 14))
def bt:=L v5 z1
def lp:=L (m 2 (a (k 14) z1)) (s v4 v6)
def j0:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 32))
def ea:=L (m (-2) (k 32)) v15
def j1:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 32))
def rU:=L (s v4 v5) (m 2 (k 10))
def h7:=L (a v0 v2) v5
def rV:=L (m 2 (a (k 10) z1)) (s v4 v5)
def rW:=L v4 (k 22)
def es:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 32))
def lq:=L (a (k 22) z1) v4
def gr:=L (s v4 v6) (m 2 (k 11))
def w:=L v2 z0
def gs:=L (m 2 (a (k 11) z1)) (s v4 v6)
def dY:=L (k 2) v10
def eW:=L (k 3) v16
def eX:=E v16 z1
def dk:=E v2 z1
def dS:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 32))
def bH:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def dG:=L (m (-3) (k 32)) v15
def d9:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gu:=L (s v4 v6) (m 2 (k 10))
def rX:=E (m 4 (a (s v1 v2) v5)) (m 6 (k 32))
def rY:=E v5 (s (a (m 2 v8) v9) v2)
def rZ:=E v8 (k 32)
def lr:=L z0 v3
def t0:=L (m 2 (a (k 10) z1)) (s v2 v4)
def t1:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v9) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v6
def t2:=L (s v7 (m 2 v3)) (m 4 (k 10))
def t3:=L v6 (k 18)
def t4:=L v9 z1
def t5:=L (a z1 z1) v0
def j2:=L (s v0 v1) (m 2 z0)
def ls:=L v0 (a z1 (s v0 v1))
def t6:=E (m 4 (a (s v2 v3) v6)) (m 6 (k 32))
def lu:=E v6 (s (a (m 2 v9) v10) v3)
def t7:=E v9 (k 32)
def lv:=G (m 2 (s (m 3 v3) (m 2 v9))) (a (m 3 (s v10 v0)) v5)
def j3:=L (a v0 v1) v5
def lw:=L (m 5 v6) (a (a (s (a (m 4 v9) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def lx:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v10) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v7
def t8:=L (s v8 (m 2 v4)) (m 4 (k 10))
def t9:=L v2 (k 26)
def ta:=L v7 (k 18)
def gv:=L (a (k 26) z1) v3
def j4:=L (s v10 (m 2 v5)) (m 4 (k 10))
def tb:=L v9 (k 18)
def dA:=L (m 2 (a (k 10) z1)) (s v4 v6)
def dH:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def j5:=L v3 (k 26)
def tc:=L (s v10 (m 2 v5)) (m 4 (k 11))
def td:=L (m 4 (a (k 11) z1)) (s v1 (m 2 v0))
def te:=L v1 (k 46)
def tf:=L (a (k 46) z1) v1
def tg:=L (s v1 (m 2 v0)) (m 4 (k 11))
def th:=L (m 4 (a (k 11) z1)) (s v10 (m 2 v5))
def tj:=L v10 (k 49)
def ly:=L (a (k 49) z1) v10
def tk:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 32))
def tl:=E v5 (s (a (m 2 v7) v8) v3)
def tm:=E v7 (k 32)
def tn:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def tp:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def tq:=L (s v3 v4) (m 2 (k 10))
def j6:=L v4 z1
def tr:=L v6 (k 53)
def ts:=L (a (k 53) z1) v9
def bA:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fh:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def eg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def eb:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def tt:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def lz:=L (k 32) v4
def tu:=L (s v2 v3) (m 2 (k 10))
def d2:=L v1 z0
def eh:=L v3 z1
def fL:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def fj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def eG:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def eH:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def h8:=E v5 z1
def tv:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def j7:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def fM:=L (a v0 v1) v3
def tw:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def ds:=L (m (-8) (k 32)) v14
def eY:=L (m 8 (k 32)) (m 4 (a (s v3 v4) v7))
def eZ:=E v11 (m 2 (k 32))
def tx:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 32))
def ty:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 32))
def gw:=L (m 11 (k 32)) (m 4 (a (s v3 v4) v7))
def lA:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 32))
def tz:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 32))
def lB:=L (m 17 (k 32)) (m 4 (a (s v3 v4) v7))
def c:=L v1 v0
def bB:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1731521856 (s v0 v1)) (m 1176525461 v1)) (m (-1704341222) v2)) (m 360745012 v3)) (m 989038132 (s v4 v5))) (m 1349767145 v6)) (m (-368606339) (s v7 v5))) (m 141251002 v8)) (m 27476527 v9)) (m 40484075 v10)) (m 100 v11)) (m 38357282 v12)) (m 34910785 v13)) z0
def fk:=L (a (a (s (m 8 v3) (m 4 v7)) v14) v6) (s (a (k 34) (m 31 v0)) z1)
def fl:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def b9:=L v14 (a (a (m 2 v4) v0) z1)
def gx:=L v3 (s v14 (m 2 v7))
def f0:=L (a v4 (m 2 v7)) (m 2 v14)
def h9:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def dc:=L v14 z1
def j8:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fm:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def fN:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def et:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def fP:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gy:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def fp:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def ha:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def dJ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gz:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def dB:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def fQ:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v14) v6) v9
def gA:=L (a v2 (m 3 v5)) v14
def eJ:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def gB:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def gC:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def lC:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gD:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gE:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def j9:=E v14 z1
def hb:=L (k 2) v4
def gF:=L v7 z0
def hc:=L (s (m 2 v7) (m 2 v0)) v14
def fR:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def tA:=L (m 3 (k 32)) (m 4 (a (s v3 v4) v6))
def fS:=L (s (m 2 v6) (m 2 v0)) v7
def fT:=L v6 (a v4 v0)
def bn:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1731521856 (s v0 v1)) (m 1176525461 v1)) (m (-1704341222) v2)) (m 360745012 v3)) (m 989038132 (s v4 v5))) (m 1349767145 v6)) (m (-368606339) (s v7 v5))) (m 141251002 v8)) (m 5000 v6)) (m 27476527 v9)) (m 40484075 v10)) (m (-467620194) v11)) (m 100 v12)) (m 38357282 v13)) (m 34910785 v14)) z0
def hd:=L (a (m 2 v11) v15) (a v7 v4)
def tB:=L (s v4 v6) (m 2 (k 17))
def tC:=L (m 2 (a (k 17) z1)) (s v4 v6)
def tD:=L (m 2 (k 32)) (m 4 (a (s v0 v1) v2))
def tE:=L (m 4 (a (s v0 v1) v2)) (k 32)
def f1:=L (m 4 (s (s (a v15 (m 2 v11)) v7) v4)) v16
def f2:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def tF:=L v15 (k 32)
def tG:=L v15 (m 2 (k 32))
def tH:=L v15 (m 3 (k 32))
def tJ:=L (a (m (-3) (k 32)) (m 3 v16)) v14
def tK:=L (a (m (-3) (k 32)) (m 3 v15)) v14
def tL:=L (s v15 (k 32)) v13
def b1:=E v7 (s (a (m 2 v11) v15) v4)
def e0:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def tM:=L (m 2 (a (k 14) z1)) (s v4 v5)
def tN:=L v4 (k 30)
def tP:=L (a (k 30) z1) v4
def ej:=L z1 v5
def tQ:=L v4 (k 25)
def tR:=L (a (k 25) z1) v4
def tS:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 32))
def lD:=E v3 (s (a (m 2 v4) v5) v1)
def lE:=L (k 4) (s (m 2 v0) v3)
def tT:=L (s v1 v2) (m 2 (k 11))
def he:=L v2 z1
def tU:=L v7 (k 42)
def ja:=L v3 (k 21)
def lF:=L (a (k 21) z1) v3
def tV:=L (a (k 42) z1) v7
def hf:=L (a z0 z1) v6
def eu:=L (k 3) v15
def tW:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 32))
def lG:=E v2 (s (a (m 2 v3) v4) v1)
def tX:=L (a (k 21) z1) v0
def lH:=L (k 3) v4
def tY:=L (k 32) v3
def tZ:=L v1 (k 24)
def w0:=L (a (k 24) z1) v4
def d3:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v15 v0)) v6)
def lJ:=L (s v10 (m 2 v5)) (m 4 (k 26))
def lK:=L v3 (k 34)
def jb:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 32))
def jc:=L (a (k 34) z1) v3
def w1:=L (s v10 (m 2 v5)) (m 4 (k 27))
def w2:=L (m 4 (a (k 27) z1)) (s v1 (m 2 v0))
def w3:=L v1 (k 110)
def w4:=L (a (k 110) z1) v1
def w5:=L (s v1 (m 2 v0)) (m 4 (k 27))
def w6:=L (m 4 (a (k 27) z1)) (s v10 (m 2 v5))
def eK:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v15))) (m 2 v9)
def gH:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def w7:=L v9 (k 239)
def w8:=L (a (k 239) z1) v9
def hg:=E v15 z1
def hj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def fU:=L (s (a (a (s (m 2 v4) v7) z1) v6) v15) z0
def fV:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def bx:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1726137347 (s v0 v1)) (m 1178321251 v1)) (m (-1706040105) v2)) (m 308905305 v3)) (m 1042275835 (s v4 v5))) (m (-1351165141) v6)) (m (-411672558) (s v7 v5))) (m 124931685 v8)) (m 27501945 v9)) (m 40816631 v10)) (m 100 v11)) (m 894040 v12)) (m 52558944 v13)) (m 25639517 v14)) z0
def w9:=E (m 4 (a (s v3 v4) v6)) (k 256)
def bG:=E (m 4 (a (s v3 v4) v7)) (k 256)
def b6:=L (k (-256)) v12
def N:=L (m (-2) (k 256)) v13
def bF:=L (m (-4) (k 256)) v14
def bT:=L v15 z1
def fW:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fq:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dT:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def ev:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def f3:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def fX:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gJ:=E v6 z0
def wa:=E (m 4 (a (s v3 v4) v6)) (m 2 (k 256))
def jd:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 256))
def lL:=L (m (-8) (k 256)) v14
def wb:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v6))
def wc:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 18 v10)) (m 10 v5)) v9
def lM:=L (m (-12) (k 256)) v14
def lN:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v7))
def wd:=L (m 3 (m 4 (a (s v3 v4) v7))) v14
def we:=L (m 4 (a (s v3 v4) v7)) (k (-256))
def lP:=L (a (m (-12) (k 256)) (m 3 (m 4 (a (s v3 v4) v7)))) v15
def bu:=L (k (-256)) v13
def dK:=L (k 256) v11
def bv:=L (m (-2) (k 256)) v14
def eL:=L (s v11 (k 256)) v8
def b2:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1726137347 (s v0 v1)) (m 1178321251 v1)) (m (-1706040105) v2)) (m 308905305 v3)) (m 1042275835 (s v4 v5))) (m (-1351165141) v6)) (m (-411672558) (s v7 v5))) (m 124931685 v8)) (m 5000 v6)) (m 27501945 v9)) (m 40816631 v10)) (m (-392002642) v11)) (m 100 v12)) (m 894040 v13)) (m 52558944 v14)) (m 25639517 v15)) z0
def fY:=L (a (k 256) v6) v4
def fr:=L (m (-12) (k 256)) v15
def wf:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v7))
def wg:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 256))) v15
def wh:=L (m (-4) (k 256)) v15
def wj:=L (m 5 (k 256)) (m 4 (a (s v3 v4) v7))
def ec:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v7))
def dC:=L (k (-256)) v14
def lQ:=L (m (-5) (k 256)) v15
def lR:=L v17 (k 256)
def lS:=L v16 (k 256)
def hl:=L (m 2 (k 256)) v13
def lT:=L (m 2 (k 256)) v15
def lU:=L v17 (m 2 (k 256))
def lV:=L v16 (m 2 (k 256))
def lW:=L (k 256) v14
def fs:=L (m 9 (k 256)) v15
def lX:=L v17 (m 3 (k 256))
def lY:=L v16 (m 3 (k 256))
def bV:=E v11 (k 256)
def fZ:=L (m 3 (k 256)) v14
def gK:=L (m 4 (k 256)) v13
def lZ:=L (a z0 z1) v4
def wl:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v4)
def wm:=L v3 z0
def wn:=L (a z0 z1) v3
def gL:=L (a z0 z1) v7
def g0:=L (a z0 z1) v0
def q0:=L v1 z1
def je:=L (m 2 (a z0 z1)) (s v4 v6)
def wq:=L (a (m (-3) (k 256)) (m 3 v17)) v15
def q1:=L (m 2 (k 256)) v11
def wr:=L (s v17 (k 256)) v13
def ws:=L (s v17 (m 2 (k 256))) v14
def wt:=L (a (m (-3) (k 256)) (m 3 v16)) v15
def wu:=L (s v16 (k 256)) v13
def wv:=L (s v16 (m 2 (k 256))) v14
def ww:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 256))
def hm:=L (k 256) v6
def wx:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def wy:=L (m (-9) (k 256)) v15
def q2:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 256))
def q3:=L (k 256) v7
def wz:=L (s v4 v5) (m 2 (k 114))
def wA:=L (m 2 (a (k 114) z1)) (s v4 v5)
def wB:=L v4 (k 230)
def jf:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 256))
def wC:=L (a (k 230) z1) v4
def jg:=L (m (-6) (k 256)) v15
def wD:=E (m 4 (a (s v0 v1) v3)) (m 3 (k 256))
def ft:=L (k 256) v4
def wE:=L (s v1 v2) (m 2 (k 115))
def wF:=L (m 2 (a (k 115) z1)) (s v4 v6)
def q4:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 256))
def dl:=L (m (-3) (k 256)) v15
def jh:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 256))
def q5:=L v4 (k 179)
def wG:=L v4 (k 178)
def fu:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 256))
def wH:=L (a (k 178) z1) v4
def fv:=L (m 0 (k 256)) v15
def wJ:=L v7 (k 333)
def wK:=L (a (k 333) z1) v5
def q6:=L (a (k 179) z1) v4
def gM:=L v16 z1
def gN:=L (k 2) v16
def q7:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def wL:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 256))
def wM:=E v4 z1
def wN:=L (k 256) v3
def wP:=L (k 4) (s (m 2 v0) v2)
def wQ:=L v1 (k 180)
def wR:=L (a (k 180) z1) v4
def wS:=L (s v2 v3) (m 2 (k 84))
def wT:=E v4 (s (a (m 2 v6) v7) v2)
def hn:=E v6 (k 256)
def wU:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v7 v0)) v3)
def wV:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v7) v3) v5
def wW:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def wX:=L (m 7 (k 256)) (m 4 (a (s v1 v2) v4))
def q8:=L v5 (k 798)
def dt:=L (m (-8) (k 256)) v15
def ew:=L (m 2 (a (k 84) z1)) (s v4 v6)
def hp:=L (s v10 (m 2 v5)) (m 4 (k 216))
def bY:=E v10 (k 256)
def q9:=E v7 (s (a (m 2 v10) v11) v4)
def dy:=L (a z0 z1) v1
def qa:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v11) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def wY:=L (s v9 (m 2 v5)) (m 4 (k 216))
def qb:=L v11 z1
def wZ:=L v8 (k 795)
def g1:=E v5 (s (a (m 2 v6) v7) v3)
def g2:=G (m 2 (s (m 3 v3) (m 2 v6))) (a (m 3 (s v7 v0)) v4)
def g3:=L (a v0 v1) v4
def qc:=L (m 7 (k 256)) (m 4 (a (s v2 v3) v5))
def x0:=L v2 (k 276)
def eP:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 256))
def fw:=L (a (k 276) z1) v3
def jj:=L v9 (k 795)
def x2:=L v9 (k 798)
def x3:=L (s v10 (m 2 v5)) (m 4 (k 214))
def x4:=L (a (k 798) z1) v9
def x5:=L v3 (k 277)
def qd:=L (a (k 277) z1) v3
def x6:=L (m 4 (a (k 216) z1)) (s v1 (m 2 v0))
def x7:=L v1 (k 867)
def qe:=L (a (k 867) z1) v10
def x8:=L (s v10 (m 2 v5)) (m 4 (k 217))
def x9:=L (m 4 (a (k 217) z1)) (s v1 (m 2 v0))
def xa:=L v1 (k 871)
def xb:=L (a (k 871) z1) v10
def qf:=L (a (k 795) z1) v9
def jk:=L (k 3) v5
def qg:=L (s v2 v3) (m 2 (k 85))
def el:=L (m 2 (a (k 85) z1)) (s v4 v6)
def xc:=L v9 (k 2078)
def qh:=L v16 z0
def xd:=L (a z0 z1) v16
def xf:=L (a (k 2078) z1) v9
def gQ:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def jl:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def xg:=L v2 (k 277)
def xh:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def xj:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def gR:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v7))
def jm:=E v11 (m 2 (k 256))
def xk:=L (m 4 (a (s v3 v4) v7)) (m 9 (k 256))
def xl:=E (m 4 (a (s v3 v4) v7)) (m 10 (k 256))
def xm:=L (m 11 (k 256)) (m 4 (a (s v3 v4) v7))
def dU:=E v11 (m 3 (k 256))
def xn:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 256))
def qj:=E v4 (m 3 (k 256))
def xp:=L (s v2 v3) (m 2 (k 255))
def xq:=L (k 2) v1
def xr:=L (s v1 (m 2 v0)) (m 4 z0)
def e5:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 256))
def hq:=L (m 2 (a (k 255) z1)) (s v4 v6)
def fx:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def qk:=L v4 (k 512)
def jn:=L (a (k 512) z1) v4
def ql:=L (s v16 v17) (m 2 z0)
def qm:=L v16 (a z1 (s v16 v17))
def jp:=L (m 2 (a z0 z1)) (s v16 v17)
def jq:=L (s v16 v17) v16
def qn:=L v3 (k 512)
def qp:=L (a (k 512) z1) v3
def xt:=L v7 (k 1024)
def xu:=E (m 4 (a (s v3 v4) v6)) (m 16 (k 256))
def xw:=E v7 (m 3 (k 256))
def xx:=L (a (k 1024) z1) v6
def xy:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def xz:=L (m 2 (a (k 255) z1)) (s v4 v5)
def xA:=L v8 z1
def qq:=E v4 (s (a (m 2 v5) v6) v2)
def xB:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v6 v0)) v3)
def xC:=L (s (a (a (s (m 2 v2) v4) z1) v3) v6) z0
def xD:=E (m 4 (a (s v3 v4) v5)) (m 16 (k 256))
def xE:=E v6 (m 3 (k 256))
def xF:=L (k 2) v7
def qr:=L (s v2 v3) (m 2 (k 256))
def qs:=L (m 2 (a (k 256) z1)) (s v4 v6)
def xG:=E v5 (m 3 (k 256))
def qt:=E v6 z1
def xH:=L (m 17 (k 256)) (m 4 (a (s v3 v4) v7))
def xJ:=L (m 4 (k 256)) v8
def qu:=E (a (s v3 v4) v14) z0
def hr:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v14)
def bZ:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def bc:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1571799652 (s v0 v1)) (m 1229824034 v1)) (m (-1695153956) v2)) (m 485738397 v3)) (m 905521193 (s v4 v5))) (m (-1391243589) v6)) (m 419989068 v7)) (m 28230416 v8)) (m 42026393 v9)) (m 209424966 v10)) (m 52461058 v11)) (m 32625470 v12)) (m 34904144 v13)) z0
def df:=L (k 256) v10
def hs:=L (m (-6) (k 256)) v13
def d4:=E (m 4 (a (s v3 v4) v14)) (k 256)
def jr:=L (a (a (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)) v15) v6) v8
def bf:=L (k (-256)) v11
def bq:=L (m (-2) (k 256)) v12
def bl:=L (m (-4) (k 256)) v13
def js:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def ht:=L (s (m 2 v14) (m 2 v0)) v15
def ex:=L v14 (a v4 v0)
def xK:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def dm:=E (m 4 (a (s v3 v4) v15)) (k 256)
def xL:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def xM:=L v3 (s v14 (m 2 v15))
def xN:=L (a (s v1 (m 2 v2)) z1) v0
def xP:=L v0 (s v1 (m 2 v2))
def jt:=L (a v4 (m 2 v14)) (m 2 v15)
def be:=L (m 2 v5) v9
def xQ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def bs:=L v9 z0
def dp:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def ju:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def f7:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v15))))
def f8:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def hu:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def gS:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jv:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fy:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def jw:=L v15 (a v4 v0)
def hv:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v15))))
def jx:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v14))))
def jy:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def jz:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def jA:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def xR:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v8)
def fz:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def xS:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v14))))
def f9:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def qw:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def xU:=L (m 2 (k 256)) (m 4 (a (s v3 v4) v14))
def xV:=E (m 4 (a (s v2 v3) v5)) (k (-256))
def qx:=L (a (a v4 v0) v1) z1
def qy:=L z0 (a (a v2 v5) v0)
def xW:=L (s v3 v4) (m 2 (k 31))
def g4:=E (m 4 (a (s v3 v4) v14)) (k (-256))
def gT:=L (m 2 (a (k 31) z1)) (s v4 v6)
def xX:=L (k 4) (s (m 2 v3) v14)
def xY:=L v14 (k (-1))
def xZ:=L v2 (a v3 v14)
def qz:=L (k 2) v9
def y1:=L v9 (k 10)
def y2:=L (a (k 10) z1) v1
def y3:=L (s v1 (m 2 v0)) (m 4 (k 2))
def qA:=L v0 z1
def y4:=L (m 4 (a (k 2) z1)) (s v9 (m 2 v5))
def qB:=L z0 (a (a v3 v14) v0)
def y5:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v14)))) v13
def y6:=L (m 4 (a (s v3 v4) v14)) (m (-2) (k 256))
def y7:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v15)))) v14
def qC:=L (s (m 2 v10) v0) v4
def eQ:=L (s v10 (k 256)) v7
def bg:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1571799652 (s v0 v1)) (m 1229824034 v1)) (m (-1695153956) v2)) (m 485738397 v3)) (m 905521193 (s v4 v5))) (m (-1391243589) v6)) (m 419989068 v7)) (m 2427798556 v6)) (m 28230416 v8)) (m 42026393 v9)) (m (-831276806) v10)) (m 209424966 v11)) (m 52461058 v12)) (m 32625470 v13)) (m 34904144 v14)) z0
def y8:=L (a (m (-6) (k 256)) (m 0 (m 4 (a (s v3 v4) v16)))) v14
def qD:=L (a (m 2 v10) v15) (a v16 v4)
def g5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v16)
def y9:=L (m 4 (a (s v3 v4) v16)) z0
def dz:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v15)
def ya:=L z0 (m 4 (a (s v3 v4) v15))
def bW:=L (m (-6) (k 256)) v14
def yc:=L (m 4 (a (s v3 v4) v16)) (k 256)
def qE:=E (m 4 (a (s v3 v4) v15)) (m 2 (k 256))
def qF:=L v10 v4
def e6:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v16) v6) v8
def yd:=L (m 3 (k 256)) (m 4 (a (s v3 v4) v15))
def ye:=L v15 v4
def hw:=E v3 (s v4 v16)
def hx:=L (m 4 (s (s (a v15 (m 2 v10)) v16) v4)) v17
def fa:=E v3 (s v4 v15)
def gU:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def jB:=L (m 0 (k 256)) v14
def hy:=L (m 2 (k 256)) v12
def qG:=L (k 256) v13
def qH:=L (m 7 (k 256)) v14
def yf:=L (m 15 (k 256)) v14
def yg:=L (m 3 (k 256)) v13
def yh:=L (m 4 (k 256)) v12
def yj:=L (a (m (-4) (k 256)) (m 2 v17)) v14
def jC:=L (m 2 (k 256)) v10
def yk:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ym:=L (s v17 (k 256)) v12
def yn:=L (s v17 (m 2 (k 256))) v13
def hz:=L (a (m (-4) (k 256)) (m 2 v16)) v14
def yp:=L (s v16 (k 256)) v12
def hA:=L (s v16 (m 2 (k 256))) v13
def yq:=L v16 (s (m 4 v10) (k 256))
def yr:=E v0 (k 256)
def ys:=L (m 2 (k 256)) v0
def qJ:=E v7 v10
def jD:=L (m 4 v10) v12
def qK:=L (m 4 v10) v16
def qL:=E v10 (m 3 (k 256))
def qM:=L (m 2 v10) (m 3 v7)
def qN:=L (m 4 (k 256)) v7
def yt:=E (m 4 (a (s v3 v4) v7)) (m 0 (k 256))
def qP:=E v7 (s (a (m 2 v5) v6) v4)
def qQ:=L (k 256) v5
def yu:=E (m 4 (a (s v3 v4) v7)) (m 1 (k 256))
def d7:=E v15 (s (a (m 2 v10) v16) v4)
def yv:=L (a v4 z1) v15
def jE:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def yw:=E (m 4 (a (s v3 v4) v15)) (m 3 (k 256))
def yx:=E (m 4 (a (s v3 v4) v15)) (m 4 (k 256))
def g6:=E (m 4 (a (s v3 v4) v15)) (m 5 (k 256))
def yy:=L (s v4 v6) (m 2 (k 89))
def qR:=L (m 2 (a (k 89) z1)) (s v4 v6)
def yz:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def qS:=L (s (a (a (s (m 2 v4) v15) z1) v6) v16) (s (a (m 3 v6) v2) (m 2 v0))
def qT:=L v2 (k 170)
def du:=E (m 4 (a (s v3 v4) v15)) (m 6 (k 256))
def ey:=L (a (k 170) z1) v4
def eR:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def ez:=L (s v4 v6) (m 2 (k 85))
def qU:=L (s v9 (m 2 v5)) (m 4 (k 87))
def g7:=E (m 4 (a (s v3 v4) v16)) (m 6 (k 256))
def em:=E v16 (s (a (m 2 v10) v15) v4)
def eA:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def g8:=L (a z0 z1) v15
def jF:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def qV:=L (s v9 (m 2 v5)) (m 4 (k 88))
def yA:=L v8 (k 286)
def qW:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v16 v0)) v6)
def qX:=L (a (k 286) z1) v8
def qY:=L (m 4 (a (k 87) z1)) (s v9 (m 2 v5))
def yB:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def yC:=L v1 (k 355)
def jH:=E (m 4 (a (s v2 v3) v7)) (m 6 (k 256))
def jJ:=E v5 (k 256)
def qZ:=E v7 (s (a (m 2 v5) v6) v3)
def jK:=G (m 2 (s (m 3 v3) (m 2 v5))) (a (m 3 (s v6 v0)) v4)
def yD:=L v2 (k 212)
def yE:=L (a (k 212) z1) v3
def r0:=L (a (k 355) z1) v9
def yF:=L v8 (k 283)
def yG:=L (a (k 283) z1) v8
def yH:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def yJ:=E (m 4 (a (s v2 v3) v10)) (m 6 (k 256))
def yK:=E v10 (s (a (m 2 v8) v9) v3)
def yL:=E v8 (k 256)
def yM:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v9 v0)) v5)
def yN:=L (m 5 v10) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def yP:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v10)) v9) v5)) (m 4 v7)) (m 10 v4)) (m 48 v0)) (k 28)) v6
def jL:=L v2 (k 213)
def yQ:=L v6 (k 304)
def yR:=L v7 (k 340)
def fc:=L (a (k 213) z1) v3
def hB:=L (m 5 v15) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def r1:=L v8 (k 304)
def yS:=L v9 (k 340)
def hC:=L v3 (k 213)
def yT:=L (a (k 304) z1) v8
def yU:=E (m 4 (a (s v3 v4) v17)) (m 6 (k 256))
def yV:=E v17 (s (a (m 2 v10) v15) v4)
def yW:=L (m 2 (a z0 z1)) (s v15 v16)
def yX:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v17)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def r2:=L (s v15 v16) v15
def yY:=L v9 (k 347)
def yZ:=L (a (k 347) z1) v9
def B0:=E (m 4 (a (s v2 v3) v8)) (m 6 (k 256))
def B1:=E v8 (s (a (m 2 v5) v6) v3)
def B2:=L (m 2 (a (k 85) z1)) (s v3 v4)
def B3:=L (s v6 v7) (m 2 z1)
def B4:=L v6 (a z1 (s v6 v7))
def r3:=L (m 2 (a z1 z1)) (s v5 v6)
def B5:=L (m 2 (a (k 85) z1)) (s v2 v3)
def r4:=L (s v5 v6) v5
def B6:=L v2 (k 172)
def r5:=L (a (k 172) z1) v4
def B7:=E (m 4 (a (s v0 v1) v3)) (m 6 (k 256))
def B8:=E v3 (s (a (m 2 v2) v4) v1)
def B9:=L (a (k 213) z1) v0
def Ba:=L (k 256) v2
def Bb:=L v1 (k 172)
def Bc:=L (s v4 v6) (m 2 (k 86))
def Bd:=L (m 2 (a (k 86) z1)) (s v4 v6)
def Be:=E v6 (s (a (m 2 v4) v5) v2)
def Bf:=L z0 (s (a (s (m 2 v2) v6) v3) v5)
def Bg:=E v7 (s (a (m 2 v6) v8) v3)
def Bh:=L z0 (s (a (s (m 2 v3) v7) v4) v8)
def Bj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v7)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v7) z1) v4) v8))) (m 2 v5)
def Bk:=L (s v3 v4) (m 2 (k 85))
def Bl:=L (a (k 798) z1) v8
def Bm:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v15) z1) v6) v16)
def Bn:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v16) z1) v6) v15))) (m 2 v8)
def Bp:=E v5 (s (a (m 2 v4) v6) v2)
def Bq:=L v5 (s (a (m 2 v2) v0) (m 4 v1))
def r6:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def jM:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def Br:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def Bs:=L v8 (k 829)
def Bt:=L (a (k 829) z1) v8
def Bu:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def Bv:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) (s (a (m 3 v6) v2) (m 2 v0))
def Bw:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def Bx:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) z0
def By:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def r7:=L (a (a (s (s (s (m 8 v3) (m 4 v16)) (k 34)) (m 31 v0)) v15) v6) v8
def Bz:=L (m 7 (k 256)) (m 4 (a (s v3 v4) v16))
def r8:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def BA:=L (m 8 (k 256)) (m 4 (a (s v3 v4) v16))
def BC:=E v10 (m 2 (k 256))
def jN:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def BD:=L (m 4 (k 256)) v10
def bh:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1747436726 (s v0 v1)) (m 1171217687 v1)) (m (-1699319872) v2)) (m 334145618 v3)) (m 1011505502 (s v4 v5))) (m (-1345635119) v6)) (m (-421231938) (s v7 v5))) (m 132257242 v8)) (m 27401399 v9)) (m 39453846 v10)) (m 100 v11)) (m 38859892 v12)) (m 29408602 v13)) z0
def bw:=E (m 4 (a (s v3 v4) v7)) (k 64)
def bj:=L (m (-2) (k 64)) v12
def bC:=L (m (-4) (k 64)) v13
def fA:=L v7 (k (-1))
def fd:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def fB:=L (m (-8) (k 64)) v13
def BE:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v6))
def BF:=L (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 18 v10)) (m 10 v5)) v9
def r9:=L (m (-12) (k 64)) v13
def ra:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def BG:=L (m 4 (a (s v3 v4) v7)) (k (-64))
def rb:=L (a (m (-12) (k 64)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def dN:=L (k 64) v11
def br:=L (m (-2) (k 64)) v13
def eC:=L (s v11 (k 64)) v8
def b7:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1747436726 (s v0 v1)) (m 1171217687 v1)) (m (-1699319872) v2)) (m 334145618 v3)) (m 1011505502 (s v4 v5))) (m (-1345635119) v6)) (m (-421231938) (s v7 v5))) (m 132257242 v8)) (m 1157177304 v6)) (m 27401399 v9)) (m 39453846 v10)) (m (-381251092) v11)) (m 100 v12)) (m 38859892 v13)) (m 29408602 v14)) z0
def hF:=L (a (k 64) v6) v4
def fe:=L (m (-12) (k 64)) v14
def jP:=L (m 2 (k 64)) v11
def BH:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def BJ:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 64))) v14
def BK:=L (m (-4) (k 64)) v14
def BL:=L (m 5 (k 64)) (m 4 (a (s v3 v4) v7))
def dh:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def ga:=L (k (-64)) v13
def rc:=L (m (-5) (k 64)) v14
def BM:=L v16 (k 64)
def BN:=L v15 (k 64)
def rd:=L (m 2 (k 64)) v14
def BP:=L v16 (m 2 (k 64))
def BQ:=L v15 (m 2 (k 64))
def re:=L (k 64) v13
def jR:=L (m 9 (k 64)) v14
def BR:=L v16 (m 3 (k 64))
def BS:=L v15 (m 3 (k 64))
def bP:=E v11 (k 64)
def BT:=L (m 3 (k 64)) v13
def BU:=L (a (m (-3) (k 64)) (m 3 v16)) v14
def BV:=L (s v16 (m 2 (k 64))) v13
def BW:=L (a (m (-3) (k 64)) (m 3 v15)) v14
def BX:=L (s v15 (m 2 (k 64))) v13
def BY:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def hG:=L (k 64) v6
def BZ:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def D0:=L (m (-9) (k 64)) v14
def hH:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def hJ:=L (m (-6) (k 64)) v14
def D2:=L v4 (k 57)
def D3:=L (a (k 57) z1) v0
def D4:=L (s v0 v1) (m 2 (k 28))
def D5:=L (a (k 57) z1) v4
def D6:=L (m 2 (a (k 28) z1)) (s v4 v6)
def D7:=E (m 4 (a (s v3 v4) v5)) (m 4 (k 64))
def D8:=L v3 (k 37)
def rf:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def D9:=L (a (k 37) z1) v3
def fD:=L (m (-3) (k 64)) v14
def Db:=L (s v4 v6) (m 2 (k 25))
def Dc:=L (m 2 (a (k 25) z1)) (s v4 v6)
def Dd:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 64))
def De:=L v4 (k 44)
def rg:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def rh:=L (a (k 44) z1) v4
def Df:=L z0 (s v15 v16)
def rj:=L (m 0 (k 64)) v14
def Dg:=L (s v4 v6) (m 2 (k 22))
def Dh:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 64))
def Dj:=L (k 64) v7
def Dk:=L (s v4 v5) (m 2 (k 22))
def Dl:=L (m 2 (a (k 22) z1)) (s v4 v6)
def hK:=L (k 64) v4
def Dm:=L (s v2 v3) (m 2 (k 20))
def d0:=L (m (-8) (k 64)) v14
def gX:=L (s v10 (m 2 v5)) (m 4 (k 55))
def Dn:=L v7 (k 85)
def rk:=L (a (k 85) z1) v7
def rl:=L (s v4 v6) (m 2 (k 21))
def jS:=L v10 (k 213)
def Dp:=L v10 (k 212)
def rm:=L v9 (k 176)
def Dq:=E v9 (k 64)
def Dr:=L (m 7 (k 64)) (m 4 (a (s v2 v3) v6))
def hL:=L v2 (k 69)
def Ds:=L v7 (k 176)
def Dt:=L v8 (k 213)
def ep:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 64))
def gc:=L (a (k 69) z1) v3
def Du:=L (a (k 176) z1) v9
def gd:=L (m 2 (a (k 21) z1)) (s v4 v6)
def jT:=L v3 (k 69)
def Dv:=L (a (k 213) z1) v1
def Dw:=L (s v1 (m 2 v0)) (m 4 (k 53))
def Dx:=L (m 4 (a (k 53) z1)) (s v10 (m 2 v5))
def gf:=L (m 2 (a (k 20) z1)) (s v4 v6)
def hM:=E v6 (k 64)
def hN:=L (m 7 (k 64)) (m 4 (a (s v2 v3) v5))
def Dy:=L v4 z0
def Dz:=L (s v2 v3) (m 2 (k 21))
def DA:=L (m 2 (a (k 20) z1)) (s v2 v3)
def DB:=L v2 (k 42)
def hP:=L (a (k 42) z1) v4
def hQ:=L (m 4 (a (k 55) z1)) (s v10 (m 2 v5))
def DC:=L v15 z0
def DD:=G (m 2 (s (m 3 v1) (m 2 v3))) (a (m 3 (s v4 v0)) v2)
def rp:=L (k 64) v3
def DE:=L (s v1 v2) (m 2 (k 21))
def jU:=L (s v10 (m 2 v5)) (m 4 (k 56))
def DF:=E v10 (k 64)
def DG:=L (s v9 (m 2 v5)) (m 4 (k 56))
def DH:=L v8 (k 155)
def DJ:=L v2 (k 68)
def fE:=L (a (k 68) z1) v3
def jV:=L v9 (k 155)
def rq:=L (m 4 (a (k 56) z1)) (s v10 (m 2 v5))
def DK:=L (s v10 (m 2 v5)) (m 4 (k 57))
def DL:=L (m 4 (a (k 57) z1)) (s v1 (m 2 v0))
def DM:=L v1 (k 231)
def DN:=L (a (k 231) z1) v10
def DP:=L (a (k 155) z1) v9
def DQ:=L (m 2 (a (k 21) z1)) (s v3 v4)
def DR:=L (s v7 v8) (m 2 z1)
def DS:=L v7 (a z1 (s v7 v8))
def DT:=L (m 2 (a (k 21) z1)) (s v2 v3)
def DU:=L v2 (k 44)
def DV:=E v2 (s (a (m 2 v3) v4) v0)
def DW:=L z0 (s (a (s (m 2 v0) v2) v1) v4)
def DX:=L (m 2 (a (k 20) z1)) (s v0 v1)
def DY:=L v0 (k 42)
def DZ:=L v9 (k 478)
def F0:=L (a (k 478) z1) v9
def jW:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v15)
def gY:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def F1:=E v11 (m 2 (k 64))
def jX:=E v11 (m 3 (k 64))
def F2:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 64))
def F3:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 64))
def F4:=L (m 17 (k 64)) (m 4 (a (s v3 v4) v7))
def F5:=L (m 4 (k 64)) v8
def b8:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1626599904 (s v0 v1)) (m 1211547583 v1)) (m (-1677863760) v2)) (m 374482787 v3)) (m 1002548850 (s v4 v5))) (m (-1377015637) v6)) (m (-110623549) (s v7 v5))) (m 237842541 v8)) (m 27971726 v9)) (m 83603485 v10)) (m 100 v11)) (m 54277718 v12)) (m 22125057 v13)) (m 13827944 v14)) z0
def ba:=L (k (-128)) v12
def bD:=L (k 128) (m 4 (a (s v3 v4) v7))
def bb:=L (m (-2) (k 128)) v13
def bE:=L (m (-9) (m 4 (a (s v3 v4) v7))) v14
def F6:=L (k 128) (m 4 (a (s v3 v4) v6))
def F7:=L (m 4 (a (s v2 v3) v5)) (k (-128))
def F8:=L (s v3 v4) (m 2 (k 15))
def dD:=L (m 11 (m 4 (a (s v3 v4) v7))) v14
def jZ:=L (m 4 (a (s v3 v4) v7)) (m 128 (k (-2)))
def l0:=L (m 128 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def fF:=L (m 2 (a (k 15) z1)) (s v4 v6)
def F9:=L (s v15 v16) (m 2 z0)
def Fa:=L v15 (a z1 (s v15 v16))
def ee:=L (m 4 (a (s v3 v4) v7)) (k (-128))
def hR:=L (a (s v15 (m 2 v7)) z1) v3
def Fb:=L v10 (k 10)
def Fc:=L (a (k 10) z1) v10
def rr:=L (s v10 (m 2 v5)) (m 4 (k 3))
def Fd:=L z1 v0
def Fe:=L (m 4 (a (k 3) z1)) (s v1 (m 2 v0))
def Ff:=L v1 (k 15)
def Fg:=L (a (k 15) z1) v1
def Fh:=L (s v1 (m 2 v0)) (m 4 (k 3))
def Fj:=L (m 4 (a (k 3) z1)) (s v10 (m 2 v5))
def Fk:=L (k 4) (s (m 2 v3) v7)
def Fl:=L v2 (a v3 v7)
def hS:=L (a v16 (m 2 v11)) (a v3 (m 2 v7))
def dW:=L (k (-128)) v13
def dE:=L (k 128) v11
def dq:=L (m (-2) (k 128)) v14
def gg:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 128))) v15
def eD:=L (s v11 (k 128)) v8
def bL:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1626599904 (s v0 v1)) (m 1211547583 v1)) (m (-1677863760) v2)) (m 374482787 v3)) (m 1002548850 (s v4 v5))) (m (-1377015637) v6)) (m (-110623549) (s v7 v5))) (m 237842541 v8)) (m 5000 v6)) (m 27971726 v9)) (m 83603485 v10)) (m (-698319815) v11)) (m 100 v12)) (m 54277718 v13)) (m 22125057 v14)) (m 13827944 v15)) z0
def rs:=L (s (a (m 2 v11) v4) v0) (a (m 2 v3) (m 2 v7))
def Fm:=L (a (k 128) v6) v4
def rt:=L (m (-15) (k 128)) v15
def l1:=L (k (-128)) v14
def ru:=L (m (-10) (k 128)) v15
def Fn:=L v17 (k 128)
def Fp:=L v16 (k 128)
def l2:=L (m (-2) (k 128)) v15
def hT:=L (m 2 (k 128)) v13
def Fq:=L v17 (m 2 (k 128))
def Fr:=L v16 (m 2 (k 128))
def rv:=L (k 128) v14
def rw:=L (m 6 (k 128)) v15
def Fs:=L v17 (m 3 (k 128))
def Ft:=L v16 (m 3 (k 128))
def ef:=E v11 (k 128)
def hU:=L (m 3 (k 128)) v14
def hV:=L (m 30 (k 128)) v15
def hW:=L (m 4 (k 128)) v13
def Fu:=L (a (m (-6) (k 128)) (m 5 v17)) v15
def l3:=L (m 2 (k 128)) v11
def Fv:=L (s v17 (k 128)) v13
def Fw:=L (s v17 (m 2 (k 128))) v14
def fG:=L (a (m (-6) (k 128)) (m 5 v16)) v15
def Fx:=L (s v16 (k 128)) v13
def fH:=L (s v16 (m 2 (k 128))) v14
def Fy:=L v16 (s (m 4 v11) (k 128))
def Fz:=E v0 (k 128)
def FA:=L (m 2 (k 128)) v0
def gh:=L (m 4 v11) v13
def gj:=L (m 4 v11) v16
def gZ:=E v11 (m 3 (k 128))
def ry:=L (m 4 (k 128)) v8
def FB:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 128))
def rz:=L (k 128) v6
def FC:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def FD:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 128))
def FE:=L (m 0 (k 128)) v15
def FF:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 128))
def FG:=L (m (-13) (k 128)) v15
def FH:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 128))
def rA:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 128))
def rB:=L (m (-3) (k 128)) v15
def FJ:=L (s v4 v6) (m 2 (k 44))
def FK:=L (m 2 (a (k 44) z1)) (s v4 v6)
def gk:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 128))
def gl:=L (m (-12) (k 128)) v15
def FL:=L v9 (k 373)
def FM:=L (a (k 373) z1) v9
def FN:=L (m (-9) (k 128)) v15
def FP:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v7))
def FQ:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v7))
def FR:=E v11 (m 2 (k 128))
def l4:=L (m (-6) (k 128)) v15
def rC:=L (m 4 (k 128)) v11
@[reducible] def c0:List FQ.C:=[p [hZ,e4] [1,1],p [rD,rE] [1,1],p [yr,ys] [1,1],p [Fz,FA] [1,1]]
@[reducible] def c1:List FQ.C:=[p [g,xT,y0] [2,1,1],p [t5,j2,ls] [1,1,1],p [g,td,te] [2,1,1],p [tf,tg,e4] [1,1,2],p [g,w2,w3] [2,1,1],p [w4,w5,e4] [1,1,2],p [hZ,j2,q0] [1,1,1],p [g,x6,x7] [2,1,1],p [g,x9,xa] [2,1,1],p [xq,xr,e4] [1,1,2],p [hZ,j2,ls] [1,1,1],p [y2,y3,qA] [1,1,2],p [g,yB,yC] [2,1,1],p [g,yH,d2] [2,1,1],p [D3,D4,q0] [1,1,1],p [Dv,Dw,e4] [1,1,2],p [g,DL,DM] [2,1,1],p [Fd,Fe,Ff] [2,1,1],p [Fg,Fh,qA] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [wk,wp] [1,1],p [tD,tE] [1,1],p [g0,xh,d2,he] [2,1,1,3],p [xN,xP] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dy,xj,c,w,eh] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [tW,lG,tX,lH,tY,tZ] [1,-4,4,4,8,8],p [lZ,wl,A,e,e4,wm] [1,1,1,4,3,2],p [DD,lZ,rp,DE,e4,he] [1,3,4,6,3,5],p [DV,DW,o,rp,DX,DY] [-1,1,2,2,1,4]]
@[reducible] def c5:List FQ.C:=[p [eb,V,tt,lz,tu,d2,eh] [2,6,3,8,12,3,19],p [gP,h8,g,tv,eh,j7] [-3,1,1,1,2,1],p [gP,h8,fM,tw,j7] [-5,1,1,1,1],p [tS,lD,h8,lz,lE,tT,he] [1,-6,-6,12,2,10,10],p [xV,qx,qy,A,xW] [1,4,4,4,4],p [eb,dM,A,V,hK,Dm,eh] [1,3,3,3,4,6,5],p [eb,dM,A,jk,hK,Dz,eh] [1,3,3,3,4,6,5],p [eb,fM,A,V,hK,DA,DB] [1,3,3,3,4,2,8],p [qx,qy,A,F7,F8] [4,4,4,1,4]]
@[reducible] def c6:List FQ.C:=[p [x1,gP,xe,dM,xs,o,xv,D] [-4,-62,2,62,1,2,17,22],p [qq,xB,fM,A,xC,x] [2,1,3,3,2,1],p [gP,Bp,qt,dM,ft,qg,eh,Bq] [-5,-1,-1,1,2,3,3,1],p [eb,fM,A,hK,r3,DT,r4,DU] [1,3,3,4,3,2,3,8]]
@[reducible] def c7:List FQ.C:=[p [rP,dX,dQ,t,eV,A,e,B,hY] [1,-1,2,6,5,2,14,1,2],p [rQ,dX,dQ,t,eV,A,e,B,hY] [1,-1,2,6,5,2,14,1,2],p [rR,dX,dQ,t,A,e,B,hY,rS] [1,-6,2,6,2,14,6,12,10],p [fR,dR,t,A,e,V,tA,fS,fT] [1,2,43,2,51,1,1,1,4],p [w9,fR,dR,t,A,e,V,fS,fT] [-1,1,2,43,2,51,1,1,4],p [wa,fR,dR,t,A,e,V,fS,fT] [-1,1,2,43,2,51,1,1,4],p [fR,dR,t,A,e,V,wb,fS,fT] [1,2,43,2,51,1,1,1,4],p [ww,dX,dQ,t,eV,A,e,B,hm] [1,-1,2,6,5,2,14,1,2],p [wx,dX,dQ,t,eV,A,e,B,hm] [1,-1,2,6,5,2,14,1,2],p [yt,qP,y,t,fg,A,e,l,qQ] [1,-1,2,6,5,2,14,1,2],p [yu,qP,y,t,fg,A,e,l,qQ] [1,-1,2,6,5,2,14,1,2],p [fR,dR,t,A,e,V,BE,fS,fT] [1,2,43,2,51,1,1,1,4],p [BY,dX,dQ,t,eV,A,e,B,hG] [1,-1,2,6,5,2,14,1,2],p [BZ,dX,dQ,t,eV,A,e,B,hG] [1,-1,2,6,5,2,14,1,2],p [D7,dX,dQ,t,A,e,B,hG,D8] [-1,-4,8,24,8,56,4,8,20],p [Dd,dX,dQ,t,A,e,B,hG,De] [1,-6,2,6,2,14,6,12,10],p [fR,dR,t,A,e,V,F6,fS,fT] [1,2,43,2,51,1,1,1,4],p [FB,dX,dQ,t,eV,A,e,B,rz] [1,-1,2,6,5,2,14,1,2],p [FC,dX,dQ,t,eV,A,e,B,rz] [1,-1,2,6,5,2,14,1,2]]
@[reducible] def c8:List FQ.C:=[p [ln,eF,dR,t,A,e,h6,gq,rT,bt] [1,-6,2,6,2,14,6,12,10,10],p [j1,eF,dR,t,A,e,b,gq,rU,bt] [1,-6,2,6,2,14,6,12,10,10],p [j1,eF,dR,h7,A,e,b,gq,rV,rW] [1,-6,2,6,2,14,6,12,6,16],p [ln,eF,dR,h7,A,e,h6,gq,tM,tN] [1,-6,2,6,2,14,6,12,6,16],p [j1,eF,dR,h7,A,e,h6,gq,ja,D] [-1,-4,8,24,8,56,4,8,20,24],p [Dh,eF,dR,t,A,e,h6,Dj,Dk,bt] [1,-6,2,6,2,14,6,12,10,10],p [g1,hM,g2,g3,A,DQ,hN,DR,hL,DS] [4,4,1,3,3,2,1,1,4,1]]
@[reducible] def c9:List FQ.C:=[p [rX,rY,rZ,g,lr,o,t0,t1,t2,t3,t4] [-10,60,120,48,2,105,100,1,4,1,55],p [t6,lu,t7,lv,j3,A,o,lw,lx,t8,t9,ta] [-139,316,584,92,292,292,16,80,8,32,236,8],p [tk,tl,tm,dM,tn,A,tp,tq,j6,tr] [-10,25,50,42,15,42,1,5,20,2],p [q2,eF,dR,t,A,e,b,q3,wz,bt] [1,-6,2,6,2,14,6,12,10,10],p [q2,eF,dR,h7,A,e,b,q3,wA,wB] [1,-6,2,6,2,14,6,12,6,16],p [wD,lD,h8,ft,lE,wE,he] [1,-6,-6,12,2,10,10],p [jh,dX,dQ,A,e,B,hm,e4,q5] [1,-6,2,2,8,6,12,6,10],p [jh,dX,dQ,t,A,e,B,hm,wG] [1,-6,2,6,2,14,6,12,10],p [jh,wK,dQ,t,A,e,q5] [1,6,2,6,2,14,4],p [wL,lG,wM,wN,wP,wQ] [1,-6,-6,12,2,10],p [eb,dM,A,V,ft,wS,eh] [1,3,3,3,4,6,5],p [wT,hn,wU,wV,lr,wW,wX,e4,q8] [6,32,1,3,16,6,6,126,3],p [g1,hn,g2,dM,g3,A,qc,x0] [12,8,4,8,4,12,3,12],p [eb,dM,A,ft,jk,qg,eh] [1,3,3,4,3,6,5],p [g1,hn,g2,jl,qc,e4,d2,xg] [36,24,12,4,9,28,4,36],p [qj,eb,dM,A,V,xp,eh] [-4,1,3,3,3,6,5],p [xu,eF,xw,xx,dR,A,e,xy,xz,xA] [1,13,26,19,2,2,5,3,9,13],p [xD,dX,xE,dQ,A,e,xF,e4,qn] [-1,-4,-8,8,8,32,4,24,20],p [qj,eb,dM,A,jk,qr,eh] [-4,1,3,3,3,6,5],p [gP,qq,xG,qt,dM,qr,eh,j7] [-5,-1,-2,-1,1,3,3,1],p [eb,dM,fM,A,V,ft,qT] [1,2,1,3,3,4,6],p [jH,jJ,qZ,jK,dM,g3,A,yD] [-3,8,12,4,8,4,12,12],p [yJ,yK,yL,yM,j3,A,o,yN,yP,jL,yQ,yR] [-139,316,584,92,292,292,80,80,8,236,8,32],p [B0,jJ,B1,jK,g3,A,B2,B3,jL,B4] [-1,4,4,1,3,3,2,1,4,1]]
@[reducible] def c10:List FQ.C:=[p [eb,fM,A,ft,r3,B5,r4,B6] [1,3,3,4,3,2,3,8],p [B7,B8,B9,Ba,lH,Bb] [1,-4,4,8,4,8],p [Be,eb,dM,Bf,A,V,ft,qT] [-1,1,3,1,3,5,6,9],p [jH,hn,Bg,dM,Bh,A,Bj,Bk,j6,q8] [-10,50,25,42,15,42,1,5,20,2],p [jH,jJ,qZ,jK,jl,d2,jL,j6] [-3,8,12,4,6,6,12,14],p [lu,Dq,lv,j3,A,o,lw,Dr,lx,hL,Ds,Dt] [316,584,92,292,292,80,80,139,8,236,8,32],p [g1,hM,g2,g3,A,hN,hL,Dy] [12,8,4,12,12,3,12,8],p [g1,hM,g2,dM,g3,A,hN,DJ] [12,8,4,8,4,12,3,12],p [g1,hM,g2,jl,hN,e4,d2,hL] [36,24,12,4,9,28,4,36]]
@[reducible] def c11:List FQ.C:=[p [bY,q9,dy,z,e,V,ew,ec,qa,wY,c,qb,wZ] [120,60,153,105,105,2,100,10,1,4,153,55,1],p [DF,q9,dy,z,e,V,gf,dh,qa,DG,c,qb,DH] [120,60,153,105,105,2,100,10,1,4,153,55,1]]
@[reducible] def c12:List FQ.C:=[p [F,r,dL,g,i,f,d,U,o,l,b,j,c,d8,bB] [247750351,604420260,235813921,211360189,40484075,100,38357282,34910785,136867521,2201937756,141251002,27476527,554996395,124931091,1],p [t,W,K,dL,f,l,b,j,fC,h,gW,jQ,c,d8,bB] [519773049,1151308123,115071846,1861295379,300,4049301435,423753006,82429581,1720971247,121452225,104732355,427581534,1664989185,467082806,3],p [bf,b6,g,i,B,b,bl,gT,y4,c,w,d8,bt,x,bc] [52461058,32625470,744085637,209424966,419989068,28230416,34904144,905521193,42026393,341975618,1695153956,485738397,335730010,485722396,1],p [gm,F,r,da,i,f,d,U,e,V,b,j,c,d8,bh] [-334129617,174433433,755361555,415840131,39453846,100,38859892,29408602,160270104,174449434,132257242,27401399,576219039,16001,1],p [M,dL,g,i,f,b,j,bj,fC,h,gW,BG,c,d8,bh] [5382540476,2361094256,4684806744,134338615,400,529028968,109605596,155439568,707369506,23476769,117634408,658602278,2304876156,2314140718,4]]
@[reducible] def c13:List FQ.C:=[p [gm,F,r,da,dL,g,i,f,d,U,dd,V,b,j,bz] [-874737282,217184841,1505577916,1123635973,32000,1038060955,67501800,200,106147968,34743730,54300602,217152841,116268316,51785308,2],p [gm,F,r,da,dL,g,i,d,U,V,b,j,bM,e3,bz] [-874737282,217184841,1505577916,1123635973,32000,1038060955,67501800,106147968,34743730,217152841,116268316,51785308,200,54300602,2],p [M,t,r,K,f,e,o,b,hD,eB,h,g9,hE,q,bz] [1830687924,7466620948,15247704456,636887808,1200,19119564700,1830879924,697609896,208462380,325803612,4643982138,2347860083,103570616,6724666122,12],p [M,K,dL,g,i,f,b,j,BB,fC,h,gW,jQ,d8,bz] [2846398730,106147968,1340852814,3667274844,82655,200,116268316,51785308,54300602,299563392,67419145,34743730,388684172,1206014524,2],p [M,K,dL,g,i,b,j,bM,e3,fC,h,gW,jQ,d8,bz] [2846398730,106147968,1340852814,3667274844,82655,116268316,51785308,200,54300602,299563392,67419145,34743730,388684172,1206014524,2],p [M,D1,K,dL,g,f,b,j,fC,h,gW,Da,d8,x,bz] [1423034055,27150301,53073984,670426407,1833472112,100,58134158,25892654,149864351,33750900,17371865,167191785,602924607,165310,1],p [O,fk,F,r,K,f,dd,e,o,l,b,j,b5,fl,c,bB] [-35525962846,1302887540,44653058073,245531996352,6597452504,17200,10006963665,287223418666,22033355663,532351967030,24295172344,2985147419,6004655020,1740815225,95459379940,172],p [O,fk,y,t,K,f,e,l,b,j,b5,h,q,b9,gx,bB] [-5034698134,1175428188,1109992790,47363642886,76714564,200,48394931602,3874962478,282502004,54953054,69821570,620431793,539463643,11058434400,12233862588,2],p [O,f0,r,K,f,e,o,l,b,b5,h,h9,c,q,dc,bB] [-455137776,404598227,2298097868,76714564,200,637982752,1905127727,5135014793,282502004,69821570,620431793,27476527,1109992790,539463643,1083961724,2],p [O,t,r,K,j8,f,e,o,l,b,b5,h,c,q,b9,bB] [-455137776,1083961724,3107294322,76714564,27476527,200,3340337384,141802506,7180654962,282502004,69821570,620431793,1109992790,539463643,274765270,2],p [O,t,r,K,fm,fN,f,o,l,b,b5,h,c,q,b9,bB] [-11378444400,18640314280,33288373410,1917864100,263976734,422936441,5000,25742054970,121384125910,7062550100,1745539250,15510794825,27749819750,13486591075,15327860570,50],p [O,t,f0,r,K,et,f,e,o,l,b,b5,h,c,q,bB] [-455137776,1083961724,412147905,2282998512,76714564,27476527,200,2241276304,279185141,6356359152,282502004,69821570,620431793,1109992790,539463643,2],p [O,t,r,K,fP,f,e,o,l,b,b5,h,c,q,b9,bB] [-2730826656,6503770344,12049399452,460287384,27476527,1200,10150474584,4147998276,33741910592,1695012024,418929420,3722590758,6659956740,3236781858,1099061080,12],p [O,t,r,K,gy,f,e,o,l,b,b5,h,c,q,b9,bB] [-5461653312,13007540688,26296921064,920574768,27476527,2400,24697193488,8295996552,69681943344,3390024048,837858840,7445181516,13319913480,6473563716,1099061080,24],p [O,fk,F,r,K,i,f,o,V,l,b,b5,fp,c,dc,bB] [-20150653620,289864626,30713894068,42572778478,3298726252,3481630450,8600,92373221286,8070653938,195563964947,12147586172,3002327510,1181490661,47729689970,35154855204,86],p [O,t,r,K,fm,f,e,o,l,b,b5,h,c,q,b9,bB] [-455137776,1083961724,2008233242,76714564,27476527,200,1691745764,691333046,5532063342,282502004,69821570,620431793,1109992790,539463643,274765270,2],p [O,t,r,K,et,f,e,o,l,b,b5,h,fp,c,q,bB] [-910275552,1618392908,4016466484,153429128,27476527,400,2833960988,1932196632,10926744049,565004008,139643140,1240863586,27476527,2219985580,1078927286,4],p [O,t,f0,r,K,f,e,o,l,b,b5,h,ha,c,q,bB] [-455137776,1083961724,412147905,2282998512,76714564,200,2241276304,279185141,5119915437,282502004,69821570,620431793,27476527,1109992790,539463643,2],p [O,fk,r,K,f,o,l,b,b5,h,dJ,c,q,dc,w,bB] [-22348775780,1388925706,8501884998,3298726252,8600,213210123914,131878238479,12147586172,3002327510,26678567099,1181490661,47729689970,23196936649,93130327174,129569575096,86],p [O,t,r,K,fN,f,o,l,b,b5,h,c,q,b9,w,bB] [-455137776,534431184,909172162,76714564,27476527,200,1240863586,4433002262,282502004,69821570,620431793,1109992790,539463643,824295810,1055906936,2],p [O,t,r,K,et,f,e,o,l,b,b5,h,dJ,c,q,bB] [-5006515536,11099283154,24288687822,843860204,219812216,2200,22181151914,7604663506,65386323717,3107522044,768037270,6824749723,82429581,12209920690,5934100073,22],p [O,t,r,K,gz,f,e,o,l,b,b5,h,dJ,c,q,bB] [-5006515536,11099283154,24288687822,843860204,219812216,2200,22181151914,7604663506,65386323717,3107522044,768037270,6824749723,82429581,12209920690,5934100073,22],p [O,fk,r,K,f,o,l,b,b5,h,dB,c,q,dc,w,bB] [-21249714700,839395166,25537331738,3298726252,8600,191778432854,148364154679,12147586172,3002327510,26678567099,1181490661,47729689970,23196936649,81864951104,95498681616,86],p [O,t,r,K,et,f,e,o,l,b,b5,h,dB,c,q,bB] [-4551377760,10839617240,22829985120,767145640,192335689,2000,22412763040,6913330460,59854260375,2825020040,698215700,6204317930,82429581,11099927900,5394636430,20]]
@[reducible] def c14:List FQ.C:=[p [O,t,r,K,gz,f,e,o,l,b,b5,h,dB,c,q,bB] [-4551377760,10839617240,22829985120,767145640,192335689,2000,22412763040,6913330460,59854260375,2825020040,698215700,6204317930,82429581,11099927900,5394636430,20],p [O,fQ,F,gA,r,K,f,e,o,l,b,j,b5,fl,c,bB] [-71051925692,2605775080,59285225151,20013927330,491063992704,13194905008,34400,534418982672,74087602321,1034683043065,48590344688,3364519758,12009310040,3481630450,190918759880,344],p [O,F,t,gA,r,K,f,e,o,l,b,b5,fl,eJ,c,bB] [-2990977616,642442203,6712908429,1648591620,20204671692,460287384,1200,29603633175,208372833,37998690925,1695012024,418929420,121452225,69422033,6659956740,12],p [O,F,t,W,K,i,f,V,l,b,b5,eJ,c,b9,gx,bB] [-6017941789,4147998276,9800953584,2355144528,460287384,485808900,1200,3205959564,20894734556,1695012024,418929420,109906108,6659956740,13697991072,15346582692,12],p [O,F,t,r,K,fN,f,o,l,b,b5,h,c,q,b9,bB] [-455137776,527953468,534431184,909172162,76714564,27476527,200,712910118,4960955730,282502004,69821570,92478325,1109992790,11510175,824295810,2],p [O,F,r,K,g,i,f,o,V,l,b,b5,fp,c,dc,bB] [-455137776,795169060,909172162,76714564,289864626,80968150,200,2094286146,349474534,4541258147,282502004,69821570,27476527,1109992790,824295810,2],p [O,r,K,gB,f,e,o,l,b,b5,h,dJ,c,q,dc,bB] [-18205511040,75739985640,3068582560,694462853,8000,1243416460,92389038160,220467491025,11300080160,2792862800,24817271720,404598227,44399711600,21578545720,39312486690,80],p [O,r,K,gC,lC,f,o,l,b,b5,h,c,q,dc,w,bB] [-9102755520,23980735760,1534291280,144932313,404598227,4000,49093165340,94457337760,5650040080,1396431400,12408635860,22199855800,10789272860,13587269940,20212177360,40],p [O,r,K,gD,f,o,l,b,b5,h,dJ,c,q,dc,w,bB] [-113784444000,285869939940,19178641000,694462853,50000,660767030860,1113157856200,70625501000,17455392500,155107948250,2702354632,277498197500,134865910750,243966884680,280430731120,500],p [O,r,K,gE,f,o,l,b,b5,h,dJ,c,q,dc,w,bB] [-236671643520,623499129760,39891573280,694462853,104000,1367728580800,2334813300780,146901042080,36307216400,322624532360,5954239804,577196250800,280521094360,504117698440,525516611360,1040],p [O,j9,dk,K,g,i,f,l,b,hb,b5,eJ,dJ,c,D,bB] [-22440407270,101361106690,170434122200,3835728200,58052950220,4048407500,10000,141687605485,14125100200,237288865680,3491078500,63296306,1278881891,55499639500,62043179300,100],p [O,r,K,gB,f,o,l,b,b5,h,dB,c,q,dc,w,bB] [-13654133280,52759006960,2301436920,419697583,6000,77383743160,156752905945,8475060120,2094647100,18612953790,404598227,33299783700,16183909290,32518851720,5136411060,60],p [O,r,K,gC,f,o,l,b,b5,h,dB,c,q,dc,w,bB] [-13654133280,35971103640,2301436920,419697583,6000,85777694820,131571050965,8475060120,2094647100,18612953790,404598227,33299783700,16183909290,32518851720,30318266040,60],p [O,r,K,gD,f,o,l,b,b5,h,dB,c,q,dc,w,bB] [-86476177440,219423038060,14575767160,419697583,38000,543258733860,829785842920,53675380760,13266098300,117882040670,2702354632,210898630100,102498092170,205952727560,208803588240,380],p [O,r,K,gE,f,o,l,b,b5,h,dB,c,q,dc,w,bB] [-182055110400,479614715200,30685825600,419697583,80000,1143702597600,1757078663420,113000801600,27928628000,248172717200,5954239804,443997116000,215785457200,433584689600,404243547200,800],p [O,j9,dk,K,g,i,f,l,b,hb,b5,dB,c,D,gF,bB] [-455137776,1923356890,3408682444,76714564,1199036788,80968150,200,2836916925,282502004,4897688448,69821570,27476527,1109992790,1240863586,359641622,2],p [e7,fk,t,r,K,f,e,l,b,j,en,h,hc,c,q,bB] [-1421236092,620431793,25784218879,7663020632,76714564,200,37701577699,10982986715,282502004,54953054,69821570,620431793,620431793,1109992790,539463643,2],p [e7,F,t,W,K,i,f,V,l,b,en,eJ,c,b9,gx,bB] [-6017941789,4147998276,9800953584,2355144528,460287384,485808900,1200,3205959564,20894734556,1695012024,418929420,109906108,6659956740,13697991072,15346582692,12],p [e7,t,r,K,f,e,o,l,b,en,h,h9,c,q,b9,bB] [-455137776,1083961724,3107294322,76714564,200,3340337384,141802506,5944211247,282502004,69821570,620431793,27476527,1109992790,539463643,274765270,2],p [e7,F,t,r,K,f,o,l,b,en,h,fp,c,q,b9,bB] [-455137776,527953468,534431184,909172162,76714564,200,712910118,4274042555,282502004,69821570,92478325,27476527,1109992790,11510175,824295810,2],p [e7,t,f0,r,K,f,e,o,l,b,en,h,ha,c,q,bB] [-455137776,1083961724,412147905,2282998512,76714564,200,2241276304,279185141,5119915437,282502004,69821570,620431793,27476527,1109992790,539463643,2],p [e7,F,t,r,K,i,f,V,l,b,en,eJ,dJ,c,b9,bB] [-74519772025,119254950435,175509837330,86988991695,13233262290,13967005875,34500,24460932285,693616364525,48731595690,12044220825,798298867,3542252607,191473756275,271405725555,345],p [e7,F,t,W,r,K,i,f,V,l,b,en,dB,c,b9,bB] [-455137776,691333046,1083961724,222771384,359641622,76714564,80968150,200,364573890,3887891593,282502004,69821570,27476527,1109992790,1923356890,2],p [e7,fQ,F,t,r,K,f,dd,e,o,l,b,en,fl,c,bB] [-904429828,69422033,1038443211,1682259879,6179514300,153429128,400,271842408,9300810013,355914329,12888868499,565004008,139643140,40484075,2219985580,4]]
@[reducible] def c15:List FQ.C:=[p [t,r,K,f,dd,e,o,l,b,hD,h,g9,eJ,c,q,bB] [5724772602,7673291346,230143692,600,824295810,10845307962,425407518,16046659486,847506012,209464710,1861295379,1090648058,54953054,3329978370,1618390929,6],p [fQ,F,t,r,K,f,dd,e,o,l,b,hD,g9,fl,c,bB] [69422033,1038443211,1682259879,6179514300,153429128,400,271842408,9300810013,355914329,12888868499,565004008,139643140,904429828,40484075,2219985580,4],p [O,y,z,b0,g,d,l,j,bM,de,h,ed,d6,c,bt,bn] [62744611,486234234,1463745508,76714564,1117230142,200,1235798782,54953054,2801457256,69821570,80968150,1727097820,282502004,623758556,1078927286,2],p [O,y,z,b0,g,d,l,j,de,eE,h,d6,c,dr,bt,bn] [62744611,486234234,1463745508,76714564,2844327962,200,1235798782,54953054,69821570,1074359436,80968150,282502004,623758556,1727097820,1078927286,2],p [z,g,d,U,l,j,bM,l6,h,h1,d6,c,dr,bt,hX,bn] [7799918968,12836014550,800,306858256,4456960894,219812216,3811203510,829997513,323872600,279286280,1130008016,2981268458,6422157046,4315709144,1458702702,8],p [bk,y,z,g,i,d,V,l,b,j,dV,bS,lc,ff,c,bn] [467620194,180372506,731872754,495870460,40484075,100,1106666027,617899391,141251002,27476527,863548910,62744611,38357282,34910785,374623889,1],p [gp,bk,y,z,b0,g,i,d,l,b,j,eB,lp,c,D,bn] [62744611,935240388,486234234,1463745508,76714564,2844327962,80968150,200,2962896602,282502004,54953054,69821570,1727097820,623758556,1240863586,2],p [gp,bk,tP,y,W,b0,g,d,l,b,j,ej,dY,eB,c,bn] [62744611,935240388,1727097820,486234234,1463745508,76714564,1380582454,200,2699544290,282502004,54953054,222881922,80968150,69821570,623758556,2],p [es,bk,z,b0,g,i,d,l,b,j,e3,gs,c,D,tU,bn] [-90186253,467620194,1704341222,38357282,2880866683,40484075,100,995214067,141251002,27476527,34910785,1349783144,554996395,620431793,729351351,1],p [es,bk,y,z,b0,A,i,d,e,b,j,e3,gs,ja,D,bn] [-741128279,935240388,3701725794,7642133670,76714564,2591733004,80968150,200,19040354402,282502004,54953054,69821570,4942589380,9646474680,1240863586,2],p [es,bk,lF,tV,y,z,b0,g,i,d,b,j,e3,c,D,bn] [989038132,1870480776,4689994422,2836296249,354569077,5399088580,153429128,9396052270,161936300,400,565004008,109906108,139643140,1865416503,2481727172,4],p [gm,F,r,da,dL,i,f,d,U,dd,e,V,b,j,c,bx] [-308889306,172859889,720577863,457727389,15999,40816631,100,894040,52558944,25639517,80835399,172843890,124931685,27501945,547816096,1],p [M,W,b6,dL,g,f,b,j,N,fC,h,wd,we,c,d8,bx] [16213981692,46637072,10728480,7567239324,14139663024,1200,1499180220,330023340,630707328,2105931248,489799572,307674204,2203804893,6573793152,6541003108,12],p [qu,F,hr,bZ,da,g,i,f,d,U,V,B,b,j,c,bc] [-971444792,723693163,16001,971428791,1087365224,400822051,418849932,104922116,65250940,69808288,723709164,839978136,56460832,84052786,683935235,2],p [qu,F,hr,bZ,da,g,f,d,V,B,b,j,df,hs,c,bc] [-971444792,723693163,16001,971428791,1087365224,400822051,104922116,65250940,723709164,839978136,56460832,84052786,418849932,69808288,683935235,2],p [g4,hr,bf,b6,g,i,B,b,bl,gT,be,c,w,x,bs,bc] [-161912799,647651196,209844232,130501880,3623993744,837699864,1679956272,112921664,139616576,4269735968,1811042386,720251276,4190011040,1295238388,1642936814,4],p [g4,dk,gJ,bf,b6,g,i,dd,B,b,j,xX,bl,c,D,bc] [905521193,6780615824,5564974356,209844232,130501880,4919296136,837699864,6404603952,1679956272,112921664,168105572,2782519180,139616576,1367902472,3622084772,4],p [g4,M,bf,b6,g,i,B,b,bl,gT,be,c,xY,xZ,bs,bc] [723693163,6780551820,419688464,261003760,16619144092,1675399728,3359912544,225843328,279233152,4349396892,3622084772,2735804944,3885907176,6780679828,3285873628,8],p [g4,hr,bf,b6,g,i,B,b,qz,bl,gT,c,w,D,x,bc] [-161912799,647651196,209844232,130501880,3623993744,837699864,1679956272,112921664,168105572,139616576,4269735968,720251276,4190011040,3622084772,1295238388,4],p [g4,M,W,bf,qB,g,B,b,df,bq,hs,be,c,d8,bt,bc] [905521193,5564974356,1215641468,209844232,3622084772,4919232132,1679956272,112921664,837699864,130501880,139616576,168105572,1367902472,1942953588,127278572,4],p [M,y5,W,bf,qB,g,i,B,b,bq,be,y6,c,d8,bt,bc] [5564974356,139616576,1215641468,209844232,3622084772,4919232132,837699864,1679956272,112921664,130501880,168105572,905521193,1367902472,1942953588,127278572,4],p [bw,fk,t,r,f,e,l,b,j,bj,bC,h,hc,c,q,bh] [-1347619937,590273564,24550082990,7413490752,200,35978424750,5312494078,264514484,54802798,77719784,58817204,590273564,590273564,1152438078,511365872,2],p [bw,F,M,W,g,i,f,V,b,bj,bC,eJ,c,b9,gx,bh] [-3004354711,1897557444,5902239280,498565064,834493942,236723076,600,752038568,793543452,233159352,176451612,54802798,3457314234,6998391246,7820433216,6],p [bw,M,f0,r,f,e,o,b,bj,bC,h,h9,c,q,dc,bh] [-1764347196,533261334,1467782285,9683791638,800,4114173714,6933423447,1058057936,310879136,235268816,2361094256,109605596,4609752312,2045463488,4031620530,8]]
@[reducible] def c16:List FQ.C:=[p [bw,M,r,j8,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-441086799,1141220466,3154839052,27401399,200,3504230846,84491168,2974859230,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2],p [bw,t,r,fm,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-441086799,1141220466,2058783092,27401399,200,1860146906,632519148,189554824,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2],p [bw,t,f0,r,et,f,e,o,l,b,bj,bC,h,c,q,bh] [-441086799,1141220466,411020985,2332797082,27401399,200,2408174886,221498163,1011596794,264514484,77719784,58817204,590273564,1152438078,511365872,2],p [bw,t,r,fP,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-2646520794,6847322796,12352698552,27401399,1200,11160881436,3795114888,1685356924,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,12],p [bw,t,r,gy,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-5293041588,13694645592,26897509024,27401399,2400,26705986712,7590229776,5562825768,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,24],p [bw,F,g,i,f,e,o,V,b,bj,bC,fp,c,dc,bQ,bh] [-441086799,2554263243,228849484,78907692,200,1709886742,270367825,3927979358,264514484,77719784,58817204,27401399,1152438078,822041970,962727132,2],p [bw,F,t,r,fN,i,f,e,V,l,b,bj,bC,c,b9,bh] [-441086799,1180547128,593192486,962727132,27401399,78907692,200,1481101262,1180547128,274045992,264514484,77719784,58817204,1152438078,822041970,2],p [bw,F,t,r,et,i,f,e,V,l,b,bj,bC,fp,c,bh] [-882173598,1813066276,1734412952,4117566184,27401399,157815384,400,6798398384,1265038296,2055168929,529028968,155439568,117634408,27401399,2304876156,4],p [bw,F,t,r,fP,i,f,e,V,l,b,bj,bC,c,b9,bh] [-2646520794,3795114888,6847322796,12352698552,27401399,473446152,1200,18751111212,506947008,5480471812,1587086904,466318704,352903224,6914628468,1096055960,12],p [bw,M,t,f0,r,f,e,o,b,bj,bC,h,ha,c,q,bh] [-441086799,221466161,919754305,411020985,2332797082,200,2408174886,221498163,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,2],p [bw,r,gB,f,o,l,b,bj,bC,h,dJ,c,q,dc,w,bh] [-8821735980,37080586760,331226361,4000,47338642000,900508145,5290289680,1554395680,1176344080,11805471280,216801619,23048761560,10227317440,20656393130,436148580,40],p [bw,t,r,j8,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-441086799,1141220466,3154839052,27401399,200,3504230846,84491168,1833638764,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2],p [bw,t,r,fN,f,o,b,bj,bC,h,c,q,b9,w,bK,bh] [-441086799,593192486,962727132,27401399,200,274045992,264514484,77719784,58817204,590273564,1152438078,511365872,822041970,879992994,906501136,2],p [bw,t,r,et,f,e,o,l,b,bj,bC,h,dJ,c,q,bh] [-4851954789,11731383156,24838725932,219211192,2200,24023797836,6957710628,6606333899,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,22],p [bw,r,gC,lC,f,o,b,bj,bC,h,c,q,dc,w,bK,bh] [-4410867990,11915766160,57212371,216801619,2000,18037051900,2645144840,777197840,588172040,5902735640,11524380780,5113658720,7076172280,10154865120,6776516520,20],p [bw,M,r,fm,fN,f,o,b,bj,bC,h,c,q,b9,w,bh] [-2646520794,4185772216,7029597392,31330865,133077529,1200,6456665468,1587086904,466318704,352903224,3541641384,6914628468,3068195232,4305634520,2146871464,12],p [bw,M,r,et,f,o,b,bj,bC,h,dJ,c,q,w,bQ,bh] [-4851954789,11731383156,6501008877,219211192,2200,6957710628,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,12651636274,18337717055,22],p [bw,M,r,fP,f,o,b,bj,bC,h,c,q,b9,w,bQ,bh] [-2646520794,6847322796,3820018832,27401399,1200,3795114888,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,5904478004,8532679720,12],p [bw,M,r,gy,f,o,b,bj,bC,h,c,q,b9,w,bQ,bh] [-5293041588,13694645592,7640037664,27401399,2400,7590229776,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,11808956008,19257471360,24],p [bw,M,r,gz,f,o,b,bj,bC,h,dJ,c,q,w,bQ,bh] [-4851954789,11731383156,6501008877,219211192,2200,6957710628,2909659324,854917624,646989244,6493009204,82204197,12676818858,5625024592,12651636274,18337717055,22],p [bw,r,gD,f,o,b,bj,bC,h,dJ,c,q,dc,w,bK,bh] [-55135849875,142322549780,331226361,25000,214961801595,33064310500,9714973000,7352150500,73784195500,1437816709,144054759750,63920734000,128274391160,140184868440,120651874225,250],p [bw,M,r,fm,f,o,b,bj,bC,h,c,q,b9,w,bQ,bh] [-441086799,1141220466,728007802,27401399,200,632519148,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,801403674,1330775290,2],p [bw,r,gE,f,o,b,bj,bC,h,dJ,c,q,dc,w,bK,bh] [-114682567740,309809920160,331226361,52000,453215112360,68773765840,20207143840,15292473040,153471126640,3149647408,299633900280,132955126720,265220847080,264026493120,241681560280,520],p [bw,gB,g,f,o,b,bj,bC,h,c,q,b9,w,bK,fA,bh] [-441086799,27401399,2013618586,200,1918129932,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,3946667724,1321200288,3154839052,2]]
@[reducible] def c17:List FQ.C:=[p [bw,da,gC,f,o,b,bj,bC,h,c,q,b9,w,bK,fA,bh] [-441086799,917562626,27401399,200,822073972,264514484,77719784,58817204,131492251,1152438078,52584559,274013990,3398639744,951665642,2058783092,2],p [bw,da,gz,i,f,dd,o,V,b,bj,bC,c,w,bK,fA,bh] [-441086799,1191576616,27401399,78907692,200,822041970,822073972,11029488,264514484,77719784,58817204,1152438078,3398639744,129623672,3154839052,2],p [bw,da,gD,f,o,b,bj,bC,h,c,q,b9,w,bK,fA,bh] [-2646520794,5505375756,27401399,1200,5480471812,1587086904,466318704,352903224,788953506,6914628468,315507354,1096055960,20391838464,5161965872,12352698552,12],p [bw,da,gE,i,f,o,b,bj,bC,h,c,b9,w,bK,fA,bh] [-5293041588,13202863432,27401399,465041252,2400,13153055544,3174173808,932637408,705806448,481851052,13829256936,1096055960,40783676928,8131819824,26897509024,24],p [bw,j9,dk,gJ,g,i,f,b,hb,bj,bC,eJ,dJ,c,D,bh] [-32748187855,155408698110,254897980800,191736404260,87368313780,5918076900,15000,19838586300,358256332320,5828983800,4411290300,66664414,1955108304,86432855850,88541034600,150],p [bw,F,r,gB,f,o,b,bj,bC,h,dB,c,q,dc,bK,bh] [-6616301985,1789567860,25642423880,194219366,3000,35908360585,3967717260,1165796760,882258060,7064535600,216801619,17286571170,5880920220,17118306990,2142085435,30],p [bw,M,r,fm,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-441086799,1141220466,2058783092,27401399,200,1860146906,632519148,1330775290,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,2],p [bw,M,r,et,f,e,o,l,b,bj,bC,h,dB,c,q,bh] [-4410867990,11412204660,23327970820,191809793,2000,24081748860,6325191480,17828983735,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,20],p [bw,M,r,fP,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-2646520794,6847322796,12352698552,27401399,1200,11160881436,3795114888,8532679720,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,12],p [bw,M,r,gy,f,e,o,l,b,bj,bC,h,c,q,b9,bh] [-5293041588,13694645592,26897509024,27401399,2400,26705986712,7590229776,19257471360,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,24],p [bw,F,r,gC,f,o,b,bj,bC,h,dB,c,q,dc,bK,bh] [-6616301985,7616148840,17873649240,194219366,3000,28139585945,3967717260,1165796760,882258060,1237954620,216801619,17286571170,54339240,17118306990,7968666415,30],p [bw,t,r,fm,f,e,o,b,bj,bC,h,c,q,b9,bQ,bh] [-441086799,1141220466,1869228268,27401399,200,1481037258,632519148,264514484,77719784,58817204,590273564,1152438078,511365872,274013990,189554824,2],p [bw,t,r,et,f,e,o,b,bj,bC,h,dB,c,q,bQ,bh] [-4410867990,11412204660,16911191745,191809793,2000,11248190710,6325191480,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,6416779075,20],p [bw,t,r,fP,f,e,o,b,bj,bC,h,c,q,b9,bQ,bh] [-2646520794,6847322796,10667341628,27401399,1200,7790167588,3795114888,1587086904,466318704,352903224,3541641384,6914628468,3068195232,1096055960,1685356924,12],p [bw,t,r,gy,f,e,o,b,bj,bC,h,c,q,b9,bQ,bh] [-5293041588,13694645592,21334683256,27401399,2400,15580335176,7590229776,3174173808,932637408,705806448,7083282768,13829256936,6136390464,1096055960,5562825768,24],p [bw,t,r,gz,f,e,o,b,bj,bC,h,dB,c,q,bQ,bh] [-4410867990,11412204660,16911191745,191809793,2000,11248190710,6325191480,2645144840,777197840,588172040,5902735640,82204197,11524380780,5113658720,6416779075,20],p [bw,F,r,gD,i,f,o,b,bj,bC,h,dB,c,dc,bK,bh] [-41903245905,52119996640,109315391200,194219366,3540238800,19000,176598882935,25128875980,7383379480,5587634380,3955991940,1437816709,109481617410,108415944270,48202328025,190],p [bw,F,r,gE,f,o,b,bj,bC,h,dB,c,q,dc,bK,bh] [-44108679900,50774325600,119157661600,97109683,20000,188244637520,26451448400,7771978400,5881720400,8253030800,1574823704,115243807800,362261600,114122046600,52477044880,200],p [bw,fQ,F,t,gA,r,f,e,o,l,b,bj,bC,fl,c,bh] [-434493789,35075875,291073214,913305439,133710490,3115280992,200,4461084597,354631954,848794458,264514484,77719784,58817204,19726923,1152438078,2],p [fd,F,M,t,W,f,b,bj,fB,h,hE,c,q,b9,gx,bh] [-3004354711,253473504,7820337210,1467223574,401411440,600,793543452,233159352,176451612,1645458256,54802798,3457314234,2724002332,7820433216,7820433216,6],p [fd,t,r,f,e,o,l,b,bj,fB,h,h9,c,q,b9,bh] [-441086799,1141220466,3154839052,200,3504230846,84491168,600575809,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,274013990,2],p [fd,F,M,t,r,i,f,e,V,b,bj,fB,fp,c,b9,bh] [-441086799,1180547128,410988983,182203503,962727132,78907692,200,1481101262,1180547128,264514484,77719784,58817204,27401399,1152438078,822041970,2],p [fd,M,t,f0,r,f,e,o,b,bj,fB,h,ha,c,q,bh] [-441086799,221466161,919754305,411020985,2332797082,200,2408174886,221498163,264514484,77719784,58817204,590273564,27401399,1152438078,511365872,2],p [fd,F,M,W,g,i,f,V,b,bj,fB,hE,dJ,c,b9,bh] [-32748187855,45439003680,146630722650,17389250790,73457178442,4318130964,15000,18926250582,19838586300,5828983800,4411290300,66664414,1955108304,86432855850,156408664320,150]]
@[reducible] def c18:List FQ.C:=[p [fd,F,M,r,g,i,f,V,b,bj,fB,dB,c,b9,x,bh] [-441086799,632519148,1304203144,414699152,162982678,78907692,200,84491168,264514484,77719784,58817204,27401399,1152438078,1918097930,202841799,2],p [fd,fQ,F,t,gA,r,f,e,o,l,b,bj,fB,fl,c,bh] [-434493789,35075875,291073214,913305439,133710490,3115280992,200,4461084597,354631954,848794458,264514484,77719784,58817204,19726923,1152438078,2],p [fQ,F,M,BF,r,f,e,o,b,r9,bj,ra,hc,c,bQ,bh] [151257112,1705064282,4798091950,13151282,1353640960,600,719583202,1402550058,793543452,176451612,233159352,935245471,217013522,3457314234,5348759596,6],p [F,M,gA,r,f,e,l,b,r9,bj,h,ra,eJ,hc,c,bh] [443718132,5889787308,726919656,7630188588,600,12568601172,6163897304,793543452,176451612,233159352,236723076,1049246407,54802798,95122314,3457314234,6],p [rb,y,t,W,g,i,d,j,dN,br,ed,eC,c,d8,x,b7] [29408602,68328714,1386122866,39882150,1211689433,39453846,100,27401399,1068210706,38859892,658602278,132257242,507890325,550391414,188457815,1],p [bw,hF,y,z,W,g,d,U,j,fe,h,eC,c,dr,bt,b7] [254159129,3558433396,1510755112,2427686506,1725212278,6433482404,600,233159352,164408394,176451612,236723076,793543452,1946559122,1493963100,1342982954,6],p [bw,y,z,W,g,i,d,j,fe,br,jP,eC,c,dr,x,b7] [254159129,1510755112,611257400,3541641384,4617053298,236723076,600,164408394,176451612,233159352,3558433396,793543452,1946559122,5052396496,1742004290,6],p [hF,z,W,g,d,j,dN,br,BH,h,BJ,eC,c,dr,hX,b7] [432189870,432576444,511365872,1037260964,100,27401399,97934233,38859892,77340016,39453846,29408602,132257242,387374650,346928083,188844389,1],p [bP,y,da,g,i,d,V,b,j,e9,dV,BT,bS,jR,c,b7] [1143753276,501218427,565373445,260765268,118361538,300,639752967,396771726,82204197,1038224696,922600107,116579676,254159129,88225806,1227438690,3],p [hH,bP,D5,y,g,i,d,b,j,br,hJ,D6,c,w,D,b7] [254159129,2287506552,3921649606,1510755112,4005795898,236723076,600,793543452,164408394,233159352,176451612,1130746890,1946559122,4152898784,3541641384,6],p [gm,F,y,r,da,g,i,f,d,U,dd,V,b,j,c,b8] [-374466787,353833544,8000,485082336,538099757,188349490,83603485,100,54277718,22125057,13827944,353841544,237842541,27971726,415044321,1],p [M,y,ba,dL,f,b,j,bb,dD,h,jZ,c,q,w,x,b8] [330968108,323404224,108555436,2107254826,200,475685082,55943452,44250114,27655888,891925301,197059657,506700418,724718331,1731142516,2423063166,2],p [ba,dL,g,f,b,j,bb,dD,l0,fF,h,c,q,w,gF,b8] [217110872,64000,4846126332,400,951370164,111886904,88500228,55311776,982896323,5508062548,1783850602,1660209284,1449436662,6711455040,1940425344,4],p [M,gL,y,ba,A,f,e,b,j,bb,dD,h,ee,q,x,b8] [877895103,3160882239,1377031637,108555436,546926995,200,3030294131,475685082,55943452,44250114,27655888,891925301,197059657,724718331,1876136171,2],p [M,y,ba,dL,f,b,j,bb,dD,fx,jZ,c,w,D,x,b8] [330968108,323404224,108555436,2107254826,200,475685082,55943452,44250114,27655888,167206970,197059657,506700418,1731142516,1449436662,2423063166,2],p [y,ba,g,f,b,j,bb,dD,l0,fF,fx,c,w,D,x,b8] [646808448,217110872,3552573436,400,951370164,111886904,88500228,55311776,659508099,4214509652,334413940,1013400836,4124221248,2898873324,1293552896,4],p [Fc,ba,g,f,B,b,j,ej,bb,dD,fF,c,w,d8,x,b8] [83603485,54277718,228635260,100,497805987,237842541,27971726,90987022,22125057,13827944,394119314,415052321,1677863760,982912323,982896323,1],p [ba,dL,g,f,b,j,bb,dD,fF,Fj,c,w,d8,bt,x,b8] [54277718,497805987,228635260,100,237842541,27971726,22125057,13827944,394119314,83603485,415052321,1677863760,485106336,239611995,982896323,1],p [dk,gJ,ba,g,i,f,B,b,j,Fk,bb,dD,ee,c,D,b8] [3355727520,2754031274,108555436,2423095166,167206970,200,3160882239,475685082,55943452,1377031637,44250114,27655888,197059657,830104642,1783850602,2],p [dk,gJ,ba,g,i,f,b,j,bb,dD,fC,ee,c,Fl,D,b8] [-368548426,2754031274,108555436,1452882494,167206970,200,475685082,55943452,44250114,27655888,970212672,197059657,830104642,1783850602,1783850602,2]]
@[reducible] def c19:List FQ.C:=[p [O,dZ,F,bd,r,K,f,e,o,b,j,bm,b5,bJ,bQ,bz] [-41157320675,3918447056,33637891668,11174890556,199977508556,9128725248,17200,182090496800,36975888112,9999075176,3002247788,4669851772,2987960780,1451288700,63600878892,172],p [O,dZ,M,t,K,f,e,b,j,bm,b5,h,q,bp,gG,bz] [-7894437669,1340852814,4351944646,47640415686,212295936,400,45101309304,232536632,103570616,108601204,69487460,1340852814,1205849214,17760536786,19101389600,4],p [O,dZ,r,K,f,e,o,l,b,bm,b5,h,hh,q,bp,bz] [-20654907821,297457840,132053254632,4458214656,8400,97644608316,12221243788,18239423152,4883269272,2280625284,1459236660,28157909094,1087491468,25322833494,10577456840,84],p [O,dZ,F,M,r,K,i,f,e,V,b,bm,b5,e1,bp,bz] [-55442274133,2407337460,137315723364,14685215800,133586882136,11251684608,7155190800,21200,191264722316,132501048444,12324441496,5755863812,3682835380,2744621324,79931302260,212],p [O,dZ,e2,r,K,f,e,o,b,bm,b5,h,hk,q,bK,bz] [-20654907821,297457840,16461100940,99131052752,4458214656,8400,53550033916,2827193480,4883269272,2280625284,1459236660,28157909094,1087491468,25322833494,14682778728,84],p [O,dZ,r,K,f4,f,e,o,l,b,bm,b5,h,q,bp,bz] [-20654907821,297457840,132053254632,4458214656,1087491468,8400,97644608316,12221243788,67176539212,4883269272,2280625284,1459236660,28157909094,25322833494,10577456840,84],p [O,dZ,r,K,f5,f,e,o,l,b,bm,b5,h,q,bp,bz] [-20654907821,297457840,88553595912,4458214656,1087491468,8400,32395120236,33971073148,1927051132,4883269272,2280625284,1459236660,28157909094,25322833494,10577456840,84],p [O,dZ,r,K,ek,f,e,o,l,b,bm,b5,h,dx,q,bz] [-456559852821,8097631720,2127563193352,97868426496,17288586612,184400,1078351862796,742610491308,408632728492,107199387352,50065155044,32033719060,618133147254,6584440376,555896487654,1844],p [O,dZ,r,K,eM,f,e,o,l,b,bm,b5,h,q,bp,bz] [-20654907821,297457840,88553595912,4458214656,181248578,8400,32395120236,33971073148,5552022692,4883269272,2280625284,1459236660,28157909094,25322833494,6952485280,84],p [O,dZ,r,K,eN,f,e,o,l,b,bm,b5,h,q,bp,bz] [-20654907821,297457840,95803539032,4458214656,90624289,8400,46895006476,33971073148,12801965812,4883269272,2280625284,1459236660,28157909094,25322833494,3327513720,84],p [O,dZ,M,t,e2,r,K,f,b,bm,b5,h,dx,q,f6,bz] [-119892913023,22214566532,319277136772,49547695688,85604824908,87784099376,16771378944,31600,18370393928,8579495116,5489509340,105927372306,4091039332,95262087906,476278229844,316],p [O,dZ,r,K,ek,f,e,o,l,b,bm,b5,h,dn,q,bz] [-103274539105,1487289200,495655263760,22291073280,3791347246,42000,267750169580,169855365740,97196732430,24416346360,11403126420,7296183300,140789545470,1646110094,126614167470,420],p [O,dZ,M,t,e2,r,K,f,b,bm,b5,h,dn,q,f6,bz] [-113678676063,19107448052,290277364292,14333686248,91819061868,119890990336,16771378944,31600,18370393928,8579495116,5489509340,105927372306,4091039332,95262087906,450903428924,316],p [O,F,bd,r,K,g,f,bN,e,l,b,bm,b5,bJ,qv,bz] [-4419272403,1830879924,983970580,27676178376,636887808,9241831392,1200,569588660,39324934096,13982225160,697609896,325803612,208462380,310711848,837836592,12],p [O,bU,F,yb,r,K,f,e,l,b,bm,b5,bJ,gV,qv,bz] [-21020931119,3080610464,75670867220,38419620218,130655867032,6581174016,12400,199030886636,33581016616,7208635592,3366637324,2154111260,130078632,3731003624,34754823146,124],p [O,bU,F,r,K,f,bN,e,o,l,b,bm,b5,yl,bJ,bz] [-21020931119,3080610464,37251247002,138117874280,6581174016,12400,3731003624,137115660696,30957612970,2623403646,7208635592,3366637324,2154111260,3664797072,130078632,124],p [O,F,r,da,K,f,e,V,b,bm,b5,bJ,fb,gV,bQ,bz] [-3022878083,3865073784,11285031896,1072924620,636887808,1200,9627058276,1770482304,697609896,325803612,208462380,101252700,69819716,1553559240,4905662080,12],p [O,F,M,K,g,i,f,V,b,bm,b5,fb,bp,gG,x,bz] [-6159786197,4937998404,10797156276,636887808,9474784836,405010800,1200,1830879924,697609896,325803612,208462380,103570616,13694145216,15247704456,825384620,12],p [O,r,K,g,f,e,o,l,b,bm,b5,h,hh,q,bp,bz] [-955237721,6118274312,212295936,594915680,400,4309791436,610293308,684403392,232536632,108601204,69487460,1340852814,51785308,1205849214,517853080,4],p [O,r,K,f4,g,f,e,o,l,b,bm,b5,h,q,bp,bz] [-955237721,6118274312,212295936,51785308,594915680,400,4309791436,610293308,3014742252,232536632,108601204,69487460,1340852814,1205849214,517853080,4],p [O,r,K,f5,g,f,e,o,b,bm,b5,h,q,bp,dg,bz] [-955237721,4046861992,212295936,51785308,594915680,400,1202672956,1645999468,232536632,108601204,69487460,1340852814,1205849214,517853080,92376228,4],p [O,r,K,ek,f,bN,e,o,l,b,bm,b5,h,e1,q,bz] [-1910475442,10319261504,424591872,79604527,800,1669153140,6856420952,433014436,3033723379,465073264,217202408,138974920,2681705628,23966089,2411698428,8],p [O,r,K,eM,g,f,e,o,l,b,bm,b5,h,q,bp,bz] [-2865713163,12140585976,636887808,25892654,1784747040,1200,3608018868,4937998404,240724396,697609896,325803612,208462380,4022558442,3617547642,1035706160,12],p [O,r,K,eN,g,f,e,o,l,b,bm,b5,h,q,bp,bz] [-2865713163,13176292136,636887808,12946327,1784747040,1200,5679431188,4937998404,1276430556,697609896,325803612,208462380,4022558442,3617547642,517853080,12]]
@[reducible] def c20:List FQ.C:=[p [O,F,r,K,f4,g,i,f,e,V,b,bm,b5,e1,f6,bz] [-16239041257,39375270716,46010094344,3609030912,155343124,47917353400,2295061200,6800,50516000164,33161545756,3953122744,1846220468,1181286820,725007112,23303644600,68],p [O,F,r,K,jG,g,i,f,e,o,V,b,bm,b5,f6,bz] [-955237721,2163788548,1975449672,212295936,51785308,3184181080,135003600,400,1387425412,517917080,1645871468,232536632,108601204,69487460,1553559240,4],p [O,r,K,ek,g,f,bN,e,o,b,bm,b5,h,e1,q,bz] [-119404715125,523604908840,26536992000,3458421248,121348935160,50000,13310369880,185828439180,239424038780,29067079000,13575150500,8685932500,167606601750,3014742252,150731151750,500],p [O,F,r,K,eM,g,i,f,e,V,l,b,bm,b5,f6,bz] [-2865713163,4937998404,12140585976,636887808,25892654,2820453200,405010800,1200,13484015676,1830879924,5178722800,697609896,325803612,208462380,1035706160,12],p [O,r,K,eN,g,f,e,o,l,b,bm,b5,h,q,f6,bz] [-2865713163,13176292136,636887808,12946327,2302600120,1200,5679431188,4937998404,1276430556,697609896,325803612,208462380,4022558442,3617547642,517853080,12],p [O,e2,r,K,g,f,bN,e,b,bm,b5,h,hk,q,bK,bz] [-955237721,776715620,4564843072,212295936,594787680,400,128000,2238635116,232536632,108601204,69487460,1340852814,51785308,1205849214,869027848,4],p [O,r,da,K,f5,g,f,e,o,b,bm,b5,h,q,bp,bz] [-955237721,4046861992,92376228,212295936,51785308,502539452,400,1202672956,1553623240,232536632,108601204,69487460,1294664700,1159661100,517853080,4],p [O,r,K,ek,g,f,e,o,b,bm,b5,h,dx,q,bQ,bz] [-10507614931,41129869240,2335255296,414282464,8097631720,4400,6458177172,18105994148,2557902952,1194613244,764362060,14749380954,155355924,13264341354,7528437312,44],p [O,r,K,eM,g,f,e,o,b,bm,b5,h,q,bp,bQ,bz] [-2865713163,11899861580,636887808,25892654,1784747040,1200,3126570076,4937998404,697609896,325803612,208462380,4022558442,3617547642,1035706160,240724396,12],p [O,r,K,eN,g,f,e,o,b,bm,b5,h,q,bp,bQ,bz] [-2865713163,11899861580,636887808,12946327,1784747040,1200,3126570076,4937998404,697609896,325803612,208462380,4022558442,3617547642,517853080,1276430556,12],p [O,r,K,ek,g,f,e,o,b,bm,b5,h,dn,q,bQ,bz] [-4776188605,19013168590,1061479680,181248578,2974578400,2000,3571082040,8229997340,1162683160,543006020,347437300,6704264070,77677962,6029246070,3810406770,20],p [O,bU,F,r,K,i,bN,e,o,V,b,j,bM,b5,e3,bz] [-27454455275,4323457856,59105637876,181361195048,9128725248,5805154800,4323457856,184618471644,38913872704,2897933748,9999075176,130078632,17200,2987960780,4669851772,172],p [e7,dZ,t,r,K,f,e,l,b,j,eB,en,h,gV,q,bz] [-3119090269,1340852814,53333213146,16419683972,212295936,400,79281530062,12067739326,232536632,103570616,108601204,69487460,1340852814,1340852814,1205849214,4],p [e7,t,r,K,f,bN,e,o,b,eB,en,h,fb,q,bK,bz] [-2347860083,2875930680,15247704456,636887808,1200,1553559240,12698186508,518045080,697609896,325803612,208462380,4022558442,103570616,3617547642,1312834844,12],p [e7,bU,F,r,K,f,bN,e,o,l,b,eB,en,dV,bJ,bz] [-914533073,69819716,255899046,5874046424,212295936,400,238574216,5368839912,555310450,675722226,232536632,108601204,69487460,916199268,33750900,4],p [bU,F,r,da,K,f,e,V,b,hD,eB,g9,bJ,gV,bQ,bz] [69819716,1288357928,3249666048,916199268,212295936,400,2184996924,1148718496,232536632,69487460,108601204,914533073,33750900,238574216,2147231944,4],p [gb,y,z,W,b0,rx,g,A,i,d,j,bM,db,h,ed,d6,b4] [208462380,3011155832,1151358504,7477171252,636887808,431963147,3065459356,3011155832,121037984,1200,310711848,16431693004,325803612,283972816,11056272716,697609896,12],p [O,y,z,W,b0,g,A,i,d,j,bM,de,db,h,ed,d6,b4] [193423993,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,16431693004,208462380,325803612,283972816,11056272716,697609896,12],p [O,dF,y,z,W,b0,g,A,i,d,j,de,db,eE,h,ed,b4] [193423993,-697609896,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,16431693004,283972816,11056272716,12],p [O,eS,y,z,W,b0,g,A,i,d,j,de,db,d1,h,ed,b4] [193423993,-16199156372,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,232536632,283972816,11056272716,12],p [O,y,z,W,b0,g,A,i,d,j,de,db,h,l5,h0,ed,b4] [193423993,3011155832,1151358504,7477171252,636887808,3065459356,3011155832,121037984,1200,310711848,208462380,325803612,283972816,15734083108,697609896,11056272716,12],p [fK,z,W,g,A,d,U,j,bM,db,l6,h,h1,d6,dr,hX,b4] [165810821,734098384,1205849214,2895827312,376394479,200,106147968,51785308,604627734,54300602,134726271,67501800,34743730,116268316,1551436472,376394479,2],p [bk,g,i,d,l,b,j,e9,dV,bS,lc,lb,ff,rJ,d8,b4] [9567693486,17263042908,607516200,1800,1727037756,1046414844,466067772,11783440709,2192517444,1860712052,955331712,488705418,312693570,47570775,7682640438,18],p [es,bk,lq,y,b0,g,A,i,d,b,j,e3,eT,gr,w,D,b4] [193423993,6378462324,12207631220,3011155832,636887808,12970373568,3011155832,405010800,1200,697609896,310711848,208462380,325803612,1151358504,8628529756,8045116884,12]]
@[reducible] def c21:List FQ.C:=[p [es,bk,y,b0,g,A,i,d,l,b,j,e3,eT,gs,w,D,b4] [193423993,6378462324,3011155832,636887808,12970373568,3011155832,405010800,1200,12207631220,697609896,310711848,208462380,325803612,11056272716,8628529756,8045116884,12],p [dS,bk,ly,z,d,U,e,b,j,dG,dv,dA,dH,j5,bt,b4] [-12369323221,45852730152,270007200,37331300044,800,424591872,23549197988,465073264,207141232,217202408,138974920,15763516740,10400105484,45978215756,5363411256,8],p [bU,gb,z,bd,b0,g,i,d,j,bM,jY,ed,d6,c,d8,x,bn] [50323081,139643140,6767041807,50323081,153429128,4111410916,161936300,400,59583027,3255392928,1190524447,2280434848,565004008,2219985580,2330757929,1317630146,4],p [gb,hd,y,bd,b0,g,i,d,bN,e,l,j,bM,gn,d6,c,bn] [209464710,3108776076,2494961394,1240863586,230143692,2069229978,242904450,600,1867912490,994661830,8098632870,164859162,4259337000,77969049,847506012,835016976,6],p [O,hd,y,z,bd,b0,A,i,d,bN,e,j,bM,de,d6,tB,bn] [697021584,3617428005,1935160686,610916490,620431793,115071846,270171501,121452225,300,2996996212,3858967361,82429581,6255748434,104732355,423753006,3438399945,3],p [O,hd,y,z,bd,b0,g,d,l,j,bM,de,tC,h,d6,c,bn] [552082571,1618390929,2727517696,2810609285,1618390929,345215538,7944303042,900,14411961995,247288743,299459130,314197065,5074621975,364356675,1271259018,2267449859,9],p [bU,fK,z,bd,W,b0,g,d,h,g9,h1,d6,c,dr,bt,er,bn] [27476527,184156493,1561405165,27476527,115459530,38357282,1886158289,100,40484075,249871662,34910785,141251002,554996395,326369192,341574532,1059069675,1],p [bU,z,bd,W,b0,g,d,bM,dv,h,l7,d6,c,dr,bt,er,bn] [27476527,1377248672,27476527,299616023,38357282,1702001796,100,184156493,34910785,40484075,145139307,141251002,554996395,510525685,157418039,1059069675,1],p [bU,fK,z,bd,W,b0,A,d,de,h,dw,d6,c,dr,bt,er,bn] [27476527,184156493,1561405165,27476527,115459530,38357282,1886158289,100,34910785,40484075,145139307,141251002,2441154684,326369192,341574532,1059069675,1],p [y,z,g,d,U,l,b,j,bM,h3,h,bS,f2,c,tF,bt,bn] [180372506,731872754,495870460,100,38357282,617899391,141251002,27476527,1259477626,34910785,40484075,62744611,431774455,374623889,431774455,539463643,1],p [y,z,g,d,l,b,j,bM,eU,h4,h,bS,f2,c,tG,bt,bn] [180372506,731872754,495870460,100,617899391,141251002,27476527,1259477626,38357282,34910785,40484075,62744611,431774455,374623889,431774455,539463643,1],p [y,z,g,d,l,b,j,bM,eU,h,bS,ff,f2,c,tH,bt,bn] [180372506,731872754,495870460,100,617899391,141251002,27476527,1259477626,38357282,40484075,62744611,34910785,431774455,374623889,431774455,539463643,1],p [tK,y,z,g,i,d,V,l,j,eE,dV,bS,f2,d6,tL,c,bn] [34910785,180372506,731872754,495870460,40484075,100,534307479,617899391,27476527,245989356,577369636,62744611,143089637,141251002,38357282,374623889,1],p [e7,b1,y,z,bd,fg,e0,A,i,d,U,e,b,j,bM,lk,bn] [2540176483,-4942589380,2460862208,11800358664,1240863586,9169066520,3701725794,6534335426,242904450,600,230143692,27465526926,847506012,164859162,7079457596,209464710,6],p [gp,b1,ll,y,bd,e0,b0,A,d,e,b,j,bM,eB,h,lm,bn] [1168844539,-5318962737,14755523408,260469824,1618390929,3700571808,345215538,2666645885,900,2123486459,1271259018,247288743,6429343728,314197065,364356675,15848521113,9],p [j0,b1,y,z,bd,A,i,d,U,e,V,b,j,bM,bm,tQ,bn] [2540176483,-14111655900,6162588002,8098632870,14111655900,2832609632,242904450,600,230143692,36634593446,38612376942,847506012,164859162,25417590636,209464710,18338133040,6],p [j0,bk,b1,tR,y,z,bd,g,d,U,l,b,j,bm,h,c,bn] [552082571,971799888,-1618390929,5074621975,2727517696,2810609285,1618390929,7944303042,900,345215538,9337340020,1271259018,247288743,314197065,364356675,2267449859,9],p [es,b1,lq,e0,b0,g,A,i,d,b,j,bM,e3,gr,w,D,bn] [368606339,-1458702702,7880815752,1458702702,153429128,1091276616,697419824,161936300,400,565004008,109906108,1046924628,139643140,6857791282,982554080,2481727172,4],p [es,b1,hf,y,b0,A,d,e,b,j,dY,eu,bM,e3,ja,bt,bn] [780470519,-4790422980,10798177160,4617391616,306858256,177420456,800,4834836688,1130008016,219812216,323872600,4790422980,5839884408,279286280,3226941060,4963454344,8],p [es,bk,b1,lF,w0,b0,g,d,l,b,j,e3,bJ,c,w,bt,bn] [2081686481,9101286104,809681500,20576118116,8307545688,613716512,26597349776,1600,22406035820,2260016032,277688132,558572560,161936300,8879942320,27269459552,8307545688,16],p [bk,b1,d3,bU,z,bd,b0,d,bN,b,ds,dw,bJ,gu,c,bA,bn] [63524260842,159812524367,77118562405,1943816924,118646439460,19384273272,4296015584,11200,59770477000,15820112224,3910007920,25324035184,1133554100,117258190609,62159596240,13213876033,112],p [bk,b1,z,b0,d,e,b,ds,dA,dH,dw,bJ,lJ,c,lK,D,bn] [18797651168,274765270,16650302786,76714564,200,13241620342,282502004,69821570,5019553106,4328220060,5019897953,54953054,138844066,1109992790,17159979628,969021178,2],p [jb,bk,b1,jc,z,b0,g,d,l,b,ds,dA,bJ,lJ,c,D,bn] [195188561,742385464,137382635,2240560336,1704341222,38357282,4199739979,100,128480081,141251002,34910785,345666523,27476527,69422033,554996395,484510589,1],p [bk,b1,bU,z,b0,d,e,b,ds,dA,dH,dw,bJ,c,lK,D,bn] [213012968976,2174739264,555376264,206146519932,1227433024,3200,151607600828,4520032064,1117145120,63929249908,48424911060,55951233665,323872600,17759884640,194863180164,16615091376,32]]
@[reducible] def c22:List FQ.C:=[p [jb,bk,b1,jc,z,b0,g,d,l,b,ds,dA,bJ,w1,c,D,bn] [195188561,742385464,137382635,2240560336,1704341222,38357282,4199739979,100,128480081,141251002,34910785,345666523,27476527,69422033,554996395,484510589,1],p [jb,bk,b1,bU,jc,z,b0,g,d,l,b,ds,dA,w6,c,D,bn] [112758980,522573248,27476527,27476527,1031593148,1704341222,38357282,2029094346,100,238386189,141251002,34910785,565478739,40484075,554996395,539463643,1],p [bk,b1,d3,bU,z,W,b0,d,b,ej,eu,ds,dw,bJ,gr,c,bn] [18149788812,49436114400,23921571549,555376264,35786679279,18752239825,1227433024,3200,4520032064,2137148449,24503339511,1117145120,7235438624,323872600,33502340174,17759884640,32],p [bk,b1,bU,z,W,b0,d,l,b,ej,ds,gs,dH,dw,bJ,c,bn] [35701515528,1359212040,347110165,7052087355,27034737085,767145640,2000,48715795041,2825020040,16650304975,698215700,15597883672,5907671892,4522149140,202420375,11099927900,20],p [bk,b1,z,b0,d,bN,e,b,ds,h,dw,eK,gu,c,q,bA,bn] [1472812378,268785995,1089940999,76714564,200,5979275,6837169703,282502004,69821570,620431793,455137776,27476527,1609603291,1109992790,539463643,2288977787,2],p [bk,b1,z,b0,gH,d,b,ds,dA,h,dw,eK,c,q,w,w7,bn] [231548705740,101278126856,59218056176,2378151484,69810832866,6200,8757562124,2164468670,45343016052,19233385583,37058841676,3146729399,34409776490,16723372933,46451099588,4589914124,62],p [bk,b1,w8,b0,gH,g,d,l,b,ds,dA,h,dw,c,q,w,bn] [2393943090,729351351,54953054,76714564,729351351,2353050922,200,3940407876,282502004,69821570,1970214937,620431793,180372506,1109992790,539463643,3408682444,2],p [bk,hg,dk,b1,z,b0,g,i,d,b,ds,dA,dw,eK,c,D,bn] [6050767952,2282998512,-4548191916,2557763782,7956874360,76714564,9155911148,80968150,200,282502004,69821570,5257330070,455137776,27476527,1109992790,1240863586,2],p [bk,b1,d3,b0,g,d,bN,b,fL,ds,h,dw,hj,c,q,w,bn] [22912931148,27965648898,10358882535,690431076,6115054157,1800,638111277,2542518036,8254410475,628394130,5583886137,4096239984,247288743,9989935110,4855172787,43878327331,18],p [bk,b1,d3,z,b0,d,e,l,b,ds,h,dw,fU,fV,c,q,bn] [4011296012,5447218988,1954595588,4664749976,76714564,200,1256067532,2878845108,282502004,69821570,620431793,729903046,691333046,54953054,1109992790,539463643,2],p [bk,b1,d3,bU,z,bd,b0,g,d,l,b,de,eY,bJ,c,bA,bn] [15181755848,16878188676,6046515958,208266099,11733791346,2076886422,460287384,5425652511,1200,11325517576,1695012024,418929420,2713289484,121452225,6659956740,1660354224,12],p [bk,b1,z,b0,gH,d,e,l,b,de,h,eY,eK,c,q,bA,bn] [7637643716,2415961276,68554240,230143692,1591665466,600,4505165324,6438413164,847506012,209464710,1861295379,1365413328,82429581,3329978370,1618390929,3665664604,6],p [bk,d3,z,b0,g,d,b,fL,de,h,dH,eY,hj,c,q,bA,bn] [7637643716,274765270,5191945615,230143692,3839901177,600,847506012,949920367,209464710,1861295379,1482745908,1365413328,82429581,3329978370,1618390929,1908153426,6],p [bk,b1,d3,z,b0,d,e,l,b,de,h,eY,fU,fV,c,q,bn] [4011296012,5447218988,1954595588,4664749976,76714564,200,1256067532,2878845108,282502004,69821570,620431793,729903046,691333046,54953054,1109992790,539463643,2],p [eZ,b1,dF,d3,y,bd,e0,b0,g,i,d,l,j,bm,c,bA,bn] [-1968266848,-138631610,-3390024048,2380966059,2010864701,4963454344,2318075443,920574768,7779588997,971617800,2400,37093572982,659436648,837858840,6672897893,4656243602,24],p [eS,b1,y,bd,e0,b0,g,A,i,d,e,l,j,bm,d1,lA,bn] [-3976834996,-3108776076,627048904,1240863586,1867912490,230143692,1036334464,1032895514,242904450,600,994661830,9966545360,164859162,209464710,282502004,706363179,6],p [eS,b1,d3,y,bd,e0,g,i,d,U,l,j,bm,d1,c,bA,bn] [-838258832,-138631610,2380966059,2010864701,4963454344,2318075443,7779588997,971617800,2400,920574768,37093572982,659436648,837858840,1130008016,6672897893,4656243602,24],p [eS,b1,d3,bU,z,bd,b0,i,d,V,l,bm,lB,d1,c,bA,bn] [2217446558,2745186566,1098321288,82429581,2752726951,632206879,115071846,121452225,300,35325258,2477340353,104732355,435417921,141251002,1664989185,432022459,3],p [b1,d3,y,bd,e0,b0,g,i,d,l,j,bm,h0,d6,c,bA,bn] [-138631610,2380966059,2010864701,4963454344,2318075443,920574768,7779588997,971617800,2400,37093572982,659436648,837858840,1968266848,1421757200,6672897893,4656243602,24],p [bG,bU,F,t,bd,r,b6,f,e,o,l,b,N,bF,bJ,c,bx] [-855453913,69191149,647211943,1634045427,273274304,6161603100,3576160,400,8700789397,782103949,1677428783,499726740,210235776,102558068,40816631,2191264384,4],p [bG,F,M,bd,r,b6,f,e,o,l,b,N,bF,bJ,fb,c,bx] [-2843126335,696195147,6562723857,1650116700,20145396876,10728480,1200,29423543343,270577377,12148539398,1499180220,630707328,307674204,122449893,69191149,6573793152,12],p [bG,F,M,W,b6,g,i,f,V,b,N,bF,fb,c,bp,gG,bx] [-486553667,355583827,949744739,45127712,894040,142398657,40816631,100,125692089,124931685,52558944,25639517,9167315,547816096,1133107038,1270616763,1],p [bG,M,e2,r,b6,f,e,o,b,N,bF,h,hh,c,q,bT,bx] [-1717888410,526363890,1316085683,9732918338,7152320,800,4143724126,6792927665,999453480,420471552,205116136,2522413108,110007780,4382528768,2195880060,3732249166,8],p [bG,M,r,b6,fW,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,6182544852,3576160,55003890,400,6570158012,322257508,5657385316,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4]]
@[reducible] def c23:List FQ.C:=[p [bG,t,r,b6,fq,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,3982389252,3576160,55003890,400,3269924612,1422335308,227845388,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4],p [bG,t,e2,r,b6,dT,f,e,o,l,b,N,bF,h,c,q,bx] [-858944205,2129306528,825058350,4532428152,3576160,55003890,400,4370002412,597276958,1877962088,499726740,210235776,102558068,1261206554,2191264384,1097940030,4],p [bG,t,r,b6,ev,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,3982389252,3576160,9167315,400,3269924612,1422335308,411191688,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,4],p [bG,t,r,b6,f3,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-1717888410,4258613056,8698163704,7152320,9167315,800,8006619624,2844670616,1555768576,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,8],p [bG,F,b6,g,i,f,e,o,V,b,N,bF,e1,c,bT,bQ,bx] [-858944205,5129641114,3576160,620887972,163266524,400,3435121808,693005394,7736869120,499726740,210235776,102558068,55003890,2191264384,1650116700,1782233652,4],p [bG,F,t,r,b6,fX,i,f,e,V,l,b,N,bF,c,bp,bx] [-858944205,2522413108,1029228728,1782233652,3576160,55003890,163266524,400,2814361828,2522413108,550102896,499726740,210235776,102558068,2191264384,1650116700,4],p [bG,F,t,r,b6,dT,i,f,e,V,l,b,N,bF,e1,c,bx] [-858944205,1972374208,1579267628,3982389252,3576160,27501945,163266524,400,6664634128,1422335308,2062709871,499726740,210235776,102558068,27501945,2191264384,4],p [bG,F,t,r,b6,ev,i,f,e,V,l,b,N,bF,c,bp,bx] [-858944205,1422335308,2129306528,3982389252,3576160,9167315,163266524,400,6114595228,322257508,1833526996,499726740,210235776,102558068,2191264384,366692600,4],p [bG,M,t,e2,r,b6,f,e,o,b,N,bF,h,hk,c,q,bx] [-858944205,597212962,1532093566,825058350,4532428152,3576160,400,4370002412,597276958,499726740,210235776,102558068,1261206554,55003890,2191264384,1097940030,4],p [bG,r,b6,f4,f,e,o,l,b,N,bF,h,dx,c,q,bT,bx] [-17178884100,76272868200,71523200,705260893,8000,1957310140,91617411280,5416786105,9994534800,4204715520,2051161360,25224131080,394816907,43825287680,21958800600,38637961490,80],p [bG,t,r,b6,fW,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,6182544852,3576160,55003890,400,6570158012,322257508,3528078788,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4],p [bG,t,r,b6,fX,f,o,b,N,bF,h,c,q,bp,w,bK,bx] [-858944205,1029228728,1782233652,3576160,55003890,400,550102896,499726740,210235776,102558068,1261206554,2191264384,1097940030,1650116700,2230464388,1972310212,4],p [bG,t,r,b6,dT,f,e,o,l,b,N,bF,h,dx,c,q,bx] [-9448386255,21772255108,48206592972,39337760,440031120,4400,43119676432,15645688388,11581941118,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,44],p [bG,r,b6,f5,jG,f,o,b,N,bF,h,c,q,bT,w,bK,bx] [-8589442050,24031216240,35761600,155221993,394816907,4000,35398923100,4997267400,2102357760,1025580680,12612065540,21912643840,10979400300,13396727140,20179171720,13514222400,40],p [bG,M,r,b6,fq,fX,f,o,b,N,bF,h,c,q,bp,w,bx] [-12884163075,20153838340,36164319620,53642400,235770371,589287979,6000,33120789200,7495901100,3153536640,1538371020,18918098310,32868965760,16469100450,20036343080,9879928720,60],p [bG,M,r,b6,dT,f,o,b,N,bF,h,dx,c,q,w,bQ,bx] [-9448386255,21772255108,14852396746,39337760,440031120,4400,15645688388,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,23588716020,33354196226,44],p [bG,M,r,b6,ev,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,3982389252,3576160,9167315,400,3269924612,1422335308,2540498216,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,4],p [bG,M,r,b6,f3,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-1717888410,4258613056,8698163704,7152320,9167315,800,8006619624,2844670616,5814381632,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,8],p [bG,M,r,b6,ek,f,o,b,N,bF,h,dx,c,q,w,bQ,bx] [-9448386255,21772255108,14852396746,39337760,440031120,4400,15645688388,5496994140,2312593536,1128138748,13873272094,165011670,24103908224,12077340330,23588716020,33354196226,44],p [bG,r,b6,eM,f,o,b,N,bF,h,dx,c,q,bT,w,bK,bx] [-107368025625,286284985140,447020000,705260893,50000,422214325360,62465842500,26279472000,12819758500,157650819250,2643920892,273908048000,137242503750,239724107080,280450082220,235025802300,500],p [bG,M,r,b6,ev,f,o,b,N,bF,h,c,q,bp,w,bQ,bx] [-858944205,2129306528,1441891036,3576160,9167315,400,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,1811071820,2540498216,4],p [bG,M,r,b6,f3,f,o,b,N,bF,h,c,q,bp,w,bQ,bx] [-1717888410,4258613056,2883782072,7152320,9167315,800,2844670616,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,3622143640,5814381632,8],p [bG,r,b6,eN,f,o,b,N,bF,h,dx,c,q,bT,w,bK,bx] [-223325493300,624811622240,929801600,705260893,104000,891182597180,129928952400,54661301760,26665097680,327913704040,5837880684,569728739840,285464407800,495240890440,524658464720,469106363780,1040],p [bG,hg,dk,gJ,b6,g,i,f,b,hb,N,bF,fb,dx,c,D,bx] [-21125336835,100604536170,170604010500,128415161995,89404000,57988430860,4081663100,10000,12493168500,236767455040,5255894400,2563951700,69653658,1270616763,54781609600,63060327700,100]]
@[reducible] def c24:List FQ.C:=[p [bG,F,r,b6,f4,f,o,b,N,bF,h,dn,c,q,bT,bK,bx] [-12884163075,2227135500,53256482080,53642400,430241443,6000,72282126905,7495901100,3153536640,1538371020,16690962810,394816907,32868965760,14241964950,31939597920,2100134195,60],p [bG,M,r,b6,fq,f,e,o,l,b,N,bF,h,c,q,bp,bx] [-858944205,2129306528,3982389252,3576160,55003890,400,3269924612,1422335308,2357151916,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,4],p [bG,M,r,b6,dT,f,e,o,l,b,N,bF,h,dn,c,q,bx] [-858944205,2129306528,4532428152,3576160,38502723,400,4370002412,1422335308,3264716101,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,4],p [bG,F,r,b6,f5,f,o,b,N,bF,h,dn,c,q,bT,bK,bx] [-12884163075,15134378790,36046824360,53642400,430241443,6000,55072469185,7495901100,3153536640,1538371020,3783719520,394816907,32868965760,1334721660,31939597920,15007377485,60],p [bG,t,r,b6,fq,f,e,o,b,N,bF,h,c,q,bp,bQ,bx] [-858944205,2129306528,3754543864,3576160,55003890,400,2814233836,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,550038900,227845388,4],p [bG,t,r,b6,dT,f,e,o,b,N,bF,h,dn,c,q,bQ,bx] [-858944205,2129306528,3397018579,3576160,38502723,400,2099183266,1422335308,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,1135409573,4],p [bG,t,r,b6,ev,f,e,o,b,N,bF,h,c,q,bp,bQ,bx] [-858944205,2129306528,3571197564,3576160,9167315,400,2447541236,1422335308,499726740,210235776,102558068,1261206554,2191264384,1097940030,366692600,411191688,4],p [bG,t,r,b6,f3,f,e,o,b,N,bF,h,c,q,bp,bQ,bx] [-1717888410,4258613056,7142395128,7152320,9167315,800,4895082472,2844670616,999453480,420471552,205116136,2522413108,4382528768,2195880060,366692600,1555768576,8],p [bG,t,r,b6,ek,f,e,o,b,N,bF,h,dn,c,q,bQ,bx] [-858944205,2129306528,3397018579,3576160,38502723,400,2099183266,1422335308,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,1135409573,4],p [bG,F,r,b6,eM,i,f,o,b,N,bF,h,dn,c,bT,bK,bx] [-81599699475,104455894530,219691725420,339735200,430241443,151591680,38000,345206959480,47474040300,19972398720,9743016460,15358728100,2643920892,208170116480,202284120160,90027240570,380],p [bG,F,r,b6,eN,f,o,b,N,bF,h,dn,c,q,bT,bK,bx] [-171788841000,201791717200,480624324800,715232000,430241443,80000,737167865420,99945348000,42047155200,20511613600,50449593600,5837880684,438252876800,17796288800,425861305600,197230090180,800],p [bG,t,r,b6,dT,f,e,o,l,b,N,bF,h,dn,c,q,bx] [-858944205,2129306528,4532428152,3576160,38502723,400,4370002412,1422335308,1135409573,499726740,210235776,102558068,1261206554,16501167,2191264384,1097940030,4],p [jd,bU,F,t,bd,r,b6,f,e,o,l,b,N,lL,bJ,c,bx] [-855453913,69191149,647211943,1634045427,273274304,6161603100,3576160,400,8700789397,782103949,1677428783,499726740,210235776,102558068,40816631,2191264384,4],p [jd,F,M,bd,r,b6,i,f,e,l,b,N,lL,h,fb,c,bx] [-675597905,322257508,3779423228,550038900,5082467052,3576160,49375828,400,8314750828,3962833524,499726740,210235776,102558068,113890696,36669260,2191264384,4],p [bU,F,M,wc,r,b6,f,e,o,l,b,lM,N,lN,gV,c,bx] [908436758,10942692676,27482014346,81633262,39106833748,32185440,3600,66163623414,9125819160,30206198762,4497540660,923022612,1892121984,5413353881,1316603068,19721379456,36],p [F,M,bd,r,b6,i,f,e,l,b,lM,N,h,lN,fb,c,bx] [322257508,3779423228,550038900,5082467052,3576160,49375828,400,8314750828,3962833524,499726740,102558068,210235776,113890696,675597905,36669260,2191264384,4],p [lP,y,t,W,bu,g,i,d,j,dK,bv,ed,eL,c,d8,x,b2] [25639517,103998354,1068026213,222020476,894040,895166324,40816631,100,27501945,1202132305,52558944,734601631,124931685,443817742,408582801,1351160141,1],p [bG,fY,y,t,W,bu,g,i,d,j,fr,bv,eL,c,dr,x,b2] [171479937,2414899764,960770484,458665376,2522413108,3576160,3250409412,163266524,400,110007780,102558068,210235776,499726740,1230493900,1068283828,2989740800,4],p [fY,y,t,W,bu,g,i,d,j,bv,wf,wg,eL,c,dr,x,b2] [2414899764,960770484,458665376,2522413108,3576160,3250409412,163266524,400,110007780,210235776,136194267,102558068,499726740,1230493900,1068283828,2989740800,4],p [bV,bX,da,i,d,V,b,j,fZ,gK,fs,c,w,d8,bK,gF,b2] [392002642,-308884306,1178300252,40816631,100,547717974,124931685,27501945,52558944,894040,25639517,547816096,1706040105,20999,172859889,720556864,1],p [bV,bX,wn,gL,g,i,d,b,j,fZ,gK,fs,c,w,D,x,b2] [392002642,1042275835,1351181140,630603277,1178321251,40816631,100,124931685,27501945,52558944,894040,25639517,547816096,1706040105,630603277,1351160141,1],p [bV,bX,g0,y,i,d,b,j,fZ,gK,fs,c,w,D,x,bK,b2] [392002642,171479937,697936009,240192621,40816631,100,124931685,27501945,52558944,894040,25639517,307623475,745269621,630603277,480364243,870795898,1],p [bV,dk,y,g,i,d,b,j,je,fZ,bS,gK,fs,c,D,x,b2] [784005284,1490539242,308905305,1224392081,81633262,200,249863370,55003890,1741591796,105117888,171479937,1788080,51279034,786726887,1261206554,960728486,2],p [fu,bV,g0,wH,t,bu,i,d,dd,b,j,fv,c,D,x,wJ,b2] [-308905305,1568010568,11537445424,5404724560,6824160420,3576160,163266524,400,210235776,499726740,110007780,102558068,2191264384,2522413108,5404640564,2882311452,4]]
@[reducible] def c25:List FQ.C:=[p [fu,bV,q6,y,bu,g,d,dd,b,j,dY,fv,c,w,D,x,b2] [171479937,1568010568,3483183592,960770484,3576160,2791744036,400,210235776,499726740,110007780,163266524,102558068,1230493900,2981078484,2522413108,5404640564,4],p [e5,dU,dC,g,d,U,e,j,dl,hq,d1,fx,c,qk,D,bA,b2] [-308905305,1234859408,210235776,1830973552,400,3576160,4705085388,110007780,102558068,5404640564,166575580,163266524,2191264384,5764538908,2195880060,2882311452,4],p [e5,dU,dC,g,i,d,U,e,j,dl,hq,d1,c,qk,D,bA,b2] [-308905305,1234859408,210235776,1830973552,163266524,400,3576160,4705085388,110007780,102558068,5404640564,166575580,2191264384,5764538908,2522413108,2882311452,4],p [e5,dU,g0,y,dC,i,d,U,j,dl,hq,d1,c,w,D,x,b2] [171479937,1234859408,2791744036,960770484,210235776,163266524,400,3576160,110007780,102558068,3483183592,166575580,1230493900,2981078484,2522413108,1921456972,4],p [e5,dU,y,dC,g,d,U,j,dY,dl,qs,d1,c,w,bt,x,b2] [171479937,1234859408,960770484,210235776,2791744036,400,3576160,110007780,163266524,102558068,3483183592,166575580,1230493900,2981078484,2522413108,1921456972,4],p [d4,jr,F,M,bZ,bf,i,e,o,B,bq,bl,js,ht,c,ex,bc] [-1047792869,70895271,1600910421,576470821,3106565878,209844232,837699864,3210807595,1459119879,1679956272,130501880,139616576,42026393,281027236,1367902472,1646660070,4],p [d4,F,M,bZ,bf,i,e,o,B,bq,bl,js,xK,ht,c,ex,bc] [-1142319897,1600910421,1143632989,2492140196,209844232,837699864,2549118399,891957711,1679956272,130501880,139616576,42026393,23631757,564608320,1367902472,2261085752,4],p [dm,F,M,bf,i,e,V,B,j,bq,bl,xL,c,b9,xM,x,bc] [-2868735991,3739302198,3327080994,314766348,1256549796,634761654,2045477238,2519934408,252158358,195752820,209424864,56460832,2051853708,5455167822,6302080302,998774182,6],p [d4,M,jt,bZ,bf,i,e,o,B,bq,bl,be,xQ,c,bT,bs,bc] [-1050346717,238147862,143040587,5044522334,209844232,837699864,2417360066,2921989893,1679956272,130501880,139616576,1811042386,56460832,1367902472,850689494,1642936814,4],p [dm,t,dp,bf,ju,i,e,o,l,B,bq,bl,be,c,b9,bs,bc] [-1050346717,1088837356,5330603508,209844232,56460832,837699864,3840211908,1363651492,2588670752,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4],p [dm,F,t,dp,bf,f7,i,e,V,l,B,j,bq,bl,c,b9,bc] [-1050346717,2492868132,1088837356,3072170228,209844232,56460832,837699864,5438298252,1363651492,1693888964,1679956272,168105572,130501880,139616576,1367902472,564608320,4],p [d4,t,jt,bZ,bf,f8,i,e,o,l,B,bq,bl,be,c,bs,bc] [-1050346717,1088837356,846912480,3636778548,209844232,56460832,837699864,1581778628,1645955652,894845792,1679956272,130501880,139616576,1811042386,1367902472,1642936814,4],p [dm,F,t,dp,bf,hu,i,e,V,l,B,j,bq,bl,c,b9,bc] [-3151040151,7478604396,3266512068,9216510684,629532696,28230416,2513099592,16314894756,4090954476,5646275212,5039868816,504316716,391505640,418849728,4103707416,1129216640,12],p [dm,F,t,dp,bf,gS,i,e,V,l,B,j,bq,bl,c,b9,bc] [-3151040151,7478604396,3266512068,10345727324,629532696,14115208,2513099592,18573328036,4090954476,6775491852,5039868816,504316716,391505640,418849728,4103707416,564608320,12],p [d4,bZ,bf,jv,i,o,l,B,bq,bl,be,fy,c,ex,bT,bs,bc] [-10503467170,38238589730,2098442320,433551061,8376998640,35413262040,4921685515,16799562720,1305018800,1396165760,18110423860,131057259,13679024720,4582864630,8267228380,16429368140,40],p [dm,t,dp,bf,ju,i,o,l,B,bq,bl,be,c,b9,jw,bs,bc] [-1050346717,1088837356,3410497554,209844232,56460832,837699864,1363651492,668564798,1679956272,130501880,139616576,1811042386,1367902472,564608320,1920105954,1642936814,4],p [dm,F,dp,bf,f7,hv,i,o,V,B,j,bq,bl,c,b9,dg,bc] [-5251733585,12479061980,4472477580,1049221160,10094821,272209339,4188499320,5429465460,6847700100,8399781360,840527860,652509400,698082880,6839512360,8267228380,2404207420,20],p [d4,F,t,bZ,bf,f8,i,o,B,bq,bl,be,fy,c,dg,bs,bc] [-1050346717,56023166,524229036,3072170228,209844232,28230416,837699864,3001453286,1679956272,130501880,139616576,1755019220,28230416,1367902472,884108082,1586913648,4],p [dm,t,dp,bf,hu,i,e,o,B,bq,bl,be,c,b9,dg,bs,bc] [-3151040151,3266512068,9216510684,629532696,28230416,2513099592,1357685964,7478604396,5039868816,391505640,418849728,5433127158,4103707416,1129216640,1832329184,4928810442,12],p [dm,t,dp,bf,gS,i,e,o,B,bq,bl,be,c,b9,dg,bs,bc] [-3151040151,3266512068,10345727324,629532696,14115208,2513099592,3616119244,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,703112544,4928810442,12],p [d4,F,bZ,bf,jx,i,o,B,bq,bl,be,fy,c,bT,dg,bs,bc] [-10503467170,8423667200,25479411920,2098442320,433551061,8376998640,35660616060,16799562720,1305018800,1396165760,9686756660,131057259,13679024720,8267228380,8084846315,8005700940,40],p [dm,t,dp,bf,f7,hv,i,o,B,bq,bl,be,c,b9,dg,bs,bc] [-26258667925,24958123960,72278635820,5246105800,1298380303,113140497,20942496600,64584513240,41998906800,3262547000,3490414400,45276059650,34197561800,16378017940,24500099080,41073420350,100],p [dm,t,dp,bf,gS,i,o,B,bq,bl,be,c,b9,jw,dg,bs,bc] [-3151040151,3266512068,8537667702,629532696,14115208,2513099592,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,1808059622,2511172166,4928810442,12],p [d4,F,t,bZ,bf,jy,i,o,B,bq,bl,be,fy,c,dg,bs,bc] [-1050346717,56023166,524229036,3072170228,209844232,28230416,837699864,3001453286,1679956272,130501880,139616576,1755019220,28230416,1367902472,884108082,1586913648,4]]
@[reducible] def c26:List FQ.C:=[p [d4,F,bZ,bf,jz,i,o,B,bq,bl,be,fy,c,bT,dg,bs,bc] [-68272536605,63424858020,156945156260,13639875080,433551061,54450491160,218787472560,109197157680,8482622200,9075077440,54292897070,1068647714,88913660680,49401473860,49299868090,43366034890,260],p [dm,t,dp,bf,f7,i,e,o,B,bq,bl,be,c,b9,dg,bs,bc] [-1050346717,1088837356,3072170228,209844232,56460832,837699864,452561988,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,798979168,1642936814,4],p [d4,F,bZ,bf,jA,i,o,B,bq,bl,be,fy,c,bT,dg,bs,bc] [-147048540380,117931340800,356711766880,29378192480,433551061,117277980960,481906582400,235193878080,18270263200,19546320640,135614593240,2701903748,191506346080,98399154880,117523359020,112079813160,560],p [dm,t,dp,bf,f7,i,o,B,bq,bl,be,c,b9,jw,dg,bs,bc] [-1050346717,1088837356,2845889234,209844232,56460832,837699864,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,226280994,1025260162,1642936814,4],p [d4,F,bZ,bf,g,i,e,V,B,j,bq,bl,fy,c,f6,x,bc] [-1050346717,3622084772,813736948,209844232,1734204244,837699864,2091027616,3622084772,1679956272,168105572,130501880,139616576,56460832,1367902472,1693824960,846848476,4],p [d4,F,M,jt,bZ,bf,i,e,B,j,bq,bl,be,xR,c,ex,bc] [-1050346717,1645955652,1088837356,846912480,2547877188,209844232,837699864,2695887212,1679956272,3018838,130501880,139616576,165086734,56460832,1367902472,1088901360,4],p [d4,bZ,bf,jv,i,e,o,l,B,bq,bl,be,fz,c,bT,bs,bc] [-21006934340,90885199080,4196884640,998159381,16753997280,26194894060,70826524080,30148967305,33599125440,2610037600,2792331520,36220847720,131057259,27358049440,20466174530,32858736280,80],p [dm,M,dp,bf,ju,i,e,o,l,B,bq,bl,be,c,b9,bs,bc] [-1050346717,1088837356,5330603508,209844232,56460832,837699864,3840211908,1363651492,3677508108,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4],p [dm,F,dp,bf,f7,hv,i,e,o,V,B,j,bq,bl,c,b9,bc] [-5251733585,14883269400,4472477580,1049221160,10094821,272209339,4188499320,4808414840,3025258040,11656114940,8399781360,840527860,652509400,698082880,6839512360,8267228380,20],p [d4,M,bZ,bf,f8,i,e,o,l,B,bq,bl,be,fz,c,bs,bc] [-11553813887,10283385956,38310739068,2308286552,451686656,9214698504,12318090028,27421549452,10810652388,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,18072304954,44],p [dm,M,dp,bf,hu,i,e,o,l,B,bq,bl,be,c,b9,bs,bc] [-3151040151,3266512068,9216510684,629532696,28230416,2513099592,1357685964,7478604396,1434182884,5039868816,391505640,418849728,5433127158,4103707416,1129216640,4928810442,12],p [dm,M,dp,bf,gS,i,e,o,l,B,bq,bl,be,c,b9,bs,bc] [-3151040151,3266512068,10345727324,629532696,14115208,2513099592,3616119244,7478604396,2563399524,5039868816,391505640,418849728,5433127158,4103707416,564608320,4928810442,12],p [d4,F,bZ,bf,jx,xS,i,e,o,B,bq,bl,be,c,bT,bs,bc] [-10503467170,13232082040,25479411920,2098442320,433551061,131057259,8376998640,9616829680,30852201220,16799562720,1305018800,1396165760,4878341820,13679024720,8267228380,3197286100,40],p [dm,M,dp,bf,f7,hv,i,o,l,B,bq,bl,be,c,b9,bs,bc] [-26258667925,24958123960,72278635820,5246105800,1298380303,113140497,20942496600,64584513240,458024880,41998906800,3262547000,3490414400,45276059650,34197561800,16378017940,41073420350,100],p [d4,M,t,bZ,bf,f8,i,o,B,bq,bl,be,fz,c,ex,bs,bc] [-11553813887,5631778582,4651607374,32151694054,2308286552,451686656,9214698504,27421549452,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,6159045014,18072304954,44],p [dm,M,t,dp,bf,hu,i,e,o,B,bq,bl,be,c,b9,bs,bc] [-3151040151,1832329184,1434182884,9216510684,629532696,28230416,2513099592,1357685964,7478604396,5039868816,391505640,418849728,5433127158,4103707416,1129216640,4928810442,12],p [dm,M,t,dp,bf,gS,i,e,o,B,bq,bl,be,c,b9,bs,bc] [-3151040151,703112544,2563399524,10345727324,629532696,14115208,2513099592,3616119244,7478604396,5039868816,391505640,418849728,5433127158,4103707416,564608320,4928810442,12],p [d4,t,bZ,bf,jy,i,e,o,B,bq,bl,be,fz,c,ex,bs,bc] [-11553813887,10283385956,37783472636,2308286552,451686656,9214698504,11263557164,27421549452,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,527266432,18072304954,44],p [d4,F,bZ,bf,jz,i,o,B,bq,bl,be,fz,c,bT,bK,bs,bc] [-131293339625,125259027620,298529461380,26230529000,998159381,104712483000,370327682870,209994534000,16312735000,17452072000,101121270630,1068647714,170987809000,125418192360,66858190730,80108074130,500],p [dm,M,t,dp,bf,f7,i,e,o,B,bq,bl,be,c,b9,bs,bc] [-1050346717,798979168,289858188,3072170228,209844232,56460832,837699864,452561988,2492868132,1679956272,130501880,139616576,1811042386,1367902472,564608320,1642936814,4],p [d4,t,bZ,bf,f8,i,e,o,l,B,bq,bl,be,fz,c,bs,bc] [-11553813887,10283385956,38310739068,2308286552,451686656,9214698504,12318090028,27421549452,527266432,18479518992,1435520680,1535782336,19921466246,169382496,15046927192,18072304954,44],p [d4,F,bZ,bf,jA,i,o,B,bq,bl,be,fz,c,bT,bK,bs,bc] [-273090146420,219015347200,662464709920,54559500320,998159381,217801964640,788647712980,436788630720,33930488800,36300309760,251855673160,2701903748,355654642720,256078675080,152640004300,208148224440,1040],p [d4,bZ,bf,jv,i,e,o,l,B,bq,bl,be,f9,c,bT,bs,bc] [-5251733585,22284442240,1049221160,238618407,4188499320,5893437220,18580346080,6608919575,8399781360,652509400,698082880,9055211930,43685753,6839512360,5444186780,8214684070,20],p [d4,M,bZ,bf,f8,i,e,o,l,B,bq,bl,be,f9,c,bs,bc] [-5251733585,5444186780,18183892740,1049221160,197612912,4188499320,7908893140,12464340660,6107309580,8399781360,652509400,698082880,9055211930,84691248,6839512360,8214684070,20]]
@[reducible] def c27:List FQ.C:=[p [d4,F,bZ,bf,jx,i,e,o,B,bq,bl,be,f9,c,bT,bs,bc] [-5251733585,7708184845,12739705960,1049221160,238618407,4188499320,6992702490,15644529375,8399781360,652509400,698082880,1347027085,43685753,6839512360,5444186780,506499225,20],p [d4,t,bZ,bf,f8,i,e,o,B,bq,bl,be,f9,c,ex,bs,bc] [-5251733585,5444186780,17520769940,1049221160,197612912,4188499320,6582647540,12464340660,8399781360,652509400,698082880,9055211930,84691248,6839512360,663122800,8214684070,20],p [d4,t,bZ,bf,jy,i,e,o,B,bq,bl,be,f9,c,ex,bs,bc] [-5251733585,5444186780,17520769940,1049221160,197612912,4188499320,6582647540,12464340660,8399781360,652509400,698082880,9055211930,84691248,6839512360,663122800,8214684070,20],p [d4,F,bZ,bf,jz,i,o,B,bq,bl,be,f9,c,bT,bK,bs,bc] [-99782938115,94341942820,227737308820,19935202040,715855221,79581487080,291280597950,159595845840,12397678600,13263574720,77707083850,1068647714,129950734840,103439548820,58079029410,61737054510,380],p [d4,F,bZ,bf,jA,i,o,B,bq,bl,be,f9,c,bT,bK,bs,bc] [-210069343400,168473344000,509588238400,41968846400,715855221,167539972800,630553543140,335991254400,26100376000,27923315200,193735133200,2701903748,273580494400,217767471200,135081681660,160114018800,800],p [d4,t,bZ,bf,f8,i,e,o,l,B,bq,bl,be,f9,c,bs,bc] [-5251733585,5444186780,18183892740,1049221160,197612912,4188499320,7908893140,12464340660,663122800,8399781360,652509400,698082880,9055211930,84691248,6839512360,8214684070,20],p [d4,jr,F,M,bZ,bf,o,B,df,bq,hs,ht,qw,c,ex,bK,bc] [-4437595922,551450805,11118412674,14890003822,1778432887,1259065392,1938064820,10079737632,5026199184,783011280,837699456,551450805,42026393,8207414832,17915380271,5051545948,24],p [jr,F,M,bZ,bf,i,o,B,bq,hs,xU,ht,qw,c,ex,bK,bc] [551450805,11118412674,14890003822,1778432887,1259065392,5026199184,1938064820,10079737632,783011280,837699456,4437595922,551450805,42026393,8207414832,17915380271,5051545948,24],p [g4,bf,b6,g,i,B,ej,eu,bl,gT,js,c,w,d8,x,y1,bc] [141152080,52461058,32625470,405320645,209424966,419989068,1556346324,141152080,34904144,340912873,28230416,341975618,1695153956,2179563357,909178636,70895271,1],p [y7,t,z,W,b6,g,f,b,j,df,N,qC,eQ,c,d8,bg] [34904144,238816193,1036554967,419782796,52461058,1113935604,209424966,28230416,42026393,1399754648,32625470,905521193,419989068,341975618,485738397,1],p [dz,z,W,b6,ya,g,f,b,df,N,bW,be,qC,eQ,c,bt,bg] [647651196,4146219868,43791172,209844232,161912799,3500477644,837699864,112921664,6894320984,130501880,139616576,168105572,4269735968,1679956272,720251276,3242082456,4],p [qE,fY,dz,z,g,f,d,b,df,N,bW,be,eQ,c,qF,bt,bg] [-161912799,43791172,647651196,4190011040,7814004784,837699864,209844232,112921664,2580793844,130501880,139616576,168105572,1679956272,720251276,4225944796,3285873628,4],p [bY,fa,dz,z,g,f,V,B,b,j,yf,e9,dV,yg,yh,c,bg] [1662553612,-323825598,323825598,2073109934,1761186615,418849932,2436797996,839978136,56460832,84052786,69808288,10947793,2123920191,65250940,104922116,360125638,2],p [g6,bY,dz,z,b6,g,f,U,l,B,b,bv,qR,yz,c,D,bg] [-161912799,3325107224,647651196,4190011040,209844232,7814004784,837699864,130501880,4225944796,1679956272,112921664,139616576,4269735968,168105572,720251276,3285873628,4],p [rb,hd,y,bd,g,i,d,bN,e,j,dN,br,gn,eC,c,x,b7] [882258060,15157189488,12606172056,5902735640,9924186498,1183615380,3000,9254453848,5347827704,822041970,22844563476,1165796760,1150219713,3967717260,4680399114,5653734450,30],p [bU,hF,z,bd,W,g,i,d,br,BK,BL,eC,c,dr,x,er,b7] [54802798,463348236,2327698212,54802798,1016138734,2971246848,78907692,200,77719784,58817204,276678405,264514484,1152438078,497987700,2186462808,2168388688,2],p [bU,hF,z,bd,W,g,i,d,fe,br,dh,eC,c,dr,x,er,b7] [54802798,463348236,2327698212,54802798,1016138734,2971246848,78907692,200,58817204,77719784,276678405,264514484,1152438078,497987700,2186462808,2168388688,2],p [bX,y,t,W,ga,d,b,j,dN,rc,h,bS,f2,c,BN,x,b7] [470215304,736326079,542351776,1534097616,116579676,300,396771726,82204197,3908643220,88225806,118361538,19051477,1263099124,992331038,1263099124,565373445,3],p [bX,y,t,W,d,U,b,j,dN,rd,h,bS,f2,c,BQ,x,b7] [470215304,736326079,542351776,1534097616,300,116579676,396771726,82204197,3908643220,88225806,118361538,19051477,1263099124,992331038,1263099124,565373445,3],p [bX,y,t,W,d,b,j,dN,re,h,bS,jR,f2,c,BS,x,b7] [470215304,736326079,542351776,1534097616,300,396771726,82204197,3908643220,116579676,118361538,19051477,88225806,1263099124,992331038,1263099124,565373445,3],p [BW,y,z,W,da,g,d,j,jP,e9,h,bS,f2,eC,BX,c,b7] [176451612,1002436854,1288896009,648552333,2419642899,841702374,600,164408394,1556093652,1107725221,236723076,508318258,762514188,793543452,233159352,2454877380,6],p [fd,b1,y,bd,fg,e0,A,i,d,bN,e,b,j,dN,br,D0,b7] [1057760484,-3329799603,1987210932,1180547128,1491808527,1130746890,791390478,236723076,600,1018505585,3456459184,793543452,164408394,4372092654,233159352,176451612,6],p [hH,b1,y,bd,A,i,d,bN,e,b,j,dN,br,hJ,D2,x,b7] [1246218299,-5952355020,3494873452,1180547128,37559218,236723076,600,4771807892,4964121704,793543452,164408394,9617203488,233159352,176451612,4868195204,1130746890,6],p [hH,b1,y,g,d,b,j,dY,eu,dN,br,hJ,c,w,bt,x,b7] [1265664631,-5052396496,4202057352,3308062166,1000,1322572420,274013990,394538460,5052396496,6292282072,388598920,294086020,1560133038,184969312,5902735640,1884578150,10]]
@[reducible] def c28:List FQ.C:=[p [hH,hg,dk,b1,y,g,i,d,b,j,dN,br,hJ,c,D,x,b7] [1265664631,-5052396496,184969312,-5052396496,4202057352,3308062166,394538460,1000,1322572420,274013990,6292282072,388598920,294086020,1560133038,5902735640,1884578150,10],p [rf,b1,D9,bd,e0,ga,A,i,d,bN,e,b,j,dN,fD,Db,b7] [3732838875,-15306409344,1981609620,4722188512,10484620356,932637408,7139983776,946892304,2400,99600476,5876993008,3174173808,657633576,21462792480,705806448,5961632796,24],p [rf,bP,b1,y,z,bd,ga,g,d,l,b,j,fD,Dc,h,c,b7] [1273843259,726129192,-3068195232,5554997080,5299574144,3068195232,699478056,15271498350,1800,1351715954,2380630356,493225182,529354836,10043530768,710169228,4816945622,18],p [rg,bP,b1,y,z,bd,g,d,U,e,b,j,rj,Dl,h,c,b7] [1273843259,726129192,-3068195232,5554997080,6651290098,3068195232,16623214304,1800,699478056,1351715954,2380630356,493225182,529354836,10043530768,710169228,4816945622,18],p [b1,bd,g,d,bN,b,dN,br,d0,dh,bJ,gX,c,w,x,Dn,b7] [-14650242480,913126148,14918909034,600,14559158302,793543452,27012978408,233159352,176451612,2145302367,164408394,420910500,3457314234,9282793084,308704920,29047011456,6],p [bP,b1,d3,rk,z,d,b,br,d0,dh,bJ,rl,d2,jS,w,D,b7] [28912519352,34909872748,11179934266,10915257788,2912764018,1000,1322572420,388598920,294086020,3575503945,274013990,7752662048,5762190390,701517500,14080434702,3162595740,10],p [bP,b1,d3,bU,z,d,b,br,d0,dh,bJ,d2,Dp,w,D,rm,b7] [4432845343304,5233769068920,1624764156148,60585220846,1754699137954,121800,161089320756,47331348456,35819677236,820700541633,59778275926,701834789502,191058319276,315072466142,121170441692,86988592790,1218],p [ep,bP,b1,bU,gc,z,d,b,br,d0,bJ,d2,jS,w,D,rm,b7] [66312095913,197219505168,59912766746,23437144001,812382078074,21655830301,20300,26848220126,7888558076,5969946206,7295124549,116972464917,21171367458,323306103715,46874288002,25169784553,203],p [bP,b1,Du,z,d,e,b,br,d0,gd,dH,dh,bJ,d2,jT,D,b7] [90026373536,789076920,280607000,67401126732,1600,40212008780,2116115872,621758272,470537632,28453273740,20587050556,23457077753,157815384,9219504624,82169365764,7866223184,16],p [ep,bP,b1,gc,g,d,l,b,br,d0,gd,bJ,d2,jS,w,D,b7] [832252923,2621060328,548027980,9049818004,12250815512,400,1059235016,529028968,155439568,117634408,1265038296,109605596,2304876156,280607000,6797279488,1265038296,4],p [bP,b1,d3,rk,z,d,b,br,d0,dh,bJ,gX,rl,d2,w,D,b7] [28912519352,34909872748,11179934266,10915257788,2912764018,1000,1322572420,388598920,294086020,3575503945,274013990,701517500,7752662048,5762190390,14080434702,4565630740,10],p [bP,b1,d3,bU,z,d,l,b,br,d0,gd,Dx,dh,d2,w,D,b7] [2281165040,2168388688,704528630,54802798,317599176,200,1135758154,264514484,77719784,58817204,1070941532,78907692,276678405,1152438078,3081040568,1022731744,2],p [bP,b1,d3,dy,z,d,b,br,d0,gf,dh,bJ,gX,c,w,D,b7] [12981408496,14396768976,4524909002,7457943554,6113761526,600,793543452,233159352,176451612,1897557444,2145302367,164408394,420910500,10915257788,4082157706,2739378444,6],p [bP,b1,d3,hf,d,b,eu,br,d0,dh,bJ,gX,d2,w,jT,bt,b7] [7142424280,9124743258,3062703878,2908351418,300,396771726,474389361,116579676,88225806,1554240876,82204197,210455250,1728657117,5097959616,1926358770,1369689222,3],p [ep,bP,b1,bU,gc,g,d,b,eu,br,d0,bJ,d2,w,bt,x,b7] [425039605,116797016,-322852584,35075875,3438133576,3354413631,200,264514484,456563074,77719784,58817204,19726923,1152438078,3398639744,983277898,243205140,2],p [bP,b1,dy,z,d,b,br,d0,gd,dH,dh,bJ,gX,c,w,bt,b7] [24652286828,1370069950,18463117926,16222814546,1000,1322572420,388598920,294086020,7687504742,4524909002,3575503945,274013990,701517500,24225308316,770384174,4565630740,10],p [bP,b1,bU,hP,g,d,b,br,d0,hQ,dh,c,DC,w,D,x,b7] [5099279560,2168388688,54802798,5298113312,643548636,200,264514484,77719784,58817204,78907692,276678405,1152438078,2113585890,3398639744,1022731744,322112832,2],p [bP,b1,d3,bU,d,l,b,br,d0,gd,hQ,dh,e4,d2,w,D,b7] [2281165040,2168388688,704528630,54802798,200,1453357330,264514484,77719784,58817204,1070941532,78907692,276678405,317599176,1152438078,3398639744,1022731744,2],p [bP,b1,d3,g0,z,d,b,br,d0,gf,dh,bJ,jU,d2,w,D,b7] [12981408496,14396768976,4524909002,10915257788,6113761526,600,793543452,233159352,176451612,1897557444,2145302367,164408394,420910500,3457314234,4082157706,2739378444,6],p [ep,bP,b1,dy,fE,z,d,b,br,d0,bJ,jU,c,w,D,jV,b7] [1633302855,4857623280,1475683910,20556048806,20009410790,533394835,500,661286210,194299460,147043010,295136782,983277898,23437144001,7963204525,1966555796,158129787,5],p [ep,bP,dy,g8,fE,d,b,br,d0,gf,bJ,jU,c,w,D,x,b7] [484629959,762502184,4972969678,274013990,4798922992,200,264514484,77719784,58817204,84491168,54802798,140303500,6125407756,3398639744,913126148,18410472,2],p [ep,bP,b1,bU,g8,fE,d,b,br,d0,rq,d2,w,D,x,jV,b7] [6425575943,510050272,-5654366790,1747436726,7401803516,50040311738,3100,4099974502,1204656652,911666662,1223069226,17862790209,52678916032,15852342032,4094755539,897993357,31],p [ep,bP,b1,dy,fE,z,d,b,br,d0,bJ,DK,c,w,D,jV,b7] [1633302855,4857623280,1475683910,20556048806,20009410790,533394835,500,661286210,194299460,147043010,295136782,983277898,23437144001,7963204525,1966555796,158129787,5],p [ep,bP,bU,dy,g8,DN,fE,z,d,b,br,d0,gf,c,w,D,b7] [265418767,762502184,54802798,1282771740,54802798,78907692,2168388688,639223104,200,264514484,77719784,58817204,961335936,2435209818,2759416640,1180547128,2]]
@[reducible] def c29:List FQ.C:=[p [bP,b1,d3,bU,g8,fE,z,d,b,br,d0,rq,dh,d2,w,D,b7] [5100160520,6920571420,2947747764,219211192,2141883064,1752983332,1659296436,800,1058057936,310879136,235268816,315630768,668467787,4609752312,11935262540,4090926976,8],p [ep,bP,dy,g8,DP,fE,z,d,b,br,d0,gf,bJ,c,w,D,b7] [309250584,762502184,3797055331,98634615,35075875,2694370492,507727653,200,264514484,77719784,58817204,786008668,19726923,4949493409,2890912091,983277898,2],p [ep,bP,b1,bU,gc,g,d,b,eu,br,d0,gd,hQ,c,w,bt,b7] [345321655,123279080,-319611552,54802798,2488000240,643548636,200,264514484,374414350,77719784,58817204,322112832,78907692,1152438078,3398639744,1022731744,2],p [bP,b1,bU,rh,z,d,b,br,d0,hQ,dH,dh,bJ,c,w,bt,b7] [929812944916,34443506434,10775613184,426492277850,250345290132,56600,74857598972,21994698872,16645268732,3396562236,161284453494,116168617815,4733578650,326139976074,711469757420,279965926252,566],p [bP,b1,hP,gH,g,d,b,br,d0,h,dh,eK,c,q,w,dg,b7] [3643327246,1440412531,1798917689,1166398541,1191576616,200,264514484,77719784,58817204,590273564,441086799,27401399,1152438078,511365872,3398639744,1543314171,2],p [bP,b1,t,gH,d,e,b,br,d0,h,dh,eK,c,q,x,DZ,b7] [108162520680,52175004880,69596659858,32815758040,1000,52603461138,1322572420,388598920,294086020,2951367820,20194610885,1935924684,5762190390,2556829360,34700336190,3597835378,10],p [bP,b1,hf,hP,F0,d,b,br,d0,h,dh,jW,c,q,w,jT,b7] [6209875116,2342435374,3931039488,4703529630,109605596,400,529028968,155439568,117634408,1180547128,749985749,2342435374,2304876156,1022731744,4454844114,1663360524,4],p [bP,b1,hf,hP,gc,g,d,b,br,d0,h,jW,eK,c,q,w,b7] [1878980050,558238933,191534256,916744091,1764347196,623126730,200,264514484,77719784,58817204,590273564,284224943,27401399,1152438078,511365872,3114414801,2],p [bP,hg,dk,b1,t,i,d,b,br,d0,dh,eK,c,D,x,bA,b7] [7332146360,1700277934,-12719917480,2522319904,1723383464,236723076,600,793543452,233159352,176451612,1323260397,82204197,3457314234,3541641384,1130746890,5298113312,6],p [ep,bP,b1,gc,g,d,bN,b,br,d0,h,hj,d2,q,w,x,b7] [853375715,259966072,-632519148,6942197252,6880141308,400,84491168,529028968,155439568,117634408,1180547128,54802798,2304876156,1022731744,7893335448,2945943180,4],p [bP,b1,d3,t,z,d,e,b,br,d0,h,dh,fU,fV,c,q,b7] [11716370200,16294326420,5789947298,662018434,13133093612,600,3599192814,793543452,233159352,176451612,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,6],p [bP,b1,d3,z,d,e,b,br,d0,h,dh,fU,fV,c,q,x,b7] [11716370200,16294326420,5789947298,13795112046,600,3599192814,793543452,233159352,176451612,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,662018434,6],p [bP,b1,d3,bU,t,z,bd,W,d,b,fe,br,gY,bJ,c,bA,b7] [21679974600,23852868986,8222070757,315682875,2999867739,6033224497,2016737695,2799287997,1800,2380630356,529354836,699478056,3910444101,177542307,10371942702,4184659942,18],p [bP,b1,t,z,d,e,b,fe,br,h,gY,jW,eK,c,q,bA,b7] [7332146360,2522319904,1153852420,2269808978,600,9319361612,793543452,176451612,233159352,1770820692,1323260397,1700277934,82204197,3457314234,1534097616,3597835378,6],p [bP,b1,t,W,d,b,fe,br,h,dH,gY,hj,c,q,x,bA,b7] [7332146360,-822041970,3423661398,713724010,600,793543452,176451612,233159352,1413958687,1672180937,1323260397,82204197,3457314234,1177235611,1074552896,1925654441,6],p [bP,b1,d3,t,z,d,e,b,fe,br,h,gY,fU,fV,c,q,b7] [11716370200,16294326420,5789947298,662018434,13133093612,600,3599192814,793543452,176451612,233159352,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,6],p [bP,b1,d3,z,d,e,b,fe,br,h,gY,fU,fV,c,q,x,b7] [11716370200,16294326420,5789947298,13795112046,600,3599192814,793543452,176451612,233159352,1770820692,2145302367,1897557444,164408394,3457314234,1534097616,662018434,6],p [F1,b1,dF,d3,y,bd,e0,g,i,d,j,br,fD,h,c,bA,b7] [-1556357628,795649366,-2380630356,1907386415,1522456307,3441655624,1484854255,5565923041,560190588,1800,493225182,699478056,529354836,149978640,5879777885,3779214956,18],p [jX,b1,y,bd,e0,g,A,i,d,bN,e,j,br,fD,d1,F2,b7] [-21521991056,-15157189488,6952437606,5902735640,5653734450,8950851162,973335336,1183615380,3000,3600719398,5347827704,822041970,1165796760,882258060,1322572420,3796993893,30],p [F3,jX,d3,y,bd,e0,ga,g,i,d,e,j,fD,d1,c,bA,b7] [447817563,-4422531472,4622588036,4491742874,9444377024,4423387084,1865274816,15007692138,1893784608,4800,1588474256,1315267152,1411612896,2116115872,14319996830,9512732814,48],p [jX,b1,d3,bU,z,bd,i,d,br,fD,F4,d1,h,c,x,bA,b7] [8345166176,11295010212,4440452354,328816788,11175387162,2355163638,464550225,1200,466318704,352903224,1660070430,529028968,8895927,6914628468,8667611800,1715321916,12],p [b1,d3,y,bd,e0,g,i,d,j,br,fD,h,F5,eC,c,bA,b7] [795649366,1907386415,1522456307,3441655624,1484854255,5565923041,560190588,1800,493225182,699478056,529354836,149978640,1556357628,824272728,5879777885,3779214956,18],p [F,M,t,ba,f,e,b,bD,bb,bE,h,hE,c,q,bp,gG,b8] [3989889372,12534298272,2804091124,651332616,1200,3183803020,2854110492,3882522017,265500684,165935328,2032983858,111886904,4980627852,3715027734,12534490272,12534490272,12],p [F,e2,r,ba,i,f,e,V,b,bD,bb,bE,hh,c,bT,bQ,b8] [3292925718,281364518,1935419570,217110872,334413940,400,2626366496,3018150232,951370164,436111323,88500228,55311776,55943452,1660209284,1122163556,2798883858,4]]
@[reducible] def c30:List FQ.C:=[p [M,r,ba,fW,f,e,o,l,b,bD,bb,bE,h,c,q,bp,b8] [1122163556,5297032464,217110872,55943452,400,3885904404,1329963124,3708306072,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4],p [F,t,r,ba,fX,i,f,e,o,V,b,bD,bb,bE,c,bp,b8] [3008202684,3294516,821556304,217110872,55943452,334413940,400,951357452,559498520,2448704164,951370164,436111323,88500228,55311776,1660209284,1678303560,4],p [F,t,e2,r,ba,dT,i,f,l,b,bD,bb,bE,h,c,bQ,b8] [1609680384,1122163556,839151780,1184965358,217110872,55943452,160243722,400,83755794,951370164,436111323,88500228,55311776,174170218,1660209284,2433763546,4],p [F,t,r,ba,ev,f,e,o,b,bD,bb,bE,h,c,q,bp,b8] [1751959292,3366490668,9177883152,651332616,27971726,1200,5091810436,5594537200,2854110492,1308333969,265500684,165935328,3599592514,4980627852,2596350694,1118869040,12],p [F,t,r,ba,f3,f,e,o,b,bD,bb,bE,h,c,q,bp,b8] [633090252,3366490668,10296752192,651332616,13985863,1200,5091810436,6713406240,2854110492,1308333969,265500684,165935328,4718461554,4980627852,3715219734,559434520,12],p [r,ba,f4,f,o,l,b,bD,bb,bE,h,e1,c,q,bT,bQ,b8] [37744797810,2171108720,418752261,4000,35742902360,4305196675,9513701640,4361113230,885002280,553117760,17838506020,140682259,16602092840,14494366620,8407990380,3970946110,40],p [F,r,ba,f5,f,o,b,bD,bb,bE,h,e1,c,q,bT,dg,b8] [8591621720,24965653480,2171108720,418752261,4000,35526325860,9513701640,4361113230,885002280,553117760,9246884300,140682259,16602092840,5902744900,8407990380,8257371155,40],p [F,r,ba,ek,f,o,b,bD,bb,bE,h,e1,c,q,bT,dg,b8] [17183243440,49931306960,4342217440,418752261,8000,62677606500,19027403280,8722226460,1770004560,1106235520,18493768600,700116779,33204185680,11805489800,8440935540,18608503615,80],p [F,r,ba,eM,f,o,b,bD,bb,bE,h,e1,c,q,bT,dg,b8] [64220586400,153901702400,14112206680,418752261,26000,218358550260,61839060660,28347235995,5752514820,3595265440,51729702730,1123810814,107913603460,29992796630,50464414860,50532270550,260],p [F,r,ba,eN,f,o,b,bD,bb,bE,h,e1,c,q,bT,dg,b8] [120282704080,349519148720,30395522080,418752261,56000,480618471600,133191822960,61055585220,12390031920,7743648640,129456380200,2807056148,232429299760,82638428600,100961774880,119790718780,560],p [t,r,ba,fW,f,o,l,b,bD,bb,bE,h,c,q,bp,bQ,b8] [1122163556,3354080262,217110872,55943452,400,1329963124,643190314,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,1942952202,4],p [t,r,ba,fq,fX,f,o,b,bD,bb,bE,h,c,q,bp,dg,b8] [25407602480,71189386760,5427771800,1266261979,132324321,10000,63867290520,23784254100,10902783075,2212505700,1382794400,44596265050,41505232100,36235916550,16632349420,24554587940,100],p [F,t,r,ba,dT,f,o,b,bD,bb,bE,h,e1,c,q,dg,b8] [15068618,562729036,3059294384,217110872,27971726,400,2993198066,951370164,436111323,88500228,55311776,1768781984,27971726,1660209284,1434368044,895254616,4],p [t,r,ba,ev,f,e,o,b,bD,bb,bE,h,c,q,bp,dg,b8] [3366490668,9177883152,651332616,27971726,1200,1587891852,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,1751959292,12],p [t,r,ba,f3,f,e,o,b,bD,bb,bE,h,c,q,bp,dg,b8] [3366490668,10296752192,651332616,13985863,1200,3825629932,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,559434520,633090252,12],p [F,r,ba,g,i,f,e,V,b,bD,bb,bE,e1,c,f6,x,b8] [3567701204,821556304,217110872,1675009044,334413940,400,2067059976,3567701204,951370164,436111323,88500228,55311776,55943452,1660209284,1678303560,839087780,4],p [M,e2,r,ba,f,e,o,b,bD,bb,bE,h,hk,c,q,bK,b8] [1122163556,839151780,3618728904,217110872,400,1648166324,1122227556,951370164,436111323,88500228,55311776,1783850602,55943452,1660209284,1449436662,487452828,4],p [r,ba,f4,f,e,o,l,b,bD,bb,bE,h,dx,c,q,bT,b8] [89058778200,4342217440,978186781,8000,24324719980,71485804720,28510277585,19027403280,8722226460,1770004560,1106235520,35677012040,140682259,33204185680,28988733240,21036448530,80],p [M,r,ba,fq,f,e,o,l,b,bD,bb,bE,h,c,q,bp,b8] [1122163556,3059294384,217110872,55943452,400,529297284,2448832164,351698952,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4],p [F,M,r,ba,dT,i,f,V,l,b,bD,bb,bE,dx,c,bQ,b8] [26937153804,10665495556,4643101138,2388219592,447547616,3678553340,4400,14629594364,4873595050,10465071804,4797224553,973502508,608429536,167830356,18262302124,33484613246,44],p [F,M,r,ba,ev,i,f,e,V,l,b,bD,bb,bE,c,bp,b8] [7346496492,3366490668,9177883152,651332616,27971726,1003241820,1200,16280884836,3989889372,8961027868,2854110492,1308333969,265500684,165935328,4980627852,1118869040,12],p [F,M,r,ba,f3,i,f,V,l,b,bD,bb,bE,c,bp,bQ,b8] [7346496492,3366490668,1037440734,651332616,13985863,1003241820,1200,3989889372,820585450,2854110492,1308333969,265500684,165935328,4980627852,559434520,9259311458,12],p [F,r,ba,f5,jG,f,e,o,b,bD,bb,bE,h,c,q,bT,b8] [13331936400,24965653480,2171108720,418752261,140682259,4000,9480629360,30786011180,9513701640,4361113230,885002280,553117760,4506569620,16602092840,1162430220,8407990380,40],p [M,t,r,ba,fq,f,e,o,b,bD,bb,bE,h,c,q,bp,b8] [770464604,351698952,3059294384,217110872,55943452,400,529297284,2448832164,951370164,436111323,88500228,55311776,1783850602,1660209284,1449436662,559434520,4]]
@[reducible] def c31:List FQ.C:=[p [t,r,ba,dT,f,e,o,b,bD,bb,bE,h,dx,c,q,bQ,b8] [10665495556,37372155448,2388219592,447547616,4400,11583801012,26937153804,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,755558936,44],p [M,t,r,ba,ev,f,e,o,b,bD,bb,bE,h,c,q,bp,b8] [1751959292,1614531376,9177883152,651332616,27971726,1200,1587891852,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,12],p [M,t,r,ba,f3,f,e,o,b,bD,bb,bE,h,c,q,bp,b8] [633090252,2733400416,10296752192,651332616,13985863,1200,3825629932,7346496492,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,559434520,12],p [t,r,ba,ek,f,e,o,l,b,bD,bb,bE,h,dx,c,q,b8] [10665495556,38127714384,2388219592,447547616,4400,13094918884,26937153804,755558936,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,44],p [F,r,ba,eM,f,o,b,bD,bb,bE,h,dx,c,q,bT,bK,b8] [126959007120,292506932880,27138859000,978186781,50000,369424217870,118921270500,54513915375,11062528500,6913972000,96022318130,1123810814,207526160500,54220575630,129032336360,67785468230,500],p [F,M,r,ba,fW,f,e,l,b,bD,bb,bE,h,c,q,bp,b8] [1329963124,1122163556,5297032464,217110872,55943452,400,6545830652,5038269196,951370164,436111323,88500228,55311776,453887478,1660209284,119473538,559434520,4],p [t,r,ba,dT,f,e,o,l,b,bD,bb,bE,h,dx,c,q,b8] [10665495556,38127714384,2388219592,447547616,4400,13094918884,26937153804,755558936,10465071804,4797224553,973502508,608429536,19622356622,167830356,18262302124,15943803282,44],p [F,r,ba,eN,f,o,b,bD,bb,bE,h,dx,c,q,bT,bK,b8] [17183243440,49931306960,4342217440,75245137,8000,60492385380,19027403280,8722226460,1770004560,1106235520,18493768600,215927396,33204185680,11805489800,20283997160,11869008780,80],p [F,M,r,ba,fW,f,l,b,bD,bb,bE,h,c,q,bp,bQ,b8] [1329963124,1122163556,2024117138,217110872,55943452,400,1765353870,951370164,436111323,88500228,55311776,453887478,1660209284,119473538,559434520,3272915326,4],p [r,ba,f4,f,e,o,l,b,bD,bb,bE,h,dn,c,q,bT,b8] [65387261060,3256663080,698469521,6000,16133306100,56427998720,18393210185,14270552460,6541669845,1327503420,829676640,26757759030,140682259,24903139260,21741549930,16832453340,60],p [F,M,r,ba,fX,i,f,e,o,V,b,bD,bb,bE,c,bp,b8] [3004908168,3294516,821556304,217110872,55943452,334413940,400,944768420,562793036,2442115132,951370164,436111323,88500228,55311776,1660209284,1678303560,4],p [M,r,ba,dT,f,e,o,l,b,bD,bb,bE,h,dn,c,q,b8] [5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,6373829550,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20],p [M,r,ba,ev,f,e,o,l,b,bD,bb,bE,h,c,q,bp,b8] [3366490668,9177883152,651332616,27971726,1200,1587891852,7346496492,1614531376,2854110492,1308333969,265500684,165935328,5351551806,4980627852,4348309986,1118869040,12],p [F,r,ba,f5,i,f,e,o,b,bD,bb,bE,h,dn,c,bT,b8] [23514961075,37448480220,3256663080,698469521,1773411145,6000,21255056990,46882428065,14270552460,6541669845,1327503420,829676640,3242797955,140682259,24903139260,16832453340,60],p [t,r,ba,dT,f,e,o,b,bD,bb,bE,h,dn,c,q,bQ,b8] [5610817780,17330632750,1085554360,195802082,2000,6714808080,12244160820,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,763011770,20],p [t,r,ba,ek,f,e,o,l,b,bD,bb,bE,h,dn,c,q,b8] [5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,763011770,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20],p [F,r,ba,eM,f,o,b,bD,bb,bE,h,dn,c,q,bT,bK,b8] [95589796760,223204317640,20625532840,698469521,38000,291101465070,90380165580,41430575685,8407521660,5254618720,73876010430,1123810814,157719881980,42106686130,106605537820,59158869390,380],p [t,r,ba,dT,f,e,o,l,b,bD,bb,bE,h,dn,c,q,b8] [5610817780,18093644520,1085554360,195802082,2000,8240831620,12244160820,763011770,4756850820,2180556615,442501140,276558880,8919253010,83915178,8301046420,7247183310,20],p [F,r,ba,eN,f,o,b,bD,bb,bE,h,dn,c,q,bT,bK,b8] [171832434400,499313069600,43422174400,698469521,80000,629755504340,190274032800,87222264600,17700045600,11062355200,184937686000,2807056148,332041856800,118054898000,224432711200,137043916460,800],p [bU,F,bd,r,ba,f,e,o,l,b,bD,bb,bE,dV,bJ,c,b8] [28283419,10045760,446300844,7296035472,217110872,400,8347008268,1086115917,2244319528,951370164,769278491,88500228,55311776,686336151,83603485,1660209284,4],p [bU,M,y,hR,e2,ba,f,b,bb,dD,h,ee,c,q,w,x,b8] [335660712,2209273652,3171181288,26070266240,13202963476,651332616,1200,2854110492,265500684,165935328,5351551806,4483098811,1809446564,4348309986,5240366316,13979253280,12],p [y,hR,e2,ba,g,f,b,bb,dD,h,ee,e1,c,q,w,x,b8] [2499859864,31440837632,13202963476,651332616,2489976316,1200,2854110492,265500684,165935328,5351551806,4483098811,167830356,2480767988,4348309986,10134925664,15685035864,12],p [y,hR,e2,ba,g,f,b,bb,dD,h,ee,dx,c,q,w,x,b8] [3059294384,34238010232,10405790876,651332616,1371107276,1200,2854110492,265500684,165935328,5351551806,5462109221,167830356,1921333468,4348309986,7897187584,15685035864,12],p [y,hR,e2,ba,g,f,b,bb,dD,h,ee,dn,c,q,w,x,b8] [1206242968,11226191904,3655075132,217110872,84079412,400,951370164,88500228,55311776,1783850602,1867322617,55943452,453966316,1449436662,1886483168,5228345288,4]]
@[reducible] def c32:List FQ.C:=[p [ba,g,f,b,ej,eu,bb,dD,fF,ee,bJ,c,Fb,w,d8,x,b8] [217110872,1563122140,400,951370164,6204807420,559434520,88500228,55311776,1329963124,61628533,111886904,1660209284,113133676,6711455040,8653639584,3618664904,4],p [ba,dL,g,f,b,eu,bb,dD,jZ,bJ,rr,c,w,bt,x,fA,b8] [108555436,4991801354,116579508,200,475685082,279717260,44250114,27655888,197059657,55943452,56566838,830104642,3355727520,1337549758,2474314014,4326819792,2],p [ba,dL,g,f,b,eu,bb,dD,l0,fF,bJ,rr,c,w,bt,fA,b8] [217110872,5034974680,5181787044,400,951370164,559434520,88500228,55311776,843037693,4948628028,111886904,113133676,1660209284,6711455040,2675099516,8653639584,4],p [y,t,W,dW,i,d,j,dE,dq,h,ee,rs,gg,eD,c,x,bL] [646808448,661936216,3462285032,217110872,281705854,400,111886904,6587110208,88500228,52708086,1447746727,4214509652,55311776,951370164,1013400836,5508042548,4],p [Fm,y,t,W,dW,rx,g,i,d,j,rt,dq,eD,c,dr,x,bL] [2372600556,646808448,556520044,3567701204,217110872,51078563,4109093480,334413940,400,111886904,55311776,88500228,951370164,1013400836,1841909096,3135441992,4],p [ef,bX,y,da,g,i,d,b,j,hU,hV,hW,c,w,bK,gF,bL] [698319815,-374461787,10500,891925301,319601282,83603485,100,237842541,27971726,22125057,13827944,54277718,415041821,1677821760,485085336,485074836,1],p [ef,bX,gL,y,i,d,e,b,j,hU,bS,hV,hW,D,x,bK,bL] [698319815,455621855,1141493568,415052321,83603485,100,490936112,237842541,27971726,22125057,127147647,13827944,54277718,891925301,1084378936,292631701,1],p [ef,bX,t,d,b,j,ej,dY,dV,hU,hV,hW,c,w,d8,x,bL] [698319815,110623549,165484054,100,237842541,27971726,1377031637,83603485,891925301,22125057,13827944,54277718,415052321,1512379706,485106336,1377010637,1],p [ef,dk,bX,y,g,i,d,b,j,je,hU,hV,hW,c,D,x,bL] [698319815,1031055312,-51078563,161702112,888143359,83603485,100,237842541,27971726,1053627413,22125057,13827944,54277718,253350209,891925301,323383224,1]]
@[reducible] def c33:List FQ.C:=[p [d5,gb,rn,t,z,b3,W,b0,g,i,d,j,bM,jY,ed,d6,b4] [1659267,69487460,108601204,3827218499,385445435,1659267,2676727827,212295936,5789704749,135003600,400,101911349,3456519644,3031067036,2675068560,232536632,4],p [gb,rn,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,bM,gn,d6,b4] [347437300,543006020,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,579767521,1162683160,20],p [gb,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,bM,db,gn,d6,b4] [347437300,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,543006020,1122773541,1162683160,20],p [O,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,bM,de,db,d6,b4] [2165085441,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,12644458052,347437300,543006020,1162683160,20],p [O,dF,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,de,db,eE,b4] [2165085441,-1162683160,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,347437300,543006020,12644458052,20],p [O,eS,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,de,db,d1,b4] [6495256323,-36770690996,33168818148,26112051876,13408528140,3184439040,31683049692,26112051876,2025054000,6000,19760290008,14490970224,5756792520,1553559240,1042311900,1629018060,1162683160,60],p [O,fJ,y,b3,b0,g,A,i,d,bR,e,l,j,de,db,l5,h0,b4] [2165085441,11056272716,8704017292,4469509380,1061479680,10561016564,8704017292,675018000,2000,6586763336,4830323408,1918930840,517853080,347437300,543006020,11481774892,1162683160,20],p [d5,fK,t,z,b3,W,b0,g,i,d,db,g9,h1,d6,dr,er,b4] [103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,108601204,852988253,69487460,232536632,1893617476,4254003224,4],p [d5,fK,t,z,b3,W,b0,g,i,d,dv,db,l7,d6,dr,er,b4] [103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,69487460,108601204,644525873,232536632,1893617476,4254003224,4],p [d5,fK,t,z,b3,W,b0,g,i,d,de,db,dw,d6,dr,er,b4] [103570616,373805688,3555324160,861162472,103570616,2370993780,212295936,8540411224,135003600,400,69487460,108601204,644525873,232536632,1893617476,4254003224,4],p [y,z,W,g,A,i,d,U,b,j,bM,h2,h3,h,bS,e8,l8,b4] [1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,318443904,348804948,155355924,7867041554,162901806,104231190,141986408,193423993,2764068179,2764068179,6],p [y,z,W,g,A,i,d,b,j,bM,eT,eU,h4,h,bS,e8,l9,b4] [1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,348804948,155355924,7867041554,162901806,318443904,104231190,141986408,193423993,2764068179,2764068179,6],p [y,z,W,g,A,i,d,b,j,bM,eT,eU,h,bS,ff,e8,la,b4] [1312153923,575679252,3738585626,1532729678,1312153923,60518992,600,348804948,155355924,7867041554,162901806,318443904,141986408,193423993,104231190,2764068179,2764068179,6],p [e7,J,y,z,b3,fg,dj,A,i,d,U,e,b,j,bM,db,lk,b4] [849015335,-2627252790,839449038,2117137082,893901876,2079991234,1733350914,4306150866,135003600,400,212295936,6411187738,232536632,103570616,3128351472,108601204,69487460,4],p [gp,J,ll,dj,b0,g,A,i,d,bR,b,j,bM,h2,eB,lm,D,b4] [847993475,-4314264878,4393504864,3445525514,424591872,887125320,6891051028,270007200,800,868739364,465073264,207141232,4376221540,217202408,138974920,4213097850,5363411256,8],p [gp,bk,J,y,z,b3,b0,g,A,d,l,b,j,h2,eB,lp,h,b4] [595373731,1555065468,-2411698428,3815055308,3001233424,2411698428,636887808,13559908564,3815055308,1200,5186900416,697609896,310711848,325803612,208462380,7036775336,405010800,12],p [j0,J,y,b3,dj,g,A,i,d,U,e,l,b,j,bM,ea,bm,b4] [2165085441,-11056272716,2117253956,4469509380,6586763336,3974253228,15290780628,675018000,2000,1061479680,4830323408,8505694176,1162683160,517853080,11481774892,543006020,347437300,20],p [es,J,y,b0,g,A,d,e,l,b,j,dY,eW,bM,e3,eT,bt,b4] [2165085441,-11056272716,8704017292,1061479680,10561016564,8704017292,2000,360814028,1918930840,1162683160,517853080,675018000,11056272716,11481774892,347437300,543006020,13408528140,20],p [es,eX,dk,J,y,z,b0,g,A,i,d,b,j,bM,e3,eT,D,b4] [2165085441,-11056272716,-2279744868,-11056272716,8704017292,1918930840,1061479680,12479947404,8704017292,675018000,2000,1162683160,517853080,11481774892,347437300,543006020,13408528140,20],p [dS,bk,J,bH,b3,d,U,bR,b,j,dG,dv,d9,gu,w,x,b4] [-2324680923,777093764,15108629496,8954656888,2344196628,1200,636887808,9917408040,697609896,209459148,325803612,208462380,101252700,17490619452,18328956456,6878340560,12],p [dS,bk,J,gv,g,d,U,l,b,dG,dv,d9,j4,w,D,tb,b4] [13210439275,48078597360,13408528140,177605367860,202068007024,4000,2122959360,17246389820,2325366320,1086012040,694874600,2681705628,9376786512,68910510280,18753573024,1645999468,40],p [dS,bk,J,z,d,U,e,b,dG,dv,dA,dH,d9,j4,j5,D,b4] [-17159464211,65738288424,1035706160,49656203348,800,424591872,35874101292,465073264,217202408,138974920,18145640908,14853641972,207141232,558557728,56853130436,4409114392,8],p [dS,bk,J,gv,g,d,U,l,b,dG,dv,dA,d9,j4,w,D,b4] [703794127,3161860268,517853080,8707539712,12306003256,400,212295936,2547638716,232536632,108601204,69487460,1645999468,103570616,279278864,6891051028,2204557196,4],p [dS,bk,J,z,d,U,e,b,j,dG,dv,dA,dH,d9,j5,D,b4] [-6965151173,26166451476,168754500,20673828572,400,212295936,13782777544,232536632,69819716,108601204,69487460,8269893720,5925697092,33750900,24761030128,2344196628,4]]
@[reducible] def c34:List FQ.C:=[p [dS,bk,J,gv,g,d,U,l,b,dG,dv,dA,d9,tc,w,D,b4] [703794127,3161860268,517853080,8707539712,12306003256,400,212295936,2547638716,232536632,108601204,69487460,1645999468,103570616,279278864,6891051028,2204557196,4],p [dS,bk,J,d5,gv,g,d,U,l,b,dG,dv,dA,th,w,D,b4] [393082279,2333295340,103570616,103570616,4150432608,4123924592,400,212295936,2961921180,232536632,108601204,69487460,2474564396,135003600,6891051028,2411698428,4],p [dS,bk,J,bH,d5,d,U,b,eW,dG,dv,d9,gr,tj,w,bt,b4] [-197517089663,611481799172,1240421799976,543350459556,1641861860,57200,30358318848,33252738376,457115121692,15529972172,9936706780,13168736228,665717424580,33369430112,985420297004,251796542524,572],p [bk,bH,d5,gv,ly,g,d,U,b,eW,dG,dv,dH,gr,w,bt,b4] [2866362899,4700399734,647316350,16113146825,843772500,1198956173,2500,1326849600,1453353950,14748515552,678757525,434296625,2094874665,11936128964,43069068925,16760660175,25],p [dS,bk,J,d5,g,d,U,l,b,dG,dv,gs,dH,d9,w,bt,b4] [-4572665365,35558401532,1192871080,349098580,5773867420,2000,1061479680,31041004524,1162683160,543006020,347437300,16658258188,5635472208,168754500,34455255140,11720983140,20],p [dS,J,ts,d,U,bR,e,b,bM,dG,dv,h,gu,q,x,bA,b4] [-437384641,-4323457856,103570616,400,212295936,4323457856,22447403724,232536632,6520761604,108601204,69487460,1340852814,13299823772,1205849214,12916037604,7334613688,4],p [dS,bk,J,fh,g,d,U,l,b,dG,dv,dA,h,eg,q,w,b4] [-955237721,7726575340,2800210616,2282357536,5159630752,400,212295936,2029785636,232536632,108601204,69487460,3928357004,1340852814,51785308,1205849214,6891051028,4],p [dS,bk,J,bH,g,d,U,b,fL,dG,dv,dA,h,fj,q,w,b4] [-955237721,5514532876,6118274312,2212042464,1351388760,400,212295936,232536632,378236540,108601204,69487460,610293308,1340852814,51785308,1205849214,8304993728,4],p [dS,bk,J,bH,z,d,U,l,b,dG,dv,h,eG,eH,q,w,b4] [-1473090801,7869553764,10871392260,3999846216,6839907896,400,212295936,3332548596,232536632,108601204,69487460,1340852814,1645999468,103570616,1205849214,51143132,4],p [dS,bk,eX,dk,J,z,g,i,d,U,b,dG,dv,eg,D,bA,b4] [-2865713163,15323012012,2918715604,-23579923868,4472274844,1151358504,5854821148,405010800,1200,636887808,697609896,325803612,208462380,155355924,8045116884,10775429612,12],p [bk,bH,d5,b3,b0,d,bR,e,b,db,ds,dw,d9,gu,x,bA,b4] [904555084,305399756,69819716,781398876,212295936,400,373374608,17386533544,232536632,108601204,69487460,914533073,33750900,5979036196,5051276056,5874046424,4],p [bk,J,bH,d5,b3,b0,g,d,l,b,db,ds,dA,dw,d9,w,b4] [5318418844,5874046424,2138957028,69819716,781398876,212295936,373374608,400,3403076856,232536632,108601204,69487460,641759444,914533073,33750900,6109652152,4],p [bk,J,bH,b0,fh,g,d,e,b,db,ds,h,dw,eg,q,bA,b4] [15323012012,6239631944,883678550,636887808,2035037054,5854821148,1200,7218988748,697609896,325803612,208462380,4022558442,2865713163,155355924,3617547642,6973035458,12],p [bk,J,z,W,b0,g,d,b,db,ds,h,dH,dw,fj,q,bA,b4] [15323012012,-1553559240,962955628,3442128072,636887808,2747702668,1200,697609896,325803612,208462380,2301494406,3012917042,2865713163,155355924,1896483606,4843796966,12],p [bk,J,bH,z,b0,g,d,l,b,db,ds,h,dw,eG,eH,q,b4] [7869553764,10871392260,3999846216,6891051028,212295936,51143132,400,3281405464,232536632,108601204,69487460,1340852814,1473090801,1645999468,103570616,1205849214,4],p [bk,J,bH,d5,z,b3,W,b0,g,d,b,de,db,eY,d9,bA,b4] [132045638796,135300447788,48990354424,1885132332,65794084792,18112119316,8956951008,5731990272,78860849544,10800,6278489064,1876161420,2932232508,24692392971,911274300,23298805660,108],p [bk,J,bH,b0,fh,g,d,e,b,de,db,h,eY,eg,q,bA,b4] [15323012012,6239631944,883678550,636887808,2035037054,5854821148,1200,7218988748,697609896,208462380,325803612,4022558442,2865713163,155355924,3617547642,6973035458,12],p [bk,J,bH,b0,g,d,bR,b,fL,de,db,h,eY,fj,q,w,b4] [45969036036,55064468808,20823822138,1910663424,6364712414,3600,2746319886,2092829688,1878395590,625387140,977410836,12067675326,8597139489,466067772,10852642926,73219210282,36],p [bk,J,bH,z,b0,g,d,l,b,de,db,h,eY,eG,eH,q,b4] [7869553764,10871392260,3999846216,6891051028,212295936,51143132,400,3281405464,232536632,69487460,108601204,1340852814,1473090801,1645999468,103570616,1205849214,4],p [eZ,J,dF,y,b3,dj,b0,g,A,i,d,e,l,j,ea,bm,tx,b4] [-12644458052,-11056272716,-1162683160,2117253956,4469509380,6586763336,1061479680,3974253228,15290780628,675018000,2000,4830323408,8505694176,517853080,543006020,347437300,2165085441,20],p [ty,eZ,J,dF,y,b3,dj,g,A,i,d,U,e,l,j,ea,bm,b4] [2165085441,-12644458052,-11056272716,-1162683160,2117253956,4469509380,6586763336,3974253228,15290780628,675018000,2000,1061479680,4830323408,8505694176,517853080,543006020,347437300,20],p [eZ,J,dF,bH,b3,b0,g,d,l,j,ea,bm,gw,d9,w,bA,b4] [11739896836,12764432868,-697609896,4867455332,2344196628,636887808,9917408040,1200,6525077336,209459148,325803612,208462380,2324680923,101252700,8952169944,2344196628,12],p [eZ,J,dF,bH,b0,fh,g,d,e,ea,bm,gw,h,eg,q,bA,b4] [14625402116,6239631944,-697609896,883678550,636887808,2035037054,5854821148,1200,7218988748,325803612,208462380,2865713163,4022558442,155355924,3617547642,6973035458,12],p [eZ,J,dF,bH,b0,g,d,bR,fL,ea,bm,gw,h,fj,q,w,b4] [43876206348,55064468808,-2092829688,20823822138,1910663424,6364712414,3600,2746319886,1878395590,977410836,625387140,8597139489,12067675326,466067772,10852642926,73219210282,36]]
@[reducible] def c35:List FQ.C:=[p [eZ,J,dF,bH,z,b0,d,l,ea,bm,gw,h,eG,eH,q,w,b4] [7637017132,10871392260,-232536632,3999846216,6839907896,212295936,400,3332548596,108601204,69487460,1473090801,1340852814,1645999468,103570616,1205849214,51143132,4],p [eZ,eX,dk,J,dF,d5,z,b0,g,i,d,ea,bm,gw,D,bA,b4] [9654012548,1675868212,-23890635716,1986580060,-697609896,310711848,1462070352,636887808,3058414516,405010800,1200,325803612,208462380,1933577619,8045116884,10775429612,12],p [eS,J,y,b3,dj,b0,g,A,i,d,e,l,j,ea,bm,d1,lA,b4] [-36770690996,-33168818148,6351761868,13408528140,19760290008,3184439040,11922759684,45872341884,2025054000,6000,14490970224,25517082528,1553559240,1629018060,1042311900,1162683160,6495256323,60],p [tz,eS,bH,y,b3,g,A,i,d,U,V,l,j,ea,bm,d1,bA,b4] [-129884247,-159013592,2996447928,4988847198,8989343784,16951403352,4988847198,810021600,2400,1273775616,10877797584,5299164936,621423696,651607224,416924760,465073264,3100393398,24],p [eS,J,bH,d5,z,b3,W,b0,g,d,ea,bm,lB,d1,h,bA,b4] [88978942620,86834155388,34477467424,2796406632,47636100592,19394653516,6931897008,5731990272,27525730644,10800,2932232508,1876161420,17402198571,2092829688,3645097200,28023931660,108],p [J,y,b3,b0,g,A,i,d,bR,e,l,j,ea,bm,h0,d6,bA,b4] [-528271154,437384641,446950938,106147968,1633457774,437384641,67501800,200,81320216,1637744576,191893084,51785308,54300602,34743730,109733570,6534746,721695147,2],p [y,bd,g,i,d,U,bN,e,l,b,j,bM,h3,bS,f1,c,l8,bn] [1082235036,1240863586,656503620,242904450,600,230143692,1867912490,994661830,8098632870,847506012,164859162,3411830988,209464710,1412726358,777194019,2247743334,777194019,6],p [y,bd,g,i,d,bN,e,l,b,j,bM,eU,h4,bS,f1,c,l9,bn] [1082235036,1240863586,656503620,242904450,600,1867912490,994661830,8098632870,847506012,164859162,3411830988,230143692,209464710,1412726358,777194019,2247743334,777194019,6],p [y,bd,g,i,d,bN,e,l,b,j,bM,eU,bS,f1,ff,c,la,bn] [1082235036,1240863586,656503620,242904450,600,1867912490,994661830,8098632870,847506012,164859162,3411830988,230143692,1412726358,777194019,209464710,2247743334,777194019,6],p [tJ,y,bd,g,i,d,U,bN,e,l,j,eE,bS,f1,d6,lj,c,bn] [209464710,1082235036,1240863586,656503620,242904450,600,81343803,1867912490,994661830,8098632870,164859162,4259337000,1412726358,777194019,847506012,148799889,2247743334,6],p [lP,fJ,y,b3,bu,g,i,d,bR,e,j,dK,bv,gn,eL,c,x,b2] [1538371020,31348652328,24861108036,12612065540,53642400,20977058988,2448997860,6000,18736586788,9694091384,1650116700,46673047236,3153536640,3181861383,7495901100,8007857724,81069608460,60],p [d5,fY,t,b3,W,bu,g,i,d,bv,wh,wj,eL,c,dr,x,er,b2] [110007780,1014098160,4521762872,110007780,2192389768,3576160,5824806696,163266524,400,210235776,102558068,528920865,499726740,2191264384,1068283828,4280534624,4202404812,4],p [d5,fY,t,b3,W,bu,g,i,d,fr,bv,ec,eL,c,dr,x,er,b2] [110007780,1014098160,4521762872,110007780,2192389768,3576160,5824806696,163266524,400,102558068,210235776,528920865,499726740,2191264384,1068283828,4280534624,4202404812,4],p [bX,y,z,W,dC,d,U,b,j,dK,lQ,h,bS,e8,c,lS,x,b2] [124600503,216752904,196299606,548970015,52558944,100,894040,124931685,27501945,1349589154,25639517,40816631,23439717,435397949,331063192,435397949,1547459747,1],p [bX,y,z,W,d,dd,b,j,dK,hl,lT,h,bS,e8,c,lV,x,b2] [124600503,216752904,196299606,548970015,100,52558944,124931685,27501945,1349589154,894040,25639517,40816631,23439717,435397949,331063192,435397949,1547459747,1],p [bX,y,z,W,d,b,j,dK,lW,hl,h,bS,fs,e8,c,lY,x,b2] [124600503,216752904,196299606,548970015,100,124931685,27501945,1349589154,52558944,894040,40816631,23439717,25639517,435397949,331063192,435397949,1547459747,1],p [bV,bX,t,da,d,b,j,ej,eW,fZ,gK,fs,d9,c,w,d8,x,b2] [1568010568,2463022852,364906508,1706080488,400,499726740,69191149,4923143002,204083155,210235776,3576160,102558068,40816631,2191264384,6459253912,5331309312,3494476921,4],p [bX,wt,y,W,da,g,d,j,q1,e9,h,e8,eL,wu,wv,c,x,b2] [514439811,76918551,720577863,623103995,1023806050,287772767,300,82505835,763245549,806352434,122449893,391114605,374795055,2682120,157676832,922870425,3029674373,3],p [jd,J,y,b3,fg,dj,A,d,U,e,b,j,dK,bv,wy,h,x,b2] [4212965719,-15203748732,2670577116,5123720140,2871888228,10080028592,7491783612,2800,25033120,8357020032,3498087180,770054460,19431423488,1471650432,717906476,1142865668,27752455356,28],p [jf,J,wC,y,dj,bu,g,i,d,b,j,dK,bv,jg,w,D,x,b2] [650583349,-1845740850,3890132434,691047068,1845740850,7152320,4352994172,326533048,800,999453480,220015560,555460564,420471552,205116136,3501169168,5044826216,8963540278,8],p [jf,bV,eX,dk,J,d5,z,bu,g,i,d,b,bv,jg,wF,c,D,b2] [-528920865,9972820192,4092397032,1631601592,4202404812,110007780,5192558828,3576160,6495602652,163266524,400,499726740,210235776,102558068,10487191612,2191264384,2522413108,4],p [jf,J,y,W,bu,g,d,b,j,dY,dK,eW,bv,jg,c,bt,x,b2] [2598991481,-10449550776,8287036012,972658052,17880800,6992352996,2000,2498633700,550038900,816332620,13059048712,10449550776,1051178880,512790340,2669285908,11639407488,27023202820,20],p [q4,J,b3,dj,dC,g,A,i,d,U,bR,b,j,dK,dl,D,x,b2] [2598991481,-10449550776,972658052,8287036012,1051178880,1374602892,5617750104,816332620,2000,17880800,1189856712,2498633700,550038900,13059048712,512790340,9694091384,18736166808,20],p [q4,J,y,W,dC,g,d,U,b,j,dY,dK,eW,dl,c,bt,x,b2] [2598991481,-10449550776,8287036012,972658052,1051178880,6992352996,2000,17880800,2498633700,550038900,816332620,13059048712,10449550776,512790340,2669285908,11639407488,27023202820,20]]
@[reducible] def c36:List FQ.C:=[p [fu,bV,J,q6,bu,g,i,d,dd,b,j,fv,c,gM,w,D,x,b2] [-308905305,7332633472,2882311452,8287036012,3576160,4713285004,163266524,400,210235776,499726740,110007780,102558068,2191264384,2882311452,6824160420,2522413108,5404640564,4],p [fu,J,y,bu,g,i,d,dd,b,j,gN,dK,fv,c,w,D,x,b2] [2598991481,-10449550776,8287036012,17880800,6992352996,816332620,2000,1051178880,2498633700,550038900,10449550776,13059048712,512790340,2669285908,972658052,12612065540,27023202820,20],p [fu,J,d5,y,t,bu,A,i,d,dd,e,b,dK,fv,q7,D,x,b2] [3819675199,-10889581896,110007780,8697192128,598088824,3576160,6505927744,163266524,400,210235776,17563107240,499726740,20211153224,102558068,10999589676,2522413108,27293812136,4],p [fu,bV,eX,dk,J,wR,bu,g,i,d,dd,b,j,fv,c,D,x,b2] [-308905305,7332633472,2882311452,6824160420,2882311452,8287036012,3576160,4713285004,163266524,400,210235776,499726740,110007780,102558068,2191264384,2522413108,5404640564,4],p [fu,J,y,W,bu,g,d,dd,b,j,dY,dK,eW,fv,c,bt,x,b2] [2598991481,-10449550776,8287036012,972658052,17880800,6992352996,2000,1051178880,2498633700,550038900,816332620,13059048712,10449550776,512790340,2669285908,11639407488,27023202820,20],p [bV,J,bH,g0,bu,d,b,bv,dt,ew,ec,d9,hp,d2,w,D,x,b2] [8623247936,9482778252,2977579784,3252183476,3576160,400,499726740,210235776,102558068,1422335308,1408983105,110007780,276764596,2191264384,6824160420,1975864500,454686572,4],p [eP,bV,J,dy,fw,bu,d,b,bv,dt,d9,hp,c,w,D,x,jj,b2] [13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40],p [eP,bV,J,dy,fw,bu,d,b,bv,dt,d9,hp,c,w,D,x,x2,b2] [13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40],p [bV,J,bH,bu,g,d,b,bv,dt,ew,ec,d9,x3,d2,w,D,x,b2] [8623247936,9482778252,2977579784,3576160,3252183476,400,499726740,210235776,102558068,1422335308,1408983105,110007780,276764596,2191264384,6824160420,1975864500,454686572,4],p [bV,J,bH,x4,bu,d,b,bv,dt,ew,ec,d9,d2,w,x5,D,x,b2] [94624103944,108813969972,35454990704,830293788,42913920,4800,5996720880,2522829312,1230696816,25370961576,19814423937,489799572,26295172608,81889925040,44838258228,25370961576,1580736628,48],p [eP,bV,J,d5,qd,bu,g,d,bR,b,bv,dt,d9,d2,w,D,x,b2] [1727222697,277389352,-1429315892,138382298,13752522092,7152320,13437644114,800,1975864500,999453480,420471552,205116136,81633262,4382528768,13648320840,4228493596,10262732520,8],p [eP,bV,J,dy,fw,bu,d,b,bv,dt,ew,d9,hp,c,w,D,x,b2] [824201733,2668088368,550038900,9993658444,8932739352,3576160,400,499726740,210235776,102558068,1422335308,110007780,276764596,12184922828,6824160420,1975864500,3432266356,4],p [eP,bV,J,d5,fw,qe,bu,d,b,bv,dt,ew,d2,w,D,x,jj,b2] [17940261339,62417426384,6904549388,6904549388,165301698280,5061262244,110860960,12400,15491528940,6517309056,3179300108,64385707572,67929195904,211548973020,78194806348,96253600524,3494308208,124],p [eP,bV,J,dy,fw,bu,d,b,bv,dt,d9,x8,c,w,D,x,jj,b2] [13575774735,40904236760,12612065540,168208679224,167555835460,35761600,4000,4997267400,2102357760,1025580680,2522413108,8456987192,190121323064,68241604200,16913974384,41434340100,1422335308,40],p [eP,bV,J,d5,dy,fw,xb,bu,d,b,bv,dt,ew,c,w,D,x,b2] [494178393,1788026128,110007780,110007780,1303043824,4092397032,163266524,3576160,400,499726740,210235776,102558068,2302397548,3494308208,6824160420,2522413108,2992235236,4],p [bV,J,bH,d5,qf,qe,bu,d,b,bv,dt,ew,ec,d2,w,D,x,b2] [276153077872,253985904324,82650849140,6033356904,897133236,10285791012,225298080,25200,31482784620,13244853888,6461158284,146845311996,31527748023,138049656192,429922106460,158912025804,104962837492,252],p [eP,bV,J,dy,fw,qf,bu,d,b,bv,dt,ew,d9,c,w,D,x,b2] [2258939697,7904707512,816332620,26689933168,20508904628,276764596,14304640,1600,1998906960,840943104,410232272,8456987192,163266524,35454990704,27296641680,8456987192,12345242444,16],p [bV,J,d5,t,z,bu,d,b,bv,dt,el,dH,ec,d9,c,w,bt,b2] [34126111064,1366371520,345955745,4916378027,1887477588,17880800,2000,2498633700,1051178880,512790340,15767651296,5888328796,4277269565,204083155,10956321920,27316946485,10571233990,20],p [bV,J,t,bu,fh,d,e,b,bv,dt,h,ec,eg,c,q,x,xc,b2] [220430051800,106294999480,142903466008,17880800,66659311140,2000,108782663908,2498633700,1051178880,512790340,6306032770,41180214865,3963568834,10956321920,5489700150,93682513960,7377098768,20],p [bV,J,bH,z,bu,d,b,bv,dt,ew,h,ec,eg,c,q,qh,w,b2] [7990108336,5082467052,935709084,404005628,3576160,400,499726740,210235776,102558068,4872937108,1261206554,858944205,55003890,2191264384,1097940030,1725300900,6420154792,4],p [bV,J,xd,xf,bu,fh,d,b,bv,dt,h,ec,gQ,c,q,w,x,b2] [5423828392,359898344,7927137668,330023340,10728480,1217108506,1200,1499180220,630707328,307674204,3783619662,926715915,7069927506,6573793152,3293820090,13402553754,3291175186,12],p [bV,eX,dk,J,t,bu,i,d,b,bv,dt,ec,eg,c,D,x,bA,b2] [14224450792,3110092844,-24754111928,4760209544,3277826740,10728480,489799572,1200,1499180220,630707328,307674204,2576832615,165011670,6573793152,7567239324,16213921692,10487191612,12],p [eP,bV,J,qd,bu,g,d,bR,b,bv,dt,h,fj,d2,q,w,x,b2] [1728967843,291350520,-1422335308,13787425012,7152320,13589083216,800,322257508,999453480,420471552,205116136,2522413108,110007780,4382528768,2195880060,15848476440,15209592328,8],p [bV,J,bH,z,bu,d,e,b,bv,dt,h,ec,eG,eH,c,q,x,b2] [23025073192,32715340680,11777409968,28122865032,10728480,1200,7650383772,1499180220,630707328,307674204,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,15091437232,12]]
@[reducible] def c37:List FQ.C:=[p [bV,J,bH,d5,t,b3,W,bu,d,b,fr,bv,gR,d9,c,x,bA,b2] [14168606120,15593426134,5430569463,207573447,5600418536,1518105167,1788424893,10728480,1200,1499180220,307674204,630707328,2566361739,122449893,6573793152,9963529317,2891383166,12],p [bV,J,t,bu,d,e,b,fr,bv,h,gR,gQ,eg,c,q,x,bA,b2] [14224450792,4760209544,6387919584,10728480,1200,18533926240,1499180220,307674204,630707328,3783619662,2576832615,3110092844,165011670,6573793152,3293820090,9993736004,7377098768,12],p [bV,J,t,W,bu,d,b,fr,bv,h,dH,gR,fj,c,q,x,bA,b2] [14224450792,-1650116700,6387919584,697052492,10728480,1200,1499180220,307674204,630707328,3435093416,3205163122,2576832615,165011670,6573793152,2945293844,16404062248,4171935646,12],p [bV,J,bH,z,bu,d,e,b,fr,bv,h,gR,eG,eH,c,q,x,b2] [23025073192,32715340680,11777409968,28122865032,10728480,1200,7650383772,1499180220,307674204,630707328,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,15091437232,12],p [bV,J,bH,t,z,bu,d,e,b,fr,bv,h,gR,eG,eH,c,q,b2] [23025073192,32715340680,11777409968,15091437232,13031427800,10728480,1200,7650383772,1499180220,307674204,630707328,3783619662,4226949315,4267005924,330023340,6573793152,3293820090,12],p [jm,J,dF,y,b3,dj,bu,g,A,d,e,j,bv,dl,h,xk,x,b2] [-15557682412,-10449550776,-2498633700,1497285336,3659800100,6789750676,17880800,2871888228,4120464768,2000,2687142048,550038900,1051178880,512790340,816332620,2598991481,20233452144,20],p [xl,jm,J,dF,y,b3,dj,g,A,d,U,e,j,bv,dl,h,x,b2] [2598991481,-15557682412,-10449550776,-2498633700,1497285336,3659800100,6789750676,2871888228,4120464768,2000,17880800,2687142048,550038900,1051178880,512790340,816332620,20233452144,20],p [jm,J,dF,bH,d5,z,b3,bu,i,d,bR,bv,dl,xm,c,x,bA,b2] [7444897132,10856239520,-1499180220,4368108348,330023340,10946168488,2522413108,10728480,489799572,1200,55695756,630707328,307674204,1586762595,6573793152,22461958492,1750974916,12],p [dU,J,y,b3,dj,bu,g,A,d,e,j,bv,dl,d1,h,xn,x,b2] [-14724804512,-10449550776,1497285336,3659800100,6789750676,17880800,2871888228,4120464768,2000,2687142048,550038900,1051178880,512790340,832877900,816332620,2598991481,20233452144,20],p [e5,dU,J,jn,dC,g,d,U,j,dl,d1,fx,c,gM,w,D,x,b2] [-308905305,6999482312,2882311452,8287036012,210235776,4713285004,400,3576160,110007780,102558068,166575580,163266524,2191264384,2882311452,6824160420,2195880060,5404640564,4],p [e5,dU,J,jn,dC,g,i,d,U,j,dl,d1,c,gM,w,D,x,b2] [-308905305,6999482312,2882311452,8287036012,210235776,4713285004,163266524,400,3576160,110007780,102558068,166575580,2191264384,2882311452,6824160420,2522413108,5404640564,4],p [e5,dU,J,dC,g,i,d,U,j,dl,hq,d1,q7,c,w,D,xt,b2] [-308905305,1234691416,-83996,210235776,4713452996,163266524,400,3576160,110007780,102558068,5404808556,166575580,83996,2191264384,6824244416,2522413108,2882479444,4],p [e5,dU,J,t,z,dC,i,d,U,j,gN,dl,d1,gQ,c,w,D,b2] [-926715915,4424374912,359898344,2074066680,360150332,630707328,489799572,1200,10728480,330023340,7927137668,307674204,499726740,8287036012,6573793152,9751228236,7567239324,12],p [e5,dU,J,qp,dC,g,i,d,U,j,gN,dl,d1,c,w,D,x,b2] [1453948393,-2575107400,-2522413108,8287036012,420471552,9426570008,326533048,800,7152320,220015560,2522413108,205116136,333151160,4382528768,13648320840,5044826216,10809281128,8],p [e5,dU,eX,dk,J,d5,z,dC,g,i,d,U,dl,qs,d1,c,D,b2] [-528920865,9639669032,4092397032,1631601592,4202404812,110007780,5192558828,210235776,6495602652,163266524,400,3576160,102558068,10487191612,166575580,2191264384,2522413108,4],p [dU,J,bH,d5,z,b3,bu,i,d,bR,bv,dl,xH,d1,c,x,bA,b2] [7944623872,10856239520,4368108348,330023340,10946168488,2522413108,10728480,489799572,1200,55695756,630707328,307674204,1586762595,499726740,6573793152,22461958492,1750974916,12],p [J,bH,y,b3,dj,bu,g,d,j,bv,dl,h,xJ,eL,c,x,bA,b2] [185460198,620566123,348417774,1097940030,578298141,5364240,1996938072,600,165011670,315353664,153837102,244899786,508918354,240671756,1781882520,6908096582,1357859235,6],p [y8,qD,g5,bd,b6,g,A,f,bN,e,l,b,j,df,N,y9,eQ,bg] [2094248640,38427623712,22523975844,18110423860,3147663480,26736051588,2005438764,12565497960,20317199852,6497089876,62193298020,1693824960,2521583580,52177983144,1957528200,3975911967,25199344080,60],p [qD,g5,bd,b6,g,A,f,bN,e,l,b,j,df,N,bW,yc,eQ,bg] [38427623712,22523975844,18110423860,3147663480,26736051588,2005438764,12565497960,20317199852,6497089876,62193298020,1693824960,2521583580,52177983144,1957528200,2094248640,3975911967,25199344080,60],p [e6,fY,z,b3,W,b6,g,f,N,bW,be,yd,eQ,c,qF,ye,bt,bg] [112921664,1525247164,5784388696,112921664,883305464,209844232,7203113248,837699864,130501880,139616576,168105572,711581725,1679956272,1367902472,1645150952,3298013556,2063803172,4],p [fa,dz,z,W,bu,g,f,d,B,b,df,bv,be,gU,c,lS,bt,bg] [-161912799,161912799,1036554967,10947793,32625470,875119411,209424966,52461058,419989068,28230416,1303591178,34904144,42026393,533716996,180062819,533716996,810520614,1],p [fa,dz,z,W,g,f,U,B,b,df,jB,hy,be,gU,c,lV,bt,bg] [-161912799,161912799,1036554967,10947793,875119411,209424966,32625470,419989068,28230416,1303591178,34904144,52461058,42026393,533716996,180062819,533716996,810520614,1],p [fa,dz,z,W,g,f,B,b,df,qG,hy,be,qH,gU,c,lY,bt,bg] [-161912799,161912799,1036554967,10947793,875119411,209424966,419989068,28230416,1303591178,32625470,52461058,42026393,34904144,533716996,180062819,533716996,810520614,1],p [fa,hz,dz,z,W,g,f,b,jC,be,gU,eQ,yp,hA,c,yq,bt,bg] [-161912799,34904144,161912799,1036554967,10947793,875119411,209424966,28230416,208291526,42026393,533716996,419989068,52461058,32625470,180062819,378822180,810520614,1]]
@[reducible] def c38:List FQ.C:=[p [fa,qJ,hz,dz,z,g,f,V,b,j,jC,e9,dV,jD,qK,hA,c,bg] [-323825598,-839978136,69808288,323825598,2073109934,1761186615,418849932,2436797996,56460832,84052786,416583052,10947793,2123920191,104922116,204867516,65250940,360125638,2],p [qL,fa,hz,dz,z,g,f,V,b,j,qM,e9,dV,jD,qK,hA,c,bg] [-136590340,-323825598,69808288,323825598,2073109934,1761186615,418849932,2436797996,56460832,84052786,279992712,10947793,2123920191,104922116,204867516,65250940,360125638,2],p [fa,hz,dz,z,da,g,f,l,b,j,be,qN,jD,gU,eQ,hA,c,bg] [-323825598,69808288,323825598,2095005520,1725132952,1772134408,418849932,1703237366,56460832,41098069,42954717,416583052,104922116,204867516,423395084,65250940,360125638,2],p [qE,d7,dz,z,b3,yv,jE,A,f,d,e,B,b,j,df,N,bW,bg] [3759494047,-10649836396,3405666852,19466411228,3622084772,14821558268,7027751624,13357462684,2513099592,629532696,44480322432,5039868816,338764992,504316716,11324351120,391505640,418849728,12],p [yw,d7,dz,b3,jE,b6,g,A,f,e,l,B,b,j,df,N,jB,bg] [3975911967,-38427623712,2206775992,18110423860,20317199852,3147663480,6418851736,22322638616,12565497960,6497089876,82510497872,25199344080,1693824960,2521583580,26978639064,1957528200,2094248640,60],p [yx,d7,dz,b3,jE,bu,g,A,f,d,e,l,B,b,j,df,fZ,bg] [3975911967,-38427623712,2206775992,18110423860,20317199852,1957528200,6418851736,22322638616,12565497960,3147663480,6497089876,82510497872,25199344080,1693824960,2521583580,26978639064,2094248640,60],p [g6,d7,dz,z,b3,b6,A,f,U,e,V,B,b,j,df,bv,yy,bg] [1271199509,-9570150642,4485352606,881660602,9570150642,419688464,1749547662,1675399728,261003760,14831990020,21466282382,3359912544,225843328,336211144,12490086836,279233152,7410779134,8],p [g6,bY,d7,z,b6,g,f,U,l,B,b,j,bv,qR,c,gM,D,bg] [-485738397,7211014400,1942953588,6780615824,209844232,11699911960,837699864,130501880,4873595992,1679956272,112921664,168105572,139616576,7507991948,1367902472,1942953588,3622084772,4],p [g6,d7,dz,z,b6,g,A,f,U,l,B,b,j,gN,df,bv,D,bg] [1325303989,-12809207904,7507991948,3871111328,1049221160,12783128524,668479588,4188499320,652509400,16859988012,8399781360,564608320,840527860,12809207904,8992879688,698082880,18110423860,20],p [g6,d7,e6,dz,t,b6,A,f,U,e,B,j,df,bv,qS,D,x,bg] [4277205665,-13260894560,112921664,9977574780,398464868,209844232,8609672308,837699864,130501880,20154331940,1679956272,168105572,23196681896,139616576,13373816224,3622084772,22488490916,4],p [g6,d7,dz,W,b6,g,A,f,U,l,B,b,qz,df,eW,bv,bt,bg] [1325303989,-12809207904,7507991948,3871111328,1049221160,8912017196,668479588,4188499320,652509400,20731099340,8399781360,564608320,840527860,8992879688,12809207904,698082880,14239312532,20],p [du,bY,d7,ey,g,f,d,B,N,bW,eR,ez,qU,c,qh,w,D,bg] [-1614955037,20761614080,8718253428,23510986536,10339536008,837699864,209844232,1679956272,130501880,139616576,112921664,4710828188,283581084,1367902472,8153645108,6780615824,3060030300,4],p [g7,bY,em,eA,g8,ey,f,d,B,N,bW,jF,ez,qU,c,w,D,bg] [-4844865111,20926698208,26154760284,10339536008,6557672700,18835279568,2513099592,629532696,5039868816,391505640,418849728,338764992,24472020572,850743252,4103707416,20341847472,9180090900,12],p [g7,bY,em,eA,ey,f,d,B,N,bW,jF,ez,qV,d2,w,D,yA,bg] [-140527856937,705222904736,822766128948,252534151216,350504873356,17591697144,4406728872,35279081712,2740539480,2931948096,13032735060,404768443744,48600723228,28725951912,142392932304,42937876068,10661380116,84],p [g7,bY,em,eA,dy,ey,f,d,B,N,bW,jF,ez,qV,c,w,D,bg] [-4844865111,29670261808,26154760284,8153645108,6557672700,29764734068,2513099592,629532696,5039868816,391505640,418849728,338764992,22286129672,850743252,10661380116,20341847472,9180090900,12],p [du,bY,d7,qW,e6,ey,qX,f,d,B,N,bW,qY,ez,d2,w,D,bg] [-43634254071,351905236088,200602486404,64695372958,6516367530,547582197748,597697302,52775091432,13220186616,105837245136,8221618440,8795844288,10590651036,332423592172,86177855736,427178796912,207010038564,252],p [g7,bY,em,eA,dy,ey,qX,f,d,B,N,bW,qY,ez,c,w,D,bg] [-485738397,4620409616,1942953588,647651196,2976342548,8415955836,112921664,837699864,209844232,1679956272,130501880,139616576,168105572,4793871064,4344245020,6780615824,3285873628,4],p [du,bY,d7,e6,ey,yE,r0,f,d,B,N,bW,ez,c,w,D,yF,bg] [1844736051,56458458108,2459648068,2459648068,117949073852,57171909362,2605636366,12984347892,3252585596,26039322216,2022779140,2164056928,66726056022,21202488316,105099545272,56142313966,709362276,62],p [du,bY,d7,qW,e6,ey,yG,r0,f,d,B,N,bW,ez,c,w,D,bg] [-39530546655,332754601480,175980241908,57171909362,4464513822,542110587860,2649551010,10590651036,52775091432,13220186616,105837245136,8221618440,8795844288,322848274868,86177855736,427178796912,228191340636,252],p [du,bY,d7,e6,fc,z,f,d,B,N,bW,hB,eR,c,D,r1,yS,bg] [54307983030,436140381152,100267439825,36275063225,1117976345311,344116253068,42513268098,10649594774,85257780804,6622970410,7085541232,16714077471,12798475320,69421050454,55836048979,43342764097,42662543501,203],p [du,bY,d7,e6,z,f,d,e,B,N,bW,el,hB,eR,c,hC,D,bg] [-59444271599,226714685616,2248217888,567162168,206611263268,6701598912,1678753856,152366336676,13439650176,1044015040,1116932608,73384590412,48904348012,336211144,10943219776,204247714588,25614566736,32],p [du,bY,d7,e6,fc,z,f,d,e,B,N,bW,el,eR,c,D,r1,bg] [63656875665,595365393112,84875834220,57978942700,1182332235684,909467159700,107225582592,26860061696,41548334228,215034402816,16704240640,17870921728,293875182376,5379378304,175091516416,409833067776,48904348012,512],p [du,bY,d7,yT,z,f,d,e,B,N,bW,el,hB,eR,c,hC,D,bg] [-71212886585,261878740032,1681055720,567162168,234402209500,6701598912,1678753856,180157282908,13439650176,1044015040,1116932608,83593509436,57978942700,336211144,10943219776,255859471876,25614566736,32],p [du,bY,d7,e6,r5,z,f,d,e,B,N,bW,hB,eR,c,hC,bt,bg] [-43301038391,193302847600,3372326832,850743252,73384590412,126455418872,10052398368,2518130784,45088028984,20159475264,1566022560,1675398912,36664226812,504316716,16414829664,122910095852,38421850104,48]]
@[reducible] def c39:List FQ.C:=[p [du,bY,d7,e6,r5,fc,W,g,f,d,B,ej,N,bW,eR,Bc,c,bg] [210770427,3887161696,281027236,70895271,7487277404,5034253184,6780615824,4738809599,837699864,209844232,1679956272,3578794982,130501880,139616576,42026393,4427247104,1367902472,4],p [du,bY,d7,e6,fc,W,g,f,d,l,B,ej,N,bW,Bd,eR,c,bg] [210770427,3887161696,281027236,70895271,5034253184,6780615824,4738809599,837699864,209844232,7487277404,1679956272,3578794982,130501880,139616576,3060030300,42026393,1367902472,4],p [du,bY,d7,ey,Bl,f,d,B,N,bW,be,Bm,ez,c,w,hC,bs,bg] [-614912017,4122201680,1229824034,7573624422,56460832,418849932,104922116,839978136,65250940,69808288,905521193,1229824034,4532758002,683951236,2160483878,1488171274,821468407,2],p [bY,ey,fc,g,f,d,bN,B,N,bW,be,Bn,ez,c,w,bs,bg] [1662553612,2754935680,2100693434,1273970596,418849932,104922116,282304160,839978136,65250940,69808288,905521193,28230416,2073109934,683951236,3390307912,821468407,2],p [du,bY,d7,g,f,d,l,B,N,bW,el,be,r6,c,gM,w,bs,bg] [-1050346717,11727880960,4201386868,2547941192,837699864,209844232,13912645096,1679956272,130501880,139616576,9766425228,1811042386,56460832,1367902472,3636778548,6780615824,1642936814,4],p [du,bY,d7,z,jM,f,d,B,N,bW,el,be,Br,c,w,Bs,bs,bg] [-78495894187,480499904572,188710790314,113941436080,125272786434,25968695784,6505171192,52078644432,4045558280,4328113856,110681406606,56142313966,6343800388,42404976632,96257654464,9187029192,50931041234,124],p [du,bY,d7,Bt,jM,g,f,d,l,B,gN,N,bW,be,c,w,bs,bg] [-1457215191,6617059304,-1679131184,338764992,7507991948,14757888408,2513099592,629532696,4930667656,5039868816,9187123132,391505640,418849728,5433127158,4103707416,20341847472,4928810442,12],p [du,bY,d7,jM,g,f,d,B,N,bW,el,be,qS,Bu,c,w,bs,bg] [-3151040151,24273307236,7148992782,12094255822,20921999576,2513099592,629532696,5039868816,391505640,418849728,12933772218,5433127158,3251438080,169382496,4103707416,26980935472,4928810442,12],p [du,bY,d7,eX,dk,z,g,f,d,B,j,N,bW,el,r6,c,D,bg] [-1050346717,11727880960,4201386868,3636778548,-7132029272,13912645096,16460586288,837699864,209844232,1679956272,168105572,130501880,139616576,9766425228,56460832,1367902472,3622084772,4],p [g7,em,fc,g,f,d,bN,B,df,N,bW,be,Bv,Bw,c,w,bs,bg] [3791490647,-6873522852,31971510060,26776644240,3350799456,839376928,839516396,6719825088,446616808,522007520,558466304,7244169544,3775573176,225843328,5471609888,35414903032,6571747256,16],p [g7,bY,em,eA,z,f,d,e,l,B,N,bW,be,Bx,By,c,bs,bg] [-4844865111,24684525544,33633364680,13139381372,31774320540,2513099592,629532696,11432473068,14832924512,5039868816,391505640,418849728,5433127158,7478604396,338764992,4103707416,4928810442,12],p [bY,em,eA,r7,z,bd,b6,f,bN,l,B,j,N,bW,Bz,c,r8,bg] [71613867864,56605687648,27856189784,2371354944,66427950788,25354593404,4406728872,17591697144,3979643244,50870211168,35279081712,3530217012,2740539480,2931948096,14943216225,28725951912,12652597028,84],p [bY,em,eA,r7,z,bd,b6,f,bN,l,B,j,N,bW,BA,c,r8,bg] [71613867864,56605687648,27856189784,2371354944,66427950788,25354593404,4406728872,17591697144,3979643244,50870211168,35279081712,3530217012,2740539480,2931948096,14943216225,28725951912,12652597028,84],p [BC,em,qJ,eA,z,bd,jN,b6,g,A,f,bN,l,b,j,N,bF,bg] [-6194623864,-2914430382,-5039868816,1325303989,5062041172,3622084772,2914430382,629532696,8290003501,1725153348,2513099592,353827195,11616352803,338764992,504316716,391505640,418849728,12],p [qL,em,eA,z,bd,jN,b6,g,A,f,bN,l,b,j,N,bF,qM,bg] [-4514667592,-2914430382,1325303989,5062041172,3622084772,2914430382,629532696,8290003501,1725153348,2513099592,353827195,11616352803,338764992,504316716,391505640,418849728,1679956272,12],p [em,eA,z,bd,jN,b6,g,A,f,V,l,b,j,N,bF,BD,qN,bg] [-2914430382,1325303989,4708213977,3975911967,2914430382,629532696,7936176306,1725153348,2513099592,1061481585,11970179998,338764992,504316716,391505640,418849728,1154755048,5039868816,12],p [y,bd,ga,g,i,d,bN,e,b,j,dN,rc,bS,f1,c,BM,x,b7] [2506092135,2951367820,582898380,1165099356,591807690,1500,4627226924,2673913852,1983858630,411020985,9438423108,441129030,3796993893,1894648686,6137193450,1894648686,2826867225,15],p [y,bd,g,i,d,U,bN,e,b,j,dN,rd,bS,f1,c,BP,x,b7] [2506092135,2951367820,1165099356,591807690,1500,582898380,4627226924,2673913852,1983858630,411020985,9438423108,441129030,3796993893,1894648686,6137193450,1894648686,2826867225,15],p [y,bd,g,i,d,bN,e,b,j,dN,re,bS,f1,jR,c,BR,x,b7] [2506092135,2951367820,1165099356,591807690,1500,4627226924,2673913852,1983858630,411020985,9438423108,582898380,3796993893,1894648686,441129030,6137193450,1894648686,2826867225,15],p [BU,y,bd,ga,g,i,d,bN,e,j,jP,bS,f1,eC,BV,c,x,b7] [441129030,2506092135,2951367820,11636784,1165099356,591807690,1500,4627226924,2673913852,411020985,11422281738,3796993893,1894648686,1983858630,571261596,6137193450,2826867225,15],p [rg,b1,rh,e0,Df,g,A,i,d,U,b,j,dN,rj,r2,Dg,D,b7] [257757159,-1038224696,426501978,849659936,188564760,96233708,546881794,78907692,200,77719784,264514484,54802798,1313947208,58817204,188564760,472744306,1180547128,2],p [M,gL,y,ba,f,e,b,j,bb,dD,fF,h,jY,F9,q,Fa,gG,b8] [1965792646,6671842948,830104642,108555436,200,1930483694,475685082,55943452,44250114,27655888,788238628,891925301,2728678528,2423063166,724718331,2423063166,2423063166,2],p [y,hS,b3,W,dW,g,i,d,V,j,dE,dq,gg,ed,eD,c,x,bL] [1468018659,1978524297,1978524297,538719867,271388590,1151104027,418017425,500,2014666253,139858630,5595855364,110625285,69139720,1970596570,1189212705,607242946,6885053185,5],p [y,hS,b3,dW,g,d,bR,j,dE,dq,h,ee,gg,eD,c,q,x,bL] [3724275946,6321764478,1881533816,542777180,4666923938,1000,4440230662,279717260,8038756216,221250570,1637325781,985298285,138279440,2378425410,426247264,801290931,13770106370,10]]
@[reducible] def c40:List FQ.C:=[p [y,hS,b3,dW,g,d,bR,j,dE,dY,dq,gg,ed,eD,c,w,x,bL] [4404055977,5935572891,4459626505,814165770,3453312081,1500,1475946386,419575890,16787566092,1254052275,331875855,207419160,5911789710,3567638115,1821728838,3092105987,20655159555,15],p [y,t,b3,dW,d,e,j,dE,dY,dq,ee,d9,rs,gg,eD,bt,x,bL] [8301046420,1282879408,1266751045,1085554360,2000,2196540933,306084311,32935551040,658668864,442501140,7238733635,253350209,21072548260,276558880,4756850820,11504750795,26273461695,20],p [y,hS,b3,dW,g,d,bR,e,j,dE,dY,dq,ee,gg,eD,c,x,bL] [11172827838,18965293434,8919253010,1628331540,14000771814,3000,10046040424,3274651562,839151780,24116268648,2508104550,663751710,2955894855,414838320,7135276230,1278741792,41310319110,30],p [bX,y,t,W,l1,i,d,U,b,j,dE,ru,h,e8,c,Fp,x,bL] [-102157126,323404224,330968108,1731142516,44250114,140852927,200,108555436,475685082,55943452,2817870022,27655888,26354043,1053627413,506700418,1053627413,2754021274,2],p [bX,y,t,W,i,d,dd,b,j,dE,l2,hT,h,e8,c,Fr,x,bL] [-102157126,323404224,330968108,1731142516,140852927,200,44250114,475685082,55943452,2817870022,27655888,108555436,26354043,1053627413,506700418,1053627413,2754021274,2],p [bX,y,t,W,i,d,b,j,dE,rv,hT,h,rw,e8,c,Ft,x,bL] [-102157126,323404224,330968108,1731142516,140852927,200,475685082,55943452,2817870022,44250114,108555436,26354043,27655888,1053627413,506700418,1053627413,2754021274,2],p [bX,fG,y,z,W,i,d,j,l3,h,e8,eD,Fx,fH,c,Fy,x,bL] [-102157126,27655888,323404224,330968108,1731142516,140852927,200,55943452,243385412,26354043,1053627413,475685082,108555436,44250114,506700418,762542423,3084989382,2],p [bX,dF,fG,y,W,da,g,d,j,l3,e9,h,gh,gj,fH,c,x,bL] [-153235689,-713527623,41483832,485106336,373237148,1800917845,863512232,300,83915178,365078118,1359964394,250810455,162833154,273794331,66375171,760050627,2330114066,3],p [gZ,bX,fG,y,da,g,i,d,j,d1,gh,gj,fH,c,w,bK,gF,bL] [-42411859,-374461787,13827944,10500,891925301,319601282,83603485,100,27971726,79280847,54277718,91264777,22125057,415041821,1677821760,485085336,485074836,1],p [gZ,bX,gL,fG,y,i,d,e,j,d1,bS,gh,gj,fH,D,x,bK,bL] [-42411859,455621855,1141493568,13827944,415052321,83603485,100,490936112,27971726,79280847,127147647,54277718,91264777,22125057,891925301,1084378936,292631701,1],p [gZ,bX,fG,t,d,j,ej,dY,d1,dV,gh,gj,fH,c,w,d8,x,bL] [-42411859,110623549,13827944,165484054,100,27971726,1377031637,83603485,79280847,891925301,54277718,91264777,22125057,415052321,1512379706,485106336,1377010637,1],p [gZ,dk,bX,fG,y,g,i,d,j,je,d1,gh,gj,fH,c,D,x,bL] [-42411859,1031055312,-51078563,13827944,161702112,888143359,83603485,100,27971726,1053627413,79280847,54277718,91264777,22125057,253350209,891925301,323383224,1],p [bX,fG,y,W,da,g,d,j,e9,h,ry,gh,gj,eD,fH,c,x,bL] [-153235689,41483832,485106336,373237148,1800917845,863512232,300,83915178,1359964394,250810455,365078118,162833154,273794331,348449505,66375171,760050627,2330114066,3],p [FD,J,b3,fg,dj,A,i,d,U,e,b,j,dE,dq,FE,h,x,bL] [438817165,-2597150554,970550650,342223814,1626599904,1592990524,6389313,400,217110872,765495226,951370164,111886904,2401021848,88500228,55311776,328024627,3881442644,4],p [FF,J,b3,dj,dW,g,A,i,d,e,b,j,dE,FG,dq,h,x,bL] [1851862011,-12643528956,5194977064,7448551892,1085554360,2737790512,6596057364,545282286,2000,1431909432,4756850820,559434520,11320661612,276558880,442501140,1126787414,20091660848,20],p [FH,J,b3,dj,l1,g,A,i,d,U,e,b,j,dE,l2,h,x,bL] [1851862011,-12643528956,5194977064,7448551892,442501140,2737790512,6596057364,545282286,2000,1085554360,1431909432,4756850820,559434520,11320661612,276558880,1126787414,20091660848,20],p [rA,J,b3,dj,dW,A,i,d,dd,e,V,b,j,dE,rB,FJ,x,bL] [438817165,-2939374368,1312774464,1626599904,217110872,1592990524,334413940,400,88500228,1107719040,370622188,951370164,111886904,3085469476,55311776,684447628,4565890272,4],p [rA,J,y,b3,dj,dW,g,A,d,dd,b,j,dE,rB,FK,h,x,bL] [687325409,-4736895210,68268972,1932582216,2804312994,434221744,1590740340,2356476392,800,177000456,1902740328,223773808,3887231900,110623552,534193954,668827880,7677578148,8],p [gk,ef,J,bH,d5,b3,W,g,d,U,b,gl,dq,d9,c,x,bA,bL] [-19006267125,97034565340,89475867474,30954089627,424251285,10080914067,10732253109,6908640858,6000,3256663080,14270552460,829676640,1327503420,1254052275,24903139260,44972035933,19964664606,60],p [gk,ef,J,t,fh,d,U,e,b,gl,dq,h,gQ,eg,c,q,FL,bL] [-141754658085,751692650460,354896730780,700004261876,118299330260,6000,3256663080,699792420516,14270552460,829676640,1327503420,26757759030,100459984240,13613741628,24903139260,21741549930,25549179696,60],p [gk,ef,J,FM,b3,i,d,U,V,b,gl,dq,gQ,eg,c,x,bA,bL] [-7478868879,34977482340,-6254132540,1679545068,41386841996,5685036980,6800,3690884824,63509605520,16173292788,940300192,1504503876,34020047956,111266150,28223557828,25596627404,9671961432,68],p [gk,ef,J,bH,d,U,bR,b,fL,gl,dq,h,fj,c,q,w,x,bL] [-933917307,4692079460,5297032464,2173816182,400,217110872,664981562,951370164,893572559,55311776,88500228,1783850602,55943452,1660209284,1449436662,8723896639,8252682123,4],p [gk,ef,J,bH,t,z,d,U,e,b,gl,dq,h,eG,eH,c,q,bL] [-4480055481,23027190700,33307415244,12991869392,14245245412,17240666720,1200,651332616,11351547012,2854110492,165935328,265500684,5351551806,7346496492,335660712,4980627852,4348309986,12],p [gk,ef,J,bH,z,d,U,e,b,gl,dq,h,eG,eH,c,q,x,bL] [-4480055481,23027190700,33307415244,12991869392,31485912132,1200,651332616,11351547012,2854110492,165935328,265500684,5351551806,7346496492,335660712,4980627852,4348309986,14245245412,12]]
@[reducible] def c41:List FQ.C:=[p [ef,J,bH,d5,t,b3,dW,i,d,e,b,dq,FN,FP,c,x,bA,bL] [8705666988,6952824796,3394955096,335660712,8948156144,3567701204,651332616,1003241820,1200,3967011348,2854110492,265500684,165935328,1794769785,4980627852,12793511836,2896379780,12],p [ef,J,bH,d5,t,b3,dW,i,d,e,b,rt,dq,FQ,c,x,bA,bL] [8705666988,6952824796,3394955096,335660712,8948156144,3567701204,651332616,1003241820,1200,3967011348,2854110492,165935328,265500684,1794769785,4980627852,12793511836,2896379780,12],p [FR,J,dF,bH,b3,dj,dW,g,i,d,j,dq,l4,h,c,x,bA,bL] [-4340640528,-3378874752,-3329795574,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,573964775,567973476,15649376194,2306224929,14],p [gZ,J,bH,b3,dj,dW,g,i,d,j,dq,l4,d1,h,c,x,bA,bL] [-3230708670,-3378874752,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,1109931858,573964775,567973476,15649376194,2306224929,14],p [J,bH,b3,dj,dW,g,i,d,j,dq,l4,h,rC,ry,c,x,bA,bL] [-3378874752,1007393215,3779674888,2621379509,759888052,6390502570,596484015,1400,391604164,309750798,193591216,573964775,1010844954,3329795574,567973476,15649376194,2306224929,14]]
@[reducible] def c42:List FQ.C:=[p [y,b3,g,A,i,d,U,bR,e,l,b,j,bM,h2,h3,bS,dP,rF,b4] [4373846410,4469509380,10561016564,4373846410,675018000,2000,1061479680,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,347437300,4330170882,2764068179,2764068179,20],p [y,b3,g,A,i,d,bR,e,l,b,j,bM,eT,eU,h4,bS,dP,rG,b4] [4373846410,4469509380,10561016564,4373846410,675018000,2000,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,1061479680,347437300,4330170882,2764068179,2764068179,20],p [y,b3,g,A,i,d,bR,e,l,b,j,bM,eT,eU,bS,dP,ff,rH,b4] [4373846410,4469509380,10561016564,4373846410,675018000,2000,6586763336,4830323408,1918930840,1162683160,517853080,11481774892,543006020,1061479680,4330170882,2764068179,347437300,2764068179,20],p [bk,b3,g,i,d,o,V,l,b,j,e9,bS,dP,lb,ff,h5,d8,b4] [641679930,1273775616,5211411168,202505400,600,109808265,2423076252,575679252,348804948,155355924,2420599451,1055400506,318443904,162901806,104231190,318443904,2624307846,6],p [rM,lh,y,z,W,g,A,d,j,eE,e9,dV,h,bS,e8,rN,d6,lj,b4] [162901806,104231190,1312153923,575679252,63812448,3370116267,1312153923,600,155355924,987338130,1837386589,1776867597,202505400,193423993,644247516,312693570,348804948,318443904,6],p [y,b3,dC,g,i,d,U,bR,e,b,j,dK,lQ,bS,dP,c,lR,x,b2] [4633579575,6306032770,1576768320,2691555051,1224498930,3000,26821200,9368293394,4847045692,3747950550,825058350,19588573068,769185510,7796974443,3918581541,11800903305,3918581541,40534804230,30],p [y,b3,g,i,d,dd,bR,e,b,j,dK,hl,lT,bS,dP,c,lU,x,b2] [4633579575,6306032770,2691555051,1224498930,3000,1576768320,9368293394,4847045692,3747950550,825058350,19588573068,26821200,769185510,7796974443,3918581541,11800903305,3918581541,40534804230,30],p [y,b3,g,i,d,bR,e,b,j,dK,lW,hl,bS,dP,fs,c,lX,x,b2] [4633579575,6306032770,2691555051,1224498930,3000,9368293394,4847045692,3747950550,825058350,19588573068,1576768320,26821200,7796974443,3918581541,769185510,11800903305,3918581541,40534804230,30],p [bX,wq,y,b3,da,g,i,d,bR,e,j,q1,dP,eL,wr,ws,c,x,b2] [4672236273,230755653,3726192009,1886852837,14870982,3137636259,367349679,900,2806522423,1437259928,247517505,6983111907,1173343815,1124385165,8046360,473030496,1204152855,12145570287,9],p [e5,dU,J,jn,dC,g,d,U,j,dl,d1,fx,ql,c,qm,w,D,x,b2] [-308905305,6999482312,2882311452,8287036012,210235776,4713285004,400,3576160,110007780,102558068,166575580,163266524,2882311452,2191264384,2882311452,6824160420,2195880060,5404640564,4],p [e5,dU,J,bH,y,dC,d,U,e,j,dl,jp,d1,fx,jq,qn,D,x,b2] [2222262537,-19549883560,-12156495060,661512472,13147586304,1261414656,2400,21456960,11645382696,660046680,615348408,14141032476,999453480,979599144,14141032476,9992395140,13175280360,31766330912,24],p [e5,dU,J,qp,dC,g,d,U,j,dl,jp,d1,fx,jq,c,w,D,x,b2] [1453948393,-2575107400,-2522413108,8287036012,420471552,9426570008,800,7152320,220015560,205116136,2522413108,333151160,326533048,2522413108,4382528768,13648320840,4391760120,10809281128,8],p [hw,g5,bd,bu,g,A,f,d,bN,e,l,B,b,j,df,bv,hx,lR,bg] [3975911967,5630993961,4527605965,489382050,6684012897,501359691,3141374490,786915870,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,523562160,2401726482,2401726482,15],p [hw,g5,bd,g,A,f,U,bN,e,l,B,b,j,df,jB,hy,hx,lU,bg] [3975911967,5630993961,4527605965,6684012897,501359691,3141374490,489382050,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,523562160,786915870,2401726482,2401726482,15],p [hw,g5,bd,g,A,f,bN,e,l,B,b,j,df,qG,hy,hx,qH,lX,bg] [3975911967,5630993961,4527605965,6684012897,501359691,3141374490,5079299963,1624272469,15548324505,6299836020,423456240,630395895,6744659766,489382050,786915870,2401726482,523562160,2401726482,15],p [hw,yj,g5,bd,g,f,bN,l,b,j,jC,dV,yk,hx,eQ,ym,yn,d8,bg] [3091945502,453753872,4445683034,3565066764,5783567572,2722524558,4489463668,13475214571,366995408,546343109,10762320270,280698311,172300632,2013632608,5459857884,681993754,424131110,515178595,13],p [du,bY,d7,e6,z,g,f,d,l,B,N,bW,el,eR,ql,c,qm,D,bg] [-1047792869,13955668064,5315280420,70895271,6780615824,11519425423,837699864,209844232,10775167948,1679956272,130501880,139616576,13128536668,42026393,5034253184,1367902472,5034253184,3201820842,4],p [yU,bY,yV,fc,z,g,f,d,B,N,bW,yW,el,yX,r2,c,D,yY,bg] [238170651,2015621684,176534036,4182592678,3390307912,8560075916,418849932,104922116,839978136,65250940,69808288,105770124,1034893818,56460832,105770124,683951236,1246434066,141790542,2],p [du,bY,d7,e6,fc,yZ,z,g,f,d,B,N,bW,jp,el,jq,c,D,bg] [97018571,1338091700,-162230956,56460832,1811237734,84052786,3390307912,4099670188,418849932,104922116,839978136,65250940,69808288,218691788,1260737146,218691788,683951236,1811042386,2],p [bX,y,b3,l1,g,i,d,U,bR,e,b,j,dE,ru,dP,c,Fn,x,bL] [22222344132,22345655676,17838506020,1327503420,28001543628,5016209100,6000,3256663080,20092080848,6549303124,14270552460,1678303560,33961984836,829676640,9482646717,2557483584,9482646717,82620638220,60],p [bX,y,b3,g,i,d,dd,bR,e,b,j,dE,l2,hT,dP,c,Fq,x,bL] [22222344132,22345655676,17838506020,28001543628,5016209100,6000,1327503420,20092080848,6549303124,14270552460,1678303560,33961984836,829676640,3256663080,9482646717,2557483584,9482646717,82620638220,60],p [bX,y,b3,g,i,d,bR,e,b,j,dE,rv,hT,dP,rw,c,Fs,x,bL] [22222344132,22345655676,17838506020,28001543628,5016209100,6000,20092080848,6549303124,14270552460,1678303560,33961984836,1327503420,3256663080,9482646717,829676640,2557483584,9482646717,82620638220,60],p [Fu,y,b3,da,g,i,d,bR,e,j,l3,bS,dP,eD,Fv,Fw,c,x,bL] [82967664,1123448361,1617162376,500064678,1489011285,501620910,600,1875857504,88190344,167830356,4223176116,1011104271,873254970,1427055246,325666308,132750342,1366865565,7761999144,6]]
@[reducible] def c43:List FQ.C:=[p [bX,ld,lf,y,b3,g,A,i,d,U,bR,e,l,j,eE,dP,rK,d6,h5,b4] [8660341764,543006020,347437300,8704017292,4469509380,10561016564,8704017292,675018000,2000,425735441,6586763336,4830323408,1918930840,517853080,12644458052,1721756279,1042311900,1162683160,635744239,20],p [bX,ld,lf,y,b3,g,A,i,d,bR,l,j,eE,dV,dP,lg,d6,h5,d8,b4] [4589188369,352953913,225834245,5094546224,2017730945,5824626989,5094546224,438761700,1300,3565747527,1247305046,336604502,7722711087,1288127101,1395869618,677502735,755744054,689961792,86096254,13],p [bX,rL,lh,y,b3,g,A,i,d,bR,l,j,eE,e9,dV,dP,lg,d6,h5,b4] [4139762500,325803612,208462380,4694189096,1816432422,5320149519,4694189096,405010800,1200,3232667370,1151358504,310711848,7023776052,39982139,1297909809,1262274948,651607224,697609896,636887808,12]]
end _FC9_0
private theorem _k0:FQ.allOk 1 _FC9_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC9_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC9_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC9_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC9_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC9_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC9_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC9_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC9_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC9_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC9_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _FC9_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _FC9_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _FC9_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _FC9_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC9_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _FC9_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _FC9_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 15 _FC9_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _FC9_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _FC9_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _FC9_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _FC9_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _FC9_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _FC9_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _FC9_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _FC9_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _FC9_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _FC9_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _FC9_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _FC9_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _FC9_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _FC9_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _FC9_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _FC9_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _FC9_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _FC9_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _FC9_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _FC9_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 17 _FC9_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _FC9_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _FC9_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 18 _FC9_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 19 _FC9_0.c43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashG32x68pc70e8dc82a:MixRules62 .psi 32 ⟨1833653422,1833653422,-1722762757,437384641,985830724,-1423199365,-315404317,0,58134158,1519145907,25892654,33750900,-531538527,100,53073984,0,17371865⟩ 27150301:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o5,o6,u3,k4⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩
  ·rcases compatibleZero67x0 (mix) o5 (by decide) with ⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩
   ·exact _P fun z=>FQ.f15 _k13 0 o5 ezr erz ue kwz h.q.hi h.pay.pole.1 h.cz o6 k4 m7 un h.q.hc h.pay.pos z
   ·exact _P fun z=>FQ.f15 _k13 1 o5 ezr erz ue kwz h.q.hi h.pay.pole.1 o6 k4 un h.q.hc h.pay.pos m7 u6 z
  ·rcases compatibleZero67x1 (mix) o5 (by decide) with ⟨o3,o8⟩|⟨o3,o8,m3⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·rcases h.zeros60 with ⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩
     ·rcases h.cash67 with o4|⟨o4,m6⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o4)
      ·exact _P fun z=>FQ.f16 _k19 0 o5 o1 ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.pay.pos o8 o6 m6 hz.hw z
     ·exact _P fun z=>FQ.f16 _k19 1 o5 o1 ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos o8 o6 ut o2 h.limit o9 z
     ·exact _P fun z=>FQ.f16 _k19 2 o5 o1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut m4 o2 h.limit z
     ·exact _P fun z=>FQ.f16 _k19 3 o5 o1 ezr ez erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o8 o6 m4 h.limit z
     ·exact _P fun z=>FQ.f16 _k19 4 o5 o1 u0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut m4 o2 re z
     ·rcases h.zero66 with o4|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·rcases h.vCases with o0|⟨o0,m8,k0,k5,p3,p6⟩
       ·rcases h.zero67 with m1|m1|m1|⟨m1,u7⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 o2)
        ·exact False.elim (FQ.f3 _k2 0 o9 m1)
        ·exact _P fun z=>FQ.f16 _k19 5 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 6 o5 o1 erz h.q.hL u7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 7 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut m4 o2 z
        ·exact _P fun z=>FQ.f16 _k19 8 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 9 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
        exact False.elim (FQ.f7 _k6 0 o5 o0 o1 h.q.hv.2 u0 h.q.he.1 vr vw)
      ·exact _P fun z=>FQ.f16 _k19 10 o5 o1 ez h.q.hv.2 u0 erz h.q.hL h.cz h.q.hc o8 o6 ut m4 o2 o4 z
     ·rcases h.zero66 with o4|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·rcases h.vCases with o0|⟨o0,m8,k0,k5,p3,p6⟩
       ·rcases h.zero67 with m1|m1|m1|⟨m1,u7⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 o2)
        ·exact False.elim (FQ.f3 _k2 0 o9 m1)
        ·exact _P fun z=>FQ.f16 _k19 5 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 6 o5 o1 erz h.q.hL u7 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 11 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut m4 o2 z
        ·exact _P fun z=>FQ.f16 _k19 8 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
        ·exact _P fun z=>FQ.f16 _k19 9 o5 o1 erz h.q.hL m1 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
        exact False.elim (FQ.f7 _k6 0 o5 o0 o1 h.q.hv.2 u0 h.q.he.1 vr vw)
      ·exact _P fun z=>FQ.f16 _k19 12 o5 o1 ez h.q.hv.2 u0 erz h.q.hL h.cz h.q.hc o8 o6 ut m4 o2 o4 z
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·rcases step53 T (65) with o4|o4
      ·rcases splitGap53 h.modT (by decide) (16) with o0|o0
       ·exact _P fun z=>FQ.f16 _k19 13 o5 ezr av erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.he.1 h.q.hc o8 o6 o9 o0 z
       ·exact False.elim (FQ.f2 _k1 0 un o0 o4)
      ·rcases splitGap53 h.modT (by decide) (16) with o0|o0
       ·exact _P fun z=>FQ.f16 _k19 14 o5 h.pay.floor ezr o4 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o8 o6 o9 az o0 z
       ·exact _P fun z=>FQ.f16 _k19 15 o5 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 o0 o9 z
    ·rcases h.zeros60 with ⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩
     ·rcases h.cash67 with o4|⟨o4,m6⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o4)
      ·exact _P fun z=>FQ.f16 _k19 16 o5 ezr erz ue h.q.hL h.cz h.q.hv.1 un h.q.hc o8 o6 m6 o1 az hz.hw z
     ·exact _P fun z=>FQ.f16 _k19 17 o5 ezr ez h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc o8 o6 o1 h.limit o9 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k19 18 o5 erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut m4 o2 h.limit z
     ·rcases h.zero66 with o4|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f16 _k19 19 o5 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 20 o5 erz h.q.hL m8 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit o4 z
       ·exact _P fun z=>FQ.f16 _k19 21 o5 erz h.q.hL o0 h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut m4 o2 z
       ·exact _P fun z=>FQ.f16 _k19 22 o5 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k19 23 o5 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f16 _k20 0 o5 ezr erz h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc o8 o6 m4 o4 z
       ·exact _P fun z=>FQ.f16 _k20 1 o5 ezr erz h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc o8 o6 o4 z
       ·exact _P fun z=>FQ.f16 _k20 2 o5 erz h.q.hL o0 h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc o8 o6 ut m4 o2 z
       ·exact _P fun z=>FQ.f16 _k20 3 o5 ezr erz h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc o8 o6 o4 z
       ·exact _P fun z=>FQ.f16 _k20 4 o5 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 o4 z
     ·exact _P fun z=>FQ.f16 _k20 5 o5 u0 erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hc o8 o6 ut m4 o2 re z
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·exact _P fun z=>FQ.f16 _k19 19 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k20 6 o5 erz ue h.q.hL m6 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k20 7 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut m4 o2 hz.hw z
      ·exact _P fun z=>FQ.f16 _k20 8 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k20 9 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit hz.hw z
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·exact _P fun z=>FQ.f16 _k19 19 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k20 6 o5 erz ue h.q.hL m6 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k20 10 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut m4 o2 hz.hw z
      ·exact _P fun z=>FQ.f16 _k20 8 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k19 23 o5 erz h.q.hL o4 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ut o2 h.limit z
   ·exact _P fun z=>FQ.f16 _k20 11 o5 h.pay.floor ezr erz h.q.hL h.pay.pole.1 h.q.ha h.q.hv.1 h.q.hr un h.q.hc h.pay.pos o8 o6 m3 z
  ·obtain ⟨o3,o8⟩:=compatibleZero67x2 (mix) o5 (by decide)
   rcases h.fix with o1|⟨o1,o7,u1⟩
   ·rcases h.noGPay with o2|⟨o2,o9⟩|o2
    ·exact _P fun z=>FQ.f16 _k20 12 o5 o2 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o8 o6 ut az o1 z
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f16 _k20 13 o5 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.hc o8 o6 ut o2 o1 re z
   ·rcases h.cash67 with o2|⟨o2,o9⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o2)
    ·exact _P fun z=>FQ.f16 _k20 14 o5 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o8 o6 ur o9 z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·obtain ⟨o1,o7⟩:=compatibleZero67x3 (mix) o5 (by decide)
    exact _P fun z=>FQ.f15 _k13 2 ez h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc o6 o7 ut o5 rb o3 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·obtain ⟨o2,o9⟩:=compatibleZero67x3 (mix) o5 (by decide)
     exact _P fun z=>FQ.f16 _k20 15 h.pay.floor ezr erz ue h.q.hL h.cz h.q.hv.1 un h.q.hc o6 o9 o5 o7 az hz.hw z
  ·rcases compatibleZero67x4 (mix) o5 (by decide) with ⟨o3,o8,m3⟩|⟨o3,o8,m3⟩|⟨o3,o8⟩
   ·exact _P fun z=>FQ.f15 _k13 3 ez h.q.hL kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos m3 kz ut o6 o5 uk z
   ·exact _P fun z=>FQ.f15 _k13 4 ez h.q.hL kwz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos o8 m3 kz ut o6 o5 uk z
   ·exact _P fun z=>FQ.f15 _k13 5 ez o8 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos kz ut o6 o3 uk h.q.he.2 z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·rcases hf with o3|o3
   ·rcases compatibleFar67x0 (costs53 mix hp) o5 (by decide) with ⟨o1,o7⟩|⟨o1,o7,u1⟩
    ·exact _P fun z=>FQ.f17 _k33 0 h.pay.floor o6 o7 h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hK o3 cm z
    ·exact _P fun z=>FQ.f16 _k20 16 o6 h.so ie uv h.q.hL o1 h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg u1 ut o3 cm z
   ·rcases compatibleFar67x0 (costs53 mix hp) o5 (by decide) with ⟨o1,o7⟩|⟨o1,o7,u1⟩
    ·exact _P fun z=>FQ.f17 _k33 1 o6 o7 o3 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o5 cm z
    ·exact _P fun z=>FQ.f17 _k33 2 o6 o3 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg u1 o5 cm z
  ·rcases h.far1 hg more o5 with o3|o3
   ·obtain ⟨o1,o7,u1⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
    rcases hf with o2|o2
    ·exact _P fun z=>FQ.f16 _k20 17 o5 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg o6 u1 ut o2 cm z
    ·exact _P fun z=>FQ.f17 _k33 3 o5 o2 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o6 u1 cm z
   ·rcases hf with o1|o1
    ·rcases h.bucket hg with o2|⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 1 o2 o3)
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f16 _k20 18 o5 o9 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos o6 u4 o3 ut o1 z
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f16 _k20 19 o5 o2 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos o6 u4 o9 ut o1 z
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f16 _k20 20 o5 h.so ie uv h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos o6 u4 ut o2 o9 o1 z
    ·rcases h.bucket hg with o2|⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 1 o2 o3)
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f17 _k33 4 o5 o9 o1 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos o6 u4 o3 z
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f17 _k33 5 o5 o2 o1 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos o6 u4 o9 z
     ·obtain ⟨o4,m6,u4⟩:=compatibleFar67x1 (costs53 mix hp) o5 (by decide)
      exact _P fun z=>FQ.f17 _k33 6 o5 o1 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos o6 u4 o2 o9 z
  ·rcases compatibleFar67x2 (costs53 mix hp) o5 (by decide) with ⟨o3,o8,m3⟩|⟨o3,o8⟩
   ·exact _P fun z=>FQ.f16 _k20 21 her ie uv h.q.hi h.b0 h.cz o8 h.pay.pos hg m3 o5 ut u3 cm gr ef z
   ·exact _P fun z=>FQ.f17 _k33 7 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz o8 o3 u3 cm gr hw z
  ·obtain ⟨o3,o8⟩:=compatibleFar67x3 (costs53 mix hp) o5 (by decide)
   exact _P fun z=>FQ.f17 _k33 8 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz u3 o8 o5 cm gr hw z
  ·obtain ⟨o3,o8⟩:=compatibleFar67x4 (costs53 mix hp) o5 (by decide)
   exact _P fun z=>FQ.f17 _k33 9 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz o6 o8 o5 cm gr hw z

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n3:=h.q.he.1;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q1:=h.q.ha;have Q4:=h.cz;have Q6:=h.b0;have Q7:=h.so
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
   ·rcases nu2 with o3|o3
    ·obtain ⟨o2,o9⟩:=eqn2
     exact _P fun z=>FQ.f18 _k42 0 Q7 av n9 Q6 p9 Q4 hL Q1 n5 n3 n7 n2 hg o9 wax1 hs o3 o2 z
    ·obtain ⟨o2,o9⟩:=eqn2
     exact _P fun z=>FQ.f17 _k33 10 Q7 ie uv n9 Q6 p9 Q4 hL n7 n2 hg o9 wax1 ut hs o3 o2 z
   ·rcases nu2 with o3|o3
    ·obtain ⟨o2,o9,u0,m4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k42 1 Q7 av n9 Q6 p9 Q4 Q1 n5 n3 n7 n2 hg m4 wax1 wax3 hs o3 o2 z
    ·obtain ⟨o2,o9,u0,m4⟩:=eqn2
     exact _P fun z=>FQ.f17 _k33 11 Q7 ie uv n9 Q6 p9 Q4 n7 n2 hg m4 wax1 wax3 ut hs o3 o2 z
   ·rcases nu2 with o3|o3
    ·obtain ⟨o2,o9,u0,m4⟩:=eqn2
     exact _P fun z=>FQ.f18 _k42 2 Q7 av n9 Q6 p9 Q4 Q1 n5 n3 n7 n2 hg m4 wax1 hs o3 wax3 o2 z
    ·obtain ⟨o2,o9,u0,m4⟩:=eqn2
     exact _P fun z=>FQ.f17 _k33 12 Q7 ie uv n9 Q6 p9 Q4 n7 n2 hg m4 wax1 ut hs wax3 o3 o2 z
   ·rcases nu2 with o3|o3
    ·obtain ⟨o2,o9,u0⟩:=eqn2
     exact _P fun z=>FQ.f18 _k42 3 g0x0 av n9 p9 Q4 h.q.hr un n3 n7 n2 rv hs o3 u0 wax2 lmu2 uk z
    ·obtain ⟨o2,o9,u0⟩:=eqn2
     exact _P fun z=>FQ.f16 _k20 22 g0x0 n9 p9 Q4 n3 n7 n2 rv ur hs wax0 u0 wax2 h.q.hs uk z
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with o3|o3
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f19 _k43 0 hk y2 y Q7 av n9 Q6 p9 Q4 hL Q1 n5 n3 n2 g0x0 o3 o1 cm lmu2 z
    ·exact _P fun z=>FQ.f19 _k43 1 hk y2 y Q7 av n9 Q6 p9 Q4 Q1 n3 n2 g0x0 ur o3 o1 cm lmu2 uk z
   ·rcases nu with o1|o1
    ·exact _P fun z=>FQ.f19 _k43 2 hk y2 y Q7 av n9 Q6 p9 Q4 Q1 n3 n2 g0x0 rv ur o1 o3 cm lmu z
    ·exact _P fun z=>FQ.f18 _k42 4 y2 y Q7 ie uv n9 Q6 Q4 n2 g0x0 rv ur ut hs o3 o1 cm lmu2 z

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
   ·exact False.elim (FQ.f8 _k7 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·obtain ⟨o3,o8,m3⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k33 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg m3 wax2 z
   ·obtain ⟨o3,o8⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (14) with o1|o1
    ·rcases step53 r (28) with o2|o2
     ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o2)
     ·rcases h.uCases with o4|⟨o4,m6,u4,u9,k6⟩
      ·exact _P fun z=>FQ.f17 _k33 14 wax0 high.eq o2 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hc h.pay.pos hg o8 wax1 o1 o4 z
      ·exact False.elim (FQ.f9 _k8 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 u4 hg o1 h.q.he.2)
    ·exact _P fun z=>FQ.f17 _k33 15 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos o8 wax1 o1 ut z
   ·obtain ⟨o3,o8,m3,m7⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact _P fun z=>FQ.f17 _k33 16 wax0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos hg m7 wax3 z
   ·obtain ⟨o3,o8,m3⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with o1|o1
    ·rcases splitGap53 h.q.hp (by decide) (10) with o2|o2
     ·exact False.elim (FQ.f9 _k8 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o2 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 2 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o2 o1)
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.uCases with o4|⟨o4,m6,u4,u9,k6⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with o0|o0
       ·exact _P fun z=>FQ.f16 _k20 23 wax0 g0x0 o1 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 m3 o0 o2 o4 z
       ·exact _P fun z=>FQ.f16 _k21 0 wax0 g0x0 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 m3 o0 o2 o4 z
      ·exact _P fun z=>FQ.f17 _k33 17 wax0 high.eq h.so h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos m6 u4 hg wax2 m3 um z
     ·exact _P fun z=>FQ.f17 _k33 18 wax0 o9 o2 high.eq h.so ie h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 m3 u8 z
   ·obtain ⟨o3,o8,m3,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
    ·rcases h.mains60 high with ⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4,u5⟩|⟨o2,o9,u0,m4,u5⟩
     ·rcases h.cash67 with o4|⟨o4,m6⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o4)
      ·rcases splitGap53 h.q.hp (by decide) (10) with o0|o0
       ·exact _P fun z=>FQ.f17 _k33 19 wax0 g0x0 high.eq lm av h.cz wax1 h.q.ha h.q.hc h.pay.pos m3 wax2 m6 o0 o1 h.q.he.2 z
       ·rcases h.uCases with m1|⟨m1,u7,k3,k8,k9⟩
        ·rcases splitGap53 h.modT (by decide) (10) with m0|m0
         ·rcases step53 p (18) with m5|m5
          ·rcases step53 a (1) with m9|m9
           ·exact False.elim (FQ.f11 (x10:=0) _k9 0 wax0 high.eq g0x0 h.q.hi un h.q.he.1 o0 m6 m0 m5 m9)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with u2|u2
            ·exact False.elim (FQ.f2 _k1 1 m9 u2 ay)
            ·rcases step53 k (26) with d10x0|d10x0
             ·exact False.elim (FQ.f11 _k9 1 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 m6 m0 d10x0 m5)
             ·exact _P fun z=>FQ.f17 _k33 20 wax0 g0x0 high.eq d10x0 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 m6 m0 o1 m1 m5 z
          ·rcases step53 k (26) with m9|m9
           ·exact _P fun z=>FQ.f17 _k33 21 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc m3 wax2 o0 high.w5 m6 m0 m9 m1 z
           ·exact _P fun z=>FQ.f17 _k33 22 wax0 g0x0 high.eq m9 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 o0 m6 m0 o1 m1 z
         ·rcases step53 k (26) with m5|m5
          ·exact _P fun z=>FQ.f17 _k33 23 wax0 g0x0 high.eq ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m3 wax2 o0 high.w5 m6 m5 m1 z
          ·rcases step53 T (46) with m9|m9
           ·rcases splitGap53 h.modT (by decide) (11) with u2|u2
            ·exact _P fun z=>FQ.f17 _k34 0 wax0 g0x0 high.eq m5 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 o0 m6 u2 o1 m1 z
            ·exact False.elim (FQ.f2 _k1 2 un u2 m9)
           ·rcases splitGap53 h.modT (by decide) (11) with u2|u2
            ·exact False.elim (FQ.f2 _k1 3 m9 u2 m1)
            ·exact _P fun z=>FQ.f17 _k34 1 wax0 g0x0 high.eq h.pay.floor m5 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 o0 u2 o1 m1 z
        ·rcases splitGap53 h.q.hp (by decide) (11) with m0|m0
         ·rcases step53 T (49) with m5|m5
          ·exact _P fun z=>FQ.f17 _k34 2 wax0 g0x0 high.eq lm h.pay.floor h.cz wax1 h.q.hc k3 m3 wax2 m6 m0 m5 o1 um z
          ·rcases step53 k (26) with m9|m9
           ·exact _P fun z=>FQ.f16 _k21 1 wax0 g0x0 m5 ie h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos m3 wax2 o0 high.w5 m9 um z
           ·exact _P fun z=>FQ.f17 _k34 3 g0x0 lm h.pay.floor m9 m5 h.q.hi h.cz wax1 h.q.hc k3 m3 wax2 high.w5 m0 o1 um z
         ·exact _P fun z=>FQ.f17 _k34 4 wax0 g0x0 high.eq h.pay.floor h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 m0 high.w5 m6 o1 um z
     ·rcases splitGap53 h.q.hp (by decide) (10) with o4|o4
      ·rcases step53 p (53) with o0|o0
       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 2 wax0 high.eq g0x0 h.q.hv.2 o9 h.q.hv.1 m4 o4 h.q.he.2 o0)
       ·exact _P fun z=>FQ.f17 _k34 5 wax0 high.eq o0 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc hg m3 wax2 ut o4 o2 h.q.he.2 high.w2 z
      ·exact _P fun z=>FQ.f17 _k34 6 wax0 g0x0 high.eq o9 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m3 wax2 o4 ut m4 o2 o1 z
     ·rcases splitGap53 h.q.hp (by decide) (10) with o4|o4
      ·exact False.elim (FQ.f6 _k5 0 lm h.q.ha o9 hg o4 o1 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k34 7 wax0 g0x0 high.eq lm h.q.hi h.cz wax1 h.q.hc o9 m3 wax2 o4 ut m4 o2 o1 z
     ·exact _P fun z=>FQ.f17 _k34 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.he.1 h.q.hc m3 wax2 ut o9 m4 o2 o1 z
     ·exact _P fun z=>FQ.f17 _k34 8 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.he.1 h.q.hc m3 wax2 ut o9 m4 o2 o1 z
    ·rcases h.mains60 high with ⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4,u5⟩|⟨o2,o9,u0,m4,u5⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 k1)
     ·exact _P fun z=>FQ.f17 _k34 9 wax0 g0x0 o7 o1 high.eq ie h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc m3 wax2 m4 k2 high.w2 z
     ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi u0 h.q.he.2 high.w2)
     ·exact False.elim (FQ.f6 _k5 2 o1 o7 ie o9 high.w2)
     ·exact False.elim (FQ.f6 _k5 2 o1 o7 ie o9 high.w2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o3,o8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2,k1⟩|⟨o1,o7,u1,m2,k1⟩
     ·rcases h.cash67 with o2|⟨o2,o9⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o2)
      ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with o0|o0
        ·exact _P fun z=>FQ.f17 _k34 10 g0x0 lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc o8 y7 wax0 o9 o0 h.q.he.2 high.w2 z
        ·exact _P fun z=>FQ.f17 _k34 11 g0x0 high.eq lm h.pay.floor av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o8 y7 o0 wax0 o9 o4 z
       ·exact False.elim (FQ.f1 _k0 0 o1 k6)
     ·exact _P fun z=>FQ.f17 _k34 12 g0x0 high.eq lm h.q.hL o7 h.q.hi h.cz h.q.hv.1 h.q.hc o8 y7 ut wax0 m2 o1 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 13 g0x0 high.eq ie uv h.q.hL h.q.hi h.cz h.q.hc o8 y7 ut high.w5 wax0 m2 o1 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 14 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o8 y7 ut wax0 o7 m2 o1 z
     ·exact _P fun z=>FQ.f17 _k34 14 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o8 y7 ut wax0 o7 m2 o1 z
    ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·obtain ⟨o2,o9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k34 15 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz h.q.hc wax1 o9 ge8 o7 high.w2 z
     ·obtain ⟨o1,o7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k34 16 g0x0 high.eq lm h.q.hL o8 h.q.hi h.cz h.q.hv.1 h.q.hc wax1 o7 ut ge8 m7 o3 high.w2 z
     ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
      ·obtain ⟨o2,o9⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact _P fun z=>FQ.f17 _k34 17 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc o8 wax1 o9 ut ge8 m7 o3 o1 z
      ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·obtain ⟨o1,o7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k34 18 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 o7 ut ge8 o8 m7 o3 z
     ·obtain ⟨o1,o7⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact _P fun z=>FQ.f17 _k34 18 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 o7 ut ge8 o8 m7 o3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with o3|⟨o3,o8⟩|o3
   ·exact _P fun z=>FQ.f17 _k34 19 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y o3 z
   ·exact _P fun z=>FQ.f17 _k34 20 o3 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz o8 h.q.hv.1 h.q.he.1 h.pay.pos y2 y z
   ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
    ·rcases h.mains60 high with ⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4,u5⟩|⟨o2,o9,u0,m4,u5⟩
     ·rcases h.cash67 with o4|⟨o4,m6⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o4)
      ·exact _P fun z=>FQ.f17 _k34 21 g0x0 high.eq g0x1 lm av h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos y2 y o3 m6 o1 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 22 g0x0 high.eq g0x1 lm h.q.hL o9 h.q.hi h.cz h.q.hv.1 y2 y o3 ut m4 o2 high.w2 z
     ·exact _P fun z=>FQ.f17 _k34 23 g0x0 high.eq g0x1 lm h.q.hL h.q.hi h.cz h.q.ha o9 y2 y o3 ut m4 o2 o1 z
     ·exact _P fun z=>FQ.f17 _k35 0 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.he.1 y2 y o3 ut o9 m4 o2 o1 z
     ·exact _P fun z=>FQ.f17 _k35 0 g0x0 high.eq g0x1 lm ie h.q.hL h.cz h.q.he.1 y2 y o3 ut o9 m4 o2 o1 z
    ·exact _P fun z=>FQ.f17 _k35 1 g0x0 o7 o1 high.eq g0x1 h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz y2 y o3 k2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with o3|⟨o3,o8,m3⟩|o3
   ·exact _P fun z=>FQ.f17 _k35 2 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 o3 z
   ·exact _P fun z=>FQ.f17 _k35 3 o3 g0x0 lm h.so av h.q.hi h.b0 h.pay.pole.1 h.cz o8 un h.q.he.1 h.pay.pos y2 y g0x1 high.w2 z
   ·exact _P fun z=>FQ.f17 _k35 4 g0x0 high.eq lm h.pay.floor ie av uv h.q.hL h.q.hi h.cz y2 y o3 g0x1 ut high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>FQ.f17 _k35 5 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos y2 y g0x1 cm high.w2 z
theorem cashG32x68p11897e1fef:MixRules62 .skip 32 ⟨1731521856,1176525461,-1704341222,360745012,989038132,1349767145,-368606339,0,141251002,5000,27476527,40484075,-467620194,100,38357282,0,34910785⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o5,o6,u3,k4⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩
  ·exact _P fun z=>FQ.f14 _k12 0 ezr erz kwz h.q.hi h.pay.pole.1 h.cz o6 k4 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.bi uk z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·exact _P fun z=>FQ.f15 _k13 6 o5 o3 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o6 o9 h.bi z
    ·exact _P fun z=>FQ.f15 _k13 7 o5 o3 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o6 ut o1 h.limit o7 z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f15 _k13 8 o5 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o2 z
     ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 10 o5 h.q.hv.2 erz h.q.hL o9 o2 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 11 o5 h.q.hv.2 u1 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f15 _k13 14 o5 o3 ezr erz h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o6 m2 h.bi o2 z
     ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 16 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f15 _k13 17 o5 h.q.hv.2 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 18 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 18 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k13 21 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 18 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 18 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact False.elim (FQ.f7 _k6 0 o5 o2 o3 h.q.hv.2 u1 h.q.he.1 vr vw)
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 22 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 22 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k14 0 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 22 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k13 22 o5 o3 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact False.elim (FQ.f7 _k6 0 o5 o2 o3 h.q.hv.2 u1 h.q.he.1 vr vw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f15 _k14 1 o5 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o6 o7 h.bi z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·exact _P fun z=>FQ.f15 _k14 2 o5 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 o9 o3 h.bi z
    ·exact _P fun z=>FQ.f15 _k14 3 o5 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc o6 o3 h.bi h.limit o7 z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f15 _k13 8 o5 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o2 z
     ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k14 4 o5 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 11 o5 h.q.hv.2 u1 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f15 _k14 5 o5 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc o6 m2 h.bi o2 z
     ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 16 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f15 _k13 17 o5 h.q.hv.2 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 6 o5 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 7 o5 erz h.q.hL m6 o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k13 21 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 8 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 9 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 20 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact _P fun z=>FQ.f15 _k14 10 o5 o9 o2 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr o6 o3 m2 h.bi u8 z
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 11 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 12 o5 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k14 0 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 13 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f15 _k14 14 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 o0 o2 z
       ·exact _P fun z=>FQ.f15 _k13 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 15 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 23 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k13 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k13 13 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact _P fun z=>FQ.f15 _k14 15 o5 o9 o2 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr o6 m2 h.bi u8 vw z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact _P fun z=>FQ.f15 _k14 16 o5 o1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o6 ut az h.bi o3 z
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases h.zeros60 with ⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·exact _P fun z=>FQ.f15 _k14 17 o5 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc o6 o1 h.bi h.limit o9 z
     ·exact _P fun z=>FQ.f15 _k14 18 o5 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m4 h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f15 _k14 19 o5 ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc o6 ut m4 h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f15 _k14 20 o5 h.q.hv.2 u0 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut m4 h.bi o3 z
     ·exact _P fun z=>FQ.f15 _k14 21 o5 ezr h.q.hv.2 erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc o6 o1 m4 h.bi h.limit z
     ·exact _P fun z=>FQ.f15 _k14 22 o5 ezr h.q.hv.2 uv erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc o6 m4 h.bi h.limit z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f15 _k14 23 o5 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 o7 h.bi z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact False.elim (FQ.f8 _k7 3 o1 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o5 az hz.hw)
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f15 _k15 0 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 ut o5 o1 h.bi o3 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f15 _k15 1 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 o5 o7 h.bi z
  ·exact _P fun z=>FQ.f14 _k12 1 h.q.hv.2 uv h.q.hL kwz h.cz h.q.he.1 h.q.hc h.pay.pos kz ut o6 o5 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·rcases hf with o3|o3
   ·exact _P fun z=>FQ.f16 _k21 2 h.pay.floor o6 ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hK o3 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k21 3 o6 o3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg o5 cm h.bi z
  ·rcases h.far1 hg more o5 with o3|o3
   ·rcases hf with o1|o1
    ·exact _P fun z=>FQ.f15 _k15 2 o5 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg o6 ut o1 cm h.bi um z
    ·rcases splitGap53 h.q.hp (by decide) (17) with o2|o2
     ·exact _P fun z=>FQ.f16 _k21 4 o5 o1 h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg o6 cm o2 z
     ·exact _P fun z=>FQ.f16 _k21 5 o5 o1 h.so ie av h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos hg o6 o2 ut cm h.bi z
   ·exact _P fun z=>FQ.f15 _k15 3 o5 h.so ie h.q.hL h.q.hi h.cz h.q.he.1 h.pay.pos o6 o3 ut cm h.bi gr um z
  ·rcases id hp with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f3 _k2 1 o5 o3)
   ·exact _P fun z=>FQ.f15 _k15 4 ie h.q.hi h.cz o8 h.q.he.1 h.pay.pos hg o5 ut u3 cm h.bi gr um ef z
   ·exact _P fun z=>FQ.f16 _k21 6 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz ut o3 u3 cm h.bi gr um hw z
  ·exact _P fun z=>FQ.f16 _k21 7 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg u3 ut o5 cm h.bi gr um hw z
  ·exact _P fun z=>FQ.f16 _k21 8 h.pay.floor her ie av uv h.q.hL h.b0 h.cz o6 ut o5 cm h.bi gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n3:=h.q.he.1;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k35 6 Q7 av n9 p9 Q4 hL h.q.ha n5 n3 n7 n2 hg wax1 hs o3 Q5 wax0 z
    ·exact _P fun z=>FQ.f16 _k21 9 Q7 ie n9 Q4 hL n3 n7 n2 hg wax1 ut hs o3 Q5 wax0 um z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k35 7 Q7 av n9 p9 Q4 h.q.ha n5 n3 n7 n2 hg wax1 wax3 hs o3 Q5 wax0 z
    ·exact _P fun z=>FQ.f16 _k21 10 Q7 ie n9 Q4 n3 n7 n2 hg wax1 wax3 ut hs o3 Q5 wax0 um z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k35 8 Q7 av n9 p9 Q4 h.q.ha n5 n3 n7 n2 hg wax1 hs o3 wax3 Q5 wax0 z
    ·exact _P fun z=>FQ.f16 _k21 11 Q7 ie n9 Q4 n3 n7 n2 hg wax1 ut hs wax3 o3 Q5 wax0 um z
   ·exact _P fun z=>FQ.f15 _k15 5 g0x0 Q7 ie n9 p9 Q4 un n3 n7 n2 ur hs wax0 wax2 Q5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o3|o3
   ·exact _P fun z=>FQ.f17 _k35 9 y Q7 av n9 p9 Q4 hL h.q.ha n5 n3 n2 g0x0 hs o3 cm lmu Q5 z
   ·exact _P fun z=>FQ.f16 _k21 12 y Q7 ie n9 p9 Q4 un n3 n2 g0x0 ur hs o3 cm lmu Q5 z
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f16 _k21 13 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 z
   ·rcases splitGap53 h.q.hp (by decide) (14) with o3|o3
    ·rcases step53 r (28) with o1|o1
     ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1)
     ·exact _P fun z=>FQ.f16 _k21 14 wax0 high.eq o1 h.so av la h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 ut o3 z
    ·rcases h.uCases with o1|⟨o1,o7,u1,m2,k1⟩
     ·exact _P fun z=>FQ.f15 _k15 6 wax0 g0x0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax1 o3 h.bi o1 z
     ·rcases step53 r (30) with o2|o2
      ·exact False.elim (FQ.f9 _k8 3 wax0 high.eq h.so ie h.b0 h.q.hv.1 u1 hg o3 o2)
      ·exact _P fun z=>FQ.f15 _k15 7 wax0 g0x0 o2 h.so uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos o1 o7 wax1 h.bi z
   ·rcases step53 r (25) with o3|o3
    ·exact _P fun z=>FQ.f16 _k21 15 wax0 high.eq h.so ie av h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos hg wax3 o3 z
    ·exact _P fun z=>FQ.f16 _k21 16 wax0 g0x0 high.eq o3 h.so ie av h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax3 ut h.bi z
   ·rcases step53 r (22) with o3|o3
    ·rcases splitGap53 h.q.hp (by decide) (10) with o1|o1
     ·exact False.elim (FQ.f9 _k8 1 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 2 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o1 o3)
    ·rcases h.uCases with o1|⟨o1,o7,u1,m2,k1⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with o2|o2
      ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
       ·exact _P fun z=>FQ.f16 _k21 17 wax0 high.eq o3 la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax2 o2 o4 o1 z
       ·exact False.elim (FQ.f6 _k5 3 wax0 high.eq m6 hg u9 o2 h.q.he.2)
      ·rcases step53 w (42) with o4|o4
       ·exact _P fun z=>FQ.f15 _k15 8 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.pay.pos wax2 o2 h.bi o1 o4 z
       ·rcases step53 k (21) with o0|o0
        ·exact _P fun z=>FQ.f15 _k15 9 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos wax2 o2 o0 o1 z
        ·exact _P fun z=>FQ.f15 _k15 10 wax0 g0x0 o0 o4 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax2 h.bi o1 z
     ·rcases step53 k (21) with o2|o2
      ·rcases step53 e (0) with o4|o4
       ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 u1 hg o2 o4)
       ·exact _P fun z=>FQ.f16 _k21 18 wax0 high.eq o4 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o7 u1 hg wax2 o2 um z
      ·rcases h.fix with o4|⟨o4,m6,u4⟩
       ·exact False.elim (FQ.f1 _k0 0 o7 o4)
       ·rcases h.cash67 with o0|⟨o0,m8⟩
        ·exact False.elim (FQ.f1 _k0 0 o7 o0)
        ·rcases step53 r (24) with m1|m1
         ·exact False.elim (FQ.f5 _k4 0 wax0 high.eq o2 u1 hg m1)
         ·exact _P fun z=>FQ.f16 _k21 19 wax0 g0x0 high.eq o2 m1 h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax2 m8 h.bi m6 um z
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·rcases splitGap53 h.q.hp (by decide) (10) with o2|o2
       ·exact _P fun z=>FQ.f16 _k21 20 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.hc y7 wax0 o7 o2 h.bi high.w2 z
       ·rcases h.uCases with o4|⟨o4,m6,u4,u9,k6⟩
        ·rcases splitGap53 h.modT (by decide) (26) with o0|o0
         ·rcases step53 k (34) with m1|m1
          ·exact _P fun z=>FQ.f16 _k21 21 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc y7 o2 high.w5 wax0 o7 o0 h.bi m1 o4 z
          ·exact _P fun z=>FQ.f16 _k21 22 eq7 g0x0 high.eq m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 o2 o7 o0 h.bi o4 z
         ·rcases step53 k (34) with m1|m1
          ·exact _P fun z=>FQ.f16 _k21 23 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc y7 o2 high.w5 wax0 o7 h.bi m1 o4 z
          ·rcases step53 T (110) with m0|m0
           ·rcases splitGap53 h.modT (by decide) (27) with m5|m5
            ·exact _P fun z=>FQ.f16 _k22 0 eq7 g0x0 high.eq m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 o2 o7 m5 h.bi o4 z
            ·exact False.elim (FQ.f2 _k1 4 un m5 m0)
           ·rcases splitGap53 h.modT (by decide) (27) with m5|m5
            ·exact False.elim (FQ.f2 _k1 5 m0 m5 o4)
            ·exact _P fun z=>FQ.f16 _k22 1 eq7 g0x0 high.eq h.pay.floor m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc y7 o2 m5 h.bi o4 z
        ·rcases splitGap53 h.q.hp (by decide) (11) with o0|o0
         ·exact _P fun z=>FQ.f16 _k22 2 g0x0 high.eq lm h.pay.floor ie uv h.q.hL h.cz h.q.hc o4 u4 y7 wax0 o7 o0 h.bi z
         ·exact _P fun z=>FQ.f16 _k22 3 g0x0 high.eq h.pay.floor ie uv h.q.hL h.cz h.q.he.1 h.q.hc o4 y7 o0 high.w5 wax0 o7 h.bi z
     ·rcases splitGap53 h.q.hp (by decide) (10) with o1|o1
      ·exact _P fun z=>FQ.f16 _k22 4 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc y7 ut wax0 m7 o1 h.bi o3 high.w2 z
      ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
       ·rcases step53 p (239) with o4|o4
        ·exact _P fun z=>FQ.f16 _k22 5 g0x0 high.eq ie h.q.hL o8 h.cz h.q.hc y7 o1 ut wax0 m7 h.bi o3 o2 o4 z
        ·exact _P fun z=>FQ.f16 _k22 6 g0x0 high.eq o4 h.q.hL o8 h.q.hi h.cz h.q.he.1 h.q.hc y7 o1 ut wax0 h.bi o3 o2 z
       ·exact _P fun z=>FQ.f16 _k22 7 g0x0 o9 o2 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc y7 o1 wax0 m7 h.bi u8 z
     ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
      ·exact _P fun z=>FQ.f16 _k22 8 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc o8 y7 ut wax0 m7 h.bi o3 o1 z
      ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f16 _k22 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y7 ut wax0 o8 m7 h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k22 9 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc y7 ut wax0 o8 m7 h.bi o3 z
    ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·exact _P fun z=>FQ.f16 _k22 10 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc wax1 ge8 o7 h.bi high.w2 z
     ·exact _P fun z=>FQ.f16 _k22 11 g0x0 high.eq ie h.q.hL o8 h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 m7 h.bi o3 high.w2 z
     ·exact _P fun z=>FQ.f16 _k22 12 g0x0 lm ie h.q.hL h.q.hi h.cz h.q.hc o8 wax1 ut high.w5 ge8 m7 h.bi o3 high.w2 z
     ·exact _P fun z=>FQ.f16 _k22 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 o8 m7 h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k22 13 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc wax1 ut ge8 o8 m7 h.bi o3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k22 14 g0x0 high.eq g0x1 lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o3|⟨o3,o8,m3⟩|o3
   ·exact _P fun z=>FQ.f16 _k22 15 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos y g0x1 o3 z
   ·exact _P fun z=>FQ.f16 _k22 16 g0x0 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz o8 h.q.he.1 h.pay.pos y g0x1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f16 _k22 17 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz un h.q.he.1 y o3 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k22 18 high.eq lm h.so av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y g0x1 cm h.bi high.w2 z
theorem cashG256x68pb9177ed997:MixRules62 .skip 256 ⟨1726137347,1178321251,-1706040105,308905305,1042275835,-1351165141,-411672558,0,124931685,5000,27501945,40816631,-392002642,100,894040,52558944,25639517⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o5,o6,u3,k4⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩
  ·exact _P fun z=>FQ.f15 _k15 11 o5 ezr erz ue kwz h.pay.pole.1 h.cz o6 u3 k4 h.q.hv.1 un h.q.hc h.pay.pos h.bi z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f8 _k7 4 o5 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f16 _k22 19 o5 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 o7 h.bi z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·exact _P fun z=>FQ.f16 _k22 20 o5 ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 o9 o3 h.bi z
    ·exact _P fun z=>FQ.f16 _k22 21 o5 ezr ez uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o6 o3 h.bi h.limit o7 z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f16 _k22 22 o5 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o2 z
     ·exact _P fun z=>FQ.f16 _k22 23 o5 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k23 0 o5 h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k23 1 o5 h.q.hv.2 u1 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k23 2 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k23 3 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f16 _k23 4 o5 ezr h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o6 m2 h.bi o2 hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 23 o5 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k23 5 o5 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k23 6 o5 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 m2 h.bi z
     ·exact _P fun z=>FQ.f16 _k23 7 o5 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k23 3 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f16 _k23 8 o5 ez h.q.hv.2 u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 z
    ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k23 9 o5 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 o0 z
       ·exact _P fun z=>FQ.f16 _k23 10 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 11 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 re z
       ·exact _P fun z=>FQ.f16 _k23 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k23 2 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 3 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k23 13 o5 erz h.q.hL m6 o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 o0 o2 re z
       ·exact _P fun z=>FQ.f16 _k23 10 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 14 o5 ez erz h.q.hL m8 o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k23 15 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o2 hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 16 o5 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 17 o5 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 18 o5 ez erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o2 hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k23 19 o5 erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o0 o2 re z
       ·exact _P fun z=>FQ.f16 _k23 10 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 14 o5 ez erz h.q.hL m8 o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k23 15 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o2 hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 20 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 21 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k23 22 o5 erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o0 o2 re z
       ·exact _P fun z=>FQ.f16 _k23 10 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k23 14 o5 ez erz h.q.hL m8 o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k23 12 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
       ·exact _P fun z=>FQ.f16 _k23 20 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 hz.hw z
       ·exact _P fun z=>FQ.f16 _k23 21 o5 ez erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit o2 hz.hw z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
      exact _P fun z=>FQ.f16 _k23 23 o5 o9 o2 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX o6 o3 m2 h.bi u8 z
    ·rcases h.zero67 with o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·exact _P fun z=>FQ.f16 _k24 0 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o4 re z
      ·exact _P fun z=>FQ.f16 _k23 10 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 1 o5 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 2 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 16 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 17 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·exact _P fun z=>FQ.f16 _k24 3 o5 ezr erz h.q.hL o9 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o4 re z
      ·exact _P fun z=>FQ.f16 _k22 23 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 4 o5 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 5 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 6 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 7 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k24 8 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 hz.hw z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·exact _P fun z=>FQ.f16 _k24 9 o5 ezr erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 re z
      ·exact _P fun z=>FQ.f16 _k22 23 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 4 o5 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 5 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 6 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 7 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·exact _P fun z=>FQ.f16 _k24 10 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o1 o4 re z
      ·exact _P fun z=>FQ.f16 _k22 23 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 4 o5 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 11 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k24 6 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k24 7 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o1 h.limit hz.hw z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f8 _k7 5 o5 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f16 _k24 12 o5 h.pay.floor ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 o7 h.bi z
   ·exact _P fun z=>FQ.f16 _k24 13 o5 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o6 ut o3 h.bi z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f8 _k7 6 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o5 az hz.hw)
   ·exact _P fun z=>FQ.f16 _k24 14 h.pay.floor ezr ez o8 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o6 h.q.hX o5 az h.bi z
   ·exact _P fun z=>FQ.f16 _k24 15 ezr ez av erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.q.hc o6 h.q.hX ut o5 o3 h.bi z
  ·exact _P fun z=>FQ.f15 _k15 12 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 o5 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·rcases hf with o3|o3
   ·exact _P fun z=>FQ.f16 _k24 16 o6 h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o3 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k35 10 o6 o3 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o5 cm h.bi h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k24 17 o5 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos o6 h.q.hX cm h.bi gr h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k24 18 her h.so h.q.hv.2 uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX o5 u3 cm h.bi gr h.q.he.2 z
  ·exact _P fun z=>FQ.f17 _k35 11 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX u3 o5 cm h.bi gr h.q.he.2 hw z
  ·exact _P fun z=>FQ.f17 _k35 12 h.pay.floor her h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz o6 h.q.hX o5 cm h.bi gr h.q.he.2 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 5 Q7 av hX n9 p9 Q4 hL h.q.ha n5 n7 n2 hg wax1 hs o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k35 13 hk Q7 ie uv hX Q4 hL n7 n2 hg wax1 ut hs o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 6 Q7 av n9 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax1 wax3 hs o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k35 14 hk Q7 ie uv Q4 wax2 n7 n2 hg wax1 wax3 ut hs o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 7 Q7 av n9 p9 Q4 h.q.ha n5 n7 n2 hg wax2 wax1 hs o3 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k35 15 hk Q7 ie uv Q4 n7 n2 hg wax2 wax1 ut hs wax3 o3 Q5 wax0 n4 z
   ·rcases h.vCases with o3|⟨o3,o8,m3,m7,u6,p2⟩
    ·rcases step53 w (0) with o1|o1
     ·exact _P fun z=>FQ.f16 _k24 19 g0x0 hk ue p9 Q4 un n7 n2 wax1 wax0 wax2 Q5 o3 uk re o1 z
     ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
      ·rcases step53 i (0) with o4|o4
       ·rcases step53 k (0) with o0|o0
        ·exact False.elim (FQ.f5 _k4 1 o1 Q7 h.b0 n5 o4 o0)
        ·exact _P fun z=>FQ.f16 _k24 20 g0x0 hk o0 o1 n9 p9 Q4 n7 n2 wax1 wax0 wax2 Q5 o3 o2 n4 z
       ·exact _P fun z=>FQ.f16 _k24 21 g0x0 hk o4 Q7 p9 Q4 n7 n2 wax1 wax0 wax2 Q5 o3 o2 n4 re z
      ·rcases h.cash67 with o4|⟨o4,m6⟩
       ·exact False.elim (FQ.f1 _k0 0 o9 o4)
       ·exact _P fun z=>FQ.f17 _k35 16 g0x0 hk h.q.hv.2 ue Q4 n7 n2 o2 u0 wax1 wax0 wax2 m6 Q5 o3 uk n4 z
    ·have vr:=hv o3
     rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
     ·exact False.elim (FQ.f2 _k1 6 vr o1 n4)
     ·exact _P fun z=>FQ.f16 _k24 22 g0x0 o3 Q7 n9 p9 Q4 n7 n2 o1 wax1 hs wax0 wax2 Q5 p2 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o3|o3
   ·exact _P fun z=>FQ.f18 _k42 8 hk y Q7 av ue n9 p9 Q4 h.q.ha n5 n2 g0x0 o3 cm lmu xmu Q5 n4 z
   ·exact _P fun z=>FQ.f17 _k35 17 hk y Q7 uv ue n9 Q4 n2 g0x0 rv ut o3 cm lmu xmu Q5 n4 z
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 7 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k35 18 wax0 high.eq h.so av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 z
   ·rcases h.uCases with o3|⟨o3,o8,m3,m7,u6⟩
    ·rcases step53 r (230) with o1|o1
     ·rcases splitGap53 h.q.hp (by decide) (114) with o2|o2
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 3 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o2 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 4 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o2 o1)
     ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
      ·exact _P fun z=>FQ.f17 _k35 19 wax0 high.eq o1 h.so la h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg h.q.hX wax1 o2 o3 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (115) with o4|o4
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 5 wax0 high.eq o9 hg m4 o4 h.q.he.2)
       ·exact _P fun z=>FQ.f17 _k35 20 wax0 g0x0 o9 o2 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 o4 h.bi o3 z
    ·exact _P fun z=>FQ.f17 _k35 21 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz h.q.hc h.pay.pos o8 hg m3 h.q.hX wax1 h.bi um h.q.he.2 z
   ·rcases h.uCases with o3|⟨o3,o8,m3,m7,u6⟩
    ·exact _P fun z=>FQ.f17 _k35 22 wax0 high.eq av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hc h.pay.pos hg wax3 o3 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k35 23 wax0 high.eq h.so uv wax2 h.q.hi h.cz wax1 h.q.hc h.pay.pos o8 hg m3 wax3 h.bi um h.q.he.2 z
   ·rcases h.uCases with o3|⟨o3,o8,m3,m7,u6⟩
    ·rcases step53 r (179) with o1|o1
     ·rcases step53 i (0) with o2|o2
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg o2 o1)
      ·rcases step53 r (178) with o4|o4
       ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o4)
       ·rcases step53 w (333) with o0|o0
        ·exact _P fun z=>FQ.f16 _k24 23 wax0 g0x0 o2 o4 h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o3 h.q.he.2 o0 z
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 8 wax0 o0 h.so h.q.hv.2 h.b0 h.q.hv.1 o1)
     ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
      ·rcases h.highCash64 high with ⟨o4,m6⟩|o4|⟨o4,m6,u4,u9⟩|⟨o4,m6,u4,u9⟩
       ·exact _P fun z=>FQ.f16 _k25 0 wax0 g0x0 o1 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos o4 wax2 h.bi o2 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k36 0 wax0 g0x0 high.eq o1 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o4 o2 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k36 1 wax0 high.eq h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos m6 hg wax2 h.bi o2 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k36 2 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc hg wax2 u4 o3 h.q.he.2 z
      ·rcases step53 r (180) with o4|o4
       ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 9 wax0 high.eq o9 hg m4 o4)
       ·exact _P fun z=>FQ.f17 _k36 3 wax0 g0x0 o9 o2 high.eq o4 h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o3 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k36 4 wax0 high.eq h.so uv h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos o8 hg m3 wax2 h.bi um h.q.he.2 z
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
       ·rcases splitGap53 h.q.hp (by decide) (84) with o4|o4
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 10 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o4 h.q.he.2)
        ·rcases h.uCases with o0|⟨o0,m8,k0,k5,p3⟩
         ·rcases step53 T (867) with m1|m1
          ·rcases splitGap53 h.modT (by decide) (216) with m0|m0
           ·rcases step53 p (798) with m5|m5
            ·rcases step53 b (0) with m9|m9
             ·rcases step53 i (0) with u2|u2
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 11 high.eq g0x0 lm h.pay.floor h.q.he.1 high.w5 wax0 u2 m5)
              ·exact _P fun z=>FQ.f17 _k36 5 g0x0 high.eq lm u2 h.q.hL h.cz h.q.hc h.q.hX y7 o4 wax0 o7 m0 m9 o2 o0 h.q.he.2 z
             ·rcases step53 p (795) with u2|u2
              ·rcases step53 a (1) with d10x0|d10x0
               ·exact False.elim (FQ.f12 _k11 0 g0x0 high.eq m9 ie h.q.hv.1 un o4 wax0 o7 m0 h.bi d10x0 u2)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exact False.elim (FQ.f2 _k1 1 d10x0 d11x0 ay)
                ·rcases step53 k (276) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d12x0)
                 ·exact _P fun z=>FQ.f17 _k36 6 eq7 g0x0 high.eq m9 d12x0 h.q.hL h.cz h.q.hc h.q.hX y7 o7 m0 h.bi o2 o0 h.q.he.2 u2 z
              ·rcases step53 k (276) with d10x0|d10x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d10x0)
               ·exact _P fun z=>FQ.f17 _k36 7 eq7 g0x0 high.eq m9 d10x0 h.q.hL h.cz h.q.hc h.q.hX y7 o7 m0 h.bi o2 o0 h.q.he.2 m5 z
            ·rcases step53 b (0) with m9|m9
             ·rcases splitGap53 h.modT (by decide) (214) with u2|u2
              ·exact _P fun z=>FQ.f17 _k36 8 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.hc h.q.hX y7 o4 wax0 o7 u2 m9 o2 o0 h.q.he.2 z
              ·rcases step53 k (277) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k36 9 g0x0 high.eq lm m5 h.q.hL h.cz h.q.hc h.q.hX y7 o4 wax0 o7 m9 o2 d10x0 o0 h.q.he.2 z
               ·exact _P fun z=>FQ.f17 _k36 10 eq7 g0x0 high.eq h.pay.floor d10x0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 o7 m9 o2 o0 h.q.he.2 z
             ·rcases step53 k (276) with u2|u2
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 u2)
              ·exact _P fun z=>FQ.f17 _k36 11 eq7 g0x0 high.eq m9 u2 h.q.hL h.cz h.q.hc h.q.hX y7 o4 o7 m0 h.bi o2 o0 h.q.he.2 z
           ·exact False.elim (FQ.f2 _k1 7 un m0 m1)
          ·rcases step53 k (276) with m0|m0
           ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 12 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 m0)
           ·rcases step53 p (795) with m5|m5
            ·rcases step53 b (0) with m9|m9
             ·exact _P fun z=>FQ.f17 _k36 12 eq7 g0x0 high.eq h.pay.floor m0 m1 h.q.hL h.cz h.q.hc h.q.hX y7 o4 m9 o2 o0 h.q.he.2 m5 z
             ·rcases step53 T (871) with u2|u2
              ·rcases splitGap53 h.modT (by decide) (217) with d10x0|d10x0
               ·exact _P fun z=>FQ.f17 _k36 13 eq7 g0x0 high.eq m9 m0 h.q.hL h.cz h.q.hc h.q.hX y7 o7 d10x0 h.bi o2 o0 h.q.he.2 m5 z
               ·exact False.elim (FQ.f2 _k1 8 un d10x0 u2)
              ·exact _P fun z=>FQ.f17 _k36 14 eq7 g0x0 high.eq h.pay.floor m9 m0 u2 h.q.hL h.cz h.q.hc h.q.hX y7 o4 h.bi o2 o0 h.q.he.2 z
            ·rcases step53 b (0) with m9|m9
             ·exact _P fun z=>FQ.f17 _k36 15 g0x0 high.eq lm h.pay.floor m5 m1 h.q.hL h.cz h.q.hc h.q.hX y7 o4 wax0 m9 o2 o0 h.q.he.2 z
             ·exact _P fun z=>FQ.f17 _k36 16 eq7 g0x0 high.eq m9 m0 m5 h.q.hL h.cz h.q.hc h.q.hX y7 o4 o7 h.bi o2 o0 h.q.he.2 z
         ·rcases splitGap53 h.q.hp (by decide) (85) with m1|m1
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm h.q.hv.2 h.q.hv.1 hg k0 m1 h.q.he.2)
          ·exact _P fun z=>FQ.f17 _k36 17 g0x0 high.eq h.pay.floor h.q.hv.2 ie h.q.hL h.cz h.q.hc h.q.hX y7 m1 high.w5 wax0 o7 h.bi o2 um z
       ·exact False.elim (FQ.f1 _k0 0 o3 u5)
     ·rcases splitGap53 h.q.hp (by decide) (84) with o1|o1
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 10 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
      ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
       ·rcases step53 p (2078) with o4|o4
        ·exact _P fun z=>FQ.f17 _k36 18 g0x0 high.eq h.q.hv.2 h.q.hL o8 h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 m7 h.bi o3 h.q.he.2 o4 z
        ·rcases step53 a (0) with o0|o0
         ·exact _P fun z=>FQ.f17 _k36 19 g0x0 high.eq lm ie h.q.hL h.cz h.q.hc h.q.hX y7 o1 ut wax0 m7 h.bi o3 o0 o2 z
         ·exact _P fun z=>FQ.f17 _k36 20 g0x0 high.eq o0 o4 h.q.hL o8 h.cz h.q.hc h.q.hX y7 ut wax0 m3 h.bi o3 o2 h.q.he.2 z
       ·exact _P fun z=>FQ.f17 _k36 21 g0x0 o9 o2 high.eq h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 m7 h.bi u8 h.q.he.2 high.w2 z
     ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
      ·rcases step53 b (0) with o2|o2
       ·rcases step53 i (0) with o4|o4
        ·rcases step53 k (277) with o0|o0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 14 high.eq g0x0 lm o8 wax0 o4 o1 o0)
         ·exact _P fun z=>FQ.f17 _k36 22 eq7 g0x0 high.eq o0 h.q.hL h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 ut m7 o2 o3 o1 h.q.he.2 z
        ·exact False.elim (FQ.f3 _k2 2 o4 o8 o1 h.q.he.2)
       ·exact False.elim (FQ.f4 _k3 0 o2 o8 h.bi o1 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k36 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 o8 m7 h.bi o3 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k36 23 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 o8 m7 h.bi o3 h.q.he.2 z
    ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·exact _P fun z=>FQ.f17 _k37 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av uv h.q.hL h.cz h.q.hc wax1 h.q.hX ge8 o7 h.bi h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f17 _k37 1 g0x0 high.eq h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 m3 m7 h.bi o3 h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f17 _k37 2 g0x0 high.eq h.q.hv.2 uv h.q.hL h.cz h.q.hc wax1 h.q.hX ut high.w5 ge8 m7 h.bi o3 h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f17 _k37 3 g0x0 high.eq lm ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 o8 m7 h.bi o3 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k37 4 g0x0 high.eq lm h.q.hv.2 ie h.q.hL h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 o8 m7 h.bi o3 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with o3|⟨o3,o8⟩|o3
   ·exact _P fun z=>FQ.f17 _k37 5 g0x0 high.eq g0x1 h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y ut o3 h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k37 6 o3 g0x0 high.eq g0x1 h.so av la h.q.hi h.b0 h.cz o8 h.q.hv.1 h.pay.pos h.q.hX y ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k37 7 g0x0 high.eq g0x1 lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y o3 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o3|⟨o3,o8,m3⟩|o3
   ·exact _P fun z=>FQ.f17 _k37 8 g0x0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.pay.pos h.q.hX y g0x1 ut o3 h.q.he.2 z
   ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
    ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with o4|o4
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 15 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha o4 h.q.he.2)
      ·rcases h.highCash64 high with ⟨o0,m8⟩|o0|⟨o0,m8,k0,k5⟩|⟨o0,m8,k0,k5⟩
       ·rcases splitGap53 h.modT (by decide) (0) with m1|m1
        ·exact False.elim (FQ.f2 _k1 9 o0 m1 o2)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m0|m0
         ·rcases step53 r (512) with m5|m5
          ·exact _P fun z=>FQ.f16 _k25 1 o3 g0x0 m3 h.q.hi h.cz o8 h.q.hv.1 h.pay.pos y o4 g0x1 m1 h.bi m5 o2 high.w2 z
          ·exact _P fun z=>FQ.f18 _k42 9 o3 g0x0 high.eq m5 m3 h.q.hi h.cz o8 h.pay.pos y g0x1 m1 m0 h.bi ay o1 o2 h.q.he.2 z
         ·rcases step53 k (512) with m5|m5
          ·exact _P fun z=>FQ.f18 _k42 10 o3 g0x0 high.eq lm h.so m3 h.cz o8 h.q.hv.1 h.pay.pos y m0 g0x1 m1 ya m5 o2 h.q.he.2 z
          ·exact _P fun z=>FQ.f18 _k42 11 o3 g0x0 high.eq m5 m3 h.q.hi h.cz o8 h.pay.pos y m0 g0x1 m1 ya h.bi o1 o2 h.q.he.2 z
       ·rcases h.mains60 high with ⟨m1,u7⟩|⟨m1,u7,k3,k8⟩|⟨m1,u7,k3,k8⟩|⟨m1,u7,k3,k8,k9⟩|⟨m1,u7,k3,k8,k9⟩
        ·rcases splitGap53 h.modT (by decide) (0) with m0|m0
         ·exact False.elim (FQ.f2 _k1 9 m1 m0 o2)
         ·rcases step53 r (512) with m5|m5
          ·exact _P fun z=>FQ.f16 _k25 1 o3 g0x0 m3 h.q.hi h.cz o8 h.q.hv.1 h.pay.pos y o4 g0x1 m0 h.bi m5 o2 high.w2 z
          ·exact _P fun z=>FQ.f17 _k37 9 o3 g0x0 high.eq m5 m3 h.q.hi h.cz o8 h.pay.pos y g0x1 m0 h.bi o0 o1 o2 h.q.he.2 z
        ·rcases step53 r (512) with m0|m0
         ·exact _P fun z=>FQ.f16 _k25 2 o3 g0x0 m3 h.q.hi h.pay.pole.1 h.cz o8 h.q.hv.1 h.pay.pos y o4 g0x1 h.bi m0 o2 high.w2 z
         ·exact _P fun z=>FQ.f17 _k37 10 o3 g0x0 high.eq m0 m3 h.q.hi h.pay.pole.1 h.cz o8 h.pay.pos y g0x1 h.bi o0 o1 o2 h.q.he.2 z
        ·rcases step53 w (1024) with m0|m0
         ·exact _P fun z=>FQ.f17 _k37 11 o3 g0x0 high.eq m3 h.q.hi h.pay.pole.1 h.cz o8 h.pay.pos y o4 g0x1 k3 h.bi o1 o2 m0 z
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 16 o3 high.eq g0x0 m0 h.so h.b0 h.q.hv.1 u7 o4 o0)
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie h.q.hv.1 u7 o0)
        ·exact False.elim (FQ.f7 _k6 1 high.eq lm ie h.q.hv.1 u7 o0)
       ·exact _P fun z=>FQ.f17 _k37 12 o3 g0x0 high.eq h.q.hv.2 ie m3 h.pay.pole.1 h.cz o8 h.pay.pos m8 y g0x1 k0 h.bi o1 o2 z
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
        ·exact False.elim (FQ.f2 _k1 10 m8 m1 ay)
        ·rcases step53 k (512) with m0|m0
         ·rcases step53 i (0) with m5|m5
          ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 17 o3 high.eq g0x0 h.so h.b0 h.q.hv.1 m8 m5 m0)
          ·exact _P fun z=>FQ.f16 _k25 3 o3 g0x0 m5 h.so m3 h.pay.pole.1 h.cz o8 h.pay.pos y o4 g0x1 h.bi o1 o2 h.q.he.2 z
         ·exact _P fun z=>FQ.f17 _k37 13 o3 g0x0 high.eq m0 m3 h.q.hi h.pay.pole.1 h.cz o8 h.pay.pos m8 y g0x1 h.bi o1 o2 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (256) with o4|o4
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 18 g0x0 lm h.q.hv.2 h.q.hv.1 u0 o4 h.q.he.2)
      ·exact _P fun z=>FQ.f16 _k25 4 o3 g0x0 h.so m3 h.q.hi h.cz o8 h.pay.pos o9 y o4 g0x1 h.bi o1 um h.q.he.2 z
    ·rcases splitGap53 h.q.hp (by decide) (256) with o2|o2
     ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 o1 high.eq g0x0 o7 h.q.hv.2 o2 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k37 14 o3 g0x0 o7 o1 high.eq h.pay.floor ie m3 h.q.hi h.pay.pole.1 h.cz o8 y o2 g0x1 h.bi k2 z
   ·exact _P fun z=>FQ.f17 _k37 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hX y o3 g0x1 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 16 high.eq lm h.so av la h.q.hL h.q.hi h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi h.q.he.2 high.w2 z
theorem cashA256x68p95f3ae9b55:Rules53 .a 256 ⟨1571799652,1229824034,-1695153956,485738397,905521193,-1391243589,0,0,419989068,2427798556,28230416,42026393,-831276806,209424966,52461058,32625470,34904144⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o5,o6,u3,k4⟩|⟨o5,o6,u3,k4,p7⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·exact _P fun z=>FQ.f15 _k15 13 o5 ezr h.so erz ue h.q.hi h.cz o6 u3 k4 un h.q.hc h.pay.pos h.pay.pole.1 h.bi z
  ·exact _P fun z=>FQ.f15 _k15 14 o5 ezr h.so erz ue h.q.hi o6 u3 un h.q.hc h.pay.pos h.pay.pole.1 k4 p7 h.bi z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f8 _k7 4 o5 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f16 _k25 5 o5 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 o7 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·exact _P fun z=>FQ.f16 _k25 6 o5 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 o9 o3 az h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k25 7 o5 ezr ez h.q.hL h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o6 o3 h.bi h.limit o7 h.q.he.2 z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 3 o7 o2)
     ·exact _P fun z=>FQ.f16 _k25 8 o5 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
     ·exact _P fun z=>FQ.f16 _k25 9 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·exact _P fun z=>FQ.f16 _k25 10 o5 ezr h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k25 11 o5 h.q.hv.2 u1 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k25 12 o5 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k25 13 o5 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit z
    ·rcases h.zero66 with o2|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 3 o7 o2)
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 3 o7 o0)
       ·exact _P fun z=>FQ.f16 _k25 14 o5 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o0 o1 z
       ·exact _P fun z=>FQ.f16 _k25 15 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o1 z
       ·exact _P fun z=>FQ.f16 _k25 16 o5 ezr erz h.q.hL m8 o0 h.cz h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k25 17 o5 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 18 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 3 o7 o0)
       ·exact _P fun z=>FQ.f16 _k25 20 o5 ezr erz h.q.hL m6 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o0 o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 15 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o1 z
       ·exact _P fun z=>FQ.f16 _k25 21 o5 h.q.hv.2 erz h.q.hL m8 o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 17 o5 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 18 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 22 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o2 o1 z
      ·exact _P fun z=>FQ.f16 _k25 23 o5 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 3 o7 o0)
       ·exact _P fun z=>FQ.f16 _k26 0 o5 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o0 o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 15 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o1 z
       ·exact _P fun z=>FQ.f16 _k26 1 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 17 o5 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 18 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·exact False.elim (FQ.f3 _k2 3 o7 o0)
       ·exact _P fun z=>FQ.f16 _k26 2 o5 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o0 o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 9 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
       ·exact _P fun z=>FQ.f16 _k26 3 o5 h.q.hv.2 erz h.q.hL m8 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 17 o5 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 18 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
       ·exact _P fun z=>FQ.f16 _k25 19 o5 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o2 o1 z
     ·exact _P fun z=>FQ.f16 _k26 4 o5 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o6 m2 h.bi o2 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k26 5 o5 ezr ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pole.1 h.q.hX o6 ut m2 h.bi hz.hw z
    ·rcases h.zero67 with o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 3 o7 o2)
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k26 6 o5 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o4 o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 8 o5 ezr erz h.q.hL m6 o4 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k26 9 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k26 10 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 11 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k26 12 o5 ezr erz h.q.hL o9 o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o4 o1 z
      ·exact _P fun z=>FQ.f16 _k25 15 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit hz.hw o1 z
      ·exact _P fun z=>FQ.f16 _k26 13 o5 ez erz h.q.hL m6 o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 14 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·exact _P fun z=>FQ.f16 _k26 17 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k26 18 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 re o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 19 o5 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 20 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k26 21 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 re o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 19 o5 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 20 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
    ·rcases h.zero67 with o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact False.elim (FQ.f3 _k2 3 o7 o2)
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k26 22 o5 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o4 o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 8 o5 ezr erz h.q.hL m6 o4 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o6 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k26 23 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k26 10 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 11 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k27 0 o5 ezr erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 o1 z
      ·exact _P fun z=>FQ.f16 _k25 9 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 13 o5 ez erz h.q.hL m6 o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k27 1 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·exact _P fun z=>FQ.f16 _k27 2 o5 h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k27 3 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 re o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 19 o5 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k27 1 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi hz.hw o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o1)
      ·exact False.elim (FQ.f3 _k2 3 o7 o4)
      ·exact _P fun z=>FQ.f16 _k27 4 o5 ezr erz h.q.hL o2 h.cz h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o4 re o1 z
      ·exact _P fun z=>FQ.f16 _k26 7 o5 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 19 o5 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k27 5 o5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k26 15 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
      ·exact _P fun z=>FQ.f16 _k26 16 o5 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o1 z
  ·exact _P fun z=>FQ.f16 _k27 6 o5 h.pay.floor ezr ez erz h.q.hL h.q.hr h.q.hc o6 h.q.hX u3 az rb h.bi hz.hw re z
  ·exact _P fun z=>FQ.f16 _k27 7 h.pay.floor ezr ez erz h.q.hL h.cz h.q.hr h.q.hc h.q.hX o6 o5 az rb h.bi hz.hw re z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with o1|o1
    ·exact False.elim (FQ.f6 _k5 4 o5 ez kwz h.q.hv.1 o1)
    ·rcases h.neg hz with o2|⟨o2,o9⟩
     ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
      ·exact _P fun z=>FQ.f15 _k15 15 o5 h.so h.q.hL o6 h.q.hi h.cz h.q.hc h.pay.pos u3 o1 ut h.bi o4 h.q.he.2 o3 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
       exact _P fun z=>FQ.f15 _k15 16 o5 o4 ve h.q.hL o6 h.q.hi h.cz o2 h.q.hc h.pay.pos h.pay.pole.1 u9 u3 h.bi p0 z
     ·exact _P fun z=>FQ.f15 _k15 17 o5 ez h.q.hL o6 h.q.hi h.cz h.q.hc h.pay.pos u3 o1 ut h.bi o2 o9 o3 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with o4|o4
      ·exact False.elim (FQ.f6 _k5 4 o5 ez kwz h.q.hv.1 o4)
      ·exact _P fun z=>FQ.f15 _k15 18 o5 h.so h.q.hL o6 h.q.hi h.cz h.q.hc h.pay.pos o3 u3 o4 h.bi o8 o2 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (31) with o4|o4
      ·exact False.elim (FQ.f6 _k5 4 o5 ez kwz h.q.hv.1 o4)
      ·rcases step53 T (10) with o0|o0
       ·exact _P fun z=>FQ.f16 _k27 8 o5 h.q.hL o6 h.q.hi h.cz h.q.hc o2 u0 u3 o4 o7 h.bi o8 uk h.q.he.2 o0 z
       ·rcases splitGap53 h.modT (by decide) (2) with m1|m1
        ·exact False.elim (FQ.f2 _k1 11 o0 m1 um)
        ·exact _P fun z=>FQ.f14 _k12 2 h.q.hL o6 h.q.hi h.cz h.q.hc h.pay.pos u3 o4 m1 h.bi o8 uk um h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k15 19 o5 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o6 h.q.hX u3 ut h.bi uk um z
  ·exact _P fun z=>FQ.f15 _k15 20 ez o6 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX ut o5 h.bi uk um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·rcases hf with o3|o3
   ·exact _P fun z=>FQ.f16 _k27 9 o6 h.q.hv.2 ie uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX o3 cm h.bi uk z
   ·exact _P fun z=>FQ.f17 _k37 17 o6 o3 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.pay.pole.1 hg h.q.hX o5 cm z
  ·rcases hf with o3|o3
   ·exact _P fun z=>FQ.f16 _k27 10 h.so ie uv h.q.hL o5 h.q.hi h.cz h.pay.pos hg h.q.hX u3 ut o3 cm h.bi um z
   ·exact _P fun z=>FQ.f17 _k37 18 o3 h.so av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.pay.pole.1 hg h.q.hX u3 o6 cm z
  ·exact _P fun z=>FQ.f16 _k27 11 o5 her h.so ie h.q.hi h.cz o6 h.pay.pos hg h.q.hX u3 ut cm h.bi gr um z
  ·exact _P fun z=>FQ.f17 _k37 19 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz h.q.hX o6 ut o5 cm h.bi gr hw um z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n3:=h.q.he.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 12 hk Q7 av hX n9 h.b0 Q4 hL h.q.ha h.q.hv.1 n3 n7 n2 p9 hg wax1 o3 wax0 z
    ·exact _P fun z=>FQ.f17 _k37 20 hk Q7 ie uv hX n9 Q4 hL n7 n2 hg wax1 ut o3 Q5 wax0 um z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 13 hk Q7 av n9 h.b0 Q4 wax2 h.q.ha h.q.hv.1 n3 n7 n2 p9 hg wax3 wax1 o3 wax0 z
    ·exact _P fun z=>FQ.f17 _k37 21 hk Q7 ie uv n9 Q4 wax2 n7 n2 hg wax3 wax1 ut o3 Q5 wax0 um z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 14 hk Q7 av n9 h.b0 Q4 h.q.ha h.q.hv.1 n3 n7 n2 p9 hg wax2 wax1 o3 wax3 wax0 z
    ·exact _P fun z=>FQ.f17 _k37 22 hk Q7 ie uv n9 Q4 n7 n2 hg wax2 wax1 ut wax3 o3 Q5 wax0 um z
   ·exact _P fun z=>FQ.f16 _k27 12 g0x0 hk Q7 ie n9 Q4 un n7 n2 p9 wax2 rv ur wax1 wax0 Q5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o3|o3
   ·exact _P fun z=>FQ.f18 _k42 15 hk y Q7 av n9 Q4 h.q.ha n3 n2 p9 g0x0 ur hs o3 cm lmu xmu uk z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k37 23 hk y Q7 ie uv n9 Q4 n2 g0x0 ut o3 cm lmu xmu Q5 o1 um z
    ·rcases h.bucket hg with o2|⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 2 o2 g0x0)
     ·exact _P fun z=>FQ.f17 _k38 0 hk o9 y Q7 ie n9 Q4 un n2 p9 g0x0 rv ur o1 o7 xmu Q5 z
     ·exact _P fun z=>FQ.f17 _k38 1 o2 hk y Q7 ie n9 Q4 un n2 p9 o9 rv ur o1 o7 xmu Q5 z
     ·exact _P fun z=>FQ.f17 _k38 2 hk y Q7 ie ue n9 Q4 n3 n2 p9 ut o9 o1 o3 cm xmu Q5 z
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
   ·exact False.elim (FQ.f8 _k7 9 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 10 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k38 3 wax0 high.eq h.so ie av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax2 z
   ·exact _P fun z=>FQ.f17 _k38 4 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax1 z
   ·exact _P fun z=>FQ.f17 _k38 5 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 z
   ·rcases splitGap53 h.q.hp (by decide) (89) with o3|o3
    ·exact _P fun z=>FQ.f17 _k38 6 wax0 high.eq h.so ie av h.q.hL h.b0 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos h.pay.pole.1 hg wax2 o3 z
    ·rcases h.uCases with o1|⟨o1,o7,u1,m2,k1⟩
     ·rcases h.highCash64 high with ⟨o2,o9⟩|o2|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with o4|o4
       ·exact False.elim (FQ.f2 _k1 9 o2 o4 o1)
       ·exact _P fun z=>FQ.f16 _k27 13 wax0 g0x0 h.so ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 o3 o4 h.bi o1 z
      ·exact _P fun z=>FQ.f17 _k38 7 wax0 g0x0 high.eq ie h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 wax2 o3 h.bi o2 o1 z
      ·exact _P fun z=>FQ.f17 _k38 8 wax0 high.eq h.so ie h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 o9 hg wax2 o1 z
      ·exact _P fun z=>FQ.f17 _k38 9 wax0 high.eq h.pay.floor h.so h.q.hv.2 h.q.hL h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pole.1 hg wax2 u0 o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k38 10 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos o7 hg u1 wax2 um z
   ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·rcases splitGap53 h.q.hp (by decide) (85) with o2|o2
      ·rcases splitGap53 h.modT (by decide) (87) with o4|o4
       ·rcases step53 r (170) with o0|o0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 20 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o0)
        ·rcases h.vCases with m1|⟨m1,u7,k3,k8,k9,p8⟩
         ·rcases h.uCases with m0|⟨m0,k7,p1,p4,p5⟩
          ·rcases step53 a (0) with m5|m5
           ·exact _P fun z=>FQ.f17 _k38 11 wax0 g0x0 high.eq o0 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o7 o2 o4 h.bi m5 m1 m0 z
           ·exact _P fun z=>FQ.f17 _k38 12 wax0 g0x0 high.eq lm m5 o0 h.cz wax1 h.q.hc h.q.hX wax2 o7 o2 o4 h.bi m1 m0 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm h.q.hv.2 h.q.hv.1 hg p1 o2 h.q.he.2)
         ·exact False.elim (FQ.f1 _k0 0 o3 k9)
       ·rcases step53 r (170) with o0|o0
        ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 20 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o0)
        ·rcases h.vCases with m1|⟨m1,u7,k3,k8,k9,p8⟩
         ·rcases h.uCases with m0|⟨m0,k7,p1,p4,p5⟩
          ·rcases step53 T (355) with m5|m5
           ·rcases splitGap53 h.modT (by decide) (88) with m9|m9
            ·rcases step53 p (286) with u2|u2
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact _P fun z=>FQ.f17 _k38 13 wax0 g0x0 high.eq lm o0 h.cz wax1 h.q.hc h.q.hX wax2 o7 o2 m9 d10x0 m1 m0 u2 z
              ·exact _P fun z=>FQ.f17 _k38 14 wax0 g0x0 high.eq lm d10x0 o0 h.cz wax1 h.q.hc h.q.hX wax2 o7 o2 m9 h.bi m1 m0 z
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact _P fun z=>FQ.f17 _k38 15 wax0 g0x0 high.eq lm h.pay.floor o0 u2 h.cz wax1 h.q.hc h.q.hX wax2 o4 o2 d10x0 m1 m0 z
              ·exact _P fun z=>FQ.f17 _k38 16 wax0 g0x0 high.eq lm d10x0 o0 u2 h.cz wax1 h.q.hc h.q.hX wax2 o4 o2 h.bi m1 m0 z
            ·exact False.elim (FQ.f2 _k1 12 un m9 m5)
           ·rcases step53 k (212) with m9|m9
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 21 wax0 g0x0 high.eq lm h.q.hv.2 ie h.q.hv.1 m9)
            ·rcases step53 p (283) with u2|u2
             ·exact _P fun z=>FQ.f17 _k38 17 wax0 g0x0 high.eq h.pay.floor o0 m9 m5 h.cz wax1 h.q.hc h.q.hX wax2 o2 h.bi m1 m0 u2 z
             ·exact _P fun z=>FQ.f17 _k38 18 wax0 g0x0 high.eq lm h.pay.floor o0 u2 m5 h.cz wax1 h.q.hc h.q.hX wax2 o2 h.bi m1 m0 z
          ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 13 lm h.q.hv.2 h.q.hv.1 hg p1 o2 h.q.he.2)
         ·exact False.elim (FQ.f2 _k1 13 un o4 k9)
      ·rcases h.uCases with o4|⟨o4,m6,u4,u9,k6⟩
       ·rcases step53 p (304) with o0|o0
        ·rcases step53 T (340) with m1|m1
         ·rcases step53 k (213) with m0|m0
          ·exact False.elim (FQ.f11 _k9 22 wax0 high.eq g0x0 lm ie h.q.hv.1 un high.w5 o7 m0 o0 m1)
          ·exact _P fun z=>FQ.f17 _k38 19 wax0 g0x0 high.eq h.pay.floor m0 ie h.cz wax1 h.q.hc h.q.hX wax2 high.w5 o7 h.bi o4 o0 m1 z
         ·rcases step53 k (213) with m0|m0
          ·exact _P fun z=>FQ.f17 _k38 20 wax0 g0x0 high.eq h.pay.floor ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o2 high.w5 o7 h.bi m0 o4 z
          ·exact _P fun z=>FQ.f17 _k38 21 wax0 g0x0 high.eq h.pay.floor m0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o2 o7 h.bi o4 o0 z
        ·rcases step53 k (213) with m1|m1
         ·exact _P fun z=>FQ.f17 _k38 22 wax0 g0x0 high.eq o0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 o2 high.w5 o7 h.bi m1 o4 z
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m0|m0
          ·exact _P fun z=>FQ.f18 _k42 16 wax0 g0x0 high.eq h.pay.floor ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 o2 o7 m0 h.bi ay o4 z
          ·rcases step53 T (347) with m5|m5
           ·exact _P fun z=>FQ.f18 _k42 17 wax0 g0x0 high.eq m1 ie h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 m0 o2 o7 ya h.bi o4 m5 z
           ·exact _P fun z=>FQ.f18 _k42 18 wax0 g0x0 high.eq h.pay.floor m1 m5 ie h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 m0 o2 ya h.bi o4 z
       ·rcases step53 k (213) with o0|o0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m1|m1
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 23 wax0 g0x0 high.eq lm ie h.q.hv.1 o2 m1 o0 ay)
         ·rcases step53 r (172) with m0|m0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 0 lm ie h.q.hv.1 hg m1 o2 ya m0)
          ·exact _P fun z=>FQ.f17 _k38 23 wax0 g0x0 high.eq h.pay.floor m0 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 high.w5 o7 h.bi o0 um z
        ·rcases step53 r (172) with m1|m1
         ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 1 wax0 high.eq o0 hg u4 m1)
         ·rcases splitGap53 h.q.hp (by decide) (86) with m0|m0
          ·exact _P fun z=>FQ.f17 _k39 0 wax0 g0x0 high.eq h.pay.floor m1 o0 uv h.q.hi h.cz wax1 h.q.hc o4 h.q.hX wax2 o7 m0 h.bi z
          ·exact _P fun z=>FQ.f17 _k39 1 wax0 g0x0 high.eq h.pay.floor o0 uv h.q.hi h.cz wax1 h.q.he.1 h.q.hc o4 h.q.hX wax2 m0 o7 h.bi z
    ·rcases splitGap53 h.q.hp (by decide) (85) with o1|o1
     ·rcases step53 r (170) with o2|o2
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 2 high.eq lm h.q.hv.2 o8 h.q.hv.1 h.q.ha hg o2)
      ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
       ·rcases step53 p (798) with o0|o0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 3 wax0 g0x0 high.eq h.q.hv.2 o8 h.q.hv.1 m7 o1 h.q.he.2 o0)
        ·rcases step53 k (213) with m1|m1
         ·exact _P fun z=>FQ.f17 _k39 2 wax0 g0x0 high.eq o2 o0 h.cz wax1 h.q.hc h.q.hX wax2 ut m3 o1 h.bi o4 m1 o3 z
         ·exact _P fun z=>FQ.f17 _k39 3 g0x0 o2 m1 h.q.hi h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut m7 o1 h.bi o4 o3 z
       ·exact False.elim (FQ.f7 _k6 2 o4 high.eq m6 h.q.hv.2 hg o1 h.q.he.2 high.w2)
     ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
      ·rcases h.highCash64 high with ⟨o4,m6⟩|o4|⟨o4,m6,u4,u9⟩|⟨o4,m6,u4,u9⟩
       ·exact False.elim (FQ.f1 _k0 0 o4 o3)
       ·exact _P fun z=>FQ.f17 _k39 4 wax0 g0x0 high.eq h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 o1 ut m7 h.bi o4 o2 o3 z
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o0|o0
        ·exact False.elim (FQ.f2 _k1 10 m6 o0 ay)
        ·rcases step53 p (829) with m1|m1
         ·exact _P fun z=>FQ.f17 _k39 5 wax0 g0x0 high.eq ie o8 h.cz wax1 h.q.hc h.q.hX wax2 o1 ut u9 h.bi o2 m1 o3 z
         ·exact _P fun z=>FQ.f17 _k39 6 wax0 g0x0 high.eq m1 o8 h.q.hi h.cz wax1 h.q.he.1 h.q.hc m6 h.q.hX wax2 ut h.bi o2 o3 z
       ·exact _P fun z=>FQ.f17 _k39 7 wax0 g0x0 high.eq o8 h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o1 ut u4 u9 h.bi o2 o3 z
      ·exact _P fun z=>FQ.f17 _k39 8 wax0 g0x0 high.eq o9 o2 ie h.q.hi h.cz wax1 h.q.hc h.pay.pole.1 h.q.hX wax2 o1 m7 h.bi u8 z
    ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
     ·rcases step53 k (213) with o2|o2
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 4 wax0 g0x0 high.eq lm o8 o1 o2 h.q.he.2)
      ·exact _P fun z=>FQ.f17 _k39 9 wax0 high.eq o2 h.q.hi h.cz wax1 h.q.ha h.q.hc hg h.q.hX wax2 ut m3 m7 h.bi o1 o3 z
     ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k39 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut o8 m7 h.bi o3 z
    ·exact _P fun z=>FQ.f17 _k39 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut o8 m7 h.bi o3 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k39 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX wax1 wax0 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k39 12 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.cz h.q.ha h.q.he.1 h.q.hc h.pay.pole.1 h.q.hX wax1 ge8 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 13 g0x0 high.eq g0x1 lm ie av la h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 14 g0x0 high.eq lm ie av la h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y g0x1 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 15 high.eq lm ie av la h.q.hL h.q.hi h.b0 h.cz un h.q.he.1 h.pay.pos h.pay.pole.1 h.q.hX y g0x0 g0x1 z
theorem cashG64x68p1667fda45c:MixRules62 .skip 64 ⟨1747436726,1171217687,-1699319872,334145618,1011505502,-1345635119,-421231938,0,132257242,1157177304,27401399,39453846,-381251092,100,0,38859892,29408602⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o5,o6,u3,k4⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6⟩
  ·exact _P fun z=>FQ.f14 _k12 3 o5 ezr erz ue h.pay.pole.1 h.cz u3 k4 h.q.hv.1 un h.q.hc h.pay.pos h.bi uk z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact _P fun z=>FQ.f15 _k15 21 o5 o1 h.q.hv.2 erz h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o6 ut az h.bi o3 z
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·rcases h.zeros60 with ⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩|⟨o2,o9,u0,m4⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·exact _P fun z=>FQ.f15 _k15 22 o5 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o6 o1 h.bi h.limit o9 z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·exact _P fun z=>FQ.f15 _k15 23 o5 ez u0 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o4 z
      ·exact _P fun z=>FQ.f15 _k16 0 o5 ez erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 1 o5 h.q.hv.2 erz m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 2 o5 h.q.hv.2 u0 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 z
      ·exact _P fun z=>FQ.f15 _k16 3 o5 h.q.hv.2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 4 o5 h.q.hv.2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·exact _P fun z=>FQ.f15 _k16 5 o5 ezr h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o6 m4 h.bi o4 hz.hw z
      ·exact _P fun z=>FQ.f15 _k16 0 o5 ez erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 6 o5 ezr h.q.hv.2 erz o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 h.bi h.limit z
      ·exact _P fun z=>FQ.f15 _k16 7 o5 ezr h.q.hv.2 erz o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 m4 h.bi z
      ·exact _P fun z=>FQ.f15 _k16 8 o5 ezr h.q.hv.2 erz o4 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc h.q.hX o6 h.bi h.limit z
      ·exact _P fun z=>FQ.f15 _k16 4 o5 h.q.hv.2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f15 _k16 9 o5 ez h.q.hv.2 u0 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 z
     ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
      ·rcases h.neg hz with o0|⟨o0,m8⟩
       ·rcases h.zero67 with m1|m1|m1|⟨m1,u7⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 o3)
        ·exact False.elim (FQ.f3 _k2 0 o9 m1)
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,k7⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o3)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f15 _k16 10 o5 erz m1 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m4 h.bi o3 m0 o4 z
         ·exact _P fun z=>FQ.f15 _k16 11 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
         ·exact _P fun z=>FQ.f15 _k16 12 o5 h.q.hv.2 erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 re z
         ·exact _P fun z=>FQ.f15 _k16 13 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m4 h.bi o3 z
         ·exact _P fun z=>FQ.f15 _k16 3 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
         ·exact _P fun z=>FQ.f15 _k16 4 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,k7⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o3)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f15 _k16 14 o5 erz u7 m1 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 m0 o4 re z
         ·exact _P fun z=>FQ.f15 _k16 11 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
         ·exact _P fun z=>FQ.f15 _k16 15 o5 ez erz k7 m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 z
         ·exact _P fun z=>FQ.f15 _k16 16 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 17 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 18 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
        ·exact _P fun z=>FQ.f15 _k16 19 o5 ez erz m1 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o4 hz.hw z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,k7⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o3)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f15 _k16 20 o5 erz m1 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 m0 o4 re z
         ·exact _P fun z=>FQ.f15 _k16 11 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
         ·exact _P fun z=>FQ.f15 _k16 21 o5 ez erz k7 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 16 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 17 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 18 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,k7⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o3)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f15 _k16 22 o5 erz m1 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 m0 o4 re z
         ·exact _P fun z=>FQ.f15 _k16 11 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
         ·exact _P fun z=>FQ.f15 _k16 21 o5 ez erz k7 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 13 o5 h.q.hv.2 erz m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m4 h.bi o3 z
         ·exact _P fun z=>FQ.f15 _k16 17 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
         ·exact _P fun z=>FQ.f15 _k16 18 o5 ez erz m0 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 hz.hw z
       ·rcases h.zero67 with m1|m1|m1|⟨m1,u7⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 o3)
        ·exact False.elim (FQ.f3 _k2 0 o9 m1)
        ·exact _P fun z=>FQ.f15 _k16 23 o5 m1 h.q.hi h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 re o0 z
        ·exact _P fun z=>FQ.f15 _k17 0 o5 ue u7 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 re o0 z
        ·exact _P fun z=>FQ.f15 _k17 1 o5 ue m1 h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.hc h.q.hX o6 h.bi o4 re o0 z
        ·exact _P fun z=>FQ.f15 _k17 2 o5 ue m1 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit o4 re o0 z
        ·exact _P fun z=>FQ.f15 _k17 3 o5 ue m1 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX o6 ut h.bi h.limit o4 re o0 z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
       exact _P fun z=>FQ.f15 _k17 4 o5 m6 o4 ve h.q.hi h.pay.pole.1 h.cz h.q.hc vr h.q.hX o6 o1 m4 h.bi p0 z
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o9 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f15 _k17 5 o5 ezr erz o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f15 _k16 11 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 6 o5 ez erz m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 7 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m4 h.bi o3 z
       ·exact _P fun z=>FQ.f15 _k17 8 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 9 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f15 _k17 10 o5 ezr erz m6 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f15 _k16 0 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 11 o5 h.q.hv.2 erz m8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 12 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 13 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 14 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
      ·exact _P fun z=>FQ.f15 _k17 15 o5 h.q.hv.2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f15 _k17 16 o5 ezr erz o4 h.pay.pole.1 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o0 re z
       ·exact _P fun z=>FQ.f15 _k16 0 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 11 o5 h.q.hv.2 erz m8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 12 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 13 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 14 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o9 o0)
       ·exact _P fun z=>FQ.f15 _k17 17 o5 ezr erz o4 h.cz h.q.hr h.q.hc h.q.hX o6 ut m4 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f15 _k16 0 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 11 o5 h.q.hv.2 erz m8 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 7 o5 ez erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m4 h.bi o3 z
       ·exact _P fun z=>FQ.f15 _k17 13 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 14 o5 h.q.hv.2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut h.bi o3 h.limit hz.hw z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f15 _k17 18 o5 h.pay.floor ezr h.q.hv.2 av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 o7 h.bi z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f15 _k17 19 o5 ezr ez h.q.hv.2 uv h.cz h.q.hc h.q.hX o6 ut rb h.bi o3 h.limit o7 z
    ·exact _P fun z=>FQ.f15 _k17 20 o5 h.q.hv.2 erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 ut m2 h.bi o3 h.limit z
    ·exact _P fun z=>FQ.f15 _k17 21 o5 ezr ez h.q.hv.2 erz h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX o6 m2 h.bi h.limit z
    ·exact _P fun z=>FQ.f15 _k17 22 o5 ez h.q.hv.2 u1 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o6 ut m2 h.bi o3 z
    ·exact _P fun z=>FQ.f15 _k17 23 o5 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o6 rb m2 h.bi h.limit z
    ·exact _P fun z=>FQ.f15 _k18 0 o5 ezr ez erz h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o6 m2 h.bi h.limit h.q.he.2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f15 _k18 1 o5 h.pay.floor ezr h.q.hv.2 av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o6 o7 h.bi z
  ·rcases h.noGPay with o3|⟨o3,o8⟩|o3
   ·exact False.elim (FQ.f8 _k7 11 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 o5 az hz.hw)
   ·exact _P fun z=>FQ.f15 _k18 2 h.pay.floor ezr ez o8 erz h.cz h.q.hv.1 h.q.hr h.q.hc o6 h.q.hX o5 az h.bi hz.hw z
   ·exact _P fun z=>FQ.f15 _k18 3 ezr ez av erz h.cz h.q.hv.1 h.q.he.1 h.q.hc o6 h.q.hX ut o5 o3 az h.bi z
  ·exact _P fun z=>FQ.f14 _k12 4 ez kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 o5 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o5,o6⟩|⟨o5,o6⟩|⟨o5,o6,u3⟩|⟨o5,o6,u3⟩|⟨o5,o6⟩
  ·rcases hf with o3|o3
   ·exact _P fun z=>FQ.f15 _k18 4 o6 h.so h.q.hv.2 uv h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o3 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k27 14 o6 o3 h.so av h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o5 cm h.bi h.q.he.2 z
  ·rcases h.far1 hg more o5 with o3|o3
   ·exact _P fun z=>FQ.f15 _k18 5 o5 her h.so ie uv h.q.hi h.cz o3 h.pay.pos o6 ut cm h.bi gr um z
   ·exact _P fun z=>FQ.f15 _k18 6 o5 h.so ie uv h.q.hi h.pay.pole.1 h.cz h.pay.pos o6 h.q.hX o3 cm h.bi gr h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k18 7 her ie uv h.q.hi h.cz h.pay.pos hg h.q.hX o5 ut u3 cm h.bi gr ef z
  ·exact _P fun z=>FQ.f16 _k27 15 h.pay.floor her ie av uv h.q.hi h.pay.pole.1 h.cz h.q.hX u3 o5 cm h.bi gr h.q.he.2 hw z
  ·exact _P fun z=>FQ.f16 _k27 16 h.pay.floor her ie av uv h.q.hi h.pay.pole.1 h.cz o6 h.q.hX o5 cm h.bi gr h.q.he.2 hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k39 16 Q7 av hX n9 p9 Q4 h.q.ha n5 n7 n2 hg wax1 hs o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k27 17 hk Q7 h.q.hv.2 uv hX Q4 n7 n2 hg wax1 ut hs o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k39 17 Q7 av n9 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 hs o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k27 18 hk Q7 h.q.hv.2 uv Q4 wax2 n7 n2 hg wax3 ut hs o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f17 _k39 18 Q7 av n9 p9 Q4 h.q.ha n5 n7 n2 hg wax2 hs o3 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k27 19 hk Q7 h.q.hv.2 uv Q4 n7 n2 hg wax2 ut hs wax3 o3 Q5 wax0 n4 z
   ·exact _P fun z=>FQ.f15 _k18 8 g0x0 Q7 ue n9 p9 Q4 un n7 n2 rv ur wax1 hs wax2 Q5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o3|o3
   ·exact _P fun z=>FQ.f17 _k39 19 y Q7 av hX n9 p9 Q4 h.q.ha n5 n2 g0x0 hs o3 cm xmu Q5 n4 z
   ·exact _P fun z=>FQ.f16 _k27 20 y Q7 ie uv ue n9 Q4 n2 g0x0 rv ut hs o3 cm xmu Q5 z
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f16 _k27 21 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 z
   ·rcases step53 r (57) with o3|o3
    ·exact _P fun z=>FQ.f16 _k27 22 wax0 high.eq h.so av h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 o3 h.q.he.2 z
    ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
     ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
      ·rcases splitGap53 h.q.hp (by decide) (28) with o4|o4
       ·exact False.elim (FQ.f2 _k1 14 o3 o4 h.q.he.2)
       ·exact _P fun z=>FQ.f15 _k18 9 wax0 g0x0 o3 h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX wax1 o4 h.bi o1 o2 z
      ·exact _P fun z=>FQ.f16 _k27 23 wax0 high.eq h.so h.q.hi h.cz h.q.hc h.pay.pos o9 u0 hg h.q.hX wax1 h.bi o1 um h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k28 0 wax0 o7 o1 high.eq h.so h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos hg h.q.hX wax1 h.bi k2 h.q.he.2 z
   ·rcases splitGap53 h.q.hp (by decide) (25) with o3|o3
    ·rcases step53 k (37) with o1|o1
     ·exact False.elim (FQ.f8 _k7 14 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1)
     ·exact _P fun z=>FQ.f16 _k28 1 wax0 high.eq o1 av la wax2 h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 o3 z
    ·exact _P fun z=>FQ.f16 _k28 2 wax0 g0x0 high.eq h.so ie av wax2 h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos wax3 o3 ut h.bi z
   ·rcases splitGap53 h.q.hp (by decide) (22) with o3|o3
    ·rcases step53 r (44) with o1|o1
     ·exact False.elim (FQ.f8 _k7 15 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1)
     ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
      ·exact _P fun z=>FQ.f17 _k39 20 wax0 high.eq o1 la yn h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 ya o3 o2 z
      ·exact False.elim (FQ.f9 _k8 5 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 u0 hg o3 h.q.he.2)
    ·exact _P fun z=>FQ.f16 _k28 3 wax0 g0x0 high.eq h.so ie av h.q.hi h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax2 o3 ut h.bi z
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
       ·rcases splitGap53 h.q.hp (by decide) (20) with o4|o4
        ·exact False.elim (FQ.f6 _k5 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o4 h.q.he.2)
        ·rcases splitGap53 h.modT (by decide) (55) with o0|o0
         ·rcases step53 w (85) with m1|m1
          ·exact _P fun z=>FQ.f16 _k28 4 high.eq av h.q.hi h.cz h.q.ha h.q.hc hg h.q.hX y7 wax0 o7 o0 h.bi o2 h.q.he.2 m1 z
          ·rcases h.uCases with m0|⟨m0,k7,p1,p4,p5⟩
           ·rcases step53 b (0) with m5|m5
            ·rcases step53 T (213) with m9|m9
             ·rcases splitGap53 h.q.hp (by decide) (21) with u2|u2
              ·exact _P fun z=>FQ.f16 _k28 5 g0x0 high.eq lm m1 ie h.cz h.q.hc h.q.hX y7 wax0 o7 u2 m5 m9 o2 m0 z
              ·rcases step53 p (176) with d10x0|d10x0
               ·rcases step53 T (212) with d11x0|d11x0
                ·exact _P fun z=>FQ.f16 _k28 6 g0x0 high.eq lm h.pay.floor ie h.cz h.q.hc h.q.hX y7 wax0 o7 m5 d11x0 o2 m0 d10x0 z
                ·rcases step53 k (69) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 _k10 5 high.eq g0x0 lm ie h.q.hv.1 un high.w5 wax0 o7 d12x0 d10x0 m9)
                 ·exact _P fun z=>FQ.f16 _k28 7 eq7 g0x0 high.eq h.pay.floor d12x0 ie h.cz h.q.hc h.q.hX y7 o7 m5 m9 o2 m0 d10x0 z
               ·rcases step53 k (69) with d11x0|d11x0
                ·exact _P fun z=>FQ.f16 _k28 8 g0x0 high.eq d10x0 ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 u2 high.w5 wax0 o7 m5 d11x0 m0 z
                ·exact _P fun z=>FQ.f16 _k28 9 eq7 g0x0 high.eq d11x0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 u2 o7 m5 m9 o2 m0 z
             ·rcases splitGap53 h.modT (by decide) (53) with u2|u2
              ·exact False.elim (FQ.f2 _k1 15 m9 u2 m0)
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·exact _P fun z=>FQ.f16 _k28 10 g0x0 high.eq lm m1 ie h.cz h.q.hc h.q.hX y7 wax0 o7 o0 d10x0 m5 o2 m0 z
               ·exact _P fun z=>FQ.f16 _k28 11 g0x0 high.eq lm h.pay.floor ie h.cz h.q.he.1 h.q.hc h.q.hX y7 d10x0 u2 wax0 m5 o2 m0 z
            ·exact _P fun z=>FQ.f16 _k28 12 g0x0 high.eq lm m5 ie h.cz h.q.hc h.q.hX y7 o4 wax0 o7 o0 h.bi o2 m0 z
           ·rcases step53 b (0) with m5|m5
            ·rcases step53 k (69) with m9|m9
             ·rcases step53 e (0) with u2|u2
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 6 high.eq g0x0 lm ie h.q.hv.1 wax0 m9 u2)
              ·exact _P fun z=>FQ.f16 _k28 13 g0x0 high.eq lm u2 h.cz h.q.hc p1 h.q.hX y7 wax0 o7 o0 m5 o2 m9 um z
             ·exact _P fun z=>FQ.f16 _k28 14 eq7 g0x0 high.eq h.pay.floor m9 h.q.hi h.cz h.q.hc p1 h.q.hX y7 o7 m5 o2 um h.q.he.2 z
            ·rcases splitGap53 h.q.hp (by decide) (21) with m9|m9
             ·exact False.elim (FQ.f6 _k5 6 lm h.q.hv.2 h.q.hv.1 p1 hg m9 h.q.he.2)
             ·exact _P fun z=>FQ.f16 _k28 15 g0x0 high.eq m5 ie h.cz h.q.hc h.q.hX y7 m9 high.w5 wax0 o7 o0 h.bi o2 um z
         ·rcases h.uCases with m1|⟨m1,u7,k3,k8,k9⟩
          ·rcases step53 a (0) with m0|m0
           ·rcases step53 r (42) with m5|m5
            ·exact False.elim (FQ.f6 _k5 7 lm ie h.q.hv.1 h.q.ha hg o4 m5)
            ·exact _P fun z=>FQ.f16 _k28 16 g0x0 high.eq h.pay.floor m5 h.q.hi h.cz h.q.hc h.q.hX y7 o0 wax0 h.bi m0 o2 m1 h.q.he.2 z
           ·rcases splitGap53 h.modT (by decide) (56) with m5|m5
            ·rcases step53 b (0) with m9|m9
             ·rcases step53 i (0) with u2|u2
              ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
               ·exact False.elim (FQ.f5 _k4 2 lm m0 hg d10x0 u2 h.q.he.2)
               ·exact _P fun z=>FQ.f16 _k28 17 g0x0 high.eq lm h.pay.floor h.cz h.q.he.1 h.q.hc h.q.hX y7 d10x0 o0 wax0 u2 m9 o2 m1 z
              ·exact _P fun z=>FQ.f16 _k28 18 g0x0 high.eq lm u2 ie h.cz h.q.hc h.q.hX y7 o4 wax0 o7 m5 m9 o2 m1 z
             ·rcases step53 p (155) with u2|u2
              ·rcases step53 a (1) with d10x0|d10x0
               ·exact False.elim (FQ.f12 _k11 1 g0x0 high.eq m9 ie h.q.hv.1 un o4 wax0 o7 m5 h.bi d10x0 u2)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d11x0|d11x0
                ·exact False.elim (FQ.f2 _k1 1 d10x0 d11x0 ay)
                ·rcases step53 k (68) with d12x0|d12x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d12x0)
                 ·exact _P fun z=>FQ.f16 _k28 19 eq7 g0x0 high.eq m9 d12x0 ie h.cz h.q.hc h.q.hX y7 o7 m5 h.bi o2 m1 u2 z
              ·rcases step53 k (68) with d10x0|d10x0
               ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 d10x0)
               ·exact _P fun z=>FQ.f16 _k28 20 eq7 g0x0 m9 m0 d10x0 h.cz h.q.hc h.q.hX y7 o4 o7 m5 h.bi o2 m1 h.q.he.2 z
            ·rcases step53 k (68) with m9|m9
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 7 high.eq g0x0 lm h.q.hv.2 ie h.q.hv.1 wax0 m9)
             ·rcases step53 p (155) with u2|u2
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact _P fun z=>FQ.f16 _k28 21 eq7 g0x0 high.eq h.pay.floor m0 m9 h.cz h.q.hc h.q.hX y7 m5 d10x0 o2 m1 h.q.he.2 u2 z
               ·rcases step53 T (231) with d11x0|d11x0
                ·rcases splitGap53 h.modT (by decide) (57) with d12x0|d12x0
                 ·exact _P fun z=>FQ.f16 _k28 22 eq7 g0x0 high.eq d10x0 m9 ie h.cz h.q.hc h.q.hX y7 o7 d12x0 h.bi o2 m1 u2 z
                 ·exact False.elim (FQ.f2 _k1 16 un d12x0 d11x0)
                ·exact _P fun z=>FQ.f16 _k28 23 eq7 g0x0 h.pay.floor d10x0 m0 d11x0 m9 ie h.cz h.q.hc h.q.hX y7 o4 h.bi o2 m1 z
              ·rcases step53 b (0) with d10x0|d10x0
               ·exact _P fun z=>FQ.f16 _k29 0 g0x0 high.eq lm h.pay.floor m0 m9 ie h.cz h.q.hc h.q.hX y7 m5 wax0 d10x0 o2 m1 z
               ·exact _P fun z=>FQ.f16 _k29 1 eq7 g0x0 d10x0 m0 u2 m9 ie h.cz h.q.hc h.q.hX y7 o4 o7 h.bi o2 m1 z
          ·rcases splitGap53 h.q.hp (by decide) (21) with m0|m0
           ·exact False.elim (FQ.f6 _k5 6 lm h.q.hv.2 h.q.hv.1 k3 hg m0 h.q.he.2)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m5|m5
            ·rcases step53 k (69) with m9|m9
             ·exact False.elim (FQ.f9 _k8 6 high.eq g0x0 lm ie h.q.hv.1 m0 wax0 m5 m9 ay)
             ·exact _P fun z=>FQ.f16 _k29 2 eq7 g0x0 high.eq h.pay.floor m9 h.q.hi h.cz h.q.hc k3 h.q.hX y7 m0 o0 h.bi o2 um z
            ·rcases step53 r (44) with m9|m9
             ·exact False.elim (FQ.f7 _k6 3 lm ie h.q.hv.1 hg m5 m0 ya m9)
             ·exact _P fun z=>FQ.f16 _k29 3 g0x0 high.eq h.pay.floor m9 ie h.cz h.q.hc h.q.hX y7 o0 high.w5 wax0 o7 h.bi o2 um z
       ·exact False.elim (FQ.f1 _k0 0 o3 u5)
     ·rcases splitGap53 h.q.hp (by decide) (20) with o1|o1
      ·exact False.elim (FQ.f6 _k5 5 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
      ·rcases h.vCases with o2|⟨o2,o9,u0,m4,u5,u8⟩
       ·rcases step53 r (42) with o4|o4
        ·exact False.elim (FQ.f5 _k4 3 high.eq o8 h.q.ha hg o1 o4)
        ·rcases step53 e (0) with o0|o0
         ·exact _P fun z=>FQ.f16 _k29 4 g0x0 high.eq o4 o8 h.q.hi h.cz h.q.hc h.q.hX y7 ut wax0 m7 h.bi o3 o2 o0 z
         ·rcases step53 p (478) with m1|m1
          ·exact _P fun z=>FQ.f16 _k29 5 g0x0 high.eq h.q.hv.2 o8 h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 m7 h.bi o3 h.q.he.2 m1 z
          ·rcases step53 k (69) with m0|m0
           ·exact _P fun z=>FQ.f16 _k29 6 g0x0 high.eq o0 o4 m1 h.cz h.q.hc h.q.hX y7 ut wax0 m3 h.bi o3 o2 m0 z
           ·exact _P fun z=>FQ.f16 _k29 7 g0x0 high.eq o0 o4 m0 h.q.hi h.cz h.q.hc h.q.hX y7 ut m3 m7 h.bi o3 o2 z
       ·exact _P fun z=>FQ.f16 _k29 8 g0x0 o9 o2 high.eq h.q.hv.2 h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 m7 h.bi u8 h.q.he.2 high.w2 z
     ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
      ·rcases step53 b (0) with o2|o2
       ·rcases step53 i (0) with o4|o4
        ·rcases step53 k (69) with o0|o0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 8 high.eq g0x0 lm o8 wax0 o4 o1 o0)
         ·exact _P fun z=>FQ.f16 _k29 9 eq7 g0x0 high.eq o0 h.q.hi h.cz h.q.ha h.q.hc h.q.hX y7 ut m7 o2 o3 o1 h.q.he.2 z
        ·exact False.elim (FQ.f3 _k2 2 o4 o8 o1 h.q.he.2)
       ·exact False.elim (FQ.f4 _k3 0 o2 o8 h.bi o1 h.q.he.2)
      ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f16 _k29 10 g0x0 high.eq lm h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 o8 m7 h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k29 11 g0x0 high.eq lm ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 ut wax0 o8 m7 h.bi o3 h.q.he.2 z
    ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o3 o1)
      ·exact _P fun z=>FQ.f16 _k29 12 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz h.q.hc wax1 h.q.hX ge8 o7 h.bi high.w2 z
     ·exact _P fun z=>FQ.f16 _k29 13 g0x0 high.eq h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 m3 m7 h.bi o3 high.w2 z
     ·exact _P fun z=>FQ.f16 _k29 14 g0x0 high.eq h.q.hv.2 uv h.cz h.q.hc wax1 h.q.hX ut high.w5 ge8 m7 h.bi o3 h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f16 _k29 15 g0x0 high.eq lm h.q.hv.2 ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 o8 m7 h.bi o3 z
     ·exact _P fun z=>FQ.f16 _k29 16 g0x0 high.eq lm ie h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ut ge8 o8 m7 h.bi o3 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k29 17 g0x0 high.eq g0x1 lm h.so av la h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o3|⟨o3,o8,m3⟩|o3
   ·exact _P fun z=>FQ.f16 _k29 18 g0x0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 o3 z
   ·exact _P fun z=>FQ.f16 _k29 19 o3 g0x0 lm h.so av la m3 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.pay.pos y g0x1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f16 _k29 20 g0x0 high.eq lm h.pay.floor ie av h.pay.pole.1 h.cz h.q.hX y o3 g0x1 ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k29 21 high.eq lm h.so av la h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x1 cm h.bi high.w2 z
theorem cashF128x68p76ca51c093:Rules53 .f 128 ⟨1626599904,1211547583,-1677863760,374482787,1002548850,-1377015637,-110623549,0,237842541,5000,27971726,83603485,-698319815,100,54277718,22125057,13827944⟩:=by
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
  ·exact _P fun z=>FQ.f15 _k18 10 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi z
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩|⟨o1,o7,u1,m2⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o3)
    ·exact _P fun z=>FQ.f16 _k29 22 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc t0 h.q.hX y0 ut rb h.bi o3 h.limit o7 z
    ·rcases h.zero67plus with o2|o2|o2|o2|⟨o2,o9⟩|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·exact _P fun z=>FQ.f16 _k29 23 ezr u1 erz h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 m2 h.bi o2 hz.hw z
     ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k30 1 ezr h.q.hv.2 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k30 2 ezr h.q.hv.2 u1 erz h.q.hL o2 h.pay.pole.1 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k30 3 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
     ·exact _P fun z=>FQ.f16 _k30 4 ezr h.q.hv.2 erz h.q.hL o2 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
    ·rcases h.zero66 with o2|o2|o2|o2
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·exact False.elim (FQ.f3 _k2 0 o7 o2)
     ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67 with o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k30 5 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 6 ezr erz h.q.hL m8 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o4 o2 z
       ·exact _P fun z=>FQ.f16 _k30 7 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o4 o2 z
       ·exact _P fun z=>FQ.f16 _k30 8 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o4 o2 z
       ·exact _P fun z=>FQ.f16 _k30 9 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o4 o2 z
      ·exact _P fun z=>FQ.f16 _k30 10 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k30 11 h.q.hv.2 erz h.q.hL m6 o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k30 12 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k30 13 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k30 14 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit o2 z
     ·exact _P fun z=>FQ.f16 _k30 15 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 m2 h.bi o2 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k30 16 ez u1 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 re z
    ·rcases h.noGPay with o2|⟨o2,o9⟩|o2
     ·exact False.elim (FQ.f8 _k7 16 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k30 17 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 z
       ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 18 ez erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 19 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 m2 h.bi hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 20 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
       ·exact _P fun z=>FQ.f16 _k30 21 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k30 22 ezr erz h.q.hL m6 o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 o0 z
       ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 0 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 hz.hw z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k31 3 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 4 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f16 _k31 5 ezr ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 7 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f16 _k31 8 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
    ·rcases h.noGPay with o2|⟨o2,o9⟩|o2
     ·exact False.elim (FQ.f8 _k7 16 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o2 o3)
     ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
      ·exact False.elim (FQ.f1 _k0 0 o4 o3)
      ·exact False.elim (FQ.f3 _k2 0 o7 o4)
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 9 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 z
       ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 10 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
       ·exact _P fun z=>FQ.f16 _k31 11 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k31 12 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 21 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 13 ezr erz h.q.hL m6 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 14 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 hz.hw z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·exact _P fun z=>FQ.f16 _k31 15 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 16 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f16 _k30 0 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 17 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
      ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m8⟩|o0|o0|o0
       ·exact False.elim (FQ.f1 _k0 0 o0 o3)
       ·exact False.elim (FQ.f3 _k2 0 o7 o0)
       ·exact _P fun z=>FQ.f16 _k31 18 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 o0 re z
       ·exact _P fun z=>FQ.f16 _k31 8 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 23 ez h.q.hv.2 erz h.q.hL m8 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 17 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut m2 h.bi o3 z
       ·exact _P fun z=>FQ.f16 _k31 1 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 2 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o3 h.limit z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·exact _P fun z=>FQ.f16 _k31 19 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur o7 h.bi z
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with o3|⟨o3,o8,m3,m7,u6,p2⟩
   ·rcases h.fix with o1|⟨o1,o7,u1⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with o2|o2
     ·exact False.elim (FQ.f6 _k5 8 ez kwz h.q.hv.1 tf o2)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with o4|o4
      ·exact _P fun z=>FQ.f15 _k18 11 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 ut o4 h.bi o1 o3 h.q.he.2 z
      ·rcases h.zeros60 with ⟨o0,m8⟩|⟨o0,m8⟩|⟨o0,m8,k0,k5⟩|⟨o0,m8,k0,k5⟩|⟨o0,m8,k0,k5⟩|⟨o0,m8,k0,k5⟩|⟨o0,m8,k0,k5⟩
       ·exact False.elim (FQ.f1 _k0 0 o0 o1)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
        ·rcases step53 w (0) with m0|m0
         ·exact _P fun z=>FQ.f15 _k18 12 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o4 o2 ut h.bi o1 o3 m0 z
         ·exact _P fun z=>FQ.f17 _k39 21 ez m0 h.so h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 o2 ut h.q.hK m1 o1 ay m8 z
        ·rcases step53 w (0) with m0|m0
         ·exact _P fun z=>FQ.f15 _k18 12 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o4 o2 ut h.bi o1 o3 m0 z
         ·exact _P fun z=>FQ.f15 _k18 13 ez m0 h.so h.q.hL h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 ut tf o1 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k31 20 h.pay.floor ez h.so m8 k0 h.q.hL h.cz h.q.hc h.q.hX y0 ut tf h.bi o1 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k31 21 h.so m8 k0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k5 h.bi o1 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k31 20 h.pay.floor ez h.so m8 k0 h.q.hL h.cz h.q.hc h.q.hX y0 ut tf h.bi o1 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k31 22 h.so m8 k0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k5 h.bi o1 o3 h.q.he.2 z
       ·exact _P fun z=>FQ.f16 _k31 23 h.so m8 k0 h.q.hL h.q.hi h.cz h.q.hc h.q.hX y0 ut tf k5 h.bi o1 o3 h.q.he.2 z
    ·rcases h.cash67 with o2|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o2)
     ·rcases h.uCases with o4|⟨o4,m6,u4,u9,k6⟩
      ·rcases splitGap53 h.q.hp (by decide) (15) with o0|o0
       ·exact False.elim (FQ.f6 _k5 8 ez kwz h.q.hv.1 tf o0)
       ·rcases splitGap53 h.modT (by decide) (0) with m1|m1
        ·exact False.elim (FQ.f2 _k1 9 o1 m1 o4)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with m0|m0
         ·exact _P fun z=>FQ.f15 _k18 14 ez h.so h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 m1 m0 h.bi o3 o4 h.q.he.2 z
         ·exact _P fun z=>FQ.f15 _k18 15 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 m0 o0 m1 h.bi o3 o4 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (15) with o0|o0
       ·exact False.elim (FQ.f6 _k5 8 ez kwz h.q.hv.1 tf o0)
       ·rcases step53 T (15) with m1|m1
        ·rcases h.neg hz with m0|⟨m0,k7⟩
         ·rcases step53 T (10) with m5|m5
          ·exact _P fun z=>FQ.f16 _k32 0 h.q.hL h.q.hi h.cz h.q.hc o4 u4 h.q.hX y0 o0 tf o9 h.bi m5 o3 uk h.q.he.2 z
          ·exact _P fun z=>FQ.f15 _k18 16 m5 h.q.hL h.q.hi h.cz m0 h.q.hc h.pay.pos o4 h.q.hX y0 o0 h.bi o3 uk h.q.he.2 z
         ·rcases splitGap53 h.modT (by decide) (3) with m5|m5
          ·rcases splitMultiple53 hb0 (by decide) (-2) with m9|m9
           ·exact _P fun z=>FQ.f16 _k32 1 h.q.hL kwz h.q.hi h.cz h.q.hc u4 h.q.hX y0 m9 o9 m5 h.bi o3 um h.q.he.2 m0 z
           ·exact _P fun z=>FQ.f16 _k32 2 h.q.hL kwz h.q.hi h.cz h.q.hc u4 h.q.hX y0 m9 o0 o9 m5 h.bi o3 um m0 z
          ·exact False.elim (FQ.f2 _k1 17 o4 m5 m1)
        ·rcases splitGap53 h.modT (by decide) (3) with m0|m0
         ·exact False.elim (FQ.f2 _k1 18 m1 m0 um)
         ·exact _P fun z=>FQ.f15 _k18 17 h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o0 m0 h.bi o3 uk um h.q.he.2 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
    rcases h.neg hz with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f15 _k18 18 o3 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o1 h.q.hc h.pay.pos m7 h.q.hX y0 tf h.bi p2 z
    ·exact _P fun z=>FQ.f15 _k18 19 o3 ve h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX y0 kz tf h.bi o7 p2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o5,o6⟩|⟨o5,o6⟩
  ·rcases h.fix with o3|⟨o3,o8,m3⟩
   ·rcases hf with o1|o1
    ·rcases more (by omega) with o2|o2
     ·exact _P fun z=>FQ.f17 _k39 22 h.so o2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX o6 o1 cm h.bi h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k32 3 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut o5 o2 o6 cm h.bi h.q.he.2 z
    ·rcases more (by omega) with o2|o2
     ·exact _P fun z=>FQ.f17 _k39 23 h.so o2 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos hg h.q.hX ut o5 o6 cm h.bi o3 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k32 3 h.so h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut o5 o2 o6 cm h.bi h.q.he.2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o3 o1)
    ·rcases hf with o2|o2
     ·rcases more (by omega) with o4|o4
      ·exact _P fun z=>FQ.f17 _k40 0 h.so o4 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos hg o3 h.q.hX o6 o2 cm h.bi o8 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k40 1 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg o3 h.q.hX o5 o7 o4 o6 cm um h.q.he.2 z
     ·rcases more (by omega) with o4|o4
      ·exact _P fun z=>FQ.f17 _k40 2 h.so o4 av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos hg o3 h.q.hX o5 o6 cm h.bi h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k40 1 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg o3 h.q.hX o5 o7 o4 o6 cm um h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k32 4 her h.so h.q.hv.2 uv h.q.hL o5 h.q.hi h.pay.pole.1 h.cz h.pay.pos o6 h.q.hX cm h.bi gr h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n5:=h.q.hv.1;have n6:=h.q.hv.2;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 19 hk Q7 av hX n9 p9 Q4 hL h.q.ha n5 n7 n2 hg wax1 o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 3 hk Q7 n6 uv hX p9 Q4 hL n7 n2 hg wax1 ut o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 20 hk Q7 av n9 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 wax1 o3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 4 hk Q7 n6 uv p9 Q4 wax2 n7 n2 hg wax3 wax1 ut o3 Q5 wax0 n4 z
   ·rcases nu with o3|o3
    ·exact _P fun z=>FQ.f18 _k42 21 hk Q7 av n9 p9 Q4 h.q.ha n5 n7 n2 hg wax2 wax1 o3 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 5 hk Q7 n6 uv p9 Q4 n7 n2 hg wax2 wax1 ut wax3 o3 Q5 wax0 n4 z
   ·rcases h.vCases with o3|⟨o3,o8,m3,m7,u6,p2⟩
    ·rcases step53 w (0) with o1|o1
     ·exact _P fun z=>FQ.f16 _k32 5 g0x0 hk Q7 ue n9 p9 Q4 n7 n2 wax1 wax2 wax0 Q5 o3 re o1 z
     ·rcases h.uCases with o2|⟨o2,o9,u0,m4,u5⟩
      ·exact _P fun z=>FQ.f16 _k32 6 g0x0 hk o1 Q7 p9 Q4 n5 n7 n2 wax1 hs wax2 wax0 o2 n4 re z
      ·exact _P fun z=>FQ.f16 _k32 7 g0x0 hk n6 Q4 n7 n2 o2 o9 ur wax1 wax2 wax0 Q5 o3 uk n4 z
    ·have vr:=hv o3
     rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
     ·exact False.elim (FQ.f2 _k1 6 vr o1 n4)
     ·exact _P fun z=>FQ.f16 _k32 8 g0x0 o3 hk Q7 n9 p9 Q4 n7 n2 o1 wax1 wax2 wax0 Q5 p2 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o3|o3
   ·exact _P fun z=>FQ.f18 _k42 22 y Q7 av ue n9 p9 Q4 h.q.ha n5 n2 g0x0 hs o3 cm lmu xmu Q5 n4 z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k40 6 hk y Q7 ie uv p9 Q4 n2 g0x0 ut o3 cm lmu xmu Q5 o1 n4 z
    ·rcases h.bucket hg with o2|⟨o2,o9⟩|⟨o2,o9⟩|⟨o2,o9⟩
     ·exact False.elim (FQ.f1 _k0 3 o2 g0x0)
     ·exact _P fun z=>FQ.f17 _k40 7 hk o9 y Q7 uv ue n9 Q4 n2 g0x0 rv ut o1 o7 xmu Q5 n4 z
     ·rcases h.vCases with o4|⟨o4,m6,u4,u9,k6,p0⟩
      ·rcases step53 w (0) with o0|o0
       ·exact _P fun z=>FQ.f17 _k40 8 o2 hk y Q7 ue n9 p9 Q4 n2 o9 o1 o7 xmu Q5 o4 re o0 z
       ·rcases h.uCases with m1|⟨m1,u7,k3,k8,k9⟩
        ·exact _P fun z=>FQ.f17 _k40 9 o2 hk o0 y Q7 p9 Q4 n5 n2 o9 hs o1 o7 xmu m1 n4 re z
        ·exact _P fun z=>FQ.f17 _k40 10 o2 hk y n6 Q4 n2 m1 u7 o9 ur o1 o7 xmu Q5 o4 uk n4 z
      ·have vr:=hv o4
       rcases splitGap53 h.q.hp (by decide) (0) with o0|o0
       ·exact False.elim (FQ.f2 _k1 6 vr o0 n4)
       ·exact _P fun z=>FQ.f17 _k40 11 o2 o4 hk y Q7 n9 p9 Q4 n2 o0 o9 o1 o7 xmu Q5 p0 n4 z
     ·exact _P fun z=>FQ.f17 _k40 12 hk y Q7 uv ue n9 Q4 n2 rv ut o9 o1 o7 cm xmu Q5 n4 z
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
   ·exact _P fun z=>FQ.f17 _k40 13 wax0 high.eq av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k40 14 wax0 high.eq av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k40 15 wax0 high.eq av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 z
   ·rcases splitGap53 h.q.hp (by decide) (44) with o3|o3
    ·exact _P fun z=>FQ.f17 _k40 16 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos hg wax2 o3 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k40 17 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos hg wax2 o3 ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨o3,o8⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7⟩|⟨o3,o8,m3,m7,u6⟩|⟨o3,o8,m3,m7,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact _P fun z=>FQ.f17 _k40 18 wax0 g0x0 high.eq lm h.pay.floor av uv h.q.hi h.cz wax1 h.q.hc wax2 h.q.hX o7 h.bi h.q.he.2 high.w2 z
    ·rcases step53 p (373) with o1|o1
     ·exact _P fun z=>FQ.f17 _k40 19 wax0 g0x0 high.eq h.q.hv.2 o8 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m3 m7 h.bi o3 o1 z
     ·exact _P fun z=>FQ.f17 _k40 20 wax0 g0x0 high.eq o1 av h.pay.pole.1 h.cz wax1 un h.q.hc wax2 h.q.hX m3 m7 h.bi h.q.he.2 high.w2 z
    ·rcases h.vCases with o1|⟨o1,o7,u1,m2,k1,k2⟩
     ·exact _P fun z=>FQ.f17 _k40 21 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc o8 wax2 h.q.hX ut m7 h.bi o3 o1 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 1 o1 o7 h.q.hi m3 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k40 22 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut o8 m7 h.bi o3 z
    ·exact _P fun z=>FQ.f17 _k40 23 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut o8 m7 h.bi o3 h.q.he.2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k41 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 1 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 2 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 3 g0x0 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k41 4 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

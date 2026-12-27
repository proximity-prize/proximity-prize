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
namespace _FC11_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def d4:=E (a (s v3 v4) v7) z0
def z:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def w:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def d5:=L (a v6 v5) (a v4 v0)
def h:=L z0 v0
def i:=L z0 v10
def d:=L z0 v11
def f:=L z0 v12
def U:=L z0 v13
def bL:=L z0 v14
def A:=L z0 v5
def c:=L z0 v8
def o:=L z0 v9
def b:=L v1 v0
def b3:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1562889371 (s v0 v1)) (m 1232795705 v1)) (m (-1697965266) v2)) (m 362751892 v3)) (m 1030821100 (s v4 v5))) (m (-1393556992) v6)) (m (-109560689) (s v7 v5))) (m 234552576 v8)) (m 28272478 v9)) (m 42030433 v10)) (m 100 v11)) (m 58353341 v12)) (m 23917947 v13)) (m 13695086 v14)) z0
def j6:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def eu:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v6)
def q:=L (a v0 v2) z1
def y:=L z0 v1
def e:=L z0 v2
def wm:=L (k 512) (m 4 (a (s v3 v4) v6))
def jc:=L (s (m 2 v6) (m 2 v0)) v7
def je:=L v6 (a v4 v0)
def lX:=L (k 2) v0
def ew:=L v0 z0
def dk:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v15) v6) v9
def b4:=L (k (-512)) v12
def bY:=L z0 v15
def j:=L z0 v4
def l:=L z0 v6
def bm:=L (k 512) (m 4 (a (s v3 v4) v7))
def b5:=L (m (-2) (k 512)) v13
def N:=L (m (-9) (m 4 (a (s v3 v4) v7))) v14
def d3:=L (m 2 v5) (a v4 v0)
def d7:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dh:=L v1 z0
def gw:=L (a z0 z1) v1
def fg:=L (s (m 2 v7) (m 2 v0)) v15
def xf:=L (s v10 (m 2 v5)) (m 4 (k 258))
def bn:=L v7 (a v4 v0)
def D:=L (a (a v6 v0) v2) z1
def xp:=L (m 4 (a (k 258) z1)) (s v10 (m 2 v5))
def fl:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def W:=L v15 (a (a (m 2 v4) v0) z1)
def g3:=L v3 (s v15 (m 2 v7))
def x:=L v6 z1
def xM:=L (a (s v2 (m 2 v1)) z1) v0
def xV:=L v0 (s v2 (m 2 v1))
def dF:=L (a v4 (m 2 v7)) (m 2 v15)
def g:=L (m 2 v5) v10
def gA:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def r:=L v10 z0
def bu:=L v15 z1
def eB:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def eJ:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def g6:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dG:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def em:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def e8:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def en:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dZ:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def da:=L v6 z0
def eK:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def e9:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def eL:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def eM:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def l6:=L v15 (m 2 v4)
def gH:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bC:=L v6 v4
def dd:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def BC:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def de:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def hG:=L (a (a v4 v0) v1) z1
def hH:=L z0 (a (a v2 v5) v0)
def D7:=L (m 4 (a (s v2 v3) v5)) (k (-512))
def Dc:=L (s v3 v4) (m 2 (k 63))
def dM:=L z0 (a (a v3 v7) v0)
def dr:=L (m 11 (m 4 (a (s v3 v4) v7))) v14
def e0:=L (m 2 v2) (a v3 v0)
def hQ:=L (m 4 (a (s v3 v4) v7)) (m 512 (k (-2)))
def gQ:=L (m 2 (a (k 63) z1)) (s v4 v6)
def gR:=L (m 512 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def B:=L v2 z0
def bW:=E v2 z1
def dN:=E v6 z0
def F:=L z0 v7
def lm:=L (k 4) (s (m 2 v3) v7)
def fK:=L (m 4 (a (s v3 v4) v7)) (k (-512))
def b2:=L v5 z0
def hU:=L v2 (a v3 v7)
def eP:=L v7 (k (-1))
def FU:=L (k 2) v1
def FZ:=L (s v1 (m 2 v0)) (m 4 z0)
def ee:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def lv:=L (n v0) v3
def eb:=L z1 v5
def eT:=L (k 3) v15
def t2:=L v10 (k 10)
def bK:=L v5 (a v3 v0)
def t7:=L (a (k 10) z1) v1
def tj:=L (s v1 (m 2 v0)) (m 4 (k 2))
def j2:=L v0 z1
def lB:=L (m 4 (a (k 2) z1)) (s v10 (m 2 v5))
def lD:=L (s v10 (m 2 v5)) (m 4 (k 3))
def bA:=L v5 z1
def lE:=L z1 v0
def tL:=L (m 4 (a (k 3) z1)) (s v1 (m 2 v0))
def tM:=L v1 (k 15)
def tN:=L (a (k 15) z1) v1
def tP:=L (s v1 (m 2 v0)) (m 4 (k 3))
def lF:=L (m 4 (a (k 3) z1)) (s v10 (m 2 v5))
def fP:=L (a v16 (m 2 v11)) (a v3 (m 2 v7))
def O:=L (a v2 (m 3 v5)) v16
def b0:=L (a v2 v5) z1
def dP:=L (k (-512)) v13
def dQ:=L (k 512) v11
def dB:=L (m (-2) (k 512)) v14
def fQ:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 512))) v15
def ef:=L (s (m 2 v11) v0) v4
def eE:=L (s v11 (k 512)) v8
def bP:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1562889371 (s v0 v1)) (m 1232795705 v1)) (m (-1697965266) v2)) (m 362751892 v3)) (m 1030821100 (s v4 v5))) (m (-1393556992) v6)) (m (-109560689) (s v7 v5))) (m 234552576 v8)) (m 1020054973 v6)) (m 28272478 v9)) (m 42030433 v10)) (m (-716013786) v11)) (m 100 v12)) (m 58353341 v13)) (m 23917947 v14)) (m 13695086 v15)) z0
def J:=L (a v0 v2) v6
def fR:=L (s (a (m 2 v11) v4) v0) (a (m 2 v3) (m 2 v7))
def bB:=L z0 v16
def dC:=L (k 2) v10
def dV:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def tQ:=L (a (k 512) v6) v4
def gZ:=L z0 (m 4 (a (s v3 v4) v7))
def lG:=L (m (-15) (k 512)) v15
def es:=L v11 v4
def bf:=E v3 (s v4 v7)
def j3:=L (k (-512)) v14
def lH:=L (m (-10) (k 512)) v15
def dR:=L (m 4 (s (s (a v16 (m 2 v11)) v7) v4)) v17
def tR:=L v17 (k 512)
def dS:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def tS:=L v16 (k 512)
def j4:=L (m (-2) (k 512)) v15
def h0:=L (m 2 (k 512)) v13
def tT:=L v17 (m 2 (k 512))
def tU:=L v16 (m 2 (k 512))
def lJ:=L (k 512) v14
def lK:=L (m 6 (k 512)) v15
def tV:=L v17 (m 3 (k 512))
def tW:=L v16 (m 3 (k 512))
def et:=E v11 (k 512)
def lL:=L (m 3 (k 512)) v14
def lM:=L (m 30 (k 512)) v15
def lN:=L (m 4 (k 512)) v13
def gg:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def dj:=L (k 2) v4
def tX:=L (a (m (-6) (k 512)) (m 5 v17)) v15
def j5:=L (m 2 (k 512)) v11
def tY:=L (s v17 (k 512)) v13
def tZ:=L (s v17 (m 2 (k 512))) v14
def gh:=L (a (m (-6) (k 512)) (m 5 v16)) v15
def w0:=L (s v16 (k 512)) v13
def gj:=L (s v16 (m 2 (k 512))) v14
def w1:=L v16 (s (m 4 v11) (k 512))
def w2:=E v0 (k 512)
def w3:=L (m 2 (k 512)) v0
def eF:=E v8 v11
def e2:=L (m 2 v2) v4
def dD:=L (m 4 v11) v13
def dW:=L (m 4 v11) v16
def j7:=E v11 (m 3 (k 512))
def dm:=L (m 2 v11) (m 3 v8)
def lP:=L (m 4 (k 512)) v8
def w4:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 512))
def eG:=E v5 (s (a (m 2 v6) v7) v4)
def ev:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def f5:=L (a v4 z1) v5
def lQ:=L (k 512) v6
def w5:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 512))
def w6:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 512))
def V:=E v7 (s (a (m 2 v11) v16) v4)
def f6:=L (a v4 z1) v7
def ds:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def w7:=L (m 0 (k 512)) v15
def w8:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 512))
def w9:=L (m (-13) (k 512)) v15
def wa:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 512))
def lR:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 512))
def fS:=E v6 (s (a (m 2 v7) v8) v4)
def lS:=L (k 512) v7
def wb:=L (s v4 v5) (m 2 (k 178))
def h1:=L (a v0 v2) v5
def wc:=L (m 2 (a (k 178) z1)) (s v4 v5)
def wd:=L v4 (k 358)
def j8:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 512))
def we:=L (a (k 358) z1) v4
def j9:=L (m (-3) (k 512)) v15
def wf:=E (m 4 (a (s v0 v1) v3)) (m 5 (k 512))
def wg:=E v3 (s (a (m 2 v4) v5) v1)
def h2:=E v5 z1
def wh:=L (k 4) (s (m 2 v0) v3)
def wj:=L (k 512) v4
def wk:=L (s v1 v2) (m 2 (k 179))
def gk:=L v2 z1
def gl:=E v16 z1
def dn:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v16) v6) v9
def wl:=L (m 2 (a (k 179) z1)) (s v4 v6)
def ft:=L (k 3) v16
def gm:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 512))
def bQ:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v16 v0)) v6)
def gn:=L (m (-12) (k 512)) v15
def bj:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ja:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v16)
def fu:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v16))) (m 2 v9)
def eg:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gp:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def fT:=L (s (a (a (s (m 2 v4) v7) z1) v6) v16) z0
def fU:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def wn:=L (m (-9) (k 512)) v15
def wp:=L (m 7 (k 512)) (m 4 (a (s v3 v4) v7))
def wq:=L (m 8 (k 512)) (m 4 (a (s v3 v4) v7))
def wr:=E v11 (m 2 (k 512))
def jb:=L (m (-6) (k 512)) v15
def ws:=L (m 4 (k 512)) v11
def jd:=L (s v10 (m 2 v5)) (m 4 z0)
def bg:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 336678728 (s v0 v1)) (m 3000 v1)) (m (-539874901) v2)) (m 96724126 v3)) (m 340065584 (s v4 v5))) (m (-141366857) v6)) (m (-29303976) (s v7 v5))) (m 60122042 v8)) (m 10865626 v9)) (m 16229704 v10)) (m 100 v11)) (m 21381814 v12)) (m 11623815 v13)) (m 3662997 v14)) z0
def h3:=L v3 (k (-1))
def h4:=L (a (k (-1)) z1) v3
def f7:=L (a (s v15 (m 2 v7)) z1) v3
def wt:=L (k 1024) (m 4 (a (s v3 v4) v6))
def K:=L (k (-1024)) v12
def M:=L (k 1024) (m 4 (a (s v3 v4) v7))
def bv:=L (m (-2) (k 1024)) v13
def lT:=L (s v10 (m 2 v5)) (m 4 (k 514))
def lU:=L (m 4 (a (k 514) z1)) (s v10 (m 2 v5))
def wu:=L (m 4 (a (s v2 v3) v5)) (k (-1024))
def wv:=L (s v3 v4) (m 2 (k 127))
def lV:=L (m 4 (a (s v3 v4) v7)) (m 1024 (k (-2)))
def lW:=L (m 1024 (a (k (-2)) z1)) (m 4 (a (s v3 v4) v7))
def jf:=L (m 2 (a (k 127) z1)) (s v4 v6)
def eh:=L (m 4 (a (s v3 v4) v7)) (k (-1024))
def ww:=L (s v10 (m 2 v5)) (m 4 (k 2))
def d2:=L (k (-1024)) v13
def bU:=L (k 1024) v11
def dp:=L (m (-2) (k 1024)) v14
def fV:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 1024))) v15
def dt:=L (s v11 (k 1024)) v8
def bF:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 336678728 (s v0 v1)) (m 3000 v1)) (m (-539874901) v2)) (m 96724126 v3)) (m 340065584 (s v4 v5))) (m (-141366857) v6)) (m (-29303976) (s v7 v5))) (m 60122042 v8)) (m 5000 v6)) (m 10865626 v9)) (m 16229704 v10)) (m (-230282616) v11)) (m 100 v12)) (m 21381814 v13)) (m 11623815 v14)) (m 3662997 v15)) z0
def fv:=L (a (m 2 v11) v16) (a v7 v4)
def lY:=L (a (k 1024) v6) v4
def lZ:=L (m (-15) (k 1024)) v15
def jg:=L (k (-1024)) v14
def q0:=L (m (-10) (k 1024)) v15
def wx:=L v17 (k 1024)
def q1:=L v16 (k 1024)
def jh:=L (m (-2) (k 1024)) v15
def f8:=L (m 2 (k 1024)) v13
def wy:=L v17 (m 2 (k 1024))
def q2:=L v16 (m 2 (k 1024))
def q3:=L (k 1024) v14
def q4:=L (m 6 (k 1024)) v15
def wz:=L v17 (m 3 (k 1024))
def q5:=L v16 (m 3 (k 1024))
def du:=E v11 (k 1024)
def gq:=L (m 3 (k 1024)) v14
def gr:=L (m 30 (k 1024)) v15
def fw:=L (m 4 (k 1024)) v13
def q6:=L v10 (k 7)
def wA:=L (a (k 7) z1) v1
def wB:=L (s v1 (m 2 v0)) (m 4 z1)
def wC:=L (m 4 (a z1 z1)) (s v10 (m 2 v5))
def wD:=L (a (m (-6) (k 1024)) (m 5 v17)) v15
def fW:=L (m 2 (k 1024)) v11
def wE:=L (s v17 (k 1024)) v13
def wF:=L (s v17 (m 2 (k 1024))) v14
def f9:=L (a (m (-6) (k 1024)) (m 5 v16)) v15
def q7:=L (s v16 (k 1024)) v13
def fa:=L (s v16 (m 2 (k 1024))) v14
def wG:=L v16 (s (m 4 v11) (k 1024))
def wH:=E v0 (k 1024)
def wJ:=L (m 2 (k 1024)) v0
def eU:=E v11 (m 3 (k 1024))
def wK:=L (k 3) v17
def wL:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def wM:=L (a (k 7) z1) v10
def h5:=L (m 4 (k 1024)) v8
def wN:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 1024))
def jj:=L (k 1024) v6
def wP:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 1024))
def q8:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 1024))
def wQ:=L (m 0 (k 1024)) v15
def jk:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 1024))
def wR:=L (m (-13) (k 1024)) v15
def q9:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 1024))
def wS:=E (m 4 (a (s v3 v4) v5)) (m 5 (k 1024))
def wT:=L v4 (k 716)
def h6:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 1024))
def wU:=L (a (k 716) z1) v4
def jl:=L (m (-3) (k 1024)) v15
def fb:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 1024))
def h7:=L (m (-12) (k 1024)) v15
def ej:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def wV:=L (m (-9) (k 1024)) v15
def qa:=L (m 7 (k 1024)) (m 4 (a (s v3 v4) v7))
def qb:=L (m 8 (k 1024)) (m 4 (a (s v3 v4) v7))
def qc:=E v11 (m 2 (k 1024))
def jm:=L (m (-6) (k 1024)) v15
def qd:=L (m 4 (k 1024)) v11
def bb:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1507417512 (s v0 v1)) (m 1251296145 v1)) (m (-1715467362) v2)) (m 342288099 v3)) (m 1065687217 (s v4 v5))) (m (-718932668) v6)) (m (-45326947) (s v7 v5))) (m 338442508 v8)) (m 28534339 v9)) (m 42612462 v10)) (m 4394152 v11)) (m 57799392 v12)) (m 18802362 v13)) z0
def bd:=L (m (-9) (m 4 (a (s v3 v4) v7))) v13
def ex:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def qe:=L (s v10 (m 2 v5)) (m 4 (k 512))
def fX:=L v7 z0
def wW:=L (m 4 (a (k 512) z1)) (s v1 (m 2 v0))
def wX:=L v1 (k 2049)
def wY:=L (a (k 2049) z1) v10
def fY:=L (a v2 (m 3 v5)) v14
def fZ:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v14) v6) v9
def wZ:=L (m 4 (a (k 512) z1)) (s v10 (m 2 v5))
def qf:=L (a z0 z1) v7
def h8:=L (s (m 2 v7) (m 2 v0)) v14
def gs:=L (s (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bp:=L v14 (a (a (m 2 v4) v0) z1)
def jn:=L v3 (s v14 (m 2 v7))
def fc:=L (a v4 (m 2 v7)) (m 2 v14)
def jp:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def ec:=L v14 z1
def jq:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def gu:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def jr:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def fx:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def h9:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def js:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def eV:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def ek:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def eW:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def el:=L z0 (a (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)) (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def eX:=L z0 (a (m 6 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def fd:=L z0 (a (m 12 (a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jt:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def e3:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eH:=E v14 z1
def dX:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)) (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def x0:=L (m 11 (m 4 (a (s v3 v4) v7))) v13
def ha:=L (a v15 (m 2 v11)) (a v3 (m 2 v7))
def bk:=L (a v2 (m 3 v5)) v15
def g0:=L (s (m 11 (m 4 (a (s v3 v4) v7))) (m 15 (k 1024))) v14
def bV:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1507417512 (s v0 v1)) (m 1251296145 v1)) (m (-1715467362) v2)) (m 342288099 v3)) (m 1065687217 (s v4 v5))) (m (-718932668) v6)) (m (-45326947) (s v7 v5))) (m 338442508 v8)) (m 300850424 v6)) (m 28534339 v9)) (m 42612462 v10)) (m (-795262416) v11)) (m 4394152 v12)) (m 57799392 v13)) (m 18802362 v14)) z0
def qg:=L (m (-15) (k 1024)) v14
def qh:=L (m (-10) (k 1024)) v14
def db:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fe:=L (m 4 (s (s (a v15 (m 2 v11)) v7) v4)) v16
def ff:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def x1:=L v15 (k 1024)
def x2:=L v15 (m 2 (k 1024))
def qj:=L (m 6 (k 1024)) v14
def x3:=L v15 (m 3 (k 1024))
def qk:=L (m 30 (k 1024)) v14
def x4:=L (a (m (-6) (k 1024)) (m 5 v16)) v14
def gv:=L (a (m (-6) (k 1024)) (m 5 v15)) v14
def x5:=L (s v15 (k 1024)) v13
def x6:=L v15 (s (m 4 v11) (k 1024))
def hb:=L (m 4 v11) v15
def bw:=E v7 (s (a (m 2 v11) v15) v4)
def ed:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def x7:=L (m 0 (k 1024)) v14
def ql:=L (m (-13) (k 1024)) v14
def x8:=L (s v4 v6) (m 2 (k 460))
def x9:=L (m 2 (a (k 460) z1)) (s v4 v6)
def xa:=L (m (-3) (k 1024)) v14
def dq:=G (m 2 (s (m 3 v4) (m 2 v11))) (a (m 3 (s v15 v0)) v6)
def hc:=L (m (-12) (k 1024)) v14
def qm:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v15)
def hd:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v15))) (m 2 v9)
def ju:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def jv:=L (s (a (a (s (m 2 v4) v7) z1) v6) v15) z0
def jw:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def xb:=L (m (-9) (k 1024)) v14
def jx:=L (m (-6) (k 1024)) v14
def qn:=E (a (s v3 v4) v14) z0
def eY:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v14)
def d8:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def b8:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1630545684 (s v0 v1)) (m 1210231624 v1)) (m (-1676618815) v2)) (m 492780433 v3)) (m 883226749 (s v4 v5))) (m (-1375991182) v6)) (m 405588424 v7)) (m 27953100 v8)) (m 82737355 v9)) (m 202265692 v10)) (m 54364509 v11)) (m 31596451 v12)) (m 33710932 v13)) z0
def dv:=L (k 128) v10
def he:=L (m (-6) (k 128)) v13
def dw:=E (m 4 (a (s v3 v4) v15)) (k 128)
def b9:=L (k (-128)) v11
def bs:=L (m (-2) (k 128)) v12
def be:=L (m (-4) (k 128)) v13
def b1:=L (m 2 v5) v9
def xc:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def xd:=L v3 (s v14 (m 2 v15))
def bq:=L v9 z0
def xe:=L (a (s v1 (m 2 v2)) z1) v0
def xg:=L v0 (s v1 (m 2 v2))
def dc:=E (m 4 (a (s v3 v4) v14)) (k 128)
def fy:=L (a v4 (m 2 v14)) (m 2 v15)
def xh:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def dE:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def jy:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def gx:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v15))))
def g1:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def gy:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (a (s (a (a (s (n v14) (m 12 v15)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def hf:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14))) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v15)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jz:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def fh:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def fj:=L v14 (a v4 v0)
def jA:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v14))))
def jB:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def jC:=L z0 (a (m 6 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (a (s (a (a (s (n v15) (m 12 v14)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def jD:=L z0 (a (m 12 (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15))) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v14)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def jE:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v14)) (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v15))))
def xj:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v8)
def xk:=E (m 4 (a (s v3 v4) v6)) (k 128)
def fz:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def xl:=L z0 (a (a (a (a (s (s (m 2 v8) (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v14))))
def fk:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)) (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def hg:=L v15 (a v4 v0)
def hh:=L (a (a (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)) v15) v6) v8
def qp:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def qq:=L (s (m 2 v14) (m 2 v0)) v15
def qr:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def xm:=L (m 2 (k 128)) (m 4 (a (s v3 v4) v14))
def xn:=E (m 4 (a (s v2 v3) v5)) (k (-128))
def xq:=L (s v3 v4) (m 2 (k 15))
def ey:=E (m 4 (a (s v3 v4) v14)) (k (-128))
def d9:=L (k (-128)) v12
def jF:=L z0 (a (a v3 v14) v0)
def gz:=L (m 2 (a (k 15) z1)) (s v4 v6)
def xr:=L v14 z0
def qs:=L (a z0 z1) v14
def qt:=L (s v15 v16) (m 2 z0)
def qu:=L v15 (a z1 (s v15 v16))
def xs:=L v3 (s v15 (m 2 v14))
def hj:=L (a (s v15 (m 2 v14)) z1) v3
def xt:=L (m 4 (a z0 z1)) (s v9 (m 2 v5))
def xu:=L v9 (k 10)
def xv:=L (a (k 10) z1) v9
def xw:=L (k 4) (s (m 2 v3) v14)
def xx:=L v2 (a v3 v14)
def xy:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v14)))) v13
def xz:=L (m 4 (a (s v3 v4) v14)) (m (-2) (k 128))
def xA:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v15)))) v14
def dx:=L (m (-2) (k 128)) v13
def qv:=L (s (m 2 v10) v0) v4
def eZ:=L (s v10 (k 128)) v7
def bR:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1630545684 (s v0 v1)) (m 1210231624 v1)) (m (-1676618815) v2)) (m 492780433 v3)) (m 883226749 (s v4 v5))) (m (-1375991182) v6)) (m 405588424 v7)) (m 1075365550 v6)) (m 27953100 v8)) (m 82737355 v9)) (m (-817905366) v10)) (m 202265692 v11)) (m 54364509 v12)) (m 31596451 v13)) (m 33710932 v14)) z0
def xB:=L (a (m (-6) (k 128)) (m 0 (m 4 (a (s v3 v4) v16)))) v14
def qw:=L (a (m 2 v10) v15) (a v16 v4)
def g2:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v16)
def xC:=L (m 4 (a (s v3 v4) v16)) z0
def dY:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v15)
def xD:=L z0 (m 4 (a (s v3 v4) v15))
def e4:=L (m (-6) (k 128)) v14
def xE:=L (m 4 (a (s v3 v4) v16)) (k 128)
def qx:=E (m 4 (a (s v3 v4) v15)) (m 2 (k 128))
def qy:=L (a (k 128) v6) v4
def qz:=L v10 v4
def hk:=L (a (a (s (s (s (m 8 v3) (m 4 v15)) (k 34)) (m 31 v0)) v16) v6) v8
def xF:=L (m 3 (k 128)) (m 4 (a (s v3 v4) v15))
def xG:=L v15 v4
def jG:=E v3 (s v4 v16)
def jH:=L (k (-128)) v13
def g4:=L (m (-2) (k 128)) v14
def hl:=L (m 4 (s (s (a v15 (m 2 v10)) v16) v4)) v17
def xH:=L v17 (k 128)
def fm:=E v3 (s v4 v15)
def hm:=L (s (m 4 v10) (m 2 (a v4 v0))) v16
def xJ:=L v16 (k 128)
def jJ:=L (m 0 (k 128)) v14
def hn:=L (m 2 (k 128)) v12
def xK:=L v17 (m 2 (k 128))
def xL:=L v16 (m 2 (k 128))
def qA:=L (k 128) v13
def qB:=L (m 7 (k 128)) v14
def xN:=L v17 (m 3 (k 128))
def xP:=L v16 (m 3 (k 128))
def ez:=E v10 (k 128)
def xQ:=L (m 15 (k 128)) v14
def xR:=L (m 3 (k 128)) v13
def xS:=L (m 4 (k 128)) v12
def xT:=L (a (m (-4) (k 128)) (m 2 v17)) v14
def jK:=L (m 2 (k 128)) v10
def xU:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def xW:=L (s v17 (k 128)) v12
def xX:=L (s v17 (m 2 (k 128))) v13
def hp:=L (a (m (-4) (k 128)) (m 2 v16)) v14
def xY:=L (s v16 (k 128)) v12
def hq:=L (s v16 (m 2 (k 128))) v13
def xZ:=L v16 (s (m 4 v10) (k 128))
def y0:=E v0 (k 128)
def y1:=L (m 2 (k 128)) v0
def qC:=E v7 v10
def jL:=L (m 4 v10) v12
def jM:=L (m 4 v10) v16
def qD:=E v10 (m 3 (k 128))
def qE:=L (m 2 v10) (m 3 v7)
def qF:=L (m 4 (k 128)) v7
def y2:=E (m 4 (a (s v3 v4) v7)) (m 0 (k 128))
def qG:=E v7 (s (a (m 2 v5) v6) v4)
def qH:=L (k 128) v5
def y3:=E (m 4 (a (s v3 v4) v7)) (m 1 (k 128))
def eA:=E v15 (s (a (m 2 v10) v16) v4)
def y4:=L (a v4 z1) v15
def hr:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v15) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def y5:=E (m 4 (a (s v3 v4) v15)) (m 3 (k 128))
def y6:=E (m 4 (a (s v3 v4) v15)) (m 4 (k 128))
def y7:=L (m 3 (k 128)) v14
def y8:=E (m 4 (a (s v3 v4) v16)) (m 5 (k 128))
def fp:=E v16 (s (a (m 2 v10) v15) v4)
def hs:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def y9:=L v4 (k 89)
def ya:=L (a (k 89) z1) v4
def qJ:=E (m 4 (a (s v3 v4) v15)) (m 5 (k 128))
def yb:=L (k 2) v9
def jN:=E (m 4 (a (s v3 v4) v15)) (m 6 (k 128))
def jP:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v16 v0)) v6)
def yc:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 4 v9)) (m 10 v5)) (m 48 v0)) (k 28)) v8
def ht:=L v15 (s (a (m 2 v4) v0) (m 4 v2))
def yd:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def qK:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)) (m 20 (s (a (a (s (m 2 v4) v15) z1) v6) v16))) (m 2 v8)
def ye:=L v8 (k 373)
def hu:=E (m 4 (a (s v3 v4) v16)) (m 6 (k 128))
def fA:=G (m 2 (s (m 3 v4) (m 2 v10))) (a (m 3 (s v15 v0)) v6)
def qL:=L (a (k 373) z1) v8
def yf:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (a (s (m 2 v4) v16) z1) v6) v15))) (m 2 v8)
def hv:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def yg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v8)
def hw:=E v1 z1
def jQ:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def e5:=L v3 z1
def jR:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def yh:=L (s (a (a (s (m 2 v4) v16) z1) v6) v15) z0
def yj:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v8
def yk:=L (m 7 (k 128)) (m 4 (a (s v3 v4) v15))
def yl:=L (m 8 (k 128)) (m 4 (a (s v3 v4) v15))
def ym:=E v10 (m 2 (k 128))
def jS:=L (m (-4) (k 128)) v14
def yn:=L (m 4 (k 128)) v10
def ba:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1314582838 (s v0 v1)) (m 795421664 v1)) (m (-1286980293) v2)) (m 380685263 v3)) (m 673396329 (s v4 v5))) (m (-1054065592) v6)) (m 2832986 (s v7 v5))) (m 335320407 v8)) (m 22096229 v9)) (m 63208986 v10)) (m 165340445 v11)) (m 39842895 v12)) (m 18277291 v13)) (m 27556724 v14)) z0
def dJ:=L (k 64) v11
def hx:=L (m (-6) (k 64)) v14
def bG:=E (m 4 (a (s v3 v4) v7)) (k 64)
def e6:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def bc:=L (k (-64)) v12
def bx:=L (m (-2) (k 64)) v13
def bl:=L (m (-4) (k 64)) v14
def g5:=E v15 z1
def jT:=L (s (m 5 (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def yp:=L (m 2 (k 64)) (m 4 (a (s v3 v4) v7))
def yq:=E (m 4 (a (s v2 v3) v5)) (k (-64))
def yr:=L (s v3 v4) (m 2 (k 7))
def e7:=E (m 4 (a (s v3 v4) v7)) (k (-64))
def df:=L (k (-64)) v13
def gB:=L (m 2 (a (k 7) z1)) (s v4 v6)
def ys:=L v4 (k 16)
def yt:=L (a (k 16) z1) v4
def yu:=L (a (k 10) z1) v10
def yv:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v14
def yw:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 64))
def qM:=L (a (m (-6) (k 64)) (m 0 (m 4 (a (s v3 v4) v7)))) v15
def dK:=L (m (-2) (k 64)) v14
def f0:=L (s v11 (k 64)) v8
def d1:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1314582838 (s v0 v1)) (m 795421664 v1)) (m (-1286980293) v2)) (m 380685263 v3)) (m 673396329 (s v4 v5))) (m (-1054065592) v6)) (m 2832986 (s v7 v5))) (m 335320407 v8)) (m 768694958 v6)) (m 22096229 v9)) (m 63208986 v10)) (m (-627548314) v11)) (m 165340445 v12)) (m 39842895 v13)) (m 18277291 v14)) (m 27556724 v15)) z0
def jU:=L (m 4 (a (s v3 v4) v7)) z0
def eC:=L (m (-6) (k 64)) v15
def yx:=L (m 4 (a (s v3 v4) v7)) (k 64)
def qN:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 64))
def qP:=L (a (k 64) v6) v4
def yy:=L (m 3 (k 64)) (m 4 (a (s v3 v4) v7))
def gC:=L v7 v4
def jV:=L (k (-64)) v14
def jW:=L (m (-2) (k 64)) v15
def yz:=L v17 (k 64)
def yA:=L v16 (k 64)
def jX:=L (m 0 (k 64)) v15
def hy:=L (m 2 (k 64)) v13
def yB:=L v17 (m 2 (k 64))
def yC:=L v16 (m 2 (k 64))
def qQ:=L (k 64) v14
def qR:=L (m 7 (k 64)) v15
def yD:=L v17 (m 3 (k 64))
def yE:=L v16 (m 3 (k 64))
def fq:=E v11 (k 64)
def qS:=L (m 15 (k 64)) v15
def qT:=L (m 3 (k 64)) v14
def qU:=L (m 4 (k 64)) v13
def yF:=L (a (m (-4) (k 64)) (m 2 v17)) v15
def jY:=L (m 2 (k 64)) v11
def yG:=L (s v17 (k 64)) v13
def yH:=L (s v17 (m 2 (k 64))) v14
def gD:=L (a (m (-4) (k 64)) (m 2 v16)) v15
def yJ:=L (s v16 (k 64)) v13
def gE:=L (s v16 (m 2 (k 64))) v14
def yK:=L v16 (s (m 4 v11) (k 64))
def yL:=E v0 (k 64)
def yM:=L (m 2 (k 64)) v0
def jZ:=E v11 (m 3 (k 64))
def qV:=L (m 4 (k 64)) v8
def yN:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def g7:=L (k 64) v6
def yP:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def yQ:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 64))
def yR:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 64))
def yS:=L (m 3 (k 64)) v15
def yT:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 64))
def hz:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 64))
def l0:=G (m 2 (s (m 3 v2) (m 2 v4))) (a (m 3 (s v5 v0)) v3)
def dy:=L (a v0 v1) z1
def qW:=L (k 64) v4
def yU:=L (s v2 v3) (m 2 (k 20))
def hA:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def yV:=L (m 2 (a (k 20) z1)) (s v4 v6)
def yW:=L (m 7 (k 64)) (m 4 (a (s v3 v4) v7))
def yX:=L (m 8 (k 64)) (m 4 (a (s v3 v4) v7))
def yY:=E v11 (m 2 (k 64))
def l1:=L (m (-4) (k 64)) v15
def qX:=L (m 4 (k 64)) v11
def qY:=L (a v2 (m 3 v5)) v8
def gF:=L (s (m 2 v7) (m 2 v0)) v8
def bM:=L v8 (a z1 (s v8 v9))
def dz:=T (a (a (a (a (a (a (a (a (a (a (m 466400316 (s v0 v1)) (m 20939660 v1)) (m (-568547085) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)) (m 10209092 v12)) (m 10122906 v10)) z0
def dT:=L z0 (s v8 v9)
def qZ:=L v4 z0
def r0:=L (a z0 z1) v0
def r1:=L (s v0 v1) (m 2 z0)
def r2:=L (m 2 (a z0 z1)) (s v4 v6)
def hB:=L (a z0 z1) v6
def hC:=L v3 (s v8 (m 2 v7))
def yZ:=L (a z0 z1) v4
def B0:=L (s v8 v9) (m 2 z0)
def g8:=L (a (s v8 (m 2 v7)) z1) v3
def r3:=L (a v4 (m 2 v7)) (m 2 v8)
def r4:=L v3 z0
def fr:=L (a z0 z1) v3
def l2:=L (s v8 v9) (m 2 z1)
def fB:=L (m 2 (a z1 z1)) (s v8 v9)
def r5:=L (s v8 v9) v8
def B1:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 42 v0)) (k 16)) (m 15 v8)) (m 10 (a (s (s (m 7 v8) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v12)
def r6:=L (s (s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 42 v0)) (k 16)) (m 15 v8)) (m 20 (a (s (s (m 3 v8) (m 5 v7)) (m 2 v4)) z1))) (m 2 v12)
def B2:=L v8 (k 2)
def B3:=L (a (k 2) z1) v8
def dU:=L (a (a (s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)) v8) v6) v12
def B4:=L (k 64) (m 2 (a (s v3 v4) v7))
def B5:=L (m 2 (a (s v3 v4) v7)) (k (-64))
def eD:=L (k 64) v13
def bz:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 466400316 (s v0 v1)) (m 20939660 v1)) (m (-568547085) v2)) (m 192647041 v3)) (m 260892369 (s v4 v5))) (m (-437385501) v6)) (m (-273752075) (s v7 v5))) (m 2399376 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 93980740 v11)) (m 923095711 v6)) (m 10209092 v12)) (m 10122906 v10)) (m 6000 v13)) z0
def B6:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v4)
def B7:=L (a v1 (m 3 v3)) v5
def B8:=L (k 2) v6
def l3:=L (k 64) v7
def B9:=L (s v2 v4) (m 2 (k 21))
def Ba:=L (s v6 (m 2 v3)) (m 4 z0)
def fC:=L v4 z1
def l4:=E v6 (s (a (m 2 v8) v7) v4)
def l5:=L (k 64) v8
def r7:=L (m 2 (a (s v3 v4) v6)) (m 64 (k 2))
def Bb:=L (s v4 v5) (m 2 (k 21))
def r8:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def r9:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def f1:=L (m 64 (a (k 2) z1)) (m 2 (a (s v2 v3) v5))
def Bc:=L (s v3 v4) (m 2 (k 21))
def ra:=L v2 (k 42)
def rb:=E v2 (s (a (m 2 v4) v3) v0)
def Bd:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def rc:=L z0 v3
def rd:=L (s v0 v1) (m 2 (k 21))
def Be:=L z0 (s (a (s (m 2 v1) v3) v2) v4)
def Bf:=L (m 64 (a (k 2) z1)) (m 2 (a (s v0 v1) v3))
def re:=L (s v1 v2) (m 2 (k 21))
def Bg:=L v0 (k 42)
def Bh:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def Bj:=L (s (a (a (s (m 2 v4) v6) z1) v5) v7) (s (a (m 3 v5) v2) (m 2 v0))
def rf:=L v3 (k 42)
def Bk:=L v6 (k 85)
def Bl:=L (a (k 85) z1) v5
def Bm:=L (k 2) (s (a (m 3 v4) v2) (m 2 v0))
def fD:=E v4 (s (a (m 2 v6) v5) v2)
def Bn:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def gG:=L (a v0 v1) v3
def Bp:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def fE:=L (s v2 v3) (m 2 (k 21))
def g9:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def hD:=L (k 64) v5
def Bq:=E v3 (s (a (m 2 v5) v4) v1)
def rg:=L (a (k 42) z1) v0
def Br:=L (m 2 (a (s v0 v1) v3)) (m 64 (k 2))
def d6:=E v13 (k 64)
def bH:=E v7 (s (a (m 2 v13) v8) v4)
def eN:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def fF:=L (a (k 42) z1) v4
def dL:=L (m 64 (a (k 2) z1)) (m 2 (a (s v3 v4) v7))
def ep:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v12
def Bs:=L (s v10 (m 2 v5)) (m 4 z1)
def fs:=L (s v4 v6) (m 2 (k 21))
def gJ:=E v10 (k 64)
def gK:=E v6 (s (a (m 2 v10) v7) v3)
def Bt:=G (m 2 (s (m 3 v3) (m 2 v10))) (a (m 3 (s v7 v0)) v5)
def Bu:=L (a (k 42) z1) v3
def gL:=L (a v0 v1) v5
def gM:=L (m 64 (a (k 2) z1)) (m 2 (a (s v2 v3) v6))
def ga:=L (s (a (a (s (m 5 (a (a (s (m 8 v2) (m 4 v6)) v7) v5)) (m 4 v8)) (m 10 v4)) (m 48 v0)) (k 28)) v9
def Bv:=L (s v3 v5) (m 2 (k 21))
def Bw:=L v8 (k 99)
def Bx:=L v9 (k 15)
def l7:=E v5 (s (a (m 2 v7) v6) v3)
def hE:=E v7 (k 64)
def fG:=L (a v0 v1) v4
def l8:=L v2 (k 52)
def f2:=L (a (k 52) z1) v3
def By:=L v10 (k 99)
def Bz:=L (s v10 (m 2 v5)) (m 4 (k 25))
def BA:=L (m 4 (a (k 25) z1)) (s v10 (m 2 v5))
def BB:=L (a v0 (m 3 v1)) v2
def rh:=L (k 2) v3
def BD:=L (s v3 (m 2 v1)) (m 4 z0)
def BE:=L (m 4 (a z0 z1)) (s v1 (m 2 v0))
def BF:=L v1 (k 3)
def BG:=L v10 (k 3)
def hF:=L v8 z1
def rj:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v8))) (m 2 v12)
def BH:=L (a (k 42) z1) v2
def BJ:=L (m 2 (a (s v2 v3) v5)) (m 64 (k 2))
def BK:=L (s (a (a (s (m 2 v3) v5) z1) v4) v6) (s (a (m 3 v4) v1) (m 2 v0))
def BL:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v12)
def BM:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def BN:=E v4 (k 64)
def BP:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def BQ:=L (k 2) v5
def BR:=L (s (a (m 3 v3) v1) (m 2 v0)) (s (a (a (s (m 2 v2) v4) z1) v3) v5)
def BS:=E v5 (m 2 (k 64))
def BT:=E v5 (m 3 (k 64))
def BU:=L (m 4 (k 64)) v5
def BV:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def fH:=L (m 2 (a (s v3 v4) v7)) (m 64 (k 2))
def l9:=L (s v4 v6) (m 2 (k 25))
def gN:=L (m 2 (a (k 25) z1)) (s v4 v6)
def rk:=L v3 (k 38)
def rl:=L (a (k 38) z1) v3
def BW:=L v0 (a z1 (s v0 v1))
def BX:=L (k 2) v7
def BY:=L (m 2 (a (k 25) z1)) (s v4 v5)
def BZ:=L v4 (k 52)
def D0:=L (a (k 52) z1) v4
def D1:=L (s v4 v6) (m 2 (k 26))
def D2:=L (m 2 (a (k 26) z1)) (s v4 v6)
def D3:=L (s (a (a (s (m 2 v4) v7) z1) v6) v8) (s (a (m 3 v6) v2) (m 2 v0))
def hJ:=E v5 (s (a (m 2 v8) v6) v3)
def hK:=E v8 (k 64)
def D4:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def hL:=L (m 2 (a (k 21) z1)) (s v3 v4)
def D5:=L (s v6 v7) (m 2 z1)
def rm:=L v2 (k 53)
def D6:=L v6 (a z1 (s v6 v7))
def hM:=L (a (k 53) z1) v3
def D8:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def D9:=L (m 2 (a z1 z1)) (s v4 v5)
def hN:=L (m 2 (a (k 21) z1)) (s v2 v3)
def Da:=L (s v4 v5) v4
def rn:=L v2 (k 44)
def gP:=L (a (k 44) z1) v4
def er:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def Db:=L (s v10 (m 2 v5)) (m 4 (k 22))
def gb:=L (s v4 v6) (m 2 (k 22))
def rp:=L (a (a (s (s (s (m 8 v2) (m 4 v5)) (k 34)) (m 31 v0)) v6) v4) v7
def Dd:=L v6 (k 4)
def De:=L v7 (k 23)
def la:=L (a (a (s (s (s (m 8 v2) (m 4 v6)) (k 34)) (m 31 v0)) v7) v5) v9
def Df:=L (m 2 (a (k 21) z1)) (s v3 v5)
def hP:=L (m 5 v6) (a (a (s (a (m 4 v10) (m 4 v3)) (m 2 v5)) (m 5 v0)) (k 2))
def Dg:=L v8 (k 96)
def rq:=L v9 (k 13)
def lb:=L (a (k 4) z1) v7
def Dh:=L (a (k 96) z1) v8
def rr:=L (s v8 (m 2 v4)) (m 4 (k 24))
def rs:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def Dj:=L v7 (k 10)
def fJ:=E v6 (k 64)
def lc:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def ld:=L (a (k 4) z1) v8
def lf:=L (m 4 (a (k 24) z1)) (s v10 (m 2 v5))
def Dk:=L v12 (k 13)
def lg:=L v7 (k 88)
def Dl:=E v5 (k 64)
def Dm:=L (a (k 88) z1) v4
def Dn:=L (m 5 v4) (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def Dp:=L (s v2 v3) (m 2 (k 22))
def rt:=L (s v3 v5) (m 2 (k 22))
def Dq:=L (s v8 (m 2 v4)) (m 4 (k 23))
def ru:=L v9 (k 23)
def Dr:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def Ds:=L v1 (k 95)
def Dt:=L (a (k 4) z1) v4
def Du:=E v5 (s (a (m 2 v9) v6) v2)
def Dv:=E v9 (k 64)
def Dw:=L (a (a (s (s (s (m 8 v1) (m 4 v5)) (k 34)) (m 31 v0)) v6) v4) v8
def Dx:=L (a (k 44) z1) v2
def Dy:=L (a (k 52) z1) v1
def Dz:=L (m 5 v5) (a (a (s (a (m 4 v9) (m 4 v2)) (m 2 v4)) (m 5 v0)) (k 2))
def DA:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v5)) v6) v4)) (m 4 v7)) (m 10 v3)) (m 48 v0)) (k 28)) v8
def DB:=L (s v2 v4) (m 2 (k 22))
def DC:=L (s v7 (m 2 v3)) (m 4 (k 24))
def DD:=L v8 (k 17)
def DE:=L (a (k 17) z1) v12
def DF:=L (a (k 95) z1) v10
def rv:=L (s v13 (k 64)) v11
def rw:=L (a (k 44) z1) v3
def DG:=L (a (k 52) z1) v2
def DH:=L v6 (k 88)
def DJ:=L (a (k 13) z1) v12
def DK:=L (a (k 15) z1) v12
def DL:=L (a (k 95) z1) v0
def DM:=L (s v10 (m 2 v5)) (m 4 (k 23))
def DN:=L (a (k 23) z1) v12
def DP:=L (m 4 (a (k 23) z1)) (s v10 (m 2 v5))
def DQ:=L (m 4 (a (k 22) z1)) (s v1 (m 2 v0))
def rx:=L (m 2 (a (k 22) z1)) (s v4 v6)
def ry:=L v12 (k 47)
def DR:=L v8 (k 6)
def DS:=L (a (k 6) z1) v7
def DT:=L v8 (k 83)
def DU:=L v9 (k 47)
def DV:=L (m 2 (a (k 22) z1)) (s v3 v4)
def DW:=L v12 (k 45)
def DX:=L (a (k 83) z1) v10
def DY:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def rz:=L (m 2 (a (k 21) z1)) (s v4 v6)
def rA:=L (s (a (m 3 v6) v2) (m 2 v0)) (s (a (a (s (m 2 v4) v7) z1) v6) v8)
def hR:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def DZ:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v4) v7) z1) v6) v8))) (m 2 v12)
def gc:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 15 v6)) (m 42 v0)) (k 21)) (m 15 v8)) (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v12)
def F0:=L v3 (k 54)
def rB:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def rC:=L (a (k 54) z1) v3
def F1:=L (s v4 v6) (m 2 (k 24))
def F2:=L (m 2 (a (k 24) z1)) (s v4 v6)
def F3:=L (s v8 v9) (m 2 (k 6))
def lh:=E v4 (s (a (m 2 v7) v5) v2)
def F4:=L (m 2 (a (k 6) z1)) (s v5 v6)
def lj:=L (m 5 v4) (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def F5:=L (s v5 v6) v5
def F6:=L v2 (k 50)
def F7:=L (a (k 50) z1) v4
def F8:=L (m 2 (a (k 6) z1)) (s v8 v9)
def F9:=L v8 (k 14)
def Fa:=L (a (k 14) z1) v6
def Fb:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def Fc:=L v2 (k 54)
def Fd:=L (a (k 54) z1) v2
def Fe:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 15 v4)) (m 42 v0)) (k 21)) (m 15 v6)) (m 20 (s (a (m 3 v4) v1) (m 2 v0)))) (m 2 v7)
def Ff:=L (s v3 v4) (m 2 (k 25))
def Fg:=L v7 (k 74)
def Fh:=L (a (k 14) z1) v8
def Fj:=L (a (k 74) z1) v12
def Fk:=L (s v8 v9) (m 2 (k 8))
def Fl:=L (m 2 (a (k 8) z1)) (s v8 v9)
def Fm:=L v7 (k 93)
def Fn:=L (a (k 93) z1) v4
def rD:=L (m 5 v4) (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2))
def Fp:=L v5 (k 18)
def rE:=L (a (a (s (s (s (m 8 v1) (m 4 v4)) (k 34)) (m 31 v0)) v5) v3) v6
def lk:=L (a (k 18) z1) v5
def ll:=L (m 64 (a (k 2) z1)) (m 2 (a (s v1 v2) v4))
def Fq:=L v6 (k 52)
def Fr:=L v6 (k 54)
def Fs:=L v1 (k 55)
def Ft:=L (a (k 18) z1) v8
def Fu:=L (a (k 55) z1) v3
def Fv:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v12
def Fw:=E v11 v13
def Fx:=E v13 (m 2 (k 64))
def Fy:=E v13 (m 3 (k 64))
def Fz:=L (m 2 v13) (m 3 v11)
def bT:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1911556461 (s v0 v1)) (m 1807671952 v1)) (m (-1698183330) v2)) (m 461997758 v3)) (m 940991410 (s v4 v5))) (m 1402973168 v6)) (m (-414035670) (s v7 v5))) (m 156487125 v8)) (m 25524905 v9)) (m 37608918 v10)) (m 100 v11)) (m 29357377 v12)) (m 25780519 v13)) (m 42634210 v14)) z0
def bD:=L (k 32) v11
def gd:=L (m 0 (k 32)) v14
def b6:=E (m 4 (a (s v3 v4) v7)) (k 32)
def bZ:=L (k (-32)) v12
def b7:=L (m (-2) (k 32)) v13
def bS:=L (m (-3) (k 32)) v14
def FA:=E (m 4 (a (s v2 v3) v5)) (k 32)
def FB:=L (a (a (s (m 8 v2) (m 4 v5)) v6) v4) (s (a (k 34) (m 31 v0)) z1)
def FC:=L (a v3 (m 2 v5)) (m 2 v6)
def gS:=L (m (-6) (k 32)) v14
def hS:=L (m 2 (k 32)) (m 4 (a (s v3 v4) v7))
def rF:=E (m 4 (a (s v3 v4) v7)) (k (-32))
def bE:=L (k (-32)) v13
def bX:=L (m (-2) (k 32)) v14
def FD:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v14
def FE:=L (m 4 (a (s v3 v4) v7)) (m (-2) (k 32))
def rG:=L (a (m (-6) (k 32)) (m 1 (m 4 (a (s v3 v4) v7)))) v15
def dA:=L (s v11 (k 32)) v8
def bh:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1911556461 (s v0 v1)) (m 1807671952 v1)) (m (-1698183330) v2)) (m 461997758 v3)) (m 940991410 (s v4 v5))) (m 1402973168 v6)) (m (-414035670) (s v7 v5))) (m 156487125 v8)) (m 5000 v6)) (m 25524905 v9)) (m 37608918 v10)) (m (-450570322) v11)) (m 100 v12)) (m 29357377 v13)) (m 25780519 v14)) (m 42634210 v15)) z0
def dl:=L (m (-6) (k 32)) v15
def rH:=L (m 4 (a (s v3 v4) v7)) (k 32)
def fL:=E (m 4 (a (s v3 v4) v7)) (m 2 (k 32))
def rJ:=L (m 3 (k 32)) (m 4 (a (s v3 v4) v7))
def f3:=L (k (-32)) v14
def rK:=L (m (-4) (k 32)) v15
def FF:=L v17 (k 32)
def rL:=L v16 (k 32)
def rM:=L (m 1 (k 32)) v15
def hT:=L (m 2 (k 32)) v13
def FG:=L v17 (m 2 (k 32))
def rN:=L v16 (m 2 (k 32))
def rP:=L (k 32) v14
def ln:=L (m 6 (k 32)) v15
def FH:=L v17 (m 3 (k 32))
def rQ:=L v16 (m 3 (k 32))
def bt:=E v11 (k 32)
def FJ:=L (m 3 (k 32)) v14
def FK:=L (m 4 (k 32)) v13
def FL:=L (a (m (-2) (k 32)) (m 2 v17)) v15
def gT:=L (m 2 (k 32)) v11
def FM:=L (s v17 (k 32)) v13
def FN:=L (s v17 (m 2 (k 32))) v14
def FP:=L (a (m (-2) (k 32)) (m 2 v16)) v15
def FQ:=L (s v16 (k 32)) v13
def FR:=L (s v16 (m 2 (k 32))) v14
def FS:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 32))
def lp:=L (k 32) v6
def FT:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 32))
def hV:=E (m 4 (a (s v3 v4) v7)) (m 3 (k 32))
def rR:=L (m (-3) (k 32)) v15
def rS:=L (s v4 v6) (m 2 (k 14))
def rT:=L (m 2 (a (k 14) z1)) (s v4 v6)
def eQ:=E (m 4 (a (s v3 v4) v7)) (m 4 (k 32))
def eR:=L (m (-2) (k 32)) v15
def rU:=L v4 (k 25)
def lq:=L (a (k 25) z1) v4
def FV:=L v16 z0
def FW:=L v3 (k 19)
def FX:=L (a z0 z1) v16
def FY:=L (a (k 19) z1) v3
def lr:=E (m 4 (a (s v3 v4) v6)) (m 5 (k 32))
def hW:=L (k 32) v7
def J0:=L (s v4 v5) (m 2 (k 10))
def J1:=L (m 2 (a (k 10) z1)) (s v4 v5)
def J2:=L v4 (k 22)
def f4:=E (m 4 (a (s v3 v4) v7)) (m 5 (k 32))
def ls:=L (a (k 22) z1) v4
def eS:=L (m 0 (k 32)) v15
def hX:=L (s v4 v6) (m 2 (k 11))
def gU:=L (m 2 (a (k 11) z1)) (s v4 v6)
def J3:=L v7 (k 42)
def lu:=L v3 (k 21)
def rV:=L (a (k 21) z1) v3
def J4:=L (a (k 42) z1) v7
def rW:=L (k 3) v8
def J5:=E (m 4 (a (s v0 v1) v2)) (m 5 (k 32))
def J6:=E v2 (s (a (m 2 v3) v4) v1)
def rX:=L (a (k 21) z1) v0
def J7:=L (k 3) v4
def J8:=L (k 32) v3
def J9:=L v1 (k 24)
def Ja:=L (a (k 24) z1) v4
def hY:=E (m 4 (a (s v3 v4) v7)) (m 6 (k 32))
def dg:=L (m 7 (k 32)) (m 4 (a (s v3 v4) v7))
def hZ:=L (s v4 v6) (m 2 (k 10))
def ea:=L (m 2 (a (k 10) z1)) (s v4 v6)
def gV:=L (s v10 (m 2 v5)) (m 4 (k 26))
def j0:=L v3 (k 34)
def gW:=E (m 4 (a (s v3 v4) v7)) (m 7 (k 32))
def gX:=L (a (k 34) z1) v3
def Jb:=L (s v10 (m 2 v5)) (m 4 (k 27))
def Jc:=L (m 4 (a (k 27) z1)) (s v1 (m 2 v0))
def Jd:=L v1 (k 110)
def Je:=L (a (k 110) z1) v1
def Jf:=L (s v1 (m 2 v0)) (m 4 (k 27))
def Jg:=L (m 4 (a (k 27) z1)) (s v10 (m 2 v5))
def Jh:=L (m 4 (a (k 26) z1)) (s v10 (m 2 v5))
def Jj:=L v9 (k 239)
def Jk:=L (a (k 239) z1) v9
def gY:=L (m 8 (k 32)) (m 4 (a (s v3 v4) v7))
def rY:=E v11 (m 2 (k 32))
def gf:=E v11 (m 3 (k 32))
def rZ:=L (m 4 (a (s v3 v4) v7)) (m 15 (k 32))
def t0:=L (m 17 (k 32)) (m 4 (a (s v3 v4) v7))
def t1:=L (m 4 (k 32)) v8
def bJ:=T (a (a (a (a (a (a (a (a (a (a (a (a (m 1897938076 (s v0 v1)) (m 1812213825 v1)) (m (-1702480109) v2)) (m 397649944 v3)) (m 1008875006 (s v4 v5))) (m (-1406508949) v6)) (m (-459617478) (s v7 v5))) (m 143788392 v8)) (m 25589192 v9)) (m 36738154 v10)) (m 100 v11)) (m 37028755 v12)) (m 29727907 v13)) z0
def dH:=L (a (a (s (m 8 v3) (m 4 v7)) v14) v6) (s (a (k 34) (m 31 v0)) z1)
def bN:=L (m (-2) (k 32)) v12
def d0:=L (m (-4) (k 32)) v13
def fM:=L v14 (m 2 v4)
def lw:=L (m (-8) (k 32)) v13
def Jl:=L (m (-12) (k 32)) v13
def Jm:=L (m 3 (m 4 (a (s v3 v4) v7))) v13
def Jn:=L (m 4 (a (s v3 v4) v7)) (k (-32))
def t3:=L (a (m (-12) (k 32)) (m 3 (m 4 (a (s v3 v4) v7)))) v14
def br:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 1897938076 (s v0 v1)) (m 1812213825 v1)) (m (-1702480109) v2)) (m 397649944 v3)) (m 1008875006 (s v4 v5))) (m (-1406508949) v6)) (m (-459617478) (s v7 v5))) (m 143788392 v8)) (m 1272423880 v6)) (m 25589192 v9)) (m 36738154 v10)) (m (-378631432) v11)) (m 100 v12)) (m 37028755 v13)) (m 29727907 v14)) z0
def Jp:=L (a (m 2 v11) v15) (a v7 v4)
def j1:=L (a (k 32) v6) v4
def fN:=L (m (-12) (k 32)) v14
def Jq:=L (s (m 3 (m 4 (a (s v3 v4) v7))) (m 15 (k 32))) v14
def Jr:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def Js:=L (m (-4) (k 32)) v14
def Jt:=L (m 5 (k 32)) (m 4 (a (s v3 v4) v7))
def t4:=L (m (-5) (k 32)) v14
def Ju:=L v15 (k 32)
def t5:=L (m 2 (k 32)) v14
def Jv:=L v15 (m 2 (k 32))
def t6:=L (k 32) v13
def lx:=L (m 9 (k 32)) v14
def Jw:=L v15 (m 3 (k 32))
def t8:=L (m 3 (k 32)) v13
def t9:=L (a (m (-3) (k 32)) (m 3 v16)) v14
def ta:=L (s v16 (m 2 (k 32))) v13
def tb:=L (a (m (-3) (k 32)) (m 3 v15)) v14
def tc:=L (s v15 (m 2 (k 32))) v13
def td:=L (m (-9) (k 32)) v14
def te:=E (m 4 (a (s v3 v4) v5)) (m 3 (k 32))
def tf:=L v4 (k 28)
def tg:=L (a (k 28) z1) v4
def th:=E (m 4 (a (s v3 v4) v6)) (m 3 (k 32))
def tk:=L (s v4 v5) (m 2 (k 14))
def tl:=L (a (k 25) z1) v0
def tm:=L (s v0 v1) (m 2 (k 12))
def ly:=L v1 z1
def lz:=L (m 2 (a (k 12) z1)) (s v4 v6)
def tn:=L v15 z0
def tp:=L (a z0 z1) v15
def e1:=L (m (-8) (k 32)) v14
def tq:=L (s v10 (m 2 v5)) (m 4 (k 30))
def tr:=L (m 4 (a (k 30) z1)) (s v10 (m 2 v5))
def ts:=L (s v10 (m 2 v5)) (m 4 (k 28))
def tt:=L (m 4 (a (k 28) z1)) (s v1 (m 2 v0))
def tu:=L v1 (k 116)
def tv:=L (k 3) v5
def lA:=L (k 32) v4
def tw:=L (m 2 (a (k 10) z1)) (s v2 v3)
def tx:=L v2 (k 22)
def ty:=L (a (k 116) z1) v10
def tz:=E v5 (s (a (m 2 v7) v8) v3)
def tA:=E v7 (k 32)
def tB:=L z0 (s (a (s (m 2 v3) v5) v4) v8)
def tC:=L (m 7 (k 32)) (m 4 (a (s v2 v3) v5))
def tD:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)) (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v8)) (m 20 (s (a (a (s (m 2 v3) v5) z1) v4) v8))) (m 2 v6)
def tE:=L (s v3 v4) (m 2 (k 10))
def tF:=L v6 (k 213)
def tG:=L (a (k 213) z1) v9
def lC:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def tH:=L v2 (k 21)
def tJ:=L (s v0 v1) (m 2 (k 10))
def tK:=E (m 4 (a (s v3 v4) v7)) (m 16 (k 32))
@[reducible] def c0:List FQ.C:=[p [lX,ew] [1,1],p [w2,w3] [1,1],p [y0,y1] [1,1],p [yL,yM] [1,1],p [DL,ew] [1,1]]
@[reducible] def c1:List FQ.C:=[p [FU,FZ,ew] [1,1,2],p [t7,tj,j2] [1,1,2],p [lE,tL,tM] [2,1,1],p [tN,tP,j2] [1,1,2],p [wA,wB,j2] [1,1,2],p [r0,r1,dh] [1,1,1],p [h,BE,BF] [2,1,1],p [lX,r1,BW] [1,1,1],p [h,Dr,Ds] [2,1,1],p [h,DQ,dh] [2,1,1],p [h,Jc,Jd] [2,1,1],p [Je,Jf,ew] [1,1,2],p [tl,tm,ly] [1,1,1],p [lE,tt,tu] [2,1,1],p [rX,tJ,ly] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [xM,xV] [1,1],p [xe,xg] [1,1],p [r0,rB,dh,gk] [2,1,1,3],p [h,rB,dh,B] [2,1,1,3]]
@[reducible] def c3:List FQ.C:=[p [BB,h,rh,BD,gk] [2,2,3,3,2],p [gw,BM,b,B,e5] [2,1,2,1,3]]
@[reducible] def c4:List FQ.C:=[p [rb,Bd,rc,qW,rd,dh] [-1,1,2,2,3,4],p [Be,j,Bf,re,Bg,gk] [2,2,1,2,2,4],p [rb,BN,rg,BP,rd,e5] [1,2,4,1,1,2],p [J5,J6,rX,J7,J8,J9] [1,-4,4,4,8,8]]
@[reducible] def c5:List FQ.C:=[p [hG,hH,y,D7,Dc] [4,4,4,1,4],p [xn,hG,hH,y,xq] [1,4,4,4,4],p [hw,h2,h,jQ,e5,jR] [-3,1,1,1,2,1],p [yq,hG,hH,y,yr] [1,4,4,4,4],p [l0,dy,y,A,qW,yU,e5] [1,3,3,3,4,6,5],p [Bl,ev,y,e,Bm,rf,fC] [2,2,2,5,3,4,9],p [g9,dy,gG,y,j,hD,ra] [1,2,1,3,3,4,6],p [Bq,rg,j,hD,Br,re,gk] [-2,2,2,4,1,4,4],p [g9,dy,y,dj,hD,fE,e5] [1,3,3,3,4,6,5],p [BS,g9,dy,y,j,fE,e5] [-4,1,3,3,3,6,5],p [BT,g9,dy,y,j,fE,e5] [-4,1,3,3,3,6,5],p [g9,dy,y,j,BU,fE,e5] [1,3,3,3,4,6,5],p [Dl,Dm,dy,y,Dn,Dp,e5] [4,5,5,5,1,4,2],p [g9,Dt,gG,y,hD,hN,rn] [1,3,3,3,4,2,8],p [l0,gG,y,tv,lA,tw,tx] [1,3,3,3,4,2,8],p [l0,A,hR,lA,dh,tH,e5] [2,6,3,8,3,12,7]]
@[reducible] def c6:List FQ.C:=[p [fD,Bn,dy,gG,y,g7,Bp,fE] [3,2,4,2,6,2,3,3],p [fD,dy,y,BQ,g7,BR,fE,e5] [-1,2,3,2,2,1,3,1],p [hw,fD,h2,dy,g7,fE,e5,jR] [-5,-1,-1,1,2,3,3,1],p [D8,gG,y,g7,D9,hN,Da,rn] [1,3,3,4,3,2,3,8],p [fD,fJ,h,hR,hN,jQ,dh,bA] [3,6,8,1,9,3,4,6],p [hw,fD,h2,fJ,h,hN,jQ,jR] [-1,2,5,4,5,6,3,1],p [FA,hw,FB,dy,FC,j,rh,b2] [-4,-62,2,62,1,2,17,22]]
@[reducible] def c7:List FQ.C:=[p [j6,eu,q,y,e,A,wm,jc,je] [1,2,43,2,51,1,1,1,4],p [w4,eG,ev,q,f5,y,e,F,lQ] [1,-1,2,6,5,2,14,1,2],p [w5,eG,ev,q,f5,y,e,F,lQ] [1,-1,2,6,5,2,14,1,2],p [j6,eu,q,y,e,A,wt,jc,je] [1,2,43,2,51,1,1,1,4],p [xk,j6,eu,q,y,e,A,jc,je] [-1,1,2,43,2,51,1,1,4],p [y2,qG,w,q,f6,y,e,l,qH] [1,-1,2,6,5,2,14,1,2],p [y3,qG,w,q,f6,y,e,l,qH] [1,-1,2,6,5,2,14,1,2],p [yN,eG,ev,q,f5,y,e,F,g7] [1,-1,2,6,5,2,14,1,2],p [yP,eG,ev,q,f5,y,e,F,g7] [1,-1,2,6,5,2,14,1,2],p [B6,dy,B7,y,B8,l3,B9,Ba,fC] [2,6,6,12,9,8,12,9,10],p [l7,hE,r8,dy,fG,y,f1,l8] [6,4,2,4,2,6,3,6],p [l7,BH,h,l3,BJ,BK,dh,fC,x] [-2,6,8,4,3,4,4,8,2],p [FS,eG,ev,q,f5,y,e,F,lp] [1,-1,2,6,5,2,14,1,2],p [FT,eG,ev,q,f5,y,e,F,lp] [1,-1,2,6,5,2,14,1,2],p [te,eG,ev,q,y,e,F,lp,tf] [1,-6,2,6,2,14,6,12,10]]
@[reducible] def c8:List FQ.C:=[p [l4,eu,q,y,e,F,l5,r7,Bb,bA] [-3,1,3,1,7,3,6,1,5,5],p [l4,Bh,y,e,F,l5,Bj,rf,bA,Bk] [-4,1,2,2,1,8,2,2,3,5],p [l4,eu,h1,y,e,BX,l5,BY,r7,BZ] [-3,1,3,1,7,3,6,3,1,8],p [hJ,hK,D4,fG,y,hL,f1,D5,rm,D6] [4,4,1,3,3,2,2,1,4,1],p [lr,fS,eu,q,y,e,c,hW,J0,bA] [1,-6,2,6,2,14,6,12,10,10],p [lr,fS,eu,h1,y,e,c,hW,J1,J2] [1,-6,2,6,2,14,6,12,6,16],p [lr,fS,eu,h1,y,e,rW,hW,lu,b2] [-1,-4,8,24,8,56,4,8,20,24],p [th,fS,eu,q,y,e,rW,hW,tk,bA] [1,-6,2,6,2,14,6,12,10,10]]
@[reducible] def c9:List FQ.C:=[p [lR,fS,eu,q,y,e,c,lS,wb,bA] [1,-6,2,6,2,14,6,12,10,10],p [lR,fS,eu,h1,y,e,c,lS,wc,wd] [1,-6,2,6,2,14,6,12,6,16],p [wf,wg,h2,wh,wj,wk,gk] [1,-6,-6,2,12,10,10],p [hG,hH,y,wu,wv] [4,4,4,1,4],p [wH,wJ] [1,1],p [wN,eG,ev,q,f5,y,e,F,jj] [1,-1,2,6,5,2,14,1,2],p [wP,eG,ev,q,f5,y,e,F,jj] [1,-1,2,6,5,2,14,1,2],p [wS,eG,ev,q,y,e,F,jj,wT] [1,-6,2,6,2,14,6,12,10],p [h,wW,wX] [2,1,1],p [r8,dy,y,l,r9,f1,Bc,ra,fC] [2,16,16,6,2,5,10,10,4],p [gJ,gK,Bt,Bu,gL,y,j,gM,ga,Bv,Bw,Bx] [140,180,55,19,21,21,30,60,3,49,12,3],p [hJ,hK,rp,dy,fG,y,hL,f1,Dd,De] [12,24,1,10,21,31,20,4,11,1],p [gJ,gK,la,gL,y,j,Df,hP,gM,ga,Dg,rq] [1566,145,15,812,812,260,29,319,580,26,104,41],p [gJ,gK,la,lb,Dh,gL,y,hP,gM,ga,rr,rq] [19488,1624,177,203,330,9947,9947,4060,7308,330,1650,507],p [hJ,hK,rp,dy,fG,y,hL,rs,f1,Dj] [5,54,5,182,28,210,1,11,20,5],p [fJ,dy,fG,y,hL,lc,f1,l8] [8,4,6,10,2,2,5,10],p [gJ,gK,lb,gL,y,j,hP,gM,ga,rt,Dq,ru] [174,-15,35,63,63,8,51,80,4,59,16,4],p [Du,Dv,Dw,Dx,Dy,rc,Dz,DA,DB,DC,DD] [1015,4466,165,812,8120,340,609,170,2233,680,335],p [gw,lb,rw,DG,j,ga,rt,rr,b,DH,ru] [48,5,5,40,2,1,5,4,48,20,1],p [fJ,rw,dy,fG,y,lc,f1,l8] [8,2,6,4,10,2,5,10],p [gJ,gK,la,DS,gL,y,j,hP,gM,ga,DT,DU] [19488,1624,177,203,9947,9947,3300,4060,7308,330,1320,507],p [fJ,dy,fG,y,DV,lc,f1,rm] [8,4,6,10,2,2,5,10],p [lh,hR,l3,F4,lj,F5,dh,F6,e5] [-10,5,12,10,2,10,5,18,11],p [l7,hE,Fa,Fb,r9,f1,dh,Fc,fC] [-2,12,2,10,4,9,10,18,22]]
@[reducible] def c10:List FQ.C:=[p [hJ,hK,Fd,rs,Fe,Ff,ew,dh,fC,Fg] [-10,4,40,6,1,34,32,20,62,2],p [fD,fJ,Fn,hR,rD,dh,e5,Fp] [8,24,18,5,2,5,11,8],p [lh,hE,rE,fr,lk,lj,ll,ew,Fq] [8,96,9,49,1,20,36,379,9],p [lh,hE,rE,fr,lk,lj,ll,ew,Fr] [8,96,9,49,1,20,36,379,9],p [fD,fJ,fr,lk,rD,ll,ew,Fs] [-2,12,8,2,4,9,20,18],p [tz,tA,dy,tB,y,tC,tD,tE,fC,tF] [25,50,42,15,42,10,1,5,20,2]]
@[reducible] def c11:List FQ.C:=[p [d4,z,D,w,qY,d,f,e,dC,gF,jd,b,bM,dz] [1381142428,1749566000,3499060012,1846453460,78006,1127768880,122509104,7561518838,1977108629,28714506,1798048733,3499074412,28792512,12],p [d4,D,w,dT,d,f,e,j,A,l,ee,h3,dz] [-171708581,869981652,445460656,2399376,93980740,10209092,2083277191,432600950,37904270,432596151,14921658,869982852,1],p [d4,z,h4,dT,h,d,f,A,ee,b,qZ,bC,dz] [547504150,568547085,932798232,4798752,41879320,187961480,20418184,1212902710,29843316,890921312,900490414,306223917,2],p [d4,w,q,d,f,e,A,r2,ee,gF,b,da,bM,dz] [115086535,153866788,291592668,93980740,10209092,338512735,37904270,145805834,14921658,2399376,291593868,291579667,2399376,1],p [d4,D,hB,w,t,d,f,e,A,ee,gF,b,bM,dz] [-176525133,437398502,437430503,8060954,437417502,93980740,10209092,775930237,37904270,14921658,2399376,437399702,2399376,1],p [d4,D,w,i,d,f,e,j,A,l,h3,hC,bM,dz] [-176507333,869981652,445460656,14921658,93980740,10209092,2083277191,437399702,8060954,432596151,872382228,2399376,2399376,1],p [d4,z,h4,dT,h,i,d,f,A,b,qZ,bC,dz] [547504150,568547085,932798232,4798752,41879320,29843316,187961480,20418184,1153216078,890921312,900490414,306223917,2],p [d4,D,yZ,t,i,d,f,e,A,B0,b,hC,bM,dz] [-859767153,416445841,923226730,458325161,29843316,187961480,20418184,196001993,16121908,469674319,890921312,474473071,474473071,2],p [d4,w,q,i,d,f,e,A,r2,b,hC,da,bM,dz] [114286743,154666580,288393500,14921658,93980740,10209092,338512735,8060954,146605626,290794076,2399376,290779875,2399376,1],p [d4,D,hB,w,t,i,d,f,e,A,b,hC,bM,dz] [-178924509,434999126,437430503,8060954,439816878,14921658,93980740,10209092,778329613,8060954,437399702,2399376,2399376,1],p [d4,D,w,g8,r3,i,d,f,e,A,b,r4,bM,dz] [963987991,874771002,458325161,879607754,442203253,29843316,187961480,20418184,1570977476,16121908,432596151,446976003,4798752,2],p [d4,D,fr,t,i,d,f,A,gF,l2,b,x,bM,dz] [68683356,184129059,261330397,192209013,14921658,93980740,10209092,8060954,6429853,4030477,445460656,61047429,6429853,1],p [d4,D,fr,w,g8,i,d,f,A,fB,r5,b,x,dz] [3130708428,2106671060,2572197431,1178973490,512328509,179059896,1127768880,122509104,96731448,541121021,512328509,4166554382,3141954952,12],p [d4,D,fr,w,t,i,d,f,A,fB,b,x,dz] [270348598,526667765,771131485,38579118,512328509,44764974,281942220,30627276,24182862,7198128,1297802850,273160229,3],p [d4,D,fr,w,g8,t,i,d,A,B1,l2,b,bM,dz] [4460335772,3821798516,4536836295,189914258,4305617533,1120554736,179059896,1127768880,96731448,61254552,565954115,5155613614,594746627,12],p [d4,D,w,g8,r3,t,i,d,A,r6,b,bM,B2,dz] [7379549701,1910899258,94957129,9570608729,5149381815,560277368,89529948,563884440,48365724,30627276,2577806807,14396256,2857667965,6],p [d4,D,B3,w,g8,i,d,f,e,A,b,r4,bM,dz] [1043569476,1749542004,442203253,916650322,432605749,59686632,375922960,40836368,3141954952,32243816,865192302,451748753,9597504,4],p [d4,D,fr,w,g8,i,d,f,e,A,r6,b,bM,dz] [40385766223,35841522322,24997970796,9545368058,30745481998,1298184246,8176324380,3784498,24559398159,701302998,442203253,29209709014,208745712,87],p [dU,w,q,t,i,d,e,A,l,B4,gF,b,bM,dz] [20418184,56958276,1711942548,956507740,29843316,187961480,2715696962,16121908,102154922,217361501,25216936,833963036,4798752,2],p [D,w,dM,dT,i,d,f,e,A,B5,b,x,dz] [865199500,310932744,285213332,4798752,29843316,187961480,20418184,971836306,16121908,260892369,579988568,9571502,2]]
@[reducible] def c12:List FQ.C:=[p [z,t,d5,h,i,d,f,U,A,c,o,e0,d3,b,bb] [470118635,45326947,203487086,313439464,42612462,4394152,57799392,18802362,816873184,338442508,28534339,342288099,346754549,256121367,1],p [D,b0,K,dM,h,d,c,o,x0,e0,g,eh,b,bK,bb] [8627192016,8366301176,693592704,12244323240,6747041964,52729824,4061310096,342412068,225628344,1796057576,511349544,715149867,3073456404,2855322976,12],p [xv,b9,d9,h,i,F,c,be,gz,b,B,bK,bA,x,b8] [82737355,54364509,31596451,717451191,202265692,405588424,27953100,33710932,883226749,420314060,1676618815,492780433,390446316,492764433,1],p [w,J,dT,i,d,f,e,j,A,l,eD,b,bn,bz] [192647041,698271871,4798752,29843316,187961480,20418184,331765865,166927629,16121908,273148549,12000,698274271,354857109,2],p [d6,bH,eN,fF,q,d,A,dL,ep,Bs,fs,b,B,bM,bz] [4743301232,6473667816,2050999600,4610622376,3087142344,563884440,349934724,1803032163,61254552,155488260,5271533620,2672763936,324140166,14396256,6],p [d6,bH,eN,dU,fF,f2,d,A,ep,fs,b,By,B,bM,bz] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,19545916764,1792566501,134252970035,89537591856,4171012746,114277964085,482274576,201],p [d6,bH,eN,dU,fF,f2,d,A,ep,Bz,fs,b,B,bM,bz] [74213778802,91913341059,27402924329,259460991,114188131289,112500403209,18890128740,11203891272,1792566501,4171012746,134252970035,89537591856,114277964085,482274576,201],p [d6,bH,eN,dU,fF,f2,q,d,e,A,BA,fs,b,bM,bz] [679592758,943765329,301979975,30627276,1704300467,822959331,1792566501,281942220,86925246,113712810,44764974,1789737881,1336381968,7198128,3],p [d6,bH,gw,fF,dT,d,A,dL,ep,fs,b,BG,B,hF,bz] [4315766544,2157889272,1021952152,4955206792,4798752,187961480,220303748,601010721,20418184,1073511340,1912873464,51829420,1137094170,2055798352,2],p [d6,bH,dU,fF,q,dT,d,A,dL,ep,fs,b,B,hF,bz] [3071860464,1535936232,12957355,3866788972,1678893,4798752,187961480,90730198,393693041,7460829,1021681920,890921312,1135415277,1485674732,2],p [d6,bH,fF,q,dT,i,d,A,dL,rj,fs,b,B,hF,bz] [2682311824,1341161912,3219661152,386902544,4798752,29843316,187961480,16121908,396828881,10209092,971420420,890921312,750191626,1239070992,2],p [d6,bH,eN,dT,i,d,A,ej,dL,BL,fs,dh,B,x,bz] [2682287824,4636031256,1647434672,14396256,89529948,563884440,48365724,1102578336,1190486643,30627276,1302249276,2672763936,5126406366,1273379392,6],p [bH,w,J,BV,dT,i,d,f,e,A,c,eD,fH,l9,bz] [-471238557,45103214,894145206,422909049,4798752,29843316,187961480,20418184,1629100088,16121908,48329508,942489114,275365222,500184263,2],p [bH,w,J,qY,d,f,e,l,dC,eD,fH,jd,b,bM,bz] [-855639996,1839877052,3470357504,879633756,939807400,102090920,6024028618,1386744596,1508971984,1711339992,876641847,1359755404,2614729508,23993760,10],p [w,J,dT,d,f,e,A,l,eD,gN,ee,b,rk,bz] [273752075,526564490,2399376,93980740,10209092,1053025705,37904270,220038089,6000,260892369,14921658,171708581,354857109,1],p [d6,bH,rl,w,J,h,d,f,A,gN,fH,ee,b,bM,bz] [23963760,11996880,2047305213,90897829,2479144109,2402046751,469903700,51045460,189521350,50593059,632932833,74608290,2136405451,11996880,5],p [w,J,dT,d,f,e,A,l,eD,gN,g,b,rk,bz] [273752075,526564490,2399376,93980740,10209092,1053025705,37904270,220038089,6000,260892369,14921658,171708581,354857109,1],p [d6,bH,rl,J,dT,h,i,d,f,A,gN,fH,b,hF,bz] [382762324,191393162,1674203302,2274188340,9597504,2357946980,59686632,375922960,40836368,32243816,331347500,451807569,1781842624,191393162,4],p [d6,bH,D0,w,q,i,d,f,e,A,fH,D1,b,bM,bz] [9585504,4798752,1264631672,309333160,576787000,29843316,187961480,20418184,677025470,16121908,116686119,971420420,581588152,4798752,2],p [d6,bH,w,J,i,d,f,e,A,l,D2,fH,b,bM,bz] [9585504,4798752,309333160,576787000,29843316,187961480,20418184,677025470,16121908,687844672,293211252,116686119,581588152,4798752,2],p [bH,dU,w,J,y,i,d,e,A,eD,fH,D3,x,bM,bz] [-956507740,20418184,1038682952,852762576,147761640,29843316,187961480,2888675538,16121908,1913027480,764363175,981724676,1824373324,4798752,2],p [d6,bH,eN,dU,hM,J,h,d,A,l,ep,l2,b,bM,bz] [1950595124,2245650450,635167444,38872065,2362158246,3411282510,1500743499,563884440,272190594,288930694,22382487,174967362,2672763936,189363618,6],p [d6,bH,gP,J,d,A,fB,er,dL,ep,Db,gb,b,bj,bz] [18281589276,1020909200,10019437112,10338462000,1879614800,1166449080,47987520,4059972719,6010107210,204181840,518294200,8516596838,8909213120,258119925,20],p [bH,dU,ld,f2,q,J,d,A,eD,fB,lf,b,Dk,lg,bz] [-8087663439,589486745,8677150184,10687952231,1978456380,15646503255,2913402940,1175032370,16175512878,74380656,462571398,13809280336,273004893,18931924744,31]]
@[reducible] def c13:List FQ.C:=[p [d6,bH,dU,DE,gP,f2,DF,A,er,rv,gb,dh,B,bM,bz] [26033056678,1383132005,975238085,760307555,109658539286,40551901650,2536681860,1370362180,9811134617,15976725800,103168243019,75728311520,96653004450,407893920,170],p [bH,dU,DJ,ld,f2,d,A,eD,fB,lf,gb,b,B,lg,bz] [-23165619609,20939660,295542192,23186559269,6139575551,2913402940,1175032370,46331425218,74380656,462571398,15077956170,13809280336,17624959635,31735692574,31],p [dU,DK,ld,gP,f2,d,A,eD,fB,lf,gb,b,B,lg,bz] [20939660,295542192,20939660,23165619609,6139575551,2913402940,1175032370,186000,74380656,462571398,15077956170,13809280336,17624959635,8570072965,31],p [d6,bH,gP,f2,d,A,fB,er,dL,ep,DM,gb,b,B,bz] [5108657808,510454600,7283906896,5169231000,939807400,583224540,23993760,1021952152,420438105,102090920,259147100,7411461004,4454606560,5685470850,10],p [d6,bH,DN,gP,f2,q,d,A,DP,er,gb,b,B,bM,bz] [1109374556,11996880,51045460,3202304377,963235205,1252065195,469903700,189521350,74608290,271352699,2971256448,2227303280,1590670230,11996880,5],p [d6,bH,dU,J,d,e,A,rx,dL,ep,b,ry,bM,DR,bz] [123481246536,61740683268,3994683629,119835201379,1879614800,108464259679,907301980,105753272100,19397370726,74608290,8909213120,3865110079,47987520,57324970669,20],p [d6,bH,dU,hM,J,d,e,A,er,dL,ep,b,DW,bM,bz] [18307637284,1768158250,757688722,21990346762,32352882674,4511075520,5062622594,2177524752,3692902196,240308411,179059896,21382111488,446712202,115170048,48],p [d6,bH,dU,hM,DX,J,d,e,A,er,ep,b,ry,bM,bz] [74522322714,7187463269,3171492521,92710468851,205978638,135373869659,19078090220,19958811404,8694168502,15037153544,705779484,90428513168,1804826329,487073328,203],p [d6,bH,dU,hM,J,h,d,A,l,rx,er,ep,b,bM,bz] [3324502112,275301260,64786775,3936930410,5685470850,2209626895,939807400,453650990,920183904,110265358,693489898,37304145,4454606560,23993760,10],p [d6,bH,J,DY,h,i,d,A,rz,dL,rA,rj,b,bM,bz] [2896079168,1448051584,2081199591,1041283491,921417005,59686632,375922960,32243816,793664744,793657762,192988749,20418184,1781842624,9597504,4],p [d6,bH,h,i,d,A,ej,rz,dL,rA,DZ,b,B,bM,bz] [1448039584,724025792,113841904,29843316,187961480,16121908,867508344,396832372,396828881,617136120,10209092,890921312,1387466394,4798752,2],p [d6,bH,i,d,A,ej,er,dL,gc,ew,dh,B,F0,bM,bz] [1503346016,-97292168,29843316,187961480,16121908,470675972,424485588,636724891,10209092,268693548,890921312,1811951982,479792020,4798752,2],p [d6,bH,rC,h,i,d,A,ej,er,gc,F1,dh,B,bM,bz] [1211465476,-243230420,1984144405,1238440803,74608290,469903700,40304770,539965039,424489079,25522730,636724891,2227303280,3893155064,11996880,5],p [d6,bH,h,i,d,A,ej,F2,dL,gc,F3,dh,B,bM,bz] [9272026512,4636031256,9584833328,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,2672763936,7447671022,4942304016,6],p [d6,bH,F7,h,i,d,A,F8,dL,gc,l9,dh,B,F9,bz] [3090675504,1545343752,3423842992,912382448,29843316,187961480,16121908,4798752,396828881,10209092,563056740,890921312,1341276010,1647434672,2],p [bH,Fh,rC,Fj,i,d,A,eD,er,l9,ew,dh,B,bM,bz] [-3185508745,3202304377,1348529287,71463644,104451606,657865180,56426678,2289640874,1020354654,5440680778,1836971058,3118224592,3979829595,16795632,7],p [d6,bH,h,i,d,A,ej,gN,dL,gc,Fk,dh,B,bM,bz] [9272026512,4636031256,9584833328,89529948,563884440,48365724,3423842992,8582358756,1190486643,30627276,4927907760,2672763936,7447671022,4942304016,6],p [bH,h,i,d,A,ej,eD,Fl,dL,gc,r5,dh,B,Fm,bz] [-1315442500,1287753608,29843316,187961480,16121908,187685580,2630897000,1218150332,396828881,10209092,1213351580,890921312,1528961590,2860786252,2],p [d6,bH,dU,hB,Ft,Fu,i,d,A,er,ew,dh,B,bM,bz] [2209653102,-46108073,91881828,5614235342,159584285,2468877993,134294922,845826660,72548586,575480812,1528137884,4009145904,5116923765,21594384,9],p [d6,bH,eN,J,i,d,e,A,l,er,dL,Fv,b,bM,bz] [1727969576,1056370532,316493620,2437902144,29843316,187961480,1300807974,16121908,107346752,220303748,601010721,20418184,890921312,4798752,2],p [Fw,Fx,bH,eN,w,J,dT,i,f,e,A,l,b,bj,bz] [-187961480,-62687160,187929480,62643160,192647041,698271871,4798752,29843316,20418184,999476381,16121908,335791709,698274271,166927629,2],p [Fy,bH,eN,w,J,dT,i,f,e,A,l,Fz,b,bj,bz] [-100000,563788440,187929480,577941123,2094815613,14396256,89529948,61254552,2998429143,48365724,1007375127,187961480,2094822813,500782887,6],p [bH,eN,w,J,dT,i,f,e,A,l,qX,rv,b,bj,bz] [187929480,62643160,192647041,698271871,4798752,29843316,20418184,999476381,16121908,335791709,62687160,125274320,698274271,166927629,2],p [d4,t,d5,dM,h,i,d,f,U,e,c,o,b,bK,bJ] [-795267886,1714518843,1098499055,16001,811377750,73476308,200,74057510,59455814,24077468,287576784,51178384,171448502,16001,2]]
@[reducible] def c14:List FQ.C:=[p [D,dM,h,i,d,c,o,bN,e0,Jm,Jn,b,bK,x,bJ] [2172920642,1098515056,2984298392,73476308,200,287576784,51178384,74057510,616019788,59455814,326070061,171448502,1098515056,640097256,2]]
@[reducible] def c15:List FQ.C:=[p [d4,z,w,t,d5,h,i,d,f,U,bL,A,c,o,b,b3] [-362735892,376678052,8000,472288581,544590359,215900765,42030433,100,58353341,23917947,13695086,376686052,234552576,28272478,330085666,1],p [D,b4,dM,h,d,c,o,b5,dr,e0,g,hQ,b,r,x,b3] [1506680208,116706682,1842520822,1185125634,200,469105152,56544956,47835894,27390172,944625162,921260411,214118658,660187332,837199545,1280433776,2],p [w,b4,h,d,c,o,b5,dr,gQ,g,gR,b,r,B,x,b3] [314875054,116706682,1835841302,200,469105152,56544956,47835894,27390172,2157395876,921260411,325230311,345312278,837199545,2136430316,629718108,2],p [bW,dN,b4,h,i,d,F,c,o,lm,b5,dr,fK,b,b2,b3] [1697965266,1393556992,58353341,1232795705,42030433,100,1618046907,234552576,28272478,696786496,23917947,13695086,107059329,330093666,921260411,1],p [D,b4,h,d,c,o,b5,dr,gQ,g,gR,b,r,hU,eP,b3] [3395898532,233413364,8327081352,400,938210304,113089912,95671788,54780344,2178329436,1842520822,116345043,1320374664,1674399090,3395962532,1889250324,4],p [D,b4,dM,d,c,o,b5,dr,ee,hQ,lv,b,B,b2,x,b3] [160777287,58353341,921260411,100,234552576,28272478,23917947,13695086,42030433,107059329,472312581,330093666,1537187979,837199545,1232779705,1],p [w,b4,h,d,c,o,b5,dr,gQ,ee,gR,b,B,b2,x,b3] [314875054,116706682,1835841302,200,469105152,56544956,47835894,27390172,2157395876,84060866,325230311,345312278,2136430316,1674399090,629718108,2],p [D,b4,d,F,c,o,eb,b5,dr,lB,fK,b,B,bK,x,b3] [160777287,58353341,100,921260411,234552576,28272478,556373447,23917947,13695086,42030433,107059329,330093666,1537187979,1393572992,1232779705,1],p [D,b4,dM,d,c,o,b5,dr,lF,hQ,b,B,bK,bA,x,b3] [160777287,58353341,921260411,100,234552576,28272478,23917947,13695086,42030433,107059329,330093666,1537187979,472312581,364886964,1232779705,1],p [b4,h,d,c,o,b5,dr,gQ,lF,gR,b,B,bK,bA,x,b3] [233413364,3041932496,400,938210304,113089912,95671788,54780344,3685041644,168121732,493023095,1320374664,6791861064,1889250324,1459547856,1889186324,4],p [z,w,q,d,f,U,bL,e,l,c,o,dC,jd,b,bK,bg] [340065584,29303976,96721126,100,21381814,11623815,3662997,354193297,198698727,60122042,10865626,219972571,203742867,307371752,38116174,1],p [d4,z,w,q,d,f,U,bL,e,j,c,o,ee,h3,bC,bg] [-307371752,139151100,336675728,673348456,100,21381814,11623815,3662997,1758478667,506070479,60122042,10865626,16229704,883999082,2215757,1],p [d4,z,h4,w,d,f,U,bL,j,A,l,c,o,ee,b,bg] [58604952,539868901,252047204,3000,200,42763628,23247630,7325994,81657315,523133402,257135187,120244084,21731252,32459408,673348456,2],p [d4,z,w,q,i,d,f,U,bL,e,j,c,o,g,h3,bg] [-307371752,141366857,336675728,673348456,2215757,100,21381814,11623815,3662997,1762910181,506070479,60122042,10865626,14013947,883999082,1],p [d4,z,h4,w,i,d,f,U,bL,j,A,l,c,o,b,bg] [58604952,539868901,252047204,3000,32459408,200,42763628,23247630,7325994,81657315,458214586,257135187,120244084,21731252,673348456,2],p [D,K,d,e,l,F,c,o,bv,dr,e0,g,lV,b,r,bg] [436786710,21381814,100,770491229,295419853,310761608,60122042,10865626,11623815,3662997,436789710,155380804,44723429,336675728,139151100,1],p [w,q,K,d,l,c,o,bv,lW,dr,jf,g,b,r,B,bg] [252056204,504094408,128290884,600,1268424710,360732252,65193756,69742890,260815889,21977982,2116625852,932284824,1767998164,834906600,1726930182,6],p [bW,dN,K,h,i,d,F,c,o,lm,bv,dr,eh,b,b2,bg] [539874901,141366857,21381814,3000,16229704,100,529156463,60122042,10865626,218394855,11623815,3662997,44723429,336675728,310761608,1],p [D,K,h,d,c,o,bv,dr,jf,g,eh,b,r,hU,eP,bg] [488904096,85527256,488916096,400,240488168,43462504,46495260,14651988,76563332,621523216,159752883,1346702912,556604400,1670595508,504112408,4],p [D,w,q,K,dM,d,e,c,o,bv,dr,ee,lV,b,b2,bg] [424100571,126028102,886259559,64145442,1058312926,300,194847835,180366126,32596878,34871445,10988991,48689112,134170287,883999082,834906600,3],p [w,q,K,d,l,c,o,bv,lW,dr,jf,ee,b,B,b2,bg] [252056204,504094408,128290884,600,1268424710,360732252,65193756,69742890,260815889,21977982,2116625852,97378224,1767998164,1726930182,1669813200,6],p [D,q,K,d,F,c,o,eb,bv,dr,lB,eh,b,B,bK,bg] [141366857,295419853,21381814,100,310761608,60122042,10865626,158487510,11623815,3662997,16229704,44723429,336675728,103088191,436789710,1],p [z,K,h,d,bL,j,A,l,c,M,bd,ex,qe,b,fX,bb] [3430934724,231197568,10483777668,17576608,570686780,6766460780,3349602776,1125890832,1353770032,806776627,75209448,114137356,286099576,1024485468,8398701544,4],p [z,wY,fY,K,h,d,e,l,c,M,bd,ex,qe,b,fX,bb] [10197395504,9297292338,570686780,231197568,10483777668,17576608,14103608340,7892351612,1353770032,806776627,75209448,114137356,9583391914,1024485468,8398701544,4]]
@[reducible] def c16:List FQ.C:=[p [fZ,z,K,h,d,bL,j,A,l,c,bd,wZ,ex,b,fX,bb] [806776627,27447477792,1849580544,20134867811,140612864,1338387732,28314834176,25183268954,5780020148,10830160256,601675584,938309900,106322221,8195883744,28464334256,32],p [z,qf,t,K,d,l,c,M,bd,ex,h8,lT,b,b2,bn,bb] [854991396,2085076124,2575943328,231197568,17576608,1125890832,1353770032,806776627,75209448,114137356,570686780,286099576,1024485468,1802283880,6766460780,4],p [fZ,z,q,K,d,e,l,c,eb,M,bd,ex,h8,b,bn,bb] [71524894,3512266672,132195590,231197568,17576608,294859486,921123204,1353770032,3369216884,234577475,75209448,42612462,284587204,1024485468,4396332224,4],p [fZ,z,q,t,K,d,j,l,c,bd,lU,ex,h8,b,bn,bb] [1613553254,29711686630,16658932890,16853802509,3699161088,281225728,30237819722,3230573851,21660320512,1203351168,1876619800,212644442,2676775464,16391767488,34721315075,64],p [z,q,fY,t,K,d,j,l,c,M,bd,ex,gs,b,bn,bb] [2914884180,2113184226,1712060340,5465297709,693592704,52729824,2481197700,749801273,4061310096,989832001,225628344,127837386,71524894,3073456404,11147819643,12],p [z,D,K,i,d,j,A,l,c,M,bd,gs,b,bp,jn,bb] [7599413202,5386781940,693592704,511349544,52729824,1220789358,2954503164,4929689906,4061310096,3012488239,225628344,114137356,3073456404,9787561572,11499621912,12],p [z,fc,t,K,i,d,A,l,c,M,bd,jp,b,ec,bn,bb] [3065367980,41766820,936253524,231197568,170449848,17576608,2049294880,1411234222,1353770032,236089847,75209448,57068678,1024485468,654220420,3954793700,4],p [q,t,K,jq,d,e,j,l,c,M,bd,g,b,r,bp,bb] [654220420,4974580864,231197568,57068678,17576608,2600139140,1798693960,4952284092,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,4],p [z,t,K,gu,jr,i,d,j,A,l,c,M,bd,b,bp,bb] [2047541820,1383392904,231197568,24357657,32711021,170449848,17576608,1546746120,13642560,2267264392,1353770032,236089847,75209448,1024485468,1224907200,4],p [q,fc,t,K,fx,d,e,j,l,c,M,bd,g,b,r,bb] [654220420,856030170,3262520524,231197568,57068678,17576608,317392020,2084037350,3240223752,1353770032,236089847,75209448,2040720540,1024485468,1870270692,4],p [z,q,t,K,h9,d,j,l,c,M,bd,g,b,r,bp,bb] [1235972310,1962661260,8075501232,693592704,28534339,52729824,7584230250,6391149326,4061310096,708269541,225628344,4886189310,3073456404,4374839766,1141373560,12],p [z,q,t,K,js,d,j,l,c,M,bd,g,b,r,bp,bb] [189197500,3925322520,18433749584,1387185408,28534339,105459648,17451207620,12782298652,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,1141373560,24],p [t,K,eV,d,e,j,l,c,M,bd,g,ek,b,r,ec,bb] [4807513584,231197568,54980337,17576608,1653550980,3107134800,4691241467,1353770032,236089847,75209448,2040720540,2088341,1024485468,1870270692,612453600,4],p [z,D,K,fx,i,d,j,A,l,c,M,bd,ek,b,bn,bb] [3389167904,83533640,231197568,28534339,170449848,17576608,121586396,2696894728,2166359517,1353770032,236089847,75209448,28534339,1024485468,2691833744,4],p [z,t,K,eW,d,j,l,c,M,bd,g,ek,b,r,ec,bb] [822634620,2608300104,231197568,54980337,17576608,3384106920,2215055867,1353770032,236089847,75209448,1218085920,2088341,1024485468,1047636072,612453600,4],p [z,D,t,K,gu,d,j,l,c,M,bd,g,b,r,bp,bb] [411990770,654220420,2691833744,231197568,57068678,17576608,2528076750,2594374602,1353770032,236089847,75209448,1628729770,1024485468,1458279922,570686780,4],p [z,D,t,K,fx,d,j,l,c,M,bd,g,ek,b,r,bb] [697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2166359517,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4],p [z,D,t,K,h9,d,j,l,c,M,bd,g,b,r,bp,bb] [1235972310,1962661260,8075501232,693592704,28534339,52729824,7584230250,8353810586,4061310096,708269541,225628344,4886189310,3073456404,4374839766,1141373560,12],p [z,D,t,K,js,d,j,l,c,M,bd,g,b,r,bp,bb] [189197500,3925322520,18433749584,1387185408,28534339,105459648,17451207620,16707621172,8122620192,1416539082,451256688,12055125740,6146912808,11032426652,1141373560,24],p [z,D,t,K,el,d,j,l,c,M,bd,g,ek,b,r,bb] [697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2166359517,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4],p [z,t,K,eX,d,j,l,c,M,bd,g,ek,b,r,ec,bb] [12893463540,31708687872,3005568384,109960674,228495904,40694569740,29620431326,17599010416,3069168011,977722824,13635903480,82128770,13318311084,11420055456,6862290060,52],p [z,t,K,fd,d,j,l,c,M,bd,g,ek,b,r,ec,bb] [11516884680,36516201456,3236765952,54980337,246072512,45178283400,30460978768,18952780448,3305257858,1052932272,17053202880,139197448,14342796552,14666905008,6375136920,56],p [q,t,K,jq,d,j,l,c,M,bd,g,b,r,bp,bn,bb] [654220420,3674511294,231197568,57068678,17576608,1798693960,3652214522,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,1300069570,4],p [z,q,t,K,fx,d,j,l,c,M,bd,g,ek,b,r,bb] [697334160,83533640,2691833744,231197568,28534339,17576608,2813420140,2082825877,1353770032,236089847,75209448,1343386380,28534339,1024485468,1172936532,4]]
@[reducible] def c17:List FQ.C:=[p [q,fc,t,K,d,e,j,l,c,M,bd,g,jt,b,r,bb] [654220420,856030170,3262520524,231197568,17576608,317392020,2084037350,672133242,1353770032,236089847,75209448,2040720540,57068678,1024485468,1870270692,4],p [t,K,eV,d,e,j,l,c,M,bd,g,e3,b,r,ec,bb] [9698560808,462395136,112049015,35153216,3432402420,6214269600,9559991919,2707540064,472179694,150418896,4081441080,2088341,2048970936,3740541384,1287557430,8],p [K,gu,jr,d,j,c,M,bd,g,b,r,bp,B,bC,bn,bb] [231197568,24357657,32711021,17576608,2430617608,1353770032,236089847,75209448,2040720540,1024485468,1870270692,1224907200,6861869448,1163670332,1383392904,4],p [q,t,K,fx,d,j,l,c,M,bd,g,e3,b,r,B,bb] [5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,171206034,11269340148,20572977612,1644868800,44],p [q,K,h9,d,j,c,M,bd,g,b,r,bp,B,bC,bn,bb] [1962661260,693592704,28534339,52729824,5899878344,4061310096,708269541,225628344,6122161620,3073456404,5610812076,1141373560,18622947084,2920324216,8075501232,12],p [q,t,K,js,d,j,l,c,M,bd,g,b,r,bp,B,bb] [3925322520,18433749584,1387185408,28534339,105459648,17640405120,12593101152,8122620192,1416539082,451256688,12244323240,6146912808,11221624152,1141373560,378395000,24],p [t,K,eW,d,j,l,c,M,bd,g,e3,b,r,ec,B,bb] [5216600208,462395136,112049015,35153216,8455249900,2837051019,2707540064,472179694,150418896,4081441080,2088341,2048970936,3740541384,1287557430,3290538480,8],p [q,K,jq,d,j,c,M,bd,g,b,r,bp,B,bC,bn,bb] [654220420,231197568,57068678,17576608,1776397188,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,7349022588,22296772,4974580864,4],p [q,t,K,gu,d,j,l,c,M,bd,g,b,r,bp,B,bb] [654220420,2691833744,231197568,57068678,17576608,2940067520,1528163412,1353770032,236089847,75209448,2040720540,1024485468,1870270692,570686780,823981540,4],p [q,t,K,h9,d,j,l,c,M,bd,g,b,r,bp,B,bb] [1962661260,8075501232,693592704,28534339,52729824,8820202560,5155177016,4061310096,708269541,225628344,6122161620,3073456404,5610812076,1141373560,2471944620,12],p [q,t,K,el,d,j,l,c,M,bd,g,e3,b,r,B,bb] [5484364280,34175665424,2543173248,456549424,193342688,32340742720,26226129402,14891470352,2596988317,827303928,22447925940,171206034,11269340148,20572977612,1644868800,44],p [t,K,eX,d,j,l,c,M,bd,g,e3,b,r,ec,B,bb] [12145108400,1155987840,44819606,87883040,20914026720,6812505010,6768850160,1180449235,376047240,10203602700,16425754,5122427340,9351353460,3106844560,10019130440,20],p [t,K,fd,d,j,l,c,M,bd,g,e3,b,r,ec,B,bb] [5216600208,462395136,8619155,35153216,8282866800,2966338344,2707540064,472179694,150418896,4081441080,10707496,2048970936,3740541384,1201365880,3290538480,8],p [eH,bW,dN,K,eV,h,i,d,c,M,dj,bd,e3,b,b2,bb] [52087884260,107612192960,28316468940,3467963520,234207562,48492804040,2556747720,263649120,20306550480,3541347705,143592630080,1128141720,621822608,15367282020,61221616200,60],p [eH,bW,dN,K,eW,h,i,d,c,M,dj,bd,e3,b,b2,bb] [14630206530,34309347240,10024341885,1155987840,117103781,13041500520,852249240,87883040,6768850160,1180449235,43960750660,376047240,168239609,5122427340,20407205400,20],p [eH,bW,dN,K,el,h,i,d,c,M,dj,bd,e3,b,b2,bb] [42719581780,102928041720,28316468940,3467963520,234207562,39124501560,2556747720,263649120,20306550480,3541347705,129540176360,1128141720,621822608,15367282020,61221616200,60],p [eH,bW,dN,K,eX,h,i,d,c,M,dj,bd,e3,b,b2,bb] [85439163560,205856083440,57803975690,6935927040,117103781,75906927500,5113495440,527298240,40613100960,7082695410,259080352720,2256283440,1009437654,30734564040,122443232400,120],p [eH,bW,dN,K,fd,h,i,d,c,M,dj,bd,e3,b,b2,bb] [189021647080,446021514120,128559887790,15027841920,117103781,169539506760,11079240120,1142479520,87995052080,15345840055,569147682960,4888614120,2304218698,66591555420,265293670200,260],p [t,K,eV,d,e,j,l,c,M,bd,g,dX,b,r,ec,bb] [14506074392,693592704,167029352,52729824,5085953400,9404938040,14251233386,4061310096,708269541,225628344,6122161620,4176682,3073456404,5610812076,1962661260,12],p [t,K,gu,jr,d,j,l,c,M,bd,g,b,r,bp,B,bb] [1383392904,231197568,24357657,32711021,17576608,3594287940,219722572,1353770032,236089847,75209448,2040720540,1024485468,1870270692,1224907200,4095083640,4],p [q,K,fx,d,j,c,M,bd,g,dX,b,r,B,bC,bn,bb] [3271102100,1155987840,199740373,87883040,10736717975,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,31038245140,3963619625,16312602620,20],p [t,K,eW,d,j,l,c,M,bd,g,dX,b,r,ec,B,bb] [7824900312,693592704,167029352,52729824,12745525080,4229472266,4061310096,708269541,225628344,6122161620,4176682,3073456404,5610812076,1962661260,4935807720,12],p [q,t,K,fx,d,e,j,l,c,M,bd,g,dX,b,r,bb] [3271102100,16312602620,1155987840,199740373,87883040,1586960100,14700337600,12348982995,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,20],p [q,t,K,el,d,e,j,l,c,M,bd,g,dX,b,r,bb] [3271102100,16312602620,1155987840,199740373,87883040,1586960100,14700337600,12348982995,6768850160,1180449235,376047240,10203602700,85603017,5122427340,9351353460,20]]
@[reducible] def c18:List FQ.C:=[p [t,K,eX,d,j,l,c,M,bd,g,dX,b,r,ec,B,bb] [46217114936,4392753792,167029352,333955552,80721658840,25394746418,25721630608,4485707093,1428979512,38773690260,82128770,19465223892,35535143148,12430187980,37941289640,76],p [t,K,fd,d,j,l,c,M,bd,g,dX,b,r,ec,B,bb] [13041500520,1155987840,20878669,87883040,21242541800,7188311570,6768850160,1180449235,376047240,10203602700,34799362,5122427340,9351353460,3271102100,8226346200,20],p [eH,bW,dN,K,eV,h,i,d,c,M,dj,bd,dX,b,b2,bb] [88885882460,175208170880,56521454020,5779939200,183071734,72530371960,4261246200,439415200,33844250800,5902246175,247612018240,1880236200,1243645216,25612136700,102036027000,100],p [eH,bW,dN,K,eW,h,i,d,c,M,dj,bd,dX,b,b2,bb] [48937807860,102928041720,34279015880,3467963520,183071734,39124501560,2556747720,263649120,20306550480,3541347705,141976628520,1128141720,672958436,15367282020,61221616200,60],p [eH,bW,dN,K,el,h,i,d,c,M,dj,bd,dX,b,b2,bb] [81563013100,171546736200,56521454020,5779939200,183071734,65207502600,4261246200,439415200,33844250800,5902246175,236627714200,1880236200,1243645216,25612136700,102036027000,100],p [eH,bW,dN,K,eX,h,i,d,c,M,dj,bd,dX,b,b2,bb] [144982706240,308784125160,101006330300,10403890560,91535867,115542787340,7670243160,790947360,60919651440,10624043115,422268450880,3384425160,2018875308,46101846060,183664848600,180],p [eH,bW,dN,K,fd,h,i,d,c,M,dj,bd,dX,b,b2,bb] [326252052400,686186944800,227916533420,23119756800,91535867,260830010400,17044984800,1757660800,135377003200,23608984700,946510856800,7520944800,4608437396,102448546800,408144108000,400],p [w,J,b0,d2,i,f,A,o,bU,eh,fR,g0,dt,b,x,bV] [1550460184,1880150052,12503617556,693592704,511349544,52729824,259294316,342412068,22107727952,4163845723,13794783424,225628344,4061310096,1522996220,6897136980,12],p [lY,w,J,b0,d2,gZ,h,f,o,bU,qg,g,dt,b,es,bV] [8179130384,1550460184,3162143456,11221624152,693592704,251634205,15076776828,52729824,342412068,133814144,225628344,511349544,4061310096,1522996220,5615653040,12],p [du,d5,h,i,f,j,c,o,d3,qk,fw,gg,b,B,bK,bV] [1590524832,836164488,540553889,85224924,8788304,899239178,676885016,57068678,350643821,37604724,115598784,45326947,512242734,3430934724,503268410,2],p [du,bW,bf,w,h,i,f,c,o,dj,qk,fw,b,b2,x,bV] [2385787248,3595941902,-251634205,387615046,2978658343,127837386,13182456,1015327524,85603017,3448695856,56407086,173398176,380749055,3061080810,1254246732,3],p [qn,z,eY,d8,d5,h,i,d,f,U,A,F,c,o,b,b8] [-985528866,691073949,16000,985512866,1075395549,359522833,404531384,108729018,63192902,67421864,691089949,811176848,55906200,165474710,840612120,2],p [qn,z,eY,d8,d5,h,d,f,A,F,c,o,dv,he,b,b8] [-985528866,691073949,16000,985512866,1075395549,359522833,108729018,63192902,691089949,811176848,55906200,165474710,404531384,67421864,840612120,2],p [ey,b9,d9,jF,h,i,F,c,be,gz,b1,b,xr,B,bq,b8] [-492764433,217458036,126385804,64000,4840862496,809062768,1622353696,111812400,134843728,5503964728,1766453498,1681256240,1971121732,6706475260,1435504078,4],p [ey,D,qs,eY,b9,d9,y,i,e,F,c,be,b1,x,bq,b8] [883226749,1733860356,6284921360,2752014364,217458036,126385804,1070758124,809062768,6035442552,1622353696,111812400,134843728,1766453498,3770104372,1435504078,4],p [ey,eY,b9,d9,h,i,F,c,be,gz,xt,b,B,b2,x,b8] [-492780433,1971121732,652374108,379157412,10580536024,2427188304,4867061088,335437200,404531184,12569842720,992848260,3072646988,12234938852,8613024468,3942051464,12],p [ey,bW,dN,b9,d9,h,i,bL,F,c,o,xw,be,b,b2,b8] [883226749,6706475260,5503964728,217458036,126385804,4840926496,809062768,6284921360,1622353696,111812400,330949420,2752014364,134843728,1681256240,3532906996,4],p [ey,bW,dN,b9,d9,h,i,F,c,o,be,e0,b,xx,b2,b8] [883226749,-768675200,5503964728,217458036,126385804,2869804764,809062768,1622353696,111812400,330949420,134843728,1971121732,1681256240,3532906996,3532906996,4],p [ey,D,b0,b9,jF,h,F,c,dv,bs,he,e0,b1,b,bK,b8] [2649680247,16511894184,3002283380,652374108,10598720988,14522587488,4867061088,335437200,2427188304,379157412,404531184,302624108,992848260,5043768720,5610741088,12],p [D,xy,b0,b9,jF,h,i,F,c,bs,e0,b1,xz,b,bK,b8] [16511894184,404531184,3002283380,652374108,10598720988,14522587488,2427188304,4867061088,335437200,379157412,302624108,992848260,2649680247,5043768720,5610741088,12],p [d4,z,t,h,i,d,f,U,bL,e,c,o,b,bK,bC,ba] [-761338526,676213315,755672554,835138774,126417972,330680890,79685790,36554582,55113448,289811152,670640814,44192458,1038322348,32000,676245315,2],p [d4,z,t,h,i,f,U,e,c,o,dJ,hx,b,bK,bC,ba] [-761338526,676213315,755672554,835138774,126417972,79685790,36554582,289811152,670640814,44192458,330680890,55113448,1038322348,32000,676245315,2],p [e7,w,bc,df,h,d,c,o,bl,gB,g,b,r,B,ys,ba] [-128783745,503803036,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,4216262368,1352458630,1572841660,1099622686,3132709028,1007542072,4],p [e7,bc,df,h,d,c,o,bl,gB,g,lv,b,r,B,fX,ba] [-380669263,159371580,73109164,3181622656,661361780,1341281628,88384916,110226896,4216262368,1352458630,64000,2076644696,1099622686,5147921172,1511345108,4]]
@[reducible] def c19:List FQ.C:=[p [e7,D,qf,w,bc,df,y,d,e,c,o,bl,g,r,x,ba] [673396329,1066158200,4813080444,2108163184,159371580,73109164,31518488,661361780,4350889764,1341281628,88384916,110226896,1352458630,1099622686,3150104168,4],p [e7,w,bc,df,h,d,c,o,bl,gB,ee,b,B,b2,x,ba] [-128783745,503803036,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,3208720296,252835944,1572841660,3132709028,2199245372,1007542072,4],p [e7,yu,bc,df,h,d,c,o,bl,gB,b,B,bK,bA,x,ba] [-1416493,126417972,79685790,36554582,835138774,330680890,670640814,44192458,55113448,1352458630,1038322348,2573960586,755704554,596754076,755672554,2],p [e7,bW,dN,bc,df,h,i,d,F,c,o,lm,bl,b,b2,ba] [673396329,5147921172,4216262368,159371580,73109164,3181686656,252835944,661361780,4813080444,1341281628,88384916,2108163184,110226896,2076644696,2704917260,4],p [e7,bW,dN,bc,df,h,i,d,c,o,bl,e0,b,hU,b2,ba] [673396329,-579814304,4216262368,159371580,73109164,1670277548,252835944,661361780,1341281628,88384916,110226896,1511409108,2076644696,2704917260,2704917260,4],p [e7,D,b0,bc,dM,h,c,o,dJ,bx,hx,e0,g,b,bK,ba] [673396329,4216262368,769110444,159371580,2704917260,3181622656,1341281628,88384916,661361780,73109164,110226896,81274180,252835944,2076644696,1430134928,4],p [D,yv,b0,bc,dM,h,d,c,o,bx,e0,g,yw,b,bK,ba] [4216262368,110226896,769110444,159371580,2704917260,3181622656,661361780,1341281628,88384916,73109164,81274180,252835944,673396329,2076644696,1430134928,4],p [z,t,dM,h,i,d,f,U,bL,l,c,o,d3,b,bK,bT] [105404829,743686836,329651166,510087613,37608918,100,29357377,25780519,42634210,2252064833,156487125,25524905,91899745,103884509,132346592,1],p [z,t,dM,h,i,f,U,l,c,o,bD,gd,d3,b,bK,bT] [105404829,743686836,329651166,510087613,37608918,29357377,25780519,2252064833,156487125,25524905,100,42634210,91899745,103884509,132346592,1],p [rF,b0,bZ,bE,dM,h,d,l,c,o,bX,e0,g,b,bK,bT] [1411487115,1699184564,176144262,154683114,3161734440,2428096704,600,8417839008,938922750,153149430,255805260,4244957708,225653508,623307054,1011242860,6],p [rF,b0,bZ,dM,h,l,c,o,bD,b7,gd,e0,g,b,bK,bT] [1411487115,1699184564,176144262,3161734440,2428096704,8417839008,938922750,153149430,600,154683114,255805260,4244957708,225653508,623307054,1011242860,6],p [FD,b0,bZ,dM,h,d,l,c,o,b7,e0,g,FE,b,bK,bT] [255805260,1699184564,176144262,3161734440,2428096704,600,8417839008,938922750,153149430,154683114,4244957708,225653508,1155681855,623307054,1011242860,6],p [b6,dH,z,fY,t,d,e,j,l,c,o,bN,d0,ex,b,bJ] [-39654209340,3378927764,22420997987,11277630874,282781567072,17200,328856182244,26940773333,74560656705,24731603424,2821600402,6368945860,5113200004,1579740622,14744571172,172],p [b6,dH,D,w,d,e,l,c,o,bN,d0,g,r,bp,jn,bJ] [-7176113901,1269963558,49175786820,342897004,400,43737454400,44819714582,575153568,102356768,148115020,118911628,1098515056,951562440,16369977814,17639941372,4],p [b6,dH,t,d,e,j,l,c,bN,d0,g,jp,b,r,bp,bJ] [-9616525714,33735491,68652439536,4200,55053253854,1506423914,12299664329,6039112464,1555207710,1248572094,11534408088,537373032,3600418542,9991405620,5339994829,42],p [b6,dH,t,eV,d,j,l,c,bN,d0,g,b,r,bp,bn,bJ] [-9616525714,33735491,41125812609,537373032,4200,1506423914,8954823842,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,27526626927,42],p [b6,dH,t,eW,d,j,c,bN,d0,g,b,r,bp,da,bn,bJ] [-9616525714,33735491,35752082289,537373032,4200,12253884554,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,7166367118,11405435967,42],p [b6,dH,t,el,d,j,c,bN,d0,g,ek,b,r,da,bn,bJ] [-587797889120,9700887060,2128100136250,15831563549,250000,1037110774900,359470980000,92571887500,74319767500,686571910000,16154926451,214310627500,594726525000,506118539485,758274347390,2500],p [b6,dH,t,eX,d,j,c,bN,d0,g,b,r,bp,da,bn,bJ] [-9616525714,33735491,35752082289,89562172,4200,12253884554,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,3548751389,5375123678,11405435967,42],p [b6,dH,t,fd,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-9616525714,33735491,50740005136,44781086,4200,29975845694,12253884554,9612799169,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,1757507949,42],p [b6,dH,D,q,fc,t,d,c,bN,d0,g,ek,b,r,fM,bJ] [-26898796362,4468739564,69365793729,678518366,34453865584,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,94762184124,79],p [b6,dH,z,fc,t,d,e,j,c,bN,d0,g,jt,b,r,bJ] [-19233051428,67470982,7710524244,16154926451,104995026170,8400,82402771672,642318413,12078224928,3110415420,2497144188,15358291932,1074746064,7200837084,12272286996,84],p [b6,dH,t,eV,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-9616525714,33735491,68652439536,537373032,4200,55053253854,1506423914,36481450769,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,42],p [b6,dH,t,eW,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-9616525714,33735491,47157518256,537373032,4200,22810871934,12253884554,4239068849,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,5339994829,42]]
@[reducible] def c20:List FQ.C:=[p [b6,dH,t,el,d,e,j,l,c,bN,d0,g,e3,b,r,bJ] [-1063221001680,7549282810,5642988288620,42828161109,461000,3437543274750,1337316887260,1388714004245,662864487120,170702560550,137045651270,1266038602040,16154926451,395188797110,1096675712100,4610],p [b6,dH,t,eX,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-9616525714,33735491,47157518256,89562172,4200,22810871934,12253884554,6030312289,6039112464,1555207710,1248572094,11534408088,3600418542,9991405620,3548751389,42],p [b6,dH,D,q,fc,t,d,c,bN,d0,g,e3,b,r,fM,bJ] [-26898796362,4468739564,69365793729,678518366,14238403904,32225808258,7900,11359282968,2925271645,2348504653,21695672356,1010773084,6772215829,18793358190,104869914964,79],p [b6,dH,t,el,d,e,j,l,c,bN,d0,g,dX,b,r,bJ] [-961652571400,3373549100,5249751308500,37582376749,420000,3349086159200,1225388455400,1305680741505,603911246400,155520771000,124857209400,1153440808800,16154926451,360041854200,999140562000,4200],p [b6,dH,D,fc,t,d,e,c,bN,d0,g,dX,b,r,fM,bJ] [-10375342302,1549936015,24332163041,6287827426,17079051952,3200,4010903457,4601228544,1184920160,951293024,8788120448,409427072,2743176032,7612499520,39685613877,32],p [b6,fZ,z,fY,t,h,d,e,j,l,c,bN,d0,ex,b,bJ] [-448134356,32809307,270430105,124654692,3210391148,278663681,200,3681336980,329466183,792458047,287576784,74057510,59455814,18369077,171448502,2],p [b6,z,fY,t,d,e,j,l,c,bN,d0,d3,ex,gs,b,bJ] [-1475640296,172155114,767675760,10418596812,600,11734298958,4119339,2591280922,862730352,222172530,178367442,48567675,55107231,32809307,514345506,6],p [b6,z,D,b0,h,i,d,A,c,bN,d0,gs,b,bp,jn,bJ] [-3161835649,1760193648,6422968126,271525232,5090029552,220428924,600,496367360,862730352,222172530,178367442,51178384,514345506,7446631812,8214307572,6],p [b6,t,h,d,e,j,l,c,bN,d0,g,jp,b,r,bp,bJ] [-227358446,1624943182,33735491,100,1291514335,37473688,282407213,143788392,37028755,29727907,274628764,12794596,85724251,237890610,127945960,1],p [b6,t,eV,h,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-227358446,1624943182,12794596,33735491,100,1291514335,37473688,858164033,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1],p [b6,t,eW,h,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-227358446,1113159342,12794596,33735491,100,523838575,293365608,90488273,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1],p [b6,t,el,h,d,e,j,l,c,bN,d0,g,ek,b,r,bJ] [-227358446,1113159342,6397298,161681451,100,523838575,421311568,58501783,143788392,37028755,29727907,274628764,6397298,85724251,237890610,1],p [b6,t,eX,h,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-682075338,3339478026,6397298,101206473,300,1571515725,880096824,399410779,431365176,111086265,89183721,823886292,257172753,713671830,255891920,3],p [b6,t,fd,h,d,e,j,l,c,bN,d0,g,b,r,bp,bJ] [-682075338,3595369946,3198649,101206473,300,2083299565,880096824,655302699,431365176,111086265,89183721,823886292,257172753,713671830,127945960,3],p [b6,t,eV,h,d,e,j,l,c,bN,d0,g,b,r,fM,bJ] [-227358446,1624943182,12794596,161681451,100,1291514335,37473688,858164033,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1],p [b6,t,eW,h,d,e,j,l,c,bN,d0,g,b,r,fM,bJ] [-227358446,1113159342,12794596,161681451,100,523838575,293365608,90488273,143788392,37028755,29727907,274628764,85724251,237890610,127945960,1],p [b6,t,d5,el,d,e,j,l,c,bN,d0,g,ek,b,r,bJ] [-454716892,2226318684,323362902,12794596,200,1047677150,519260234,440366468,287576784,74057510,59455814,387576077,12794596,171448502,314099769,2],p [b6,t,eX,h,d,e,j,l,c,bN,d0,g,b,r,fM,bJ] [-682075338,3339478026,6397298,357098393,300,1571515725,880096824,399410779,431365176,111086265,89183721,823886292,257172753,713671830,255891920,3],p [b6,t,fd,h,d,e,j,l,c,bN,d0,g,b,r,fM,bJ] [-682075338,3595369946,3198649,229152433,300,2083299565,880096824,655302699,431365176,111086265,89183721,823886292,257172753,713671830,127945960,3],p [b6,fc,t,d5,d,bL,e,c,bN,d0,g,jt,b,r,bC,bJ] [-454716892,383805878,2482274608,67406978,200,64004,1559588998,287576784,74057510,59455814,515554039,25589192,171448502,442077731,135390352,2],p [b6,t,el,h,d,e,j,l,c,bN,d0,g,e3,b,r,bJ] [-2500942906,13268320442,102356768,754928281,1100,7809359685,3227021688,3106479343,1581672312,407316305,327006977,3020916404,38383788,942966761,2616796710,11],p [b6,t,el,h,d,e,j,l,c,bN,d0,g,dX,b,r,bJ] [-1136792230,6205526510,44781086,168677455,500,3898652475,1466828040,1507995535,718941960,185143775,148639535,1373143820,19191894,428621255,1189453050,5],p [fL,dH,q,t,d,e,l,c,o,bN,lw,g,h8,b,r,bJ] [-648670014,274628764,10854090449,3603555062,100,16358720464,2471674877,143788392,25589192,37028755,29727907,274628764,274628764,85724251,237890610,1],p [fL,q,t,d,bL,e,j,l,c,bN,lw,g,gs,b,r,bJ] [-554129378,1050307167,4107153786,300,383837880,4157174412,112421064,15572899,431365176,111086265,89183721,823886292,25589192,257172753,713671830,3]]
@[reducible] def c21:List FQ.C:=[p [fL,fZ,z,t,d,bL,e,j,l,c,bN,lw,d3,ex,b,bJ] [-448134356,32809307,178748462,3210391148,200,124654692,3373319002,142484145,700776404,287576784,74057510,59455814,278663681,18369077,171448502,2],p [fZ,z,D,fY,t,d,e,j,l,c,Jl,bN,rJ,jT,b,bJ] [503926146,6055630041,6648813716,503926146,28825821120,2400,36056119568,2906556807,8277976247,3450921408,713469768,888690120,3761133496,36738154,2057382024,24],p [t3,w,q,b0,h,y,i,f,o,bD,b7,ef,dA,bK,x,br] [29727907,102882594,1290311845,637888,1678842377,17158343,36738154,100,25589192,1069437204,37028755,652140122,143788392,548619640,134085069,1],p [b6,j1,w,J,b0,h,y,f,U,o,bD,fN,g,dA,es,br] [130396253,653282186,857267422,251026979,1427343660,3373038941,600094669,300,111086265,76767576,1147228700,89183721,110214462,431365176,1851757820,3],p [b6,w,q,b0,h,y,i,f,o,fN,b7,gT,dA,es,x,br] [130396253,857267422,30598055,1647772584,3152610017,600094669,110214462,300,76767576,89183721,111086265,1800510886,431365176,2505040006,402255207,3],p [j1,J,b0,h,y,f,o,bD,b7,hS,g,Jq,dA,es,Jr,br] [1156798722,1477725868,1903124880,5640408484,514370418,400,102356768,958126652,148115020,325751117,146952616,118911628,575153568,1897498812,857267422,4],p [bt,d5,h,i,f,c,o,e2,d3,t8,db,lx,gg,b,bK,br] [6815365776,2413531242,14440337877,661286772,1800,2588191056,460605456,9925220245,335166135,666517590,2698550368,535102326,88731750,1543036518,6802771992,18],p [f4,bt,ls,w,h,y,i,f,U,c,o,gd,B,b2,x,br] [130396253,1135894296,2505040006,857267422,3122011962,600094669,110214462,300,111086265,431365176,76767576,89183721,1678370639,1647772584,402255207,3]]
@[reducible] def c22:List FQ.C:=[p [dk,z,t,b4,d,bY,e,j,l,c,bm,b5,N,d3,d7,dh,b3] [71059479,829984290,5263790052,233413364,400,281211644,5395687620,927826411,800758018,938210304,432152084,95671788,54780344,802384367,42030433,1320374664,4],p [z,gw,t,b4,d,bY,e,c,bm,b5,N,d7,fg,xf,b,bn,b3] [1561309178,1684853552,3447469230,233413364,400,496416673,3225695752,938210304,1000627916,95671788,54780344,113089912,69032887,284237916,3005228216,5089110040,4],p [dk,z,D,t,b4,d,bY,e,j,l,c,bm,b5,N,xp,b,b3] [56544956,837199545,910466860,1623164634,116706682,200,56544956,2435264686,779141453,640262011,469105152,47954310,47835894,27390172,84060866,660187332,2],p [z,D,t,b4,d,e,j,c,bm,b5,N,d7,fl,fg,b,bn,b3] [1632368657,1086466129,2526808552,233413364,400,2612959483,921773867,938210304,526898056,95671788,54780344,42030433,23686493,565449560,1320374664,2174558212,4],p [z,D,b4,i,d,e,A,c,bm,b5,N,fl,b,W,g3,x,b3] [7662427572,6480610368,700240092,504365196,1200,1429882320,4269730212,2814630912,3853371931,287015364,164341032,113089912,3961123992,10756797012,12453145692,2014196404,12],p [D,dF,t,b4,d,e,j,c,bm,b5,N,g,gA,b,r,bu,b3] [118352570,56787409,2527399024,116706682,200,1211770526,1447433489,469105152,217589178,47835894,27390172,921260411,28272478,660187332,837199545,396299598,2],p [z,D,t,b4,eB,d,l,c,bm,b5,N,g,b,r,W,bn,b3] [711621702,514652168,1011742260,116706682,28272478,200,864526046,469105152,217589178,47835894,27390172,209638709,660187332,125577843,282724780,1629231582,2],p [z,t,b4,eJ,g6,i,d,e,j,A,c,bm,b5,N,b,W,b3] [3645423145,1201925965,291766705,6349674,64331521,210152165,500,1204871890,833885430,2684544235,1172762880,543972945,119589735,68475430,1650468330,1993442370,5],p [z,q,dF,t,b4,dG,i,d,l,c,bm,b5,N,g,b,bn,b3] [852984092,514652168,424087170,587655090,116706682,28272478,15784547,200,67149098,469105152,217589178,47835894,27390172,68276319,660187332,1205144412,2],p [z,q,t,b4,em,d,e,j,c,bm,b5,N,g,b,r,W,b3] [1003869986,1543956504,4530224166,350120046,14136239,600,2424353212,2827343800,1407315456,652767534,143507682,82170516,1759911247,1980561996,1507728649,565449560,6],p [z,q,t,b4,e8,d,e,j,c,bm,b5,N,g,b,r,W,b3] [876840852,3087913008,10191347452,700240092,14136239,1200,4848706424,6785586720,2814630912,1305535068,287015364,164341032,4650721614,3961123992,4146356418,565449560,12],p [t,b4,en,d,j,l,c,bm,b5,N,g,dZ,b,r,bu,bn,b3] [19227081990,1167066820,224742933,2000,17409260380,2882998035,4691051520,2175891780,478358940,273901720,9212604110,57981847,6601873320,8371995450,3986884740,2544108670,20],p [q,t,b4,eB,d,e,j,l,c,bm,b5,N,g,b,r,W,b3] [514652168,2640973842,116706682,28272478,200,1835219760,711621702,1267483758,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2],p [z,t,b4,eJ,g6,i,d,j,A,c,bm,b5,N,b,W,da,b3] [3042987200,1201925965,291766705,6349674,64331521,210152165,500,1436321375,1479672345,1172762880,543972945,119589735,68475430,1650468330,1993442370,602435945,5],p [z,q,t,b4,dG,d,j,c,bm,b5,N,g,dZ,b,r,da,b3] [71926850,231927388,1510074722,116706682,14136239,200,1487869192,469105152,217589178,47835894,27390172,849333561,14136239,660187332,765272695,427619267,2],p [q,t,b4,em,d,e,j,c,bm,b5,N,g,b,r,W,da,b3] [1543956504,4530224166,350120046,14136239,600,416613240,3831213786,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,1003869986,6],p [q,t,b4,e8,d,e,j,c,bm,b5,N,g,b,r,W,da,b3] [3087913008,10191347452,700240092,14136239,1200,3095024720,7662427572,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,876840852,12],p [z,t,b4,eK,d,j,c,bm,b5,N,g,dZ,b,r,bu,da,b3] [4198179320,12781473340,1167066820,224742933,2000,17705939720,4691051520,2175891780,478358940,273901720,5014424790,57981847,6601873320,4173816130,3986884740,3859289955,20],p [q,t,b4,eB,d,j,l,c,bm,b5,N,g,b,r,W,bn,b3] [514652168,1723363962,116706682,28272478,200,711621702,349873878,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,917609880,2],p [q,t,b4,eJ,g6,d,j,c,bm,b5,N,g,b,r,W,da,b3] [2434389760,7272631450,583533410,134418836,6943554,1000,6524227390,2345525760,1087945890,239179470,136950860,4606302055,3300936660,4185997725,1552494980,2422066770,10],p [z,q,t,b4,e9,d,j,c,bm,b5,N,g,dZ,b,r,da,b3] [71926850,231927388,1510074722,116706682,14136239,200,1487869192,469105152,217589178,47835894,27390172,849333561,14136239,660187332,765272695,427619267,2],p [z,t,b4,eL,d,j,c,bm,b5,N,g,dZ,b,r,bu,da,b3] [31783024240,78584718050,7585934330,224742933,13000,108346320190,30491834880,14143296570,3109333110,1780361180,28098902475,489253472,42912176580,22634946185,23667321480,23399812710,130],p [z,t,b4,eM,d,j,c,bm,b5,N,g,dZ,b,r,bu,da,b3] [58774510480,178940626760,16338935480,224742933,28000,238893438760,65674721280,30462484920,6697025160,3834624080,70201947060,1261231724,92426226480,58433425820,46826669040,56277488700,280],p [z,t,b4,h,i,d,e,A,c,bm,b5,N,dZ,b,l6,x,b3] [921260411,189587801,58353341,449485866,42030433,100,523731158,921260411,234552576,108794589,23917947,13695086,14136239,330093666,424087170,212027585,1]]
@[reducible] def c23:List FQ.C:=[p [D,dF,t,b4,d,e,j,c,bm,b5,N,g,gH,b,r,bC,b3] [514652168,424087170,1792799502,116706682,200,704320640,514684168,469105152,217589178,47835894,27390172,921260411,28272478,660187332,837199545,338299924,2],p [t,b4,en,d,e,j,l,c,bm,b5,N,g,dd,b,r,bu,b3] [45861655200,2334133640,507467713,4000,13655345500,34818520760,15782670405,9382103040,4351783560,956717880,547803440,18425208220,57981847,13203746640,16743990900,9713224890,40],p [D,t,b4,eB,d,e,j,l,c,bm,b5,N,g,b,r,W,b3] [514652168,2640973842,116706682,28272478,200,1835219760,711621702,1782135926,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2],p [D,t,b4,eJ,d,e,j,l,c,bm,b5,N,g,b,r,W,b3] [514652168,1510074722,116706682,28272478,200,138871080,1277071262,85787246,469105152,217589178,47835894,27390172,921260411,660187332,837199545,282724780,2],p [z,D,t,b4,dG,i,d,A,l,c,bm,b5,N,dd,b,bn,b3] [7023891941,2406499754,1111667145,641886751,113089912,462334763,1100,3913919361,1079471113,2580078336,1196740479,263097417,150645946,42408717,3631030326,8324642946,11],p [z,D,t,b4,em,i,d,e,A,l,c,bm,b5,N,b,W,b3] [3831213786,1543956504,4530224166,350120046,14136239,252182598,600,8079040812,2134865106,4371300304,1407315456,652767534,143507682,82170516,1980561996,565449560,6],p [z,D,t,b4,e8,i,d,A,l,c,bm,b5,N,b,W,bn,b3] [7662427572,3087913008,981407520,700240092,14136239,504365196,1200,4269730212,663559796,2814630912,1305535068,287015364,164341032,3961123992,565449560,9209939932,12],p [z,t,b4,eK,BC,d,e,j,c,bm,b5,N,g,b,r,bu,b3] [6607923100,12781473340,1167066820,224742933,57981847,2000,4819487560,15296195940,4691051520,2175891780,478358940,273901720,2604681010,6601873320,1764072350,3986884740,20],p [D,t,b4,eJ,g6,d,j,l,c,bm,b5,N,g,b,r,W,b3] [2434389760,7272631450,583533410,134418836,6943554,1000,6524227390,12322990,2345525760,1087945890,239179470,136950860,4606302055,3300936660,4185997725,1552494980,10],p [D,t,b4,dG,d,e,j,l,c,bm,b5,N,g,dd,b,r,b3] [4812999508,18872620182,1283773502,226179824,2200,5203004020,14047783882,4760444236,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22],p [D,t,b4,em,d,e,j,l,c,bm,b5,N,g,b,r,W,b3] [1543956504,4530224166,350120046,14136239,600,416613240,3831213786,540086518,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,6],p [D,t,b4,e8,d,e,j,l,c,bm,b5,N,g,b,r,W,b3] [3087913008,10191347452,700240092,14136239,1200,3095024720,7662427572,2211072156,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,12],p [D,q,t,b4,e9,d,e,j,c,bm,b5,N,g,dd,b,r,b3] [52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22],p [z,t,b4,eL,d,e,j,c,bm,b5,N,g,dd,b,r,bu,b3] [94830375550,149619062490,14588335250,507467713,25000,64407559580,183681504760,58638144000,27198647250,5979486750,3423771500,20327175825,489253472,82523416500,9819567575,59438986280,250],p [z,D,t,b4,eB,d,e,l,c,bm,b5,N,g,b,r,W,b3] [711621702,514652168,2640973842,116706682,28272478,200,3258463164,2493757628,469105152,217589178,47835894,27390172,209638709,660187332,125577843,282724780,2],p [D,q,t,b4,dG,d,e,j,c,bm,b5,N,g,dd,b,r,b3] [52555272,4760444236,18872620182,1283773502,226179824,2200,5203004020,14047783882,5160156672,2393480958,526194834,301291892,10133864521,84817434,7262060652,9209194995,22],p [D,q,t,b4,em,d,e,j,c,bm,b5,N,g,b,r,W,b3] [1003869986,540086518,4530224166,350120046,14136239,600,416613240,3831213786,1407315456,652767534,143507682,82170516,2763781233,1980561996,2511598635,565449560,6],p [D,q,t,b4,e8,d,e,j,c,bm,b5,N,g,b,r,W,b3] [876840852,2211072156,10191347452,700240092,14136239,1200,3095024720,7662427572,2814630912,1305535068,287015364,164341032,5527562466,3961123992,5023197270,565449560,12],p [z,t,b4,eM,d,j,c,bm,b5,N,g,dd,b,r,bu,bC,b3] [109152662320,332318306840,30343737320,507467713,52000,391394935820,121967339520,56573186280,12437332440,7121444720,130375044540,1261231724,171648706320,108519219380,121197246440,73885422860,520],p [t,b4,en,d,e,j,l,c,bm,b5,N,g,de,b,r,bu,b3] [33816422930,1750600230,366105323,3000,9371781420,27273527510,10604888555,7036577280,3263837670,717538410,410852580,13818906165,57981847,9902809980,12557993175,7719782520,30],p [D,t,b4,dG,d,e,j,l,c,bm,b5,N,g,de,b,r,b3] [2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,2761415665,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10],p [z,D,t,b4,em,i,d,A,l,c,bm,b5,N,b,W,bn,b3] [3831213786,1543956504,490703760,350120046,14136239,252182598,600,2134865106,331779898,1407315456,652767534,143507682,82170516,1980561996,565449560,4039520406,6],p [z,D,t,b4,e8,i,d,e,A,l,c,bm,b5,N,b,W,b3] [7662427572,3087913008,10191347452,700240092,14136239,504365196,1200,18419879864,4269730212,9873499728,2814630912,1305535068,287015364,164341032,3961123992,565449560,12],p [z,t,b4,eK,d,e,j,c,bm,b5,N,g,de,b,r,bu,b3] [11361430825,19172210010,1750600230,366105323,3000,10128323690,23234203145,7036577280,3263837670,717538410,410852580,2457475340,57981847,9902809980,1196562350,7719782520,30]]
@[reducible] def c24:List FQ.C:=[p [q,t,b4,e9,d,e,j,l,c,bm,b5,N,g,de,b,r,b3] [2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,188154825,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10],p [z,t,b4,eL,d,e,j,c,bm,b5,N,g,de,b,r,bu,b3] [75006606250,114101890270,11087134790,366105323,19000,55603592500,144099075560,44564989440,20670971910,4544409930,2602066340,12513132795,489253472,62717796540,4527350525,48891955960,190],p [q,t,b4,dG,d,e,j,l,c,bm,b5,N,g,de,b,r,b3] [2573260840,8963997510,583533410,98953673,1000,3521603200,6385356310,188154825,2345525760,1087945890,239179470,136950860,4606302055,42408717,3300936660,4185997725,10],p [z,t,b4,eM,d,j,c,bm,b5,N,g,de,b,r,bu,bC,b3] [83963586400,255629466800,23341336400,366105323,40000,312230077420,93821030400,43517835600,9567178800,5478034400,100288495800,1261231724,132037466400,83476322600,102930433600,65081455780,400],p [b4,h,d,F,c,eb,eT,b5,dr,fK,d7,b,t2,B,bK,x,b3] [58353341,65402537,100,355810851,234552576,1885936481,141362390,23917947,13695086,107059329,28272478,330093666,71059479,1697965266,2524472112,1252194602,1],p [b4,dM,h,d,c,eT,b5,dr,hQ,d7,lD,b,B,bA,x,eP,b3] [58353341,2524472112,65402537,100,234552576,141362390,23917947,13695086,107059329,28272478,71059479,330093666,1697965266,780654589,1252194602,2168661261,1],p [b4,dM,h,d,c,eT,b5,dr,gQ,gR,d7,lD,b,B,bA,eP,b3] [116706682,2544555020,2635194278,200,469105152,282724780,47835894,27390172,2504389204,411978643,56544956,142118958,660187332,3395930532,1561309178,4337322522,2],p [w,J,b0,dP,i,f,o,dQ,dB,g,fK,fR,fQ,eE,b,x,bP] [314875054,321554574,1814875742,116706682,70238326,200,56544956,3351869332,47835894,13822540,753467627,2157395876,27390172,469105152,345312278,1068558612,2],p [tQ,w,J,b0,dP,gZ,h,i,f,o,lG,dB,g,eE,b,es,bP] [1194473456,314875054,447469418,1688960898,116706682,23938419,2283310720,7280904,200,56544956,27390172,47835894,76779962,469105152,345312278,962922420,2],p [et,bf,h,i,f,j,c,o,d3,lL,lM,lN,gg,b,B,bC,bP] [1432027572,-95753676,599705837,84060866,200,331693900,469105152,56544956,921260411,47835894,27390172,116706682,157437527,660187332,3395930532,747004038,2],p [et,bW,bf,w,h,i,f,c,o,dj,lL,lM,lN,b,b2,x,bP] [716013786,1068215158,-47876838,157437527,917920651,42030433,100,234552576,28272478,1078697938,23917947,13695086,58353341,172656139,921260411,373502019,1],p [j8,et,we,w,dP,h,i,f,bL,c,o,j9,b,B,b2,x,bP] [-23938419,1432027572,2157395876,314875054,116706682,1835841302,84060866,200,47835894,469105152,56544956,27390172,345312278,2136430316,1842520822,747004038,2],p [d4,z,w,f7,q,dF,i,d,f,U,bL,c,o,e0,g,b,bg] [408406851,141366857,40313373,419416248,85711729,209708124,2215757,100,21381814,11623815,3662997,60122042,10865626,5087983,14013947,296362355,1],p [d4,z,w,f7,q,dF,i,d,f,U,bL,l,c,o,g,b,bg] [2430089174,863465091,252056204,2506321522,504094408,1253160761,28558491,600,128290884,69742890,21977982,15263949,360732252,65193756,68819733,1767998164,6],p [d4,D,w,f7,q,dF,d,f,U,bL,c,o,g,dd,b,r,bg] [193463529356,30458921367,16090738304,219614791384,37987351063,75268792052,24600,5259926244,2859458490,901097262,14790022332,946013814,38223677784,863465091,66731490784,34231170600,246],p [d4,D,w,f7,q,dF,d,f,U,bL,c,o,g,de,b,r,bg] [79303979962,12980310929,7163172438,86356363818,13434239221,33104422514,10200,2180945028,1185629130,373625694,6132448284,532650458,15848842008,287821697,27177751818,14193412200,102],p [z,q,t,K,d,j,l,c,M,bv,N,d7,fg,lT,b,bn,bg] [256570948,512825228,26891339,42763628,200,147639748,109384833,120244084,199740637,23247630,7325994,21731252,108656260,54465600,673351456,1311727465,2],p [dk,z,q,K,d,e,j,l,c,M,bv,N,lU,fg,b,bn,bg] [21731252,278302200,1186494040,42763628,200,663348638,299758512,17299738,120244084,25890621,23247630,7325994,32459408,21731252,673351456,469368724,2],p [z,q,K,d,e,j,l,c,M,bv,N,d7,fl,fg,b,bn,bg] [270187348,1043864828,42763628,200,504489722,134023348,50721894,120244084,108964637,23247630,7325994,8114852,4538800,108656260,673351456,793962804,2],p [q,K,d,e,j,c,M,bv,N,g,fl,b,r,W,g3,bC,bg] [1877531694,64145442,300,257906991,236543603,180366126,339803902,34871445,10988991,466142412,10865626,1010027184,417453300,867037476,1030021866,369772441,3],p [q,dF,t,K,d,j,l,c,M,bv,N,g,gA,b,r,bu,bg] [1340512826,718322111,1275337070,128290884,600,3367598421,590120318,360732252,273253131,69742890,21977982,932284824,32596878,2020054368,834906600,1762613002,6],p [q,t,K,eB,d,e,j,l,c,M,bv,N,g,b,r,W,bg] [1034375276,903993764,42763628,10865626,200,1545300482,186898176,1164541350,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2],p [z,q,K,g6,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [131343523,817062756,42763628,10865626,200,490179693,174578589,120244084,91084377,23247630,7325994,179418085,673351456,146958677,325968780,34743684,2],p [z,q,dF,K,dG,d,j,l,c,M,bv,N,g,b,r,bn,bg] [22687263,1034375276,162984390,42763628,10865626,200,218539043,283234849,120244084,91084377,23247630,7325994,288074345,673351456,255614937,578024984,2]]
@[reducible] def c25:List FQ.C:=[p [z,q,K,em,i,d,e,A,l,c,M,bv,N,b,W,bn,bg] [1212632088,3103125828,128290884,5432813,97378224,600,2289140598,560694528,1450993546,360732252,273253131,69742890,21977982,2020054368,217312520,1408106172,6],p [z,D,K,e8,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [136123578,6206251656,256581768,5432813,1200,2289140598,6819098150,721464504,546506262,139485780,43955964,1728446070,4040108736,1533689622,217312520,3250837384,12],p [z,q,K,i,d,j,l,c,M,bv,N,g,dZ,b,bu,bn,bg] [294327913,491093976,42763628,16025713,200,979132863,65922329,120244084,91084377,23247630,7325994,16433695,10865626,673351456,325968780,34743684,2],p [D,t,K,eB,d,e,j,l,c,M,bv,N,g,b,r,W,bg] [1034375276,903993764,42763628,10865626,200,1545300482,186898176,2198916626,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2],p [z,q,K,eJ,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [22687263,1034375276,42763628,10865626,200,381523433,65922329,120244084,91084377,23247630,7325994,288074345,673351456,255614937,108656260,469368724,2],p [z,q,K,dG,d,j,l,c,M,bv,N,g,dZ,b,r,bn,bg] [77015393,925719016,42763628,5432813,200,435851563,93086394,120244084,91084377,23247630,7325994,233746215,5432813,673351456,201286807,469368724,2],p [z,q,K,em,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [68061789,3103125828,128290884,5432813,600,1144570299,306423247,360732252,273253131,69742890,21977982,864223035,2020054368,766844811,217312520,1408106172,6],p [q,t,K,e8,d,e,j,l,c,M,bv,N,g,b,r,W,bg] [6206251656,3250837384,256581768,5432813,1200,6229427612,2425264176,3727560300,721464504,546506262,139485780,43955964,1864569648,4040108736,1669813200,217312520,12],p [q,dF,t,K,d,e,j,c,M,bv,N,g,gH,b,r,bn,bg] [1034375276,162984390,228405584,42763628,200,411436642,241226306,120244084,91084377,23247630,7325994,310761608,10865626,673351456,278302200,349619400,2],p [z,q,K,en,i,d,j,A,l,c,M,bv,N,dd,b,bu,bg] [12350102820,9691695200,1282908840,99970339,973782240,6000,35935968620,6054509160,9996600555,3607322520,2732531310,697428900,219779820,225998441,20200543680,19079578670,60],p [q,t,K,eJ,d,e,j,l,c,M,bv,N,g,b,r,W,bg] [1034375276,469368724,42763628,10865626,200,893362922,404210696,512603790,120244084,91084377,23247630,7325994,310761608,673351456,278302200,108656260,2],p [q,t,K,dG,d,e,j,l,c,M,bv,N,g,dd,b,r,bg] [11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,32596878,7406866016,3061324200,22],p [z,q,K,eK,i,d,j,A,l,c,M,bv,N,dd,b,bu,bg] [6233995100,9127005840,855272560,99970339,649188160,4000,22624374560,37525880,4165141895,2404881680,1821687540,464952600,146519880,117342181,13467029120,10387077870,40],p [q,t,K,em,d,e,j,l,c,M,bv,N,g,b,r,W,bg] [3103125828,1408106172,128290884,5432813,600,2680088766,1212632088,1646467630,360732252,273253131,69742890,21977982,932284824,2020054368,834906600,217312520,6],p [q,t,K,e9,d,e,j,l,c,M,bv,N,g,dd,b,r,bg] [11052159256,6032306044,470399908,86925008,2200,11239523522,4446317656,7431469980,1322684924,1001928147,255723930,80585934,3418377688,32596878,7406866016,3061324200,22],p [z,q,K,eL,i,d,j,l,c,M,bv,N,g,dd,b,bu,bg] [36404267210,56761441820,5131635360,99970339,3008003210,24000,132747137190,25990554760,14429290080,10930125240,2789715600,879119280,887125750,704053086,80802174720,60323060440,240],p [z,q,K,eB,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [131343523,1034375276,42763628,10865626,200,55554653,391891109,120244084,91084377,23247630,7325994,179418085,673351456,146958677,108656260,903993764,2],p [z,q,K,eM,i,d,j,A,l,c,M,bv,N,dd,b,bu,bg] [81041936300,118651075920,11118543280,99970339,8439446080,52000,292117462500,487836440,55646399720,31263461840,23681938020,6044383800,1904758440,1625418692,175071378560,134032308920,520],p [z,q,K,en,i,d,j,A,l,c,M,bv,N,de,b,bu,bg] [9161760145,9583068940,1069090700,45642209,811485200,5000,32583288995,2785439890,5505519950,3006102100,2277109425,581190750,183149850,225998441,16833786400,16276312960,50],p [z,q,t,K,g6,d,j,l,c,M,bv,N,g,b,r,W,bg] [96599839,817062756,34743684,42763628,10865626,200,524923377,174578589,120244084,91084377,23247630,7325994,214161769,673351456,181702361,325968780,2],p [D,t,K,dG,d,e,j,l,c,M,bv,N,g,de,b,r,bg] [5171876380,2890124920,213818140,38029691,1000,5553377210,2021053480,8631309475,601220420,455421885,116238150,36629970,1553808040,16298439,3366757280,1391511000,10],p [z,q,K,e8,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [136123578,6206251656,256581768,5432813,1200,2289140598,612846494,721464504,546506262,139485780,43955964,1728446070,4040108736,1533689622,217312520,3250837384,12],p [z,q,K,eK,i,d,j,A,l,c,M,bv,N,de,b,bu,bg] [4675496325,6845254380,641454420,45642209,486891120,3000,18728413635,28144410,2390467790,1803661260,1366265655,348714450,109889910,117342181,10100271840,8670374760,30],p [z,q,K,dG,d,j,l,c,M,bv,N,g,de,b,r,bn,bg] [113436315,5171876380,213818140,38029691,1000,1907617165,682744490,601220420,455421885,116238150,36629970,1440371725,16298439,3366757280,1278074685,2890124920,10]]
@[reducible] def c26:List FQ.C:=[p [z,q,K,e9,d,j,l,c,M,bv,N,g,de,b,r,bn,bg] [113436315,5171876380,213818140,38029691,1000,1907617165,682744490,601220420,455421885,116238150,36629970,1440371725,16298439,3366757280,1278074685,2890124920,10],p [z,q,K,eL,i,d,j,l,c,M,bv,N,g,de,b,bu,bg] [27596555860,41984370460,3848726520,45642209,2549357860,18000,111001215540,14799228830,10821967560,8197593930,2092286700,659339460,371988860,704053086,60601631040,51109404380,180],p [z,q,K,eM,i,d,j,A,l,c,M,bv,N,de,b,bu,bg] [62339951000,91270058400,8552725600,45642209,6491881600,40000,249712181800,375258800,32177185260,24048816800,18216875400,4649526000,1465198800,1625418692,134670291200,115604996800,400],p [q,t,K,dG,d,e,j,l,c,M,bv,N,g,de,b,r,bg] [5171876380,2890124920,213818140,38029691,1000,5553377210,2021053480,3459433095,601220420,455421885,116238150,36629970,1553808040,16298439,3366757280,1391511000,10],p [q,t,K,e8,d,j,l,c,M,bv,N,g,b,r,W,bn,bg] [6206251656,136123578,256581768,5432813,1200,2425264176,612846494,721464504,546506262,139485780,43955964,1864569648,4040108736,1669813200,217312520,3114713806,12],p [D,q,K,d,F,c,eb,eT,bv,dr,eh,d7,ww,b,B,bK,bg] [87038727,262822975,21381814,100,93449088,60122042,614843802,54328130,11623815,3662997,44723429,10865626,27232800,336675728,190013199,871414750,1],p [K,h,d,e,c,o,eT,bv,dr,eh,d7,b,hU,bA,x,eP,bg] [21381814,194759448,100,59211849,60122042,6808200,20287130,11623815,3662997,44723429,4057426,336675728,599086750,270187348,121079727,369473662,1],p [w,J,d2,f,e,o,bU,dp,g,eh,fR,fV,dt,b,r,x,bF] [252056204,2620720260,128290884,600,389695670,65193756,3212288260,69742890,932284824,797497037,2116625852,21977982,360732252,1767998164,834906600,3468891402,6],p [lY,w,J,b0,d2,gZ,h,f,o,lZ,dp,g,dt,b,es,x,bF] [1095662408,252056204,561211390,1669813200,128290884,19058087,57116982,600,65193756,21977982,69742890,97378224,360732252,1767998164,1020963444,313720124,6],p [du,bf,w,J,f,j,c,o,g,gq,gr,fw,b,r,B,bC,bF] [690847848,-38116174,126028102,252047204,300,382180151,180366126,32596878,466142412,34871445,10988991,64145442,883999082,417453300,863465091,676132775,3],p [du,bf,w,J,f,j,c,o,dC,gq,gr,fw,b,B,b2,bC,bF] [690847848,-38116174,126028102,252047204,300,382180151,180366126,32596878,48689112,34871445,10988991,64145442,883999082,863465091,932284824,676132775,3],p [du,bf,q,f,c,o,eb,d3,gq,gr,wC,fw,b,B,bK,x,bF] [230282616,29303976,436786710,100,60122042,10865626,469249118,310761608,11623815,3662997,16229704,21381814,336675728,103088191,126028102,141361857,1],p [du,bW,bf,w,q,i,f,c,o,dj,gq,gr,fw,b,b2,x,bF] [690847848,863465091,-38116174,126028102,252047204,48689112,300,180366126,32596878,1058312926,34871445,10988991,64145442,883999082,932284824,424085571,3],p [h6,du,wU,w,q,d2,i,f,bL,c,o,jl,b,B,b2,x,bF] [-19058087,1381695696,2116625852,252056204,504094408,128290884,97378224,600,69742890,360732252,65193756,21977982,1767998164,1726930182,1864569648,848171142,6],p [w,ha,bk,d2,h,y,i,f,bY,A,o,bU,g0,ef,dt,x,bV] [1557207073,2733545989,2348508518,288996960,1673549896,276600238,213062310,21970760,385037471,1943724204,142671695,5566825328,94011810,1191916445,1692212540,2090411220,5],p [w,ha,bk,d2,h,y,f,bY,o,bU,g,eh,g0,dt,r,x,bV] [7182361448,13794783424,5579901448,1155987840,8601265896,2059934108,87883040,8214881976,570686780,18453168688,1833750528,1191916445,376047240,6768850160,981501288,8361644880,20],p [w,ha,bk,d2,h,y,f,bY,o,bU,dC,g0,ef,dt,B,x,bV] [1557207073,2733545989,1700600450,288996960,1673549896,276600238,21970760,1032945539,142671695,5566825328,213062310,94011810,1191916445,1692212540,647908068,2090411220,5],p [w,q,bk,d2,f,o,bU,dC,eh,d7,fR,g0,dt,B,bA,x,bV] [3073456404,1270951564,380749055,693592704,52729824,266262257,22107727952,206750300,4163845723,76149811,13794783424,225628344,4061310096,6640082109,10340577965,4636237873,12],p [w,ha,bk,d2,h,y,f,bY,e,o,bU,dC,eh,g0,dt,x,bV] [7182361448,13794783424,6802401800,1155987840,8601265896,2059934108,87883040,6992381624,1222500352,570686780,18453168688,852249240,1191916445,376047240,6768850160,8361644880,20],p [bf,w,q,b0,h,i,f,U,c,o,bU,qh,ff,b,x1,x,bV] [-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,173398176,1015327524,85603017,4511604464,56407086,1724347928,380749055,1724347928,1254246732,3],p [bf,w,q,b0,h,i,f,c,o,bU,dp,f8,ff,b,x2,x,bV] [-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,1015327524,85603017,4511604464,56407086,173398176,1724347928,380749055,1724347928,1254246732,3],p [bf,w,q,b0,h,i,f,c,o,bU,f8,qj,ff,b,x3,x,bV] [-251634205,387615046,534861092,3061080810,64823579,127837386,13182456,1015327524,85603017,4511604464,173398176,56407086,1724347928,380749055,1724347928,1254246732,3],p [bf,gv,w,q,b0,h,i,f,o,fW,ff,dt,x5,b,x6,x,bV] [-251634205,56407086,387615046,534861092,3061080810,64823579,127837386,13182456,85603017,451274700,1724347928,1015327524,173398176,380749055,1268914322,1254246732,3],p [bf,eF,gv,w,b0,d5,h,f,o,fW,e2,d3,g,dD,hb,b,bV] [-251634205,-1015327524,56407086,387615046,379101480,1254246732,1138382698,13182456,85603017,451274700,1608420211,586028913,127837386,173398176,282035430,380749055,3]]
@[reducible] def c27:List FQ.C:=[p [eU,gv,d5,h,i,f,j,o,dm,d3,dD,hb,gg,b,B,bK,bV] [-225664384,112814172,2508493464,1621661667,255674772,26364912,2697717534,171206034,676885016,1051931463,346796352,564070860,135980841,1536728202,10292804172,1509805230,6],p [eU,bW,bf,gv,w,h,i,f,o,dj,dm,dD,hb,b,b2,x,bV] [-112832192,3595941902,-251634205,56407086,387615046,2978658343,127837386,13182456,85603017,3448695856,338442508,173398176,282035430,380749055,3061080810,1254246732,3],p [bf,gv,w,b0,d5,h,f,o,e2,d3,g,h5,dD,hb,dt,b,bV] [-251634205,56407086,387615046,379101480,1254246732,1138382698,13182456,85603017,1608420211,586028913,127837386,451274700,173398176,282035430,564052824,380749055,3],p [q8,bw,bk,f6,ed,y,i,f,U,e,c,o,bU,x7,g,x,bV] [411420657,-2794429296,1287011784,177363056,1507417512,1990349556,60246984,17576608,231197568,454812384,1353770032,114137356,2407808928,75209448,110202864,164911464,4],p [jk,bw,bk,ed,d2,y,i,f,bY,e,c,o,bU,ql,x8,x,bV] [411420657,-2971792352,1360480360,1507417512,231197568,1990349556,170449848,17576608,103894480,528280960,1353770032,114137356,2762535040,75209448,354726112,519637576,4],p [jk,bw,w,bk,d2,h,y,i,f,A,c,o,bU,ql,x9,x,bV] [258592589,-2054823944,1201761376,2054823944,231197568,2424385920,177275908,170449848,17576608,2083030752,1353770032,114137356,928598224,75209448,1173554568,498774408,4],p [q9,bw,bk,ed,h,y,i,f,U,e,c,o,bU,dp,g,x,bV] [1879740229,-13794783424,6612421976,7182361448,1418904448,9242295556,567279504,87883040,1155987840,1032520528,6768850160,570686780,11684318528,376047240,284969736,1179283432,20],p [h6,bw,bk,ed,d2,h,y,i,f,e,c,o,bU,xa,g,x,bV] [1879740229,-13794783424,6612421976,7182361448,1155987840,1418904448,9242295556,567279504,87883040,1032520528,6768850160,570686780,11684318528,376047240,284969736,1179283432,20],p [fb,du,bw,dq,dk,q,J,bk,b0,f,U,c,hc,d7,b,bj,bV] [-8203162563,40763933184,34459403812,14196080354,643724046,7612193154,1706404406,10690122086,827481882,158189472,2080778112,12183930288,676885032,383512158,9220369212,10230155876,36],p [fb,du,bw,q,f,U,e,c,hc,g,qm,hd,b,r,x,bj,bV] [-2738924637,13612175680,2034513344,1962661260,52729824,693592704,18270128176,4061310096,225628344,6122161620,322453004,171206034,3073456404,5610812076,4372080920,9142655564,12],p [fb,du,bw,dq,J,f,U,c,hc,g,eg,ju,b,r,x,bj,bV] [-2738924637,13612175680,8833550346,3515203562,1962661260,52729824,693592704,4061310096,225628344,6122161620,115685061,171206034,3073456404,5610812076,10081315864,5511766941,12],p [fb,du,bw,dq,q,J,f,U,e,c,hc,g,jv,jw,b,r,bV] [-1483661659,7581054720,11338769064,4569383268,697233648,10402616052,17576608,231197568,4237980252,1353770032,75209448,2040720540,2940067520,114137356,1024485468,1870270692,4],p [du,bw,dq,dk,q,bk,d2,i,f,e,c,xb,qa,b,x,bj,bV] [8133582592,5363708424,3034245812,342412068,8098574748,4081441080,693592704,511349544,52729824,5180875260,4061310096,225628344,1711688433,3073456404,1640329048,3396616944,12],p [du,bw,dq,dk,q,bk,d2,i,f,e,c,qg,qb,b,x,bj,bV] [8133582592,5363708424,3034245812,342412068,8098574748,4081441080,693592704,511349544,52729824,5180875260,4061310096,225628344,1711688433,3073456404,1640329048,3396616944,12],p [qc,bw,eF,dq,bk,ed,d2,h,y,i,f,o,jx,g,x,bj,bV] [-17698563680,-12559714950,-14214585336,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,7430011690,7275396645,42],p [eU,bw,dq,bk,ed,d2,h,y,i,f,o,jx,dm,g,x,bj,bV] [-12960368568,-12559714950,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,4738195112,133802208,7430011690,7275396645,42],p [bw,dq,bk,ed,d2,h,y,i,f,o,jx,g,qd,h5,x,bj,bV] [-12559714950,2941392479,14195842308,7188050079,2427574464,18459761106,3619002744,1655921196,184554384,1198442238,789699204,133802208,3483978344,14214585336,7430011690,7275396645,42],p [dw,z,D,q,b9,i,e,F,bs,be,b1,xc,b,bp,xd,bq,b8] [-958665433,648329498,2103652866,468055752,108729018,404531384,515129984,811176848,63192902,67421864,346709651,18635400,840628120,2103684866,2103684866,628484541,2],p [dc,D,fy,d8,b9,i,e,j,F,bs,be,b1,xh,b,bu,bq,b8] [-1051842433,247659816,174359910,4976773912,217458036,809062768,2376608380,2937862726,1622353696,126385804,134843728,1766453498,55906200,1681256240,907781820,1435504078,4],p [dw,D,dE,b9,jy,i,e,j,l,F,bs,be,b1,b,bp,bq,b8] [-1051842433,1155441636,5325493732,217458036,55906200,809062768,3981829840,1296658996,3772280640,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4],p [dw,z,q,dE,b9,gx,i,e,j,F,bs,be,b1,b,bp,bq,b8] [-1051842433,737532996,1155441636,3089245732,217458036,55906200,809062768,2102523832,1677250000,1622353696,126385804,134843728,1028920502,1681256240,559062000,697971082,4],p [dc,q,fy,d8,b9,g1,i,e,j,l,F,bs,be,b1,b,bq,b8] [-1051842433,1155441636,838593000,3648307732,217458036,55906200,809062768,1745581840,1576189996,939653004,1622353696,126385804,134843728,1766453498,1681256240,1435504078,4],p [dw,q,dE,b9,gy,i,e,j,F,bs,be,b1,b,bp,bC,bq,b8] [-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,1863604000,1622353696,126385804,134843728,1766453498,1681256240,372708000,551178996,1435504078,4],p [dw,z,q,dE,b9,hf,i,e,j,F,bs,be,b1,b,bp,bq,b8] [-1051842433,178470996,1155441636,3461953732,217458036,4658850,809062768,1729815832,2236312000,1622353696,126385804,134843728,1587982502,1681256240,186354000,1257033082,4]]
@[reducible] def c28:List FQ.C:=[p [dc,d8,b9,jz,i,j,l,F,bs,be,b1,fh,b,fj,bu,bq,b8] [-10518424330,37632047210,2174580360,409967091,8090627680,36075422680,3836229025,16223536960,1263858040,1348437280,17664534980,149094909,16812562400,3695297390,8572518180,14355040780,40],p [dc,z,d8,b9,jA,i,j,F,bs,be,b1,fh,b,bu,da,bq,b8] [-10518424330,8603715340,24928660960,2174580360,409967091,8090627680,35671049160,16223536960,1263858040,1348437280,9060819640,149094909,16812562400,8572518180,8462783705,5751325440,40],p [dc,z,d8,b9,jB,i,j,F,bs,be,b1,fh,b,bu,da,bq,b8] [-21036848660,17207430680,49857321920,4349160720,409967091,16181255360,63142756500,32447073920,2527716080,2696874560,18121639280,708156909,33625124800,8945694540,18975402865,11502650880,80],p [dc,z,d8,b9,jC,i,j,F,bs,be,b1,fh,b,bu,da,bq,b8] [-68369758145,64123491530,153836954420,14134772340,409967091,52589079920,219562806810,105452990240,8215077260,8764842320,50695985840,1174100454,109281655600,51621697260,51933340900,29184273540,260],p [dc,z,d8,b9,jD,i,j,F,bs,be,b1,fh,b,bu,da,bq,b8] [-147257940620,120452014760,349001253440,30444125040,409967091,113268787520,482996004600,227129517440,17694012560,18878121920,126851474960,2907262908,235375873600,103616570880,122578642780,80518556160,560],p [dw,q,dE,b9,jy,i,e,j,l,F,bs,be,b1,b,bp,bq,b8] [-1051842433,1155441636,5325493732,217458036,55906200,809062768,3981829840,1296658996,2616839004,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4],p [dw,q,dE,b9,gx,jE,i,j,F,bs,be,b1,b,bp,da,bq,b8] [-5259212165,5149750340,14191312980,1087290180,248158108,31372892,4045313840,12701372820,8111768480,631929020,674218640,8832267490,8406281200,3422767840,4942580660,7177520390,20],p [dc,q,d8,b9,g1,i,e,j,F,bs,be,b1,fh,b,da,bq,b8] [-1051842433,596379636,3089245732,217458036,27953100,809062768,68395840,2973844996,1622353696,126385804,134843728,1766453498,27953100,1681256240,877298496,1435504078,4],p [dw,q,dE,b9,gy,i,e,j,F,bs,be,b1,b,bp,da,bq,b8] [-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,372708000,551178996,1435504078,4],p [dw,q,dE,b9,hf,i,e,j,F,bs,be,b1,b,bp,da,bq,b8] [-1051842433,1155441636,3461953732,217458036,4658850,809062768,1372873840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,186354000,178470996,1435504078,4],p [dc,z,d8,b9,h,i,e,A,F,o,bs,be,fh,b,l6,x,b8] [-1051842433,3532906996,852997732,217458036,1639868364,809062768,2065334196,3532906996,1622353696,330949420,126385804,134843728,55906200,1681256240,1677186000,838529000,4],p [dc,z,D,fy,d8,b9,i,e,F,o,bs,be,b1,xj,b,fj,b8] [-1051842433,1576189996,1155441636,838593000,2492802096,217458036,809062768,2586950560,1622353696,140685918,126385804,134843728,190263502,55906200,1681256240,1155505636,4],p [dc,d8,b9,jz,i,e,j,l,F,bs,be,b1,fz,b,bu,bq,b8] [-21036848660,88618485560,4349160720,969029091,16181255360,23726884100,72150845360,27736120095,32447073920,2527716080,2696874560,35329069960,149094909,33625124800,21617883630,28710081560,80],p [dw,D,dE,b9,gx,i,e,j,l,F,bs,be,b1,b,bp,bq,b8] [-1051842433,1155441636,3089245732,217458036,55906200,809062768,627457840,2414782996,417908640,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4],p [dc,D,d8,b9,g1,i,e,j,l,F,bs,be,b1,fz,b,bq,b8] [-11570266763,11032671996,38454199052,2392038396,447249600,8899690448,14169842240,26562612956,12144332040,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,15790544858,44],p [dw,D,dE,b9,gy,i,e,j,l,F,bs,be,b1,b,bp,bq,b8] [-1051842433,1155441636,3089245732,217458036,9317700,809062768,627457840,2414782996,604262640,1622353696,126385804,134843728,1766453498,1681256240,372708000,1435504078,4],p [dw,D,dE,b9,hf,i,e,j,l,F,bs,be,b1,b,bp,bq,b8] [-1051842433,1155441636,3461953732,217458036,4658850,809062768,1372873840,2414782996,976970640,1622353696,126385804,134843728,1766453498,1681256240,186354000,1435504078,4],p [dc,z,d8,b9,jA,xl,i,j,F,bs,be,b1,b,bu,bC,bq,b8] [-10518424330,8603715340,24928660960,2174580360,409967091,149094909,8090627680,30935638180,16223536960,1263858040,1348437280,9060819640,16812562400,8572518180,4735410980,5751325440,40],p [dw,D,q,dE,b9,gx,i,e,j,F,bs,be,b1,b,bp,bq,b8] [-1051842433,737532996,417908640,3089245732,217458036,55906200,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,559062000,1435504078,4],p [dc,q,d8,b9,g1,i,e,j,F,bs,be,b1,fz,b,fj,bq,b8] [-11570266763,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,1111660044,15790544858,44],p [dw,D,q,dE,b9,gy,i,e,j,F,bs,be,b1,b,bp,bq,b8] [-1051842433,551178996,604262640,3089245732,217458036,9317700,809062768,627457840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,372708000,1435504078,4],p [dw,D,q,dE,b9,hf,i,e,j,F,bs,be,b1,b,bp,bq,b8] [-1051842433,178470996,976970640,3461953732,217458036,4658850,809062768,1372873840,2414782996,1622353696,126385804,134843728,1766453498,1681256240,186354000,1435504078,4],p [dc,q,d8,b9,jB,i,e,j,F,bs,be,b1,fz,b,fj,bq,b8] [-11570266763,11032671996,37342539008,2392038396,447249600,8899690448,11946522152,26562612956,17845890656,1390243844,1483281008,19430988478,167718600,18493818640,1111660044,15790544858,44],p [dc,z,d8,b9,jC,i,j,F,bs,be,b1,fz,b,bu,bC,bq,b8] [-131480304125,126927023570,292227680180,27182254500,969029091,101132846000,371134684070,202794212000,15798225500,16855466000,93879663680,1174100454,210157030000,132689199960,69164566780,52510986180,500]]
@[reducible] def c29:List FQ.C:=[p [dc,z,d8,b9,jD,i,j,F,bs,be,b1,fz,b,bu,bC,bq,b8] [-273479032580,223696598840,648145184960,56539089360,969029091,210356319680,789790278140,421811960960,32860309040,35059369280,235581310640,2907262908,437126622400,271342196280,157041094540,149534461440,1040],p [dc,d8,b9,jz,i,e,j,l,F,bs,be,b1,fk,b,bu,bq,b8] [-5259212165,21657638360,1087290180,229832697,4045313840,5186246480,19031677400,5877941085,8111768480,631929020,674218640,8832267490,49698303,8406281200,5777208180,7177520390,20],p [dw,z,D,dE,b9,jE,i,e,j,A,F,o,bs,be,b,bp,b8] [-1051842433,2936463360,37317636,852997732,217458036,55906200,809062768,909764560,596443636,2340019724,1622353696,330949420,126385804,134843728,1681256240,1677186000,4],p [dc,D,d8,b9,g1,i,e,j,l,F,bs,be,b1,fk,b,bq,b8] [-1051842433,1155441636,3648307732,217458036,39134340,809062768,1745581840,2414782996,1340360940,1622353696,126385804,134843728,1766453498,16771860,1681256240,1435504078,4],p [dc,z,d8,b9,jA,i,j,F,bs,be,b1,fk,b,bu,bC,bq,b8] [-5259212165,4301857670,12464330480,1087290180,229832697,4045313840,15716310605,8111768480,631929020,674218640,4530409820,49698303,8406281200,5777208180,3610163065,2875662720,20],p [dw,D,dE,b9,jy,i,j,l,F,bs,be,b1,b,bp,hg,bq,b8] [-1051842433,1155441636,3334578812,217458036,55906200,809062768,1296658996,1781365720,1622353696,126385804,134843728,1766453498,1681256240,559062000,1990914920,1435504078,4],p [dw,z,D,dE,b9,jE,i,e,A,F,o,bs,be,b,bp,hg,b8] [-1051842433,3532906996,37317636,256554096,217458036,55906200,809062768,909764560,3532906996,1622353696,330949420,126385804,134843728,1681256240,1677186000,596443636,4],p [dc,q,d8,b9,g1,i,e,j,F,bs,be,b1,fk,b,fj,bq,b8] [-1051842433,1155441636,3463388428,217458036,39134340,809062768,1375743232,2414782996,1622353696,126385804,134843728,1766453498,16771860,1681256240,184919304,1435504078,4],p [dw,z,q,dE,b9,gy,i,e,A,F,o,bs,be,b,bp,hg,b8] [-1051842433,2414782996,1155441636,1225641732,217458036,9317700,809062768,1729815832,1296658996,1622353696,330949420,126385804,134843728,1681256240,372708000,1863604000,4],p [dc,q,d8,b9,jB,i,e,j,F,bs,be,b1,fk,b,fj,bq,b8] [-1051842433,1155441636,3463388428,217458036,39134340,809062768,1375743232,2414782996,1622353696,126385804,134843728,1766453498,16771860,1681256240,184919304,1435504078,4],p [dc,z,d8,b9,jC,i,j,F,bs,be,b1,fk,b,bu,bC,bq,b8] [-99925031135,95525257550,223032317300,20658513420,689498091,76860962960,292864084070,154123601120,12006651380,12810154160,72287824760,1174100454,159719342800,109766955420,60548953840,40847629860,380],p [dw,z,q,dE,b9,gx,i,e,A,F,o,bs,be,b,bp,hg,b8] [-1051842433,2414782996,1155441636,1411995732,217458036,55906200,809062768,2102523832,1296658996,1622353696,330949420,126385804,134843728,1681256240,559062000,1677250000,4],p [dc,z,d8,b9,jD,i,j,F,bs,be,b1,fk,b,bu,bC,bq,b8] [-210368486600,172074306800,498573219200,43491607200,689498091,161812553600,633249078140,324470739200,25277160800,26968745600,181216392800,2907262908,336251248000,231088327200,139809868660,115026508800,800],p [dc,hh,z,bk,d8,b9,i,e,j,l,F,bs,be,d3,qp,b,b8] [-1378304073,29075045,61894424,442761820,7284263572,217458036,809062768,8428602552,1073235723,2284955088,1622353696,126385804,134843728,626729569,82737355,1681256240,4],p [dc,hh,z,D,q,b9,e,F,dv,bs,he,qq,qr,b,fj,bC,b8] [-4629380818,422662335,11095145118,17213250027,1530933119,1304748216,695621822,9734122176,4854376608,758314824,809062368,422662335,82737355,10087537440,21017595042,4292730888,24],p [hh,z,D,q,b9,i,e,F,bs,he,xm,qq,qr,b,fj,bC,b8] [422662335,11095145118,17213250027,1530933119,1304748216,4854376608,695621822,9734122176,758314824,809062368,4629380818,422662335,82737355,10087537440,21017595042,4292730888,24],p [ey,hh,D,eY,hj,fy,b9,d9,i,F,be,b1,b,B,x,bq,b8] [5931906427,335437200,2277889976,3201058132,25922372240,13128904720,652374108,379157412,2427188304,4867061088,404531184,5299360494,1842710588,5037303276,13898567008,4306512234,12],p [ey,eY,hj,fy,b9,d9,h,i,F,be,b1,fh,b,B,x,bq,b8] [5931906427,2530183732,31289367440,13128904720,652374108,379157412,2418230824,2427188304,4867061088,404531184,5299360494,167718600,2513584988,9998690852,15673301184,4306512234,12],p [ey,eY,hj,fy,b9,d9,h,i,F,be,b1,fz,b,B,x,bq,b8] [6910264927,3089245732,34084677440,10333594720,652374108,379157412,1300106824,2427188304,4867061088,404531184,5299360494,167718600,1954522988,7762442852,15673301184,4306512234,12],p [ey,eY,hj,fy,b9,d9,h,i,F,be,b1,fk,b,B,x,bq,b8] [7050030427,3648307732,33525615440,10892656720,652374108,379157412,181982824,2427188304,4867061088,404531184,5299360494,167718600,1395460988,5526194852,15673301184,4306512234,12],p [ey,b9,d9,h,i,F,eb,eT,be,gz,qp,b,B,bK,x,xu,b8] [139765500,54364509,31596451,382013991,202265692,405588424,1566270684,139765500,33710932,324164749,27953100,420314060,1676618815,2169966433,912060933,29075045,1],p [xA,q,b0,d9,h,d,c,o,dv,dx,qv,eZ,b,bK,x,bR] [33710932,1286172499,390446316,54364509,1120396941,202265692,27953100,82737355,1354136556,31596451,883226749,405588424,420314060,492780433,300625632,1],p [dY,q,b0,d9,xD,d,c,o,dv,dx,e4,b1,qv,eZ,b,x,bR] [1971121732,1989306696,10245632156,652374108,492780433,2427188304,335437200,816303844,20191882136,379157412,404531184,176544416,12569842720,4867061088,3072646988,3607507584,12],p [qx,qy,dY,J,b0,h,d,f,c,dv,dx,e4,b1,eZ,b,qz,bR] [-492780433,7229421968,1971121732,3621914384,8613024468,14202450408,2427188304,652374108,335437200,392617448,379157412,404531184,992848260,4867061088,3072646988,5340420752,12]]
@[reducible] def c30:List FQ.C:=[p [ez,fm,dY,d5,h,d,F,c,o,xQ,e2,d3,b1,xR,xS,b,bR] [4907432196,-985560866,985560866,1803753792,2064081365,1213594152,2433530544,167718600,171053634,202265592,3058734713,1422432855,325370496,189578706,326187054,1536323494,6],p [bG,e6,D,t,bc,d,e,l,c,o,bx,bl,g,fg,b,r,ba] [-3085602523,1352458630,56485443542,15035995408,159371580,661361780,81409513186,68657635212,1341281628,88384916,73109164,110226896,1352458630,1352458630,2076644696,1099622686,4],p [bG,z,D,bc,i,d,e,j,A,c,bx,bl,fl,b,W,g3,ba] [-1121308880,1255144190,1796571441,119528685,189626958,496021335,445918942,110656885,481600435,1005961221,54831873,82670172,22096229,1557483522,2127887136,2459330571,3],p [bG,D,t,bc,d,e,j,l,c,bx,bl,g,gA,b,r,bu,ba] [-822609843,1069654848,4162956588,159371580,661361780,3363797692,1821068100,1237311358,1341281628,73109164,110226896,1352458630,44192458,2076644696,1099622686,441924580,4],p [bG,D,t,bc,eB,d,e,j,l,c,bx,bl,g,b,r,W,ba] [-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,937218940,3667896548,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4],p [bG,D,t,bc,eJ,d,e,j,l,c,bx,bl,g,b,r,W,ba] [-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,1821068100,1016349068,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4],p [bG,D,dF,t,bc,dG,d,e,j,l,c,bx,bl,g,b,r,ba] [-822609843,1511579428,662886870,2837182848,159371580,44192458,661361780,2038023952,1158181230,2342122808,1341281628,73109164,110226896,1352458630,2076644696,1099622686,4],p [bG,D,t,bc,em,d,e,j,l,c,bx,bl,g,b,r,W,ba] [-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,5463204300,3490971784,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,12],p [bG,D,t,bc,e8,d,e,j,l,c,bx,bl,g,b,r,W,ba] [-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10926408600,8749641888,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,24],p [bG,z,t,bc,h,i,d,j,A,c,bx,bl,dZ,b,bu,da,ba] [-822609843,1946400638,627559948,159371580,698043472,252835944,661361780,3410064102,1187884016,1341281628,73109164,110226896,44192458,2076644696,1325773740,1421339492,4],p [bG,q,t,bc,eB,d,e,j,l,c,bx,bl,g,b,r,W,ba] [-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,937218940,2156317120,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,4],p [bG,q,t,bc,eJ,d,e,j,c,bx,bl,g,b,r,W,da,ba] [-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,1821068100,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,495230360,4],p [bG,q,t,bc,dG,d,e,j,c,bx,bl,g,dZ,b,r,da,ba] [-822609843,1069654848,2395258268,159371580,22096229,661361780,712250212,2262992680,1341281628,73109164,110226896,1352458630,22096229,2076644696,1099622686,605711505,4],p [bG,q,t,bc,em,d,e,j,c,bx,bl,g,b,r,W,da,ba] [-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,5463204300,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,1043766500,12],p [bG,q,t,bc,e8,d,e,j,c,bx,bl,g,b,r,W,da,ba] [-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10926408600,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,319834680,24],p [bG,z,t,bc,h,i,d,e,A,c,bx,bl,dZ,b,l6,x,ba] [-822609843,2704917260,627559948,159371580,698043472,252835944,661361780,1517033244,2704917260,1341281628,73109164,110226896,44192458,2076644696,1325773740,662822870,4],p [bG,D,dF,t,bc,d,e,j,l,c,bx,bl,g,gH,b,r,ba] [-822609843,1511579428,662886870,2837182848,159371580,661361780,2038023952,1158181230,353462198,1341281628,73109164,110226896,1352458630,44192458,2076644696,1099622686,4],p [bG,bc,en,d,j,c,bx,bl,g,dd,b,r,bu,B,bC,bn,ba] [-4113049215,796857900,154108862,3306808900,6760287380,6706408140,365545820,551134480,6762293150,66853428,10383223480,5498113430,6889362860,28821783100,13041601600,12792371580,20],p [bG,D,t,bc,eB,d,e,l,c,bx,bl,g,b,r,W,bC,ba] [-822609843,1511579428,4162956588,159371580,44192458,661361780,3805722272,4605115488,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,937218940,4],p [bG,D,t,bc,eJ,d,e,l,c,bx,bl,g,b,r,W,bC,ba] [-822609843,1511579428,2395258268,159371580,44192458,661361780,1154174792,2837417168,1341281628,73109164,110226896,1352458630,2076644696,1099622686,441924580,1821068100,4],p [bG,q,t,bc,dG,d,e,j,l,c,bx,bl,g,dd,b,r,ba] [-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,20031749100,1844221610,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,44],p [bG,D,t,bc,em,d,e,l,c,bx,bl,g,b,r,W,bC,ba] [-2467829529,4534738284,7185774804,478114740,22096229,1984085340,3462524376,8954176084,4023844884,219327492,330680688,4057375890,6229934088,3298868058,883849160,5463204300,12],p [bG,q,t,bc,e8,d,e,j,c,bx,bl,g,b,r,W,bC,ba] [-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,10606573920,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,319834680,24],p [bG,bc,eK,d,j,c,bx,bl,g,dd,b,r,bu,B,bC,bn,ba] [-4113049215,796857900,154108862,3306808900,6760287380,6706408140,365545820,551134480,6762293150,66853428,10383223480,5498113430,6889362860,25739605860,16123778840,6628017100,20]]
@[reducible] def c31:List FQ.C:=[p [bG,D,t,bc,dG,d,e,l,c,bx,bl,g,dd,b,r,bC,ba] [-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,37177570678,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,20031749100,44],p [bG,D,t,bc,e8,d,e,l,c,bx,bl,g,b,r,W,bC,ba] [-4935659058,9069476568,16139247928,956229480,22096229,3968170680,10460445392,19676050488,8047689768,438654984,661361376,8114751780,12459868176,6597736116,883849160,10926408600,24],p [bG,D,t,bc,e9,d,e,l,c,bx,bl,g,dd,b,r,bC,ba] [-9048708273,15301599968,29883237588,1753087380,353539664,7274979580,18440942252,37177570678,14754097908,804200804,1212495856,14877044930,132577374,22843091656,12095849546,20031749100,44],p [bG,bc,eL,d,j,c,bx,bl,g,dd,b,r,bu,B,bC,bn,ba] [-102826230375,19921447500,616435448,82670222500,174400994670,167660203500,9138645500,13778362000,169057328750,1825444562,259580587000,137452835750,170692982880,643490146500,394618483590,153371718540,500],p [bG,bc,eM,d,j,c,bx,bl,g,dd,b,r,bu,B,bC,bn,ba] [-53469639795,10359152700,154108862,42988515700,87113191630,87183305820,4752095660,7164748240,87909810950,1023203426,134981905240,71475474590,88020628560,334614876180,207297491990,86164222300,260],p [bG,g5,bW,dN,bc,h,i,d,F,c,dj,bx,bl,dd,b,b2,ba] [-822609843,3535396640,5147921172,3995300078,159371580,1325603420,252835944,661361780,1140138372,1341281628,7751723008,73109164,110226896,44192458,2076644696,2704917260,4],p [bG,z,bc,en,h,i,d,j,A,l,c,bx,bl,b,W,eP,ba] [-822609843,3015885166,159371580,44192458,2651377160,252835944,661361780,2084290362,3326853072,1009245698,1341281628,73109164,110226896,2076644696,441924580,4162956588,4],p [bG,z,bc,eK,h,i,d,e,j,A,c,bx,bl,b,W,eP,ba] [-822609843,2890488628,159371580,44192458,883678840,252835944,661361780,633056084,1325837740,3076059996,1341281628,73109164,110226896,2076644696,441924580,2395258268,4],p [bG,z,bc,e9,h,i,d,bY,j,A,l,c,bx,bl,b,eP,ba] [-822609843,2573960586,159371580,44192458,1325603420,252835944,661361780,1325773740,758516622,2443003912,567321118,1341281628,73109164,110226896,2076644696,4162956588,4],p [bG,z,bc,eL,h,i,d,e,j,A,c,bx,bl,b,W,eP,ba] [-2467829529,8229541304,478114740,22096229,2651036520,758507832,1984085340,1015319092,4419437800,8344330828,4023844884,219327492,330680688,6229934088,883849160,7185774804,12],p [bG,z,bc,eM,h,i,d,e,j,A,c,bx,bl,b,W,eP,ba] [-4935659058,16459082608,956229480,22096229,7069771360,1517015664,3968170680,2030638184,10606573920,16688661656,8047689768,438654984,661361376,12459868176,883849160,16139247928,24],p [bG,z,bc,en,i,d,j,A,l,c,bx,bl,de,b,bu,bn,ba] [-4113049215,14188046790,796857900,131824386,1264179720,3306808900,7396600270,14851507280,143643770,6706408140,365545820,551134480,89137904,10383223480,7557897140,11900992540,20],p [bG,D,t,bc,dG,d,e,j,l,c,bx,bl,g,de,b,r,ba] [-4113049215,7557897140,14185914240,796857900,154673603,3306808900,10190119760,9105340500,8727623125,6706408140,365545820,551134480,6762293150,66288687,10383223480,5498113430,20],p [bG,z,bc,eK,i,d,e,j,A,c,bx,bl,de,b,bu,bn,ba] [-4113049215,16680890740,796857900,131824386,1264179720,3306808900,7622175620,7540244040,19837195180,6706408140,365545820,551134480,89137904,10383223480,7557897140,6628017100,20],p [bG,D,t,bc,e9,d,e,j,l,c,bx,bl,g,de,b,r,ba] [-4113049215,7557897140,14185914240,796857900,154673603,3306808900,10190119760,9105340500,8727623125,6706408140,365545820,551134480,6762293150,66288687,10383223480,5498113430,20],p [bG,z,bc,eL,i,d,e,j,A,c,bx,bl,de,b,bu,bn,ba] [-78147935085,312323070550,15140300100,395473158,24019414680,62829369100,135593629760,147878490270,367679001400,127421754660,6945370580,10471555120,1825444562,197281246120,143600045660,118022861740,380],p [bG,z,bc,eM,i,d,e,j,A,c,bx,bl,de,b,bu,bn,ba] [-82260984300,332299570940,15937158000,197736579,25283594400,66136178000,149807024680,152123124660,394107415880,134128162800,7310916400,11022689600,2046406852,207664469600,151157942800,132560342000,400],p [bG,dk,z,q,t,bc,d,bY,e,j,l,c,bx,bl,d7,b,ba] [-1063126983,25175930,1036413700,170795274,5606059428,159371580,661361780,341220860,8307820358,303620120,2767431620,1341281628,73109164,110226896,63208986,2076644696,4],p [bG,dk,z,D,bk,t,bc,e,j,l,c,dJ,bx,hx,jT,b,ba] [-1199188838,113560846,2660993963,6072538612,113560846,5649728088,318743160,12511701216,1030417453,6064296773,2682563256,1322723560,146218328,220453792,21069662,4153289392,8],p [dk,z,D,bk,t,bc,d,e,j,l,c,bx,hx,yp,jT,b,ba] [113560846,2660993963,6072538612,113560846,5649728088,318743160,1322723560,12511701216,1030417453,6064296773,2682563256,146218328,220453792,1199188838,21069662,4153289392,8],p [e7,w,f7,dF,bc,df,h,d,c,o,bl,g,b,r,B,x,ba] [1475576403,503803036,6417440592,3208720296,159371580,73109164,2174080584,661361780,1341281628,88384916,110226896,1352458630,1572841660,1099622686,3132709028,4216262368,4],p [e7,w,f7,dF,bc,df,h,d,c,bl,g,dZ,b,r,B,x,ba] [2268605177,976666844,12056746078,5034042734,239057370,109663746,35071442,992042670,2011922442,165340344,2028687945,66288687,2138300200,1649434029,3815214382,5992950117,6],p [e7,D,w,f7,dF,bc,df,d,c,bl,g,dd,b,r,B,x,ba] [5310578369,813706276,2395258268,26323115056,7858462568,478114740,219327492,1984085340,4023844884,330680688,4057375890,132577374,3834675820,3298868058,5049024168,11172193958,12],p [e7,D,w,f7,dF,bc,df,d,c,bl,g,de,b,r,B,x,ba] [903509919,282925906,472863808,4313531746,1383397858,79685790,36554582,330680890,670640814,55113448,676229315,22096229,565458540,549811343,399579448,1714724133,2]]
@[reducible] def c32:List FQ.C:=[p [e7,bc,df,h,d,c,eb,eT,bl,gB,d7,b,t2,B,bK,x,ba] [219545797,79685790,36554582,304829278,330680890,670640814,2496717984,220962290,55113448,468609470,44192458,1038322348,50351860,2573960586,3407252034,1418559424,2],p [w,q,b0,df,gZ,f,o,dJ,dK,eC,g,ef,f0,b,bA,x,d1] [503803036,1034639712,2098069316,159371580,128783745,661361780,88384916,5248528964,73109164,110226896,252835944,3208720296,1341281628,1572841660,101176056,1141482536,4],p [qN,qP,w,J,b0,h,i,f,U,o,dK,eC,g,f0,b,es,d1] [-128783745,2039808668,503803036,898326132,2234382896,3072406716,17568762,661361780,159371580,88384916,73109164,110226896,235267182,1341281628,1572841660,1168911628,4],p [fq,bf,d5,h,i,f,j,c,o,qS,d3,qT,qU,b,B,bK,d1] [627548314,-2832986,285370634,125695551,63208986,165340445,384355479,335320407,22096229,27556724,6503202,18277291,39842895,519161174,1286980293,377852277,1],p [fq,bW,bf,w,h,i,f,c,o,dj,qS,qT,qU,b,b2,x,d1] [627548314,783177257,-128783745,125950759,543520146,63208986,165340445,335320407,22096229,802180074,27556724,18277291,39842895,393210415,676229315,285370634,1],p [b6,e6,z,t,bZ,d,bY,e,j,l,c,o,b7,bS,d7,b,bT] [-21294116247,1637623540,18616138135,143505861508,2524734422,8600,5680582225,178200232906,3979726605,288458274316,13457892750,1386550093,2217124634,3666542060,808591737,8934067774,86],p [b6,e6,w,q,bZ,d,e,l,c,o,b7,bS,g,r,W,g3,bT] [-7127011131,1261680498,415538036,48848488784,117429508,400,43717907608,6873573170,625948500,102099620,103122076,170536840,1053911480,903475808,16136005082,17397685580,4],p [b6,e6,t,bZ,d,e,j,l,c,b7,bS,g,gA,b,r,W,bT] [-10236690397,12741944,69107687604,1233009834,4200,56171215248,665736992,130725417629,6572459250,1082781798,1790636820,11066070540,536023005,4363149378,9486495984,5347488106,42],p [b6,e6,t,bZ,en,d,j,l,c,b7,bS,g,b,r,W,bn,bT] [-10236690397,12741944,41022079980,1233009834,536023005,4200,665736992,126760845230,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,28085607624,42],p [b6,e6,t,bZ,eK,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-10236690397,12741944,47666767404,1233009834,536023005,4200,24009834948,11386197092,122685072554,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,42],p [b6,e6,t,bZ,e9,d,e,j,l,c,b7,bS,g,dZ,b,r,bT] [-312326943765,4210994070,1459020367580,36696721250,7906349578,125000,795311572660,492145695300,3652498880785,195608906250,32225648750,53292762500,329347337500,8046716047,129855636250,282336190000,1250],p [b6,e6,t,bZ,eL,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-20473380794,25483888,95333534808,2466019668,178674335,8400,48019669896,22772394184,248943631808,13144918500,2165563596,3581273640,22132141080,8726298756,18972991968,7121489512,84],p [b6,e6,t,bZ,eM,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-40946761588,50967776,204961016416,4932039336,178674335,16800,124627233392,45544788368,512181210416,26289837000,4331127192,7162547280,44264282160,17452597512,37945983936,7096005624,168],p [b6,e6,dF,t,bZ,d,e,j,l,c,b7,bS,g,gH,b,r,bT] [-10236690397,12741944,8046716047,53014255510,1233009834,4200,34704811160,3339481045,114631985535,6572459250,1082781798,1790636820,11066070540,536023005,4363149378,9486495984,42],p [b6,e6,t,bZ,en,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-10236690397,12741944,69107687604,1233009834,536023005,4200,56171215248,665736992,154846452854,6572459250,1082781798,1790636820,11066070540,4363149378,9486495984,5347488106,42],p [b6,e6,t,bZ,e9,d,e,j,l,c,b7,bS,g,dd,b,r,bT] [-1131262175525,5230349590,5700160808380,135337507970,42741473931,461000,3571696465460,1242107141720,14390638319470,721405646250,118848192590,196543708100,1214632980700,16093432094,478907586490,1041255868720,4610],p [b6,e6,t,bZ,e9,d,e,j,l,c,b7,bS,g,de,b,r,bT] [-511834519850,637097200,2650712775500,61650491700,18754434203,210000,1735240558000,569309854600,6575548815885,328622962500,54139089900,89531841000,553303527000,8046716047,218157468900,474324799200,2100],p [b6,dk,bk,t,bZ,h,d,e,j,l,c,b7,bS,d3,d7,b,bT] [-483534171,32245351,126267646,3267278608,58714754,7541471,200,3264458202,305308920,6199492590,312974250,51561038,85268420,243531976,18804459,207769018,2],p [b6,z,q,bk,t,bZ,d,e,l,c,b7,bS,d7,fl,fg,b,bT] [-1579583917,304480920,20668083,662879610,10369989168,176144262,600,11843387889,19535602736,938922750,154683114,255805260,56413377,32245351,102867540,623307054,6],p [b6,z,q,b0,bZ,i,d,A,l,c,b7,bS,fl,b,W,g3,bT] [-3283292029,1630240140,1455042636,5473577064,176144262,225653508,600,5572322904,10303328198,938922750,154683114,255805260,51049810,623307054,7553442018,8319189168,6],p [b6,t,bZ,h,d,e,j,l,c,b7,bS,g,gA,b,r,W,bT] [-486247929,3283561156,58714754,25483888,200,2660257552,32915280,6217132017,312974250,51561038,85268420,526955740,25524905,207769018,451737904,255249050,2],p [b6,t,bZ,en,h,d,j,l,c,b7,bS,g,b,r,W,bn,bT] [-486247929,1953432380,58714754,25524905,25483888,200,32915280,6035623966,312974250,51561038,85268420,526955740,207769018,451737904,255249050,1330128776,2],p [b6,t,bZ,eK,h,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-486247929,2262564956,58714754,25524905,25483888,200,1128763252,543413380,5834258442,312974250,51561038,85268420,526955740,207769018,451737904,255249050,2],p [b6,t,bZ,e9,h,d,e,j,l,c,b7,bS,g,dZ,b,r,bT] [-972495858,4525129912,117429508,25524905,561465876,400,2257526504,1597324860,11540892359,625948500,103122076,170536840,1053911480,25524905,415538036,903475808,4]]
@[reducible] def c33:List FQ.C:=[p [b6,t,bZ,eL,h,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-2917487574,13575389736,352288524,25524905,152903328,1200,6772579512,3260480280,35516048752,1877845500,309366228,511610520,3161734440,1246614108,2710427424,1020996200,12],p [b6,t,bZ,eM,h,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-5834975148,29192771872,704577048,25524905,305806656,2400,17629143824,6520960560,73074089904,3755691000,618732456,1023221040,6323468880,2493228216,5420854848,1020996200,24],p [b6,dF,t,bZ,d,bY,e,j,l,c,b7,bS,g,gH,b,r,bT] [-486247929,370131631,2543297894,58714754,200,25483888,1690229128,122313973,5476868755,312974250,51561038,85268420,526955740,25524905,207769018,451737904,2],p [b6,t,bZ,en,h,d,e,j,l,c,b7,bS,g,b,r,W,bT] [-486247929,3283561156,58714754,25524905,25483888,200,2660257552,32915280,7365752742,312974250,51561038,85268420,526955740,207769018,451737904,255249050,2],p [b6,t,bZ,e9,h,d,e,j,l,c,b7,bS,g,dd,b,r,bT] [-5348727219,26930206916,645862294,204199240,1046069918,2200,16500380572,5977547180,68388452187,3442716750,567171418,937952620,5796513140,76574715,2285459198,4969116944,22],p [b6,g5,bW,bZ,h,i,d,l,c,dj,b7,bS,dd,b,b2,fX,bT] [-486247929,2041992400,3396366660,58714754,2543297894,75217836,200,2933570861,312974250,4847970736,51561038,85268420,25524905,207769018,1053911480,220572556,2],p [b6,t,bZ,e9,h,d,e,j,l,c,b7,bS,g,de,b,r,bT] [-972495858,5035628012,117429508,35734867,50967776,400,3278522704,1086826760,12510838749,625948500,103122076,170536840,1053911480,15314943,415538036,903475808,4],p [b6,g5,bW,bZ,h,i,d,l,c,dj,b7,bS,de,b,b2,fX,bT] [-486247929,1786743350,3396366660,58714754,2543297894,75217836,200,2933570861,312974250,4847970736,51561038,85268420,25524905,207769018,1053911480,731070656,2],p [b6,dk,z,bk,t,bZ,i,e,j,l,c,o,bD,b7,gd,b,bT] [-13659505893,1863277048,19864181248,1863277048,97698199384,2524734422,3234366948,90944271932,18000904200,240081350128,13457892750,331864782,8600,2217124634,3666542060,8934067774,86],p [e6,q,t,bZ,d,e,l,c,o,b7,gS,hS,g,fg,b,r,bT] [526955740,20795819772,7021624256,58714754,200,31442701624,10354526332,312974250,51049810,51561038,85268420,1284910359,526955740,526955740,207769018,451737904,2],p [q,t,bZ,d,bY,e,j,l,c,b7,gS,hS,g,fl,b,r,bT] [2220789786,8319189168,176144262,600,765747150,8670068142,98745840,16992277226,938922750,154683114,255805260,1203494737,1580867220,51049810,623307054,1355213712,6],p [dk,z,t,bZ,h,d,bY,e,j,l,c,b7,gS,hS,d7,b,bT] [32245351,432933445,3267278608,58714754,251073447,200,126267646,4004057446,115907451,6632426035,312974250,51561038,85268420,483534171,18804459,207769018,2],p [rG,w,J,bE,h,y,f,l,o,bD,bX,g,ef,dA,bK,bA,bh] [42634210,243498830,724188010,29357377,989256473,139614321,100,678790158,25524905,1246825943,25780519,37608918,770454570,156487125,145536938,306200966,1],p [w,J,bE,h,y,f,l,o,bD,bX,dl,g,rH,ef,dA,bA,bh] [1752066856,3180832556,176144262,4480169458,1128759802,600,5237036452,153149430,8063103410,154683114,255805260,225653508,183036791,4913801296,938922750,2710427424,6],p [fL,w,J,h,y,f,U,l,o,bD,bX,dl,g,ef,dA,bA,bh] [183036791,1752066856,3180832556,4480169458,1128759802,600,176144262,5237036452,153149430,8063103410,154683114,255805260,225653508,4913801296,938922750,2710427424,6],p [bt,w,J,d5,h,y,i,f,A,l,c,o,FJ,db,FK,ln,bh] [1351710966,692996637,1590416278,2456900648,2240084729,381343110,112826754,300,876033428,5075418874,469461375,76574715,77341557,183036791,88072131,127902630,3],p [eQ,bt,lq,w,J,f3,y,i,f,U,e,c,o,eR,FW,b2,bh] [-2072427619,5406843864,19581607396,13258138516,16835738016,309366228,12011524408,451307016,1200,352288524,49490092120,1877845500,306298860,511610520,29262014412,6323468880,12],p [f4,bt,J,bE,h,i,f,bL,l,c,o,eS,gU,b,b2,J3,bh] [-230998879,901140644,3396366660,58714754,7011710564,75217836,200,51561038,2215568012,312974250,51049810,85268420,2805978336,207769018,1053911480,1752066856,2],p [f4,bt,w,J,bE,y,i,f,bL,e,c,o,eS,gU,lu,b2,bh] [-3013419029,3604562576,15365961476,30805432740,234859016,14534885404,300871344,800,206244152,78683812004,1251897000,204199240,341073680,19581607396,39089617004,4215645920,8],p [f4,bt,rV,J4,w,J,bE,h,i,f,bL,c,o,eS,b,b2,bh] [470495705,901140644,2510773174,1201514061,147602581,2805956336,58714754,6126095078,75217836,200,51561038,312974250,51049810,85268420,60166437,1053911480,2],p [t3,Jp,w,bk,h,y,i,f,bY,e,o,bD,b7,jU,dA,x,br] [445918605,7515120018,6791377116,2746287640,8094939792,5505513351,551072310,1500,4768832378,4374594469,383837880,11507594436,555431325,566745453,2156825880,2011276035,15],p [dk,j1,q,J,bk,b0,h,i,f,b7,Js,Jt,dA,b,es,gC,br] [25589192,212057720,1100839122,103561843,25589192,472489952,2223349838,36738154,100,37028755,29727907,150590870,143788392,85724251,234843040,1164337726,1],p [dk,j1,q,J,bk,b0,h,i,f,fN,b7,dg,dA,b,es,gC,br] [25589192,212057720,1100839122,103561843,25589192,472489952,2223349838,36738154,100,29727907,37028755,150590870,143788392,85724251,234843040,1164337726,1],p [w,q,b0,bE,h,y,i,f,c,o,bD,t4,db,ff,Ju,x,br] [596474916,30598055,1647772584,111086265,647570011,339302163,110214462,300,431365176,76767576,3874185716,89183721,260792506,1252520003,1252520003,402255207,3]]
@[reducible] def c34:List FQ.C:=[p [w,q,b0,h,y,i,f,U,c,o,bD,t5,db,ff,Jv,x,br] [596474916,30598055,1647772584,647570011,339302163,110214462,300,111086265,431365176,76767576,3874185716,89183721,260792506,1252520003,1252520003,402255207,3],p [w,q,b0,h,y,i,f,c,o,bD,t6,db,lx,ff,Jw,x,br] [596474916,30598055,1647772584,647570011,339302163,110214462,300,431365176,76767576,3874185716,111086265,260792506,89183721,1252520003,1252520003,402255207,3],p [tb,w,b0,d5,h,y,f,o,gT,e2,d3,g,db,ff,dA,tc,br] [89183721,596474916,6219603,402255207,1453047474,339302163,300,76767576,810020592,836075518,509434425,110214462,260792506,378637428,431365176,111086265,3],p [fL,bw,w,J,bk,f6,ed,y,i,f,e,c,o,bD,b7,td,br] [1167378091,-3411625591,1214595479,1508600121,1098515056,2027887919,2313110535,5326471043,220428924,600,6503058579,862730352,153535152,4551462590,222172530,178367442,6],p [hV,bw,tg,ed,h,y,i,f,e,c,o,bD,b7,gS,rS,b2,br] [229808739,-857267422,830344918,857267422,366806464,1543086342,73476308,200,24109470,287576784,51178384,957271980,74057510,59455814,589097284,1098515056,2],p [hV,bt,bw,w,J,bk,h,y,f,l,c,o,b7,gS,rT,g,br] [209693123,184331856,-475781220,1015861162,568214459,475781220,3214445201,758688409,300,741601640,431365176,76767576,111086265,89183721,1712071306,110214462,3],p [eQ,bw,w,bk,ed,bE,y,i,f,e,A,c,o,bD,bS,rU,br] [1167378091,-5439513510,2723195600,4635003096,804510414,222172530,3817870922,220428924,600,8530946498,10609464120,862730352,153535152,8607238428,178367442,4055775838,6],p [eQ,bt,bw,lq,bE,h,i,f,c,o,bS,lz,b,tn,B,b2,br] [-99412486,2093166276,857267422,2129707303,37028755,1812213825,36738154,100,143788392,25589192,29727907,134085069,85724251,857267422,1702480109,549257528,1],p [eQ,bw,tp,w,bE,h,y,i,f,e,c,o,bD,bS,lz,b2,br] [1135582443,-4205569598,4205569598,4259414606,370287550,6201136942,3402172096,367381540,1000,12857334,1437883920,255891920,4624824876,297279070,1340850690,5492575280,10],p [eQ,bw,w,bE,h,y,f,e,c,o,dC,eT,bD,bS,bA,x,br] [634833756,-2505040006,2263792372,185143775,2698313264,1835171117,500,542768943,718941960,127945960,183690770,2505040006,3116922852,148639535,2746287640,670425345,5],p [eQ,g5,bW,bw,w,bE,h,y,i,f,c,o,bD,bS,b2,x,br] [634833756,-2505040006,-542768943,-2505040006,2263792372,185143775,2698313264,1835171117,183690770,500,718941960,127945960,3116922852,148639535,2746287640,670425345,5],p [f4,bw,w,h,y,f,U,e,c,o,dC,eT,bD,gd,bA,x,br] [634833756,-2505040006,2263792372,2698313264,1835171117,500,185143775,542768943,718941960,127945960,183690770,2505040006,3116922852,148639535,2746287640,670425345,5],p [f4,g5,bW,bw,w,h,y,i,f,U,c,o,bD,gd,b2,x,br] [634833756,-2505040006,-542768943,-2505040006,2263792372,2698313264,1835171117,183690770,500,185143775,718941960,127945960,3116922852,148639535,2746287640,670425345,5],p [dq,bk,f,bY,e,c,bD,b7,e1,dg,d7,tq,hZ,b,x,bj,br] [647876099,424602836,300,1902863341,24028589813,431365176,1455610100,111086265,89183721,1065913218,76767576,196855842,10952692356,257172753,10323233584,7177856826,3],p [bt,bw,dq,dk,q,J,bk,f,c,b7,e1,tr,dg,b,B,bj,br] [2570768228,2950338186,1116450610,76767576,44217224,790962979,475781220,300,431365176,111086265,89183721,110214462,451772610,257172753,1625778936,542674992,3],p [bt,bw,J,f,e,c,b7,e1,ea,eg,dg,d7,gV,b,j0,b2,br] [7289966432,127945960,5278808809,100,3576328700,143788392,37028755,29727907,1957226378,1663860770,1868962123,25589192,65618614,85724251,6054630868,424602836,1],p [gW,bt,bw,gX,h,f,l,c,b7,e1,ea,d7,gV,b,B,b2,br] [421727679,1269046704,255891920,4529345964,6080990082,200,574452998,287576784,74057510,59455814,586731216,51178384,131237228,171448502,3404960218,849205672,2],p [bt,bw,dk,J,f,e,c,b7,e1,ea,eg,dg,d7,b,j0,b2,br] [75168498864,997237536,262474456,55982462468,1600,28742780724,2300614272,592460080,475646512,23572625596,16778980220,18387327211,146952616,1371588016,59209009452,7318594288,16],p [gW,bt,bw,dk,gX,h,f,l,c,b7,e1,ea,d7,b,B,b2,br] [323299758,1006572248,124654692,32809307,3085736456,3489054829,200,705690226,287576784,74057510,59455814,849205672,18369077,171448502,3404960218,914824286,2],p [bt,bw,dq,dk,f,c,eT,b7,e1,dg,d7,ts,hX,b,B,bA,br] [165737997320,306012133538,125107641133,752757816,14300,20561740056,84596030877,5295111965,4251090701,44786467530,2906496640,6372430538,121218717282,12258567893,243454655587,62223721180,143],p [bt,bw,dq,dk,ty,ls,f,c,b7,e1,dg,d7,hX,b,B,bA,br] [46086663364,46502204138,15042461258,775822059,806636746,28198676959,3500,5032593720,1296006425,1040476745,6229077738,119799661,11724304207,3000348785,59586803815,18026016870,35],p [bt,bw,dk,h,f,l,c,b7,e1,gU,eg,dg,d7,b,B,bA,br] [17375807064,623273460,164046535,2016591865,1000,12785660498,1437883920,370287550,297279070,7331764816,3085736456,2240671780,91845385,857242510,17024801090,4574121430,10],p [bw,tG,f,bY,e,c,bD,b7,e1,g,dg,hZ,b,r,x,bj,br] [-954946403,25589192,100,954946403,5546375191,143788392,1531261374,37028755,29727907,274628764,99412486,3172849103,85724251,237890610,3306934172,1812213825,1],p [bt,bw,lC,h,f,l,c,b7,e1,ea,g,dg,hd,b,r,B,br] [1875628654,748498611,620552651,1274840793,100,159280539,143788392,37028755,29727907,913918259,274628764,227358446,12794596,85724251,237890610,1702480109,1]]
@[reducible] def c35:List FQ.C:=[p [bt,g5,bW,bw,h,i,f,c,b7,e1,dg,hd,b,b2,x,bj,br] [3799049444,947739694,-5994864521,1331577574,1048946167,110214462,300,431365176,111086265,89183721,682075338,38383788,257172753,1647772584,402255207,2775576212,3],p [bt,bw,dq,h,f,c,b7,e1,ea,g,eg,dg,ju,b,r,B,br] [5213526774,6138290123,2216691321,134941964,400,575153568,148115020,118911628,222191273,1098515056,72296521,909433784,51178384,342897004,951562440,7833488116,4],p [bt,bw,dq,J,h,f,l,c,b7,e1,g,dg,jv,jw,b,r,br] [1948728268,2685984550,950468066,1702480109,125916704,100,430836176,143788392,37028755,29727907,274628764,355304406,293365608,25589192,85724251,237890610,1],p [bt,bw,dq,dk,J,bk,b0,h,f,c,fN,b7,gY,d7,b,bj,br] [67435004808,72804097280,24654821770,885851289,20779904728,4526044714,11122121580,27143456085,5400,7764573168,1605306978,1999552770,12099627612,495965079,4629109554,13876463716,54],p [bt,bw,dq,lC,h,f,c,fN,b7,g,gY,qm,hd,b,r,bj,br] [3799049444,2468965022,568693724,308176819,717560111,300,431365176,89183721,111086265,823886292,682075338,70869151,38383788,257172753,713671830,1259142794,3],p [bt,bw,b0,h,i,f,A,c,fN,b7,eg,gY,ju,b,x,bj,br] [3799049444,-383837880,1994600923,101206473,110214462,300,346828339,431365176,89183721,111086265,857707727,682075338,38383788,257172753,222191273,970128791,3],p [bt,bw,dq,J,h,f,l,c,fN,b7,g,gY,jv,jw,b,r,br] [1948728268,2685984550,950468066,1702480109,125916704,100,430836176,143788392,29727907,37028755,274628764,355304406,293365608,25589192,85724251,237890610,1],p [rY,eF,dq,w,bk,ed,h,y,i,f,e,l,o,b7,bS,bj,br] [-270050868,-431365176,243644997,414797453,549257528,181677463,2209399508,520979626,110214462,300,957226937,23067253,76767576,111086265,89183721,782377518,3],p [gf,bw,w,bk,ed,h,y,i,f,e,l,o,b7,bS,dm,rZ,br] [-10788652476,-7515120018,2022544738,2746287640,4768832378,3326107414,10274345729,551072310,1500,4374594469,2757556343,383837880,555431325,445918605,718941960,1904501268,15],p [tK,gf,bw,dq,w,bk,bE,h,y,i,f,l,o,bS,dm,bj,br] [-7231939923,32509747408,40414482936,22259614760,14166916122,26364361344,5332140720,123492212832,1822623978,5290294176,14400,2951364824,3684843648,4280818608,6901842816,40531277466,144],p [gf,bw,dq,dk,J,bk,b0,f,b7,bS,t0,dm,g,b,x,bj,br] [2283191444,2589053978,935808506,76767576,654538099,295139116,541926312,300,111086265,89183721,451772610,143788392,110214462,257172753,44217224,903959200,3],p [bw,dq,w,bk,ed,h,y,i,f,l,o,b7,bS,t1,dA,bj,br] [1914453874,2906386913,2361152687,4394060224,2410646641,15760742190,5125063945,881715696,2400,2098991898,614140608,888690120,713469768,2160406944,1290514464,4344566270,24]]
@[reducible] def c36:List FQ.C:=[p [w,fP,O,b0,dP,h,i,f,A,o,dQ,dB,fQ,ef,eE,b,x,bP] [1437648257,1951381866,1951381866,787851436,291766705,1147495431,210152165,500,2035694979,141362390,5777830842,119589735,68475430,2141186580,1172762880,212820073,1867510095,5],p [w,fP,O,dP,h,y,f,bB,o,dQ,dB,g,fK,fQ,eE,r,x,bP] [3731771146,6472187628,2052568076,583533410,4433580272,430834486,1000,4419619552,282724780,8129763156,239179470,1527449941,1070593290,136950860,2345525760,1107145611,3735020190,10],p [w,fP,O,dP,h,f,bB,o,dC,dQ,dB,fQ,ef,eE,b,B,x,bP] [4312944771,5854145598,4606302055,875300115,3442486293,1500,1247843543,424087170,630456495,17333492526,358769205,205426290,6423559740,3518288640,638460219,3611397851,5602530285,15],p [w,q,O,dP,f,o,dC,dQ,dB,fK,dV,fR,fQ,eE,B,bA,x,bP] [6601873320,1834296628,863280695,1167066820,2000,392793421,149984104,33518693320,478358940,7534676270,172656139,21573958760,273901720,4691051520,4854234717,14108804745,6606759685,20],p [w,fP,O,dP,h,y,f,bB,e,o,dC,dQ,dB,fK,fQ,eE,x,bP] [5597656719,9708281442,4606302055,875300115,6650370408,646251729,1500,5101979387,1527449941,424087170,630456495,12194644734,358769205,1605889935,205426290,3518288640,5602530285,15],p [bf,w,q,b0,j3,h,f,U,c,o,dQ,lH,g,dS,b,tS,x,bP] [-47876838,157437527,231015613,837199545,23917947,70238326,100,58353341,234552576,28272478,1441382090,13695086,42030433,539348969,172656139,539348969,373502019,1],p [bf,w,q,b0,h,f,bL,c,o,dQ,j4,h0,g,dS,b,tU,x,bP] [-47876838,157437527,231015613,837199545,70238326,100,23917947,234552576,28272478,1441382090,13695086,58353341,42030433,539348969,172656139,539348969,373502019,1],p [bf,w,q,b0,h,f,c,o,dQ,lJ,h0,g,lK,dS,b,tW,x,bP] [-47876838,157437527,231015613,837199545,70238326,100,234552576,28272478,1441382090,23917947,58353341,42030433,13695086,539348969,172656139,539348969,373502019,1],p [bf,gh,w,q,b0,h,f,o,j5,g,dS,eE,w0,gj,b,w1,x,bP] [-47876838,13695086,157437527,231015613,837199545,70238326,100,28272478,121525662,42030433,539348969,234552576,58353341,23917947,172656139,388602251,373502019,1],p [bf,eF,gh,w,b0,d5,h,f,o,j5,e2,d3,g,dD,dW,gj,b,bP] [-95753676,-469105152,27390172,314875054,121520846,747004038,685900161,200,56544956,243051324,1007454735,402937103,84060866,116706682,184786754,47835894,345312278,2],p [j7,bf,gh,h,i,f,j,o,dm,d3,dD,dW,gg,gj,b,B,bC,bP] [-86682940,-95753676,27390172,599705837,84060866,200,331693900,56544956,156368384,921260411,116706682,184786754,157437527,47835894,660187332,3395930532,747004038,2],p [j7,bW,bf,gh,w,h,i,f,o,dj,dm,dD,dW,gj,b,b2,x,bP] [-43341470,1068215158,-47876838,13695086,157437527,917920651,42030433,100,28272478,1078697938,78184192,58353341,92393377,23917947,172656139,921260411,373502019,1],p [bf,gh,w,b0,d5,h,f,o,e2,d3,g,lP,dD,dW,eE,gj,b,bP] [-95753676,27390172,314875054,121520846,747004038,685900161,200,56544956,1007454735,402937103,84060866,243051324,116706682,184786754,226053828,47835894,345312278,2],p [w6,V,w,O,f6,ds,y,i,f,U,e,c,o,dQ,dB,w7,g,bP] [1290519028,-7906337170,275525180,3424312942,698560082,4482024228,5278449644,113272143,1200,700240092,2078927382,2814630912,339269736,7220508908,287015364,164341032,391093053,12],p [w8,V,w,O,ds,dP,h,y,f,e,c,o,dQ,w9,dB,g,x,bP] [959005843,-6472187628,50248668,2790665150,3681522478,583533410,752057794,4112356964,1000,738097074,2345525760,282724780,5784237396,136950860,239179470,420304330,53497712,10],p [wa,V,w,O,ds,j3,h,y,f,U,e,c,o,dQ,j4,g,x,bP] [959005843,-6472187628,50248668,2790665150,3681522478,239179470,752057794,4112356964,1000,583533410,738097074,2345525760,282724780,5784237396,136950860,420304330,53497712,10],p [j8,et,gl,bW,V,dn,J,dP,h,i,f,bL,c,j9,wl,b,b2,bP] [-147232929,2339178420,783309839,-388140326,811582317,28272478,2086105592,58353341,2442454479,42030433,100,23917947,234552576,13695086,2431335133,330093666,921260411,1],p [j8,V,w,b0,dP,h,y,f,bL,c,o,dC,ft,dQ,j9,bA,x,bP] [959005843,-6472187628,3731771146,2052568076,583533410,4433580272,430834486,1000,239179470,2345525760,282724780,420304330,6472187628,5784237396,136950860,7160036034,3735020190,10],p [gm,et,V,bQ,dn,q,J,O,b0,f,U,c,gn,dB,dV,b,bj,bP] [-8326576620,41998066200,37670801918,14780008483,639535311,7466295609,3864840595,9200128327,1782250845,3600,2100720276,8443892736,493023096,861046092,378273897,11883371976,9703308550,36],p [gm,et,V,q,f,U,e,c,gn,dB,g,ja,fu,b,r,x,bj,bP] [-1392302178,7023887876,1363902580,1543956504,600,350120046,9259661252,1407315456,82170516,143507682,2763781233,515728240,84817434,1980561996,2511598635,1209555634,4346942026,6],p [gm,et,V,bQ,J,f,U,c,gn,dB,g,eg,gp,b,r,x,bj,bP] [-1392302178,7023887876,3086971398,1311715246,1543956504,600,350120046,1407315456,82170516,143507682,2763781233,450180837,84817434,1980561996,2511598635,4965589058,2585045943,6],p [gm,et,V,bQ,q,J,f,U,e,c,gn,dB,g,fT,fU,b,r,bP] [-746825506,3849161452,5614393784,2202913422,335814046,4994778886,200,116706682,1934662400,469105152,27390172,47835894,921260411,1277071262,56544956,660187332,837199545,2],p [gm,et,V,bQ,J,f,U,e,c,gn,dB,g,fT,fU,b,r,x,bP] [-746825506,3849161452,5614393784,2202913422,5330592932,200,116706682,1934662400,469105152,27390172,47835894,921260411,1277071262,56544956,660187332,837199545,335814046,2],p [et,V,bQ,dn,q,O,dP,i,f,bB,c,dB,wn,wp,b,x,bj,bP] [2154864994,1979124280,987856231,84817434,2350144703,921260411,175060023,126091299,300,148001436,703657728,71753841,41085258,441698787,990280998,47832392,455622671,3]]
@[reducible] def c37:List FQ.C:=[p [et,V,bQ,dn,q,O,dP,i,f,bB,c,lG,dB,wq,b,x,bj,bP] [2154864994,1979124280,987856231,84817434,2350144703,921260411,175060023,126091299,300,148001436,703657728,41085258,71753841,441698787,990280998,47832392,455622671,3],p [wr,V,eF,bQ,O,ds,dP,h,y,i,f,o,dB,jb,g,x,bj,bP] [-1809039196,-1463781684,-1407315456,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,208968747,710195666,1032890142,6],p [j7,V,bQ,O,ds,dP,h,y,i,f,o,dB,jb,dm,g,x,bj,bP] [-1339934044,-1463781684,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,469105152,208968747,710195666,1032890142,6],p [V,bQ,O,ds,dP,h,y,i,f,o,dB,jb,g,ws,lP,x,bj,bP] [-1463781684,442560772,1703208324,1088255676,350120046,2663741064,195949356,43213851,600,169634868,143507682,82170516,208968747,401723740,1407315456,710195666,1032890142,6],p [w,J,fP,d2,f,bB,e,o,bU,dp,g,fV,ef,dt,b,r,x,bF] [383924096,1662301772,521631778,106909070,500,521631778,498623651,54328130,1981397846,58119075,776904020,18314985,894468580,300610210,1299454544,695755500,2369111057,5],p [fv,w,J,O,d2,i,f,bB,o,bU,dp,g,lv,fV,dt,b,x,bF] [357787432,94051648,515785988,187757222,42763628,3333633,200,170030210,21731252,375253716,23247630,29125775,327688692,7325994,120244084,579299808,798509702,2],p [w,q,fP,O,d2,f,bB,e,o,bU,dC,dp,fV,ef,dt,b,x,bF] [1151772288,4986905316,1564895334,1553808040,320727210,1500,11087294,3049678993,162984390,5944193538,243445560,174357225,54944955,2683405740,901830630,3898363632,2120427855,15],p [w,q,O,d2,f,e,o,bU,dp,eh,dV,fR,fV,dt,b,bA,x,bF] [738947324,2425963812,121722780,128290884,600,2264226482,40849200,3212288260,69742890,797497037,24344556,2116625852,21977982,360732252,1281107044,1255955748,726448362,6],p [fv,w,q,O,d2,f,bB,o,bU,dC,dp,fV,dt,b,B,bK,x,bF] [536681148,141077472,773678982,146917262,64145442,300,389763886,32596878,562880574,48689112,34871445,10988991,180366126,868949712,134718571,491533038,424085571,3],p [bf,w,q,jg,f,U,e,c,o,bU,q0,g,dS,b,q1,bA,x,bF] [-38116174,126028102,1310360130,34871445,300,64145442,194847835,180366126,32596878,1425778004,10988991,48689112,529156463,883999082,529156463,834906600,424085571,3],p [bf,w,q,f,bL,e,c,o,bU,jh,f8,g,dS,b,q2,bA,x,bF] [-38116174,126028102,1310360130,300,34871445,194847835,180366126,32596878,1425778004,10988991,64145442,48689112,529156463,883999082,529156463,834906600,424085571,3],p [bf,w,q,f,e,c,o,bU,q3,f8,g,q4,dS,b,q5,bA,x,bF] [-38116174,126028102,1310360130,300,194847835,180366126,32596878,1425778004,34871445,64145442,48689112,10988991,529156463,883999082,529156463,834906600,424085571,3],p [du,bf,q,f,c,eb,ft,d3,gq,gr,fw,dV,b,q6,B,bK,x,bF] [230282616,246616496,349861702,100,60122042,762758490,54328130,93449088,11623815,3662997,21381814,10865626,336675728,27232800,190013199,777965662,87033727,1],p [bf,f9,w,q,f,e,o,fW,g,dS,dt,q7,fa,b,wG,bA,x,bF] [-38116174,10988991,126028102,1310360130,300,194847835,32596878,105365646,48689112,529156463,180366126,64145442,34871445,883999082,375194621,834906600,424085571,3],p [bf,eF,f9,w,q,J,d5,f,o,fW,e2,g,dD,dW,fa,b,bC,bF] [-76232348,-360732252,21977982,252056204,934011389,1239896219,1669813200,600,65193756,210731292,28558491,97378224,128290884,179632800,69742890,1767998164,418254161,6],p [eU,bf,f9,w,J,f,j,o,dm,g,dD,dW,fa,b,r,B,bC,bF] [-45243604,-38116174,10988991,126028102,252047204,300,382180151,32596878,60122042,466142412,64145442,89816400,34871445,883999082,417453300,863465091,676132775,3],p [eU,bf,f9,w,J,f,j,o,dC,dm,dD,dW,fa,b,B,b2,bC,bF] [-45243604,-38116174,10988991,126028102,252047204,300,382180151,32596878,48689112,60122042,64145442,89816400,34871445,883999082,863465091,932284824,676132775,3],p [eU,bf,wM,f9,q,f,o,eb,dm,d3,dD,dW,fa,b,B,bK,x,bF] [-45243604,87911928,48689112,10988991,1310360130,300,32596878,1310369130,60122042,932284824,64145442,89816400,34871445,1010027184,309264573,378084306,424085571,3],p [eU,bW,bf,f9,w,q,i,f,o,dj,dm,dD,dW,fa,b,b2,x,bF] [-45243604,863465091,-38116174,10988991,126028102,252047204,48689112,300,32596878,1058312926,60122042,64145442,89816400,34871445,883999082,932284824,424085571,3],p [bf,f9,w,q,J,d5,f,o,e2,g,h5,dD,dW,dt,fa,b,bC,bF] [-76232348,21977982,252056204,934011389,1239896219,1669813200,600,65193756,28558491,97378224,210731292,128290884,179632800,150000960,69742890,1767998164,418254161,6],p [q8,V,w,q,J,O,f6,ds,f,U,e,c,o,bU,dp,wQ,g,bF] [134346153,-493469824,57481408,705615554,25211310,185534800,350723268,307935024,200,42763628,1298277590,120244084,21731252,526374416,23247630,7325994,32459408,2],p [jk,V,q,O,ds,d2,i,f,e,c,o,bU,wR,dp,g,b,x,bF] [321007497,-2116625852,2251241248,990990228,1125635624,213818140,94974342,1000,2346024962,601220420,108656260,1930425544,36629970,116238150,67322698,1115486032,287982946,10],p [q9,V,q,O,ds,jg,i,f,U,e,c,o,bU,jh,g,b,x,bF] [321007497,-2116625852,2251241248,990990228,1125635624,116238150,94974342,1000,213818140,2346024962,601220420,108656260,1930425544,36629970,67322698,1115486032,287982946,10],p [h6,gl,bW,V,w,q,d2,i,f,bL,c,o,bU,jl,b,b2,x,bF] [321007497,-2116625852,-1355034734,-2116625852,1125635624,2251241248,213818140,162297040,1000,116238150,601220420,108656260,1930425544,36629970,2241121656,3107616080,1413618570,10]]
@[reducible] def c38:List FQ.C:=[p [h6,V,w,q,d2,f,bL,e,c,o,bU,dC,ft,jl,b,bA,x,bF] [321007497,-2116625852,1125635624,2251241248,213818140,1000,116238150,1355034734,601220420,108656260,1930425544,162297040,2116625852,36629970,2241121656,3107616080,1413618570,10],p [fb,du,V,bQ,dn,q,J,O,f,U,e,c,h7,dp,dV,b,bj,bF] [-470230149,2376862792,2248356076,875386264,40849200,2992816498,189787102,540374696,600,128290884,2318434074,360732252,21977982,69742890,24344556,2020054368,458676296,6],p [fb,du,V,q,f,U,bB,e,c,h7,dp,g,ja,fu,b,r,bj,bF] [-157018323,793753944,166594356,1117799037,200,42763628,83423761,1694311216,120244084,7325994,23247630,310761608,141361857,10865626,673351456,278302200,378725031,2],p [fb,du,V,bQ,J,f,U,c,ej,h7,dp,g,gp,b,r,x,bj,bF] [-471054969,2381261832,2151286764,825751848,2133314512,600,128290884,360732252,484905658,21977982,69742890,932284824,32596878,2020054368,834906600,4914325900,560694528,6],p [fb,du,V,bQ,q,J,f,U,e,c,h7,dp,g,fT,fU,b,r,bF] [-797023749,4119761992,5880426060,2255696456,2908232602,5227907642,600,128290884,4896890838,360732252,21977982,69742890,932284824,1212632088,65193756,2020054368,834906600,6],p [du,V,bQ,dn,q,O,d2,i,f,e,c,dp,wV,qa,b,x,bj,bF] [1338161736,1047357980,534562480,65193756,4115811580,621523216,128290884,97378224,600,3462628206,360732252,69742890,21977982,275473701,2020054368,248414906,491135704,6],p [du,V,bQ,dn,q,O,d2,i,f,e,c,lZ,dp,qb,b,x,bj,bF] [1338161736,1047357980,534562480,65193756,4115811580,621523216,128290884,97378224,600,3462628206,360732252,21977982,69742890,275473701,2020054368,248414906,491135704,6],p [qc,V,eF,bQ,q,O,ds,d2,i,f,bB,e,o,dp,jm,b,x,bF] [-491763588,-114348522,-360732252,321007497,1543349247,621523216,290172378,128290884,97378224,600,165675419,86312569,65193756,69742890,21977982,1439709612,236991267,6],p [eU,V,bQ,q,O,ds,d2,i,f,bB,e,o,dp,jm,dm,b,x,bF] [-371519504,-114348522,321007497,1543349247,621523216,290172378,128290884,97378224,600,165675419,86312569,65193756,69742890,21977982,120244084,1439709612,236991267,6],p [V,bQ,q,O,ds,d2,f,e,o,dp,jm,g,qd,h5,b,x,bj,bF] [-95922832,15068877,218792502,92767400,48362063,21381814,100,272592233,10865626,11623815,3662997,16229704,21838556,60122042,239951602,77930917,76864745,1],p [bf,w,bk,h,i,f,U,bY,e,c,o,bU,qh,db,fe,q1,x,bV] [849773175,1280606835,1700600450,2150316474,213062310,21970760,288996960,1748095406,305625088,1692212540,142671695,2921079632,94011810,514983527,862173964,862173964,2090411220,5],p [bf,w,bk,h,i,f,bY,e,c,o,bU,dp,f8,db,fe,q2,x,bV] [849773175,1280606835,1700600450,2150316474,213062310,21970760,1748095406,305625088,1692212540,142671695,2921079632,94011810,288996960,514983527,862173964,862173964,2090411220,5],p [bf,w,bk,h,i,f,bY,e,c,o,bU,f8,db,fe,qj,q5,x,bV] [849773175,1280606835,1700600450,2150316474,213062310,21970760,1748095406,305625088,1692212540,142671695,2921079632,288996960,514983527,862173964,94011810,862173964,2090411220,5],p [bf,x4,w,bk,d5,h,i,f,bY,A,o,fW,db,fe,dt,q7,x,bV] [509863905,56407086,768364101,1166962670,412471816,1125201158,127837386,13182456,654771754,852279016,85603017,2273009124,226495753,455433606,1015327524,173398176,841774916,3],p [D,qs,eY,b9,d9,y,i,e,F,c,be,gz,b1,qt,qu,xs,bq,b8] [985528866,5106578658,1415540078,108729018,63192902,574911958,404531384,3294451548,811176848,55906200,67421864,1766453498,883226749,1845519290,1845519290,1845519290,717752039,2],p [xB,qw,g2,bk,d9,h,d,bY,e,c,o,dv,dx,xC,eZ,b,x,bR] [404531184,7541905632,4485090276,3532906996,652374108,5552598936,2427188304,4008998636,1353842320,335437200,992848260,10136007960,379157412,764203839,4867061088,558678444,3607507584,12],p [qw,g2,bk,d9,h,d,bY,e,c,o,dv,dx,e4,xE,eZ,b,x,bR] [7541905632,4485090276,3532906996,652374108,5552598936,2427188304,4008998636,1353842320,335437200,992848260,10136007960,379157412,404531184,764203839,4867061088,558678444,3607507584,12],p [hk,qy,J,O,b0,d9,h,d,o,dx,e4,xF,eZ,b,qz,xG,x,bR] [111812400,1436389628,3397193064,111812400,3197469796,217458036,4771935160,809062768,330949420,126385804,134843728,716405233,1622353696,1681256240,1649267768,3312870532,3051493564,4],p [fm,dY,q,b0,jH,d,f,F,c,o,dv,g4,b1,hm,b,xJ,x,bR] [-492780433,492780433,497326674,2561408039,94789353,606797076,163093527,1216765272,83859300,204075961,3831205262,101132796,44136104,1571230340,768161747,1571230340,901876896,3],p [fm,dY,q,b0,d,U,F,c,o,dv,jJ,hn,b1,hm,b,xL,x,bR] [-492780433,492780433,497326674,2561408039,606797076,94789353,1216765272,83859300,204075961,3831205262,101132796,163093527,44136104,1571230340,768161747,1571230340,901876896,3],p [fm,dY,q,b0,d,F,c,o,dv,qA,hn,b1,qB,hm,b,xP,x,bR] [-492780433,492780433,497326674,2561408039,606797076,1216765272,83859300,204075961,3831205262,94789353,163093527,44136104,101132796,1571230340,768161747,1571230340,901876896,3],p [fm,hp,dY,q,b0,d,c,o,jK,b1,hm,eZ,xY,hq,b,xZ,x,bR] [-492780433,101132796,492780433,497326674,2561408039,606797076,83859300,204075961,603643062,44136104,1571230340,1216765272,163093527,94789353,768161747,1111081868,901876896,3],p [fm,qC,hp,dY,d5,h,d,c,o,jK,e2,d3,b1,jL,jM,hq,b,bR] [-985560866,-2433530544,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,1207286124,3058734713,1422432855,325370496,326187054,594109890,189578706,1536323494,6],p [qD,fm,hp,dY,d5,h,d,c,o,qE,e2,d3,b1,jL,jM,hq,b,bR] [-396109276,-985560866,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,811176848,3058734713,1422432855,325370496,326187054,594109890,189578706,1536323494,6]]
@[reducible] def c39:List FQ.C:=[p [fm,hp,dY,d5,h,d,c,o,e2,d3,b1,qF,jL,jM,eZ,hq,b,bR] [-985560866,202265592,985560866,1803753792,2064081365,1213594152,167718600,171053634,3058734713,1422432855,325370496,1207286124,326187054,594109890,1226244420,189578706,1536323494,6],p [qx,eA,dY,J,O,y4,hr,y,d,f,e,F,c,o,dv,dx,e4,bR] [1181498805,-7959200598,893386606,818786018,3532906996,2086474830,4426293602,4702205090,2427188304,652374108,5510988066,4867061088,335437200,992848260,6103536804,379157412,404531184,12],p [y5,eA,dY,O,hr,d9,h,y,d,e,l,F,c,o,dv,dx,jJ,bR] [764203839,-7541905632,476091640,3532906996,4008998636,652374108,2102278744,3450320192,2427188304,1353842320,401491052,4867061088,335437200,992848260,5268946872,379157412,404531184,12],p [y6,eA,dY,O,hr,jH,h,y,d,f,e,l,F,c,o,dv,y7,bR] [764203839,-7541905632,476091640,3532906996,4008998636,379157412,2102278744,3450320192,2427188304,652374108,1353842320,401491052,4867061088,335437200,992848260,5268946872,404531184,12],p [y8,fp,J,bk,hs,d9,y,d,U,e,A,F,c,o,dv,g4,y9,bR] [393832935,-3348558476,570724208,1575331740,1773226736,217458036,1865197232,809062768,126385804,2532487632,1193088224,1622353696,111812400,330949420,3425495488,134843728,1390983220,4],p [ez,eA,ya,hr,d9,h,y,d,U,F,c,o,g4,B,b2,x,bR] [650249866,-492780433,1273673065,492780433,108729018,1289969636,144932746,404531384,63192902,811176848,55906200,165474710,67421864,1382115898,1766453498,108470831,2],p [qJ,eA,dY,d9,h,d,U,F,c,dv,yb,ft,g4,b,B,bA,x,bR] [254734613,-2513968544,1495030092,217458036,1850866312,809062768,126385804,1622353696,111812400,1756315624,330949420,2513968544,134843728,186226148,726354892,3532906996,1202502528,4],p [qJ,eA,gl,bW,dY,d9,h,d,U,F,c,o,dv,g4,b,b2,x,bR] [254734613,-2513968544,-2513968544,726354892,1495030092,217458036,1850866312,809062768,126385804,1622353696,111812400,330949420,1756315624,134843728,186226148,3532906996,1202502528,4],p [jN,ez,eA,jP,hk,J,O,b0,h,d,f,F,dx,e4,yc,b,ht,bR] [-37214209971,187737048936,168557108036,59427736666,785026215,38914737550,21680671102,8007389736,46110333951,21844694736,5871366972,43803549792,3412416708,3640780656,2233908585,45393918480,28118008408,108],p [jN,ez,eA,q,yd,d,f,e,F,dx,e4,b1,qK,b,x,ye,bq,bR] [-47648580785,252137109080,117889500880,165571017724,72704822260,4045313840,1087290180,132038641424,8111768480,631929020,674218640,8832267490,4518467862,8406281200,78717334900,8477873724,7177520390,20],p [hu,ez,fp,fA,qL,d,f,bY,F,dx,e4,b1,yf,dh,hv,B,bq,bR] [-83320226759,411362867944,269524562864,99807709824,796539036,67152209744,18049016988,72318017428,134655356768,10490021732,11192029424,146615640334,4241945082,139544267920,63756344172,301612069892,119146838474,332],p [hu,ez,fp,fA,gw,qL,J,d,f,bY,F,dx,e4,b1,b,B,bq,bR] [-492780433,2230431288,1971121732,1245858410,1146707148,111812400,43355882,809062768,217458036,1766453498,1622353696,126385804,134843728,1766453498,2827963388,6663119378,1435504078,4],p [jN,ez,eA,gl,bW,q,d,f,F,o,dx,e4,qK,b,ht,b2,x,bR] [-1051842433,5212095288,970236912,411174912,-6986322744,744266724,809062768,217458036,1622353696,330949420,126385804,134843728,55906200,1681256240,3237132820,3532906996,1202502528,4],p [hu,ez,fp,fA,d,f,bY,F,ej,dx,e4,b1,yg,b,B,x,bq,bR] [-1051842433,5212095288,5325493732,2177628410,809062768,217458036,648329498,1622353696,901885567,126385804,134843728,1766453498,55906200,1681256240,8726484827,3966778819,1435504078,4],p [hu,ez,fp,fA,q,J,d,f,e,F,dx,e4,b1,yh,yj,b,bq,bR] [-1610904433,8193759288,11094648728,4316789908,455937252,10001566376,809062768,217458036,3751028368,1622353696,126385804,134843728,1766453498,2414782996,111812400,1681256240,1435504078,4],p [ez,eA,jP,hk,q,O,d9,d,e,F,dx,e4,b1,yk,b,ht,x,bR] [10269290664,5752781320,2762784092,335437200,8349956264,2871008156,652374108,2427188304,7844859744,4867061088,379157412,404531184,992848260,2149215699,5043768720,4185830276,509286292,12],p [ez,eA,jP,hk,q,O,d9,d,e,F,dx,e4,b1,yl,b,ht,x,bR] [10269290664,5752781320,2762784092,335437200,8349956264,2871008156,652374108,2427188304,7844859744,4867061088,379157412,404531184,992848260,2149215699,5043768720,4185830276,509286292,12],p [ym,fp,qC,fA,bk,hs,d9,h,y,d,c,o,dx,jS,b1,hv,x,bR] [-21210889532,-14820065286,-17034713808,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4471676193,55869820,42],p [qD,fp,fA,bk,hs,d9,h,y,d,c,o,dx,jS,qE,b1,hv,x,bR] [-15532651596,-14820065286,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,5678237936,1841168100,4471676193,55869820,42],p [fp,fA,bk,hs,d9,h,y,d,c,o,dx,jS,b1,yn,qF,hv,x,bR] [-14820065286,2222017631,11137729086,10348389093,2283309378,15951633270,3043587666,8495159064,1174030200,1633800810,1327050942,1415859144,1841168100,4176175724,17034713808,4471676193,55869820,42],p [e7,yt,bc,df,h,d,c,o,bl,g,qt,b,r,qu,B,g3,x,ba] [-379268770,2863867738,79685790,36554582,1590843328,330680890,670640814,44192458,55113448,676229315,755704554,1038322348,549811343,755704554,2573960586,755704554,2108131184,2],p [dn,qM,q,O,b0,df,h,i,f,o,dJ,dK,ef,f0,b,bK,x,d1] [1416493,55113448,1997037412,1416493,575506681,79685790,1424474329,126417972,330680890,42775965,2109129502,36554582,1346792658,670640814,1038322348,772702470,569324775,2],p [qM,fv,w,O,df,h,i,f,bB,e,o,dJ,dK,jU,f0,b,x,d1] [1653403440,28878482664,17183206428,13524586300,2390573700,13358886984,3792539160,9920426700,15353896364,5038594432,1325773740,40223290908,1096637460,2881324269,20119224420,13966464012,17122238040,60],p [fv,w,O,df,h,i,f,e,A,o,dJ,dK,eC,yx,f0,b,x,d1] [9626160888,5727735476,9626160888,796857900,4452962328,1264179720,3306808900,6797496932,15353896364,441924580,13407763636,365545820,551134480,960441423,6706408140,4655488004,5707412680,20]]
@[reducible] def c40:List FQ.C:=[p [dn,qP,q,J,O,b0,df,h,i,f,dK,eC,yy,f0,b,es,gC,d1] [88384916,1182465968,2490405396,129368348,88384916,2439762512,159371580,3061528004,252835944,661361780,73109164,110226896,557455095,1341281628,2076644696,1168911628,2572028100,4],p [bf,w,q,b0,jV,f,U,c,o,dJ,jW,g,dS,b,yA,bA,x,d1] [-128783745,125950759,258659928,524517329,18277291,165340445,39842895,335320407,22096229,976811834,27556724,63208986,401090037,393210415,401090037,25294014,285370634,1],p [bf,w,q,b0,f,bL,c,o,dJ,jX,hy,g,dS,b,yC,bA,x,d1] [-128783745,125950759,258659928,524517329,165340445,18277291,335320407,22096229,976811834,27556724,39842895,63208986,401090037,393210415,401090037,25294014,285370634,1],p [bf,w,q,b0,f,c,o,dJ,qQ,hy,g,qR,dS,b,yE,bA,x,d1] [-128783745,125950759,258659928,524517329,165340445,335320407,22096229,976811834,18277291,39842895,63208986,27556724,401090037,393210415,401090037,25294014,285370634,1],p [bf,gD,w,q,b0,f,o,jY,g,dS,f0,yJ,gE,b,yK,bA,x,d1] [-128783745,27556724,125950759,258659928,524517329,165340445,22096229,160706629,63208986,401090037,335320407,39842895,18277291,393210415,287856403,25294014,285370634,1],p [bf,eF,gD,w,b0,d5,h,f,o,jY,e2,d3,g,dD,dW,gE,b,d1] [-128783745,-335320407,27556724,125950759,6999543,285370634,129428929,165340445,22096229,160706629,388088857,128720583,63208986,39842895,73390739,18277291,393210415,1],p [jZ,bf,gD,d5,h,i,f,j,o,dm,d3,dD,dW,gE,b,B,bK,d1] [-48933160,-2832986,27556724,285370634,125695551,63208986,165340445,384355479,22096229,111773469,6503202,39842895,73390739,18277291,519161174,1286980293,377852277,1],p [jZ,bW,bf,gD,w,h,i,f,o,dj,dm,dD,dW,gE,b,b2,x,d1] [-48933160,783177257,-128783745,27556724,125950759,543520146,63208986,165340445,22096229,802180074,111773469,39842895,73390739,18277291,393210415,676229315,285370634,1],p [bf,gD,w,b0,d5,h,f,o,e2,d3,g,qV,dD,dW,f0,gE,b,d1] [-128783745,27556724,125950759,6999543,285370634,129428929,165340445,22096229,388088857,128720583,63208986,160706629,39842895,73390739,174613778,18277291,393210415,1],p [qN,V,w,O,f6,ds,y,i,f,U,e,c,o,dJ,dK,eC,g,d1] [916368619,-6115800298,692401208,2691352690,1700518826,3424447608,1311362336,738160977,1984085340,478114740,3714984438,4023844884,265154748,4701020828,219327492,330680688,20346855,12],p [yQ,V,w,O,ds,df,h,y,i,f,e,c,o,dJ,dK,jX,g,d1] [960441423,-9626160888,20322796,3918748208,5707412680,796857900,3401037652,1051924676,380008882,3306808900,1090084252,6706408140,441924580,6701355496,365545820,551134480,884170838,20],p [yR,V,w,O,ds,jV,h,y,i,f,U,e,c,o,dJ,g,yS,d1] [960441423,-9626160888,20322796,3918748208,5707412680,365545820,3401037652,1051924676,380008882,3306808900,796857900,1090084252,6706408140,441924580,6701355496,884170838,551134480,20],p [yT,V,w,O,ds,df,h,y,i,f,bL,e,c,o,dJ,jW,g,d1] [960441423,-9626160888,20322796,3918748208,5707412680,796857900,3401037652,1051924676,380008882,3306808900,365545820,1090084252,6706408140,441924580,6701355496,551134480,884170838,20],p [hz,fq,V,bQ,dn,J,O,b0,h,f,U,c,dK,eC,dV,b,bj,d1] [-9568142847,48187892952,42842923768,15022423472,226583370,7820068388,5295334388,2769443436,4058564274,5952256020,1434344220,12071534652,657982476,992042064,568880874,18689802264,7611611084,36],p [hz,fq,V,J,hA,f,U,c,dK,eC,yV,g,ja,fu,b,r,bj,d1] [-9048708273,56054386360,14221130272,3749662452,6438855628,7274979580,1753087380,14754097908,804200804,1212495856,16902617448,14877044930,2921104264,486117038,22843091656,12095849546,12489091544,44],p [hz,fq,V,bQ,f,U,bB,c,ej,dK,eC,g,gp,b,r,B,x,d1] [-822609843,4071452248,4162956588,1691163546,661361780,159371580,468609470,1341281628,990094449,73109164,110226896,1352458630,44192458,2076644696,1099622686,7021864781,4188300657,4],p [hz,fq,V,bQ,q,J,f,U,e,c,dK,eC,g,fT,fU,b,r,d1] [-3793603269,19285150024,25906716504,10014715688,3407674504,22659662300,1984085340,478114740,10623573288,4023844884,219327492,330680688,4057375890,5463204300,265154748,6229934088,3298868058,12],p [fq,V,bQ,dn,q,O,df,f,e,c,dK,eC,g,yW,b,x,bj,d1] [7971880776,4530132760,2154741128,265154748,8324912144,2199245372,478114740,1984085340,7824200160,4023844884,219327492,330680688,758507832,1672365285,6229934088,1004551732,3185951540,12],p [fq,V,bQ,dn,q,O,df,f,e,c,dK,eC,g,yX,b,x,bj,d1] [7971880776,4530132760,2154741128,265154748,8324912144,2199245372,478114740,1984085340,7824200160,4023844884,219327492,330680688,758507832,1672365285,6229934088,1004551732,3185951540,12],p [yY,V,eF,bQ,O,ds,df,h,i,f,o,dK,l1,g,b,x,bj,d1] [-5799786566,-3835124346,-4694485698,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1938662754,775209892,1130665701,14],p [jZ,V,bQ,O,ds,df,h,i,f,o,dK,l1,dm,g,b,x,bj,d1] [-4234958000,-3835124346,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,1564828566,479794304,1938662754,775209892,1130665701,14],p [V,bQ,O,ds,df,h,i,f,o,dK,l1,g,qX,qV,b,x,bj,d1] [-3835124346,555182143,2835873934,2664796841,557800530,3010097484,405131500,2314766230,309347206,255882074,385794136,479794304,1105300868,4694485698,1938662754,775209892,1130665701,14],p [rG,fv,w,O,bE,h,y,i,f,bB,e,l,o,bD,bX,jU,dA,bh] [1279026300,14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,20660311866,773415570,2093058303,4694613750,30],p [fv,w,O,bE,h,y,i,f,bB,e,l,o,bD,bX,dl,rH,dA,bh] [14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,20660311866,773415570,1279026300,3372084603,4694613750,30]]
@[reducible] def c41:List FQ.C:=[p [fL,fv,w,O,h,y,i,f,U,bB,l,o,bD,bX,dl,dA,gC,bh] [897803851,5445531565,4567594250,2107822960,9235894782,3320980142,451307016,1200,352288524,3337708605,16835738016,306298860,7362064766,309366228,511610520,1877845500,2255149951,12],p [dn,J,O,b0,bE,h,f,bD,bX,dl,g,rJ,dA,b,es,bA,gC,bh] [51049810,2857006146,51049810,488310704,58714754,4889805940,200,261545846,51561038,85268420,75217836,333098499,312974250,207769018,849712240,262015674,2364664576,2],p [w,J,f3,h,y,f,U,l,c,o,bD,rK,g,db,dS,rL,bA,bh] [692996637,1590416278,77341557,2240084729,381343110,300,88072131,2618518226,469461375,76574715,3562090330,127902630,112826754,183036791,1228450324,1228450324,1355213712,3],p [w,J,h,y,f,bL,l,c,o,bD,rM,hT,g,db,dS,rN,bA,bh] [692996637,1590416278,2240084729,381343110,300,77341557,2618518226,469461375,76574715,3562090330,127902630,88072131,112826754,183036791,1228450324,1228450324,1355213712,3],p [w,J,h,y,f,l,c,o,bD,rP,hT,g,db,ln,dS,rQ,bA,bh] [692996637,1590416278,2240084729,381343110,300,2618518226,469461375,76574715,3562090330,77341557,88072131,112826754,183036791,127902630,1228450324,1228450324,1355213712,3],p [FP,J,h,i,f,j,l,o,gT,d3,db,dS,dA,FQ,FR,b,bK,bh] [42634210,1146135770,1764482671,37608918,100,351676007,256842398,25524905,267542067,32478991,138011890,140406316,156487125,29357377,25780519,103884509,461997758,1],p [fL,V,w,J,O,f6,y,i,f,U,bB,e,c,o,bD,bX,dl,bh] [2621537992,-4895401849,6629069258,8417869008,1053911480,9735605357,6005762204,225653508,600,176144262,3841490369,25798957540,938922750,153149430,7087381766,154683114,255805260,6],p [hV,V,w,J,O,bE,y,i,f,bB,e,c,o,bD,bX,rR,rS,bh] [11236698579,-58634425506,33561343350,8929319922,8431291840,1409154096,28574886918,1805228064,4800,50203133666,70093185322,7511382000,1225195440,95641475556,1237464912,2046442080,58413632142,48],p [hV,bt,V,w,J,O,bE,h,y,f,l,c,o,bX,rR,rT,g,bh] [1000848277,2689410948,-2710427424,6159676376,3218167012,2710427424,528432786,19147154182,4289755214,1800,32259464860,2816768250,459448290,464049342,767415780,10224024848,676960524,18],p [eQ,V,w,J,O,f3,y,i,f,U,bB,e,c,o,bD,eR,rU,bh] [1310768996,-7315503603,3314534629,4208934504,526955740,77341557,3002881102,112826754,300,88072131,6788547863,12899478770,469461375,76574715,13279296240,127902630,9735605357,3],p [eQ,bt,V,lq,O,f3,h,i,f,U,A,l,c,o,eR,b,FV,bh] [-230998879,4405274356,1752066856,4558045192,3396366660,51561038,3615343904,75217836,200,58714754,9135188500,2805956336,312974250,51049810,85268420,207769018,5148433516,2],p [eQ,V,FX,FY,w,J,f3,h,i,f,U,c,o,bD,eR,b,b2,bh] [2562451579,-4806056244,4806056244,15280129148,1180820648,22447650688,412488304,49008760624,601742688,1600,469718032,2503794000,408398480,2402987336,682147360,481331496,8431291840,16],p [eQ,V,w,f3,h,y,f,U,e,l,c,o,dC,ft,bD,eR,bA,bh] [1124028201,-4913801296,4558045192,257805190,5441429034,3519200102,1000,293573770,1250347468,14029781680,1564871250,255249050,376089180,4913801296,5321899372,426342100,5269557400,10],p [f4,V,ls,w,ds,bE,h,y,i,f,bL,c,o,bD,eS,hX,b2,bh] [387093907,-1590416278,7827502684,107767052,1590416278,117429508,961259576,2873061572,150435672,400,103122076,625948500,102099620,1378551268,170536840,7202328950,2107822960,4],p [f4,V,hB,w,bE,y,f,bL,e,c,o,dC,ft,bD,eS,lu,bA,bh] [717841593,-4656564908,11223825344,5097483896,234859016,4266407824,800,206244152,6804468944,1251897000,204199240,300871344,4656564908,5708567240,341073680,3627619356,4215645920,8],p [f4,bt,V,rV,Ja,bE,h,f,bL,l,c,o,eS,dV,b,B,bA,bh] [1110138225,4356740936,376089180,11145248404,3463467560,234859016,18071831744,800,206244152,11599914524,1251897000,128981404,341073680,75217836,831076072,13585466640,3463467560,8],p [hY,bt,V,bQ,dn,J,O,h,f,U,l,c,bX,eS,dV,b,bj,bh] [-1450602513,8140297356,9129441040,3205501664,96736053,6633653954,865866890,6899810343,600,176144262,5368519656,938922750,154683114,255805260,56413377,623307054,672394784,6],p [hY,bt,V,hA,h,f,U,e,l,c,bX,eS,g,fu,b,r,bj,bh] [-486247929,2727905828,913382592,658133542,1341750972,200,58714754,1409821028,2147822794,312974250,51561038,85268420,526955740,25524905,207769018,451737904,1201546922,2],p [hY,bt,bQ,J,h,f,U,c,ej,bX,eS,g,eg,gp,b,r,bj,bh] [-2917487574,16367434968,510498100,11666866419,15856225913,1200,352288524,1877845500,2018228083,309366228,511610520,3161734440,3250645876,153149430,1246614108,2710427424,3448137556,12],p [hY,bt,V,bQ,J,h,f,U,l,c,bX,eS,g,fT,fU,b,r,bh] [-2224490937,12267702284,16075406508,5646633166,10189099980,879094164,600,176144262,11631619534,938922750,154683114,255805260,1580867220,1630240140,153149430,623307054,1355213712,6],p [bt,bQ,dn,O,bE,f,bB,e,c,bX,dl,dg,dV,hZ,b,x,bj,bh] [1699128144,251073447,96736053,865866890,176144262,600,266156389,29884110206,938922750,154683114,255805260,1450602513,56413377,9661753818,623307054,614008425,9801835824,6],p [bt,V,J,bE,f,e,c,bX,dl,ea,eg,dg,dV,gV,b,j0,b2,bh] [83009383376,1020996200,72440596364,234859016,800,58855129724,1251897000,206244152,341073680,21514360620,19340707100,22582065385,204199240,515925616,831076072,78464309876,3205504752,8],p [gW,bt,V,gX,J,bE,h,f,l,c,bX,dl,ea,dV,gV,b,b2,bh] [796909245,2823277488,510498100,9119612812,6792733320,117429508,18924202888,400,416504212,625948500,103122076,170536840,1086826760,102099620,257962808,415538036,1602752376,4],p [bt,V,dn,J,bE,f,e,c,bX,dl,ea,eg,dg,dV,b,j0,b2,bh] [125260643088,1010141168,257962808,116892228060,469718032,1600,89721294780,2503794000,412488304,682147360,35418818404,29007808900,33846012569,150435672,1662152144,119910956804,6926935120,16]]
@[reducible] def c42:List FQ.C:=[p [gW,bt,V,gX,J,bE,h,f,l,c,bX,dl,ea,dV,Jb,b,b2,bh] [796909245,2823277488,510498100,9119612812,6792733320,117429508,18924202888,400,416504212,625948500,103122076,170536840,1086826760,102099620,257962808,415538036,1602752376,4],p [gW,bt,V,dn,gX,J,bE,h,f,l,c,bX,dl,ea,Jg,b,b2,bh] [490610385,2006480528,102099620,102099620,4627229532,6792733320,117429508,10858332908,400,824902692,625948500,103122076,170536840,1903623720,150435672,415538036,1806951616,4],p [bt,V,bQ,dn,J,b0,bE,f,c,eb,ft,bX,dl,dg,dV,hX,b,bh] [5349686284,26138228864,13533974149,257962808,12455106007,14715827273,469718032,1600,2503794000,7788892153,15473834751,412488304,682147360,3868273368,150435672,24536659998,1662152144,16],p [bt,V,b0,bE,h,f,l,c,eb,bX,dl,gU,eg,dg,dV,gV,b,bh] [25297419344,1276245250,16981833300,293573770,7529641890,1000,31702513048,1564871250,12974952360,257805190,426342100,7276873306,4559806406,3707484895,255249050,644907020,1038845090,10],p [bt,V,dn,J,b0,bE,f,l,c,eb,bX,dl,gU,Jh,eg,dg,b,bh] [14270660384,255249050,255249050,1404074860,15577758440,293573770,1000,24580859468,1564871250,11060379400,257805190,426342100,7072674066,376089180,2313614766,1665492495,1038845090,10],p [bt,V,J,bE,f,bB,e,c,bX,dl,g,dg,fu,hZ,b,r,bj,bh] [1966237890,81978301,377552023,117429508,400,428519799,15441409947,625948500,103122076,170536840,1053911480,972495858,51049810,5234360649,415538036,903475808,5464147811,4],p [bt,V,J,bE,hA,f,c,bX,dl,ea,g,dg,fu,b,r,B,Jj,bh] [269129725500,120597182768,44903785096,1820157374,83221124168,6200,9702201750,1598392178,2643321020,41140262848,16335627940,44537023849,3737605860,6440839558,14003875024,60383581364,5892667610,62],p [bt,V,Jk,bE,hA,h,f,l,c,bX,dl,ea,g,dg,b,r,B,bh] [2653207500,876033428,51049810,58714754,876033428,3615343904,200,3859867816,312974250,51561038,85268420,1929944908,526955740,230998879,207769018,451737904,3396366660,2],p [bt,gl,bW,V,J,bE,h,i,f,c,bX,dl,ea,dg,fu,b,b2,bh] [6447266756,2517814006,-4988631068,2773063056,8384997728,58714754,10928295622,75217836,200,312974250,51561038,85268420,5579041392,486247929,25524905,207769018,1053911480,2],p [bt,V,bQ,bE,h,f,bB,c,ej,bX,dl,g,dg,gp,b,r,B,bh] [8183717484,9850683468,3555267846,176144262,5967177580,600,49372920,938922750,2970049418,154683114,255805260,1580867220,1458743787,76574715,623307054,1355213712,14690643698,6],p [bt,V,bQ,J,bE,h,f,l,c,bX,dl,g,dg,fT,fU,b,r,bh] [12267702284,16075406508,5646633166,10189099980,176144262,879094164,600,11631619534,938922750,154683114,255805260,1580867220,2224490937,1630240140,153149430,623307054,1355213712,6],p [bt,V,bQ,dn,J,O,bE,h,i,f,l,c,bX,dl,gY,b,bj,bh] [5733326604,6346381108,2415714386,153149430,6144738020,1053911480,176144262,4248381624,225653508,600,4841994804,938922750,154683114,255805260,999295497,623307054,747612620,6],p [rY,V,eF,bQ,w,O,bE,h,y,i,f,bB,l,o,bX,eR,bj,bh] [-1070344260,400833790,-1877845500,1350252551,2771986548,2107822960,352288524,8776352533,1525372440,451307016,1200,1542100903,18185990567,306298860,309366228,511610520,1795607702,12],p [gf,V,w,O,bE,h,y,i,f,bB,e,l,o,bX,eR,dm,rZ,bh] [-19095440616,-14741403888,13674135576,5269557400,880721310,16324287102,10557600306,1128267540,3000,9471846488,9020599804,42089345040,765747150,773415570,1279026300,1564871250,3372084603,30],p [gf,V,bQ,w,O,f3,h,y,i,f,U,bB,l,o,eR,dm,bj,bh] [-444395760,400833790,1350252551,2771986548,2107822960,309366228,8776352533,1525372440,451307016,1200,352288524,1542100903,18185990567,306298860,511610520,625948500,1795607702,12],p [gf,V,bQ,dn,J,O,bE,h,i,f,l,bX,eR,t0,dm,b,bj,bh] [5107378104,6346381108,2415714386,153149430,6144738020,1053911480,176144262,4248381624,225653508,600,4841994804,154683114,255805260,999295497,312974250,623307054,747612620,6],p [V,bQ,w,O,bE,h,y,i,f,bB,l,o,bX,eR,t1,dA,bj,bh] [400833790,1350252551,2771986548,2107822960,352288524,8776352533,1525372440,451307016,1200,1542100903,18185990567,306298860,309366228,511610520,1070344260,807501240,1795607702,12],p [w,bk,bE,h,y,i,f,bY,e,c,o,bD,t4,db,fe,rL,x,br] [5964749160,5492575280,1110862650,16189879584,3393021630,1102144620,3000,9537664756,8749188938,4313651760,767675760,18701537112,891837210,7618005072,3757560009,3757560009,4022552070,30],p [w,bk,h,y,i,f,U,bY,e,c,o,bD,t5,db,fe,rN,x,br] [5964749160,5492575280,16189879584,3393021630,1102144620,3000,1110862650,9537664756,8749188938,4313651760,767675760,18701537112,891837210,7618005072,3757560009,3757560009,4022552070,30],p [w,bk,h,y,i,f,bY,e,c,o,bD,t6,db,fe,lx,rQ,x,br] [5964749160,5492575280,16189879584,3393021630,1102144620,3000,9537664756,8749188938,4313651760,767675760,18701537112,1110862650,7618005072,3757560009,891837210,3757560009,4022552070,30],p [t9,w,bk,bE,h,y,i,f,bY,e,o,gT,db,fe,dA,ta,x,br] [891837210,5964749160,5492575280,28814271,16189879584,3393021630,1102144620,3000,9537664756,8749188938,767675760,23015188872,7618005072,3757560009,4313651760,1082048379,4022552070,30]]
@[reducible] def c43:List FQ.C:=[p [bf,w,O,j3,h,y,i,f,U,bB,e,c,o,dQ,lH,dR,tR,x,bP] [11508070116,11195313438,9212604110,717538410,13300740816,1292503458,1260912990,3000,1750600230,10203958774,3054899882,7036577280,848174340,17352712188,410852580,4854140721,4854140721,11205060570,30],p [bf,w,O,h,y,i,f,bL,bB,e,c,o,dQ,j4,h0,dR,tT,x,bP] [11508070116,11195313438,9212604110,13300740816,1292503458,1260912990,3000,717538410,10203958774,3054899882,7036577280,848174340,17352712188,410852580,1750600230,4854140721,4854140721,11205060570,30],p [bf,w,O,h,y,i,f,bB,e,c,o,dQ,lJ,h0,dR,lK,tV,x,bP] [11508070116,11195313438,9212604110,13300740816,1292503458,1260912990,3000,10203958774,3054899882,7036577280,848174340,17352712188,717538410,1750600230,4854140721,410852580,4854140721,11205060570,30],p [bf,tX,w,O,d5,h,y,i,f,bB,e,o,j5,dR,eE,tY,tZ,x,bP] [354114410,13695086,358433151,282513531,73719818,413870100,28339485,42030433,100,320473341,18280869,28272478,724512534,150746718,234552576,58353341,23917947,299782201,1],p [bf,w,q,O,jg,i,f,U,bB,e,c,o,bU,q0,dR,b,wx,x,bF] [3852089964,3376906872,6753723744,3107616080,348714450,486891120,3000,641454420,3242261476,7172720282,1803661260,325968780,5791276632,109889910,1587469389,6723364968,1587469389,4240855710,30],p [bf,w,q,O,i,f,bL,bB,e,c,o,bU,jh,f8,dR,b,wy,x,bF] [3852089964,3376906872,6753723744,3107616080,486891120,3000,348714450,3242261476,7172720282,1803661260,325968780,5791276632,109889910,641454420,1587469389,6723364968,1587469389,4240855710,30],p [bf,w,q,O,i,f,bB,e,c,o,bU,q3,f8,dR,q4,b,wz,x,bF] [3852089964,3376906872,6753723744,3107616080,486891120,3000,3242261476,7172720282,1803661260,325968780,5791276632,348714450,641454420,1587469389,109889910,6723364968,1587469389,4240855710,30],p [bf,wD,w,q,O,i,f,bB,e,o,fW,dR,dt,wE,wF,b,x,bC,bF] [372448738,10988991,331310558,662612116,310761608,48689112,300,305085760,678991253,32596878,721213014,153961842,180366126,64145442,34871445,678716626,392184925,31900646,3],p [eU,bf,f9,q,f,eb,wK,dm,d3,dD,dW,wL,fa,b,q6,B,bK,x,bF] [-45243604,739849488,10988991,1049585106,300,2288275470,162984390,60122042,280347264,64145442,89816400,32596878,34871445,1010027184,81698400,570039597,2333896986,261101181,3],p [jG,g2,bk,jH,h,d,f,bY,e,F,c,o,dv,g4,hl,b,xH,x,bR] [764203839,1121272569,883226749,94789353,1388149734,606797076,163093527,1002249659,338460580,1216765272,83859300,248212065,1317236718,101132796,471369102,139669611,471369102,901876896,3],p [jG,g2,bk,h,d,U,bY,e,F,c,o,dv,jJ,hn,hl,b,xK,x,bR] [764203839,1121272569,883226749,1388149734,606797076,94789353,1002249659,338460580,1216765272,83859300,248212065,1317236718,101132796,163093527,471369102,139669611,471369102,901876896,3],p [jG,g2,bk,h,d,bY,e,F,c,o,dv,qA,hn,hl,qB,b,xN,x,bR] [764203839,1121272569,883226749,1388149734,606797076,1002249659,338460580,1216765272,83859300,248212065,1317236718,94789353,163093527,471369102,101132796,139669611,471369102,901876896,3],p [xT,g2,bk,d5,h,d,bY,e,c,o,jK,xU,hl,eZ,xW,xX,b,x,bR] [606796776,4435023897,5149752094,448825200,5856756807,3640782456,5893811234,1522094920,503155800,1489272390,14665421700,2202846477,2760890832,7300591632,978561162,568736118,3130629183,4962436176,18],p [w,O,jV,h,i,f,U,bB,e,c,o,dJ,jW,db,dR,b,yz,x,d1] [5710278945,6762293150,548318730,3798119223,1896269580,4960213350,1195286850,7676948182,2519297216,10059612210,662886870,10052033244,826701720,2881324269,3609810333,9864556275,3609810333,8561119020,30],p [w,O,h,i,f,bL,bB,e,c,o,dJ,jX,hy,db,dR,b,yB,x,d1] [5710278945,6762293150,3798119223,1896269580,4960213350,548318730,7676948182,2519297216,10059612210,662886870,10052033244,826701720,1195286850,2881324269,3609810333,9864556275,3609810333,8561119020,30],p [w,O,h,i,f,bB,e,c,o,dJ,qQ,hy,db,dR,qR,b,yD,x,d1] [5710278945,6762293150,3798119223,1896269580,4960213350,7676948182,2519297216,10059612210,662886870,10052033244,548318730,1195286850,2881324269,3609810333,826701720,9864556275,3609810333,8561119020,30],p [yF,w,O,d5,h,i,f,bB,e,o,jY,db,dR,f0,yG,yH,b,x,d1] [496021032,3426167367,3773640806,851205252,1938389433,1137761748,2976128010,4379180842,546879044,397732122,11045540970,1558553511,2038205412,6035767326,717172110,328991238,5918733765,4285466160,18],p [w,O,f3,h,y,i,f,U,bB,e,l,c,o,bD,rK,db,dR,FF,bh] [3464983185,2634778700,386707785,8162143551,1906715550,564133770,1500,440360655,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,639513150,3372084603,1842675486,1842675486,15],p [w,O,h,y,i,f,bL,bB,e,l,c,o,bD,rM,hT,db,dR,FG,bh] [3464983185,2634778700,8162143551,1906715550,564133770,1500,386707785,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,639513150,440360655,3372084603,1842675486,1842675486,15],p [w,O,h,y,i,f,bB,e,l,c,o,bD,rP,hT,db,dR,ln,FH,bh] [3464983185,2634778700,8162143551,1906715550,564133770,1500,4735923244,4510299902,21044672520,2347306875,382873575,7982849058,386707785,440360655,3372084603,1842675486,639513150,1842675486,15],p [FL,w,O,f3,h,y,i,f,bB,e,l,o,gT,db,dR,dA,FM,FN,bh] [639513150,3464983185,2634778700,263419254,8162143551,1906715550,564133770,1500,4735923244,4510299902,21044672520,382873575,10330155933,3372084603,1842675486,2347306875,440360655,123288531,15]]
end _FC11_0
private theorem _k0:FQ.allOk 1 _FC11_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _FC11_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _FC11_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _FC11_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _FC11_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _FC11_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _FC11_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _FC11_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _FC11_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 11 _FC11_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _FC11_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 13 _FC11_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 14 _FC11_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _FC11_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 14 _FC11_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 15 _FC11_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 15 _FC11_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _FC11_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 15 _FC11_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 15 _FC11_0.c19=true:=by decide +kernel
private theorem _k20:FQ.allOk 15 _FC11_0.c20=true:=by decide +kernel
private theorem _k21:FQ.allOk 15 _FC11_0.c21=true:=by decide +kernel
private theorem _k22:FQ.allOk 16 _FC11_0.c22=true:=by decide +kernel
private theorem _k23:FQ.allOk 16 _FC11_0.c23=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _FC11_0.c24=true:=by decide +kernel
private theorem _k25:FQ.allOk 16 _FC11_0.c25=true:=by decide +kernel
private theorem _k26:FQ.allOk 16 _FC11_0.c26=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _FC11_0.c27=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _FC11_0.c28=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _FC11_0.c29=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _FC11_0.c30=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _FC11_0.c31=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _FC11_0.c32=true:=by decide +kernel
private theorem _k33:FQ.allOk 16 _FC11_0.c33=true:=by decide +kernel
private theorem _k34:FQ.allOk 16 _FC11_0.c34=true:=by decide +kernel
private theorem _k35:FQ.allOk 16 _FC11_0.c35=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _FC11_0.c36=true:=by decide +kernel
private theorem _k37:FQ.allOk 17 _FC11_0.c37=true:=by decide +kernel
private theorem _k38:FQ.allOk 17 _FC11_0.c38=true:=by decide +kernel
private theorem _k39:FQ.allOk 17 _FC11_0.c39=true:=by decide +kernel
private theorem _k40:FQ.allOk 17 _FC11_0.c40=true:=by decide +kernel
private theorem _k41:FQ.allOk 17 _FC11_0.c41=true:=by decide +kernel
private theorem _k42:FQ.allOk 17 _FC11_0.c42=true:=by decide +kernel
private theorem _k43:FQ.allOk 18 _FC11_0.c43=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashF512x68p8c293fa64f:Rules53 .f 512 ⟨1562889371,1232795705,-1697965266,362751892,1030821100,-1393556992,-109560689,0,234552576,1020054973,28272478,42030433,-716013786,100,58353341,23917947,13695086⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -512 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f15 _k15 0 t0 ezr h.so erz ue h.q.hi h.pay.pole.1 h.cz l0 x0 y0 un h.q.hc h.pay.pos h.bi z
  ·rcases h.noGPay with o2|⟨o2,m3⟩|o2
   ·exact False.elim (FQ.f8 _k7 0 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases splitGap53 h.modT (by decide) (258) with o3|o3
     ·rcases step53 b (0) with o0|o0
      ·exact _P fun z=>FQ.f16 _k22 0 h.pay.floor ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ur o7 o0 z
      ·exact _P fun z=>FQ.f16 _k22 1 ezr o0 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc t0 h.q.hX y0 o7 az o3 h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 2 h.pay.floor ezr ez erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o3 h.bi z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f16 _k22 3 ezr ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 o9 o2 az h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k22 4 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 o2 h.bi h.limit o7 h.q.he.2 z
    ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f16 _k22 5 ez m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
     ·exact _P fun z=>FQ.f16 _k22 6 ezr ez erz h.q.hL o3 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 7 ezr erz h.q.hL o9 o3 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·exact _P fun z=>FQ.f16 _k22 8 ezr h.q.hv.2 m5 erz h.q.hL o3 h.pay.pole.1 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k22 9 ezr h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k22 10 ezr h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f16 _k22 11 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k22 12 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 13 ezr erz h.q.hL m6 o4 h.pay.pole.1 h.cz h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 14 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f16 _k22 15 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 16 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f16 _k22 17 ezr erz h.q.hL m2 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k22 18 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k22 19 h.q.hv.2 erz h.q.hL m6 o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 14 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f16 _k22 15 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 16 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
      ·exact _P fun z=>FQ.f16 _k22 20 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f16 _k22 21 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k22 12 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 19 h.q.hv.2 erz h.q.hL m6 o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 14 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f16 _k22 15 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 16 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f16 _k22 22 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f16 _k22 12 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f16 _k22 19 h.q.hv.2 erz h.q.hL m6 o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 14 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f16 _k22 15 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f16 _k22 16 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit o3 z
     ·exact _P fun z=>FQ.f16 _k22 23 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc t0 h.q.hX y0 o8 h.bi o3 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k23 0 ez m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 re z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 1 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k23 2 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 3 ez erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 4 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi hz.hw z
      ·exact _P fun z=>FQ.f16 _k23 5 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k23 6 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 7 ezr erz h.q.hL o9 o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k23 2 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 9 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 10 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 11 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k23 12 ez h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 13 ezr erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k23 14 ezr ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 15 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 16 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 17 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 18 ezr erz h.q.hL o3 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 re z
      ·exact _P fun z=>FQ.f16 _k22 6 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 15 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 16 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 17 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 19 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k22 6 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k22 7 ezr erz h.q.hL m2 o0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc t0 h.q.hX y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f16 _k23 20 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 21 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k23 22 ezr ez erz h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k23 23 ezr erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k22 12 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 20 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 10 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 11 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k24 0 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k24 1 ezr erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f16 _k22 6 ezr ez erz h.q.hL o0 h.cz h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 2 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 16 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 17 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k24 3 ezr erz h.q.hL o3 h.cz h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o0 re z
      ·exact _P fun z=>FQ.f16 _k23 14 ezr ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 8 ez erz h.q.hL m2 o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k24 2 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k23 16 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k23 17 ez h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
  ·have tf:4*(k-r+w)≤ -512:=by omega
   rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with o1|o1
    ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 tf o1)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with o3|o3
     ·exact _P fun z=>FQ.f15 _k15 1 ez h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 kz ut o3 h.bi o2 h.q.he.2 z
     ·rcases h.neg hz with o0|⟨o0,m2⟩
      ·rcases h.vCases with o4|⟨o4,m6,k5,k7,p2,p0⟩
       ·exact _P fun z=>FQ.f15 _k15 2 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o1 ut o3 h.bi o2 o4 h.q.he.2 z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
        exact _P fun z=>FQ.f15 _k15 3 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o0 h.q.hc h.pay.pos k7 h.q.hX y0 tf h.bi p0 z
      ·exact _P fun z=>FQ.f15 _k15 4 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o1 ut o3 h.bi o2 m2 o0 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with o0|o0
      ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 tf o0)
      ·rcases splitGap53 h.modT (by decide) (0) with o4|o4
       ·exact False.elim (FQ.f2 _k1 0 o2 o4 o3)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with m1|m1
        ·exact _P fun z=>FQ.f15 _k15 5 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 o4 m1 h.q.hK h.bi m3 o3 h.q.he.2 z
        ·exact _P fun z=>FQ.f15 _k15 6 h.so h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o0 o4 m1 h.bi m3 o3 h.q.he.2 z
     ·rcases splitGap53 h.q.hp (by decide) (63) with o0|o0
      ·exact False.elim (FQ.f6 _k5 0 ez kwz h.q.hv.1 tf o0)
      ·rcases step53 T (15) with o4|o4
       ·rcases h.neg hz with m1|⟨m1,k6⟩
        ·rcases step53 T (10) with m0|m0
         ·exact _P fun z=>FQ.f16 _k24 4 h.q.hL h.q.hi h.cz m1 h.q.hc o3 u2 h.q.hX y0 tf o7 h.bi m0 m3 uk h.q.he.2 z
         ·rcases splitGap53 h.modT (by decide) (2) with m9|m9
          ·exact False.elim (FQ.f2 _k1 1 m0 m9 um)
          ·exact _P fun z=>FQ.f15 _k15 7 ez h.q.hL h.cz m1 h.q.hc h.pay.pos o3 h.q.hX y0 m9 tf h.bi m3 uk h.q.he.2 z
        ·rcases splitGap53 h.modT (by decide) (3) with m0|m0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with m9|m9
          ·exact _P fun z=>FQ.f16 _k24 5 h.q.hL kwz h.q.hi h.cz h.q.hc u2 h.q.hX y0 m9 o7 m0 h.bi m3 um h.q.he.2 m1 z
          ·exact _P fun z=>FQ.f16 _k24 6 h.q.hL kwz h.q.hi h.cz h.q.hc u2 h.q.hX y0 o0 m9 o7 m0 h.bi m3 um m1 z
         ·exact False.elim (FQ.f2 _k1 2 o3 m0 o4)
       ·rcases splitGap53 h.modT (by decide) (3) with m1|m1
        ·exact False.elim (FQ.f2 _k1 3 o4 m1 um)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with m0|m0
         ·exact _P fun z=>FQ.f15 _k15 8 ez h.q.hL kwz h.cz h.q.hc h.pay.pos h.q.hX y0 m1 m0 h.bi m3 uk um h.q.he.2 z
         ·exact _P fun z=>FQ.f15 _k15 9 h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o0 m1 m0 h.bi m3 uk um h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases hf with o1|o1
    ·rcases more (by omega) with o3|o3
     ·exact _P fun z=>FQ.f17 _k36 0 h.so o3 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz un h.pay.pos hg h.q.hX o5 o1 cm h.bi h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k24 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut o6 o3 o5 cm h.bi h.q.he.2 z
    ·rcases more (by omega) with o3|o3
     ·exact _P fun z=>FQ.f17 _k36 1 h.so o3 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg h.q.hX ut o6 o5 cm o2 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k24 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz h.pay.pos hg h.q.hX ut o6 o3 o5 cm h.bi h.q.he.2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases hf with o3|o3
     ·rcases more (by omega) with o0|o0
      ·exact _P fun z=>FQ.f17 _k36 2 h.so o0 av h.q.hL h.q.hi h.cz h.q.ha h.pay.pos o2 hg h.q.hX o5 o3 cm h.bi m3 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k36 3 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos o2 hg h.q.hX o6 o7 o0 o5 cm m3 um h.q.he.2 z
     ·rcases more (by omega) with o0|o0
      ·exact _P fun z=>FQ.f17 _k36 4 h.so o0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos o2 hg h.q.hX o6 o5 cm h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k36 3 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos o2 hg h.q.hX o6 o7 o0 o5 cm m3 um h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k24 8 her h.so ie uv h.q.hL o6 h.q.hi h.pay.pole.1 h.cz h.pay.pos o5 h.q.hX ut cm h.bi gr z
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
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 0 hk Q7 av hX n9 h.b0 p9 Q4 hL h.q.ha n5 n7 n2 hg wax1 o2 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k36 5 hk Q7 n6 uv hX n9 Q4 hL n7 n2 hg wax1 ut o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 1 hk Q7 av n9 h.b0 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 wax1 o2 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k36 6 hk Q7 n6 uv n9 Q4 wax2 n7 n2 hg wax3 wax1 ut o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 2 hk Q7 av n9 h.b0 p9 Q4 h.q.ha n5 n7 n2 hg wax2 wax1 o2 wax3 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k36 7 hk Q7 n6 uv n9 Q4 n7 n2 hg wax2 wax1 ut wax3 o2 Q5 wax0 n4 z
   ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
    ·exact _P fun z=>FQ.f16 _k24 9 g0x0 hk n9 p9 Q4 h.q.hr n7 n2 ur wax1 wax2 wax0 h.q.hs Q5 o2 re z
    ·have vr:=hv o2
     exact _P fun z=>FQ.f16 _k24 10 g0x0 o2 hk Q7 n9 p9 Q4 n7 n2 vr wax1 wax2 wax0 Q5 k0 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f18 _k43 3 hk y Q7 av ue n9 h.b0 p9 Q4 h.q.ha n5 n2 g0x0 o2 cm lmu xmu n4 z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k36 8 hk y Q7 n6 uv n9 Q4 n2 g0x0 ut o2 cm lmu xmu Q5 o1 n4 z
    ·rcases h.bucket hg with o3|⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 1 o3 g0x0)
     ·exact _P fun z=>FQ.f17 _k36 9 hk o9 y Q7 uv ue n9 Q4 n2 g0x0 rv ur ut o1 o7 xmu Q5 z
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·exact _P fun z=>FQ.f17 _k36 10 o3 hk y n9 p9 Q4 h.q.hr n2 o9 ur o1 o7 h.q.hs xmu Q5 o0 re z
      ·have vr:=hv o0
       exact _P fun z=>FQ.f17 _k36 11 o3 o0 hk y Q7 n9 p9 Q4 n2 vr o9 o1 o7 xmu Q5 k8 n4 z
     ·exact _P fun z=>FQ.f17 _k36 12 hk y Q7 uv ue n9 Q4 n2 rv ur ut o9 o1 o7 cm xmu Q5 z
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
   ·exact False.elim (FQ.f8 _k7 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 2 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k36 13 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut z
   ·exact _P fun z=>FQ.f17 _k36 14 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k36 15 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 z
   ·rcases h.uCases with o2|⟨o2,m3,m8,m4,u6⟩
    ·rcases step53 r (358) with o1|o1
     ·rcases splitGap53 h.q.hp (by decide) (178) with o3|o3
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 0 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o3 h.q.he.2)
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 1 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o3 o1)
     ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
      ·exact _P fun z=>FQ.f16 _k24 11 wax0 g0x0 o1 h.so h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o3 o2 h.q.he.2 z
      ·rcases splitGap53 h.q.hp (by decide) (179) with o0|o0
       ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 2 wax0 high.eq o9 u0 hg o0 h.q.he.2)
       ·exact _P fun z=>FQ.f17 _k36 16 wax0 g0x0 o9 o3 high.eq h.pay.floor ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc wax2 o0 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k36 17 wax0 high.eq h.so uv h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos m3 m8 hg wax2 um h.q.he.2 z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f17 _k36 18 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz wax1 h.q.hc wax2 h.q.hX o7 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k36 19 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m8 m4 h.bi o2 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k36 20 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc wax2 h.q.hX ut high.w5 m4 h.bi o2 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k36 21 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k36 22 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m3 m4 h.bi o2 h.q.he.2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k36 23 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k37 0 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 1 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 2 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k37 3 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.q.he.2 high.w2 z
theorem cashF1024x68p09980c0cdd:Rules53 .f 1024 ⟨336678728,3000,-539874901,96724126,340065584,-141366857,-29303976,0,60122042,5000,10865626,16229704,-230282616,100,21381814,11623815,3662997⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨o2,m3⟩|⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with o1|o1
    ·exact _P fun z=>FQ.f15 _k15 10 ezr h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o2 o1 h.bi uk z
    ·rcases step53 k (-1) with o3|o3
     ·exact _P fun z=>FQ.f15 _k15 11 t0 ezr h.so h.q.hv.2 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos o1 o3 re z
     ·exact _P fun z=>FQ.f15 _k15 12 t0 ezr o3 h.so h.cz l0 x0 y0 h.q.hr un h.q.he.1 h.q.hc h.pay.pos o1 h.bi z
   ·rcases step53 k (-1) with o1|o1
    ·exact _P fun z=>FQ.f15 _k15 13 t0 ezr h.so h.q.hv.2 h.pay.pole.1 h.cz l0 x0 y0 h.q.hv.1 h.q.hr h.q.hc h.pay.pos ut o1 z
    ·exact _P fun z=>FQ.f15 _k15 14 t0 ezr o1 h.so h.pay.pole.1 h.cz l0 x0 y0 h.q.hr un h.q.he.1 h.q.hc h.pay.pos h.bi z
   ·exact _P fun z=>FQ.f16 _k24 12 t0 ezr h.so m3 h.q.hv.2 m8 h.pay.pole.1 h.cz l0 x0 y0 h.q.hc h.pay.pos kz ut h.bi z
   ·exact _P fun z=>FQ.f16 _k24 12 t0 ezr h.so m3 h.q.hv.2 m8 h.pay.pole.1 h.cz l0 x0 y0 h.q.hc h.pay.pos kz ut h.bi z
   ·exact _P fun z=>FQ.f16 _k24 13 t0 ezr h.so m3 h.q.hv.2 m8 h.pay.pole.1 h.cz l0 x0 y0 h.q.he.1 h.q.hc h.pay.pos ut h.bi z
   ·exact _P fun z=>FQ.f16 _k24 14 t0 ez h.so m3 h.q.hv.2 m8 h.cz l0 x0 y0 h.q.hc h.pay.pos ut m4 h.bi o2 z
   ·exact _P fun z=>FQ.f16 _k24 15 t0 ez h.so m3 h.q.hv.2 m8 h.cz l0 x0 y0 h.q.hc h.pay.pos ut m4 h.bi o2 z
  ·rcases h.noGPay with o2|⟨o2,m3⟩|o2
   ·exact False.elim (FQ.f8 _k7 3 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases splitGap53 h.modT (by decide) (514) with o3|o3
     ·exact _P fun z=>FQ.f16 _k24 16 ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o7 az o3 h.bi hz.hw z
     ·exact _P fun z=>FQ.f16 _k24 17 h.pay.floor ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o3 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f16 _k24 18 ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 o9 o2 az h.bi hz.hw z
    ·exact _P fun z=>FQ.f16 _k24 19 h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o2 h.bi o1 h.limit o7 re z
    ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f16 _k24 20 h.q.hv.2 m5 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 o3 z
     ·exact _P fun z=>FQ.f16 _k24 21 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k24 22 ezr h.q.hv.2 h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k24 23 ezr h.q.hv.2 m5 h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 0 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hv.1 un h.q.he.1 h.q.hc t0 h.q.hX y0 h.bi h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 1 ezr ez h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
    ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f16 _k25 2 ezr h.q.hv.2 h.q.hL h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o3 hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 3 ez erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k25 4 ezr h.q.hv.2 h.q.hL o9 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 5 ezr h.q.hv.2 h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 6 ezr h.q.hv.2 h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f16 _k25 8 h.q.hv.2 m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 hz.hw z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 9 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k25 3 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 6 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 12 ezr h.q.hv.2 h.q.hL o9 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k24 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 13 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k25 14 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 15 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k25 16 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 13 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 17 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k24 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 11 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 13 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 18 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k25 3 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 19 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 20 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 13 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 21 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k25 22 ezr h.q.hv.2 h.q.hL o9 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k24 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 4 ezr h.q.hv.2 h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 23 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 6 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k26 0 ezr h.q.hv.2 h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 hz.hw z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k26 1 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k24 21 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k25 4 ezr h.q.hv.2 h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 23 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 6 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k26 2 ezr h.q.hv.2 h.q.hL o3 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 h.q.hX y0 o8 h.bi o0 z
      ·exact _P fun z=>FQ.f16 _k25 16 ezr h.q.hv.2 h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f16 _k25 10 h.q.hv.2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k26 3 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k25 13 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k26 4 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 h.q.hX y0 ut h.bi o1 h.limit hz.hw z
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.cash67 with o2|⟨o2,m3⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with o1|o1
    ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 ez kwz h.q.hv.1 tf o1)
    ·rcases h.neg hz with o3|⟨o3,o9⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with o0|o0
      ·exact _P fun z=>FQ.f15 _k15 15 ez h.q.hL h.cz h.q.hv.1 h.q.he.1 o3 h.q.hc h.pay.pos h.q.hX y0 kz ut o0 h.bi o2 z
      ·rcases h.vCases with o4|⟨o4,m6,k5,k7,p2,p0⟩
       ·exact _P fun z=>FQ.f15 _k15 16 h.so h.q.hv.2 h.q.hL h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX o0 y0 o1 ut h.bi o2 o4 z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
        exact _P fun z=>FQ.f15 _k15 17 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o3 h.q.hc h.pay.pos k7 h.q.hX y0 tf h.bi p0 z
     ·exact _P fun z=>FQ.f15 _k15 18 ez h.q.hL h.q.hi h.cz h.q.hc h.pay.pos h.q.hX y0 o1 ut tf h.bi o2 o9 o3 z
   ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
    ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with o0|o0
      ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 3 ez kwz h.q.hv.1 tf o0)
      ·rcases splitGap53 h.modT (by decide) (0) with o4|o4
       ·exact False.elim (FQ.f2 _k1 0 o2 o4 o3)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with m1|m1
        ·exact _P fun z=>FQ.f15 _k15 19 ez h.so h.q.hv.2 h.q.hL kwz h.cz h.q.hv.1 h.q.hc h.pay.pos h.q.hX y0 o4 m1 h.bi o3 z
        ·exact _P fun z=>FQ.f15 _k15 20 h.so h.q.hv.2 h.q.hL h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX m1 y0 o0 o4 h.bi o1 o3 z
     ·rcases h.neg hz with o0|⟨o0,m2⟩
      ·rcases splitGap53 h.modT (by decide) (2) with o4|o4
       ·exact _P fun z=>FQ.f16 _k26 5 ez h.q.hv.2 h.q.hL h.cz o0 h.q.hc o3 u2 h.q.hX y0 tf m3 o4 h.bi o1 uk z
       ·exact _P fun z=>FQ.f15 _k15 21 ez h.q.hv.2 h.q.hL h.cz o0 h.q.hc h.pay.pos o3 h.q.hX y0 o4 tf h.bi o1 uk z
      ·exact _P fun z=>FQ.f16 _k26 6 h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hc h.pay.pos u2 h.q.hX y0 tf m3 h.bi m2 um h.q.he.2 o0 z
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o1
     exact False.elim (FQ.f1 _k0 0 o2 k2)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases hf with o1|o1
    ·rcases more (by omega) with o3|o3
     ·exact _P fun z=>FQ.f17 _k37 4 h.so ie o3 h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX ut o5 o1 cm h.bi o2 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k26 7 h.so ie h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX ut o6 o3 o5 cm h.bi o2 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k37 5 o1 h.so ie av h.q.hL h.pay.pole.1 h.cz h.q.ha h.pay.pos hg h.q.hX ut h.q.hK o5 cm h.bi h.q.he.2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases hf with o3|o3
     ·rcases more (by omega) with o0|o0
      ·exact _P fun z=>FQ.f17 _k37 6 h.so h.q.hv.2 o0 av h.q.hL h.cz h.q.ha h.q.hv.1 h.pay.pos hg o2 h.q.hX o5 o3 cm h.bi h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k37 7 h.so h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.pay.pos hg h.q.hX o6 o7 o0 o5 cm h.bi um h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k37 8 o3 h.so h.q.hv.2 av h.q.hL h.cz h.q.ha h.pay.pos hg o2 h.q.hX o5 cm h.bi m3 uk h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k26 8 her h.so ie uv h.q.hL o6 h.q.hi h.cz h.pay.pos o5 h.q.hX ut cm h.bi gr h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n5:=h.q.hv.1;have n6:=h.q.hv.2;have n7:=h.q.hc;have Q0:=h.q.hr;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q0;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 4 hk Q7 n6 av hX p9 Q4 hL h.q.ha n5 n7 n2 hg wax1 o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k37 9 hk Q7 n6 hX Q4 hL n5 n7 n2 hg wax1 ut o2 Q5 wax0 um n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 5 hk Q7 n6 av p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 wax1 o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k37 10 hk Q7 n6 Q4 wax2 n5 n7 n2 hg wax3 wax1 ut o2 Q5 wax0 um n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 6 hk Q7 n6 av p9 Q4 h.q.ha n5 n7 n2 hg wax2 wax1 o2 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k37 11 hk Q7 n6 Q4 n5 n7 n2 hg wax2 wax1 ut wax3 o2 Q5 wax0 um n4 z
   ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact _P fun z=>FQ.f16 _k26 9 g0x0 hk Q7 ie Q4 Q0 n7 n2 ut wax1 wax2 wax0 Q5 o1 o2 re z
     ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
      ·exact _P fun z=>FQ.f16 _k26 10 g0x0 hk Q7 ie Q4 Q0 n7 n2 o1 wax1 wax2 wax0 Q5 o2 o3 re z
      ·rcases step53 T (7) with o0|o0
       ·exact _P fun z=>FQ.f17 _k37 12 g0x0 hk n6 Q4 n7 o3 u2 ur wax1 wax2 wax0 o7 Q5 o0 o2 uk n4 z
       ·rcases splitGap53 h.modT (by decide) (1) with o4|o4
        ·exact False.elim (FQ.f2 _k1 4 o0 o4 um)
        ·exact _P fun z=>FQ.f16 _k26 11 g0x0 hk n6 Q4 n7 n2 o3 ur wax1 wax2 o4 wax0 Q5 o2 uk n4 z
    ·have vr:=hv o2
     exact _P fun z=>FQ.f16 _k26 12 g0x0 o2 hk Q7 n6 p9 Q4 n7 n2 vr wax1 wax2 wax0 Q5 k0 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f18 _k43 7 hk y Q7 n6 av p9 Q4 h.q.ha n5 n2 g0x0 o2 cm lmu xmu Q5 n4 re z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k37 13 hk y Q7 n6 Q4 n5 n2 g0x0 ut o2 cm lmu xmu Q5 o1 um n4 z
    ·rcases h.bucket hg with o3|⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 o3 g0x0)
     ·exact _P fun z=>FQ.f17 _k37 14 hk o9 y Q7 n6 ie ue Q4 n2 g0x0 rv ut o1 o7 xmu Q5 re z
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·rcases h.cash67 with o4|⟨o4,m6⟩
       ·exact _P fun z=>FQ.f17 _k37 15 o3 hk y Q7 ie Q4 Q0 n2 o9 ut o1 o7 xmu Q5 o4 o0 re z
       ·rcases h.uCases with m1|⟨m1,k6,p1,k4,p8⟩
        ·exact _P fun z=>FQ.f17 _k37 16 o3 hk y Q7 ie Q4 Q0 n2 o4 o9 o1 o7 xmu Q5 o0 m1 re z
        ·rcases step53 T (7) with m0|m0
         ·exact _P fun z=>FQ.f18 _k43 8 o3 hk y n6 Q4 m1 p1 o9 ur o1 o7 m6 xmu Q5 m0 o0 uk n4 z
         ·exact _P fun z=>FQ.f17 _k37 17 o3 hk m0 y n6 Q4 n2 m1 o9 ur o1 o7 xmu Q5 o0 uk n4 z
      ·have vr:=hv o0
       exact _P fun z=>FQ.f17 _k37 18 o3 o0 hk y Q7 n6 p9 Q4 n2 vr o9 o1 o7 xmu Q5 k8 n4 z
     ·exact _P fun z=>FQ.f17 _k37 19 hk y Q7 n6 ie ue Q4 n2 rv ut o9 o1 o7 cm xmu Q5 re z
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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k37 20 wax0 high.eq h.so h.q.hv.2 ie av hw la h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut z
   ·exact _P fun z=>FQ.f17 _k37 21 wax0 high.eq h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax1 h.q.hX ut h.bi h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k37 22 wax0 high.eq h.q.hv.2 av la wax2 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.bi h.q.he.2 z
   ·rcases step53 r (716) with o2|o2
    ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o2)
    ·rcases h.uCases with o1|⟨o1,o7,m5,o8,k2⟩
     ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
      ·exact _P fun z=>FQ.f16 _k26 13 wax0 g0x0 o2 h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o3 o1 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k37 23 wax0 o9 o3 high.eq h.so h.q.hv.2 h.q.hL h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 h.bi o1 h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k38 0 wax0 high.eq h.so h.q.hv.2 h.q.hL h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg o7 m5 wax2 h.bi um h.q.he.2 z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f17 _k38 1 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX o7 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k38 2 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc wax2 h.q.hX ut m8 m4 h.bi o2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k38 3 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc m3 wax2 h.q.hX ut m4 h.bi o2 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k38 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k38 4 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 h.q.hX ut m3 m4 h.bi o2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k38 5 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.q.hX y7 wax0 h.bi h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k38 6 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 h.q.hX ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k38 7 g0x0 high.eq g0x1 lm h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y h.bi h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k38 8 g0x0 high.eq lm h.q.hv.2 av la h.q.hL h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos h.q.hX y g0x1 h.bi h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k38 9 high.eq lm h.q.hv.2 av la h.q.hL h.cz h.q.hv.1 h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashF1024x68p90f6fabd81:Rules53 .f 1024 ⟨1507417512,1251296145,-1715467362,342288099,1065687217,-718932668,-45326947,0,338442508,300850424,28534339,42612462,-795262416,4394152,57799392,0,18802362⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact _P fun z=>FQ.f14 _k12 0 ezr erz ue h.q.hi h.pay.pole.1 h.cz l0 y0 un h.q.hc h.pay.pos kz ur h.bi z
  ·rcases h.noGPay with o2|⟨o2,m3⟩|o2
   ·exact False.elim (FQ.f8 _k7 3 o2 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 t0 az hz.hw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases splitGap53 h.modT (by decide) (514) with o3|o3
     ·rcases step53 w (0) with o0|o0
      ·rcases step53 T (2049) with o4|o4
       ·rcases splitGap53 h.modT (by decide) (512) with m1|m1
        ·exact _P fun z=>FQ.f15 _k15 22 ezr h.q.hL h.q.hi h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc t0 y0 o7 m1 h.bi o0 z
        ·exact False.elim (FQ.f11 (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 8 un m1 o4)
       ·rcases splitGap53 h.modT (by decide) (512) with m1|m1
        ·exact _P fun z=>FQ.f15 _k15 23 ezr o4 av h.q.hL h.q.hi h.cz h.q.hv.1 h.q.he.1 h.q.hc t0 y0 o7 m1 h.bi o0 z
        ·exact _P fun z=>FQ.f15 _k16 0 h.pay.floor ezr h.q.hL h.q.hi h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc y0 m1 o7 h.bi o0 z
      ·rcases h.uCases with o4|⟨o4,m6,k5,k7,p2⟩
       ·exact _P fun z=>FQ.f15 _k16 1 ezr o0 erz h.q.hL h.cz h.q.he.1 h.q.hc t0 y0 o7 az o3 h.bi o4 hz.hw z
       ·exact _P fun z=>FQ.f15 _k16 2 h.pay.floor ezr h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc o4 t0 y0 o7 az h.bi hz.hw z
     ·exact _P fun z=>FQ.f15 _k16 3 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc y0 o3 o7 az h.bi hz.hw z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f15 _k16 4 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 o9 o2 h.bi hz.hw z
    ·exact _P fun z=>FQ.f15 _k16 5 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 o2 h.bi h.limit o7 z
    ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f15 _k16 6 ezr m5 erz h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc t0 y0 o8 h.bi o3 hz.hw z
     ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k16 8 ezr erz h.q.hL o9 o3 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 h.bi h.limit z
     ·exact _P fun z=>FQ.f15 _k16 9 h.q.hv.2 m5 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k16 10 ezr h.q.hv.2 erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k16 11 ezr h.q.hv.2 erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k16 12 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 8 ezr erz h.q.hL m2 o0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 h.bi h.limit z
      ·exact _P fun z=>FQ.f15 _k16 13 ezr ez h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc t0 y0 o8 h.bi hz.hw z
      ·exact _P fun z=>FQ.f15 _k16 10 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 11 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k16 14 ezr erz h.q.hL o9 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 16 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k16 19 ezr ez erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k16 20 ezr erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 16 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k16 21 ezr erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o0 z
      ·exact _P fun z=>FQ.f15 _k16 22 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f15 _k16 15 ezr ez erz h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 23 ezr h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f15 _k16 17 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k16 18 ezr ez erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f15 _k17 0 h.q.hv.2 m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 1 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 z
       ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 2 h.q.hL m6 o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 3 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f15 _k17 4 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 6 erz h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k17 7 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 3 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·exact _P fun z=>FQ.f15 _k17 10 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 11 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k17 7 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 3 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 12 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 3 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o3 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k17 13 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k17 14 o9 o3 ve h.q.hL m2 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k17 15 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k17 16 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k17 17 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 18 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 z
       ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 19 erz h.q.hL m6 o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 20 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut o8 h.bi o1 o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 4 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k17 21 erz h.q.hL m2 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 22 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·exact _P fun z=>FQ.f15 _k17 23 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k18 0 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k17 7 h.q.hv.2 h.q.hL o4 h.cz h.q.hr h.q.hc t0 y0 ut h.bi o1 h.limit o3 re hz.hw z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 22 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k18 1 erz h.q.hL o0 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 o4 o3 z
       ·exact _P fun z=>FQ.f15 _k16 7 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k17 8 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 22 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc t0 y0 ut o8 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k17 9 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
       ·exact _P fun z=>FQ.f15 _k17 5 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc t0 y0 ut h.bi o1 h.limit o3 z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k18 2 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k18 3 o9 o3 ve h.q.hL m2 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k18 4 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k18 5 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
      ·exact _P fun z=>FQ.f15 _k18 6 o9 o3 ve h.q.hL o0 h.q.hi h.pay.pole.1 h.cz h.q.hc t0 vr y0 o8 h.bi u7 z
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   exact _P fun z=>FQ.f14 _k12 1 ez uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos y0 kz ut tf h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases hf with o1|o1
    ·rcases more (by omega) with o3|o3
     ·exact _P fun z=>FQ.f16 _k26 14 h.so o3 av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha un h.pay.pos hg o5 o1 cm h.q.he.2 z
     ·exact _P fun z=>FQ.f15 _k18 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg o6 o3 o5 cm h.bi h.q.he.2 z
    ·rcases more (by omega) with o3|o3
     ·exact _P fun z=>FQ.f16 _k26 15 h.so o3 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg ut o6 o5 cm o2 h.q.he.2 z
     ·exact _P fun z=>FQ.f15 _k18 7 h.so ie uv h.q.hL h.pay.pole.1 h.cz un h.pay.pos hg o6 o3 o5 cm h.bi h.q.he.2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·rcases hf with o3|o3
     ·rcases more (by omega) with o0|o0
      ·exact _P fun z=>FQ.f16 _k26 16 h.so o0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.pay.pos hg o2 o5 o3 cm m3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k26 17 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos hg o2 o6 o7 o0 o5 cm m3 um h.q.he.2 z
     ·rcases more (by omega) with o0|o0
      ·exact _P fun z=>FQ.f16 _k26 18 h.so o0 av h.q.hL h.q.hi h.b0 h.cz h.q.ha h.q.hv.1 h.pay.pos hg o2 o6 o5 cm h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k26 17 h.so h.q.hv.2 av h.q.hL h.cz h.pay.pos hg o2 o6 o7 o0 o5 cm m3 um h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k18 8 her h.so ie uv h.q.hL o6 h.q.hi h.cz h.pay.pos hg o5 ut cm h.bi gr z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n6:=h.q.hv.2;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q5:=h.bi;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k38 10 hk Q7 av n9 p9 Q4 hL h.q.ha h.q.hv.1 n7 n2 hg wax1 hs o2 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k26 19 hk Q7 n6 uv n9 p9 Q4 hL n7 n2 hg wax1 o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k38 11 hk Q7 av n9 p9 Q4 h.q.ha h.q.hv.1 n7 n2 hg wax3 wax1 hs o2 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k26 20 hk Q7 n6 uv n9 p9 Q4 n7 n2 hg wax3 wax1 o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k38 12 hk Q7 av n9 p9 Q4 h.q.ha h.q.hv.1 n7 n2 hg wax1 hs o2 wax3 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k26 21 hk Q7 n6 uv n9 p9 Q4 n7 n2 hg wax1 wax3 o2 Q5 wax0 n4 z
   ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
    ·exact _P fun z=>FQ.f15 _k18 9 g0x0 ue n9 p9 Q4 h.q.hr n7 n2 ur wax2 wax0 h.q.hs Q5 o2 uk z
    ·have vr:=hv o2
     exact _P fun z=>FQ.f15 _k18 10 g0x0 o2 hk Q7 n9 p9 Q4 n7 n2 vr wax2 wax0 Q5 k0 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f17 _k38 13 hk y Q7 av ue n9 p9 Q4 h.q.ha un n2 g0x0 hs o2 cm lmu n4 z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f16 _k26 22 hk y Q7 n6 uv n9 p9 Q4 n2 g0x0 o2 cm lmu Q5 o1 n4 z
    ·rcases h.bucket hg with o3|⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9⟩
     ·exact False.elim (FQ.f11 (x1:=0) (x2:=0) (x3:=0) (x4:=0) (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 4 o3 g0x0)
     ·exact _P fun z=>FQ.f16 _k26 23 hk o9 y Q7 uv ue n9 Q4 n2 g0x0 rv ur ut o1 o7 Q5 z
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·exact _P fun z=>FQ.f16 _k27 0 o3 y ue n9 p9 Q4 h.q.hr n2 o9 ur o1 o7 h.q.hs Q5 o0 uk z
      ·have vr:=hv o0
       exact _P fun z=>FQ.f16 _k27 1 o3 o0 hk y Q7 n9 p9 Q4 n2 vr o9 o1 o7 Q5 k8 n4 z
     ·exact _P fun z=>FQ.f16 _k27 2 hk y Q7 uv ue n9 Q4 n2 rv ur ut o9 o1 o7 cm Q5 z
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
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f16 _k27 3 wax0 high.eq av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut h.q.he.2 z
   ·rcases splitGap53 h.q.hp (by decide) (460) with o2|o2
    ·exact _P fun z=>FQ.f16 _k27 4 wax0 high.eq av la h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax1 o2 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k27 5 wax0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz un h.q.hc h.pay.pos hg wax1 o2 h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k27 6 wax0 high.eq av la h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax3 ut h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k27 7 wax0 high.eq av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut h.q.he.2 z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f16 _k27 8 wax0 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av uv h.cz wax1 h.q.hc wax2 o7 h.bi high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 9 wax0 g0x0 high.eq h.q.hv.2 h.cz wax1 h.q.hv.1 h.q.hc wax2 ut m8 m4 h.bi o2 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 10 wax0 g0x0 high.eq lm ie h.cz wax1 h.q.hc wax2 ut high.w5 m4 h.bi o2 h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 11 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f16 _k27 11 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc wax2 ut m3 m4 h.bi o2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f16 _k27 12 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc y7 wax0 h.bi h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f16 _k27 13 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hc wax1 ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 14 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 15 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y g0x1 ut h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k27 16 high.eq lm av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos y ut g0x0 g0x1 h.q.he.2 high.w2 z
theorem cashA128x68p7fe7469eb5:Rules53 .a 128 ⟨1630545684,1210231624,-1676618815,492780433,883226749,-1375991182,0,0,405588424,1075365550,27953100,82737355,-817905366,202265692,54364509,31596451,33710932⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m7,k1⟩|⟨o6,o5,m7,k1,p3⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k18 11 o6 ezr h.so erz ue h.q.hi h.cz o5 m7 k1 un h.q.hc h.pay.pos h.pay.pole.1 h.bi z
  ·exact _P fun z=>FQ.f15 _k18 12 o6 ezr h.so erz ue h.q.hi o5 m7 un h.q.hc h.pay.pos h.pay.pole.1 k1 p3 h.bi z
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·exact False.elim (FQ.f1 _k0 0 o1 o2)
    ·exact _P fun z=>FQ.f16 _k27 17 o6 ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o5 ut rb h.bi h.limit o7 o2 z
    ·rcases h.zero67plus with o3|o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o2)
     ·exact False.elim (FQ.f3 _k2 1 o7 o3)
     ·exact _P fun z=>FQ.f16 _k27 18 o6 ez m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o3 o2 z
     ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
     ·exact _P fun z=>FQ.f16 _k27 20 o6 ezr h.q.hv.2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
     ·exact _P fun z=>FQ.f16 _k27 21 o6 h.q.hv.2 m5 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 z
     ·exact _P fun z=>FQ.f16 _k27 22 o6 h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit re o2 z
     ·exact _P fun z=>FQ.f16 _k27 23 o6 ezr h.q.hv.2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o2)
     ·exact False.elim (FQ.f3 _k2 1 o7 o3)
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 1 o7 o0)
      ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k28 0 o6 erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o0 o2 z
       ·exact _P fun z=>FQ.f16 _k28 1 o6 ezr erz h.q.hL m6 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o0 o3 o2 z
       ·exact _P fun z=>FQ.f16 _k28 2 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o0 o3 o2 z
       ·exact _P fun z=>FQ.f16 _k28 3 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o0 o3 o2 z
       ·exact _P fun z=>FQ.f16 _k28 4 o6 ezr erz h.q.hL o4 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o0 o3 o2 z
      ·exact _P fun z=>FQ.f16 _k28 5 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k28 6 o6 h.q.hv.2 erz h.q.hL m2 o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 o2 z
      ·exact _P fun z=>FQ.f16 _k28 7 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o3 o2 z
      ·exact _P fun z=>FQ.f16 _k28 8 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 o2 z
      ·exact _P fun z=>FQ.f16 _k28 9 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o3 o2 z
     ·exact _P fun z=>FQ.f16 _k28 10 o6 ezr erz h.q.hL h.q.hi h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 o8 h.bi o3 h.q.he.2 z
    ·exact _P fun z=>FQ.f16 _k28 11 o6 ezr ez m5 erz h.q.hL h.cz h.q.hv.1 h.q.hc h.pay.pole.1 h.q.hX o5 ut o8 h.bi hz.hw z
    ·rcases h.noGPay with o3|⟨o3,o9⟩|o3
     ·exact False.elim (FQ.f8 _k7 4 o6 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o3 o2)
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 1 o7 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k28 12 o6 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o4 o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 13 o6 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 14 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k28 15 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 16 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k28 17 o6 ezr erz h.q.hL m2 o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 19 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k28 22 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k28 23 o6 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 19 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k29 0 o6 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 19 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
    ·rcases h.noGPay with o3|⟨o3,o9⟩|o3
     ·exact False.elim (FQ.f8 _k7 4 o6 o3 h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.he.1 az hz.hw)
     ·exact False.elim (FQ.f1 _k0 0 o3 o2)
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 1 o7 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k29 1 o6 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o4 o2 z
       ·exact _P fun z=>FQ.f16 _k28 5 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k29 2 o6 ezr ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit z
       ·exact _P fun z=>FQ.f16 _k29 3 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k28 15 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 16 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k29 4 o6 ezr erz h.q.hL m2 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k29 5 o6 ez erz h.q.hL o4 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k29 6 o6 ezr ez erz h.q.hL o4 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k29 7 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k29 8 o6 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·exact _P fun z=>FQ.f16 _k29 9 o6 h.q.hv.2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k29 10 o6 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k29 11 o6 ezr h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k29 7 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k29 8 o6 ezr h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 un h.q.hc h.pay.pole.1 h.q.hX o5 h.bi h.limit hz.hw z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 1 o7 o4)
       ·exact _P fun z=>FQ.f16 _k29 12 o6 ezr erz h.q.hL o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o4 re o2 z
       ·exact _P fun z=>FQ.f16 _k27 19 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 18 o6 ez h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k29 7 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi hz.hw o2 z
       ·exact _P fun z=>FQ.f16 _k28 20 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
       ·exact _P fun z=>FQ.f16 _k28 21 o6 ez h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi h.limit o2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f16 _k29 13 o6 h.pay.floor ezr av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ur o7 h.bi z
  ·exact _P fun z=>FQ.f16 _k29 14 o6 h.pay.floor ezr ez h.q.hv.2 h.q.hL h.q.hv.1 h.q.hc o5 h.q.hX m7 az rb h.bi hz.hw re z
  ·exact _P fun z=>FQ.f16 _k29 15 h.pay.floor ezr ez h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX o5 o6 az rb h.bi hz.hw re z
  ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
   ·rcases h.fix with o1|⟨o1,o7,m5⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with o3|o3
     ·exact False.elim (FQ.f6 _k5 1 o6 ez kwz h.q.hv.1 o3)
     ·rcases h.zeros60 with ⟨o0,m2⟩|⟨o0,m2⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o4|o4
       ·rcases step53 w (0) with m1|m1
        ·exact _P fun z=>FQ.f15 _k18 13 o6 h.q.hL o5 kwz h.q.hi h.cz h.q.hc h.pay.pos m7 o3 ut h.bi m1 o2 o1 z
        ·exact _P fun z=>FQ.f17 _k38 14 ez m1 h.so h.q.hL o5 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos m7 o3 ut o4 ay m2 o1 z
       ·rcases step53 w (0) with m1|m1
        ·exact _P fun z=>FQ.f15 _k18 13 o6 h.q.hL o5 kwz h.q.hi h.cz h.q.hc h.pay.pos m7 o3 ut h.bi m1 o2 o1 z
        ·exact _P fun z=>FQ.f15 _k18 14 o6 ez m1 h.so h.q.hL o5 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos m7 ut h.q.he.2 o1 z
      ·exact _P fun z=>FQ.f16 _k29 16 o6 h.pay.floor ez h.so m2 u4 h.q.hL o5 h.cz h.q.hc m7 ut h.bi o2 h.q.he.2 o1 z
      ·exact _P fun z=>FQ.f16 _k29 17 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc m7 ut u5 h.bi o2 h.q.he.2 o1 z
      ·exact _P fun z=>FQ.f16 _k29 16 o6 h.pay.floor ez h.so m2 u4 h.q.hL o5 h.cz h.q.hc m7 ut h.bi o2 h.q.he.2 o1 z
      ·exact _P fun z=>FQ.f16 _k29 18 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc m7 ut u5 h.bi o2 h.q.he.2 o1 z
      ·exact _P fun z=>FQ.f16 _k29 19 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc m7 ut u5 h.bi o2 h.q.he.2 o1 z
    ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with o0|o0
      ·exact False.elim (FQ.f6 _k5 1 o6 ez kwz h.q.hv.1 o0)
      ·rcases splitGap53 h.modT (by decide) (0) with o4|o4
       ·exact False.elim (FQ.f2 _k1 0 o1 o4 o3)
       ·exact _P fun z=>FQ.f15 _k18 15 o6 h.so h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o0 o4 h.bi o2 o3 h.q.he.2 z
     ·rcases h.cash67 with o0|⟨o0,m2⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with o4|o4
       ·exact False.elim (FQ.f6 _k5 1 o6 ez kwz h.q.hv.1 o4)
       ·rcases step53 T (10) with m1|m1
        ·exact _P fun z=>FQ.f16 _k29 20 o6 h.q.hL o5 h.q.hi h.cz h.q.hc o3 u2 m7 o4 m2 h.bi o2 uk h.q.he.2 m1 z
        ·exact _P fun z=>FQ.f14 _k12 2 m1 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o4 h.bi o2 uk um h.q.he.2 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
    rcases h.neg hz with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f15 _k18 16 o6 o2 ve h.q.hL o5 h.q.hi h.cz o1 h.q.hc h.pay.pos h.pay.pole.1 m4 m7 h.bi k0 z
    ·exact _P fun z=>FQ.f15 _k18 17 o6 o2 ve h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos h.pay.pole.1 m7 kz h.bi o7 k0 z
  ·exact _P fun z=>FQ.f15 _k18 18 o6 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o5 h.q.hX m7 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k18 19 ez o5 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k29 21 o5 h.q.hv.2 uv h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 hg h.q.hX o2 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k38 15 o5 o2 h.so av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX o6 cm h.bi h.q.he.2 z
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k29 22 h.so h.q.hv.2 uv h.q.hL o6 h.cz h.pay.pos h.pay.pole.1 hg h.q.hX m7 ut o2 cm h.bi h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k38 16 o2 h.so av h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.pay.pos h.pay.pole.1 hg h.q.hX m7 o5 cm h.bi h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k29 23 o6 her h.so ie uv h.q.hi h.cz o5 h.pay.pos hg h.q.hX m7 ut cm h.bi gr z
  ·exact _P fun z=>FQ.f17 _k38 17 h.pay.floor her ie av uv h.q.hL h.q.hi h.cz h.pay.pole.1 h.q.hX o5 o6 cm h.bi gr hw h.q.he.2 z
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
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 9 hk Q7 av hX n9 Q4 hL h.q.ha n5 n7 n2 p9 hg wax1 o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k38 18 hk Q7 n6 uv hX Q4 hL n7 n2 p9 hg wax1 ut o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 10 hk Q7 av n9 Q4 wax2 h.q.ha n5 n7 n2 p9 hg wax3 wax1 o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k38 19 hk Q7 n6 uv Q4 wax2 n7 n2 p9 hg wax3 wax1 ut o2 Q5 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 11 hk Q7 av n9 Q4 h.q.ha n5 n7 n2 p9 hg wax2 wax1 o2 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k38 20 hk Q7 n6 uv Q4 n7 n2 p9 hg wax2 wax1 ut wax3 o2 Q5 wax0 n4 z
   ·exact _P fun z=>FQ.f16 _k30 0 g0x0 hk Q7 ue n9 Q4 n7 n2 p9 wax2 rv ur ut wax1 wax0 Q5 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f18 _k43 12 y Q7 av ue n9 Q4 h.q.ha n5 n2 p9 g0x0 hs o2 cm lmu xmu Q5 n4 z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k38 21 hk y Q7 n6 uv Q4 n2 p9 g0x0 ut o2 cm lmu xmu Q5 o1 n4 z
    ·rcases h.bucket hg with o3|⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 2 o3 g0x0)
     ·exact _P fun z=>FQ.f17 _k38 22 hk o9 y Q7 ue n9 Q4 n2 p9 g0x0 rv ur ut o1 o7 xmu Q5 z
     ·exact _P fun z=>FQ.f17 _k38 23 o3 hk y Q7 ue n9 Q4 n2 p9 o9 rv ur ut o1 o7 xmu Q5 z
     ·exact _P fun z=>FQ.f17 _k39 0 hk y Q7 ue n9 Q4 n2 p9 rv ur ut o9 o1 o7 cm xmu Q5 z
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
   ·exact False.elim (FQ.f8 _k7 5 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 6 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k39 1 wax0 high.eq h.so ie av hw la h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax2 z
   ·exact _P fun z=>FQ.f17 _k39 2 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg h.q.hX wax1 z
   ·exact _P fun z=>FQ.f17 _k39 3 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.pay.pole.1 hg wax3 z
   ·rcases step53 r (89) with o2|o2
    ·exact _P fun z=>FQ.f17 _k39 4 wax0 high.eq ie av la h.q.hL h.b0 h.cz wax1 h.q.hv.1 un h.q.hc h.pay.pos h.pay.pole.1 hg wax2 o2 z
    ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
     ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
      ·exact _P fun z=>FQ.f17 _k39 5 g0x0 high.eq o2 la h.q.hL h.q.hi h.b0 h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 wax2 o1 o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f17 _k39 6 wax0 high.eq h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos hg o9 u2 wax2 h.bi o1 um h.q.he.2 z
     ·exact _P fun z=>FQ.f17 _k39 7 wax0 high.eq o7 o1 h.so h.q.hL h.q.hi h.cz wax1 h.q.hc h.pay.pos h.pay.pole.1 hg wax2 h.bi k3 h.q.he.2 z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f17 _k39 8 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o7 h.bi high.w2 z
    ·rcases step53 p (373) with o1|o1
     ·exact _P fun z=>FQ.f17 _k39 9 wax0 g0x0 high.eq h.q.hv.2 m3 h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m4 h.bi h.q.he.2 o1 o2 z
     ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
      ·rcases step53 b (0) with o0|o0
       ·exact _P fun z=>FQ.f17 _k39 10 wax0 g0x0 high.eq lm o1 h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut m4 o0 high.w2 o3 o2 z
       ·exact _P fun z=>FQ.f17 _k39 11 wax0 g0x0 high.eq lm o0 o1 ie h.cz wax1 h.q.ha h.q.hc h.q.hX wax2 ut h.bi o3 o2 z
      ·exact _P fun z=>FQ.f17 _k39 12 wax0 g0x0 high.eq o9 o3 h.q.hv.2 h.cz wax1 h.q.hc h.pay.pole.1 h.q.hX wax2 m4 h.bi high.w2 u7 h.q.he.2 z
    ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
     ·exact _P fun z=>FQ.f17 _k39 13 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc m3 h.q.hX wax2 ut m4 h.bi o1 h.q.he.2 o2 z
     ·exact False.elim (FQ.f6 _k5 2 o1 o7 h.q.hi m8 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k39 14 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k39 14 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k39 15 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 h.bi high.w2 h.q.he.2 z
    ·exact _P fun z=>FQ.f17 _k39 16 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 h.bi high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 17 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 18 g0x0 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y g0x1 ut high.w2 h.q.he.2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k39 19 high.eq lm av la h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 h.q.hX y ut g0x0 g0x1 high.w2 h.q.he.2 z
theorem cashA64x68pc3cb81c612:Rules53 .a 64 ⟨1314582838,795421664,-1286980293,380685263,673396329,-1054065592,2832986,0,335320407,768694958,22096229,63208986,-627548314,165340445,39842895,18277291,27556724⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m7,k1⟩|⟨o6,o5,m7,k1,p3⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k18 20 o6 ezr erz h.q.hi h.pay.pole.1 h.cz o5 m7 k1 h.q.hv.1 h.q.hc h.pay.pos h.bi uk re z
  ·exact _P fun z=>FQ.f15 _k18 21 o6 ezr erz h.q.hi h.pay.pole.1 o5 m7 h.q.hv.1 h.q.hc h.pay.pos k1 p3 h.bi uk re z
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact _P fun z=>FQ.f16 _k30 1 o6 o1 ez erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 ut az h.bi o2 z
    ·exact False.elim (FQ.f1 _k0 0 o1 o2)
    ·rcases h.zeros60 with ⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0⟩
     ·exact False.elim (FQ.f1 _k0 0 o3 o2)
     ·exact _P fun z=>FQ.f16 _k30 2 o6 ezr ez h.q.hL h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 o1 h.bi h.limit o9 z
     ·rcases h.zero67plus with o0|o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o0)
      ·exact _P fun z=>FQ.f16 _k30 3 o6 ez erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 o0 z
      ·exact _P fun z=>FQ.f16 _k30 4 o6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k30 5 o6 ez erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k30 6 o6 ez u2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 z
      ·exact _P fun z=>FQ.f16 _k30 7 o6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k30 8 o6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
     ·rcases h.zero66 with o0|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k30 9 o6 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.hc h.q.hX o5 u0 h.bi o4 o0 z
       ·exact _P fun z=>FQ.f16 _k30 10 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 11 o6 h.q.hv.2 erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o2 h.limit o0 z
       ·exact _P fun z=>FQ.f16 _k30 12 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut u0 h.bi o2 o0 z
       ·exact _P fun z=>FQ.f16 _k30 13 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o2 h.limit o0 z
       ·exact _P fun z=>FQ.f16 _k30 14 o6 h.q.hv.2 erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o2 h.limit o0 z
      ·exact _P fun z=>FQ.f16 _k30 15 o6 ezr erz h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.q.hX o5 u0 h.bi o0 h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k30 16 o6 ez u2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
     ·rcases h.neg hz with o0|⟨o0,m2⟩
      ·rcases h.vCases with o4|⟨o4,m6,k5,k7,p2,p0⟩
       ·rcases h.zero67 with m1|m1|m1|⟨m1,k6⟩|m1|m1|m1
        ·exact False.elim (FQ.f1 _k0 0 m1 o2)
        ·exact False.elim (FQ.f3 _k2 0 o9 m1)
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u9⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o2)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f16 _k30 17 o6 h.q.hL m1 h.cz h.q.hr h.q.hc h.q.hX o5 ut u0 h.bi o2 m0 o4 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k30 18 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k30 19 o6 ez erz h.q.hL u9 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k30 20 o6 h.q.hv.2 erz h.q.hL m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
         ·exact _P fun z=>FQ.f16 _k30 21 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k30 22 o6 h.q.hv.2 erz h.q.hL m0 h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u9⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o2)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f16 _k30 23 o6 h.q.hL k6 h.cz h.q.hr h.q.hc h.q.hX o5 ut u0 h.bi o2 m0 o4 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k30 18 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k30 19 o6 ez erz h.q.hL u9 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 0 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 re z
         ·exact _P fun z=>FQ.f16 _k30 21 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 1 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
        ·exact _P fun z=>FQ.f16 _k31 2 o6 ez erz h.q.hL m1 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 re z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u9⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o2)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f16 _k31 3 o6 h.q.hL m1 h.cz h.q.hr h.q.hc h.q.hX o5 ut u0 h.bi o2 m0 o4 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k30 18 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k30 19 o6 ez erz h.q.hL u9 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 0 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 re z
         ·exact _P fun z=>FQ.f16 _k30 21 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 1 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
        ·rcases h.zero67plus with m0|m0|m0|m0|⟨m0,u9⟩|m0|m0|m0
         ·exact False.elim (FQ.f1 _k0 0 m0 o2)
         ·exact False.elim (FQ.f3 _k2 0 o9 m0)
         ·exact _P fun z=>FQ.f16 _k31 4 o6 h.q.hL m1 h.cz h.q.hr h.q.hc h.q.hX o5 ut u0 h.bi o2 m0 o4 re hz.hw z
         ·exact _P fun z=>FQ.f16 _k30 10 o6 h.q.hv.2 erz h.q.hL m0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
         ·exact _P fun z=>FQ.f16 _k30 19 o6 ez erz h.q.hL u9 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 0 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 re z
         ·exact _P fun z=>FQ.f16 _k30 21 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
         ·exact _P fun z=>FQ.f16 _k31 1 o6 ez erz h.q.hL m0 h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit re z
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o4
        exact _P fun z=>FQ.f16 _k31 5 o6 m6 o4 ve h.q.hL h.q.hi h.pay.pole.1 h.cz o0 h.q.hc vr h.q.hX o5 u0 h.bi p0 z
      ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k31 6 o6 ezr h.q.hL o4 h.q.hi h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX o5 h.bi h.limit o0 z
       ·exact _P fun z=>FQ.f16 _k31 7 o6 ezr h.q.hL m6 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit o0 z
       ·exact _P fun z=>FQ.f16 _k31 8 o6 ezr h.q.hL o4 h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hr un h.q.he.1 h.q.hc h.q.hX o5 h.bi o0 z
       ·exact _P fun z=>FQ.f16 _k31 9 o6 ezr h.q.hL o4 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit o0 z
       ·exact _P fun z=>FQ.f16 _k31 10 o6 ezr h.q.hL o4 h.q.hi h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 h.bi h.limit o0 z
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o2)
      ·exact False.elim (FQ.f3 _k2 0 o9 o0)
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k31 11 o6 ezr h.q.hL o0 h.pay.pole.1 h.cz h.q.hr un h.q.he.1 h.q.hc h.q.hX o5 u0 h.bi o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 4 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 5 o6 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 12 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k30 7 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 8 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k31 13 o6 ezr h.q.hL m2 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 u0 h.bi o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 4 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 5 o6 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 12 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k30 7 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 8 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·exact _P fun z=>FQ.f16 _k31 14 o6 ez erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k31 15 o6 ezr h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 u0 h.bi o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 4 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 5 o6 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 12 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k30 7 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 8 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
      ·rcases h.zero67plus with o4|o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o2)
       ·exact False.elim (FQ.f3 _k2 0 o9 o4)
       ·exact _P fun z=>FQ.f16 _k31 16 o6 ezr h.q.hL o0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hr un h.q.hc h.q.hX o5 u0 h.bi o4 hz.hw z
       ·exact _P fun z=>FQ.f16 _k30 4 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 5 o6 ez erz h.q.hL m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k31 12 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut u0 h.bi o2 z
       ·exact _P fun z=>FQ.f16 _k30 7 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
       ·exact _P fun z=>FQ.f16 _k30 8 o6 ez erz h.q.hL o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o2 h.limit z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f16 _k31 17 o6 h.pay.floor ezr h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o7 h.bi z
  ·exact _P fun z=>FQ.f16 _k31 18 o6 h.pay.floor ezr ez av erz h.q.hL h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o5 h.q.hX m7 rb h.bi z
  ·exact _P fun z=>FQ.f16 _k31 19 h.pay.floor ezr ez av erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 rb h.bi z
  ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
   ·rcases h.fix with o1|⟨o1,o7,m5⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with o3|o3
     ·exact False.elim (FQ.f6 _k5 3 o6 ez kwz h.q.hv.1 o3)
     ·rcases h.zeros60 with ⟨o0,m2⟩|⟨o0,m2⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o4|o4
       ·rcases step53 r (16) with m1|m1
        ·exact _P fun z=>FQ.f15 _k18 22 o6 h.so h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o3 ut h.bi o1 o2 m1 z
        ·exact _P fun z=>FQ.f17 _k39 20 o6 m1 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 ut o4 h.bi o1 ay o2 m2 h.q.he.2 z
       ·rcases step53 w (0) with m1|m1
        ·exact _P fun z=>FQ.f15 _k18 23 o6 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o3 ut h.q.hK h.bi o1 o2 m1 z
        ·exact _P fun z=>FQ.f15 _k19 0 o6 ez m1 h.so h.q.hL o5 h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos m7 ut o1 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k31 20 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 ut h.bi o1 o2 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k31 21 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc m7 ut u5 h.bi o1 o2 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k31 20 o6 h.so m2 u4 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 ut h.bi o1 o2 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k31 22 o6 ez h.so m2 u4 h.q.hL o5 h.cz h.q.hc m7 ut u5 h.bi o1 o2 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k31 23 o6 ez h.so m2 u4 h.q.hL o5 h.cz h.q.hc m7 ut u5 h.bi o1 o2 h.q.he.2 z
    ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with o0|o0
      ·exact False.elim (FQ.f6 _k5 3 o6 ez kwz h.q.hv.1 o0)
      ·rcases splitGap53 h.modT (by decide) (0) with o4|o4
       ·exact False.elim (FQ.f2 _k1 0 o1 o4 o3)
       ·exact _P fun z=>FQ.f15 _k19 1 o6 h.so h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o0 o4 h.bi o2 o3 h.q.he.2 z
     ·rcases h.cash67 with o0|⟨o0,m2⟩
      ·exact False.elim (FQ.f1 _k0 0 o1 o0)
      ·rcases splitGap53 h.q.hp (by decide) (7) with o4|o4
       ·exact False.elim (FQ.f6 _k5 3 o6 ez kwz h.q.hv.1 o4)
       ·rcases step53 T (10) with m1|m1
        ·exact _P fun z=>FQ.f16 _k32 0 o6 h.q.hL o5 h.q.hi h.cz h.q.hc o3 u2 m7 o4 m2 h.bi m1 o2 uk h.q.he.2 z
        ·exact _P fun z=>FQ.f15 _k19 2 o6 m1 h.q.hL o5 h.q.hi h.cz h.q.hc h.pay.pos m7 o4 h.bi o2 uk um h.q.he.2 z
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o2
    rcases h.neg hz with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f15 _k19 3 o6 o2 ve h.q.hL o5 h.q.hi h.pay.pole.1 h.cz o1 h.q.hc h.pay.pos m4 m7 h.bi k0 z
    ·exact _P fun z=>FQ.f15 _k19 4 o6 o2 ve h.q.hL o5 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos m7 kz h.bi o7 k0 z
  ·exact _P fun z=>FQ.f15 _k19 5 o6 ez uv h.q.hL kwz h.q.hi h.q.hc h.pay.pos o5 h.q.hX m7 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k19 6 ez o5 uv h.q.hL kwz h.q.hi h.cz h.q.hc h.pay.pos h.q.hX kz ut o6 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f17 _k39 21 h.pay.floor o5 h.q.hv.2 av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o2 cm h.bi uk h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k39 22 o5 o2 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 cm h.bi h.q.he.2 z
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k32 1 h.so h.q.hv.2 uv h.q.hL o6 h.cz h.pay.pos hg h.q.hX m7 ut o2 cm h.bi um h.q.he.2 z
   ·exact _P fun z=>FQ.f17 _k39 23 o2 h.so av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hv.1 un h.pay.pos hg h.q.hX m7 o5 cm h.bi h.q.he.2 z
  ·exact _P fun z=>FQ.f16 _k32 2 o6 her h.so ie uv h.q.hi h.pay.pole.1 h.cz o5 h.pay.pos h.q.hX m7 ut cm h.bi gr z
  ·exact _P fun z=>FQ.f17 _k40 0 h.pay.floor her h.q.hv.2 ie av uv h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hX o5 o6 cm h.bi gr hw z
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
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 13 Q7 av hX n9 p9 Q4 hL h.q.ha n5 n7 n2 hg wax1 hs o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 1 hk Q7 n6 uv hX Q4 hL n7 n2 hg wax1 ut o2 Q5 wax0 um n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 14 Q7 av n9 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 wax1 hs o2 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 2 hk Q7 n6 uv Q4 wax2 n7 n2 hg wax3 wax1 ut o2 Q5 wax0 um n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 15 Q7 av n9 p9 Q4 h.q.ha n5 n7 n2 hg wax2 wax1 hs o2 wax3 Q5 wax0 n4 z
    ·exact _P fun z=>FQ.f17 _k40 3 hk Q7 n6 uv Q4 n7 n2 hg wax2 wax1 ut wax3 o2 Q5 wax0 um n4 z
   ·rcases h.vCases with o2|⟨o2,m3,m8,m4,u6,k0⟩
    ·exact _P fun z=>FQ.f16 _k32 3 g0x0 hk ue n9 p9 Q4 h.q.hr n7 n2 wax2 ur wax1 wax0 Q5 o2 uk z
    ·have vr:=hv o2
     exact _P fun z=>FQ.f16 _k32 4 g0x0 o2 hk Q7 n9 p9 Q4 n7 n2 vr wax2 wax1 wax0 Q5 k0 n4 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f18 _k43 16 y Q7 av ue n9 p9 Q4 h.q.ha n5 n2 g0x0 hs o2 cm lmu xmu Q5 n4 z
   ·rcases nearDiv53 nuq with o1|⟨o1,o7⟩
    ·exact _P fun z=>FQ.f17 _k40 4 hk y Q7 n6 uv Q4 n2 g0x0 ut o2 cm lmu xmu Q5 o1 um n4 z
    ·rcases h.bucket hg with o3|⟨o3,o9⟩|⟨o3,o9⟩|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 3 o3 g0x0)
     ·exact _P fun z=>FQ.f17 _k40 5 hk o9 y Q7 uv ue n9 Q4 n2 g0x0 rv ur ut o1 o7 xmu Q5 z
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·exact _P fun z=>FQ.f17 _k40 6 o3 hk y ue n9 p9 Q4 h.q.hr n2 o9 ur o1 o7 xmu Q5 o0 uk z
      ·have vr:=hv o0
       exact _P fun z=>FQ.f17 _k40 7 o3 o0 hk y Q7 n9 p9 Q4 n2 vr o9 o1 o7 xmu Q5 k8 n4 z
     ·exact _P fun z=>FQ.f17 _k40 8 hk y Q7 uv ue n9 Q4 n2 rv ur ut o9 o1 o7 cm xmu Q5 z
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
   ·exact False.elim (FQ.f8 _k7 7 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 8 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k40 9 wax0 high.eq h.so av hw la h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 ut z
   ·exact _P fun z=>FQ.f17 _k40 10 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 ut z
   ·exact _P fun z=>FQ.f17 _k40 11 wax0 high.eq h.so av la wax2 h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg ut wax3 z
   ·exact _P fun z=>FQ.f17 _k40 12 wax0 high.eq h.so av la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos hg wax2 ut z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f17 _k40 13 wax0 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz wax1 h.q.hc h.q.hX wax2 o7 h.bi high.w2 z
    ·rcases splitGap53 h.q.hp (by decide) (20) with o1|o1
     ·exact False.elim (FQ.f6 _k5 4 lm h.q.hv.2 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
     ·exact _P fun z=>FQ.f17 _k40 14 wax0 g0x0 high.eq ie m3 h.cz wax1 h.q.hc h.q.hX wax2 o1 ut m8 m4 h.bi o2 high.w2 z
    ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
     ·exact _P fun z=>FQ.f17 _k40 15 wax0 g0x0 high.eq lm h.cz wax1 h.q.ha h.q.hc m3 h.q.hX wax2 ut m4 h.bi o2 o1 h.q.he.2 z
     ·exact False.elim (FQ.f6 _k5 2 o1 o7 h.q.hi m8 h.q.he.2 high.w2)
    ·exact _P fun z=>FQ.f17 _k40 16 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k40 16 wax0 g0x0 high.eq lm h.q.hv.2 ie h.cz wax1 h.q.hv.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>FQ.f17 _k40 17 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 h.bi h.q.he.2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k40 18 g0x0 high.eq lm h.pay.floor h.q.hv.2 av h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 ut ge8 h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 19 g0x0 high.eq g0x1 lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 20 g0x0 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y g0x1 ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k40 21 high.eq lm av la h.q.hL h.q.hi h.pay.pole.1 h.cz h.pay.pos h.q.hX y ut g0x0 g0x1 h.bi h.q.he.2 high.w2 z
theorem cashE64x68p7e9c8d0cf3:EvenRules53 64 ⟨466400316,20939660,-568547085,192647041,260892369,-437385501,-273752075,2399376,93980740,923095711,10209092,10122906,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with o2|o2|o2
  ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
   ·rcases splitGap53 h.modT (by decide) (0) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 0 o2 ezr ez h.so av h.q.hc h.pay.pos h.q.hv.1 o1 az o3 h.bi ay z
    ·rcases step53 r (0) with o0|o0
     ·rcases step53 k (-1) with o4|o4
      ·exact _P fun z=>FQ.f13 _k11 1 o2 ez h.so yn h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 o3 o4 z
      ·exact _P fun z=>FQ.f13 _k11 2 o2 ezr o4 yn h.q.hi h.q.hc h.pay.pos un o3 h.bi o0 re z
     ·rcases step53 e (0) with o4|o4
      ·rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
       ·exact False.elim (FQ.f2 _k1 5 o0 m1 o4)
       ·exact _P fun z=>FQ.f13 _k11 3 o2 h.so h.q.hv.2 h.q.hc h.pay.pos h.q.hv.1 un m1 o3 az h.bi o4 ay z
      ·exact _P fun z=>FQ.f13 _k11 4 o2 ez o4 h.so erz h.q.hc h.pay.pos h.q.hv.1 un o3 az h.bi ay z
   ·rcases step53 r (0) with o3|o3
    ·rcases step53 k (-1) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 5 o2 ez h.so h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 o0 o7 ay z
     ·exact _P fun z=>FQ.f13 _k11 6 o2 ezr o0 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un h.bi o3 re z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 7 o2 ez o3 erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un o0 h.bi o7 ay z
     ·rcases step53 e (0) with o4|o4
      ·rcases splitGap53 h.q.hp (by decide) (0) with m1|m1
       ·exact False.elim (FQ.f2 _k1 5 o3 m1 o4)
       ·exact _P fun z=>FQ.f13 _k11 8 o2 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un m1 h.bi o7 o4 ay z
      ·exact _P fun z=>FQ.f13 _k11 9 o2 ez o4 h.so erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o7 ay z
   ·rcases step53 k (0) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 10 o2 ez h.so o7 m5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o3 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 11 o2 ez o3 erz h.pay.pole.1 h.q.hc h.pay.pos un az o0 h.bi h.q.he.2 ay z
     ·exact _P fun z=>FQ.f13 _k11 12 o2 ez o3 h.so o7 h.pay.pole.1 h.q.hc h.pay.pos un o0 ya h.bi h.q.he.2 z
   ·rcases step53 k (0) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 10 o2 ez h.so o7 m5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o3 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 11 o2 ez o3 erz h.pay.pole.1 h.q.hc h.pay.pos un az o0 h.bi h.q.he.2 ay z
     ·exact _P fun z=>FQ.f13 _k11 13 o2 ez o3 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un o0 h.bi h.q.he.2 z
   ·rcases step53 k (0) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 10 o2 ez h.so o7 m5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o3 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 11 o2 ez o3 erz h.pay.pole.1 h.q.hc h.pay.pos un az o0 h.bi h.q.he.2 ay z
     ·exact _P fun z=>FQ.f13 _k11 12 o2 ez o3 h.so o7 h.pay.pole.1 h.q.hc h.pay.pos un o0 ya h.bi h.q.he.2 z
   ·rcases step53 k (0) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 10 o2 ez h.so o7 m5 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o3 ay z
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 14 o2 ez o3 h.so o7 erz h.pay.pole.1 h.q.hc un o8 o0 h.bi ay z
     ·exact _P fun z=>FQ.f13 _k11 13 o2 ez o3 h.so erz h.pay.pole.1 h.q.hc h.pay.pos un o0 h.bi h.q.he.2 z
   ·rcases step53 a (2) with o3|o3
    ·exact _P fun z=>FQ.f13 _k11 15 o2 ez h.so o7 m5 erz h.pay.pole.1 h.q.hc un o8 h.bi ay o3 z
    ·rcases step53 k (0) with o0|o0
     ·exact _P fun z=>FQ.f13 _k11 16 o2 ez o3 h.so o7 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.bi o0 ay z
     ·exact _P fun z=>FQ.f13 _k11 17 o2 ez o0 h.so o7 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un o8 h.bi ay z
  ·exact _P fun z=>FQ.f13 _k11 18 h.pay.floor h.so h.q.hv.2 erz h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 o2 az h.bi ay z
  ·exact _P fun z=>FQ.f13 _k11 19 ez h.so kwz yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un o2 h.bi h.q.he.2 z
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>FQ.f14 _k12 3 h.so ie yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.q.he.1 hg h.bi hw z
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with o2|o2
  ·rcases step53 k (42) with o1|o1
   ·rcases h.mains60 high.toHigh53 with ⟨o3,o9⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0⟩|⟨o3,o9,u2,u0,u8⟩|⟨o3,o9,u2,u0,u8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with o0|o0
     ·exact False.elim (FQ.f8 _k7 9 lm h.q.hv.2 av h.q.hv.1 o3 hg o2 o0 h.q.he.2)
     ·rcases splitMultiple53 hb0 (by decide) (2) with o4|o4
      ·exact False.elim (FQ.f9 _k8 0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o4 o2 h.q.he.2)
      ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 9 lm h.q.hv.2 h.q.hv.1 h.q.ha high.w5 o4 o2 o1 h.q.he.2)
    ·rcases step53 e (0) with o0|o0
     ·exact False.elim (FQ.f5 _k4 0 high.eq o9 h.q.ha hg o2 o0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with o4|o4
      ·exact False.elim (FQ.f9 _k8 0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o4 o2 h.q.he.2)
      ·exact False.elim (FQ.f5 _k4 1 o9 h.q.ha o4 o2 o1 h.q.he.2)
    ·rcases step53 w (85) with o0|o0
     ·exact False.elim (FQ.f9 _k8 1 high.eq la h.b0 h.q.hv.1 h.q.ha hg u2 o1 h.q.he.2 o0)
     ·exact False.elim (FQ.f6 _k5 5 o0 h.so h.b0 h.q.hv.1 o9 o1 h.q.he.2)
    ·exact False.elim (FQ.f7 _k6 0 high.eq lm h.q.hv.2 ie h.q.hv.1 hg o9 o2)
    ·exact False.elim (FQ.f7 _k6 0 high.eq lm h.q.hv.2 ie h.q.hv.1 hg o9 o2)
   ·rcases step53 r (42) with o3|o3
    ·exact False.elim (FQ.f6 _k5 6 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg o3)
    ·rcases h.bucket hg with o0|⟨o0,m2⟩|⟨o0,m2⟩|⟨o0,m2⟩
     ·rcases h.vCases with o4|⟨o4,m6,k5,k7,p2,p0⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨m1,k6⟩|m1|⟨m1,k6,p1,k4⟩|⟨m1,k6,p1,k4⟩
       ·rcases h.cash67 with m0|⟨m0,u9⟩
        ·exact False.elim (FQ.f1 _k0 0 m1 m0)
        ·rcases splitGap53 h.modT (by decide) (1) with m9|m9
         ·rcases splitMultiple53 hb0 (by decide) (2) with u3|u3
          ·exact False.elim (FQ.f6 _k5 7 high.eq o1 h.q.ha hg u3 o2 h.q.he.2)
          ·exact _P fun z=>FQ.f14 _k12 4 o0 high.eq lm o3 h.q.hv.2 h.q.hc un u3 u9 m9 o2 h.bi o4 ay z
         ·rcases splitMultiple53 hb0 (by decide) (2) with u3|u3
          ·exact False.elim (FQ.f6 _k5 7 high.eq o1 h.q.ha hg u3 o2 h.q.he.2)
          ·rcases step53 T (99) with u1|u1
           ·rcases step53 p (15) with d10x0|d10x0
            ·exact False.elim (FQ.f11 _k9 10 o0 high.eq lm o3 ie h.q.hv.1 un u3 u9 o2 u1 d10x0)
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact False.elim (FQ.f8 _k7 10 high.eq o0 lm h.q.hv.2 ie h.q.hv.1 u3 d11x0)
             ·exact _P fun z=>FQ.f14 _k12 5 o0 high.eq lm h.pay.floor o3 d11x0 h.q.hc un u9 o2 h.bi u1 o4 ay z
           ·rcases step53 k (52) with d10x0|d10x0
            ·exact False.elim (FQ.f8 _k7 10 high.eq o0 lm h.q.hv.2 ie h.q.hv.1 u3 d10x0)
            ·rcases splitGap53 h.modT (by decide) (25) with d11x0|d11x0
             ·exact _P fun z=>FQ.f14 _k12 6 o0 high.eq lm h.pay.floor o3 d10x0 h.q.hc un u9 d11x0 o2 h.bi o4 ay z
             ·exact _P fun z=>FQ.f14 _k12 7 o0 high.eq lm h.pay.floor o3 d10x0 h.q.hv.2 h.q.hc h.q.hv.1 un d11x0 o2 h.bi ay z
       ·rcases h.mains60 high.toHigh53 with ⟨m0,u9⟩|⟨m0,u9,p5,p4⟩|⟨m0,u9,p5,p4⟩|⟨m0,u9,p5,p4,p7⟩|⟨m0,u9,p5,p4,p7⟩
        ·rcases h.cash67 with m9|⟨m9,p6⟩
         ·exact False.elim (FQ.f1 _k0 0 m0 m9)
         ·rcases step53 T (3) with u3|u3
          ·rcases step53 b (0) with u1|u1
           ·rcases splitGap53 h.modT (by decide) (0) with d10x0|d10x0
            ·exact False.elim (FQ.f4 _k3 0 av h.q.hv.1 m0 d10x0 m1)
            ·exact False.elim (FQ.f2 _k1 6 un d10x0 u3)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f6 _k5 7 high.eq o1 h.q.ha hg d10x0 o2 h.q.he.2)
            ·exact _P fun z=>FQ.f14 _k12 8 o0 high.eq u1 o3 yn h.q.hc un d10x0 p6 o2 h.bi u3 o4 m1 z
          ·rcases splitMultiple53 hb0 (by decide) (2) with u1|u1
           ·exact False.elim (FQ.f6 _k5 7 high.eq o1 h.q.ha hg u1 o2 h.q.he.2)
           ·exact _P fun z=>FQ.f14 _k12 9 o0 high.eq h.pay.floor o3 h.q.hv.2 yn h.q.hc un u1 p6 o2 h.bi o4 m1 z
        ·rcases splitMultiple53 hb0 (by decide) (2) with m9|m9
         ·exact False.elim (FQ.f6 _k5 7 high.eq o1 h.q.ha hg m9 o2 h.q.he.2)
         ·exact _P fun z=>FQ.f14 _k12 10 o0 high.eq o3 h.q.hv.2 yn h.pay.pole.1 h.q.hc un m9 p4 o2 h.bi o4 m1 z
        ·rcases step53 b (0) with m9|m9
         ·rcases splitMultiple53 hb0 (by decide) (2) with u3|u3
          ·exact False.elim (FQ.f8 _k7 11 high.eq o1 h.q.hi hg u3 p5 o4 h.q.he.2 m1)
          ·exact _P fun z=>FQ.f14 _k12 11 o0 high.eq lm yn h.pay.pole.1 h.q.hc un u9 u3 p4 o2 m9 o4 h.q.he.2 z
         ·exact False.elim (FQ.f4 _k3 1 m9 u9 h.bi o4 h.q.he.2)
        ·exact False.elim (FQ.f5 _k4 2 high.eq o0 o3 u9 o2 m1)
        ·exact False.elim (FQ.f5 _k4 2 high.eq o0 o3 u9 o2 m1)
       ·exact False.elim (FQ.f7 _k6 1 high.eq h.q.hv.2 h.q.hv.1 k6 hg p1 o2 h.q.he.2)
       ·exact False.elim (FQ.f6 _k5 8 lm h.q.hv.2 h.q.hv.1 k6 hg o2 h.q.he.2)
      ·exact False.elim (FQ.f7 _k6 2 o4 high.eq m6 h.q.hv.2 hg o2 h.q.he.2 high.w2)
     ·exact False.elim (FQ.f6 _k5 9 o0 lm h.q.hv.2 h.q.hv.1 h.q.ha o2 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 10 o0 lm h.q.hv.2 h.q.hv.1 h.q.ha o2 h.q.he.2)
     ·exact False.elim (FQ.f6 _k5 11 lm h.q.hv.2 h.q.hv.1 h.q.ha o0 o2 h.q.he.2)
  ·rcases h.bucket hg with o1|⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with o3|o3
    ·rcases splitGap53 h.q.hp (by decide) (25) with o0|o0
     ·exact _P fun z=>FQ.f14 _k12 12 high.eq h.so ie la yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.ha hg o3 o0 z
     ·rcases h.highCash64 high.toHigh53 with ⟨o4,m6⟩|o4|⟨o4,m6,k5,k7⟩|⟨o4,m6,k5,k7⟩
      ·rcases splitGap53 h.modT (by decide) (0) with m1|m1
       ·exact _P fun z=>FQ.f14 _k12 13 high.eq h.so ie av h.q.hc h.pay.pos h.q.hv.1 h.q.he.1 o4 hg o3 m1 h.bi ay z
       ·rcases step53 k (38) with m0|m0
        ·exact _P fun z=>FQ.f14 _k12 14 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg o0 m1 h.bi m0 z
        ·exact _P fun z=>FQ.f14 _k12 15 o1 high.eq m0 h.so ie h.q.hi h.q.hc h.pay.pos un o0 o3 m1 h.bi ay z
      ·rcases step53 k (38) with m1|m1
       ·exact _P fun z=>FQ.f14 _k12 16 h.so ie yn h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg o0 ut h.bi m1 z
       ·exact _P fun z=>FQ.f14 _k12 17 o1 high.eq m1 ie yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un o0 o3 h.bi o4 z
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with m1|m1
       ·exact False.elim (FQ.f2 _k1 7 m6 m1 ay)
       ·rcases step53 r (52) with m0|m0
        ·exact False.elim (FQ.f9 _k8 2 high.eq h.so ie h.b0 h.q.hv.1 m6 hg o0 o3 m0)
        ·rcases splitGap53 h.q.hp (by decide) (26) with m9|m9
         ·exact _P fun z=>FQ.f14 _k12 18 o1 high.eq m0 h.so h.q.hv.2 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un o3 m9 h.bi ay z
         ·exact _P fun z=>FQ.f14 _k12 19 o1 high.eq h.so ie h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 m9 o3 h.bi ay z
      ·exact _P fun z=>FQ.f14 _k12 20 high.eq h.pay.floor h.so ie h.b0 h.pay.pole.1 h.q.hc h.q.hv.1 un hg o3 k5 h.q.he.2 ay z
    ·rcases h.mains60 high.toHigh53 with ⟨o0,m2⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5⟩|⟨o0,m2,u4,u5,k9⟩|⟨o0,m2,u4,u5,k9⟩
     ·rcases h.cash67 with o4|⟨o4,m6⟩
      ·exact False.elim (FQ.f1 _k0 0 o0 o4)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with m1|m1
       ·rcases step53 k (53) with m0|m0
        ·exact False.elim (FQ.f9 _k8 3 high.eq o1 lm ie h.q.hv.1 o2 o3 m1 m0 ay)
        ·exact _P fun z=>FQ.f14 _k12 21 o1 high.eq lm h.pay.floor m0 ie h.q.hi h.q.hc un h.q.he.1 m6 m1 h.bi ay z
       ·rcases splitGap53 h.q.hp (by decide) (22) with m0|m0
        ·rcases splitGap53 h.modT (by decide) (22) with m9|m9
         ·rcases step53 r (44) with u3|u3
          ·exact False.elim (FQ.f7 _k6 3 lm ie h.q.hv.1 hg m1 o2 ya u3)
          ·exact _P fun z=>FQ.f14 _k12 22 o1 high.eq u3 ie h.q.hc un m1 high.w5 o3 m6 m9 m0 h.bi high.w2 z
         ·rcases step53 p (23) with u3|u3
          ·rcases step53 a (4) with u1|u1
           ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 11 high.eq o1 h.pay.floor h.q.hv.2 ie h.q.hv.1 o2 o3 u1 u3)
           ·rcases step53 p (13) with d10x0|d10x0
            ·rcases step53 T (96) with d11x0|d11x0
             ·exact False.elim (FQ.f11 _k9 12 o1 high.eq h.pay.floor ie h.q.hv.1 un o2 high.w5 o3 m6 d11x0 d10x0)
             ·rcases splitGap53 h.modT (by decide) (24) with d12x0|d12x0
              ·exact False.elim (FQ.f11 _k9 13 o1 high.eq h.pay.floor u1 d11x0 ie h.q.hv.1 high.w5 o3 m6 d12x0 d10x0)
              ·rcases step53 p (10) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k9 14 high.eq o1 h.pay.floor h.q.hv.2 ie h.q.hv.1 o2 high.w5 o3 d13x0)
               ·rcases step53 k (52) with d14x0|d14x0
                ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 15 o1 h.q.hv.2 ie h.q.hv.1 o2 high.w5 o3 d14x0)
                ·rcases step53 w (88) with d15x0|d15x0
                 ·exact _P fun z=>FQ.f14 _k12 23 high.eq h.pay.floor u1 d14x0 h.q.hv.2 ie h.q.hc un hg m1 d12x0 h.bi d10x0 d15x0 z
                 ·exact False.elim (FQ.f6 _k5 12 o1 d15x0 h.q.hv.2 h.q.hv.1 high.w5 m0 h.q.he.2)
            ·rcases step53 T (95) with d11x0|d11x0
             ·rcases splitGap53 h.modT (by decide) (23) with d12x0|d12x0
              ·exact False.elim (FQ.f11 _k9 16 o1 high.eq u1 ie h.q.hv.1 un high.w5 o3 m6 m0 d12x0 u3)
              ·exact False.elim (FQ.f2 _k1 8 un d12x0 d11x0)
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 15 o1 h.q.hv.2 ie h.q.hv.1 o2 high.w5 o3 d12x0)
              ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
               ·rcases splitGap53 h.modT (by decide) (24) with d14x0|d14x0
                ·rcases step53 r (44) with d15x0|d15x0
                 ·exact False.elim (FQ.f6 _k5 13 lm u1 ie h.q.hv.1 hg o2 d15x0)
                 ·rcases step53 p (17) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x10:=0) _k9 17 high.eq o1 h.pay.floor d15x0 d12x0 un high.w5 m6 m0 d14x0 d16x0)
                  ·rcases step53 b (0) with d17x0|d17x0
                   ·exact _P fun z=>FQ.f14 _k13 0 o1 high.eq h.pay.floor d16x0 d15x0 d12x0 d11x0 un high.w5 cm m0 d17x0 d13x0 ay z
                   ·rcases step53 w (88) with d18x0|d18x0
                    ·exact False.elim (FQ.f11 (x10:=0) _k9 18 d17x0 u1 d15x0 d12x0 un m6 m0 d14x0 h.bi d18x0 u3)
                    ·exact False.elim (FQ.f6 _k5 12 o1 d18x0 h.q.hv.2 h.q.hv.1 high.w5 m0 h.q.he.2)
                ·rcases step53 p (15) with d15x0|d15x0
                 ·rcases step53 w (88) with d16x0|d16x0
                  ·exact _P fun z=>FQ.f14 _k13 1 high.eq h.pay.floor d10x0 u1 d12x0 h.q.hc un hg m1 d14x0 m0 h.bi d13x0 d16x0 z
                  ·exact False.elim (FQ.f6 _k5 12 o1 d16x0 h.q.hv.2 h.q.hv.1 high.w5 m0 h.q.he.2)
                 ·rcases step53 r (44) with d16x0|d16x0
                  ·exact False.elim (FQ.f6 _k5 13 lm u1 ie h.q.hv.1 hg o2 d16x0)
                  ·rcases step53 w (88) with d17x0|d17x0
                   ·exact _P fun z=>FQ.f14 _k13 2 h.pay.floor d15x0 u1 d16x0 d12x0 h.q.hc un hg m1 d14x0 m0 h.bi d13x0 d17x0 z
                   ·exact False.elim (FQ.f6 _k5 12 o1 d17x0 h.q.hv.2 h.q.hv.1 high.w5 m0 h.q.he.2)
               ·exact False.elim (FQ.f1 _k0 4 d11x0 d13x4)
          ·rcases step53 r (44) with u1|u1
           ·exact False.elim (FQ.f7 _k6 3 lm ie h.q.hv.1 hg m1 o2 ya u1)
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases splitGap53 h.modT (by decide) (23) with d11x0|d11x0
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 o1 u1 h.q.hv.2 ie h.q.hv.1 high.w5 o3 d12x0)
              ·exact _P fun z=>FQ.f14 _k13 3 o1 high.eq u1 d12x0 h.q.hc un m1 high.w5 o3 m6 d11x0 m0 h.bi d10x0 z
             ·rcases step53 k (52) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 19 o1 u1 h.q.hv.2 ie h.q.hv.1 high.w5 o3 d12x0)
              ·exact _P fun z=>FQ.f14 _k13 4 o1 high.eq u3 u1 d12x0 h.q.hv.2 h.q.hc un d11x0 high.w5 m0 h.bi d10x0 ay z
            ·exact False.elim (FQ.f2 _k1 9 un m9 d10x4)
        ·rcases step53 p (47) with m9|m9
         ·rcases step53 a (6) with u3|u3
          ·exact _P fun z=>FQ.f14 _k13 5 o1 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un m0 o3 m6 h.bi m9 ay u3 z
          ·rcases step53 T (83) with u1|u1
           ·exact False.elim (FQ.f11 _k9 20 o1 high.eq h.pay.floor u3 ie h.q.hv.1 un high.w5 o3 m6 u1 m9)
           ·rcases step53 p (45) with d10x0|d10x0
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 o1 h.q.hv.2 ie h.q.hv.1 m0 high.w5 o3 d11x0)
             ·exact _P fun z=>FQ.f14 _k13 6 o1 high.eq h.pay.floor d11x0 ie h.q.hc h.q.hv.1 un high.w5 o3 m6 h.bi d10x0 ay z
            ·rcases step53 k (53) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 o1 h.q.hv.2 ie h.q.hv.1 m0 high.w5 o3 d11x0)
             ·exact _P fun z=>FQ.f14 _k13 7 o1 high.eq h.pay.floor d11x0 u1 ie h.q.hc h.q.hv.1 un high.w5 m6 h.bi m9 ay z
         ·rcases step53 k (53) with u3|u3
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k9 21 o1 h.q.hv.2 ie h.q.hv.1 m0 high.w5 o3 u3)
          ·exact _P fun z=>FQ.f14 _k13 8 o1 high.eq h.pay.floor u3 ie h.q.hi h.q.hc un h.q.he.1 m0 high.w5 m6 h.bi ay z
     ·exact _P fun z=>FQ.f14 _k13 9 o1 high.eq ie m2 h.q.hi h.pay.pole.1 h.q.hc un o2 o3 u4 u5 h.bi ay z
     ·rcases h.vCases with o4|⟨o4,m6,k5,k7,p2,p0⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨m1,k6⟩|m1|⟨m1,k6,p1,k4⟩|⟨m1,k6,p1,k4⟩
       ·exact False.elim (FQ.f1 _k0 0 m1 o0)
       ·exact False.elim (FQ.f7 _k6 4 high.eq o1 h.q.hi m2 o2 u4 o4 m1)
       ·exact _P fun z=>FQ.f14 _k13 10 o1 high.eq h.q.hi h.pay.pole.1 h.q.hc un m2 o2 o3 p1 k4 h.bi o4 ay z
       ·rcases step53 b (0) with m0|m0
        ·rcases step53 a (18) with m9|m9
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with u3|u3
          ·rcases splitGap53 h.q.hp (by decide) (25) with u1|u1
           ·rcases step53 a (14) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (24) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact _P fun z=>FQ.f14 _k13 11 o1 high.eq h.pay.pole.1 h.q.hc un m2 high.w5 o3 k4 d14x0 m0 o4 d13x0 ay z
                ·exact False.elim (FQ.f3 _k2 2 d14x0 m2 o4 h.q.he.2)
               ·exact _P fun z=>FQ.f14 _k13 12 o1 high.eq d13x0 h.q.hi h.pay.pole.1 h.q.hc un m2 high.w5 k4 d12x0 m0 o4 ay z
              ·exact _P fun z=>FQ.f14 _k13 13 o1 high.eq h.q.hi h.pay.pole.1 h.q.hc un m2 d12x0 o3 k4 d11x0 m0 o4 ay z
             ·rcases step53 r (50) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 22 high.eq m2 hg d11x0 high.w5 ya o4 d12x0 h.q.he.2)
              ·exact _P fun z=>FQ.f14 _k13 14 o1 high.eq d12x0 h.q.hi h.pay.pole.1 h.q.hc un d11x0 o3 k4 u1 m0 o4 d10x0 z
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k9 23 high.eq o1 d10x0 m2 high.w5 o3 o4 d11x0 h.q.he.2)
             ·rcases step53 i (0) with d12x0|d12x0
              ·rcases step53 p (74) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 0 high.eq o1 d11x0 high.w5 k4 u1 d12x0 o4 h.q.he.2 d13x0)
               ·exact _P fun z=>FQ.f14 _k13 15 high.eq d10x0 d11x0 d13x0 h.pay.pole.1 h.q.hc un hg high.w5 u1 d12x0 m0 o4 ay z
              ·exact False.elim (FQ.f3 _k2 2 d12x0 m2 o4 h.q.he.2)
           ·exact _P fun z=>FQ.f14 _k13 16 o1 high.eq h.q.hi h.pay.pole.1 h.q.hc un m2 u1 o3 k4 u3 m0 o4 ay z
          ·rcases step53 w (93) with u1|u1
           ·exact _P fun z=>FQ.f14 _k13 17 high.eq h.q.hi h.pay.pole.1 h.q.hc un m2 hg u3 o3 k4 ya m0 o4 u1 z
           ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 1 high.eq o1 u1 m2 high.w5 o4 h.q.he.2 m9)
         ·rcases step53 p (52) with u3|u3
          ·rcases step53 e (0) with u1|u1
           ·exact False.elim (FQ.f3 _k2 3 h.q.hi m2 o4 u1)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 2 high.eq o1 h.pay.floor u1 m9 high.w5 o3 d10x0 u3)
            ·exact False.elim (FQ.f3 _k2 2 d10x0 m2 o4 h.q.he.2)
          ·rcases step53 e (0) with u1|u1
           ·exact False.elim (FQ.f3 _k2 3 h.q.hi m2 o4 u1)
           ·rcases step53 i (0) with d10x0|d10x0
            ·rcases step53 p (54) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) _k10 3 high.eq o1 h.pay.floor u1 m9 high.w5 o3 d10x0 d11x0)
             ·rcases step53 k (55) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) _k10 4 high.eq o1 u1 m9 high.w5 o3 d10x0 d12x0)
              ·exact _P fun z=>FQ.f14 _k13 18 o1 high.eq h.pay.floor u1 m9 d12x0 h.pay.pole.1 h.q.hc un high.w5 d10x0 m0 o4 ay z
            ·exact False.elim (FQ.f3 _k2 2 d10x0 m2 o4 h.q.he.2)
        ·exact False.elim (FQ.f4 _k3 1 m0 m2 h.bi o4 h.q.he.2)
      ·exact False.elim (FQ.f7 _k6 5 o4 high.eq m6 o1 h.q.hi o2 u4 high.w2)
     ·exact _P fun z=>FQ.f14 _k13 19 o1 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 o3 u5 h.bi ay z
     ·exact _P fun z=>FQ.f14 _k13 19 o1 high.eq lm ie h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 high.w5 o3 u5 h.bi ay z
   ·exact _P fun z=>FQ.f14 _k13 20 o7 o1 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 h.bi high.w2 z
   ·exact _P fun z=>FQ.f14 _k13 21 o1 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 o7 h.bi high.w2 z
   ·exact _P fun z=>FQ.f14 _k13 22 high.eq lm h.so ie yn h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 o7 cm h.bi high.w2 z
theorem cashP32x68p95578096ce:Rules53 .p 32 ⟨1911556461,1807671952,-1698183330,461997758,940991410,1402973168,-414035670,0,156487125,5000,25524905,37608918,-450570322,100,29357377,25780519,42634210⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨o6,o5,m7,k1⟩|⟨o6,o5,m7,k1,p3⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f15 _k19 7 ezr erz kwz h.q.hi h.pay.pole.1 h.cz o5 m7 k1 h.q.he.1 h.q.hc h.pay.pos ur h.bi uk z
  ·exact _P fun z=>FQ.f15 _k19 8 ezr erz kwz h.q.hi h.pay.pole.1 o5 m7 h.q.he.1 h.q.hc h.pay.pos k1 p3 ur h.bi uk z
  ·rcases h.noGPay with o2|⟨o2,m3⟩|o2
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f16 _k32 5 o6 o2 ezr erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 o9 h.bi z
    ·exact _P fun z=>FQ.f16 _k32 6 o6 o2 h.so h.q.hv.2 h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 ut o1 h.limit o7 z
    ·exact _P fun z=>FQ.f16 _k32 7 o6 o2 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f16 _k32 8 o6 o2 erz h.q.hL o3 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k32 9 o6 o2 erz h.q.hL o9 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k32 10 o6 o2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k32 11 o6 o2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k32 12 o6 o2 erz h.q.hL o3 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f16 _k32 13 o6 o2 m5 erz h.q.hL h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k32 14 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 9 o6 o2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 15 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k32 11 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 12 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      exact False.elim (FQ.f7 _k6 6 o6 o3 o2 h.q.hv.2 m5 h.q.he.1 vr vw)
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k32 14 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 9 o6 o2 erz h.q.hL m2 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 16 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k32 11 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 12 o6 o2 erz h.q.hL o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      exact False.elim (FQ.f7 _k6 6 o6 o3 o2 h.q.hv.2 m5 h.q.he.1 vr vw)
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f16 _k32 17 o6 h.pay.floor av erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ur o7 h.bi z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f16 _k32 18 o6 ezr h.q.hv.2 av erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.q.hX o5 o9 o2 az h.bi z
    ·exact _P fun z=>FQ.f16 _k32 19 o6 ezr h.q.hv.2 uv h.q.hL h.pay.pole.1 h.cz un h.q.he.1 h.q.hc h.q.hX o5 o2 h.bi h.limit o7 z
    ·exact _P fun z=>FQ.f16 _k32 20 o6 erz h.q.hL h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f16 _k32 21 o6 erz h.q.hL o3 h.q.hi h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
     ·exact _P fun z=>FQ.f16 _k32 22 o6 erz h.q.hL o9 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k32 23 o6 erz h.q.hL o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
     ·exact _P fun z=>FQ.f16 _k33 0 o6 erz h.q.hL o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f16 _k33 1 o6 erz h.q.hL o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
    ·exact _P fun z=>FQ.f16 _k33 2 o6 m5 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k33 3 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 22 o6 erz h.q.hL m2 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k33 4 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k33 0 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k33 1 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      exact _P fun z=>FQ.f16 _k33 5 o6 o9 o3 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr h.q.hX o5 o8 h.bi u7 vw z
    ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f16 _k33 3 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k32 22 o6 erz h.q.hL m2 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k33 6 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f16 _k33 0 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f16 _k33 1 o6 erz h.q.hL o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o3
      exact _P fun z=>FQ.f16 _k33 7 o6 o9 o3 h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc vr h.q.hX o5 o8 h.bi u7 vw z
  ·exact _P fun z=>FQ.f16 _k33 8 o6 h.pay.floor ezr av erz h.q.hL h.pay.pole.1 h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos o5 h.q.hX m7 h.bi z
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact _P fun z=>FQ.f16 _k33 9 o1 h.q.hv.2 erz h.q.hL h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 o6 ut az h.bi o2 z
    ·exact False.elim (FQ.f1 _k0 0 o1 o2)
    ·exact _P fun z=>FQ.f16 _k33 10 h.q.hv.2 erz h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 ut o1 h.bi o2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f16 _k33 11 h.pay.floor ezr erz h.q.hL h.q.hi h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o6 o7 h.bi z
  ·exact _P fun z=>FQ.f15 _k19 9 o6 uv h.q.hL o5 kwz h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos m7 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k19 10 o6 uv h.q.hL kwz h.q.hi h.q.he.1 h.q.hc h.pay.pos o5 h.q.hX m7 kz ut h.bi uk z
  ·exact _P fun z=>FQ.f15 _k19 11 o5 uv h.q.hL kwz h.q.hi h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX kz ut o6 h.bi uk z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k33 12 o5 h.so ie h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.pay.pos hg h.q.hX ut o2 cm uk um z
   ·exact _P fun z=>FQ.f17 _k40 22 o5 o2 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX o6 cm z
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k33 13 h.so ie h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.pay.pos hg h.q.hX m7 ut o5 o2 cm um z
   ·exact _P fun z=>FQ.f17 _k40 23 o2 h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos hg h.q.hX m7 o5 cm z
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f16 _k33 14 o6 h.so ie h.q.hi h.b0 h.cz o5 h.q.he.1 h.pay.pos hg h.q.hX m7 ut o2 cm um z
   ·exact _P fun z=>FQ.f17 _k41 0 o6 o2 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz o5 h.q.ha h.q.he.1 h.pay.pos hg h.q.hX m7 cm hw z
  ·exact _P fun z=>FQ.f17 _k41 1 h.pay.floor ie av uv h.q.hL h.q.hi h.cz hg h.q.hX o5 ut o6 cm h.bi gr um hw z
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n3:=h.q.he.1;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q6:=h.b0;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 17 Q7 av hX n9 Q6 p9 Q4 hL h.q.ha n5 n3 n7 n2 hg wax1 hs o2 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 2 Q7 ie hX n9 Q6 Q4 hL n3 n7 n2 hg wax1 ut hs o2 wax0 um z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 18 Q7 av n9 Q6 p9 Q4 wax2 h.q.ha n5 n3 n7 n2 hg wax3 wax1 hs o2 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 3 Q7 ie n9 Q6 Q4 wax2 n3 n7 n2 hg wax3 wax1 ut hs o2 wax0 um z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f18 _k43 19 Q7 av n9 Q6 p9 Q4 h.q.ha n5 n3 n7 n2 hg wax2 wax1 hs o2 wax3 wax0 z
    ·exact _P fun z=>FQ.f17 _k41 4 Q7 ie n9 Q6 Q4 n3 n7 n2 hg wax2 wax1 ut hs wax3 o2 wax0 um z
   ·exact _P fun z=>FQ.f16 _k33 15 g0x0 Q7 ie ue n9 Q6 p9 Q4 un n3 n7 n2 wax1 hs wax0 wax2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f18 _k43 20 y Q7 av hX n9 Q6 p9 Q4 h.q.ha n5 n3 n2 g0x0 hs o2 cm lmu xmu z
   ·exact _P fun z=>FQ.f17 _k41 5 y ie n9 p9 Q4 h.q.hr n3 n2 g0x0 ur hs o2 cm lmu xmu h.bi uk z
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
   ·exact False.elim (FQ.f8 _k7 12 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 _k7 13 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact _P fun z=>FQ.f17 _k41 6 wax0 high.eq h.so ie av hw h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 z
   ·rcases splitGap53 h.q.hp (by decide) (14) with o2|o2
    ·exact _P fun z=>FQ.f17 _k41 7 wax0 high.eq h.so ie av h.q.hL h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 o2 z
    ·exact _P fun z=>FQ.f17 _k41 8 wax0 g0x0 high.eq h.so ie av h.q.hL h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX wax1 o2 ut z
   ·rcases step53 r (25) with o2|o2
    ·exact _P fun z=>FQ.f17 _k41 9 wax0 high.eq h.so ie av wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.ha h.q.hv.1 h.q.hc h.pay.pos hg wax3 o2 z
    ·rcases h.uCases with o1|⟨o1,o7,m5,o8,k2⟩
     ·rcases step53 a (0) with o3|o3
      ·exact _P fun z=>FQ.f17 _k41 10 wax0 g0x0 high.eq o2 av wax2 h.q.hi h.pay.pole.1 h.cz wax1 un h.q.he.1 h.q.hc h.pay.pos wax3 h.bi o3 z
      ·rcases step53 k (19) with o0|o0
       ·exact _P fun z=>FQ.f16 _k33 16 wax0 g0x0 o2 h.so ie wax2 h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax3 o0 o1 z
       ·exact _P fun z=>FQ.f17 _k41 11 wax0 high.eq o3 o0 h.so ie wax2 h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax3 h.bi o1 z
     ·exact _P fun z=>FQ.f17 _k41 12 wax0 high.eq h.so wax2 h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos o7 m5 hg wax3 um z
   ·rcases step53 r (22) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (10) with o1|o1
     ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o1 o2)
    ·rcases h.uCases with o1|⟨o1,o7,m5,o8,k2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with o3|o3
      ·exact _P fun z=>FQ.f17 _k41 13 wax0 high.eq o2 h.so la h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 o3 o1 z
      ·rcases step53 w (42) with o0|o0
       ·exact _P fun z=>FQ.f16 _k33 17 wax0 g0x0 ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 o3 h.bi o1 o0 z
       ·rcases step53 k (21) with o4|o4
        ·exact _P fun z=>FQ.f16 _k33 18 wax0 g0x0 h.so ie h.q.hL h.b0 h.pay.pole.1 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos wax2 o3 o4 o1 z
        ·exact _P fun z=>FQ.f16 _k33 19 wax0 g0x0 o4 o0 h.so ie h.q.hL h.q.hi h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 h.bi o1 z
     ·rcases step53 k (21) with o3|o3
      ·rcases step53 e (0) with o0|o0
       ·exact False.elim (FQ.f9 _k8 6 wax0 high.eq h.so ie h.b0 h.q.hv.1 m5 hg o3 o0)
       ·exact _P fun z=>FQ.f17 _k41 14 wax0 high.eq o0 h.so h.q.hL h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos o7 m5 hg wax2 o3 um z
      ·rcases h.fix with o0|⟨o0,m2,u4⟩
       ·exact False.elim (FQ.f1 _k0 0 o7 o0)
       ·rcases h.cash67 with o4|⟨o4,m6⟩
        ·exact False.elim (FQ.f1 _k0 0 o7 o4)
        ·rcases step53 r (24) with m1|m1
         ·exact False.elim (FQ.f5 _k4 3 wax0 high.eq o3 m5 hg m1)
         ·exact _P fun z=>FQ.f17 _k41 15 wax0 g0x0 high.eq o3 m1 h.q.hL h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.pay.pos wax2 m6 h.bi m2 um z
   ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
    ·rcases h.cash67 with o1|⟨o1,o7⟩
     ·exact False.elim (FQ.f1 _k0 0 o2 o1)
     ·exact _P fun z=>FQ.f17 _k41 16 wax0 g0x0 high.eq lm h.pay.floor ie av h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 o7 h.bi high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 17 wax0 g0x0 high.eq m3 h.q.hi h.cz wax1 h.q.hv.1 h.q.he.1 h.q.hc h.q.hX wax2 ut m4 h.bi o2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 18 wax0 g0x0 lm ie h.q.hi h.cz wax1 h.q.hc m3 h.q.hX wax2 ut high.w5 m4 h.bi o2 high.w2 z
    ·exact _P fun z=>FQ.f17 _k41 19 wax0 g0x0 high.eq lm ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k41 19 wax0 g0x0 high.eq lm ie h.q.hi h.cz wax1 h.q.he.1 h.q.hc h.q.hX wax2 ut m3 m4 h.bi o2 z
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·rcases splitGap53 h.q.hp (by decide) (10) with o3|o3
       ·exact _P fun z=>FQ.f17 _k41 20 g0x0 lm h.pay.floor av h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX wax1 wax0 o7 o3 h.bi h.q.he.2 high.w2 z
       ·rcases h.uCases with o0|⟨o0,m2,u4,u5,k9⟩
        ·rcases splitGap53 h.modT (by decide) (26) with o4|o4
         ·rcases step53 k (34) with m1|m1
          ·exact _P fun z=>FQ.f17 _k41 21 g0x0 high.eq ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 o3 high.w5 wax0 o7 o4 h.bi m1 o0 z
          ·exact _P fun z=>FQ.f17 _k41 22 eq7 g0x0 high.eq m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 o3 o7 o4 h.bi o0 z
         ·rcases step53 k (34) with m1|m1
          ·exact _P fun z=>FQ.f17 _k41 23 g0x0 high.eq h.pay.floor ie h.q.hL h.cz h.q.hv.1 h.q.hc h.q.hX wax1 o3 high.w5 wax0 o7 h.bi m1 o0 z
          ·rcases step53 T (110) with m0|m0
           ·rcases splitGap53 h.modT (by decide) (27) with m9|m9
            ·exact _P fun z=>FQ.f17 _k42 0 eq7 g0x0 high.eq m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 o3 o7 m9 h.bi o0 z
            ·exact False.elim (FQ.f2 _k1 10 un m9 m0)
           ·rcases splitGap53 h.modT (by decide) (27) with m9|m9
            ·exact False.elim (FQ.f2 _k1 11 m0 m9 o0)
            ·exact _P fun z=>FQ.f17 _k42 1 eq7 g0x0 high.eq h.pay.floor m1 ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 o3 m9 h.bi o0 z
        ·rcases splitGap53 h.q.hp (by decide) (11) with o4|o4
         ·exact _P fun z=>FQ.f17 _k42 2 g0x0 high.eq lm h.pay.floor ie uv h.q.hL h.cz h.q.hc o0 u4 h.q.hX wax1 wax0 o7 o4 h.bi z
         ·rcases splitGap53 h.modT (by decide) (26) with m1|m1
          ·exact _P fun z=>FQ.f17 _k42 3 g0x0 high.eq uv h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc o0 h.q.hX wax1 o4 high.w5 wax0 o7 m1 h.bi z
          ·exact _P fun z=>FQ.f17 _k42 4 g0x0 high.eq h.pay.floor ie uv h.q.hL h.cz h.q.he.1 h.q.hc o0 h.q.hX wax1 o4 m1 high.w5 wax0 h.bi z
     ·rcases splitGap53 h.q.hp (by decide) (10) with o1|o1
      ·exact _P fun z=>FQ.f17 _k42 5 g0x0 high.eq ie h.q.hL h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX wax1 ut wax0 m4 o1 h.bi o2 high.w2 z
      ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
       ·rcases step53 p (239) with o0|o0
        ·exact _P fun z=>FQ.f17 _k42 6 g0x0 high.eq ie h.q.hL m3 h.cz h.q.hc h.q.hX wax1 o1 ut wax0 m4 h.bi o2 o3 o0 z
        ·exact _P fun z=>FQ.f17 _k42 7 g0x0 high.eq o0 h.q.hL m3 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 o1 ut wax0 h.bi o2 o3 z
       ·exact _P fun z=>FQ.f17 _k42 8 g0x0 o9 o3 high.eq ie h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX wax1 o1 wax0 m4 h.bi u7 z
     ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
      ·exact _P fun z=>FQ.f17 _k42 9 g0x0 high.eq lm h.q.hL h.q.hi h.cz h.q.ha h.q.hc m3 h.q.hX wax1 ut wax0 m4 h.bi o2 o1 z
      ·exact False.elim (FQ.f6 _k5 2 o1 o7 h.q.hi m8 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f17 _k42 10 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 ut wax0 m3 m4 h.bi o2 z
     ·exact _P fun z=>FQ.f17 _k42 10 g0x0 high.eq lm ie h.q.hL h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX wax1 ut wax0 m3 m4 h.bi o2 z
    ·exact _P fun z=>FQ.f17 _k42 11 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hc h.q.hX wax1 ge8 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k42 12 g0x0 high.eq g0x1 lm h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o2|⟨o2,m3,m8⟩|o2
   ·exact _P fun z=>FQ.f17 _k42 13 g0x0 high.eq h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 o2 z
   ·exact _P fun z=>FQ.f17 _k42 14 g0x0 high.eq lm h.so av m8 h.q.hi h.b0 h.pay.pole.1 h.cz m3 h.q.ha h.q.he.1 h.pay.pos y g0x1 high.w2 z
   ·exact _P fun z=>FQ.f17 _k42 15 g0x0 high.eq lm h.pay.floor ie av h.q.hL h.q.hi h.pay.pole.1 h.cz h.q.he.1 h.q.hX y o2 g0x1 h.bi high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f17 _k42 16 high.eq lm h.so av h.q.hL h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.he.1 h.pay.pos h.q.hX y g0x1 cm high.w2 z
theorem cashG32x68pf2cd2723a3:MixRules62 .skip 32 ⟨1897938076,1812213825,-1702480109,397649944,1008875006,-1406508949,-459617478,0,143788392,1272423880,25589192,36738154,-378631432,100,0,37028755,29727907⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o6,o5,m7,k1⟩|⟨o6,o5⟩|⟨o6,o5⟩|⟨o6,o5⟩|⟨o6,o5⟩
  ·exact _P fun z=>FQ.f14 _k13 23 o6 erz ue kwz h.q.hi h.pay.pole.1 h.cz m7 k1 h.q.hv.1 h.q.hc h.pay.pos h.bi uk z
  ·rcases h.noGPay with o2|⟨o2,m3⟩|o2
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f15 _k19 12 o6 o2 ezr av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 o9 h.bi z
    ·exact _P fun z=>FQ.f15 _k19 13 o6 o2 ez h.so h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 ut o1 h.limit o7 z
    ·exact _P fun z=>FQ.f15 _k19 14 o6 o2 erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 h.limit z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k19 15 o6 o2 erz o0 h.cz h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 16 o6 o2 erz m2 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit o3 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 17 o6 o2 erz o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o1 o3 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 18 o6 o2 erz o0 h.cz h.q.hr h.q.hc h.q.hX o5 ut h.bi o1 h.limit o3 hz.hw z
      ·exact _P fun z=>FQ.f15 _k19 19 o6 o2 erz o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k19 20 o6 o2 ez h.q.hv.2 m5 erz h.cz h.q.hc h.q.hX o5 ut o8 h.bi o1 o3 z
    ·exact _P fun z=>FQ.f15 _k19 21 o6 o2 ezr m5 erz h.cz h.q.hv.1 h.q.hr h.q.hc h.q.hX o5 ut o8 h.bi o1 z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k19 22 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k19 23 o6 o2 erz m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k20 0 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k20 1 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k19 19 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
       exact False.elim (FQ.f7 _k6 6 o6 o0 o2 h.q.hv.2 m5 h.q.he.1 vr vw)
     ·exact _P fun z=>FQ.f15 _k20 2 o6 o2 ez h.q.hv.2 m5 erz h.cz h.q.hc h.q.hX o5 ut o8 h.bi o1 o3 z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.vCases with o0|⟨o0,m2,u4,u5,k9,k8⟩
      ·rcases h.zero67 with o4|o4|o4|⟨o4,m6⟩|o4|o4|o4
       ·exact False.elim (FQ.f1 _k0 0 o4 o1)
       ·exact False.elim (FQ.f3 _k2 0 o7 o4)
       ·exact _P fun z=>FQ.f15 _k19 22 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k19 23 o6 o2 erz m6 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k20 3 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
       ·exact _P fun z=>FQ.f15 _k20 1 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
       ·exact _P fun z=>FQ.f15 _k19 19 o6 o2 erz o4 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv o0
       exact False.elim (FQ.f7 _k6 6 o6 o0 o2 h.q.hv.2 m5 h.q.he.1 vr vw)
     ·exact _P fun z=>FQ.f15 _k20 4 o6 o2 ez m5 erz h.cz h.q.hv.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 o3 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f15 _k20 5 o6 h.pay.floor ezr av erz h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 o7 h.bi z
   ·rcases h.zeros60 with ⟨o1,o7⟩|⟨o1,o7⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩|⟨o1,o7,m5,o8⟩
    ·rcases h.cash67 with o3|⟨o3,o9⟩
     ·exact False.elim (FQ.f1 _k0 0 o1 o3)
     ·exact _P fun z=>FQ.f15 _k20 6 o6 ezr av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ur o9 o2 h.bi z
    ·exact _P fun z=>FQ.f15 _k20 7 o6 ezr ez uv h.q.hi h.pay.pole.1 h.cz un h.q.hc h.q.hX o5 o2 h.bi h.limit o7 z
    ·exact _P fun z=>FQ.f15 _k20 8 o6 erz h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 h.limit z
    ·rcases h.zero66 with o3|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k20 9 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k20 10 o6 erz m2 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k20 11 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f15 _k20 12 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
      ·exact _P fun z=>FQ.f15 _k20 13 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·rcases h.zero67 with o0|o0|o0|⟨o0,m2⟩|o0|o0|o0
      ·exact False.elim (FQ.f1 _k0 0 o0 o1)
      ·exact False.elim (FQ.f3 _k2 0 o7 o0)
      ·exact _P fun z=>FQ.f15 _k20 14 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 o3 z
      ·exact _P fun z=>FQ.f15 _k20 15 o6 erz m2 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 o3 z
      ·exact _P fun z=>FQ.f15 _k20 16 o6 erz ue o0 h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
      ·exact _P fun z=>FQ.f15 _k20 17 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 o3 z
      ·exact _P fun z=>FQ.f15 _k20 18 o6 erz o0 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 o3 z
    ·exact _P fun z=>FQ.f15 _k20 19 o6 m5 erz ue h.cz h.q.ha h.q.hv.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 re z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f15 _k20 9 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 10 o6 erz o9 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 20 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k20 12 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 13 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
    ·rcases h.zero67 with o3|o3|o3|⟨o3,o9⟩|o3|o3|o3
     ·exact False.elim (FQ.f1 _k0 0 o3 o1)
     ·exact False.elim (FQ.f3 _k2 0 o7 o3)
     ·exact _P fun z=>FQ.f15 _k20 9 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 10 o6 erz o9 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 21 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o8 h.bi o1 z
     ·exact _P fun z=>FQ.f15 _k20 12 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
     ·exact _P fun z=>FQ.f15 _k20 13 o6 erz o3 h.q.hi h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut h.bi o1 h.limit z
  ·rcases h.fix with o2|⟨o2,m3,m8⟩
   ·rcases h.noGPay with o1|⟨o1,o7⟩|o1
    ·exact _P fun z=>FQ.f15 _k20 22 o6 o1 h.q.hv.2 erz h.cz h.q.hv.1 h.q.he.1 h.q.hc h.pay.pos h.q.hX o5 ut az h.bi o2 z
    ·exact False.elim (FQ.f1 _k0 0 o1 o2)
    ·exact _P fun z=>FQ.f15 _k20 23 o6 h.q.hv.2 erz h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ut o1 h.bi o2 z
   ·rcases h.cash67 with o1|⟨o1,o7⟩
    ·exact False.elim (FQ.f1 _k0 0 o2 o1)
    ·exact _P fun z=>FQ.f15 _k21 0 o6 h.pay.floor ezr erz h.cz h.q.ha h.q.hv.1 h.q.hr h.q.he.1 h.q.hc h.q.hX o5 ur o7 h.bi z
  ·exact _P fun z=>FQ.f15 _k21 1 h.pay.floor ezr ez av erz h.cz h.q.hv.1 h.q.hr h.q.he.1 h.q.hc o5 h.q.hX o6 rb h.bi z
  ·exact _P fun z=>FQ.f14 _k14 0 ez kwz h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos h.q.hX kz o5 o6 h.bi uk h.q.he.2 z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o6,o5⟩|⟨o6,o5⟩|⟨o6,o5,m7⟩|⟨o6,o5,m7⟩|⟨o6,o5⟩
  ·rcases hf with o2|o2
   ·exact _P fun z=>FQ.f15 _k21 2 o5 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos hg h.q.hX o2 cm uk h.q.he.2 z
   ·exact _P fun z=>FQ.f16 _k33 20 o5 o2 h.so av h.q.hi h.b0 h.pay.pole.1 h.cz h.q.ha h.q.hv.1 h.pay.pos hg h.q.hX o6 cm h.q.he.2 z
  ·rcases h.far1 hg more o6 with o2|o2
   ·exact _P fun z=>FQ.f15 _k21 3 o6 her h.so ie uv h.q.hi h.b0 h.cz o2 h.pay.pos hg o5 ut cm gr z
   ·exact _P fun z=>FQ.f15 _k21 4 o6 h.so h.q.hv.2 uv h.q.hi h.b0 h.pay.pole.1 h.cz h.pay.pos o5 h.q.hX o2 cm gr h.q.he.2 z
  ·exact _P fun z=>FQ.f15 _k21 5 her ie uv h.q.hi h.b0 h.cz h.pay.pos hg h.q.hX o6 ut m7 cm gr ef z
  ·exact _P fun z=>FQ.f16 _k33 21 h.pay.floor her h.q.hv.2 ie av uv h.q.hi h.pay.pole.1 h.cz h.q.hX m7 o6 cm h.bi gr hw z
  ·exact _P fun z=>FQ.f16 _k33 22 h.pay.floor her h.q.hv.2 ie av uv h.q.hi h.pay.pole.1 h.cz o5 h.q.hX o6 cm h.bi gr hw z
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have p9:=h.pay.pole.1;have n2:=h.pay.pos;have n4:=h.q.he.2;have n5:=h.q.hv.1;have n7:=h.q.hc;have n9:=h.q.hi;have Q4:=h.cz;have Q6:=h.b0;have Q7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k42 17 Q7 av hX n9 Q6 p9 Q4 h.q.ha n5 n7 n2 hg wax1 hs o2 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k33 23 Q7 h.q.hv.2 uv hX n9 Q6 p9 Q4 n7 n2 hg wax1 hs o2 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k42 18 Q7 av n9 Q6 p9 Q4 wax2 h.q.ha n5 n7 n2 hg wax3 hs o2 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k34 0 Q7 h.q.hv.2 uv n9 Q6 p9 Q4 wax2 n7 n2 hg wax3 hs o2 wax0 n4 z
   ·rcases nu with o2|o2
    ·exact _P fun z=>FQ.f17 _k42 19 Q7 av n9 Q6 p9 Q4 h.q.ha n5 n7 n2 hg wax2 hs o2 wax3 wax0 n4 z
    ·exact _P fun z=>FQ.f16 _k34 1 Q7 h.q.hv.2 uv n9 Q6 p9 Q4 n7 n2 hg wax2 hs wax3 o2 wax0 n4 z
   ·exact _P fun z=>FQ.f15 _k21 6 g0x0 ue n9 p9 Q4 n7 n2 rv ur wax1 hs wax2 h.q.hs h.bi uk z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with o2|o2
   ·exact _P fun z=>FQ.f17 _k42 20 y Q7 av hX n9 Q6 p9 Q4 h.q.ha n5 n2 g0x0 hs o2 cm xmu n4 z
   ·exact _P fun z=>FQ.f16 _k34 2 y Q7 uv ue n9 Q6 Q4 n2 g0x0 rv ur ut hs o2 cm xmu z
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
   ·exact _P fun z=>FQ.f16 _k34 3 wax0 high.eq h.so ie av hw la h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax2 z
   ·rcases splitGap53 h.q.hp (by decide) (14) with o2|o2
    ·rcases step53 r (28) with o1|o1
     ·exact False.elim (FQ.f8 _k7 14 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1)
     ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
      ·exact _P fun z=>FQ.f16 _k34 4 wax0 high.eq o1 la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg h.q.hX wax1 o2 o3 z
      ·exact False.elim (FQ.f9 _k8 7 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 u2 hg o2 h.q.he.2)
    ·exact _P fun z=>FQ.f16 _k34 5 wax0 g0x0 high.eq h.so ie av h.q.hi h.b0 h.cz h.q.he.1 h.q.hc h.pay.pos h.q.hX wax1 o2 ut z
   ·rcases step53 r (25) with o2|o2
    ·exact _P fun z=>FQ.f16 _k34 6 wax0 high.eq h.so av la wax2 h.b0 h.pay.pole.1 h.cz h.q.hv.1 un h.q.hc h.pay.pos hg wax3 o2 z
    ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
     ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
      ·rcases splitGap53 h.q.hp (by decide) (12) with o0|o0
       ·exact False.elim (FQ.f2 _k1 12 o2 o0 h.q.he.2)
       ·rcases step53 a (0) with o4|o4
        ·exact _P fun z=>FQ.f16 _k34 7 wax0 g0x0 high.eq o2 wax2 h.q.hi h.pay.pole.1 h.cz h.q.hc h.pay.pos wax3 o0 h.bi o4 o1 o3 z
        ·exact _P fun z=>FQ.f16 _k34 8 wax0 high.eq o4 h.so wax2 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.hc h.pay.pos hg wax3 o0 o3 z
      ·exact _P fun z=>FQ.f16 _k34 9 wax0 high.eq h.so wax2 h.q.hi h.b0 h.cz h.q.hv.1 h.q.hc h.pay.pos o9 u2 hg wax3 um h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k34 10 wax0 o7 o1 high.eq h.so wax2 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hc h.pay.pos hg wax3 k3 h.q.he.2 z
   ·rcases step53 r (22) with o2|o2
    ·rcases splitGap53 h.q.hp (by decide) (10) with o1|o1
     ·exact False.elim (FQ.f9 _k8 4 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg o1 h.q.he.2)
     ·exact False.elim (FQ.f9 _k8 5 wax0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg o1 o2)
    ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
     ·rcases h.uCases with o3|⟨o3,o9,u2,u0,u8⟩
      ·exact _P fun z=>FQ.f15 _k21 7 wax0 g0x0 o2 h.so h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos wax2 o1 o3 h.q.he.2 z
      ·exact _P fun z=>FQ.f16 _k34 11 wax0 high.eq h.so h.q.hi h.b0 h.cz wax1 h.q.hv.1 h.q.hc h.pay.pos o9 u2 hg wax2 um h.q.he.2 z
     ·exact _P fun z=>FQ.f16 _k34 12 wax0 o7 o1 high.eq h.so h.q.hi h.b0 h.pay.pole.1 h.cz wax1 h.q.hc h.pay.pos hg wax2 k3 h.q.he.2 z
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·rcases h.vCases with o3|⟨o3,o9,u2,u0,u8,u7⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with o0|o0
        ·rcases splitGap53 h.modT (by decide) (30) with o4|o4
         ·exact _P fun z=>FQ.f16 _k34 13 lm av h.cz h.q.ha h.q.hv.1 h.q.hc hg h.q.hX y7 wax0 o7 o4 o0 h.bi h.q.he.2 high.w2 z
         ·exact _P fun z=>FQ.f16 _k34 14 g0x0 high.eq lm h.pay.floor h.q.hv.2 ie av h.cz h.q.hc h.q.hX y7 o4 wax0 h.bi o3 high.w2 z
        ·rcases h.uCases with o4|⟨o4,m6,k5,k7,p2⟩
         ·rcases splitGap53 h.modT (by decide) (26) with m1|m1
          ·rcases step53 k (34) with m0|m0
           ·exact _P fun z=>FQ.f16 _k34 15 g0x0 high.eq ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 o0 high.w5 wax0 o7 m1 h.bi m0 o4 z
           ·exact _P fun z=>FQ.f16 _k34 16 eq7 g0x0 high.eq m0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 o0 o7 m1 h.bi o3 o4 z
          ·rcases step53 k (34) with m0|m0
           ·exact _P fun z=>FQ.f16 _k34 17 g0x0 high.eq h.pay.floor ie h.cz h.q.hv.1 h.q.hc h.q.hX y7 o0 high.w5 wax0 o7 h.bi m0 o4 z
           ·exact _P fun z=>FQ.f16 _k34 18 eq7 g0x0 high.eq h.pay.floor m0 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 o0 o7 h.bi o3 o4 z
         ·rcases splitGap53 h.q.hp (by decide) (11) with m1|m1
          ·rcases step53 T (116) with m0|m0
           ·rcases splitGap53 h.modT (by decide) (28) with m9|m9
            ·exact _P fun z=>FQ.f16 _k34 19 g0x0 high.eq lm h.pay.floor h.cz h.q.hc k5 h.q.hX y7 wax0 o7 m9 m1 h.bi o3 um z
            ·exact False.elim (FQ.f2 _k1 13 o4 m9 m0)
           ·rcases step53 r (22) with m9|m9
            ·exact False.elim (FQ.f6 _k5 14 lm ie h.q.hv.1 k5 hg o0 m9)
            ·exact _P fun z=>FQ.f16 _k34 20 g0x0 high.eq lm h.pay.floor m0 m9 h.cz h.q.hc h.q.hX y7 wax0 o7 m1 h.bi o3 um z
          ·exact _P fun z=>FQ.f16 _k34 21 g0x0 high.eq h.pay.floor h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 m1 high.w5 wax0 o7 h.bi o3 um z
       ·exact False.elim (FQ.f1 _k0 0 o2 u8)
     ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with o3|o3
       ·rcases step53 p (213) with o0|o0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) _k10 5 high.eq g0x0 h.q.hv.2 m3 h.q.hv.1 wax0 m4 o3 h.q.he.2 o0)
        ·exact _P fun z=>FQ.f16 _k34 22 high.eq o0 h.cz h.q.ha h.q.hv.1 h.q.hc hg h.q.hX y7 ut wax0 o3 h.bi o2 h.q.he.2 high.w2 z
       ·exact _P fun z=>FQ.f16 _k34 23 g0x0 high.eq m3 h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 o3 ut wax0 m4 h.bi o2 o1 z
      ·exact _P fun z=>FQ.f16 _k35 0 g0x0 o7 o1 high.eq h.q.hi h.pay.pole.1 h.cz h.q.hc h.q.hX y7 wax0 m4 h.bi k3 h.q.he.2 high.w2 z
     ·rcases h.vCases with o1|⟨o1,o7,m5,o8,k2,k3⟩
      ·rcases step53 r (21) with o3|o3
       ·exact False.elim (FQ.f6 _k5 15 lm h.q.ha m3 hg o1 o3 h.q.he.2)
       ·rcases splitGap53 h.q.hp (by decide) (10) with o0|o0
        ·exact False.elim (FQ.f2 _k1 14 o3 o0 h.q.he.2)
        ·exact _P fun z=>FQ.f16 _k35 1 g0x0 high.eq lm h.q.hi h.cz h.q.hc h.q.hX y7 o0 ut high.w5 wax0 m4 h.bi o2 o1 z
      ·exact False.elim (FQ.f6 _k5 2 o1 o7 h.q.hi m8 h.q.he.2 high.w2)
     ·exact _P fun z=>FQ.f16 _k35 2 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 ut wax0 m3 m4 h.bi o2 z
     ·exact _P fun z=>FQ.f16 _k35 2 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc h.q.hX y7 ut wax0 m3 m4 h.bi o2 z
    ·rcases h.mains60 high with ⟨o2,m3⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4⟩|⟨o2,m3,m8,m4,u6⟩|⟨o2,m3,m8,m4,u6⟩
     ·rcases h.cash67 with o1|⟨o1,o7⟩
      ·exact False.elim (FQ.f1 _k0 0 o2 o1)
      ·exact _P fun z=>FQ.f16 _k35 3 g0x0 high.eq lm h.pay.floor ie av uv h.q.hi h.cz h.q.hc wax1 h.q.hX ge8 o7 h.bi high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 4 g0x0 high.eq lm m3 h.q.hi h.cz h.q.hc wax1 h.q.hX ut ge8 m8 m4 h.bi o2 high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 5 g0x0 high.eq uv h.q.hi h.pay.pole.1 h.cz un h.q.hc wax1 h.q.hX high.w5 ge8 m4 h.bi h.q.he.2 high.w2 z
     ·exact _P fun z=>FQ.f16 _k35 6 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc wax1 h.q.hX ut ge8 m3 m4 h.bi o2 z
     ·exact _P fun z=>FQ.f16 _k35 6 g0x0 high.eq lm ie h.q.hi h.cz h.q.he.1 h.q.hc wax1 h.q.hX ut ge8 m3 m4 h.bi o2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k35 7 g0x0 g0x1 lm h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with o2|⟨o2,m3,m8⟩|o2
   ·exact _P fun z=>FQ.f16 _k35 8 g0x0 high.eq h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.hv.1 h.q.he.1 h.pay.pos h.q.hX y g0x1 o2 z
   ·exact _P fun z=>FQ.f16 _k35 9 o2 g0x0 high.eq lm h.so av m8 h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.pay.pos y g0x1 high.w2 z
   ·exact _P fun z=>FQ.f16 _k35 10 g0x0 high.eq lm h.pay.floor ie av uv h.cz h.q.hX y o2 g0x1 ut h.bi h.q.he.2 high.w2 z
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>FQ.f16 _k35 11 high.eq lm h.so av la h.q.hi h.b0 h.pay.pole.1 h.cz h.q.he.1 h.pay.pos h.q.hX y g0x1 cm high.w2 z
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

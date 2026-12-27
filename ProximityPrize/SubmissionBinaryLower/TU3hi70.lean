import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TSpill73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F932_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gY:=s v3 (m 2 v4)
def gZ:=s v0 v1
def h0:=s v10 v11
def h1:=s v11 v12
def h2:=s v1 v2
def h3:=s (a (s (s (m 2 v10) v11) v0) v1) v3
def h4:=s (a (s (s (m 2 v11) v12) v0) v1) v3
def h5:=s (a (s (s (m 2 v12) v13) v0) v1) v3
def d3:=L z0 (s v0 (k 2))
def ck:=T v0 z1
def cn:=L z0 (n v0)
def bv:=G v0 z1
def dL:=L z0 (s v0 (k 9))
def gr:=T v0 (k 9)
def cY:=G v0 (k 5)
def d1:=L z0 (n (s v0 (m 8 v1)))
def dW:=G v0 (k 9)
def d2:=T v1 (k 2)
def dX:=L z0 (s v0 (m 4 v1))
def b5:=G v1 z1
def d6:=L z0 (s v0 (m 2 v1))
def d8:=G v1 (k 2)
def ep:=L z0 (s (s v0 (m 4 v1)) z1)
def es:=L z0 (s (m 4 v1) v0)
def eu:=L z0 (s v0 (m 8 v1))
def eC:=T v0 (k 27)
def eF:=G v1 (k 4)
def eJ:=L z0 (s (m 4 v0) v1)
def eP:=T v0 (k 2)
def eT:=G v1 (k 5)
def bk:=L z0 (n (s gZ (m 2 v2)))
def bl:=L z0 (s z1 v1)
def bg:=L z0 v0
def cK:=T v2 z0
def fb:=G v0 (k 2)
def bK:=T v2 z1
def fq:=L z0 (s gZ (m 4 v2))
def fw:=T gZ z0
def fA:=G v2 z0
def fG:=L z0 (a (s (k 3) gZ) (m 4 v2))
def cu:=G gZ z0
def fV:=L z0 (a (s z1 v0) (m 2 v1))
def g2:=L z0 (s (s v0 (m 4 v2)) (k 2))
def cj:=G v2 z1
def gi:=T v1 (k 3)
def gj:=L z0 (a (s (k 3) v0) (m 4 v2))
def dJ:=G v0 (k 12)
def dK:=T v2 (k 6)
def dM:=L z0 (s v3 (k 8))
def gk:=L z0 (s v0 v3)
def dN:=T v2 (k 4)
def gl:=L z0 (s (s z1 (m 2 v1)) v2)
def gm:=L z0 (s (s z1 v3) v4)
def gn:=L z0 (s (a (s (s (m 2 v2) v1) (m 4 v4)) (m 3 v3)) v0)
def go:=G v4 z1
def gp:=G v1 z0
def cV:=L z0 (s (a (s (m 2 gZ) v2) v3) v4)
def gq:=L z0 (s (a (s v2 v3) v4) z1)
def gs:=T gZ z1
def cW:=L z0 (n (s (a (s (m 2 gZ) v2) v3) v4))
def gu:=L z0 (s (a (s (n z1) v2) v3) v4)
def gv:=L z0 (a v2 v4)
def dO:=L z0 (a (s (k 3) gZ) (m 4 v5))
def dP:=T v3 z1
def dQ:=T v5 z0
def gw:=L z0 (s (a v3 (m 2 v5)) (m 2 v4))
def cX:=G v3 z1
def bL:=T v5 z1
def gx:=L z0 (a (a (s (m 4 v4) (m 2 v3)) v0) v5)
def gy:=L z0 (s (k 3) v4)
def dR:=T v2 (k 2)
def cZ:=L z0 (a h2 v3)
def bM:=L z0 v4
def d0:=L z0 (s (a (s (s (m 2 v1) v3) (m 4 v4)) (m 3 v5)) v0)
def bN:=T v1 z1
def gz:=L z0 (s (s z1 v5) v4)
def gA:=T v1 z0
def dS:=L z0 (s (a (s (m 2 (s v3 v4)) v5) v0) v6)
def dT:=L z0 (a v5 v6)
def gB:=T (s v3 v4) z0
def f:=L z0 v5
def gC:=L z0 (s (a v3 (m 2 v6)) (m 2 v4))
def gD:=L z0 (s (s z1 v6) v5)
def dU:=L z0 (s v3 (m 8 v4))
def gE:=L z0 (a (s (a v0 v5) v3) (m 2 v6))
def gF:=T v6 (k 8)
def dV:=G v4 (k 2)
def gG:=L z0 (s v1 (m 8 v2))
def gH:=L z0 (a (s (s v3 (m 2 v1)) v0) v4)
def gI:=L z0 (s (s (a (m 2 v4) v5) (m 4 v6)) v3)
def b1:=L z0 v6
def gJ:=L z0 (s (s z1 v5) v6)
def gK:=G v2 (k 2)
def gL:=T v4 (k 11)
def gM:=L z0 (s (s z1 v7) v6)
def gN:=L z0 (a v2 v7)
def gO:=L z0 (a (s (m 4 v7) (s v3 v4)) (k 2))
def gP:=T v7 z0
def gQ:=L z0 (s gZ (m 2 v2))
def gR:=L z0 (s v1 v3)
def gS:=L z0 (a (s v5 v0) v6)
def gT:=L z0 (s (s z1 v7) v3)
def gU:=L z0 (s (a (s (s (m 2 v5) v6) (m 4 v3)) (m 3 v7)) v4)
def gV:=T v5 (k 3)
def cw:=L z0 (n (s h2 (m 2 v3)))
def gW:=L z0 (a (s (s v4 (m 2 v5)) v0) v1)
def gX:=L z0 (s (s (a (m 2 v1) v6) (m 4 v7)) v4)
def y:=L z0 v7
def dY:=L z0 (s v5 (k 9))
def dZ:=L z0 (s (s z1 v6) v7)
def c:=L z0 (s z1 v2)
def cx:=T v3 (k 3)
def e0:=L z0 (s (a (s (s (m 2 v1) v2) v3) v4) v5)
def e1:=L z0 (a (s z1 v1) (m 2 v6))
def e2:=L z0 (s v7 (k 8))
def e3:=L z0 v2
def e4:=L z0 (a (s (s v5 (m 2 v7)) v0) v4)
def e5:=G v3 (k 5)
def e6:=T v6 (k 2)
def e7:=T v4 (k 8)
def d4:=L z0 (n (s (a (s (s (m 2 v0) v1) v2) v3) v4))
def d5:=L z0 (n v1)
def e8:=L z0 (s (a (a (s (a (m 4 v5) (m 4 v3)) (m 2 v6)) (m 5 v7)) (k 2)) (m 5 v4))
def e9:=G v6 z1
def br:=T v7 z1
def cl:=G v0 (k 11)
def ea:=T v5 (k 17)
def eb:=T v2 (k 12)
def d7:=G v3 (k 11)
def ec:=L z0 (a (s (s v5 (m 2 v3)) v6) v0)
def ed:=L z0 (s (a (a (s (a (m 4 v3) (m 4 v0)) (m 2 v1)) (m 5 v7)) (k 2)) (m 5 v5))
def ee:=L z0 (s v6 z1)
def ef:=L z0 (s (a (s (m 2 h2) v3) v4) v5)
def eg:=L z0 (a (s (s v3 v0) (m 2 v6)) (m 2 v5))
def eh:=L z0 (s (s z1 v8) v7)
def ei:=L z0 (a v3 v8)
def ej:=T h2 z0
def ek:=T v4 (k 2)
def el:=L z0 (s v0 (m 2 v5))
def em:=L z0 (s (a (s (s (m 2 v2) v4) (m 4 v7)) (m 3 v8)) v6)
def d9:=G v5 (k 5)
def en:=T v2 (k 11)
def eo:=T v8 z1
def b:=L z0 (s (n z1) (a (a (s (s (a (s (s (s (a (m 2098 v0) (m 1902 v1)) (m 4000 v2)) (m 926 v3)) (m 1123 v4)) (m 6344 v5)) (m 1384 v6)) (m 4680 v7)) (m 538 (m 2 v8))) (m 1560 v9)))
def e:=L z0 (s v5 v6)
def x:=L z0 (n v4)
def q:=L z0 (n v7)
def bY:=L z0 (a (s (a (m 2 v8) v0) v1) v3)
def bO:=L z0 (n v3)
def bb:=L z0 v9
def bZ:=L z0 (s (a (s (m 2 v8) v0) v1) v3)
def h:=L z0 (a v8 z1)
def ca:=L z0 (s (a v1 (m 2 v5)) (m 2 v3))
def bs:=G v5 z1
def cm:=G v0 z0
def bf:=L z0 (s v4 (k 8))
def er:=L z0 (s (a v1 v5) (m 2 v4))
def i:=L z0 (a v9 (k 2))
def N:=L z0 (s (s z1 v5) v7)
def bF:=L z0 (a v0 v5)
def g:=L z0 (s (a (s (s (m 2 v0) v3) (m 4 v7)) (m 3 v5)) v6)
def V:=L z0 (a gZ v3)
def W:=L z0 (a (s (a v1 v5) v4) (m 2 v8))
def bw:=L z0 (s v9 (k 3))
def bc:=T v4 (k 9)
def et:=T v0 z0
def da:=G v8 (k 4)
def bt:=L z0 (n (a gZ v3))
def ev:=T v8 (k 3)
def ew:=L z0 (s (a (s (s (m 2 v3) v4) v5) v0) v6)
def ey:=L z0 (a (s z1 v3) (m 2 v7))
def cy:=L z0 (s v8 (k 8))
def ez:=L z0 (a (s (s v6 (m 2 v8)) v9) v0)
def eA:=L z0 (s v9 z1)
def eB:=T v7 (k 2)
def r:=L z0 (s h2 (m 2 v10))
def db:=L z0 (s (a v1 v5) v3)
def cb:=G v10 z0
def bP:=L z0 v3
def bu:=G v10 (k 2)
def dc:=L z0 (a v0 v3)
def bG:=L z0 (s v4 (m 8 v10))
def eD:=L z0 (s v1 v4)
def dd:=L z0 (s (a v3 v1) (m 2 v4))
def bQ:=L z0 (a (a (s (m 4 v10) (m 2 v4)) v1) v5)
def bH:=L z0 (a (s v9 v10) (k 2))
def cz:=L z0 (s (k 3) v10)
def eE:=T v8 (k 2)
def cA:=G v8 (k 2)
def de:=T v10 (k 3)
def eG:=G v4 (k 9)
def cB:=L z0 (n (s h2 (m 2 v10)))
def df:=T v10 z1
def eH:=T v8 (k 4)
def b6:=G v10 z1
def dg:=T v8 (k 8)
def eI:=G v10 (k 8)
def dh:=G v8 (k 8)
def J:=L z0 v10
def U:=L z0 (a (s gY v10) v1)
def b0:=L z0 (s (s (a (m 2 v1) v5) (m 4 v7)) v3)
def cC:=T v0 (k 5)
def cD:=L z0 (s (a (s (s (m 2 v4) v5) v6) v1) v7)
def eK:=L z0 (a (s z1 v4) (m 2 v8))
def eL:=L z0 (s v9 (m 8 v10))
def eM:=L z0 (a (s (s v7 (m 2 v9)) v0) v1)
def eN:=T v8 (k 5)
def eO:=T v3 (k 6)
def eQ:=G v6 (k 10)
def bR:=G v1 (k 11)
def cE:=T v3 (k 23)
def di:=G v3 (k 23)
def eR:=T v1 (k 12)
def bd:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v5)) (k 2)) (m 5 v3))
def eS:=G v4 (k 27)
def bI:=L z0 (s (a (s (m 2 h0) v0) v1) v3)
def dj:=L z0 (a (s (m 2 v0) v1) (m 2 v3))
def b2:=L z0 (a v9 z1)
def co:=T h0 z0
def dk:=T h0 (n z1)
def eU:=G v7 z1
def eV:=L z0 (a (s v0 z1) (m 2 v3))
def eW:=T v3 z0
def eX:=L z0 (a (s (s (m 2 v0) (k 2)) v1) (m 2 v3))
def bS:=L z0 (n (s (a (s (m 2 h0) v0) v1) v3))
def eY:=L z0 (s v3 (k 2))
def cF:=G h0 z0
def cG:=L z0 (s (s (a v1 v5) v3) v2)
def eZ:=G h0 z1
def bT:=L z0 (n (s v4 (m 8 v11)))
def dl:=G v10 (k 4)
def cc:=T v11 (k 2)
def f0:=L z0 (a (a (s (s (m 2 v11) v10) (m 2 v4)) v3) v1)
def bx:=L z0 (a (s v9 v11) (k 2))
def f1:=L z0 v1
def cp:=G v11 (k 3)
def cd:=L z0 (a (a (s (m 4 v11) (m 2 v4)) v1) v5)
def dm:=T v11 (k 8)
def b3:=G v10 (k 3)
def f2:=L z0 (n (s v4 (m 8 v10)))
def f3:=G v11 (k 8)
def f4:=G v8 (k 3)
def f5:=T v8 (k 7)
def dn:=G v8 (k 7)
def cq:=L z0 (n (s h2 (m 2 v11)))
def bU:=T v11 (k 3)
def bz:=L z0 (s v4 (m 8 v11))
def ce:=G v11 (k 2)
def f6:=T v0 (k 10)
def dp:=T v0 (k 11)
def cH:=G v10 (k 6)
def f7:=G v8 z0
def cI:=L z0 (a (s gY v11) v1)
def cJ:=L z0 (s v11 z1)
def cf:=L z0 (s (a (s (m 2 h1) v0) v1) v3)
def dq:=L z0 (a (s (s v0 v10) (m 2 v4)) (m 2 v3))
def f8:=T h1 (n z1)
def bA:=L z0 (n (s (a (s (m 2 h1) v0) v1) v3))
def cL:=G h1 (n z1)
def dr:=T h1 z0
def f9:=L z0 (a (s (m 4 v12) h0) (k 2))
def fa:=T v12 z0
def cr:=G h1 z0
def ds:=L z0 (s (s h0 (m 4 v12)) z1)
def dt:=G v12 z0
def cM:=L z0 (a (a (s (m 4 v12) (m 2 v4)) v1) v5)
def cg:=L z0 (a (s v9 v12) (k 2))
def du:=G v12 (k 8)
def fc:=G v0 (k 3)
def dv:=L z0 (a (s (s v7 (m 2 v8)) v0) v1)
def fd:=L z0 (a (s (k 3) v4) (m 4 v10))
def bB:=L z0 v11
def fe:=L z0 (s (s z1 v12) v11)
def ff:=L z0 (s (a (s (s (m 2 v6) v7) (m 4 v11)) (m 3 v12)) v9)
def fg:=L z0 (s (m 4 v11) v4)
def fh:=L z0 (s (s z1 v12) v10)
def fi:=L z0 (s (a (s (s (m 2 v6) v7) (m 4 v10)) (m 3 v12)) v9)
def bJ:=L z0 h3
def bV:=L z0 (a (s z1 v10) (m 2 v12))
def fj:=T v12 (k 2)
def fk:=G v1 (k 8)
def cN:=T v12 (k 6)
def fl:=T v4 (k 17)
def b7:=L z0 (n h4)
def b8:=L z0 (n v12)
def fm:=G v11 (k 11)
def fo:=G v4 (k 17)
def fp:=L z0 (a (s gY v12) v1)
def fr:=L z0 (s v12 z1)
def fs:=T v10 (k 6)
def ft:=L z0 (s (s h1 (m 4 v13)) z1)
def fu:=G v13 z0
def dw:=L z0 (a (s (m 4 v13) h1) (k 2))
def dx:=T v13 z0
def fv:=T v10 (k 2)
def bW:=L z0 h4
def cs:=L z0 (a (s z1 v11) (m 2 v13))
def bX:=L z0 v12
def fx:=T v13 z1
def bm:=L z0 (s (a v8 v11) (m 2 v13))
def cO:=G v13 z1
def bC:=G v13 (k 2)
def cP:=L z0 (s v11 (m 2 v13))
def cQ:=G v13 (k 3)
def fy:=L z0 (s (s v11 (m 4 v13)) (k 2))
def fz:=L z0 (s v11 (m 4 v13))
def cR:=L z0 (n h3)
def ct:=L z0 (s (a v8 v10) (m 2 v12))
def cS:=L z0 (n (s v4 (m 8 v13)))
def cT:=L z0 (n v11)
def dy:=G v12 (k 5)
def cU:=T v13 (k 3)
def dz:=G v13 (k 5)
def fB:=T v11 (k 11)
def fC:=G v13 (k 6)
def fD:=L z0 (a (s gY v13) v1)
def fE:=L z0 (s v13 z1)
def fF:=L z0 (s (a (s (m 2 (s v12 v13)) v0) v1) v3)
def fH:=L z0 (a (s (m 4 v14) (s v12 v13)) (k 2))
def fI:=T v14 z0
def dA:=L z0 (n h5)
def fJ:=L z0 (s (a v8 v12) (m 2 v14))
def fK:=L z0 (s v12 (m 2 v14))
def dB:=L z0 (n v13)
def dC:=G v14 (k 3)
def fL:=L z0 (s v12 (m 4 v14))
def dD:=G v14 (k 2)
def ch:=L z0 (n (s v4 (m 8 v14)))
def cv:=T v14 (k 2)
def fM:=L z0 (s (m 4 v14) v11)
def fN:=L z0 (s h2 (m 2 v11))
def fO:=L z0 h5
def fP:=L z0 (a (s z1 v12) (m 2 v14))
def fQ:=L z0 v13
def fR:=T v14 (k 5)
def fS:=G v11 (k 6)
def fT:=L z0 (s v4 (m 8 v14))
def fU:=T v13 (k 8)
def fW:=T v8 z0
def fX:=T v14 (k 4)
def fY:=G v13 (k 8)
def bD:=L z0 (a (s gY v14) v1)
def bE:=L z0 (s v14 z1)
def dE:=T v13 (k 2)
def ci:=L z0 (s v4 (m 8 v13))
def fZ:=T v12 (k 3)
def g0:=T v10 (k 7)
def g1:=G v12 (k 3)
def g3:=L z0 (n (a (s gY v14) v1))
def g4:=L z0 (s z1 v14)
def g5:=G v11 (k 7)
def g6:=T v12 (k 5)
def g7:=T v1 (k 11)
def g8:=L z0 (s v10 (m 2 v12))
def g9:=G v12 (k 6)
def ga:=T v11 (k 5)
def dF:=L z0 (n (a (s gY v13) v1))
def dG:=L z0 (s z1 v13)
def gb:=L z0 (s (s v11 (m 4 v14)) (k 2))
def gc:=G v14 z1
def gd:=L z0 (s v11 (m 4 v14))
def gf:=L z0 (a (s gY v15) v1)
def gg:=L z0 (s v15 z1)
def dH:=L z0 (n (a (s gY v15) v1))
def dI:=L z0 (s z1 v15)
def gh:=T v14 (k 3)
def d:Int:=1560
def j:Int:=1123
def l:Int:=1076
def o:Int:=4000
def t:Int:=1384
def w:Int:=4680
def z:Int:=538
def A:Int:=1008
def B:Int:=3024
def D:Int:=376
def I:Int:=648
def M:Int:=2098
def b4:Int:=4960
def b9:Int:=1984
def ba:Int:=3558
def be:Int:=8000
def bh:Int:=1902
def bi:Int:=4196
def bj:Int:=5952
def bn:Int:=1936
def bo:Int:=2152
def bp:Int:=3120
def bq:Int:=6289
@[reducible] def c0:List FQ.C:=[p [d3,ck] [1,1],p [cn,bv] [1,1],p [dL,gr] [1,1],p [cn,cY] [1,1]]
@[reducible] def c1:List FQ.C:=[p [d1,dW,d2] [1,1,8],p [dX,cn,b5] [1,1,4],p [d6,cn,d8] [1,1,2],p [ep,es] [1,1],p [eu,eC,eF] [1,1,8],p [d1,dL,d2] [1,1,8],p [eJ,eP,eT] [1,4,1],p [d1,d2,dW] [1,8,1]]
@[reducible] def c2:List FQ.C:=[p [bk,bl,bg,cK] [1,1,1,2],p [bk,bl,fb,bK] [1,1,1,2],p [bk,d3,bl,bK] [1,1,1,2],p [fq,fw,fA] [1,1,4],p [fG,cu,cK] [1,1,4],p [fV,g2,cj,gi] [1,1,4,2],p [d6,gj,d8,bK] [1,1,2,4],p [bk,bl,dJ,dK] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [bk,dM,gk,bl,dN] [1,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [bg,gl,gm,gn,go,gp] [1,2,3,1,7,5],p [cV,gq,gs] [1,1,2],p [cW,gu,cu] [1,1,2]]
@[reducible] def c5:List FQ.C:=[p [cV,gv,dO,dP,dQ] [1,1,2,1,8],p [cW,gw,cX,cu,bL,bK] [2,1,1,4,2,2],p [bk,dM,gx,gy,bl,bL,dR] [1,2,1,4,1,1,2],p [bg,cZ,bM,d0,bL,cj,bN] [1,1,4,1,3,1,3],p [bg,cZ,bM,gz,d0,gA,cj] [1,1,7,3,1,3,1],p [bg,cZ,bM,d0,bL,bN,cj] [1,1,4,1,3,3,1]]
@[reducible] def c6:List FQ.C:=[p [bk,dS,dT,bl,gB,bK] [1,1,1,1,2,2],p [cW,f,gC,gD,cX,cu,cK] [2,2,1,2,1,4,2],p [bk,dU,gE,bl,gF,bL,bK,dV] [1,1,1,1,2,1,2,8],p [bg,gG,gH,gI,b1,gJ,gK,gL] [1,2,1,1,5,1,16,3]]
@[reducible] def c7:List FQ.C:=[p [cV,bM,dO,b1,gM,gN,dP,dQ] [1,1,2,1,1,1,1,8],p [bk,dS,dT,gO,bl,gP,dR] [1,1,1,2,1,8,2],p [gQ,gR,bM,gS,gT,gU,cX,cj,gV] [1,1,1,1,3,1,8,2,3],p [bg,cw,gW,gX,y,dY,dZ,c,cx] [1,3,1,1,5,2,1,3,6],p [bg,e0,e1,e2,e3,e4,e5,e6,e7] [1,1,2,2,1,1,1,4,2],p [d4,d5,e8,e9,br,cl,ea,eb,d7] [5,5,1,2,5,10,4,5,1],p [bk,dU,ec,ed,ee,bl,br,dK,dV] [9,6,5,1,5,7,5,18,48]]
@[reducible] def c8:List FQ.C:=[p [bg,ef,b1,eg,y,eh,ei,ej,ek] [1,2,2,1,1,1,1,4,2],p [d4,el,d5,b1,y,em,d9,en,eo,d7] [1,2,1,1,4,1,4,3,3,1]]
@[reducible] def c9:List FQ.C:=[p [b,f,e,x,q,bY,bO,bb,c,b5,bv] [1,b4,t,j,w,z,1464,d,o,2440,d],p [b,f,e,x,q,bZ,bO,bb,c,b5,bv] [1,b4,t,j,w,z,388,d,o,1364,2636],p [b,e,h,x,q,bb,ca,c,b5,bs,cm] [1,t,l,j,w,d,463,o,1439,4034,M],p [b,f,e,h,bf,er,i,N,c,bF,g] [1,bn,458,l,2681,bh,d,976,o,246,926],p [b,b1,V,W,y,bw,c,g,b5,bc,et] [3,1654,3028,1614,9184,w,12000,5806,7120,1755,8346],p [b,e,V,q,bw,c,g,bs,b5,bc,da] [1,D,82,I,d,o,A,2944,b9,j,l],p [b,f,e,bt,q,bw,c,b5,bc,da,bv] [1,b4,t,926,w,d,o,976,j,l,B],p [b,f,e,bf,V,W,bw,N,c,g,ev] [1,1608,D,861,82,b9,d,I,o,A,2892],p [bk,ew,ey,cy,bM,ez,eA,bl,d9,eB,dN] [2,1,2,2,1,1,1,2,1,4,4]]
@[reducible] def c10:List FQ.C:=[p [b,f,e,r,x,db,q,bY,bb,g,cb,bN] [1,2716,604,o,j,684,d,z,d,780,be,2244],p [b,f,e,r,x,q,bZ,bb,bF,g,cb,bN] [1,2324,996,o,j,3128,z,d,1860,388,be,2636],p [b,f,e,r,h,x,bP,q,i,c,g,bu] [1,2862,335,bh,l,j,123,484,d,M,1049,3804],p [b,f,e,r,h,x,dc,i,c,g,br,bu] [1,2944,D,bh,l,j,82,d,M,A,I,3804],p [b,f,e,h,bG,eD,dd,i,N,c,g,bu] [1,3346,335,l,902,1779,123,d,484,o,1049,7216],p [b,bf,V,bQ,W,y,bH,cz,N,c,g,ck] [1,3059,458,1822,z,1024,d,5728,168,o,t,1128],p [b,f,e,bf,V,bQ,W,bH,N,c,g,eE] [1,1608,D,1251,82,390,1594,d,I,o,A,2112],p [b,f,e,bf,V,bQ,bH,N,c,g,cA,de] [1,1608,D,2845,82,b9,d,I,o,A,l,6376],p [b,f,e,V,bQ,bH,cz,N,c,g,cA,eG] [1,1608,D,82,b9,d,6376,I,o,A,l,2845],p [b,e,bf,bt,bQ,W,bH,cz,N,c,bv,bs] [1,t,291,926,438,z,d,192,w,o,B,8664],p [b,e,cB,bf,bt,q,W,bw,c,df,eH,cm] [1,t,3984,3837,926,w,b4,d,7984,7968,8844,B],p [b,f,e,r,V,q,W,bw,c,g,b6,bc] [1,2406,D,1446,82,I,z,d,2554,A,2892,585],p [b,e,bt,q,W,bH,c,g,dg,cm,bs,eI] [1,1237,779,4092,j,d,o,147,1170,2583,3543,d],p [b,e,bt,q,bQ,W,bH,c,dh,cm,bs,b5] [1,t,926,w,390,343,d,o,390,B,4227,243],p [b,J,h,bf,b1,U,b0,y,bb,c,g,cC] [2,2734,bo,3222,1283,2734,535,8984,bp,be,4051,3906],p [bg,cw,cD,eK,eL,f,eM,c,eN,eO,bu,eQ] [1,2,1,2,2,1,1,2,4,4,16,1],p [b,f,e,J,h,U,b0,i,y,g,bK,bR] [2,4847,670,j,bo,j,877,bp,2540,M,be,927],p [b,e,J,h,U,q,i,c,cl,cE,bs,bR] [2,2768,j,bo,j,9360,bp,be,bi,2975,9920,2681],p [b,e,J,h,U,b0,i,y,c,cl,di,eR] [2,2768,j,bo,j,9920,bp,30320,be,bi,6945,17159],p [b,f,e,J,h,U,b0,bd,i,c,g,eS] [3,5863,1005,3092,3228,3092,363,472,w,11056,3147,927]]
@[reducible] def c11:List FQ.C:=[p [b,f,e,bI,h,x,q,dj,b2,c,g,co] [1,2944,D,3886,l,j,I,b9,d,o,A,7772],p [b,f,e,bI,h,x,bP,b2,c,bF,g,dk] [1,960,214,bh,l,j,2146,d,o,1660,1170,3804],p [b,f,bI,h,x,bP,b1,b2,c,g,eU,co] [1,344,bh,l,j,2976,616,d,o,2000,3320,3804],p [b,f,e,bI,h,x,dc,b2,c,g,br,dk] [1,2944,D,bh,l,j,b9,d,o,A,I,3804],p [b,f,e,bI,h,x,eV,i,N,c,co,eW] [1,9640,t,bh,l,j,o,d,w,o,3804,7024],p [b,f,e,bI,h,x,eX,i,N,c,g,co] [1,3592,D,3886,l,j,b9,d,I,o,A,7772],p [b,e,bS,h,x,q,eY,i,ca,c,cF,bL] [1,t,M,l,j,w,4976,d,o,o,bi,3040],p [b,f,e,bS,h,x,q,i,cG,c,b5,eZ] [1,bn,t,M,l,j,w,d,B,976,976,bi],p [b,f,e,bS,x,q,bY,cG,bb,c,b5,cF] [1,bn,t,d,j,w,z,B,d,976,976,bp],p [b,f,e,bS,x,q,bZ,cG,bb,c,b5,cF] [1,bn,t,2636,j,w,z,B,d,976,976,5272],p [b,f,e,r,h,bT,dd,i,N,c,g,dl,cc] [1,3346,335,1779,l,877,123,d,484,2221,1049,ba,7016],p [b,f,e,J,bf,bt,f0,W,bx,c,f1,bF,g] [1,1788,214,780,975,536,780,z,d,o,48,294,1170],p [b,f,e,r,V,bx,N,c,g,bu,cA,bc,cp] [1,3592,D,b9,82,d,I,2016,A,3968,l,j,d],p [b,f,e,r,bT,V,q,W,bw,g,cb,bN,cc] [1,2406,D,o,585,82,I,z,d,A,be,2554,w],p [b,f,e,bG,V,q,cd,W,bx,c,g,bu,dm] [1,960,D,2307,82,I,1446,z,d,o,A,18456,4224],p [b,f,e,bG,V,q,cd,W,bx,c,g,dg,b3] [1,960,D,1251,82,I,390,1594,d,o,A,2112,10008],p [b,f,e,f2,bt,q,bx,c,dh,bv,de,b5,f3] [1,b4,t,j,926,w,d,o,l,B,8984,976,d],p [b,f,e,bG,bt,q,cd,W,bx,c,bv,b3,b5] [1,4032,t,195,926,w,390,z,d,o,B,d,48],p [b,f,e,r,bT,V,bw,N,c,g,b6,f4,cc] [1,3592,D,b9,j,82,d,I,2016,A,3968,l,8984],p [b,f,e,bG,V,cd,W,bx,c,g,br,f5,bu] [1,960,D,1251,82,390,1594,d,o,A,I,2112,10008],p [b,f,e,bG,V,cd,bx,c,g,br,dn,dm,bu] [1,960,D,2845,82,b9,d,o,A,I,l,6376,22760],p [b,e,J,cq,h,bf,U,b0,y,bb,c,bU,cY] [1,t,4034,12052,l,6945,4034,b4,15160,d,16052,24104,M],p [b,J,h,bz,b1,U,i,y,N,c,g,cC,ce] [1,bh,l,2681,1444,bh,d,8772,2140,o,2828,ba,21448],p [b,J,h,bz,b1,U,i,y,c,g,ce,bR,f6] [3,3566,3228,3763,2192,3566,w,11336,12000,6344,30104,2140,6394],p [b,J,h,bz,b1,U,i,y,N,c,g,dp,cp] [1,bh,l,2681,1444,bh,d,8772,2140,o,2828,ba,21448],p [b,f,e,r,h,bT,q,i,c,g,di,cH,bU] [1,2862,335,bh,l,j,484,d,M,1049,123,3804,8984],p [b,f,e,J,bz,U,b0,bd,i,c,g,cp,f7] [3,5863,1005,3092,927,3092,363,472,w,11056,3147,7416,3228],p [b,f,e,h,bG,cI,b0,bd,cJ,i,c,g,b3] [3,5863,1005,3228,927,3092,363,472,3092,w,11056,3147,7416],p [b,f,e,r,h,cI,b0,cJ,bb,c,g,b3,bc] [1,2741,335,1416,l,244,121,244,d,2584,1049,2832,635],p [b,f,e,r,h,cI,b0,bd,cJ,b2,c,g,cH] [6,13271,2010,2781,6456,4639,726,635,4639,9360,19949,6294,5562]]
@[reducible] def c12:List FQ.C:=[p [b,f,e,J,cf,h,bP,dq,b2,c,bF,g,f8] [2,3043,428,j,3804,bo,2046,j,bp,be,2197,2340,7608],p [b,r,bA,h,x,b1,y,b2,c,g,cL,ck,b6] [3,9272,3566,3228,3369,2192,11336,w,2728,6344,7132,9960,18544],p [b,f,e,r,cf,h,x,q,b2,c,bv,dr,b6] [1,b4,t,976,926,l,j,w,d,B,B,1852,1952],p [b,f,e,bI,h,x,q,dj,i,f9,c,g,fa] [1,2944,D,3886,l,j,I,b9,d,7772,o,A,31088],p [b,f,e,r,bA,h,x,bO,b2,br,b6,cL] [1,b4,t,o,M,l,j,B,d,w,be,bi],p [b,r,bA,h,x,b1,y,b2,c,g,ck,b6,cL] [3,9272,3566,3228,3369,2192,11336,w,2728,6344,9960,18544,7132],p [b,f,e,r,cf,h,x,b2,c,bv,dr,b6,br] [1,b4,t,976,926,l,j,d,B,B,1852,1952,w],p [b,f,e,r,bA,x,q,bY,i,ca,c,cr,b6] [1,bn,t,2488,d,j,w,z,d,1512,1512,bp,4976],p [b,f,e,r,bA,x,q,bZ,i,ca,c,cr,b6] [1,bn,t,2488,2636,j,w,z,d,1512,1512,5272,4976],p [b,f,e,bS,h,x,q,bO,i,ds,c,b5,dt] [1,b4,t,M,l,j,w,B,d,bi,o,o,16784],p [b,e,bS,h,x,q,i,ds,ca,c,b5,bs,dt] [1,t,M,l,j,w,d,bi,1512,o,2488,bn,16784],p [b,f,e,r,bA,x,bO,bY,i,N,cr,b6] [1,9640,t,o,d,j,B,z,d,w,bp,be],p [b,f,e,r,bA,x,bO,bZ,i,N,cr,b6] [1,9640,t,o,2636,j,B,z,d,w,5272,be],p [b,f,e,r,bz,V,q,cM,W,cg,g,cb,bN,ce] [1,2016,D,o,195,82,I,390,z,d,A,be,2944,d],p [b,f,e,r,bT,V,q,W,cg,c,g,b6,bU,du] [1,2406,D,1446,585,82,I,z,d,2554,A,2892,w,d],p [b,f,e,r,bT,V,cg,c,g,br,dn,du,bU,b6] [1,2944,D,b9,j,82,d,2016,A,I,l,d,8984,3968],p [b,f,e,r,bz,V,cM,W,cg,c,g,br,cp,b6] [1,2016,D,1056,195,82,390,z,d,2944,A,I,d,2112],p [b,f,e,r,bz,bt,cM,W,cg,N,c,b6,ce,fc] [1,8712,t,48,195,926,390,z,d,w,3952,96,d,B],p [bg,cw,cD,cy,f,bb,dv,fd,bB,fe,c,ff,cx,df] [3,5,2,6,2,1,3,4,7,3,5,1,10,16],p [bg,cw,cD,cy,f,bb,dv,J,fg,fh,c,fi,cx,cc] [3,5,2,6,2,1,3,7,4,3,5,1,10,16],p [b,f,e,bJ,bV,h,bB,q,i,c,cY,bc,fj,fk] [1,b4,t,926,1852,l,926,w,d,o,B,j,3704,976],p [b,f,e,bJ,bV,h,bB,q,i,c,cN,fl,dJ,bR] [1,b4,t,926,1852,l,926,w,d,o,3704,j,B,976],p [b,f,e,J,b7,h,b8,U,q,i,c,cE,fm,fo] [1,b4,t,o,M,l,M,o,w,d,o,7024,bi,6877],p [b,e,cB,h,bz,fp,b0,bd,fr,b2,c,g,ce,fs] [5,1675,17589,5380,13271,14925,605,2741,14925,7800,32107,5245,106168,35178]]
@[reducible] def c13:List FQ.C:=[p [b,f,e,r,bA,h,x,db,q,i,ft,cb,bN,fu] [1,bn,t,o,M,l,j,B,w,d,bi,be,B,16784],p [b,e,cB,cf,h,x,bP,i,dw,c,bF,g,dx,fv] [1,214,960,2862,l,j,3106,d,5724,b4,2620,1170,22896,1920],p [b,f,e,r,cf,h,x,bP,i,dw,c,g,dx,bu] [1,2620,214,1660,242,l,j,486,d,484,2340,1170,bn,3320],p [b,f,J,bW,cs,h,bf,bX,b1,U,i,y,c,g,fx] [5,10648,bj,ba,7116,5380,bq,ba,104,bj,7800,4696,20000,7024,14232],p [b,J,b7,bm,bf,b8,b1,U,i,y,c,g,cO,cC,bL] [1,2440,z,l,3757,z,2520,2440,d,10936,o,3904,bo,6248,5368],p [b,f,e,r,b7,bm,h,b8,q,bb,c,g,b3,bc,bC] [1,2944,D,b9,82,164,912,82,I,d,2016,A,3968,j,328],p [b,f,e,r,b7,bm,cP,b8,bd,q,i,c,b3,bc,cQ] [5,9680,6920,7904,10490,5380,15600,10490,B,23400,7800,6048,15808,17711,41960],p [b,f,e,r,b7,h,b8,bd,q,b2,fy,c,b3,bc,cO] [5,9680,6920,7904,10490,5380,10490,B,23400,7800,20980,6048,15808,17711,83920],p [b,f,e,r,b7,h,b8,bd,q,fz,b2,c,b3,bc,bC] [5,9680,6920,7904,10490,5380,10490,B,23400,20980,7800,6048,15808,17711,83920],p [b,cR,ct,cS,cT,bd,i,y,c,g,dy,dp,bs,cU,bR] [1,z,l,1187,z,16,d,856,3968,t,bo,1208,2112,9496,2376],p [b,f,e,J,bW,bm,bX,U,q,i,c,g,dz,cl,fB] [2,9332,2474,j,2681,bo,2681,j,8184,bp,be,294,4304,bq,7514],p [b,f,e,J,b7,bm,cP,b8,U,b0,bd,i,c,cE,fC] [12,34495,16608,11132,25176,12912,37440,25176,11132,14040,2197,18720,43606,22395,100704],p [b,e,bJ,bV,h,bB,fD,fE,i,y,c,g,bR,cN,bs] [6,1133,1754,3508,6456,1754,3369,3369,9360,604,24000,7171,bq,7016,15418]]
@[reducible] def c14:List FQ.C:=[p [b,J,cq,fF,h,bM,dq,i,y,fH,c,bF,g,cc,fI] [1,3320,4280,6182,l,5517,3320,d,856,12364,8280,2192,t,8560,49456],p [b,e,J,cq,dA,fJ,fK,bf,dB,U,b0,i,y,c,bU,dC] [1,t,bn,7856,M,l,bp,2749,M,bn,b4,d,15160,11856,15712,8392],p [b,e,J,cq,dA,h,dB,U,b0,bd,i,fL,y,c,bU,dD] [4,5536,7744,14930,8392,4304,8392,7744,6095,2749,6240,16784,5660,25432,29860,67136],p [b,e,r,b7,bm,h,ch,b8,i,N,c,g,cO,b3,bs,cv] [1,D,b9,82,164,912,j,82,d,I,2016,A,328,3968,3592,8984],p [b,f,e,r,b7,bm,b8,q,b2,fM,c,g,b3,bc,bC,cv] [1,2944,D,b9,82,l,82,I,d,912,2016,A,3968,j,bo,3648],p [b,f,e,J,fN,fO,fP,h,fQ,U,i,y,c,g,fR,fS] [6,15418,1133,3369,bq,1754,3508,6456,1754,3369,9360,604,17711,7171,7016,12578],p [b,f,J,bW,cs,h,fT,bX,b1,U,i,y,c,g,dC,fU] [5,10648,bj,ba,7116,5380,bq,ba,104,bj,7800,4696,20000,7024,50312,14232],p [b,f,e,J,b7,bm,ch,b8,U,b0,bd,i,c,fW,fX,fY] [9,16540,12456,884,18882,37764,22395,18882,884,10530,3514,14040,28972,28080,179160,75528],p [b,f,e,r,bW,cs,h,bX,bD,bE,i,y,c,g,dE,dl] [6,15418,1133,bq,1754,3508,6456,1754,3369,3369,9360,604,17711,7171,7016,12578],p [b,f,bJ,bV,h,ci,bB,b1,bD,bE,i,y,c,g,bC,fZ] [5,10648,ba,7116,5380,bq,ba,104,bj,bj,7800,4696,20000,7024,50312,14232],p [b,f,bJ,ct,ci,bB,b1,bD,bE,i,y,c,g,bC,g0,g1] [5,10648,ba,5380,bq,ba,104,bj,bj,7800,4696,20000,7024,50312,12496,10760],p [b,f,e,r,b7,h,cS,b8,g3,b0,g4,i,c,b3,g5,dE] [1,3790,t,3514,M,l,4831,M,1854,1170,1854,d,486,7028,bi,38648],p [b,f,bJ,bV,h,ci,bB,b1,bD,bE,i,y,c,g,g6,bC] [5,10648,ba,7116,5380,bq,ba,104,bj,bj,7800,4696,20000,7024,14232,50312],p [b,e,cR,ct,ci,cT,bD,bd,bE,i,y,N,g,dy,g7,bC] [1,604,z,l,9509,z,9316,2000,9316,d,5040,6600,780,bo,14876,76072],p [b,f,bJ,bV,h,ci,bB,b1,bD,bE,i,y,c,g,cN,cQ] [5,10648,ba,7116,5380,bq,ba,104,bj,bj,7800,4696,20000,7024,14232,50312],p [b,f,e,cR,ct,g8,cS,cT,bD,b0,bd,bE,i,c,g9,cU] [9,16540,12456,18882,9684,28080,22395,18882,884,10530,3514,884,14040,28972,75528,179160],p [b,f,e,r,bW,bm,bX,bD,bE,b2,y,c,g,b3,bC,ga] [6,15418,1133,bq,1754,6456,1754,3369,3369,9360,604,17711,7171,12578,12912,9964],p [b,f,e,r,b7,h,b8,dF,b0,dG,b2,gb,c,b3,gc,bc] [1,3790,t,3514,M,l,M,1854,1170,1854,d,bi,486,7028,16784,4831],p [b,f,e,r,b7,h,b8,dF,b0,dG,gd,b2,c,b3,dD,bc] [1,3790,t,3514,M,l,M,1854,1170,1854,bi,d,486,7028,16784,4831]]
@[reducible] def c15:List FQ.C:=[p [b,f,e,r,bW,cs,h,ch,bX,gf,gg,bb,c,g,b3,cv,cU] [1,2620,214,1174,242,484,l,151,242,486,486,d,2826,1170,2348,1208,968],p [b,f,e,r,b7,bm,cP,ch,b8,dH,b0,dI,i,c,b3,cv,cQ] [1,3790,t,3514,M,l,bp,4831,M,1854,1170,1854,d,486,7028,38648,8392],p [b,f,e,r,b7,bm,ch,b8,dH,dI,i,N,c,g,dz,cH,gh] [1,b4,604,3124,z,l,2491,z,684,684,d,d,876,780,bo,6248,19928]]
end _F932_0
private theorem _k0:FQ.allOk 1 _F932_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F932_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F932_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F932_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F932_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F932_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F932_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F932_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F932_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F932_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F932_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 12 _F932_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 13 _F932_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 14 _F932_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F932_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F932_0.c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E : ℤ} {j:ℕ}
theorem fru3hi73 (spill:2*w≤r+2*i ∨ w+e≤r+g+i) (mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
 (adj:g=0 → u%4=3 → -1≤y) :
  0≤2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y:=by
 obtain ⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨ms,mtr,mz,ml⟩:=mid
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1 ∧ w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*(u-z/2)-k+r-w ∧ 0≤ -(2*(u-z/2)-k+r-w):=by clear * - ord zd4;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g ∧ 0≤ -(g):=by clear * - g0;omega
  have h17: 0≤ r+i-w:=by clear * - wi;omega
  have h18: 0≤ w ∨ 0≤ k+w:=by clear * - zero;omega
  have h19: 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w:=by clear * - z3 iv ii;omega
  have h21: 0≤ 2*D+k-r+w ∨ 0≤ 2*D-k+r-w:=by clear * - zl;omega
  have h22: 0≤ -v ∨ 0≤ k-1+2*w ∧ 0≤ 1-2*w-k ∨ 0≤ 2*k-2-r+2*w:=by clear * - mt iv ii;omega
  have h23: 0≤ -r ∨ 0≤ r-2 ∨ 0≤ -w ∨ 0≤ w-2:=by clear * - avoid;omega
  have h24: 0≤ k-a-2*g+2*w ∨ 0≤ 2*k-r+2*w:=by clear * - ms;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ (u-z/2)-4*((u-z/2)/4) ∧ 0≤ 3-(u-z/2)+4*((u-z/2)/4):=by clear * - ii;omega
  have h30: 0≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0≤ y:=by clear * - hu0 zd4;omega
  have h31: 0≤ r+2*i-2*w ∨ 0≤ r+i-w-e:=by clear * - spill g0;omega
  have h32: 0≤ 4*((u-z/2)/4)-(u-z/2)+2 ∨ 0≤ y+1:=by clear * - hu3 zd4;omega
  have h33: 0≤ k-r+w-1 ∨ 0≤ -1-k+r-w ∨ 0≤ y:=by clear * - hu0 zd4 ord;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh0|hh0
  ·exact False.elim (FQ.f3 _k2 0 h11.2 h6 h7 hh0)
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·rcases h30 with h30|h30
    ·rcases lt_or_ge ((u-z/2)/4) (0) with hh3|hh3
     ·rcases h18 with h18|h18
      ·exact False.elim (FQ.f8 _k7 0 h12.1 h18 h28.2 h3 h4 h8 hh1 hh3)
      ·exact False.elim (FQ.f6 _k5 0 h12.1 h18 h28.2 hh1 hh3)
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f14 _k13 0 bad h0 h1 h11.1 h12.2 h15 h16.2 h17 h19 h27 h30 hh0 hh1 hh3)
      ·exact False.elim (FQ.f1 _k0 0 h19.1 hh1)
    ·rcases h21 with h21|h21
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f11 _k10 0 bad h0 h1 h11.1 h16.2 h17 h19 h21 h30 h9 hh0 hh1)
      ·exact False.elim (FQ.f1 _k0 0 h19.1 hh1)
     ·rcases h19 with h19|h19
      ·exact False.elim (FQ.f11 _k10 1 bad h0 h1 h11.1 h16.2 h19 h21 h30 h8 h9 hh0 hh1)
      ·exact False.elim (FQ.f1 _k0 0 h19.1 hh1)
   ·rcases lt_or_ge (u-z/2) (0) with hh2|hh2
    ·rcases h18 with h18|h18
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
      ·rcases h19 with h19|h19
       ·rcases h24 with h24|h24
        ·rcases lt_or_ge r (2) with hh8|hh8
         ·exact False.elim (FQ.f9 _k8 0 h10 h12.1 h16.1 h24 h3 h4 h8 hh2 hh8)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact False.elim (FQ.f3 _k2 1 h11.2 h6 hh8 hh9)
          ·rcases h32 with h32|h32
           ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
            ·exact False.elim (FQ.f15 _k14 0 bad h10 h11.2 h12.1 h15 h16.1 h24 h27 h3 h32 h6 h8 h9 hh11 hh5)
            ·exact False.elim (FQ.f11 _k10 2 bad h0 h1 h11.1 h15 h16.2 h18 h19 h27 h6 h9 hh11)
           ·rcases lt_or_ge (u-z/2) (-1) with hh14|hh14
            ·exact False.elim (FQ.f13 _k12 0 bad h0 h1 h10 h12.1 h15 h18 h24 h32 h6 h8 h9 hh14)
            ·rcases lt_or_ge k (1) with hh15|hh15
             ·exact False.elim (FQ.f13 _k12 1 bad h11.1 h12.2 h15 h16.2 h2 h3 h32 h6 h9 hh14 hh15 hh9)
             ·exact False.elim (FQ.f13 _k12 2 bad h0 h1 h11.1 h12.1 h15 h16.2 h19 h32 h6 hh15 hh2 hh9)
        ·rcases h32 with h32|h32
         ·exact False.elim (FQ.f13 _k12 3 bad h0 h1 h12.1 h15 h16.2 h19 h24 h27 h32 h6 h9 hh5)
         ·exact False.elim (FQ.f12 _k11 0 bad h0 h1 h12.1 h15 h16.2 h19 h24 h32 h6 h9 hh2)
       ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
        ·exact False.elim (FQ.f3 _k2 2 h11.2 h19.1 h6 hh7)
        ·rcases h32 with h32|h32
         ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
          ·exact False.elim (FQ.f14 _k13 1 bad h1 h11.2 h12.1 h15 h16.2 h18 h27 h32 h6 h8 h9 hh5 hh9)
          ·exact False.elim (FQ.f14 _k13 2 bad h0 h1 h11.1 h12.1 h15 h16.2 h18 h27 h32 h6 h9 hh5 hh9)
         ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
          ·exact False.elim (FQ.f12 _k11 1 bad h0 h1 h12.1 h15 h16.2 h18 h32 h6 h8 h9 hh9)
          ·rcases lt_or_ge v (1) with hh10|hh10
           ·exact False.elim (FQ.f13 _k12 4 bad h0 h1 h11.1 h12.2 h15 h16.2 h19.2 h32 hh10 hh7 hh9)
           ·exact False.elim (FQ.f12 _k11 2 bad h0 h12.1 h15 h16.2 h18 h2 h32 h6 h9 hh10 hh2)
      ·exact False.elim (FQ.f3 _k2 3 h28.1 hh2 hh5)
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·exact False.elim (FQ.f7 _k6 0 h11.2 h12.1 h18 h6 hh2 hh6)
       ·rcases lt_or_ge v (1) with hh7|hh7
        ·rcases h32 with h32|h32
         ·rcases lt_or_ge ((r-e)/2) (2) with hh9|hh9
          ·exact False.elim (FQ.f8 _k7 1 h11.2 h12.1 h18 h32 h6 hh5 hh9)
          ·exact False.elim (FQ.f11 _k10 3 bad h0 h1 h11.1 h15 h16.2 h18 h27 h6 h9 hh7 hh9)
         ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
          ·exact False.elim (FQ.f12 _k11 3 bad h0 h1 h12.1 h15 h16.2 h18 h32 h6 h9 hh7 hh9)
          ·rcases lt_or_ge k (1) with hh10|hh10
           ·exact False.elim (FQ.f13 _k12 5 bad h11.1 h12.2 h15 h16.2 h2 h3 h32 h6 h9 hh10 hh6 hh9)
           ·exact False.elim (FQ.f13 _k12 6 bad h0 h1 h11.1 h12.1 h15 h16.2 h32 h6 hh10 hh2 hh6 hh7)
        ·rcases h22 with h22|h22|h22
         ·exact False.elim (FQ.f1 _k0 1 h22 hh7)
         ·rcases lt_or_ge w (0) with hh9|hh9
          ·exact False.elim (FQ.f12 _k11 4 bad h0 h1 h12.1 h15 h16.2 h22.1 h27 h4 h6 hh2 hh9)
          ·exact False.elim (FQ.f5 _k4 0 h2 h22.2 h4 h9 hh7 hh9)
         ·exact False.elim (FQ.f12 _k11 5 bad h0 h1 h12.1 h15 h16.2 h22 h27 h4 h6 h9 hh2)
      ·exact False.elim (FQ.f3 _k2 3 h28.1 hh2 hh5)
    ·rcases h19 with h19|h19
     ·rcases h31 with h31|h31
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·exact False.elim (FQ.f6 _k5 1 h12.2 h31 hh1 hh2 hh5 hh6)
        ·rcases h23 with h23|h23|h23|h23
         ·exact False.elim (FQ.f1 _k0 1 h23 hh1)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·exact False.elim (FQ.f3 _k2 2 h11.2 h23 h6 hh8)
          ·rcases h21 with h21|h21
           ·exact False.elim (FQ.f13 _k12 7 bad h0 h1 h11.1 h12.2 h16.2 h19 h21 h27 h31 h6 hh2 hh8)
           ·exact False.elim (FQ.f13 _k12 8 bad h0 h1 h11.1 h12.2 h16.2 h19 h21 h27 h31 h6 hh2 hh8)
         ·rcases h30 with h30|h30
          ·rcases lt_or_ge ((u-z/2)/4) (0) with hh9|hh9
           ·exact False.elim (FQ.f3 _k2 4 h28.2 hh2 hh9)
           ·exact False.elim (FQ.f13 _k12 9 bad h0 h1 h12.2 h15 h16.2 h19 h23 h27 h30 h6 hh1 hh9)
          ·rcases h21 with h21|h21
           ·exact False.elim (FQ.f10 _k9 0 bad h0 h1 h16.2 h19 h21 h23 h30 h6 hh1 hh6)
           ·exact False.elim (FQ.f10 _k9 1 bad h0 h1 h16.2 h19 h21 h23 h30 h6 hh1 hh6)
         ·exact False.elim (FQ.f12 _k11 6 bad h1 h12.2 h15 h16.2 h19 h23 h27 h31 h6 hh2 hh5)
       ·rcases lt_or_ge k (0) with hh6|hh6
        ·exact False.elim (FQ.f7 _k6 1 h12.2 h3 h31 h4 hh1 hh2 hh6)
        ·rcases h30 with h30|h30
         ·rcases lt_or_ge ((u-z/2)/4) (0) with hh8|hh8
          ·exact False.elim (FQ.f3 _k2 4 h28.2 hh2 hh8)
          ·exact False.elim (FQ.f13 _k12 10 bad h1 h12.2 h15 h16.2 h19 h27 h30 h31 h6 hh1 hh5 hh8)
         ·exact False.elim (FQ.f10 _k9 2 bad h1 h15 h16.2 h19 h30 h31 h6 hh1 hh5 hh6)
      ·rcases h33 with h33|h33|h33
       ·rcases lt_or_ge (u-z/2) (1) with hh7|hh7
        ·exact False.elim (FQ.f5 _k4 1 h12.1 h33 hh7)
        ·exact False.elim (FQ.f12 _k11 7 bad h0 h1 h12.2 h15 h16.2 h19 h27 h31 h6 hh1 hh7)
       ·exact False.elim (FQ.f5 _k4 2 h12.2 h33 hh2)
       ·rcases h21 with h21|h21
        ·exact False.elim (FQ.f12 _k11 8 bad h0 h1 h12.2 h16.2 h19 h21 h31 h33 h6 hh1 hh2)
        ·exact False.elim (FQ.f12 _k11 9 bad h0 h1 h12.2 h16.2 h19 h21 h31 h33 h6 hh1 hh2)
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 _k2 2 h11.2 h19.1 h6 hh4)
      ·rcases h21 with h21|h21
       ·exact False.elim (FQ.f13 _k12 11 bad h0 h1 h11.1 h12.2 h16.2 h19.2 h21 h27 h4 hh2 hh4)
       ·exact False.elim (FQ.f13 _k12 12 bad h0 h1 h11.1 h12.2 h16.2 h19.2 h21 h27 h4 hh2 hh4)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h20: 0≤ r-g:=by clear * - gr;omega
  have h21: 0≤ w+r-2*g ∨ 0≤ r+i-2*g:=by clear * - far;omega
  have h28: 0≤ y+2:=by clear * - hl;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases h21 with h21|h21
  ·rcases lt_or_ge ((r-e)/2) (4) with hh1|hh1
   ·exact False.elim (FQ.f4 _k3 0 h11.2 h16 h20 h6 hh1)
   ·rcases lt_or_ge (g/8) (2) with hh2|hh2
    ·exact False.elim (FQ.f12 _k11 10 bad h0 h1 h11.1 h15 h17.2 h21 h28 h4 h6 h9 hh1 hh2)
    ·exact False.elim (FQ.f11 _k10 4 bad h0 h1 h15 h17.1 h20 h21 h28 h4 h6 h9 hh2)
  ·exact False.elim (FQ.f10 _k9 3 bad h0 h1 h15 h16 h21 h28 h4 h6 h8 h9)
 ·have near:=hnu un np
  have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h7: 0≤ r:=by clear * - rn;omega
  have h8: 0≤ k+i:=by clear * - ki;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h19: 0≤ e-v:=by clear * - ve iv ii en;omega
  have h20: 0≤ k-r+w ∧ 0≤ -(k-r+w):=by clear * - kn;omega
  have h23: 0≤ -v ∨ 0≤ r-2:=by clear * - vr iv ii;omega
  have h24: 0≤ 2*n-a-2*g+w+r ∨ 0≤ 4*n-2*g+r+i:=by clear * - nv0;omega
  have h25: 0≤ r+i-g+2*D:=by clear * - lg;omega
  have h34: 0≤ y-n+2:=by clear * - near;omega
  have h35: 0≤ 3-n ∨ 0≤ y-3:=by clear * - near;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases h24 with h24|h24
  ·exact False.elim (FQ.f12 _k11 11 bad h0 h1 h10 h16 h20.2 h24 h25 h34 h6 h7 h8 h9)
  ·rcases h35 with h35|h35
   ·rcases lt_or_ge k (1) with hh2|hh2
    ·exact False.elim (FQ.f11 _k10 5 bad h16 h20.1 h24 h25 h3 h34 h35 h4 h6 h9 hh2)
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((r-e)/2) (2) with hh4|hh4
      ·exact False.elim (FQ.f6 _k5 2 h11.2 h16 h24 h35 h6 hh3 hh4)
      ·rcases lt_or_ge D (2) with hh5|hh5
       ·exact False.elim (FQ.f11 _k10 6 bad h0 h1 h16 h20.1 h24 h25 h34 h4 h6 h9 hh5)
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·rcases lt_or_ge n (3) with hh7|hh7
         ·exact False.elim (FQ.f11 _k10 7 bad h0 h1 h16 h20.1 h24 h34 h4 h6 h9 hh5 hh7)
         ·exact False.elim (FQ.f12 _k11 12 bad h0 h1 h11.1 h20.1 h34 h4 h6 h9 hh4 hh5 hh6 hh7)
        ·exact False.elim (FQ.f11 _k10 8 bad h0 h1 h20.1 h24 h34 h35 h4 h6 h9 hh5 hh6)
     ·exact False.elim (FQ.f11 _k10 9 bad h1 h16 h20.2 h24 h25 h34 h35 h4 h6 hh2 hh3)
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·exact False.elim (FQ.f3 _k2 0 h11.2 h6 h7 hh2)
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge r (1) with hh5|hh5
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·exact False.elim (FQ.f12 _k11 13 bad h0 h1 h11.1 h17.2 h20.1 h23 h25 h35 h9 hh2 hh5 hh6)
       ·exact False.elim (FQ.f13 _k12 13 bad h0 h1 h11.1 h17.1 h20.1 h23 h24 h25 h34 h9 hh2 hh5 hh6)
      ·rcases lt_or_ge g (9) with hh6|hh6
       ·rcases lt_or_ge D (4) with hh8|hh8
        ·rcases lt_or_ge k (0) with hh9|hh9
         ·exact False.elim (FQ.f10 _k9 4 bad h2 h20.1 h25 h3 h35 h6 h9 hh5 hh6 hh9)
         ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
          ·exact False.elim (FQ.f11 _k10 10 bad h1 h11.2 h16 h20.2 h23 h25 h35 h6 hh10 hh8 hh9)
          ·exact False.elim (FQ.f11 _k10 11 bad h0 h1 h11.1 h20.1 h23 h25 h35 h6 h9 hh10 hh6)
        ·rcases lt_or_ge k (1) with hh9|hh9
         ·rcases lt_or_ge i (1) with hh10|hh10
          ·exact False.elim (FQ.f6 _k5 3 h2 h20.1 h3 h9 hh10 hh5 hh9)
          ·exact False.elim (FQ.f10 _k9 5 bad h1 h20.1 h23 h35 h6 h9 hh10 hh5 hh6 hh8)
         ·exact False.elim (FQ.f10 _k9 6 bad h0 h1 h20.2 h23 h35 h6 hh5 hh6 hh8 hh9)
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact False.elim (FQ.f2 _k1 0 h17.2 hh6 hh7)
        ·rcases lt_or_ge n (8) with hh9|hh9
         ·exact False.elim (FQ.f12 _k11 14 bad h0 h1 h17.1 h20.1 h23 h24 h25 h34 h6 h9 hh7 hh9)
         ·rcases lt_or_ge D (8) with hh11|hh11
          ·rcases lt_or_ge k (0) with hh12|hh12
           ·exact False.elim (FQ.f6 _k5 4 h2 h20.1 h3 h4 h9 hh12 hh5)
           ·rcases lt_or_ge i (1) with hh13|hh13
            ·rcases lt_or_ge ((r-e)/2) (1) with hh14|hh14
             ·exact False.elim (FQ.f7 _k6 2 h11.2 h17.1 h25 h6 hh11 hh13 hh14 hh7)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f13 _k12 14 bad h0 h1 h11.1 h17.2 h20.1 h23 h25 h34 h6 h9 hh14 hh15 hh9)
              ·exact False.elim (FQ.f12 _k11 15 bad h0 h1 h17.1 h20.1 h23 h24 h25 h34 h6 h9 hh11 hh15)
            ·exact False.elim (FQ.f11 _k10 12 bad h1 h20.2 h23 h25 h34 h6 h9 hh11 hh12 hh13 hh9)
          ·rcases lt_or_ge k (0) with hh12|hh12
           ·exact False.elim (FQ.f6 _k5 4 h2 h20.1 h3 h4 h9 hh12 hh5)
           ·rcases lt_or_ge i (1) with hh13|hh13
            ·rcases lt_or_ge k (1) with hh14|hh14
             ·exact False.elim (FQ.f6 _k5 5 h2 h20.1 h3 h9 hh13 hh14 hh5)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f12 _k11 16 bad h0 h1 h17.2 h20.2 h23 h34 h6 hh11 hh14 hh15 hh5 hh9)
              ·exact False.elim (FQ.f12 _k11 17 bad h0 h1 h17.1 h20.2 h23 h24 h25 h34 h6 hh14 hh15 hh5)
            ·exact False.elim (FQ.f11 _k10 13 bad h1 h20.2 h23 h24 h25 h34 h6 hh11 hh12 hh13 hh5)
     ·rcases lt_or_ge ((r-e)/2) (1) with hh4|hh4
      ·exact False.elim (FQ.f3 _k2 2 h11.2 h23 h6 hh4)
      ·rcases lt_or_ge D (3) with hh5|hh5
       ·exact False.elim (FQ.f10 _k9 7 bad h0 h1 h16 h20.1 h25 h35 h4 h6 h9 hh5)
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·exact False.elim (FQ.f12 _k11 18 bad h0 h1 h11.1 h17.2 h20.1 h35 h4 h6 h9 hh4 hh5 hh7)
        ·rcases lt_or_ge k (3) with hh9|hh9
         ·rcases lt_or_ge v (1) with hh10|hh10
          ·rcases lt_or_ge D (7) with hh11|hh11
           ·exact False.elim (FQ.f12 _k11 19 bad h0 h1 h17.1 h20.1 h24 h25 h34 h6 h9 hh10 hh11 hh7)
           ·rcases lt_or_ge n (8) with hh13|hh13
            ·exact False.elim (FQ.f12 _k11 20 bad h0 h1 h17.1 h20.1 h24 h34 h6 h9 hh10 hh11 hh13 hh7)
            ·rcases lt_or_ge (g/8) (3) with hh14|hh14
             ·exact False.elim (FQ.f13 _k12 15 bad h0 h1 h11.1 h17.2 h20.1 h34 h6 h9 hh10 hh11 hh13 hh14 hh4)
             ·exact False.elim (FQ.f13 _k12 16 bad h0 h1 h11.1 h17.1 h20.1 h24 h25 h34 h6 h9 hh10 hh14 hh4)
          ·exact False.elim (FQ.f8 _k7 2 h11.1 h19 h2 h20.1 h4 h9 hh10 hh4 hh9)
         ·exact False.elim (FQ.f13 _k12 17 bad h0 h1 h11.1 h17.1 h20.2 h24 h25 h34 h4 h6 hh4 hh7 hh9)
 ·have h0: 0≤ i:=by clear * - ii;omega
  have h1: 0≤ i-b:=by clear * - bi;omega
  have h2: 0≤ b:=by clear * - bn;omega
  have h3: 0≤ v:=by clear * - vn;omega
  have h4: 0≤ 1-i-v:=by clear * - iv;omega
  have h6: 0≤ 1-e:=by clear * - eu;omega
  have h9: 0≤ 2*k-w-4*v+3*i-b:=by clear * - so;omega
  have h10: 0≤ a:=by clear * - an;omega
  have h11: 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)):=by clear * - er;omega
  have h12: 0≤ 2*u-z-k+r-w ∧ 0≤ -(2*u-z-k+r-w):=by clear * - ord zd4;omega
  have h13: 0≤ D+u-2*(u/2):=by clear * - lo;omega
  have h14: 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2):=by clear * - ii;omega
  have h15: 0≤ D+1:=by clear * - lo;omega
  have h16: 0≤ g-8:=by clear * - ge gd0;omega
  have h17: 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)):=by clear * - gd0;omega
  have h18: 0≤ z ∧ 0≤ -(z):=by clear * - zz;omega
  have h20: 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r):=by clear * - wm;omega
  have h21: 0≤ 2*r+i-4*v-w:=by clear * - wv;omega
  have h22: 0≤ 4*g+4*r-2*e+5*i+2-5*w:=by clear * - wp;omega
  have h23: 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a:=by clear * - va iv ii;omega
  have h27: 0≤ y+2:=by clear * - hl;omega
  have h28: 0≤ u-4*(u/4) ∧ 0≤ 3-u+4*(u/4):=by clear * - ii;omega
  have h29: 0≤ u-4*(u/4)-1 ∨ 0≤ y+1:=by clear * - hu1;omega
  have h30: 0≤ y ∨ 0≤ g-9 ∨ 0≤ -u ∨ 0≤ u-4*(u/4)-2 ∨ 0≤ 4*(u/4)-u:=by clear * - hs ge gd0;omega
  by_contra! bad64
  have bad: 0≤ -1-(2098*k+1902*r-4000*e-926*w-1123*g+6344*i-1384*b-4680*v+538*(2*D)+1560*y):=by clear * - bad64;omega
  rcases lt_or_ge (u/2) (1) with hh0|hh0
  ·exact False.elim (FQ.f14 _k13 3 bad h0 h10 h12.1 h14.2 h15 h16 h18.1 h2 h20.1 h27 h3 h6 h9 hh0)
  ·rcases lt_or_ge ((r-e)/2) (3) with hh1|hh1
   ·rcases lt_or_ge (u/4) (1) with hh2|hh2
    ·exact False.elim (FQ.f13 _k12 18 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h28.2 h3 h4 h6 h9 hh1 hh2)
    ·rcases lt_or_ge (u/4) (2) with hh3|hh3
     ·rcases h30 with h30|h30|h30|h30|h30
      ·rcases lt_or_ge k (5) with hh5|hh5
       ·exact False.elim (FQ.f11 _k10 14 bad h10 h15 h16 h2 h20.1 h21 h3 h30 h6 h9 hh5)
       ·exact False.elim (FQ.f12 _k11 21 bad h1 h10 h11.2 h15 h16 h20.1 h21 h3 h30 h6 hh1 hh5)
      ·exact False.elim (FQ.f8 _k7 3 h10 h11.2 h20.1 h21 h3 h30 h4 h6 hh1)
      ·exact False.elim (FQ.f2 _k1 1 h28.1 h30 hh2)
      ·rcases lt_or_ge (u/2) (3) with hh5|hh5
       ·exact False.elim (FQ.f3 _k2 5 h14.2 h30 hh2 hh5)
       ·exact False.elim (FQ.f15 _k14 1 bad h1 h10 h11.2 h12.2 h13 h14.1 h16 h18.2 h20.1 h21 h27 h3 h6 hh1 hh5)
      ·exact False.elim (FQ.f13 _k12 19 h10 h11.2 h12.1 h16 h18.1 h2 h20.1 h3 h30 h4 h6 h9 hh1 hh3)
     ·exact False.elim (FQ.f15 _k14 2 bad h1 h10 h11.2 h12.2 h15 h18.2 h20.1 h21 h22 h27 h28.1 h3 h6 hh1 hh3)
   ·rcases lt_or_ge k (5) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·exact False.elim (FQ.f14 _k13 4 bad h10 h12.2 h13 h16 h18.2 h2 h20.1 h27 h3 h6 h9 hh0 hh2 hh3)
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·exact False.elim (FQ.f15 _k14 3 bad h1 h11.1 h12.2 h13 h15 h17.2 h18.2 h27 h4 h6 h9 hh0 hh1 hh3 hh4)
      ·exact False.elim (FQ.f12 _k11 22 bad h10 h15 h17.1 h2 h20.1 h27 h3 h4 h6 h9 hh2 hh4)
    ·rcases h23 with h23|h23
     ·rcases lt_or_ge g (9) with hh4|hh4
      ·rcases lt_or_ge (u/2) (2) with hh5|hh5
       ·rcases lt_or_ge r (8) with hh6|hh6
        ·exact False.elim (FQ.f8 _k7 4 h10 h12.1 h14.2 h16 h18.1 h20.1 hh2 hh5 hh6)
        ·exact False.elim (FQ.f13 _k12 20 bad h0 h1 h12.1 h14.2 h15 h18.1 h23 h27 h6 hh2 hh4 hh5 hh6)
       ·rcases lt_or_ge (u/4) (1) with hh6|hh6
        ·exact False.elim (FQ.f3 _k2 6 h14.1 h28.2 hh5 hh6)
        ·rcases h29 with h29|h29
         ·rcases h30 with h30|h30|h30|h30|h30
          ·exact False.elim (FQ.f14 _k13 5 bad h0 h1 h11.1 h12.2 h13 h15 h18.2 h23 h30 h6 h9 hh1 hh4 hh5)
          ·exact False.elim (FQ.f1 _k0 2 h30 hh4)
          ·exact False.elim (FQ.f2 _k1 2 h14.1 h30 hh5)
          ·rcases lt_or_ge (u/2) (3) with hh9|hh9
           ·exact False.elim (FQ.f3 _k2 5 h14.2 h30 hh6 hh9)
           ·exact False.elim (FQ.f14 _k13 6 bad h0 h1 h11.1 h12.2 h13 h14.1 h18.2 h22 h23 h27 h6 hh1 hh4 hh9)
          ·exact False.elim (FQ.f2 _k1 3 h29 h30)
         ·rcases h30 with h30|h30|h30|h30|h30
          ·exact False.elim (FQ.f14 _k13 5 bad h0 h1 h11.1 h12.2 h13 h15 h18.2 h23 h30 h6 h9 hh1 hh4 hh5)
          ·exact False.elim (FQ.f1 _k0 2 h30 hh4)
          ·exact False.elim (FQ.f2 _k1 2 h14.1 h30 hh5)
          ·exact False.elim (FQ.f14 _k13 7 bad h0 h1 h11.1 h12.2 h15 h18.2 h22 h23 h29 h30 h6 hh1 hh4 hh6)
          ·rcases lt_or_ge (u/4) (2) with hh9|hh9
           ·exact False.elim (FQ.f15 _k14 4 bad h0 h1 h11.1 h12.2 h13 h18.2 h23 h29 h30 h6 h9 hh1 hh4 hh5 hh9)
           ·exact False.elim (FQ.f14 _k13 8 bad h0 h1 h11.1 h12.2 h15 h18.2 h22 h23 h28.1 h29 h6 hh1 hh4 hh9)
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exact False.elim (FQ.f2 _k1 0 h17.2 hh4 hh5)
       ·rcases lt_or_ge r (11) with hh6|hh6
        ·exact False.elim (FQ.f7 _k6 3 h10 h17.1 h20.1 h21 h3 h4 hh5 hh6)
        ·rcases lt_or_ge k (10) with hh8|hh8
         ·exact False.elim (FQ.f12 _k11 23 bad h10 h15 h17.1 h2 h20.1 h27 h3 h6 h9 hh5 hh6 hh8)
         ·rcases lt_or_ge (u/2) (5) with hh11|hh11
          ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
           ·exact False.elim (FQ.f11 _k10 15 h10 h11.2 h12.1 h14.2 h17.1 h18.1 h20.1 h6 hh11 hh12 hh5 hh8)
           ·exact False.elim (FQ.f15 _k14 5 bad h0 h1 h10 h11.1 h12.1 h14.2 h15 h18.1 h20.1 h27 h3 h6 h9 hh11 hh12)
          ·rcases lt_or_ge k (11) with hh13|hh13
           ·rcases lt_or_ge i (1) with hh14|hh14
            ·exact False.elim (FQ.f9 _k8 1 h12.2 h14.1 h18.2 h2 h3 h9 hh11 hh13 hh14 hh6)
            ·rcases lt_or_ge (g/8) (3) with hh15|hh15
             ·exact False.elim (FQ.f14 _k13 9 bad h12.2 h13 h17.2 h18.2 h22 h27 h3 h6 h9 hh11 hh13 hh14 hh15 hh6)
             ·exact False.elim (FQ.f12 _k11 24 bad h10 h15 h17.1 h2 h20.1 h27 h3 h4 h6 h9 hh13 hh15)
           ·rcases lt_or_ge e (1) with hh14|hh14
            ·exact False.elim (FQ.f11 _k10 16 bad h0 h1 h10 h15 h20.1 h21 h27 h3 h9 hh14 hh6)
            ·rcases lt_or_ge w (23) with hh15|hh15
             ·rcases lt_or_ge i (1) with hh16|hh16
              ·rcases lt_or_ge (u/2) (6) with hh17|hh17
               ·rcases lt_or_ge u (11) with hh18|hh18
                ·exact False.elim (FQ.f14 _k13 10 bad h0 h1 h10 h12.1 h13 h18.1 h20.1 h23 h27 h6 h9 hh11 hh13 hh18)
                ·rcases lt_or_ge g (17) with hh19|hh19
                 ·rcases lt_or_ge k (12) with hh20|hh20
                  ·exact False.elim (FQ.f8 _k7 5 h12.2 h18.2 h22 hh14 hh16 hh18 hh19 hh20 hh6)
                  ·exact False.elim (FQ.f13 _k12 21 bad h0 h1 h12.1 h14.2 h15 h18.1 h23 h27 h6 hh17 hh19 hh20 hh6)
                 ·exact False.elim (FQ.f13 _k12 22 bad h0 h1 h10 h12.2 h15 h18.2 h20.1 h23 h27 h6 hh15 hh18 hh19)
               ·exact False.elim (FQ.f14 _k13 11 bad h0 h1 h10 h12.2 h13 h14.1 h18.2 h20.1 h21 h22 h27 h6 hh15 hh17)
              ·exact False.elim (FQ.f11 _k10 17 bad h1 h10 h15 h20.1 h23 h27 h6 hh13 hh15 hh16 hh6)
             ·rcases lt_or_ge r (12) with hh16|hh16
              ·exact False.elim (FQ.f11 _k10 18 bad h1 h10 h15 h20.1 h21 h27 h3 h6 hh13 hh15 hh16)
              ·rcases lt_or_ge ((r-e)/2) (6) with hh17|hh17
               ·exact False.elim (FQ.f3 _k2 7 h11.2 h6 hh16 hh17)
               ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                ·exact False.elim (FQ.f12 _k11 25 bad h0 h1 h11.1 h15 h17.2 h23 h27 h6 h9 hh15 hh17 hh18)
                ·rcases lt_or_ge D (0) with hh19|hh19
                 ·rcases lt_or_ge g (27) with hh22|hh22
                  ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                   ·rcases lt_or_ge (u/2) (8) with hh24|hh24
                    ·exact False.elim (FQ.f15 _k14 6 bad h0 h10 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h27 h3 h6 h9 hh18 hh24)
                    ·exact False.elim (FQ.f15 _k14 7 bad h0 h1 h10 h12.2 h13 h17.2 h18.2 h20.1 h21 h22 h27 h6 hh19 hh23 hh24)
                   ·exact False.elim (FQ.f2 _k1 4 h17.1 hh22 hh23)
                  ·exact False.elim (FQ.f11 _k10 19 bad h0 h1 h10 h15 h20.1 h21 h22 h27 h6 h9 hh22)
                 ·exact False.elim (FQ.f12 _k11 26 bad h0 h1 h10 h17.1 h20.1 h21 h22 h27 h6 h9 hh18 hh19)
     ·rcases lt_or_ge (u/2) (2) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
       ·exact False.elim (FQ.f10 _k9 8 h11.2 h12.1 h14.2 h16 h18.1 h20.1 h23.1 h6 hh2 hh4 hh5)
       ·exact False.elim (FQ.f15 _k14 8 bad h0 h1 h11.1 h12.1 h14.2 h15 h18.1 h20.1 h23.1 h27 h3 h6 h9 hh4 hh5)
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·exact False.elim (FQ.f3 _k2 6 h14.1 h28.2 hh4 hh5)
       ·rcases h29 with h29|h29
        ·rcases lt_or_ge u (7) with hh7|hh7
         ·rcases lt_or_ge (u/2) (3) with hh9|hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·rcases h30 with h30|h30|h30|h30|h30
            ·exact False.elim (FQ.f16 _k15 0 bad h0 h1 h11.1 h12.1 h14.2 h15 h17.2 h18.1 h20.1 h23.1 h30 h6 h9 hh1 hh10 hh9)
            ·exact False.elim (FQ.f2 _k1 5 h17.2 h30 hh10)
            ·exact False.elim (FQ.f2 _k1 2 h14.1 h30 hh4)
            ·exact False.elim (FQ.f3 _k2 5 h14.2 h30 hh5 hh9)
            ·exact False.elim (FQ.f2 _k1 3 h29 h30)
           ·exact False.elim (FQ.f15 _k14 9 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh10 hh9)
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact False.elim (FQ.f16 _k15 1 bad h0 h1 h11.1 h12.2 h13 h14.1 h17.2 h18.2 h20.2 h21 h23.2 h27 h6 hh1 hh10 hh9)
           ·exact False.elim (FQ.f15 _k14 10 bad h0 h12.1 h13 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh10 hh7 hh9)
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact False.elim (FQ.f15 _k14 11 bad h0 h1 h11.1 h12.2 h15 h17.2 h18.2 h20.2 h21 h23.2 h27 h6 hh1 hh7 hh8)
          ·rcases lt_or_ge (u/2) (5) with hh11|hh11
           ·exact False.elim (FQ.f15 _k14 12 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh11 hh8)
           ·rcases lt_or_ge r (11) with hh13|hh13
            ·exact False.elim (FQ.f15 _k14 13 bad h1 h12.2 h13 h17.1 h18.2 h20.1 h22 h23.1 h27 h3 h4 h9 hh11 hh13 hh8)
            ·rcases lt_or_ge (u/2) (6) with hh14|hh14
             ·rcases lt_or_ge i (1) with hh15|hh15
              ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
               ·exact False.elim (FQ.f8 _k7 6 h11.2 h17.1 h20.1 h22 h23.1 h6 hh15 hh16 hh8)
               ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                ·exact False.elim (FQ.f16 _k15 2 bad h0 h1 h11.1 h12.2 h13 h17.2 h18.2 h20.2 h23.2 h27 h4 h6 h9 hh11 hh16 hh17)
                ·exact False.elim (FQ.f15 _k14 14 bad h0 h12.1 h14.2 h15 h17.1 h18.1 h2 h20.1 h23.1 h27 h3 h6 h9 hh14 hh17)
              ·exact False.elim (FQ.f14 _k13 12 bad h1 h12.1 h14.2 h15 h18.1 h20.1 h23.1 h27 h3 h6 h9 hh13 hh14 hh15)
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·exact False.elim (FQ.f15 _k14 15 bad h0 h1 h12.2 h13 h14.1 h17.2 h18.2 h20.1 h21 h22 h23.1 h27 h6 hh14 hh15)
              ·exact False.elim (FQ.f12 _k11 27 bad h0 h1 h15 h17.1 h20.1 h21 h22 h23.1 h27 h6 h9 hh15)
        ·rcases lt_or_ge u (5) with hh7|hh7
         ·exact False.elim (FQ.f15 _k14 16 bad h0 h1 h11.1 h12.1 h13 h18.1 h20.1 h23.1 h29 h3 h6 h9 hh1 hh4 hh7)
         ·rcases lt_or_ge g (9) with hh9|hh9
          ·rcases h30 with h30|h30|h30|h30|h30
           ·exact False.elim (FQ.f12 _k11 28 bad h0 h1 h11.1 h15 h20.1 h21 h23.1 h30 h6 h9 hh1 hh9)
           ·exact False.elim (FQ.f1 _k0 2 h30 hh9)
           ·exact False.elim (FQ.f1 _k0 3 h30 hh7)
           ·exact False.elim (FQ.f15 _k14 17 bad h0 h1 h11.1 h12.2 h15 h18.2 h20.2 h21 h23.2 h29 h30 h6 hh1 hh5 hh9)
           ·rcases lt_or_ge (u/4) (2) with hh11|hh11
            ·exact False.elim (FQ.f2 _k1 6 h30 hh11 hh7)
            ·exact False.elim (FQ.f15 _k14 18 bad h0 h1 h11.1 h12.2 h15 h18.2 h20.2 h21 h23.2 h28.1 h29 h6 hh1 hh11 hh9)
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact False.elim (FQ.f2 _k1 7 h17.2 hh10 hh9)
           ·rcases lt_or_ge ((r-e)/2) (6) with hh12|hh12
            ·exact False.elim (FQ.f13 _k12 23 bad h1 h11.2 h15 h17.1 h20.1 h21 h22 h23.1 h29 h6 h9 hh10 hh12)
            ·exact False.elim (FQ.f12 _k11 29 bad h0 h1 h11.1 h15 h20.1 h21 h22 h23.1 h29 h6 h9 hh12)
end ProximityPrize.SubmissionBinaryLower.T60

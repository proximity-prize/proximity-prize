import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
namespace _F113_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ft:=a (a (s (s (a (m 3 v5) (m 9 v7)) (m 5 v6)) (m 9 v0)) (m 3 v1)) (m 12 v2)
def fu:=a (a (s (s (a (m 3 v4) (m 9 v6)) (m 5 v5)) (m 9 v0)) (m 3 v1)) (m 12 v2)
def fv:=a (a (a (a (a (a (m 10140 v2) (m (-1116) (n v0))) (m 10916 (n v1))) (m 4635 v4)) (m 4046 v7)) (m 2965 (n v3))) (m 5224 (n v5))
def fw:=a (a (a (a (a (a (m 10012 v2) (m (-2040) (n v0))) (m 11065 (n v1))) (m 4823 v4)) (m 4468 v7)) (m 7857 (n v3))) (m 5177 (n v5))
def fx:=s (a (a (s (s (a (m 3 v3) (m 9 v5)) (m 5 v4)) (m 9 v0)) (m 3 v1)) (m 12 v2)) (m 16 v6)
def fy:=a (s v3 v4) v6
def fz:=s v4 v5
def br:=G v7 z1
def bI:=L z0 (m 2 v8)
def ba:=L z0 (s (a (s (s (m 2 v4) v5) (m 4 v1)) (m 3 v2)) v0)
def d6:=L z0 (s (n z1) (a (a (a fv (m 747 (m 2 v8))) (m 1768 v6)) (m 3281 v9)))
def cn:=L z0 (s v7 v3)
def g:=L z0 v0
def b:=L z0 v1
def W:=L z0 v6
def dj:=L z0 v9
def bq:=T v2 z1
def bJ:=T v4 z1
def b1:=G v2 z1
def b9:=L z0 (s (s z1 v2) v1)
def cE:=T v5 (k 2)
def dM:=G v5 (k 2)
def bU:=L z0 (m 2 v9)
def bV:=L z0 (n (s (a (s v4 v7) v5) (m 8 v8)))
def d:=L z0 (s z1 v3)
def e2:=L z0 (s (n z1) (a (a (a fv (m 747 (m 2 v9))) (m 1768 v6)) (m 3281 v10)))
def ea:=L z0 v10
def b7:=T v8 z1
def er:=L z0 (a (s (s v3 (m 2 v5)) v4) v2)
def eA:=L z0 (s (s (a (m 2 v2) v0) (m 4 v1)) v3)
def D:=L z0 (s (s z1 v0) v1)
def ch:=L z0 (s v5 (k 16))
def bm:=L z0 v4
def eP:=T v2 (k 11)
def d1:=L z0 (a (s (s v6 (m 2 v10)) v7) v4)
def d4:=L z0 (n (s fy (m 8 v9)))
def d5:=L z0 (n (s fz (m 2 v8)))
def I:=L z0 (s (a (s (s (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1)
def N:=L z0 (s z1 v5)
def c:=L z0 (s (s z1 v0) v2)
def d7:=L z0 (s v10 (k 16))
def e:=L z0 v2
def d8:=L z0 v7
def f9:=T v8 (k 6)
def d9:=T v9 (k 3)
def fa:=G v2 (k 11)
def bo:=G v6 (k 3)
def bB:=L z0 (n (s (s v2 v3) (m 2 v5)))
def bC:=L z0 (n (s v7 (k 16)))
def co:=L z0 (s (a (a (s (a (m 4 v7) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2)) (m 5 v4))
def cp:=L z0 (s (a (s v1 v2) v4) (m 8 v6))
def j:=T v0 z1
def bD:=T v1 (k 14)
def cq:=T v5 (k 6)
def fb:=G v3 (k 11)
def b8:=G v7 (k 3)
def fc:=L z0 (n (s (s v3 v4) (m 2 v6)))
def bE:=L z0 (n (s v8 (k 16)))
def cr:=L z0 (s (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2)) (m 5 v5))
def cs:=L z0 (s (a (s v2 v3) v5) (m 8 v7))
def bF:=T v2 (k 13)
def da:=T v6 (k 6)
def h:=G v0 z1
def bG:=G v3 (k 13)
def db:=G v4 (k 11)
def be:=L z0 (a (s z1 v10) (m 2 v7))
def ct:=L z0 (n (a (s (s v6 (m 2 v13)) v10) v4))
def cu:=L z0 (n (s fy (m 8 v12)))
def dc:=L z0 (n (s fz (m 2 v11)))
def cv:=L z0 (n (s v13 (k 16)))
def U:=L z0 (s (n z1) (a (a (a (a (a (a (a (a (a (m 10140 v0) (m (-1116) (n v1))) (m 10916 (n v2))) (m 4635 v3)) (m 4046 v4)) (m 2965 (n v5))) (m 5224 (n v6))) (m 747 (m 2 v7))) (m 1768 v8)) (m 3281 v9)))
def V:=L z0 (s v9 v5)
def l:=L z0 v8
def fd:=T v11 (k 6)
def dd:=T v12 (k 4)
def de:=L z0 (a (s (s v5 (m 2 v8)) v6) v4)
def df:=L z0 (n (s (a (s v3 v4) v5) (m 8 v7)))
def cw:=L z0 (s (a (s (s (m 2 v3) v5) (m 4 v2)) (m 3 v0)) v1)
def dg:=L z0 (s v8 (k 16))
def dh:=T v4 (k 13)
def bp:=T v7 (k 3)
def fe:=G v4 (k 19)
def ff:=L z0 (s (a (s (s (m 2 v3) v4) (m 4 v2)) (m 3 v0)) v1)
def fg:=T v3 (k 10)
def di:=G v6 (k 19)
def bf:=L z0 (m 2 v7)
def bH:=L z0 (n (s fy (m 8 v11)))
def dk:=L z0 (n (s fz (m 2 v10)))
def dl:=T v10 (k 7)
def fh:=T v11 (k 2)
def fi:=G v12 (k 2)
def dm:=G v4 (k 13)
def fj:=L z0 (s fy (m 8 v12))
def fk:=T v11 (k 7)
def bg:=T v7 z1
def dn:=L z0 (a (s (s v6 (m 2 v12)) v10) v4)
def fl:=L z0 (s v10 v2)
def dp:=L z0 (s v12 (k 16))
def i:=L z0 v5
def cx:=T v11 (k 3)
def dq:=G v6 (k 6)
def fm:=L z0 (a (s z1 v5) (m 2 v4))
def fo:=L z0 (n (a (s (s v3 (m 2 v8)) v5) v1))
def fp:=L z0 (s (a (s v0 v1) v3) (m 8 v7))
def fq:=L z0 (s (s v1 v2) (m 2 v6))
def fr:=T v0 (k 15)
def fs:=G v6 z1
def dr:=L z0 (a (s (s v5 (m 2 v9)) v7) v4)
def ds:=L z0 (n (s (a (s v3 v4) v5) (m 8 v8)))
def dt:=L z0 (s v7 (m 2 v6))
def du:=L z0 (s v9 (k 16))
def dv:=T v4 (k 14)
def dw:=T v8 (k 3)
def cy:=G v5 (k 6)
def dx:=L z0 (n (a (s (s v3 (m 2 v7)) v4) v1))
def dy:=L z0 (s (a (s v0 v1) v3) (m 8 v6))
def dz:=L z0 (s (s v1 v2) (m 2 v5))
def dA:=T v0 (k 14)
def cz:=T v4 (k 3)
def bK:=L z0 (s z1 v1)
def cA:=L z0 (s v1 (m 2 v0))
def bL:=G v4 (k 3)
def dB:=L z0 (a (s (s v3 (m 2 v5)) v4) v1)
def bM:=L z0 (s (a (a (s (a (m 4 v5) (m 4 v1)) (m 2 v2)) (m 5 v0)) (k 2)) (m 5 v3))
def cB:=T v1 (k 13)
def bN:=G v10 (k 6)
def cC:=G v11 (k 3)
def bO:=L z0 (s fy (m 8 v11))
def bP:=L z0 (s fz (m 2 v10))
def dC:=T v6 (k 24)
def dD:=G v4 (k 24)
def bQ:=L z0 (n (s v5 (k 16)))
def dE:=L z0 (s (a (a (s (a (m 4 v5) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2)) (m 5 v4))
def B:=L z0 v3
def dF:=T v8 (k 7)
def cD:=G v0 (k 3)
def bh:=L z0 (s z1 v0)
def bR:=G v7 (k 2)
def dG:=L z0 (a (s (s v6 (m 2 v11)) v8) v4)
def cF:=L z0 (n (s fy (m 8 v10)))
def dH:=L z0 (n (s fz (m 2 v9)))
def dI:=L z0 (s v11 (k 16))
def dJ:=L z0 (s v8 (m 2 v7))
def dK:=T v10 (k 3)
def dL:=T v9 (k 7)
def cG:=G v2 (k 13)
def cH:=T v5 (k 7)
def cI:=T v6 (k 25)
def dN:=G v4 (k 25)
def bs:=L z0 (n (s v6 (k 16)))
def bS:=L z0 (s (a (a (s (a (m 4 v6) (m 4 v2)) (m 2 v3)) (m 5 v0)) (k 2)) (m 5 v4))
def cJ:=G v10 (k 3)
def cK:=G v11 (k 7)
def dO:=L z0 (a (s (s v6 (m 2 v13)) v10) v4)
def bT:=L z0 (s fz (m 2 v11))
def dP:=L z0 (s v13 (k 16))
def dQ:=T v12 (k 3)
def dR:=L z0 (s v10 (m 2 v7))
def dS:=G v5 (k 7)
def dT:=L z0 (s (s v2 v3) (m 2 v5))
def dU:=G v6 (k 7)
def cL:=L z0 (s (s v3 v4) (m 2 v6))
def b2:=L z0 (m 2 v4)
def bt:=L z0 (n (s ft (m 16 v8)))
def x:=L z0 (s (a (s v6 v7) v0) (m 4 v2))
def cM:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 13905 v6) (m (-12957) v7)) (m (-4482) (s v7 (m 2 v4)))) (m 1896 v3)) (m 19125 v0)) (m 20601 v1)) (m (-9876) v2)) (m 13905 v5)))
def b3:=G v8 z1
def w:=L z0 (a (a (s (s (m 3 v6) (m 5 v7)) (m 2 v3)) (m 5 v0)) (k 2))
def o:=L z0 (a (s z1 v7) (m 2 v4))
def bi:=L z0 (s ft (m 16 v8))
def bu:=G v5 z1
def bW:=G v6 z0
def cN:=L z0 (s (a (s (s (m 2 v3) v4) (m 4 v1)) (m 3 v2)) v0)
def cO:=L z0 (s (a (s v3 v5) v4) (m 8 v6))
def bj:=T v3 z1
def dV:=L z0 (a v4 v2)
def cP:=L z0 (s (n z1) (a (a (a fw (m 359 (m 2 v9))) (m 1075 v6)) (m 0 v10)))
def bk:=T v8 z0
def dW:=T v3 z0
def dX:=G v4 z0
def b5:=G v1 z1
def dY:=L z0 (s (n z1) (a (a (a fw (m 359 (m 2 v8))) (m 1075 v6)) (m 0 v9)))
def M:=T v4 (k 2)
def dZ:=L z0 (a (s (s v2 (m 2 v5)) v3) v0)
def e0:=L z0 (n (s (s v0 v1) (m 2 v4)))
def e1:=T v2 (k 21)
def bX:=T v4 (k 6)
def b6:=L z0 (s (n z1) (a (a (a (a (a (a (a (a (a (m 10012 v0) (m (-2040) (n v1))) (m 11065 (n v2))) (m 4823 v3)) (m 4468 v4)) (m 7857 (n v5))) (m 5177 (n v6))) (m 359 (m 2 v7))) (m 1075 v8)) (m 0 v9)))
def e3:=T v10 (k 2)
def e4:=G v11 (k 2)
def e5:=T v3 (k 9)
def e6:=G v3 (k 9)
def e7:=T v6 (k 21)
def e8:=G v6 (k 21)
def cQ:=L z0 (n (a (s (s v6 (m 2 v12)) v10) v4))
def cR:=L z0 (n (s v12 (k 16)))
def e9:=G v3 (k 22)
def cS:=L z0 (n (s (s v1 v2) (m 2 v4)))
def bY:=L z0 (s z1 v2)
def eb:=L z0 (s fy (m 8 v10))
def ec:=T v6 (k 23)
def ed:=G v4 (k 23)
def ee:=G v2 (k 22)
def ef:=L z0 (a (s z1 v4) (m 2 v3))
def eg:=L z0 (n (a (s (s v2 (m 2 v6)) v4) v0))
def eh:=L z0 (s (s v0 v1) (m 2 v5))
def ei:=G v3 (k 23)
def cT:=L z0 (n (s v4 (k 16)))
def ej:=L z0 (s (a (a (s (a (m 4 v4) (m 4 v1)) (m 2 v2)) (m 5 v0)) (k 2)) (m 5 v3))
def ek:=G v0 (k 13)
def el:=G v1 (k 23)
def em:=L z0 (a (s z1 v3) (m 2 v2))
def en:=L z0 (n (a (s (s v1 (m 2 v4)) v3) v0))
def bZ:=T v2 (k 2)
def cU:=G v5 (k 3)
def eo:=L z0 (s (a (s v1 v2) v4) (m 8 v5))
def ep:=G v3 (k 24)
def es:=T v4 (k 7)
def et:=G v11 (k 6)
def bb:=L z0 (n v2)
def eu:=G v6 (k 25)
def ev:=L z0 (n (a (s (s v6 (m 2 v11)) v10) v4))
def ew:=L z0 (n (s v11 (k 16)))
def ey:=L z0 (s (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v5)) (m 5 v0)) (k 2)) (m 5 v6))
def f:=L z0 (s (n z1) (a (a (a (a (a (a (a (m 14467 v6) (m (-14439) v7)) (m (-2154) (s v7 (m 2 v4)))) (m (-47142) v3)) (m 16665 v0)) (m 26709 v1)) (m (-8514) v2)) (m 14469 v5)))
def ez:=T v8 (n z1)
def bc:=L z0 (n fx)
def ca:=T v6 z0
def bv:=L z0 (n (s (s v6 v3) (m 2 v8)))
def bl:=G v8 z0
def bw:=L z0 (n (s (s v5 v3) (m 2 v7)))
def cb:=L z0 (s fu (m 16 v8))
def eB:=L z0 (s (a (s v5 v6) v0) (m 4 v2))
def cV:=T v1 z1
def cc:=T v7 z0
def eC:=L z0 fx
def eD:=L z0 (s (a fz v0) (m 4 v2))
def cd:=L z0 (s v0 v1)
def eE:=T v5 z1
def bx:=G v4 z1
def ce:=L z0 (n (s fu (m 16 v8)))
def bz:=G v9 z1
def t:=L z0 (s ft (m 16 v9))
def bd:=G v4 (k 2)
def cf:=L z0 (s v7 v2)
def cg:=G v3 z1
def cW:=G v7 z0
def cX:=L z0 (s (s v5 v3) (m 2 v7))
def eF:=L z0 (s v6 v2)
def bA:=T v6 z1
def ci:=G v3 (k 2)
def b4:=G v9 z0
def q:=L z0 (s (s v6 v3) (m 2 v8))
def eG:=L z0 (a (a (s (s (m 3 v2) (m 5 v3)) (m 2 v1)) (m 5 v0)) (k 2))
def cj:=L z0 (a (a (s (s (m 3 v3) (m 5 v4)) (m 2 v2)) (m 5 v0)) (k 2))
def eH:=L z0 (n (s (s v3 v2) (m 2 v5)))
def eI:=T v5 z0
def eJ:=T v6 (k 2)
def ck:=T v7 (k 2)
def eK:=T v3 (k 2)
def eL:=L z0 (s (s v1 v0) (m 2 v2))
def eM:=T v1 (k 2)
def cY:=G v1 (k 2)
def cl:=L z0 (n (s (s v1 v0) (m 2 v2)))
def eN:=G v6 (k 2)
def cZ:=T v4 (k 4)
def eO:=L z0 (a (a (s (s (m 3 v3) (m 5 v4)) (m 2 v1)) (m 5 v0)) (k 2))
def eQ:=L z0 (s v4 (m 2 v2))
def d0:=T v3 (k 4)
def eR:=L z0 (s (a (s v2 v3) v0) (m 4 v1))
def eS:=L z0 (s v3 v1)
def eT:=T v2 (k 4)
def eU:=G v1 (k 4)
def bn:=G v8 (k 2)
def eV:=L z0 (a (s z1 v1) (m 2 v0))
def eW:=G v0 (k 2)
def eX:=G v1 (k 6)
def eY:=T v2 (k 3)
def cm:=G v8 (k 3)
def eZ:=L z0 (n (s ft (m 16 v9)))
def d2:=L z0 (s v7 (m 2 v4))
def f0:=T v8 (k 4)
def f1:=T v9 z1
def d3:=G v8 (k 4)
def f2:=G v9 (n z1)
def f3:=L z0 (n (s fu (m 16 v7)))
def f4:=L z0 (s v6 (m 2 v3))
def f5:=T v7 (k 5)
def f6:=G v6 (k 5)
def f7:=T v7 (k 4)
def f8:=G v7 (k 5)
def r:Int:=4823
def y:Int:=12240
def z:Int:=66390
def A:Int:=77168
def J:Int:=38582
def b0:Int:=77164
@[reducible] def c0:List FQ.C:=[p [cD,bh] [1,1],p [eW,bh] [1,1]]
@[reducible] def c1:List FQ.C:=[p [h,bK,cA] [2,1,1],p [cD,bK,cA] [2,1,1],p [cY,eV,j] [1,1,2]]
@[reducible] def c2:List FQ.C:=[p [b1,eL,g,eM] [2,1,1,1],p [cY,cl,bh,bq] [1,1,1,2],p [eU,cl,bh,bZ] [1,1,1,2],p [eX,cl,bh,eY] [1,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [b5,cg,eG,j,bZ] [2,5,1,5,3],p [b5,eR,eS,j,eT] [5,1,1,1,1]]
@[reducible] def c4:List FQ.C:=[p [fe,ff,b,e,j,fg] [1,1,1,4,3,2],p [ei,cT,ej,e,j,cB] [5,4,1,2,5,4],p [ek,el,em,en,cT,bZ] [1,1,1,1,2,2],p [b1,bd,cj,D,b,eK] [2,5,1,5,5,3],p [b5,b1,eO,eQ,j,d0] [2,10,1,5,5,3],p [b1,bL,cj,D,b,d0] [2,5,1,5,5,3]]
@[reducible] def c5:List FQ.C:=[p [er,eA,D,ch,b,bm,eP] [1,1,1,2,5,1,3],p [bL,dB,bM,ch,e,j,cB] [5,5,1,6,2,5,9],p [dD,bQ,dE,D,b,B,bF] [5,4,1,5,5,2,4],p [dZ,e0,bK,ch,B,e1,bX] [1,1,1,2,1,1,2],p [e9,cS,bQ,bM,bY,j,bX] [5,4,4,1,2,5,8],p [ep,cS,bQ,bM,bY,j,es] [5,4,4,1,2,5,8],p [bx,cj,eH,bY,D,b,eI] [5,1,3,1,5,5,6]]
@[reducible] def c6:List FQ.C:=[p [dN,bB,bs,bS,d,D,b,cH] [5,4,4,1,2,5,5,8],p [bu,bW,cN,cO,g,b,bq,bj] [1,8,1,1,1,4,3,3],p [bu,bW,cN,cO,b9,g,b,dW] [1,8,1,1,3,1,7,3],p [ed,bB,bs,bS,d,D,b,cq] [5,4,4,1,2,5,5,8],p [ee,cy,ef,eg,bs,eh,b,bj] [1,2,1,1,2,1,1,2],p [cG,cU,bs,bS,eo,B,j,bD] [1,40,4,1,5,2,5,5],p [bc,c,b,e,B,i,M,ca] [1,9,3,21,3,9,5,16],p [b5,bW,eC,eD,cd,e,bj,eE] [1,16,1,5,4,8,3,4],p [ci,bc,b,e,i,j,M,bA] [3,1,3,12,9,9,5,16],p [ci,bu,bc,c,b,e,M,bA] [3,9,1,9,3,21,5,16],p [bc,b,e,B,i,j,cZ,ca] [1,3,12,3,9,9,5,16],p [cU,bc,b,e,B,j,bX,bA] [9,1,3,12,3,9,5,16],p [bu,bc,c,b,e,B,cZ,ca] [9,1,9,3,21,3,5,16]]
@[reducible] def c7:List FQ.C:=[p [fa,bo,bB,bC,co,cp,j,bD,cq] [3,40,2,4,1,5,5,5,4],p [cy,bo,dx,bC,dy,dz,e,dA,cz] [4,8,1,2,1,2,2,1,1],p [cG,bo,bB,bC,co,cp,j,bD,cH] [3,40,2,4,1,5,5,5,4],p [dS,bo,bC,co,cp,dT,B,j,bD] [2,40,4,1,5,1,3,5,5],p [ci,f3,c,f4,b,e,bm,cq,bg] [18,1,9,9,3,21,3,5,16]]
@[reducible] def c8:List FQ.C:=[p [fb,b8,fc,bE,cr,cs,D,b,bF,da] [3,40,2,4,1,5,5,5,5,4],p [de,df,cw,c,dg,b,e,W,dh,bp] [3,2,1,3,6,1,7,3,5,16],p [dq,b8,fm,fo,bE,fp,fq,e,fr,bJ] [4,8,1,1,2,1,2,2,1,2],p [bo,de,df,cw,c,dg,b,e,dh,bp] [3,3,2,1,3,6,1,7,5,16],p [dU,b8,bE,cr,cs,D,cL,b,bm,bF] [2,40,4,1,5,5,1,5,3,5],p [dq,b8,bE,cr,cs,D,cL,b,bm,bF] [2,40,4,1,5,5,1,5,3,5],p [bl,bw,cb,eB,d,e,cV,M,cc] [16,4,1,9,4,24,3,3,8],p [b5,bx,ce,bw,d,c,e,W,cc,b7] [3,3,1,5,5,9,21,9,10,16],p [bd,ce,bw,d,c,b,e,W,cc,b7] [3,1,5,5,9,3,21,9,10,16],p [cg,cW,bl,cb,cX,cd,eF,g,M,bA] [5,10,16,1,5,3,12,6,3,21],p [h,cg,cW,bl,cb,c,cX,cV,M,eJ] [21,5,10,16,1,12,5,3,3,9],p [f6,ce,bw,d,c,b,e,bm,f7,b7] [9,1,5,5,9,3,21,3,10,16]]
@[reducible] def c9:List FQ.C:=[p [br,bI,ba,d6,cn,g,b,W,dj,bq,bJ] [1081,747,5224,1,2965,6340,9980,1768,3281,5532,5813],p [b1,br,bI,ba,d6,b9,cn,g,W,dj,cE] [9667,2162,1494,4635,2,3292,5930,6867,3536,6562,5813],p [fs,dr,ds,cw,c,dt,du,b,e,dv,dw] [6,3,2,1,3,3,6,1,7,5,16],p [b5,bI,ba,d,dY,b9,cn,g,W,M] [15162,359,5177,3389,1,5519,4468,7217,1075,5531],p [bd,eZ,bv,d,d2,b,e,i,j,f0,f1] [18,1,5,5,9,3,12,3,9,10,16]]
@[reducible] def c10:List FQ.C:=[p [dM,bU,bV,ba,d,e2,b9,g,b,ea,W,b7] [6325,1494,8092,8681,5930,2,5763,10913,18655,6562,3536,64736],p [d1,d4,d5,I,N,c,d7,b,e,d8,f9,d9] [3,2,5,1,5,3,6,1,7,3,10,16],p [b8,d1,d4,d5,I,N,c,d7,b,e,dF,d9] [3,3,2,5,1,5,3,6,1,7,10,16],p [b2,bt,x,cM,g,b,e,B,i,b7] [8964,1767,18975,2,3372,46503,77352,3792,33111,28272],p [b3,w,o,bi,x,cM,g,b,B,i] [102864,11910,8964,6429,24225,2,12336,21915,27612,8523],p [b1,dV,bU,bV,ba,d,cP,b9,g,W,bk] [8241,7873,359,4468,709,7857,1,8229,2749,1075,35744],p [b1,dX,bU,bV,ba,d,cP,b9,g,W,b7] [16114,7873,359,4468,709,7857,1,8229,2749,1075,35744],p [di,bf,cF,I,N,b6,c,b,e,l,e3] [7873,718,8936,9291,15714,2,7849,13371,22883,2150,71488],p [h,bN,e6,bf,N,b6,c,bP,b,l,e7] [21077,8936,r,359,3389,1,11065,4468,2040,1075,5177],p [h,cJ,db,bf,eb,N,b6,c,b,l,ec] [21077,38584,9291,359,r,7857,1,11065,2040,1075,10000],p [b2,bt,d,f,c,b,e,i,d8,ez] [10770,14467,235710,5,46878,176946,177912,115746,47238,231472],p [b2,bv,x,f,g,b,e,i,bj,b7] [2154,2126,16593,1,72,26709,57858,14469,49268,4252],p [bz,w,b2,bv,t,x,f,cd,cE,bg,bk] [6888416,373803,30156,87618,430526,1321377,14,917652,1089012,916644,175236],p [bz,w,b2,bv,t,x,d,f,cf,b,bk] [154336,17397,4308,8186,9646,33159,67676,2,144,24480,16372],p [b3,w,b2,bi,x,d,f,g,b,bg] [463008,43969,12924,28938,99585,194914,6,41002,73440,40570],p [h,bl,b4,b2,t,d,f,q,cf,b,bg] [60072,b0,A,2154,r,8560,1,J,z,y,126390],p [h,b5,bl,b4,o,t,d,f,c,q,ck] [126462,y,b0,A,2154,r,8560,1,z,J,57846],p [h,b3,w,o,bi,x,d,f,b,ck] [41002,463008,43969,12924,28938,99585,194914,6,73440,27646]]
@[reducible] def c11:List FQ.C:=[p [eN,w,o,x,f,g,b,i,bj] [49522,24621,21540,21285,10,22260,267090,144690,422178],p [b3,b4,o,t,d,f,q,g,b,bq,bJ] [b0,A,60000,r,8560,1,J,60072,y,z,115692],p [bn,o,x,d,f,q,g,b,i,ck] [49354,4308,4257,69607,2,24677,29073,53418,28938,24621],p [bx,bR,bt,d,f,b,e,i,j,bk] [21540,47238,14467,235710,5,176946,131034,115746,46878,231472],p [bx,bn,b4,bb,t,d,f,q,g,b,bp] [4308,b0,A,z,r,8560,1,J,60072,y,60000],p [b3,w,o,bi,x,d,f,g,b,da] [771680,82497,21540,48230,165975,306426,10,22260,122400,27646],p [cm,b4,o,bb,t,d,f,q,g,b,M] [b0,A,60000,z,r,8560,1,J,60072,y,115692],p [bd,cm,bz,w,bb,t,d,f,q,g,b] [4308,5164,A,12000,z,r,20560,1,2582,72,y],p [d3,o,bb,d,f,q,g,b,i,cz] [28934,16593,8514,32675,1,14467,16665,26709,14469,28878],p [bL,w,x,d,f,d2,b,i,j] [99044,24677,12771,233498,6,36598,160254,86814,36166],p [h,b3,f2,b2,t,d,f,q,cf,b,bg] [60072,b0,A,2154,r,8560,1,J,z,y,126390],p [h,b3,b4,o,t,d,f,c,q,b,bp] [126462,b0,A,2154,r,8560,1,z,J,y,57846],p [h,bn,o,d,f,c,q,b,i,bp] [25179,28934,2154,32675,1,8514,14467,26709,14469,14439],p [b8,o,bt,d,f,c,b,e,i,bk] [58008,10770,14467,235710,5,46878,176946,177912,115746,231472],p [h,bn,b4,o,t,d,f,c,q,b,M] [126462,b0,A,60000,r,8560,1,z,J,y,115692],p [h,bd,bn,bz,w,t,d,f,c,q,b] [66462,4308,5164,A,12000,r,20560,1,z,2582,y],p [h,bd,cm,b4,t,d,f,c,q,b,f5] [126462,4308,b0,A,r,8560,1,z,J,y,60000],p [h,f8,b3,w,o,bi,d,f,c,b] [186476,19372,231504,J,6462,14469,64262,3,199170,36720]]
@[reducible] def c12:List FQ.C:=[p [h,d3,w,o,d,f,c,q,b,i] [53700,58036,14439,10770,177814,5,42570,29018,133545,72345]]
@[reducible] def c13:List FQ.C:=[p [di,bf,bH,dk,I,U,c,V,b,e,l,dl,fh] [7273,1494,8724,632,8997,2,6711,6562,11229,20867,3536,1264,69792],p [h,bN,cC,br,bO,U,c,bP,V,b,i,l,dC] [21056,17362,37080,1494,4635,1,10916,8681,3281,1116,8997,1768,9859],p [bR,dG,cF,dH,I,N,c,dI,dJ,b,e,dK,dL] [6,3,2,5,1,5,3,6,3,1,7,16,10],p [h,cC,dm,bR,dk,bO,U,c,V,b,l,dl,cI] [21056,37080,8997,1494,316,4635,1,10916,3281,1116,1768,632,9859],p [bN,e4,bf,I,bO,b6,c,bP,b,e,l,e5] [15714,27112,359,8566,3389,1,15686,7857,10606,38885,1075,15698],p [h,bG,eu,be,ev,ew,bb,ey,N,b6,b,l] [15913,19292,4863,1436,1436,22180,44260,4827,21774,4,8160,4300]]
@[reducible] def c14:List FQ.C:=[p [b1,dn,bf,bH,I,U,c,fl,dp,V,b,i,l,cx] [6165,1265,747,2781,3708,1,984,1265,2530,3281,4824,316,1768,22248],p [b8,dn,bH,I,U,c,dR,dp,V,b,e,i,l,cx] [4024,1265,2781,3708,1,984,1265,2530,3281,4824,4900,316,1768,22248],p [e8,be,cQ,bH,cR,I,N,b6,c,b,e,l,cx] [4834,359,359,4827,718,4825,7857,1,4463,6865,12698,1075,38616],p [h,et,bG,be,cQ,cR,bb,N,b6,bT,b,l,cI] [10012,9654,r,359,359,718,11065,3030,1,4827,2040,1075,4818]]
@[reducible] def c15:List FQ.C:=[p [h,bG,db,be,ct,cu,dc,cv,U,c,V,b,l,fd,dd] [21056,9112,632,747,747,4477,316,1494,1,10916,3281,1116,1768,632,35816],p [h,fi,dm,be,ct,dc,cv,fj,U,V,b,l,fk,bq,bg] [10140,37080,18856,9859,9859,316,19718,4635,1,3281,1116,1768,632,10916,18224],p [cJ,cK,br,dO,cu,I,U,bT,dP,V,b,e,i,l,dQ] [281,3280,1494,281,2125,3380,1,1640,562,3281,4496,2604,1956,1768,17000],p [h,cK,bG,be,ct,cu,cv,U,c,bT,V,b,i,l,dd] [21056,632,9112,747,747,4477,1494,1,10916,316,3281,1116,632,1768,35816]]
end _F113_0
private theorem _k0:FQ.allOk 1 _F113_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F113_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F113_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F113_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F113_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F113_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F113_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F113_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F113_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F113_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F113_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 11 _F113_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 11 _F113_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 12 _F113_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 13 _F113_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 14 _F113_0.c15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower


section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
/- At level sixteen keep a second valuation inequality before discarding the motion. -/
def ledgerF65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤600496274*(nLow-nOne)+300248277*nOne-281846351*nThree+100000200*(degK/2)+132931248*degU-232930848*degY-48721459*(524288+zDen-degR)+31234555*(zDen+degY/4)+160425736*degY-89588448*(524288+zDen)+16708008*zDen+9382748*(-16)+1735250*(6*(4*zDen+degY)+2*max 0 (8*zDen+2*degK-4*degU-4*degR))
def ledgerA65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (31000≤degY ∧ 0≤264288188*(nLow-nOne)+233669929*nOne-220202540*nThree+100000200*(degK/2)+81986003*degU-181985603*degY-26772174*(524288+zDen-degR)+24906545*(zDen+degY/4)+50*degY-75309354*(524288+zDen)+13036010*zDen+7302174*(-16)+4503587*(2*zDen+degY/4)+2172663*(8*zDen+5*degY/2)) ∨
 (degY≤11215 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*degY-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2)) ∨
 (11215≤degY ∧ degY≤31000 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*((2097152+133*degY)/320)-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2))
def ledgerP65 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop:=
 0≤560588055*(nLow-nOne)+280249196*nOne-263977135*nThree+100000200*(degK/2)+118268338*degU-218267938*degY-71822490*(524288+zDen-degR)+5514864*a65+17966444*(zDen+degY/4)+160792812*degY-57733685*(524288+zDen)+15812170*zDen+5450237*(-16)+3166738*(2*zDen+degY/4)+4405429*(4*zDen+5*degY/2+max 0 (8*zDen+2*degK-4*degU-4*degR))
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m1 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m0 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
inductive DirectCaps67 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def Predicate0 (x:ℕ → ℚ):Prop:=((x 4)≥(0:ℚ))
def Predicate1 (x:ℕ → ℚ):Prop:=((x 5)≥(0:ℚ))
def Predicate2 (x:ℕ → ℚ):Prop:=((x 6)≥(0:ℚ))
def Predicate3 (x:ℕ → ℚ):Prop:=((x 7)≥(0:ℚ))
def Predicate4 (x:ℕ → ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))≤(75001:ℚ))
def Predicate5 (x:ℕ → ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def Predicate6 (x:ℕ → ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def Predicate7 (x:ℕ → ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def Predicate8 (x:ℕ → ℚ):Prop:=((x 12)≥(0:ℚ))
def Predicate9 (x:ℕ → ℚ):Prop:=((x 8)≤(x 1))
def Predicate10 (x:ℕ → ℚ):Prop:=(((x 9)+(2:ℚ))≤(x 1))
def Predicate11 (x:ℕ → ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))≤((2:ℚ)*(x 1)))
def Predicate12 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))≤((2:ℚ)*(x 1)))
def Predicate13 (x:ℕ → ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def Predicate14 (x:ℕ → ℚ):Prop:=((x 19)≤(x 18))
def Predicate15 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))≤((x 8)+(x 9)))
def Predicate16 (x:ℕ → ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def Predicate17 (x:ℕ → ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))≤((9:ℚ)*(x 1)))
def Predicate18 (x:ℕ → ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))≤(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def Predicate20 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def Predicate24 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def Predicate30 (x:ℕ → ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))≤(0:ℚ))
def Predicate31 (x:ℕ → ℚ):Prop:=((x 16)≥(0:ℚ))
structure NativeRows (x:ℕ → ℚ):Prop where
 row0:Predicate0 x
 row1:Predicate1 x
 row2:Predicate2 x
 row3:Predicate3 x
 row4:Predicate4 x
 row5:Predicate5 x
 row6:Predicate6 x
 row7:Predicate7 x
 row8:Predicate8 x
 row9:Predicate9 x
 row10:Predicate10 x
 row11:Predicate11 x
 row12:Predicate12 x
 row13:Predicate13 x
 row14:Predicate14 x
 row15:Predicate15 x
 row16:Predicate16 x
 row17:Predicate17 x
 row18:Predicate18 x
 row30:Predicate30 x
 row31:Predicate31 x
def FirstPlaneUpper (x:ℕ → ℚ):Prop:=Predicate20 x∨Predicate24 x
def Predicate32 (x:ℕ→ℚ):=x 11≤ x 13+x 1-4
def Predicate33 (x:ℕ→ℚ):=x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x:ℕ→ℚ):=Predicate32 x∨Predicate33 x
def Predicate34 (x:ℕ→ℚ):Prop:=x 11≤ x 10
def Predicate35 (x:ℕ→ℚ):Prop:=x 11≤2*x 8+4*x 14
def PolarUpper (x:ℕ→ℚ):Prop:=Predicate34 x∨Predicate35 x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
def leadingObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def directObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def evenObjective47 (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def terminalPrices (x:ℕ → ℚ) (z:ℚ):Prop :=
 296041≤directObjective x z∨298360≤leadingObjective x z∨290683≤evenObjective47 x z
def qDegree (x:ℕ → ℚ):ℚ:=524288+(x 18-x 19)/2
def uDegree (x:ℕ → ℚ):ℚ:=x 17+x 15-x 19
def yDegree (x:ℕ → ℚ):ℚ:=x 15-2*x 19
def sRow (x:ℕ → ℚ):Prop :=
 4*x 6-2*x 5-3*x 4≤x 10+x 14-qDegree x
def smallRow (x:ℕ → ℚ):Prop :=
 8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
  2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)
def wall1RowI (x:ℕ → ℚ):Prop :=
 4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
  260*(x 4+x 5)+260*x 6)+127*yDegree x≤0
def wall1Correction (x:ℕ → ℚ):Prop :=
 qDegree x+2*yDegree x≤x 10/2+uDegree x+x 14+2*x 6+2*(x 4+x 5)
def wall1RowIII (x:ℕ → ℚ):Prop :=
 80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
  15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5≤0
def lossEven72 (x:ℕ → ℚ):Prop :=
 40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
  15*yDegree x-72*(x 4+x 5)+120*x 6≤0
def lossE (x:ℕ → ℚ):Prop :=
 44*(524288-x 14)+16*x 18-22*x 19 ≤
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DegreeRows (x:ℕ → ℚ):Prop where
 n0:terminalSmall.Predicate0 x
 n1:terminalSmall.Predicate1 x
 n3:terminalSmall.Predicate2 x
 p8:terminalSmall.Predicate8 x
 p9:terminalSmall.Predicate9 x
 p10:terminalSmall.Predicate10 x
 p11:terminalSmall.Predicate11 x
 p12:terminalSmall.Predicate12 x
 p13:terminalSmall.Predicate13 x
 p14:terminalSmall.Predicate14 x
 p15:terminalSmall.Predicate15 x
 p16:terminalSmall.Predicate16 x
 p17:terminalSmall.Predicate17 x
 odd:2*x 18+1≤x 15
 first:terminalSmall.FirstPlaneUpper x
 shifted:terminalSmall.ShiftedUpper x
 polar:terminalSmall.PolarUpper x
 s:sRow x
theorem cut_disjunction {x:ℕ → ℚ} (row:DegreeRows x) :
  x 11-x 13-x 1+7/2-x 12/2≤0 ∨
   (terminalSmall.Predicate33 x∧terminalSmall.Predicate35 x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0):=by
 have p8:=row.p8
 have p11:=row.p11
 have p12:=row.p12
 have p10:=row.p10
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 rcases row.shifted with c | c
 ·unfold terminalSmall.Predicate32 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate34 at p
   exact Or.inl (by linarith only[c,p,p11])
  ·refine Or.inr ⟨c,p, ?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.Predicate20 at f
    linarith only[p12,f]
   ·unfold terminalSmall.Predicate24 at f
    linarith only[p10,f]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
open ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Site (i b v K r e w:ℤ):Prop where
 ii:0 ≤ i
 bi:b ≤ i
 bn:0≤b
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 er:(r-e)%2=0
 rn:0 ≤ r
 k : -i≤K
 so:4*v-3*i+b≤2*K-w
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w≤ r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2 ∧
  (G=P∨(2*P≤ G∧2*G≤3*c)))
def gain (side:Bool) (j l:ℕ) (i b v K r e w G L a:ℤ):ℤ :=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ} {j l:ℕ} {side:Bool}
def Depth (l:ℕ) (G L t:ℤ):Prop :=
 (l=1 → -2≤ L∧(L<0 → t%4=2)) ∧
 (2≤ l → 32∣G∧t%4=0∧(0< G → -G≤8*L))
theorem pow_two_mod_three (j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero => decide
 | succ j ih =>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1∨(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem bad_log_of_powers (j l:ℕ) (G h u d:ℤ)
  (j3:3≤j) (hl:l+3≤j∨(j=3∧l=1))
  (he:h=(2:ℤ)^l) (hg:(2:ℤ)^j∣G) (g8:8≤G)
  (dl : -(u % 2)≤d) (bad:24*(h*d) < -G) :
  (8*(h*d) = -G∧G%3≠0∧(8*(h*u)≤9*G∨11*G≤8*(h*u))) ∨
   (16*(h*d) = -G∧G%3≠0∧(16*(h*u)≤21*G∨23*G≤16*(h*u))) ∨
   (h*d = -2∧(G=8∨G=16∨G=24∨G=32∨G=40)∧(h*u)%4=2):=by
 have hp:0<h:=by rw[he]; positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d = -1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at bad ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain ⟨q,hq⟩:=hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
   <;> ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1∨(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   have lo:1≤(2:ℤ)^k*q:=by
    by_contra! hn
    rw[eq] at g8
    have hh:=mul_nonpos_of_nonneg_of_nonpos (show 0≤8*h by positivity) (show (2:ℤ)^k*q≤0 by omega)
    omega
   have hi:(2:ℤ)^k*q<3:=by
    by_contra! hn
    have hh:=mul_le_mul_of_nonneg_left hn (show 0≤8*h by positivity)
    omega
   omega
  have branches:G=8*h∨G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases branches with gEq|gEq
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inl ⟨by omega,gmod, ?_⟩
   rw[gEq]
   have hu:u≤9∨11≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inr (Or.inl ⟨by omega,gmod, ?_⟩)
   rw[gEq]
   have hu:u≤21∨23≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem near_log_bound {h t C G a w r i d1 L:ℤ}
  (hp:0<h) (gdiv:2*h∣G) (hc:2*C ≤ r+i)
  (cn:0≤C) (d1n:0≤d1) (an:0≤a) (hw:w-G+h ≤ i)
  (log:h*(t-t%2)≤L)
  (order:min (a+2*G-w-r) (G+d1-C)≤h*t) :
  G-L ≤ r+i:=by
 have loss:=mul_le_mul_of_nonneg_left (show t%2≤1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at loss
 have ht:h*t-h≤L:=by linarith only[log,loss]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin,_⟩ | ⟨hmin,_⟩
 ·rw[hmin] at order
  linarith only[order,ht,hw,an]
 ·rw[hmin] at order
  by_cases ch:h≤C
  ·linarith only[order,ht,hc,d1n,ch]
  ·obtain ⟨k,ke⟩:=gdiv
   have te:2*k≤t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t≤2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke]; ring
    omega
   have te':2*k≤t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left te' hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke]; ring
   linarith only[hh,log,ee,hc,cn]
theorem depth_of_log (j l:ℕ) (G h u d z t:ℤ)
  (hl:l+3≤j∨(j=3∧l=1)) (he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G) (zd:(2:ℤ)^j∣z) (ord:h*u=z+t)
  (lo : -(u%2)≤ d):Depth l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3≤ j:=by omega
  have d32:(32:ℤ)∣G :=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he]; exact pow_dvd_pow 2 l2) _
  refine ⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have large:=Int.le_of_dvd gp div
  have dp : -1≤d:=by omega
  have hp:0<h:=by rw[he]; positivity
  linarith only[large,mul_le_mul_of_nonneg_left dp hp.le]
theorem away_log_bound {h z u y d:ℤ} (hp:0<h) (zd:2*h∣z)
  (ordEq:h*u=z+y) (log : -(u%2)≤d) :
  -y≤h*d∨y≤h*d:=by
 obtain ⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,← mul_assoc,show h*2=2*h by ring,← ke]; omega
 have hn : -h≤h*d:=by
  have d1 : -1≤d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0≤d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k ≤ -1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,← dy] at hh
   omega
  ·left
   have high:1≤u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,← dy] at hh
   omega
end AstraLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
def eighthGuard64 (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<289742000000
 ∧ 1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<294532000000
 ∧ (x 20+x 5≤43000 → 7296*(x 20+x 5)+320*x 1≤390120320 → 0≤-72274042-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6 → 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<315797000000) ∧
    (x 20+x 5≤35000 → 0≤841011498-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6 → 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<288307000000)
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open B6430Wall1R BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6
 cor:wall1Correction x
 op1:evenObjective47 x z<290683
 op2:leadingObjective x z<298360
 op3:directObjective x z<296041
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Plain53 (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1300*(2*x 4+x 5)≤315865000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤319150000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<296041
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<298360
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<290683
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem Core48.plain53 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z):Plain53 x z:=by
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 unfold wall1Correction qDegree uDegree yDegree at cor
 refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p13,p15,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p9,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p8,p9,p10,p13,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c3,c2]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p11,p13,p15,p16,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,p17,c1,c3,c2]
structure Density53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  more:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)
structure Residual53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  more:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))
structure Geometric53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  more:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure Weighted53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  more:Density53 x z∨Residual53 x z
structure Exposure53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  more:Weighted53 x z∨Geometric53 x z
end
end
section
structure Tight71 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19000
 den:205200≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)≤342400
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
structure Fits60 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤20400
 den:195350≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤106850+z
 width:2*x 1+4*(x 4+x 5)<3*z+32500
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4380000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤145000
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
theorem Tight71.relax {x:ℕ→ℚ} {z:ℚ} (p:Tight71 x z) (h:0≤x 6) : Fits60 x z :=
 ⟨p.low,p.high.trans (by norm_num),le_trans (by norm_num) p.den,p.area.trans (by norm_num),p.size,p.gap.trans (by linarith only),p.width.trans_le (by linarith only),p.range.trans (by norm_num),p.spread.trans (by linarith only),
  p.volume.trans (by norm_num),p.variation.trans_le (le_add_of_nonneg_right (by positivity)),p.close67⟩
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitFits60

section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
structure StableGuard63 (x:ℕ→ℚ) (z:ℚ):Prop where
 short41b:1000*x 1+1278*(2*x 4+x 5)≤315050000+1210*x 6
 wr72:1000*x 1+1275*(2*x 4+x 5)≤315140000+1200*x 6
 highPeak72:1000*x 1+1240*(2*x 4+x 5)≤316060000+1170*x 6
 short63:1000*x 1+1266*(2*x 4+x 5)≤315435000+1186*x 6
 cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<281528000000
 cross13:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<291088000000
 cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<288293000000
 cross18:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<291089000000
 crossCubic:620832000<2388*(x 4+x 5)+2796*z ∨
  1000000*x 1+2221727*x 4+1110712*x 5-1106960*x 6-110208*z<281316000000
 crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<284728000000
 cross22:1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z<289742000000
 crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<284048318548
 crossEven73:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<278163159959
 crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<286971664732
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStableGuard63



section UnitEvenSmall1663
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace AstraLog6430
open ProximityPrize.SubmissionBinaryLower
variable {P i b v kd r e w a G c:ℤ}

theorem evenLow16_70 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  11038*v-11472*i-0*b≤4829*kd+4204*r-5454*w-3354*e+967*(a-a%2)+1875*c+4038*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  have u20 : 0≤ (if 0<G then e else 0) := by clear * - en;split <;>omega
  by_contra! bad64
  have bad : 0≤ -1-((11472)*i+(0)*(-b)+(11038)*(-v)+(4829)*kd+(4204)*r+(3354)*(-e)+(5454)*(-w)+(967)*(2*(a/2))+(1875)*c+(4038)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u0,u11,u15,u17,u18,u19,u2,u20,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·linarith only[bad,hh1,hh2,hh3,u11,u17,u18,u2,u20,u3,u9]
     ·linarith only[bad,hh0,hh3,u11,u15,u17,u18,u2,u20,u3,u6,u9]
    ·linarith only[bad,hh0,hh2,u0,u11,u15,u17,u18,u2,u20,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u20,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u19 : 0≤ (if 0<G then e else 0)-e ∧ 0≤ -((if 0<G then e else 0)-e) := by clear * - ge en;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((11472)*i+(0)*(-b)+(11038)*(-v)+(4829)*kd+(4204)*r+(3354)*(-e)+(5454)*(-w)+(967)*(2*(a/2))+(1875)*c+(4038)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·linarith only[hh0,u10,u20,u21,u23,u3,u4]
  ·rcases lt_or_ge ((kd-r+w)/8) (4) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge kd (14) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh4|hh4
      ·linarith only[hh2,hh4,u10,u14,u15,u2,u20,u23,u3,u4,u6,u9]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh2,hh3,hh4,hh5,u14,u15,u22,u23]
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·linarith only[hh0,hh2,hh4,hh6,u14,u15,u22,u23,u3,u4]
        ·linarith only[bad,hh0,hh1,hh2,hh5,hh6,u11,u14,u15,u16,u19,u20,u23,u4]
     ·linarith only[bad,hh1,hh2,hh3,u0,u11,u13,u14,u15,u17,u19,u20,u23,u6]
    ·rcases lt_or_ge (a/2) (1) with hh3|hh3
     ·rcases lt_or_ge kd (15) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh5|hh5
       ·rcases lt_or_ge r (14) with hh6|hh6
        ·rcases lt_or_ge r (13) with hh7|hh7
         ·linarith only[hh5,hh7,u10,u15,u2,u20,u23,u3,u4,u9]
         ·rcases lt_or_ge ((r-e)/2) (7) with hh8|hh8
          ·rcases lt_or_ge kd (10) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·linarith only[hh10,hh6,hh9,u10,u2,u20,u23,u3,u9]
            ·rcases lt_or_ge kd (9) with hh11|hh11
             ·linarith only[bad,hh11,hh7,hh8,u11,u14,u17,u19,u2,u3,u4,u9]
             ·linarith only[bad,hh10,hh11,hh3,hh7,hh8,u11,u14,u16,u19,u20,u23,u4]
           ·linarith only[bad,hh5,hh6,hh8,hh9,u0,u11,u13,u14,u15,u17,u19,u20,u23]
          ·linarith only[hh6,hh8,u14,u5]
        ·linarith only[bad,hh3,hh5,hh6,u0,u11,u15,u16,u19,u2,u20,u23,u5,u9]
       ·linarith only[hh2,hh3,hh4,hh5,u14,u15,u16,u20,u23,u5]
      ·linarith only[bad,hh1,hh3,hh4,u0,u11,u15,u16,u19,u20,u21,u23,u5]
     ·rcases lt_or_ge w (23) with hh4|hh4
      ·rcases lt_or_ge kd (14) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·rcases lt_or_ge r (14) with hh7|hh7
         ·linarith only[hh3,hh6,hh7,u15,u16,u2,u20,u23,u3,u4,u9]
         ·linarith only[bad,hh3,hh6,hh7,u0,u11,u15,u19,u2,u3,u5,u9]
        ·linarith only[hh2,hh4,hh5,hh6,u14,u15,u5]
       ·rcases u12 with u12|u12
        ·linarith only[bad,hh2,hh3,hh4,hh5,u0,u11,u12,u14,u19,u5]
        ·linarith only[hh3,u12,u16]
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge r (13) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u22,u23,u5]
        ·rcases lt_or_ge (a/2) (2) with hh7|hh7
         ·linarith only[hh4,hh6,hh7,u16,u20,u23]
         ·rcases lt_or_ge ((r-e)/2) (7) with hh8|hh8
          ·rcases lt_or_ge w (24) with hh9|hh9
           ·rcases u12 with u12|u12
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·linarith only[hh11,hh4,hh5,hh8,u14,u15,u2,u3,u6,u9]
             ·linarith only[bad,hh11,hh6,hh7,hh8,hh9,u0,u11,u12,u14,u15,u19]
            ·linarith only[hh7,u12,u16]
           ·linarith only[hh5,hh8,hh9,u14,u22,u23,u6]
          ·rcases lt_or_ge (a/2) (3) with hh9|hh9
           ·rcases u12 with u12|u12
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·linarith only[hh11,hh4,hh5,hh9,u15,u16,u2,u20,u23,u3,u9]
             ·linarith only[bad,hh11,hh8,hh9,u0,u11,u12,u14,u15,u16,u19,u20,u23,u5]
            ·linarith only[hh7,u12,u16]
           ·rcases lt_or_ge kd (14) with hh10|hh10
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·linarith only[bad,hh11,hh4,hh5,hh9,u11,u15,u19,u2,u3,u5,u9]
             ·linarith only[hh10,hh11,hh5,hh8,u14,u15,u22,u23,u5]
            ·rcases u12 with u12|u12
             ·linarith only[bad,hh1,hh10,hh9,u0,u11,u12,u15,u16,u19,u20,u23,u5]
             ·linarith only[hh9,u12,u16]
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh7|hh7
         ·linarith only[bad,hh4,hh7,u11,u15,u16,u19,u2,u20,u23,u3,u4,u5,u9]
         ·linarith only[hh2,hh6,hh7,u14,u15,u22,u23,u3,u4,u5]
        ·linarith only[bad,hh1,hh3,hh5,hh6,u11,u15,u16,u19,u20,u23,u4,u5]
   ·linarith only[bad,hh1,u0,u11,u15,u16,u19,u20,u21,u22,u23,u4,u5]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤14487*y-12435*a-5802*(a%2)+4104*e+25371*i+14487*b-8280*v+14487*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((14487)*y+(-12435)*a+(-5802)*(a-2*(a/2))+(4104)*e+(25371)*i+(14487)*b+(-8280)*v+(14487)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((y-e)/2) (1) with hh0|hh0
  ·linarith only[bad,hh0,u0,u12,u13,u16,u2,u3,u5,u7]
  ·linarith only[bad,hh0,u0,u11,u12,u13,u15,u2,u5,u7]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]

theorem evenHigh16_70 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  410*v-365*i-70*b≤176*kd+163*r-189*w-287*e+13*(a-a%2)+39*c+0*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u8 : 0≤ kd+i := by clear * - kn;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  by_contra! bad64
  have bad : 0≤ -1-((365)*i+(-70)*(-b)+(410)*(-v)+(176)*kd+(163)*r+(287)*(-e)+(189)*(-w)+(13)*(2*(a/2))+(39)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·linarith only[bad,hh0,hh1,u11,u15,u17,u18,u19,u2,u9]
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh4|hh4
      ·linarith only[bad,hh4,u11,u15,u17,u18,u2,u6,u8,u9]
      ·linarith only[hh1,hh2,hh3,hh4,u15,u2,u3,u9]
     ·rcases lt_or_ge kd (0) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh5|hh5
       ·linarith only[bad,hh3,hh5,u11,u15,u17,u2,u4,u6,u8,u9]
       ·linarith only[hh1,hh4,hh5,u15,u2,u3,u4,u9]
      ·linarith only[bad,hh0,hh3,hh4,u11,u15,u17,u2,u4,u6,u9]
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·linarith only[bad,hh0,hh2,hh3,u0,u11,u15,u17,u2,u6,u9]
     ·rcases lt_or_ge kd (2) with hh4|hh4
      ·linarith only[bad,hh3,hh4,u11,u17,u18,u2,u4,u6,u9]
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·linarith only[bad,hh0,hh4,hh5,u0,u11,u13,u14,u15,u16,u2,u4,u6]
       ·linarith only[bad,hh0,hh3,hh5,u11,u14,u15,u17,u2,u6,u9]
  ·linarith only[bad,hh0,u0,u11,u13,u15,u16,u19,u2,u4,u6,u9]
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((365)*i+(-70)*(-b)+(410)*(-v)+(176)*kd+(163)*r+(287)*(-e)+(189)*(-w)+(13)*(2*(a/2))+(39)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge w (19) with hh0|hh0
  ·linarith only[bad,hh0,u0,u10,u11,u13,u17,u2,u20,u23,u6,u9]
  ·rcases lt_or_ge w (21) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·linarith only[hh1,hh2,u10,u14,u20,u23,u6]
    ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh3|hh3
     ·linarith only[bad,hh0,hh3,u11,u15,u17,u2,u3,u4,u6,u9]
     ·rcases lt_or_ge kd (10) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·linarith only[hh0,hh4,hh5,u2,u3,u9]
       ·rcases lt_or_ge kd (9) with hh6|hh6
        ·linarith only[bad,hh2,hh3,hh6,u11,u14,u15,u17,u2,u3,u4,u9]
        ·linarith only[bad,hh1,hh2,hh5,hh6,u11,u14,u17,u2,u4,u6]
      ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·linarith only[bad,hh4,hh5,hh6,u0,u11,u13,u14,u15,u17,u2,u20,u23,u6]
        ·linarith only[bad,hh1,hh2,hh6,u0,u11,u13,u14,u15,u16,u2,u21,u4]
       ·linarith only[bad,hh1,hh5,u0,u11,u14,u16,u2,u20,u23,u4,u6,u9]
   ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh2|hh2
    ·linarith only[bad,hh1,hh2,u11,u15,u16,u2,u20,u23,u3,u4,u6,u9]
    ·rcases lt_or_ge r (11) with hh3|hh3
     ·linarith only[hh3,u10,u20,u21,u23,u3,u4]
     ·rcases lt_or_ge a (1) with hh4|hh4
      ·linarith only[bad,hh2,hh3,hh4,u0,u11,u13,u15,u17,u2,u20,u23,u6]
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·linarith only[bad,hh2,hh4,hh5,u0,u11,u15,u17,u2,u20,u21,u23,u6]
       ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u22,u23,u6]
         ·rcases lt_or_ge w (23) with hh8|hh8
          ·linarith only[bad,hh2,hh3,hh7,hh8,u11,u15,u17,u2,u4,u6]
          ·linarith only[hh6,hh8,u14,u22,u23,u3,u4,u6]
        ·rcases lt_or_ge (a/2) (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u16,u20,u23,u5]
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·linarith only[bad,hh2,hh6,hh7,hh8,u0,u11,u14,u15,u2,u20,u21,u23,u5]
          ·rcases u12 with u12|u12
           ·rcases lt_or_ge w (23) with hh10|hh10
            ·linarith only[bad,hh10,hh2,hh6,hh7,hh8,u0,u11,u12,u14,u15,u2,u20,u23]
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge r (13) with hh12|hh12
              ·linarith only[hh10,hh11,hh12,hh8,u20,u22,u5]
              ·rcases lt_or_ge (a/2) (2) with hh13|hh13
               ·linarith only[hh10,hh12,hh13,u16,u20,u23]
               ·rcases lt_or_ge kd (14) with hh14|hh14
                ·linarith only[hh11,hh12,hh14,hh2,u15,u22,u23,u5]
                ·rcases lt_or_ge w (24) with hh15|hh15
                 ·linarith only[bad,hh12,hh13,hh14,hh15,u0,u11,u12,u2,u6]
                 ·rcases lt_or_ge ((r-e)/2) (7) with hh16|hh16
                  ·linarith only[hh11,hh15,hh16,u14,u22,u23,u6]
                  ·linarith only[bad,hh16,hh2,u0,u11,u12,u14,u15,u16,u2,u20,u22,u23,u6]
             ·rcases lt_or_ge kd (13) with hh12|hh12
              ·linarith only[hh12,hh2,hh6,u14,u15,u22,u23,u3,u4,u5]
              ·rcases lt_or_ge w (25) with hh13|hh13
               ·linarith only[bad,hh11,hh12,hh13,hh6,u11,u12,u14,u16,u2,u20,u23,u6]
               ·linarith only[bad,hh11,hh12,hh13,u11,u12,u16,u2,u20,u22,u23,u6]
           ·linarith only[hh8,u12]
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;linarith only[we,wp]
 have hy':y≥a-i+4*v:=by unfold y;linarith only[we,wu]
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤528*y-528*a-78*(a%2)-1722*e+606*i+948*b-348*v+528*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u1 : 0≤ i-b := by clear * - bi;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u8 : 0≤ a := by clear * - an;omega
  have u9 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - iv ii av;omega
  have u10 : 0≤ a-v := by clear * - an iv ii av;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((528)*y+(-528)*a+(-78)*(a-2*(a/2))+(-1722)*e+(606)*i+(948)*b+(-348)*v+(528)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (-1) with hh0|hh0
  ·linarith only[bad,hh0,u14,u16,u2,u3,u4,u6,u7,u8]
  ·rcases lt_or_ge y (2) with hh1|hh1
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh3|hh3
     ·linarith only[hh1,hh3,u14,u2,u3,u4,u7,u8]
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·linarith only[bad,hh2,hh4,u12,u13,u16,u2,u3,u7]
      ·rcases lt_or_ge ((y-e)/2) (0) with hh5|hh5
       ·rcases lt_or_ge d (2) with hh6|hh6
        ·rcases lt_or_ge b (1) with hh7|hh7
         ·linarith only[hh3,hh5,hh6,hh7,u12,u13,u14,u3,u6]
         ·rcases lt_or_ge d (1) with hh8|hh8
          ·linarith only[hh3,hh5,hh8,u1,u12,u13,u14,u3,u4,u6]
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·linarith only[hh5,hh7,hh8,hh9,u13,u14,u3,u4,u6,u8]
           ·linarith only[bad,hh5,hh6,hh9,u1,u11,u12,u13,u14,u15,u4]
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u13,u14,u2,u3,u4,u6,u8]
         ·linarith only[bad,hh5,hh7,u11,u12,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge a (1) with hh6|hh6
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·linarith only[hh3,hh4,hh5,hh6,hh7,u0,u1,u10,u13,u14]
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·linarith only[hh1,hh7,hh8,hh9,u14,u2,u3,u8]
           ·linarith only[bad,hh6,hh9,u0,u11,u12,u14,u16,u2,u6]
          ·linarith only[bad,hh3,hh5,hh6,hh8,u10,u13,u14,u16,u2,u6]
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·linarith only[hh1,hh4,hh6,hh7,u11]
         ·rcases lt_or_ge a (2) with hh8|hh8
          ·rcases lt_or_ge d (2) with hh9|hh9
           ·rcases lt_or_ge b (1) with hh10|hh10
            ·linarith only[hh10,hh3,hh4,hh5,hh7,hh8,hh9,u13,u14,u4]
            ·linarith only[bad,hh10,hh3,hh5,hh7,hh8,u13,u14,u15,u4,u6]
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·linarith only[hh1,hh10,hh6,hh9,u14,u2,u3,u4]
            ·linarith only[bad,hh10,hh7,hh8,u11,u12,u14,u15,u2,u6]
          ·linarith only[hh1,hh4,hh8,u11,u3,u4]
    ·linarith only[hh1,hh2,u13,u5]
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·linarith only[hh1,hh2,u13,u6]
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·linarith only[bad,hh1,hh3,u0,u11,u12,u15,u2,u7]
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge y (4) with hh5|hh5
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·linarith only[hh4,hh5,hh6,u14,u2,u3,u7,u8]
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·linarith only[bad,hh2,hh6,hh7,hh8,u0,u13,u14,u15,u2,u6]
          ·linarith only[hh4,hh5,hh8,u10,u12]
         ·linarith only[hh3,hh4,hh5,hh7,u11]
       ·rcases lt_or_ge ((y-e)/2) (2) with hh6|hh6
        ·linarith only[hh5,hh6,u13,u6]
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh7|hh7
         ·linarith only[bad,hh6,hh7,u0,u13,u14,u15,u2,u3,u6,u7]
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·linarith only[bad,hh6,hh7,hh8,u0,u12,u13,u14,u15,u2,u6]
          ·rcases lt_or_ge a (3) with hh9|hh9
           ·rcases u9 with u9|u9
            ·linarith only[bad,hh6,hh7,hh8,hh9,u0,u13,u14,u2,u6,u9]
            ·linarith only[hh8,u15,u9]
           ·rcases lt_or_ge y (6) with hh11|hh11
            ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
             ·linarith only[hh11,hh12,hh4,hh9,u14,u2,u3,u7]
             ·linarith only[bad,hh11,hh12,u0,u11,u12,u14,u15,u2,u6]
            ·rcases u9 with u9|u9
             ·rcases lt_or_ge ((y-e)/2) (3) with hh13|hh13
              ·linarith only[hh11,hh13,u13,u6]
              ·rcases lt_or_ge (a/2) (2) with hh14|hh14
               ·linarith only[bad,hh13,hh14,hh7,u0,u13,u14,u15,u2,u6,u9]
               ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh15|hh15
                ·rcases lt_or_ge y (8) with hh16|hh16
                 ·linarith only[hh14,hh15,hh16,hh4,u14,u15,u2,u3,u7]
                 ·linarith only[bad,hh14,hh15,hh16,u14,u2,u3,u6,u7]
                ·linarith only[bad,hh13,hh14,hh15,u11,u13,u14,u2,u6,u9]
             ·linarith only[hh9,u9]
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·linarith only[bad,hh0,hh2,hh4,hh5,u10,u13,u14,u16,u2,u6]
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·rcases lt_or_ge y (4) with hh7|hh7
         ·linarith only[hh5,hh6,hh7,u14,u2,u3,u4,u7]
         ·linarith only[bad,hh4,hh6,hh7,u14,u15,u2,u3,u6,u7]
        ·rcases lt_or_ge a (3) with hh7|hh7
         ·linarith only[bad,hh2,hh4,hh6,hh7,u13,u14,u15,u2,u4,u6]
         ·rcases lt_or_ge y (4) with hh8|hh8
          ·linarith only[hh3,hh7,hh8,u11,u3,u4]
          ·rcases lt_or_ge ((y-e)/2) (2) with hh9|hh9
           ·linarith only[hh8,hh9,u13,u6]
           ·rcases lt_or_ge (a/2) (2) with hh10|hh10
            ·linarith only[bad,hh10,hh4,hh6,hh9,u13,u14,u15,u2,u4,u6]
            ·rcases lt_or_ge y (6) with hh11|hh11
             ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
              ·linarith only[hh10,hh11,hh12,u14,u15,u2,u3,u4,u7]
              ·linarith only[bad,hh10,hh12,hh4,hh9,u11,u13,u14,u2,u4,u6]
             ·rcases lt_or_ge ((y-e)/2) (3) with hh12|hh12
              ·linarith only[hh11,hh12,u13,u6]
              ·rcases lt_or_ge a (5) with hh13|hh13
               ·linarith only[bad,hh10,hh12,hh13,hh4,hh6,u13,u14,u2,u4,u6]
               ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh14|hh14
                ·rcases lt_or_ge y (8) with hh15|hh15
                 ·linarith only[hh13,hh14,hh15,u14,u2,u3,u4,u7]
                 ·linarith only[bad,hh14,hh15,hh4,u14,u15,u2,u3,u6,u7]
                ·linarith only[bad,hh13,hh14,hh4,u11,u14,u15,u2,u4,u6]
 unfold y d at pos
 linarith only[so,we,pos,gc,gg]


end AstraLog6430
end UnitEvenSmall1663

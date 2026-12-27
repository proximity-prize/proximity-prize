import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F281_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gk:=m 4 (a (s v3 v4) v7)
def gl:=m 4 (a (s v0 v1) v2)
def gm:=a (a (a (a (a (a (a (m 29184 (s v0 v1)) (m 29184 v1)) (m (-78720) v2)) (m 18816 v3)) (m 20544 (s v4 v5))) (m (-39360) v6)) (m (-10368) (s v7 v5))) (m 856 v8)
def gn:=m 2 (k 128)
def go:=m (-2) (k 128)
def gp:=m 3 (k 128)
def gq:=m (-3) (k 128)
def gr:=s (m 4 v10) (m 2 (a v4 v0))
def gs:=m 2 v10
def gu:=m 4 (k 128)
def gv:=m 4 (s (s (a v14 gs) v7) v4)
def gw:=m 4 (s (s (a v15 gs) v7) v4)
def gx:=m 5 (k 128)
def gy:=m (-6) (k 128)
def gz:=n (k 128)
def gA:=s v4 v6
def gB:=s (a (a (s (m 2 v1) v2) z1) v3) v4
def eI:=L v0 (k 128)
def eJ:=L (m 4 v1) v0
def fd:=L (k 128) v1
def dq:=L (m 4 v0) v1
def dr:=L (k 128) v0
def er:=L v1 gn
def et:=L v1 gp
def fY:=L v1 (k 128)
def g5:=L v0 (a z1 (s v0 v1))
def gf:=L (k 2) v0
def eK:=L (s v0 v1) (m 2 z0)
def cH:=E (a (s v0 v1) v2) z0
def cy:=E gl (k 128)
def d9:=L gn gl
def db:=E gl gz
def di:=L gl go
def bX:=E gl gn
def cu:=L gp gl
def dz:=L gl gz
def dB:=L gl gq
def fe:=L z0 gl
def d3:=L gl z0
def dj:=L gl (k 128)
def dM:=L gx gl
def cD:=L (m 7 (k 128)) gl
def d4:=E gl (m 0 (k 128))
def d5:=E gl (m 1 (k 128))
def cm:=E gl gp
def cS:=E gl gu
def cT:=E gl gx
def cU:=E gl (m 6 (k 128))
def fB:=L gl gn
def fC:=L gu gl
def d6:=L (m 8 (k 128)) gl
def c:=L z0 v0
def fD:=L gB (s (a (m 3 v3) v5) (m 2 v0))
def fE:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def fF:=L v3 z1
def en:=E v5 z1
def dT:=E v4 z1
def eo:=E v0 z1
def fG:=L v1 (s (a (m 2 v2) v3) (m 4 v0))
def fH:=L (s (a (a (s (m 2 v2) v1) z1) v4) v5) z0
def fI:=L (a v3 v0) v4
def fJ:=L (s (a (a (s (m 2 v0) v1) z1) v2) v3) z0
def fK:=L v1 (s (a (m 2 v0) v5) (m 4 v4))
def fL:=L (a v5 v4) v2
def fM:=E v3 z1
def ep:=L gB z0
def fN:=L v2 (s (a (m 2 v1) v5) (m 4 v0))
def fO:=L (a v5 v0) v3
def fP:=L v0 z0
def f:=L z0 v1
def fQ:=L (a v2 v3) v0
def dU:=L (a (k 89) z1) v4
def dV:=L z0 v3
def fR:=L v5 (k 83)
def fS:=L (a (s (m 4 v3) (m 3 v2)) v1) (s (m 2 v5) v6)
def fT:=E (m 4 (a (s v5 v4) v6)) gx
def es:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def eu:=L v4 (a v5 v1)
def D:=L z0 v6
def ev:=L (s (m 2 v4) (m 2 v1)) v7
def ew:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def dI:=L z0 v2
def ey:=L (a v1 v0) z1
def fU:=E (m 4 (a (s v3 v5) v4)) gn
def fV:=L gp (m 4 (a (s v3 v5) v4))
def fW:=E (m 4 (a (s v1 v2) v3)) (k 128)
def fX:=L (a (s (m 4 v0) (m 3 v4)) v5) (s (m 2 v1) v3)
def fZ:=L (a v4 v0) z1
def bK:=L z0 v5
def g0:=L (a (m 2 v7) v6) (a v3 v2)
def g1:=L v2 (k 140)
def ez:=L (k 128) v7
def g2:=L (a v0 z1) v1
def g3:=E v1 (s (a (m 2 v2) v3) v0)
def cx:=L z0 v4
def eA:=L (a v5 v6) z1
def g4:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def g6:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def eB:=L (k 128) v2
def g7:=L (a v2 v0) z1
def g8:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def g9:=L (a v4 z1) v5
def ga:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def gb:=E v5 (s (a (m 2 v7) v1) v4)
def gc:=L v0 (k 69)
def dW:=E v1 (s (a (m 2 v2) v3) v4)
def gd:=L (a (s (m 4 v6) (m 3 v5)) v7) (s (m 2 v0) v1)
def eC:=L z0 v7
def gg:=E (m 4 (a (s v0 v4) v1)) gp
def eD:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v3 v5)) v6)
def eE:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) z0
def eF:=L (s v3 v7) (m 2 z0)
def eG:=L v3 (a z1 (s v3 v7))
def eH:=L (a v5 v0) v6
def gh:=L v4 (a z1 (s v4 v5))
def gi:=E v2 (s (a (m 2 v6) v4) v1)
def gj:=G (m 2 (s (m 3 v1) (m 2 v6))) (a (m 3 (s v4 v7)) v3)
def eL:=L (a v7 v0) v3
def eM:=L (s v4 v5) (m 2 z0)
def eN:=L (k 2) v3
def eO:=L (a v5 v4) v6
def eP:=E v2 (s (a (m 2 v8) v3) v1)
def eQ:=L (k 128) v8
def eR:=L (a (s (m 4 v4) (m 3 v5)) v7) (s (m 2 v0) v2)
def eS:=L (m 2 (a (k 57) z1)) (s v1 v6)
def eT:=L v1 (k 116)
def eU:=L (a v0 v1) z1
def eV:=E v2 (s (a (m 2 v3) v4) v5)
def eW:=L (a (s (m 4 v1) (m 3 v0)) v6) (s (m 2 v7) v2)
def eX:=L v8 z1
def eY:=L (a v5 z1) v2
def eZ:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def f0:=L (k 128) v3
def f1:=E (m 4 (a (s v7 v5) v2)) gp
def bD:=T (a (a (a (a gm (m 80609280 v9)) (m 1185 v10)) (m 384 v11)) (m 661 v12)) z0
def dX:=E (a (s v3 v4) v7) z0
def bM:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cI:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def h:=L z0 v8
def b:=L z0 v9
def dY:=L z0 v10
def bT:=L z0 v11
def f2:=L z0 v12
def d0:=L (m 0 (k 128)) v12
def bF:=L gz v10
def dZ:=L (m (-4) (k 128)) v11
def cz:=L gq v12
def cJ:=E gk (k 128)
def cs:=L (m (-8) (k 128)) v11
def bI:=L gy v12
def da:=L (k 2) v9
def ck:=E gk gn
def cK:=L v6 v4
def bQ:=L v2 z0
def j:=L (m 2 v5) v9
def cc:=L (a (a v6 v0) v2) z1
def b9:=L (a v0 v2) z1
def cL:=L (k 2) v4
def ct:=L (m (-12) (k 128)) v11
def ca:=L gp gk
def df:=L z0 (a (a v3 v7) v0)
def bo:=L v6 z1
def dg:=L (m 2 v2) (a v3 v0)
def dh:=L (m 3 gk) v11
def f3:=L go v12
def e0:=L gk gz
def e1:=L (a gy (m 1 gk)) v12
def f4:=L gk go
def f5:=L gk gq
def bW:=L (m (-4) (k 128)) v12
def f6:=E gk go
def e2:=L v13 (a (a (m 2 v4) v0) z1)
def dv:=L v3 (s v13 (m 2 v7))
def e3:=E v13 z1
def d:=T (a (a (a (a (a (a gm (m 78720 v6)) (m 80609280 v9)) (m (-12162) v10)) (m 1185 v11)) (m 384 v12)) (m 661 v13)) z0
def cA:=L (s gs v0) v4
def e:=L (a v0 v2) v6
def f7:=L (n v0) v3
def g:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bh:=L gz v11
def dw:=L (a (m (-12) (k 128)) (m 3 gk)) v12
def e4:=L (a gy (m 1 gk)) v13
def q:=L (k 128) v10
def f8:=L z0 gk
def bp:=L gy v13
def bY:=L (m (-12) (k 128)) v12
def bl:=L (s v10 (k 128)) v8
def f9:=L (m 2 (a (k 70) z1)) gA
def bC:=E v10 (k 128)
def dx:=L (a (k 128) v6) v4
def dy:=L v10 v4
def cM:=L (s (m 3 gk) (m 15 (k 128))) v12
def fa:=L gn gk
def d1:=L v7 v4
def cN:=E v8 v10
def cO:=E v10 gn
def cB:=E v10 gp
def d2:=L gs (m 3 v8)
def cP:=L gu v8
def cQ:=L gu v10
def e5:=L gx gk
def dA:=L gk (m 6 (k 128))
def cv:=L (m 7 (k 128)) gk
def e6:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def o:=E v3 (s v4 v7)
def e7:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bm:=L (m 6 (k 128)) v13
def be:=L gu v11
def e8:=L (m 2 v2) v4
def ba:=L (m 9 (k 128)) v12
def fb:=L (a z0 z1) v6
def b4:=L (m 0 (k 128)) v13
def dC:=E gk gx
def fc:=L (a (k 83) z1) v3
def e9:=L gk z0
def cg:=L (a gs v14) (a v7 v4)
def W:=L z0 v14
def bb:=L (a v2 (m 3 v5)) v14
def ff:=L (a (k 140) z1) v4
def fg:=L gA (m 2 (k 70))
def dK:=L gk gu
def b1:=L gr v14
def bx:=L v14 (k 128)
def br:=L (m (-5) (k 128)) v12
def bt:=L (m (-4) (k 128)) v13
def cl:=L (s v14 (k 128)) v11
def bs:=L gn v11
def bq:=L (m 4 v10) v11
def bn:=L gn v12
def bE:=L v14 gn
def cd:=L v14 gp
def fh:=L (a v4 z1) v7
def bu:=E v7 (s (a gs v14) v4)
def fi:=L (m (-9) (k 128)) v12
def fj:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def fk:=L (a (k 69) z1) v3
def fl:=L gA (m 2 (k 57))
def ce:=L gq v13
def dD:=E gk gp
def ea:=L (m 2 (a (k 57) z1)) gA
def fm:=L v14 z1
def fo:=L (a (k 116) z1) v4
def fp:=L (k 2) v14
def cR:=L go v13
def fq:=E gk gu
def fr:=L v4 (k 89)
def dL:=E v14 z1
def dN:=E v2 z1
def cw:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bU:=G (m 2 (s (m 3 v4) gs)) (a (m 3 (s v14 v0)) v6)
def dO:=L (a v2 v5) z1
def cC:=E gk (m 6 (k 128))
def dk:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def eb:=L gA (m 2 (k 42))
def ec:=L (m 2 (a (k 42) z1)) gA
def dP:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def dc:=L (s (a (a (s (m 2 v4) v7) z1) v6) v14) z0
def ed:=L (a (k 106) z1) v3
def cE:=L (m (-8) (k 128)) v12
def ee:=L (a (k 138) z1) v3
def ef:=E gk (m 7 (k 128))
def dl:=L (m 8 (k 128)) gk
def eg:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def fs:=L gk (m 9 (k 128))
def ft:=E gk (m 10 (k 128))
def fu:=L (m 11 (k 128)) gk
def fv:=L gk (m 15 (k 128))
def fw:=L (m 17 (k 128)) gk
def bz:=L v15 (k 128)
def b7:=L gv v15
def dd:=L gr v15
def bR:=L z0 v15
def cF:=L gw v14
def bV:=L (a v2 (m 3 v5)) v15
def bJ:=L v15 gn
def cb:=L v15 gp
def dm:=L v14 (s (m 4 v10) (k 128))
def eh:=L v15 (s (m 4 v10) (k 128))
def de:=L (s v15 (k 128)) v11
def dn:=L (a go (m 2 v14)) v13
def fx:=L (a gq (m 3 v15)) v12
def ch:=L gn v10
def dE:=L (s v14 v15) v14
def ei:=L v3 (k 106)
def dF:=L (m 2 (a z0 z1)) (s v14 v15)
def ej:=L v3 (k 138)
def ek:=L v16 (k 128)
def dQ:=L gv v16
def ci:=L gw v16
def cn:=L (s v16 (k 128)) v11
def fy:=L (a go (m 2 v15)) v13
def dG:=L (a gq (m 3 v16)) v12
def fz:=L gr v16
def el:=L (a gq (m 3 v14)) v12
def dH:=L (a go (m 2 v16)) v13
def dp:=L (a gq (m 3 v17)) v12
def fA:=L gv v17
def em:=L (a go (m 2 v17)) v13
def dR:=L gw v17
def dS:=L gr v17
def i:Int:=68544
def l:Int:=1185
def r:Int:=9728
def t:Int:=384
def w:Int:=661
def x:Int:=856
def y:Int:=5088
def z:Int:=14928
def A:Int:=80604192
def B:Int:=9952
def I:Int:=42752
def J:Int:=5925
def M:Int:=1920
def N:Int:=3305
def U:Int:=4280
def V:Int:=59712
def b0:Int:=19904
def b2:Int:=43008
def b3:Int:=448
def b5:Int:=39360
def b6:Int:=10176
def b8:Int:=640
def bc:Int:=29184
def bd:Int:=58614
def bf:Int:=403046400
def bg:Int:=27646
def bi:Int:=102464
def bj:Int:=16960
def bk:Int:=94336
def bv:Int:=25440
def bw:Int:=403020960
def bA:Int:=119424
def bB:Int:=77376
def bG:Int:=39808
def bH:Int:=4704
def bL:Int:=80609280
def bN:Int:=32386
def bO:Int:=78720
def bP:Int:=82314
def bS:Int:=20352
def bZ:=-4704
def cf:Int:=23978
def cj:Int:=49536
def co:Int:=1152
def cp:Int:=179136
def cq:Int:=3392
def cr:Int:=9003
def cG:Int:=107904
def cV:Int:=10752
def cW:Int:=11308
def cX:Int:=19008
def cY:Int:=205632
def cZ:Int:=22848
def d7:Int:=128256
def d8:Int:=137088
def ds:=-10176
def dt:=-59712
def du:Int:=241827840
def dJ:=-184402
@[reducible] def c0:List FQ.C:=[p [eI,eJ,fd] [1,1,4],p [dq,dr,er] [1,4,1],p [dq,et,dr] [1,1,4],p [dq,dr,et] [1,4,1],p [dq,dr,fY] [1,4,1],p [dq,er,dr] [1,1,4],p [g5,gf,eK] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [cH,cy] [4,-1],p [cH,d9] [4,1],p [cH,db] [-4,1],p [cH,di] [-4,1],p [cy,d9] [1,1],p [db,cy] [1,-1],p [cy,di] [-1,1],p [cH,bX] [4,-1],p [cy,bX] [1,-1],p [db,bX] [1,-1],p [di,bX] [1,-1],p [cH,cu] [4,1],p [cy,cu] [1,1],p [db,cu] [1,1],p [di,cu] [1,1],p [cH,dz] [-4,1],p [cy,dz] [-1,1],p [dz,d9] [1,1],p [cH,dB] [-4,1],p [cy,dB] [-1,1],p [d9,dB] [1,1],p [db,dB] [-1,1],p [db,di] [-1,1],p [fe,dz] [1,1],p [d3,bX] [1,-1],p [d3,cu] [1,1],p [cy,d3] [-1,1],p [dj,d9] [1,1],p [d3,d9] [1,1],p [bX,cu] [1,1],p [dj,cu] [1,1],p [cu,bX] [1,1]]
@[reducible] def c2:List FQ.C:=[p [cu,d3] [1,1],p [cu,dj] [1,1],p [d3,dM] [1,1],p [dj,dM] [1,1],p [bX,dM] [1,1],p [d3,cD] [1,1],p [dj,cD] [1,1],p [bX,cD] [1,1],p [d4,bX] [1,-1],p [d5,bX] [1,-1],p [bX,cm] [1,-1],p [bX,cS] [1,-1],p [bX,cT] [1,-1],p [bX,cU] [1,-1],p [fB,cm] [1,-1],p [d4,cm] [1,-1],p [d5,cm] [1,-1],p [cm,cS] [1,-1],p [cm,cT] [1,-1],p [cm,cU] [1,-1],p [cm,cD] [1,1],p [cm,fC] [1,1],p [d4,cS] [1,-1],p [d5,cS] [1,-1],p [cS,cT] [1,-1],p [cS,cU] [1,-1],p [cS,cD] [1,1],p [d4,cT] [1,-1],p [d5,cT] [1,-1],p [cT,cU] [1,-1],p [cT,cD] [1,1],p [d4,cU] [1,-1]]
@[reducible] def c3:List FQ.C:=[p [d5,cU] [1,-1],p [cU,cD] [1,1],p [d4,cD] [1,1],p [d5,cD] [1,1],p [d4,d6] [1,1],p [d5,d6] [1,1],p [bX,d6] [1,1],p [cm,d6] [1,1],p [cS,d6] [1,1],p [cT,d6] [1,1],p [cU,d6] [1,1]]
@[reducible] def c4:List FQ.C:=[p [c,fD,fE,fF,en,dT] [1,1,1,2,-3,1],p [eo,fG,fH,fI,en] [-5,1,1,1,1],p [fJ,dT,fK,fL,fM] [1,-5,1,1,1],p [eo,ep,fN,fO,dT] [-5,1,1,1,1]]
@[reducible] def c5:List FQ.C:=[p [fP,f,fQ,dU,dV,fR,fS,fT] [12,4,12,4,28,12,4,-1]]
@[reducible] def c6:List FQ.C:=[p [es,eu,D,ev,ew,dI,c,ey,fU] [2,4,1,1,1,2,51,43,-1],p [es,eu,D,ev,ew,dI,c,ey,fV] [2,4,1,1,1,2,51,43,1],p [c,fW,fX,D,fZ,bK,g0,g1,ez] [14,1,2,6,6,2,6,10,12],p [g2,g3,cx,eA,D,g4,dV,g6,eB] [5,-1,2,6,14,2,1,1,2],p [c,f,g7,g8,D,g9,ga,gb,ez] [14,1,6,1,2,5,2,-1,2],p [gc,dW,eA,D,dV,gd,eC,eB,gg] [20,-4,24,56,4,8,8,8,-1],p [c,dW,eD,eE,eF,eG,eH] [3,2,1,2,1,1,3],p [c,ep,gh,gi,gj,eL,eM] [3,2,1,2,1,3,1],p [c,dW,eD,eH,eE,eG,eF] [3,2,1,3,2,1,1]]
@[reducible] def c7:List FQ.C:=[p [cm,eN,cx,eO,eC,eP,eQ,eR,eS,eT] [1,6,14,6,2,-6,12,2,6,16],p [eU,eV,eW,eX,eY,D,eZ,f0,f,f1] [2,-2,2,4,2,2,2,4,8,1]]
@[reducible] def c8:List FQ.C:=[p [bD,dX,bM,cI,h,b,bK,dY,bT,f2] [1,-18816,bc,b6,x,bL,b6,l,t,w],p [bD,dX,bM,cI,h,b,bK,dY,bT,d0] [1,-18816,bc,b6,x,bL,b6,l,t,w],p [bD,cI,h,bM,b,bK,bF,dZ,cz,cJ] [1,b6,x,bc,bL,b6,l,t,w,bZ],p [bD,cI,h,bM,b,bK,bF,dZ,d0,cJ] [1,b6,x,bc,bL,b6,l,t,w,bZ],p [bD,bK,h,bM,cI,bF,cs,bI,da,ck] [1,b6,x,bc,b6,l,t,w,bL,bZ],p [bD,bM,cK,h,bQ,b,j,bF,cs,bI,ck] [1,bc,b6,x,bS,A,y,l,t,w,bZ],p [bD,cc,b9,cL,c,h,bM,b,j,bF,cs,bI,ck] [1,b6,b6,b6,bS,x,bc,A,y,l,t,w,bZ],p [bD,cK,bM,h,bQ,b,j,bF,cs,bI,ck] [1,b6,bc,x,bS,A,y,l,t,w,bZ],p [bD,cL,cc,bM,h,c,b9,b,j,bF,cs,bI,ck] [1,b6,b6,bc,x,bS,b6,A,y,l,t,w,bZ],p [bD,cI,bM,h,b,bK,bF,cs,bI,ck] [1,b6,bc,x,bL,b6,l,t,w,bZ],p [bD,bM,bQ,h,cK,b,j,bF,cs,bI,ck] [1,bc,bS,x,b6,A,y,l,t,w,bZ],p [bD,bM,cc,c,h,cL,b9,b,j,bF,cs,bI,ck] [1,bc,b6,bS,x,b6,b6,A,y,l,t,w,bZ],p [bD,bK,h,bM,cI,bF,ct,bI,da,ca] [1,b6,x,bc,b6,l,t,w,bL,bH],p [bD,bM,cK,h,bQ,b,j,bF,ct,bI,ca] [1,bc,b6,x,bS,A,y,l,t,w,bH],p [bD,cc,b9,cL,c,h,bM,b,j,bF,ct,bI,ca] [1,b6,b6,b6,bS,x,bc,A,y,l,t,w,bH],p [bD,cK,bM,h,bQ,b,j,bF,ct,bI,ca] [1,b6,bc,x,bS,A,y,l,t,w,bH],p [bD,cL,cc,bM,h,c,b9,b,j,bF,ct,bI,ca] [1,b6,b6,bc,x,bS,b6,A,y,l,t,w,bH],p [bD,cI,bM,h,b,bK,bF,ct,bI,ca] [1,b6,bc,x,bL,b6,l,t,w,bH],p [bD,bM,bQ,h,cK,b,j,bF,ct,bI,ca] [1,bc,bS,x,b6,A,y,l,t,w,bH],p [bD,bM,cc,c,h,cL,b9,b,j,bF,ct,bI,ca] [1,bc,b6,bS,x,b6,b6,A,y,l,t,w,bH],p [bD,cc,df,bo,h,c,dg,b,j,bF,dh,f3,e0] [1,bS,b6,cX,x,b6,bc,A,y,l,t,w,3984],p [bD,cc,df,bo,h,c,dg,b,j,bF,dh,d0,e0] [1,bS,b6,cX,x,b6,bc,A,y,l,t,w,3984],p [bD,cc,bo,h,c,dg,b,j,df,bF,dh,e1,f4] [1,bS,cX,x,b6,bc,A,y,b6,l,t,w,3323],p [bD,cc,df,bo,h,c,dg,b,j,bF,dh,e1,f5] [1,bS,b6,cX,x,b6,bc,A,y,l,t,w,3323],p [bD,cc,df,bo,h,c,dg,b,j,bF,dh,bW,f6] [1,bS,b6,cX,x,b6,bc,A,y,l,t,w,3984]]
@[reducible] def c9:List FQ.C:=[p [bD,e2,cK,bo,h,dv,b,j,bF,cs,bI,bQ,ck] [1,bc,b6,bc,x,bc,A,y,l,t,w,bO,-12000],p [bD,c,cc,cL,b9,h,dv,b,j,bF,cs,bI,e3,ck] [1,cG,b5,i,b5,x,bc,A,y,l,t,w,bc,-12000],p [bD,e2,cK,bo,h,dv,b,j,bF,ct,bI,bQ,ca] [1,bc,b6,bc,x,bc,A,y,l,t,w,bO,12000],p [bD,c,cc,cL,b9,h,dv,b,j,bF,ct,bI,e3,ca] [1,cG,b5,i,b5,x,bc,A,y,l,t,w,bc,12000],p [d,c,cA,e,f7,g,h,f,bo,b,j,bh,dw,e4,q] [1,52964,13292,66256,19836,3116,x,3116,26896,A,y,l,t,w,14422],p [d,g,f8,e,c,b9,h,f,cA,b,j,bh,dw,bp,q] [1,r,992,b5,b0,b3,x,r,b0,A,y,l,t,w,bg],p [d,g,cJ,b9,c,h,f,e,cA,b,j,bh,bY,bp,q] [1,r,160,b3,b0,x,r,b5,b0,A,y,l,t,w,bg],p [d,bl,cJ,e,f9,bC,f,c,b,j,bh,bY,bp,g,D] [1,x,160,bG,b0,11306,r,bG,A,y,l,t,w,r,19456],p [d,g,e,h,dx,dy,f,D,c,b,j,bT,cM,bp,fa] [1,r,bG,x,7742,12162,r,7294,bG,A,y,l,t,w,992],p [d,d1,e,bC,dx,bo,bl,c,b,j,bh,cM,bp,ca] [1,bc,bO,11306,b6,bc,x,cG,A,y,l,t,w,5856],p [d,g,b9,cN,c,cA,e,f,j,cO,b,bh,cM,bp,ca] [1,r,b3,-856,b0,b0,b5,r,y,-28502,A,l,t,w,992],p [d,cB,g,b9,e,c,cA,f,j,d2,b,bh,cM,bp,ca] [3,-84650,bc,1344,118080,V,V,bc,15264,x,241812576,3555,co,1983,2976],p [d,cA,b9,e,c,cP,ca,f,j,g,b,bh,cM,bp,cQ] [1,b0,b3,b5,b0,x,992,r,y,r,A,l,t,w,bg],p [d,d1,e,bC,dx,bo,j,bl,b,c,bh,bW,bp,e5] [1,bc,bO,11306,b6,bc,y,x,A,cG,l,t,w,bH],p [d,d1,cN,e,bo,dy,cO,c,b,j,bh,bW,bp,e5] [1,bc,-856,bO,b5,b6,1130,cG,A,y,l,t,w,bH],p [d,g,b9,e,c,d2,cA,f,j,cB,b,bh,bW,bp,dA] [3,bc,1344,118080,V,x,V,bc,15264,-84650,241812576,3555,co,1983,480],p [d,g,b9,e,c,cP,cA,f,j,cQ,b,bh,bW,bp,dA] [1,r,b3,b5,b0,x,b0,r,y,bg,A,l,t,w,160],p [d,d1,e,bC,dx,bo,b,bl,c,j,bh,bY,bp,cv] [1,bc,bO,11306,b6,bc,A,x,cG,y,l,t,w,bH],p [d,d1,cN,e,bo,dy,cO,c,b,j,bh,bY,bp,cv] [1,bc,-856,bO,b5,b6,1130,cG,A,y,l,t,w,bH],p [d,d1,e,bo,cB,dy,bl,c,b,j,bh,bY,bp,cv] [1,bc,bO,b5,1130,b6,x,cG,A,y,l,t,w,bH],p [d,g,b9,e,c,cP,cA,f,j,cQ,b,bh,bY,bp,e6] [1,8448,768,40320,21504,x,19584,9408,y,27006,A,l,t,w,960],p [d,g,o,e7,c,bC,f,e,b,j,bl,bm,be,e8,ba] [1,1856,b8,3936,b5,11306,1856,b5,A,y,x,w,l,15968,t],p [d,fb,bQ,bC,f,bl,dU,g,b,j,bh,d0,b4,dC] [1,b5,bG,11306,r,x,b0,r,A,y,l,t,w,160],p [d,D,c,dU,fc,bC,bQ,bl,b,j,bh,d0,b4,dC] [1,b5,bc,b6,bc,11306,bO,x,A,y,l,t,w,2592]]
@[reducible] def c10:List FQ.C:=[p [d,e9,cg,e,g,W,h,f,D,c,b,j,bh,dw,e4,q] [5,1687,V,bA,i,V,U,i,bB,V,bw,bv,J,M,N,bd],p [d,g,e9,e,D,h,f,bb,cg,b,bK,bh,dw,bp,q] [5,i,4992,V,d8,U,i,V,V,bf,d7,J,M,N,bd],p [d,q,cJ,ff,b9,g,h,f,bb,cg,b,bK,bh,bY,bp,fg] [5,bd,cV,196800,V,i,U,i,V,V,bf,d7,J,M,N,196800],p [d,c,cJ,cN,W,cg,e,f,g,D,b,j,bh,bY,bp,cO] [5,V,cV,-4280,V,V,bA,i,i,bB,bw,bv,J,M,N,-62894],p [d,d2,D,g,W,cg,cJ,f,e,c,b,j,bh,bY,bp,cB] [15,U,232128,cY,cp,cp,32256,cY,358272,cp,1209062880,76320,17775,5760,9915,dJ],p [d,cJ,D,g,W,cP,cg,f,e,c,b,j,bh,bY,bp,cQ] [5,cV,bB,i,V,U,V,i,bA,V,bw,bv,J,M,N,bd],p [d,g,bb,cN,cg,e,f,dK,cO,b,bK,bh,cM,bp,D] [5,i,V,-4280,V,V,i,4992,-62894,bf,d7,J,M,N,d8],p [d,cB,g,bb,D,cg,f,e,d2,b,bK,bh,cM,bp,dK] [15,dJ,cY,cp,411264,cp,cY,cp,U,1209139200,384768,17775,5760,9915,14976],p [d,cg,e,bb,D,cP,dK,f,g,b,bK,bh,cM,bp,cQ] [5,V,V,V,d8,U,4992,i,i,bf,d7,J,M,N,bd],p [d,g,e,D,d2,cg,f,bb,cB,b,bK,bh,bW,bp,dA] [15,cY,cp,411264,U,cp,cY,cp,dJ,1209139200,384768,17775,5760,9915,32256],p [d,g,bb,D,cP,cg,f,e,cQ,b,bK,bh,bW,bp,dA] [5,i,V,d8,U,V,i,V,bd,bf,d7,J,M,N,cV],p [d,e6,e,d1,cP,cg,f,D,cQ,c,b,bK,bh,bY,bp,bb] [1,9408,31296,1344,x,9792,9408,17472,7422,cZ,bL,19200,l,t,w,9792],p [d,o,b9,b1,h,f,c,e,b,j,bx,br,bt,cl,g,q] [1,b8,b3,B,x,r,b0,b5,A,y,8767,t,w,l,r,bg],p [d,o,b9,b1,h,f,c,e,b,j,q,br,b4,bx,g,bs] [1,b8,b3,B,x,r,b0,b5,A,y,bg,t,w,B,r,l],p [d,o,b9,b1,h,f,c,e,b,j,q,br,be,bx,g,bm] [1,b8,b3,B,x,r,b0,b5,A,y,bg,t,l,B,r,w],p [d,o,b9,h,f,c,e,b,j,q,br,b4,bx,b1,g,bs] [1,b8,b3,x,r,b0,b5,A,y,bg,t,w,B,B,r,l],p [d,o,b9,h,f,c,e,b,j,q,br,be,bx,b1,g,bm] [1,b8,b3,x,r,b0,b5,A,y,bg,t,l,B,B,r,w],p [d,o,b9,h,f,c,e,b,j,q,br,b4,bx,g,b1,bs] [1,b8,b3,x,r,b0,b5,A,y,bg,t,w,B,r,B,l],p [d,o,b9,h,f,c,e,b,j,q,br,be,bx,g,b1,bm] [1,b8,b3,x,r,b0,b5,A,y,bg,t,l,B,r,B,w],p [d,b9,o,h,f,c,e,b,j,q,br,be,bx,g,b1,bm] [1,b3,b8,x,r,b0,b5,A,y,bg,t,l,B,r,B,w],p [d,g,o,b9,c,h,f,e,b,j,q,br,b4,bx,b1,bs] [1,r,b8,b3,b0,x,r,b5,A,y,bg,t,w,B,B,l],p [d,g,o,b9,c,h,f,e,b,j,q,br,be,bx,b1,bm] [1,r,b8,b3,b0,x,r,b5,A,y,bg,t,l,B,B,w],p [d,bq,b9,b1,h,f,e,b,j,c,br,bt,bx,g,o,q] [1,l,b3,B,x,r,b5,A,y,b0,t,w,B,r,b8,bN],p [d,b9,b1,h,f,bq,b,j,q,c,br,b4,bx,g,o,e] [1,b3,B,x,r,l,A,y,bN,b0,t,w,B,r,b8,b5],p [d,b9,b1,h,f,c,bq,b,j,q,br,b4,bx,g,o,e] [1,b3,B,x,r,b0,l,A,y,bN,t,w,B,r,b8,b5],p [d,b9,b1,h,f,c,e,b,j,q,br,be,bx,g,o,bm] [1,b3,B,x,r,b0,b5,A,y,bg,t,l,B,r,b8,w],p [d,g,bq,b9,c,o,h,f,b,j,e,br,bt,bx,b1,q] [1,r,l,b3,b0,b8,x,r,A,y,b5,t,w,B,B,bN],p [d,g,b9,c,bq,h,f,b,j,q,e,br,b4,bx,b1,o] [1,r,b3,b0,l,x,r,A,y,bN,b5,t,w,B,B,b8],p [d,g,b9,c,e,h,f,b,j,q,bq,br,b4,bx,b1,o] [1,r,b3,b0,b5,x,r,A,y,bN,l,t,w,B,B,b8],p [d,g,b9,c,o,h,f,e,b,j,q,br,be,bx,b1,bm] [1,r,b3,b0,b8,x,r,b5,A,y,bg,t,l,B,B,w],p [d,g,o,b1,bo,h,f,c,e,b,j,bn,bE,q,b4,bs] [1,r,b8,B,b3,x,r,b0,bG,A,y,t,B,bg,w,l],p [d,g,o,b1,bo,h,f,c,e,b,j,bn,q,b4,bE,bs] [1,r,b8,B,b3,x,r,b0,bG,A,y,t,bg,w,B,l]]
@[reducible] def c11:List FQ.C:=[p [d,g,o,b1,bo,h,f,c,e,b,j,bn,q,be,bE,bm] [1,r,b8,B,b3,x,r,b0,bG,A,y,t,bg,l,B,w],p [d,o,b9,b1,h,f,c,e,b,j,bn,q,bt,bx,g,bs] [1,b8,b3,B,x,r,b0,b5,A,y,t,bg,w,B,r,l],p [d,g,o,bo,h,f,c,e,b,j,bn,bE,q,b4,b1,bs] [1,r,b8,b3,x,r,b0,bG,A,y,t,B,bg,w,B,l],p [d,g,o,bo,h,f,c,e,b,j,bn,q,b4,b1,bE,bs] [1,r,b8,b3,x,r,b0,bG,A,y,t,bg,w,B,B,l],p [d,g,o,bo,h,f,c,e,b,j,bn,q,be,b1,bE,bm] [1,r,b8,b3,x,r,b0,bG,A,y,t,bg,l,B,B,w],p [d,g,o,bo,h,f,c,e,b,j,bn,q,b4,bE,b1,bs] [1,r,b8,b3,x,r,b0,bG,A,y,t,bg,w,B,B,l],p [d,g,o,bo,h,f,c,e,b,j,bn,q,be,bE,b1,bm] [1,r,b8,b3,x,r,b0,bG,A,y,t,bg,l,B,B,w],p [d,b9,o,h,f,c,e,b,j,bn,q,be,bE,g,b1,bm] [1,b3,b8,x,r,b0,b5,A,y,t,bg,l,B,r,B,w],p [d,o,b9,h,f,c,e,b,j,bn,q,bt,bx,g,b1,bs] [1,b8,b3,x,r,b0,b5,A,y,t,bg,w,B,r,B,l],p [d,g,o,b9,c,h,f,e,b,j,bn,q,bt,bx,b1,bs] [1,r,b8,b3,b0,x,r,b5,A,y,t,bg,w,B,B,l],p [d,g,o,b9,c,h,f,e,b,j,bn,bE,q,b4,b1,bs] [1,r,b8,b3,b0,x,r,b5,A,y,t,B,bg,w,B,l],p [d,g,o,b9,c,h,f,e,b,j,bn,q,b4,bE,b1,bs] [1,r,b8,b3,b0,x,r,b5,A,y,t,bg,w,B,B,l],p [d,g,o,b9,c,h,f,e,b,j,bn,q,be,bE,b1,bm] [1,r,b8,b3,b0,x,r,b5,A,y,t,bg,l,B,B,w],p [d,g,b1,bo,h,f,bq,b,j,bn,c,q,b4,bE,o,e] [1,r,B,b3,x,r,l,A,y,t,b0,bN,w,B,b8,bG],p [d,b1,bo,g,h,f,c,bq,b,j,bn,q,b4,bE,o,e] [1,B,b3,r,x,r,b0,l,A,y,t,bN,w,B,b8,bG],p [d,g,b1,bo,h,f,c,e,b,j,bn,q,be,bE,o,bm] [1,r,B,b3,x,r,b0,bG,A,y,t,bg,l,B,b8,w],p [d,b9,b1,h,f,bq,b,j,bn,c,q,bt,bx,g,o,e] [1,b3,B,x,r,l,A,y,t,b0,bN,w,B,r,b8,b5],p [d,g,b9,c,o,h,f,b,j,bn,e,q,bt,bq,b1,bx] [1,r,b3,b0,b8,x,r,A,y,t,b5,bN,w,l,B,B],p [d,g,b9,c,o,h,f,e,b,j,bn,bE,q,b4,bq,b1] [1,r,b3,b0,b8,x,r,b5,A,y,t,B,bN,w,l,B],p [d,g,b9,c,e,h,f,b,j,bn,o,q,b4,bq,b1,bE] [1,r,b3,b0,b5,x,r,A,y,t,b8,bN,w,l,B,B],p [d,g,b9,c,o,h,f,e,b,j,bn,q,be,bE,b1,bm] [1,r,b3,b0,b8,x,r,b5,A,y,t,bg,l,B,B,w],p [d,g,cd,o,bo,h,f,c,e,b,j,q,bm,be,b1,ba] [1,r,B,b8,b3,x,r,b0,bG,A,y,bg,w,l,B,t],p [d,o,b9,b1,h,f,c,e,b,j,q,bs,bt,bx,g,ba] [1,b8,b3,B,x,r,b0,b5,A,y,bg,l,w,B,r,t],p [d,g,o,b1,bo,h,f,c,e,b,j,q,bs,b4,bE,ba] [1,r,b8,B,b3,x,r,b0,bG,A,y,bg,l,w,B,t],p [d,b9,o,h,f,c,bq,b,j,q,e,bt,bx,g,b1,ba] [1,b3,b8,x,r,b0,l,A,y,bN,b5,w,B,r,B,t],p [d,b9,o,h,f,c,bq,b,j,q,e,b4,bE,g,b1,ba] [1,b3,b8,x,r,b0,l,A,y,bN,b5,w,B,r,B,t],p [d,cd,o,bo,g,h,f,c,bq,b,j,q,e,b4,b1,ba] [1,B,b8,b3,r,x,r,b0,l,A,y,bN,bG,w,B,t],p [d,o,b9,h,f,c,e,b,j,q,bs,bt,bx,g,b1,ba] [1,b8,b3,x,r,b0,b5,A,y,bg,l,w,B,r,B,t],p [d,g,o,bo,h,f,c,e,b,j,q,bs,b4,bE,b1,ba] [1,r,b8,b3,x,r,b0,bG,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,bs,bt,bx,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,bs,b4,bE,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,bm,be,cd,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,w,l,B,B,t]]
@[reducible] def c12:List FQ.C:=[p [d,g,b1,bo,h,f,c,e,b,j,q,bm,be,cd,o,ba] [1,r,B,b3,x,r,b0,bG,A,y,bg,w,l,B,b8,t],p [d,b9,b1,h,f,c,bq,b,j,q,e,bt,bx,g,o,ba] [1,b3,B,x,r,b0,l,A,y,bN,b5,w,B,r,b8,t],p [d,b1,bo,g,h,f,c,bq,b,j,q,e,b4,bE,o,ba] [1,B,b3,r,x,r,b0,l,A,y,bN,bG,w,B,b8,t],p [d,g,b9,c,e,h,f,b,j,q,o,bx,bt,bq,b1,ba] [1,r,b3,b0,b5,x,r,A,y,bN,b8,B,w,l,B,t],p [d,g,b9,c,e,h,f,b,j,q,o,bE,b4,bq,b1,ba] [1,r,b3,b0,b5,x,r,A,y,bN,b8,B,w,l,B,t],p [d,g,b9,c,cd,h,f,e,b,j,q,o,b4,bq,b1,ba] [1,r,b3,b0,B,x,r,b5,A,y,bN,b8,w,l,B,t],p [d,g,b9,c,o,h,f,e,b,j,q,bm,be,cd,b1,ba] [1,r,b3,b0,b8,x,r,b5,A,y,bg,w,l,B,B,t],p [d,o,b9,b1,h,f,c,e,b,j,q,be,bt,bx,g,ba] [1,b8,b3,B,x,r,b0,b5,A,y,bg,l,w,B,r,t],p [d,g,o,b1,bo,h,f,c,e,b,j,q,be,b4,bE,ba] [1,r,b8,B,b3,x,r,b0,bG,A,y,bg,l,w,B,t],p [d,g,o,b1,bo,h,f,c,e,b,j,q,be,b4,cd,ba] [1,r,b8,B,b3,x,r,b0,bG,A,y,bg,l,w,B,t],p [d,o,b9,h,f,c,e,b,j,q,be,bt,bx,g,b1,ba] [1,b8,b3,x,r,b0,b5,A,y,bg,l,w,B,r,B,t],p [d,g,o,bo,h,f,c,e,b,j,q,be,b4,bE,b1,ba] [1,r,b8,b3,x,r,b0,bG,A,y,bg,l,w,B,B,t],p [d,g,o,bo,h,f,c,e,b,j,q,be,b4,cd,b1,ba] [1,r,b8,b3,x,r,b0,bG,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,be,bt,bx,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,be,b4,bE,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,l,w,B,B,t],p [d,g,o,b9,c,h,f,e,b,j,q,be,b4,cd,b1,ba] [1,r,b8,b3,b0,x,r,b5,A,y,bg,l,w,B,B,t],p [d,fh,bb,bK,b,e,g,h,f,dI,q,bu,bT,fi,bp,ck] [1,cZ,16512,b5,bL,b5,cZ,x,cZ,i,20862,-16512,l,t,w,6720],p [d,bu,fj,bb,bo,h,f,fk,q,fl,b,bK,bh,bI,ce,dD] [1,-56832,7296,cj,cj,x,14592,64128,101502,96192,bL,138432,l,t,w,14976],p [d,D,ea,bu,f,bb,da,bC,c,bl,bh,bI,ce,e,dD,g] [3,65152,I,ds,32576,b6,du,13566,85504,2568,3555,co,1983,95680,2176,32576],p [d,ea,bu,c,D,bC,dD,e,b,j,bh,bI,ce,fm,bl] [1,i,bc,cG,bc,69674,bZ,bO,A,y,l,t,w,bc,x],p [d,b,e,fo,g,dD,bC,f,bu,bl,j,bh,bI,ce,c,fp] [1,A,b5,19344,9840,216,10634,9840,-336,x,y,l,t,w,39024,336],p [d,f,bu,g,D,h,e,bb,b,bK,bT,cz,cR,q,fq] [5,i,dt,i,d8,U,V,V,bf,d7,J,M,N,bd,cV],p [d,dI,g,fr,W,bu,h,f,q,e,b,j,bh,d0,b4,dC] [1,52032,cZ,45696,b5,-39360,x,cZ,66558,b5,A,y,l,t,w,6720],p [d,e,bu,c,g,dL,h,dN,f,q,b,j,bh,d0,b4,dC] [5,196800,dt,d8,i,dt,U,-77376,i,bd,bw,bv,J,M,N,cV],p [d,c,cw,bU,bC,e,bl,bu,dO,bT,bW,ce,bb,da,cC] [1,45696,6208,8320,cf,47680,x,22976,4224,l,t,w,1984,bL,bZ],p [d,bb,b9,dk,bU,h,q,bo,b,bK,bT,bW,ce,eb,cC] [1,i,b6,bc,13120,x,40318,74432,bL,195456,l,t,w,97728,bZ],p [d,bu,bQ,D,c,bC,dk,bl,b,j,bT,bW,ce,ec,cC] [1,14592,bO,cj,bc,40490,14592,x,A,y,l,t,w,24768,bZ],p [d,bu,cw,dN,c,bC,e,bl,b,j,bT,bW,ce,dL,cC] [1,6336,cZ,-52032,45696,cf,b5,x,A,y,l,t,w,6336,bZ],p [d,bl,W,bU,bC,c,dP,bQ,b,j,bT,bW,ce,bu,cC] [1,x,y,11424,cf,28768,16928,95648,A,y,l,t,w,bc,bZ],p [d,D,q,dc,bQ,c,h,bu,ed,b,j,bT,bW,ce,cC] [1,cj,8190,b6,bO,bc,x,ds,cj,A,y,l,t,w,7680],p [d,ed,bu,e,dc,cC,h,bQ,b,j,bT,bW,ce,c,q] [1,cj,ds,cj,b6,7680,x,bc,A,y,l,t,w,bO,8190],p [d,c,cw,e,bC,bU,bl,bu,dO,bh,cE,bp,bb,da,cv] [1,45696,6208,47680,cf,8320,x,22976,4224,l,t,w,1984,bL,bH]]
@[reducible] def c13:List FQ.C:=[p [d,bU,b9,dk,bb,h,q,bo,b,bK,bh,cE,bp,eb,cv] [1,13120,b6,bc,i,x,40318,74432,bL,195456,l,t,w,97728,bH],p [d,dk,bQ,bl,D,bC,c,bu,b,j,bh,cE,bp,ec,cv] [1,14592,bO,x,cj,40490,bc,14592,A,y,l,t,w,24768,bH],p [d,e,cw,bl,dN,bC,c,bu,b,j,bh,cE,bp,dL,cv] [1,b5,cZ,x,-52032,cf,45696,6336,A,y,l,t,w,6336,bH],p [d,bl,W,bU,bC,c,dP,bQ,b,j,bh,cE,bp,bu,cv] [1,x,y,11424,cf,28768,16928,95648,A,y,l,t,w,bc,bH],p [d,D,q,dc,c,h,bu,ee,b,j,bh,cE,bp,bQ,ef] [1,cj,8190,b6,bc,x,ds,cj,A,y,l,t,w,bO,7680],p [d,bu,e,dc,ee,h,ef,bQ,b,j,bh,cE,bp,c,q] [1,ds,cj,b6,cj,x,7680,bc,A,y,l,t,w,bO,8190],p [d,c,cw,e,bC,bl,bu,bU,dO,bh,bY,bp,bb,da,dl] [1,45696,6208,47680,cf,x,22976,8320,4224,l,t,w,1984,bL,bH],p [d,bu,e,dk,D,bC,bl,c,cw,b,j,bh,bY,bp,dl] [1,6336,12672,6336,bS,cf,x,25344,16512,A,y,l,t,w,bH],p [d,e,bl,dP,c,bC,cw,bU,b,j,bh,bY,bp,bu,dl] [1,39936,x,M,43776,cf,b6,6336,A,y,l,t,w,cX,bH],p [d,bU,eg,bu,dc,bC,c,bl,b,j,bh,bY,bp,e,dl] [1,16512,3168,b5,b6,cf,48864,x,A,y,l,t,w,75552,bH],p [d,c,bl,dc,eg,bC,bu,bU,b,j,bh,bY,bp,e,dl] [1,48864,x,b6,3168,cf,b5,16512,A,y,l,t,w,75552,bH],p [d,c,bu,D,cN,W,fs,f,e,g,b,j,bh,cz,cR,cO] [5,V,dt,bB,-4280,V,cV,i,bA,i,bw,bv,J,M,N,-62894],p [d,g,bb,cN,bu,D,f,cO,e,b,bK,bT,cz,cR,ft] [5,i,V,-4280,dt,d8,i,-62894,V,bf,d7,J,M,N,cV],p [d,fu,c,bU,cN,e,bu,D,cO,cw,b,j,bh,cz,cR] [1,bH,38016,6336,-856,38016,cX,7680,cf,b6,A,y,l,t,w],p [d,c,d2,D,fv,W,bu,f,e,g,b,j,bh,cz,cR,cB] [15,cp,U,232128,32256,cp,-179136,cY,358272,cY,1209062880,76320,17775,5760,9915,dJ],p [d,d2,c,bb,D,bu,cw,f,e,W,b,g,bT,cz,cR,cB] [3,x,8448,b6,91008,-18624,21504,28224,27072,8448,du,28224,3555,co,1983,-2474],p [d,fw,cB,c,bU,bu,e,D,bl,cw,b,j,bh,cz,cR] [1,bH,cf,38016,6336,cX,38016,7680,x,b6,A,y,l,t,w],p [d,c,bu,D,W,cP,bU,f,e,g,b,j,bh,cz,cR,cQ] [1,31296,960,1856,9792,x,3584,9408,41088,9408,A,y,l,t,w,254]]
@[reducible] def c14:List FQ.C:=[p [d,o,D,g,W,h,f,e,c,b,j,q,br,b4,bz,b7,bs] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,M,N,z,z,J],p [d,o,D,g,W,h,f,e,c,b,j,q,br,be,bz,b7,bm] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,M,J,z,z,N],p [d,g,o,D,h,f,c,e,b,W,q,br,b4,bz,bb,b7,bs] [5,i,b2,bk,U,i,I,bi,bf,I,bd,M,N,z,bj,z,J],p [d,g,o,D,h,f,c,e,b,W,q,br,be,bz,bb,b7,bm] [5,i,b2,bk,U,i,I,bi,bf,I,bd,M,J,z,bj,z,N],p [d,o,b9,b1,h,f,c,e,b,j,bz,br,bt,cl,dd,g,q] [1,b8,b3,l,x,r,b0,b5,A,y,8767,t,w,l,8767,r,bg],p [d,g,o,D,h,f,c,e,b,W,q,br,b4,bz,b7,bb,bs] [5,i,b2,bk,U,i,I,bi,bf,I,bd,M,N,z,z,bj,J],p [d,g,o,D,h,f,c,e,b,W,q,br,be,bz,b7,bb,bm] [5,i,b2,bk,U,i,I,bi,bf,I,bd,M,J,z,z,bj,N],p [d,o,b9,b1,h,f,c,e,b,j,bz,br,bt,cl,g,dd,q] [1,b8,b3,l,x,r,b0,b5,A,y,8767,t,w,l,r,8767,bg],p [d,g,o,D,e,h,f,c,bx,b,bR,q,br,be,cF,bV,bm] [5,i,b2,bk,bi,U,i,I,z,bf,I,bd,M,J,z,bj,N],p [d,g,o,D,b7,h,f,c,e,b,W,q,br,b4,bz,bb,bs] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,M,N,z,bj,J],p [d,g,o,D,h,f,c,e,b,W,q,b7,br,b4,bz,bb,bs] [5,i,b2,bk,U,i,I,bi,bf,I,bd,z,M,N,z,bj,J],p [d,g,o,D,b7,h,f,c,e,b,W,q,br,be,bz,bb,bm] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,M,J,z,bj,N],p [d,g,o,b9,c,b1,h,f,e,b,j,bz,br,bt,cl,dd,q] [1,r,b8,b3,b0,l,x,r,b5,A,y,8767,t,w,l,8767,bg],p [d,bq,D,g,W,h,f,c,b,j,e,br,bt,bz,b7,o,q] [5,J,bB,i,V,U,i,V,bw,bv,bA,M,N,z,z,b2,bP],p [d,D,bq,W,h,f,c,b,j,q,e,br,b4,bz,b7,o,g] [5,bB,J,V,U,i,V,bw,bv,bP,bA,M,N,z,z,b2,i],p [d,D,bq,W,c,h,f,e,b,j,q,br,b4,bz,b7,o,g] [5,bB,J,V,V,U,i,bA,bw,bv,bP,M,N,z,z,b2,i],p [d,D,g,W,h,f,e,c,b,j,q,br,be,bz,b7,o,bm] [5,bB,i,V,U,i,bA,V,bw,bv,bd,M,J,z,z,b2,N],p [d,g,D,b7,h,f,bq,b,W,q,c,br,b4,bz,bb,o,e] [5,i,bk,z,U,i,J,bf,I,bP,I,M,N,z,bj,b2,bi],p [d,D,g,h,f,c,bq,b,W,q,b7,br,b4,bz,bb,o,e] [5,bk,i,U,i,I,J,bf,I,bP,z,M,N,z,bj,b2,bi],p [d,g,D,b7,h,f,c,e,b,W,q,br,be,bz,bb,o,bm] [5,i,bk,z,U,i,I,bi,bf,I,bd,M,J,z,bj,b2,N],p [d,o,D,g,W,h,f,e,c,b,j,bn,q,bt,bz,b7,bs] [5,b2,bB,i,V,U,i,bA,V,bw,bv,M,bd,N,z,z,J],p [d,o,D,g,W,h,f,e,c,b,j,bn,bJ,q,b4,b7,bs] [5,b2,bB,i,V,U,i,bA,V,bw,bv,M,z,bd,N,z,J],p [d,o,D,g,W,h,f,e,c,b,j,bn,q,b4,bJ,b7,bs] [5,b2,bB,i,V,U,i,bA,V,bw,bv,M,bd,N,z,z,J],p [d,o,D,g,W,h,f,e,c,b,j,bn,q,be,bJ,b7,bm] [5,b2,bB,i,V,U,i,bA,V,bw,bv,M,bd,J,z,z,N],p [d,g,o,D,h,f,c,e,b,W,bn,q,bt,bz,bb,b7,bs] [5,i,b2,bk,U,i,I,bi,bf,I,M,bd,N,z,bj,z,J],p [d,g,o,D,h,f,c,e,b,W,bn,q,b4,bJ,bb,b7,bs] [5,i,b2,bk,U,i,I,bi,bf,I,M,bd,N,z,bj,z,J],p [d,g,o,D,h,f,c,e,b,W,bn,q,be,bJ,bb,b7,bm] [5,i,b2,bk,U,i,I,bi,bf,I,M,bd,J,z,bj,z,N],p [d,g,o,D,b7,h,f,c,e,b,W,bn,q,bt,bz,bb,bs] [5,i,b2,bk,z,U,i,I,bi,bf,I,M,bd,N,z,bj,J],p [d,g,o,D,h,f,c,e,b,W,bn,bJ,q,b4,b7,bb,bs] [5,i,b2,bk,U,i,I,bi,bf,I,M,z,bd,N,z,bj,J],p [d,g,o,D,h,f,c,e,b,W,bn,q,b4,bJ,b7,bb,bs] [5,i,b2,bk,U,i,I,bi,bf,I,M,bd,N,z,z,bj,J],p [d,g,o,D,h,f,c,e,b,W,bn,q,be,bJ,b7,bb,bm] [5,i,b2,bk,U,i,I,bi,bf,I,M,bd,J,z,z,bj,N],p [d,g,o,D,c,h,f,bE,e,b,bR,bn,q,be,cF,bV,bm] [5,i,b2,bk,I,U,i,z,bi,bf,I,M,bd,J,z,bj,N]]
@[reducible] def c15:List FQ.C:=[p [d,g,o,D,h,f,c,e,b,W,bn,b7,q,b4,bJ,bb,bs] [5,i,b2,bk,U,i,I,bi,bf,I,M,z,bd,N,z,bj,J],p [d,g,o,D,b7,h,f,c,e,b,W,bn,q,be,bJ,bb,bm] [5,i,b2,bk,z,U,i,I,bi,bf,I,M,bd,J,z,bj,N],p [d,D,bq,W,b7,h,f,c,b,j,bn,e,q,bt,bz,o,g] [5,bB,J,V,z,U,i,V,bw,bv,M,bA,bP,N,z,b2,i],p [d,D,bq,W,h,f,c,b,j,bn,e,q,b4,bJ,b7,o,g] [5,bB,J,V,U,i,V,bw,bv,M,bA,bP,N,z,z,b2,i],p [d,D,bq,W,c,h,f,e,b,j,bn,q,b4,bJ,b7,o,g] [5,bB,J,V,V,U,i,bA,bw,bv,M,bP,N,z,z,b2,i],p [d,D,g,W,h,f,e,c,b,j,bn,q,be,bJ,b7,o,bm] [5,bB,i,V,U,i,bA,V,bw,bv,M,bd,J,z,z,b2,N],p [d,g,D,b7,h,f,bq,b,W,bn,c,q,bt,bz,bb,o,e] [5,i,bk,z,U,i,J,bf,I,M,I,bP,N,z,bj,b2,bi],p [d,D,g,h,f,c,bq,b,W,bn,b7,q,b4,bJ,bb,o,e] [5,bk,i,U,i,I,J,bf,I,M,z,bP,N,z,bj,b2,bi],p [d,g,D,b7,h,f,c,e,b,W,bn,q,be,bJ,bb,o,bm] [5,i,bk,z,U,i,I,bi,bf,I,M,bd,J,z,bj,b2,N],p [d,o,D,g,W,h,f,e,c,b,j,q,bs,bt,bz,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,J,N,z,z,M],p [d,o,D,g,W,h,f,e,c,b,j,q,bs,b4,bJ,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,J,N,z,z,M],p [d,o,D,g,W,h,f,e,c,b,j,q,bm,be,cb,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,N,J,z,z,M],p [d,g,o,D,h,f,c,e,b,W,q,bs,bt,bz,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,J,N,z,bj,z,M],p [d,g,o,D,h,f,c,e,b,W,q,bs,b4,bJ,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,J,N,z,bj,z,M],p [d,g,o,D,dm,h,f,c,e,b,bR,q,cF,b4,cl,bV,ba] [5,i,b2,bk,cr,U,i,I,bi,bf,I,22602,z,N,J,bj,M],p [d,g,o,D,b7,h,f,c,e,b,W,bl,bm,be,eh,bb,ba] [5,i,b2,bk,z,3182,i,I,bi,bf,I,1098,N,J,z,bj,M],p [d,o,D,g,h,f,c,bq,b,W,q,e,bz,bt,bb,b7,ba] [5,b2,bk,i,U,i,I,J,bf,I,bP,bi,z,N,bj,z,M],p [d,o,D,g,h,f,bE,bq,b,bR,q,c,e,b4,bV,cF,ba] [5,b2,bk,i,U,i,z,J,bf,I,bP,I,bi,N,bj,z,M],p [d,o,D,g,h,f,c,bq,b,W,q,bb,e,b4,cb,b7,ba] [5,b2,bk,i,U,i,I,J,bf,I,bP,bj,bi,N,z,z,M],p [d,g,o,D,h,f,c,e,b,W,q,bm,be,cb,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,N,J,z,bj,z,M],p [d,g,o,D,dm,h,f,c,e,b,bR,q,cF,b4,bV,cl,ba] [5,i,b2,bk,cr,U,i,I,bi,bf,I,22602,z,N,bj,J,M],p [d,g,o,D,b7,h,f,c,e,b,W,bl,bm,be,bb,eh,ba] [5,i,b2,bk,z,3182,i,I,bi,bf,I,1098,N,J,bj,z,M],p [d,g,o,D,h,f,c,e,b,W,q,b7,bs,bt,bz,bb,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,z,J,N,z,bj,M],p [d,g,o,D,h,f,c,e,b,W,q,b7,bs,b4,bJ,bb,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,z,J,N,z,bj,M],p [d,g,o,D,h,f,c,e,b,W,q,bm,be,cb,b7,bb,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,N,J,z,z,bj,M],p [d,g,o,D,bb,h,f,c,e,b,W,q,bm,be,b7,cb,ba] [5,i,b2,bk,bj,U,i,I,bi,bf,I,bd,N,J,z,z,M],p [d,g,o,D,cd,h,f,c,e,b,bR,q,cF,b4,cl,bV,ba] [5,i,b2,bk,cr,U,i,I,bi,bf,I,bd,z,N,J,bj,M],p [d,g,o,D,b7,h,f,c,e,b,W,q,bm,be,cb,bb,ba] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,N,J,z,bj,M],p [d,g,o,b9,c,cd,h,f,e,b,j,q,dd,b4,de,b1,ba] [1,r,b8,b3,b0,8767,x,r,b5,A,y,bg,l,w,l,8767,t],p [d,D,bq,W,c,h,f,e,b,j,q,b7,g,bt,bz,o,ba] [5,bB,J,V,V,U,i,bA,bw,bv,bP,z,i,N,z,b2,M],p [d,D,bq,W,c,h,f,e,b,j,q,b7,g,b4,bJ,o,ba] [5,bB,J,V,V,U,i,bA,bw,bv,bP,z,i,N,z,b2,M],p [d,D,bq,W,c,h,f,e,b,j,q,g,b4,cb,b7,o,ba] [5,bB,J,V,V,U,i,bA,bw,bv,bP,i,N,z,z,b2,M]]
@[reducible] def c16:List FQ.C:=[p [d,D,g,W,h,f,e,c,b,j,q,bm,be,cb,b7,o,ba] [5,bB,i,V,U,i,bA,V,bw,bv,bd,N,J,z,z,b2,M],p [d,D,g,h,f,c,bq,b,W,q,b7,e,bt,bz,bb,o,ba] [5,bk,i,U,i,I,J,bf,I,bP,z,bi,N,z,bj,b2,M],p [d,D,g,h,f,c,bq,b,W,q,b7,e,b4,bJ,bb,o,ba] [5,bk,i,U,i,I,J,bf,I,bP,z,bi,N,z,bj,b2,M],p [d,D,g,h,f,c,bq,b,W,q,b7,e,b4,cb,bb,o,ba] [5,bk,i,U,i,I,J,bf,I,bP,z,bi,N,z,bj,b2,M],p [d,g,D,b7,h,f,c,e,b,W,q,bm,be,cb,bb,o,ba] [5,i,bk,z,U,i,I,bi,bf,I,bd,N,J,z,bj,b2,M],p [d,o,D,g,W,h,f,e,c,b,j,q,be,bt,bz,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,J,N,z,z,M],p [d,o,D,g,W,h,f,e,c,b,j,q,be,b4,bJ,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,J,N,z,z,M],p [d,o,D,g,W,h,f,e,c,b,j,q,be,b4,cb,b7,ba] [5,b2,bB,i,V,U,i,bA,V,bw,bv,bd,J,N,z,z,M],p [d,o,D,g,W,b7,bC,f,e,c,b,j,cx,bl,bm,de,ba] [1,3800,5872,cW,4740,l,1826,cW,33488,28748,A,y,12004,x,w,l,t],p [d,g,o,D,h,f,c,e,b,W,q,be,bt,bz,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,J,N,z,bj,z,M],p [d,g,o,D,h,f,c,e,b,W,q,be,b4,bJ,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,J,N,z,bj,z,M],p [d,g,o,D,h,f,c,e,b,W,q,be,b4,cb,bb,b7,ba] [5,i,b2,bk,U,i,I,bi,bf,I,bd,J,N,z,bj,z,M],p [d,g,o,D,b7,bC,f,c,e,b,W,cx,bl,bm,de,bb,ba] [1,cW,3800,9264,l,1826,cW,25356,30096,bL,1348,12004,x,w,l,cq,t],p [d,g,o,D,b7,bC,f,c,e,b,W,cx,bl,bm,bb,de,ba] [1,cW,3800,9264,l,1826,cW,25356,30096,bL,1348,12004,x,w,cq,l,t],p [d,g,o,D,b7,h,f,c,e,b,W,q,be,bt,bz,bb,ba] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,J,N,z,bj,M],p [d,g,o,D,b7,h,f,c,e,b,W,q,be,b4,bJ,bb,ba] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,J,N,z,bj,M],p [d,g,o,D,b7,h,f,c,e,b,W,q,be,b4,cb,bb,ba] [5,i,b2,bk,z,U,i,I,bi,bf,I,bd,J,N,z,bj,M],p [d,g,bq,e7,c,e,f,bl,b,j,o,dn,e8,fx,dd,b1,ch] [5,19176,J,14732,172060,196800,19176,U,bw,bv,3200,N,60048,M,5760,6610,16650],p [d,bo,bl,dE,bU,ei,bC,dF,bu,b,j,bT,bW,ce,e,cC] [1,cq,x,y,35968,73632,73066,y,102816,A,y,l,t,w,bO,-23112],p [d,bo,ei,bU,bu,bC,bl,dE,dF,b,j,bT,bW,ce,e,cC] [1,cq,73632,35968,102816,73066,x,y,y,A,y,l,t,w,bO,-23112],p [d,bo,dE,bu,bU,bC,ej,bl,dF,b,j,bh,cE,bp,e,cv] [1,cq,y,102816,35968,73066,73632,x,y,A,y,l,t,w,bO,23112],p [d,bo,bl,ej,bU,bC,bu,dE,dF,b,j,bh,cE,bp,e,cv] [1,cq,x,73632,35968,73066,102816,y,y,A,y,l,t,w,bO,23112]]
@[reducible] def c17:List FQ.C:=[p [d,o,D,g,W,b7,h,f,e,c,b,j,ek,br,bt,de,dQ,q] [5,b2,bB,i,V,J,U,i,bA,V,bw,bv,cr,M,N,J,cr,bd],p [d,g,o,b1,D,h,f,c,e,b,bR,br,bt,ek,ci,bV,cl,q] [10,132348,76536,11850,169712,8560,132348,94984,223888,806092800,71284,3840,6610,26301,26301,33920,11850,136188],p [d,o,D,g,W,cb,h,f,e,c,b,j,q,dQ,b4,cn,b7,ba] [5,b2,bB,i,V,cr,U,i,bA,V,bw,bv,bd,J,N,J,cr,M],p [d,g,o,D,cd,h,f,c,e,b,bR,q,ci,b4,cn,bV,cF,ba] [5,i,b2,bk,cr,U,i,I,bi,bf,I,bd,J,N,J,bj,cr,M],p [d,g,o,D,cd,h,f,c,e,b,bR,q,ci,b4,cn,cF,bV,ba] [5,i,b2,bk,cr,U,i,I,bi,bf,I,bd,J,N,J,cr,bj,M],p [d,g,o,b9,c,b1,e,f,bl,b,j,fy,dm,dG,cl,fz,dd,ch] [1,r,b8,b3,b0,7478,b5,r,x,A,y,w,6293,t,l,co,1322,3330],p [d,bq,D,cl,bR,cF,c,f,e,bl,b,j,g,dG,dn,ci,o,ch] [5,3367,bB,2558,V,9168,V,i,bA,U,bw,bv,i,M,N,5760,b2,76362],p [d,bl,cx,b1,D,ci,g,f,c,cn,b,bR,e,el,dH,bV,o,ch] [3,2568,2660,3456,48944,7521,39212,39212,32140,3555,du,19908,69136,co,1983,b6,21976,40074],p [d,bl,cx,b1,D,ci,g,f,c,cn,b,bR,e,dG,dn,bV,o,ch] [1,x,1680,1322,15408,2337,12844,12844,11960,l,bL,5956,23952,t,w,cq,6872,12678]]
@[reducible] def c18:List FQ.C:=[p [d,o,D,g,W,b7,c,f,e,bl,b,j,dH,dp,bT,de,fA,dQ,ch] [5,b2,bB,i,V,2558,V,i,bA,U,bw,bv,N,M,3367,2558,5760,6610,62894],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,el,cx,cn,em,bV,dR,ch] [3,2568,21976,3456,48944,3555,39212,39212,32140,69136,du,19908,co,2660,3555,1983,b6,3966,40074],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,dn,cn,cx,dp,bV,dR,ch] [1,x,6872,1322,15408,l,12844,12844,11960,23952,bL,5956,w,l,1680,t,cq,co,12678],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,dn,cx,dp,dS,bV,cn,ch] [1,x,3800,1322,9264,l,cW,cW,20408,30096,bL,1348,w,7056,t,co,cq,l,8070],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,cn,dp,dH,dR,bV,cl,ch] [1,x,7832,962,17328,1545,13324,13324,9320,22032,bL,7396,223,t,w,co,cq,962,14118],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,dp,dm,cn,dH,bV,dS,ch] [3,2568,21976,1330,48944,7521,39212,39212,29480,69136,du,19908,co,1330,3555,1983,b6,3456,40074],p [d,bl,o,b1,D,ci,g,f,c,e,b,bR,em,cn,dm,dG,bV,dS,ch] [1,x,6872,840,15408,2337,12844,12844,10280,23952,bL,5956,w,l,840,t,cq,1322,12678]]
end _F281_0
private theorem _k0:W.ok 2 _F281_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 3 _F281_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F281_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 3 _F281_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 6 _F281_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 7 _F281_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 8 _F281_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 9 _F281_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 13 _F281_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 14 _F281_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 15 _F281_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 15 _F281_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 15 _F281_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 15 _F281_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 16 _F281_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 16 _F281_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 16 _F281_0.c16=true:=by decide +kernel
private theorem _k17:W.ok 17 _F281_0.c17=true:=by decide +kernel
private theorem _k18:W.ok 18 _F281_0.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem JoinG73p128x425bpsidnewD3:JRulesB72 .d .psi 128 ⟨29184,29184,-78720,18816,20544,-39360,-10368,0,856,78720,0,80609280,-12162,0,1185,0,384⟩ 661 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 128≤z ∨ 4*(k-r+w)≤ -3*128 ∨ (4*(k-r+w)= -2*128 ∧ 4*128≤yJ ∧ -4*128≤yW) ∨ (4*(k-r+w)= -128 ∧ 2*128≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,j6,y6,o6⟩|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6⟩
  ·rcases (Narrow73.zero0 mix q4 (by decide)) with ⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1,o5⟩
   ·exact W.g13 _k8 0 q4 erz ezr t6 o8 un j6 o6 o1
   ·exact W.g13 _k8 1 q4 erz ezr t6 o8 un j6 o6 o5
  ·rcases (Narrow73.zero1 mix q4 (by decide)) with ⟨q6,j5⟩|⟨q6,j5,y4⟩
   ·exact W.g13 _k8 2 ezr t6 erz o8 un t7 j6 j5 q4
   ·exact W.g13 _k8 3 ezr t6 erz o8 un t7 j6 y4 q4
  ·rcases h.noGPay with q6|⟨q6,j5⟩|q6
   ·exact False.elim (W.f8 _k6 0 h.so hz.hw h.q.he.1 az q6 h.b0 h.q.hv.1 t5 q4)
   ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q3,q8⟩
    ·exact W.g13 _k8 4 un t6 erz ezr t7 j6 q8 q6 q4
   ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩
    ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q2,j4⟩
     ·exact W.g13 _k8 4 un t6 erz ezr t7 j6 j4 q3 q4
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g14 _k9 0 h.limit re t3 t6 q8 o8 ut t7 j6 q1 q2 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact W.g14 _k9 1 t8 ez vr t5 t6 q8 o8 ut t7 j6 q1 j4 q4
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 10 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 5 erz re t6 q2 o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact W.g13 _k8 6 ez t5 vr t8 t6 erz o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 10 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 7 re erz t6 q2 o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact W.g13 _k8 8 vr ez erz t6 t8 t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 10 q0 q4)
    ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q2,j4⟩
     ·exact W.g13 _k8 9 ezr erz t6 o8 un t7 j6 j4 q4
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 10 erz q2 t6 re o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact W.g13 _k8 11 erz ez t8 t6 vr t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 10 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero2 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 10 erz q2 t6 re o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 7 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact False.elim (W.f3 _k1 8 q0 q4)
      ·exact W.g13 _k8 11 erz ez t8 t6 vr t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 9 q0 q4)
      ·exact False.elim (W.f3 _k1 10 q0 q4)
  ·rcases h.noGPay with q6|⟨q6,j5⟩|q6
   ·exact False.elim (W.f8 _k6 1 h.so hz.hw h.q.he.1 az q6 h.b0 h.q.hv.1 t5 q4)
   ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q3,q8⟩
    ·exact W.g13 _k8 12 un t6 erz ezr t7 j6 q8 q6 q4
   ·rcases h.zeros60 with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩|⟨q3,q8,j8,o2⟩
    ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q2,j4⟩
     ·exact W.g13 _k8 12 un t6 erz ezr t7 j6 j4 q3 q4
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g14 _k9 2 h.limit re t3 t6 q8 o8 ut t7 j6 q1 q2 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact W.g14 _k9 3 t8 ez vr t5 t6 q8 o8 ut t7 j6 q1 j4 q4
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 14 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 13 erz re t6 q2 o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact W.g13 _k8 14 ez t5 vr t8 t6 erz o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 14 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 15 re erz t6 q2 o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact W.g13 _k8 16 vr ez erz t6 t8 t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 14 q0 q4)
    ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q2,j4⟩
     ·exact W.g13 _k8 17 ezr erz t6 o8 un t7 j6 j4 q4
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 18 erz q2 t6 re o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact W.g13 _k8 19 erz ez t8 t6 vr t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 14 q0 q4)
    ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
     ·rcases (Narrow73.zero3 mix q4 (by decide)) with ⟨q0,q1⟩
      ·exact W.g13 _k8 18 erz q2 t6 re o8 ut t7 j6 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases mix with ⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0,o3⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 11 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact False.elim (W.f3 _k1 12 q0 q4)
      ·exact W.g13 _k8 19 erz ez t8 t6 vr t5 o8 ut t7 j6 q1 q4
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 13 q0 q4)
      ·exact False.elim (W.f3 _k1 14 q0 q4)
  ·rcases cashZ with q6|q6|⟨q6,j5,y4⟩|⟨q6,j5⟩|q6
   ·rcases (Narrow73.zero4 mix q4 (by decide)) with ⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact W.g13 _k8 20 ez kwz t3 t6 t8 kz o8 ut t7 j6 j8 q4
    ·exact W.g13 _k8 21 ez kwz t3 t6 t8 kz o8 ut t7 j6 j8 q4
    ·exact W.g13 _k8 22 ez t3 t6 t8 kz o8 ut kwz t7 j6 q8 q3
   ·rcases (Narrow73.zero4 mix q4 (by decide)) with ⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k1 21 q3 q6)
    ·exact False.elim (W.f3 _k1 21 q3 q6)
    ·exact W.g13 _k8 23 ez kwz t3 t6 t8 kz o8 ut t7 j6 q8 q6
   ·exact W.g13 _k8 24 ez kwz t3 t6 t8 kz o8 ut t7 j6 y4 q6
   ·rcases (Narrow73.zero4 mix q4 (by decide)) with ⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact W.g13 _k8 20 ez kwz t3 t6 t8 kz o8 ut t7 j6 j8 q4
    ·exact W.g13 _k8 21 ez kwz t3 t6 t8 kz o8 ut t7 j6 j8 q4
    ·exact False.elim (W.f3 _k1 22 q6 q3)
   ·exact False.elim (W.f3 _k1 23 q6 q4)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.q.he.1;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t6:=h.q.hc;have t7:=h.q.hL;have t8:=h.q.hi;have w0:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,j6⟩|⟨q4,j6⟩|⟨q4,j6,y6⟩|⟨q4,j6,y6⟩|⟨q4,j6⟩
  ·rcases hf with q6|q6
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact W.g14 _k9 4 t8 q6 ie h.q.hK w8 t6 w7 t3 o8 ut t7 j6 q8 hg
    ·exact W.g14 _k9 5 w8 q3 ie t8 t5 t6 w7 q6 o8 ut t7 j6 j8 hg
    ·exact False.elim (W.f3 _k1 24 q4 q3)
    ·exact False.elim (W.f3 _k1 25 q4 q3)
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact W.g15 _k10 0 q4 q6 ie w8 w0 t6 w7 t2 t8 o8 ut t7 j6 q8 hg
    ·exact W.g15 _k10 1 w8 q4 ie t2 t6 w7 av q6 o8 un t7 j6 j8 hg
    ·exact False.elim (W.f3 _k1 24 q4 q3)
    ·exact False.elim (W.f3 _k1 25 q4 q3)
  ·rcases hf with q6|q6
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k1 26 q4 q3)
    ·exact W.g14 _k9 6 w8 q4 t5 t8 t6 w7 ie q6 o8 ut t7 j6 j8 hg
    ·exact False.elim (W.f3 _k1 8 q4 q3)
    ·exact False.elim (W.f3 _k1 12 q4 q3)
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k1 26 q4 q3)
    ·rcases splitGap53 h.q.hp (by decide) (70) with q2|q2
     ·rcases step53 r (140) with q0|q0
      ·exact False.elim (W.f8 _k6 2 h.q.hv.1 q4 w8 w0 t5 w7 q6 q0 hg)
      ·exact W.g15 _k10 2 hg q4 q0 t5 w8 t6 w7 av q6 o8 un t7 j6 j8 q2
     ·rcases h.bucket hg with q0|⟨q0,q1⟩|⟨q0,q1⟩|⟨q0,q1⟩
      ·exact W.g14 _k9 7 cm q4 ie q2 q0 w7 t8 o8 ut t7 j6 j8 w8 t2
      ·exact W.g15 _k10 3 t8 q4 q1 w0 q6 ie w7 w8 t2 o8 ut t7 j6 j8 q0
      ·exact W.g15 _k10 4 q1 t2 w8 w0 q6 q4 w7 ie t8 o8 ut t7 j6 j8 q0
      ·exact W.g15 _k10 5 q4 t2 w8 w0 q1 q6 w7 ie t8 o8 ut t7 j6 j8 q0
    ·exact False.elim (W.f3 _k1 8 q4 q3)
    ·exact False.elim (W.f3 _k1 12 q4 q3)
  ·rcases id hp with q6|⟨q6,j5⟩|q6
   ·exact False.elim (W.f3 _k1 27 q6 q4)
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k1 28 q3 q4)
    ·exact False.elim (W.f3 _k1 27 q8 q4)
    ·exact W.g14 _k9 8 w8 ie t6 her gr w7 t2 t8 o8 ut j5 y6 j8 q4
    ·exact False.elim (W.f3 _k1 29 q6 q3)
   ·rcases h.bucket hg with q3|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k1 25 q2 q6)
     ·exact False.elim (W.f3 _k1 30 j4 q6)
     ·exact False.elim (W.f3 _k1 29 q2 q6)
     ·exact W.g14 _k9 9 hw ie q3 her t3 cm t8 o8 ut t7 y6 j4 q6
    ·rcases hf with q2|q2
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 25 q0 q6)
      ·exact False.elim (W.f3 _k1 30 q1 q6)
      ·exact False.elim (W.f3 _k1 29 q0 q6)
      ·exact W.g14 _k9 10 w8 t5 q8 t8 q2 ie w7 ut q3 o8 t7 y6 q1 q6
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 25 q0 q6)
      ·exact False.elim (W.f3 _k1 30 q1 q6)
      ·exact False.elim (W.f3 _k1 29 q0 q6)
      ·exact W.g15 _k10 6 w8 av q8 q2 ie w7 j6 q3 o8 un t7 y6 q1 t2
    ·rcases hf with q2|q2
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 25 q0 q6)
      ·exact False.elim (W.f3 _k1 30 q1 q6)
      ·exact False.elim (W.f3 _k1 29 q0 q6)
      ·exact W.g14 _k9 11 q3 w8 t5 ie t8 q2 w7 ut q8 o8 t7 y6 q1 q6
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k1 25 q0 q6)
      ·exact False.elim (W.f3 _k1 30 q1 q6)
      ·exact False.elim (W.f3 _k1 31 q6 q0)
      ·exact W.g15 _k10 7 q3 w8 av t2 q2 w7 ie q8 o8 un t7 y6 q1 j6
    ·rcases hf with q2|q2
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k2 0 q6 q0)
      ·exact False.elim (W.f3 _k2 1 q6 q1)
      ·exact False.elim (W.f3 _k1 31 q6 q0)
      ·exact W.g14 _k9 12 q2 t5 ie t8 q8 q6 w7 ut w8 o8 t7 y6 q1 q3
     ·rcases costs53 mix hp with ⟨q0,q1⟩|⟨q0,q1,q7⟩|⟨q0,q1,q7⟩|⟨q0,q1⟩
      ·exact False.elim (W.f3 _k2 0 q6 q0)
      ·exact False.elim (W.f3 _k2 1 q6 q1)
      ·exact False.elim (W.f3 _k1 31 q6 q0)
      ·exact W.g15 _k10 8 q2 ie av t2 q8 j6 w7 w8 o8 un t7 y6 q1 q3
  ·rcases h.bucket hg with q6|⟨q6,j5⟩|⟨q6,j5⟩|⟨q6,j5⟩
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k2 2 q3 q4)
    ·exact False.elim (W.f3 _k2 3 q8 q4)
    ·exact False.elim (W.f3 _k2 4 q3 q4)
    ·exact W.g14 _k9 13 hw ie q6 her t3 ut cm o8 t8 t7 y6 q8 q4
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k2 2 q3 q4)
    ·exact False.elim (W.f3 _k2 3 q8 q4)
    ·exact False.elim (W.f3 _k2 4 q3 q4)
    ·exact W.g14 _k9 14 hw j5 ie t3 gr q6 t8 o8 ut t7 y6 q8 q4
   ·rcases hf with q3|q3
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 2 q2 q4)
     ·exact False.elim (W.f3 _k2 3 j4 q4)
     ·exact False.elim (W.f3 _k2 4 q2 q4)
     ·exact W.g14 _k9 15 w8 t5 ie t8 j5 q3 w7 ut q6 o8 t7 y6 j4 j6
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 2 q2 q4)
     ·exact False.elim (W.f3 _k2 3 j4 q4)
     ·exact False.elim (W.f3 _k2 4 q2 q4)
     ·exact W.g15 _k10 9 w8 ie t2 j5 q3 w7 av q6 o8 un t7 y6 j4 j6
   ·rcases hf with q3|q3
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 2 q2 q4)
     ·exact False.elim (W.f3 _k2 3 j4 q4)
     ·exact False.elim (W.f3 _k2 4 q2 q4)
     ·exact W.g14 _k9 16 w8 t5 ie t8 j5 q3 w7 ut q6 o8 t7 y6 j4 j6
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 2 q2 q4)
     ·exact False.elim (W.f3 _k2 3 j4 q4)
     ·exact False.elim (W.f3 _k2 4 q2 q4)
     ·exact W.g15 _k10 10 w8 av t2 j5 q3 w7 ie q6 o8 un t7 y6 j4 j6
  ·rcases h.bucket hg with q6|⟨q6,j5⟩|⟨q6,j5⟩|⟨q6,j5⟩
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k2 5 q3 q4)
    ·exact False.elim (W.f3 _k2 6 q8 q4)
    ·exact False.elim (W.f3 _k2 7 q3 q4)
    ·exact W.g14 _k9 17 hw ie q6 her t3 o8 cm t8 ut t7 j6 q8 q4
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k2 5 q3 q4)
    ·exact False.elim (W.f3 _k2 6 q8 q4)
    ·exact False.elim (W.f3 _k2 7 q3 q4)
    ·exact W.g14 _k9 18 hw j5 ie t3 gr q6 t8 o8 ut t7 j6 q8 q4
   ·rcases costs53 mix hp with ⟨q3,q8⟩|⟨q3,q8,j8⟩|⟨q3,q8,j8⟩|⟨q3,q8⟩
    ·exact False.elim (W.f3 _k2 5 q3 q4)
    ·exact False.elim (W.f3 _k2 6 q8 q4)
    ·exact False.elim (W.f3 _k2 7 q3 q4)
    ·exact W.g14 _k9 19 hw ie t3 q6 gr cm t8 o8 ut t7 j6 q8 q4
   ·rcases hf with q3|q3
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 5 q2 q4)
     ·exact False.elim (W.f3 _k2 6 j4 q4)
     ·exact False.elim (W.f3 _k2 7 q2 q4)
     ·exact W.g14 _k9 20 w8 t5 ie t8 j5 q3 w7 ut q6 o8 t7 j6 j4 ef
    ·rcases costs53 mix hp with ⟨q2,j4⟩|⟨q2,j4,y5⟩|⟨q2,j4,y5⟩|⟨q2,j4⟩
     ·exact False.elim (W.f3 _k2 5 q2 q4)
     ·exact False.elim (W.f3 _k2 6 j4 q4)
     ·exact False.elim (W.f3 _k2 7 q2 q4)
     ·exact W.g15 _k10 11 ef ie hw j5 q3 w7 t2 q6 t8 o8 un t7 j6 j4 av
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.q.he.1;have t3:=h.q.he.2;have t5:=h.q.hv.2;have t6:=h.q.hc;have t8:=h.q.hi;have t9:=h.q.hr;have w0:=h.q.ha;have w7:=h.b0;have w8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=t9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j7|j7
  ·specialize eqn2 j7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 j7
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn j7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q3|q3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g17 _k17 0 hk t2 w8 w0 q6 t6 w7 ie t8 o8 ut wax0 wax1 q1 lmu3 q2 hg
       ·exact W.g16 _k14 0 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 j0 wax0 q2 q1
       ·exact W.g16 _k14 0 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 j0 wax0 q2 q1
       ·exact W.g16 _k14 1 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 q0 wax0 q2 q7
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k10 12 hk t5 q2 t6 w7 t8 ie o8 ut wax0 wax1 q1 lmu w8 hg
       ·exact W.g15 _k10 13 hk t5 q2 t6 w7 t8 ie o8 ut hg wax1 j0 wax0 w8 q1
       ·exact W.g15 _k10 13 hk t5 q2 t6 w7 t8 ie o8 ut hg wax1 j0 wax0 w8 q1
       ·exact W.g15 _k10 14 hk t5 q2 t6 w7 t8 ie o8 ut hg wax1 q0 wax0 w8 q7
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k10 12 hk t5 q3 t6 w7 t8 ie o8 ut q0 wax1 q1 lmu2 w8 hg
       ·exact W.g16 _k14 2 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 j0 wax0 av q2 q1
       ·exact W.g16 _k14 2 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 j0 wax0 av q2 q1
       ·exact W.g16 _k14 3 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 q0 wax0 av q2 q7
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k14 4 hk t5 q3 t6 w7 t8 ie o8 ut wax0 wax1 q1 lmu2 q2 w8 hg
       ·exact W.g15 _k10 15 hk t5 t6 w7 t8 ie o8 ut hg wax1 j0 wax0 q2 w8 q1
       ·exact W.g15 _k10 15 hk t5 t6 w7 t8 ie o8 ut hg wax1 j0 wax0 q2 w8 q1
       ·exact W.g15 _k10 16 hk t5 t6 w7 t8 ie o8 ut hg wax1 q0 wax0 q2 w8 q7
    ·rcases nearDiv53 nuq3 with q3|⟨q3,q8⟩
     ·rcases nu2 with q2|q2
      ·rcases nearDiv53 nuq2 with q0|⟨q0,q1⟩
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g17 _k17 1 w8 hk q6 t2 t6 w7 t8 ie o8 w0 wax1 j9 wax0 q5 av lmu3 hg
         ·exact W.g16 _k14 5 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 y1 wax0 q5 av j9
         ·exact W.g16 _k14 5 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 y1 wax0 q5 av j9
         ·exact W.g16 _k14 6 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 j1 wax0 q5 av y0
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g16 _k14 7 hk t5 q6 t6 w7 t8 ie o8 ut wax0 wax1 j9 lmu3 w8 q5 hg
         ·exact W.g15 _k10 17 hk t5 t6 w7 t8 ie o8 ut hg wax1 y1 wax0 w8 q5 j9
         ·exact W.g15 _k10 17 hk t5 t6 w7 t8 ie o8 ut hg wax1 y1 wax0 w8 q5 j9
         ·exact W.g15 _k10 18 hk t5 t6 w7 t8 ie o8 ut hg wax1 j1 wax0 w8 q5 y0
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 0 j1 q1 hg)
         ·exact False.elim (W.f2 _k0 1 q1 hg j1)
         ·exact False.elim (W.f2 _k0 2 q1 j1 hg)
         ·exact W.g16 _k14 8 w8 hk t2 ie t6 w7 t8 wax0 o8 w0 hg wax1 j1 q5 av y0
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 0 j1 q1 hg)
         ·exact False.elim (W.f2 _k0 1 q1 hg j1)
         ·exact False.elim (W.f2 _k0 3 q1 hg j1)
         ·exact W.g15 _k10 19 t5 hk t6 w7 t8 ie o8 ut hg wax1 j1 wax0 w8 q5 y0
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k14 7 hk t5 q6 t6 w7 t8 ie o8 ut q5 wax1 q9 lmu3 w8 q2 hg
        ·exact W.g16 _k14 9 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg wax1 j3 wax0 av q9
        ·exact W.g16 _k14 10 w8 hk t2 t6 w7 t8 ie o8 w0 hg q0 wax1 j3 wax0 av q9
        ·exact W.g16 _k14 11 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg wax1 q5 wax0 av j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k14 12 w8 hk t5 t8 q6 t6 w7 ie o8 ut wax0 wax1 q9 lmu3 q0 hg
        ·exact W.g15 _k10 20 w8 hk t5 t8 t6 w7 ie o8 ut hg wax1 j3 wax0 q0 q9
        ·exact W.g15 _k10 20 w8 hk t5 t8 t6 w7 ie o8 ut hg wax1 j3 wax0 q0 q9
        ·exact W.g15 _k10 21 w8 hk t5 t8 t6 w7 ie o8 ut hg wax1 q5 wax0 q0 j2
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k14 13 q3 t2 w8 w0 t6 w7 t8 o8 ut ie wax1 q9 wax0 q0 hk hg
        ·exact W.g16 _k14 14 t2 q3 w0 t6 w7 t8 o8 ut hg ie wax1 j3 wax0 q0 hk w8
        ·exact W.g16 _k14 15 t2 q3 w0 t8 t6 w7 ie o8 ut hg wax1 j3 wax0 q0 hk w8
        ·exact W.g16 _k14 16 t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 q5 wax0 q0 hk j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k10 22 q3 t5 q0 t6 w7 ie o8 ut t8 wax1 q9 wax0 w8 hk hg
        ·exact W.g15 _k10 23 t5 q0 t6 w7 q3 o8 ut hg t8 wax1 j3 wax0 w8 hk ie
        ·exact W.g15 _k10 24 t5 q0 t6 w7 t8 q3 o8 ut hg wax1 j3 wax0 w8 hk ie
        ·exact W.g15 _k10 25 t5 q0 t6 w7 t8 ie o8 ut hg wax1 q5 wax0 w8 hk j2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k10 22 q3 t5 q2 t6 w7 ie o8 ut t8 wax1 q9 q5 w8 hk hg
        ·exact W.g16 _k14 17 w8 t2 q0 t6 w7 q3 o8 w0 hg t8 wax1 j3 wax0 av hk ie
        ·exact W.g16 _k14 18 t2 w8 t6 w7 t8 q3 o8 w0 hg q0 wax1 j3 wax0 av hk ie
        ·exact W.g16 _k14 19 w8 t2 q0 t6 w7 t8 ie o8 w0 hg wax1 q5 wax0 av hk j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k10 26 w8 q3 t5 t8 hk t6 w7 o8 ut ie wax1 q9 wax0 q0 hg
        ·exact W.g15 _k10 27 w8 t5 t8 q3 t6 w7 o8 ut hg ie wax1 j3 wax0 q0 hk
        ·exact W.g15 _k10 28 w8 t5 t8 ie t6 w7 o8 ut hg q3 wax1 j3 wax0 q0 hk
        ·exact W.g15 _k10 29 w8 t5 t8 hk t6 w7 ie o8 ut hg wax1 q5 wax0 q0 j2
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q3|q3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k14 20 hk t2 w8 w0 t6 w7 ie t8 o8 ut wax3 hg q1 q0 q3 wax1
       ·exact W.g16 _k14 21 hk t2 w8 w0 t6 w7 ie t8 o8 ut wax3 wax0 hg j0 q2 wax1
       ·exact W.g16 _k14 22 hk t2 w8 w0 t6 w7 ie t8 o8 ut wax3 hg j0 wax0 q2 wax1
       ·exact W.g16 _k14 23 hk t2 w8 w0 t6 w7 ie t8 o8 ut wax3 hg q0 wax0 q2 q7
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k14 24 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 hg q1 q0 av q3 wax1
       ·exact W.g15 _k10 30 w8 hk q2 t3 t6 w7 t8 ie o8 ut wax3 wax0 hg j0 wax1
       ·exact W.g15 _k10 31 w8 hk q2 t3 t6 w7 t8 ie o8 ut wax3 hg j0 wax0 wax1
       ·exact W.g15 _k11 0 w8 hk q2 t3 t6 w7 t8 ie o8 ut wax3 hg q0 wax0 q7
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k11 1 hk t5 q3 t6 w7 t8 ie o8 ut wax3 hg q1 q0 w8 wax1
       ·exact W.g15 _k10 30 w8 hk q3 t3 t6 w7 t8 ie o8 ut wax3 q0 hg j0 wax1
       ·exact W.g16 _k14 25 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 hg j0 wax0 av q2 wax1
       ·exact W.g16 _k14 26 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 hg q0 wax0 av q2 q7
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k11 1 hk t5 q3 t6 w7 t8 ie o8 ut wax3 hg q1 q0 w8 wax1
       ·exact W.g15 _k11 2 w8 hk t3 t6 w7 t8 ie o8 ut wax3 wax0 hg j0 q2 wax1
       ·exact W.g15 _k11 3 w8 hk t3 t6 w7 t8 ie o8 ut wax3 hg j0 q2 wax0 wax1
       ·exact W.g15 _k11 4 w8 hk t3 t6 w7 t8 ie o8 ut wax3 hg q0 q2 wax0 q7
    ·rcases nearDiv53 nuq3 with q3|⟨q3,q8⟩
     ·rcases nu2 with q2|q2
      ·rcases nearDiv53 nuq2 with q0|⟨q0,q1⟩
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g16 _k14 27 w8 hk t2 q2 t6 w7 t8 ie o8 w0 wax3 hg j9 j1 av wax1
         ·exact W.g16 _k14 28 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 wax0 hg y1 q5 av wax1
         ·exact W.g16 _k14 29 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 hg y1 wax0 q5 av wax1
         ·exact W.g16 _k14 30 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 hg j1 wax0 q5 av y0
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g16 _k14 27 w8 hk t2 q2 t6 w7 t8 ie o8 w0 wax3 hg j9 j1 av wax1
         ·exact W.g15 _k11 2 w8 hk t3 t6 w7 t8 ie o8 ut wax3 wax0 hg y1 q5 wax1
         ·exact W.g15 _k11 5 w8 hk t3 t6 w7 t8 ie o8 ut wax3 hg y1 wax0 q5 wax1
         ·exact W.g15 _k11 6 w8 hk t3 t6 w7 t8 ie o8 ut wax3 hg j1 wax0 q5 y0
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 4 q1 hg j1)
         ·exact False.elim (W.f2 _k0 5 q1 j1 hg)
         ·exact False.elim (W.f2 _k0 2 q1 j1 hg)
         ·exact W.g16 _k14 31 w8 hk t2 t8 t6 w7 wax0 ie o8 w0 wax3 hg j1 q5 av y0
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 4 q1 hg j1)
         ·exact False.elim (W.f2 _k0 5 q1 j1 hg)
         ·exact False.elim (W.f2 _k0 3 q1 hg j1)
         ·exact W.g15 _k11 7 t5 hk t6 w7 t8 ie o8 ut wax3 hg j1 wax0 w8 q5 y0
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 8 hk t5 t6 w7 t8 ie o8 ut wax3 hg q9 q5 w8 q2 wax1
        ·exact W.g15 _k11 2 w8 hk t3 t6 w7 t8 ie o8 ut wax3 q5 hg j3 q2 wax1
        ·exact W.g16 _k15 0 w8 hk t2 t6 w7 t8 ie o8 w0 wax3 q0 hg j3 wax0 av wax1
        ·exact W.g16 _k15 1 w8 hk t2 q0 t6 w7 t8 ie o8 w0 wax3 hg q5 wax0 av j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 9 w8 hk t5 t8 t6 w7 ie o8 ut wax3 hg q9 q5 q2 wax1
        ·exact W.g15 _k11 10 w8 hk t5 t8 t6 w7 ie o8 ut wax3 wax0 hg j3 q0 wax1
        ·exact W.g15 _k11 11 w8 hk t5 t8 t6 w7 ie o8 ut wax3 hg j3 wax0 q0 wax1
        ·exact W.g15 _k11 12 w8 hk t5 t8 t6 w7 ie o8 ut wax3 hg q5 wax0 q0 j2
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k15 2 t2 q3 w0 q2 t6 w7 t8 o8 ut wax3 ie hg q9 q5 hk w8
        ·exact W.g16 _k15 3 t2 q3 w0 t6 w7 t8 o8 ut wax3 ie hg j3 wax0 q0 hk w8
        ·exact W.g16 _k15 4 t2 q3 w0 t8 t6 w7 ie o8 ut wax3 hg j3 wax0 q0 hk w8
        ·exact W.g16 _k15 5 t2 w8 w0 t6 w7 ie t8 o8 ut wax3 hg q5 wax0 q0 hk j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k15 6 w8 t2 q2 t6 w7 q3 o8 w0 wax3 t8 hg q9 q5 av hk ie
        ·exact W.g15 _k11 13 w8 q0 t3 t6 w7 q3 o8 ut wax3 t8 hg j3 wax0 hk ie
        ·exact W.g15 _k11 14 q0 t3 w8 t6 w7 t8 q3 o8 ut wax3 hg j3 wax0 hk ie
        ·exact W.g15 _k11 15 w8 q0 t3 t6 w7 t8 ie o8 ut wax3 hg q5 wax0 hk j2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 16 t5 q2 t6 w7 q3 o8 ut wax3 t8 hg q9 q5 w8 hk ie
        ·exact W.g15 _k11 13 w8 q2 t3 t6 w7 q3 o8 ut wax3 t8 hg j3 q5 hk ie
        ·exact W.g16 _k15 7 t2 w8 t6 w7 t8 q3 o8 w0 wax3 q0 hg j3 wax0 av hk ie
        ·exact W.g16 _k15 8 w8 t2 q0 t6 w7 t8 ie o8 w0 wax3 hg q5 wax0 av hk j2
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 17 w8 t5 t8 hk t6 w7 o8 ut wax3 ie hg q9 q3 q2 q5
        ·exact W.g15 _k11 18 w8 t5 t8 hk t6 w7 ie o8 ut wax3 wax0 hg j3 q3 q0
        ·exact W.g15 _k11 19 w8 t5 t8 ie t6 w7 o8 ut wax3 hk hg j3 q3 q0 wax0
        ·exact W.g15 _k11 20 w8 t5 t8 hk t6 w7 ie o8 ut wax3 hg q5 wax0 q0 j2
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q3|q3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k15 9 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 q1 q0 q3 wax3
       ·exact W.g16 _k15 10 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax1 j0 q0 q3 wax3
       ·exact W.g17 _k17 2 hk t2 w8 w0 wax0 t6 w7 ie t8 o8 ut hg q6 j0 lmu3 q2 wax3
       ·exact W.g16 _k15 11 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg q7 q0 wax0 q2 wax3
      ·rcases nearDiv53 nuq3 with q0|⟨q0,q1⟩
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k15 12 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 q9 q5 av q3 wax3
        ·exact W.g16 _k15 13 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax1 j3 q5 av q3 wax3
        ·exact W.g16 _k15 14 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg q6 j3 lmu3 av wax3
        ·exact W.g16 _k15 15 w8 hk t2 q6 t6 w7 t8 ie o8 w0 cm j2 q5 q0 av wax3
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k15 16 hk t2 w8 t6 w7 t8 q0 o8 w0 hg ie q5 q9 av q3 wax3
        ·exact W.g16 _k15 17 hk t2 w8 t6 w7 q5 q0 o8 w0 hg t8 ie j3 av q3 wax3
        ·exact W.g16 _k15 18 hk t2 w8 t6 w7 t8 q0 o8 w0 hg av ie j3 q5 q3 wax3
        ·exact W.g15 _k11 21 w8 wax0 hk t3 t6 w7 t8 ie o8 ut hg j2 q5 q2 wax3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k11 22 hk t5 q3 t6 w7 t8 ie o8 ut hg wax1 q1 q0 w8 wax3
       ·exact W.g15 _k11 23 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax1 j0 q0 wax3
       ·exact W.g17 _k17 3 w8 hk t2 wax0 t6 w7 t8 ie o8 w0 hg q6 j0 lmu3 av q2 wax3
       ·exact W.g16 _k15 19 w8 hk t2 t6 w7 t8 ie o8 w0 hg q7 q0 wax0 av q2 wax3
      ·rcases nearDiv53 nuq3 with q0|⟨q0,q1⟩
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 22 hk t5 q3 t6 w7 t8 ie o8 ut hg wax1 q9 q5 w8 wax3
        ·exact W.g15 _k11 23 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax1 j3 q5 wax3
        ·exact W.g16 _k15 20 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg q6 j3 av lmu3 wax3
        ·exact W.g16 _k15 21 w8 hk t2 q6 t6 w7 t8 ie o8 w0 cm j2 q5 av q0 wax3
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 24 t5 hk t6 w7 t8 q0 o8 ut hg ie q9 q5 w8 q3 wax3
        ·exact W.g15 _k11 25 t5 hk t6 w7 t8 q0 o8 ut hg ie j3 q5 w8 q3 wax3
        ·exact W.g15 _k11 26 wax0 hk t3 w8 t6 w7 t8 q0 o8 ut hg ie j3 q2 wax3
        ·exact W.g15 _k11 21 w8 wax0 hk t3 t6 w7 t8 ie o8 ut hg j2 q5 q2 wax3
    ·rcases nearDiv53 nuq3 with q3|⟨q3,q8⟩
     ·rcases nu2 with q2|q2
      ·rcases nearDiv53 nuq2 with q0|⟨q0,q1⟩
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g16 _k15 22 w8 hk t2 t6 w7 t8 ie o8 w0 hg q2 wax1 j9 j1 av wax3
         ·exact W.g16 _k15 23 w8 hk t2 t6 w7 t8 ie o8 w0 hg q2 wax1 y1 j1 av wax3
         ·exact W.g17 _k17 4 w8 hk t2 wax0 t6 w7 t8 ie o8 w0 hg q2 y1 lmu2 q5 av wax3
         ·exact W.g16 _k15 24 w8 hk t2 t6 w7 t8 ie o8 w0 hg y0 j1 wax0 q5 av wax3
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact W.g16 _k15 22 w8 hk t2 t6 w7 t8 ie o8 w0 hg q2 wax1 j9 j1 av wax3
         ·exact W.g16 _k15 23 w8 hk t2 t6 w7 t8 ie o8 w0 hg q2 wax1 y1 j1 av wax3
         ·exact W.g16 _k15 14 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg q2 y1 lmu2 av wax3
         ·exact W.g16 _k15 15 w8 hk t2 q2 t6 w7 t8 ie o8 w0 cm y0 j1 q0 av wax3
       ·rcases nu with q5|q5
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 4 q1 hg j1)
         ·exact False.elim (W.f2 _k0 5 q1 j1 hg)
         ·exact False.elim (W.f2 _k0 3 q1 hg j1)
         ·exact W.g16 _k15 25 w8 hk t2 av t6 w7 t8 ie o8 w0 hg y0 j1 q5 wax0 wax3
        ·rcases eqn2 with ⟨j1,j9⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0,y1⟩|⟨j1,j9,y0⟩
         ·exact False.elim (W.f2 _k0 4 q1 hg j1)
         ·exact False.elim (W.f2 _k0 5 q1 j1 hg)
         ·exact False.elim (W.f2 _k0 3 q1 hg j1)
         ·exact W.g15 _k11 21 w8 wax0 hk t3 t6 w7 t8 ie o8 ut hg y0 j1 q5 wax3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 27 hk t5 t6 w7 t8 ie o8 ut hg wax1 q9 q5 w8 q2 wax3
        ·exact W.g15 _k11 28 w8 hk t3 t6 w7 t8 ie o8 ut hg wax1 j3 q5 q2 wax3
        ·exact W.g16 _k15 26 w8 hk t2 wax0 t6 w7 t8 ie o8 w0 hg q0 j3 lmu av wax3
        ·exact W.g16 _k15 27 w8 hk t2 q0 t6 w7 t8 ie o8 w0 hg j2 q5 wax0 av wax3
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k11 29 w8 hk t5 t8 t6 w7 ie o8 ut hg wax1 q9 q5 q2 wax3
        ·exact W.g15 _k11 30 w8 hk t5 t8 t6 w7 ie o8 ut hg wax1 j3 q5 q2 wax3
        ·exact W.g16 _k15 28 w8 hk t5 t8 wax0 t6 w7 ie o8 ut hg q6 j3 lmu3 q0 wax3
        ·exact W.g15 _k11 31 w8 hk t5 t8 t6 w7 ie o8 ut hg j2 q5 wax0 q0 wax3
     ·rcases nu2 with q2|q2
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k15 29 t2 q3 w0 t8 t6 w7 ie o8 ut hg q2 w8 q9 q5 hk wax3
        ·exact W.g16 _k15 30 t2 q3 w0 t8 t6 w7 ie o8 ut hg q2 w8 j3 q5 hk wax3
        ·exact W.g16 _k15 31 t2 q3 w0 t8 t6 w7 ie o8 ut hg w8 j3 wax0 q0 hk wax3
        ·exact W.g16 _k16 0 t2 w8 w0 t6 w7 ie t8 o8 ut hg j2 q5 wax0 q0 hk wax3
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g16 _k16 1 t2 w8 t6 w7 t8 q3 o8 w0 hg q2 ie q9 q5 av hk wax3
        ·exact W.g16 _k16 2 t2 w8 t6 w7 t8 q3 o8 w0 hg q2 ie j3 q5 av hk wax3
        ·exact W.g16 _k16 3 t2 w8 t6 w7 t8 q3 o8 w0 hg q2 ie j3 q5 av hk wax3
        ·exact W.g15 _k12 0 w8 q0 t3 t6 w7 t8 ie o8 ut hg j2 q5 wax0 hk wax3
      ·rcases nu with q0|q0
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k12 1 t5 q2 t6 w7 t8 q3 o8 ut hg ie q9 q5 w8 hk wax3
        ·exact W.g15 _k12 2 q2 t3 w8 t6 w7 t8 q3 o8 ut hg ie j3 q5 hk wax3
        ·exact W.g16 _k16 3 t2 w8 t6 w7 t8 q3 o8 w0 hg q0 ie j3 wax0 av hk wax3
        ·exact W.g16 _k16 4 w8 t2 q0 t6 w7 t8 ie o8 w0 hg j2 q5 wax0 av hk wax3
       ·rcases eqn2 with ⟨q5,q9⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2,j3⟩|⟨q5,q9,j2⟩
        ·exact W.g15 _k12 3 w8 t5 t8 ie t6 w7 o8 ut hg hk q5 q9 q3 q2 wax3
        ·exact W.g15 _k12 4 w8 t5 t8 ie t6 w7 o8 ut hg hk q5 j3 q3 q2 wax3
        ·exact W.g15 _k12 5 w8 t5 t8 wax0 t6 w7 ie o8 ut hg hk j3 q3 q0 wax3
        ·exact W.g15 _k12 6 w8 t5 t8 hk t6 w7 ie o8 ut hg j2 q5 wax0 q0 wax3
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q3|q3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k16 5 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax0 q1 q0 q3 wax2
       ·exact W.g16 _k16 6 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g16 _k16 7 hk t2 w8 w0 t6 w7 ie t8 o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g16 _k16 8 hk t2 w8 w0 q6 j7 w7 ie t8 o8 ut t9 cm q7 lmu3 wax2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k16 9 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax0 q1 q0 av q3 wax2
       ·exact W.g16 _k16 10 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av q3 wax2
       ·exact W.g16 _k16 11 w8 hk t2 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av q3 wax2
       ·exact W.g16 _k16 12 w8 hk t2 q6 j7 w7 t8 ie o8 w0 t9 cm q7 lmu3 av wax2
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k12 7 hk t5 q3 t6 w7 t8 ie o8 ut hg wax0 q1 q0 w8 wax2
       ·exact W.g15 _k12 8 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 wax2
       ·exact W.g15 _k12 9 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 wax2
       ·exact W.g16 _k16 12 w8 hk t2 q6 j7 w7 t8 ie o8 w0 t9 cm q7 lmu3 av wax2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k12 7 hk t5 q3 t6 w7 t8 ie o8 ut hg wax0 q1 q0 w8 wax2
       ·exact W.g15 _k12 8 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 wax2
       ·exact W.g15 _k12 9 w8 hk q3 t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 wax2
       ·exact W.g16 _k16 13 w8 hk t2 q6 j7 w7 t8 ie o8 w0 t9 cm q7 av lmu3 wax2
    ·rcases nu2 with q3|q3
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k16 14 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 q1 q0 av wax2
       ·exact W.g16 _k16 15 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av wax2
       ·exact W.g16 _k16 16 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av wax2
       ·exact W.g16 _k16 12 w8 hk t2 q3 j7 w7 t8 ie o8 w0 t9 cm q7 lmu2 av wax2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g16 _k16 14 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 q1 q0 av wax2
       ·exact W.g16 _k16 15 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av wax2
       ·exact W.g16 _k16 16 w8 hk t2 q3 t6 w7 t8 ie o8 w0 hg wax0 j0 q0 av wax2
       ·exact W.g16 _k16 12 w8 hk t2 q3 j7 w7 t8 ie o8 w0 t9 cm q7 lmu2 av wax2
     ·rcases nu with q2|q2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k12 10 hk t5 t6 w7 t8 ie o8 ut hg wax0 q1 q0 w8 q3 wax2
       ·exact W.g15 _k12 11 w8 hk t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g15 _k12 12 w8 hk t3 t6 w7 t8 ie o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g16 _k16 12 w8 hk t2 q2 j7 w7 t8 ie o8 w0 t9 cm q7 lmu av wax2
      ·rcases eqn2 with ⟨q0,q1⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7⟩
       ·exact W.g15 _k12 13 w8 hk t5 t8 t6 w7 ie o8 ut hg wax0 q1 q0 q3 wax2
       ·exact W.g15 _k12 14 w8 hk t5 t8 t6 w7 ie o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g15 _k12 15 w8 hk t5 t8 t6 w7 ie o8 ut hg wax0 j0 q0 q3 wax2
       ·exact W.g14 _k9 21 w8 hk h.q.hs t8 j7 w7 ie o8 ut cm q7 wax0 rv wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q6|q6
   ·rcases nu2 with q3|q3
    ·rcases nu with q2|q2
     ·exact W.g18 _k18 0 hk t2 w8 w0 q6 t8 w7 ie cm o8 ut y2 y hL lmu3 q2 q3 j7
     ·exact W.g18 _k18 1 cm hk q2 t2 q6 w8 w7 t8 ie o8 w0 y t9 lmu3 y2 av q3 j7
    ·rcases nu with q2|q2
     ·exact W.g18 _k18 2 cm hk q3 t2 q6 w8 w7 t8 ie o8 w0 y2 lmu3 t9 y av q2 j7
     ·exact W.g18 _k18 3 cm hk q3 t2 q6 w8 w7 t8 ie o8 w0 y2 t9 y q2 av lmu3 j7
   ·rcases nearDiv53 nuq3 with q3|⟨q3,q8⟩
    ·rcases nu2 with q2|q2
     ·rcases nu with q0|q0
      ·exact W.g18 _k18 4 cm hk q6 t2 q2 w8 w7 t8 ie o8 w0 lmu2 y y2 q0 av lmu3 j7
      ·exact W.g18 _k18 5 cm hk q6 t2 q2 w8 w7 t8 ie o8 w0 y q3 lmu2 y2 av q0 j7
     ·rcases nu with q0|q0
      ·exact W.g18 _k18 6 cm hk q6 t2 q0 w8 w7 t8 ie o8 w0 y2 lmu q3 y av q2 j7
      ·exact W.g17 _k17 5 w8 hk t5 t8 q6 ie w7 cm o8 ut y2 q3 y lmu3 q0 q2 j7
    ·rcases nu2 with q2|q2
     ·rcases nu with q0|q0
      ·exact W.g17 _k17 6 q3 t2 lmu2 w0 q2 t8 w7 ie cm o8 ut w8 y y2 q0 hk j7
      ·exact W.g17 _k17 7 cm t9 q0 t2 q2 w8 w7 t8 lmu2 o8 w0 ie y y2 av hk j7
     ·rcases nu with q0|q0
      ·exact W.g17 _k17 8 cm t9 q2 t2 q0 w8 w7 t8 lmu o8 w0 ie y y2 av hk j7
      ·exact W.g16 _k16 17 w8 q3 h.q.hs t8 ie w7 cm o8 ut hk y2 rv y q0 q2 j7
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o8:=h.pay.pole.1;have t2:=h.q.he.1;have t7:=h.q.hL;have t8:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j7|⟨j7,o4⟩|⟨j7,o4⟩|⟨j7,o4⟩
  ·have fresh73:4*(k-r+w)≤2*128 ∨ 4*(k-r+w)=3*128 ∧ -3*128≤yW ∨ 4*128≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j7
     clear * - hh73 hb0
     omega
   have extraJ:=mainJ j7
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY j7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one j7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k6 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k6 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨q6,j5,y4⟩
    ·exact W.g15 _k12 16 hw av un h.pay.pole.1 ie h.so h.q.hc h.b0 h.q.hv.1 hg high.eq wax1 wax2 y4 wax0
   ·rcases fresh73 with q6|⟨q6,j5⟩|q6
    ·exact False.elim (W.f3 _k2 14 q6 wax0)
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q3,q8⟩
     ·rcases splitGap53 h.q.hp (by decide) (57) with q2|q2
      ·rcases step53 k (69) with q0|q0
       ·exact False.elim (W.f8 _k6 5 q0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
       ·exact W.g15 _k12 17 high.eq la av h.q.he.2 h.q.hc h.b0 q0 hg q2 h.pay.pole.1 un h.q.hL wax1 j5 wax0
      ·rcases h.highCash64 high with ⟨q0,q1⟩|q0|⟨q0,q1,q7,j0⟩|⟨q0,q1,q7,j0⟩
       ·exact W.g15 _k12 18 h.q.he.1 q2 high.eq h.b0 av q0 j7 h.q.hi cm h.q.hL wax1 j5 ie wax0 h.so
       ·exact W.g15 _k12 19 q2 high.eq h.q.hi h.q.he.1 j7 wax0 ie h.pay.pole.1 ut h.q.hL wax1 j5 q0 cm
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
        ·exact False.elim (W.f2 _k0 6 ay q1 q5)
        ·rcases step53 r (116) with j1|j1
         ·exact False.elim (W.f9 _k7 0 wax0 q1 h.q.hv.1 ie h.b0 high.eq hg h.so q2 j1)
         ·exact W.g15 _k12 20 h.pay.pole.1 ie j1 h.so wax0 j7 h.b0 high.eq cm ut h.q.hL wax1 j5 h.q.hi q1
       ·exact False.elim (W.f9 _k7 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 q7 hg h.q.hv.1 wax0)
    ·exact False.elim (W.f3 _k2 21 wax0 q6)
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q6,j5,y4,o1⟩
    ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨q3,q8,j8,o2⟩
     ·exact W.g15 _k12 21 h.b0 high.eq h.so h.q.he.1 h.q.hc ie av h.pay.pole.1 un wax1 wax3 o2 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨q6,j5,y4⟩
    ·rcases step53 r (89) with q3|q3
     ·exact W.g15 _k12 22 h.q.hv.1 h.so q3 h.q.ha high.eq h.q.hc h.b0 hg ie h.pay.pole.1 ut h.q.hL wax2 y4 wax0
     ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
      ·rcases step53 k (83) with q0|q0
       ·rcases step53 e (0) with q5|q5
        ·exact False.elim (W.f7 _k5 0 q5 h.b0 ie q3 h.q.hv.1 q0 h.so wax0)
        ·exact W.g14 _k9 22 q5 q2 j7 h.b0 cm q3 h.so h.pay.pole.1 ut h.q.hL wax2 y4 wax0
       ·exact W.g14 _k9 23 h.q.he.1 h.q.hi q3 q0 j7 q2 cm h.pay.pole.1 ut h.q.hL wax2 y4 wax0
      ·exact W.g15 _k12 23 ie high.eq h.q.hi h.so j4 h.q.hc q2 h.b0 hg h.pay.pole.1 ut h.q.hL wax2 y4 wax0
   ·rcases h.mains60 high with ⟨q6,j5⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1,o5⟩|⟨q6,j5,y4,o1,o5⟩
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨q3,q8,j8,_⟩
     ·exact W.g15 _k12 24 h.q.hi high.w2 lm j7 ie cm high.eq uv wax1 wax2 j8 av q6 wax0
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨q3,q8,j8,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·exact W.g15 _k12 25 av h.q.hv.2 j5 lm h.q.hc hg h.q.he.2 h.pay.pole.1 un wax1 wax2 j8 q2 wax0
      ·rcases h.vCases with q0|⟨q0,q1,q7,j0,o3,o7⟩
       ·exact W.g15 _k12 26 high.eq q0 h.q.he.1 h.q.hi j7 j5 cm h.pay.pole.1 ut wax1 wax2 j8 q2 wax0
       ·exact W.g15 _k12 27 high.eq high.w2 q0 h.q.hi j7 ie cm h.pay.pole.1 ut wax1 wax2 j8 q1 wax0
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨q3,q8,j8,_⟩
     ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
      ·exact W.g15 _k12 28 cm h.q.ha lm j7 h.q.hi j5 q2 h.pay.pole.1 ut wax1 wax2 j8 high.eq wax0
      ·exact False.elim (W.f6 _k4 0 h.q.hi y4 high.w2 h.q.he.2 q2 j4)
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨q3,q8,j8,_⟩
     ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
       ·exact False.elim (W.f8 _k6 6 h.q.hv.1 high.eq lm j5 q0 ay ie)
       ·rcases step53 k (106) with q5|q5
        ·exact W.g16 _k16 18 h.q.he.2 cm ya lm q5 j7 q0 high.eq h.pay.pole.1 ut wax1 wax2 j8 ie wax0
        ·exact W.g15 _k12 29 h.q.he.1 hg j5 q2 h.q.hi h.q.hc high.eq q5 h.pay.pole.1 ut wax1 wax2 j8 wax0
      ·exact False.elim (W.f6 _k4 1 q2 high.w2 j5 ie j4)
    ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨q3,q8,j8,_⟩
     ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
       ·exact False.elim (W.f8 _k6 7 h.q.hv.1 j5 ay high.eq lm ie q0)
       ·rcases step53 k (106) with q5|q5
        ·exact W.g16 _k16 19 h.q.he.2 q5 lm high.eq j7 cm ya q0 h.pay.pole.1 ut wax1 wax2 j8 ie wax0
        ·exact W.g15 _k12 30 q5 high.eq ie j5 wax0 h.q.hc q2 h.pay.pole.1 ut wax1 wax2 j8 h.q.hi hg
      ·exact False.elim (W.f6 _k4 2 j5 q2 high.w2 ie j4)
   ·rcases se j7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q6,j5⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1,o5⟩|⟨q6,j5,y4,o1,o5⟩
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k12 31 h.q.hi high.w2 ie j7 lm cm high.eq uv h.q.hL y7 q8 av q6 wax0
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
       ·exact W.g15 _k13 0 lm h.q.hv.2 j5 av h.q.hc hg h.q.he.2 h.pay.pole.1 un h.q.hL y7 q8 q2 wax0
       ·rcases h.vCases with q0|⟨q0,q1,q7,j0,o3,o7⟩
        ·exact W.g15 _k13 1 j5 q0 cm h.q.he.1 j7 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 q8 q2 wax0
        ·exact W.g15 _k13 2 ie high.w2 cm q0 j7 h.q.hi high.eq h.pay.pole.1 ut h.q.hL y7 q8 q1 wax0
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
       ·exact W.g15 _k13 3 cm h.q.ha lm j7 h.q.hi j5 q2 h.pay.pole.1 ut h.q.hL y7 q8 high.eq wax0
       ·exact False.elim (W.f6 _k4 0 h.q.hi y4 high.w2 h.q.he.2 q2 j4)
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
        ·exact False.elim (W.f8 _k6 8 h.q.hv.1 high.eq lm ie j5 ay q0)
        ·rcases step53 k (138) with q5|q5
         ·exact W.g16 _k16 20 h.q.he.2 ya high.eq lm j7 q5 cm q0 h.pay.pole.1 ut h.q.hL y7 q8 ie wax0
         ·exact W.g15 _k13 4 h.q.he.1 hg j5 h.q.hi h.q.hc high.eq q5 h.pay.pole.1 ut h.q.hL y7 q8 q2 eq7
       ·exact False.elim (W.f6 _k4 3 q2 j5 high.w2 ie j4)
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·rcases h.vCases with q2|⟨q2,j4,y5,y8,y9,o0⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q0|q0
        ·exact False.elim (W.f8 _k6 7 h.q.hv.1 j5 ay high.eq lm ie q0)
        ·rcases step53 k (138) with q5|q5
         ·exact W.g16 _k16 21 h.q.he.2 cm q5 lm j7 high.eq ya q0 h.pay.pole.1 ut h.q.hL y7 q8 ie wax0
         ·exact W.g15 _k13 5 high.eq ie j5 q5 h.q.hc eq7 q2 h.pay.pole.1 ut h.q.hL y7 q8 h.q.hi hg
       ·exact False.elim (W.f6 _k4 3 q2 j5 high.w2 ie j4)
    ·rcases h.mains60 high with ⟨q6,j5⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1⟩|⟨q6,j5,y4,o1,o5⟩|⟨q6,j5,y4,o1,o5⟩
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k13 6 h.q.hi high.w2 ie j7 cm high.eq lm uv h.q.hL wax1 q8 av q6 ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k13 7 high.eq ie j5 h.q.he.1 j7 cm h.q.hi high.w2 h.pay.pole.1 ut h.q.hL wax1 q8 ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k13 8 ie cm j5 h.q.hi j7 high.w2 lm h.pay.pole.1 ut h.q.hL wax1 q8 high.eq ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k13 9 lm y4 high.eq j5 j7 h.q.hi cm h.pay.pole.1 ut h.q.hL wax1 q8 ie ge8
     ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨q3,q8⟩
      ·exact W.g15 _k13 10 h.q.hi cm j5 y4 j7 high.eq lm h.pay.pole.1 ut h.q.hL wax1 q8 ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j7 with q6|⟨q6,j5⟩|q6
   ·exact W.g15 _k13 11 t8 high.eq t2 o4 h.q.ha q6 h.b0 ie h.so o8 ut t7 y y2 j7
   ·exact W.g15 _k13 12 h.so av o4 high.eq t2 h.b0 j7 ie o8 un j5 y y2 q6
   ·exact W.g15 _k13 13 q6 t8 lm o4 ie high.eq t2 j7 high.w2 o8 ut t7 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j7 with q6|⟨q6,j5,y4⟩|q6
   ·exact W.g15 _k13 14 t8 o4 t2 q6 h.q.ha high.eq h.b0 ie h.so o8 ut t7 y y2 j7
   ·exact W.g15 _k13 15 o4 t8 av t2 high.eq high.w2 h.b0 ie h.q.ha o8 h.so j5 y y2 j7
   ·exact W.g15 _k13 16 q6 j7 t8 lm high.eq ie t2 cm high.w2 o8 ut t7 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g15 _k13 17 t8 high.eq t2 h.q.ha o4 lm h.b0 ie h.so o8 ut t7 y y2 j7
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

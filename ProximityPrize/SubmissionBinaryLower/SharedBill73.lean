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
namespace _F873_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gi:=m 4 (a (s v3 v4) v7)
def gj:=m 4 (a (s v0 v1) v2)
def gk:=a (a (a (a (a (a (a (m 7424 (s v0 v1)) (m 7424 v1)) (m (-20480) v2)) (m 4676 v3)) (m 5564 (s v4 v5))) (m (-10240) v6)) (m (-2748) (s v7 v5))) (m 274 v8)
def gl:=m 2 (k 128)
def gm:=m 3 (k 128)
def gn:=m (-2) (k 128)
def go:=m 4 (k 128)
def gp:=s (m 4 v10) (m 2 (a v4 v0))
def gq:=m 4 (s (s (a v15 (m 2 v10)) v7) v4)
def gr:=m (-3) (k 128)
def gs:=s v4 v6
def gu:=m (-4) (k 128)
def gv:=m 2 v10
def gw:=s (m 4 v6) (m 3 v5)
def gx:=n (k 128)
def gy:=s (a (a (s (m 2 v1) v2) z1) v3) v4
def ev:=E v0 (k 128)
def ew:=L gl v0
def fb:=L v0 (k 128)
def ef:=L (m 4 v1) v0
def eg:=L (k 128) v1
def cX:=L (m 4 v0) v1
def cY:=L (k 128) v0
def ek:=L v1 gl
def em:=L v1 gm
def er:=L v1 (k 128)
def ey:=L v0 gm
def eI:=L v0 (a z1 (s v0 v1))
def eS:=L (k 2) v0
def eV:=L (s v0 v1) (m 2 z0)
def cQ:=E (a (s v0 v1) v2) z0
def cR:=E gj (k 128)
def dc:=L gl gj
def dd:=E gj gx
def df:=L gj gn
def cq:=E gj gl
def dk:=L gm gj
def dH:=L gj gx
def ff:=L gj (k 128)
def cS:=E gj (m 0 (k 128))
def cT:=E gj (m 1 (k 128))
def cF:=E gj gm
def cM:=E gj go
def cO:=E gj (m 5 (k 128))
def cP:=E gj (m 6 (k 128))
def cU:=L (m 7 (k 128)) gj
def cV:=L (m 8 (k 128)) gj
def fv:=L v0 z1
def fw:=E v1 z1
def fx:=L (s v2 v0) (m 2 (k 51))
def fy:=L (k 4) (s (m 2 v3) v4)
def fz:=L (k 128) v5
def fA:=E v4 (s (a (m 2 v5) v1) v2)
def fB:=E (m 4 (a (s v3 v2) v4)) go
def d:=L z0 v0
def fC:=L gy (s (a (m 3 v3) v5) (m 2 v0))
def fD:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def fE:=L v3 z1
def eh:=E v5 z1
def dN:=E v4 z1
def ei:=E v0 z1
def fF:=L v1 (s (a (m 2 v2) v3) (m 4 v0))
def fG:=L (s (a (a (s (m 2 v2) v1) z1) v4) v5) z0
def fH:=L (a v3 v0) v4
def fI:=L (s (a (a (s (m 2 v0) v1) z1) v2) v3) z0
def fJ:=L v1 (s (a (m 2 v0) v5) (m 4 v4))
def fK:=L (a v5 v4) v2
def fL:=E v3 z1
def ej:=L gy z0
def fM:=L v2 (s (a (m 2 v1) v5) (m 4 v0))
def fN:=L (a v5 v0) v3
def fO:=L v0 z0
def h:=L z0 v1
def fP:=L (a v2 v3) v0
def dO:=L (a (k 89) z1) v4
def dx:=L z0 v3
def fQ:=L v5 (k 83)
def fR:=L (a (s (m 4 v3) (m 3 v2)) v1) (s (m 2 v5) v6)
def fS:=E (m 4 (a (s v5 v4) v6)) (m 5 (k 128))
def fT:=E (m 4 (a (s v1 v2) v3)) (k 128)
def fU:=L (a (s (m 4 v0) (m 3 v4)) v5) (s (m 2 v1) v3)
def x:=L z0 v6
def fV:=L (a v4 v0) z1
def bW:=L z0 v5
def fW:=L (a (m 2 v7) v6) (a v3 v2)
def fX:=L v2 (k 140)
def el:=L (k 128) v7
def fY:=L (a v0 z1) v1
def fZ:=E v1 (s (a (m 2 v2) v3) v0)
def cI:=L z0 v4
def dP:=L (a v5 v6) z1
def g0:=L (a gw v4) (s (m 2 v7) v1)
def g1:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def dQ:=L (k 128) v2
def g2:=L (a v2 v0) z1
def g3:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def g4:=L (a v4 z1) v5
def g5:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def g6:=E v5 (s (a (m 2 v7) v1) v4)
def g7:=L v0 (k 69)
def dy:=E v1 (s (a (m 2 v2) v3) v4)
def g8:=L (a gw v7) (s (m 2 v0) v1)
def en:=L z0 v7
def g9:=E (m 4 (a (s v0 v4) v1)) gm
def eo:=G (m 2 (s (m 3 v4) (m 2 v2))) (a (m 3 (s v3 v5)) v6)
def ep:=L (s (a (a (s (m 2 v4) v1) z1) v6) v3) z0
def es:=L (s v3 v7) (m 2 z0)
def et:=L v3 (a z1 (s v3 v7))
def eu:=L (a v5 v0) v6
def ga:=L v4 (a z1 (s v4 v5))
def gb:=E v2 (s (a (m 2 v6) v4) v1)
def gc:=G (m 2 (s (m 3 v1) (m 2 v6))) (a (m 3 (s v4 v7)) v3)
def gd:=L (a v7 v0) v3
def gf:=L (s v4 v5) (m 2 z0)
def gg:=L (k 2) v3
def gh:=L (a v5 v4) v6
def ez:=E v2 (s (a (m 2 v8) v3) v1)
def eA:=L (k 128) v8
def eB:=L (a (s (m 4 v4) (m 3 v5)) v7) (s (m 2 v0) v2)
def eC:=L (m 2 (a (k 57) z1)) (s v1 v6)
def eD:=L v1 (k 116)
def eE:=L (a v0 v1) z1
def eF:=E v2 (s (a (m 2 v3) v4) v5)
def eG:=L (a (s (m 4 v1) (m 3 v0)) v6) (s (m 2 v7) v2)
def dS:=L v8 z1
def eH:=L (a v5 z1) v2
def eJ:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def dT:=L (k 128) v3
def eK:=E (m 4 (a (s v7 v5) v2)) gm
def eL:=L (a gw v0) (s (m 2 v7) v1)
def eM:=L (s v4 v8) (m 2 (k 50))
def eN:=E (m 4 (a (s v7 v4) v1)) go
def eO:=L v0 (k 102)
def eP:=L (m 2 (a (k 50) z1)) (s v0 v1)
def eQ:=E v2 (s (a (m 2 v3) v4) v0)
def eR:=L (a (s (m 4 v6) (m 3 v7)) v5) (s (m 2 v8) v2)
def eT:=L (a v7 v6) v1
def eU:=E (m 4 (a (s v8 v0) v2)) go
def bt:=T (a (a (a (a gk (m 772707852288 v9)) (m 305 v10)) (m 164 v11)) (m 104 v12)) z0
def dU:=E (a (s v3 v4) v7) z0
def bE:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def ci:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def f:=L z0 v8
def b:=L z0 v9
def dV:=L z0 v10
def bZ:=L z0 v11
def eW:=L z0 v12
def cb:=L (m 0 (k 128)) v12
def bv:=L gx v10
def bX:=L gu v11
def cw:=L gn v12
def cJ:=L (k 2) v9
def bQ:=E gi (k 128)
def cg:=L v6 v4
def bR:=L v2 z0
def l:=L (m 2 v5) v9
def cc:=L (a (a v6 v0) v2) z1
def b5:=L (a v0 v2) z1
def cl:=L (k 2) v4
def cx:=L (m (-8) (k 128)) v11
def bH:=L gu v12
def co:=E gi gl
def cz:=L (m (-12) (k 128)) v11
def cy:=L gm gi
def dz:=L z0 (a (a v3 v7) v0)
def bz:=L v6 z1
def dA:=L (m 2 v2) (a v3 v0)
def dB:=L (m 3 gi) v11
def dW:=L gi gx
def eX:=L (a gu (m 0 gi)) v12
def eY:=L gi gn
def da:=L v13 (a (a (m 2 v4) v0) z1)
def cK:=L v3 (s v13 (m 2 v7))
def db:=E v13 z1
def e:=T (a (a (a (a (a (a gk (m 20480 v6)) (m 772707852288 v9)) (m (-3112) v10)) (m 305 v11)) (m 164 v12)) (m 104 v13)) z0
def dX:=L (s gv v0) v4
def g:=L (a v0 v2) v6
def eZ:=L (n v0) v3
def i:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bD:=L gx v11
def dY:=L (a (m (-12) (k 128)) (m 3 gi)) v12
def bg:=L gu v13
def o:=L (k 128) v10
def cp:=L (m (-12) (k 128)) v12
def bw:=L (s v10 (k 128)) v8
def f0:=L (m 2 (a (k 70) z1)) gs
def bM:=E v10 (k 128)
def f1:=L (a (k 128) v6) v4
def de:=L v10 v4
def dZ:=L (s (m 3 gi) (m 15 (k 128))) v12
def f2:=L gl gi
def dC:=L v7 v4
def dD:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def f3:=L (m 5 (k 128)) gi
def cL:=L (m 7 (k 128)) gi
def j:=E v3 (s v4 v7)
def dg:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bn:=L go v13
def A:=L go v11
def dh:=L (m 2 v2) v4
def b1:=L (m 9 (k 128)) v12
def f4:=L gs (m 2 (k 51))
def f5:=L (a (k 102) z1) v4
def cA:=L gr v12
def dE:=E gi go
def e0:=L (m 2 (a (k 51) z1)) gs
def f6:=L (a z0 z1) v6
def di:=E gi (m 5 (k 128))
def dj:=L (m 0 (k 128)) v13
def f7:=L (a (k 83) z1) v3
def f8:=L gi z0
def d0:=L (a gv v14) (a v7 v4)
def W:=L z0 v14
def f9:=L (a (k 140) z1) v4
def b9:=L (a v2 (m 3 v5)) v14
def fa:=L gs (m 2 (k 70))
def d1:=E v8 v10
def dl:=E v10 gl
def dm:=L gv (m 3 v8)
def d2:=E v10 gm
def dF:=L go v8
def dG:=L go v10
def V:=L gp v14
def bu:=L v14 (k 128)
def bB:=L (m (-5) (k 128)) v12
def cn:=L (s v14 (k 128)) v11
def b0:=L gn v13
def bx:=L gl v11
def bs:=L gl v12
def bG:=L v14 gl
def cj:=L v14 gm
def fc:=L (a v4 z1) v7
def e1:=L z0 v2
def bF:=E v7 (s (a gv v14) v4)
def fd:=L (m (-9) (k 128)) v12
def fe:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def fg:=L (a (k 69) z1) v3
def fh:=L gs (m 2 (k 57))
def dn:=L (m (-6) (k 128)) v12
def dp:=E gi gm
def e2:=L (m 2 (a (k 57) z1)) gs
def fi:=L v14 z1
def fj:=L (a (k 116) z1) v4
def fk:=L (k 2) v14
def dq:=E v2 z1
def dr:=E v14 z1
def fl:=L v4 (k 89)
def cB:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cd:=G (m 2 (s (m 3 v4) gv)) (a (m 3 (s v14 v0)) v6)
def dI:=L (a v2 v5) z1
def cD:=E gi (m 6 (k 128))
def d3:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def e3:=L gs (m 2 (k 42))
def e4:=L (m 2 (a (k 42) z1)) gs
def dJ:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def cW:=L (s (a (a (s (m 2 v4) v7) z1) v6) v14) z0
def e5:=L (a (k 106) z1) v3
def cE:=L (m (-8) (k 128)) v12
def e6:=L (a (k 138) z1) v3
def e7:=E gi (m 7 (k 128))
def d4:=L (m 8 (k 128)) gi
def e8:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def fm:=L gi (m 9 (k 128))
def fo:=E gi (m 10 (k 128))
def fp:=L (m 11 (k 128)) gi
def fq:=L gi (m 15 (k 128))
def fr:=L (m 17 (k 128)) gi
def bC:=L v15 (k 128)
def b4:=L (m 4 (s (s (a v14 gv) v7) v4)) v15
def d5:=L gp v15
def ca:=L z0 v15
def cr:=L gq v14
def ce:=L (a v2 (m 3 v5)) v15
def bS:=L v15 gl
def ck:=L v15 gm
def ds:=L v14 (s (m 4 v10) (k 128))
def e9:=L v15 (s (m 4 v10) (k 128))
def cN:=L (s v15 (k 128)) v11
def ea:=L (a gr (m 3 v15)) v12
def dt:=L (a gn (m 0 v14)) v13
def cs:=L gl v10
def d6:=L (m 4 v10) v11
def d7:=L (a gr (m 3 v14)) v12
def d8:=L (a gn (m 0 v15)) v13
def du:=L (s v14 v15) v14
def eb:=L v3 (k 106)
def dv:=L (m 2 (a z0 z1)) (s v14 v15)
def ec:=L v3 (k 138)
def fs:=L v16 (k 128)
def dK:=L (m 4 (s (s (a v14 gv) v7) v4)) v16
def cG:=L (s v16 (k 128)) v11
def cH:=L gq v16
def dw:=L (a gr (m 3 v16)) v12
def dL:=L (a gn (m 0 v16)) v13
def ft:=L gp v16
def dM:=L (a gr (m 3 v17)) v12
def ed:=L gq v17
def fu:=L gp v17
def ee:=L (a gn (m 0 v17)) v13
def c:Int:=7424
def q:Int:=7936
def r:Int:=15872
def t:Int:=52992
def w:Int:=33536
def y:Int:=11904
def z:Int:=915
def B:Int:=820
def D:Int:=312
def I:Int:=492
def J:Int:=822
def M:Int:=4224
def N:Int:=2318123552640
def U:Int:=2816
def b2:Int:=1024
def b3:Int:=22408
def b6:Int:=2460
def b7:Int:=4575
def b8:Int:=1560
def ba:Int:=104
def bb:Int:=164
def bc:Int:=274
def bd:Int:=305
def be:Int:=30720
def bf:Int:=4110
def bh:Int:=0xa8aa6a7e000
def bi:Int:=14080
def bj:Int:=17664
def bk:Int:=35844
def bl:Int:=72448
def bm:Int:=81152
def bo:Int:=48552
def bp:Int:=31744
def bq:Int:=1408
def br:Int:=772707850880
def bA:Int:=3968
def bI:Int:=1370
def bJ:Int:=1525
def bK:Int:=520
def bL:=-1169
def bN:Int:=3863539254400
def bO:Int:=7040
def bP:Int:=19456
def bT:Int:=16184
def bU:Int:=5632
def bV:Int:=11948
def bY:Int:=10240
def cf:Int:=772707852288
def ch:Int:=1169
def cm:Int:=8644
def ct:Int:=13056
def cu:Int:=20480
def cv:Int:=2318123556864
def cC:Int:=27904
def cZ:=-3025
def d9:Int:=0xa8aa6a78d80
def dR:Int:=0xec21c84a000
@[reducible] def c0:List FQ.C:=[p [ev,ew] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fb,ef,eg] [1,1,4],p [cX,cY,ek] [1,4,1],p [cX,em,cY] [1,1,4],p [cX,cY,em] [1,4,1],p [cX,cY,er] [1,4,1],p [cX,ek,cY] [1,1,4],p [cX,er,cY] [1,1,4],p [ey,ef,eg] [1,1,4],p [eI,eS,eV] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [cQ,cR] [4,-1],p [cQ,dc] [4,1],p [cQ,dd] [-4,1],p [cQ,df] [-4,1],p [cR,dc] [1,1],p [dd,cR] [1,-1],p [cR,df] [-1,1],p [cQ,cq] [4,-1],p [cR,cq] [1,-1],p [dd,cq] [1,-1],p [df,cq] [1,-1],p [cQ,dk] [4,1],p [cR,dk] [1,1],p [dd,dk] [1,1],p [df,dk] [1,1],p [cQ,dH] [-4,1],p [cR,dH] [-1,1],p [dH,dc] [1,1],p [ff,dc] [1,1],p [cS,cq] [1,-1],p [cT,cq] [1,-1],p [cq,cF] [1,-1],p [cq,cM] [1,-1],p [cq,cO] [1,-1],p [cq,cP] [1,-1],p [cq,cU] [1,1],p [cS,cF] [1,-1],p [cT,cF] [1,-1],p [cF,cM] [1,-1],p [cF,cO] [1,-1],p [cF,cP] [1,-1],p [cF,cU] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cS,cM] [1,-1],p [cT,cM] [1,-1],p [cM,cO] [1,-1],p [cM,cP] [1,-1],p [cM,cU] [1,1],p [cS,cO] [1,-1],p [cT,cO] [1,-1],p [cO,cP] [1,-1],p [cO,cU] [1,1],p [cS,cP] [1,-1],p [cT,cP] [1,-1],p [cP,cU] [1,1],p [cS,cU] [1,1],p [cT,cU] [1,1],p [cS,cV] [1,1],p [cT,cV] [1,1],p [cq,cV] [1,1],p [cF,cV] [1,1],p [cM,cV] [1,1],p [cO,cV] [1,1],p [cP,cV] [1,1]]
@[reducible] def c4:List FQ.C:=[p [fv,fw,fx,fy,fz,fA,fB] [10,-6,10,2,12,-6,1],p [d,fC,fD,fE,eh,dN] [1,1,1,2,-3,1],p [ei,fF,fG,fH,eh] [-5,1,1,1,1],p [fI,dN,fJ,fK,fL] [1,-5,1,1,1],p [ei,ej,fM,fN,dN] [-5,1,1,1,1]]
@[reducible] def c5:List FQ.C:=[p [fO,h,fP,dO,dx,fQ,fR,fS] [12,4,12,4,28,12,4,-1]]
@[reducible] def c6:List FQ.C:=[p [d,fT,fU,x,fV,bW,fW,fX,el] [14,1,2,6,6,2,6,10,12],p [fY,fZ,cI,dP,x,g0,dx,g1,dQ] [5,-1,2,6,14,2,1,1,2],p [d,h,g2,g3,x,g4,g5,g6,el] [14,1,6,1,2,5,2,-1,2],p [g7,dy,dP,x,dx,g8,en,dQ,g9] [20,-4,24,56,4,8,8,8,-1],p [d,dy,eo,ep,es,et,eu] [3,2,1,2,1,1,3],p [d,ej,ga,gb,gc,gd,gf] [3,2,1,2,1,3,1],p [d,dy,eo,eu,ep,et,es] [3,2,1,3,2,1,1]]
@[reducible] def c7:List FQ.C:=[p [cF,gg,cI,gh,en,ez,eA,eB,eC,eD] [1,6,14,6,2,-6,12,2,6,16],p [eE,eF,eG,dS,eH,x,eJ,dT,h,eK] [2,-2,2,4,2,2,2,4,8,1],p [d,dy,dP,x,dx,eL,eM,dQ,dS,eN] [2,-6,6,14,6,2,10,12,10,1],p [eO,eP,eQ,bW,cI,x,eR,dT,eT,eU] [16,6,-6,2,6,14,2,12,6,1]]
@[reducible] def c8:List FQ.C:=[p [bt,dU,bE,ci,f,b,bW,dV,bZ,eW] [1,-4676,c,U,bc,cf,U,bd,bb,ba],p [bt,dU,bE,ci,f,b,bW,dV,bZ,cb] [1,-4676,c,U,bc,cf,U,bd,bb,ba],p [bt,bW,f,bE,ci,bv,bX,cw,cJ,bQ] [1,U,bc,c,U,bd,bb,ba,cf,bL],p [bt,bW,f,bE,ci,bv,bX,cb,cJ,bQ] [1,U,bc,c,U,bd,bb,ba,cf,bL],p [bt,bE,cg,f,bR,b,l,bv,bX,cw,bQ] [1,c,U,bc,bU,br,bq,bd,bb,ba,bL],p [bt,bE,cg,f,bR,b,l,bv,bX,cb,bQ] [1,c,U,bc,bU,br,bq,bd,bb,ba,bL],p [bt,cc,b5,cl,d,f,bE,b,l,bv,bX,cw,bQ] [1,U,U,U,bU,bc,c,br,bq,bd,bb,ba,bL],p [bt,cc,b5,cl,d,f,bE,b,l,bv,bX,cb,bQ] [1,U,U,U,bU,bc,c,br,bq,bd,bb,ba,bL],p [bt,cg,bE,f,bR,b,l,bv,bX,cw,bQ] [1,U,c,bc,bU,br,bq,bd,bb,ba,bL],p [bt,cg,bE,f,bR,b,l,bv,bX,cb,bQ] [1,U,c,bc,bU,br,bq,bd,bb,ba,bL],p [bt,bE,f,bW,b,ci,bv,bX,cw,bQ] [1,c,bc,U,cf,U,bd,bb,ba,bL],p [bt,bE,f,bW,b,ci,bv,bX,cb,bQ] [1,c,bc,U,cf,U,bd,bb,ba,bL],p [bt,ci,bE,f,b,bW,bv,bX,cw,bQ] [1,U,c,bc,cf,U,bd,bb,ba,bL],p [bt,ci,bE,f,b,bW,bv,bX,cb,bQ] [1,U,c,bc,cf,U,bd,bb,ba,bL],p [bt,bE,cg,f,b,l,bv,bX,bR,cw,bQ] [1,c,U,bc,br,bq,bd,bb,bU,ba,bL],p [bt,bE,cg,f,b,l,bv,bX,bR,cb,bQ] [1,c,U,bc,br,bq,bd,bb,bU,ba,bL],p [bt,bE,f,b,ci,bW,bv,bX,cw,bQ] [1,c,bc,cf,U,U,bd,bb,ba,bL],p [bt,bE,f,b,ci,bW,bv,bX,cb,bQ] [1,c,bc,cf,U,U,bd,bb,ba,bL],p [bt,bE,b,cl,b5,f,d,l,cc,bv,bX,cw,bQ] [1,c,br,U,U,bc,bU,bq,U,bd,bb,ba,bL],p [bt,bE,b,cl,b5,f,d,l,cc,bv,bX,cb,bQ] [1,c,br,U,U,bc,bU,bq,U,bd,bb,ba,bL],p [bt,bW,f,bE,ci,bv,cx,bH,cJ,co] [1,U,bc,c,U,bd,bb,ba,cf,bL],p [bt,bE,cg,f,bR,b,l,bv,cx,bH,co] [1,c,U,bc,bU,br,bq,bd,bb,ba,bL],p [bt,cc,b5,cl,d,f,bE,b,l,bv,cx,bH,co] [1,U,U,U,bU,bc,c,br,bq,bd,bb,ba,bL],p [bt,cg,bE,f,bR,b,l,bv,cx,bH,co] [1,U,c,bc,bU,br,bq,bd,bb,ba,bL],p [bt,cl,cc,bE,f,d,b5,b,l,bv,cx,bH,co] [1,U,U,c,bc,bU,U,br,bq,bd,bb,ba,bL],p [bt,ci,bE,f,b,bW,bv,cx,bH,co] [1,U,c,bc,cf,U,bd,bb,ba,bL],p [bt,bE,cg,f,b,l,bv,cx,bR,bH,co] [1,c,U,bc,br,bq,bd,bb,bU,ba,bL],p [bt,bE,f,bW,b,ci,bv,cx,bH,co] [1,c,bc,U,cf,U,bd,bb,ba,bL],p [bt,bE,cc,cl,b5,f,d,l,b,bv,cx,bH,co] [1,c,U,U,U,bc,bU,bq,br,bd,bb,ba,bL],p [bt,bW,f,bE,ci,bv,cz,bH,cJ,cy] [1,U,bc,c,U,bd,bb,ba,cf,ch],p [bt,bE,cg,f,bR,b,l,bv,cz,bH,cy] [1,c,U,bc,bU,br,bq,bd,bb,ba,ch],p [bt,cc,b5,cl,d,f,bE,b,l,bv,cz,bH,cy] [1,U,U,U,bU,bc,c,br,bq,bd,bb,ba,ch]]
@[reducible] def c9:List FQ.C:=[p [bt,cg,bE,f,bR,b,l,bv,cz,bH,cy] [1,U,c,bc,bU,br,bq,bd,bb,ba,ch],p [bt,cl,cc,bE,f,d,b5,b,l,bv,cz,bH,cy] [1,U,U,c,bc,bU,U,br,bq,bd,bb,ba,ch],p [bt,ci,bE,f,b,bW,bv,cz,bH,cy] [1,U,c,bc,cf,U,bd,bb,ba,ch],p [bt,bE,cg,f,b,l,bv,cz,bR,bH,cy] [1,c,U,bc,br,bq,bd,bb,bU,ba,ch],p [bt,bE,l,cl,b5,f,d,b,cc,bv,cz,bH,cy] [1,c,bq,U,U,bc,bU,br,U,bd,bb,ba,ch],p [bt,cc,dz,bz,f,d,dA,b,l,bv,dB,bH,dW] [1,bU,U,4608,bc,U,c,br,bq,bd,bb,ba,899],p [bt,cc,dz,bz,f,d,dA,b,l,bv,dB,cb,dW] [1,bU,U,4608,bc,U,c,br,bq,bd,bb,ba,899],p [bt,cc,dz,bz,f,d,dA,b,l,bv,dB,eX,eY] [1,bU,U,4608,bc,U,c,br,bq,bd,bb,ba,899]]
@[reducible] def c10:List FQ.C:=[p [bt,da,cg,bz,f,cK,b,l,bv,bX,bR,cw,bQ] [1,c,U,c,bc,c,br,bq,bd,bb,cu,ba,cZ],p [bt,da,cg,bz,f,cK,b,l,bv,bX,bR,cb,bQ] [1,c,U,c,bc,c,br,bq,bd,bb,cu,ba,cZ],p [bt,d,cc,cl,b5,f,cK,l,b,bv,bX,db,cw,bQ] [1,cC,bY,bj,bY,bc,c,bq,br,bd,bb,c,ba,cZ],p [bt,d,cc,cl,b5,f,cK,l,b,bv,bX,db,cb,bQ] [1,cC,bY,bj,bY,bc,c,bq,br,bd,bb,c,ba,cZ],p [bt,da,cg,bz,f,cK,b,l,bv,cx,bR,bH,co] [1,c,U,c,bc,c,br,bq,bd,bb,cu,ba,cZ],p [bt,d,l,cl,b5,f,cK,cc,b,bv,cx,db,bH,co] [1,cC,bq,bj,bY,bc,c,bY,br,bd,bb,c,ba,cZ],p [bt,da,cg,bz,f,cK,b,l,bv,cz,bR,bH,cy] [1,c,U,c,bc,c,br,bq,bd,bb,cu,ba,3025],p [bt,d,l,cl,b5,f,cK,cc,b,bv,cz,db,bH,cy] [1,cC,bq,bj,bY,bc,c,bY,br,bd,bb,c,ba,3025],p [e,d,dX,g,eZ,i,f,h,bz,b,l,bD,dY,bg,o] [1,13764,3596,17360,5084,780,bc,780,7120,br,bq,bd,bb,ba,4080],p [e,i,bQ,b5,d,f,h,g,dX,b,l,bD,cp,bg,o] [3,c,205,b2,r,J,c,be,r,N,M,z,I,D,b3],p [e,bw,bQ,g,f0,bM,h,d,b,l,bD,cp,i,bg,x] [3,J,205,bp,r,8514,c,bp,N,M,z,I,c,D,14848],p [e,i,g,f,f1,de,h,x,d,b,l,bZ,dZ,bg,f2] [3,c,bp,J,6536,9336,c,5512,bp,N,M,z,I,D,1271],p [e,dC,dD,g,bz,de,h,bw,d,b,l,bD,dZ,bg,cy] [1,7336,22,20392,10130,2838,22,bc,27728,br,bq,bd,bb,ba,1650],p [e,dC,dD,g,bz,de,h,l,bw,b,d,bD,bH,bg,f3] [1,7336,22,20392,10130,2838,22,bq,bc,br,27728,bd,bb,ba,1158],p [e,dC,dD,g,bz,de,h,b,bw,d,l,bD,cp,bg,cL] [1,7336,22,20392,10130,2838,22,br,bc,27728,bq,bd,bb,ba,1158],p [e,i,j,dg,d,bM,h,g,b,l,bn,bw,A,dh,b1] [3,1280,B,3072,be,8514,1280,be,N,M,D,J,z,12800,I],p [e,b,i,bw,bM,h,bR,f4,f5,l,bZ,cA,bg,dE] [3,N,c,J,8514,c,bp,be,46592,M,z,I,D,205],p [e,bw,e0,b,bM,h,bR,x,l,bZ,cA,i,bg,dE] [3,J,r,N,8514,c,bp,46592,M,z,I,c,D,205],p [e,f6,bR,bM,h,bw,dO,i,b,l,bD,cb,di,dj] [3,be,bp,8514,c,J,r,c,N,M,z,I,205,D],p [e,x,d,dO,f7,bM,bR,bw,b,l,bD,cb,dj,di] [1,bY,c,U,c,2838,cu,bc,br,bq,bd,bb,ba,687]]
@[reducible] def c11:List FQ.C:=[p [e,f8,d0,g,i,W,f,h,x,d,b,l,bD,dY,bg,o] [5,527,r,bp,bj,r,bI,bj,bP,r,bN,bO,bJ,B,bK,bT],p [e,o,bQ,f9,b5,i,f,h,b9,d0,b,bW,bD,cp,bg,fa] [5,bT,2987,51200,r,bj,bI,bj,r,r,3863539261440,w,bJ,B,bK,51200],p [e,d,bQ,d1,W,d0,g,h,i,x,b,l,bD,cp,bg,dl] [5,r,2987,-1370,r,r,bp,bj,bj,bP,bN,bO,bJ,B,bK,-17554],p [e,dm,x,i,W,d0,bQ,h,g,d,b,l,bD,cp,bg,d2] [15,bI,58368,t,47616,47616,8961,t,95232,47616,d9,21120,b7,b6,b8,-51292],p [e,bQ,x,i,W,dF,d0,h,g,d,b,l,bD,cp,bg,dG] [5,2987,bP,bj,r,bI,r,bj,bp,r,bN,bO,bJ,B,bK,bT],p [e,j,b5,V,f,h,d,g,b,l,bu,bB,cn,i,bg,o] [3,B,b2,q,J,c,r,be,N,M,7021,I,z,c,D,b3],p [e,j,b5,V,f,h,d,g,b,l,o,bB,bu,i,b0,bx] [3,B,b2,q,J,c,r,be,N,M,b3,I,q,c,D,z],p [e,j,b5,V,f,h,d,g,b,l,bn,o,bB,bu,i,A] [3,B,b2,q,J,c,r,be,N,M,D,b3,I,q,c,z],p [e,j,b5,f,h,d,g,b,l,o,bB,bu,V,i,b0,bx] [3,B,b2,J,c,r,be,N,M,b3,I,q,q,c,D,z],p [e,j,b5,f,h,d,g,b,l,bn,o,bB,bu,V,i,A] [3,B,b2,J,c,r,be,N,M,D,b3,I,q,q,c,z],p [e,j,b5,V,f,h,d,g,b,l,bu,bB,i,bg,cn,o] [3,B,b2,q,J,c,r,be,N,M,7021,I,c,D,z,b3],p [e,j,b5,f,h,d,g,b,l,o,bB,bu,i,b0,V,bx] [3,B,b2,J,c,r,be,N,M,b3,I,q,c,D,q,z],p [e,j,b5,f,h,d,g,b,l,bn,o,bB,bu,i,V,A] [3,B,b2,J,c,r,be,N,M,D,b3,I,q,c,q,z],p [e,b5,j,g,f,h,d,b,l,o,bB,A,V,i,bg,bu] [3,b2,B,be,J,c,r,N,M,b3,I,z,q,c,D,q],p [e,b5,j,f,h,d,g,b,l,o,bB,A,bu,i,bg,V] [3,b2,B,J,c,r,be,N,M,b3,I,z,q,c,D,q],p [e,b5,j,f,h,d,g,b,l,o,bB,A,bu,i,b0,V] [3,b2,B,J,c,r,be,N,M,b3,I,z,q,c,D,q],p [e,b5,j,f,h,d,g,b,l,bn,o,bB,A,bu,i,V] [3,b2,B,J,c,r,be,N,M,D,b3,I,z,q,c,q],p [e,j,b5,V,f,h,d,g,b,l,o,bB,bu,i,bg,bx] [3,B,b2,q,J,c,r,be,N,M,b3,I,q,c,D,z],p [e,j,b5,V,f,h,d,g,b,l,o,bB,A,bu,i,bg] [3,B,b2,q,J,c,r,be,N,M,b3,I,z,q,c,D],p [e,i,j,b5,d,f,h,g,b,l,o,bB,bu,V,b0,bx] [3,c,B,b2,r,J,c,be,N,M,b3,I,q,q,D,z],p [e,i,j,b5,d,f,h,g,b,l,bn,o,bB,bu,V,A] [3,c,B,b2,r,J,c,be,N,M,D,b3,I,q,q,z],p [e,b5,V,f,h,d,g,b,l,bn,o,bB,bu,i,j,A] [3,b2,q,J,c,r,be,N,M,D,b3,I,q,c,B,z],p [e,i,b5,d,j,f,h,g,b,l,bn,o,bB,bu,V,A] [3,c,b2,r,B,J,c,be,N,M,D,b3,I,q,q,z],p [e,i,j,V,bz,f,h,d,g,b,l,bs,bG,o,b0,bx] [3,c,B,q,b2,J,c,r,bp,N,M,I,q,b3,D,z],p [e,i,j,V,bz,f,h,d,g,b,l,bs,o,bG,b0,bx] [3,c,B,q,b2,J,c,r,bp,N,M,I,b3,q,D,z],p [e,i,j,V,bz,f,h,d,g,b,l,bn,bs,o,bG,A] [3,c,B,q,b2,J,c,r,bp,N,M,D,I,b3,q,z],p [e,j,b5,V,f,h,d,g,b,l,bs,o,bu,i,bg,bx] [3,B,b2,q,J,c,r,be,N,M,I,b3,q,c,D,z],p [e,j,b5,V,f,h,d,g,b,l,bs,o,bu,i,b0,bx] [3,B,b2,q,J,c,r,be,N,M,I,b3,q,c,D,z],p [e,j,b5,V,f,h,d,g,b,l,bn,bs,o,bu,i,A] [3,B,b2,q,J,c,r,be,N,M,D,I,b3,q,c,z],p [e,i,j,bz,f,h,d,g,b,l,bs,bG,o,V,b0,bx] [3,c,B,b2,J,c,r,bp,N,M,I,q,b3,q,D,z],p [e,i,j,bz,f,h,d,g,b,l,bs,o,V,b0,bG,bx] [3,c,B,b2,J,c,r,bp,N,M,I,b3,q,D,q,z],p [e,i,j,bz,f,h,d,g,b,l,bn,bs,o,V,bG,A] [3,c,B,b2,J,c,r,bp,N,M,D,I,b3,q,q,z]]
@[reducible] def c12:List FQ.C:=[p [e,j,b5,V,f,h,d,g,b,l,bs,o,i,bg,bu,bx] [3,B,b2,q,J,c,r,be,N,M,I,b3,c,D,q,z],p [e,i,j,bz,f,h,d,g,b,l,bs,bG,o,b0,V,bx] [3,c,B,b2,J,c,r,bp,N,M,I,q,b3,D,q,z],p [e,i,j,bz,f,h,d,g,b,l,bs,o,bG,b0,V,bx] [3,c,B,b2,J,c,r,bp,N,M,I,b3,q,D,q,z],p [e,i,j,bz,f,h,d,g,b,l,bn,bs,o,bG,V,A] [3,c,B,b2,J,c,r,bp,N,M,D,I,b3,q,q,z],p [e,b5,j,d,f,h,g,b,l,bs,o,A,V,i,bg,bu] [3,b2,B,r,J,c,be,N,M,I,b3,z,q,c,D,q],p [e,b5,j,d,f,h,g,b,l,bs,o,A,V,i,b0,bG] [3,b2,B,r,J,c,be,N,M,I,b3,z,q,c,D,q],p [e,b5,j,f,h,d,g,b,l,bs,o,A,bu,V,i,bg] [3,b2,B,J,c,r,be,N,M,I,b3,z,q,q,c,D],p [e,b5,j,f,h,d,g,b,l,bs,o,A,bG,i,b0,V] [3,b2,B,J,c,r,be,N,M,I,b3,z,q,c,D,q],p [e,b5,j,f,h,d,g,b,l,bn,bs,o,A,bG,i,V] [3,b2,B,J,c,r,be,N,M,D,I,b3,z,q,c,q],p [e,j,b5,f,h,d,g,b,l,bs,o,bu,i,bg,V,bx] [3,B,b2,J,c,r,be,N,M,I,b3,q,c,D,q,z],p [e,j,b5,f,h,d,g,b,l,bs,o,bu,i,b0,V,bx] [3,B,b2,J,c,r,be,N,M,I,b3,q,c,D,q,z],p [e,j,b5,f,h,d,g,b,l,bn,bs,o,bu,i,V,A] [3,B,b2,J,c,r,be,N,M,D,I,b3,q,c,q,z],p [e,j,b5,V,f,h,d,g,b,l,bs,o,A,bu,i,bg] [3,B,b2,q,J,c,r,be,N,M,I,b3,z,q,c,D],p [e,i,j,V,bz,f,h,d,g,b,l,bs,o,A,bG,b0] [3,c,B,q,b2,J,c,r,bp,N,M,I,b3,z,q,D],p [e,i,j,b5,d,V,f,h,g,b,l,bs,o,bu,bg,bx] [3,c,B,b2,r,q,J,c,be,N,M,I,b3,q,D,z],p [e,i,j,b5,d,f,h,g,b,l,bs,bG,o,V,b0,bx] [3,c,B,b2,r,J,c,be,N,M,I,q,b3,q,D,z],p [e,i,j,b5,d,f,h,g,b,l,bs,o,bG,V,b0,bx] [3,c,B,b2,r,J,c,be,N,M,I,b3,q,q,D,z],p [e,i,j,b5,d,f,h,g,b,l,bn,bs,o,bG,V,A] [3,c,B,b2,r,J,c,be,N,M,D,I,b3,q,q,z],p [e,i,V,bz,f,h,d,g,b,l,bn,bs,o,bG,j,A] [3,c,q,b2,J,c,r,bp,N,M,D,I,b3,q,B,z],p [e,i,b5,d,j,f,h,g,b,l,bn,bs,o,bG,V,A] [3,c,b2,r,B,J,c,be,N,M,D,I,b3,q,q,z],p [e,i,cj,j,bz,f,h,d,g,b,l,bn,o,A,V,b1] [3,c,q,B,b2,J,c,r,bp,N,M,D,b3,z,q,I],p [e,j,b5,V,f,h,d,g,b,l,o,bx,i,bg,bu,b1] [3,B,b2,q,J,c,r,be,N,M,b3,z,c,D,q,I],p [e,i,j,V,bz,f,h,d,g,b,l,o,bx,bG,b0,b1] [3,c,B,q,b2,J,c,r,bp,N,M,b3,z,q,D,I],p [e,j,b5,V,f,h,d,g,b,l,o,bx,bu,i,bg,b1] [3,B,b2,q,J,c,r,be,N,M,b3,z,q,c,D,I],p [e,b5,j,i,f,h,d,g,b,l,o,A,V,bg,bu,b1] [3,b2,B,c,J,c,r,be,N,M,b3,z,q,D,q,I],p [e,b5,j,i,f,h,d,g,b,l,o,A,V,b0,bG,b1] [3,b2,B,c,J,c,r,be,N,M,b3,z,q,D,q,I],p [e,b5,j,f,h,d,g,b,l,o,A,bu,V,i,bg,b1] [3,b2,B,J,c,r,be,N,M,b3,z,q,q,c,D,I],p [e,b5,j,f,h,d,g,b,l,o,A,bG,V,i,b0,b1] [3,b2,B,J,c,r,be,N,M,b3,z,q,q,c,D,I],p [e,i,cj,j,bz,f,h,d,g,b,l,o,A,b0,V,b1] [3,c,q,B,b2,J,c,r,bp,N,M,b3,z,D,q,I],p [e,i,j,b5,d,f,h,g,b,l,o,V,bx,bu,bg,b1] [3,c,B,b2,r,J,c,be,N,M,b3,q,z,q,D,I],p [e,i,j,b5,d,f,h,g,b,l,o,V,bx,bG,b0,b1] [3,c,B,b2,r,J,c,be,N,M,b3,q,z,q,D,I],p [e,i,j,b5,d,f,h,g,b,l,bn,o,A,cj,V,b1] [3,c,B,b2,r,J,c,be,N,M,D,b3,z,q,q,I]]
@[reducible] def c13:List FQ.C:=[p [e,i,V,bz,f,h,d,g,b,l,bn,o,A,cj,j,b1] [3,c,q,b2,J,c,r,bp,N,M,D,b3,z,q,B,I],p [e,i,b5,d,j,f,h,g,b,l,bn,o,A,cj,V,b1] [3,c,b2,r,B,J,c,be,N,M,D,b3,z,q,q,I],p [e,j,b5,V,f,h,d,g,b,l,o,A,bu,i,bg,b1] [3,B,b2,q,J,c,r,be,N,M,b3,z,q,c,D,I],p [e,j,b5,V,f,h,d,g,b,l,o,A,bu,i,b0,b1] [3,B,b2,q,J,c,r,be,N,M,b3,z,q,c,D,I],p [e,j,b5,V,f,h,d,g,b,l,bn,o,A,bu,i,b1] [3,B,b2,q,J,c,r,be,N,M,D,b3,z,q,c,I],p [e,i,j,V,bz,f,h,d,g,b,l,o,A,bG,b0,b1] [3,c,B,q,b2,J,c,r,bp,N,M,b3,z,q,D,I],p [e,i,j,V,bz,f,h,d,g,b,l,bn,o,A,bG,b1] [3,c,B,q,b2,J,c,r,bp,N,M,D,b3,z,q,I],p [e,i,j,V,bz,f,h,d,g,b,l,bn,o,A,cj,b1] [3,c,B,q,b2,J,c,r,bp,N,M,D,b3,z,q,I],p [e,i,j,V,bz,f,h,d,g,b,l,o,A,b0,bG,b1] [3,c,B,q,b2,J,c,r,bp,N,M,b3,z,D,q,I],p [e,j,b5,V,f,h,d,g,b,l,o,A,i,bg,bu,b1] [3,B,b2,q,J,c,r,be,N,M,b3,z,c,D,q,I],p [e,i,j,V,bz,f,h,d,g,b,l,o,A,cj,b0,b1] [3,c,B,q,b2,J,c,r,bp,N,M,b3,z,q,D,I],p [e,j,b5,f,h,d,g,b,l,o,A,bu,i,bg,V,b1] [3,B,b2,J,c,r,be,N,M,b3,z,q,c,D,q,I],p [e,j,b5,f,h,d,g,b,l,o,A,bu,i,b0,V,b1] [3,B,b2,J,c,r,be,N,M,b3,z,q,c,D,q,I],p [e,j,b5,f,h,d,g,b,l,bn,o,A,bu,i,V,b1] [3,B,b2,J,c,r,be,N,M,D,b3,z,q,c,q,I],p [e,i,j,bz,f,h,d,g,b,l,o,A,bG,b0,V,b1] [3,c,B,b2,J,c,r,bp,N,M,b3,z,q,D,q,I],p [e,i,j,bz,f,h,d,g,b,l,bn,o,A,bG,V,b1] [3,c,B,b2,J,c,r,bp,N,M,D,b3,z,q,q,I],p [e,i,j,bz,f,h,d,g,b,l,o,A,cj,b0,V,b1] [3,c,B,b2,J,c,r,bp,N,M,b3,z,q,D,q,I],p [e,i,j,bz,f,h,d,g,b,l,bn,o,A,cj,V,b1] [3,c,B,b2,J,c,r,bp,N,M,D,b3,z,q,q,I],p [e,i,j,b5,d,f,h,g,b,l,o,A,bu,bg,V,b1] [3,c,B,b2,r,J,c,be,N,M,b3,z,q,D,q,I],p [e,i,j,b5,d,f,h,g,b,l,o,A,bu,b0,V,b1] [3,c,B,b2,r,J,c,be,N,M,b3,z,q,D,q,I],p [e,i,j,b5,d,f,h,g,b,l,bn,o,A,bu,V,b1] [3,c,B,b2,r,J,c,be,N,M,D,b3,z,q,q,I],p [e,i,j,b5,d,V,f,h,g,b,l,o,A,bu,bg,b1] [3,c,B,b2,r,q,J,c,be,N,M,b3,z,q,D,I],p [e,i,j,b5,d,f,h,g,b,l,o,A,bG,b0,V,b1] [3,c,B,b2,r,J,c,be,N,M,b3,z,q,D,q,I],p [e,i,j,b5,d,f,h,g,b,l,bn,o,A,bG,V,b1] [3,c,B,b2,r,J,c,be,N,M,D,b3,z,q,q,I],p [e,i,j,b5,d,V,f,h,g,b,l,o,A,bG,b0,b1] [3,c,B,b2,r,q,J,c,be,N,M,b3,z,q,D,I],p [e,i,j,b5,d,f,h,g,b,l,o,A,cj,b0,V,b1] [3,c,B,b2,r,J,c,be,N,M,b3,z,q,D,q,I],p [e,i,j,b5,d,V,f,h,g,b,l,o,A,cj,b0,b1] [3,c,B,b2,r,q,J,c,be,N,M,b3,z,q,D,I],p [e,fc,b9,bW,b,g,i,f,h,e1,o,bF,bZ,fd,b0,co] [1,5888,4352,bY,cf,bY,5888,bc,5888,bj,5592,-4352,bd,bb,ba,1775],p [e,bF,fe,b9,bz,f,h,fg,o,fh,b,bW,bD,dn,b0,dp] [1,-14912,1856,ct,ct,bc,3712,16768,26712,25152,cf,36352,bd,bb,ba,3951],p [e,x,e2,bF,h,b9,cJ,bM,d,bw,bD,dn,g,b0,i,dp] [9,50176,w,-8448,25088,8448,6954370670592,8646,67072,2466,2745,1476,75520,936,25088,2023],p [e,e2,bF,d,x,bM,dp,g,b,l,bD,dn,fi,b0,bw] [1,bj,c,cC,c,17686,bL,cu,br,bq,bd,bb,c,ba,bc],p [e,b,g,fj,i,dp,bM,h,bF,bw,l,bD,dn,d,b0,fk] [1,br,bY,4864,2560,111,2326,2560,-256,bc,bq,bd,bb,9984,ba,256]]
@[reducible] def c14:List FQ.C:=[p [e,bF,e0,b,d,bM,dq,g,bw,l,bZ,cA,dr,bg,dE] [1,c,bj,br,35328,17686,-7424,cC,bc,bq,bd,bb,c,ba,bL],p [e,e1,i,fl,W,bF,f,h,o,g,b,l,bD,cb,dj,di] [1,13312,5888,11776,bY,-10240,bc,5888,17368,bY,br,bq,bd,bb,ba,1775],p [e,g,bF,d,i,dr,f,dq,h,o,b,l,bD,cb,dj,di] [5,51200,-15872,35328,bj,-15872,bI,-19456,bj,bT,bN,bO,bJ,B,bK,2987],p [e,d,cB,cd,bM,g,bw,bF,dI,bZ,bH,b9,b0,cJ,cD] [3,35328,4864,6400,17730,37120,J,17408,3072,z,I,1792,D,cv,-3507],p [e,b9,b5,d3,cd,f,o,bz,b,bW,bZ,bH,e3,b0,cD] [3,t,8448,22272,bY,J,31624,56576,cv,150528,z,I,75264,D,-3507],p [e,bF,bR,x,d,bM,d3,bw,b,l,bZ,bH,e4,b0,cD] [1,3712,cu,ct,c,10262,3712,bc,br,bq,bd,bb,6528,ba,bL],p [e,bF,cB,dq,d,bM,g,bw,b,l,bZ,bH,dr,b0,cD] [1,1536,5888,-13312,11776,5910,bY,bc,br,bq,bd,bb,1536,ba,bL],p [e,bw,W,cd,bM,d,dJ,bR,b,l,bZ,bH,bF,b0,cD] [3,J,M,8832,17730,22144,13184,74624,N,M,z,I,22272,D,-3507],p [e,x,o,cW,bR,d,f,bF,e5,b,l,bZ,bH,cD,b0] [1,ct,2520,U,cu,c,bc,-2816,ct,br,bq,bd,bb,2095,ba],p [e,e5,bF,g,cW,cD,f,bR,b,l,bZ,bH,d,b0,o] [1,ct,-2816,ct,U,2095,bc,c,br,bq,bd,bb,cu,ba,2520],p [e,d,cB,g,bM,cd,bw,bF,dI,bD,cE,b9,bg,cJ,cL] [3,35328,4864,37120,17730,6400,J,17408,3072,z,I,1792,D,cv,3507],p [e,cd,b5,d3,b9,f,o,bz,b,bW,bD,cE,e3,bg,cL] [3,bY,8448,22272,t,J,31624,56576,cv,150528,z,I,75264,D,3507],p [e,d3,bR,bw,x,bM,d,bF,b,l,bD,cE,e4,bg,cL] [1,3712,cu,bc,ct,10262,c,3712,br,bq,bd,bb,6528,ba,ch],p [e,g,cB,bw,dq,bM,d,bF,b,l,bD,cE,dr,bg,cL] [1,bY,5888,bc,-13312,5910,11776,1536,br,bq,bd,bb,1536,ba,ch],p [e,bw,W,cd,bM,d,dJ,bR,b,l,bD,cE,bF,bg,cL] [3,J,M,8832,17730,22144,13184,74624,N,M,z,I,22272,D,3507],p [e,x,o,cW,d,f,bF,e6,b,l,bD,cE,bR,bg,e7] [1,ct,2520,U,c,bc,-2816,ct,br,bq,bd,bb,cu,ba,2095],p [e,bF,g,cW,e6,f,e7,bR,b,l,bD,cE,d,bg,o] [1,-2816,ct,U,ct,bc,2095,c,br,bq,bd,bb,cu,ba,2520],p [e,d,cB,g,bM,bw,bF,cd,dI,bD,cp,b9,bg,cJ,d4] [3,35328,4864,37120,17730,J,17408,6400,3072,z,I,1792,D,cv,3507],p [e,bF,g,d3,x,bM,bw,d,cB,b,l,bD,cp,bg,d4] [1,1536,3072,1536,bU,5910,bc,6144,4352,br,bq,bd,bb,ba,ch],p [e,g,bw,dJ,d,bM,cB,cd,b,l,bD,cp,bF,bg,d4] [1,9856,bc,640,11136,5910,U,1536,br,bq,bd,bb,4608,ba,ch],p [e,cd,e8,bF,cW,bM,d,bw,b,l,bD,cp,g,bg,d4] [1,4352,768,bY,U,5910,12544,bc,br,bq,bd,bb,19712,ba,ch],p [e,d,bw,cW,e8,bM,bF,cd,b,l,bD,cp,g,bg,d4] [1,12544,bc,U,768,5910,bY,4352,br,bq,bd,bb,19712,ba,ch],p [e,d,bF,x,d1,W,fm,h,g,i,b,l,bD,cA,b0,dl] [5,r,-15872,bP,-1370,r,2987,bj,bp,bj,bN,bO,bJ,B,bK,-17554],p [e,i,b9,d1,bF,x,h,dl,g,b,bW,bZ,cA,b0,fo] [5,bj,r,-1370,-15872,35328,bj,-17554,r,3863539261440,w,bJ,B,bK,2987],p [e,fp,d,cd,d1,g,bF,x,dl,cB,b,l,bD,cA,b0] [1,ch,9216,1536,-274,9216,4608,2560,5910,U,br,bq,bd,bb,ba],p [e,d,dm,x,fq,W,bF,h,g,i,b,l,bD,cA,b0,d2] [15,47616,bI,58368,8961,47616,-47616,t,95232,t,d9,21120,b7,b6,b8,-51292],p [e,dm,d,b9,x,bF,cB,h,g,W,b,i,bZ,cA,b0,d2] [3,bc,1928,U,24048,-4744,5974,7014,6672,1928,cv,7014,z,I,D,-700],p [e,fr,d2,d,cd,bF,g,x,bw,cB,b,l,bD,cA,b0] [1,ch,5910,9216,1536,4608,9216,2560,bc,U,br,bq,bd,bb,ba],p [e,d,bF,x,W,dF,cd,h,g,i,b,l,bD,cA,b0,dG] [3,25653,1230,323,7731,J,2987,7014,33384,7014,N,M,z,I,D,152]]
@[reducible] def c15:List FQ.C:=[p [e,j,x,i,W,f,h,g,d,b,l,o,bB,bC,b4,b0,bx] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,B,bA,bA,bK,bJ],p [e,j,x,i,W,f,h,g,d,b,l,bn,o,bB,bC,b4,A] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,B,bA,bA,bJ],p [e,i,j,x,f,h,d,g,b,W,o,bB,bC,b9,bg,b4,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b6,y,bi,b8,y,b7],p [e,i,j,x,f,h,d,g,b,W,o,bB,bC,b9,b0,b4,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b6,y,bi,b8,y,b7],p [e,i,j,x,f,h,d,g,b,W,bn,o,bB,bC,b9,b4,A] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b6,y,bi,y,b7],p [e,i,j,x,f,h,d,g,b,W,o,bB,A,bC,b9,bg,b4] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b6,b7,y,bi,b8,y],p [e,i,j,x,f,h,d,g,b,W,o,bB,A,bC,b9,b0,b4] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b6,b7,y,bi,b8,y],p [e,i,j,x,f,h,d,g,b,W,bn,o,bB,A,bC,b9,b4] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b6,b7,y,bi,y],p [e,j,b5,V,f,h,d,g,b,l,bC,bB,cn,d5,i,bg,o] [3,B,b2,z,J,c,r,be,N,M,7021,I,z,7021,c,D,b3],p [e,i,j,x,f,h,d,g,b,W,o,bB,bC,b4,b9,b0,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b6,y,y,bi,b8,b7],p [e,i,j,x,f,h,d,g,b,W,bn,o,bB,bC,b4,b9,A] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b6,y,y,bi,b7],p [e,j,b5,V,f,h,d,g,b,l,bC,bB,cn,i,bg,d5,o] [3,B,b2,z,J,c,r,be,N,M,7021,I,z,c,D,7021,b3],p [e,i,j,x,g,f,h,d,bu,b,ca,o,bB,A,cr,ce,b0] [15,t,bk,bl,bm,bf,t,w,y,bh,w,bo,b6,b7,y,bi,b8],p [e,i,j,x,g,f,h,d,bu,b,ca,bn,o,bB,A,cr,ce] [15,t,bk,bl,bm,bf,t,w,y,bh,w,b8,bo,b6,b7,y,bi],p [e,i,j,x,b4,f,h,d,g,b,W,o,bB,bC,b9,b0,bx] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b6,y,bi,b8,b7],p [e,i,j,x,f,h,d,g,b,W,o,b4,bB,bC,b9,b0,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,y,b6,y,bi,b8,b7],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,bB,bC,b9,A] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,bo,b6,y,bi,b7],p [e,i,j,x,b4,f,h,d,g,b,W,o,bB,A,bC,b9,b0] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b6,b7,y,bi,b8],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,bB,A,bC,b9] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,bo,b6,b7,y,bi],p [e,i,j,b5,d,V,f,h,g,b,l,bC,bB,cn,d5,bg,o] [3,c,B,b2,r,z,J,c,be,N,M,7021,I,z,7021,D,b3],p [e,x,i,W,f,h,g,d,b,l,bn,o,bB,bC,b4,j,A] [5,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,B,bA,bA,bV,bJ],p [e,i,x,b4,f,h,d,g,b,W,bn,o,bB,bC,b9,j,A] [15,t,bl,y,bf,t,w,bm,bh,w,b8,bo,b6,y,bi,bk,b7],p [e,j,x,i,W,b4,f,h,g,d,b,l,bs,o,bC,bg,bx] [5,bV,bP,bj,r,bA,bI,bj,bp,r,bN,bO,B,bT,bA,bK,bJ],p [e,j,x,i,W,f,h,g,d,b,l,bs,bS,o,b4,b0,bx] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,B,bA,bT,bA,bK,bJ],p [e,j,x,i,W,f,h,g,d,b,l,bs,o,bS,b4,b0,bx] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,B,bT,bA,bA,bK,bJ],p [e,j,x,i,W,f,h,g,d,b,l,bn,bs,o,bS,b4,A] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bK,B,bT,bA,bA,bJ],p [e,i,j,x,b4,f,h,d,g,b,W,bs,o,bC,b9,bg,bx] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b6,bo,y,bi,b8,b7],p [e,i,j,x,f,h,d,g,b,W,bs,b4,o,bC,b9,bg,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,b6,y,bo,y,bi,b8,b7],p [e,i,j,x,f,h,d,g,b,W,bs,o,bS,b9,b0,b4,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,b6,bo,y,bi,b8,y,b7],p [e,i,j,x,f,h,d,g,b,W,bn,bs,o,bS,b9,b4,A] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,b6,bo,y,bi,y,b7],p [e,i,j,x,b4,f,h,d,g,b,W,bs,o,A,bC,b9,bg] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b6,bo,b7,y,bi,b8],p [e,i,j,x,f,h,d,g,b,W,bs,o,A,bS,b9,b0,b4] [15,t,bk,bl,bf,t,w,bm,bh,w,b6,bo,b7,y,bi,b8,y]]
@[reducible] def c16:List FQ.C:=[p [e,i,j,x,f,h,d,g,b,W,bn,bs,o,A,bS,b9,b4] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,b6,bo,b7,y,bi,y],p [e,i,j,x,b4,f,h,d,g,b,W,bs,o,b9,bg,bC,bx] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b6,bo,bi,b8,y,b7],p [e,i,j,x,f,h,d,g,b,W,bs,o,bS,b4,b9,b0,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,b6,bo,y,y,bi,b8,b7],p [e,i,j,x,f,h,d,g,b,W,bn,bs,o,bS,b4,b9,A] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,b6,bo,y,y,bi,b7],p [e,i,j,x,d,f,h,bG,g,b,ca,bs,o,A,cr,ce,b0] [15,t,bk,bl,w,bf,t,y,bm,bh,w,b6,bo,b7,y,bi,b8],p [e,i,j,x,d,f,h,bG,g,b,ca,bn,bs,o,A,cr,ce] [15,t,bk,bl,w,bf,t,y,bm,bh,w,b8,b6,bo,b7,y,bi],p [e,i,j,x,f,h,d,g,b,W,bs,b4,o,bS,b9,b0,bx] [15,t,bk,bl,bf,t,w,bm,bh,w,b6,y,bo,y,bi,b8,b7],p [e,i,j,x,b4,f,h,d,g,b,W,bn,bs,o,bS,b9,A] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,b6,bo,y,bi,b7],p [e,i,j,x,b4,f,h,d,g,b,W,bs,o,A,bS,b9,b0] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b6,bo,b7,y,bi,b8],p [e,i,j,x,b4,f,h,d,g,b,W,bn,bs,o,A,bS,b9] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,b6,bo,b7,y,bi],p [e,x,i,W,f,h,g,d,b,l,bn,bs,o,bS,b4,j,A] [5,bP,bj,r,bI,bj,bp,r,bN,bO,bK,B,bT,bA,bA,bV,bJ],p [e,i,x,b4,f,h,d,g,b,W,bn,bs,o,bS,b9,j,A] [15,t,bl,y,bf,t,w,bm,bh,w,b8,b6,bo,y,bi,bk,b7],p [e,j,x,i,W,f,h,g,d,b,l,o,b4,bx,bC,bg,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bA,bJ,bA,bK,B],p [e,j,x,i,W,f,h,g,d,b,l,o,b4,bx,bS,b0,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bA,bJ,bA,bK,B],p [e,j,x,i,W,f,h,g,d,b,l,bn,o,A,ck,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,bJ,bA,bA,B],p [e,i,j,x,f,h,d,g,b,W,o,b4,bx,bC,b9,bg,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,y,b7,y,bi,b8,b6],p [e,i,j,x,f,h,d,g,b,W,o,b4,bx,bS,b9,b0,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,y,b7,y,bi,b8,b6],p [e,i,j,x,ds,f,h,d,g,b,ca,o,cr,cn,ce,b0,b1] [15,t,bk,bl,7329,bf,t,w,bm,bh,w,19236,y,b7,bi,b8,b6],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,A,e9,b9,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,936,b7,y,bi,b6],p [e,i,j,x,g,f,h,d,bu,b,ca,bn,o,A,ce,cr,b1] [15,t,bk,bl,bm,bf,t,w,y,bh,w,b8,bo,b7,bi,y,b6],p [e,i,j,x,d,f,h,bG,g,b,ca,bn,o,A,ce,cr,b1] [15,t,bk,bl,w,bf,t,y,bm,bh,w,b8,bo,b7,bi,y,b6],p [e,i,j,x,b9,f,h,d,g,b,W,bn,o,A,ck,b4,b1] [15,t,bk,bl,bi,bf,t,w,bm,bh,w,b8,bo,b7,y,y,b6],p [e,i,j,x,f,h,d,g,b,W,bn,o,A,ck,b9,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,y,b6],p [e,i,j,x,f,h,d,g,b,W,o,b4,bx,b9,bg,bC,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,y,b7,bi,b8,y,b6],p [e,i,j,x,f,h,d,g,b,W,o,b4,bx,b9,b0,bS,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,y,b7,bi,b8,y,b6],p [e,i,j,x,ds,f,h,d,g,b,ca,o,cr,ce,b0,cn,b1] [15,t,bk,bl,7329,bf,t,w,bm,bh,w,19236,y,bi,b8,b7,b6],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,A,b9,e9,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,936,b7,bi,y,b6],p [e,i,j,x,f,h,d,g,b,W,bn,o,A,ck,b4,b9,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b7,y,y,bi,b6],p [e,i,j,x,b9,f,h,d,g,b,W,o,A,b4,ck,b0,b1] [15,t,bk,bl,bi,bf,t,w,bm,bh,w,bo,b7,y,y,b8,b6],p [e,i,j,x,b9,f,h,d,g,b,W,bn,o,A,b4,ck,b1] [15,t,bk,bl,bi,bf,t,w,bm,bh,w,b8,bo,b7,y,y,b6],p [e,i,j,x,cj,f,h,d,g,b,ca,o,cr,cn,ce,b0,b1] [15,t,bk,bl,7329,bf,t,w,bm,bh,w,bo,y,b7,bi,b8,b6],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,A,ck,b9,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,b6]]
@[reducible] def c17:List FQ.C:=[p [e,i,j,b5,d,cj,f,h,g,b,l,o,d5,cN,V,b0,b1] [3,c,B,b2,r,7021,J,c,be,N,M,b3,z,z,7021,D,I],p [e,x,i,W,f,h,g,d,b,l,bn,o,A,ck,b4,j,b1] [5,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,bJ,bA,bA,bV,B],p [e,i,x,b4,f,h,d,g,b,W,bn,o,A,bC,b9,j,b1] [15,t,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,bk,b6],p [e,i,x,b4,f,h,d,g,b,W,bn,o,A,bS,b9,j,b1] [15,t,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,bk,b6],p [e,i,x,b4,f,h,d,g,b,W,bn,o,A,ck,b9,j,b1] [15,t,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,bk,b6],p [e,j,x,i,W,f,h,g,d,b,l,o,A,bC,bg,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,bA,B],p [e,j,x,i,W,f,h,g,d,b,l,o,A,bC,b0,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,bA,B],p [e,j,x,i,W,f,h,g,d,b,l,bn,o,A,bC,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,bJ,bA,bA,B],p [e,j,x,i,W,b4,f,h,g,d,b,l,o,A,bC,bg,b1] [5,bV,bP,bj,r,bA,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,B],p [e,j,x,i,W,f,h,g,d,b,l,o,A,bS,b0,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,bA,B],p [e,j,x,i,W,f,h,g,d,b,l,bn,o,A,bS,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bK,bT,bJ,bA,bA,B],p [e,j,x,i,W,b4,f,h,g,d,b,l,o,A,bS,b0,b1] [5,bV,bP,bj,r,bA,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,B],p [e,j,x,i,W,f,h,g,d,b,l,o,A,ck,b0,b4,b1] [5,bV,bP,bj,r,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,bA,B],p [e,j,x,i,W,b4,f,h,g,d,b,l,o,A,ck,b0,b1] [5,bV,bP,bj,r,bA,bI,bj,bp,r,bN,bO,bT,bJ,bA,bK,B],p [e,j,x,i,W,b4,bM,h,g,d,b,l,bn,bw,cN,cI,b1] [3,3260,3856,cm,3660,z,1194,cm,26864,23204,N,M,D,J,z,9772,I],p [e,i,j,x,f,h,d,g,b,W,o,A,bC,b9,bg,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,y,b6],p [e,i,j,x,f,h,d,g,b,W,o,A,bC,b9,b0,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,y,b6],p [e,i,j,x,f,h,d,g,b,W,bn,o,A,bC,b9,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,y,b6],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,bC,b9,bg,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,b6],p [e,i,j,x,f,h,d,g,b,W,o,A,bS,b9,b0,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,y,b6],p [e,i,j,x,f,h,d,g,b,W,bn,o,A,bS,b9,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,y,b6],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,bS,b9,b0,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,b6],p [e,i,j,x,f,h,d,g,b,W,o,A,ck,b9,b0,b4,b1] [15,t,bk,bl,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,y,b6],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,ck,b9,b0,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,b6],p [e,i,j,x,b4,bM,h,d,g,b,W,bn,bw,cN,b9,cI,b1] [3,cm,3260,6672,z,1194,cm,20388,24048,cv,844,D,J,z,U,9772,I],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,b9,bg,bC,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,bi,b8,y,b6],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,b9,b0,bS,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,bi,b8,y,b6],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,b9,b0,ck,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,bi,b8,y,b6],p [e,i,j,x,b4,bM,h,d,g,b,W,bn,bw,b9,cI,cN,b1] [3,cm,3260,6672,z,1194,cm,20388,24048,cv,844,D,J,U,9772,z,I],p [e,i,j,x,b4,f,h,d,g,b,W,o,A,bC,b9,b0,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,bo,b7,y,bi,b8,b6],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,A,bC,b9,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,b6],p [e,i,j,x,b4,f,h,d,g,b,W,bn,o,A,bS,b9,b1] [15,t,bk,bl,y,bf,t,w,bm,bh,w,b8,bo,b7,y,bi,b6]]
@[reducible] def c18:List FQ.C:=[p [e,i,j,b5,d,V,g,h,bw,b,l,ds,ea,cn,d5,dt,cs] [3,c,B,b2,r,6460,be,c,J,N,M,5545,I,z,1476,D,1050],p [e,i,d6,dg,d,j,h,g,b,l,d1,dh,d7,V,d8,cs] [15,12304,b7,12408,138840,4100,12304,153600,d9,21120,-4110,52192,b6,7380,b8,5250],p [e,i,d6,dg,d,dm,h,g,b,l,j,dh,d7,V,d8,d2] [15,12304,b7,12408,138840,bI,12304,153600,d9,21120,4100,52192,b6,7380,b8,-3880],p [e,i,d6,dg,d,dF,h,g,b,l,j,dh,d7,V,d8,dG] [15,12304,b7,12408,138840,bf,12304,153600,d9,21120,4100,52192,b6,7380,b8,1140],p [e,bz,bw,du,cd,eb,bM,dv,bF,b,l,bZ,bH,g,b0,cD] [3,U,J,M,cC,57216,55874,M,79488,N,M,z,I,61440,D,-17811],p [e,bz,eb,cd,bF,bM,bw,du,dv,b,l,bZ,bH,g,b0,cD] [3,U,57216,cC,79488,55874,J,M,M,N,M,z,I,61440,D,-17811],p [e,bz,du,bF,cd,bM,ec,bw,dv,b,l,bD,cE,g,bg,cL] [3,U,M,79488,cC,55874,57216,J,M,N,M,z,I,61440,D,17811],p [e,bz,bw,ec,cd,bM,bF,du,dv,b,l,bD,cE,g,bg,cL] [3,U,J,57216,cC,55874,79488,M,M,N,M,z,I,61440,D,17811]]
@[reducible] def c19:List FQ.C:=[p [e,j,x,i,W,b4,f,h,g,d,b,l,fs,bB,cN,dK,bg,o] [5,bV,bP,bj,r,bJ,bI,bj,bp,r,bN,bO,2443,B,bJ,2443,bK,bT],p [e,j,x,i,W,ck,f,h,g,d,b,l,o,dK,cG,b4,b0,b1] [5,bV,bP,bj,r,2443,bI,bj,bp,r,bN,bO,bT,bJ,bJ,2443,bK,B],p [e,i,j,x,cj,f,h,d,g,b,ca,o,cH,cG,ce,b0,cr,b1] [15,t,bk,bl,7329,bf,t,w,bm,bh,w,bo,b7,b7,bi,b8,7329,b6],p [e,i,j,x,cj,f,h,d,g,b,ca,o,cH,cG,cr,ce,b0,b1] [15,t,bk,bl,7329,bf,t,w,bm,bh,w,bo,b7,b7,7329,bi,b8,b6],p [e,j,x,i,W,b4,d,h,g,bw,b,l,bZ,dw,cN,dK,d8,cs] [5,bV,bP,bj,r,1508,r,bj,bp,bI,bN,bO,17,B,1508,b6,bK,17554],p [e,bw,j,V,x,cH,i,h,d,g,b,ca,d7,cI,cG,ce,dL,cs] [3,J,3260,1476,6672,z,cm,cm,17436,24048,cv,844,I,6820,z,U,D,4710],p [e,bw,j,x,b4,i,h,d,g,b,W,cI,dw,ft,b9,d8,cN,cs] [3,J,3260,6672,z,cm,cm,17436,24048,cv,844,6820,I,1476,U,D,z,4710],p [e,bw,j,V,x,cH,i,h,d,g,b,ca,cG,dw,cn,ce,dt,cs] [21,5754,50100,102,101264,16635,74148,74148,47032,113776,dR,46828,6303,3444,102,19712,2184,73890],p [e,bw,d6,x,b4,i,h,d,cN,b,W,g,ea,b9,dL,j,cs] [15,bf,51,bl,y,t,t,w,4524,bh,w,bm,b6,bi,b8,bk,52866]]
@[reducible] def c20:List FQ.C:=[p [e,bw,j,V,x,cH,i,h,d,g,b,ca,cG,dM,cn,ce,dL,ed,cs] [21,5754,50100,102,101264,6303,74148,74148,47032,113776,dR,46828,6303,3444,102,19712,2184,10332,73890],p [e,bw,j,V,x,cH,i,h,d,g,b,ca,cG,dM,ed,ce,dt,cn,cs] [21,5754,50100,102,101264,6303,74148,74148,47032,113776,dR,46828,6303,3444,10332,19712,2184,102,73890],p [e,bw,j,V,x,cH,i,h,d,g,b,ca,dM,ds,cG,ce,dt,fu,cs] [3,J,3260,3410,6672,z,cm,cm,10616,24048,cv,844,I,3410,z,U,D,1476,4710],p [e,d6,x,cn,ca,cr,d,h,g,bw,b,l,i,dw,cH,ee,j,cs] [5,17,bP,1508,r,1508,r,bj,bp,bI,bN,bO,bj,B,b6,bK,bV,17622],p [e,bw,cI,V,x,cH,i,h,d,cG,b,ca,g,d7,ce,ee,j,cs] [3,J,6820,1476,6672,z,cm,cm,17436,z,cv,844,24048,I,U,D,3260,4710]]
end _F873_0
private theorem _k0:W.ok 1 _F873_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F873_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F873_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 3 _F873_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 6 _F873_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 7 _F873_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 8 _F873_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 9 _F873_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 13 _F873_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 13 _F873_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 14 _F873_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 15 _F873_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 15 _F873_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 15 _F873_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 15 _F873_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 16 _F873_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 16 _F873_0.c16=true:=by decide +kernel
private theorem _k17:W.ok 16 _F873_0.c17=true:=by decide +kernel
private theorem _k18:W.ok 16 _F873_0.c18=true:=by decide +kernel
private theorem _k19:W.ok 17 _F873_0.c19=true:=by decide +kernel
private theorem _k20:W.ok 18 _F873_0.c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem commonBillShift73 (sel:FifthJet.Trial):JRulesB72 .e sel 128 ⟨7424,7424,-20480,4676,5564,-10240,-2748,0,274,20480,0,772707852288,-3112,0,305,0,164⟩ 0 104:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t7:=h.q.he.2;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w8:=h.limit
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q9,j8,o9,t0⟩|⟨q9,j8⟩|⟨q9,j8⟩|⟨q9,j8⟩|⟨q9,j8⟩
  ·rcases (Narrow73.zero0 jetCost q9 (by decide)) with ⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9,o8⟩
   ·exact W.g13 _k8 0 q9 erz ezr w0 t2 un j8 t0 y9
   ·exact W.g13 _k8 1 q9 erz ezr w0 t2 un j8 t0 o8
  ·rcases h.zeros60 with ⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩
   ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q4,j3⟩|⟨q4,j3,y8⟩
    ·exact W.g13 _k8 2 un w0 erz ezr w1 j8 j3 q6 q9
    ·exact W.g13 _k8 3 un w0 erz ezr w1 j8 y8 q6 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q1,j0⟩|⟨q1,j0,j5⟩
     ·exact W.g14 _k10 0 w8 re t7 w0 j7 t2 ut w1 j8 q4 j0 q9
     ·exact W.g14 _k10 1 w8 re t7 w0 j7 t2 ut w1 j8 q4 j5 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact W.g14 _k10 2 w3 ez vr t9 w0 j7 ut t2 w1 j8 j3 j0 q9
     ·exact W.g14 _k10 3 w3 ez vr t9 w0 j7 ut t2 w1 j8 j3 j5 q9
     ·exact False.elim (W.f3 _k2 4 q9 q1)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 6 q9 q1)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q1,j0⟩|⟨q1,j0,j5⟩
     ·exact W.g13 _k8 4 erz re w0 q4 t2 ut w1 j8 j0 q9
     ·exact W.g13 _k8 5 erz re w0 q4 t2 ut w1 j8 j5 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact W.g13 _k8 6 ez t9 vr w3 w0 erz t2 ut w1 j8 j0 q9
     ·exact W.g13 _k8 7 ez t9 vr w3 w0 erz t2 ut w1 j8 j5 q9
     ·exact False.elim (W.f3 _k2 4 q9 q1)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 6 q9 q1)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q1,j0⟩|⟨q1,j0,j5⟩
     ·exact W.g13 _k8 8 re erz w0 q4 t2 ut w1 j8 j0 q9
     ·exact W.g13 _k8 9 re erz w0 q4 t2 ut w1 j8 j5 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact W.g13 _k8 10 erz w0 un t2 ezr w1 j8 j0 q9
     ·exact W.g13 _k8 11 erz w0 un t2 ezr w1 j8 j5 q9
     ·exact False.elim (W.f3 _k2 4 q9 q1)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 6 q9 q1)
   ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q4,j3⟩|⟨q4,j3,y8⟩
    ·exact W.g13 _k8 12 ezr erz w0 t2 un w1 j8 j3 q9
    ·exact W.g13 _k8 13 ezr erz w0 t2 un w1 j8 y8 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q1,j0⟩|⟨q1,j0,j5⟩
     ·exact W.g13 _k8 14 erz re w0 t2 ut w1 j8 q4 j0 q9
     ·exact W.g13 _k8 15 erz re w0 t2 ut w1 j8 q4 j5 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact W.g13 _k8 16 erz w0 t2 ezr un w1 j8 j0 q9
     ·exact W.g13 _k8 17 erz w0 t2 ezr un w1 j8 j5 q9
     ·exact False.elim (W.f3 _k2 4 q9 q1)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 6 q9 q1)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero1 jetCost q9 (by decide)) with ⟨q1,j0⟩|⟨q1,j0,j5⟩
     ·exact W.g13 _k8 14 erz re w0 t2 ut w1 j8 q4 j0 q9
     ·exact W.g13 _k8 15 erz re w0 t2 ut w1 j8 q4 j5 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact False.elim (W.f3 _k2 0 q1 q9)
     ·exact W.g13 _k8 18 erz t2 vr t9 w0 w3 ut ez w1 j8 j0 q9
     ·exact W.g13 _k8 19 erz t2 vr t9 w0 w3 ut ez w1 j8 j5 q9
     ·exact False.elim (W.f3 _k2 4 q9 q1)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 5 q1 q9)
     ·exact False.elim (W.f3 _k2 6 q9 q1)
  ·rcases h.zeros60 with ⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩
   ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q4,j3⟩
    ·exact W.g13 _k8 20 un w0 erz ezr w1 j8 j3 q6 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g14 _k10 4 w8 re t7 w0 j7 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact W.g14 _k10 5 w3 ut vr t9 w0 j7 ez t2 w1 j8 j3 j0 q9
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 10 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k8 21 erz re w0 q4 t2 ut w1 j8 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact W.g13 _k8 22 ez t9 vr w3 w0 erz t2 ut w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 10 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k8 23 re erz w0 q4 t2 ut w1 j8 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact W.g13 _k8 24 vr ez erz w0 w3 t9 t2 ut w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 10 q1 q9)
   ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q4,j3⟩
    ·exact W.g13 _k8 25 ezr erz w0 t2 un w1 j8 j3 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k8 26 erz re w0 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact W.g13 _k8 27 erz w0 un t2 ezr w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 10 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero2 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k8 26 erz re w0 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 7 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact False.elim (W.f3 _k2 8 q1 q9)
     ·exact W.g13 _k8 28 erz ez vr t9 w0 w3 ut t2 w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 9 q1 q9)
     ·exact False.elim (W.f3 _k2 10 q1 q9)
  ·rcases h.zeros60 with ⟨q6,j7⟩|⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩
   ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q4,j3⟩
    ·exact W.g13 _k8 29 un w0 erz ezr w1 j8 j3 q6 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g14 _k10 6 w8 re t7 w0 j7 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact W.g14 _k10 7 w3 ut vr t9 w0 j7 ez t2 w1 j8 j3 j0 q9
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 14 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k8 30 erz re w0 q4 t2 ut w1 j8 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact W.g13 _k8 31 ez t9 vr w3 w0 erz t2 ut w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 14 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k9 0 re erz w0 q4 t2 ut w1 j8 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact W.g13 _k9 1 vr ez erz w0 w3 t9 t2 ut w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 14 q1 q9)
   ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q4,j3⟩
    ·exact W.g13 _k9 2 ezr erz w0 t2 un w1 j8 j3 q9
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k9 3 erz re w0 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact W.g13 _k9 4 erz ut vr t9 w0 w3 t2 ez w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 14 q1 q9)
   ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
    ·rcases (Narrow73.zero3 jetCost q9 (by decide)) with ⟨q1,j0⟩
     ·exact W.g13 _k9 3 erz re w0 t2 ut w1 j8 q4 j0 q9
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
     rcases jetCost with ⟨q1,j0,j5,y5⟩|⟨q1,j0,j5,y5,o6⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩|⟨q1,j0,j5⟩|⟨q1,j0,j5⟩|⟨q1,j0⟩
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 11 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact False.elim (W.f3 _k2 12 q1 q9)
     ·exact W.g13 _k9 4 erz ut vr t9 w0 w3 t2 ez w1 j8 j0 q9
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 13 q1 q9)
     ·exact False.elim (W.f3 _k2 14 q1 q9)
  ·rcases (Narrow73.zero4 jetCost q9 (by decide)) with ⟨q6,j7,y4⟩|⟨q6,j7,y4⟩|⟨q6,j7⟩
   ·exact W.g13 _k9 5 ez kwz t7 w0 w3 kz t2 ut w1 j8 y4 q9
   ·exact W.g13 _k9 6 ez kwz t7 w0 w3 kz t2 ut w1 j8 y4 q9
   ·exact W.g13 _k9 7 ez kwz t7 w0 w3 kz t2 ut w1 j8 j7 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t6:=h.q.he.1;have t7:=h.q.he.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w5:=h.q.ha;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,eSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q9,j8⟩|⟨q9,j8⟩|⟨q9,j8,o9⟩|⟨q9,j8,o9⟩|⟨q9,j8⟩
  ·rcases hf with q6|q6
   ·exact W.g14 _k10 8 w3 q6 ie h.q.hK m2 w0 m1 t7 t2 ut w1 j8 jetCost hg
   ·exact W.g15 _k11 0 q9 q6 ie m2 w5 w0 m1 t6 w3 t2 ut w1 j8 jetCost hg
  ·rcases hf with q6|q6
   ·exact W.g14 _k10 9 m2 q9 h.q.hv.2 w3 w0 m1 ie q6 t2 ut w1 j8 jetCost hg
   ·rcases splitGap53 h.q.hp (by decide) (70) with q4|q4
    ·rcases step53 r (140) with q1|q1
     ·exact False.elim (W.f8 _k6 0 h.q.hv.1 q9 m2 w5 h.q.hv.2 m1 q6 q1 hg)
     ·exact W.g15 _k11 1 hg q9 q1 h.q.hv.2 m2 w0 m1 av q6 t2 un w1 j8 jetCost q4
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact W.g14 _k10 10 cm q9 ie q4 q1 m1 w3 t2 ut w1 j8 m2 jetCost t6
     ·exact W.g15 _k11 2 w3 q9 j0 w5 q6 ie m1 m2 t6 t2 ut w1 j8 jetCost q1
     ·exact W.g15 _k11 3 j0 t6 m2 w5 q6 q9 m1 ie w3 t2 ut w1 j8 jetCost q1
     ·exact W.g15 _k11 4 q9 t6 m2 w5 j0 q6 m1 ie w3 t2 ut w1 j8 jetCost q1
  ·rcases id hp with q6|⟨q6,j7⟩|q6
   ·exact False.elim (W.f3 _k2 18 q6 q9)
   ·exact W.g14 _k10 11 m2 ie w0 her gr m1 t6 w3 t2 ut j7 o9 jetCost q9
   ·exact W.g14 _k10 12 hw ef ie t7 gr m1 cm w3 t2 ut w1 o9 jetCost q6
  ·exact W.g14 _k10 13 hw ef ie t7 gr m1 ut cm t2 w3 w1 o9 jetCost q9
  ·exact W.g14 _k10 14 hw ef ie t7 gr m1 t2 cm w3 ut w1 j8 jetCost q9
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t6:=h.q.he.1;have t7:=h.q.he.2;have t9:=h.q.hv.2;have w0:=h.q.hc;have w3:=h.q.hi;have w4:=h.q.hr;have w5:=h.q.ha;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w4;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with y0|y0
  ·specialize eqn2 y0
   specialize eqn3 y0
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn y0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g17 _k19 0 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut wax0 wax1 lmu3 q1 j1 hg
       ·exact W.g16 _k15 0 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax1 wax0 q1 y1 j1
       ·exact W.g16 _k15 0 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax1 wax0 q1 y1 j1
       ·exact W.g16 _k15 1 hk t6 m2 w5 w0 m1 ie w3 t2 ut j9 hg wax1 wax0 q1 q3
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g15 _k11 5 hk t9 q1 w0 m1 w3 ie t2 ut wax0 wax1 lmu m2 j1 hg
       ·exact W.g15 _k11 6 hk t9 q1 w0 m1 w3 ie t2 ut hg wax1 wax0 m2 y1 j1
       ·exact W.g15 _k11 6 hk t9 q1 w0 m1 w3 ie t2 ut hg wax1 wax0 m2 y1 j1
       ·exact W.g15 _k11 7 hk t9 q1 w0 m1 w3 ie t2 ut j9 hg wax1 wax0 m2 q3
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k11 5 hk t9 q4 w0 m1 w3 ie t2 ut q3 wax1 lmu2 m2 q2 hg
        ·exact W.g15 _k11 6 hk t9 q4 w0 m1 w3 ie t2 ut hg wax1 q3 m2 q7 q2
        ·exact W.g15 _k11 6 hk t9 q4 w0 m1 w3 ie t2 ut hg wax1 q3 m2 q7 q2
        ·exact W.g15 _k11 7 hk t9 q4 w0 m1 w3 ie t2 ut q5 hg wax1 q3 m2 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 2 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q2 q1 j1
        ·exact W.g16 _k15 3 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q7 q1 j1
        ·exact W.g16 _k15 3 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q7 q1 j1
        ·exact W.g16 _k15 4 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax1 wax0 av q1 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 2 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q2 q1 j1
        ·exact W.g16 _k15 3 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q7 q1 j1
        ·exact W.g16 _k15 3 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 av q7 q1 j1
        ·exact W.g16 _k15 4 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax1 wax0 av q1 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 5 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 q3 wax0 av q2 q1
        ·exact W.g16 _k15 6 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 q3 wax0 av q7 q1
        ·exact W.g16 _k15 6 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 q3 wax0 av q7 q1
        ·exact W.g16 _k15 7 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax1 q3 wax0 av q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k15 8 hk t9 q4 w0 m1 w3 ie t2 ut wax0 wax1 lmu2 q1 m2 j1 hg
       ·exact W.g15 _k11 8 hk t9 w0 m1 w3 ie t2 ut hg wax1 wax0 q1 m2 y1 j1
       ·exact W.g15 _k11 8 hk t9 w0 m1 w3 ie t2 ut hg wax1 wax0 q1 m2 y1 j1
       ·exact W.g15 _k11 9 hk t9 w0 m1 w3 ie t2 ut j9 hg wax1 wax0 q1 m2 q3
    ·rcases nearDiv53 nuq3 with q4|⟨q4,j3⟩
     ·rcases nu2 with q1|q1
      ·rcases nearDiv53 nuq2 with q3|⟨q3,j1⟩
       ·rcases nu with q0|q0
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 10 hk t9 q6 w0 m1 w3 ie t2 ut q8 wax1 m2 j2 lmu3 hg
         ·exact W.g16 _k15 9 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 q0 av j6 j2
         ·exact W.g16 _k15 9 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax1 wax0 q0 av j6 j2
         ·exact W.g16 _k15 10 m2 hk t6 w0 m1 w3 ie t2 w5 j4 hg wax1 wax0 q0 av q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g16 _k15 11 hk t9 q6 w0 m1 w3 ie t2 ut wax0 wax1 lmu3 m2 j2 q0 hg
         ·exact W.g15 _k11 11 hk t9 w0 m1 w3 ie t2 ut hg wax1 wax0 m2 j6 q0 j2
         ·exact W.g15 _k11 11 hk t9 w0 m1 w3 ie t2 ut hg wax1 wax0 m2 j6 q0 j2
         ·exact W.g15 _k11 12 hk t9 w0 m1 w3 ie t2 ut j4 hg wax1 wax0 m2 q0 q8
       ·rcases nu with q0|q0
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 0 q8 j1 hg)
         ·exact False.elim (W.f2 _k1 1 j1 hg q8)
         ·exact False.elim (W.f2 _k1 2 j1 q8 hg)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k11 13 t9 hk ie w0 m1 w3 t2 ut hg wax1 q8 q6 m2 o0 y6
          ·exact W.g16 _k15 12 m2 hk t6 ie w0 m1 w3 wax0 t2 w5 hg wax1 q8 q0 av o3
          ·exact W.g16 _k15 12 m2 hk t6 ie w0 m1 w3 wax0 t2 w5 hg wax1 q8 q0 av o3
          ·exact W.g16 _k15 13 m2 hk t6 ie w0 m1 w3 wax0 t2 w5 o2 hg wax1 q8 q0 av
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 0 q8 j1 hg)
         ·exact False.elim (W.f2 _k1 1 j1 hg q8)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k11 14 t9 hk w0 m1 w3 ie t2 ut hg wax1 q8 wax0 m2 o0 q0
          ·exact W.g15 _k11 15 t9 hk w0 m1 w3 ie t2 ut hg wax1 q8 wax0 m2 o3 q0
          ·exact W.g15 _k11 15 t9 hk w0 m1 w3 ie t2 ut hg wax1 q8 wax0 m2 o3 q0
          ·exact W.g15 _k11 16 t9 hk w0 m1 w3 ie t2 ut o2 hg wax1 q8 wax0 m2 q0
      ·rcases nu with q3|q3
       ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g16 _k15 11 hk t9 q6 w0 m1 w3 ie t2 ut q0 wax1 lmu3 m2 j2 q1 hg
         ·exact W.g15 _k11 11 hk t9 w0 m1 w3 ie t2 ut hg wax1 q0 m2 j6 q1 j2
         ·exact W.g15 _k11 11 hk t9 w0 m1 w3 ie t2 ut hg wax1 q0 m2 j6 q1 j2
         ·exact W.g15 _k11 12 hk t9 w0 m1 w3 ie t2 ut j4 hg wax1 q0 m2 q1 q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 17 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 q8 m2 j2 q2
         ·exact W.g16 _k15 14 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg wax1 wax0 av j6 q2
         ·exact W.g16 _k15 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg q3 wax1 wax0 av j6 q2
         ·exact W.g16 _k15 16 m2 hk t6 q3 w0 m1 w3 ie t2 w5 j4 hg wax1 wax0 av q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 17 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 q8 m2 j2 q2
         ·exact W.g16 _k15 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg q3 wax1 wax0 av j6 q2
         ·exact W.g16 _k15 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg q3 wax1 wax0 av j6 q2
         ·exact W.g16 _k15 16 m2 hk t6 q3 w0 m1 w3 ie t2 w5 j4 hg wax1 wax0 av q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 18 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 q0 q8 m2 j2
         ·exact W.g16 _k15 17 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg wax1 q0 wax0 av j6
         ·exact W.g16 _k15 17 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg wax1 q0 wax0 av j6
         ·exact W.g16 _k15 18 m2 hk t6 q3 w0 m1 w3 ie t2 w5 j4 hg wax1 q0 wax0 av
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 19 m2 hk t9 w3 q6 w0 m1 ie t2 ut wax0 wax1 lmu3 q3 q2 hg
        ·exact W.g15 _k11 19 m2 hk t9 w3 w0 m1 ie t2 ut hg wax1 wax0 q3 q7 q2
        ·exact W.g15 _k11 19 m2 hk t9 w3 w0 m1 ie t2 ut hg wax1 wax0 q3 q7 q2
        ·exact W.g15 _k11 20 m2 hk t9 w3 w0 m1 ie t2 ut q5 hg wax1 wax0 q3 q0
     ·rcases nu2 with q1|q1
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 0 q0 j3 hg)
        ·exact False.elim (W.f2 _k1 1 j3 hg q0)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k15 20 t6 m2 w5 w0 m1 ie w3 t2 ut q5 hg wax1 wax0 q3 hk q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 0 q0 j3 hg)
        ·exact False.elim (W.f2 _k1 1 j3 hg q0)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g15 _k11 21 t9 q3 w0 m1 w3 ie t2 ut q5 hg wax1 wax0 m2 hk q0
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 0 q0 j3 hg)
        ·exact False.elim (W.f2 _k1 1 j3 hg q0)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k15 21 m2 t6 q3 w0 m1 w3 ie t2 w5 q5 hg wax1 wax0 av hk q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 0 q0 j3 hg)
        ·exact False.elim (W.f2 _k1 1 j3 hg q0)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g15 _k11 22 m2 t9 w3 hk w0 m1 ie t2 ut q5 hg wax1 wax0 q3 q0
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k15 22 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut wax3 hg q3 j1 wax1
       ·exact W.g16 _k15 23 hk t6 m2 w5 w0 m1 ie w3 t2 ut wax3 wax0 hg q1 y1 wax1
       ·exact W.g16 _k15 24 hk t6 m2 w5 w0 m1 ie w3 t2 ut wax3 hg wax0 q1 y1 wax1
       ·exact W.g16 _k15 25 hk t6 m2 w5 w0 m1 ie w3 t2 ut j9 wax3 hg wax0 q1 q3
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k15 26 m2 hk t6 q6 w0 m1 w3 ie t2 w5 wax3 hg q3 av j1 wax1
       ·exact W.g15 _k11 23 m2 hk q1 t7 w0 m1 w3 ie t2 ut wax3 wax0 hg y1 wax1
       ·exact W.g15 _k11 24 m2 hk q1 t7 w0 m1 w3 ie t2 ut wax3 hg wax0 y1 wax1
       ·exact W.g15 _k11 25 m2 hk q1 t7 w0 m1 w3 ie t2 ut j9 wax3 hg wax0 q3
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k11 26 hk t9 q4 w0 m1 w3 ie t2 ut wax3 hg q3 m2 q2 wax1
        ·exact W.g15 _k11 27 hk t9 q4 w0 m1 w3 ie t2 ut wax3 hg q3 m2 q7 wax1
        ·exact W.g15 _k11 27 hk t9 q4 w0 m1 w3 ie t2 ut wax3 hg q3 m2 q7 wax1
        ·exact W.g15 _k11 28 hk t9 q4 w0 m1 w3 ie t2 ut q5 wax3 hg q3 m2 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 26 m2 hk t6 q6 w0 m1 w3 ie t2 w5 wax3 hg q0 av q2 wax1
        ·exact W.g15 _k11 23 m2 hk q4 t7 w0 m1 w3 ie t2 ut wax3 q3 hg q7 wax1
        ·exact W.g15 _k11 24 m2 hk q4 t7 w0 m1 w3 ie t2 ut wax3 hg q3 q7 wax1
        ·exact W.g15 _k11 25 m2 hk q4 t7 w0 m1 w3 ie t2 ut q5 wax3 hg q3 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 27 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 q6 hg q0 av q2 wax1
        ·exact W.g16 _k15 28 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 hg wax0 av q7 q1 wax1
        ·exact W.g16 _k15 28 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 hg wax0 av q7 q1 wax1
        ·exact W.g16 _k15 29 m2 hk t6 w0 m1 w3 ie t2 w5 q5 wax3 hg wax0 av q1 q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k15 30 m2 hk t6 q6 w0 m1 w3 ie t2 w5 wax3 hg q3 q0 av q2
        ·exact W.g16 _k15 31 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 hg q3 wax0 av q7 q1
        ·exact W.g16 _k15 31 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 hg q3 wax0 av q7 q1
        ·exact W.g16 _k16 0 m2 hk t6 w0 m1 w3 ie t2 w5 q5 wax3 hg q3 wax0 av q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k16 1 m2 hk t6 q6 w0 m1 w3 ie t2 w5 wax3 hg av j1 q3 wax1
       ·exact W.g15 _k11 29 m2 hk t7 w0 m1 w3 ie t2 ut wax3 wax0 hg q1 y1 wax1
       ·exact W.g15 _k11 30 m2 hk t7 w0 m1 w3 ie t2 ut wax3 hg q1 y1 wax0 wax1
       ·exact W.g15 _k11 31 m2 hk t7 w0 m1 w3 ie t2 ut j9 wax3 hg q1 wax0 q3
    ·rcases nearDiv53 nuq3 with q4|⟨q4,j3⟩
     ·rcases nu2 with q1|q1
      ·rcases nearDiv53 nuq2 with q3|⟨q3,j1⟩
       ·rcases nu with q0|q0
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k12 0 hk t9 q6 w0 m1 w3 ie t2 ut wax3 hg m2 j2 q8 wax1
         ·exact W.g15 _k11 23 m2 hk q6 t7 w0 m1 w3 ie t2 ut wax3 q8 hg j6 wax1
         ·exact W.g16 _k16 2 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 hg wax0 q0 av j6 wax1
         ·exact W.g16 _k16 3 m2 hk t6 w0 m1 w3 ie t2 w5 j4 wax3 hg wax0 q0 av q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 26 hk t9 q6 w0 m1 w3 ie t2 ut wax3 hg q8 m2 j2 wax1
         ·exact W.g15 _k12 1 m2 hk t7 w0 m1 w3 ie t2 ut wax3 wax0 hg j6 q0 wax1
         ·exact W.g15 _k12 2 m2 hk t7 w0 m1 w3 ie t2 ut wax3 hg wax0 j6 q0 wax1
         ·exact W.g15 _k12 3 m2 hk t7 w0 m1 w3 ie t2 ut j4 wax3 hg wax0 q0 q8
       ·rcases nu with q0|q0
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 2 j1 q8 hg)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k12 4 t9 hk w3 w0 m1 ie t2 ut wax3 hg q8 q6 m2 o0 y6
          ·exact W.g15 _k12 5 t9 hk w3 w0 m1 ie t2 ut wax3 hg q8 q6 m2 o3 y6
          ·exact W.g16 _k16 4 m2 hk t6 w3 w0 m1 wax0 ie t2 w5 wax3 hg q8 q0 av o3
          ·exact W.g16 _k16 5 m2 hk t6 w3 w0 m1 wax0 ie t2 w5 o2 wax3 hg q8 q0 av
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k12 6 t9 hk w0 m1 w3 ie t2 ut wax3 hg q8 y6 q6 m2 o0
          ·exact W.g15 _k12 7 t9 hk w0 m1 w3 ie t2 ut wax3 hg q8 wax0 m2 o3 q0
          ·exact W.g15 _k12 7 t9 hk w0 m1 w3 ie t2 ut wax3 hg q8 wax0 m2 o3 q0
          ·exact W.g15 _k12 8 t9 hk w0 m1 w3 ie t2 ut o2 wax3 hg q8 wax0 m2 q0
      ·rcases nu with q3|q3
       ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k12 9 hk t9 w0 m1 w3 ie t2 ut wax3 hg q0 m2 j2 q1 wax1
         ·exact W.g15 _k12 10 hk t9 w0 m1 w3 ie t2 ut wax3 hg q0 m2 j6 q1 wax1
         ·exact W.g15 _k12 10 hk t9 w0 m1 w3 ie t2 ut wax3 hg q0 m2 j6 q1 wax1
         ·exact W.g15 _k12 11 hk t9 w0 m1 w3 ie t2 ut j4 wax3 hg q0 m2 q1 q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 26 hk t9 q6 w0 m1 w3 ie t2 ut wax3 hg q8 m2 j2 wax1
         ·exact W.g15 _k12 1 m2 hk t7 w0 m1 w3 ie t2 ut wax3 q0 hg j6 q1 wax1
         ·exact W.g15 _k12 2 m2 hk t7 w0 m1 w3 ie t2 ut wax3 hg q0 j6 q1 wax1
         ·exact W.g15 _k12 3 m2 hk t7 w0 m1 w3 ie t2 ut j4 wax3 hg q0 q1 q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k11 26 hk t9 q6 w0 m1 w3 ie t2 ut wax3 hg q8 m2 j2 wax1
         ·exact W.g15 _k11 24 m2 hk q6 t7 w0 m1 w3 ie t2 ut wax3 hg q8 j6 wax1
         ·exact W.g16 _k16 6 m2 hk t6 w0 m1 w3 ie t2 w5 wax3 q3 hg wax0 av j6 wax1
         ·exact W.g16 _k16 7 m2 hk t6 q3 w0 m1 w3 ie t2 w5 j4 wax3 hg wax0 av q8
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k12 12 hk t9 q6 w0 m1 w3 ie t2 ut wax3 hg q0 q8 m2 j2
         ·exact W.g15 _k12 13 m2 hk q6 t7 w0 m1 w3 ie t2 ut wax3 hg q0 q8 j6
         ·exact W.g16 _k16 8 m2 hk t6 q3 w0 m1 w3 ie t2 w5 wax3 hg q0 wax0 av j6
         ·exact W.g16 _k16 9 m2 hk t6 q3 w0 m1 w3 ie t2 w5 j4 wax3 hg q0 wax0 av
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k12 14 m2 hk t9 w3 q6 w0 m1 ie t2 ut wax3 hg q0 q2 wax1
        ·exact W.g15 _k12 15 m2 hk t9 w3 w0 m1 ie t2 ut wax3 wax0 hg q3 q7 wax1
        ·exact W.g15 _k12 16 m2 hk t9 w3 w0 m1 ie t2 ut wax3 hg wax0 q3 q7 wax1
        ·exact W.g15 _k12 17 m2 hk t9 w3 w0 m1 ie t2 ut q5 wax3 hg wax0 q3 q0
     ·rcases nu2 with q1|q1
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k16 10 t6 m2 w5 w0 m1 ie w3 t2 ut q5 wax3 hg wax0 q3 hk q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g15 _k12 18 m2 q3 t7 w0 m1 w3 ie t2 ut q5 wax3 hg wax0 hk q0
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k16 11 m2 t6 q3 w0 m1 w3 ie t2 w5 q5 wax3 hg wax0 av hk q0
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g15 _k12 19 m2 t9 w3 hk w0 m1 ie t2 ut q5 wax3 hg wax0 q3 q0
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k16 12 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg q6 wax1 q3 j1 wax3
       ·exact W.g16 _k16 13 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg q6 wax1 q3 y1 wax3
       ·exact W.g17 _k19 1 hk t6 m2 w5 wax0 w0 m1 ie w3 t2 ut hg q6 lmu3 q1 y1 wax3
       ·exact W.g16 _k16 14 hk t6 m2 w5 w0 m1 ie w3 t2 ut j9 hg q3 wax0 q1 wax3
      ·rcases nearDiv53 nuq3 with q3|⟨q3,j1⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k16 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 q0 av q2 wax3
        ·exact W.g16 _k16 16 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 q0 av q7 wax3
        ·exact W.g16 _k16 17 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg q6 lmu3 av q7 wax3
        ·exact W.g16 _k16 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 q5 hg q0 q3 av wax3
       ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 2 j1 q8 hg)
         ·exact W.g16 _k16 19 m2 hk t6 ie w0 m1 w3 q0 t2 w5 j4 hg q8 av q4 wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 1 j1 hg q8)
         ·exact False.elim (W.f2 _k1 2 j1 q8 hg)
         ·exact W.g16 _k16 20 m2 hk t6 w3 w0 m1 q0 ie t2 w5 j4 hg q8 av q4 wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·exact W.g16 _k16 21 m2 hk t6 av w0 m1 w3 ie t2 w5 j4 hg q8 q0 q4 wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 6 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·exact W.g15 _k12 20 m2 wax0 hk t7 w0 m1 w3 ie t2 ut j4 hg q0 q1 wax3
     ·rcases nu with q1|q1
      ·rcases eqn3 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·exact W.g16 _k16 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 q3 av j1 wax3
       ·exact W.g16 _k16 16 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 q3 av y1 wax3
       ·exact W.g17 _k19 2 m2 hk t6 wax0 w0 m1 w3 ie t2 w5 hg q6 lmu3 av y1 q1 wax3
       ·exact W.g16 _k16 22 m2 hk t6 w0 m1 w3 ie t2 w5 j9 hg q3 wax0 av q1 wax3
      ·rcases nearDiv53 nuq3 with q3|⟨q3,j1⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k16 23 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 av q2 q0 wax3
        ·exact W.g16 _k16 24 m2 hk t6 w0 m1 w3 ie t2 w5 hg q6 wax1 av q7 q0 wax3
        ·exact W.g16 _k16 25 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg q6 av q7 lmu3 wax3
        ·exact W.g16 _k16 26 m2 hk t6 q6 w0 m1 w3 ie t2 w5 q5 hg q0 av q3 wax3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j1 hg q0)
        ·exact False.elim (W.f2 _k1 5 j1 q0 hg)
        ·exact False.elim (W.f2 _k1 3 j1 hg q0)
        ·exact W.g15 _k12 20 m2 wax0 hk t7 w0 m1 w3 ie t2 ut q5 hg q0 q1 wax3
    ·rcases nearDiv53 nuq3 with q4|⟨q4,j3⟩
     ·rcases nu2 with q1|q1
      ·rcases nearDiv53 nuq2 with q3|⟨q3,j1⟩
       ·rcases nu with q0|q0
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k12 21 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 m2 j2 q8 wax3
         ·exact W.g15 _k12 22 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax1 q8 j6 wax3
         ·exact W.g17 _k19 3 m2 hk t6 wax0 w0 m1 w3 ie t2 w5 hg q1 lmu2 q0 av j6 wax3
         ·exact W.g16 _k16 27 m2 hk t6 w0 m1 w3 ie t2 w5 j4 hg q8 wax0 q0 av wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact W.g15 _k12 23 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 q8 m2 j2 wax3
         ·exact W.g15 _k12 22 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax1 q8 j6 wax3
         ·exact W.g16 _k16 17 m2 hk t6 q3 w0 m1 w3 ie t2 w5 hg q1 lmu2 av j6 wax3
         ·exact W.g16 _k16 18 m2 hk t6 q1 w0 m1 w3 ie t2 w5 j4 hg q8 q3 av wax3
       ·rcases nu with q0|q0
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k12 24 t9 hk m2 w0 m1 w3 ie t2 ut hg q8 q6 o0 y6 wax3
          ·exact W.g15 _k12 25 t9 hk m2 w0 m1 w3 ie t2 ut hg q8 q6 o3 y6 wax3
          ·exact W.g16 _k16 28 m2 hk t6 av w0 m1 w3 ie t2 w5 hg q8 q0 wax0 o3 wax3
          ·exact W.g16 _k16 29 m2 hk t6 av w0 m1 w3 ie t2 w5 o2 hg q8 q0 wax0 wax3
        ·rcases eqn2 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j1 hg q8)
         ·exact False.elim (W.f2 _k1 5 j1 q8 hg)
         ·exact False.elim (W.f2 _k1 3 j1 hg q8)
         ·rcases eqn3 with ⟨y6,o0⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2,o3⟩|⟨y6,o0,o2⟩
          ·exact W.g15 _k12 26 t9 hk w0 m1 w3 ie t2 ut hg q8 y6 q6 m2 o0 wax3
          ·exact W.g15 _k12 27 t9 hk w0 m1 w3 ie t2 ut hg q8 y6 q6 m2 o3 wax3
          ·exact W.g15 _k12 28 m2 wax0 hk t7 w0 m1 w3 ie t2 ut hg q8 o3 q0 wax3
          ·exact W.g15 _k12 20 m2 wax0 hk t7 w0 m1 w3 ie t2 ut o2 hg q8 q0 wax3
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k12 23 hk t9 q6 w0 m1 w3 ie t2 ut hg wax1 q0 m2 q2 wax3
        ·exact W.g15 _k12 22 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax1 q0 q7 wax3
        ·exact W.g16 _k16 30 m2 hk t6 wax0 w0 m1 w3 ie t2 w5 hg q3 lmu av q7 wax3
        ·exact W.g16 _k16 31 m2 hk t6 q3 w0 m1 w3 ie t2 w5 q5 hg q0 wax0 av wax3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k12 29 m2 hk t9 w3 w0 m1 ie t2 ut hg q6 wax1 q0 q2 wax3
        ·exact W.g15 _k12 30 m2 hk t9 w3 w0 m1 ie t2 ut hg q6 wax1 q0 q7 wax3
        ·exact W.g16 _k17 0 m2 hk t9 w3 wax0 w0 m1 ie t2 ut hg q6 lmu3 q3 q7 wax3
        ·exact W.g15 _k12 31 m2 hk t9 w3 w0 m1 ie t2 ut q5 hg q0 wax0 q3 wax3
     ·rcases nu2 with q1|q1
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k17 1 t6 m2 w5 w0 m1 ie w3 t2 ut q5 hg q0 wax0 q3 hk wax3
       ·rcases eqn2 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j3 hg q8)
         ·exact False.elim (W.f2 _k1 5 j3 q8 hg)
         ·exact False.elim (W.f2 _k1 2 j3 q8 hg)
         ·exact W.g16 _k17 2 m2 t6 q1 w0 m1 w3 ie t2 w5 j4 hg q8 q0 av hk wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j3 hg q8)
         ·exact False.elim (W.f2 _k1 5 j3 q8 hg)
         ·exact False.elim (W.f2 _k1 2 j3 q8 hg)
         ·exact W.g16 _k17 3 m2 t6 q1 w0 m1 w3 ie t2 w5 j4 hg q8 q0 av hk wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 4 j3 hg q8)
         ·exact False.elim (W.f2 _k1 5 j3 q8 hg)
         ·exact False.elim (W.f2 _k1 2 j3 q8 hg)
         ·exact W.g16 _k17 4 m2 t6 q1 w0 m1 w3 ie t2 w5 j4 hg q8 q0 av hk wax3
        ·rcases eqn3 with ⟨q8,j2⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4,j6⟩|⟨q8,j2,j4⟩
         ·exact False.elim (W.f2 _k1 6 j3 q8 hg)
         ·exact False.elim (W.f2 _k1 5 j3 q8 hg)
         ·exact False.elim (W.f2 _k1 7 q8 j3 hg)
         ·exact W.g15 _k13 0 m2 q3 t7 w0 m1 w3 ie t2 ut j4 hg q0 wax0 hk wax3
      ·rcases nu with q3|q3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 5 j3 q0 hg)
        ·exact False.elim (W.f2 _k1 2 j3 q0 hg)
        ·exact W.g16 _k17 4 m2 t6 q3 w0 m1 w3 ie t2 w5 q5 hg q0 wax0 av hk wax3
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact False.elim (W.f2 _k1 4 j3 hg q0)
        ·exact False.elim (W.f2 _k1 1 j3 hg q0)
        ·exact False.elim (W.f2 _k1 3 j3 hg q0)
        ·exact W.g15 _k13 1 m2 t9 w3 hk w0 m1 ie t2 ut q5 hg q0 wax0 q3 wax3
   ·rcases nu3 with q6|q6
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 5 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q2 q4 wax2
        ·exact W.g16 _k17 6 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g16 _k17 6 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g16 _k17 7 hk t6 m2 w5 w0 m1 ie w3 t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 8 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q2 wax2
        ·exact W.g16 _k17 9 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g16 _k17 9 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g16 _k17 10 hk t6 m2 w5 w0 m1 ie w3 t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 8 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q2 wax2
        ·exact W.g16 _k17 11 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 12 hk t6 m2 w5 w0 m1 ie w3 t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g16 _k16 14 hk t6 m2 w5 w0 m1 ie w3 t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 8 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q2 wax2
        ·exact W.g16 _k17 11 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 13 hk t6 m2 w5 q6 w0 m1 ie w3 t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 14 hk t6 m2 w5 q6 y0 m1 ie w3 t2 ut q5 cm lmu3 w4 wax2
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 15 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q2 q4 wax2
        ·exact W.g16 _k17 16 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 q4 wax2
        ·exact W.g16 _k17 16 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 q4 wax2
        ·exact W.g16 _k17 17 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g16 _k17 19 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 q4 wax2
        ·exact W.g16 _k17 19 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 q4 wax2
        ·exact W.g16 _k17 20 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 22 m2 hk t6 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 q4 wax2
        ·exact W.g16 _k16 22 m2 hk t6 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 23 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 24 m2 hk t6 q6 y0 m1 w3 ie t2 w5 q5 cm lmu3 av w4 wax2
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q2 wax2
        ·exact W.g15 _k13 3 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 wax2
        ·exact W.g15 _k13 3 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 wax2
        ·exact W.g15 _k13 4 hk t9 q4 w0 m1 w3 ie t2 ut q5 hg wax0 q3 m2 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g15 _k13 5 m2 hk q4 t7 w0 m1 w3 ie t2 ut hg wax0 q3 q7 wax2
        ·exact W.g15 _k13 5 m2 hk q4 t7 w0 m1 w3 ie t2 ut hg wax0 q3 q7 wax2
        ·exact W.g15 _k13 6 m2 hk q4 t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 23 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g15 _k13 7 m2 hk q4 t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 18 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q2 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 23 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 q0 av q7 wax2
        ·exact W.g16 _k17 24 m2 hk t6 q6 y0 m1 w3 ie t2 w5 q5 cm lmu3 av w4 wax2
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q2 wax2
        ·exact W.g15 _k13 3 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 wax2
        ·exact W.g15 _k13 3 hk t9 q4 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 wax2
        ·exact W.g15 _k13 4 hk t9 q4 w0 m1 w3 ie t2 ut q5 hg wax0 q3 m2 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 25 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q2 q0 wax2
        ·exact W.g15 _k13 8 m2 hk q4 t7 w0 m1 w3 ie t2 ut hg wax0 q7 q3 wax2
        ·exact W.g15 _k13 8 m2 hk q4 t7 w0 m1 w3 ie t2 ut hg wax0 q7 q3 wax2
        ·exact W.g15 _k13 6 m2 hk q4 t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 25 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q2 q0 wax2
        ·exact W.g16 _k17 26 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q7 q0 wax2
        ·exact W.g16 _k17 27 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q7 q0 wax2
        ·exact W.g15 _k13 7 m2 hk q4 t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g16 _k17 25 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q2 q0 wax2
        ·exact W.g16 _k17 26 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q7 q0 wax2
        ·exact W.g16 _k17 27 m2 hk t6 q6 w0 m1 w3 ie t2 w5 hg wax0 av q7 q0 wax2
        ·exact W.g16 _k17 28 m2 hk t6 q6 y0 m1 w3 ie t2 w5 q5 cm av w4 lmu3 wax2
    ·rcases nu2 with q4|q4
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 9 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 m2 q2 q0 wax2
        ·exact W.g16 _k17 29 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 29 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 30 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 9 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 m2 q2 q0 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 31 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 9 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 m2 q2 q0 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 23 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k16 31 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 9 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 m2 q2 q0 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 10 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 24 m2 hk t6 q4 y0 m1 w3 ie t2 w5 q5 cm lmu2 av w4 wax2
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g16 _k17 29 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 29 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 30 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 21 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k17 31 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 23 m2 hk t6 q4 w0 m1 w3 ie t2 w5 hg wax0 q3 av q7 wax2
        ·exact W.g16 _k16 31 m2 hk t6 q4 w0 m1 w3 ie t2 w5 q5 hg wax0 q3 av wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 10 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 24 m2 hk t6 q4 y0 m1 w3 ie t2 w5 q5 cm lmu2 av w4 wax2
     ·rcases nu with q1|q1
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 11 hk t9 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q2 q4 wax2
        ·exact W.g15 _k13 12 hk t9 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 q4 wax2
        ·exact W.g15 _k13 12 hk t9 w0 m1 w3 ie t2 ut hg wax0 q3 m2 q7 q4 wax2
        ·exact W.g15 _k13 13 hk t9 w0 m1 w3 ie t2 ut q5 hg wax0 q3 m2 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 14 m2 hk t7 w0 m1 w3 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 14 m2 hk t7 w0 m1 w3 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 15 m2 hk t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 16 m2 hk t7 w0 m1 w3 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 17 m2 hk t7 w0 m1 w3 ie t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 2 hk t9 q6 w0 m1 w3 ie t2 ut hg wax0 q0 m2 q2 wax2
        ·exact W.g15 _k13 5 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 10 m2 hk q6 t7 w0 m1 w3 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g16 _k17 24 m2 hk t6 q1 y0 m1 w3 ie t2 w5 q5 cm lmu av w4 wax2
      ·rcases eqn2 with ⟨q3,j1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9,y1⟩|⟨q3,j1,j9⟩
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 18 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q2 q4 wax2
        ·exact W.g15 _k13 19 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 19 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 20 m2 hk t9 w3 w0 m1 ie t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 21 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q2 wax2
        ·exact W.g15 _k13 22 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 22 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k13 23 m2 hk t9 w3 w0 m1 ie t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 21 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q2 wax2
        ·exact W.g15 _k13 24 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 25 m2 hk t9 w3 w0 m1 ie t2 ut hg wax0 q3 q7 q4 wax2
        ·exact W.g15 _k12 31 m2 hk t9 w3 w0 m1 ie t2 ut q5 hg wax0 q3 q4 wax2
       ·rcases eqn3 with ⟨q0,q2⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5,q7⟩|⟨q0,q2,q5⟩
        ·exact W.g15 _k13 21 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q2 wax2
        ·exact W.g15 _k13 24 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g15 _k13 26 m2 hk t9 w3 q6 w0 m1 ie t2 ut hg wax0 q0 q7 wax2
        ·exact W.g14 _k10 15 m2 hk h.q.hs w3 y0 m1 ie t2 ut q5 cm wax0 rv wax2
  ·have y2:=rest2 (by omega)
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q6|q6
   ·rcases nu2 with q4|q4
    ·rcases nu with q1|q1
     ·exact W.g17 _k19 4 hk t6 m2 w5 q6 w3 m1 ie cm t2 ut hL y lmu3 q1 y3 y0
     ·exact W.g17 _k19 5 cm hk q1 t6 q6 m2 m1 w3 ie t2 w5 y w4 lmu3 av y3 y0
    ·rcases nu with q1|q1
     ·exact W.g18 _k20 0 cm hk q4 t6 q6 m2 m1 w3 ie t2 w5 lmu3 y lmu2 av y3 q1 y0
     ·exact W.g17 _k19 6 cm hk t6 q6 m2 m1 w3 ie t2 w5 w4 y q1 av y3 lmu3 y0
   ·rcases nearDiv53 nuq3 with q4|⟨q4,j3⟩
    ·rcases nu2 with q1|q1
     ·rcases nu with q3|q3
      ·exact W.g18 _k20 1 cm hk q6 t6 q1 m2 m1 w3 ie t2 w5 lmu2 y q3 av y3 lmu3 y0
      ·exact W.g18 _k20 2 cm hk q6 t6 q1 m2 m1 w3 ie t2 w5 y q4 lmu2 av y3 q3 y0
     ·rcases nu with q3|q3
      ·exact W.g17 _k19 7 cm hk q6 t6 q3 m2 m1 w3 ie t2 w5 lmu y lmu3 av y3 y0
      ·exact W.g16 _k18 0 m2 hk t9 w3 q6 ie m1 cm t2 ut q4 y lmu3 q3 y3 y0
    ·rcases nu2 with q1|q1
     ·rcases nu with q3|q3
      ·exact W.g18 _k20 3 q4 t6 lmu2 w5 q1 w3 m1 ie cm t2 ut m2 y q3 y3 hk y0
      ·exact W.g18 _k20 4 cm w4 q3 t6 q1 m2 m1 w3 lmu2 t2 w5 ie y av y3 hk y0
     ·rcases nu with q3|q3
      ·exact W.g17 _k19 8 cm q4 t6 q3 m2 m1 w3 lmu t2 w5 ie y av y3 hk y0
      ·rcases h.bucket hg with q0|⟨q0,q2⟩|⟨q0,q2⟩|⟨q0,q2⟩
       ·exact False.elim (W.f1 _k0 0 q0 y0)
       ·exact W.g16 _k18 1 m2 q4 h.q.hs w3 hk m1 ie t2 ut q2 rv y q3 y3 y0
       ·exact W.g16 _k18 2 m2 q4 h.q.hs w3 q2 m1 ie t2 ut hk rv y q3 y3 q0
       ·exact W.g16 _k18 3 m2 q4 h.q.hs w3 q2 m1 ie t2 ut hk rv y q3 y3 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.pay.pole.1;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w5:=h.q.ha;have m1:=h.b0;have m2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o7⟩|⟨y0,o7⟩|⟨y0,o7⟩
  ·have extraJ:=mainJ y0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY y0
   simp only[Main] at extra
   specialize one y0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (W.f8 _k6 1 hw high.eq m1 t9 t8 m2 w5 wax0 hg)
   ·exact False.elim (W.f8 _k6 2 t8 w5 t9 wax0 m1 hw m2 high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨q6,j7,y4⟩
    ·exact W.g15 _k13 27 hw av un t2 ie m2 w0 m1 t8 hg high.eq wax1 wax2 y4 wax0
   ·rcases splitGap53 h.q.hp (by decide) (57) with q6|q6
    ·rcases step53 k (69) with q4|q4
     ·exact False.elim (W.f8 _k6 3 q4 high.eq t9 t8 w5 m2 m1 hg wax0)
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q1,j0⟩
      ·exact W.g15 _k13 28 high.eq la av t7 w0 m1 q4 hg q6 t2 un w1 wax1 j0 wax0
    ·rcases h.highCash64 high with ⟨q4,j3⟩|q4|⟨q4,j3,y8,o1⟩|⟨q4,j3,y8,o1⟩
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q1,j0⟩
      ·exact W.g15 _k13 29 t6 q6 high.eq m1 av q4 y0 w3 cm w1 wax1 ie j0 m2 wax0
     ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q1,j0⟩
      ·exact W.g15 _k13 30 q6 high.eq w3 t6 y0 wax0 ie t2 ut w1 wax1 q4 j0 cm
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·exact False.elim (W.f2 _k1 8 ay j3 q1)
      ·rcases step53 r (116) with q3|q3
       ·exact False.elim (W.f9 _k7 0 wax0 j3 t8 ie m1 high.eq hg m2 q6 q3)
       ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨q0,q2⟩
        ·exact W.g15 _k13 31 t2 ie q3 m2 wax0 y0 m1 high.eq cm ut w1 wax1 w3 q2 j3
     ·exact False.elim (W.f9 _k7 1 t9 high.eq m2 t7 hw m1 y8 hg t8 wax0)
   ·rcases step53 r (102) with q6|q6
    ·rcases splitGap53 h.q.hp (by decide) (50) with q4|q4
     ·exact False.elim (W.f9 _k7 2 m1 high.eq t9 t8 w5 m2 q4 hg t7 wax0)
     ·exact False.elim (W.f9 _k7 3 q6 q4 high.eq m1 w5 t8 m2 hg ie wax0)
    ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
     ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q3,j1,j9,y1⟩
       ·exact W.g14 _k10 16 t2 m2 cm y0 m1 q4 q1 q6 ut wax1 wax3 y1 wax0
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q3,j1,j9,y1⟩
       ·exact W.g14 _k10 17 cm q1 t2 y0 m1 q4 t6 ut wax1 wax3 m2 y1 wax0
     ·rcases splitGap53 h.q.hp (by decide) (51) with q1|q1
      ·exact False.elim (W.f6 _k4 0 t7 j3 q1 o1 hg high.eq wax0)
      ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨q3,j1,j9,y1⟩
       ·exact W.g15 _k14 0 high.eq q1 t2 w3 y0 q4 ie cm ut wax1 wax3 j3 y1 wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨q6,j7,y4⟩
    ·rcases step53 r (89) with q4|q4
     ·exact W.g15 _k14 1 t8 m2 q4 w5 high.eq w0 m1 hg ie t2 ut w1 wax2 y4 wax0
     ·rcases h.vCases with q1|⟨q1,j0,j5,y5,o6,t1⟩
      ·rcases step53 k (83) with q3|q3
       ·rcases step53 e (0) with q0|q0
        ·exact False.elim (W.f7 _k5 0 q0 m1 ie q4 t8 q3 m2 wax0)
        ·exact W.g14 _k10 18 q0 q1 y0 m1 cm q4 m2 t2 ut w1 wax2 wax0 y4
       ·exact W.g14 _k10 19 t6 w3 q4 q3 y0 q1 cm t2 ut w1 wax2 y4 wax0
      ·exact W.g15 _k14 2 ie high.eq w3 m2 j0 w0 q1 m1 hg t2 ut w1 wax2 y4 wax0
   ·rcases h.mains60 high with ⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9,o8⟩|⟨q6,j7,y4,y9,o8⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q4,j3,y8,_⟩
     ·exact W.g15 _k14 3 w3 high.w2 lm y0 ie cm high.eq uv wax1 wax2 av y8 q6 wax0
    ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q1,j0,j5,_⟩
      ·exact W.g15 _k14 4 av t9 j7 lm w0 hg t7 t2 un wax1 wax2 q4 j5 wax0
     ·rcases h.vCases with q1|⟨q1,j0,j5,y5,o6,t1⟩
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q3,j1,j9,_⟩
       ·exact W.g15 _k14 5 high.eq q1 t6 w3 y0 j7 cm t2 ut wax1 wax2 q4 j9 wax0
      ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q3,j1,j9,_⟩
       ·exact W.g15 _k14 6 high.eq high.w2 q1 w3 y0 ie cm t2 ut wax1 wax2 j0 j9 wax0
    ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
     ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q1,j0,j5,_⟩
      ·exact W.g15 _k14 7 cm w5 lm y0 w3 j7 q4 t2 ut wax1 wax2 high.eq j5 wax0
     ·exact False.elim (W.f6 _k4 1 w3 y4 high.w2 t7 q4 j3)
    ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·exact False.elim (W.f8 _k6 4 t8 high.eq lm j7 q1 ay ie)
      ·rcases step53 k (106) with q3|q3
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q0,q2,q5,_⟩
        ·exact W.g16 _k18 4 t7 cm ya lm q3 y0 q1 high.eq t2 ut wax1 wax2 ie q5 wax0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q0,q2,q5,_⟩
        ·exact W.g15 _k14 8 t6 hg j7 q4 w3 w0 high.eq q3 t2 ut wax1 wax2 wax0 q5
     ·exact False.elim (W.f6 _k4 2 q4 high.w2 j7 ie j3)
    ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
      ·exact False.elim (W.f8 _k6 5 t8 j7 ay high.eq lm ie q1)
      ·rcases step53 k (106) with q3|q3
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q0,q2,q5,_⟩
        ·exact W.g16 _k18 5 t7 q3 lm high.eq y0 cm ya q1 t2 ut wax1 wax2 ie q5 wax0
       ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨q0,q2,q5,_⟩
        ·exact W.g15 _k14 9 q3 high.eq ie j7 wax0 w0 q4 t2 ut wax1 wax2 w3 q5 hg
     ·exact False.elim (W.f6 _k4 3 j7 q4 high.w2 ie j3)
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9,o8⟩|⟨q6,j7,y4,y9,o8⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 10 w3 high.w2 ie y0 lm cm high.eq uv w1 y7 av j3 q6 wax0
     ·rcases splitGap53 h.q.hp (by decide) (42) with q4|q4
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q1,j0⟩
       ·exact W.g15 _k14 11 lm t9 j7 av w0 hg t7 t2 un w1 y7 q4 j0 wax0
      ·rcases h.vCases with q1|⟨q1,j0,j5,y5,o6,t1⟩
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q3,j1⟩
        ·exact W.g15 _k14 12 j7 q1 cm t6 y0 w3 high.eq t2 ut w1 y7 q4 j1 wax0
       ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q3,j1⟩
        ·exact W.g15 _k14 13 ie high.w2 cm q1 y0 w3 high.eq t2 ut w1 y7 j0 j1 wax0
     ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
      ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q1,j0⟩
       ·exact W.g15 _k14 14 cm w5 lm y0 w3 j7 q4 t2 ut w1 y7 high.eq j0 wax0
      ·exact False.elim (W.f6 _k4 1 w3 y4 high.w2 t7 q4 j3)
     ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·exact False.elim (W.f8 _k6 6 t8 high.eq lm ie j7 ay q1)
       ·rcases step53 k (138) with q3|q3
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q0,q2⟩
         ·exact W.g16 _k18 6 t7 ya high.eq lm y0 q3 cm q1 t2 ut w1 y7 ie q2 wax0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q0,q2⟩
         ·exact W.g15 _k14 15 t6 hg j7 w3 w0 high.eq q3 t2 ut w1 y7 q4 q2 eq7
      ·exact False.elim (W.f6 _k4 4 q4 j7 high.w2 ie j3)
     ·rcases h.vCases with q4|⟨q4,j3,y8,o1,o4,o5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
       ·exact False.elim (W.f8 _k6 5 t8 j7 ay high.eq lm ie q1)
       ·rcases step53 k (138) with q3|q3
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q0,q2⟩
         ·exact W.g16 _k18 7 t7 cm q3 lm y0 high.eq ya q1 t2 ut w1 y7 ie q2 wax0
        ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q0,q2⟩
         ·exact W.g15 _k14 16 high.eq ie j7 q3 w0 eq7 q4 t2 ut w1 y7 w3 q2 hg
      ·exact False.elim (W.f6 _k4 4 q4 j7 high.w2 ie j3)
    ·rcases h.mains60 high with ⟨q6,j7⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9⟩|⟨q6,j7,y4,y9,o8⟩|⟨q6,j7,y4,y9,o8⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 17 w3 high.w2 ie y0 cm high.eq lm uv w1 wax1 av j3 q6 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 18 high.eq ie j7 t6 y0 cm w3 high.w2 t2 ut w1 wax1 j3 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 19 ie cm j7 w3 y0 high.w2 lm t2 ut w1 wax1 high.eq j3 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 20 lm y4 high.eq j7 y0 w3 cm t2 ut w1 wax1 ie j3 ge8
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨q4,j3⟩
      ·exact W.g15 _k14 21 w3 cm j7 y4 y0 high.eq lm t2 ut w1 wax1 ie j3 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb2 y0 with q6|⟨q6,j7⟩|q6
   ·exact W.g15 _k14 22 w3 high.eq t6 o7 w5 q6 m1 ie m2 t2 ut w1 y y3 y0
   ·exact W.g15 _k14 23 m2 av o7 high.eq t6 m1 y0 ie t2 un j7 y y3 q6
   ·exact W.g15 _k14 24 q6 w3 lm o7 ie high.eq t6 y0 high.w2 t2 ut w1 y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   rcases hb3 y0 with q6|⟨q6,j7,y4⟩|q6
   ·exact W.g15 _k14 25 w3 o7 t6 q6 w5 high.eq m1 ie m2 t2 ut w1 y y3 y0
   ·exact W.g15 _k14 26 o7 w3 av t6 high.eq high.w2 m1 ie w5 t2 m2 j7 y y3 y0
   ·exact W.g15 _k14 27 q6 y0 w3 lm high.eq ie t6 cm high.w2 t2 ut w1 y y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   exact W.g15 _k14 28 w3 high.eq t6 w5 o7 lm m1 ie m2 t2 ut w1 y y3 y0

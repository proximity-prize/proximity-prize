import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsLedger65_s4_big_01
namespace ProximityPrize.SubmissionBinaryLower
namespace _F588_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def eO:=m 4 (a (s v3 v4) v7)
def eP:=a (a (a (a (a (a (a (a (m 100004 (s v0 v1)) (m 100004 v1)) (m (-93868) v2)) (m 31649 v3)) (m 45938 (s v4 v5))) (m (-77576) v6)) (m (-20232) (s v7 v5))) (m 4 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 994 v11)
def eQ:=m 2 (k 16)
def eR:=a (s (m 4 v2) (m 3 v0)) v1
def eS:=m 3 (k 16)
def eT:=s v3 v4
def eU:=m 2 v17
def eV:=m 4 (a (s v2 v3) v5)
def eW:=m 5 (k 16)
def eX:=m (-2) (k 16)
def eY:=m 4 v17
def eZ:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def bE:=T (a (a (a (a (a (a eP (m 90425 v10)) (m 4 v12)) (m 3129 v13)) (m 4 v14)) (m 999 v15)) (m 259 v16)) z0
def l:=L z0 v11
def f:=L z0 v0
def r:=L z0 v2
def h:=L z0 v1
def j:=L eR (s (m 2 v3) v7)
def b:=L z0 v12
def i:=L z0 v5
def g:=L (m 2 v5) v10
def c:=L z0 (s v8 v9)
def d6:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cm:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def db:=E (a eT v7) z0
def W:=L z0 v13
def bq:=L z0 v14
def dh:=L z0 v15
def dZ:=L z0 v16
def cU:=L (k 16) v12
def bi:=L (m 0 (k 16)) v16
def q:=L (n (k 16)) v13
def o:=L eX v14
def cy:=L z0 v4
def bs:=L v6 v4
def bS:=E eO (k 16)
def bT:=L (m (-4) (k 16)) v15
def cn:=L (m (-3) (k 16)) v16
def dC:=E eO eQ
def co:=L (m (-8) (k 16)) v15
def A:=L (m (-6) (k 16)) v16
def dD:=L eS eO
def bI:=L (m (-12) (k 16)) v15
def ez:=L (a (a v4 v0) v1) z1
def eA:=L z0 (a (a v2 v5) v0)
def eB:=L eV (n (k 16))
def eC:=L eT (m 2 z1)
def e:=L v6 z1
def cz:=L v8 (a z1 (s v8 v9))
def cX:=L (a (a v6 v0) v2) z1
def eD:=L (s (m 2 v7) (m 2 v0)) v8
def cY:=L (m 3 eO) v15
def eE:=E eO (n (k 16))
def bU:=L (n (k 16)) v14
def b2:=L eX v16
def eF:=L (m 2 (a z1 z1)) (s v4 v6)
def dE:=L z0 (a (a v3 v7) v0)
def eG:=L eO (n (k 16))
def eH:=L eO eX
def cZ:=L (a (m (-6) (k 16)) (m 1 eO)) v16
def d:=T (a (a (a (a (a (a (a (a eP (m 4 v6)) (m 90425 v10)) (m (-23071) v17)) (m 4 v12)) (m 3129 v13)) (m 4 v14)) (m 999 v15)) (m 259 v16)) z0
def eI:=L (n v0) v3
def b9:=L (a v2 v5) z1
def bj:=L (s v17 (k 16)) v11
def B:=L (k 16) v17
def cH:=L (a (m (-12) (k 16)) (m 3 eO)) v15
def cI:=L (s eU v0) v4
def D:=L z0 v8
def dF:=L eO z0
def cJ:=L (a eU v8) (a v7 v4)
def eJ:=L z0 eO
def eK:=L eQ v0
def eL:=E v0 (k 16)
def cp:=L v17 v4
def bV:=L eQ v17
def bm:=E v11 v17
def bW:=E v17 eS
def bX:=L eU (m 3 v11)
def cK:=L (m 4 (k 16)) v17
def cL:=L (m 4 (k 16)) v11
def cM:=L (a (k 16) v6) v4
def eM:=L eQ eO
def dG:=L (s (m 3 eO) (m 15 (k 16))) v15
def d0:=L v7 v4
def eN:=L eW eO
def cA:=L (m 7 (k 16)) eO
def bn:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def d1:=L (m (-5) (k 16)) v15
def cf:=L (m 4 (s (s (a v8 eU) v7) v4)) v18
def d2:=L v18 (k 16)
def cN:=L (m (-4) (k 16)) v16
def cq:=L eQ v13
def d3:=L (k 16) v14
def bk:=E v3 (s v4 v7)
def cr:=L (m 4 (k 16)) v13
def cs:=L eS v14
def cg:=L (m 6 (k 16)) v16
def bo:=L (s eY (m 2 (a v4 v0))) v18
def d4:=L eQ v15
def d5:=L v18 eQ
def bC:=L (m 9 (k 16)) v15
def cP:=L v18 eS
def cl:=L (a v2 (m 3 v5)) v8
def cc:=L (s v18 (k 16)) v13
def cd:=L (s eY (m 2 (a v4 v0))) v19
def bP:=L (s v18 eQ) v14
def dH:=L (s v19 (k 16)) v13
def d7:=L (m 4 (s (s (a v8 eU) v7) v4)) v19
def N:=E v17 (k 16)
def b0:=L v2 z0
def cD:=L v18 (s eY (k 16))
def dI:=L v7 z0
def d8:=L eR (s (m 2 v3) v4)
def dJ:=L (a z0 z1) v4
def d9:=L v0 z0
def dK:=L v3 z0
def dL:=L (a z0 z1) v7
def dM:=L (a z0 z1) v3
def da:=L (a z0 z1) v0
def U:=L z0 v10
def bg:=E v2 z1
def bh:=L v5 z0
def dc:=L v1 z1
def dN:=L (k 2) v0
def dO:=L (s v0 v1) (m 2 z0)
def dP:=L (m 2 (a z0 z1)) (s v4 v6)
def bF:=L (a eX (m 2 v18)) v16
def bG:=L (a (m (-3) (k 16)) (m 3 v19)) v15
def dQ:=L (s v19 eQ) v14
def dR:=L (a v6 v5) (a v4 v0)
def dd:=L eY v13
def de:=L eY v18
def dS:=L (k 2) v4
def df:=L (m 2 v2) v4
def bp:=L (a v0 v2) z1
def cE:=L z0 v6
def cQ:=L eR (s (m 2 v3) v5)
def cR:=L (k 16) v7
def dg:=L (a v4 z1) v5
def cS:=E v5 (s (a (m 2 v7) v6) v4)
def dT:=E (m 4 (a eT v5)) (m 0 (k 16))
def dU:=E (m 4 (a eT v5)) (m 1 (k 16))
def cT:=L (a v0 v2) v6
def bQ:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def t:=E v7 (s (a eU v8) v4)
def dV:=L (m (-9) (k 16)) v15
def di:=L v5 z1
def dj:=L z0 v7
def dW:=L eR (s (m 2 v3) v6)
def dk:=L (k 16) v8
def dl:=E v6 (s (a (m 2 v8) v7) v4)
def dX:=E (m 4 (a eT v6)) eS
def dY:=L (s v4 v5) (m 2 (k 6))
def e0:=E eO eS
def e1:=L (m (-6) (k 16)) v15
def e2:=L (m 2 (a (k 6) z1)) (s v4 v6)
def e3:=E eO (m 4 (k 16))
def b8:=L (m (-3) (k 16)) v15
def e4:=E (m 4 (a eT v5)) eW
def e5:=L v4 (k 10)
def e6:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def e7:=E (m 4 (a eT v6)) eW
def e8:=L (s v4 v5) (m 2 (k 5))
def cF:=E eO eW
def cG:=L (m 0 (k 16)) v15
def dm:=L v7 (k 21)
def cV:=L (m 2 (a (k 5) z1)) (s v4 v6)
def bH:=E v8 z1
def e9:=L (a (k 10) z1) v4
def ea:=L (a (k 21) z1) v4
def eb:=L v3 (k 9)
def ec:=L v2 z1
def ed:=E (m 4 (a (s v0 v1) v3)) eW
def ee:=L (a (k 21) z1) v3
def ef:=L (a (k 9) z1) v0
def eg:=L (s v1 v2) (m 2 (k 5))
def eh:=L (a (k 21) z1) v7
def br:=G (m 2 (s (m 3 v4) eU)) (a (m 3 (s v8 v0)) v6)
def cx:=E eO (m 6 (k 16))
def dn:=L (k 2) v10
def dp:=L (s (a (m 3 v6) v2) (m 2 v0)) eZ
def ei:=L v3 (k 13)
def ej:=L (a (k 13) z1) v3
def dq:=L v4 z1
def dr:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def ds:=E v5 (s (a (m 2 v7) v6) v3)
def dt:=E v7 (k 16)
def ek:=E eV (m 6 (k 16))
def du:=L v1 z0
def dv:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def el:=L v2 (k 13)
def dw:=L eZ z0
def bR:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def em:=L v3 (k 17)
def en:=E eO (m 7 (k 16))
def eo:=L (a (k 17) z1) v3
def ep:=L (m 7 (k 16)) eV
def er:=L v2 (k 17)
def es:=L (m 8 (k 16)) eO
def ce:=E v17 eQ
def dx:=L eO (m 9 (k 16))
def dy:=E eO (m 10 (k 16))
def cW:=L (m 11 (k 16)) eO
def et:=L v4 (k 21)
def eu:=L (a (k 21) z1) v0
def ev:=L (s v0 v1) (m 2 (k 10))
def ew:=L (m 5 v7) (a (a (s (a eY (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ey:=L (m 2 (a (k 10) z1)) (s v4 v6)
def dz:=L eO (m 15 (k 16))
def dA:=E eO (m 16 (k 16))
def dB:=L (m 17 (k 16)) eO
def w:Int:=128999
def x:Int:=207524
def y:Int:=3976
def z:Int:=515996
def I:Int:=1036
def J:Int:=12516
def M:Int:=3996
def V:Int:=94947
def b1:Int:=517872
def b3:Int:=1808660
def b4:Int:=19980
def b5:Int:=361732
def b6:Int:=5180
def b7:Int:=8815
def ba:Int:=62580
def bb:Int:=1554
def bc:Int:=18774
def bd:Int:=3103040
def be:Int:=542598
def bf:Int:=5994
def bl:Int:=19880
def bt:Int:=1085196
def bu:Int:=11988
def bv:Int:=148160
def bw:Int:=1551440
def bx:Int:=3108
def bz:Int:=37548
def bA:Int:=446464
def bB:Int:=5964
def bD:Int:=103762
def bJ:=-31649
def bK:Int:=194128
def bL:Int:=30740
def bM:Int:=465432
def bN:Int:=51881
def bO:Int:=620608
def bY:=-515996
def bZ:Int:=100691
def ca:Int:=102856
def cb:Int:=316490
def ch:Int:=375472
def ci:Int:=570572
def cj:Int:=930864
def ck:Int:=930912
def ct:Int:=2158144
def cu:Int:=296320
def cv:Int:=310288
def cw:Int:=400016
def cB:=-19880
def cC:Int:=1079072
def cO:=-590452
@[reducible] def c0:List FQ.C:=[p [eK,eL] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dc,dN,dO] [1,1,1],p [dc,eu,ev] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [ec,ed,ee,ef,eg] [4,1,4,4,4]]
@[reducible] def c3:List FQ.C:=[p [r,h,d8,dJ,d9,dK] [4,1,1,1,3,2],p [r,bp,h,d8,ea,eb] [7,3,1,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [h,ez,eA,eB,eC] [4,4,4,1,4]]
@[reducible] def c5:List FQ.C:=[p [r,bp,cE,h,cQ,cR,dg,cS,dT] [14,6,1,2,2,2,5,-1,1],p [r,bp,cE,h,cQ,cR,dg,cS,dU] [14,6,1,2,2,2,5,-1,1],p [r,bp,cE,h,cQ,cR,cS,e4,e5] [14,6,6,2,2,12,-6,1,10],p [dq,dr,ds,dt,ek,du,dv,el] [14,4,12,8,-3,6,6,12],p [dq,dr,ds,dt,ep,du,dv,er] [14,4,12,8,3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [di,r,bp,dj,h,dW,dk,dl,dX,dY] [10,14,6,6,2,2,12,-6,1,10],p [di,r,dj,h,dk,e6,dl,e7,d9,e8] [8,8,4,4,12,2,-6,1,8,10]]
@[reducible] def c7:List FQ.C:=[p [bE,l,f,r,h,j,b,i,g,c,d6,cm,db,W,bq,dh,dZ] [2,1988,96246,122612,11,11,8,413150,180866,8,51423,103729,-63276,6258,8,1998,518],p [bE,l,f,r,h,j,i,g,c,d6,cm,db,W,bq,dh,cU,bi] [2,1988,96246,122612,11,11,413150,180866,8,51423,103729,-63276,6258,8,1998,8,518],p [bE,l,q,o,f,r,cy,b,bs,i,g,c,cm,bS,bT,cn] [4,y,J,16,192492,39576,44,16,102780,bO,b5,16,x,bJ,M,I],p [bE,l,q,o,f,r,cy,bs,i,g,c,cm,bS,bT,cU,bi] [4,y,J,16,192492,39576,44,102780,bO,b5,16,x,bJ,M,16,I],p [bE,l,q,o,f,r,cy,b,bs,i,g,c,cm,dC,co,A] [4,y,J,16,192492,39576,44,16,102780,bO,b5,16,x,bJ,M,I],p [bE,l,q,o,f,r,cy,b,bs,i,g,c,cm,dD,bI,A] [4,y,J,16,192492,39576,44,16,102780,bO,b5,16,x,31649,M,I],p [bE,l,q,e,f,h,j,b,i,g,cz,cX,eD,cY,eE,bU,b2,eF] [4,y,J,39468,291308,69164,69164,16,bO,b5,16,98816,16,M,-9055,16,I,172020],p [bE,l,q,o,e,f,h,j,i,g,c,cX,dE,eG,cY,cU,bi] [6,bB,bc,24,317296,178900,bD,bD,ck,be,24,bv,257998,50925,bf,24,bb],p [bE,l,q,o,e,f,h,j,b,i,g,c,cX,dE,cY,eH,cZ] [6,bB,bc,24,317296,178900,bD,bD,24,ck,be,24,bv,257998,bf,49371,bb]]
@[reducible] def c8:List FQ.C:=[p [d,q,o,e,f,eI,h,j,b,i,g,b9,c,bj,B,cH,cZ,cI] [1,3129,4,77572,15209,30257,7208,7208,4,220188,90433,65036,4,994,43751,999,259,32914],p [d,q,o,e,f,r,D,h,j,b,i,g,c,bj,B,dF,cH,cZ,cJ] [20,ba,80,bw,bA,bK,z,b1,b1,80,bd,b3,80,bl,590452,35571,b4,b6,z],p [d,q,o,e,f,h,j,b,i,g,b9,c,bj,B,cH,eJ,A,cI] [12,bz,48,cj,61480,x,x,48,ct,bt,cu,48,11928,767068,bu,27149,bx,z],p [d,q,o,e,f,r,D,h,j,b,i,g,c,bj,B,dF,cH,A,cJ] [20,ba,80,bw,bA,bK,z,b1,b1,80,bd,b3,80,bl,590452,40751,b4,b6,z],p [d,q,e,f,h,j,b,i,g,b9,c,bj,B,bS,bI,bq,A,cI] [12,bz,cj,61480,x,x,48,ct,bt,cu,48,11928,767068,b7,bu,48,bx,z],p [d,q,e,f,r,D,h,j,b,i,g,c,bj,B,bS,bI,bq,A,cJ] [20,ba,bw,bA,bK,z,b1,b1,80,bd,b3,80,bl,590452,bZ,b4,80,b6,z],p [d,q,o,e,f,h,j,b,i,g,b9,c,cp,bS,bI,bV,bm,A] [12,bz,48,cj,577476,x,x,48,ct,bt,cu,48,z,b7,bu,251072,-11928,bx],p [d,q,o,e,f,h,j,b,i,g,b9,c,cp,bS,bI,bW,bX,A] [12,bz,48,cj,577476,x,x,48,ct,bt,cu,48,z,b7,bu,-247096,y,bx],p [d,q,o,e,f,h,j,b,i,g,b9,c,bS,bI,cK,cL,cI,A] [12,bz,48,cj,61480,x,x,48,ct,bt,cu,48,b7,bu,755140,11928,z,bx],p [d,q,o,e,f,r,D,h,j,b,i,g,c,bS,bI,cK,cL,cJ,A] [20,ba,80,bw,bA,bK,z,b1,b1,80,bd,b3,80,bZ,b4,ci,bl,z,b6],p [d,o,e,f,h,j,b,i,g,b9,c,bj,cp,cM,eM,dG,W,A] [12,48,679792,577476,x,x,48,ct,bt,cu,48,11928,264924,251072,27149,bu,bz,bx],p [d,q,o,e,f,b,i,g,b9,c,bj,cp,cM,d0,dG,dD,A] [4,J,16,295772,cw,16,996080,b5,ch,16,y,88308,14516,x,M,43637,I],p [d,q,o,e,f,b,i,g,b9,c,bj,cp,cM,d0,eN,bT,A] [4,J,16,295772,cw,16,996080,b5,ch,16,y,88308,14516,x,31649,M,I],p [d,q,o,e,f,b,i,g,b9,c,bj,cp,cM,d0,cA,bI,A] [4,J,16,295772,cw,16,996080,b5,ch,16,y,88308,14516,x,31649,M,I],p [d,l,f,cy,b,bs,i,g,c,bk,N,cr,cs,bC,cg,b0,dI] [1,994,100004,15,4,77572,155152,90433,4,bJ,23071,3129,4,999,259,93868,bN],p [d,l,e,f,b,i,g,c,bk,N,cr,cs,bC,cg,b0,dL,dM] [1,994,77572,100004,4,155152,90433,4,45938,23071,3129,4,999,259,93868,25706,77587],p [d,l,e,h,j,b,bs,i,g,c,bk,N,cr,cs,bC,cg,b0,da] [3,2982,103717,bN,bN,12,w,465456,271299,12,b7,69213,9387,12,2997,777,74080,144369],p [d,l,e,f,h,j,b,U,c,bk,N,cr,cs,bC,cg,bg,bh,dP] [3,2982,103717,144369,bN,bN,12,271299,12,b7,69213,9387,12,2997,777,74080,77142,w],p [d,l,o,e,r,h,j,b,i,g,c,B,cT,bQ,t,dC,W,dV,A] [20,bl,80,1104976,263660,1033868,1876,80,bd,b3,80,ci,69532,z,bY,bZ,ba,b4,b6],p [d,l,q,o,e,r,h,j,b,i,g,c,B,bQ,t,e0,e1,cN,e2] [6,bB,bc,24,303680,44332,296254,7516,24,ck,be,24,150312,144369,-144369,28469,bf,bb,17383],p [d,l,e,r,h,j,b,i,g,c,B,cT,bQ,t,e3,W,bU,b8,b2] [20,bl,1104976,263660,1033868,1876,80,bd,b3,80,ci,69532,z,bY,bZ,ba,80,b4,b6],p [d,l,q,cE,f,b,i,g,c,N,cF,bq,cG,bi,dm,cV,b0] [4,y,J,60,cw,16,bO,b5,16,92284,bJ,16,M,I,x,310348,ch],p [d,l,q,f,b,U,c,cT,t,N,cF,bq,cG,bi,cV,bg,bH,bh] [4,y,J,607600,16,b5,16,207584,x,507332,bJ,16,M,I,b1,167888,x,ca],p [d,l,q,e,bp,b,i,g,c,N,cF,bq,cG,bi,e9,dm,da] [4,y,J,cv,ch,16,bO,b5,16,92284,bJ,16,M,I,310348,x,775488],p [d,l,q,e,f,h,j,b,i,g,cz,t,N,cF,bq,cG,bi,eh,cV] [4,y,J,187660,118412,93868,93868,16,bO,b5,16,16,92316,15285,16,M,I,74096,122628],p [d,l,o,e,f,D,b,cl,c,br,t,N,cx,W,bT,cn,b0,dn] [12,11928,48,671928,423240,51380,48,ca,48,258936,622572,486252,-94947,bz,bu,bx,1023560,bt],p [d,l,o,D,b,U,g,c,br,t,N,cx,W,bT,cn,b0,dp,ei] [2,1988,8,58884,8,155152,25714,8,22432,74768,105950,-25165,6258,1998,518,121380,66356,37362],p [d,l,o,e,f,D,b,U,g,c,B,t,cx,W,bT,cn,b0,ej] [4,y,16,cv,cw,51412,16,310304,51428,16,10540,-51412,33085,J,M,I,ch,258936],p [d,l,o,e,bp,b,U,g,cz,br,t,N,cx,W,bT,cn,b0,dw] [4,y,16,69692,13204,16,310304,51428,16,137740,310380,162084,bJ,J,M,I,362268,ca],p [d,l,o,e,f,b,U,c,t,bR,N,cx,W,bT,cn,bg,bH,bh] [4,y,16,cv,227392,16,b5,16,34900,172624,162084,bJ,J,M,I,-315024,34900,ca],p [d,l,q,o,e,f,D,b,cl,c,br,t,N,cA,co,A,b0,dn] [12,11928,bz,48,671928,423240,51380,48,ca,48,258936,622572,486252,V,bu,bx,1023560,bt],p [d,l,q,o,D,b,U,g,c,br,t,N,cA,co,A,b0,dp,em] [2,1988,6258,8,58884,8,155152,25714,8,22432,74768,105950,25165,1998,518,121380,66356,37362]]
@[reducible] def c9:List FQ.C:=[p [d,l,q,o,e,f,D,b,U,g,c,B,t,en,co,A,b0,eo] [4,y,J,16,cv,cw,51412,16,310304,51428,16,10540,-51412,33085,M,I,ch,258936],p [d,l,q,o,e,bp,b,U,g,cz,br,t,N,cA,co,A,b0,dw] [4,y,J,16,69692,13204,16,310304,51428,16,137740,310380,162084,31649,M,I,362268,ca],p [d,l,q,o,e,f,b,U,c,t,bR,N,cA,co,A,bg,bH,bh] [4,y,J,16,cv,227392,16,b5,16,34900,172624,162084,31649,M,I,-315024,34900,ca],p [d,l,q,o,e,f,b,i,g,cl,c,br,t,bR,N,bI,es,A] [28,27832,87612,112,1891892,1311620,112,4451728,2532124,35824,112,280124,804548,648120,1134588,27972,221543,7252],p [d,q,o,e,r,bp,h,j,b,i,g,c,bQ,t,ce,bm,b8,b2,dx] [20,ba,80,1035444,263660,69532,1033868,1876,80,bd,b3,80,z,bY,cO,cB,b4,b6,bZ],p [d,o,e,r,bp,h,j,b,i,g,c,bQ,t,ce,bm,b8,b2,dy,W] [20,80,1035444,263660,69532,1033868,1876,80,bd,b3,80,z,bY,cO,cB,b4,b6,bZ,ba],p [d,q,o,e,r,D,b,i,g,c,br,bR,ce,bm,b8,b2,cW,et] [4,J,16,246124,454624,192492,16,bO,b5,16,64164,x,-168348,-3976,M,I,31649,489684],p [d,q,o,e,f,b,i,g,cz,t,ew,ce,bm,b8,b2,b0,cW,ey] [20,ba,80,414636,962540,80,bd,b3,80,80,207508,1271732,cB,b4,b6,1877360,158245,721788],p [d,q,o,e,f,h,j,b,U,c,t,ce,bm,b8,b2,bg,bH,bh,dx] [20,ba,80,bw,bA,b1,b1,80,b3,80,bY,cO,cB,b4,b6,-194128,bY,514280,bZ],p [d,o,e,f,h,j,b,U,c,t,ce,bm,b8,b2,bg,bH,bh,dy,W] [20,80,bw,bA,b1,b1,80,b3,80,bY,cO,cB,b4,b6,-194128,bY,514280,bZ,ba],p [d,q,o,e,f,b,U,c,t,bR,ce,bm,b8,b2,bg,bH,bh,cW] [4,J,16,cv,227392,16,b5,16,34900,172624,158108,-3976,M,I,-315024,34900,ca,31649],p [d,q,o,e,r,bp,h,j,b,i,g,c,bQ,t,bW,bX,b8,b2,dz] [60,187740,240,3106332,790980,208596,3101604,5628,240,9309120,5425980,240,1547988,-1547988,-1751476,bl,59940,15540,302073],p [d,e,r,D,h,b,i,g,c,br,bQ,t,bW,bX,b8,b2,dA,W,bU] [36,1874704,6672,39468,1692960,144,5585472,3255588,144,71408,846480,-671724,-822380,11928,35964,9324,138399,112644,144],p [d,q,o,e,f,D,b,i,g,c,br,t,bW,bX,b8,b2,b0,dB] [12,bz,48,671928,423240,154236,48,1861824,bt,48,258936,622572,478300,y,bu,bx,1126416,V],p [d,q,o,e,f,h,j,b,U,c,t,bW,bX,b8,b2,bg,bH,bh,dz] [60,187740,240,4654320,1339392,1553616,1553616,240,5425980,240,-1547988,-1751476,bl,59940,15540,-582384,-1547988,1542840,302073],p [d,e,f,b,U,c,t,bR,bW,bX,b8,b2,bg,bH,bh,dA,W,bU] [12,cj,682176,48,bt,48,104700,b1,478300,y,bu,bx,-945072,104700,308568,-94947,bz,48],p [d,q,o,e,f,b,U,c,t,bR,bW,bX,b8,b2,bg,bH,bh,dB] [12,bz,48,cj,682176,48,bt,48,104700,b1,478300,y,bu,bx,-945072,104700,308568,V],p [d,q,o,e,f,h,b,i,g,cl,c,br,bQ,t,bR,cK,cL,b8,b2] [42,131418,168,2394752,638172,1329258,168,6677592,3798186,53736,168,198643,664629,-122436,307551,70462,41748,41958,10878]]
@[reducible] def c10:List FQ.C:=[p [d,l,e,f,r,D,h,j,b,i,g,c,B,bn,W,bU,d1,cf,d2,cN] [20,bl,bw,bA,bK,z,cb,cb,80,bd,b3,80,ci,201382,ba,80,b4,w,w,b6],p [d,l,e,f,h,j,b,i,g,b9,c,B,bn,W,bU,d2,d1,bo,cN] [6,bB,bM,bL,V,V,24,cC,be,bv,24,377570,b7,bc,24,w,bf,w,bb],p [d,l,e,f,h,j,b,i,g,b9,c,B,bn,W,bU,d1,bo,d2,cN] [6,bB,bM,bL,V,V,24,cC,be,bv,24,377570,b7,bc,24,bf,w,w,bb],p [d,l,e,f,r,D,h,j,b,i,g,c,B,bn,cq,bq,d4,cf,d5,bi] [20,bl,bw,bA,bK,z,cb,cb,80,bd,b3,80,ci,201382,ba,80,b4,w,w,b6],p [d,l,e,f,h,j,b,i,g,b9,c,B,bn,d5,cq,bq,d4,bo,bi] [6,bB,bM,bL,V,V,24,cC,be,bv,24,377570,b7,w,bc,24,bf,w,bb],p [d,l,e,f,h,j,b,i,g,b9,c,B,bn,cq,bq,d4,bo,d5,bi] [6,bB,bM,bL,V,V,24,cC,be,bv,24,377570,b7,bc,24,bf,w,w,bb],p [d,l,e,f,r,D,h,j,b,i,g,c,B,bn,cq,d3,bC,cf,cP,bi] [20,bl,bw,bA,bK,z,cb,cb,80,bd,b3,80,ci,201382,ba,80,b4,w,w,b6],p [d,l,e,f,r,D,h,j,b,i,g,c,B,bn,cP,cq,d3,bC,cf,bi] [20,bl,bw,bA,bK,z,cb,cb,80,bd,b3,80,ci,201382,w,ba,80,b4,w,b6],p [d,l,e,f,h,j,b,i,g,b9,c,B,bn,cq,d3,bC,bo,cP,bi] [6,bB,bM,bL,V,V,24,cC,be,bv,24,377570,b7,bc,24,bf,w,w,bb]]
@[reducible] def c11:List FQ.C:=[p [d,l,e,f,D,h,j,b,bs,i,g,cl,c,B,bk,cc,bP,bC,cf,cg] [1,994,55459,35591,4548,21471,21471,4,22113,179104,90433,7984,4,1993,11293,3129,4,999,3133,259],p [d,l,e,f,h,j,b,i,g,c,bk,N,cr,cs,bC,bo,cg,b0,cD] [6,bB,bM,bL,bD,bD,24,ck,be,24,17630,138426,bc,24,bf,w,bb,bv,w],p [d,l,e,f,h,j,b,U,c,bk,N,cr,cs,bC,bo,cg,bg,bh,cD] [6,bB,bM,bL,bD,bD,24,be,24,17630,138426,bc,24,bf,w,bb,bv,154284,w]]
@[reducible] def c12:List FQ.C:=[p [d,e,f,r,D,h,j,b,i,g,c,bj,bk,W,bU,cc,bV,bF,bG,cf,d7] [20,bw,bA,bK,z,b1,b1,80,bd,b3,80,bl,402764,3881,80,58699,590452,b6,b4,69059,59940],p [d,e,f,D,h,j,b,bs,i,g,cl,c,bj,bk,cc,bP,bV,bF,bG,cf,cd] [3,194719,82575,28148,66485,66485,12,37997,512448,271299,15664,12,2982,38023,9387,12,57357,777,2997,10953,8991],p [d,e,f,r,D,h,j,b,bs,i,g,c,bj,bk,dH,dQ,bV,bF,bG,bo,d7] [1,76475,22567,8000,24520,25467,25467,4,1097,155152,90433,4,994,19285,3129,4,29035,259,999,518,6130],p [d,e,f,h,j,b,i,g,c,bn,cc,bP,bV,bF,bG,bo,cd,bm,b0,cD] [6,bM,bL,V,V,24,ck,be,24,b7,bc,24,27090,bb,bf,111017,17982,-5964,bv,89111],p [d,e,f,h,j,b,i,g,dR,c,bk,bP,bV,bF,bG,cd,bm,b0,dd,de] [3,121699,15370,bN,bN,12,576473,271299,111017,12,b7,12,13545,777,2997,8991,-2982,74080,9387,1566],p [d,e,f,h,j,b,U,c,bk,cc,bP,bV,bF,bG,bo,cd,bm,bg,bh,cD] [6,bM,bL,bD,bD,24,be,24,17630,bc,24,27090,bb,bf,111017,17982,-5964,bv,154284,89111],p [d,e,f,h,j,b,U,c,bk,bP,bV,bF,bG,cd,bm,bg,bh,dS,dd,de] [3,232716,126387,bN,bN,12,271299,12,b7,12,13545,777,2997,8991,-2982,74080,77142,111017,9387,1566],p [d,e,f,h,j,b,bs,i,g,c,bn,df,cc,bP,bF,bG,bo,cd,bW,bX] [6,361290,208962,V,V,24,104142,ck,be,24,b7,74080,bc,24,bb,bf,21906,17982,-25102,1988],p [d,e,f,h,j,b,bs,i,g,c,bn,df,cc,bP,bF,bG,bo,cd,cK,cL] [6,361290,208962,V,V,24,104142,ck,be,24,b7,74080,bc,24,bb,bf,21906,17982,21126,bB]]
end _F588_0
private theorem _k0:FQ.allOk 1 _F588_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F588_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F588_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F588_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F588_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F588_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F588_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 17 _F588_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 18 _F588_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 18 _F588_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 19 _F588_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 19 _F588_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 20 _F588_0.c12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_big_01:MixRules62 .psi 16 ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.q.hv.1;have t4:=h.q.hc;have t5:=h.q.hL;have t6:=h.q.hi;have t9:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,j1,g0,y0⟩|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
  ·rcases compatibleZero67x0 (mix) q7 (by decide) with ⟨q1,q5,q9,j9⟩|⟨q1,q5,q9,j9,y1⟩
   ·exact FQ.g17 _k7 0 t4 t6 t2 h.b0 h.so h.cz un ut yn ezr erz q7 j1 g0 y0 j9
   ·exact FQ.g17 _k7 1 t4 t6 t2 h.b0 h.so un ut yn ezr erz q7 j1 g0 y0 j9 y1
  ·rcases compatibleZero67x1 (mix) q7 (by decide) with ⟨q1,q5⟩|⟨q1,q5,q9⟩
   ·exact FQ.g17 _k7 2 t4 t5 t9 t6 t2 h.q.hr h.cz re un ut yn erz q7 j1 q5
   ·exact FQ.g17 _k7 3 t4 t5 t9 t6 t2 h.q.hr re un ut yn erz q7 j1 q5 q9
  ·obtain ⟨q1,q5⟩:=compatibleZero67x2 (mix) q7 (by decide)
   exact FQ.g17 _k7 4 t4 t5 t9 t6 t2 h.q.hr h.cz re un ut yn erz q7 j1 q5
  ·obtain ⟨q1,q5⟩:=compatibleZero67x3 (mix) q7 (by decide)
   exact FQ.g17 _k7 5 t4 t5 t9 t6 t2 h.q.hr h.cz re un ut yn erz q7 j1 q5
  ·rcases compatibleZero67x4 (mix) q7 (by decide) with ⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact _P fun z=>FQ.f6 _k4 0 t2 ez kwz q7 q0
    ·exact FQ.g17 _k7 6 t4 t5 h.q.he.2 t6 h.b0 h.so h.cz un ut ay ez az j1 q1 q5 q9 q0
   ·exact FQ.g17 _k7 7 t4 t5 t9 h.q.he.2 t6 h.b0 h.so un ut yn ez kwz q7 j1 q5 q9
   ·exact FQ.g17 _k7 8 t4 t5 t9 h.q.he.2 t6 h.b0 h.so h.cz un ut yn ez kwz j1 q1 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.he.2;have t2:=h.q.hv.1;have t5:=h.q.hL;have t6:=h.q.hi;have t9:=h.q.hX;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1,g0⟩|⟨q7,j1,g0⟩|⟨q7,j1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q7 (by decide) with ⟨q1,q5⟩|⟨q1,q5,q9⟩
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k8 0 t5 t9 t1 t6 h.q.hK w6 w7 w3 un ut uv yn cm hg j1 q5 q0
    ·exact FQ.g18 _k8 1 t5 t9 t1 t6 t2 h.q.ha w6 w7 w3 un ut yn cm hg q7 j1 q5 q0
   ·rcases hf with q0|q0
    ·exact FQ.g18 _k8 2 t5 t9 t1 t6 w6 w7 w3 un ut uv yn cm hg j1 q1 q9 q0
    ·exact FQ.g18 _k8 3 t5 t9 t1 t6 t2 h.q.ha w6 w7 w3 un ut yn cm hg q7 j1 q9 q0
  ·rcases h.far1 hg more q7 with q1|q1
   ·obtain ⟨q0,j7,g1⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
    rcases hf with q2|q2
    ·exact FQ.g18 _k8 4 t5 t1 t6 w6 w7 w3 un ut uv yn cm hg q7 j1 q1 g1 q2
    ·exact FQ.g18 _k8 5 t5 t1 t6 t2 h.q.ha w6 w7 w3 un ut yn cm hg q7 j1 q1 g1 q2
   ·rcases h.bucket hg with q0|⟨q0,j7⟩|⟨q0,j7⟩|⟨q0,j7⟩
    ·exact _P fun z=>FQ.f1 _k0 0 q1 q0
    ·obtain ⟨q2,q6,q8⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
     exact FQ.g18 _k8 6 t5 t9 t1 t6 w6 w7 w3 un ut uv yn gr q7 j1 q1 j7 q8
    ·obtain ⟨q2,q6,q8⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
     exact FQ.g18 _k8 7 t5 t9 t1 t6 w6 w7 w3 un ut uv yn gr q7 j1 q0 j7 q8
    ·rcases hf with q2|q2
     ·obtain ⟨q4,g2,g3⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
      exact FQ.g18 _k8 8 t5 t9 t1 t6 w6 w7 w3 un ut uv yn q7 j1 q0 j7 q2 g3
     ·obtain ⟨q4,g2,g3⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
      exact FQ.g18 _k8 9 t5 t9 t1 t6 t2 h.q.ha w6 w7 w3 un ut yn q7 j1 q0 j7 q2 g3
  ·rcases compatibleFar67x2 (costs53 mix hp) q7 (by decide) with ⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·exact FQ.g18 _k8 10 t9 t1 t6 w6 w7 w3 un ut uv yn cm gr her q7 g0 q5 q9
   ·exact FQ.g18 _k8 11 t5 t9 t1 t6 w3 un ut uv yn cm gr her hw g0 q1 q5
  ·obtain ⟨q1,q5⟩:=compatibleFar67x3 (costs53 mix hp) q7 (by decide)
   exact FQ.g18 _k8 12 t5 t9 t1 t6 w3 un ut uv yn cm gr her hw q7 g0 q5
  ·obtain ⟨q1,q5⟩:=compatibleFar67x4 (costs53 mix hp) q7 (by decide)
   exact FQ.g18 _k8 13 t5 t9 t1 t6 w3 un ut uv yn cm gr her hw q7 j1 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn2 q3
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g19 _k10 0 t4 t1 t6 t2 t8 w6 w7 w3 un ut yn hg hs hL hX wax1 q1 q2 q6
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g19 _k10 1 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs hL hX wax0 wax1 q0 q6
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g19 _k10 2 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs hL hX wax1 q1 q2 q6
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g19 _k10 2 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs hL hX wax1 q1 q2 q6
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 3 t4 t1 t6 t2 t8 w6 w7 w3 un ut yn hg hs wax1 wax2 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 4 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs wax0 wax1 wax2 wax3 q0 j3
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 5 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs wax1 wax2 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 5 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs wax1 wax2 wax3 q1 q2 j3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 6 t4 t1 t6 t2 t8 w6 w7 w3 un ut yn hg hs wax1 wax2 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 6 t4 t1 t6 t2 t8 w6 w7 w3 un ut yn hg hs wax1 wax2 wax3 q1 q2 j3
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 7 t4 t1 t6 t2 t8 w6 w7 w3 un ut yn hg hs wax0 wax1 wax2 wax3 q0 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g19 _k10 8 t4 t1 t6 w6 w7 w3 un ut uv yn hg hs wax1 wax2 wax3 q1 q2 j3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g19 _k11 0 t4 t1 t6 t8 w6 w7 w3 re un ut av yn hg hk lmu2 xmu2 wax2 q1 q8
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g19 _k11 0 t4 t1 t6 t8 w6 w7 w3 re un ut av yn hg hk lmu2 xmu2 wax2 q1 q8
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g19 _k11 0 t4 t1 t6 t8 w6 w7 w3 re un ut av yn hg hk lmu xmu wax2 q0 q8
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      rcases h.vCases with q4|⟨q4,g2,g3,g9,y3,g4⟩
      ·rcases nearDiv53 nuq2 with j0|⟨j0,g5⟩
       ·exact FQ.g19 _k11 1 t4 t1 t6 w6 w7 w3 un ut yn hk q3 wax0 wax1 wax2 q1 q8 q4 j0
       ·rcases nearDiv53 nuq with j2|⟨j2,y4⟩
        ·exact FQ.g19 _k11 1 t4 t1 t6 w6 w7 w3 un ut yn hk q3 wax0 wax1 wax2 q0 q8 q4 j2
        ·rcases step53 w (0) with j5|j5
         ·exact FQ.g18 _k8 14 t4 t6 h.q.hr w3 re un ut yn hk q3 wax0 wax1 wax2 q8 q4 j5
         ·rcases step53 i (0) with j4|j4
          ·rcases step53 k (0) with j6|j6
           ·exact _P fun z=>FQ.f5 _k3 0 t2 w6 w7 j5 j4 j6
           ·exact FQ.g18 _k8 15 t4 t1 t6 w3 un ut yn hk q3 wax0 wax1 wax2 q8 q4 j5 j6
          ·exact FQ.g18 _k8 16 t4 t1 w6 w7 w3 re un ut yn hk q3 wax0 wax1 wax2 q8 q4 j4
      ·have vr:=hv q4
       rcases nearDiv53 nuq2 with j0|⟨j0,g5⟩
       ·exact FQ.g19 _k11 2 t4 t1 t6 w6 w7 w3 o6 yn hk q3 wax0 wax1 wax2 q1 q8 q4 g4 j0
       ·rcases nearDiv53 nuq with j2|⟨j2,y4⟩
        ·exact FQ.g19 _k11 2 t4 t1 t6 w6 w7 w3 o6 yn hk q3 wax0 wax1 wax2 q0 q8 q4 g4 j2
        ·rcases splitGap53 h.q.hp (by decide) (0) with j5|j5
         ·exact _P fun z=>FQ.f2 _k1 0 t1 vr j5
         ·exact FQ.g18 _k8 17 t4 t1 t6 w6 w7 w3 o6 yn hk q3 wax0 wax1 wax2 q8 q4 g4 j5
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k12 0 t1 t6 t2 t8 w6 w7 w3 un ut yn cm hk hL hX lmu2 q3 y2 y q1 q0
    ·exact FQ.g20 _k12 1 t1 t6 t8 w6 w7 w3 re un ut av yn cm hk lmu2 xmu2 q3 y2 y q1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k12 2 t1 t6 t2 t8 w6 w7 w3 re un ut yn cm hk lmu xmu q3 y2 y q1 q0
    ·rcases h.bucket hg with q2|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q3 q2
     ·rcases h.vCases with q4|⟨q4,g2,g3,g9,y3,g4⟩
      ·rcases nearDiv53 nuq2 with j0|⟨j0,g5⟩
       ·exact FQ.g20 _k12 3 t1 t6 w6 w7 w3 un ut yn hs lmu2 xmu2 q3 y2 y q1 q0 q6 q4 j0
       ·exact FQ.g20 _k12 4 t1 t6 w6 w7 w3 un ut ue yn hk xmu2 q3 y2 y q0 q6 q4 j0 g5
      ·have vr:=hv q4
       rcases nearDiv53 nuq2 with j0|⟨j0,g5⟩
       ·exact FQ.g20 _k12 5 t1 t6 w6 w7 w3 o6 yn hk lmu2 xmu2 q3 y2 y q1 q0 q6 q4 g4 j0
       ·exact FQ.g20 _k12 6 t1 t6 w6 w7 w3 o6 yn hk xmu2 q3 y2 y q0 q6 q4 g4 vr j0 g5
     ·exact FQ.g20 _k12 7 t1 t6 w6 w7 w3 re un ut yn hs rv lmu2 xmu2 y2 y q1 q0 q2 q6
     ·exact FQ.g20 _k12 8 t1 t6 w6 w7 w3 re un ut yn hs rv lmu2 xmu2 y2 y q1 q0 q2 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t3:=h.q.hv.2;have t4:=h.q.hc;have t5:=h.q.hL;have t6:=h.q.hi;have t8:=h.q.ha;have t9:=h.q.hX;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j8⟩|⟨q3,j8⟩|⟨q3,j8⟩
  ·have extra:=mainY q3
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 0 t2 t3 t8 w6 w7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 1 t2 t3 t8 w6 w7 hg hw high.eq wax0
   ·obtain ⟨q1,q5,q9⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g18 _k8 18 t4 t9 t1 t2 w6 w7 w3 un ut yn hg ie la high.eq wax0 wax1 wax2 q9
   ·obtain ⟨q1,q5⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·exact _P fun z=>FQ.f9 _k6 0 t1 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·exact FQ.g18 _k8 19 t4 t5 t9 t1 t2 w6 w7 w3 un ut yn hg la high.eq wax0 wax1 q5 q0
   ·obtain ⟨q1,q5,q9,j9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k8 20 t4 t1 t2 w6 w7 w3 un ut yn hg ie la high.eq wax0 wax1 wax2 wax3 j9
   ·obtain ⟨q1,q5,q9⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with q0|q0
    ·exact _P fun z=>FQ.f8 _k5 2 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·rcases step53 w (21) with q2|q2
     ·rcases step53 i (0) with q4|q4
      ·rcases splitGap53 h.q.hp (by decide) (5) with j0|j0
       ·exact _P fun z=>FQ.f9 _k6 1 t1 t2 t8 w6 hg la high.eq wax0 q4 j0
       ·rcases h.vCases with j2|⟨j2,y4,o0,o1,o2,y8⟩
        ·exact FQ.g18 _k8 21 t4 t5 h.q.he.1 t6 w3 un ut yn q3 wax0 wax1 wax2 q9 q2 j0 j2
        ·exact FQ.g18 _k8 22 t4 t5 t6 w3 o6 yn ie high.eq q3 wax0 wax1 wax2 q9 j0 j2 y4 y8
      ·exact FQ.g18 _k8 23 t4 t5 t1 t3 w3 un ut yn q3 wax0 wax1 wax2 q9 q0 q2 q4
     ·rcases step53 k (9) with q4|q4
      ·exact _P fun z=>FQ.f5 _k3 1 t2 t3 w6 w7 q2 q4
      ·rcases splitGap53 h.q.hp (by decide) (5) with j0|j0
       ·exact _P fun z=>FQ.f4 _k2 0 t1 wax0 q2 q4 j0
       ·exact FQ.g18 _k8 24 t4 t5 t1 t6 w6 w7 w3 un ut ay high.eq q3 wax0 wax1 wax2 q9 q2 j0
   ·obtain ⟨q1,q5,q9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q0|⟨q0,j7,g1,y5,y6,g6⟩
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g7⟩|⟨q2,q6,q8,j3,g7⟩
     ·exact FQ.g18 _k8 25 t4 t9 t1 t6 t8 w3 av yn lm high.eq q3 wax0 wax1 wax2 q9 q0 q2
     ·rcases step53 k (13) with q4|q4
      ·exact FQ.g18 _k8 26 t4 t9 t8 w3 o6 ut yn lm high.eq q3 wax0 wax1 wax2 q9 q0 q8 q4
      ·exact FQ.g18 _k8 27 t4 t9 t1 t6 t8 w3 o6 ut yn hg high.eq wax0 wax1 wax2 q9 q0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact _P fun z=>FQ.f8 _k5 3 t1 lm high.eq q3 wax0 q0 q6 q4
      ·exact FQ.g18 _k8 27 t4 t9 t1 t6 t8 w3 o6 ut yn hg high.eq wax0 wax1 wax2 q9 q0 q4
     ·exact FQ.g18 _k8 28 t4 t9 t1 t3 w3 o6 ut ay lm high.eq q3 wax0 wax1 wax2 q9 q0 q6
     ·exact FQ.g18 _k8 28 t4 t9 t1 t3 w3 o6 ut ay lm high.eq q3 wax0 wax1 wax2 q9 q0 q6
    ·exact FQ.g18 _k8 29 t4 t9 t1 t6 w3 o6 yn high.eq high.w2 q3 wax0 wax1 wax2 q9 q0 j7 g6
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with q0|⟨q0,j7,g1,y5,y6,g6⟩
     ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g7⟩|⟨q2,q6,q8,j3,g7⟩
      ·exact FQ.g18 _k8 30 t4 t5 t9 t1 t6 t8 w3 av yn lm high.eq q3 wax0 y7 q5 q0 q2
      ·rcases step53 k (17) with q4|q4
       ·exact FQ.g18 _k8 31 t4 t5 t9 t8 w3 o6 ut yn lm high.eq q3 wax0 y7 q5 q0 q8 q4
       ·exact FQ.g18 _k9 0 t4 t5 t9 t1 t6 t8 w3 o6 ut yn hg high.eq eq7 y7 q5 q0 q4
      ·rcases step53 k (17) with q4|q4
       ·exact _P fun z=>FQ.f8 _k5 4 t1 lm high.eq q3 wax0 q0 q6 q4
       ·exact FQ.g18 _k9 0 t4 t5 t9 t1 t6 t8 w3 o6 ut yn hg high.eq eq7 y7 q5 q0 q4
      ·exact FQ.g18 _k9 1 t4 t5 t9 t1 t3 w3 o6 ut ay lm high.eq q3 wax0 y7 q5 q0 q6
      ·exact FQ.g18 _k9 1 t4 t5 t9 t1 t3 w3 o6 ut ay lm high.eq q3 wax0 y7 q5 q0 q6
     ·exact FQ.g18 _k9 2 t4 t5 t9 t1 t6 w3 o6 yn high.eq high.w2 q3 wax0 y7 q5 q0 j7 g6
    ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact FQ.g18 _k9 3 t4 t5 t9 t1 t6 w3 un ut av yn lm high.eq high.w2 q3 wax1 ge8 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q5,q9,j9,y1,g8⟩
   ·rcases hb2 q3 with q0|⟨q0,j7⟩|q0
    ·exact FQ.g18 _k9 4 t5 t9 t1 t2 t3 w6 w7 w3 un ut yn la high.eq q3 j8 y y2 q0
    ·exact FQ.g18 _k9 5 t9 t1 t2 t3 w6 w7 w3 un ut yn la high.eq q3 j8 y y2 q0 j7
    ·rcases step53 r (21) with q2|q2
     ·exact FQ.g18 _k9 6 t5 t9 t1 t2 t8 w3 un ut yn lm high.w2 q3 j8 y y2 q0 q2
     ·rcases splitGap53 h.q.hp (by decide) (10) with q4|q4
      ·exact _P fun z=>FQ.f2 _k1 1 t1 q2 q4
      ·exact FQ.g18 _k9 7 t5 t9 t1 t6 w3 un ut ay high.eq high.w5 q3 j8 y y2 q1 q0 q4
   ·rcases hb2 q3 with q0|⟨q0,j7⟩|q0
    ·exact FQ.g18 _k9 8 t5 t9 t1 t6 w6 w7 w3 o6 yn high.eq q3 j8 y y2 q1 q5 g8 q0
    ·exact FQ.g18 _k9 9 t9 t1 t6 w6 w7 w3 o6 yn high.eq q3 j8 y y2 q1 q5 g8 q0 j7
    ·exact FQ.g18 _k9 10 t5 t9 t1 t6 w3 o6 yn high.eq high.w2 q3 j8 y y2 q1 q5 g8 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q1|⟨q1,q5,q9,j9,y1,g8⟩
   ·rcases hb3 q3 with q0|⟨q0,j7,g1⟩|q0
    ·exact FQ.g18 _k9 11 t5 t9 t1 t2 t3 w6 w7 w3 un ut yn la high.eq q3 j8 y y2 q0
    ·exact FQ.g18 _k9 12 t1 t2 t8 w6 w3 un ut yn lm la high.eq q3 j8 y y2 q0 j7 g1
    ·exact FQ.g18 _k9 13 t5 t9 t1 t6 t8 w3 un ut yn lm high.eq q3 j8 y y2 q1 q0
   ·rcases hb3 q3 with q0|⟨q0,j7,g1⟩|q0
    ·exact FQ.g18 _k9 14 t5 t9 t1 t6 w6 w7 w3 o6 yn high.eq q3 j8 y y2 q1 q5 g8 q0
    ·exact FQ.g18 _k9 15 t1 t6 w3 o6 yn high.eq high.w2 q3 j8 y y2 q1 q5 g8 q0 j7 g1
    ·exact FQ.g18 _k9 16 t5 t9 t1 t6 w3 o6 yn high.eq high.w2 q3 j8 y y2 q1 q5 g8 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g18 _k9 17 t5 t9 t1 t6 w6 w3 un ut av yn lm la high.eq high.w2 q3 j8 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_big_01
section ProofsLedger65_s4_range_01
namespace ProximityPrize.SubmissionBinaryLower
namespace _F588_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fd:=m 4 (a (s v3 v4) v7)
def fe:=a (a (a (a (a (a (a (a (m 100004 (s v0 v1)) (m 100004 v1)) (m (-205561) v2)) (m 58072 v3)) (m 72161 (s v4 v5))) (m (-130223) v6)) (m (-41928) (s v7 v5))) (m 4 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 11357 v11)
def ff:=m 2 (k 16)
def fg:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def fh:=s v3 v4
def fi:=m 3 (k 16)
def fj:=m 4 (a (s v2 v3) v5)
def fk:=a (s (m 4 v2) (m 3 v0)) v1
def fl:=s (a (m 3 v6) v2) (m 2 v0)
def fm:=s v4 v6
def fo:=m 2 v16
def fp:=m 4 (k 16)
def fq:=m 5 (k 16)
def fr:=m 4 (a fh v5)
def fs:=m 2 (k 5)
def ft:=a z0 z1
def bi:=T (a (a (a (a (a fe (m 145336 v10)) (m 4 v12)) (m 3129 v13)) (m 597 v14)) (m 2999 v15)) z0
def h:=L z0 v11
def o:=L z0 v0
def q:=L z0 v2
def bF:=L (n v0) v3
def b:=L z0 v12
def g:=L z0 v5
def c:=L (m 2 v5) v10
def f:=L z0 (s v8 v9)
def bH:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bD:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def d8:=E (a fh v7) z0
def z:=L z0 v13
def da:=L z0 v14
def e2:=L z0 v15
def cD:=L (k 16) v12
def b4:=L (m 0 (k 16)) v15
def j:=L (n (k 16)) v13
def V:=L z0 v6
def bq:=E fd (k 16)
def b6:=L (m (-4) (k 16)) v14
def bd:=L (m (-3) (k 16)) v15
def cw:=L z0 v4
def cO:=E fd ff
def be:=L (m (-8) (k 16)) v14
def w:=L (m (-6) (k 16)) v15
def dJ:=L fi fd
def bk:=L (m (-12) (k 16)) v14
def e:=L z0 v1
def dK:=L (a (a v4 v0) v1) z1
def dL:=L z0 (a (a v2 v5) v0)
def f0:=L fj (n (k 16))
def f1:=L fh (m 2 z1)
def l:=L fk (s (m 2 v3) v7)
def cP:=L (a (a v6 v0) v2) z1
def cQ:=L (m 2 v2) (a v3 v0)
def dM:=L fd (n (k 16))
def cR:=L (m 3 fd) v14
def bl:=L (m (-2) (k 16)) v15
def f2:=L (m 2 (a z1 z1)) fm
def D:=L v6 z1
def f3:=L z0 (a (a v3 v7) v0)
def f4:=L fj (m (-2) (k 16))
def f5:=L fh (m 2 (k 3))
def cS:=L (a (m (-6) (k 16)) (m 1 fd)) v15
def f6:=L (m 2 (a (k 3) z1)) fm
def d:=T (a (a (a (a (a (a (a fe (m 160456 v6)) (m 145336 v10)) (m (-35877) v16)) (m 4 v12)) (m 3129 v13)) (m 597 v14)) (m 2999 v15)) z0
def b2:=L (a v2 v5) z1
def W:=L (s v16 (k 16)) v11
def B:=L (k 16) v16
def i:=L (a v0 v2) v6
def cx:=L (a (m (-12) (k 16)) (m 3 fd)) v14
def bQ:=L (s fo v0) v4
def b0:=L z0 v8
def cT:=L fd z0
def bR:=L (a fo v8) (a v7 v4)
def b9:=L (a v0 v2) z1
def f7:=L ff v0
def f8:=E v0 (k 16)
def bG:=L v16 v4
def bS:=L ff v16
def dN:=E v11 v16
def cy:=E v16 fi
def cz:=L fo (m 3 v11)
def dO:=L fp v16
def cU:=L fp v11
def cV:=L (s (m 3 fd) (m 15 (k 16))) v14
def cW:=L (a v2 (m 3 v5)) v8
def f9:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def fa:=L ff fd
def cX:=L (a (k 16) v6) v4
def cY:=L v7 v4
def fb:=L fq fd
def br:=L (m 7 (k 16)) fd
def b3:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cZ:=L (m (-5) (k 16)) v14
def bz:=L (m 4 (s (s (a v8 fo) v7) v4)) v17
def d0:=L v17 (k 16)
def bI:=L (m (-4) (k 16)) v15
def bJ:=L ff v13
def fc:=L fp v13
def dP:=L (m 6 (k 16)) v15
def bA:=L (s (m 4 v16) (m 2 (a v4 v0))) v17
def d1:=L ff v14
def d2:=L v17 ff
def bT:=L (m 9 (k 16)) v14
def d3:=L v17 fi
def cA:=L (s v17 (k 16)) v13
def d4:=L (s (m 4 v16) (m 2 (a v4 v0))) v18
def bZ:=L (m 2 v2) v4
def t:=E v16 (k 16)
def d5:=L (s v18 (k 16)) v13
def d6:=L (m 4 (s (s (a v8 fo) v7) v4)) v18
def ca:=L (a (m (-2) (k 16)) (m 2 v17)) v15
def cb:=L (a (m (-3) (k 16)) (m 3 v18)) v14
def d7:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def dQ:=L v6 v4
def cc:=L fk (s (m 2 v3) v5)
def cd:=L (k 16) v7
def d9:=L (a v4 z1) v5
def ce:=E v5 (s (a (m 2 v7) v6) v4)
def dR:=E fr (m 0 (k 16))
def dS:=E fr (m 1 (k 16))
def dT:=E fr ff
def dU:=L v4 (k 15)
def dV:=L (a v4 z1) v7
def dW:=L (m (-9) (k 16)) v14
def dX:=L (a (k 15) z1) v4
def dY:=E (m 4 (a (s v0 v1) v2)) fi
def cf:=L v5 z1
def cg:=L z0 v7
def ch:=L fk (s (m 2 v3) v6)
def bE:=L (k 16) v8
def ci:=E v6 (s (a (m 2 v8) v7) v4)
def dZ:=E (m 4 (a fh v6)) fi
def e0:=L (s v4 v5) (m 2 (k 6))
def b1:=L v8 (a z1 (s v8 v9))
def r:=E v7 (s (a fo v8) v4)
def cB:=E fd fi
def cC:=L (m (-6) (k 16)) v14
def cj:=L (m 2 (a (k 6) z1)) fm
def e1:=L v3 (k 8)
def e3:=L z0 v3
def e4:=L (k 16) v4
def e5:=E v2 (s (a (m 2 v4) v3) v1)
def e6:=L (a (k 8) z1) v0
def e7:=L v1 (k 14)
def e8:=L (a (k 8) z1) v3
def A:=L v2 z0
def e9:=L (a (k 14) z1) v4
def ea:=L fm (m 2 (k 7))
def eb:=L (m 2 (a (k 7) z1)) fm
def db:=L v2 z1
def dc:=L (k 16) v5
def dd:=E v3 (s (a (m 2 v5) v4) v1)
def ec:=E (m 4 (a (s v0 v1) v3)) fi
def de:=E v4 z1
def df:=L (k 4) (s (m 2 v0) v3)
def ed:=L (s v1 v2) (m 2 (k 7))
def ck:=L (a v0 v1) v3
def ee:=L (a v2 z1) v4
def cE:=E v4 (s (a (m 2 v6) v5) v2)
def dg:=E v6 (k 16)
def ef:=E v1 z1
def eg:=E v5 z1
def eh:=L (m 2 (a (k 7) z1)) (s v2 v3)
def dh:=E (m 4 (a fh v6)) fp
def cF:=L (s v4 v5) fs
def ei:=L (a v0 v2) v5
def ej:=L (m 2 (a (k 5) z1)) (s v4 v5)
def ek:=L v4 (k 12)
def cl:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def cG:=E fd fp
def bn:=L (m (-3) (k 16)) v14
def cH:=L (a (k 12) z1) v4
def cI:=L fm (m 2 (k 6))
def U:=L z0 v10
def cm:=E v2 z1
def cn:=E v8 z1
def co:=L v5 z0
def el:=E fr fq
def em:=L v4 (k 10)
def en:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def di:=E (m 4 (a fh v6)) fq
def eo:=L v0 z0
def cp:=L (m 0 (k 16)) v14
def cq:=E fd fq
def cJ:=L (a (k 10) z1) v4
def cK:=L fm fs
def ep:=L v7 (k 21)
def er:=L ft v0
def es:=L (a (k 21) z1) v6
def et:=E (m 4 (a (s v0 v1) v3)) fq
def eu:=L (s v1 v2) fs
def bw:=L (m 2 (a (k 5) z1)) fm
def ev:=L v3 (k 10)
def ew:=L (a (k 10) z1) v3
def bx:=G (m 2 (s (m 3 v4) fo)) (a (m 3 (s v8 v0)) v6)
def bo:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bj:=E fd (m 6 (k 16))
def dj:=L (k 2) v10
def cL:=L (a v0 v1) z1
def dk:=L (k 16) v6
def dl:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def ey:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def ez:=L v2 (k 10)
def dm:=L fl fg
def dn:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def dp:=L v4 z1
def cr:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def cs:=E v5 (s (a (m 2 v7) v6) v3)
def ct:=E v7 (k 16)
def cM:=E fj (m 6 (k 16))
def dq:=L v1 z0
def dr:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def ds:=L v2 (k 13)
def dt:=L fg fl
def du:=L (a (k 13) z1) v3
def eA:=L v5 (a z1 (s v5 v6))
def dv:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def dw:=E v4 (s (a (m 2 v7) v5) v2)
def eB:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def eC:=L (s v5 v6) (m 2 z0)
def dx:=L (s v6 v7) v6
def cu:=L (a v0 v1) v4
def dy:=E v5 (s (a (m 2 v8) v6) v3)
def dz:=L (s (s (a (m 5 (a (a (s (m 8 v2) (m 4 v5)) v6) v4)) (m 35 v4)) (k 25)) (m 21 v0)) v9
def dA:=L (m 2 ft) (s v6 v7)
def eD:=L v9 (k 71)
def dB:=L v5 (k 22)
def dC:=L (a (k 22) z1) v4
def eE:=L v2 (k 12)
def eF:=L v3 z0
def eG:=L v3 z1
def eH:=L (s v5 v6) v5
def eI:=L (m 2 ft) (s v5 v6)
def eJ:=L (s v2 v3) fs
def eK:=L v0 (k 12)
def eL:=L ft v1
def eM:=L (m 2 (a (k 5) z1)) (s v0 v1)
def bp:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cv:=L fl z1
def eN:=L (s v4 v5) v4
def eO:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v4 v0)) v3)
def eP:=L (m 2 ft) (s v4 v5)
def eQ:=L v2 (k 11)
def dD:=L v4 z0
def eR:=L v1 z1
def eS:=L (a (k 11) z1) v0
def eT:=L (s v0 v1) fs
def dE:=L ft v6
def dF:=L fg z0
def cN:=L (m 7 (k 16)) fj
def dG:=L v2 (k 17)
def dH:=E fd (m 7 (k 16))
def dI:=L (a (k 17) z1) v3
def eU:=L v9 (k 231)
def eV:=L (m 8 (k 16)) fd
def eW:=E v16 ff
def eX:=L fd (m 15 (k 16))
def eY:=E fd (m 16 (k 16))
def eZ:=L (m 17 (k 16)) fd
def x:Int:=190699
def y:Int:=100000
def I:Int:=11357
def J:Int:=145344
def M:Int:=2999
def N:Int:=3129
def b5:Int:=260447
def b7:Int:=113570
def b8:Int:=174216
def ba:Int:=29990
def bb:Int:=31290
def bc:Int:=5970
def bf:Int:=436032
def bg:Int:=460466
def bh:Int:=580720
def bm:Int:=30241
def bs:Int:=18774
def bt:Int:=34071
def bu:Int:=381398
def bv:Int:=68142
def bB:Int:=100004
def bC:Int:=872064
def bK:Int:=1158818
def bL:Int:=1302235
def bM:Int:=151205
def bN:Int:=160478
def bO:Int:=199992
def bP:Int:=320956
def bU:=-14518
def bV:Int:=1453440
def bW:Int:=1614674
def bX:Int:=2906880
def bY:Int:=5208940
@[reducible] def c0:List FQ.C:=[p [f7,f8] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eK,eL,eM] [1,1,1],p [eR,eS,eT] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [e3,e4,e5,dY,e6,e7] [4,8,-4,1,4,8]]
@[reducible] def c3:List FQ.C:=[p [e,dK,dL,f0,f1] [4,4,4,1,4],p [e,dK,dL,f4,f5] [4,4,4,1,4],p [db,dc,dd,ec,de,df,ed] [10,12,-6,1,-6,2,10],p [db,dc,dd,et,eu,de,df] [10,12,-6,1,10,-6,2]]
@[reducible] def c4:List FQ.C:=[p [o,ck,ee,cE,dg,ef,eg,eh] [2,2,1,1,2,-2,1,2],p [cf,q,b9,e,ch,di,cF,es] [4,14,6,2,2,1,4,6],p [e,cL,g,dk,dl,cE,ey,ez] [3,3,5,6,1,-1,1,9],p [e,ck,dl,cE,dg,dC,eE,eF] [3,3,1,3,2,3,3,2],p [e,cL,eN,dk,ck,eO,eP,eQ] [3,2,3,4,1,1,3,6]]
@[reducible] def c5:List FQ.C:=[p [q,b9,V,e,cc,cd,d9,ce,dR] [14,6,1,2,2,2,5,-1,1],p [q,b9,V,e,cc,cd,d9,ce,dS] [14,6,1,2,2,2,5,-1,1],p [q,b9,V,e,cc,cd,ce,dT,dU] [14,6,6,2,2,12,-6,1,10],p [q,b9,V,e,cc,cd,ce,el,em] [14,6,6,2,2,12,-6,1,10],p [dp,cr,cs,ct,cM,dq,dr,ds] [14,4,12,8,-3,6,6,12],p [e,eA,ck,dv,dw,eB,eC] [3,1,3,1,2,2,1],p [eG,e,cL,eH,dv,dw,eI,dC,eJ] [3,3,3,1,1,2,1,2,4],p [e,cu,cr,cs,ct,cM,ds,dD] [12,12,4,12,8,-3,12,8],p [dp,cr,cs,ct,cN,dq,dr,dG] [14,4,12,8,3,6,6,12],p [e,cu,cr,cs,ct,cN,dG,dD] [12,12,4,12,8,3,12,8]]
@[reducible] def c6:List FQ.C:=[p [cf,q,b9,cg,e,ch,bE,ci,dZ,e0] [10,14,6,6,2,2,12,-6,1,10],p [cf,q,b9,cg,e,ch,bE,ci,dh,cF] [10,14,6,6,2,2,12,-6,1,10],p [q,cg,e,ch,bE,ei,ci,dh,ej,ek] [14,6,2,2,12,6,-6,1,6,16],p [cf,q,cg,e,bE,en,ci,di,cF,eo] [8,8,4,4,12,2,-6,1,10,8]]
@[reducible] def c7:List FQ.C:=[p [cw,e,dx,bE,cu,dy,cM,dz,dA,eD,dB] [19,21,45,80,21,-40,-10,1,45,1,100],p [cw,e,dx,bE,cu,dy,cN,dz,dA,eU,dB] [19,21,45,80,21,-40,10,1,45,1,100]]
@[reducible] def c8:List FQ.C:=[p [bi,h,o,q,bF,b,g,c,f,bH,bD,d8,z,da,e2] [1,I,4,54885,10,4,320913,J,4,30233,99990,-58062,N,597,M],p [bi,h,o,q,bF,g,c,f,bH,bD,d8,z,da,cD,b4] [1,I,4,54885,10,320913,J,4,30233,99990,-58062,N,597,4,M],p [bi,h,j,V,o,q,b,g,c,f,bH,bD,bq,b6,bd] [1,I,N,10,4,54905,4,320913,J,4,30233,y,bU,597,M],p [bi,h,j,V,o,q,g,c,f,bH,bD,bq,b6,cD,b4] [1,I,N,10,4,54905,320913,J,4,30233,y,bU,597,4,M],p [bi,h,j,o,q,cw,b,g,c,f,bH,bD,cO,be,w] [1,I,N,4,54885,10,4,320893,J,4,30223,y,bU,597,M],p [bi,h,j,o,q,cw,b,g,c,f,bH,bD,dJ,bk,w] [1,I,N,4,54885,10,4,320893,J,4,30223,y,14518,597,M],p [bi,h,j,o,e,l,b,g,c,f,cP,cQ,dM,cR,bl,f2] [12,136284,37548,822212,377716,377716,48,3125364,1744128,48,822164,66852,9863,7164,35988,740512],p [bi,h,j,D,bF,g,c,f,cP,cQ,f3,dM,cR,cD,b4] [4,45428,12516,399976,49336,1041788,581376,16,120916,350664,120932,64997,2388,16,11996],p [bi,h,j,D,o,e,l,b,g,c,f,cP,cQ,cR,cS,f6] [1,I,N,26125,51101,22768,22768,4,b5,J,4,51097,31696,597,M,53001]]
@[reducible] def c9:List FQ.C:=[p [d,j,D,bF,e,l,b,g,c,b2,f,W,B,i,cx,cS,bQ] [1,N,22764,31696,22768,22768,4,321939,J,61492,4,I,81482,52997,597,M,53001],p [d,j,D,q,b0,e,l,b,g,c,f,W,B,i,cT,cx,cS,bR] [10,bb,79028,167612,bu,bg,bg,40,2604470,bV,40,b7,517596,381358,37153,bc,ba,bu],p [d,j,D,e,l,b,g,c,b2,f,W,B,i,cT,cx,w,bQ] [3,9387,99988,y,y,12,807337,bf,25996,12,bt,307838,190687,1073,1791,8997,x],p [d,j,D,q,b0,e,l,b,g,c,f,W,B,i,cT,cx,w,bR] [10,bb,79028,167612,bu,bg,bg,40,2604470,bV,40,b7,517596,381358,67143,bc,ba,bu],p [d,j,D,e,l,b,g,c,b2,f,W,B,i,bq,bk,w,bQ] [3,9387,99988,y,y,12,807337,bf,25996,12,bt,307838,190687,6446,1791,8997,x],p [d,j,q,b9,b0,e,l,b,g,c,f,W,B,i,bq,bk,w,bR] [10,bb,167612,79028,bu,bg,bg,40,2604470,bV,40,b7,517596,302330,85053,bc,ba,bu],p [d,j,o,e,l,b,g,c,b2,f,i,bG,bq,bk,bS,dN,w] [3,9387,90711,y,y,12,907325,bf,125984,12,90699,x,6446,1791,117139,-34071,8997],p [d,j,o,e,l,b,g,c,b2,f,i,bG,bq,bk,cy,cz,w] [3,9387,90711,y,y,12,907325,bf,125984,12,90699,x,6446,1791,-105782,I,8997],p [d,j,D,e,l,b,g,c,b2,f,i,bq,bk,dO,cU,bQ,w] [3,9387,99988,y,y,12,807337,bf,25996,12,190687,6446,1791,273767,bt,x,8997],p [d,j,D,q,b0,e,l,b,g,c,f,i,bq,bk,dO,cU,bR,w] [10,bb,79028,167612,bu,bg,bg,40,2604470,bV,40,381358,85053,bc,404026,b7,bu,ba],p [d,D,e,l,b,g,c,b2,f,W,B,i,cV,cO,z,w,bQ] [3,99988,y,y,12,807337,bf,25996,12,bt,307838,190687,1791,1073,9387,8997,x],p [d,o,e,b,g,c,cW,f,W,B,i,f9,bG,fa,cV,z,w,bR] [1,38461,30592,4,327551,J,22368,4,I,36305,60825,30592,16089,1013,597,N,M,22368],p [d,j,o,b,g,c,b2,f,W,i,bG,cX,cY,cV,dJ,w] [1,N,135950,4,430062,J,169615,4,I,35946,24520,5713,y,597,16309,M],p [d,j,o,b,g,c,b2,f,W,i,bG,cX,cY,fb,b6,w] [1,N,135950,4,430062,J,169615,4,I,35946,24520,5713,y,14518,597,M],p [d,j,o,b,g,c,b2,f,W,i,bG,cX,cY,br,bk,w] [1,N,135950,4,430062,J,169615,4,I,35946,24520,5713,y,14518,597,M],p [d,h,o,bF,e,l,b,g,c,f,i,b3,bZ,t,fc,bT,dP] [6,bv,181422,255414,46509,46509,24,1562682,bC,24,181398,68353,296260,215262,bs,3582,17994],p [d,h,b9,e,l,b,g,c,f,i,dV,t,cO,z,dW,w,dX] [14,158998,10072,611130,611130,56,3646258,2034816,56,423262,433390,502278,102313,43806,8358,41986,1034392],p [d,h,j,q,e,l,b,g,c,b1,i,r,t,cB,cC,bI,cj,e1] [4,45428,12516,1024432,bP,bP,16,1041788,581376,16,562852,16,143540,-38315,2388,11996,441920,562884],p [d,h,j,o,b,g,c,f,t,cB,cC,bI,e8,A,e9,ea] [1,I,N,bB,4,b5,J,4,35877,10482,597,M,y,205561,60466,30233],p [d,h,j,V,o,e,l,b,g,c,b1,r,t,cB,cC,bI,A,eb] [1,I,N,93806,8,33332,33332,4,b5,J,4,4,35885,2148,597,M,72233,63573],p [d,h,e,l,b,g,c,f,cl,r,t,cG,z,bn,bl,cH,A,cI] [1,I,33336,33332,4,b5,J,4,2,-2,35873,2149,N,597,M,93798,72225,30235],p [d,h,V,o,e,l,b,g,c,b1,r,t,cG,z,bn,bl,A,cj] [1,I,93806,8,33332,33332,4,b5,J,4,4,35885,2148,N,597,M,72233,63573],p [d,h,b9,e,l,b,U,f,B,i,r,cG,z,bn,bl,cm,cn,co] [10,b7,79028,bg,bg,40,bV,40,404026,302330,-381398,85053,bb,bc,ba,-167612,-381398,302410],p [d,h,j,b,g,c,f,t,cp,cq,b4,cJ,cK,A,ep,er] [1,I,N,4,b5,J,4,35877,597,bU,M,160466,30233,205561,y,bB],p [d,h,j,q,e,l,b,g,c,b1,i,r,t,cq,cp,b4,bw,ev] [4,45428,12516,1024432,bP,bP,16,1041788,581376,16,562852,16,143540,-38315,2388,11996,441920,562884],p [d,h,j,V,o,b,g,c,f,t,cq,cp,b4,bw,ew,A] [1,I,N,60466,bB,4,b5,J,4,35877,10482,597,M,30233,y,205561],p [d,h,j,o,b,U,f,i,r,t,cq,cp,b4,bw,cm,cn,co] [1,I,N,360470,4,J,4,260466,y,235877,bU,597,M,230233,-54905,y,bm],p [d,h,V,b,cW,f,i,bx,r,bo,t,bj,z,b6,bd,A,dj] [3,bt,bN,12,bm,12,30229,100008,269783,30217,247165,-43554,9387,1791,8997,435345,bf],p [d,h,b0,b,U,c,f,r,t,bj,z,b6,bd,A,dm,cK,cJ] [2,22714,8,8,b5,bm,8,99996,271746,-29036,6258,1194,5998,311118,bB,260474,420928],p [d,h,V,o,b,U,c,b1,r,t,bj,z,b6,bd,A,dn,bw] [2,22714,120948,200008,8,b5,bm,8,bB,271762,-29036,6258,1194,5998,411122,99996,bN],p [d,h,o,b0,b,U,c,f,B,r,bj,z,b6,bd,A,dt,du] [16,181712,2083792,120932,64,2083576,241928,64,151560,-362796,318877,50064,9552,47984,3530840,241864,2204660],p [d,h,b,U,c,b1,r,bp,t,bj,z,b6,bd,A,cv,cH,cI] [10,b7,40,bL,bM,40,40,bO,bK,-145180,bb,bc,ba,2055570,40,1204836,702434]]
@[reducible] def c10:List FQ.C:=[p [d,h,V,o,b,U,c,b1,r,bp,t,bj,z,b6,bd,A,cj] [10,b7,1204716,80,40,bL,bM,40,40,bO,bK,-145180,bb,bc,ba,2055610,502402],p [d,h,b,U,c,b1,r,bp,t,bj,z,b6,bd,A,cv,dE,bw] [10,b7,40,bL,bM,40,40,bO,bK,-145180,bb,bc,ba,2055570,40,1204836,502402],p [d,h,V,o,b,U,c,b1,B,r,bj,z,b6,bd,A,dF,du] [2,22714,120948,200008,8,b5,bm,8,49194,-60474,51203,6258,1194,5998,411122,60482,bP],p [d,h,o,b,U,f,i,r,bo,t,bj,z,b6,bd,cm,cn,co] [3,bt,bN,12,bf,12,90699,69767,230233,247165,-43554,9387,1791,8997,-394948,69767,90723],p [d,h,j,V,b,cW,f,i,bx,r,bo,t,br,be,w,A,dj] [3,bt,9387,bN,12,bm,12,30229,100008,269783,30217,247165,43554,1791,8997,435345,bf],p [d,j,b0,b,U,c,f,W,r,t,br,be,w,A,dm,cK,cJ] [2,6258,8,8,b5,bm,8,22714,99996,249032,29036,1194,5998,311118,bB,260474,420928],p [d,h,j,V,o,b,U,c,b1,r,t,br,be,w,A,dn,bw] [2,22714,6258,120948,200008,8,b5,bm,8,bB,271762,29036,1194,5998,411122,99996,bN],p [d,h,j,o,b0,b,U,c,f,B,r,dH,be,w,A,dt,dI] [16,181712,50064,2083792,120932,64,2083576,241928,64,151560,-362796,318877,9552,47984,3530840,241864,2204660],p [d,h,j,b,U,c,b1,r,bp,t,br,be,w,A,cv,cH,cI] [10,b7,bb,40,bL,bM,40,40,bO,bK,145180,bc,ba,2055570,40,1204836,702434],p [d,h,j,V,o,b,U,c,b1,r,bp,t,br,be,w,A,cj] [10,b7,bb,1204716,80,40,bL,bM,40,40,bO,bK,145180,bc,ba,2055610,502402],p [d,h,j,b,U,c,b1,r,bp,t,br,be,w,A,cv,dE,bw] [10,b7,bb,40,bL,bM,40,40,bO,bK,145180,bc,ba,2055570,40,1204836,502402],p [d,h,j,V,o,b,U,c,b1,B,r,dH,be,w,A,dF,dI] [2,22714,6258,120948,200008,8,b5,bm,8,49194,-60474,51203,1194,5998,411122,60482,bP],p [d,h,j,o,b,U,f,i,r,bo,t,br,be,w,cm,cn,co] [3,bt,9387,bN,12,bf,12,90699,69767,230233,247165,43554,1791,8997,-394948,69767,90723],p [d,h,j,o,b,g,c,b1,i,bx,r,bo,bp,t,bk,eV,w] [12,136284,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,988660,7164,b8,35988],p [d,j,o,q,e,l,b,g,c,f,i,bx,cl,bo,eW,dN,bn,bl] [2,6258,29556,46604,104449,11695,8,520894,290688,8,122302,15459,46377,25784,-12796,-22714,1194,5998],p [d,j,D,q,e,l,b,g,c,f,i,cl,r,cy,cz,bn,bl,eX] [30,93870,237084,1647030,2525592,237204,120,7813410,4360320,120,2288268,1144194,-1144194,-1439218,b7,17910,89970,255159],p [d,V,o,e,l,b,g,c,f,i,bx,cl,cy,cz,bn,bl,eY,z] [18,6892,155976,1172097,27903,72,4688046,2616192,72,1300098,x,572097,-253294,bv,10746,53982,38676,56322],p [d,j,o,b,g,c,b1,i,bx,r,bo,bp,cy,cz,bn,bl,eZ] [12,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,897804,45428,7164,35988,b8],p [d,j,o,q,b0,e,l,b,g,c,f,W,i,bx,bo,cU,bn,bl] [2,6258,29556,227,46377,58072,58072,8,520894,290688,8,9918,75925,15459,25784,12796,1194,5998]]
@[reducible] def c11:List FQ.C:=[p [d,h,D,q,b0,e,l,b,g,c,f,B,i,b3,z,cZ,bz,d0,bI] [20,227140,158056,335224,762796,bh,bh,80,bY,bX,80,808052,762716,340212,62580,11940,x,x,59980],p [d,h,D,e,l,b,g,c,b2,f,B,i,b3,z,d0,cZ,bA,bI] [6,bv,199976,b8,b8,24,bW,bC,51992,24,547534,381374,25784,bs,x,3582,x,17994],p [d,h,D,e,l,b,g,c,b2,f,B,i,b3,z,cZ,bA,d0,bI] [6,bv,199976,b8,b8,24,bW,bC,51992,24,547534,381374,25784,bs,3582,x,x,17994],p [d,h,D,q,b0,e,l,b,g,c,f,B,i,b3,bJ,d1,bz,d2,b4] [20,227140,158056,335224,762796,bh,bh,80,bY,bX,80,808052,762716,340212,62580,11940,x,x,59980],p [d,h,D,e,l,b,g,c,b2,f,B,i,b3,d2,bJ,d1,bA,b4] [6,bv,199976,b8,b8,24,bW,bC,51992,24,547534,381374,25784,x,bs,3582,x,17994],p [d,h,D,e,l,b,g,c,b2,f,B,i,b3,bJ,d1,bA,d2,b4] [6,bv,199976,b8,b8,24,bW,bC,51992,24,547534,381374,25784,bs,3582,x,x,17994],p [d,h,D,q,b0,e,l,b,g,c,f,B,i,b3,bJ,bT,bz,d3,b4] [20,227140,158056,335224,762796,bh,bh,80,bY,bX,80,808052,762716,340212,62580,11940,x,x,59980],p [d,h,D,q,b0,e,l,b,g,c,f,B,i,b3,d3,bJ,bT,bz,b4] [20,227140,158056,335224,762796,bh,bh,80,bY,bX,80,808052,762716,340212,x,62580,11940,x,59980],p [d,h,D,e,l,b,g,c,b2,f,B,i,b3,bJ,bT,bA,d3,b4] [6,bv,199976,b8,b8,24,bW,bC,51992,24,547534,381374,25784,bs,3582,x,x,17994],p [d,h,o,b0,bF,e,l,b,g,c,f,i,b3,bZ,cA,t,bT,bz,dP] [6,bv,106326,75096,180318,84057,84057,24,1562682,bC,24,181398,80869,196132,bs,65070,3582,bs,17994]]
@[reducible] def c12:List FQ.C:=[p [d,D,q,b0,e,l,b,g,c,f,W,i,b3,z,cA,bS,ca,cb,bz,d6] [20,158056,335224,762796,bh,bh,80,bY,bX,80,227140,762716,340212,27661,34919,1035192,59980,11940,154879,35820],p [d,q,b9,b0,e,l,b,g,c,f,W,i,b3,cA,d5,bS,ca,cb,bz,d4] [14,212528,132768,500764,406504,406504,56,3646258,2034816,56,158998,423262,227084,41219,2587,768892,41986,8358,125191,27661],p [d,b0,d7,e,l,b,dQ,g,c,f,W,i,b3,bZ,d5,bS,ca,cb,bA,d6] [30,590400,61041,748998,748998,120,43170,7813410,4360320,120,340710,950160,325720,458899,93870,1164960,89970,17910,179940,147600],p [d,o,d7,e,l,b,g,c,f,W,i,b3,bZ,cA,bS,ca,cb,bA,d4] [15,126015,62199,311142,311142,60,3906705,2180160,60,170355,453495,64460,563756,46935,287280,44985,8955,136905,26865]]
end _F588_1
private theorem _k13:FQ.allOk 1 _F588_1.c0=true:=by decide +kernel
private theorem _k14:FQ.allOk 2 _F588_1.c1=true:=by decide +kernel
private theorem _k15:FQ.allOk 5 _F588_1.c2=true:=by decide +kernel
private theorem _k16:FQ.allOk 6 _F588_1.c3=true:=by decide +kernel
private theorem _k17:FQ.allOk 7 _F588_1.c4=true:=by decide +kernel
private theorem _k18:FQ.allOk 8 _F588_1.c5=true:=by decide +kernel
private theorem _k19:FQ.allOk 9 _F588_1.c6=true:=by decide +kernel
private theorem _k20:FQ.allOk 10 _F588_1.c7=true:=by decide +kernel
private theorem _k21:FQ.allOk 16 _F588_1.c8=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F588_1.c9=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F588_1.c10=true:=by decide +kernel
private theorem _k24:FQ.allOk 18 _F588_1.c11=true:=by decide +kernel
private theorem _k25:FQ.allOk 19 _F588_1.c12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_range_01:MixRules62 .psi 16 ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t2:=h.q.hv.1;have t4:=h.q.hc;have t5:=h.q.hL;have t6:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q7,j1,g0,y0⟩|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1⟩
  ·rcases compatibleZero67x0 (mix) q7 (by decide) with ⟨q1,q5,q9,j9⟩|⟨q1,q5,q9,j9,y1⟩
   ·exact FQ.g16 _k21 0 t4 t6 t2 h.q.hK h.cz un ut yn ezr erz q7 j1 y0 j9
   ·exact FQ.g16 _k21 1 t4 t6 t2 h.q.hK un ut yn ezr erz q7 j1 y0 j9 y1
  ·rcases compatibleZero67x1 (mix) q7 (by decide) with ⟨q1,q5⟩|⟨q1,q5,q9⟩
   ·exact FQ.g16 _k21 2 t4 t5 h.q.he.1 t6 t2 h.cz un ut yn ezr erz q7 j1 q5
   ·exact FQ.g16 _k21 3 t4 t5 h.q.he.1 t6 t2 un ut yn ezr erz q7 j1 q5 q9
  ·obtain ⟨q1,q5⟩:=compatibleZero67x2 (mix) q7 (by decide)
   exact FQ.g16 _k21 4 t4 t5 t6 t2 h.q.hr h.cz un ut yn ezr erz q7 j1 q5
  ·obtain ⟨q1,q5⟩:=compatibleZero67x3 (mix) q7 (by decide)
   exact FQ.g16 _k21 5 t4 t5 t6 t2 h.q.hr h.cz un ut yn ezr erz q7 j1 q5
  ·rcases compatibleZero67x4 (mix) q7 (by decide) with ⟨q1,q5,q9⟩|⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact _P fun z=>FQ.f6 _k16 0 t2 ez kwz q7 q0
    ·exact FQ.g16 _k21 6 t4 t5 t6 h.b0 h.so h.cz un ut yn ez kz q7 j1 q9 q0
   ·exact FQ.g16 _k21 7 t4 t5 h.q.he.2 h.q.hK un ut yn ez kz kwz q7 j1 q5 q9
   ·rcases splitGap53 h.q.hp (by decide) (3) with q0|q0
    ·exact _P fun z=>FQ.f6 _k16 1 t2 ez kwz q1 q0
    ·exact FQ.g16 _k21 8 t4 t5 h.q.he.2 t6 h.b0 h.so h.cz un ut yn ez kz j1 q5 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.he.2;have t2:=h.q.hv.1;have t5:=h.q.hL;have t6:=h.q.hi;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q7,j1⟩|⟨q7,j1⟩|⟨q7,j1,g0⟩|⟨q7,j1,g0⟩|⟨q7,j1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) q7 (by decide) with ⟨q1,q5⟩|⟨q1,q5,q9⟩
   ·rcases hf with q0|q0
    ·exact FQ.g17 _k22 0 t5 t1 h.q.hK w6 w7 w3 un ut uv yn cm hg ie j1 q5 q0
    ·exact FQ.g17 _k22 1 t5 t1 t2 h.q.ha w6 w7 w3 un ut yn cm hg ie q7 j1 q5 q0
   ·rcases hf with q0|q0
    ·exact FQ.g17 _k22 2 t5 t1 w6 w7 w3 un ut uv yn cm hg ie q7 j1 q9 q0
    ·exact FQ.g17 _k22 3 t5 t1 t2 h.q.ha w6 w7 w3 un ut yn cm hg ie q7 j1 q9 q0
  ·rcases h.far1 hg more q7 with q1|q1
   ·obtain ⟨q0,j7,g1⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
    rcases hf with q2|q2
    ·exact FQ.g17 _k22 4 t5 t1 w6 w7 w3 un ut uv yn cm hg ie q7 j1 g1 q2
    ·exact FQ.g17 _k22 5 t5 t2 h.q.hv.2 h.q.ha w6 w7 w3 un ut yn cm hg ie q7 j1 g1 q2
   ·rcases h.bucket hg with q0|⟨q0,j7⟩|⟨q0,j7⟩|⟨q0,j7⟩
    ·exact _P fun z=>FQ.f1 _k13 0 q1 q0
    ·obtain ⟨q2,q6,q8⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
     exact FQ.g17 _k22 6 t5 t6 w6 w7 w3 un ut uv yn ie gr q7 j1 q1 j7 q8
    ·obtain ⟨q2,q6,q8⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
     exact FQ.g17 _k22 7 t5 t6 w6 w7 w3 un ut uv yn ie gr q7 j1 q0 j7 q8
    ·rcases hf with q2|q2
     ·obtain ⟨q4,g2,g3⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
      exact FQ.g17 _k22 8 t5 t1 w6 w7 w3 un ut uv yn ie q7 j1 q0 j7 q2 g3
     ·obtain ⟨q4,g2,g3⟩:=compatibleFar67x1 (costs53 mix hp) q7 (by decide)
      exact FQ.g17 _k22 9 t5 t1 t2 h.q.ha w6 w7 w3 un ut yn ie q7 j1 q0 j7 q2 g3
  ·rcases compatibleFar67x2 (costs53 mix hp) q7 (by decide) with ⟨q1,q5,q9⟩|⟨q1,q5⟩
   ·rcases hf with q0|q0
    ·exact FQ.g17 _k22 10 t1 w6 w7 w3 un ut uv yn cm hg ie g0 q1 q5 q9 q0
    ·exact FQ.g17 _k22 11 t6 w6 w3 un ut av yn cm hg ie ef gr q7 g0 q5 q9 q0
   ·exact FQ.g17 _k22 12 t5 t6 w3 un ut uv yn cm ie gr her hw g0 q1 q5
  ·obtain ⟨q1,q5⟩:=compatibleFar67x3 (costs53 mix hp) q7 (by decide)
   exact FQ.g17 _k22 13 t5 t6 w3 un ut uv yn cm ie gr her hw q7 g0 q5
  ·obtain ⟨q1,q5⟩:=compatibleFar67x4 (costs53 mix hp) q7 (by decide)
   exact FQ.g17 _k22 14 t5 t6 w3 un ut uv yn cm ie gr her hw q7 j1 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t1:=h.q.he.2;have t2:=h.q.hv.1;have t4:=h.q.hc;have t6:=h.q.hi;have t8:=h.q.ha;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn2 q3
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g18 _k24 0 t4 t1 t2 t8 w6 w7 w3 un ut yn hg ie hs hL wax1 q1 q2 q6
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g18 _k24 1 t4 t1 w6 w7 w3 un ut uv yn hg ie hs hL wax0 wax1 q0 q6
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g18 _k24 2 t4 t1 w6 w7 w3 un ut uv yn hg ie hs hL wax1 q1 q2 q6
     ·obtain ⟨q2,q6⟩:=eqn2
      exact FQ.g18 _k24 2 t4 t1 w6 w7 w3 un ut uv yn hg ie hs hL wax1 q1 q2 q6
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 3 t4 t1 t2 t8 w6 w7 w3 un ut yn hg ie hs wax1 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 4 t4 t1 w6 w7 w3 un ut uv yn hg ie hs wax0 wax1 wax3 q0 j3
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 5 t4 t1 w6 w7 w3 un ut uv yn hg ie hs wax1 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 5 t4 t1 w6 w7 w3 un ut uv yn hg ie hs wax1 wax3 q1 q2 j3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 6 t4 t1 t2 t8 w6 w7 w3 un ut yn hg ie hs wax1 wax3 q1 q2 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 6 t4 t1 t2 t8 w6 w7 w3 un ut yn hg ie hs wax1 wax3 q1 q2 j3
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 7 t4 t1 t2 t8 w6 w7 w3 un ut yn hg ie hs wax0 wax1 wax3 q0 j3
     ·obtain ⟨q2,q6,q8,j3⟩:=eqn2
      exact FQ.g18 _k24 8 t4 t1 w6 w7 w3 un ut uv yn hg ie hs wax1 wax3 q1 q2 j3
   ·rcases nu2 with q1|q1
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g18 _k24 9 t4 t6 t8 h.q.hK w6 w7 w3 un ut yn ie hs rv lmu2 q3 wax2 q1 q8
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g18 _k24 9 t4 t6 t8 h.q.hK w6 w7 w3 un ut yn ie hs rv lmu2 q3 wax2 q1 q8
    ·rcases nu with q0|q0
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g18 _k24 9 t4 t6 t8 h.q.hK w6 w7 w3 un ut yn ie hs rv lmu q3 wax2 q0 q8
     ·obtain ⟨q2,q6,q8⟩:=eqn2
      exact FQ.g17 _k22 15 t4 t6 h.q.hK w6 w7 w3 un ut yn ie hs rv q3 wax0 wax2 q8
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k25 0 t1 t2 t8 w6 w7 w3 un ut yn cm ie hs hL lmu2 q3 y2 y q1 q0
    ·exact FQ.g19 _k25 1 t2 h.q.hv.2 t8 w6 w7 w3 un ut yn cm ie hs lmu2 lmu q3 y2 y q1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k25 2 t8 h.q.hs w6 w7 w3 re un ut yn cm ie hs rv lmu q3 y2 y q1 q0
    ·exact FQ.g19 _k25 3 t6 h.q.hs w6 w7 w3 un ut yn cm ie hs rv lmu2 q3 y2 y q1 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o6:=h.pay.pole.1;have t0:=h.q.he.1;have t1:=h.q.he.2;have t2:=h.q.hv.1;have t3:=h.q.hv.2;have t4:=h.q.hc;have t5:=h.q.hL;have t6:=h.q.hi;have t8:=h.q.ha;have w3:=h.cz;have w6:=h.b0;have w7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,j8⟩|⟨q3,j8⟩|⟨q3,j8⟩
  ·have extra:=mainY q3
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k18 0 t2 t3 t8 w6 w7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k18 1 t2 t3 t8 w6 w7 hg hw high.eq wax0
   ·obtain ⟨q1,q5,q9⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with q0|q0
    ·exact _P fun z=>FQ.f8 _k18 2 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·exact FQ.g17 _k22 16 t4 t3 w6 w7 w3 un ut yn ie hw q3 wax0 wax1 wax2 q9 q0
   ·obtain ⟨q1,q5⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·exact _P fun z=>FQ.f9 _k19 0 t1 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·rcases step53 k (8) with q2|q2
     ·exact FQ.g17 _k22 17 t4 t5 t2 w6 w7 w3 un ut ay ie high.eq q3 wax0 wax1 q5 q0 q2
     ·rcases h.vCases with q4|⟨q4,g2,g3,g9,y3,g4⟩
      ·rcases step53 r (14) with j0|j0
       ·exact _P fun z=>FQ.f5 _k15 0 t8 hg high.eq wax0 q2 j0
       ·rcases splitGap53 h.q.hp (by decide) (7) with j2|j2
        ·exact FQ.g17 _k22 18 t4 t5 t6 w3 un ut yn q3 wax0 wax1 q5 q2 q4 j0 j2
        ·exact FQ.g17 _k22 19 t4 t5 t0 t6 w6 w7 w3 un ut ay high.eq q3 wax0 wax1 q5 q4 j2
      ·rcases splitGap53 h.q.hp (by decide) (7) with j0|j0
       ·exact _P fun z=>FQ.f6 _k16 2 t1 hg high.eq wax0 g2 g9 j0
       ·exact _P fun z=>FQ.f7 _k17 0 t6 ie hw high.eq q3 q4 g2 j0
   ·obtain ⟨q1,q5,q9,j9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·exact _P fun z=>FQ.f9 _k19 1 t1 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·rcases step53 r (12) with q2|q2
     ·exact _P fun z=>FQ.f9 _k19 2 t2 t8 w6 w7 hg ie high.eq wax0 q0 q2
     ·rcases h.vCases with q4|⟨q4,g2,g3,g9,y3,g4⟩
      ·rcases splitGap53 h.q.hp (by decide) (6) with j0|j0
       ·exact FQ.g17 _k22 20 t4 w6 w7 w3 un ut yn la high.eq q3 wax0 wax1 wax3 j9 q2 q4 j0
       ·exact FQ.g17 _k22 21 t4 t0 t6 w6 w7 w3 un ut ay high.eq q3 wax0 wax1 wax3 j9 q4 j0
      ·exact FQ.g17 _k22 22 t4 t3 w6 w7 w3 o6 yn hg ie high.eq wax0 wax1 wax3 j9 q4 g2 g4
   ·obtain ⟨q1,q5,q9⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with q0|q0
    ·exact _P fun z=>FQ.f8 _k18 3 t2 t3 t8 w6 w7 hg high.eq wax0 q0
    ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
     ·rcases h.vCases with q4|⟨q4,g2,g3,g9,y3,g4⟩
      ·rcases step53 w (21) with j0|j0
       ·rcases step53 i (0) with j2|j2
        ·exact _P fun z=>FQ.f9 _k19 3 t1 t2 t8 w6 hg la high.eq wax0 q2 j2
        ·exact FQ.g17 _k22 23 t4 t5 w3 un ut yn q3 wax2 q1 q9 q0 q2 q4 j0 j2
       ·exact _P fun z=>FQ.f7 _k17 1 t1 t2 t3 w6 w7 wax0 q2 j0
      ·exact _P fun z=>FQ.f6 _k16 3 t1 hg high.eq wax0 q2 g2 g9
     ·rcases step53 k (10) with q4|q4
      ·exact FQ.g17 _k22 24 t4 t5 t2 w6 w7 w3 un ut ay ie high.eq q3 wax0 wax2 q9 q2 q4
      ·rcases h.vCases with j0|⟨j0,g5,o3,o4,o5,y9⟩
       ·exact FQ.g17 _k22 25 t4 t5 t0 t6 w3 un ut yn q3 wax0 wax2 q9 q2 q4 j0
       ·exact FQ.g17 _k22 26 t4 t5 t6 w3 o6 yn ie high.eq q3 wax0 wax2 q9 q2 j0 g5 y9
   ·obtain ⟨q1,q5,q9,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with q0|⟨q0,j7,g1,y5,y6,g6⟩
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g7⟩|⟨q2,q6,q8,j3,g7⟩
     ·exact FQ.g17 _k22 27 t4 t0 w3 av yn ie lm high.eq high.w2 q3 wax0 wax1 wax2 q9 q0 q2
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·rcases step53 r (10) with j0|j0
       ·exact _P fun z=>FQ.f7 _k17 2 t2 t3 t8 hg lm high.eq q6 j0
       ·exact FQ.g17 _k22 28 t4 t8 w3 o6 ut yn high.eq q3 wax0 wax1 wax2 q9 q0 q8 q4 j0
      ·exact FQ.g17 _k22 29 t4 t0 t6 w3 o6 ut ay high.eq q3 wax0 wax1 wax2 q9 q0 q6 q4
     ·rcases step53 k (13) with q4|q4
      ·exact _P fun z=>FQ.f8 _k18 4 t1 lm high.eq q3 wax0 q0 q6 q4
      ·exact FQ.g17 _k22 30 t4 t6 t8 w3 o6 ut yn hg high.eq wax0 wax1 wax2 q9 q0 q8 q4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f8 _k18 5 t2 ay ie lm high.eq q6 q4
      ·rcases step53 p (71) with j0|j0
       ·rcases step53 w (22) with j2|j2
        ·exact _P fun z=>FQ.f10 _k20 0 t0 t2 ya hg ie high.eq wax0 j3 q4 j0 j2
        ·rcases step53 r (12) with j5|j5
         ·rcases step53 e (0) with j4|j4
          ·exact _P fun z=>FQ.f7 _k17 3 t2 ie lm high.eq q3 j2 j5 j4
          ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
           ·exact _P fun z=>FQ.f8 _k18 6 t1 t2 t3 ya lm high.eq q4 j2 j6
           ·exact _P fun z=>FQ.f2 _k14 0 j5 j4 j6
         ·rcases splitGap53 h.q.hp (by decide) (6) with j4|j4
          ·exact FQ.g17 _k22 31 t4 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 q8 j5 j4
          ·exact FQ.g17 _k23 0 t4 t0 t6 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 j4
       ·rcases step53 r (11) with j2|j2
        ·exact _P fun z=>FQ.f7 _k17 4 t2 t3 ya hg ie lm q4 j2
        ·rcases step53 k (13) with j5|j5
         ·rcases step53 e (0) with j4|j4
          ·exact _P fun z=>FQ.f8 _k18 7 t2 ie lm high.eq q3 wax0 j5 j4
          ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
           ·exact _P fun z=>FQ.f2 _k14 1 t1 j2 j6
           ·exact FQ.g17 _k23 1 t4 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 q8 j4 j6
         ·exact FQ.g17 _k23 2 t4 t0 t6 w3 o6 ut ay hg high.eq wax0 wax1 wax2 q9 q0 q6 j5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f8 _k18 5 t2 ay ie lm high.eq q6 q4
      ·rcases step53 p (71) with j0|j0
       ·rcases step53 w (22) with j2|j2
        ·exact _P fun z=>FQ.f10 _k20 0 t0 t2 ya hg ie high.eq wax0 j3 q4 j0 j2
        ·rcases step53 r (12) with j5|j5
         ·rcases step53 e (0) with j4|j4
          ·exact _P fun z=>FQ.f7 _k17 3 t2 ie lm high.eq q3 j2 j5 j4
          ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
           ·exact _P fun z=>FQ.f8 _k18 6 t1 t2 t3 ya lm high.eq q4 j2 j6
           ·exact _P fun z=>FQ.f2 _k14 0 j5 j4 j6
         ·rcases splitGap53 h.q.hp (by decide) (6) with j4|j4
          ·exact FQ.g17 _k22 31 t4 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 q8 j5 j4
          ·exact FQ.g17 _k23 0 t4 t0 t6 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 j4
       ·rcases step53 r (11) with j2|j2
        ·exact _P fun z=>FQ.f7 _k17 4 t2 t3 ya hg ie lm q4 j2
        ·rcases step53 k (13) with j5|j5
         ·rcases step53 e (0) with j4|j4
          ·exact _P fun z=>FQ.f8 _k18 7 t2 ie lm high.eq q3 wax0 j5 j4
          ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
           ·exact _P fun z=>FQ.f2 _k14 1 t1 j2 j6
           ·exact FQ.g17 _k23 1 t4 w3 o6 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q9 q0 q8 j4 j6
         ·exact FQ.g17 _k23 2 t4 t0 t6 w3 o6 ut ay hg high.eq wax0 wax1 wax2 q9 q0 q6 j5
    ·exact FQ.g17 _k23 3 t4 t6 w3 o6 yn ie high.eq high.w2 q3 wax0 wax1 wax2 q9 q0 j7 g6
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with q0|⟨q0,j7,g1,y5,y6,g6⟩
     ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3⟩|⟨q2,q6,q8,j3,g7⟩|⟨q2,q6,q8,j3,g7⟩
      ·exact FQ.g17 _k23 4 t4 t5 t0 w3 av yn ie lm high.eq high.w2 q3 wax0 y7 q5 q0 q2
      ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
       ·rcases step53 r (10) with j0|j0
        ·exact _P fun z=>FQ.f7 _k17 2 t2 t3 t8 hg lm high.eq q6 j0
        ·exact FQ.g17 _k23 5 t5 t8 w3 o6 ut yn cm high.eq q3 wax0 y7 q5 q0 q8 q4 j0
       ·exact FQ.g17 _k23 6 t4 t5 t0 t6 w3 o6 ut ay high.eq q3 wax0 y7 q5 q0 q6 q4
      ·rcases step53 k (17) with q4|q4
       ·exact _P fun z=>FQ.f8 _k18 8 t1 lm high.eq q3 wax0 q0 q6 q4
       ·exact FQ.g17 _k23 7 t4 t5 t6 t8 w3 o6 ut yn hg high.eq eq7 y7 q5 q0 q8 q4
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·exact _P fun z=>FQ.f8 _k18 5 t2 ay ie lm high.eq q6 q4
       ·rcases step53 p (231) with j0|j0
        ·rcases step53 w (22) with j2|j2
         ·exact _P fun z=>FQ.f10 _k20 1 t0 t2 ya hg ie high.eq wax0 j3 q4 j0 j2
         ·rcases step53 r (12) with j5|j5
          ·rcases step53 e (0) with j4|j4
           ·exact _P fun z=>FQ.f7 _k17 3 t2 ie lm high.eq q3 j2 j5 j4
           ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
            ·exact _P fun z=>FQ.f8 _k18 6 t1 t2 t3 ya lm high.eq q4 j2 j6
            ·exact _P fun z=>FQ.f2 _k14 0 j5 j4 j6
          ·rcases splitGap53 h.q.hp (by decide) (6) with j4|j4
           ·exact FQ.g17 _k23 8 t4 t5 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 q8 j5 j4
           ·exact FQ.g17 _k23 9 t4 t5 t0 t6 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 j4
        ·rcases step53 r (11) with j2|j2
         ·exact _P fun z=>FQ.f7 _k17 4 t2 t3 ya hg ie lm q4 j2
         ·rcases step53 k (17) with j5|j5
          ·rcases step53 e (0) with j4|j4
           ·exact _P fun z=>FQ.f8 _k18 9 t2 ie lm high.eq q3 wax0 j5 j4
           ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
            ·exact _P fun z=>FQ.f2 _k14 1 t1 j2 j6
            ·exact FQ.g17 _k23 10 t4 t5 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 q8 j4 j6
          ·exact FQ.g17 _k23 11 t4 t5 t0 t6 w3 o6 ut ay hg high.eq eq7 y7 q5 q0 q6 j5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
       ·exact _P fun z=>FQ.f8 _k18 5 t2 ay ie lm high.eq q6 q4
       ·rcases step53 p (231) with j0|j0
        ·rcases step53 w (22) with j2|j2
         ·exact _P fun z=>FQ.f10 _k20 1 t0 t2 ya hg ie high.eq wax0 j3 q4 j0 j2
         ·rcases step53 r (12) with j5|j5
          ·rcases step53 e (0) with j4|j4
           ·exact _P fun z=>FQ.f7 _k17 3 t2 ie lm high.eq q3 j2 j5 j4
           ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
            ·exact _P fun z=>FQ.f8 _k18 6 t1 t2 t3 ya lm high.eq q4 j2 j6
            ·exact _P fun z=>FQ.f2 _k14 0 j5 j4 j6
          ·rcases splitGap53 h.q.hp (by decide) (6) with j4|j4
           ·exact FQ.g17 _k23 8 t4 t5 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 q8 j5 j4
           ·exact FQ.g17 _k23 9 t4 t5 t0 t6 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 j4
        ·rcases step53 r (11) with j2|j2
         ·exact _P fun z=>FQ.f7 _k17 4 t2 t3 ya hg ie lm q4 j2
         ·rcases step53 k (17) with j5|j5
          ·rcases step53 e (0) with j4|j4
           ·exact _P fun z=>FQ.f8 _k18 9 t2 ie lm high.eq q3 wax0 j5 j4
           ·rcases splitGap53 h.q.hp (by decide) (5) with j6|j6
            ·exact _P fun z=>FQ.f2 _k14 1 t1 j2 j6
            ·exact FQ.g17 _k23 10 t4 t5 w3 o6 ut ay high.eq high.w5 q3 wax0 y7 q5 q0 q8 j4 j6
          ·exact FQ.g17 _k23 11 t4 t5 t0 t6 w3 o6 ut ay hg high.eq eq7 y7 q5 q0 q6 j5
     ·exact FQ.g17 _k23 12 t4 t5 t6 w3 o6 yn ie high.eq high.w2 q3 wax0 y7 q5 q0 j7 g6
    ·obtain ⟨q1,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact FQ.g17 _k23 13 t4 t5 t6 w3 un ut ay ie lm high.eq high.w2 high.w5 q3 wax1 ge8 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k23 14 t5 t6 t2 w6 w7 w3 un ut yn ie lm la high.w2 q3 j8 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q3 with q1|⟨q1,q5,q9⟩|q1
   ·exact FQ.g17 _k23 15 t5 t1 t2 w6 w7 w3 un ut yn ie la high.eq q3 j8 y y2 q1
   ·exact FQ.g17 _k23 16 t0 t6 w6 w7 w3 un ut yn ie lm la q3 j8 y y2 q1 q5
   ·exact FQ.g17 _k23 17 t5 t6 w3 un ut ay ie lm high.eq high.w2 high.w5 q3 j8 y y2 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k23 18 t5 t6 t2 t8 w6 w7 w3 un ut yn cm ie lm high.w2 j8 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_range_01

import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x49gen71s0r13
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsCompactGate64b71
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F130_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def eV:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)
def eW:=m 4 (a (s v3 v4) v7)
def eX:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def eY:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 15 v6)) (m 42 v0)
def eZ:=a (a (a (a (a (a (a (m 65139364 (s v0 v1)) (m 63775727 v1)) (m (-61212909) v2)) (m 13077904 v3)) (m 36938096 (s v4 v5))) (m (-50000000) v6)) (m (-16088039) (s v7 v5))) (m 5399506 v8)
def f0:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def f1:=s (m 8 v3) (m 4 v7)
def f2:=m 2 (k 64)
def f3:=s (a (m 3 v6) v2) (m 2 v0)
def f4:=m 3 (k 64)
def f5:=m 4 (a (s v4 v7) v5)
def f6:=m 2 v11
def f7:=s v4 v6
def dt:=L v0 z0
def du:=L (k 2) v0
def eg:=L (a (s v0 (m 2 v1)) z1) v2
def et:=L v2 (s v0 (m 2 v1))
def cJ:=L v0 z1
def w:=L z0 v1
def eJ:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def eM:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def eS:=E v4 z1
def dj:=E v5 z1
def b:=L z0 v0
def dw:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def dB:=L (a v2 v0) v5
def dF:=E (m 4 (a (s v3 v6) v4)) f4
def dK:=L (a (k 57) z1) v6
def d1:=L v3 (k 35)
def cE:=L v5 z0
def bW:=L (a v1 v0) z1
def i:=L z0 v2
def dc:=L (k 64) v3
def eh:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def el:=E v6 (s (a (m 2 v3) v2) v4)
def em:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def en:=L v4 (k 42)
def eo:=L (a v1 v2) z1
def ep:=E v4 (s (a (m 2 v3) v5) v6)
def er:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def es:=L (s v6 v0) (m 2 (k 21))
def cI:=E v2 z1
def ct:=L z0 v3
def cu:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def cv:=L (k 64) v6
def dd:=L (a v7 z1) v5
def cw:=E v5 (s (a (m 2 v6) v2) v7)
def eu:=E f5 (m 0 (k 64))
def ev:=E f5 (m 1 (k 64))
def ew:=E f5 (m 4 (k 64))
def ey:=L v4 (k 37)
def ez:=E f5 (m 5 (k 64))
def eA:=L v7 (k 44)
def eB:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def eC:=E v5 (s (a (m 2 v2) v3) v1)
def eD:=E v2 (k 64)
def eE:=L (m 7 (k 64)) (m 4 (a (s v6 v1) v5))
def eF:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def eG:=L v7 z0
def eH:=L v6 (k 69)
def y:=T (a (a (a (a (a eZ (m 909591 v9)) (m 60427028 v10)) (m 100 v11)) (m 1513831 v12)) (m 1043618 v13)) z0
def d:=L z0 v8
def f:=L v1 v0
def z:=L z0 v11
def t:=L z0 v9
def c:=L z0 v10
def bg:=L z0 v5
def cK:=L (a v6 v5) (a v4 v0)
def bh:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def D:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def de:=L z0 (a (a v3 v7) v0)
def eI:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bH:=L z0 v13
def B:=L (m (-2) (k 64)) v12
def j:=L z0 v6
def b3:=L z0 v4
def e:=L (m 2 v5) v10
def df:=L (s (m 5 (s (s f1 (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bn:=L (a (a v6 v0) v2) z1
def eK:=L f4 eW
def eL:=L (m (-12) (k 64)) v13
def bI:=L v6 z1
def eN:=L (m 2 v2) (a v3 v0)
def eO:=L eW (n (k 64))
def eP:=L (m 3 eW) v13
def eQ:=L (s (m 2 v7) (m 2 v0)) v14
def W:=E eW (k 64)
def b1:=L (m (-4) (k 64)) v13
def eR:=L (a (a f1 v14) v6) (s (a (k 34) (m 31 v0)) z1)
def bc:=L (a v0 v2) z1
def bX:=L z0 v14
def cL:=L (a v2 (m 3 v5)) v14
def bJ:=L (k 2) v10
def cM:=L (a (s (m 5 (a (a f1 v14) v6)) (m 18 v10)) (m 10 v5)) v9
def b7:=L v14 (a (a (m 2 v4) v0) z1)
def cN:=L (a v2 v5) z1
def eT:=L (s (a (s (m 5 (a (a f1 v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def dg:=L v3 (s v14 (m 2 v7))
def dh:=L (s eX (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def eU:=L v7 (a v4 v0)
def cO:=L z0 (a eV (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def di:=L z0 (a eV (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dk:=L (s eX (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def cP:=L z0 (a eV (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def dl:=L z0 (a (m 6 eV) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dm:=L z0 (a (m 12 eV) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def cx:=L v14 (m 2 v4)
def dn:=L v6 v4
def dp:=L (a v4 (m 2 v7)) (m 2 v14)
def dq:=L (s eX (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def dr:=L (s eX (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ds:=L (s eX (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bj:=E eW f2
def bu:=L (m (-8) (k 64)) v13
def h:=T (a (a (a (a (a (a (a eZ (m 66301602 v6)) (m 909591 v9)) (m 60427028 v10)) (m (-13928056) v11)) (m 100 v12)) (m 1513831 v13)) (m 1043618 v14)) z0
def A:=L (m (-2) (k 64)) v13
def M:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def dv:=L v5 (a v3 v0)
def ba:=L (s v11 (k 64)) v8
def b2:=L (k 64) v11
def N:=L (a v0 v2) v6
def cR:=L (a (m (-12) (k 64)) (m 3 eW)) v14
def dx:=L (s f6 v0) v4
def bU:=L v11 v4
def ck:=L (a (k 64) v6) v4
def bv:=L (m (-12) (k 64)) v14
def cC:=L f2 v11
def dy:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dz:=L f2 eW
def dA:=L (s (m 3 eW) (m 15 (k 64))) v14
def cS:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def be:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def cT:=L (m 2 v2) v4
def b0:=E v11 (k 64)
def dC:=L f4 v13
def cD:=L (m 9 (k 64)) v14
def cl:=E eW f4
def cm:=L (m (-6) (k 64)) v14
def cU:=L (a (k 57) z1) v4
def dD:=L (a z0 z1) v6
def bG:=L v2 z0
def dE:=L (a (k 35) z1) v3
def cV:=E eW (m 5 (k 64))
def cW:=L (m 0 (k 64)) v14
def dG:=L (m 2 (a (k 22) z1)) f7
def b9:=L z0 v15
def dH:=L eW z0
def dI:=L (a f6 v15) (a v7 v4)
def cn:=L (a (a (s (s f1 (k 34)) (m 31 v0)) v15) v6) v9
def b6:=L (a v2 (m 3 v5)) v15
def cX:=L v7 v4
def dJ:=L (m 5 (k 64)) eW
def dL:=L (m (-4) (k 64)) v14
def bk:=L (m 7 (k 64)) eW
def bf:=L (n (k 64)) v13
def dM:=L v15 (k 64)
def cY:=L (m (-5) (k 64)) v14
def co:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def dN:=L v15 f2
def cZ:=L f2 v14
def dO:=L v15 f4
def d0:=L (k 64) v13
def dP:=L (s v15 f2) v13
def dQ:=L (a (m (-3) (k 64)) (m 3 v15)) v14
def dR:=L (a v4 z1) v7
def U:=E v7 (s (a f6 v15) v4)
def dS:=L (m (-9) (k 64)) v14
def dT:=L v4 (k 57)
def d2:=E v15 z1
def d3:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def bV:=E eW (m 4 (k 64))
def bb:=L (m (-3) (k 64)) v14
def dU:=L f7 (m 2 (k 25))
def dV:=L (a (k 37) z1) v3
def d4:=L (m 2 (a (k 25) z1)) f7
def d5:=L v15 z1
def d6:=L (k 2) v15
def d7:=L f0 f3
def bl:=G (m 2 (s (m 3 v4) f6)) (a (m 3 (s v15 v0)) v6)
def bw:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bm:=L (m (-8) (k 64)) v14
def d8:=L (a (s (m 5 (a (a f1 v15) v6)) (m 18 v10)) (m 10 v5)) v9
def dW:=L f3 f0
def cp:=L (s (s (s eY (k 31)) (m 15 v15)) (m 20 f0)) (m 2 v9)
def dX:=L f7 (m 2 (k 21))
def dY:=L (a (k 42) z1) v4
def cq:=L (m 2 (a (k 21) z1)) f7
def cF:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def dZ:=L (s (s (s eY (k 21)) (m 15 v15)) (m 20 f0)) (m 2 v9)
def e0:=L (s (s (s eY (k 21)) (m 15 v15)) (m 20 f3)) (m 2 v9)
def e1:=E eW (m 7 (k 64))
def d9:=L (s (s (s eY (k 31)) (m 15 v15)) (m 20 f3)) (m 2 v9)
def e2:=L (a (k 69) z1) v3
def da:=L f0 z0
def db:=L (s (s (a (m 5 (a (a f1 v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cr:=L (m 8 (k 64)) eW
def e3:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def e4:=E v11 f2
def e5:=E v8 v11
def cG:=E v11 f4
def cH:=L f6 (m 3 v8)
def e6:=L eW (m 15 (k 64))
def e7:=E eW (m 16 (k 64))
def e8:=L (m 17 (k 64)) eW
def e9:=L (m 4 (k 64)) v8
def ea:=L v16 (k 64)
def cs:=L (m 4 (s (s (a v15 f6) v7) v4)) v16
def eb:=L v16 f2
def ec:=L v16 f4
def ed:=L (s v16 f2) v13
def ee:=L (a (m (-3) (k 64)) (m 3 v16)) v14
def ef:=L z0 (s v15 v16)
def ei:=L (s v15 v16) v15
def ej:=L f7 (m 2 (k 22))
def ek:=L (a (k 44) z1) v4
def l:Int:=10799012
def o:Int:=200
def q:Int:=2087236
def r:Int:=3027662
def x:Int:=909591
def I:Int:=20850057
def J:Int:=2727274
def V:Int:=100003999
def b4:Int:=1819182
def b5:Int:=9095910
def b8:=-15634862
def bd:Int:=41700114
def bi:Int:=53995060
def bo:Int:=1043618
def bp:Int:=10436180
def bq:Int:=1513831
def br:Int:=163016020
def bs:Int:=5316474
def bt:Int:=5399506
def bx:Int:=1363637
def bz:Int:=15138310
def bA:Int:=21598024
def bB:Int:=30572038
def bC:Int:=4174472
def bD:Int:=45858057
def bE:Int:=5454548
def bF:Int:=6055324
def bK:Int:=12110648
def bL:Int:=176301982
def bM:Int:=23508294
def bN:Int:=32603204
def bO:Int:=3729016
def bP:Int:=43196048
def bQ:Int:=58331886
def bR:Int:=6261708
def bS:Int:=8348944
def bT:Int:=9082986
def bY:Int:=104250285
def bZ:Int:=12046766
def ca:Int:=120854056
def cb:Int:=122425818
def cc:Int:=15634862
def cd:Int:=183432228
def ce:Int:=200007998
def cf:Int:=227583896
def cg:Int:=44054390
def ch:Int:=500019995
def ci:Int:=5457546
def cj:Int:=83400228
def cy:Int:=112907346
def cz:Int:=158363886
def cA:Int:=300011997
def cB:Int:=400015996
def cQ:=-183432228
@[reducible] def c0:List FQ.C:=[p [dt,du] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eg,et] [1,1]]
@[reducible] def c2:List FQ.C:=[p [cJ,w,eJ,eM,eS,dj] [2,1,1,1,-3,1]]
@[reducible] def c3:List FQ.C:=[p [b,w,dw,dB,dF,dK,d1,cE] [28,4,4,12,-1,4,12,12],p [b,bW,i,dc,eh,el,em,en] [3,3,5,6,1,-1,1,9],p [cJ,eo,dc,ep,er,es,cI,dj] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c4:List FQ.C:=[p [b,bW,i,ct,cu,cv,dd,cw,eu] [14,6,1,2,2,2,5,-1,1],p [b,bW,i,ct,cu,cv,dd,cw,ev] [14,6,1,2,2,2,5,-1,1],p [b,bW,i,ct,cu,cv,cw,ew,ey] [56,24,4,8,8,8,-4,-1,20],p [b,bW,i,ct,cu,cv,cw,ez,eA] [14,6,6,2,2,12,-6,1,10],p [cJ,eB,eC,eD,eE,eF,eG,eH] [14,4,12,8,3,6,6,12]]
@[reducible] def c5:List FQ.C:=[p [y,d,b,f,z,t,c,bg,cK,bh,D,de,eI,g,bH] [2,l,30400477,J,o,b4,ca,2849023,38787091,2881023,bQ,32000,-26123808,r,q],p [y,d,B,j,i,b3,f,z,c,e,df,bn,D,eK,eL] [2,l,r,55870668,128160376,bs,J,o,81812179,24488421,606394,61155142,94715526,12602892,q],p [y,d,B,bI,b,f,z,t,c,e,bn,eN,de,eO,eP] [2,l,r,94237954,33281500,J,o,b4,V,I,5762046,bQ,bd,12207340,q]]
@[reducible] def c6:List FQ.C:=[p [y,d,B,j,i,f,z,t,c,e,bn,D,eQ,W,b1,eR] [2,l,r,1015015396,1238571977,J,o,b4,V,I,827332883,266832456,I,-48239066,q,I],p [y,d,B,j,i,bc,bX,f,z,cL,bh,D,W,b1,bJ,cM] [1,bt,bq,40947595,133697938,19965676,2402064,bx,100,2145891,2658237,83741403,-12365386,bo,cg,x],p [y,d,B,j,i,bX,f,z,cL,bn,bh,D,W,b1,bJ,cM] [1,bt,bq,60913271,133697938,2402064,bx,100,2145891,19965676,2658237,83741403,-12365386,bo,cg,x],p [y,d,B,b,f,z,b7,c,bg,cN,bn,bh,W,b1,eT,dg] [4,bA,bF,117993864,bE,400,171239232,241708112,14531936,3898988,146919472,47016588,-72563547,bC,1212788,189431052],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,W,b1,dh] [2,l,r,17455301,bO,85197054,bs,J,o,b5,V,I,cy,b8,q,x],p [y,d,B,j,b,b3,f,z,b7,c,e,D,eU,W,b1,cO] [2,l,r,15788369,bO,bs,J,o,b5,V,I,70308819,42598527,b8,q,x],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,W,b1,di] [2,l,r,3811436,bO,30621594,bM,J,o,b5,V,I,76523706,b8,q,x],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,dk,cP] [4,bA,bF,3074917,25649852,61243188,65208408,bE,400,ce,bd,153047412,-31269724,bC,x,x],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,W,b1,dl] [4,bA,bF,13686812,7458032,61243188,47016588,bE,400,12127880,ce,bd,153047412,-31269724,bC,303197],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,W,b1,dm] [8,bP,bK,51629384,14916064,170997896,94033176,10909096,800,12127880,cB,cj,330350584,-62539448,bS,303197],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,cx,cO] [2,l,r,58386896,12824926,85197054,bs,J,o,V,I,cy,b8,q,b5,x],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,cx,di] [2,l,r,3811436,12824926,30621594,bM,J,o,V,I,76523706,b8,q,b5,x],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,cx,dl] [4,bA,bF,13686812,19585912,61243188,47016588,bE,400,ce,bd,153047412,-31269724,bC,12127880,303197],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,cx,dm] [8,bP,bK,51629384,27043944,170997896,94033176,10909096,800,cB,cj,330350584,-62539448,bS,12127880,303197],p [y,d,B,i,bX,f,z,c,dn,e,cK,D,W,b1,dp,dq] [2,l,r,48941414,64000,J,o,101836507,6103413,19017549,3665016,85683616,b8,q,13611865,x],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,W,b1,cO] [2,l,r,58386896,bO,85197054,bs,J,o,b5,V,I,cy,b8,q,x],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,dr,cP] [22,118789132,33304282,192008311,68306906,482372094,258591234,30000014,2200,1100043989,229350627,914528046,-171983482,22959596,2728773,7276728],p [y,d,B,j,b,i,b3,f,z,c,e,D,W,b1,ds,cP] [20,107990120,30276620,188196875,37290160,488134140,235082940,27272740,2000,1000039990,208500570,856196160,-156348620,20872360,2728773,6367137],p [y,d,B,j,i,bc,bX,f,z,cL,bh,D,bj,bu,bJ,cM] [1,bt,bq,40947595,133697938,19965676,2402064,bx,100,2145891,2658237,83741403,-12365386,bo,cg,x],p [y,d,B,b,f,z,b7,c,e,cN,df,bn,bh,bj,bu,dg] [4,bA,bF,67056768,bE,400,189431052,191366650,21234550,34218688,1212788,189367052,10632948,-72563547,bC,189431052],p [y,d,B,j,b,i,b3,f,z,b7,c,e,D,bj,bu,dh] [2,l,r,17455301,bO,85197054,bs,J,o,b5,V,I,cy,b8,q,x],p [y,d,B,bI,b,i,f,z,b7,c,bg,bh,D,bj,bu,dk] [2,l,r,13611865,21920836,41254542,J,o,27287730,ca,bd,bd,40140066,b8,q,x],p [y,d,B,i,bX,f,z,c,dn,e,cK,D,bj,bu,dp,dq] [2,l,r,48941414,64000,J,o,101836507,6103413,19017549,3665016,85683616,b8,q,13611865,x],p [y,d,B,bI,b,f,z,b7,c,bg,bn,bh,D,bj,bu,dr] [2,l,r,290947,80721304,J,o,72767280,ca,bs,67896378,bM,3756426,b8,q,x],p [y,d,B,bI,b,f,z,b7,c,bg,bn,bh,D,bj,bu,ds] [2,l,r,18482767,35241754,J,o,63671370,ca,bs,31512738,bM,21948246,b8,q,x],p [h,A,b,bc,w,M,g,t,c,e,dv,ba,b2,N,cR,dx] [2,r,117026316,61305630,4401972,7129246,o,b4,118476073,2377983,36944148,l,80601620,bN,q,48829360],p [h,b,w,M,g,t,c,e,ba,b2,N,bU,ck,W,bv,bH] [2,116596812,16716688,19443962,o,b4,V,I,l,32040210,44649970,49097310,bZ,3183029,q,r],p [h,A,b,bc,w,M,g,t,c,e,ba,N,bU,W,bv,cC] [2,r,116596812,bZ,16716688,19443962,o,b4,V,I,l,bN,61144076,3183029,q,44086976],p [h,A,b,w,g,t,c,e,ba,b2,N,dy,bU,ck,dz,dA] [8,bK,544163096,47422790,800,7276728,cB,cj,bP,89272916,256375728,bQ,157501316,67631026,22036697,bS],p [h,d,j,b,b3,cS,f,g,t,c,e,be,cT,b0,dC,cD] [2,l,bN,69219568,6124331,6538952,J,o,b4,V,I,6366058,48480793,27856112,r,q],p [h,d,A,i,w,M,g,t,bg,e,b0,cl,cm,cU,d1,dD] [12,64794072,18165972,307674916,244193812,260557456,1200,10915092,1200047988,725124336,167136672,-16875247,12523416,510758140,431681052,195619224],p [h,d,A,j,b,f,g,t,c,e,b0,cl,cm,cU,bG,dE] [4,bA,bF,65206408,255102908,bE,400,3638364,ce,bd,55712224,16088039,bC,cj,244851636,116663772]]
@[reducible] def c7:List FQ.C:=[p [h,d,j,b,w,M,g,t,c,e,N,b0,cV,bH,cW,dG] [2,l,49097310,116596812,16716688,19443962,o,b4,V,I,44649970,27856112,3183029,r,q,61144076]]
@[reducible] def c8:List FQ.C:=[p [h,A,j,b,i,b9,w,M,g,t,c,e,ba,b2,dH,cR,dI] [10,bz,br,bL,21326454,cd,144727516,cz,1000,b5,ch,bY,bi,281578956,15178643,bp,cd],p [h,A,b,bc,f,g,c,cn,e,b6,ba,N,bU,ck,cX,dJ,dL] [1,bq,95881724,34408982,bx,100,51366386,x,9060642,x,bt,25894336,8528550,8683143,40081035,5088658,bo],p [h,A,b,bc,f,g,c,cn,e,b6,ba,N,bU,ck,cX,bk,bv] [1,bq,95881724,34408982,bx,100,51366386,x,9060642,x,bt,25894336,8528550,8683143,40081035,5088658,bo],p [h,d,b,bc,w,M,g,t,c,e,b2,N,be,bf,dM,cY,co] [2,l,55452736,bZ,10350630,13077904,o,b4,V,I,94432040,bN,6366058,r,bB,q,bB],p [h,d,b,bc,w,M,g,t,c,e,b2,N,be,dN,bH,cZ,co] [2,l,55452736,bZ,10350630,13077904,o,b4,V,I,94432040,bN,6366058,bB,r,q,bB],p [h,d,b,bc,w,M,g,t,c,e,b2,N,be,dO,d0,cD,co] [2,l,55452736,bZ,10350630,13077904,o,b4,V,I,94432040,bN,6366058,bB,r,q,bB],p [h,j,b,cS,w,M,g,t,c,e,ba,be,cT,dP,cC,dQ,co] [10,br,266840510,20240351,11272448,24908818,1000,b5,ch,bY,bi,31830290,192586329,bz,100501900,bp,46446850],p [h,d,A,i,b9,w,M,g,t,c,b6,b2,N,dR,U,bj,dS] [6,32397036,bT,423760000,102291023,154700110,162881932,600,ci,362562168,bd,204413938,97809612,169659001,-143991137,61824110,bR],p [h,d,A,i,b9,w,M,g,t,c,e,b2,N,U,cl,cm,dT] [6,32397036,bT,382059886,313650138,154700110,162881932,600,ci,cA,62550171,543731940,97809612,-313650138,61824110,bR,339318002],p [h,d,A,b,w,M,g,t,c,b2,N,U,cl,cm,cI,d2,cE] [10,bi,bz,339318002,144727516,cz,1000,b5,604270280,cf,br,cQ,46487183,bp,-184342474,cQ,208500570],p [h,d,i,w,g,t,c,bg,b6,b2,d3,U,bV,bf,bb,dU,dV] [8,bP,180018276,249648360,800,7276728,483416224,279019452,148606636,446346280,130278728,-278885364,69327737,bK,bS,260691544,121376724],p [h,d,j,b,w,M,g,t,b6,N,U,b0,bV,bf,bb,d4,bJ] [1,bt,29182001,35131676,10675017,12038654,100,x,6950019,6108274,-6950019,28018,2749851,bq,bo,18988673,60427028],p [h,d,j,b,f,g,t,c,e,N,U,b0,bV,bf,bb,d4,d5] [2,l,68541272,249977272,J,o,b4,V,I,cb,bQ,144519884,-6538952,r,q,cz,bQ],p [h,d,j,b,i,w,M,g,t,c,e,b2,U,bV,bf,bb,d6] [10,bi,br,bL,21326454,144727516,cz,1000,b5,ch,bY,cf,cQ,46487183,bz,bp,cd],p [h,d,bI,i,bc,w,M,g,c,cn,e,b2,U,bV,bf,bb,d7] [2,l,350633890,307370398,4458802,151739114,154466388,o,V,b4,I,353561800,-190708956,67055878,r,q,192528138],p [h,d,A,j,b,f,g,b6,N,bl,U,bw,b0,bk,bm,bJ,d8] [1,bt,bq,5624709,22286894,bx,100,3918049,41622664,26397816,79823354,3918049,67983500,12365386,bo,cg,x],p [h,d,A,f,g,c,e,b6,U,b0,bk,bm,dW,cp,dX,dY,bG] [2,l,r,J,o,105597523,15256533,bO,50041210,127938532,cc,q,44674316,x,121951836,182676414,74022486],p [h,d,A,j,b,f,g,c,e,U,b0,bk,bm,cp,cq,bG,d5] [2,l,r,227350730,89348632,J,o,V,I,94715526,217287164,cc,q,x,194747526,cb,85619616],p [h,d,A,b,f,g,c,e,U,b0,bk,bm,cF,cq,bG,d6,dZ] [4,bA,bF,178697264,bE,400,ce,bd,75755687,207223598,31269724,bC,113675365,48468957,244851636,56111498,b4],p [h,d,A,b,f,g,c,e,U,b0,bk,bm,cF,cq,bG,d7,e0] [6,32397036,bT,380268892,8181822,600,cA,62550171,155717154,395002644,46904586,bR,184540922,198954306,423388952,1536038,2728773],p [h,d,A,b,f,g,c,N,U,b0,bk,bm,cp,cq,cI,d2,cE] [2,l,r,316699362,J,o,ca,227350730,94715526,217287164,cc,q,x,194747526,-104924912,85619616,bd],p [h,d,A,bI,b,b9,f,g,c,e,U,b0,e1,bm,d9,bG,e2] [8,bP,bK,15121744,502929088,10632948,10909096,800,cB,cj,-47016588,17391272,62122045,bS,3638364,562470552,498645972],p [h,d,A,j,b,f,g,c,e,N,bl,U,b0,bk,bm,da,db] [2,l,r,74920788,6370966,J,o,V,I,cb,68467828,190991100,135967000,24730772,q,bM,b4],p [h,d,A,j,b,f,g,b6,N,bl,U,bw,b0,bv,cr,bJ,d8] [1,bt,bq,5624709,22286894,bx,100,3918049,41622664,26397816,79823354,3918049,67983500,bo,12365386,cg,x],p [h,d,A,j,b,i,f,g,c,e,U,bw,b0,bv,cr,cF,cp] [2,l,r,11899430,45136564,54422454,J,o,V,I,29799684,44212068,87455480,q,cc,20703774,x],p [h,d,A,b,f,g,c,e,cN,N,U,bw,e3,b0,bv,cr,d9] [2,l,r,38844174,J,o,103226697,17627359,6445396,35115158,-9095910,24764271,19447797,87455480,q,cc,x],p [h,d,A,j,b,f,g,c,e,N,bl,U,b0,bv,cr,da,db] [2,l,r,74920788,6370966,J,o,V,I,cb,68467828,190991100,135967000,q,24730772,bM,b4],p [h,A,j,b,i,b9,w,M,g,t,c,b6,bl,bw,e4,e5,bb] [3,4541493,57824767,81160380,30267798,5909826,15525945,19616856,300,2728773,181281084,I,8919961,28647261,-10094194,-16198518,3130854],p [h,A,j,b,i,b9,w,M,g,t,c,e,U,cG,cH,bb,e6] [30,45414930,489048060,528905946,63979362,550296684,434182548,475091658,3000,27287730,1500059985,312750855,-550296684,-790741808,bi,31308540,139461549],p [h,j,b,w,M,g,t,c,bg,b6,N,bl,cG,cH,bb,e7,bf] [6,86147854,166358208,50150064,bQ,600,ci,362562168,150048000,91716114,42233796,bB,-60317840,l,bR,9549087,bT],p [h,A,j,i,f,g,c,cn,e,N,bl,U,bw,cG,cH,bb,e8] [6,bT,121990068,111021774,8181822,600,cA,ci,62550171,21558228,40281138,126300960,114185250,153447680,l,bR,30531948],p [h,A,j,b,i,b9,w,M,g,t,c,e,ba,bl,bw,e9,bb] [6,bT,115649534,162320760,18835482,53519766,31051890,39233712,600,ci,cA,62550171,12208648,17839922,57294522,20188388,bR]]
@[reducible] def c9:List FQ.C:=[p [h,d,j,b,i,b9,w,M,g,t,c,e,b2,be,bf,ea,cY,cs] [10,bi,br,bL,21326454,cd,51753150,65389520,1000,b5,ch,bY,cf,92974366,bz,bD,bp,bD],p [h,d,j,b,i,b9,w,M,g,t,c,b6,b2,be,eb,bH,cZ,cs] [10,bi,br,bL,90826644,113932038,51753150,65389520,1000,b5,604270280,69500190,cf,92974366,bD,bz,bp,bD],p [h,d,j,b,i,b9,w,M,g,t,c,b6,b2,be,ec,d0,cD,cs] [10,bi,br,bL,90826644,113932038,51753150,65389520,1000,b5,604270280,69500190,cf,92974366,bD,bz,bp,bD],p [h,j,b,i,b9,w,M,g,t,c,e,ba,be,bf,ed,cC,ee,cs] [10,br,bL,21326454,cd,51753150,65389520,1000,b5,ch,bY,bi,92974366,588793,14549517,281578956,bp,bD],p [h,d,b,w,g,t,bg,e,ef,ei,b2,d3,U,cV,bH,cW,ej,ek] [8,bP,31411640,233942540,800,7276728,800031992,483416224,11524092,11524092,156475372,cb,-133949910,35057101,bK,bS,252838634,274165088]]
end _F130_0
private theorem _k0:FQ.allOk 1 _F130_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 3 _F130_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 6 _F130_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 7 _F130_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 8 _F130_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 14 _F130_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 15 _F130_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 15 _F130_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F130_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _F130_0.c9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x746q0:MixRules62 .skip 64 ⟨65139364,63775727,-61212909,13077904,36938096,-50000000,-16088039,0,5399506,66301602,909591,60427028,-13928056,100,0,1513831,1043618⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t2:=h.q.hi;have t3:=h.q.hr;have t4:=h.q.ha;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j8,y4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·exact FQ.g14 _k5 0 t0 t2 t9 t8 o5 o2 un ue ezr erz kwz q3 j8 y4
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact FQ.g15 _k6 0 t0 t5 o6 o8 t9 t8 o5 o2 ut ez erz az q3 q4 q0
   ·exact FQ.g15 _k6 1 t0 t5 o6 o8 h.q.hv.2 t4 t9 t8 av ezr erz q3 q4 q0 q7
   ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩
    ·exact FQ.g15 _k6 2 t0 t5 o6 o8 t4 t9 t8 av ez ezr erz q3 q4 q5 j0
    ·exact FQ.g15 _k6 3 t0 t5 t2 t9 t8 t7 o2 un uv ez ezr q3 q4 q0 j0
    ·exact FQ.g15 _k6 4 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 j2
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exact False.elim (FQ.f1 _k0 0 q5 q1)
     ·exact False.elim (FQ.f3 _k1 0 j0 q1)
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k0 0 q5 q2)
      ·exact False.elim (FQ.f3 _k1 0 j0 q2)
      ·exact FQ.g15 _k6 5 t0 t5 o6 t2 t3 t9 t8 t7 o2 ut erz hz.hw q3 q4 q2
      ·exact FQ.g15 _k6 6 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 j5
      ·exact FQ.g15 _k6 7 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q2
      ·exact FQ.g15 _k6 8 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q2
      ·exact FQ.g15 _k6 9 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q2
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k0 0 q5 q2)
      ·exact False.elim (FQ.f3 _k1 0 j0 q2)
      ·exact FQ.g15 _k6 10 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 q2
      ·exact FQ.g15 _k6 11 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 j5
      ·exact FQ.g15 _k6 7 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q2
      ·exact FQ.g15 _k6 12 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 q2
      ·exact FQ.g15 _k6 13 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 q2
    ·exact FQ.g15 _k6 14 t0 t5 o8 t4 t9 t8 o2 re ut ue erz q3 q4 j4 j2
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
     ·exact False.elim (FQ.f1 _k0 0 q5 q1)
     ·exact False.elim (FQ.f3 _k1 0 j0 q1)
     ·exact FQ.g15 _k6 15 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
     ·exact FQ.g15 _k6 6 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 j1
     ·exact FQ.g15 _k6 16 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q1
     ·exact FQ.g15 _k6 8 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
     ·exact FQ.g15 _k6 9 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
     ·exact False.elim (FQ.f1 _k0 0 q5 q1)
     ·exact False.elim (FQ.f3 _k1 0 j0 q1)
     ·exact FQ.g15 _k6 15 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
     ·exact FQ.g15 _k6 6 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 j1
     ·exact FQ.g15 _k6 17 t0 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q1
     ·exact FQ.g15 _k6 8 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
     ·exact FQ.g15 _k6 9 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩
   ·exact FQ.g15 _k6 18 t0 t5 o6 o8 h.q.hv.2 t4 t9 t8 av ezr erz q3 q4 q0 q7
   ·exact FQ.g15 _k6 19 t0 t5 t2 t9 t8 t7 o2 ut uv rb ez ezr q3 q4 q7
   ·exact FQ.g15 _k6 20 t0 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q8
   ·exact FQ.g15 _k6 21 t0 t5 o7 t2 o8 t9 t8 t7 o2 un ezr erz q3 q4 q8
   ·exact FQ.g15 _k6 22 t0 t5 o8 t4 t9 t8 o2 re ut ue erz q3 q4 q9 q8
   ·exact FQ.g15 _k6 23 t0 t5 o7 t2 t9 t8 t7 o2 un ez ezr erz q3 q4 q8
   ·exact FQ.g15 _k6 24 t0 t5 o7 t2 t9 t8 t7 o2 un ez ezr erz q3 q4 q8
  ·exact FQ.g14 _k5 1 t0 t5 o6 o8 t3 t9 t8 o2 ut rb ez erz q3 q4
  ·exact FQ.g14 _k5 2 t0 t5 o7 t2 t9 t8 o5 o2 ut ez kz kwz q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o9:=h.q.hv.2;have t2:=h.q.hi;have t5:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j8⟩|⟨q3,q4,j8⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·exact FQ.g15 _k6 25 t5 t2 o9 h.b0 h.so h.cz o5 o2 ut uk cm hg ie q4 q0
   ·exact FQ.g16 _k8 0 t5 h.q.he.1 t2 h.q.hv.1 h.q.ha h.b0 h.so h.cz o5 o2 ut cm hg q3 q4 q0
  ·rcases h.far1 hg more q3 with q0|q0
   ·exact FQ.g15 _k6 26 t2 h.b0 h.so h.cz o5 o2 ut cm hg ie gr her q3 q4 q0
   ·exact FQ.g15 _k6 27 t5 t2 o9 h.b0 h.so h.cz o5 o2 ut cm ie gr q3 q4 q0
  ·exact FQ.g15 _k6 28 t5 t2 h.b0 h.cz o5 o2 ut cm hg ie ef gr her q3 j8
  ·exact FQ.g16 _k8 1 t5 t2 o9 h.bi h.cz o2 h.pay.floor ut av cm ie gr her hw q3 j8
  ·exact FQ.g16 _k8 2 t5 t2 o9 h.bi h.cz o2 h.pay.floor ut av cm ie gr her hw q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o8:=h.q.hv.1;have t0:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 0 t0 o6 t2 o8 h.q.ha w0 w1 t8 o5 o2 ut hg hs hX wax0 wax1 q0
    ·exact FQ.g16 _k8 3 t0 t2 h.q.hv.2 w0 w1 t8 o5 o2 ut hg ie hs hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 1 t0 o6 t2 o8 h.q.ha w0 w1 t8 o5 o2 av hg hs wax0 wax2 wax3 q0
    ·exact FQ.g16 _k8 4 t0 t2 h.q.hv.2 w0 w1 t8 o5 o2 ut hg ie hs wax0 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k9 2 t0 o6 t2 o8 h.q.ha w0 w1 t8 o5 o2 av hg hs wax0 wax2 wax3 q0
    ·exact FQ.g16 _k8 5 t0 t2 h.q.hv.2 w0 w1 t8 o5 o2 ut hg ie hs wax0 wax2 wax3 q0
   ·exact FQ.g15 _k6 29 t0 o6 t2 h.q.hr h.q.hs h.bi t8 o5 o2 ut hs rv q6 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g17 _k9 3 o6 t2 o8 h.q.ha w0 w1 t8 o5 o2 ut cm hs hX xmu q6 y q0
   ·exact FQ.g16 _k8 6 o6 t2 h.q.hs w0 w1 t8 o5 o2 ut cm hs rv xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j3⟩|⟨q6,j3⟩|⟨q6,j3⟩
  ·have extra:=mainY q6
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k4 0 o8 o9 t4 w0 w1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k4 1 o8 o9 t4 w0 w1 hg hw high.eq wax0)
   ·exact FQ.g16 _k8 7 t0 t5 o8 t4 w0 w1 t8 o5 o2 av hg ie hw high.eq wax0 wax2
   ·rcases step53 r (57) with q0|q0
    ·exact FQ.g16 _k8 8 t0 t5 o8 t4 w0 w1 t8 o5 o2 ut hg ie high.eq wax0 wax1 q0
    ·rcases h.vCases with q5|⟨q5,j0,j4,j2,y9,y5⟩
     ·rcases step53 k (35) with q1|q1
      ·rcases step53 e (0) with q2|q2
       ·exact False.elim (FQ.f7 _k3 0 o8 w0 w1 ie wax0 q0 q1 q2)
       ·exact FQ.g15 _k6 30 t0 t5 o8 w0 w1 t8 o5 un ut q6 wax0 wax1 q0 q1 q2
      ·exact FQ.g15 _k6 31 t0 t5 o6 t2 t9 t8 o5 o2 ut q6 wax0 wax1 q0 q5 q1
     ·exact FQ.g16 _k8 9 t0 t5 t2 w0 w1 t8 o5 o2 hg ie high.eq wax0 wax1 q5 j0 y5
   ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
    ·rcases step53 k (37) with q5|q5
     ·exact False.elim (FQ.f8 _k4 2 o8 o9 t4 w0 w1 hg high.eq wax0 q5)
     ·exact FQ.g16 _k8 10 t0 o8 w0 t8 o5 o2 un av hg la high.eq wax0 wax2 wax3 q0 q5
    ·rcases h.highCash64 high with ⟨q5,j0⟩|q5|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩
     ·exact FQ.g16 _k8 11 t0 o6 t2 w0 w1 t8 o5 av ie high.eq q6 wax0 wax2 wax3 q0 q5
     ·exact FQ.g16 _k8 12 t0 o6 t2 t9 t8 o5 o2 ut ie high.eq q6 wax0 wax2 wax3 q0 q5
     ·exact FQ.g16 _k8 13 t0 o6 t2 o8 w0 w1 t8 o5 o2 ut hg high.eq wax0 wax2 wax3 j0
     ·exact FQ.g16 _k8 14 t0 o7 o8 o9 w0 w1 t8 o2 h.pay.floor ut hg high.eq wax0 wax2 wax3 j4
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q5|q5
     ·exact False.elim (FQ.f8 _k4 3 o8 o9 t4 w0 w1 hg high.eq wax0 q5)
     ·exact FQ.g17 _k9 4 t0 t2 w0 t8 o5 un ut yn ya hg la high.eq wax0 wax1 wax2 q0 q5
    ·exact FQ.g15 _k7 0 t0 o6 t2 w0 w1 t8 o5 o2 ut ie q6 wax0 wax1 wax2 q0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8,j9⟩|⟨q0,q7,q9,q8,j9⟩
     ·exact FQ.g16 _k8 15 t0 t5 o6 t2 t9 t8 av ie lm high.eq high.w2 q6 wax0 y7 q0 q7
     ·rcases splitGap53 h.q.hp (by decide) (21) with q5|q5
      ·rcases step53 r (42) with q1|q1
       ·exact False.elim (FQ.f7 _k3 1 o8 o9 t4 hg lm high.eq q7 q1)
       ·rcases h.vCases with q2|⟨q2,j5,y6,y3,o0,o1⟩
        ·exact FQ.g16 _k8 16 t0 t5 t9 t8 o2 ut av high.eq q6 wax0 y7 q9 q8 q5 q1 q2
        ·exact False.elim (FQ.f7 _k3 2 o7 o9 hg high.eq high.w2 q5 q2 j5)
      ·rcases h.vCases with q1|⟨q1,j1,y0,j6,y1,y8⟩
       ·rcases h.highCash64 high with ⟨q2,j5⟩|q2|⟨q2,j5,y6,y3⟩|⟨q2,j5,y6,y3⟩
        ·exact False.elim (FQ.f1 _k0 0 q0 q2)
        ·exact FQ.g16 _k8 17 t0 t5 o6 t2 t9 t8 o2 ut high.eq q6 wax0 y7 q8 q5 q1 q2
        ·exact FQ.g16 _k8 18 t0 t5 t2 t9 t8 o2 ut high.eq q6 wax0 y7 q7 q5 q1 j5 y3
        ·exact FQ.g16 _k8 19 t0 t5 t2 t9 t8 o2 ut high.eq q6 wax0 y7 q7 q5 q1 y6 y3
       ·exact FQ.g16 _k8 20 t0 t5 t2 t9 t8 o2 ie high.eq q6 wax0 y7 q8 q5 q1 j1 y8
     ·rcases h.vCases with q5|⟨q5,j0,j4,j2,y9,y5⟩
      ·rcases step53 k (69) with q1|q1
       ·exact False.elim (FQ.f8 _k4 4 o7 lm high.eq q6 wax0 q7 q5 q1)
       ·exact FQ.g16 _k8 21 t0 t5 o7 t2 t4 t9 t8 o2 ut high.eq q6 eq7 y7 q8 q5 q1
      ·exact False.elim (FQ.f6 _k2 0 o7 t2 high.w2 q9 q5 j0)
     ·exact FQ.g16 _k8 22 t0 t5 o6 t2 t9 t8 o2 ut ie lm high.eq q6 wax0 y7 q7 q8
     ·exact FQ.g16 _k8 22 t0 t5 o6 t2 t9 t8 o2 ut ie lm high.eq q6 wax0 y7 q7 q8
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8,j9⟩|⟨q0,q7,q9,q8,j9⟩
     ·exact FQ.g16 _k8 23 t0 t5 o6 t2 t9 t8 av ie lm high.eq high.w2 q6 wax1 ge8 q0 q7
     ·exact FQ.g16 _k8 24 t0 t5 o6 t2 o8 t9 t8 o2 ut high.eq high.w2 q6 wax1 ge8 q7 q8
     ·exact FQ.g16 _k8 25 t0 t5 t2 t9 t8 o2 ut uv ie high.eq high.w2 high.w5 q6 wax1 ge8 q8
     ·exact FQ.g16 _k8 26 t0 t5 o6 t2 t9 t8 o2 ut ie lm high.eq q6 wax1 ge8 q7 q8
     ·exact FQ.g16 _k8 26 t0 t5 o6 t2 t9 t8 o2 ut ie lm high.eq q6 wax1 ge8 q7 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k8 27 t5 o6 t2 o8 t4 w0 w1 t8 o5 o2 av lm high.w2 q6 j3 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q7,q9⟩|q0
   ·exact FQ.g16 _k8 28 t5 o6 t2 o8 t4 w0 w1 t8 o5 o2 ut high.eq q6 j3 y q0
   ·exact FQ.g16 _k8 29 o6 t2 w0 w1 t8 o5 o2 un av ie lm q6 j3 y q0 q9
   ·exact FQ.g16 _k8 30 t5 o6 o8 t9 t8 o2 h.pay.floor ut ie lm high.eq high.w2 q6 j3 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k8 31 t5 o6 t2 o8 t4 w0 w1 t8 o5 o2 ut cm lm high.w2 j3 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsCompactGate64b71
section ProofsCaseGPay64x72p5
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F130_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def i8:=m 4 (a (s v3 v4) v7)
def i9:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def ia:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def ib:=a (a (a (a (a (a (a (m 10000003000 (s v0 v1)) (m 9790651988 v1)) (m (-9398112841) v2)) (m 2087148154 v3)) (m 5589056015 (s v4 v5))) (m (-7676203768) v6)) (m (-1548316927) (s v7 v5))) (m 190522820 v8)
def ic:=a (a (a (a (a (a (a (m 9673611743 (s v0 v1)) (m 9790651988 v1)) (m (-9398112841) v2)) (m 2097418839 v3)) (m 5578785329 (s v4 v5))) (m (-7676203768) v6)) (m (-1621898408) (s v7 v5))) (m 270137517 v8)
def ie:=s (m 8 v3) (m 4 v7)
def ig:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def ih:=m 2 (k 64)
def ii:=s (a (m 3 v6) v2) (m 2 v0)
def ij:=s (s (s (a (m 5 (a (a ie v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def ik:=s v4 v6
def il:=s (s ie (k 34)) (m 31 v0)
def im:=m 3 (k 64)
def io:=m 139567346 v9
def ip:=m 4 (a (s v4 v7) v5)
def iq:=m 2 v11
def gj:=L v0 z0
def h3:=L (k 2) v0
def cN:=L v0 z1
def hD:=L (k 2) v1
def hM:=L (s v1 v0) (m 2 z0)
def hS:=L (a (s v0 (m 2 v1)) z1) v2
def i1:=L v2 (s v0 (m 2 v1))
def i5:=L ih (m 4 (a (s v0 v1) v2))
def i6:=L (m 4 (a (s v0 v1) v2)) (k 64)
def f:=L z0 v1
def gk:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gm:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gn:=E v4 z1
def eA:=E v5 z1
def h4:=L (a v2 v1) z1
def eD:=L z0 v3
def h8:=L (k 64) v4
def hc:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hd:=L (s v5 v0) (m 2 (k 20))
def he:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def hg:=E v3 ih
def d3:=L v5 z0
def hl:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def hn:=L v2 (k 85)
def hv:=L (a v0 v1) v2
def hz:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def hB:=E v1 z1
def hC:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def c:=L z0 v0
def eM:=L (a v1 v0) z1
def i:=L z0 v2
def gS:=L (k 64) v3
def hE:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def hF:=E v6 (s (a (m 2 v3) v2) v4)
def hG:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def hH:=L v4 (k 42)
def hI:=L (a v1 v2) z1
def hJ:=E v4 (s (a (m 2 v3) v5) v6)
def hK:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def hL:=L (s v6 v0) (m 2 (k 21))
def d5:=E v2 z1
def g1:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def g2:=L (k 64) v6
def gT:=L (a v7 z1) v5
def g3:=E v5 (s (a (m 2 v6) v2) v7)
def hN:=E ip (m 0 (k 64))
def hO:=E ip (m 1 (k 64))
def hP:=E ip (m 5 (k 64))
def hQ:=L v7 (k 44)
def hR:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def hT:=E v5 (s (a (m 2 v2) v3) v1)
def gU:=E v2 (k 64)
def hU:=E (m 4 (a (s v6 v1) v5)) (m 6 (k 64))
def hV:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def gV:=L v7 z0
def hW:=L v6 (k 53)
def hX:=E v1 (s (a (m 2 v2) v3) v4)
def hY:=E (m 4 (a (s v5 v4) v1)) (m 6 (k 64))
def hZ:=L (s (a (a (s (m 2 v4) v1) z1) v0) v3) (s (a (m 3 v0) v6) (m 2 v7))
def i0:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v7)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v6) (m 2 v7)))) (m 2 v8)
def d6:=L v6 z0
def i2:=L (a (k 53) z1) v5
def i3:=L v8 (k 194)
def i4:=L v3 z0
def b9:=T (a (a (a (a (a (a ic io) (m 40000000200 v10)) (m 10 v11)) (m 267465341 v12)) (m 52330357 v13)) (m 189073376 v14)) z0
def e:=L z0 v8
def j:=L z0 v11
def y:=L z0 v9
def b:=L z0 v10
def be:=L z0 v5
def bu:=L (a v6 v5) (a v4 v0)
def bl:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def B:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def g4:=L z0 (a (a v3 v7) v0)
def gW:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def ba:=L z0 v13
def cb:=L z0 v14
def l:=L (n (k 64)) v12
def o:=L (m (-2) (k 64)) v13
def bi:=L (a v0 v2) z1
def I:=L z0 v4
def d:=L (m 2 v5) v10
def dw:=L (s (m 5 il) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bX:=L (a (a v6 v0) v2) z1
def eN:=L im i8
def gX:=L (m (-12) (k 64)) v14
def q:=L v6 z1
def gY:=L (m 2 v2) (a v3 v0)
def gZ:=L i8 (n (k 64))
def h0:=L (m 3 i8) v14
def bb:=T (a (a (a (a (a (a ib io) (m 9696573412 v10)) (m 10 v11)) (m 266155151 v12)) (m 62341263 v13)) (m 183753552 v14)) z0
def i7:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def r:=L v1 v0
def J:=L z0 v6
def h1:=L (s (m 2 v7) (m 2 v0)) v15
def z:=E i8 (k 64)
def D:=L (m (-4) (k 64)) v14
def h2:=L (a (a ie v15) v6) (s (a (k 34) (m 31 v0)) z1)
def e3:=L (a v2 (m 3 v5)) v15
def ca:=L (k 2) v10
def dY:=L (a (s (m 5 (a (a ie v15) v6)) (m 18 v10)) (m 10 v5)) v9
def b3:=L v15 (a (a (m 2 v4) v0) z1)
def gl:=L (s (a (s (m 5 (a (a ie v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def er:=L v3 (s v15 (m 2 v7))
def es:=L (s ia (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def fT:=L v7 (a v4 v0)
def cG:=L z0 (a i9 (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def cx:=L z0 (a i9 (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def d1:=L (s ia (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def ck:=L z0 (a i9 (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def cl:=L z0 (a (m 6 i9) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dq:=L z0 (a (m 12 i9) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def cH:=L v15 (m 2 v4)
def ce:=L z0 v15
def et:=L v6 v4
def eu:=L (a v4 (m 2 v7)) (m 2 v15)
def ev:=L (s ia (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ew:=L z0 v7
def ey:=L (s ia (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cm:=L v7 (n z1)
def ez:=L (s ia (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bO:=E i8 ih
def bV:=L (m (-8) (k 64)) v14
def bL:=L (a v2 v5) z1
def A:=T (a (a (a (a (a (a (a (a ic (m 7699460230 v6)) io) (m 40000000200 v10)) (m (-2928512618) v11)) (m 10 v12)) (m 267465341 v13)) (m 52330357 v14)) (m 189073376 v15)) z0
def t:=L (n (k 64)) v13
def h:=L (m (-2) (k 64)) v14
def dZ:=L (n v0) v3
def W:=L (a v0 v2) v6
def cn:=L (a (s (m 5 il) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bW:=L (a (m (-12) (k 64)) (m 3 i8)) v15
def eB:=L (m 2 (a (k 63) z1)) ik
def U:=E v11 (k 64)
def go:=L i8 (m 64 (n (k 49)))
def V:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bt:=L (s v11 (k 64)) v8
def bh:=L (k 64) v11
def bP:=L (m (-12) (k 64)) v15
def co:=L (s iq v0) v4
def cp:=L v11 v4
def dr:=L ih v11
def cI:=L (a (k 64) v6) v4
def gp:=L ih i8
def eC:=L (s (m 3 i8) (m 15 (k 64))) v15
def bC:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fU:=L (m 2 v2) v4
def e0:=L (m 4 (k 64)) v13
def e1:=L im v14
def cy:=L (m 9 (k 64)) v15
def ds:=E i8 im
def dt:=L (m (-6) (k 64)) v15
def gq:=L (a (k 57) z1) v4
def h5:=L v3 (k 35)
def bB:=L v2 z0
def h6:=L (a (k 35) z1) v3
def fV:=E i8 (m 5 (k 64))
def fW:=L (m 0 (k 64)) v15
def h7:=L (m 2 (a (k 22) z1)) ik
def x:=T (a (a (a (a (a (a (a (a ib (m 120 v6)) io) (m 9696573412 v10)) (m (-2905426165) v11)) (m 10 v12)) (m 266155151 v13)) (m 62341263 v14)) (m 183753552 v15)) z0
def h9:=L (a z0 z1) v7
def ha:=L (a z0 z1) v0
def hb:=L (m 2 (a z0 z1)) ik
def bH:=L (a (a il v16) v6) v9
def N:=L (a v2 (m 3 v5)) v16
def d2:=L v5 (a v3 v0)
def gr:=L ik (m 2 (k 63))
def gs:=L (m 64 (a (n (k 49)) z1)) i8
def bE:=E v11 ih
def bF:=E v8 v11
def cJ:=E v11 im
def cK:=L iq (m 3 v8)
def eE:=L (m 4 (k 64)) v11
def eF:=L (m 4 (k 64)) v8
def b4:=L z0 v16
def gu:=L i8 z0
def eG:=L (a iq v16) (a v7 v4)
def du:=L v7 v4
def gv:=L (m 5 (k 64)) i8
def bD:=L (m (-4) (k 64)) v15
def cq:=L (m 7 (k 64)) i8
def cr:=L (n (k 64)) v14
def gw:=L v16 (k 64)
def eH:=L (m (-5) (k 64)) v15
def cL:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def gx:=L v16 ih
def cM:=L ih v13
def eI:=L ih v15
def gy:=L v16 im
def eJ:=L (k 64) v14
def gz:=L (s v16 (k 64)) v13
def gA:=L (s v16 ih) v14
def gB:=L (a (m (-3) (k 64)) (m 3 v16)) v15
def gC:=L (a v4 z1) v7
def w:=E v7 (s (a iq v16) v4)
def gD:=L (m (-9) (k 64)) v15
def hf:=L v4 (k 57)
def e2:=E v16 z1
def gE:=E i8 (m 4 (k 64))
def bo:=L (m (-3) (k 64)) v15
def cf:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hh:=L ik (m 2 (k 22))
def hi:=L (a (k 44) z1) v4
def bk:=G (m 2 (s (m 3 v4) iq)) (a (m 3 (s v16 v0)) v6)
def bs:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bM:=E i8 (m 6 (k 64))
def cO:=L (a (s (m 5 (a (a ie v16) v6)) (m 18 v10)) (m 10 v5)) v9
def cs:=L ii ig
def bT:=L (s ij (m 20 ig)) (m 2 v9)
def fX:=L ik (m 2 (k 21))
def gF:=L (a (k 42) z1) v4
def gG:=L v3 (k 53)
def gH:=L v9 (k 194)
def d4:=L (a (k 53) z1) v3
def eK:=L (a (k 194) z1) v9
def dv:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def hj:=L (m 2 (a (k 21) z1)) ik
def cP:=L (s ij (m 20 ii)) (m 2 v9)
def fY:=L (a z0 z1) v16
def hk:=L ig ii
def cz:=L ig z0
def cA:=L (s (s (a (m 5 (a (a ie v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cQ:=L (m (-8) (k 64)) v15
def eL:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cR:=L (m 8 (k 64)) i8
def fZ:=L i8 (m 9 (k 64))
def g0:=E i8 (m 10 (k 64))
def cg:=L (m 11 (k 64)) i8
def hm:=L (k 2) ii
def gI:=L i8 (m 15 (k 64))
def gJ:=E i8 (m 16 (k 64))
def gK:=L (m 17 (k 64)) i8
def ho:=L ik (m 2 (k 28))
def hp:=L (m 2 (a (k 28) z1)) ik
def hq:=L (m 2 (a (k 20) z1)) ik
def hr:=L v16 z0
def hs:=L v9 (k 53)
def gL:=L (a (k 53) z1) v9
def ht:=L v1 z0
def hu:=L (a z0 z1) v1
def hw:=L (a (k 85) z1) v4
def gM:=L v17 (k 64)
def cS:=L (m 4 (s (s (a v16 iq) v7) v4)) v17
def gN:=L v17 ih
def gO:=L v17 im
def gP:=L (s v17 (k 64)) v13
def gQ:=L (a (m (-3) (k 64)) (m 3 v17)) v15
def hx:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def gR:=L z0 (s v16 v17)
def hy:=E v3 (s v4 v7)
def hA:=L (s v16 v17) v16
def M:Int:=279134692
def b0:Int:=124682526
def b1:Int:=367507104
def b2:Int:=532310302
def b5:Int:=1069861364
def b6:Int:=209321428
def b7:Int:=381045640
def b8:Int:=756293504
def bc:Int:=558269384
def bd:Int:=1080550068
def bf:Int:=120
def bg:Int:=139567346
def bj:Int:=468160980
def bm:Int:=418702024
def bn:Int:=837404076
def bp:Int:=2268880512
def bq:Int:=3209584092
def br:Int:=627964284
def bv:Int:=2791346920
def bw:Int:=3241650204
def bx:Int:=1102521312
def bz:Int:=1596930906
def bA:Int:=374047578
def bG:Int:=1404482940
def bI:=-2439247537
def bJ:Int:=4040739088
def bK:Int:=7913773842
def bN:=-4888765759
def bQ:Int:=1143136920
def bR:Int:=1256106072
def bS:Int:=15352407736
def bU:Int:=152086226958
def bY:Int:=23741321526
def bZ:Int:=456258680874
def cc:Int:=1674808152
def cd:Int:=69783673
def ch:Int:=12122217264
def ci:Int:=1395673460
def cj:Int:=15757682345
def ct:Int:=19393146824
def cu:Int:=2261524902
def cv:Int:=2460789727
def cw:Int:=8081478176
def cB:Int:=1134440256
def cC:Int:=1604792046
def cD:Int:=1620825102
def cE:Int:=313982142
def cF:Int:=46057223208
def cT:=-14666297277
def cU:=-6303072938
def cV:Int:=1146377977
def cW:Int:=15352407296
def cX:Int:=249365052
def cY:Int:=4524667700
def cZ:Int:=735014208
def d0:Int:=762091280
def d7:Int:=104660714
def d8:Int:=1064620604
def d9:Int:=1218759773
def da:Int:=1558997801
def db:Int:=15644970922
def dc:Int:=160000000800
def dd:Int:=2205042624
def de:Int:=2286273840
def df:Int:=2498784336
def dg:Int:=3151536469
def dh:Int:=3193861812
def di:Int:=378146752
def dj:Int:=418702038
def dk:Int:=697554882
def dl:Int:=748095156
def dm:Int:=9116417132
def dn:Int:=93025848
def dp:Int:=9584578112
def dx:=-12471982408
def dy:=-381045640
def dz:Int:=10244853844
def dA:Int:=106300076
def dB:Int:=1126782836
def dC:Int:=11345195576
def dD:Int:=11345199572
def dE:Int:=11870660763
def dF:Int:=12714078774
def dG:Int:=139538772
def dH:Int:=153776401212
def dI:Int:=15589978010
def dJ:Int:=15870393768
def dK:Int:=187023789
def dL:Int:=228129340437
def dM:Int:=2439247537
def dN:Int:=2512212144
def dO:Int:=3719480160
def dP:Int:=46512924
def dQ:Int:=534930682
def dR:Int:=540275034
def dS:Int:=551260656
def dT:Int:=571568460
def dU:Int:=6223599588
def dV:Int:=6292256517
def dW:Int:=6994497987
def dX:Int:=798465453
def e4:=-11504762991
def e5:=-7317742611
def e6:Int:=10062277082
def e7:Int:=13652478199
def e8:Int:=14666297277
def e9:Int:=14877268988
def ea:Int:=15827547684
def eb:Int:=18796225682
def ec:Int:=20459962828
def ed:Int:=2063698824
def ee:Int:=21939440216
def ef:Int:=23028611604
def eg:Int:=279077544
def eh:Int:=30704814592
def ei:Int:=33203600734
def ej:Int:=3451613222
def ek:Int:=38787472820
def el:Int:=4662160004
def em:Int:=5582693840
def en:Int:=6061108632
def eo:Int:=821169829
def ep:Int:=87927428814
def eO:=-7176339186
def eP:Int:=10827739596
def eQ:Int:=11158440480
def eR:Int:=11211036112
def eS:Int:=11504762991
def eT:Int:=117040245
def eU:Int:=11871049724
def eV:Int:=12852005800
def eW:Int:=1328328482
def eX:Int:=133249246360
def eY:Int:=1395109764
def eZ:Int:=13956737006
def f0:Int:=1508551524
def f1:Int:=15521786772
def f2:Int:=15591583096
def f3:Int:=16281751928
def f4:Int:=1870811484
def f5:Int:=189073376
def f6:Int:=1901335200
def f7:Int:=1913656762
def f8:Int:=2097418839
def f9:Int:=22023930932
def fa:Int:=2331499329
def fb:Int:=23327435160
def fc:Int:=2439293820
def fd:Int:=2512212228
def fe:Int:=267465341
def ff:Int:=27304956398
def fg:Int:=27913474000
def fh:Int:=2821087532
def fi:Int:=30186831246
def fj:Int:=3111799794
def fk:Int:=31625350508
def fl:Int:=32797480118
def fm:Int:=3327474292
def fo:Int:=3336892260
def fp:Int:=39063985002
def fq:Int:=39101002888
def fr:Int:=4105965676
def fs:Int:=4174296308
def ft:Int:=43106167104
def fu:Int:=4317464664
def fv:Int:=44768987168
def fw:Int:=449853455664
def fx:Int:=4875039092
def fy:Int:=5290131256
def fz:Int:=53422105472
def fA:Int:=563391418
def fB:Int:=5660263559
def fC:Int:=5672597788
def fD:Int:=5672599786
def fE:Int:=58179440472
def fF:Int:=58618285872
def fG:Int:=5988813530
def fH:Int:=60473011682
def fI:Int:=61379888484
def fJ:Int:=6426002900
def fK:Int:=7496353008
def fL:Int:=76888200606
def fM:Int:=77121744012
def fN:Int:=77903144744
def fO:Int:=837404048
def fP:Int:=8374042360
def fQ:Int:=8630633376
def fR:Int:=9431755904
def fS:Int:=9702369242
def g5:=-1080550068
def g6:=-1143136920
def g7:=-14635485222
def g8:=-7680112679
def g9:Int:=100989291840
def ga:Int:=116323784764
def gb:Int:=122564695464
def gc:Int:=124719812092
def gd:Int:=129318501312
def gf:Int:=152923631034
def gg:Int:=181419035046
def gh:Int:=189952853522
def gi:Int:=480000002400
@[reducible] def c0:List FQ.C:=[p [gj,h3] [1,1]]
@[reducible] def c1:List FQ.C:=[p [cN,hD,hM] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [hS,i1] [1,1],p [i5,i6] [1,1]]
@[reducible] def c3:List FQ.C:=[p [cN,f,gk,gm,gn,eA] [2,1,1,1,-3,1],p [cN,f,h4,eD,h8,hc,hd] [5,3,3,3,4,1,6],p [cN,f,he,hg,d3,hl,hn] [7,6,2,-8,3,3,12],p [cN,f,gk,gn,eA,gm] [2,1,1,-3,1,1],p [hv,hz,hB,eA,hC] [1,1,-5,1,1]]
@[reducible] def c4:List FQ.C:=[p [c,eM,i,gS,hE,hF,hG,hH] [3,3,5,6,1,-1,1,9],p [cN,hI,gS,hJ,hK,hL,d5,eA] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c5:List FQ.C:=[p [c,eM,i,eD,g1,g2,gT,g3,hN] [14,6,1,2,2,2,5,-1,1],p [c,eM,i,eD,g1,g2,gT,g3,hO] [14,6,1,2,2,2,5,-1,1],p [c,eM,i,eD,g1,g2,g3,hP,hQ] [14,6,6,2,2,12,-6,1,10],p [cN,hR,hT,gU,hU,hV,gV,hW] [14,4,12,8,-3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [cN,hX,gU,hY,hZ,i0,d6,i2,i3,i4] [336,76,152,23,8,8,168,412,16,164]]
@[reducible] def c7:List FQ.C:=[p [b9,e,c,f,j,y,b,be,bu,bl,B,g4,gW,g,ba,cb] [2,dR,5954293497,234080490,20,M,80000000400,1959477547,5954294695,1959478347,7438634494,800,-4194836878,dQ,d7,di],p [b9,e,l,o,i,bi,I,f,j,b,d,dw,bX,B,eN,gX] [12,bw,bq,br,92054969524,34589908396,13986480012,bG,bf,439510599354,27090937830,bc,13986475212,78127970004,11874950357,bp],p [b9,e,l,o,q,c,f,j,y,b,d,bX,gY,g4,gZ,h0] [4,bd,b5,b6,22866901684,15827543688,bj,40,bc,bU,bK,7837913388,e9,ea,3309904817,b8],p [bb,e,c,i7,r,j,y,b,be,bu,bl,B,gW,g,ba,cb] [10,1905228200,31780395595,802,2093510120,100,ci,96965734120,10635919009,29771473475,10635918207,36354645998,-20871478332,2661551510,623412630,1837535520],p [bb,e,l,o,J,i,I,r,j,b,d,dw,bX,B,eN,gX] [6,bQ,bz,bA,15586486736,43815904304,fK,bR,60,37683182448,13797025416,M,23082837338,38560872006,5922069151,bx],p [bb,e,l,o,q,c,r,j,y,b,d,bX,gY,g4,gZ,h0] [4,d0,d8,cX,22196084356,16966521992,fO,40,bc,30704815472,cw,8508730716,14541860324,16162956352,3384013391,cZ]]
@[reducible] def c8:List FQ.C:=[p [b9,e,l,o,J,i,bi,f,j,y,b,d,B,h1,z,D,h2] [4,bd,b5,b6,71223966178,466912660674,316475097222,bj,40,bc,bU,bK,94015007408,bK,-17924966523,b8,bK],p [b9,e,l,o,J,i,bi,I,f,j,e3,bl,B,z,D,ca,dY] [4,bd,b5,b6,21395370418,73495557752,9678985056,3726753462,bj,40,bv,935406542,48373432028,g8,b8,149951151888,bc],p [b9,e,l,o,q,c,f,j,b3,b,be,bX,bl,z,D,gl,er] [6,cD,cC,cE,3640152868,22859294994,702241470,60,34876964622,240000001200,6993240006,25654115514,15367280766,-15703471429,cB,M,fp],p [b9,e,l,o,J,c,i,I,f,j,b3,b,d,B,z,D,es] [4,bd,b5,b6,2316208896,dO,20075555812,el,bj,40,bv,bU,bK,fk,bN,b8,M],p [b9,e,l,o,J,c,I,f,j,b3,b,d,B,fT,z,D,cG] [4,bd,b5,b6,4839492130,dO,el,bj,40,bv,bU,bK,21587572602,10037777906,bN,b8,M],p [b9,e,l,o,c,i,I,f,j,b3,b,d,B,z,D,d6,cx] [4,bd,b5,b6,dO,fm,dz,bj,40,bv,bU,bK,ec,bN,b8,f4,M],p [b9,e,l,o,c,i,I,f,j,b,d,B,z,D,d1,d6,ck] [4,bd,b5,b6,6510827080,fm,13036200764,bj,40,bU,bK,ec,bN,b8,bg,2568648214,bg],p [b9,e,l,o,c,i,I,f,j,b3,b,d,B,z,D,d6,cl] [12,bw,bq,br,eQ,9982422876,30734561532,bG,bf,em,bZ,bY,fI,cT,bp,fh,bg],p [b9,e,l,o,J,c,i,I,f,j,b3,b,d,B,z,D,dq] [12,bw,bq,br,2761606308,eQ,21147810556,30734561532,bG,bf,bv,bZ,bY,66962582324,cT,bp,cd],p [b9,e,l,o,c,i,I,f,j,b,d,B,z,D,d1,cH,cG] [500,135068758500,133732670500,26165178500,1408944186440,426626671460,1177860801940,58520122500,5000,19010778369750,989221730250,2762987210620,-611095719875,94536688000,14877270036,646463765720,20014566464],p [b9,e,l,o,c,i,I,f,j,b,d,bu,B,z,D,cH,cx] [4,bd,b5,b6,4640015596,fm,fP,bj,40,153021632700,6978368100,f4,ec,bN,b8,bv,M],p [b9,e,l,o,c,i,I,ce,f,j,b,d,B,z,D,d1,ck] [500,135068758500,133732670500,26165178500,608361527880,826918000740,1269914345540,154118892840,58520122500,5000,19010778369750,989221730250,2762987210620,-611095719875,94536688000,14877270036,20014566464],p [b9,e,l,o,c,i,I,f,j,b,d,bu,B,z,D,cH,cl] [12,bw,bq,br,13920046788,9982422876,fg,bG,bf,457669224640,22330777760,fh,fI,cT,bp,em,bg],p [b9,e,l,o,J,c,i,I,f,j,b,d,B,z,D,cH,dq] [12,bw,bq,br,2761606308,13949787400,21147810556,30734561532,bG,bf,bZ,bY,66962582324,cT,bp,bv,cd],p [b9,e,l,o,i,ce,f,j,b,et,d,bu,B,z,D,eu,ev] [4,bd,b5,b6,8910174532,3200,bj,40,153945965438,2338351704,6054035362,3719476960,23251312948,bN,b8,4187018780,M],p [b9,e,l,o,J,f,j,b3,b,d,bu,bl,B,fT,z,D,cG] [4,bd,b5,b6,8558972290,bj,40,bv,154888646882,5111353918,dO,942679844,20644892758,10980457750,bN,b8,M],p [b9,e,l,o,c,i,I,f,j,b3,b,d,B,z,D,ew,cx] [4,bd,b5,b6,1848668676,7069097260,fP,bj,40,bv,bU,bK,22330774312,bN,b8,f4,M],p [b9,e,l,o,J,c,i,I,f,j,b,d,B,z,D,ey,ck] [44,11886050748,11768475004,2302535708,25478297856,49288322520,81263767932,112693392284,5149770780,440,1672948496538,87051512262,247390366468,-53776423349,8319228544,bn,2233077536],p [b9,e,l,o,c,i,I,f,j,b3,b,d,B,z,D,ew,cl] [12,bw,bq,br,8337352948,15624597940,fg,bG,bf,em,bZ,bY,64200976016,cT,bp,fh,bg],p [b9,e,l,o,J,c,I,f,j,b3,b,be,bl,z,D,cm,cG] [4,bd,b5,b6,4839492130,35344830668,14699937910,bj,40,bv,dc,27347597520,21587572602,bN,b8,fk,M],p [b9,e,l,o,c,I,f,j,b3,b,be,bu,bl,z,D,cm,cx] [4,bd,b5,b6,20644894358,fP,bj,40,bv,dc,25299452310,3534548630,eb,bN,b8,ec,M],p [b9,e,l,o,J,c,I,ce,f,j,b,be,bl,z,D,cm,ck] [4,bd,b5,b6,2048145210,26970789908,6325897150,8374040760,bj,40,dc,21764903680,eb,bN,b8,fk,M],p [b9,e,l,o,c,I,f,j,b3,b,be,bu,bl,z,D,cm,cl] [12,bw,bq,br,64726029994,fg,bG,bf,em,gi,73107010010,7812298970,56388677046,cT,bp,fI,bg],p [b9,e,l,o,c,i,I,f,j,b3,b,be,bl,z,D,cm,dq] [12,bw,bq,br,78121022804,15624597940,33496167840,bG,bf,bv,gi,80919308980,64200976016,cT,bp,66962582324,cd],p [b9,e,l,o,c,i,I,f,j,b3,b,d,bu,B,z,D,cx] [4,bd,b5,b6,1848668676,fm,fP,bj,40,bv,153021632700,6978368100,f4,ec,bN,b8,M],p [b9,e,l,o,J,c,i,I,f,j,b,d,B,z,D,ez,ck] [20,5402750340,5349306820,1046607140,13674554670,18597400800,44550840660,51224269220,2340804900,200,760431134790,39568869210,116256548740,-24443828795,3781467520,dj,976971422],p [b9,e,l,o,c,i,I,f,j,b3,b,d,bu,B,z,D,cl] [12,bw,bq,br,8337352948,9982422876,fg,bG,bf,em,457669224640,22330777760,fh,fI,cT,bp,bg],p [b9,e,l,o,J,i,bi,I,f,j,e3,bl,B,bO,bV,ca,dY] [4,bd,b5,b6,21395370418,73495557752,9678985056,3726753462,bj,40,bv,935406542,48373432028,g8,b8,149951151888,bc],p [b9,e,l,o,c,f,j,b3,b,d,bL,dw,bX,bl,bO,bV,er] [6,cD,cC,cE,14775790798,702241470,60,fp,228417646899,4883121693,3338214432,M,39063982602,6993240006,-15703471429,cB,fp],p [b9,e,l,o,J,c,i,I,f,j,b3,b,d,B,bO,bV,es] [4,bd,b5,b6,2316208896,dO,20075555812,el,bj,40,bv,bU,bK,fk,bN,b8,M],p [b9,e,l,o,q,c,i,f,j,b3,b,be,bl,B,bO,bV,d1] [4,bd,b5,b6,4187018780,9302174000,12651794300,bj,40,8374040760,dc,ea,ea,9294575148,bN,b8,M],p [b9,e,l,o,i,ce,f,j,b,et,d,bu,B,bO,bV,eu,ev] [4,bd,b5,b6,8910174532,3200,bj,40,153945965438,2338351704,6054035362,3719476960,23251312948,bN,b8,4187018780,M]]
@[reducible] def c9:List FQ.C:=[p [b9,e,l,o,q,c,f,j,b3,b,be,dw,bX,bl,bO,bV,ey] [300,81041255100,80239602300,15699107100,126069165915,1713022618208,35112073500,3000,1562559400080,0xae4bda1a8f0,282312749148,935406266,1338830151660,740301850320,-361980400595,56722012800,19531992501],p [b9,e,l,o,q,c,f,j,b3,b,be,bX,bl,B,bO,bV,ez] [4,bd,b5,b6,5673425400,13398461220,bj,40,19539428440,dc,el,9678981060,dz,3711881308,bN,b8,M],p [A,e,t,h,c,bi,dZ,f,g,b,d,W,cn,bW,eB,U,go] [6,cD,cC,cE,32100485242,49255898268,fp,702241470,60,219755299677,13545468915,7132778778,M,cB,6993240006,17571075708,425200304],p [A,t,c,bi,f,V,g,y,b,d,bt,bh,W,z,bP,cb,co] [12,bq,62359900052,52989200596,f3,e9,bf,cc,bZ,bY,bw,92819322868,eg,cV,bp,br,62359912040],p [A,t,h,c,bi,f,V,g,y,b,d,bt,W,cp,z,bP,dr] [12,bq,br,gc,52989200596,f3,e9,bf,cc,bZ,bY,bw,eg,62359912040,cV,bp,30459410828],p [A,h,c,bi,f,V,g,y,b,d,bt,W,cp,cI,gp,eC,ba] [12,br,gc,22529789768,f3,e9,bf,cc,bZ,bY,bw,30738488372,31900501212,30459410828,fB,bp,bq],p [A,e,J,c,I,f,V,g,y,b,d,bC,fU,U,e0,e1,cy] [6,cD,dG,35725766976,17862886485,dW,dV,60,bn,dL,dE,cV,13317069535,17571075708,cC,cE,cB],p [A,e,t,h,i,f,V,g,y,be,d,W,U,ds,dt,gq,h5] [12,bw,bq,br,42651614732,40191955760,ek,bf,cc,912517361748,gi,eg,35142151416,-4831172981,bp,86270115872,71730611496],p [A,e,t,h,J,c,f,g,y,b,d,U,ds,dt,gq,bB,h6] [2,dR,dQ,d7,dP,19347223486,234080490,20,M,76043113479,3956886921,5857025236,810949204,di,bK,eb,7438634494],p [A,e,t,J,c,f,V,g,y,b,d,W,U,fV,cb,fW,h7] [12,bw,bq,9370711444,gc,f3,e9,bf,cc,bZ,bY,53268278140,35142151416,cV,br,bp,62359912040],p [bb,e,l,o,J,i,r,j,y,b,d,bX,B,h1,z,D,h2] [2,b7,b2,b0,197808059564,238001823372,bm,20,M,bS,bJ,161441406970,47678321042,bJ,-9125052253,b1,bJ],p [bb,e,l,o,J,i,bi,ce,r,j,e3,bl,B,z,D,ca,dY] [6,bQ,bz,bA,37683185826,ga,13313123118,3894457796,bR,60,292562584,fK,72057035046,e4,bx,ft,bn],p [bb,e,l,o,J,i,ce,r,j,e3,bX,bl,B,z,D,ca,dY] [6,bQ,bz,bA,50996308944,ga,3894457796,bR,60,292562584,13313123118,fK,72057035046,e4,bx,ft,bn],p [bb,e,l,o,q,c,r,j,b3,b,be,bX,bl,z,D,gl,er] [12,de,dh,dl,8286531740,46116846912,dN,bf,68747703252,116358880944,14992706016,49295779020,31740787536,-31124574305,dd,bc,fM],p [bb,e,l,o,J,c,i,I,r,j,b3,b,d,B,z,D,es] [2,b7,b2,b0,990400116,cu,fS,df,bm,20,ci,bS,bJ,db,bI,b1,bg],p [bb,e,l,o,J,c,I,r,j,b3,b,d,B,fT,z,D,cG] [2,b7,b2,b0,2419746065,cu,df,bm,20,ci,bS,bJ,10793786301,4851184621,bI,b1,bg],p [bb,e,l,o,c,i,I,r,j,b3,b,d,B,z,D,d6,cx] [2,b7,b2,b0,cu,eW,fy,bm,20,ci,bS,bJ,e6,bI,b1,1103110074,bg],p [bb,e,l,o,c,i,I,r,j,b,d,B,z,D,d1,d6,ck] [2,b7,b2,b0,3657198362,eW,6685804716,bm,20,bS,bJ,e6,bI,b1,cd,1452028439,cd],p [bb,e,l,o,c,i,I,r,j,b3,b,d,B,z,D,d6,cl] [6,bQ,bz,bA,6784574706,3984985446,dJ,bR,60,bv,cF,ch,fi,e5,bx,f7,cd],p [bb,e,l,o,J,c,i,I,r,j,b3,b,d,B,z,D,dq] [12,de,dh,dl,1755380316,13569149412,19135358572,31740787536,dN,bf,bv,92114446416,24244434528,65956356332,g7,dd,cd],p [bb,e,l,o,J,c,i,I,r,j,b,d,B,z,D,cH,cG] [2,b7,b2,b0,7270930686,3657198362,fS,df,bm,20,bS,bJ,db,bI,b1,ci,bg],p [bb,e,l,o,c,i,I,r,j,b,d,bu,B,z,D,cH,cx] [2,b7,b2,b0,2554088288,eW,4187021182,bm,20,15903962773,3489184051,1103110074,e6,bI,b1,ci,bg],p [bb,e,l,o,c,i,I,ce,r,j,b,d,B,z,D,d1,ck] [250,47630705000,66538787750,15585315750,340987520130,398365610490,632441608040,87121706340,52337753000,2500,1919050967000,505092386000,1373946910370,-304905942125,45938388000,7270930686,10174987564],p [bb,e,l,o,c,i,I,r,j,b,d,bu,B,z,D,cH,cl] [6,bQ,bz,bA,7662264864,3984985446,eZ,bR,60,47014051589,11165388883,f7,fi,e5,bx,bv,cd],p [bb,e,l,o,J,c,i,I,r,j,b,d,B,z,D,cH,dq] [12,de,dh,dl,1755380316,16360496332,19135358572,31740787536,dN,bf,92114446416,24244434528,65956356332,g7,dd,bv,cd],p [bb,e,l,o,i,ce,r,j,b,d,bu,bl,B,z,D,eu,ev] [2,b7,b2,b0,5989869334,1604,bm,20,17418264747,1974882077,2261523298,935095362,11457952146,bI,b1,2093509388,bg],p [bb,e,l,o,J,i,I,r,j,b3,b,d,bu,B,z,D,cG] [2,b7,b2,b0,9532455588,fS,237259434,bm,20,ci,16483170187,2909976637,cu,db,bI,b1,bg],p [bb,e,l,o,c,i,I,r,j,b3,b,d,bu,B,z,D,cx] [2,b7,b2,b0,1158414828,eW,4187021182,bm,20,ci,15903962773,3489184051,1103110074,e6,bI,b1,bg],p [bb,e,l,o,J,i,I,r,j,b,d,B,z,D,ey,ew,ck] [22,4191502040,5855413322,1371507786,39958195578,95069977266,29127649514,4605722264,220,168876485096,44448129968,150914229884,-26831722907,4042578144,dj,29063794302,1116538768],p [bb,e,l,o,c,i,I,r,j,b3,b,d,B,z,D,ew,cl] [6,bQ,bz,bA,4870917944,7812298970,eZ,bR,60,bv,cF,ch,32100488008,e5,bx,f7,cd],p [bb,e,l,o,J,c,I,r,j,b3,b,be,bl,z,D,cm,cG] [2,b7,b2,b0,2419746065,17906495824,7349968957,bm,20,ci,ct,13506094426,10793786301,bI,b1,db,bg],p [bb,e,l,o,c,I,r,j,b3,b,be,bu,bl,z,D,cm,cx] [2,b7,b2,b0,10556527669,4187021182,bm,20,ci,ct,12482021821,1767274315,9398112841,bI,b1,e6,bg]]
@[reducible] def c10:List FQ.C:=[p [bb,e,l,o,J,c,I,ce,r,j,b,be,bl,z,D,cm,ck] [2,b7,b2,b0,1024072605,13719475444,3162948577,4187020380,bm,20,ct,10714747506,9398112841,bI,b1,db,bg],p [bb,e,l,o,c,I,r,j,b3,b,be,bu,bl,z,D,cm,cl] [6,bQ,bz,bA,33065256467,eZ,bR,60,bv,fE,36050392003,3906149485,28194338523,e5,bx,fi,cd],p [bb,e,l,o,c,I,r,j,b3,b,be,bu,bl,z,D,cm,dq] [12,de,dh,dl,71713206774,33496167852,dN,bf,bv,116358880944,72100784006,7812298970,56388677046,g7,dd,65956356332,cd],p [bb,e,l,o,J,c,i,I,r,j,b,d,B,z,D,ez,ck] [10,1905228200,2661551510,623412630,5998755675,11307624510,20598377010,26450656280,2093510120,100,76762038680,20203695440,57289752710,-12196237685,1837535520,209351019,488485711],p [bb,e,l,o,c,i,I,r,j,b3,b,d,bu,B,z,D,cl] [6,bQ,bz,bA,4870917944,3984985446,eZ,bR,60,bv,47014051589,11165388883,f7,fi,e5,bx,cd],p [bb,e,l,o,J,i,bi,ce,r,j,e3,bl,B,bO,bV,ca,dY] [6,bQ,bz,bA,37683185826,ga,13313123118,3894457796,bR,60,292562584,fK,72057035046,e4,bx,ft,bn],p [bb,e,l,o,c,r,j,b3,b,d,bL,dw,bX,bl,bO,bV,er] [12,de,dh,dl,30956064524,dN,bf,fM,93194172342,9766243386,5670202860,bc,77121739200,14992706016,-31124574305,dd,fM],p [bb,e,l,o,J,c,i,I,r,j,b3,b,d,B,bO,bV,es] [2,b7,b2,b0,990400116,cu,fS,df,bm,20,ci,bS,bJ,db,bI,b1,bg],p [bb,e,l,o,q,c,i,r,j,b3,b,be,bl,B,bO,bV,d1] [2,b7,b2,b0,2093509388,5052871822,6325897154,bm,20,4187020380,ct,cw,cw,4479583242,bI,b1,bg],p [bb,e,l,o,i,ce,r,j,b,et,d,bu,B,bO,bV,eu,ev] [2,b7,b2,b0,4119678610,1604,bm,20,16483169385,935095362,2909977439,2261523298,11457952146,bI,b1,2093509388,bg],p [bb,e,l,o,q,c,r,j,b3,b,be,dw,bX,bl,bO,bV,ey] [300,57156846000,79846545300,18702378900,147451468545,1712581372724,62805303600,3000,1542434880240,2882497369248,295393687344,1103110598,1298581111380,760426370460,-360371577560,55126065600,19280436003],p [bb,e,l,o,q,c,r,j,b3,b,be,bX,bl,B,bO,bV,ez] [2,b7,b2,b0,2836712702,7101015428,bm,20,9769714220,ct,df,4839490526,fy,1688236322,bI,b1,bg],p [x,e,t,h,q,c,bi,dZ,r,g,b,d,cn,bW,eB,U,go] [12,de,dh,dl,77121737760,66611679416,112777354092,fM,dN,bf,75366364896,27594050832,bc,dd,14992706016,34865113980,eo],p [x,t,q,c,f,V,g,y,b,d,bt,bh,W,z,bP,cb,co] [3,dX,36681089143,16988409611,3007412045,3635465081,30,dj,ef,en,dT,23370654655,e7,252371425,dS,dK,cj],p [x,t,h,q,c,f,V,g,y,b,d,bt,W,cp,z,bP,dr] [3,dX,dK,36681089143,32746091956,3007412045,3635465081,30,dj,ef,en,dT,e7,cj,252371425,dS,7612972310],p [x,h,q,c,f,V,g,y,b,d,bt,W,cp,cI,gp,eC,ba] [3,dK,29068116833,32746091956,3007412045,3635465081,30,dj,ef,en,dT,e7,8144710035,7612972310,1401410543,dS,dX],p [x,e,q,i,f,V,g,y,b,d,bC,U,e0,e1,cy,h9,gj] [2,b7,cW,11908590994,1668446130,2087148154,20,M,bS,bJ,5589056015,5810852330,b2,b0,b1,cj,3028606507],p [x,e,q,f,V,g,y,b,et,d,bC,U,e0,e1,cy,bB,ha] [3,dT,7270928599,2502669195,3130722231,30,dj,ef,cj,en,504742850,8716278495,dX,dK,dS,e7,19093613757],p [x,e,q,c,f,V,g,y,b,bC,U,e0,e1,cy,d5,d3,hb] [3,dT,7270928599,19093613757,2502669195,3130722231,30,dj,29089720236,504742850,8716278495,dX,dK,dS,e7,ch,cj]]
@[reducible] def c11:List FQ.C:=[p [A,t,h,q,bi,f,g,b,bH,be,N,d2,bt,bh,cn,bW,co,gr] [1,fe,52330357,5295151888,9291812765,eT,10,39733862040,dA,1889207786,dA,fB,270137517,13923724185,11089090,f5,8291049643,5424708426],p [A,e,t,h,c,f,g,b,bH,be,bL,N,d2,W,bW,eB,U,gs] [1,270137517,fe,52330357,3514339963,eT,10,40000000200,bg,7553044666,5697104150,bg,5394125399,3561441345,f5,3398617537,2928512618,22178180],p [A,t,h,c,bi,f,g,b,bH,be,N,d2,W,cn,bW,co,bE,bF] [1,fe,52330357,5424708426,9162256227,eT,10,39733862040,dA,1889207786,dA,fB,129556538,11089090,f5,2866341217,-3074307333,-270137517],p [A,t,h,c,bi,dZ,f,g,b,bH,d,N,W,cn,bW,co,cJ,cK] [2,dQ,d7,10849416852,18324512454,11320527118,234080490,20,75696668307,212600152,3771055773,212600152,259113076,22178180,di,5732682434,-5968522988,180091678],p [A,t,h,c,bi,f,g,b,bH,be,N,d2,W,cn,bW,co,eE,eF] [1,fe,52330357,5424708426,9162256227,eT,10,39733862040,dA,1889207786,dA,fB,129556538,11089090,f5,2866341217,2804169816,270137517],p [A,t,h,J,c,b4,f,V,g,y,b,d,N,bt,bh,gu,bW,eG] [4,b5,b6,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,bd,14310464412,191909215,b8,12471982408],p [A,t,J,c,b4,f,V,g,y,b,d,N,bt,bh,z,bP,cb,eG] [4,b5,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,bd,14310464412,cv,b8,b6,12471982408],p [A,t,h,c,bi,f,g,b,bH,d,N,bt,W,cp,cI,du,eC,eN] [4,b5,b6,58422278048,33421917004,bj,40,gf,bc,7076369766,bc,bd,3612264976,10633500404,2960969744,21576501596,b8,5482838119],p [A,t,h,c,bi,f,g,b,bH,d,N,bt,W,cp,cI,du,gv,bD] [4,b5,b6,58422278048,33421917004,bj,40,gf,bc,7076369766,bc,bd,3612264976,10633500404,2960969744,21576501596,3213957607,b8],p [A,t,h,c,bi,f,g,b,bH,d,N,bt,W,cp,cI,du,cq,bP] [4,b5,b6,58422278048,33421917004,bj,40,gf,bc,7076369766,bc,bd,3612264976,10633500404,2960969744,21576501596,3213957607,b8],p [A,e,c,bi,f,V,g,y,b,d,bh,W,bC,ba,cr,gw,eH,cL] [6,cD,31179950026,26494600298,dW,dV,60,bn,dL,dE,44788836332,dG,cV,cC,cE,dI,cB,dI],p [A,e,c,bi,f,V,g,y,b,d,bh,W,bC,gx,cM,cb,eI,cL] [6,cD,31179950026,26494600298,dW,dV,60,bn,dL,dE,44788836332,dG,cV,dI,cC,cE,cB,dI],p [A,e,c,bi,f,V,g,y,b,d,bh,W,bC,gy,cM,eJ,cy,cL] [6,cD,31179950026,26494600298,dW,dV,60,bn,dL,dE,44788836332,dG,cV,dI,cC,cE,cB,dI],p [A,J,c,I,f,V,g,y,b,d,bt,bC,fU,gz,gA,dr,gB,cL] [6,dG,25081577064,7218696573,dW,dV,60,bn,dL,dE,cD,cV,13317069535,cC,cE,5338129218,cB,5322094956],p [A,e,h,i,b4,f,V,g,y,b,d,bh,W,gC,w,bO,ba,gD] [12,bw,br,42651614732,43135057936,40191955760,ek,bf,cc,bZ,bY,51127964456,eg,28595553560,-43135057936,13101479893,bq,bp],p [A,e,t,h,i,b4,f,V,g,y,b,d,bh,W,w,ds,dt,hf] [12,bw,bq,br,42651614732,71730611496,40191955760,ek,bf,cc,bZ,bY,108319071576,eg,-71730611496,13101479893,bp,57191107120],p [A,e,t,h,c,f,V,g,y,b,bh,W,w,ds,dt,d5,e2,d3] [4,bd,b5,b6,11438221424,dp,dm,40,bc,dc,13229914344,dn,dx,cv,b8,1033756988,dx,ea],p [A,e,J,c,b4,f,V,g,y,b,d,N,bh,w,gE,ba,cr,bo] [4,bd,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,13229914344,dx,cv,b5,b6,b8],p [A,e,t,c,b4,f,g,y,be,d,bh,cf,w,fV,cb,fW,hh,hi] [8,2161100136,2139722728,2203991216,7837913388,38528773324,80,1116538768,608344907832,320000001600,29840177196,eb,-26634139070,5203275163,418642856,1512587008,18982277378,16165320288],p [A,e,h,c,f,g,bL,N,W,bk,w,bs,U,bM,ba,bD,ca,cO] [12,bw,br,fb,bG,bf,fc,fR,fz,fv,eX,eU,gb,-23040338037,bq,bp,fw,cc],p [A,e,h,f,g,b,d,w,U,bM,ba,bD,cs,bT,fX,gF,bB,gG] [4,bd,b6,bj,40,bU,bK,16276741874,44267534220,-5818635799,b5,b8,13485394954,M,27063815756,50794064554,24107056410,dO],p [A,e,h,q,b4,f,g,b,d,U,bM,ba,bD,bT,fX,bB,gH,d4] [42,11345775714,2197874994,219778447634,96736117430,4915690290,420,1596905383059,83094625341,122997529956,17029933284,11233544322,7941081792,9673611743,220755219038,394720739322,13485394954,543155794094],p [A,h,b4,f,g,b,N,bt,w,U,bM,ba,bD,cs,fX,gF,bB,eK] [4,b6,18541328756,bj,40,dc,5275849228,bd,-4469954498,1693591408,-2097418839,b5,b8,19347223486,ek,26327888022,12969378650,bc],p [A,e,h,c,f,g,b,d,W,w,U,bM,ba,bD,dv,cs,bT,hj] [4,bd,b6,44122312518,bj,40,bU,bK,30778808446,14417001794,40548054060,bN,b5,b8,4812011956,6813642918,M,21870508718],p [A,e,h,q,c,f,g,b,d,w,U,bM,ba,bD,cP,bB,d4,fY] [8,2161100136,418642856,22144723664,76272355176,936321960,80,304172453916,ea,-10244853844,2938393256,8596357197,2139722728,1512587008,bc,86350290408,73495554860,el],p [A,e,h,c,b4,f,g,b,d,bh,w,bM,ba,bD,hk,bB,d4,eK] [4,bd,b6,ek,7890517380,bj,40,bU,bK,4160010136,-7937030304,3617784215,b5,b8,dP,37638964288,22860812216,bc],p [A,e,h,J,i,f,g,b,d,W,bk,w,U,bM,ba,bD,cz,cA] [4,bd,b6,f2,f0,bj,40,bU,bK,fq,f9,fF,40854898488,g8,b5,b8,dz,bc],p [A,e,t,h,c,f,g,bL,N,W,bk,w,bs,U,cq,cQ,ca,cO] [12,bw,bq,br,fb,bG,bf,fc,fR,fz,fv,eX,eU,gb,23040338037,bp,fw,cc],p [A,e,t,h,c,i,f,g,b,d,bk,w,bs,U,cq,cQ,dv,bT] [12,bw,bq,br,24443973928,36731958932,bG,bf,bZ,bY,6363689180,34107875024,37377328256,fN,e8,bp,6642766724,bn],p [A,e,t,h,q,c,f,g,b,d,bL,w,bs,eL,U,cq,cQ,cP] [12,bw,bq,br,3462548072,eQ,bG,bf,463293901232,16706101168,14070440716,-8374040760,28863748724,14877268712,fN,e8,bp,bn],p [A,e,t,h,J,i,f,g,b,d,W,bk,w,U,cq,cQ,cz,cA] [4,bd,b5,b6,f2,f0,bj,40,bU,bK,fq,f9,fF,40854898488,7680112679,b8,dz,bc],p [A,e,t,h,c,f,g,bL,N,W,bk,w,bs,U,bP,cR,ca,cO] [12,bw,bq,br,fb,bG,bf,fc,fR,fz,fv,eX,eU,gb,bp,23040338037,fw,cc]]
@[reducible] def c12:List FQ.C:=[p [A,e,t,h,c,i,f,g,b,d,bk,w,bs,U,bP,cR,dv,bT] [12,bw,bq,br,24443973928,36731958932,bG,bf,bZ,bY,6363689180,34107875024,37377328256,fN,bp,e8,6642766724,bn],p [A,e,t,h,q,c,f,g,b,d,bL,w,bs,eL,U,bP,cR,cP] [12,bw,bq,br,3462548072,eQ,bG,bf,463293901232,16706101168,14070440716,-8374040760,28863748724,14877268712,fN,bp,e8,bn],p [A,e,t,h,J,i,f,g,b,d,W,bk,w,U,bP,cR,cz,cA] [4,bd,b5,b6,f2,f0,bj,40,bU,bK,fq,f9,fF,40854898488,b8,7680112679,dz,bc],p [A,t,h,J,c,b4,f,V,g,y,b,d,N,w,bE,bF,bo,fZ] [4,b5,b6,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,dx,-14310464412,g5,b8,cv],p [A,h,J,c,b4,f,V,g,y,b,d,N,w,bE,bF,bo,g0,ba] [4,b6,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,dx,-14310464412,g5,b8,cv,b5],p [A,t,h,c,f,g,bL,N,W,bk,w,bs,bE,bF,bo,cg,ca,cO] [12,bq,br,fb,bG,bf,fc,fR,fz,fv,eX,eU,119323045260,-3241650204,bp,23040338037,fw,cc],p [A,t,h,c,i,f,g,b,d,bk,w,bs,bE,bF,bo,cg,dv,bT] [12,bq,br,24443973928,36731958932,bG,bf,bZ,bY,6363689180,34107875024,37377328256,74661494540,-3241650204,bp,e8,6642766724,bn],p [A,t,h,c,b4,f,g,b,d,bk,w,bE,bF,bo,cg,hm,cP,bB] [36,9628752276,1883892852,19556985290,20979720018,4213448820,360,1368776042622,71223964578,110243332290,284628154572,223984483620,-9724950612,6806641536,43998891831,3530691934,fd,392106998770],p [A,t,h,J,i,f,g,b,d,W,bk,w,bE,bF,bo,cg,cz,cA] [4,b5,b6,f2,f0,bj,40,bU,bK,fq,f9,fF,39774348420,g5,b8,7680112679,dz,bc],p [A,t,h,J,c,b4,f,V,g,y,b,d,N,w,cJ,cK,bo,gI] [4,b5,b6,dn,dC,dD,dp,dm,40,bc,dH,dU,dB,dx,-13950281056,360183356,b8,cv],p [A,J,c,b4,f,V,g,y,b,d,bk,bs,cJ,cK,bo,gJ,ba,cr] [16,8311164052,71451529956,23817181980,12830956214,10958312294,160,2233077536,608344907832,31655095368,7939060660,26634139070,12218492400,1440733424,3025174016,-2910519209,4279445456,837285712],p [A,t,h,J,c,i,f,g,b,bH,d,bk,w,bs,cJ,cK,bo,gK] [12,bq,br,8261108992,1109591568,63754752900,bG,bf,bZ,cc,bY,6307223296,20596478040,44133026748,48945114176,bd,bp,9641872821],p [A,t,h,J,c,i,b4,f,V,g,y,b,d,w,bs,eE,eF,bo] [6,cC,cE,dG,26860952272,17996143562,8864814704,dW,dV,60,bn,dL,dE,-8864814704,12303948635,158553700,cD,cB],p [x,t,h,q,b4,r,g,b,bH,be,d2,bt,bh,W,cn,bW,co,gr] [8,2129241208,498730104,180587495517,eo,1674808096,80,75209635784,eo,11337748916,44845137376,1524182560,114176749324,75184902728,98456313,1470028416,67947988042,44814133434],p [x,e,t,h,q,c,bi,r,g,b,bH,be,N,d2,bW,eB,U,gs] [4,d0,d8,cX,16216666392,37649346096,37034181980,fO,40,38786293648,bc,6752944732,bc,21241092932,cZ,13929878816,11621704660,98456313],p [x,t,h,q,c,bi,dZ,r,g,b,bH,d,N,cn,bW,co,bE,bF] [16,4258482416,997460208,121176918710,87985927210,148727465798,89690274752,3349616192,160,119375392595,1642339658,31043878973,1642339658,196912626,2940056832,46267709216,-49096964912,-3048365120],p [x,t,h,q,c,bi,dZ,r,g,b,bH,d,N,cn,bW,co,cJ,cK] [48,12775447248,2992380624,363530756130,263957781630,446182397394,269070824256,10048848576,480,358126177785,4927018974,93131636919,4927018974,590737878,8820170496,138803127648,-144242529616,3048365120],p [x,t,h,q,c,bi,r,g,b,bH,be,N,d2,cn,bW,co,eE,eF] [8,2129241208,498730104,60588459355,43992963605,74363732899,1674808096,80,75209635784,eo,13801258403,eo,44845137376,98456313,1470028416,23133854608,23024299896,1524182560],p [x,t,h,q,c,b4,f,V,g,y,b,d,N,bt,bh,gu,bW,eG] [2,b2,b0,cW,fJ,5605518056,fr,cY,20,M,16398740059,2994406765,dk,b7,7176339186,116238461,b1,6303072938],p [x,t,q,c,b4,f,V,g,y,b,d,N,bt,bh,z,bP,cb,eG] [2,b2,cW,fJ,5605518056,fr,cY,20,M,16398740059,2994406765,dk,b7,7176339186,d9,b1,b0,6303072938],p [x,t,h,q,c,r,g,b,bH,d,N,bt,W,cp,cI,du,eC,eN] [2,b2,b0,32055230876,29445219514,bm,20,15771109774,M,3622037050,M,b7,18517090990,5429806690,1535132718,10620546466,b1,2704364773],p [x,t,h,q,c,bi,r,g,b,bH,d,N,bt,cp,cI,du,gv,bD] [2,b2,b0,13538139886,29445219514,18517090990,bm,20,15771109774,M,3622037050,M,b7,5429806690,1535132718,10620546466,1601843461,b1],p [x,t,h,q,c,r,g,b,bH,d,N,bt,W,cp,cI,du,cq,bP] [2,b2,b0,32055230876,29445219514,bm,20,15771109774,M,3622037050,M,b7,18517090990,5429806690,1535132718,10620546466,1601843461,b1],p [x,e,q,c,f,V,g,y,b,be,bL,bh,bC,ba,cr,gw,eH,cL] [6,bQ,46057221888,6671862824,5005338390,6261444462,60,bn,fE,3060521870,ff,45598172390,1009485700,bz,bA,cj,bx,cj],p [x,e,q,c,f,V,g,y,b,be,bL,bh,bC,gx,cM,cb,eI,cL] [6,bQ,46057221888,6671862824,5005338390,6261444462,60,bn,fE,3060521870,ff,45598172390,1009485700,cj,bz,bA,bx,cj],p [x,e,q,c,f,V,g,y,b,be,bL,bh,bC,gy,cM,eJ,cy,cL] [6,bQ,46057221888,6671862824,5005338390,6261444462,60,bn,fE,3060521870,ff,45598172390,1009485700,cj,bz,bA,bx,cj],p [x,q,c,f,V,g,y,b,d,bu,bt,bC,fU,gz,gA,dr,gB,cL] [12,77502840474,40648682046,10010676780,12522888924,bf,cc,99420248067,16938632877,14611603302,de,2018971400,ff,dh,dl,9649499220,dd,10557084840],p [x,e,h,q,i,b4,f,g,y,b,d,bh,cf,gC,w,bO,ba,gD] [2,b7,b0,10352405796,1203780318,1540738338,9581300976,20,M,bS,bJ,7270627346,5000001500,1188334500,-6540739838,1456426673,b2,b1],p [x,e,t,h,q,i,b4,f,g,y,b,d,bh,cf,w,ds,dt,ho] [2,b7,b2,b0,12729074796,1203780318,2729072838,9581300976,20,M,bS,bJ,9647296346,5000001500,-7729074338,1456426673,b1,2376669000],p [x,e,t,h,q,c,f,g,y,b,d,N,bh,cf,w,ds,dt,hp] [2,b7,b2,b0,10107172692,2621902104,8270349924,20,M,17479590415,1913556409,1418121786,5714443190,4344525974,-5762647760,1128688910,b1,900708630],p [x,e,q,c,b4,f,g,y,b,d,N,bh,cf,w,gE,ba,cr,bo] [2,b7,eP,f6,1080850356,fQ,20,M,16398740059,2994406765,dk,6795293546,cY,cU,d9,b2,b0,b1],p [x,e,t,q,c,i,f,g,y,b,d,N,bh,cf,w,fV,cb,fW] [2,b7,b2,eP,f6,1080850356,fQ,20,M,18020015593,1373131231,1778405238,6795293546,cY,cU,d9,b0,b1]]
@[reducible] def c13:List FQ.C:=[p [x,e,h,q,r,g,bL,N,W,bk,w,bs,U,bM,ba,bD,ca,cO] [18,3429410760,1122142734,g9,3768318216,180,f1,10696464844,38074773058,62696085742,gh,26218251616,gg,-34514288973,4790792718,3307563936,gd,fd],p [x,e,h,r,g,b,d,bk,w,U,bM,ba,bD,bT,hq,bB,gG,hr] [3,dT,dK,628053036,30,ef,en,6859737722,26789561525,34856450657,-5536152686,dX,dS,209351019,16168873222,28194338523,7509125522,4116838169],p [x,e,h,q,r,g,b,d,w,U,bM,ba,bD,dv,cs,bT,bB,fY] [2,b7,b0,4175204910,bm,20,bS,bJ,ej,dF,bI,b2,b1,2542273058,6859737722,bg,11936487960,7346071018],p [x,e,h,q,r,g,b,d,w,U,bM,ba,bD,cs,bT,bB,d4,gH] [164,31245742480,10223967132,1154489406016,34333565968,1640,1258897434352,331340605216,409646599408,1295783089876,-51981654877,43649444764,30135582528,52203996128,35744260328,1489086509796,1564136090868,48599475912],p [x,e,h,q,c,b4,r,g,b,d,w,U,ba,bD,cs,bB,d4,eK] [1,190522820,62341263,2917955020,5032403360,3209931701,209351012,10,7676203868,2020369544,-830807387,1243811391,266155151,183753552,2379124314,7018988527,2087148154,bg],p [x,e,h,q,c,r,g,b,w,bs,U,bM,ba,bD,bT,d5,e2,d3] [2,b7,b0,cW,fu,bm,20,ct,ej,9402010780,dF,bI,b2,b1,bg,-18811817438,2055939762,cw],p [x,e,h,q,c,r,g,b,d,w,U,bM,ba,bD,cP,bB,d4,fY] [4,d0,cX,41870202272,38604338568,fO,40,30704815472,cw,-5290131256,1041442148,4266523201,d8,cZ,M,43175145204,36580073100,df],p [x,e,h,q,c,b4,r,g,b,d,bh,w,bM,ba,bD,bB,d4,eK] [4,d0,cX,eh,39162607952,cw,fO,40,30704815472,cw,4541251692,-8081478176,3568686471,d8,cZ,37592451364,22623338500,bc],p [x,e,h,i,bi,r,g,b,d,W,bk,w,U,bM,ba,bD,cz,cA] [6,bQ,bA,ed,ee,bR,60,cF,ch,36512935654,ei,ep,fH,e4,bz,bx,dJ,bn],p [x,e,h,q,i,r,g,b,d,W,bk,w,U,bM,ba,bD,cz,cA] [6,bQ,bA,ee,ed,bR,60,cF,ch,58452375870,ei,ep,fH,e4,bz,bx,dJ,bn],p [x,e,t,h,q,r,g,bL,N,W,bk,w,bs,U,cq,cQ,ca,cO] [18,3429410760,4790792718,1122142734,g9,3768318216,180,f1,10696464844,38074773058,62696085742,gh,26218251616,gg,34514288973,3307563936,gd,fd],p [x,e,t,h,q,i,b4,r,g,b,d,w,bs,U,cq,cQ,cs,bT] [2,b7,b2,b0,6717477968,5859423446,cu,bm,20,bS,bJ,ej,5084546116,dF,dM,b1,fu,bg],p [x,e,t,h,q,c,r,g,b,d,bL,w,bs,eL,U,cq,cQ,cP] [2,b7,b2,b0,16087814454,cu,bm,20,16301338683,3091808141,1897861894,-1395673460,4922427677,2423643341,dF,dM,b1,bg],p [x,e,t,h,q,i,r,g,b,d,W,bk,w,U,cq,cQ,cz,cA] [6,bQ,bz,bA,ee,ed,bR,60,cF,ch,58452375870,ei,ep,fH,eS,bx,dJ,bn],p [x,e,t,h,q,r,g,bL,N,W,bk,w,bs,U,bP,cR,ca,cO] [18,3429410760,4790792718,1122142734,g9,3768318216,180,f1,10696464844,38074773058,62696085742,gh,26218251616,gg,3307563936,34514288973,gd,fd],p [x,e,t,h,q,i,b4,r,g,b,d,w,bs,U,bP,cR,cs,bT] [2,b7,b2,b0,6717477968,5859423446,cu,bm,20,bS,bJ,ej,5084546116,dF,b1,dM,fu,bg],p [x,e,t,h,q,c,r,g,b,d,bL,w,bs,eL,U,bP,cR,cP] [2,b7,b2,b0,16087814454,cu,bm,20,16301338683,3091808141,1897861894,-1395673460,4922427677,2423643341,dF,b1,dM,bg],p [x,e,t,h,i,bi,r,g,b,d,W,bk,w,U,bP,cR,cz,cA] [6,bQ,bz,bA,ed,ee,bR,60,cF,ch,36512935654,ei,ep,fH,bx,eS,dJ,bn],p [x,t,h,q,c,b4,f,g,y,b,d,cf,w,bE,bF,bo,bB,fZ] [2,b2,b0,eP,f6,1778405238,fQ,20,M,bS,bJ,cY,cU,eO,dy,b1,dk,d9],p [x,h,q,c,b4,f,g,y,b,d,cf,w,bE,bF,bo,bB,g0,ba] [2,b0,eP,f6,1778405238,fQ,20,M,bS,bJ,cY,cU,eO,dy,b1,dk,d9,b2],p [x,t,h,q,bi,r,g,N,bk,w,bs,bE,bF,bo,bB,cg,ca,cO] [6,bz,bA,19246863286,14416233994,bR,60,fy,22623338222,66766903790,fy,59329874762,g6,bx,f1,eS,ft,bn],p [x,t,h,i,bi,r,g,b,d,w,bE,bF,bo,cg,dv,cs,bT,hs] [30,7984654530,1870237890,1712752437732,1724002312222,6280530360,300,230286116040,60611086320,933302720490,1948052541330,-5715684600,5512606560,367161908865,311100912040,270693510740,35150829771,66114639162],p [x,t,h,b4,g,b,d,bk,w,bE,bF,bo,bB,cg,cs,bT,gL,ht] [538,143191471238,33539599494,1859940188390,5380,4129797680984,0xfd13cb45d0,168882505512,844412247262,2473912472086,-102501277160,98859410976,3075727179902,497968817273,1980457528556,21724739056,31637754036,112630844456],p [x,t,h,q,b4,r,g,b,d,bk,w,bE,bF,bo,bB,cg,gL,hu] [6,bz,bA,34745552638,ch,26065010250,60,cF,ch,11311669250,21812790486,14668324042,g6,bx,56388677046,3130722231,bn,24808904178],p [x,t,h,q,c,r,g,b,d,bk,w,bE,bF,bo,bB,cg,cP,hw] [2,b2,b0,15254886342,cu,bm,20,bS,bJ,5680214794,db,13998889358,dy,b1,21587572602,dM,bg,df],p [x,t,h,i,bi,r,g,b,d,W,bk,w,bE,bF,bo,cg,cz,cA] [6,bz,bA,ed,ee,bR,60,cF,ch,36512935654,ei,ep,59329874762,g6,bx,eS,dJ,bn],p [x,t,h,q,c,f,V,g,y,b,w,bE,bF,bo,d5,e2,d3,fZ] [2,b2,b0,cW,fJ,fr,cY,20,M,ct,cU,eO,dy,b1,dk,cU,cw,d9],p [x,h,q,c,f,V,g,y,b,w,bE,bF,bo,d5,e2,d3,g0,ba] [2,b0,cW,fJ,fr,cY,20,M,ct,cU,eO,dy,b1,dk,cU,cw,d9,b2],p [x,t,h,q,c,r,g,b,w,bs,bE,bF,bo,d5,e2,d3,cg,bT] [2,b2,b0,cW,fu,bm,20,ct,ej,9402010780,12333033134,dy,b1,-18811817438,2055939762,cw,dM,bg],p [x,q,c,b4,f,g,y,b,d,N,cf,w,cJ,cK,bo,gJ,ba,cr] [6,32483218788,5704005600,3242551068,25891900128,60,bn,49196220177,8983220295,2092664646,13574003100,-18909218814,-21147971918,b7,bx,3656279319,bz,bA],p [x,t,h,q,i,b4,r,g,b,bH,d,bk,w,bs,cJ,cK,bo,gK] [6,bz,bA,40641464580,19808626458,1760150250,bR,60,cF,bn,ch,4578353232,12812313522,19049325876,23981679826,b7,bx,4805530383],p [x,t,h,q,c,f,g,y,b,d,N,bk,cf,w,bs,eE,eF,bo] [42,11178516342,2618333046,258265254092,139061309064,78867479964,420,5861828532,383284154055,23971929249,40589061066,20305187890,43830111234,-23503608630,44702808330,6200069890,8001958440,7717649184]]
@[reducible] def c14:List FQ.C:=[p [A,e,J,c,b4,f,V,g,y,b,d,N,bh,bC,ba,cr,gM,eH,cS] [2,dR,dP,fC,fD,fa,f8,20,M,fL,fj,fA,6614957172,cv,dQ,d7,da,di,da],p [A,e,J,c,b4,f,V,g,y,b,d,N,bh,bC,gN,cM,cb,eI,cS] [2,dR,dP,fC,fD,fa,f8,20,M,fL,fj,fA,6614957172,cv,da,dQ,d7,di,da],p [A,e,J,c,b4,f,V,g,y,b,d,N,bh,bC,gO,cM,eJ,cy,cS] [2,dR,dP,fC,fD,fa,f8,20,M,fL,fj,fA,6614957172,cv,da,dQ,d7,di,da],p [A,J,c,b4,f,V,g,y,b,d,N,bt,bC,ba,cr,gP,dr,gQ,cS] [2,dP,fC,fD,fa,f8,20,M,fL,fj,fA,dR,cv,110373137,d7,424557545,7155232206,di,da],p [x,e,q,c,b4,f,V,g,y,b,d,N,bh,bC,ba,cr,gM,eH,cS] [4,d0,eh,eV,eR,fo,fs,40,bc,fl,fG,eY,13590587092,fx,d8,cX,dg,cZ,dg],p [x,e,q,c,b4,f,V,g,y,b,d,N,bh,bC,gN,cM,cb,eI,cS] [4,d0,eh,eV,eR,fo,fs,40,bc,fl,fG,eY,13590587092,fx,dg,d8,cX,cZ,dg],p [x,e,q,c,b4,f,V,g,y,b,d,N,bh,bC,gO,cM,eJ,cy,cS] [4,d0,eh,eV,eR,fo,fs,40,bc,fl,fG,eY,13590587092,fx,dg,d8,cX,cZ,dg],p [x,e,c,r,g,y,b,hx,be,bu,gR,hy,U,e0,e1,cy,bB,gV] [2,b7,4228895638,bm,20,M,ct,521,7270929120,cW,521,-4174296308,5810852330,b2,b0,b1,eb,7270930162],p [x,q,c,b4,f,V,g,y,b,d,N,bt,bC,ba,cr,gP,dr,gQ,cS] [4,eh,eV,eR,fo,fs,40,bc,fl,fG,eY,d0,fx,118126759,cX,946493845,14352678372,cZ,dg],p [x,t,h,q,c,f,g,y,b,d,N,gR,hA,cf,w,cJ,cK,bo,gI] [6,bz,bA,32483218788,5704005600,25891900128,60,bn,49196220177,8983220295,2092664646,3242551068,3242551068,13574003100,-18909218814,-21147971918,b7,bx,3656279319]]
end _F130_1
private theorem _k10:FQ.allOk 1 _F130_1.c0=true:=by decide +kernel
private theorem _k11:FQ.allOk 2 _F130_1.c1=true:=by decide +kernel
private theorem _k12:FQ.allOk 3 _F130_1.c2=true:=by decide +kernel
private theorem _k13:FQ.allOk 6 _F130_1.c3=true:=by decide +kernel
private theorem _k14:FQ.allOk 7 _F130_1.c4=true:=by decide +kernel
private theorem _k15:FQ.allOk 8 _F130_1.c5=true:=by decide +kernel
private theorem _k16:FQ.allOk 9 _F130_1.c6=true:=by decide +kernel
private theorem _k17:FQ.allOk 15 _F130_1.c7=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F130_1.c8=true:=by decide +kernel
private theorem _k19:FQ.allOk 16 _F130_1.c9=true:=by decide +kernel
private theorem _k20:FQ.allOk 16 _F130_1.c10=true:=by decide +kernel
private theorem _k21:FQ.allOk 17 _F130_1.c11=true:=by decide +kernel
private theorem _k22:FQ.allOk 17 _F130_1.c12=true:=by decide +kernel
private theorem _k23:FQ.allOk 17 _F130_1.c13=true:=by decide +kernel
private theorem _k24:FQ.allOk 18 _F130_1.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x69b3r0:Rules53 .g 64 ⟨10000003000,9790651988,-9398112841,2087148154,5589056015,-7676203768,-1548316927,0,190522820,120,139567346,9696573412,-2905426165,10,266155151,62341263,183753552⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o6:=h.q.he.1;have o7:=h.q.he.2;have o8:=h.q.hv.1;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t3:=h.q.hr;have t4:=h.q.ha;have t5:=h.q.hX;have t7:=h.limit;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j8,y4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·exact FQ.g15 _k17 3 t0 t2 h.q.hs t9 t8 o5 o2 un ue ezr erz q3 q4 j8 y4
  ·rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact FQ.g16 _k19 10 t0 t1 t5 o6 o8 t9 t8 o5 o2 ut ez erz az q3 q4 q0
   ·exact FQ.g16 _k19 11 t0 t1 t5 o6 o8 h.q.hv.2 t4 t9 t8 av ezr erz q3 q4 q0 q7
   ·rcases h.zeros60 with ⟨q5,j0⟩|⟨q5,j0⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩|⟨q5,j0,j4,j2⟩
    ·exact FQ.g16 _k19 12 t0 t1 t5 o6 o8 t4 t9 t8 av ez ezr erz q3 q4 q5 j0
    ·exact FQ.g16 _k19 13 t0 t1 t5 o7 t2 t9 t8 t7 o2 un ez ezr q3 q4 q0 j0
    ·exact FQ.g16 _k19 14 t0 t1 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 j2
    ·rcases h.zero66 with q1|q1|q1|q1
     ·exact False.elim (FQ.f1 _k10 0 q5 q1)
     ·exact False.elim (FQ.f3 _k12 0 j0 q1)
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k10 0 q5 q2)
      ·exact False.elim (FQ.f3 _k12 0 j0 q2)
      ·exact FQ.g16 _k19 15 t0 t1 t5 o6 t2 t3 t9 t8 t7 o2 ut erz hz.hw q3 q4 q2
      ·exact FQ.g16 _k19 16 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1 j5
      ·exact FQ.g16 _k19 17 t0 t1 t5 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q1 q2
      ·exact FQ.g16 _k19 18 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1 q2
      ·exact FQ.g16 _k19 19 t0 t1 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q2
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k10 0 q5 q2)
      ·exact False.elim (FQ.f3 _k12 0 j0 q2)
      ·exact FQ.g16 _k19 20 t0 t1 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 q2
      ·exact FQ.g16 _k19 21 t0 t1 t5 t2 o8 t3 t9 t8 o2 ut ue erz q3 q4 q1 j5
      ·exact FQ.g16 _k19 22 t0 t1 t5 t2 o8 t3 t4 t9 t8 o2 ut erz q3 q4 j2 q2
      ·exact FQ.g16 _k19 23 t0 t1 t5 t2 o8 t3 t9 t8 o2 ut ue erz q3 q4 q1 q2
      ·exact FQ.g16 _k19 24 t0 t1 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 q1 q2
    ·exact FQ.g16 _k19 25 t0 t1 t5 o8 t4 t9 t8 o2 ut ue ezr erz q3 q4 j4 j2
    ·rcases h.neg hz with q1|⟨q1,j1⟩
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k10 0 q5 q2)
      ·exact False.elim (FQ.f3 _k12 0 j0 q2)
      ·exact FQ.g16 _k19 26 t0 t1 t5 o6 o8 t3 t9 t8 t7 o2 ut ue erz q3 q4 q2
      ·exact FQ.g16 _k19 27 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut ue erz q3 q4 j5
      ·exact FQ.g16 _k19 28 t0 t1 t5 o6 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q1 q2
      ·exact FQ.g16 _k19 29 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1 q2
      ·exact FQ.g16 _k19 19 t0 t1 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q2
     ·rcases h.zero67 with q2|q2|q2|⟨q2,j5⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k10 0 q5 q2)
      ·exact False.elim (FQ.f3 _k12 0 j0 q2)
      ·exact FQ.g16 _k19 30 t0 t1 t5 o6 t2 t3 t9 t8 t7 o2 un ezr q3 q4 q1 q2
      ·exact FQ.g16 _k19 31 t0 t1 t5 t2 t3 t9 t8 t7 o2 un ue ezr q3 q4 q1 j5
      ·exact FQ.g16 _k20 0 t0 t1 t5 o6 t2 t3 t4 t9 t8 o2 un ezr q3 q4 q1 q2
      ·exact FQ.g16 _k20 1 t0 t1 t5 t2 t3 t9 t8 t7 o2 un ue ezr q3 q4 q1 q2
      ·exact FQ.g16 _k20 2 t0 t1 t5 t2 t3 t9 t8 t7 o2 un ue ezr q3 q4 q1 q2
    ·rcases h.zero67 with q1|q1|q1|⟨q1,j1⟩|q1|q1|q1
     ·exact False.elim (FQ.f1 _k10 0 q5 q1)
     ·exact False.elim (FQ.f3 _k12 0 j0 q1)
     ·exact FQ.g16 _k19 26 t0 t1 t5 o6 o8 t3 t9 t8 t7 o2 ut ue erz q3 q4 q1
     ·exact FQ.g16 _k19 27 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut ue erz q3 q4 j1
     ·exact FQ.g16 _k20 3 t0 t1 t5 o6 t2 o8 t3 t9 t8 o2 ut erz q3 q4 j2 q1
     ·exact FQ.g16 _k20 4 t0 t1 t5 t2 o8 t3 t9 t8 t7 o2 ut ue erz q3 q4 q1
     ·exact FQ.g16 _k19 19 t0 t1 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q1
  ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩
   ·exact FQ.g16 _k20 5 t0 t1 t5 o6 o8 h.q.hv.2 t4 t9 t8 av ezr erz q3 q4 q0 q7
   ·exact FQ.g16 _k20 6 t0 t1 t5 t2 t9 t8 t7 o2 ut uv rb ez ezr q3 q4 q7
   ·exact FQ.g16 _k20 7 t0 t1 t5 o6 t2 o8 t3 t9 t8 t7 o2 ut erz q3 q4 q8
   ·exact FQ.g16 _k20 8 t0 t1 t5 o7 t2 o8 t9 t8 t7 o2 un ezr erz q3 q4 q8
   ·exact FQ.g16 _k20 9 t0 t1 t5 o8 t4 t9 t8 o2 re ut ue erz q3 q4 q9 q8
   ·exact FQ.g16 _k20 10 t0 t1 t5 o7 t2 t9 t8 t7 o2 un rb ez ezr q3 q4 q8
   ·exact FQ.g16 _k20 11 t0 t1 t5 o7 t2 t9 t8 t7 o2 un ez ezr erz q3 q4 q8
  ·exact FQ.g15 _k17 4 t0 t1 t5 o6 o8 t3 t9 t8 o2 ut rb ez erz q3 q4
  ·exact FQ.g15 _k17 5 t0 t1 t5 o7 t2 t9 t8 o5 o2 ut ez kz kwz q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o4:=h.pay.floor;have o5:=h.pay.pos;have o7:=h.q.he.2;have o9:=h.q.hv.2;have t1:=h.q.hL;have t2:=h.q.hi;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j8⟩|⟨q3,q4,j8⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·rcases splitGap53 h.q.hp (by decide) (63) with q5|q5
    ·exact FQ.g17 _k22 13 t1 t5 o7 h.q.ha t9 t8 o2 o4 un uk cm hg ie lf q4 q0 q5
    ·rcases h.bucket hg with q1|⟨q1,j1⟩|⟨q1,j1⟩|⟨q1,j1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q2|q2
      ·exact FQ.g16 _k20 12 h.q.hc t1 t5 o7 t2 o9 h.q.hK t9 t8 o2 ut lf q4 q5 q1 q2
      ·exact FQ.g17 _k22 14 h.q.hc t1 t5 o7 t2 o9 t9 t8 o2 o4 un av uk q4 q5 q1 q2
     ·exact FQ.g17 _k22 15 t1 t5 o7 t2 o9 h.q.hK t9 t8 o2 o4 ut av lf q4 q0 q1 j1
     ·exact FQ.g17 _k22 16 t1 t5 o7 t2 o9 h.q.hK t9 t8 o2 o4 ut av lf q4 q0 q1 j1
     ·exact FQ.g17 _k22 17 t1 t5 o7 t2 o9 t9 t8 o2 o4 un av uk lf q4 q0 q1 j1
   ·exact FQ.g17 _k22 18 t1 t5 o7 t2 h.q.ha h.b0 h.so t8 o5 o2 ut av cm hg q3 q4 q0
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q5|q5
    ·exact FQ.g16 _k20 13 t1 o7 t2 h.b0 h.so t8 o5 o2 ut cm hg ie q3 q4 q0 q5
    ·exact FQ.g17 _k22 19 t1 o7 t2 h.q.ha h.b0 h.so t8 o5 o2 ut av cm hg q3 q4 q0 q5
   ·exact FQ.g16 _k20 14 t1 t5 o7 t2 h.b0 h.so t8 o5 o2 ut cm ie gr q3 q4 q0
  ·rcases id hp with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f3 _k12 1 q3 q0)
   ·exact FQ.g16 _k20 15 t5 o7 t2 h.b0 h.so t8 o5 o2 ut cm ie gr her q3 j8 q7
   ·exact FQ.g17 _k22 20 t1 t5 o7 t2 t9 t8 o2 o4 ut av cm ie gr her hw j8 q0
  ·exact FQ.g17 _k22 21 t1 t5 o7 t2 o9 t9 t8 o2 o4 ut av cm gr her hw q3 j8
  ·exact FQ.g17 _k22 22 t1 t5 o7 t2 t9 t8 o2 o4 ut av cm ie gr her hw q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have t0:=h.q.hc;have t2:=h.q.hi;have t8:=h.cz;have w0:=h.b0;have w1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k24 4 t0 o7 t2 h.q.ha w0 w1 t8 o5 o2 ut av hg hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k22 23 t0 o7 t2 w0 w1 t8 o5 o2 un uv hg hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k24 5 t0 o7 t2 h.q.ha w0 w1 t8 o5 o2 ut av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k22 24 t0 o7 t2 w0 w1 t8 o5 o2 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k24 6 t0 o7 t2 h.q.ha w0 w1 t8 o5 o2 ut av hg hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k22 25 t0 o7 t2 w0 w1 t8 o5 o2 un uv hg hs wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q7,q9,q8,j9,y2⟩
    ·rcases step53 w (0) with q5|q5
     ·exact FQ.g18 _k24 7 t0 t2 h.bi t8 o5 o2 h.oddLimit un ue yn hk q6 wax0 wax1 wax2 q0 q5
     ·rcases step53 i (0) with q1|q1
      ·exact FQ.g16 _k20 16 t0 o7 h.q.hv.1 w0 w1 t8 o5 o2 ut hs q6 wax0 wax1 wax2 q5 q1
      ·exact FQ.g16 _k20 17 t0 o7 w0 w1 t8 o5 o2 re ut hs q6 wax0 wax1 wax2 q0 q1
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q5|q5
     ·exact False.elim (FQ.f2 _k11 0 o7 vr q5)
     ·exact FQ.g16 _k20 18 t0 o7 t2 w0 w1 t8 o5 o2 hs q6 wax0 wax1 wax2 q0 y2 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k24 8 o7 t2 h.q.ha w0 w1 t8 o5 o2 ut av cm hs hL hX lmu q6 y q0
   ·exact FQ.g17 _k22 26 o7 t2 w0 w1 t8 o5 o2 ut ue cm hs rv lmu xmu q6 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have o2:=h.pay.pole.1;have o5:=h.pay.pos;have o7:=h.q.he.2;have o8:=h.q.hv.1;have o9:=h.q.hv.2;have t0:=h.q.hc;have t1:=h.q.hL;have t2:=h.q.hi;have t4:=h.q.ha;have t5:=h.q.hX;have t8:=h.cz;have t9:=h.bi;have w0:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,j3⟩|⟨q6,j3⟩|⟨q6,j3⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k15 0 o8 o9 t4 w0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k15 1 o8 o9 t4 w0 h.so hg hw high.eq wax0)
   ·exact FQ.g17 _k22 27 t0 t5 o7 o8 t4 w0 t8 o5 o2 ut hg la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
    ·exact FQ.g17 _k22 28 t0 t1 t5 o7 o8 t4 w0 t8 o5 o2 ut hg la high.eq wax0 wax1 q0
    ·exact FQ.g17 _k22 29 t0 t1 t5 o7 t2 w0 t8 o5 o2 ut av hg la high.eq wax0 wax1 q0
   ·exact FQ.g17 _k22 30 t0 o7 t2 t4 w0 t8 o5 o2 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.g17 _k22 31 t0 t1 o7 t2 o8 w0 t8 o5 o2 ut av hg la high.eq wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8,j9⟩|⟨q0,q7,q9,q8,j9⟩
    ·exact FQ.g17 _k23 0 t0 t5 o7 t9 t8 uv av ie lm high.eq high.w2 q6 wax0 wax1 wax2 q0 q7
    ·rcases splitGap53 h.q.hp (by decide) (20) with q5|q5
     ·exact False.elim (FQ.f6 _k13 1 o7 o8 o9 t4 hg lm q5)
     ·rcases h.vCases with q1|⟨q1,j1,y0,j6,y1,y8⟩
      ·rcases step53 k (53) with q2|q2
       ·rcases step53 a (0) with j7|j7
        ·exact FQ.g17 _k23 1 t0 t5 t9 t8 o2 ut lm high.eq q6 wax0 wax1 wax2 q8 q5 q1 q2 j7
        ·exact FQ.g17 _k23 2 t0 t5 o7 t9 t8 o2 ut high.eq q6 wax0 wax1 wax2 q7 q9 q8 q1 j7
       ·rcases step53 p (194) with j7|j7
        ·exact FQ.g17 _k23 3 t0 t5 o7 t9 t8 o2 ut high.eq q6 wax0 wax1 wax2 q9 q8 q1 q2 j7
        ·exact FQ.g17 _k23 4 t0 t5 o7 t2 t4 t9 t8 o2 ut high.eq q6 wax1 wax2 q9 q1 q2 j7
      ·exact FQ.g17 _k23 5 t0 t5 o7 t2 t9 t8 o2 high.eq high.w2 q6 wax0 wax1 wax2 q8 q1 j1 y8
    ·rcases h.vCases with q5|⟨q5,j0,j4,j2,y9,y5⟩
     ·rcases step53 k (53) with q1|q1
      ·exact False.elim (FQ.f8 _k15 3 o7 lm high.eq q6 wax0 q7 q5 q1)
      ·rcases step53 p (194) with q2|q2
       ·rcases step53 a (0) with j7|j7
        ·exact False.elim (FQ.f9 _k16 0 o7 high.eq q6 wax0 q9 q8 q5 q1 q2 j7)
        ·exact FQ.g17 _k23 6 t0 t5 o7 t2 t9 t8 o2 ut high.eq q6 wax0 wax1 wax2 q8 q5 q1 j7
       ·exact FQ.g17 _k23 7 t0 t5 o7 t2 t4 t9 t8 o2 ut hg high.eq wax0 wax1 wax2 q5 q1 q2
     ·exact False.elim (FQ.f6 _k13 0 o7 t2 high.w2 q9 q5 j0)
    ·exact FQ.g17 _k23 8 t0 t5 o8 o9 t9 t8 o2 ut ie lm high.eq q6 wax0 wax1 wax2 q7 q8
    ·exact FQ.g17 _k23 9 t0 t5 o7 o8 t9 t8 o2 ut ie lm high.eq q6 wax0 wax1 wax2 q7 q8
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8,j9⟩|⟨q0,q7,q9,q8,j9⟩
     ·exact FQ.g17 _k23 10 t0 t1 t5 o7 t9 t8 uv av ie lm high.eq high.w2 q6 wax0 y7 q0 q7
     ·exact FQ.g17 _k23 11 t0 t1 t5 o7 o8 t4 t9 t8 o2 ut high.eq high.w2 q6 wax0 y7 q9 q8
     ·exact FQ.g17 _k23 12 t0 t1 t5 o7 t2 t9 t8 o2 ut uv high.eq high.w2 high.w5 q6 wax0 y7 q8
     ·exact FQ.g17 _k23 13 t0 t1 t5 o7 o8 t9 t8 o2 ut ie lm high.eq q6 wax0 y7 q7 q8
     ·exact FQ.g17 _k23 13 t0 t1 t5 o7 o8 t9 t8 o2 ut ie lm high.eq q6 wax0 y7 q7 q8
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8⟩|⟨q0,q7,q9,q8,j9⟩|⟨q0,q7,q9,q8,j9⟩
     ·exact FQ.g17 _k23 14 t0 t1 t5 o7 t9 t8 uv av ie lm high.eq high.w2 q6 wax1 ge8 q0 q7
     ·exact FQ.g17 _k23 15 t0 t1 t5 o7 o8 t4 t9 t8 o2 ut high.eq high.w2 q6 wax1 ge8 q9 q8
     ·exact FQ.g17 _k23 16 t0 t1 t5 o7 t2 t9 t8 o2 ut uv high.eq high.w2 high.w5 q6 wax1 ge8 q8
     ·exact FQ.g17 _k23 17 t0 t1 t5 o8 o9 t9 t8 o2 ut ie lm high.eq q6 wax1 ge8 q7 q8
     ·exact FQ.g17 _k23 17 t0 t1 t5 o8 o9 t9 t8 o2 ut ie lm high.eq q6 wax1 ge8 q7 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q7,q9,q8,j9,y2⟩
   ·rcases hb2 q6 with q5|⟨q5,j0⟩|q5
    ·exact FQ.g17 _k23 18 t1 t5 o7 t2 t4 w0 t8 o5 o2 ut la high.eq q6 j3 y q0 q5
    ·exact FQ.g17 _k23 19 t5 o7 t2 t4 w0 t8 o5 o2 ut la high.eq q6 j3 y q0 q5 j0
    ·rcases h.mains60 high with ⟨q1,j1⟩|⟨q1,j1,y0,j6⟩|⟨q1,j1,y0,j6⟩|⟨q1,j1,y0,j6,y1⟩|⟨q1,j1,y0,j6,y1⟩
     ·exact FQ.g17 _k23 20 t1 t5 o7 o9 t9 t8 av lm high.eq high.w2 q6 j3 y q0 q5 q1 j1
     ·rcases step53 p (53) with q2|q2
      ·exact FQ.g17 _k23 21 t1 t5 o8 o9 t9 t8 o2 ut high.eq q6 j3 y q5 j1 y0 j6 q2
      ·rcases step53 b (0) with j7|j7
       ·exact FQ.g17 _k23 22 t1 t5 t4 t8 o2 ut lm high.eq q6 j3 y q0 q5 y0 j6 q2 j7
       ·exact FQ.g17 _k23 23 t1 t5 o7 t4 t9 t8 o2 ut lm high.eq q6 j3 y q0 q5 q2 j7
     ·rcases step53 r (85) with q2|q2
      ·exact False.elim (FQ.f6 _k13 2 o7 t4 lm q6 q0 j1 q2)
      ·exact FQ.g17 _k23 24 t1 t5 o7 t2 t9 t8 o2 ut lm high.eq q6 j3 y q0 q5 j6 q2
     ·exact FQ.g17 _k23 25 t1 t5 o8 o9 t9 t8 o2 ut ie lm high.eq q6 j3 y q5 j1 j6
     ·exact FQ.g17 _k23 25 t1 t5 o8 o9 t9 t8 o2 ut ie lm high.eq q6 j3 y q5 j1 j6
   ·rcases hb2 q6 with q5|⟨q5,j0⟩|q5
    ·exact FQ.g17 _k23 26 t1 t5 o7 t2 w0 h.so t8 o5 o2 high.eq q6 j3 y q0 q7 y2 q5
    ·exact FQ.g17 _k23 27 t5 o7 t2 w0 h.so t8 o5 o2 high.eq q6 j3 y q0 q7 y2 q5 j0
    ·rcases h.mains60 high with ⟨q1,j1⟩|⟨q1,j1,y0,j6⟩|⟨q1,j1,y0,j6⟩|⟨q1,j1,y0,j6,y1⟩|⟨q1,j1,y0,j6,y1⟩
     ·exact False.elim (FQ.f1 _k10 0 j9 q1)
     ·exact FQ.g17 _k23 28 t1 t5 o7 t2 t9 t8 o2 high.eq high.w2 q6 j3 y q0 q7 y2 q5 j6
     ·exact False.elim (FQ.f6 _k13 3 o7 t2 high.w2 q0 q7 y0)
     ·exact False.elim (FQ.f6 _k13 4 ie high.w2 q0 q7 j1)
     ·exact False.elim (FQ.f6 _k13 4 ie high.w2 q0 q7 j1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q6 with q0|⟨q0,q7,q9⟩|q0
   ·exact FQ.g18 _k24 9 t1 t5 o7 t2 w0 t8 o5 o2 ut av yn ya la high.eq q6 j3 y q0
   ·exact FQ.g17 _k23 29 o7 t2 t4 w0 t8 o5 o2 ut av la high.eq q6 j3 y q0 q7 q9
   ·exact FQ.g17 _k23 30 t1 t5 o7 o8 t4 t9 t8 o2 h.pay.floor ut lm high.eq high.w2 q6 j3 y q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k23 31 t1 t5 o7 t2 w0 t8 o5 o2 ut av lm la high.eq high.w2 q6 j3 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end ProofsCaseGPay64x72p5

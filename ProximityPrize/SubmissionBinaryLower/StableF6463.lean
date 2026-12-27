import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsStableF6463
namespace ProximityPrize.SubmissionBinaryLower
namespace _F903_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gK:=a (a (a (a (a (a (a (m 921810308 (s v0 v1)) (m 360905324 v1)) (m (-526093084) v2)) (m 201980718 v3)) (m 233167213 (s v4 v5))) (m (-435147331) v6)) (m (-78871641) (s v7 v5))) (m 65472412 v8)
def gL:=a (a (a (a (a (a (a (m 313513874 (s v0 v1)) (m 156757107 v1)) (m (-245700146) v2)) (m 54133908 v3)) (m 68716764 (s v4 v5))) (m (-122850073) v6)) (m (-22681936) (s v7 v5))) (m 20827349 v8)
def gM:=a (a (a (a (a (a (a (m 100000360 (s v0 v1)) (m 350 v1)) (m (-93793538) v2)) (m 35526298 v3)) (m 42053771 (s v4 v5))) (m (-25297564) v6)) (m (-15340958) (s v7 v5))) (m 12954346 v8)
def gN:=m 4 (a (s v3 v4) v7)
def gO:=m 150000500 v9
def gP:=m 2 (k 64)
def gQ:=m 11187493 v10
def gR:=m 3718483 v11
def gS:=s v4 v6
def gT:=a (a gK (m 50 v6)) gO
def gU:=m 3 (k 64)
def gV:=m 4 (a (s v3 v4) v5)
def gW:=m (-2) (k 64)
def gX:=m 2 v13
def gY:=s (a (a (s (m 2 v4) v7) z1) v6) v12
def gZ:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def cm:=T (a (a (a gM gO) (m 1609579 v10)) (m 719683 v11)) z0
def e:=L z0 v8
def ca:=L z0 v6
def j:=L z0 v2
def bG:=L z0 v4
def b:=L v1 v0
def g:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def br:=L (a (a v6 v0) v2) z1
def cN:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cw:=E (a (s v3 v4) v7) z0
def r:=L z0 v10
def cu:=L z0 v11
def d7:=L (k 2) v9
def q:=L (a v0 v2) z1
def w:=L z0 v9
def c:=L (m 2 v5) v9
def fR:=L v3 (n z1)
def h:=L z0 v0
def bl:=L v6 v4
def eI:=L (a (n z1) z1) v3
def z:=L v2 z0
def fq:=L v3 (s v12 (m 2 v7))
def bo:=E v2 z1
def dd:=E v12 z1
def bp:=L v5 z0
def fu:=E v6 z0
def eM:=L (k 2) v4
def fv:=L (a (s v12 (m 2 v7)) z1) v3
def fw:=L (a v4 (m 2 v7)) (m 2 v12)
def i:=L (n (k 64)) v10
def d:=L z0 v5
def gu:=L v7 (a v4 v0)
def eN:=L (k 64) gN
def eO:=L (m (-9) gN) v11
def b3:=L z0 v1
def gv:=L (a (a v4 v0) v1) z1
def gw:=L z0 (a (a v2 v5) v0)
def gx:=L (m 4 (a (s v2 v3) v5)) (n (k 64))
def gy:=L (s v3 v4) (m 2 (k 7))
def dN:=L v5 (a v3 v0)
def de:=L (m 2 v2) (a v3 v0)
def df:=L z0 (a (a v3 v7) v0)
def bm:=L (m 11 gN) v11
def eP:=L gN (m 64 (n (k 2)))
def cv:=L (m 2 (a (k 7) z1)) gS
def cJ:=L (m 64 (a (n (k 2)) z1)) gN
def b4:=T (a (a (a (a (a gM (m 50 v6)) gO) (m (-28028758) v13)) (m 1609579 v10)) (m 719683 v11)) z0
def f:=L v6 z1
def gz:=L z0 (s v12 v14)
def gA:=L (s v12 v14) v12
def cd:=L (s v13 (k 64)) v8
def x:=L (k 64) v13
def ce:=L (s (m 11 gN) (m 15 (k 64))) v11
def eQ:=L (s gX v0) v4
def cK:=L (a v12 gX) (a v3 (m 2 v7))
def bc:=T (a (a (a (a (a gM (m 50 v6)) gO) (m (-28028758) v12)) (m 1609579 v10)) (m 719683 v11)) z0
def bx:=L (s v12 (k 64)) v8
def bq:=L (k 64) v12
def bO:=L gN (n (k 64))
def eR:=L (s (a (m 2 v12) v4) v0) (a (m 2 v3) (m 2 v7))
def I:=L z0 v12
def B:=L (a v0 v2) v6
def eS:=L v12 v4
def eT:=L (a (k 64) v6) v4
def eU:=L z0 gN
def cL:=L (m (-15) (k 64)) v11
def l:=E v3 (s v4 v7)
def eV:=L v14 (k 64)
def cM:=L (m (-10) (k 64)) v11
def bz:=L (m 4 (s (s (a v12 gX) v7) v4)) v14
def eW:=L v13 (k 64)
def bs:=L (s (m 4 v12) (m 2 (a v4 v0))) v13
def eX:=L v14 gP
def bj:=L gP v10
def cf:=L gW v11
def eY:=L v13 gP
def eZ:=L v14 gU
def cg:=L (m 6 (k 64)) v11
def dO:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def f0:=L (k 64) v6
def gB:=E v3 (s v4 v5)
def gC:=L v7 gU
def gD:=L (s (m 4 v6) (m 2 (a v4 v0))) v7
def gE:=L v3 (k 9)
def dP:=L v13 gU
def fx:=L (a (k 9) z1) v3
def gF:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def gG:=L v4 v3
def fy:=L (a v0 v1) v4
def gH:=E v2 (s v3 v5)
def gI:=L v5 z1
def gJ:=L v2 (n z1)
def cO:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b6:=E v12 (k 64)
def bH:=L (m 4 (k 64)) v10
def bI:=L (m 30 (k 64)) v11
def dQ:=L (a z1 z1) v7
def f1:=L (s v14 (k 64)) v10
def f2:=L gP v13
def f3:=L (a (m (-6) (k 64)) (m 5 v14)) v11
def el:=L (s v13 (k 64)) v10
def cE:=L gP v12
def V:=L (a (m (-6) (k 64)) (m 5 v13)) v11
def em:=L v13 (s (m 4 v12) (k 64))
def fz:=L gP v0
def fA:=E v0 (k 64)
def b7:=L (m 4 v12) v10
def b8:=L (m 4 v12) v13
def en:=E v8 v12
def bE:=E v12 gU
def bF:=L (m 2 v12) (m 3 v8)
def cF:=L (m 4 (k 64)) v8
def eo:=L (k 64) v7
def f6:=L (a v4 z1) v5
def ep:=E v5 (s (a (m 2 v7) v6) v4)
def fB:=E gV (m 0 (k 64))
def fC:=E gV (m 1 (k 64))
def bf:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v12) v0)
def er:=L (a v4 z1) v7
def o:=E v7 (s (a gX v12) v4)
def es:=E gN gP
def et:=L (m 0 (k 64)) v11
def dC:=E gN gU
def dD:=L (m (-13) (k 64)) v11
def eu:=E gN (m 4 (k 64))
def fD:=E gV (m 5 (k 64))
def fE:=L v4 (k 44)
def d8:=E gN (m 5 (k 64))
def d9:=L (m (-3) (k 64)) v11
def fF:=L (a (k 44) z1) v4
def N:=L (a v2 (m 3 v5)) v12
def b5:=G (m 2 (s (m 3 v4) gX)) (a (m 3 (s v12 v0)) v6)
def b9:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def b1:=E v13 (k 64)
def bg:=E gN (m 6 (k 64))
def bh:=L (m (-12) (k 64)) v11
def da:=L v3 z1
def dE:=L (a v0 v1) z1
def fG:=L (k 64) v5
def fH:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def fI:=L (s v2 v3) (m 2 (k 20))
def fJ:=L z0 v3
def fK:=L (k 64) v4
def fL:=E v2 (s (a (m 2 v4) v3) v0)
def fM:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def fN:=L (m 2 (a (k 20) z1)) (s v0 v1)
def fO:=L v0 (k 42)
def f7:=L z0 (s (a (s (m 2 v4) v7) v6) v12)
def ev:=L (s (a (m 3 v6) v2) (m 2 v0)) gY
def f8:=L (a (k 42) z1) v4
def cG:=L v1 z0
def fP:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def ew:=L (a z0 z1) v1
def dF:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def f9:=L gZ (s (a (m 3 v3) v1) (m 2 v0))
def dG:=E v1 z1
def dH:=E v5 z1
def fQ:=L v5 (a z1 (s v5 v7))
def fa:=L (a v0 v1) v3
def fb:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def ey:=E v4 (s (a (m 2 v6) v5) v2)
def fc:=L gZ z0
def fS:=L (s v5 v7) (m 2 z0)
def fd:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def fe:=E v5 (s (a (m 2 v7) v6) v3)
def ff:=E v7 (k 64)
def fg:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def fT:=L v2 (k 52)
def ez:=L gY z0
def fU:=L (s (a (m 3 v6) v2) (m 2 v0)) z1
def fV:=L (a (k 52) z1) v3
def eA:=L (m 7 (k 64)) gN
def eB:=L (m (-9) (k 64)) v11
def eC:=L (m 8 (k 64)) gN
def eD:=E v13 gP
def eE:=E v8 v13
def bZ:=L (m (-6) (k 64)) v11
def eF:=E v13 gU
def eG:=L gX (m 3 v8)
def eH:=L (m 4 (k 64)) v13
def db:=T (a (a (a gL gO) (m 3119778 v10)) (m 1157072 v11)) z0
def dI:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fW:=L z0 v7
def fX:=L v7 (n z1)
def fY:=L v2 (a v3 v7)
def b2:=T (a (a (a (a (a gL (m 81661753 v6)) gO) (m (-47191225) v13)) (m 3119778 v10)) (m 1157072 v11)) z0
def A:=L (a v2 v5) z1
def ba:=T (a (a (a (a (a gL (m 81661753 v6)) gO) (m (-47191225) v12)) (m 3119778 v10)) (m 1157072 v11)) z0
def fh:=L gS (m 2 (k 15))
def fi:=L (m 2 (a (k 15) z1)) gS
def fj:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def dJ:=L (a v6 v5) (a v4 v0)
def fZ:=L v1 z1
def fk:=L (k 2) v0
def g0:=L (s v0 v1) (m 2 z0)
def dK:=L (m 2 (a z0 z1)) gS
def dc:=L (m 2 v2) v4
def g1:=L gS (m 2 (k 22))
def fl:=L (m 2 (a (k 22) z1)) gS
def g2:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def g3:=L v2 (k 42)
def fm:=L v3 (k 53)
def fo:=L (a (k 53) z1) v3
def g4:=L v4 z1
def g5:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def g6:=L v2 (k 53)
def g7:=L v0 z0
def g8:=L (s v2 v3) (m 2 (k 21))
def g9:=L (m 2 (a (k 21) z1)) gS
def fp:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cb:=T (a (a (a (a gK gO) gQ) (m 2920647 v12)) gR) z0
def cn:=L gW v12
def ga:=L (n v0) v3
def gb:=L v4 (k 16)
def gc:=T (a (a (a (a gK gO) gQ) (m 2920647 v14)) gR) z0
def bi:=L gW v14
def gd:=L v12 (a z1 (s v12 v13))
def gf:=L (s v12 v13) (m 2 z0)
def gg:=L (a (k 16) z1) v4
def eJ:=L v7 z0
def gh:=L (s v0 v1) v0
def gi:=L (m 2 (a z0 z1)) (s v0 v1)
def gj:=E v0 z1
def cH:=L (a z0 z1) v7
def eK:=L v3 z0
def eL:=L (a z0 z1) v3
def gk:=T (a (a (a (a gK gO) gQ) (m 2920647 v13)) gR) z0
def dL:=L gW v13
def bb:=T (a (a (a (a gT (m (-165066338) v13)) gQ) (m 2920647 v14)) gR) z0
def bN:=T (a (a (a (a gT (m (-165066338) v12)) gQ) (m 2920647 v13)) gR) z0
def dM:=T (a (a (a (a gT (m (-165066338) v13)) gQ) (m 2920647 v15)) gR) z0
def gl:=L (n (k 64)) v15
def bw:=T (a (a (a (a gT (m (-165066338) v12)) gQ) (m 2920647 v14)) gR) z0
def fr:=L (n (k 64)) v14
def gm:=L z0 v15
def fs:=L z0 v14
def gn:=L (k 64) v15
def go:=L (k 64) v14
def cI:=L gU v13
def ft:=L v7 z1
def gp:=L (s v14 gP) v15
def cc:=L (s v13 gP) v14
def gq:=L gS (m 2 (k 28))
def gr:=L (m 2 (a (k 28) z1)) gS
def gs:=L (m 2 (a (k 20) z1)) gS
def t:Int:=450001500
def y:Int:=300001000
def D:Int:=150000500
def J:Int:=3471216
def M:Int:=9359334
def U:Int:=25908692
def W:Int:=1439366
def b0:Int:=3219158
def bd:Int:=62482047
def be:Int:=76815844
def bk:Int:=65472412
def bn:Int:=130944824
def bt:Int:=11187493
def bu:Int:=2920647
def bv:Int:=3718483
def bA:Int:=214920328
def bB:Int:=22374986
def bC:Int:=5841294
def bD:Int:=7436966
def bJ:Int:=26712813
def bK:Int:=273288187
def bL:Int:=393454457
def bM:Int:=43668565
def bP:=-8770036
def bQ:Int:=11682588
def bR:Int:=123564960
def bS:Int:=14873932
def bT:Int:=200000020
def bU:Int:=261889648
def bV:Int:=33911504
def bW:Int:=44749972
def bX:Int:=546576374
def bY:Int:=600002000
def ch:Int:=12954346
def ci:Int:=166088516
def cj:Int:=199666516
def ck:Int:=291410856
def cl:Int:=308591144
def co:Int:=145705428
def cp:Int:=1609579
def cq:Int:=247913025
def cr:Int:=719683
def cs:Int:=750002500
def ct:Int:=900003000
def cx:Int:=17523882
def cy:Int:=20827349
def cz:Int:=2159049
def cA:Int:=22310898
def cB:Int:=4828737
def cC:Int:=50595028
def cD:Int:=67124958
def cP:Int:=104136745
def cQ:Int:=148747815
def cR:Int:=154295572
def cS:Int:=15598890
def cT:Int:=165066338
def cU:Int:=173670418
def cV:Int:=205941600
def cW:Int:=2129506182
def cX:Int:=214914338
def cY:Int:=26201139
def cZ:Int:=384452503
def d0:Int:=46034828
def d1:Int:=470270301
def d2:Int:=53730082
def d3:Int:=5785360
def d4:Int:=584117319
def d5:Int:=819864561
def d6:Int:=93617453
def dg:=-3229588
def dh:Int:=104804556
def di:Int:=107460164
def dj:Int:=148485214
def dk:Int:=155159438
def dl:Int:=1740589124
def dm:Int:=187234906
def dn:Int:=193884531
def dp:Int:=2120797539
def dq:Int:=280852359
def dr:Int:=2878732
def ds:Int:=392834472
def dt:Int:=429837062
def du:Int:=467287531
def dv:Int:=51817384
def dw:Int:=560904984
def dx:Int:=594991260
def dy:Int:=6438316
def dz:Int:=69553961
def dA:Int:=88263440
def dB:Int:=934575062
def dR:=-14745812
def dS:=-17763149
def dT:=-28152470
def dU:Int:=101190056
def dV:Int:=101719305
def dW:Int:=101734512
def dX:Int:=1018779776
def dY:Int:=102757860
def dZ:Int:=1093152748
def e0:Int:=1123409436
def e1:Int:=1191735578
def e2:Int:=141573675
def e3:Int:=151623272
def e4:Int:=152600718
def e5:Int:=154761330
def e6:Int:=1740589324
def e7:Int:=186828592
def e8:Int:=203135707
def e9:Int:=205514320
def ea:Int:=2243619936
def eb:Int:=241371608
def ec:Int:=2610883686
def ed:Int:=297242180
def ee:Int:=298020832
def ef:Int:=389069439
def eg:Int:=437116284
def eh:Int:=446172186
def ei:Int:=572800232
def ej:Int:=582821712
def ek:Int:=874232568
def f4:=-1037367327
def f5:=-302971077
@[reducible] def c0:List FQ.C:=[p [fz,fA] [1,1],p [g7,fk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fZ,fk,g0] [1,1,1],p [gh,gi,gj] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [da,b,fP,z,ew] [3,2,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [fJ,fK,fL,fM,fN,fO] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [b3,gv,gw,gx,gy] [4,4,4,1,4],p [b3,gF,gG,fy,gH,gI,gJ] [6,1,6,6,-7,5,11],p [da,b3,dE,bG,fG,fH,fI] [5,3,3,3,4,1,6],p [da,h,dF,f9,dG,dH] [2,1,1,1,-3,1],p [da,h,dF,dG,dH,f9] [2,1,1,-3,1,1],p [fa,dF,dG,dH,fc] [1,1,-5,1,1]]
@[reducible] def c5:List FQ.C:=[p [b3,dE,d,f0,fb,ey,g2,g3] [3,3,5,6,1,-1,1,9],p [da,dE,f0,ey,dF,dG,dH,g8] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c6:List FQ.C:=[p [j,q,b3,dO,f0,gB,gC,gD,gE] [16,8,2,2,4,-2,1,1,6],p [j,q,ca,b3,dO,eo,f6,ep,fB] [14,6,1,2,2,2,5,-1,1],p [j,q,ca,b3,dO,eo,f6,ep,fC] [14,6,1,2,2,2,5,-1,1],p [j,q,ca,b3,dO,eo,ep,fD,fE] [14,6,6,2,2,12,-6,1,10],p [b3,fQ,fa,fb,ey,fc,fS] [3,1,3,1,2,2,1],p [b3,dE,fy,fd,fe,ff,fg,fT] [12,8,4,4,12,8,-3,12],p [g4,fd,fe,ff,fg,cG,g5,g6] [14,4,12,8,-3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [cm,e,ca,j,bG,b,g,br,cN,cw,r,cu,d7] [2,U,43939993,69306874,60624317,ci,bV,67822308,bJ,dg,b0,W,y],p [cm,e,j,q,bG,g,w,c,br,cw,r,cu,fR] [2,U,1012412344,349404212,253425646,bT,bK,bJ,50595128,-169318104,b0,W,498265548],p [cm,e,h,bG,b,w,bl,c,cw,r,cu,eI,z] [2,U,700,2830498,bT,bK,50595128,bJ,30681916,b0,W,dW,187587076],p [cm,e,i,j,q,bG,b,d,c,cN,gu,eN,eO] [2,U,b0,15336992,101733812,2830498,bT,647766630,y,50595128,dW,4808855,W],p [cm,e,i,q,b,d,c,dN,br,de,df,bm,eP] [4,dv,dy,209128620,400000040,1264194134,bY,171041386,101190256,32427638,106851252,dr,10387719],p [cm,e,i,ca,j,q,b,g,d,c,bm,cv,cJ] [2,U,b0,36742002,15881248,67822308,ci,bV,bX,y,W,87337130,16640423],p [db,e,h,b,g,bl,d,c,cN,dI,cw,r,cu] [2,41654698,159883125,313512935,599,1198,692070458,y,92069057,153629891,-108266618,6239556,2314144],p [db,e,i,ca,h,j,b,d,c,cN,dI,eN,eO] [1,cy,3119778,599,79941263,1198,156756767,346035828,D,d0,be,3119829,1157072],p [db,e,i,h,b,d,c,dN,br,de,df,bm,eP] [2,41654698,6239556,313513016,313513534,538713959,y,30781615,245700146,122850073,92069656,2314144,8902798],p [db,e,i,h,b,g,d,c,br,bm,cv,cJ,fW] [12,249928188,37437336,1881078096,1389679714,491401490,3047594064,1800006000,982795792,13884864,491405084,69434483,552414342],p [db,e,i,h,b,d,c,br,bO,bm,cv,fX,fY] [8,166618792,24958224,2236855044,1254054136,2031729376,1200004000,982798188,35610593,9256576,2396,614526752,982802980]]
@[reducible] def c8:List FQ.C:=[p [cm,e,h,b,w,cw,r,cu,fq,bo,dd,bp,fu,eM] [1,ch,350,100000010,D,-86393554,cp,cr,50867256,93793538,50867256,bJ,25297564,128447325],p [cm,e,j,q,b,g,w,c,br,cw,r,cu,fv,fw] [2,U,15881248,17227180,ci,bV,bK,bJ,50595128,171444672,b0,W,174674260,87337130],p [bc,i,f,j,q,b,g,d,c,bx,bq,bO,ce,eR] [1,cp,25297514,51609189,77579719,83044258,16955752,bK,D,ch,72262718,13514071,cr,bM],p [bc,i,j,q,b,g,d,c,bx,B,eS,eT,eU,cL] [2,b0,15881248,61229030,ci,bV,bX,y,U,6593278,30148824,57188306,807397,W],p [bc,e,bG,b,bl,d,c,l,cO,b6,bH,bI,z,eI] [3,38863038,4246247,300000030,75892542,d5,t,46021824,350,84086274,cB,cz,281379214,e4],p [bc,e,f,q,b,g,w,l,b6,bH,bI,bo,bp,eM] [1,ch,25297514,33911154,83044258,16955752,D,-1614794,28028758,cp,cr,-7940624,bJ,bM],p [bc,e,f,j,b,g,d,c,B,l,b6,bH,bI,dQ] [2,U,205754466,277892638,122419951,77580069,bX,y,dk,84107542,56057516,b0,W,131005695],p [bc,e,i,f,j,q,b,g,d,c,b6,d8,d9,fF] [2,U,b0,cC,15881248,67822308,ci,bV,bX,y,56057516,-807397,W,87337130],p [ba,i,f,h,b,g,d,c,A,bx,bq,bO,ce,eR] [3,M,bR,dV,bL,be,e1,t,dt,bd,350749028,67084279,J,bA],p [ba,i,h,b,g,d,c,A,bx,B,eS,eT,eU,cL] [3,M,328903373,bL,be,1179471838,t,417573322,bd,12263740,79091628,135828700,2192509,J],p [ba,e,h,b,g,d,c,A,B,l,b6,bj,cg,fi] [3,bd,407995001,bL,be,1100380210,t,338481694,91355368,bP,e2,M,J,bA],p [ba,e,h,bG,fj,b,d,c,dJ,l,b6,bH,bI,z] [3,bd,116258829,52947446,38407922,d1,885463476,t,bR,bP,e2,M,J,737100438],p [ba,e,h,b,g,w,B,l,b6,bH,bI,bo,bp,dK] [3,bd,407995001,bL,be,t,91355368,bP,e2,M,J,338481694,138104484,bA],p [ba,e,i,ca,h,b,g,d,c,b6,d8,d9,fl,z] [3,bd,M,91355368,316639633,bL,be,761898516,t,e2,-2192509,J,bA,dt],p [ba,e,i,f,h,b,d,c,A,b9,fp,b6,eA,eB] [3,bd,M,92783944,239823789,d1,885018986,t,123120470,153494992,15390508,e8,40600431,J],p [ba,e,i,f,h,b,d,c,A,b9,fp,b6,cL,eC] [3,bd,M,92783944,239823789,d1,885018986,t,123120470,153494992,15390508,e8,J,40600431],p [cb,e,h,j,b,g,d,c,cN,dI,cw,r,I,cu] [1,bk,80053265,344202778,560904684,300,454297172,D,154295872,280851459,-201980118,bt,bu,bv],p [cb,e,i,cn,ca,h,j,b,d,c,cN,dI,eN,eO] [2,bn,bB,bC,1200,160105930,688405556,1121809968,908593144,y,cl,561704718,34057665,bD],p [cb,e,i,cn,f,b,d,c,dN,br,de,df,bm,eP] [4,bU,bW,bQ,1443618896,ea,802530194,bY,219708482,296970428,903700954,617182288,bS,dz],p [cb,e,i,cn,h,b,g,dN,br,de,bm,cv,cJ,d7] [2,bn,bB,bC,721809448,1116561802,5248166,cl,556455352,237369076,bD,313839310,43682847,y],p [cb,e,i,cn,h,ga,b,w,c,bm,cv,cJ,z,gb] [4,bU,bW,bQ,320211860,e0,ea,ck,cl,bS,e6,84741611,2104372336,1123407036],p [cb,e,i,cn,q,b,w,de,df,bm,cv,bo,bp,fu] [1,bk,bt,bu,4688646,dw,D,dq,84741611,bv,dz,-40300280,cR,365593370],p [cb,e,i,cn,h,b,w,c,df,bm,cv,cJ,eJ,z] [2,bn,bB,bC,721809448,1121809968,co,cR,1200,bD,870294662,182796685,561704718,1052186168],p [cb,e,i,cn,j,b,g,w,c,br,bO,bm,cH,eK] [4,bU,bW,bQ,6004638228,651514626,1592105310,ck,cl,e6,dz,bS,2209287598,1443618896],p [cb,e,i,cn,h,b,g,w,c,br,bO,bm,cH,eL] [4,bU,bW,bQ,3002319114,2152674183,90945753,ck,cl,e6,dz,bS,708128041,1558700218]]
@[reducible] def c9:List FQ.C:=[p [b4,i,f,j,q,I,b,g,d,c,cd,x,bO,ce,cK] [4,dy,dU,eb,e9,dh,ed,dY,dZ,bY,dv,149311464,10387719,dr,dh],p [bc,e,f,j,q,b,g,d,c,bq,l,r,eW,cM,bs] [2,U,cC,103218378,dk,ci,bV,bX,y,118616744,dg,b0,bM,W,bM],p [bc,e,f,j,q,b,g,d,c,bq,l,eY,bj,cf,bs] [2,U,cC,103218378,dk,ci,bV,bX,y,118616744,dg,bM,b0,W,bM],p [bc,e,f,q,b,d,c,bq,l,dP,bj,cg,bs,fx,z] [2,U,cC,53424926,bT,bX,y,50793736,30681916,bJ,b0,W,bJ,dW,134162150],p [bc,e,f,q,b,g,w,bq,l,dP,bj,cg,bs,bo,bp] [2,U,cC,dk,ci,bV,y,118616744,dg,bM,b0,W,bM,-103218378,53425626],p [bc,f,j,q,b,g,d,c,bx,l,el,cE,V,bs,em] [2,cC,103218378,dk,ci,bV,bX,y,U,dg,b0,11515128,W,bM,33252577],p [bc,f,j,b,g,bl,d,c,B,l,cE,V,b7,b8,en] [1,15540103,7940624,83044258,16955752,bM,bK,D,33911154,-1614794,5757564,cr,cp,3598415,-12954346],p [bc,bG,b,bl,d,c,l,cO,V,b7,b8,bE,bF,z,eI] [3,4246247,300000030,75892542,d5,t,46021824,350,cz,cB,10795245,-4318346,ch,281379214,e4],p [bc,f,q,b,g,w,l,V,b7,b8,bE,bF,bo,bp,eM] [3,75892542,101733462,249132774,50867256,t,-4844382,cz,cB,10795245,-4318346,ch,-23821872,80138439,131005695],p [bc,f,j,b,g,d,c,B,l,V,b7,b8,bE,bF,dQ] [6,617263398,833677914,367259853,232740207,1639729122,ct,465478314,252322626,4318098,9657474,21590490,-8636692,U,393017085],p [bc,f,j,b,g,bl,d,c,bx,B,l,V,b7,b8,cF] [1,15540103,7940624,83044258,16955752,bM,bK,D,7196782,33911154,-1614794,cr,cp,3598415,5757564],p [b4,e,j,q,g,d,c,x,B,bf,er,o,es,r,et] [3,38863038,758341578,295753083,46574384,d5,t,169339372,50820281,126712823,240547030,-126712823,59998880,cB,cz],p [b4,e,i,j,q,I,b,d,c,x,B,bf,o,dC,dD] [1,ch,cp,60342902,50986629,511674,48621080,bK,D,24373520,391951,25689465,-26201139,3963158,cr],p [b4,e,j,q,I,b,d,c,x,B,bf,o,eu,r,cf] [1,ch,60342902,50986629,511674,48621080,bK,D,24373520,391951,25689465,-26201139,3963158,cp,cr],p [b4,e,f,j,q,b,N,b5,o,b9,b1,bg,r,bh,d7] [2,U,16683524,20997988,119542354,bT,17808542,bV,83925970,17808542,dA,dS,b0,W,y],p [b4,e,f,b,w,c,o,b1,bg,r,bh,f7,ev,z,f8] [2,U,101461234,bT,bK,bJ,50867256,157792028,dS,b0,W,50866906,350,187586726,104292882],p [b4,e,f,q,b,w,o,b9,b1,bg,r,bh,bo,dd,bp] [2,U,cC,85630850,bT,y,16102962,85631550,dA,dS,b0,W,-240569974,16102962,53425626],p [b4,e,f,h,I,w,c,b5,o,b1,bg,r,bh,z,cG] [2,U,7779253,71553395,bJ,bK,bJ,42815775,dW,dA,dS,b0,W,187587076,bT],p [b4,e,b,w,c,x,B,b5,o,bg,r,bh,ez,fU,fV] [36,466356456,3600000360,4919187366,480830634,129960568,2643204052,392163340,214828752,324776751,57944844,25908588,961661268,733363316,2578053732],p [b4,e,i,f,j,q,b,d,c,b5,o,b9,b1,eA,eB] [2,U,b0,34492066,127849240,101733812,bT,bX,y,16102962,48308886,53425626,dA,17763149,W],p [b4,e,i,f,j,q,b,d,c,b5,o,b9,b1,cL,eC] [2,U,b0,34492066,127849240,101733812,bT,bX,y,16102962,48308886,53425626,dA,W,17763149],p [b4,i,f,j,q,b,d,c,b5,bf,o,b9,eD,eE,bZ] [3,cB,16211801,191773860,e4,193421136,d5,t,6391294,53289447,-34115565,26848992,-48573070,-38863038,cz],p [b4,i,f,j,q,b,d,c,b5,bf,o,b9,eF,eG,bZ] [3,cB,16211801,191773860,e4,193421136,d5,t,6391294,53289447,-34115565,26848992,-35618724,ch,cz],p [b4,i,f,j,q,I,b,d,c,b5,bf,o,eH,cF,bZ] [3,cB,2787305,97802388,166025214,13424496,193421136,d5,t,19815790,53289447,-7266573,9710032,38863038,cz],p [b2,i,f,h,b,g,d,c,A,N,cd,x,ce,eQ,cK] [1,3119778,41188320,66207143,120384583,36372184,418778998,D,67910702,32300708,cy,73848732,1157072,17805596,32300708],p [b2,i,f,h,b,g,d,c,A,N,cd,x,bO,ce,cK] [5,cS,cV,cZ,d4,cj,cW,cs,cX,bA,cP,298021276,22256995,d3,bA],p [ba,e,f,h,b,g,d,c,A,bq,l,r,eW,cM,bs] [3,bd,bR,dV,bL,be,e1,t,dt,288266981,bP,M,di,J,di],p [ba,e,f,h,b,g,d,c,A,bq,l,eY,bj,cf,bs] [3,bd,bR,dV,bL,be,e1,t,dt,288266981,bP,di,M,J,di],p [ba,e,f,q,b,g,d,c,bq,l,dP,bj,cg,bs,fh] [6,124964094,1310242654,859674124,786908914,153631688,1523797032,ct,2702759430,-17540072,746476695,18718668,6942432,746476695,1063112734],p [ba,f,h,b,g,d,c,A,bx,l,el,cE,V,bs,em] [3,bR,dV,bL,be,e1,t,dt,bd,bP,M,27770028,J,di,80744750],p [ba,f,h,b,g,bl,d,c,l,dc,cE,V,b7,b8,en] [3,123563163,316639633,bL,be,1797,761898516,t,bP,214918531,27770028,J,M,17356080,-62482047],p [ba,h,bG,fj,b,d,c,dJ,l,V,b7,b8,bE,bF,z] [3,116258829,52947446,38407922,d1,885463476,t,bR,bP,J,M,17356080,-6942679,cy,737100438]]
@[reducible] def c10:List FQ.C:=[p [ba,h,b,g,w,B,l,V,b7,b8,bE,bF,bo,bp,dK] [3,407995001,bL,be,t,91355368,bP,J,M,17356080,-6942679,cy,338481694,138104484,bA],p [ba,f,h,b,g,d,c,dJ,bx,l,dc,V,b7,b8,cF] [3,123563163,316637836,bL,be,761900313,t,1797,34712019,bP,214918531,J,M,17356080,27770028],p [b2,e,j,I,g,d,c,x,B,bf,er,o,es,r,et] [3,bd,426581565,7270272,74380807,761898516,t,268856363,74379787,197944747,381314111,-205215019,95562346,M,J],p [b2,e,i,f,h,b,g,d,c,A,N,x,o,dC,dD] [5,cP,cS,cV,cZ,d4,cj,cW,cs,cX,bA,dn,-214920328,32165873,d3],p [b2,e,f,h,b,g,d,c,A,N,x,o,eu,r,cf] [5,cP,cV,cZ,d4,cj,cW,cs,cX,bA,dn,-214920328,32165873,cS,d3],p [b2,e,i,f,h,b,d,c,N,x,bf,o,d8,d9,g1] [2,41654698,6239556,113064928,98503554,98502874,692069260,y,61378972,243386154,107505330,-168884302,26685711,2314144,138193618],p [b2,e,i,h,b,w,B,o,b1,d8,d9,fl,bo,dd,bp] [1,cy,3119778,315235303,156756767,D,158478196,be,200822913,-13533477,1157072,cj,87221950,be,d0],p [b2,e,f,h,I,b,N,b5,o,b1,bg,r,bh,z,d7] [3,bd,23731702,170771547,23017414,d1,d0,99833258,230447532,e8,-40600431,M,J,691065610,t],p [b2,e,b,w,c,o,b1,bg,r,bh,z,f7,ev,fm,f8] [4,83309396,627027068,507932344,92069656,775789362,1740343624,-365212745,12479112,4628288,669286370,462275148,313514214,1244315348,959928674],p [b2,e,f,h,I,b,w,c,o,b1,bg,r,bh,z,fo] [2,41654698,82376640,313514214,d0,313513534,253966172,d0,-46034828,2312794,22849675,6239556,2314144,491400292,cj],p [b2,e,ca,b,w,c,B,b5,o,b1,bg,r,bh,z,ez] [3,bd,147039845,d1,380949258,69052242,36385179,168885500,368552016,e8,-40600431,M,J,700715259,138104484],p [b2,e,h,b,w,B,o,b1,bg,r,bh,bo,dd,bp,g9] [1,cy,315235303,156756767,D,158478196,be,200822913,-13533477,3119778,1157072,87221950,be,d0,cj],p [b2,i,f,h,b,g,d,c,A,N,o,b9,eD,eE,bZ] [3,M,bR,243537851,ef,81200862,1071842122,t,77483206,77486800,-77486800,64331746,-75881972,-62482047,J],p [b2,i,f,h,b,g,d,c,A,N,o,b9,eF,eG,bZ] [3,M,bR,243537851,ef,81200862,1071842122,t,77483206,77486800,-77486800,64331746,-55054623,cy,J],p [b2,i,f,h,b,g,d,c,A,N,o,b9,eH,cF,bZ] [3,M,bR,243537851,ef,81200862,1071842122,t,77483206,77486800,-77486800,64331746,13399925,bd,J],p [gk,e,i,dL,f,h,b,g,w,c,br,bO,bm,fv,fw] [2,bn,bB,bC,567048118,650587380,dB,dm,co,cR,303246544,158733493,bD,991652100,495826050],p [bN,i,dL,f,b,g,d,c,A,bx,bq,B,bO,ce,eR] [2,bB,bC,dX,dB,dm,eh,y,e5,bn,792464248,dj,158733493,bD,495826050],p [bN,i,dL,f,h,b,g,d,c,A,bx,eS,eT,eU,cL] [1,bt,bu,286828182,cU,du,d6,297328700,D,e3,bk,99593926,148319099,3686453,bv],p [bN,e,f,h,b,g,d,c,A,l,b6,bj,x,cg,fi] [1,bk,187234256,cU,du,d6,297328700,D,e3,dR,cT,bt,bu,bv,cq],p [bN,e,h,bG,b,bl,d,c,l,b6,bH,cI,bI,z,eJ] [1,bk,360905324,650,dw,435147281,co,D,-201980718,cT,bt,bu,bv,526093084,dq],p [bN,e,f,j,g,d,c,cO,b6,bH,cI,bI,cH,cG,eK] [6,ds,ec,4217923960,1144118977,ek,ct,699501639,990398028,cD,cx,cA,2769394048,2221310927,1076353646],p [bN,e,f,h,d,c,l,b6,bH,cI,bI,z,cH,cG,eL] [1,bk,435147281,921810308,co,D,233167213,cT,bt,bu,bv,526093084,cR,dw,435147931],p [bN,e,b,bl,d,c,B,l,b6,bH,cI,bI,z,ew,ft] [1,bk,921810958,435147931,co,D,650,-201980718,cT,bt,bu,bv,526092434,360905974,dq],p [bN,e,f,j,q,b,g,d,c,l,b6,bH,cI,bI,dQ] [2,bn,870294562,836890770,dj,686662037,435147931,ck,y,466334426,330132676,bB,bC,bD,743739075],p [bN,e,f,h,b,g,w,l,b6,bH,cI,bI,bo,bp,dK] [1,bk,187234256,cU,du,d6,D,dR,cT,bt,bu,bv,e3,cR,cq],p [bN,e,i,dL,f,b3,b,g,d,c,A,b6,dC,dD,gr] [1,bk,bt,bu,187234256,cU,640957949,d6,297328700,D,e3,cT,-3686453,bv,cq]]
@[reducible] def c11:List FQ.C:=[p [b4,i,f,j,q,b,g,d,c,gz,gA,cd,x,ce,eQ,cK] [5,8047895,126487570,291326791,288056057,381940444,118059606,1366440935,cs,99842538,99842538,64771730,228190206,3598415,51938595,99842538],p [b4,e,f,j,q,I,b,g,d,c,x,l,r,eV,cM,bz] [4,dv,dU,eb,e9,dh,ed,dY,dZ,bY,97494080,63410528,dy,cY,dr,cY],p [b4,e,f,j,q,I,b,g,d,c,x,l,eX,bj,cf,bz] [4,dv,dU,eb,e9,dh,ed,dY,dZ,bY,97494080,63410528,cY,dy,dr,cY],p [b4,e,f,j,q,I,b,g,d,c,x,l,eZ,bj,cg,bz] [4,dv,dU,eb,e9,dh,ed,dY,dZ,bY,97494080,63410528,cY,dy,dr,cY],p [b4,f,j,I,b,g,bl,d,c,cd,B,l,f1,f2,f3,bz] [1,64148047,49604576,20831976,76100266,23899744,8948605,bK,D,ch,47799138,12273190,cp,26589540,cr,5207994],p [b2,e,f,h,b,g,d,c,A,N,x,l,r,eV,cM,bz] [5,cP,cV,cZ,d4,cj,cW,cs,cX,bA,dn,128663492,cS,d2,d3,d2],p [b2,e,f,h,b,g,d,c,A,N,x,l,eX,bj,cf,bz] [5,cP,cV,cZ,d4,cj,cW,cs,cX,bA,dn,128663492,d2,cS,d3,d2],p [b2,e,f,h,b,g,d,c,A,N,x,l,eZ,bj,cg,bz] [5,cP,cV,cZ,d4,cj,cW,cs,cX,bA,dn,128663492,d2,cS,d3,d2],p [b2,f,h,b,g,d,c,A,N,cd,cO,dc,f1,f2,f3,bz] [3,bR,214162995,ef,81200862,1189341546,t,106858062,106861656,bd,31235534,36817568,M,134631684,J,26715414],p [gc,e,i,bi,h,b,w,c,gd,br,bm,cJ,fq,gf,z,gg] [4,bU,bW,bQ,3184210620,ea,ck,cl,e0,e6,bS,646446329,e0,e0,363783012,2864001160],p [bb,i,bi,f,h,j,b,g,d,c,N,cd,x,ce,eQ,cK] [5,55937465,14603235,2175736405,163864157,490397088,2158078591,646446329,2333758716,cs,535077192,327362060,1267724364,18592415,347769805,535077192],p [bb,i,bi,f,h,j,I,b,g,d,c,cd,x,bO,ce,cK] [4,bW,bQ,dl,ee,e7,dx,1670819704,ei,ej,bY,bU,791606816,dz,bS,dx],p [bw,e,f,b,g,d,c,A,bq,B,l,r,fr,eW,cM,bs] [2,bn,dX,dB,dm,eh,y,e5,661519424,dj,-29491624,bB,bC,cq,bD,cq],p [bw,e,f,b,g,d,c,A,bq,B,l,eY,bj,fs,cf,bs] [2,bn,dX,dB,dm,eh,y,e5,661519424,dj,-29491624,cq,bB,bC,bD,cq],p [bw,e,f,q,b,d,c,bq,l,dP,bj,go,cg,bs,fh,fx] [1,bk,1167850117,526093084,dw,co,D,1608930478,78871641,443499204,bt,bu,bv,443499204,732702836,dq],p [bw,f,b,g,d,c,A,bx,B,l,el,cc,cE,V,bs,em] [2,dX,dB,dm,eh,y,e5,bn,dj,-29491624,bB,bC,62416588,bD,cq,182511915],p [bw,f,h,b,g,bl,d,c,l,dc,cc,cE,V,b7,b8,en] [1,263045892,cU,du,d6,172101389,co,D,dR,75811636,bu,31208294,bv,bt,21513062,-65472412],p [bw,h,bG,b,bl,d,c,l,cc,V,b7,b8,bE,bF,z,eJ] [3,1082715972,1950,1682714952,1305441843,eg,t,-605942154,8761941,11155449,33562479,64539186,dT,bk,1578279252,842557077],p [bw,f,j,g,d,c,cO,cc,V,b7,b8,bE,bF,cH,cG,eK] [6,ec,4217923960,1144118977,ek,ct,699501639,cx,cA,cD,129078372,-56304940,bn,2769394048,2221310927,1076353646],p [bw,f,h,d,c,l,cc,V,b7,b8,bE,bF,z,cH,cG,eL] [3,1305441843,2765430924,eg,t,699501639,8761941,11155449,33562479,64539186,dT,bk,1578279252,462886716,1682714952,1305443793],p [bw,b,bl,d,c,B,l,cc,V,b7,b8,bE,bF,z,ew,ft] [3,2765432874,1305443793,eg,t,1950,-605942154,8761941,11155449,33562479,64539186,dT,bk,1578277302,1082717922,842557077],p [bw,f,j,q,b,g,d,c,l,cc,V,b7,b8,bE,bF,dQ] [6,ec,2510672310,445455642,2059986111,1305443793,ek,ct,1399003278,cx,cA,cD,129078372,-56304940,bn,2231217225],p [bw,f,h,b,g,w,l,cc,V,b7,b8,bE,bF,bo,bp,dK] [3,561702768,521011254,1401862593,dq,t,-44237436,8761941,11155449,33562479,64539186,dT,bk,454869816,462886716,743739075],p [bw,f,h,b,g,bl,d,c,bx,l,dc,cc,V,b7,b8,cF] [1,263045892,cU,du,d6,172101389,co,D,34264118,dR,75811636,bu,bv,bt,21513062,31208294],p [bb,e,bi,f,j,g,d,c,x,B,bf,er,o,es,r,et] [6,ds,cx,2885108214,6288182304,504627680,ek,ct,1870404196,1704625640,1430401112,2689571110,-1430401112,664543319,cD,cA],p [bb,e,i,bi,f,j,I,d,c,x,B,bf,o,dC,dD,gq] [2,bn,bB,bC,2081913238,1591433088,560105250,ck,y,1911887792,399999320,dw,-1121010234,179462133,bD,1372524340],p [bb,e,f,j,I,b3,b,d,c,x,bf,o,eu,r,fr,cf] [2,bn,583894446,93414296,11095514,149010416,698020152,ck,y,264858584,286400116,-297495630,42209699,bB,bC,bD],p [bb,e,i,f,j,I,b3,b,d,c,x,bf,o,d8,fs,d9] [2,bn,bB,583894446,93414296,11095514,149010416,698020152,ck,y,264858584,286400116,-297495630,42209699,bC,bD],p [bb,e,bi,f,h,I,b,N,b5,o,b1,bg,r,bh,z,d7] [6,ds,cx,1894883396,17431074,cR,3365429904,cl,716000290,1685114154,1496625176,f5,cD,cA,2847967360,ct],p [bb,e,bi,b,w,c,b5,o,b1,bg,r,bh,z,ev,gs,fm] [28,1833227536,81778116,15705339552,2039875992,2160138008,2084050216,8178749860,12643156320,-1974235781,313249804,104117524,12804007140,1926599212,6246875228,2241483020],p [bb,e,bi,f,h,I,b,w,c,o,b1,bg,r,bh,z,fo] [4,bU,bQ,dl,1443621296,cl,ea,ck,cl,-308591144,43083064,156019427,bW,bS,2104372336,1432000580],p [bb,e,bi,f,q,b,w,c,b5,o,b1,bg,r,bh,z,ez] [6,ds,cx,506223248,1371229074,3365429904,eg,462886716,1178887006,2610887586,1496625176,f5,cD,cA,1785329430,925773432]]
@[reducible] def c12:List FQ.C:=[p [bb,e,bi,f,h,b,w,o,b9,b1,bg,r,bh,bo,dd,bp] [6,ds,cx,ec,733431364,3365429904,ct,253113574,1432000580,1496625176,f5,cD,cA,-2571443816,253113574,925773432],p [bb,e,i,bi,f,h,b,d,c,N,b5,o,b9,b1,eA,eB] [42,2749841304,469874706,122667174,15957855560,2815689306,23558009328,7759233648,6300021000,546535224,2318330242,6408455502,5387343576,10476376232,dp,156176286],p [bb,e,i,bi,f,h,b,d,c,N,b5,o,b9,b1,cL,eC] [42,2749841304,469874706,122667174,15957855560,2815689306,23558009328,7759233648,6300021000,546535224,2318330242,6408455502,5387343576,10476376232,156176286,dp],p [bb,i,bi,f,b3,b,d,c,N,b5,bf,o,b9,eD,eE,bZ] [21,234937353,61333587,6565062754,1407844653,8945254239,3879616824,3150010500,273267612,452232608,dp,f4,572874249,-1792192640,-1374920652,78088143],p [bb,i,bi,f,b3,b,d,c,N,b5,bf,o,b9,eF,eG,bZ] [21,234937353,61333587,6565062754,1407844653,8945254239,3879616824,3150010500,273267612,452232608,dp,f4,572874249,-1333885756,458306884,78088143],p [bb,i,bi,f,h,b,d,c,N,b5,bf,o,b9,eH,cF,bZ] [21,234937353,61333587,6565062754,1407844653,7537409586,3879616824,3150010500,273267612,452232608,dp,f4,572874249,417271988,1374920652,78088143]]
@[reducible] def c13:List FQ.C:=[p [dM,e,f,j,I,b3,b,g,d,c,x,l,r,gl,eV,cM,bz] [4,bU,dl,e7,dx,ee,1968840536,ei,ej,bY,529717168,337677592,bW,bQ,cQ,bS,cQ],p [dM,e,f,j,I,b3,b,g,d,c,x,l,eX,bj,gm,cf,bz] [4,bU,dl,e7,dx,ee,1968840536,ei,ej,bY,529717168,337677592,cQ,bW,bQ,bS,cQ],p [dM,e,f,j,I,b3,b,g,d,c,x,l,eZ,bj,gn,cg,bz] [4,bU,dl,e7,dx,ee,1968840536,ei,ej,bY,529717168,337677592,cQ,bW,bQ,bS,cQ],p [dM,f,j,I,b3,b,g,d,c,dJ,cd,cO,f1,gp,f2,f3,bz] [1,405237956,22779688,130802220,20331779,480246404,100990359,175614753,D,29909325,bk,36227834,bt,bu,162010514,bv,32700555]]
end _F903_0
private theorem _k0:FQ.allOk 1 _F903_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F903_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 4 _F903_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F903_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F903_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F903_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F903_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 12 _F903_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 13 _F903_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F903_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 14 _F903_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F903_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F903_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F903_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableF64_0_63:Rules53 .f 64 ⟨100000360,350,-93793538,35526298,42053771,-25297564,-15340958,0,12954346,50,0,150000500,-28028758,0,1609579,0,719683⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5⟩
   ·exact FQ.g12 _k7 0 x8 h.q.he.1 x6 h.q.hr u7 u9 ez ezr t0 l0 y0 q0
   ·rcases step53 k (-1) with q2|q2
    ·exact FQ.g12 _k7 1 x8 x6 x7 h.q.hr u9 m9 ut ez t0 l0 y0 q2
    ·rcases h.vCases with q1|⟨q1,q7,j7,y6,o5,o0⟩
     ·exact FQ.g12 _k7 2 x8 h.q.hi h.q.hr u7 m9 re ut t0 l0 y0 q2 q1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exact FQ.g13 _k8 0 x8 h.q.hi u7 m9 t0 l0 y0 j0 q1 q7 o0 ve vr
   ·exact FQ.g13 _k8 1 x8 x6 x7 u7 u9 m9 ut ez t0 l0 y0 j0 j5
   ·exact FQ.g13 _k8 1 x8 x6 x7 u7 u9 m9 ut ez t0 l0 y0 j0 j5
   ·exact FQ.g13 _k8 1 x8 x6 x7 u7 u9 m9 ut ez t0 l0 y0 j0 j5
   ·exact FQ.g13 _k8 1 x8 x6 x7 u7 u9 m9 ut ez t0 l0 y0 j0 j5
   ·exact FQ.g13 _k8 1 x8 x6 x7 u7 u9 m9 ut ez t0 l0 y0 j0 j5
  ·exact FQ.g12 _k7 3 x8 h.q.hL x6 x7 h.q.hr u7 un ut ezr hz.hw t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 x6 ez kwz tf q0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·exact FQ.g12 _k7 4 x8 h.q.hL x7 u7 un ut uk ez kz kwz y0 q2
    ·exact FQ.g12 _k7 5 x8 h.q.hL h.q.he.1 x6 x7 u7 u9 un ut y0 q0 q2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x9:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y3,j9⟩|⟨y3,j9⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g15 _k11 0 x9 x5 x6 x7 h.bi h.so un ut yn ya cm hg j9 q0 q2
    ·exact FQ.g13 _k8 2 x9 x5 x6 x7 h.bi h.so un ut cm hg y3 j9 q2
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g14 _k9 0 x9 x5 x6 x7 h.q.ha h.bi h.so un ut cm hg y3 j9 q2
    ·exact FQ.g13 _k8 2 x9 x5 x6 x7 h.bi h.so un ut cm hg y3 j9 q2
  ·exact FQ.g13 _k8 3 x9 x6 x7 h.bi h.so un ut cm ie gr her y3 j9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 1 x8 x5 x6 x7 h.q.ha u7 u9 un ut hg hk hL wax0 wax1 q0
    ·exact FQ.g14 _k9 1 x8 x5 x6 x7 u7 u9 un ut hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 2 x8 x5 x6 x7 h.q.ha u7 u9 un ut hg hk wax0 wax1 wax3 q0
    ·exact FQ.g14 _k9 2 x8 x5 x6 x7 u7 u9 un ut hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 3 x8 x5 x6 x7 h.q.ha u7 u9 un ut hg hk wax0 wax1 wax3 q0
    ·rcases step53 k (9) with q2|q2
     ·exact _P fun z=>FQ.f8 _k6 0 x6 x7 h.b0 u9 hg hk wax0 q0 q2
     ·rcases h.vCases with q1|⟨q1,q7,j7,y6,o5,o0⟩
      ·exact FQ.g14 _k9 3 x8 x5 x7 u7 un ut hg hk wax0 wax1 wax3 q0 q2 q1
      ·have vr:=hv q1
       exact FQ.g14 _k9 4 x8 x5 x7 u7 u9 m9 hg hk wax0 wax1 wax3 q0 q1 o0
   ·rcases step53 w (1) with q0|q0
    ·rcases h.vCases with q2|⟨q2,q5,q9,j6,o1,o7⟩
     ·rcases step53 k (-1) with q1|q1
      ·exact _P fun z=>FQ.f6 _k4 1 x6 h.q.hs re ie hk q0 q1
      ·exact FQ.g13 _k8 4 x8 h.q.hr u7 re un ut hk hs q6 wax0 wax2 q2 q1
     ·have vr:=hv q2
      exact FQ.g13 _k8 5 x8 x5 x7 u7 u9 m9 hk q6 wax0 wax2 q2 o7 vr
    ·exact FQ.g13 _k8 6 x8 x5 x6 u7 u9 un ut ie hk q6 wax0 wax2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g15 _k11 4 x5 x6 h.q.ha u7 u9 re un ut cm ie hk lmu q6 y q0
   ·rcases nearDiv53 nuq with q2|⟨q2,q5⟩
    ·exact FQ.g14 _k9 5 x5 x6 x7 u7 u9 un ut cm hk lmu q6 y q0 q2
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q6 q1
     ·exact FQ.g14 _k9 6 x5 x6 u7 u9 re un ut ie hk q6 y q2 q5 q7
     ·rcases step53 w (1) with q3|q3
      ·rcases h.vCases with q4|⟨q4,y8,m1,m2,m3,o9⟩
       ·rcases step53 k (-1) with q8|q8
        ·exact _P fun z=>FQ.f6 _k4 1 x6 h.q.hs re ie hk q3 q8
        ·exact FQ.g14 _k9 7 h.q.hr u7 re un ut hk hs y q2 q5 q1 q7 q4 q8
       ·have vr:=hv q4
        exact FQ.g14 _k9 8 x5 x7 u7 u9 m9 hk y q2 q5 q1 q7 q4 o9 vr
      ·exact FQ.g14 _k9 9 x5 x6 u7 u9 un ut ie hk y q2 q5 q1 q7 q3
     ·exact FQ.g14 _k9 10 x5 x6 u7 u9 re un ut cm ie hk y q2 q5 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u2:=h.q.ha;have u7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y4⟩|⟨q6,y4⟩|⟨q6,y4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 x6 x7 u2 h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 x6 x7 u2 h.b0 h.so hg hw high.eq wax0
   ·exact FQ.g14 _k9 11 x8 x6 x7 h.so un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g14 _k9 12 x8 x9 x6 x7 u2 u7 un ut hg ie la high.eq wax0 wax1
   ·exact FQ.g14 _k9 13 x8 x6 x7 u2 u7 un ut hg ie la high.eq wax0 wax1 wax3
   ·rcases step53 r (44) with q0|q0
    ·exact _P fun z=>FQ.f8 _k6 3 x6 x7 u2 h.b0 h.so hg high.eq wax0 q0
    ·exact FQ.g13 _k8 7 x8 x9 x5 x6 x7 u7 h.so un ut q6 wax0 wax2 q0
   ·rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5⟩|⟨q0,j0,j5,y5,o2⟩|⟨q0,j0,j5,y5,o2⟩
    ·exact FQ.g14 _k9 14 x8 x5 x6 x7 u7 av lm high.eq high.w2 q6 wax0 wax1 wax2 q0
    ·rcases splitGap53 h.q.hp (by decide) (20) with q2|q2
     ·exact _P fun z=>FQ.f6 _k4 2 x5 x6 x7 u2 hg lm q2
     ·rcases h.vCases with q1|⟨q1,q7,j7,y6,o5,o0⟩
      ·rcases step53 r (42) with q3|q3
       ·exact _P fun z=>FQ.f5 _k3 0 u2 hg high.eq j0 q2 q3
       ·exact FQ.g14 _k9 15 x8 x5 u7 m9 ut high.eq q6 wax0 wax1 wax2 j0 j5 q1 q3
      ·exact FQ.g14 _k9 16 x8 x5 x7 u7 m9 high.eq high.w2 q6 wax0 wax1 wax2 q1 q7 o0
    ·rcases h.vCases with q2|⟨q2,q5,q9,j6,o1,o7⟩
     ·rcases step53 b (0) with q1|q1
      ·exact FQ.g14 _k9 17 x8 x5 h.q.hi u2 m9 ut lm high.eq q6 wax0 wax1 wax2 q2 q1
      ·exact _P fun z=>FQ.f4 _k2 0 x5 u7 j0 q2 q1
     ·exact _P fun z=>FQ.f6 _k4 3 x5 h.q.hi high.w2 j5 q2 q5
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f8 _k6 4 x6 ay ie lm high.eq j0 q2
     ·rcases step53 k (52) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 5 x6 x7 ie lm high.eq q6 wax0 q1
      ·exact FQ.g14 _k9 18 x8 u7 m9 ut hg ie lm high.eq wax0 wax1 wax2 j0 j5 q1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f8 _k6 4 x6 ay ie lm high.eq j0 q2
     ·rcases step53 k (52) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 5 x6 x7 ie lm high.eq q6 wax0 q1
      ·exact FQ.g14 _k9 18 x8 u7 m9 ut hg ie lm high.eq wax0 wax1 wax2 j0 j5 q1
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g14 _k9 19 x8 x9 x5 x6 x7 u7 un ut lm high.eq high.w2 q6 wax0 y7
    ·exact FQ.g14 _k9 20 x8 x9 x5 x6 x7 u7 un ut lm high.eq high.w2 q6 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k9 21 x9 x5 x6 x7 u7 un ut lm la high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k9 22 x9 x5 x6 x7 u7 un ut lm la high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k9 23 x9 x5 x6 x7 u2 u7 un ut lm la high.eq q6 y4 y
theorem stableF64_1_63:Rules53 .f 64 ⟨313513874,156757107,-245700146,54133908,68716764,-122850073,-22681936,0,20827349,81661753,0,150000500,-47191225,0,3119778,0,1157072⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.g12 _k7 6 h.q.hc h.q.hi h.bi h.so re un ut ezr erz t0 l0 y0
  ·exact FQ.g12 _k7 7 h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 h.q.hv.1 ez kwz tf q0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·exact FQ.g12 _k7 8 h.q.hc h.q.hL h.q.hi h.bi un ut uk ez kz kwz y0 q2
    ·rcases h.neg hz with q1|⟨q1,q7⟩
     ·exact FQ.g12 _k7 9 h.q.hc h.q.hL h.q.hi h.bi h.so un ut ez y0 q0 q2 q1
     ·exact FQ.g12 _k7 10 h.q.hc h.q.hL h.q.hi h.bi un ut ez tf y0 q0 q1 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y3,j9⟩|⟨y3,j9⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g14 _k9 24 h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av cm hg j9 q0 q2
    ·exact FQ.g13 _k8 8 h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv cm hg y3 j9 q2
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g14 _k9 25 h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv av cm hg y3 j9 q2
    ·exact FQ.g13 _k8 8 h.q.hL h.q.he.2 h.q.hi h.bi h.so un ut uv cm hg y3 j9 q2
  ·exact FQ.g13 _k8 9 h.q.hL h.q.hi h.bi h.so un ut uv cm ie gr her y3 j9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x5:=h.q.he.2;have x8:=h.q.hc;have u0:=h.q.hi;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 5 x8 x5 u0 u7 u9 un ut uv av hg hk hL wax0 wax1 q0
    ·exact FQ.g14 _k9 26 x8 x5 u0 u7 u9 un ut uv hg hk hL wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 6 x8 x5 u0 u7 u9 un ut uv av hg hk wax0 wax1 wax3 q0
    ·exact FQ.g14 _k9 27 x8 x5 u0 u7 u9 un ut uv hg hk wax0 wax1 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g15 _k11 7 x8 x5 u0 u7 u9 un ut uv av hg hk wax0 wax1 wax3 q0
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·exact FQ.g14 _k9 28 x8 x5 h.q.hv.2 u7 u9 un ut hg hk wax0 wax1 wax3 q0 q2
     ·exact FQ.g13 _k8 10 x8 u0 u7 u9 un ut uv ie hk q6 wax1 wax3 q2
   ·rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
    ·exact FQ.g13 _k8 11 x8 u0 h.q.hr h.q.hs u7 un ut ue hk q6 wax0 wax2 q0
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k1 0 x5 vr q2
     ·exact FQ.g13 _k8 12 x8 u0 u7 u9 h.pay.pole.1 ie hk q6 wax0 wax2 q0 j8 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g15 _k11 8 x5 u0 u7 u9 un ut uv av cm hs rv lmu q6 y q0
   ·rcases nearDiv53 nuq with q2|⟨q2,q5⟩
    ·exact FQ.g14 _k9 29 x5 u0 u7 u9 un ut uv cm hk lmu q6 y q0 q2
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q6 q1
     ·exact FQ.g14 _k9 30 x5 u0 u7 u9 re un ut hk rv q6 y q2 q5 q7
     ·rcases h.vCases with q3|⟨q3,j2,o3,o4,o8,o6⟩
      ·exact FQ.g14 _k9 31 u0 h.q.hr h.q.hs u7 un ut ue hk y q2 q5 q1 q7 q3
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
       ·exact _P fun z=>FQ.f2 _k1 0 x5 vr q4
       ·exact FQ.g14 _k10 0 u0 u7 u9 h.pay.pole.1 ie hk y q2 q5 q1 q7 q3 o6 q4
     ·exact FQ.g14 _k10 1 x5 u0 u7 u9 un ut ue cm hk rv y q2 q5 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y4⟩|⟨q6,y4⟩|⟨q6,y4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 x6 x7 u2 h.b0 u9 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 x6 x7 u2 h.b0 u9 hg hw high.eq wax0
   ·exact FQ.g14 _k10 2 x8 x6 u2 u9 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g14 _k10 3 x8 x9 x5 u0 u7 u9 un ut uv av hg high.eq wax0 wax1
   ·exact FQ.g14 _k10 4 x8 x5 u0 u7 u9 un ut uv av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·exact FQ.g14 _k10 5 x8 x9 x5 u0 u7 un ut av hg la high.eq wax0 wax2 q0
    ·rcases h.vCases with q2|⟨q2,q5,q9,j6,o1,o7⟩
     ·exact FQ.g13 _k8 13 x8 x9 h.q.he.1 u0 u7 u9 un ut q6 wax0 wax2 q0 q2
     ·exact FQ.g14 _k10 6 x8 x9 u0 u7 m9 ie high.eq q6 wax0 wax2 q0 q2 q5 o7
   ·rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
    ·rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6,o1⟩|⟨q2,q5,q9,j6,o1⟩
     ·exact FQ.g14 _k10 7 x8 x5 u0 u2 u7 av lm high.eq q6 wax0 wax1 wax2 q0 q2
     ·rcases step53 k (53) with q1|q1
      ·rcases step53 r (42) with q3|q3
       ·exact _P fun z=>FQ.f7 _k5 0 x6 x7 u2 hg lm high.eq q5 q3
       ·exact FQ.g14 _k10 8 x8 u7 m9 ut high.eq q6 wax0 wax1 wax2 q0 q5 q9 q1 q3
      ·exact FQ.g14 _k10 9 x8 x5 u0 u2 u7 m9 ut high.eq q6 wax0 wax1 wax2 q0 q1
     ·rcases step53 k (53) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 6 x5 lm high.eq q6 wax0 q0 q5 q1
      ·exact FQ.g14 _k10 9 x8 x5 u0 u2 u7 m9 ut high.eq q6 wax0 wax1 wax2 q0 q1
     ·exact FQ.g14 _k10 10 x8 h.q.he.1 u7 m9 ut ie lm high.eq q6 wax0 wax1 wax2 q0 q5
     ·exact FQ.g14 _k10 10 x8 h.q.he.1 u7 m9 ut ie lm high.eq q6 wax0 wax1 wax2 q0 q5
    ·rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6,o1⟩|⟨q2,q5,q9,j6,o1⟩
     ·exact _P fun z=>FQ.f1 _k0 1 o2 q2
     ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
      ·exact _P fun z=>FQ.f7 _k5 1 x5 x7 hg high.eq high.w2 q0 j0 q1
      ·exact FQ.g14 _k10 11 x8 u0 u7 m9 ie high.eq q6 wax0 wax1 wax2 q0 j0 j8 q1
     ·exact _P fun z=>FQ.f6 _k4 4 x5 u0 high.w2 q0 j0 q9
     ·exact _P fun z=>FQ.f6 _k4 5 ie high.w2 q0 j0 q5
     ·exact _P fun z=>FQ.f6 _k4 5 ie high.w2 q0 j0 q5
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g13 _k8 14 x8 x9 x5 u0 u7 un ut uv high.w2 high.w5 q6 wax0 y7
    ·exact FQ.g13 _k8 15 x8 x9 x5 u0 u7 un ut uv high.w2 high.w5 q6 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k10 12 x9 x5 u0 u7 u9 un ut uv av high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k10 13 x9 x5 u0 u7 u9 un ut uv av high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g14 _k10 14 x9 x5 u0 u7 u9 un ut uv av high.eq high.w2 q6 y4 y
theorem stableF64_2_63:Rules53 .f 64 ⟨921810308,360905324,-526093084,201980718,233167213,-435147331,-78871641,0,65472412,50,0,150000500,-165066338,0,11187493,2920647,3718483⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u3:=h.q.hX;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -64 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact FQ.g13 _k8 16 x8 u0 x6 u7 u9 un ut ezr erz t0 l0 x0 y0
  ·exact FQ.g13 _k8 17 x8 x9 u3 h.q.he.1 u0 x6 u7 un ut ezr erz t0 y0
  ·have tf:4*(k-r+w)≤ -64:=by omega
   rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
   ·exact _P fun z=>FQ.f6 _k4 0 x6 ez kwz tf q0
   ·rcases splitMultiple53 hb0 (by decide) (-2) with q2|q2
    ·exact FQ.g13 _k8 18 x8 x9 u3 x5 u7 un ut uk ez kz kwz y0 q2
    ·rcases h.zeros60 with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,j7,y6⟩|⟨q1,q7,j7,y6⟩|⟨q1,q7,j7,y6⟩|⟨q1,q7,j7,y6⟩|⟨q1,q7,j7,y6⟩
     ·exact FQ.g13 _k8 19 x8 x9 u3 u0 u7 u9 uk ez kz y0 q0 q2 q1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
      ·rcases h.vCases with q4|⟨q4,y8,m1,m2,m3,o9⟩
       ·rcases step53 r (16) with q8|q8
        ·exact FQ.g13 _k8 20 x8 x9 u3 u0 h.q.hK u7 m9 ut y0 q0 q2 q4 q8
        ·exact FQ.g15 _k11 9 x8 x9 u3 u0 u7 m9 ut ay ez y0 q2 q7 q3 q4 q8
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
        exact FQ.g13 _k8 21 x8 x9 u3 h.q.hv.2 u7 m9 kz kwz y0 q0 q4 o9 ve
      ·rcases step53 w (0) with q4|q4
       ·rcases h.vCases with q8|⟨q8,m4,m5,m6,m7,m8⟩
        ·exact FQ.g13 _k8 22 x8 x9 u3 u0 u7 m9 ut kwz y0 q0 q2 q4 q8
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
         exact _P fun z=>FQ.f2 _k1 1 ya q3 m4
       ·rcases step53 k (0) with q8|q8
        ·exact FQ.g13 _k8 23 x8 x9 u3 x6 u7 u9 m9 ut ez tf y0 q4 q8
        ·exact FQ.g13 _k8 24 x8 x9 u3 u0 u7 u9 m9 ut ez tf y0 q4 q8
     ·exact FQ.g14 _k10 15 x8 x9 u3 x5 u0 u7 u9 m9 ut ez tf y0 q7 j7
     ·exact FQ.g14 _k10 15 x8 x9 u3 x5 u0 u7 u9 m9 ut ez tf y0 q7 j7
     ·exact FQ.g14 _k10 15 x8 x9 u3 x5 u0 u7 u9 m9 ut ez tf y0 q7 j7
     ·exact FQ.g14 _k10 15 x8 x9 u3 x5 u0 u7 u9 m9 ut ez tf y0 q7 j7
     ·exact FQ.g14 _k10 15 x8 x9 u3 x5 u0 u7 u9 m9 ut ez tf y0 q7 j7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x5:=h.q.he.2;have x9:=h.q.hL;have u3:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨y3,j9⟩|⟨y3,j9⟩
  ·rcases hf with q0|q0
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g15 _k11 10 x9 u3 x5 h.q.hi h.q.hv.1 h.bi h.so un ut av cm hg j9 q0 q2
    ·exact FQ.g14 _k10 16 x9 u3 x5 h.bi h.so un ut uv cm hg ie y3 j9 q2
   ·rcases more (by omega) with q2|q2
    ·exact FQ.g15 _k11 11 x9 u3 x5 h.q.hi h.q.hv.1 h.q.ha h.bi h.so un ut cm hg y3 j9 q2
    ·exact FQ.g14 _k10 16 x9 u3 x5 h.bi h.so un ut uv cm hg ie y3 j9 q2
  ·exact FQ.g14 _k10 17 x9 u3 x5 h.q.hi h.bi h.so un ut uv cm gr her y3 j9
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u0:=h.q.hi;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q6|q6
  ·specialize eqn q6
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k13 0 x8 x5 x6 h.q.ha h.b0 u7 u9 un ut hg hk hL hX wax0 wax1 q0
    ·exact FQ.g15 _k11 12 x8 x5 u7 u9 un ut uv hg ie hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k13 1 x8 x5 x6 h.q.ha h.b0 u7 u9 un ut hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g15 _k11 13 x8 x5 u7 u9 un ut uv hg ie hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g16 _k13 2 x8 x5 x6 h.q.ha h.b0 u7 u9 un ut hg hk wax0 wax1 wax2 wax3 q0
    ·rcases splitGap53 h.q.hp (by decide) (15) with q2|q2
     ·rcases step53 k (9) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 0 x6 x7 h.b0 u9 hg hk wax0 q0 q1
      ·exact FQ.g15 _k11 14 x8 x5 x7 u7 un ut hg hk wax0 wax1 wax2 wax3 q0 q2 q1
     ·exact FQ.g14 _k10 18 x8 x5 u0 u7 u9 un ut uv hk q6 wax1 wax2 wax3 q2
   ·rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
    ·rcases step53 w (0) with q2|q2
     ·exact FQ.g14 _k10 19 x8 u0 h.q.hr u7 re un ut hk q6 wax0 wax1 wax2 q0 q2
     ·rcases step53 b (0) with q1|q1
      ·rcases step53 k (0) with q3|q3
       ·exact FQ.g14 _k10 20 x8 x5 x6 u9 un ut hs q6 wax0 wax1 wax2 q2 q1 q3
       ·exact FQ.g14 _k10 21 x8 x5 u0 un ut hk q6 wax0 wax1 wax2 q0 q2 q1 q3
      ·rcases step53 w (1) with q3|q3
       ·exact FQ.g14 _k10 22 x8 u7 re un ut ie hk q6 wax0 wax1 wax2 q0 q1 q3
       ·exact FQ.g14 _k10 23 x8 x5 x6 x7 u7 u9 un ut hk q6 wax0 wax1 wax2 q3
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k1 0 x5 vr q2
     ·exact FQ.g14 _k10 24 x8 x5 u0 u7 u9 h.pay.pole.1 hk q6 wax0 wax1 wax2 q0 j8 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g16 _k13 3 x5 x6 h.q.ha h.b0 u7 u9 un ut ue cm hs lmu xmu q6 y q0
   ·rcases nearDiv53 nuq with q2|⟨q2,q5⟩
    ·exact FQ.g15 _k11 15 x5 u7 u9 un ut uv cm ie hk lmu xmu q6 y q0 q2
    ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q6 q1
     ·exact FQ.g15 _k11 16 x5 u0 u7 u9 re un ut hk rv xmu q6 y q2 q5 q7
     ·rcases h.vCases with q3|⟨q3,j2,o3,o4,o8,o6⟩
      ·rcases step53 w (0) with q4|q4
       ·exact FQ.g15 _k11 17 u0 h.q.hr u7 re un ut hk xmu y q2 q5 q1 q7 q3 q4
       ·rcases step53 b (0) with q8|q8
        ·rcases step53 k (0) with j1|j1
         ·exact FQ.g15 _k11 18 x5 x6 u9 un ut hs xmu y q2 q5 q1 q7 q4 q8 j1
         ·exact FQ.g15 _k11 19 x5 u0 un ut hk xmu y q2 q5 q1 q7 q3 q4 q8 j1
        ·rcases step53 w (1) with j1|j1
         ·exact FQ.g15 _k11 20 u7 re un ut ie hk xmu y q2 q5 q1 q7 q3 q8 j1
         ·exact FQ.g15 _k11 21 x5 x6 x7 u7 u9 un ut hk xmu y q2 q5 q1 q7 j1
      ·have vr:=hv q3
       rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
       ·exact _P fun z=>FQ.f2 _k1 0 x5 vr q4
       ·exact FQ.g15 _k11 22 x5 u0 u7 u9 h.pay.pole.1 hk xmu y q2 q5 q1 q7 q3 o6 q4
     ·exact FQ.g15 _k11 23 x5 u0 u7 u9 re un ut cm hk rv xmu y q2 q5 q7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have x9:=h.q.hL;have u0:=h.q.hi;have u2:=h.q.ha;have u3:=h.q.hX;have u7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q6|⟨q6,y4⟩|⟨q6,y4⟩|⟨q6,y4⟩
  ·specialize one q6
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 1 x6 x7 u2 h.b0 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 2 x6 x7 u2 h.b0 h.so hg hw high.eq wax0
   ·exact FQ.g15 _k11 24 x8 u3 x5 x6 h.so un ut hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
    ·exact FQ.g15 _k11 25 x8 x9 u3 x5 x6 u2 un ut hg ie la high.eq wax0 wax1 q0
    ·exact FQ.g14 _k10 25 x8 x9 u3 x5 h.b0 u7 h.so un ut uv q6 wax0 wax1 q0
   ·exact FQ.g15 _k11 26 x8 x5 x6 u2 h.b0 u7 un ut hg la high.eq wax0 wax1 wax2 wax3
   ·exact FQ.g15 _k11 27 x8 x9 x5 x6 u2 h.b0 u7 un ut hg la high.eq wax0 wax1 wax2
   ·rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
    ·rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6,o1⟩|⟨q2,q5,q9,j6,o1⟩
     ·exact FQ.g15 _k11 28 x8 u3 x5 u0 u2 u7 av lm high.eq q6 wax0 wax1 wax2 q0 q2
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·exact _P fun z=>FQ.f6 _k4 2 x5 x6 x7 u2 hg lm q1
      ·rcases step53 k (53) with q3|q3
       ·exact FQ.g15 _k11 29 x8 u3 u7 m9 ut lm high.eq q6 wax0 wax1 wax2 q0 q9 q1 q3
       ·exact FQ.g15 _k11 30 x8 u3 x5 u0 u2 u7 m9 ut high.eq q6 wax0 wax1 wax2 q0 q3
     ·rcases step53 k (53) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 6 x5 lm high.eq q6 wax0 q0 q5 q1
      ·exact FQ.g15 _k11 30 x8 u3 x5 u0 u2 u7 m9 ut high.eq q6 wax0 wax1 wax2 q0 q1
     ·exact FQ.g15 _k11 31 x8 u3 x5 x7 u7 m9 ut lm high.eq q6 wax0 wax1 wax2 q0 q5
     ·exact FQ.g15 _k11 31 x8 u3 x5 x7 u7 m9 ut lm high.eq q6 wax0 wax1 wax2 q0 q5
    ·exact FQ.g15 _k12 0 x8 u3 x5 u0 u7 m9 high.eq high.w2 q6 wax0 wax1 wax2 q0 j0 j8
   ·rcases se q6 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g15 _k12 1 x8 x9 u3 x5 u0 u7 un ut av lm high.eq high.w2 q6 wax0 y7
    ·exact FQ.g15 _k12 2 x8 x9 u3 x5 u0 u7 un ut av lm high.eq high.w2 q6 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k12 3 x9 u3 x5 h.b0 u7 un ut av lm la high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k12 4 x9 u3 x5 h.b0 u7 un ut av lm la high.eq high.w2 q6 y4 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g15 _k12 5 x9 u3 x5 u0 u7 un ut av lm la high.eq high.w2 q6 y4 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableF6463
section ProofsStationaryE256Bound64
namespace ProximityPrize.SubmissionBinaryLower
namespace _F903_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hy:=a (a v3 v8) (m 2 v6)
def hz:=a (s (s v7 v4) v8) (m 2 v6)
def hA:=a (s (s v2 v0) v3) (m 2 v1)
def hB:=a (a (a (a (a (a (a (a (m 229649499 (s v0 v1)) (m 104813669 v1)) (m (-117211302) v2)) (m 55314315 v3)) (m 41815163 (s v4 v5))) (m (-44449935) v6)) (m (-55445416) (s v7 v5))) (m 9083151 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 13774512 v11)
def hC:=a (a v3 v7) (m 2 v5)
def hD:=a (a (a (a (a (a (a (a (m 32402856 (s v0 v1)) (m 16200099 v1)) (m (-25212982) v2)) (m 7168036 v3)) (m 5439055 (s v4 v5))) (m (-1815003) v6)) (m (-7198772) (s v7 v5))) (m 1178919 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1790730 v11)
def hE:=a (a (a (a (a (a (a (a (m 35057084 (s v0 v1)) (m 2527347 v1)) (m (-30538998) v2)) (m 8709879 v3)) (m 6560220 (s v4 v5))) (m (-2169476) v6)) (m (-8699656) (s v7 v5))) (m 1069893 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 2125578 v11)
def hF:=m 2 (a (s v3 v4) v7)
def hG:=s (s (m 3 v4) (m 2 v13)) v6
def hH:=a (a v0 v4) (m 2 v2)
def hI:=a (s (s v3 v1) v4) (m 2 v2)
def hJ:=m 5000000000 v10
def hK:=s (a (m 3 v6) v2) (m 2 v0)
def hL:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def hM:=a z0 z1
def hN:=m 2 (a z1 z1)
def hO:=m 16 (a (k 16) z1)
def hP:=m 4 (a (k 128) z1)
def hQ:=m 16 (a (k 17) z1)
def hR:=s v8 v9
def ce:=T (a hE hJ) z0
def l:=L z0 v11
def y:=L z0 v2
def A:=L (a v0 v2) z1
def dl:=L z0 v4
def b:=L v1 v0
def j:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def f:=L z0 hR
def cZ:=L (a (a v6 v0) v2) z1
def hu:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cs:=E (a (s v3 v4) v7) z0
def be:=L (k 2) v10
def e:=L z0 v10
def d:=L (m 2 v5) v10
def ff:=L v3 (n z1)
def bG:=L z0 v6
def i:=L z0 v0
def cG:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eg:=L (a (n z1) z1) v3
def h:=L v2 z0
def b1:=L v1 z0
def q:=L v8 (a z1 hR)
def dU:=L v3 (s v8 (m 2 v7))
def dV:=L v6 z0
def cV:=L hM v1
def dk:=L hM v6
def b2:=E v2 z1
def bt:=E v8 z1
def U:=L v5 z0
def gX:=E v6 z0
def h8:=L (k 2) v4
def hi:=L (a (s v8 (m 2 v7)) z1) v3
def hj:=L (a v4 (m 2 v7)) (m 2 v8)
def D:=L z0 v5
def g:=L (k 256) v12
def ew:=L (s (m 2 v7) (m 2 v0)) v8
def ey:=L v12 hF
def ez:=L z0 (a (a v3 v7) v0)
def eA:=L hF (n v12)
def r:=T (a (a (a hE (m 50 v6)) hJ) (m 7012 v13)) z0
def o:=L v6 z1
def dW:=L (n v0) v3
def B:=L v12 v13
def dm:=L hF (u v12 (-1))
def eB:=L v5 (a v3 v0)
def N:=L (a v0 v2) v6
def bJ:=L hF (u v12 0)
def dn:=L v6 v4
def hk:=L v7 z1
def dp:=L (u v12 0) hF
def eC:=L z1 v4
def eD:=L v7 (n z1)
def dq:=L v1 z1
def eE:=L (k 4) (s (m 2 v0) v2)
def eF:=L (a (n z1) z1) v2
def eG:=L (s (a v0 v2) v1) (m 2 z0)
def dX:=L (m 2 hM) (s (a v3 v7) v6)
def hl:=L v4 z1
def b5:=L z0 v1
def hm:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def hn:=L (a z1 z1) v5
def ho:=L (s (a v3 v5) v4) (m 2 z0)
def cW:=L (a v2 v5) z1
def dY:=L v7 (a v4 v0)
def dZ:=L (u v12 1) hF
def V:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def c:=E v7 (s (a (m 2 v13) v8) v4)
def bg:=L hF (u v12 2)
def w:=G (m 2 (s (m 3 v4) (m 2 v13))) (a (m 3 (s v8 v0)) v6)
def I:=L (u v12 3) hF
def J:=E v13 v12
def bK:=E v13 (m 2 v12)
def bL:=E v11 v13
def z:=L (s v13 v12) v11
def x:=E v13 (m 3 v12)
def bM:=L (m 4 v12) v11
def cX:=L v5 z1
def cY:=L (k 3) v8
def b3:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def b6:=L hK hL
def hp:=L hz (m 4 (k 43))
def e0:=L v2 z1
def d0:=E v3 (s (a (m 2 v6) v4) v1)
def hq:=L z0 (s (a (s (m 2 v1) v3) v2) v4)
def dr:=L (u v5 3) (m 2 (a (s v0 v1) v3))
def ds:=E v6 v5
def hr:=L (m 4 (a (k 43) z1)) hI
def hs:=L hH (m 4 (k 54))
def ht:=L z0 v3
def bu:=E v2 (s (a (m 2 v5) v3) v0)
def hv:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def eH:=E v5 v4
def hw:=L (m 4 (a (k 43) z1)) hA
def eI:=L v4 (m 16 (k 16))
def bc:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ck:=L hO v12
def dt:=L hF (u v12 7)
def ba:=L (u v12 8) hF
def hx:=L hz (m 4 (k 128))
def bN:=E v5 (m 3 v4)
def eJ:=L hP hA
def bI:=L (a (s (s v2 (m 2 v0)) v3) (m 3 v1)) (m 2 z1)
def eK:=L hz (m 4 (k 136))
def eL:=L (m 4 (a (k 136) z1)) hA
def e2:=L v4 (m 16 (k 17))
def dL:=L hQ v12
def eM:=L hz (m 4 (k 144))
def eN:=L (m 4 (a (k 144) z1)) hA
def eO:=L v4 (m 16 (k 18))
def e3:=L (m 16 (a (k 18) z1)) v12
def eP:=L hz (m 4 (k 152))
def eQ:=L (m 4 (a (k 152) z1)) hA
def eR:=L v4 (m 16 (k 19))
def eS:=L (m 16 (a (k 19) z1)) v12
def eT:=L hz (m 4 (k 160))
def eU:=L (m 4 (a (k 160) z1)) hA
def eV:=L v4 (m 16 (k 20))
def eW:=L (m 16 (a (k 20) z1)) v12
def eX:=L hz (m 4 (k 168))
def eY:=L (m 4 (a (k 168) z1)) hA
def eZ:=L v4 (m 16 (k 21))
def f0:=L (m 16 (a (k 21) z1)) v12
def f1:=L hz (m 4 (k 176))
def f2:=L (m 4 (a (k 176) z1)) hA
def f3:=L v4 (m 16 (k 22))
def f4:=L (m 16 (a (k 22) z1)) v12
def f5:=L hz (m 4 (k 184))
def f6:=L (m 4 (a (k 184) z1)) hA
def f7:=L v4 (m 16 (k 23))
def cD:=L z0 v8
def f8:=L (m 16 (a (k 23) z1)) v12
def f9:=L hy (m 4 (k 192))
def bf:=L (m 2 v13) (m 3 v11)
def e4:=L (m 4 (a (k 192) z1)) hy
def e5:=L v12 (m 16 (k 24))
def fa:=L (m 16 (a (k 24) z1)) v12
def fb:=L hz (m 4 (k 200))
def fc:=L (m 4 (a (k 200) z1)) hA
def fd:=L v4 (m 16 (k 25))
def fe:=L (m 16 (a (k 25) z1)) v12
def fg:=L hz (m 4 (k 208))
def fh:=L (m 4 (a (k 208) z1)) hA
def fi:=L v4 (m 16 (k 26))
def fj:=L (m 16 (a (k 26) z1)) v12
def fk:=L hy (m 4 (k 216))
def e6:=L (m 4 (a (k 216) z1)) hy
def e7:=L v12 (m 16 (k 27))
def fl:=L (a (s (s v7 (m 2 v4)) v8) (m 3 v6)) (m 2 z1)
def fm:=L (m 16 (a (k 27) z1)) v12
def e8:=L hP hz
def fo:=L hN (a (s (s v7 (m 2 v4)) v8) (m 3 v6))
def dM:=L hF (u v12 8)
def dN:=L (u v12 9) hF
def dO:=L hL hK
def cE:=L (k 2) hK
def e9:=L v3 z1
def fp:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def fq:=L (a v4 z1) v7
def ct:=L hL z0
def dP:=L (a v0 v1) z1
def ea:=L (a v0 v1) v3
def eb:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def ec:=E v4 (s (a (m 2 v6) v5) v2)
def ed:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) z0
def ee:=L (s (s (m 3 v2) (m 2 v6)) v3) (m 2 z0)
def cj:=L (m 2 hM) hG
def ef:=L hy (m 4 (k 54))
def cu:=L (m 5 v7) (a (a (s (a (m 4 v13) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dQ:=L (m 4 (a (k 54) z1)) hy
def cF:=L v12 (m 16 (k 16))
def fr:=L hz (m 4 (k 45))
def fs:=L hR (m 2 z1)
def dR:=L hR v8
def ft:=L hN hR
def fu:=L (m 2 hM) (s (s (m 3 v1) (m 2 v6)) v2)
def fv:=L (m 4 (a (k 45) z1)) hI
def fw:=L hH (m 4 (k 58))
def fx:=L (m 2 hM) (s (s (m 3 v0) (m 2 v5)) v1)
def fy:=L (m 4 (a (k 45) z1)) hA
def fz:=L (a v0 v1) v4
def eh:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def fA:=E v5 (s (a (m 2 v8) v6) v3)
def ei:=L (u v7 3) (m 2 (a (s v2 v3) v5))
def ej:=E v8 v7
def fB:=L hQ v7
def fC:=L v2 (k 239)
def fD:=L (a (k 239) z1) v3
def ek:=L v12 (m 16 (k 18))
def fE:=T (a hD hJ) z0
def dS:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def el:=L (m 2 v2) (a v3 v0)
def b0:=T (a (a (a hD (m 50 v6)) hJ) (m 265 v13)) z0
def em:=L (a v6 v5) (a v4 v0)
def di:=L (a v2 (m 3 v5)) v8
def fF:=L hG (m 2 z1)
def fG:=L (k 256) v4
def fH:=L v4 v5
def fI:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def fJ:=L hN (s (s (m 3 v0) (m 2 v5)) v1)
def fK:=L v2 (k 342)
def fL:=L (a (k 342) z1) v7
def en:=L hN (s (s (m 3 v1) (m 2 v6)) v2)
def fM:=L hO v5
def fN:=L hH (m 4 (k 57))
def fO:=L (m 4 (a (k 57) z1)) hy
def eo:=L v12 (m 16 (k 17))
def fP:=L (s (s v1 v6) v2) (m 2 (n (k 48)))
def fQ:=L hH (m 4 (k 61))
def fR:=L hN hG
def fS:=L (m 4 (a (k 61) z1)) hy
def fT:=L (m 2 (a (n (k 48)) z1)) (s (s v4 v13) v6)
def fU:=L hz (m 4 (k 25))
def fV:=L v5 v6
def fW:=E v4 z1
def fX:=L (k 4) (s (m 2 v0) v3)
def ep:=L (m 2 (a (s v0 v1) v3)) (u v5 2)
def fY:=L (m 4 (a (k 25) z1)) hI
def fZ:=L hH (m 4 (k 40))
def g0:=L (m 4 (a (k 40) z1)) hy
def dT:=T (a hB hJ) z0
def t:=T (a (a (a hB (m 50 v6)) hJ) (m 50 v13)) z0
def g1:=L v7 z0
def er:=L hM v7
def g2:=L v3 z0
def g3:=L hM v3
def g4:=L hG (m 2 (k 51))
def g5:=L (m 2 (a (k 51) z1)) hG
def g6:=L hy (m 4 (k 39))
def g7:=L (m 4 (a (k 39) z1)) hy
def g8:=L hz (m 4 (k 27))
def g9:=L (m 4 (a (k 27) z1)) hz
def ga:=L hy (m 4 (k 42))
def gb:=L (m 4 (a (k 27) z1)) hI
def gc:=L (m 4 (a (k 42) z1)) hH
def gd:=L v5 (m 16 (k 17))
def gf:=L v7 (k 341)
def gg:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def gh:=E v4 (s (a (m 2 v7) v5) v2)
def gi:=E v7 v6
def gj:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def gk:=L (s (s (m 3 v2) (m 2 v7)) v3) (m 2 z0)
def gl:=L (a (k 341) z1) v4
def gm:=L v6 (m 16 (k 16))
def bb:=L hG (m 2 z0)
def gn:=L v0 z0
def es:=L (k 2) v0
def et:=L v8 z1
def dj:=L (k 2) v8
def go:=L (k 256) v7
def gp:=L (m 5 v5) (a (a (s (a (m 4 v8) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def gq:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def gr:=L (k 2) v6
def gs:=L (a (a v2 v6) (m 2 v4)) (m 4 (k 54))
def gu:=L v0 (a z1 (s v0 v1))
def gv:=L (s v0 v1) (m 2 z0)
def eu:=L (m 2 hM) hR
def ev:=L hK z1
def bn:=L z0 v7
def gw:=L (k 256) v8
def bo:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v7 v0)) v5)
def bp:=L (a v5 v1) (a (a (s (s (a (s (m 2 v3) v6) (m 3 v0)) (m 4 v2)) v1) v7) v0)
def bq:=E v9 (m 3 v8)
def br:=L (u v8 8) (m 2 (a (s v3 v4) v6))
def bs:=L (k 2) (s (a (m 3 v5) v2) (m 2 v0))
def gx:=L hC (m 4 (k 128))
def gy:=L hP hy
def gz:=L hO v8
def gA:=L hC (m 4 (k 136))
def gB:=L (m 4 (a (k 136) z1)) hy
def gC:=L hQ v8
def gD:=L hC (m 4 (k 144))
def gE:=L (m 4 (a (k 144) z1)) hy
def gF:=L (m 16 (a (k 18) z1)) v8
def gG:=L hC (m 4 (k 152))
def gH:=L (m 4 (a (k 152) z1)) hy
def gI:=L v12 (m 16 (k 19))
def gJ:=L (m 16 (a (k 19) z1)) v8
def gK:=L hC (m 4 (k 160))
def gL:=L (m 4 (a (k 160) z1)) hy
def gM:=L v12 (m 16 (k 20))
def gN:=L (m 16 (a (k 20) z1)) v8
def gO:=L hC (m 4 (k 168))
def gP:=L (m 4 (a (k 168) z1)) hy
def gQ:=L v12 (m 16 (k 21))
def gR:=L (m 16 (a (k 21) z1)) v8
def gS:=L hC (m 4 (k 176))
def gT:=L (m 4 (a (k 176) z1)) hy
def gU:=L v12 (m 16 (k 22))
def gV:=L (m 16 (a (k 22) z1)) v8
def gW:=L hC (m 4 (k 184))
def gY:=L (m 4 (a (k 184) z1)) hy
def gZ:=L v12 (m 16 (k 23))
def h0:=L (m 16 (a (k 23) z1)) v8
def h1:=L hC (m 4 (k 192))
def h2:=L (m 16 (a (k 24) z1)) v8
def h3:=L hC (m 4 (k 200))
def h4:=L (m 4 (a (k 200) z1)) hy
def h5:=L v12 (m 16 (k 25))
def h6:=L (m 16 (a (k 25) z1)) v8
def h7:=L hC (m 4 (k 208))
def h9:=L (m 4 (a (k 208) z1)) hy
def ha:=L v12 (m 16 (k 26))
def hb:=L (m 16 (a (k 26) z1)) v8
def hc:=L hC (m 4 (k 216))
def hd:=L (m 16 (a (k 27) z1)) v8
def he:=L hC (m 4 (k 224))
def hf:=L (m 4 (a (k 224) z1)) hy
def hg:=L v12 (m 16 (k 28))
def hh:=L (m 16 (a (k 28) z1)) v12
def M:Int:=27549024
def W:Int:=54498906
def b4:Int:=221519462
def b7:Int:=13608147
def b8:Int:=30095389665
def b9:Int:=749014980
def bd:Int:=21809873
def bh:Int:=1050
def bi:Int:=26129637
def bj:Int:=703267812
def bk:Int:=713338608
def bl:Int:=18166302
def bm:Int:=55314315
def bv:Int:=221204328
def bw:Int:=248517766
def bx:Int:=30012837666
def bz:Int:=331885890
def bA:Int:=332672496
def bB:Int:=6419358
def bC:Int:=663612984
def bD:Int:=82647072
def bE:Int:=957469394
def bF:Int:=12753468
def bH:Int:=10036332604
def bO:Int:=104010582
def bP:Int:=124455214
def bQ:Int:=12975556
def bR:Int:=17118288
def bS:Int:=34009248
def bT:Int:=429478524
def bU:Int:=4536049
def bV:Int:=507500236
def bW:Int:=56703476
def bX:Int:=62117479
def bY:Int:=66254611
def bZ:Int:=7243220
def ca:Int:=80034233776
def cb:Int:=88899770
def cc:Int:=9072098
def cd:Int:=98387782
def cf:Int:=195178422
def cg:Int:=20063593110
def ch:Int:=249671660
def ci:Int:=4251156
def cl:Int:=10031796555
def cm:Int:=10698930
def cn:Int:=139737944
def co:Int:=2125578
def cp:Int:=21255780
def cq:Int:=4258426
def cr:Int:=9174236
def cv:Int:=12838716
def cw:Int:=1794363
def cx:Int:=2139786
def cy:Int:=235099
def cz:Int:=30012838716
def cA:Int:=30108997812
def cB:Int:=46402281
def cC:Int:=78153812
def cH:=-21982454
def cI:Int:=10004279222
def cJ:Int:=1069893
def cK:Int:=10991227
def cL:Int:=15007073514
def cM:Int:=165942945
def cN:Int:=17409535
def cO:Int:=17810877
def cP:Int:=2139436
def cQ:Int:=23970805
def cR:Int:=36332604
def cS:Int:=52136598
def cT:Int:=60025677432
def cU:Int:=9053809
def d1:=-139737944
def d2:Int:=139620003
def d3:Int:=169048785
def d4:Int:=20008558444
def d5:Int:=21982454
def d6:Int:=234422604
def d7:Int:=26131737
def d8:Int:=30012352665
def d9:Int:=30390301
def da:Int:=3209679
def db:Int:=3536757
def dc:Int:=497559636
def dd:Int:=50021396110
def de:Int:=5054694
def df:Int:=6376734
def dg:Int:=80179676
def dh:Int:=8557376
def du:=-4278688
def dv:=-8557376
def dw:=-9200652
def dx:Int:=10004279572
def dy:Int:=10004715676
def dz:Int:=104457210
def dA:Int:=137745120
def dB:Int:=139206843
def dC:Int:=15006419358
def dD:Int:=194357345
def dE:Int:=216579854
def dF:Int:=415778418
def dG:Int:=50020587775
def dH:Int:=5002139611
def dI:Int:=5002139786
def dJ:Int:=5002357838
def dK:Int:=60190779330
def e1:=-172443780
@[reducible] def c0:List FQ.C:=[p [gn,es] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gu,es,gv] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [dq,eE,eF,eG] [2,1,3,2],p [dq,eF,eE,eG] [2,3,1,2]]
@[reducible] def c3:List FQ.C:=[p [e9,b,h,fp,cV] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [hl,y,A,b5,hm,hn,ho] [2,7,3,1,1,3,2],p [dq,ht,bu,hv,eH,hw,eI] [8,4,1,2,2,3,2],p [bu,bN,eJ,bI,eI] [1,2,3,2,6],p [bu,bN,bI,eL,e2] [1,2,2,3,6],p [bu,bN,bI,eN,eO] [1,2,2,3,6],p [bu,bN,bI,eQ,eR] [1,2,2,3,6],p [bu,bN,bI,eU,eV] [1,2,2,3,6],p [bu,bN,bI,eY,eZ] [1,2,2,3,6],p [bu,bN,bI,f2,f3] [1,2,2,3,6],p [bu,bN,bI,f6,f7] [1,2,2,3,6],p [bu,bN,bI,fc,fd] [1,2,2,3,6],p [bu,bN,bI,fh,fi] [1,2,2,3,6],p [dq,bu,eH,fx,fy,e2] [4,3,2,2,3,2],p [b5,fG,fH,bu,fI,fJ,fK] [4,8,8,-3,3,1,6],p [e0,ep,gb,gc,gd] [8,1,2,2,2]]
@[reducible] def c5:List FQ.C:=[p [e0,dl,d0,hq,dr,ds,hr,hs] [8,12,3,6,2,6,5,4],p [b5,dP,ea,eb,ec,ed,ee] [6,2,4,2,3,3,1],p [y,d0,dr,ds,fu,fv,fw] [4,9,2,6,6,5,4],p [y,d0,dr,ds,en,fM,fN] [16,6,3,4,4,5,6],p [y,d0,dr,ds,en,fP,fQ] [2,2,1,3,3,5,2],p [e0,fV,d0,fW,fX,ep,fY,fZ] [2,2,-1,-6,2,1,3,2],p [b5,dP,ea,eb,ec,ee,ed] [6,2,4,2,3,1,3]]
@[reducible] def c6:List FQ.C:=[p [e9,gg,gh,b1,gi,gj,gk,gl,gm] [9,2,6,3,8,3,2,6,8]]
@[reducible] def c7:List FQ.C:=[p [b5,dP,fz,eh,fA,ei,ej,fB,fC] [6,4,2,2,6,3,4,5,6],p [i,go,eh,gp,b1,ei,ej,gq,gr,gs] [47,75,3,18,73,45,60,73,99,90]]
@[reducible] def c8:List FQ.C:=[p [i,y,bn,b5,gw,bo,bp,bq,br,bs,gx] [5,29,45,36,108,3,18,-12,9,43,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gz,gA] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gC,gD] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gF,gG] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gJ,gK] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gN,gO] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gR,gS] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,gV,gW] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,h0,h1] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,h2,h3] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,h6,h7] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,hb,hc] [5,29,45,36,3,18,-12,9,43,108,54],p [i,y,bn,b5,bo,bp,bq,br,bs,hd,he] [5,29,45,36,3,18,-12,9,43,108,54]]
@[reducible] def c9:List FQ.C:=[p [ce,l,y,A,dl,b,j,f,cZ,hu,cs,be] [3,df,5259225,20729126,10990702,dg,cN,da,6507903,525,8689433,dC],p [ce,l,y,A,dl,j,e,d,f,cZ,cs,ff] [1,co,162112077,60362651,d9,32529737,dH,175,cJ,2169476,-23830081,dg],p [ce,l,bG,i,j,e,d,f,cG,eg,h,b1] [1,co,4390744,22078556,cP,dH,175,cJ,6560220,4431007,8860814,d9],p [ce,l,b,e,d,f,q,cs,dU,eg,h,dV,cV] [1,co,35057084,dH,175,175,1069718,6560220,1069718,16339817,30538998,2169476,2527347],p [ce,l,y,b,e,d,f,q,cZ,cG,cs,dU,dk] [1,co,15953106,32529737,dH,175,175,1069718,13812470,16339817,-9779597,1069718,27982811],p [ce,l,i,b,e,f,cs,dU,b2,bt,U,gX,h8] [1,co,2527347,32529737,dI,cJ,-26119414,cN,30538998,cN,350,2169476,32679634],p [ce,l,A,b,j,e,d,f,q,cZ,cs,hi,hj] [2,ci,12650584,54037359,11022115,cI,350,387061,1752725,4338952,23369133,18744661,10248693],p [fE,l,bG,i,dS,b,j,D,d,f,cG,el] [1,1790730,3623932,3592888,120,14443160,1759597,10004117555,dJ,1178919,5438935,3648362],p [dT,l,y,dS,b,j,D,d,f,cG,el,cs] [1,13774512,205744,7684191,118889768,5946062,cl,5018166302,9083151,44449935,2366464,-10318963]]
@[reducible] def c10:List FQ.C:=[p [ce,l,bG,y,A,b,D,d,f,q,g,cG,ew,ey] [2,ci,26201246,29766776,29764376,65059474,d4,dx,350,cP,8709879,30540198,cP,8709879],p [ce,l,y,A,b,j,D,d,f,g,cZ,ez,eA] [3,df,16249402,31719828,dg,cN,bx,dC,da,9840330,6508428,cK,9840330],p [dT,l,bG,y,A,b,D,d,f,q,g,cG,ew,ey] [2,M,105359086,165987432,11892124,ch,cg,bH,bU,13630253,bm,194258956,13630253,bm],p [dT,l,o,y,b5,b,j,D,d,f,g,ez,eA] [6,bD,266699610,182810036,46105146,573600664,b4,dK,cA,W,125445489,cn,125445489]]
@[reducible] def c11:List FQ.C:=[p [r,l,o,A,dW,b,j,D,d,f,g,B,h,dm] [1,co,2169426,12742752,cK,d9,cP,cI,dI,cJ,3287122,7012,9238502,3280110],p [r,l,b,j,D,d,eB,f,g,B,N,bJ,h,dV] [1,co,d9,cP,10015270449,dI,cK,cJ,7012,7012,12742752,3280110,9238502,14912178],p [r,l,i,j,dn,D,d,f,g,B,bJ,h,dk,b1] [6,bF,105885294,34819070,d5,60025675332,cz,bB,42072,42072,8689433,43957708,8965898,160359352],p [r,l,b,dn,D,d,f,g,B,hk,h,dp,dk,cV] [2,ci,70114168,30540198,d4,dx,cx,14024,14024,34819070,61077996,8709879,26201346,de],p [r,l,o,A,b,j,e,D,eB,f,g,B,b2,dm] [1,co,2169426,12742752,d9,cP,dI,10990877,cK,cJ,3287122,7012,9238502,3280110],p [r,l,o,i,b,e,f,g,B,b2,eC,U,eD,dp] [2,ci,4338852,de,65059474,dx,cx,14024,14024,61077996,30540198,700,34819070,8709879],p [r,l,A,b,j,e,f,g,B,N,bJ,b2,U,dX] [3,df,22754080,dg,cN,dC,da,21036,21036,4482949,9840330,-5258175,bh,cK],p [r,l,y,A,b,j,D,d,f,g,B,N,bJ,dX] [3,df,5258175,22754080,dg,cN,bx,dC,da,21036,21036,4482949,9840330,cK],p [r,l,o,A,b,j,D,d,cW,f,g,B,dY,dZ] [2,ci,4338852,25485504,60780602,4278872,20027035448,dx,18477004,cx,4445031,14024,d5,4431007],p [r,l,y,A,b,j,f,g,B,N,V,c,be,U,bg] [10,cp,61492158,105156872,237955648,43376814,cm,415282,44035028,288194,d5,cH,50021397860,3500,bd],p [r,l,A,b,f,q,g,N,w,c,h,be,U,I,J] [6,bF,63211742,cf,bh,6418308,cy,19663078,32679634,dz,100359168,cz,2100,bi,cC],p [r,A,b,j,f,g,N,w,V,c,h,be,U,bK,bL] [12,130550221,324804549,38966253,cv,17114752,9069782,bd,13293021,cS,cO,cT,4200,dv,-25506936],p [r,A,b,j,f,z,g,N,w,V,c,h,be,U,x] [12,130550221,324804549,38966253,cv,25506936,165192,9069782,bd,13293021,cS,cO,cT,4200,dv],p [r,A,b,j,f,z,g,N,w,V,c,h,be,U,bM] [12,130550221,324804549,38966253,cv,16949560,17279944,9069782,bd,13293021,cS,cO,cT,4200,dh],p [r,l,o,y,A,b,j,cX,q,g,B,c,be,cY,bg] [10,cp,21694260,61492158,105445066,259938102,65359268,3500,cm,415282,44035028,cH,50021397860,32681384,bd],p [r,l,A,b,cX,q,g,N,w,c,h,be,cY,I,J] [6,bF,63211742,cf,2100,bB,cy,19663078,32679634,dz,100359168,cz,bh,bi,cC],p [r,o,A,b,j,cX,q,g,w,c,h,be,cY,bK,bL] [12,4223239,d2,338097570,52259274,4200,cv,17114752,bd,cS,cO,cT,d7,dv,-25506936],p [r,o,A,b,j,cX,q,z,g,w,c,h,be,cY,x] [12,4223239,d2,338097570,52259274,4200,cv,25506936,165192,bd,cS,cO,cT,d7,dv],p [r,o,A,b,j,cX,q,z,g,w,c,h,be,cY,bM] [12,4223239,d2,338097570,52259274,4200,cv,16949560,17279944,bd,cS,cO,cT,d7,dh],p [r,l,y,A,b,j,e,d,f,g,B,N,V,c,bg] [10,cp,61492158,105156872,237955648,43376814,dd,1750,cm,415282,44035028,288194,d5,cH,bd],p [r,l,o,b,e,d,f,g,c,h,b3,b6,I,J,hp] [4,8502312,2071366,130118948,d4,700,4279572,8910508,21688407,117101298,29764376,de,17419758,43348766,13130663],p [r,l,o,A,b,e,d,f,c,bc,h,b3,I,J,ck] [6,bF,52114498,11097244,cf,bx,bh,bB,39097942,26261326,67091440,39097942,bi,cC,cy],p [r,o,A,b,j,e,d,q,g,V,c,h,b3,bK,bL] [6,10855624,37095192,145077980,2158832,bx,bh,bB,dh,cQ,cq,41620248,bd,du,-12753468],p [r,y,A,b,j,e,d,f,z,g,N,V,c,x,dt] [10,61492158,105156872,237955648,43376814,dd,1750,cm,cp,21947533,288194,d5,cH,-65290808,bd],p [r,b,j,e,d,q,z,g,c,h,b3,b6,x,ba,hx] [16,bV,bQ,ca,2800,bR,bS,bP,bY,bT,bO,bZ,cd,bW,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,ck,eK] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,dL,eM] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,e3,eP] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,eS,eT] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,eW,eX] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,f0,f1] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,f4,f5] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX]]
@[reducible] def c12:List FQ.C:=[p [r,y,cD,b,e,d,f,z,N,V,c,b3,x,f8,f9] [10,68008872,16231006,192406596,dd,1750,cm,cp,107617304,66445387,-8166618,28717791,-37659136,91721628,45791984],p [r,o,b,e,d,q,c,h,b3,b6,x,bf,ba,e4,e5] [4,58873590,130118948,d4,700,4279572,20618514,117101298,27624590,de,35540772,2834104,9249587,16340342,32625620],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,fa,fb] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,b,j,e,d,q,z,c,h,b3,b6,x,ba,fe,fg] [16,bV,bQ,ca,2800,bR,bS,bY,bT,bO,bZ,cd,bW,bP,bX],p [r,y,cD,b,e,d,f,z,N,V,c,b3,x,fj,fk] [10,68008872,16231006,192406596,dd,1750,cm,cp,107617304,66445387,-8166618,28717791,-37659136,91721628,45791984],p [r,o,b,e,d,q,c,h,b3,b6,x,bf,ba,e6,e7] [4,58873590,130118948,d4,700,4279572,20618514,117101298,27624590,de,35540772,2834104,9249587,16340342,32625620],p [r,A,b,e,d,f,z,c,h,b3,b6,x,ba,fl,fm] [6,2071366,cf,bx,bh,bB,bF,39097942,172544898,43610881,8617724,65400344,bi,13130663,82596],p [r,o,y,A,cD,e,d,f,z,V,c,x,e8,fo,dM] [6,207295596,387137196,180014340,90721212,bx,bh,bB,bF,97589211,-91007240,-194810020,41298,97261885,71459574],p [r,A,cD,b,e,d,f,z,w,c,h,b6,x,e8,dN] [12,193415506,14829250,390356844,60025675332,2100,cv,25506936,72643046,232219387,170145204,2907266,148275510,26212233,52259274],p [r,o,A,b,j,e,d,f,z,g,V,c,h,b3,bM] [6,17274982,37095192,151497338,8578190,bx,bh,bB,8474780,8639972,17551447,cq,41620248,bd,4278688],p [r,l,o,i,y,b,j,e,d,q,g,B,c,dO,bg] [2,ci,69701620,5056094,36963356,32378790,32680684,cI,350,cx,13155610,61097220,-30541598,32681384,cQ],p [r,l,o,b,e,d,f,q,g,w,c,h,cE,I,J] [6,bF,104649152,cf,bx,bh,bh,6418308,cy,32679634,dz,224671398,41437410,bi,cC],p [r,o,b,j,e,d,f,g,w,V,c,h,cE,bK,bL] [24,400720445,649609098,77932506,120051350664,4200,25677432,34229504,43619746,26586042,104273196,454481763,d2,-17114752,-51013872],p [r,o,i,y,b,j,e,d,q,z,g,c,dO,x,dt] [2,69701620,5056094,36963356,32378790,32680684,cI,350,cx,ci,23998337,-30541598,32681384,-65348376,cQ],p [r,i,e,d,f,q,z,g,w,c,h,cE,x,ba,b1] [18,376236962,90038512998,3150,3150,19254924,38260404,247788,98038902,313371630,569365042,19663078,196201032,78388911,585535266],p [r,o,b,j,e,d,f,z,g,w,V,c,h,cE,bM] [24,400720445,649609098,77932506,120051350664,4200,25677432,33899120,34559888,43619746,26586042,104273196,454481763,d2,17114752],p [r,l,y,A,j,e,d,q,g,B,N,fq,c,ct,bg] [2,ci,324224154,64342932,65059474,cI,350,cx,13155610,125854800,60721322,32378790,-62920388,65060174,56349595],p [r,l,b,e,d,q,g,N,w,c,h,I,J,cj,ef] [48,102027744,1561427376,240102701328,8400,51354864,159906647,662990160,261434272,1025288706,802881744,303852609,751651180,126426284,189631026],p [r,l,A,b,e,d,q,N,c,cu,h,I,J,dQ,cF] [10,cp,127141426,325297370,dd,1750,cm,10981524,-5642462,32679284,167267030,35378699,119362092,16341392,13225995],p [r,l,b,e,d,q,N,w,c,h,I,J,ck,fr,fs] [8,17004624,260237896,40017116888,1400,40163615,78893889,33037555,107670409,165418095,34839516,83134502,21384046,31605871,31604471],p [r,l,A,b,e,d,dR,N,w,cu,h,I,J,ck,ft] [6,bF,63211742,cf,bx,bh,4027413,30108799,1342471,20891442,89913447,bi,cC,cy,10446771],p [r,l,A,b,e,d,q,N,w,c,h,J,cj,fD,ek] [3,df,14185413,97589211,15006418833,525,da,1121835,7629763,26098968,76309746,21657148,350,bi,21657148],p [r,l,A,b,e,d,q,N,w,c,h,I,J,cj,e3] [6,bF,63210342,cf,bx,bh,bB,19663428,32679284,dz,100360218,bi,cC,700,cy],p [r,y,A,b,j,e,d,q,g,N,w,c,ct,bK,bL] [6,30292167,71921621,d3,bi,bx,bh,bB,dh,37085986,cQ,52200036,d7,du,-12753468],p [r,y,A,b,j,e,d,q,z,g,N,c,ct,x,dM] [2,129951414,31964142,32378790,32680684,cI,350,cx,ci,27532,28342532,-30541598,32681384,-65348376,cQ],p [r,A,b,e,d,q,z,g,N,w,c,h,ct,x,dN] [6,63211742,cf,bx,bh,bB,bF,26212233,19666228,32680684,104459310,100356018,2100,65400344,bi],p [r,y,A,b,j,e,d,q,z,g,N,w,c,ct,bM] [6,30292167,71921621,d3,bi,bx,bh,bB,8474780,8639972,37085986,cQ,52200036,d7,4278688],p [r,l,o,A,b,j,e,f,g,B,c,b2,bt,U,bg] [10,cp,21694260,105445066,259938102,65359268,50021397860,cm,415282,44035028,cH,-61492158,cH,3500,bd],p [r,l,o,A,b,e,q,g,c,bc,b2,bt,U,I,J] [6,bF,13016556,50195186,cf,cz,bB,cy,39097942,65359268,-128398270,32678584,2100,bi,cC],p [r,o,A,b,j,e,f,q,g,c,bc,b2,U,bK,bL] [6,13016556,58905065,d3,bi,cz,2160932,cq,dh,cq,bd,-67429117,2100,du,-12753468],p [r,o,A,b,j,e,f,q,z,g,c,bc,b2,U,x] [6,13016556,58905065,d3,bi,cz,2160932,cq,bF,82596,cq,bd,-67429117,2100,du],p [r,o,A,b,j,e,f,z,g,c,bc,b2,bt,U,bM] [6,13016556,58905065,d3,bi,cz,bB,8474780,8639972,cq,bd,-67429117,cq,2100,4278688]]
@[reducible] def c13:List FQ.C:=[p [b0,l,o,i,dW,b,j,D,d,cW,f,g,B,dm] [2,3581460,3629906,7186016,18175314,28886080,3519434,20044583338,dy,36348228,2357838,5439585,530,5439055],p [b0,l,i,b,D,d,cW,em,f,g,B,N,eD,dp] [1,1790730,14385146,16202757,10031145490,dJ,14420844,12607091,1178919,265,265,10792138,14366808,3584018],p [b0,l,i,dS,b,j,D,d,em,f,g,B,bJ,h] [1,1790730,2378742,1214266,13842353,2360404,10005932508,dJ,1814953,1178919,265,265,1204918,15771366],p [b0,l,i,b,j,e,f,g,B,N,bJ,b2,U,dX] [2,3581460,15672986,22827642,9577872,dy,2357838,530,530,2428532,5439055,9685944,1196242,6058438],p [b0,l,o,i,b,j,D,d,cW,f,g,B,dY,dZ] [1,1790730,1814953,3593008,14443040,1759717,10022291669,dJ,18174114,1178919,1824566,265,9087657,1824301],p [b0,l,i,b,j,D,d,f,dR,g,B,V,c,h,bg] [5,8953650,27052697,44965121,17899134,dG,25011789190,5907487,12892,69021,18176639,9074765,-9087657,18169314,cU],p [b0,l,bG,i,b,di,f,q,g,w,c,h,I,J,be] [6,10744380,16084181,16278897,97216542,1196242,598121,6475393,7814,26973899,86200848,150081650,21504108,64504510,30014147028],p [b0,l,i,b,e,d,f,g,w,c,bc,h,I,J,b3] [6,10744380,32363078,97216542,d8,cw,7073514,7814,21571384,75395818,123364,150784436,21504108,64504510,10681666],p [b0,l,i,b,e,d,f,q,g,w,c,h,I,J,cE] [18,32233140,81005053,291649626,90037057995,5383089,5383089,15837453,23442,80921697,258602544,469917857,64512324,193513530,16084181],p [b0,l,b,e,d,q,g,N,w,c,h,I,J,ct,fF] [6,10744380,97216542,d8,cw,7073514,7814,86193426,61131340,138334191,65084466,21504108,64504510,52133343,16181539],p [b0,l,bG,i,b,e,d,q,w,c,h,I,J,fL,cF] [6,10744380,16682302,14484534,97216542,d8,cw,7073514,27572020,89789574,151277892,21504108,69289478,3588726,4777154],p [b0,l,bG,i,b,e,d,q,c,cu,h,I,J,fO,eo] [10,17907300,2245038,30122100,162027570,dG,2990605,11789190,-4389304,26375778,252129820,27750933,96721854,16178494,13469055],p [b0,l,bG,i,b,e,d,q,w,c,h,I,J,fR,fS] [10,17907300,27762162,30122100,162027570,dG,2990605,11789190,43959630,143652452,252129820,35832366,107497098,1983318,15628],p [b0,l,bG,i,b,e,d,q,c,cu,h,I,J,dL,fT] [10,17907300,66959014,30122100,162027570,dG,2990605,11789190,11789190,26375778,252129820,35840180,96721854,10798686,32356988],p [b0,i,b,j,D,d,f,g,w,V,c,bc,h,bK,bL] [3,14424724,36029014,8924851,d8,cL,db,3584158,3617656,1827203,9025765,1818497,25356742,-1792079,-5372190],p [b0,i,b,j,D,d,f,z,g,w,V,c,bc,h,x] [3,14424724,36029014,8924851,d8,cL,db,5372190,4047,3617656,1827203,9025765,1818497,25356742,-1792079],p [b0,i,b,j,D,d,f,dR,z,g,w,V,c,h,bM] [6,27030951,73876525,19668199,60024705330,30014147028,10710508,3636994,7160222,7176410,cU,1835909,21688524,65261460,3584158],p [b0,l,i,b,j,e,f,g,B,N,c,b2,bt,U,fU] [2,3581460,32541838,25237478,7168036,dy,2357838,3649132,3649132,14477712,-1824301,7276108,7229508,1196242,cU],p [b0,l,o,i,b,j,e,f,B,c,b2,bt,U,bg,g0] [2,3581460,3721934,10857890,21634360,10771154,dy,2357838,7252250,-3625860,7341348,-3579846,1196242,3626125,46014],p [b0,l,o,i,b,e,q,g,c,bc,b2,bt,U,I,J] [3,5372190,5444859,21626398,48608271,cL,db,3907,16126525,26973899,-32256650,12589768,cw,10752054,32252255],p [b0,o,i,b,j,e,f,q,g,c,bc,b2,U,bK,bL] [3,5444859,18042380,37856217,10752054,cL,1746304,1790453,3584158,1790453,cU,-3584506,cw,-1792079,-5372190],p [b0,o,i,b,j,e,f,z,g,c,b2,bt,U,x,dt] [5,9074765,27052697,54039886,26973899,25011789190,5894595,8953650,9060554,-9087657,18169314,-9087657,2990605,-27130289,cU],p [b0,o,i,b,e,q,z,g,c,bc,b2,bt,U,x,ba] [3,5444859,21626398,48608271,cL,db,5372190,4047,16126525,26973899,-32256650,12589768,cw,26880065,10752054],p [b0,o,i,b,j,e,f,z,g,c,bc,b2,bt,U,bM] [3,5444859,18042380,37856217,10752054,cL,db,3580111,3588205,1790453,cU,-3584506,1790453,cw,1792079],p [t,l,o,i,dW,b,j,D,d,f,g,B,h,dm] [2,M,cb,15368382,cn,222411154,27260506,cg,bH,bl,41815263,100,125380580,41815163],p [t,l,i,dl,b,dn,D,d,f,g,B,g1,h,dp] [2,M,209627338,105359186,ch,cb,cg,bH,bl,100,100,b4,d6,bm],p [t,l,o,i,b,j,e,f,g,B,bJ,b2,eC,U] [6,bD,266699310,185843090,527495518,b4,cA,W,300,300,55576517,-182810036,cn,27216294],p [t,l,o,y,j,D,d,f,g,B,bJ,er,g2,b1] [2,M,cb,377976060,153099666,cg,bH,bl,100,100,41815163,125839160,111940376,96571994],p [t,l,o,y,b,j,dn,D,d,f,g,B,bJ,cV] [6,bD,126961366,182810036,bk,b4,cn,dK,cA,W,300,300,55576517,185843090],p [t,l,o,i,b,j,D,d,f,g,B,bJ,er,g3] [2,M,cb,92416036,191066009,58605651,cg,bH,bl,100,100,41815163,31345145,77047654],p [t,l,o,b5,b,j,D,d,cW,f,g,B,dY,dZ] [2,M,cb,15368382,237779536,27260506,20188973690,bH,125380580,bl,28053909,100,cn,28053809],p [t,l,o,y,b,j,D,d,f,g,B,V,c,bg,g4] [6,bD,96224602,554496216,155809338,35676372,dK,cA,W,43953592,340949716,278764635,-278764635,148498062,108289927]]
@[reducible] def c14:List FQ.C:=[p [t,l,i,y,b,j,D,d,f,q,B,c,bg,g5,g6] [7,96421584,242205991,162500270,628105964,245744846,70222575885,35127164114,25498478,38083579,15921068,126451998,7960534,134412357,88368419],p [t,o,i,y,b,j,D,d,q,z,B,c,bg,g7,cF] [12,994537528,444351388,220289656,1091323640,406706320,120381558660,60217995624,108997812,165294144,408438028,-121571642,190105157,230569454,137066430],p [t,l,o,i,y,b,j,D,d,q,B,c,bg,ck,g8] [6,bD,36129856,222175694,110144828,545661820,203353160,dK,cA,W,121571942,-60785821,37410215,46751512,115284727],p [t,l,o,y,b,j,D,d,f,B,V,c,bg,g9,ga] [4,55098048,36972744,369664144,103872892,23784248,40127186220,20072665208,cR,155106526,185843090,-77553163,77553263,65399037,42890890],p [t,l,o,i,y,b,j,D,d,f,B,V,c,bg,dL] [10,dA,304760906,dE,491000652,692841938,276040474,100317965550,50181663020,90831510,279476388,cn,d1,dB,1062702],p [t,l,o,i,b,di,f,q,g,w,c,h,I,J,be] [6,bD,58810101,5214387,b9,cc,bU,49962857,269199,207889209,664558386,694195714,cM,dc,cA],p [t,l,i,b,e,d,f,g,w,c,h,I,J,b3,b6] [6,bD,6898412,b9,b8,b7,W,269199,166998450,582776868,642773686,cM,dc,21287392,60494126],p [t,l,o,i,cD,e,d,f,g,B,c,h,I,b1,gf] [2,M,cb,459298998,194258956,cl,bU,bl,554460957,388518012,-194258956,d6,bm,ch,dF],p [t,l,o,i,e,d,f,w,c,h,I,J,bb,b1,ck] [6,bD,72440354,bk,b8,b7,W,b4,664558386,bj,cM,dc,27260506,b9,269199],p [t,l,i,b,e,d,f,g,c,h,I,J,dO,cj,et] [2,M,309013410,ch,cl,bU,bl,89733,271212498,284115640,bm,165853212,49693036,188285842,320905534],p [t,l,i,b,e,d,q,g,c,h,I,J,cE,dj,b6] [6,bD,173896862,b9,b8,b7,W,269199,248779968,475775236,cM,dc,188285842,221497356,dF],p [t,l,o,i,b,e,d,q,c,cu,h,I,J,dQ,cF] [4,55098048,114602472,12548356,499343320,cg,cc,cR,-13410126,81341264,468845208,85757265,298544604,49742730,41272809],p [t,l,o,b,e,d,q,w,c,cu,h,I,J,ck,eu] [2,M,17865238,ch,cl,bU,11892124,64082016,204138172,3476258,d6,bm,165853212,89733,6274178],p [t,l,b,e,d,q,g,w,c,h,I,J,ct,cj,ef] [6,bD,b9,b8,b7,W,13308479,209627338,689616789,bj,173766513,507991060,9411267,16366433,15647136],p [t,l,o,b,e,d,q,c,cu,h,I,J,ev,dQ,cF] [4,55098048,95779938,499343320,cg,cc,cR,-13410126,81341264,462571030,85757265,298544604,6274178,49742730,41272809],p [t,l,o,b,e,d,q,w,c,h,I,J,ev,cj,ck] [6,bD,26040251,b9,b8,b7,W,203353160,664558386,693856545,cM,dc,9411267,cc,269199],p [t,o,i,b,j,D,d,f,g,w,V,c,h,bK,bL] [4,103343450,58790573,360660881,82574821,40127186220,20072665208,cR,36802608,cB,28053809,111153034,26330688,-18401304,-55098048],p [t,o,i,y,b,j,D,d,f,z,g,V,c,x,dt] [10,304760906,dE,491000652,692841938,276040474,100317965550,50181663020,90831510,dA,139471503,cn,d1,-417221508,dB],p [t,o,b,j,di,f,z,g,w,V,c,h,x,bb,be] [6,105296700,461877560,44748470,cc,W,bD,158796,98998708,121194475,166729551,30423934,-27601956,58790573,cA],p [t,i,j,e,d,f,z,g,V,c,h,x,b3,b1,dV] [2,256128008,18086270,cl,bU,bl,M,52932,37228045,cr,13165344,dw,cB,157129300,98074006],p [t,i,cD,e,d,f,z,g,c,h,x,ba,b6,b1,dk] [2,182113386,55666150,cl,bU,bl,M,52932,82926656,95829798,138304188,bm,138592806,ch,188285842],p [t,o,b,e,d,f,z,g,V,c,h,x,ba,b3,cV] [4,232320552,584601096,cg,cc,cR,55098048,105864,83499225,54521012,134848308,53943776,27129405,138020237,252256226],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gy,cF] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gB,eo] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gE,ek] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gH,gI] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gL,gM] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gP,gQ] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gT,gU] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,gY,gZ] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,e4,e5] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,h4,h5] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC]]
@[reducible] def c15:List FQ.C:=[p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,h9,ha] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,e6,e7] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,w,c,h,x,bf,bb,b1,hf,hg] [6,bE,bk,b8,b7,W,b4,bA,bj,bv,M,bw,b9,bz,bC],p [t,o,i,e,d,f,z,w,V,c,h,x,bb,b1,hh] [6,72440354,381452718,b8,b7,W,bD,110890832,cM,166729551,39496032,-27601956,82574821,417129090,158796],p [t,o,i,b,j,di,q,z,g,w,c,h,x,cj,be] [18,503780144,527080143,1749216105,497828835,27216294,163496718,247941216,476388,121302743,500188653,91271802,-82805868,175015043,90326993436],p [t,bG,i,b,D,d,f,z,g,c,h,x,ba,cj,et] [2,49693036,209627338,ch,cg,bH,bl,M,52932,b4,d6,138304188,bm,138592806,b4],p [t,bG,i,y,b,j,e,d,q,z,g,c,x,dj,b6] [2,3904792,6194146,33236937,dD,bm,cl,bU,bl,M,52932,cr,dw,55394347,cB],p [t,o,i,y,b,j,e,d,z,g,c,x,dj,dM,eu] [10,444498850,dE,491000652,832579882,dF,50158982775,22680245,dA,264660,d1,-417221508,cn,dB,90831510],p [t,o,i,b,e,d,q,z,g,w,c,h,x,dj,dN] [2,19603367,1738129,ch,cl,bU,bl,M,55367247,69296403,b4,d6,138304188,bU,bm],p [t,o,i,b,j,D,d,f,z,g,w,V,c,h,bM] [4,103343450,58790573,360660881,82574821,40127186220,20072665208,cR,36696744,36908472,cB,28053809,111153034,26330688,18401304],p [t,l,o,i,b,j,e,f,g,B,c,b2,bt,U,bg] [10,dA,444498850,dE,832579882,dF,50181663020,90831510,1062702,279476388,d1,-491000652,d1,45360490,dB],p [t,l,o,i,b,e,q,g,c,bc,b2,bt,U,I,J] [2,M,cb,71034532,ch,bH,bl,89733,82926656,138592806,-319948620,64760354,cc,bm,165853212],p [t,o,i,b,j,e,f,q,g,c,bc,b2,U,bK,bL] [2,cb,52596427,dD,bm,bH,8992066,cr,18401304,cr,cB,e1,cc,dw,-27549024],p [t,o,i,b,j,e,f,q,z,g,c,bc,b2,U,x] [2,cb,52596427,dD,bm,bH,8992066,cr,M,52932,cr,cB,e1,cc,dw],p [t,o,i,b,j,e,f,z,g,c,bc,b2,bt,U,bM] [2,cb,52596427,dD,bm,bH,bl,18348372,18454236,cr,cB,e1,cr,cc,9200652]]
end _F903_1
private theorem _k14:FQ.allOk 1 _F903_1.c0=true:=by decide +kernel
private theorem _k15:FQ.allOk 2 _F903_1.c1=true:=by decide +kernel
private theorem _k16:FQ.allOk 3 _F903_1.c2=true:=by decide +kernel
private theorem _k17:FQ.allOk 4 _F903_1.c3=true:=by decide +kernel
private theorem _k18:FQ.allOk 6 _F903_1.c4=true:=by decide +kernel
private theorem _k19:FQ.allOk 7 _F903_1.c5=true:=by decide +kernel
private theorem _k20:FQ.allOk 8 _F903_1.c6=true:=by decide +kernel
private theorem _k21:FQ.allOk 9 _F903_1.c7=true:=by decide +kernel
private theorem _k22:FQ.allOk 10 _F903_1.c8=true:=by decide +kernel
private theorem _k23:FQ.allOk 12 _F903_1.c9=true:=by decide +kernel
private theorem _k24:FQ.allOk 13 _F903_1.c10=true:=by decide +kernel
private theorem _k25:FQ.allOk 14 _F903_1.c11=true:=by decide +kernel
private theorem _k26:FQ.allOk 14 _F903_1.c12=true:=by decide +kernel
private theorem _k27:FQ.allOk 14 _F903_1.c13=true:=by decide +kernel
private theorem _k28:FQ.allOk 14 _F903_1.c14=true:=by decide +kernel
private theorem _k29:FQ.allOk 14 _F903_1.c15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE256range0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨35057084,2527347,-30538998,8709879,6560220,-2169476,-8699656,1069893,2125578,50,0,5000000000,7012,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q0|q0|q0
  ·rcases h.zeros60 with ⟨q2,q5⟩|⟨q2,q5⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩
   ·exact FQ.g12 _k23 0 x8 x6 x7 h.q.hr u7 u9 yn ez ezr q0 q2
   ·rcases step53 k (-1) with q1|q1
    ·exact FQ.g12 _k23 1 x8 x6 x7 h.q.hr u9 m9 ut yn ez q0 q1
    ·rcases h.vCases with q3|⟨q3,j2,o3,o4,o8,o6⟩
     ·rcases step53 e (0) with q4|q4
      ·rcases step53 b (0) with q8|q8
       ·exact FQ.g12 _k23 2 x8 h.q.he.1 h.q.hi u9 m9 ut yn erz q1 q3 q8
       ·exact FQ.g12 _k23 3 x8 u7 m9 ut yn ay q0 q5 q1 q3 q4 q8
      ·exact FQ.g12 _k23 4 x8 x6 u7 m9 ut yn ay ez erz q0 q5 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      exact FQ.g12 _k23 5 x8 h.q.hi u7 m9 yn q0 q5 q3 j2 o6 ve vr
   ·exact FQ.g12 _k23 6 x8 x7 u7 u9 m9 ut yn ay ez q0 q5 q9
   ·exact FQ.g12 _k23 6 x8 x7 u7 u9 m9 ut yn ay ez q0 q5 q9
   ·exact FQ.g12 _k23 6 x8 x7 u7 u9 m9 ut yn ay ez q0 q5 q9
   ·exact FQ.g12 _k23 6 x8 x7 u7 u9 m9 ut yn ay ez q0 q5 q9
   ·exact FQ.g12 _k23 6 x8 x7 u7 u9 m9 ut yn ay ez q0 q5 q9
  ·exact FQ.g13 _k24 0 x8 h.q.he.1 x6 x7 u7 un ut yn ay hmin erz az q0
  ·exact FQ.g13 _k24 1 x8 x6 x7 u7 u9 un ut yn hmin ez kwz q0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x7:=h.q.hv.2;have x8:=h.q.hc;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with q0|q0
  ·rcases step53 w (1) with q2|q2
   ·rcases h.vCases with q1|⟨q1,q7,j7,y6,o5,o0⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with q3|q3
     ·exact FQ.g14 _k25 0 x8 x5 x7 h.q.hK u7 u9 un ut yn hmin hg q1 q3
     ·rcases step53 e (0) with q4|q4
      ·exact FQ.g14 _k25 1 x8 u7 u9 un ut uk yn hmin hg ie q0 q1 q4
      ·rcases step53 b (0) with q8|q8
       ·exact FQ.g14 _k25 2 x8 h.q.hi u9 re un ut yn hmin hg q0 q1 q4 q8
       ·exact FQ.g14 _k25 3 x8 u7 re un ut yn hmin hg q2 q1 q3 q4 q8
    ·rcases step53 w (-1) with q3|q3
     ·rcases splitMultiple53 hb0 (by omega) (-1) with q4|q4
      ·exact FQ.g14 _k25 4 x8 x5 x7 u7 u9 m9 un uk yn hmin hg q1 q4
      ·exact FQ.g14 _k25 5 x8 x5 h.q.hi u7 m9 yn hmin hg q1 j7 o0 q3 q4
     ·rcases splitMultiple53 hwke (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f3 _k16 0 x5 y6 q3 q4
      ·exact FQ.g14 _k25 6 x8 x7 u7 u9 m9 yn hmin hg ie q0 q1 o0 q4
   ·rcases splitMultiple53 hwke (by decide) (0) with q1|q1
    ·exact _P fun z=>FQ.f6 _k18 0 x5 h.q.hv.1 x7 h.b0 u9 q2 q1
    ·exact FQ.g14 _k25 7 x8 h.q.hv.1 x7 u7 u9 un ut yn hmin hg ie q0 q1
  ·exact FQ.g14 _k25 8 x8 x5 x7 u7 u9 un ut uv yn hmin hg hw q0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x5:=h.q.he.2;have x6:=h.q.hv.1;have x7:=h.q.hv.2;have x8:=h.q.hc;have u2:=h.q.ha;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
  ·rcases h.mains60 high.toHigh53 with ⟨q2,q5⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6⟩|⟨q2,q5,q9,j6,o1⟩|⟨q2,q5,q9,j6,o1⟩
   ·rcases h.uCases with q1|⟨q1,q7,j7,y6,o5⟩
    ·rcases splitMultiple53 hb0 (by omega) (2) with q3|q3
     ·exact FQ.g14 _k25 9 x8 x6 x7 u7 u9 yn hmin hg ie la high.eq q2 q1 q3
     ·rcases h.bucket hg with q4|⟨q4,y8⟩|⟨q4,y8⟩|⟨q4,y8⟩
      ·exact FQ.g14 _k25 10 x8 x7 u7 yn ay hmin ie lm high.eq q0 q2 q1 q3 q4
      ·exact FQ.g14 _k25 11 x7 u7 u9 yn hmin ie lm la high.eq q0 q2 q1 q4 y8
      ·exact FQ.g14 _k25 12 x7 u7 u9 yn cm hmin ie lm la high.eq q0 q2 q1 q4
      ·exact FQ.g14 _k25 13 x7 u7 u9 yn cm hmin ie lm la high.eq q0 q2 q1 y8
    ·rcases splitMultiple53 hb0 (by omega) (2) with q3|q3
     ·exact FQ.g14 _k25 14 x8 x5 x6 x7 u7 u9 um ay hmin hg high.eq q2 j7 q3
     ·rcases h.bucket hg with q4|⟨q4,y8⟩|⟨q4,y8⟩|⟨q4,y8⟩
      ·exact FQ.g14 _k25 15 x8 x7 u7 um ay hmin ie lm high.eq q0 q2 j7 q3 q4
      ·exact FQ.g14 _k25 16 x5 x7 u7 u9 um ay hmin lm high.eq q0 q2 j7 q4 y8
      ·exact FQ.g14 _k25 17 x5 x7 u7 u9 um ay cm hmin lm high.eq q0 q2 j7 q4
      ·exact FQ.g14 _k25 18 x5 x7 u7 u9 um ay cm hmin lm high.eq q0 q2 j7 y8
   ·rcases splitMultiple53 hb0 (by omega) (2) with q1|q1
    ·exact FQ.g14 _k25 19 x8 x6 x7 u7 u9 m9 ut yn hmin hg ie la high.eq q1
    ·rcases h.bucket hg with q3|⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2⟩
     ·rcases splitMultiple53 hgap (by decide) (43) with q4|q4
      ·exact FQ.g14 _k25 20 x8 x5 u7 m9 ut yn hmin high.eq q0 q5 q9 q1 q3 q4
      ·rcases splitMultiple53 hkpe (by decide) (54) with q8|q8
       ·exact _P fun z=>FQ.f7 _k19 0 x5 u2 high.eq q5 q1 q3 q4 q8
       ·rcases splitMultiple53 h.hd (by decide) (16) with j1|j1
        ·exact _P fun z=>FQ.f6 _k18 1 x5 u2 high.eq q5 q3 q4 j1
        ·exact FQ.g14 _k25 21 x8 x5 x7 u7 m9 ut yn high.eq high.w2 q0 q5 q1 q3 j1
     ·exact FQ.g14 _k25 22 x5 x7 u7 u9 m9 ut ay hmin la high.eq q0 q5 q3 j2
     ·rcases splitMultiple53 hb0 (by omega) (7) with q4|q4
      ·exact FQ.g14 _k25 23 x6 x7 u7 u9 m9 ut yn cm hmin ie la high.eq q3 q4
      ·rcases splitMultiple53 hgap (by decide) (128) with q8|q8
       ·exact FQ.g14 _k25 24 u7 u9 m9 ut ay cm hmin high.eq q0 q5 q9 q3 q4 q8
       ·rcases splitMultiple53 hgre (by decide) (1) with j1|j1
        ·rcases splitMultiple53 h.hd (by decide) (16) with j3|j3
         ·exact _P fun z=>FQ.f6 _k18 2 high.eq q3 q8 j1 j3
         ·rcases splitMultiple53 hgap (by decide) (136) with j4|j4
          ·exact FQ.g14 _k25 25 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 j3 j4
          ·rcases splitMultiple53 h.hd (by decide) (17) with y1|y1
           ·exact _P fun z=>FQ.f6 _k18 3 high.eq q3 j1 j4 y1
           ·rcases splitMultiple53 hgap (by decide) (144) with y2|y2
            ·exact FQ.g14 _k25 26 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 y1 y2
            ·rcases splitMultiple53 h.hd (by decide) (18) with y9|y9
             ·exact _P fun z=>FQ.f6 _k18 4 high.eq q3 j1 y2 y9
             ·rcases splitMultiple53 hgap (by decide) (152) with t1|t1
              ·exact FQ.g14 _k25 27 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 y9 t1
              ·rcases splitMultiple53 h.hd (by decide) (19) with t2|t2
               ·exact _P fun z=>FQ.f6 _k18 5 high.eq q3 j1 t1 t2
               ·rcases splitMultiple53 hgap (by decide) (160) with t3|t3
                ·exact FQ.g14 _k25 28 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 t2 t3
                ·rcases splitMultiple53 h.hd (by decide) (20) with t4|t4
                 ·exact _P fun z=>FQ.f6 _k18 6 high.eq q3 j1 t3 t4
                 ·rcases splitMultiple53 hgap (by decide) (168) with t5|t5
                  ·exact FQ.g14 _k25 29 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 t4 t5
                  ·rcases splitMultiple53 h.hd (by decide) (21) with t6|t6
                   ·exact _P fun z=>FQ.f6 _k18 7 high.eq q3 j1 t5 t6
                   ·rcases splitMultiple53 hgap (by decide) (176) with t7|t7
                    ·exact FQ.g14 _k25 30 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 t6 t7
                    ·rcases splitMultiple53 h.hd (by decide) (22) with t8|t8
                     ·exact _P fun z=>FQ.f6 _k18 8 high.eq q3 j1 t7 t8
                     ·rcases splitMultiple53 hgap (by decide) (184) with t9|t9
                      ·exact FQ.g14 _k25 31 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 t8 t9
                      ·rcases splitMultiple53 h.hd (by decide) (23) with w0|w0
                       ·exact _P fun z=>FQ.f6 _k18 9 high.eq q3 j1 t9 w0
                       ·rcases splitMultiple53 hkpe (by decide) (192) with w1|w1
                        ·exact FQ.g14 _k26 0 x6 u2 u7 m9 ut yn cm ie la high.eq q5 q3 w0 w1
                        ·rcases splitMultiple53 h.hd (by decide) (24) with w3|w3
                         ·exact FQ.g14 _k26 1 x5 u7 m9 ut ay high.eq q0 q5 q9 q3 j2 q4 w1 w3
                         ·rcases splitMultiple53 hgap (by decide) (200) with w4|w4
                          ·exact FQ.g14 _k26 2 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 w3 w4
                          ·rcases splitMultiple53 h.hd (by decide) (25) with w6|w6
                           ·exact _P fun z=>FQ.f6 _k18 10 high.eq q3 j1 w4 w6
                           ·rcases splitMultiple53 hgap (by decide) (208) with w7|w7
                            ·exact FQ.g14 _k26 3 u7 u9 m9 ut ay cm high.eq q0 q5 q9 q3 q4 w6 w7
                            ·rcases splitMultiple53 h.hd (by decide) (26) with w8|w8
                             ·exact _P fun z=>FQ.f6 _k18 11 high.eq q3 j1 w7 w8
                             ·rcases splitMultiple53 hkpe (by decide) (216) with w9|w9
                              ·exact FQ.g14 _k26 4 x6 u2 u7 m9 ut yn cm ie la high.eq q5 q3 w8 w9
                              ·rcases splitMultiple53 h.hd (by decide) (27) with m0|m0
                               ·exact FQ.g14 _k26 5 x5 u7 m9 ut ay high.eq q0 q5 q9 q3 j2 q4 w9 m0
                               ·exact FQ.g14 _k26 6 x7 u7 m9 ut yn cm high.eq q0 q5 q9 q3 q4 j1 m0
        ·rcases splitMultiple53 hb0 (by omega) (8) with j3|j3
         ·exact FQ.g14 _k26 7 x5 x6 x7 u2 m9 ut yn cm la high.eq q3 q8 j1 j3
         ·exact FQ.g14 _k26 8 x7 u2 u7 m9 ut yn cm lm high.eq q0 q9 q3 q8 j3
     ·exact FQ.g14 _k26 9 x5 x7 u7 u9 m9 ut yn cm hmin la high.eq q0 q5 j2
   ·rcases splitMultiple53 hb0 (by omega) (2) with q1|q1
    ·exact FQ.g14 _k26 10 x8 x5 h.q.hi x6 u7 u9 m9 ut ay hmin hg high.eq q9 q1
    ·rcases h.bucket hg with q3|⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2⟩
     ·exact FQ.g14 _k26 11 x8 x5 u7 m9 ut yn ay hmin lm high.eq q0 q5 q1 q3
     ·exact FQ.g14 _k26 12 x5 u7 u9 m9 ut yn hmin lm la high.eq q0 q5 q3 j2
     ·rcases splitMultiple53 hb0 (by omega) (7) with q4|q4
      ·exact FQ.g14 _k26 13 x5 h.q.hi x6 u7 u9 m9 ut ay cm hmin high.eq q9 q3 q4
      ·rcases step53 b (0) with q8|q8
       ·exact FQ.g14 _k26 14 h.q.hi m9 ut yn ay cm hmin lm high.eq q0 q5 q3 q4 q8
       ·exact _P fun z=>FQ.f4 _k17 0 x5 u7 q0 q5 q8
     ·exact FQ.g14 _k26 15 x5 u7 u9 m9 ut yn cm hmin lm la high.eq q0 q5 j2
   ·rcases splitMultiple53 hb0 (by omega) (2) with q1|q1
    ·exact FQ.g14 _k26 16 x8 x6 x7 u9 m9 ut ay hmin hg ie hw high.eq q5 q1
    ·rcases h.bucket hg with q3|⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2⟩
     ·rcases splitMultiple53 htri (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f7 _k19 1 x6 x7 ie lm high.eq q5 q4
      ·rcases splitMultiple53 hkpe (by decide) (54) with q8|q8
       ·exact FQ.g14 _k26 17 x8 u7 m9 ut ay hmin ie lm high.eq q0 q1 q3 q4 q8
       ·rcases splitMultiple53 h.hd (by decide) (16) with j1|j1
        ·exact FQ.g14 _k26 18 x8 x7 u7 m9 ut ay ie high.eq high.w5 q0 q1 q3 q8 j1
        ·rcases splitMultiple53 hgap (by decide) (45) with j3|j3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j4|j4
          ·exact FQ.g14 _k26 19 x8 u7 m9 ut ay ie lm high.eq q0 q1 q3 j1 j3 j4
          ·exact FQ.g14 _k26 20 x8 x7 u7 m9 ut ya ie lm high.w5 q0 q1 q3 j1 j4
         ·rcases splitMultiple53 hkpe (by decide) (58) with j4|j4
          ·exact _P fun z=>FQ.f7 _k19 2 h.q.he.1 high.eq q1 q3 q4 j3 j4
          ·rcases splitMultiple53 h.hd (by decide) (17) with y1|y1
           ·exact _P fun z=>FQ.f6 _k18 12 x5 high.eq q3 q4 j3 y1
           ·rcases step53 k (239) with y2|y2
            ·exact _P fun z=>FQ.f9 _k21 0 x6 x7 ie lm high.eq q1 q3 y1 y2
            ·rcases splitMultiple53 h.hd (by decide) (18) with y9|y9
             ·exact FQ.g14 _k26 21 x8 x7 u7 m9 ut ay ie lm high.eq q0 q3 q4 y2 y9
             ·exact FQ.g14 _k26 22 x8 x7 u7 m9 ut ay ie lm high.eq q0 q1 q3 q4 y9
     ·exact FQ.g14 _k26 23 x6 x7 u7 u9 m9 ut ay hmin ie lm high.eq q5 q3 j2
     ·rcases splitMultiple53 hb0 (by omega) (8) with q4|q4
      ·exact FQ.g14 _k26 24 x6 x7 u7 u9 m9 ut ay cm hmin ie high.eq q5 q3 q4
      ·exact FQ.g14 _k26 25 x7 u7 m9 ut ay cm hmin ie lm high.eq q0 q5 q3 q4
     ·exact FQ.g14 _k26 26 x6 x7 u7 u9 m9 ut ay cm hmin ie lm high.eq q5 j2
   ·rcases splitMultiple53 hb0 (by omega) (2) with q1|q1
    ·exact FQ.g14 _k26 16 x8 x6 x7 u9 m9 ut ay hmin hg ie hw high.eq q5 q1
    ·rcases h.bucket hg with q3|⟨q3,j2⟩|⟨q3,j2⟩|⟨q3,j2⟩
     ·rcases splitMultiple53 htri (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f7 _k19 1 x6 x7 ie lm high.eq q5 q4
      ·rcases splitMultiple53 hkpe (by decide) (54) with q8|q8
       ·exact FQ.g14 _k26 17 x8 u7 m9 ut ay hmin ie lm high.eq q0 q1 q3 q4 q8
       ·rcases splitMultiple53 h.hd (by decide) (16) with j1|j1
        ·exact FQ.g14 _k26 18 x8 x7 u7 m9 ut ay ie high.eq high.w5 q0 q1 q3 q8 j1
        ·rcases splitMultiple53 hgap (by decide) (45) with j3|j3
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j4|j4
          ·exact FQ.g14 _k26 19 x8 u7 m9 ut ay ie lm high.eq q0 q1 q3 j1 j3 j4
          ·exact FQ.g14 _k26 20 x8 x7 u7 m9 ut ya ie lm high.w5 q0 q1 q3 j1 j4
         ·rcases splitMultiple53 hkpe (by decide) (58) with j4|j4
          ·exact _P fun z=>FQ.f7 _k19 2 h.q.he.1 high.eq q1 q3 q4 j3 j4
          ·rcases splitMultiple53 h.hd (by decide) (17) with y1|y1
           ·exact _P fun z=>FQ.f6 _k18 12 x5 high.eq q3 q4 j3 y1
           ·rcases step53 k (239) with y2|y2
            ·exact _P fun z=>FQ.f9 _k21 0 x6 x7 ie lm high.eq q1 q3 y1 y2
            ·rcases splitMultiple53 h.hd (by decide) (18) with y9|y9
             ·exact FQ.g14 _k26 21 x8 x7 u7 m9 ut ay ie lm high.eq q0 q3 q4 y2 y9
             ·exact FQ.g14 _k26 22 x8 x7 u7 m9 ut ay ie lm high.eq q0 q1 q3 q4 y9
     ·exact FQ.g14 _k26 23 x6 x7 u7 u9 m9 ut ay hmin ie lm high.eq q5 q3 j2
     ·rcases splitMultiple53 hb0 (by omega) (8) with q4|q4
      ·exact FQ.g14 _k26 24 x6 x7 u7 u9 m9 ut ay cm hmin ie high.eq q5 q3 q4
      ·exact FQ.g14 _k26 25 x7 u7 m9 ut ay cm hmin ie lm high.eq q0 q5 q3 q4
     ·exact FQ.g14 _k26 26 x6 x7 u7 u9 m9 ut ay cm hmin ie lm high.eq q5 j2
  ·rcases splitMultiple53 hb0 (by omega) (2) with q2|q2
   ·exact FQ.g14 _k26 27 x8 x5 x7 u7 u9 m9 yn hmin hg high.eq q0 j0 j8 q2
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·exact FQ.g14 _k26 28 x8 x5 x7 u7 m9 ay hmin high.eq high.w2 q0 j0 j8 q2 q1
    ·exact FQ.g14 _k26 29 x5 x7 u7 u9 m9 yn ay hmin high.eq high.w2 q0 j8 q1 q7
    ·exact FQ.g14 _k26 30 x5 x7 u7 u9 m9 yn ay cm hmin high.eq high.w2 q0 j8 q1
    ·exact FQ.g14 _k26 31 x5 x7 u7 u9 m9 yn cm hmin high.eq high.w2 q0 j0 j8 q7
theorem stE256high0x64 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨32402856,16200099,-25212982,7168036,5439055,-1815003,-7198772,1178919,1790730,50,0,5000000000,265,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact FQ.g12 _k23 7 h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.so un ut yn erz kz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with q0|q0
  ·rcases step53 w (-1) with q2|q2
   ·rcases splitMultiple53 hb0 (by omega) (-1) with q1|q1
    ·exact FQ.g14 _k27 0 h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut uv yn hmin hg q1
    ·exact FQ.g14 _k27 1 h.q.hc h.q.hi h.bi un ut uv ue yn hmin hg ie q2 q1
   ·rcases h.vCases with q1|⟨q1,q7,j7,y6,o5,o0⟩
    ·exact FQ.g14 _k27 2 h.q.hc h.q.hi h.q.hs h.bi h.so un ut ue yn hmin hg q0 q1
    ·rcases splitMultiple53 hwke (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f3 _k16 1 h.q.he.2 q2 y6 q3
     ·exact FQ.g14 _k27 3 h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hmin hg ie q0 q1 o0 q3
  ·exact FQ.g14 _k27 4 h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hmin hg hw q0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m9:=h.pay.pole.1;have x4:=h.q.he.1;have x5:=h.q.he.2;have x8:=h.q.hc;have u0:=h.q.hi;have u7:=h.bi;have u9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with q0|⟨q0,j0,j5,y5,o2,j8⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with q2|q2
   ·exact FQ.g14 _k27 5 x8 u0 u7 u9 un ut yn ya hmin hg la high.eq q0 q2
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·rcases h.mains60 high.toHigh53 with ⟨q3,j2⟩|⟨q3,j2,o3,o4⟩|⟨q3,j2,o3,o4⟩|⟨q3,j2,o3,o4,o8⟩|⟨q3,j2,o3,o4,o8⟩
     ·exact FQ.g14 _k27 6 x8 x4 u0 u7 av yn ay hmin lm high.eq q0 q2 q1 q3
     ·exact FQ.g14 _k27 7 x8 u0 u7 m9 ut yn hmin lm high.eq high.w2 q0 q2 q1 j2
     ·exact FQ.g14 _k27 8 x8 u0 u7 m9 ut yn ay hmin lm high.eq q0 q2 q1 j2
     ·rcases splitMultiple53 htri (by decide) (1) with q4|q4
      ·exact FQ.g14 _k27 9 x8 u7 m9 ut ay hmin ie lm high.eq q0 q2 q1 j2 q4
      ·rcases step53 w (342) with q8|q8
       ·exact _P fun z=>FQ.f6 _k18 13 x4 hmin hg high.eq j2 q4 q8
       ·rcases splitMultiple53 h.hd (by decide) (16) with j1|j1
        ·exact FQ.g14 _k27 10 x8 x4 u0 u7 m9 ut ay lm high.eq q0 q2 q1 q8 j1
        ·rcases splitMultiple53 hkpe (by decide) (57) with j3|j3
         ·exact _P fun z=>FQ.f7 _k19 3 x4 high.eq q2 q1 q4 j1 j3
         ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
          ·exact FQ.g14 _k27 11 x8 x4 u0 u7 m9 ut ay high.eq high.w5 q0 q2 q1 j3 j4
          ·rcases splitMultiple53 hrp (by decide) (-48) with y1|y1
           ·rcases splitMultiple53 hkpe (by decide) (61) with y2|y2
            ·exact _P fun z=>FQ.f7 _k19 4 x4 high.eq q2 q1 q4 y1 y2
            ·exact FQ.g14 _k27 12 x8 x4 u0 u7 m9 ut ay lm high.eq q0 q2 q1 q4 y2
           ·exact FQ.g14 _k27 13 x8 x4 u0 u7 m9 ut ay high.eq high.w5 q0 q2 q1 j4 y1
     ·rcases splitMultiple53 htri (by decide) (1) with q4|q4
      ·exact FQ.g14 _k27 9 x8 u7 m9 ut ay hmin ie lm high.eq q0 q2 q1 j2 q4
      ·rcases step53 w (342) with q8|q8
       ·exact _P fun z=>FQ.f6 _k18 13 x4 hmin hg high.eq j2 q4 q8
       ·rcases splitMultiple53 h.hd (by decide) (16) with j1|j1
        ·exact FQ.g14 _k27 10 x8 x4 u0 u7 m9 ut ay lm high.eq q0 q2 q1 q8 j1
        ·rcases splitMultiple53 hkpe (by decide) (57) with j3|j3
         ·exact _P fun z=>FQ.f7 _k19 3 x4 high.eq q2 q1 q4 j1 j3
         ·rcases splitMultiple53 h.hd (by decide) (17) with j4|j4
          ·exact FQ.g14 _k27 11 x8 x4 u0 u7 m9 ut ay high.eq high.w5 q0 q2 q1 j3 j4
          ·rcases splitMultiple53 hrp (by decide) (-48) with y1|y1
           ·rcases splitMultiple53 hkpe (by decide) (61) with y2|y2
            ·exact _P fun z=>FQ.f7 _k19 4 x4 high.eq q2 q1 q4 y1 y2
            ·exact FQ.g14 _k27 12 x8 x4 u0 u7 m9 ut ay lm high.eq q0 q2 q1 q4 y2
           ·exact FQ.g14 _k27 13 x8 x4 u0 u7 m9 ut ay high.eq high.w5 q0 q2 q1 j4 y1
    ·exact FQ.g14 _k27 14 u0 u7 u9 un ut yn hmin lm la high.eq high.w2 q0 q1 q7
    ·exact FQ.g14 _k27 15 u0 u7 u9 un ut yn cm hmin lm la high.eq high.w2 q0 q1
    ·exact FQ.g14 _k27 16 u0 u7 u9 un ut yn ya cm hmin lm la high.eq q0 q7
  ·rcases splitMultiple53 hb0 (by omega) (2) with q2|q2
   ·rcases splitMultiple53 hgap (by decide) (25) with q1|q1
    ·exact FQ.g14 _k27 17 x8 u0 u7 u9 m9 yn hmin hg ie high.eq q0 j0 j8 q1
    ·rcases splitMultiple53 hkpe (by decide) (40) with q3|q3
     ·exact _P fun z=>FQ.f7 _k19 5 x5 hg high.eq j0 y5 q2 q1 q3
     ·exact FQ.g14 _k27 18 x8 x5 u0 u7 u9 m9 yn hg high.eq q0 j0 j8 q2 q3
   ·rcases h.bucket hg with q1|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
    ·exact FQ.g14 _k27 19 x8 x5 u0 u7 m9 ay hmin high.eq high.w2 q0 j0 j8 q2 q1
    ·exact FQ.g14 _k27 20 x5 u0 u7 u9 m9 yn ay hmin high.eq high.w2 q0 j8 q1 q7
    ·rcases splitMultiple53 hb0 (by omega) (7) with q3|q3
     ·exact FQ.g14 _k27 21 x5 u0 u7 u9 m9 yn cm hmin high.eq q0 j0 j8 q1 q3
     ·exact FQ.g14 _k27 22 x5 u0 u7 m9 ay cm hmin high.eq high.w2 q0 j0 j8 q1 q3
    ·exact FQ.g14 _k27 23 x5 u0 u7 u9 m9 yn cm hmin high.eq high.w2 q0 j0 j8 q7
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryE256Bound64

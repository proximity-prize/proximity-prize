import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F117_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hB:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hC:=m 4 (a (s v3 v4) v7)
def hD:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def hE:=s (m 8 v3) (m 4 v7)
def hF:=a (a (a (a (a (a (a (m 40000003000 (s v0 v1)) (m 40000003000 v1)) (m (-30161760924) v2)) (m 6559831157 v3)) (m 33440169243 (s v4 v5))) (m (-40000000000) v6)) (m 5402911282 (s v7 v5))) (m 12454048067 v8)
def hG:=m 2 (k 64)
def hH:=m 4 (a (s v0 v1) v2)
def hI:=a (a hB (k 21)) (m 15 v16)
def hJ:=a (a hB (k 31)) (m 15 v16)
def hK:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hL:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hM:=m 5 (a (a hE v17) v6)
def hN:=m 3 (k 64)
def hO:=m 4 v11
def hP:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def hQ:=m (-4) (k 64)
def hR:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def hS:=m 4 (a (s v4 v7) v5)
def hT:=s (s (s (a hM (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def hU:=s (s hE (k 34)) (m 31 v0)
def hV:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def hW:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hX:=a (a hE v16) v6
def hY:=m 2 v11
def hZ:=n (k 64)
def i0:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def i1:=s hO (m 2 (a v4 v0))
def i2:=m (-6) (k 64)
def i3:=m (-2) (k 64)
def i4:=m (-3) (k 64)
def fB:=L (k 2) v0
def e0:=L v0 z0
def gz:=L hG v0
def h8:=E v0 (k 64)
def f4:=L (k 64) v0
def f6:=L (m 4 v0) v1
def hq:=L v1 (k 64)
def ht:=L v1 hG
def hv:=L v1 hN
def hw:=L (a (s v0 (m 2 v1)) z1) v2
def g9:=L v2 (s v0 (m 2 v1))
def cp:=L hH z0
def cD:=E hH hG
def cE:=L hN hH
def eK:=E hH (k 64)
def fH:=L hG hH
def e9:=L hH (k 64)
def eP:=L (m 5 (k 64)) hH
def eR:=L (m 7 (k 64)) hH
def eT:=L v0 z1
def gA:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gD:=L v1 z0
def gH:=L (a z0 z1) v2
def r:=L z0 v0
def gQ:=L (k 64) v1
def gT:=E v2 (s (a (m 2 v1) v0) v3)
def gZ:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def h3:=L (m 2 (a (k 20) z1)) (s v3 v4)
def h6:=L v3 (k 42)
def h7:=L (a (a v1 v2) v0) z1
def h9:=L z0 (a (a v3 v4) v2)
def ha:=L (m 4 (a (s v3 v5) v4)) hZ
def hb:=L (s v5 v1) (m 2 (k 7))
def B:=L z0 v1
def f3:=L (a v2 v1) z1
def dx:=L z0 v3
def hc:=L (k 64) v4
def hd:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def he:=L (s v5 v0) (m 2 (k 20))
def hf:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hg:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hh:=E v4 z1
def hi:=E v5 z1
def fZ:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def g0:=L (s (m 2 v5) (m 2 v2)) v6
def g1:=L v5 (a v7 v2)
def hj:=E hS hG
def g2:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hk:=L hN hS
def f5:=L (a v1 v0) z1
def f:=L z0 v2
def hl:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def hm:=E v3 (s v5 v4)
def hn:=L (s (m 4 v6) (m 2 (a v5 v1))) v7
def ho:=L v7 (s (m 4 v6) (k 64))
def hp:=L v3 (k 9)
def g3:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def g4:=L (k 64) v6
def g5:=L (a v7 z1) v5
def g6:=E v5 (s (a (m 2 v6) v2) v7)
def hr:=E hS (m 0 (k 64))
def hs:=E hS (m 1 (k 64))
def h:=T (a (a (a (a (a (a (a hF (m 1942154021 v9)) (m 9974631937 v10)) (m 6663835798 v11)) (m 1963134678 v12)) (m 1050814468 v13)) (m 301178641 v14)) (m 1110639298 v15)) z0
def b:=L z0 v8
def b8:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def l:=L z0 v11
def q:=L z0 v9
def o:=L z0 v10
def bu:=L z0 v5
def cb:=L (a v6 v5) (a v4 v0)
def bi:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bj:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def g7:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def bv:=L z0 v13
def cu:=L z0 v14
def hu:=L z0 v15
def bb:=L (k 64) v11
def bY:=L i2 v15
def i:=L hZ v12
def cc:=L (n v0) v3
def c:=L (m 2 v5) v10
def bZ:=L hC hZ
def bB:=L (m 3 hC) v14
def t:=L hZ v13
def j:=L hQ v15
def A:=L v10 z0
def ej:=L (m 2 (a (k 7) z1)) (s v4 v6)
def g8:=L z0 v7
def bC:=L v2 z0
def hx:=L v4 (k 16)
def b9:=L z0 v6
def ek:=E hC hZ
def hy:=L v7 z0
def g:=L v6 z1
def bf:=L (a (a v6 v0) v2) z1
def hz:=L (a z0 z1) v7
def el:=E v2 z1
def hA:=L (k 4) (s (m 2 v3) v7)
def bJ:=L v5 z0
def fC:=E v6 z0
def e1:=L z0 (a (a v3 v7) v0)
def cz:=L v7 (n z1)
def ga:=L (m 2 v2) (a v3 v0)
def gb:=L v2 (a v3 v7)
def cA:=L (k 2) v10
def y:=L i3 v13
def bz:=L (a v2 v5) z1
def cB:=L v5 (a v3 v0)
def gc:=L hC i3
def gd:=L (a i2 (m 0 hC)) v15
def z:=L (a v0 v2) z1
def cd:=L v5 z1
def de:=L (s (m 2 v7) (m 2 v0)) v16
def w:=E hC (k 64)
def U:=L hQ v14
def fD:=L hX (s (a (k 34) (m 31 v0)) z1)
def df:=L z0 v16
def cC:=L (a v2 (m 3 v5)) v16
def cq:=L (m 2 v5) (a v4 v0)
def dg:=L (a (s (m 5 hX) (m 18 v10)) (m 10 v5)) v9
def e2:=L (s (a (a (s (m 5 hX) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dh:=L (s (a (s (m 5 hX) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bs:=L v16 (a (a (m 2 v4) v0) z1)
def fE:=L v3 (s v16 (m 2 v7))
def W:=L z0 v4
def gf:=L (s hD (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bH:=L v16 z1
def fF:=L z0 (a hI i0)
def bS:=L v7 (a v4 v0)
def eH:=L z0 (a hI hW)
def cF:=L (a v4 (m 2 v7)) (m 2 v16)
def gg:=L z0 (a hI hR)
def eI:=L z0 (a (m 6 hI) hK)
def eJ:=L z0 (a (m 12 hI) hL)
def di:=L (s hD (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def e3:=L z0 (a hJ i0)
def gh:=L z0 (a hJ hV)
def e4:=L z0 (a hJ hW)
def gi:=L z0 (a hI hV)
def e5:=L z0 (a hJ hR)
def bT:=L v6 v4
def e6:=L z0 (a (m 6 hJ) hK)
def e7:=L z0 (a (m 12 hJ) hL)
def gj:=L (s hD (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cG:=L (s hD (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cH:=L (s hD (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def gk:=L (a (a hU v16) v6) v9
def eL:=E hC hG
def fG:=L (m (-8) (k 64)) v14
def eM:=L hN hC
def fI:=L (m (-12) (k 64)) v14
def e8:=L (a (s v16 (m 2 v7)) z1) v3
def gl:=L z1 v5
def gm:=L (k 3) v16
def e:=T (a (a (a (a (a (a (a (a (a hF (m 23051784718 v6)) (m 1942154021 v9)) (m 9974631937 v10)) (m (-30375179154) v11)) (m 6663835798 v12)) (m 1963134678 v13)) (m 1050814468 v14)) (m 301178641 v15)) (m 1110639298 v16)) z0
def x:=L i3 v14
def bn:=L (a v0 v2) v6
def cI:=L (a (s (m 5 hU) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bA:=L (a (m (-12) (k 64)) (m 3 hC)) v15
def bo:=L (s hY v0) v4
def bI:=L (a i2 (m 0 hC)) v16
def bd:=E v11 (k 64)
def eN:=L hC (m 64 (n (k 49)))
def gn:=L v7 (n (k 646))
def eO:=L (m 64 (a (n (k 49)) z1)) hC
def bh:=L (s v11 (k 64)) v8
def go:=L z0 hC
def b5:=L i2 v16
def bE:=L (m (-12) (k 64)) v15
def ce:=L hG v11
def dj:=E v8 v11
def dk:=E v11 hN
def dl:=L hY (m 3 v8)
def ea:=L (m 4 (k 64)) v11
def dm:=L (m 4 (k 64)) v8
def fJ:=L hG hC
def eQ:=L (s (m 3 hC) (m 15 (k 64))) v15
def bq:=E v3 (s v4 v7)
def cf:=L hG v13
def cJ:=L (k 64) v14
def cg:=L (m 9 (k 64)) v15
def cr:=L hN v16
def eS:=L (m 2 (a (k 15) z1)) (s v4 v6)
def gp:=L v3 (k 10)
def ca:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dn:=L (m 2 v2) v4
def gq:=L (m 4 (k 64)) v13
def gr:=L hN v14
def fK:=L (m 15 (k 64)) v16
def gs:=L (s v16 v17) (a (m 2 v4) (m 2 v0))
def gu:=L z0 (s v16 v17)
def gv:=L v16 (a z1 (s v16 v17))
def gw:=L (s v16 v17) (m 2 z0)
def gx:=L (a (k 16) z1) v4
def bU:=L (a (a hU v17) v6) v9
def b7:=L (a v2 (m 3 v5)) v17
def gy:=L v9 (k 2509)
def ba:=L z0 v17
def fL:=E v11 hG
def eb:=L (a (k 2509) z1) v9
def gB:=L (a (n (k 646)) z1) v7
def fM:=E v17 z1
def cK:=L (a (s hM (m 18 v10)) (m 10 v5)) v9
def gC:=L (k 3) v17
def fN:=L hC z0
def cs:=L (a hY v17) (a v7 v4)
def ec:=L v11 v4
def ed:=L (a (k 64) v6) v4
def eU:=L v7 v4
def gE:=L (m 5 (k 64)) hC
def cL:=L (m 7 (k 64)) hC
def ee:=L hZ v14
def fO:=L (m (-5) (k 64)) v15
def dp:=L i1 v17
def gF:=L v17 (k 64)
def eV:=L i3 v16
def fP:=L hG v15
def gG:=L v17 hG
def eW:=L (m 0 (k 64)) v16
def fQ:=L v17 (s hO (k 64))
def fR:=L (s v4 v6) (m 2 (k 15))
def fS:=L (a (k 9) z1) v3
def gI:=L (a (k 10) z1) v3
def ct:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def gJ:=L (a v4 z1) v7
def be:=E v7 (s (a hY v17) v4)
def gK:=L (m (-9) (k 64)) v15
def gL:=E hC hN
def gM:=E hC (m 4 (k 64))
def ef:=L i4 v15
def gN:=E hC (m 5 (k 64))
def gO:=L (m 0 (k 64)) v15
def bt:=G (m 2 (s (m 3 v4) hY)) (a (m 3 (s v17 v0)) v6)
def cM:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ch:=E hC (m 6 (k 64))
def eg:=L (s (a (a (s hM (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def eh:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def dq:=L (s hT (m 20 hP)) (m 2 v9)
def gP:=L v9 (k 158)
def eX:=L (s (a (m 3 v6) v2) (m 2 v0)) hP
def fT:=L (a (k 42) z1) v4
def gR:=L (a (k 158) z1) v9
def gS:=L (a z0 z1) v0
def eY:=L (s hT (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def cN:=L hP z0
def cO:=L (s (s (a hM (m 35 v6)) (k 25)) (m 21 v0)) v9
def dr:=L (m (-8) (k 64)) v15
def fU:=L (m 5 v7) (a (a (s (a hO (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def ds:=L (m 8 (k 64)) hC
def eZ:=L hQ v16
def ci:=L (m 4 (s (s (a v17 hY) v7) v4)) v18
def gU:=L v18 (k 64)
def gV:=L v18 hG
def gW:=L v18 hN
def dt:=L i1 v18
def gX:=L v18 (s hO (k 64))
def du:=L (s v18 (k 64)) v13
def dv:=L (s v18 hG) v14
def gY:=L (s v17 (k 64)) v13
def ei:=L (s v17 hG) v14
def f0:=L (a hQ (m 2 v17)) v16
def dw:=L (a i4 (m 3 v18)) v15
def f1:=L hO v13
def fV:=L hO v17
def f2:=L (a hQ (m 2 v18)) v16
def h0:=L (a i4 (m 3 v17)) v15
def h1:=L hO v18
def fW:=L (a i4 (m 3 v19)) v15
def h2:=L (m 4 (s (s (a v17 hY) v7) v4)) v19
def fX:=L i1 v19
def fY:=L (a hQ (m 2 v19)) v16
def h4:=L v19 (s hO (k 64))
def h5:=L hO v19
def D:Int:=12609773616
def I:Int:=13327671576
def J:Int:=23557616136
def M:Int:=3614143692
def N:Int:=79966029576
def V:Int:=49816192268
def b0:Int:=1204714564
def b1:Int:=26655343192
def b2:Int:=4203257872
def b3:Int:=4442557192
def b4:Int:=7852538712
def b6:Int:=149448576804
def bc:Int:=23305848252
def bg:Int:=7768616084
def bk:Int:=4627679500
def bl:Int:=77686161050
def bm:Int:=119695583244
def bp:Int:=3884308042
def br:Int:=233058483150
def bw:Int:=113362899906
def bx:Int:=11652924126
def bD:Int:=37787633302
def bF:Int:=155372322100
def bG:Int:=98776608660
def bK:=-45402911577
def bL:Int:=11778808068
def bM:Int:=1807071846
def bN:Int:=1942154021
def bO:Int:=39983014788
def bP:Int:=6663835788
def bQ:Int:=203378583384
def bR:Int:=6304886808
def bV:Int:=2313839750
def bW:Int:=39898527748
def bX:Int:=74724288402
def cj:Int:=101689291692
def ck:Int:=188537625652
def cl:Int:=233058483780
def cm:Int:=38843080420
def cn:Int:=470744645800
def co:Int:=77686160840
def cv:Int:=29708810859
def cw:Int:=543803128820
def cx:Int:=5826462063
def cy:Int:=59847791622
def cP:=-136208734731
def cQ:=-17365653721
def cR:Int:=112076964976
def cS:Int:=120647043696
def cT:Int:=124297846524
def cU:Int:=127074465380
def cV:Int:=1305991438088
def cW:Int:=1409303306124
def cX:Int:=159932059152
def cY:Int:=1645292417400
def cZ:Int:=183670210020
def d0:Int:=222056720096
def d1:Int:=24908096134
def d2:Int:=25219547232
def d3:Int:=26655343152
def d4:Int:=282446787480
def d5:Int:=29826025551
def d6:Int:=298897153608
def d7:Int:=35305848435
def d8:Int:=47115232272
def d9:Int:=49388304330
def da:Int:=587273886640
def db:Int:=5895957749
def dc:Int:=684502151368
def dd:Int:=7228287384
def dy:=-272417469462
def dz:Int:=0xf392ce29fc
def dA:Int:=1156919875
def dB:Int:=13236095118
def dC:Int:=13327671596
def dD:Int:=149904842646
def dE:Int:=164903312952
def dF:Int:=19991507394
def dG:Int:=2101628936
def dH:Int:=2221278596
def dI:Int:=237686162020
def dJ:Int:=25299005844
def dK:Int:=29923895811
def dL:Int:=3152443404
def dM:Int:=3331917894
def dN:Int:=338802764788
def dO:Int:=372893539572
def dP:Int:=37362144201
def dQ:Int:=3926269356
def dR:Int:=4627648300
def dS:Int:=466116966300
def dT:Int:=5421215538
def dU:Int:=559762207032
def dV:Int:=5889404034
def dW:Int:=602357282
def dX:Int:=88268415312
def dY:Int:=903535923
def dZ:Int:=93293701032
def em:Int:=116529241260
def en:Int:=136208734731
def eo:Int:=160000000000
def ep:Int:=160000012000
def er:Int:=19679493471
def es:Int:=226725799812
def et:Int:=252737975991
def eu:Int:=349840001916
def ev:Int:=3652924067
def ew:Int:=480000003540
def ey:Int:=56681449953
def ez:Int:=58843080725
def eA:Int:=624219445
def eB:Int:=63537232690
def eC:Int:=649255363720
def eD:Int:=726435718556
def eE:Int:=82313840340
def eF:Int:=91835105010
def eG:Int:=94268812826
def f7:=-104193922326
def f8:=-149448576804
def f9:=-39358986942
def fa:Int:=100195712556
def fb:Int:=112832339188
def fc:Int:=114504911677
def fd:Int:=117506117932
def fe:Int:=121156920760
def ff:Int:=147398583660
def fg:Int:=1549187717116
def fh:Int:=160000000760
def fi:Int:=174020033937
def fj:Int:=1769165831937
def fk:Int:=1771244437212
def fl:Int:=185427726484
def fm:Int:=200391425112
def fo:Int:=204505183320
def fp:Int:=208006231684
def fq:Int:=235372322900
def fr:Int:=2415365553972
def fs:Int:=246941521020
def ft:Int:=3023310948840
def fu:Int:=326696355786
def fv:Int:=466116967560
def fw:Int:=722481263352
def fx:Int:=745787079144
def fy:Int:=9141940066616
def fz:Int:=9341834406520
def fA:Int:=941696723668
@[reducible] def c0:List FQ.C:=[p [fB,e0] [1,1],p [e0,fB] [1,1],p [gz,h8] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f4,f6,hq] [4,1,1],p [f4,f6,ht] [4,1,1],p [f4,f6,hv] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [hw,g9] [1,1],p [cp,cD] [1,-1],p [cp,cE] [1,1],p [eK,cp] [-1,1],p [eK,cD] [1,-1],p [eK,cE] [1,1],p [fH,e9] [1,1],p [fH,cp] [1,1],p [cD,cE] [1,1],p [cE,cp] [1,1],p [cE,e9] [1,1],p [cE,cD] [1,1],p [eP,cp] [1,1],p [eP,e9] [1,1],p [eP,cD] [1,1],p [eR,cp] [1,1],p [eR,e9] [1,1],p [eR,cD] [1,1],p [eT,gA,gD,gH] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [r,gQ,gT,gZ,h3,h6] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [r,h7,h9,ha,hb] [4,4,4,1,4],p [eT,B,f3,dx,hc,hd,he] [5,3,3,3,4,1,6],p [eT,B,hf,hg,hh,hi] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [r,B,f3,dx,fZ,g0,g1,hj,g2] [1,51,43,2,2,1,4,-1,1],p [r,B,f3,dx,fZ,g0,g1,hk,g2] [1,51,43,2,2,1,4,1,1],p [r,f5,f,hl,hm,hn,ho,hp] [16,8,2,2,-2,1,1,6],p [r,f5,f,dx,g3,g4,g5,g6,hr] [14,6,1,2,2,2,5,-1,1],p [r,f5,f,dx,g3,g4,g5,g6,hs] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c6:List FQ.C:=[p [h,b,r,B,b8,l,q,o,bu,cb,bi,bj,g7,d,bv,cu,hu] [1,12454048067,13923963187,200,200,6663835798,bN,9974631937,13923960987,24919119938,13923960787,1156919275,-6559830757,1963134678,1050814468,301178641,1110639298],p [h,b,r,B,b8,q,o,bu,cb,bi,bj,g7,d,bv,cu,bb,bY] [1,12454048067,13923963187,200,200,bN,9974631937,13923960987,24919119938,13923960787,1156919275,-6559830757,1963134678,1050814468,301178641,6663835798,1110639298],p [h,b,i,cc,l,q,c,bZ,bB,t,j,A,ej,g8,bC,hx] [4,V,b4,ep,b1,bg,bl,29826028151,b0,b2,b3,bD,eo,155372332500,cS,160000010400],p [h,b,i,b9,r,l,q,c,bB,ek,t,j,A,ej,bC,hy] [4,V,b4,1600,ep,b1,bg,bl,b0,-10173974849,b2,b3,bD,160000001600,cS,bk],p [h,b,i,g,f,B,b8,l,q,c,bf,bZ,bB,t,j,A,hz] [4,V,b4,80000009600,279352949904,80000000800,80000000800,b1,bg,bl,79999990400,d5,b0,b2,b3,bD,fq],p [h,b,i,r,l,q,o,bZ,bB,t,j,g8,el,hA,bJ,fC] [4,V,b4,ep,b1,bg,bW,d5,b0,b2,b3,fq,cS,80000000800,bF,eo],p [h,b,i,r,l,q,c,e1,bB,ek,t,j,A,ej,cz,bC] [4,V,b4,160000010400,b1,bg,bl,1600,b0,-10173974449,b2,b3,bD,eo,bk,cS],p [h,b,i,r,l,q,o,ga,bZ,bB,t,j,gb,el,bJ,fC] [4,V,b4,155372332500,b1,bg,bW,bk,d5,b0,b2,b3,bF,-43980637404,bF,eo],p [h,b,i,g,r,B,b8,l,q,bB,ek,t,j,cA,bC,bJ,ej] [12,b6,J,9255354200,466116997500,bk,bk,N,bc,M,-28208084797,D,I,bm,343430413088,dS,cn],p [h,b,i,y,g,r,q,c,bz,cB,bf,e1,bZ,bB,bb,bY] [4,V,b4,b2,110300543408,49699466992,bg,bW,70947587104,bk,49699456592,bF,d5,b0,b1,b3],p [h,b,i,y,g,r,l,q,c,bz,cB,bf,e1,bB,gc,gd] [4,V,b4,b2,110300543408,49699466992,b1,bg,bW,70947587104,bk,49699456592,bF,b0,d5,b3]]
@[reducible] def c7:List FQ.C:=[p [h,b,i,y,b9,f,z,l,q,cd,c,bj,de,w,U,j,fD] [4,V,b4,b2,699175451050,4627464128954,3185132592650,b1,bg,75575266604,bW,781489290000,bl,-161932153257,b0,b3,bl],p [h,b,i,y,b9,f,df,l,cC,cq,bj,de,w,U,j,dg,e2] [84,dz,dE,dX,6671547069312,0xe8c3656b7a4,383534091688,dU,97273019708,669795163668,9215842380492,334897577424,-1769165831937,dJ,dZ,dB,dD],p [h,b,i,y,b9,f,z,l,cC,bi,bj,de,w,U,j,dh,dg] [108,1345037191236,212018545224,113487962544,2942992070600,17809792658694,7040961494766,719694266184,598477927560,900570498900,5813341209180,450285243780,-1275276166279,32527293228,119949044184,49968280882,cy],p [h,b,i,y,f,z,l,bs,o,bu,bf,bi,w,U,j,dh,fE] [3,dP,dV,dL,177531964641,99463396573,dF,90867690570,dK,315,52024608950,58264620945,-54341413799,dY,dM,bN,120000000885],p [h,b,i,y,b9,f,W,l,c,bf,bj,w,U,j,A,gf,bH] [4,V,b4,b2,182562468334,362493885608,77686161260,b1,bl,85454766104,dI,bK,b0,b3,bD,bp,cm],p [h,b,i,y,b9,f,z,W,l,bs,c,bj,w,U,j,A,fF] [4,V,b4,b2,271901564120,401336966028,cT,420,b1,cm,bl,dI,bK,b0,b3,bD,bp],p [h,b,i,y,b9,f,W,l,bs,c,bf,bS,w,U,j,A,eH] [4,V,b4,b2,80827087784,3650802828,77686161260,b1,cm,bl,cT,eE,bK,b0,b3,bD,bp],p [h,b,i,y,b9,f,l,c,bf,bi,bS,w,U,j,A,cF,gg] [4,V,b4,b2,177934789254,42493884088,b1,58264620420,cT,19421540630,fe,bK,b0,b3,18366092672,58264620630,bp],p [h,b,i,y,b9,f,W,l,bs,c,bf,bS,w,U,j,A,eI] [12,b6,J,D,281324343772,10952408484,cl,N,co,br,dO,fs,cP,M,I,bw,bN],p [h,b,i,y,b9,f,W,l,bs,c,bf,bS,w,U,j,A,eJ] [24,d6,d8,d2,562648687544,21904816968,fv,cX,co,dS,fx,eC,dy,dd,d3,es,bN],p [h,b,i,y,b9,W,l,c,bi,bj,w,U,j,A,di,e3,bH] [20,249080961340,39262693560,21016289360,79408504875,1187847062690,133276715960,333299400600,55131404650,333883149060,-227014557885,6023572820,22212785960,133806761860,10681845763,8739694447,407852317360],p [h,b,i,y,b9,f,W,l,bs,c,bf,bj,w,U,j,A,fF] [4,V,b4,b2,396199410644,401336966028,420,b1,cm,bl,cT,dI,bK,b0,b3,bD,bp],p [h,b,i,y,b9,z,W,l,o,c,bi,w,U,j,gh,e4,bH] [8,99632384536,15705077424,8406515744,30564600452,6281851528,440180047288,53310686384,41930851328,37866204168,fd,-90805823154,2409429128,8885114384,4115692017,ev,160000001180],p [h,b,i,y,f,z,W,l,bs,o,c,bi,w,U,j,gi,eH] [8,99632384536,15705077424,8406515744,98870800276,166281852708,150744645380,53310686384,160000001180,11366250876,68430804620,86941517480,-90805823154,2409429128,8885114384,4115692017,ev],p [h,b,i,y,f,z,W,l,o,c,bi,bS,w,U,j,di,e5] [4,V,b4,b2,71170780098,85454766104,63347712835,b1,15393895543,24504632205,53181528845,eE,bK,b0,b3,bN,bN],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,di,e6,bH] [48,597794307216,94230464544,50439094464,2244805193058,319864118304,215055867298,286687368660,263726465678,110749590508,668507466922,-544834938924,14456574768,53310686304,24694152102,ev,886941525740],p [h,b,i,y,f,z,W,l,bs,bT,c,bS,w,U,j,A,eI] [12,b6,J,D,10952408484,dO,141489287980,N,co,91569195800,br,fs,cP,M,I,bw,bN],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,di,e7,bH] [112,1394853383504,219871083936,117691220416,5055232580452,746349609376,587031918592,961171118900,530126858352,87945921392,1645085651048,-1271281524156,33732007792,124391601376,64925536372,ev,2093883053840],p [h,b,i,y,f,z,W,l,bs,bT,c,bS,w,U,j,A,eJ] [24,d6,d8,d2,21904816968,fx,282978575960,cX,co,183138391600,dS,eC,dy,dd,d3,es,bN],p [h,b,i,y,b9,f,W,l,c,bf,bj,w,U,j,A,cF,gj] [4,V,b4,b2,104876307494,245964644348,19421540630,b1,bl,cT,fe,bK,b0,b3,bD,58264620630,bp],p [h,b,i,y,b9,f,W,l,c,bj,w,U,j,A,cG,e3,bH] [40,498161922680,78525387120,42032578720,956511090305,420385127180,2485956934680,266553431920,776861610500,0xfef57a5680,-454029115770,12047145640,44425571920,377876333020,10681845763,28161234657,1136160007610],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,cG,e4,bH] [16,199264769072,31410154848,16813031488,933474538451,106621372768,83861702656,29199396465,75732408336,12563703056,235012235864,-181611646308,4818858256,17770228768,4115692017,11421540151,443470762870],p [h,b,i,y,f,z,W,l,bs,c,bf,bS,w,U,j,A,eH] [4,V,b4,b2,3650802828,80827087784,77686161260,b1,cm,bl,43470758740,eE,bK,b0,b3,bD,bp],p [h,b,i,y,f,z,W,l,c,bj,bS,w,U,j,A,cG,e5] [44,547978114948,86377925832,46235836592,219653914988,1250747070504,854547773860,293208775112,854547771550,148012162570,0xf8b4c56432,-499432027347,13251860204,48868129112,415663966322,bx,31074464336],p [h,b,i,y,z,W,l,o,c,bf,bi,w,U,j,cG,e6,bH] [96,1195588614432,188460929088,100878188928,167449825740,5433397404966,639728236608,388954814426,568609851526,136363195616,1295858013674,-0xfdb562d058,28913149536,106621372608,24694152102,11421540151,2432393774200],p [h,b,i,y,f,z,W,l,bs,c,bj,bS,w,U,j,A,eI] [12,b6,J,D,194090800084,dO,cl,N,co,br,91569195800,155372325220,cP,M,I,bw,bN],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,cG,e7,bH] [208,2590441997936,408332013024,218569409344,0xafc248da5a4,1386077845984,0xfdd51c6800,208269051780,984521308368,163328139728,3055159066232,-2360951402004,62645157328,231012973984,64925536372,11421540151,5650904515800],p [h,b,i,y,b9,f,z,W,l,bs,c,bj,w,U,j,A,eJ] [24,d6,d8,d2,466116972120,1320415544408,fx,fv,cX,co,dS,eC,dy,dd,d3,es,bN],p [h,b,i,y,b9,r,W,l,bs,o,bu,bi,w,U,j,cz,e3] [4,V,b4,b2,133382004368,113388315496,138519560172,b1,cm,bW,42960882436,99166602268,bK,b0,b3,dI,bp],p [h,b,i,y,f,z,W,l,bs,o,c,bi,w,U,j,cz,e4] [4,V,b4,b2,8278479968,41984006184,116529242860,b1,cm,5683125438,34215402310,43470758740,bK,b0,b3,eE,bp],p [h,b,i,y,b9,z,W,df,l,o,c,bi,w,U,j,cz,e5] [4,V,b4,b2,92968461066,3140925764,23560781794,em,b1,20965425664,18933102084,58753058966,bK,b0,b3,dI,bp],p [h,b,i,y,b9,z,W,l,bs,o,c,bi,w,U,j,cz,e6] [12,b6,J,D,26425360468,125952018552,362005448532,N,co,4631656362,115063926882,117994556268,cP,M,I,fs,bN]]
@[reducible] def c8:List FQ.C:=[p [h,b,i,y,b9,z,W,l,bs,o,c,bi,w,U,j,cz,e7] [24,d6,d8,d2,130536881776,96531715424,801697057904,cX,co,86949473564,152441692924,313675273376,dy,dd,d3,eC,bN],p [h,b,i,y,b9,f,W,l,c,bj,w,U,j,A,cH,e3,bH] [60,747242884020,117788080680,63048868080,980788190530,310122317880,4156209232540,399830147880,1165292415750,1428923277700,-681043673655,18070718460,66638357880,566814499530,21363691526,36900929104,1864467697860],p [h,b,i,y,f,W,l,o,c,bf,bi,w,U,j,cH,e4,bH] [4,V,b4,b2,31748414970,245372736329,b1,36839633149,3058894599,3140925764,74627266451,bK,b0,b3,1371897339,2512410703,fe],p [h,b,i,y,f,z,W,l,bT,c,bS,w,U,j,A,cH,e5] [20,249080961340,39262693560,21016289360,18254014140,621489232620,297317023965,133276715960,91113782335,388430805250,605784603800,-227014557885,6023572820,22212785960,188938166510,cx,13595078147],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,cH,e6,bH] [24,d6,d8,d2,1472236417974,cX,100668446954,19872923820,138722719534,69093768644,327394246766,dy,dd,d3,8231384034,2512410703,676693310500],p [h,b,i,y,W,l,o,bT,c,bf,bi,w,U,j,cH,e7,bH] [160,1992647690720,314101548480,168130314880,9865157667220,0xf83f4a5dc0,838617026560,584720085340,757324083360,125637030560,2350122358640,-1816116463080,48188582560,177702287680,64925536372,7537232109,4846276830400],p [h,b,i,y,b9,f,z,q,cd,c,bj,de,w,U,bb,bY,fD] [4,V,b4,b2,699175451050,4627464128954,3185132592650,bg,75575266604,bW,781489290000,bl,-161932153257,b0,b1,b3,bl],p [h,b,i,y,b9,f,z,W,gk,cC,bi,bj,w,U,bb,bY,dg] [36,448345730412,70672848408,37829320848,922796148478,5437295221306,1947240917866,424635268190,49968280882,149714600252,374857229702,1838224318524,-358467680917,10842431076,239898088728,39983014728,19949263874],p [h,b,i,y,b9,f,z,o,bT,c,cC,bj,w,U,bb,bY,dh] [12,b6,J,D,38843085220,1437069380604,fw,61430961984,1260,58264621260,em,ew,-97365654311,M,N,I,bg],p [h,b,i,y,b9,f,z,W,df,l,c,bj,eL,fG,A,bY,dh] [12,b6,J,D,38843083960,1320540139344,fw,1260,em,N,br,ew,-97365654311,M,bw,I,bg],p [h,b,i,y,b9,f,df,l,cq,bj,de,eL,fG,cA,dg,e2,bY] [96,1195588614432,188460929088,100878188928,7457871474000,17835746039136,fv,639728236608,932233935120,0x96d7024c7f0,466116962520,-2021903807928,28913149536,48636509854,11652929431,174793856585,106621372608],p [h,b,i,y,b9,f,z,l,o,bT,c,cC,bj,eM,fI,dh,bY] [12,b6,J,D,38843085220,1437069380604,fw,N,61430961984,1260,58264621260,em,ew,97365654311,M,bg,I],p [h,b,i,g,r,B,b8,l,q,c,bZ,bB,t,j,A,bC,e8,cF] [12,b6,J,480000000000,466116997500,bk,bk,N,bc,br,207164238103,M,D,I,bw,343430413088,941489291600,cn],p [h,b,i,g,B,b8,l,c,bf,bZ,bB,t,j,A,bC,e8,cF,di] [6,bX,bL,140950161159,21735379960,21735379960,bO,116529241575,69917528526,108437504104,bM,bR,bP,ey,24111517178,684381588110,254793863110,cx],p [h,b,i,g,f,B,b8,l,c,bf,bZ,bB,t,j,A,e8,cF,cG] [4,V,b4,55123693686,74559509528,27437946780,27437946780,b1,bl,85454766104,94950132981,b0,b2,b3,bD,520992859440,105124108040,bp],p [h,b,i,g,f,B,b8,l,c,bf,bZ,bB,t,j,A,e8,cF,cH] [6,bX,bL,24420919899,247790045762,60578460380,60578460380,bO,116529241575,186446769786,147280584524,bM,bR,bP,ey,762067748950,177107702270,cx],p [h,b,i,g,r,l,cB,e1,bZ,bB,t,j,cA,bC,gl,gm,e2] [4,V,b4,121156919580,62148939072,b1,470744644540,420,d5,b0,b2,b3,8824063412,cS,393058483280,cm,bg],p [e,b,t,x,g,f,cc,d,bn,cI,bA,bo,bI,bJ,A,bd,eN] [6,bX,bL,bR,703757022602,421097165366,240000001770,bO,602067730910,bp,bM,630,bP,279670179654,33375601386,182251073664,db],p [e,b,t,x,g,f,z,d,bb,cI,bA,bo,bI,bJ,A,gn,eO] [12,b6,J,D,bQ,842194330732,1204135461820,N,595497859752,bg,M,480000004800,I,559340359308,66751202772,ew,108208085387],p [e,t,x,g,B,b8,d,q,bu,c,bz,bh,bb,bn,bA,bo,go,b5] [12,J,D,fp,bk,bk,N,bc,cR,bm,dN,b6,eD,dR,M,cn,28208084797,I],p [e,t,g,r,z,B,b8,d,q,c,bz,bh,bb,w,bE,cu,b5,bo] [12,J,bQ,cR,116704613276,bk,bk,N,bc,bm,es,b6,eD,cQ,M,D,I,cn],p [e,t,x,g,z,B,b8,d,q,bu,c,bz,w,bE,ce,bo,dj,b5] [12,J,D,bQ,dR,bk,bk,N,bc,cR,bm,dN,cQ,M,eD,cn,f8,I],p [e,t,x,g,z,B,b8,d,q,bu,c,bz,w,bE,bo,dk,dl,b5] [12,J,D,bQ,dR,bk,bk,N,bc,cR,bm,dN,cQ,M,cn,-676619526288,V,I],p [e,t,x,g,B,b8,d,q,bu,c,bz,bn,w,bE,bo,ea,dm,b5] [12,J,D,fp,bk,bk,N,bc,cR,bm,dN,dR,cQ,M,cn,576987141752,b6,I],p [e,x,g,B,b8,d,q,bu,c,bz,bh,bb,bn,fJ,eQ,bv,b5,bo] [12,D,fp,bk,bk,N,bc,cR,bm,dN,b6,eD,dR,28208084797,M,J,I,cn],p [e,b,f,B,b8,d,q,cd,c,bn,bq,bd,cf,cJ,cg,cr,eS,gp] [2,d1,292940549853,61894868243,61894868243,dC,bp,bD,19949263874,105684598729,-72700690807,60750358308,dQ,dG,dW,dH,139581029293,183370764979],p [e,b,r,B,b8,d,q,c,bz,bn,bq,bd,cf,cJ,cg,cr,eS,A] [6,bX,366741529958,bV,bV,bO,bx,97513153907,38032175336,133683031208,-34731307442,182251074924,bL,bR,bM,bP,fq,37665362285],p [e,b,r,d,q,o,c,cq,cb,bq,ca,dn,bd,gq,gr,cg,fK] [6,bX,83543779122,bO,bx,41988623829,17859167793,47825427936,cj,f9,bV,85857603272,182251074924,bL,bR,bM,bP]]
@[reducible] def c9:List FQ.C:=[p [h,b,i,y,b9,r,f,df,l,gs,cC,gu,bj,eM,fI,dg,e2,bY] [84,dz,dE,dX,7341342224160,669795154848,17781490281884,271901560000,dU,4410,cw,4410,9885637535340,fj,dJ,dB,dD,dZ],p [h,b,i,r,f,l,q,c,gv,bf,bB,ek,t,j,A,fE,gw,gx] [2,d1,dQ,160000006000,19676478152,dC,bp,38843080525,bV,80000000000,dW,-5665447362,dG,dH,18893816651,bV,bV,82313840550],p [e,t,x,g,f,cc,d,o,bU,c,b7,bh,bn,bA,bo,bI,gy,eN] [16,31410154848,16813031488,4813313680100,4298614180656,1452871437112,106621372768,28144556681,119530059926,131449554311,119530059926,199264769072,4661672295514,4818858256,143369048696,17770228768,88455595590,83461840030],p [e,t,x,g,f,d,o,bU,c,b7,cB,bh,bb,bn,bA,bo,bI,eO] [2,dQ,dG,181500130960,95048794632,dC,11395413539,bp,8553850335,bp,48925536254,d1,88455595590,151488008438,dW,62148928882,dH,eA],p [e,t,x,g,f,z,ba,cc,d,o,bU,cI,bA,bo,bI,bJ,fL,dj] [4,b4,b2,61896903379,206049312090,fu,db,fb,b1,24917261068,db,eA,b0,94335324404,b3,162862955440,-116986124460,-49816192268],p [e,t,x,g,f,z,ba,cc,d,o,bU,cI,bA,bo,bI,bJ,dk,dl] [12,J,D,185690710137,618147936270,980089067358,17687873247,338497017564,N,74751783204,17687873247,1872658335,M,283005973212,I,488588866320,-301142181112,V],p [e,t,x,g,f,z,ba,cc,d,o,bU,cI,bA,bo,bI,bJ,ea,dm] [4,b4,b2,61896903379,206049312090,fu,db,fb,b1,24917261068,db,eA,b0,94335324404,b3,162862955440,67169932192,V],p [e,t,x,g,ba,cc,d,o,bU,bh,bA,bo,bI,eb,bJ,gB,bC,eN] [24,d8,d2,406757165168,1600,744946449356,cX,239391166488,1600,d6,dd,215053573044,d3,46611694904,932233932600,717180353156,723882262176,125192760045],p [e,t,x,g,ba,cc,d,o,bU,bh,bb,bA,bo,bI,eb,bJ,bC,eO] [6,bL,bR,101689291292,400,6941524050,bO,cy,400,bX,358590176578,bM,233058481550,bP,11652923726,br,180970565544,13525582061],p [e,t,x,g,z,d,o,bU,cB,bh,bb,cI,bA,bo,bI,bJ,el,fM] [4,b4,b2,61896903379,fu,b1,24917261068,db,fb,V,116986124460,eA,b0,94335324404,b3,50030616252,-206049312090,-5895957749],p [e,t,x,g,z,ba,cc,d,bh,bb,bA,bo,bI,eb,bJ,cA,bC,cK] [10,19631346780,10508144680,146939515385,180341073480,22542637435,282080847970,66638357980,124540480670,417309200150,3011786410,298260255510,11106392980,14913012723,343345530380,18592824604,121276535760,4508527487],p [e,t,x,g,z,d,cd,cB,bh,bb,bA,bo,bI,eb,cA,gC,bC,cK] [10,19631346780,10508144680,146939515385,180341073480,66638357980,61264682410,282080847970,124540480670,417309200150,3011786410,298260255510,11106392980,14913012723,18592824604,22542637435,121276535760,4508527487],p [e,t,x,g,r,f,ba,B,b8,d,q,o,b7,bh,bb,fN,bA,cs,bI] [12,J,D,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,b6,eu,18866379783,M,d4,I],p [e,t,x,g,r,f,ba,B,b8,d,q,o,b7,bh,bb,fN,bA,cs,b5] [12,J,D,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,b6,eu,18866379783,M,d4,I],p [e,t,g,r,f,ba,B,b8,d,q,o,b7,bh,bb,w,bE,cu,b5,cs] [12,J,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,b6,eu,cv,M,D,I,d4],p [e,t,x,g,r,f,ba,B,b8,d,q,o,b7,w,bE,ce,cs,dj,b5] [12,J,D,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,cv,M,eu,d4,f8,I],p [e,t,x,g,r,f,ba,B,b8,d,q,o,b7,w,bE,cs,dk,dl,b5] [12,J,D,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,cv,M,d4,-300023809648,V,I],p [e,t,x,g,r,f,ba,B,b8,d,q,o,b7,w,bE,cs,ea,dm,b5] [12,J,D,bQ,cZ,ck,cU,bG,bG,N,bc,bm,bF,cv,M,d4,fm,b6,I],p [e,x,r,B,b8,d,q,o,c,b7,bh,bb,ec,ed,fJ,eQ,bv,b5,cs] [4,b2,106310844916,17896389028,17896389028,b1,bg,35804598074,4093929674,49061487584,V,33791325652,7352874832,67792861128,1225780335,b0,b4,b3,49061487584],p [e,t,x,g,z,d,bU,cd,c,bz,b7,bh,ec,ed,eU,eQ,eM,b5] [4,b4,b2,7410911628,80827086604,b1,bg,20218077344,bW,32051341008,bg,V,71684524348,52613333416,97851072508,b0,25711207017,b3],p [e,t,x,g,z,d,bU,cd,c,bz,b7,bh,ec,ed,eU,gE,j,b5] [4,b4,b2,7410911628,80827086604,b1,bg,20218077344,bW,32051341008,bg,V,71684524348,52613333416,97851072508,22097063325,b0,b3],p [e,t,x,g,z,d,bU,cd,c,bz,b7,bh,ec,ed,eU,cL,bE,b5] [4,b4,b2,7410911628,80827086604,b1,bg,20218077344,bW,32051341008,bg,V,71684524348,52613333416,97851072508,22097063325,b0,b3],p [e,b,g,r,z,B,b8,d,q,c,bz,bb,bq,bv,ee,fO,dp,gF,eV] [3,dP,50844645846,28019241244,29176153319,dA,dA,dF,cx,dK,ey,144246785438,cQ,dV,dL,dY,ez,ez,dM],p [e,b,g,r,z,B,b8,d,q,c,bz,bb,bq,cf,cu,fP,dp,gG,eW] [3,dP,50844645846,28019241244,29176153319,dA,dA,dF,cx,dK,ey,144246785438,cQ,dV,dL,dY,ez,ez,dM],p [e,b,g,d,q,c,bn,bq,bd,cf,cJ,cg,dp,fQ,cr,fR,fS,A] [2,d1,156857319210,dC,bp,38843080525,60323521848,-10805822564,60750358308,dQ,dG,dW,70161763924,70161763924,dH,62637366798,bV,18893816651],p [e,b,b9,r,d,q,cd,b7,bq,bd,cf,cJ,cg,cr,eS,gI,bC,cK] [18,224172865206,244488095319,720000054000,119949044364,24984140441,449809651025,49873159685,102240235664,546753224772,35336424204,18914660424,dT,19991507364,499682810710,619302473970,493038536947,9974631937],p [e,b,x,g,f,ba,B,d,q,o,b7,bb,ct,gJ,be,eL,bv,gK,b5] [12,b6,D,83378574384,273431227012,17686156550,240000018000,N,bc,bm,bF,221614825452,120000009000,53058500850,-293058487650,40320511029,J,M,I],p [e,b,t,x,g,r,f,ba,B,d,q,o,b7,bb,ct,be,gL,bY,eW] [12,b6,J,D,104601974724,84893601360,ck,28297856720,197553217320,N,bc,bm,bF,fm,bG,-282446787480,cv,M,I],p [e,b,g,r,f,ba,B,d,q,o,b7,bb,ct,be,gM,bv,ee,ef,cr] [12,b6,104601974724,84893601360,ck,28297856720,197553217320,N,bc,bm,bF,fm,bG,-282446787480,cv,J,D,M,I],p [e,b,t,g,r,f,B,d,q,o,bu,b7,bb,ct,be,gN,cu,gO,eV] [4,V,b4,34867324908,28297867120,72278494124,65851072440,b1,bg,bW,28297856720,61223392940,66797141704,32925536220,-94148929160,9902936953,b2,b0,b3],p [e,b,x,b9,r,f,d,b7,bt,be,cM,bd,ch,bv,j,b5,cK,eg] [84,dz,dX,fr,fA,fl,dU,cw,ft,fz,cw,fy,-1769165831937,dE,dJ,dZ,dB,dD],p [e,b,x,g,f,z,d,c,be,bd,ch,bv,j,b5,A,eh,dq,gP] [4,V,b2,543165186428,0xf30e48c864,1164563747540,b1,bl,790744649000,1702990014616,-321932154857,b4,b0,b3,bD,475372325300,31537232370,55305848656]]
@[reducible] def c10:List FQ.C:=[p [e,b,x,d,c,bt,be,bd,ch,bv,j,b5,A,eX,dq,bC,fT,e0] [4,V,b2,b1,bl,26682029816,139444585524,293661768400,bK,b4,b0,b3,bD,20555415656,bp,100091628040,98241576916,cT],p [e,b,x,g,d,c,be,bd,ch,bv,j,b5,A,eh,bC,fT,gR,gS] [4,V,b2,70106700878,b1,bl,bV,126128396116,-6559831157,b4,b0,b3,bD,bV,cS,157686161850,bg,ep],p [e,b,x,g,z,d,o,be,cM,bd,ch,bv,j,b5,dq,el,fM,bJ] [12,b6,D,bQ,329422780072,N,bm,fh,320000002780,dc,cP,J,M,I,bx,-1247481660104,43470759500,dS],p [e,b,x,g,ba,d,c,bt,be,bd,ch,bv,j,b5,A,eY,bC,e0] [12,b6,D,392966305774,630,N,br,276529242650,713058486060,dc,cP,J,M,I,bw,bx,594999613608,372893540202],p [e,b,x,f,z,d,c,bn,bt,be,bd,ch,bv,j,b5,A,cN,cO] [12,b6,D,cW,d0,N,br,fg,da,cY,cV,-252737975991,J,M,I,bw,cl,bc],p [e,b,x,g,f,d,c,bn,bt,be,bd,ch,bv,j,b5,A,cN,cO] [12,b6,D,d0,cW,N,br,fk,da,cY,cV,-252737975991,J,M,I,bw,cl,bc],p [e,b,t,x,b9,r,f,d,b7,bt,be,cM,bd,cL,dr,cK,eg,b5] [84,dz,dE,dX,fr,fA,fl,dU,cw,ft,fz,cw,fy,fj,dJ,dB,dD,dZ],p [e,b,t,x,g,z,ba,d,c,be,bd,cL,dr,A,eh,eX,dq,b5] [12,b6,J,D,170860232368,244435013156,276529243280,N,br,fh,dc,en,M,bw,202493884848,fd,bx,I],p [e,b,t,x,g,d,c,bn,bt,be,cM,fU,bd,cL,dr,A,eY,b5] [12,b6,J,D,765859845976,N,br,dO,165476207522,379899381306,55526518509,55526517249,dc,en,M,bw,bx,I],p [e,b,t,x,f,z,d,c,bn,bt,be,bd,cL,dr,A,cN,cO,b5] [12,b6,J,D,cW,d0,N,br,fg,da,cY,cV,et,M,bw,cl,bc,I],p [e,b,t,x,g,f,d,c,bn,bt,be,bd,cL,dr,A,cN,cO,b5] [12,b6,J,D,d0,cW,N,br,fk,da,cY,cV,et,M,bw,cl,bc,I],p [e,b,t,x,b9,r,f,d,b7,bt,be,cM,bd,bE,ds,cK,eg,b5] [84,dz,dE,dX,fr,fA,fl,dU,cw,ft,fz,cw,fy,dJ,fj,dB,dD,dZ],p [e,b,t,x,g,z,ba,d,c,be,bd,bE,ds,A,eh,eX,dq,b5] [12,b6,J,D,170860232368,244435013156,276529243280,N,br,fh,dc,M,en,bw,202493884848,fd,bx,I],p [e,b,t,x,g,d,c,bn,bt,be,cM,fU,bd,bE,ds,A,eY,b5] [12,b6,J,D,765859845976,N,br,dO,165476207522,379899381306,55526518509,55526517249,dc,M,en,bw,bx,I],p [e,b,t,x,f,z,d,c,bn,bt,be,bd,bE,ds,A,cN,cO,b5] [12,b6,J,D,cW,d0,N,br,fg,da,cY,cV,M,et,bw,cl,bc,I],p [e,b,t,x,g,f,d,c,bn,bt,be,bd,bE,ds,A,cN,cO,b5] [12,b6,J,D,d0,cW,N,br,fk,da,cY,cV,M,et,bw,cl,bc,I],p [e,t,x,g,r,ba,B,d,q,o,bu,b7,bt,ct,be,fL,dj,ef,eZ] [12,J,D,fc,fi,8873806359,78717973884,N,bc,bm,ff,fo,49514684765,39358986942,f7,-191393010668,f8,M,I],p [e,t,x,g,r,ba,B,d,q,o,bu,b7,bt,ct,be,dk,dl,ef,eZ] [12,J,D,fc,fi,8873806359,78717973884,N,bc,bm,ff,fo,49514684765,39358986942,f7,-141576818400,V,M,I],p [e,t,x,g,r,ba,B,d,q,o,bu,b7,bt,ct,be,ea,dm,ef,eZ] [12,J,D,fc,fi,8873806359,78717973884,N,bc,bm,ff,fo,49514684765,39358986942,f7,41944433864,b6,M,I]]
@[reducible] def c11:List FQ.C:=[p [e,b,g,r,f,ba,B,b8,d,q,o,b7,bb,bq,bv,ee,fO,ci,gU,eV] [6,bX,cj,eF,eG,eB,d9,d9,bO,bx,cy,bl,fa,59417621718,bL,bR,bM,d7,d7,bP],p [e,b,g,r,f,ba,B,b8,d,q,o,b7,bb,bq,cf,cu,fP,ci,gV,eW] [6,bX,cj,eF,eG,eB,d9,d9,bO,bx,cy,bl,fa,59417621718,bL,bR,bM,d7,d7,bP],p [e,b,g,r,f,ba,B,b8,d,q,o,b7,bb,bq,cf,cJ,cg,ci,gW,cr] [6,bX,cj,eF,eG,eB,d9,d9,bO,bx,cy,bl,fa,59417621718,bL,bR,bM,d7,d7,bP],p [e,b,g,z,d,q,b7,bq,bd,cf,cJ,cg,dt,gX,cr,fR,fS,cA,eg] [2,d1,276765690998,44786289638,dC,776861600,15537232210,51343106276,60750358308,dQ,dG,dW,136971862427,136971862427,dH,258406492644,188760626270,7519478106,3107446442],p [e,b,r,B,b8,d,q,o,bu,b7,cq,cb,ca,dn,du,dv,bd,cg,ci,fK] [6,bX,47376389370,er,er,bO,bx,cy,108951223422,72334779504,11658038184,cj,6745939447,1467027184,bL,bR,37581515916,bM,18083694876,bP],p [e,g,d,q,bu,c,bz,bh,bn,bq,ca,gY,ei,ce,f0,dw,dp,fQ,dt] [3,52001557921,dF,cx,28019241244,dK,84700691197,dP,1156912075,-19679493471,dA,dV,dL,19901770719,dM,dY,56132472956,40426789730,2710607769],p [e,r,d,q,o,c,cq,cb,bq,ca,dn,ei,ce,f0,dw,f1,fV,dt,dj] [6,83543779122,bO,bx,31146192753,28701598869,36982996860,cj,f9,bV,85857603272,bR,39803541438,bP,bM,bL,19632558384,dT,-74724288402],p [e,r,d,q,o,c,cq,cb,bq,ca,dn,ei,f0,dw,f1,fV,dt,dk,dl] [6,83543779122,bO,bx,31146192753,28701598869,36982996860,cj,f9,bV,85857603272,bR,bP,bM,bL,19632558384,dT,-14895445304,d1],p [e,r,d,q,c,cq,cb,bh,bq,ca,dn,ei,f2,h0,dt,f1,h1,dp,dm] [12,167087558244,N,bc,bm,11673608214,bQ,69841493928,-78717973884,bk,171715206544,D,I,M,18536419137,J,8118924015,23452204692,79607082876]]
@[reducible] def c12:List FQ.C:=[p [e,g,r,f,ba,B,b8,d,q,o,b7,bh,ca,ee,du,dv,ce,f2,fW,ci,h2] [6,cj,eF,eG,eB,er,er,bO,bx,cy,bl,bX,cv,1526733555,bL,4778153253,174920000958,bP,bM,29884632897,dT],p [e,g,r,f,ba,B,b8,d,q,o,b7,cb,bh,ca,du,dv,ce,f2,fW,ci,fX] [18,259705528644,244349459166,205373944606,158998696418,59038480413,59038480413,119949044364,34958772378,179543374866,217937701006,45362346432,224172865206,73548504645,35336424204,18914660424,496347021738,19991507364,dT,94234099356,16263646614],p [e,g,r,ba,d,q,bu,c,b7,bh,bq,ca,du,dv,ce,fY,dw,fX,h4,ci] [3,50844645846,30182968477,23831978660,dF,cx,12852076551,dK,23177842168,dP,-19679493471,16826860151,dV,dL,66911591547,dM,dY,19668230035,13004394247,11752455207],p [e,g,r,f,ba,B,b8,d,q,o,b7,cb,bh,bq,du,dv,ce,fY,dw,h5,ci] [9,34524557328,90548905431,7659255001,63836680979,50480580453,50480580453,59974522182,17479386189,89771687433,77192781505,118009380210,112086432603,41922680493,17668212102,9457330212,200734774641,9995753682,2710607769,19991507364,35257365621]]
end _F117_0
private theorem _k0:FQ.allOk 1 _F117_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F117_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F117_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F117_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F117_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F117_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 16 _F117_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 17 _F117_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 17 _F117_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 18 _F117_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 18 _F117_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 19 _F117_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 20 _F117_0.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x261r11:MixRules62 .aux 64 ⟨40000003000,40000003000,-30161760924,6559831157,33440169243,-40000000000,5402911282,0,12454048067,23051784718,1942154021,9974631937,-30375179154,6663835798,1963134678,1050814468,301178641⟩ 1110639298:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w0:=h.pay.pos;have w1:=h.q.he.1;have w3:=h.q.he.2;have w4:=h.q.hv.1;have w6:=h.q.hv.2;have w7:=h.q.hc;have w8:=h.q.hL;have w9:=h.q.hi;have m0:=h.q.hr;have m1:=h.q.ha;have m2:=h.q.hX;have m4:=h.limit;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q6,y9,o5⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q5,q9,j8⟩|⟨q2,q5,q9,j8,o1⟩
   ·exact FQ.g16 _k6 0 w7 w9 m7 m8 m5 w0 t7 un ue ezr erz q1 q6 y9 o5 j8
   ·exact FQ.g16 _k6 1 w7 w9 m7 m8 w0 t7 un ue ezr erz q1 q6 y9 o5 j8 o1
  ·have mixZ:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q5⟩|⟨q2,q5,q9⟩
   ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
    ·exact FQ.g17 _k7 0 w7 w8 m2 w1 w4 w6 m5 w0 um ut erz az q1 q6 q5 q3
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 0 q3 q4)
     ·exact FQ.g17 _k7 1 w7 w8 m2 w1 w4 m1 m5 av ur erz az q1 q6 q5 q7 j1
    ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,j9,j4⟩|⟨q4,j1,j9,j4⟩|⟨q4,j1,j9,j4⟩|⟨q4,j1,j9,j4⟩|⟨q4,j1,j9,j4⟩
     ·exact FQ.g17 _k7 2 w7 w8 m2 w1 w4 w6 m5 av ezr erz az q1 q6 q5 q3 j1
     ·exact FQ.g17 _k7 3 w7 w8 m2 w4 w6 m5 m4 t7 un ez ezr q1 q6 q5 q3 j1
     ·rcases h.zero67plus with q0|q0|q0|q0|⟨q0,j0⟩|q0|q0|q0
      ·exact False.elim (FQ.f1 _k0 1 q4 q0)
      ·exact False.elim (FQ.f3 _k2 0 j1 q0)
      ·exact FQ.g17 _k7 4 w7 w8 m2 w1 w4 m0 m5 ut ez erz q1 q6 q5 q4 j4 q0
      ·exact FQ.g17 _k7 5 w7 w8 m2 w1 w4 w6 m0 m5 m4 ut erz q1 q6 q5 q4 q0
      ·exact FQ.g17 _k7 6 w7 w8 m2 w1 w4 m0 m5 m4 ut ez hz.hw q1 q6 q5 q4 j0
      ·exact FQ.g17 _k7 7 w7 w8 m2 w1 w4 m5 ut ez ezr hz.hw q1 q6 q5 q4 j9 q0
      ·exact FQ.g17 _k7 8 w7 w8 m2 w1 w4 m0 m5 m4 ut ez hz.hw q1 q6 q5 q4 q0
      ·exact FQ.g17 _k7 9 w7 w8 m2 w1 w4 m0 m5 m4 ut ez hz.hw q1 q6 q5 q4 q0
     ·rcases h.alignedZero73 q4 j1 with ⟨q0,alignedPay⟩|⟨⟨q0,j0⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k7 10 w7 w8 m2 w1 m0 m5 ut ezr erz q1 q6 q5 q4 j4 q0 q8
       ·exact FQ.g17 _k7 11 w7 w8 m2 w1 w4 m0 m5 m4 ut ez erz q1 q6 q5 q4 q8
      ·rcases alignedPay with q8|⟨q8,y3⟩
       ·exact FQ.g17 _k7 12 w7 w8 m2 w1 w6 m0 m5 t7 ut ezr q1 q6 q5 q0 j0 q8
       ·exact FQ.g17 _k7 13 w7 w8 m2 w4 w6 m0 m5 m4 t7 ut ezr q1 q6 q5 q8 y3
      ·exact FQ.g17 _k7 14 w7 w8 m2 w4 w6 m0 m5 t7 ut ezr hz.hw q1 q6 q5 j4 q0
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k7 15 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 q0 q8
       ·exact FQ.g17 _k7 16 w7 w8 m2 w4 w6 m0 m5 m4 re ut hz.hw q1 q6 q5 q4 q8
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k7 17 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 q0 q8
       ·exact FQ.g17 _k7 18 w7 w8 m2 w4 w6 m0 m5 m4 re ut hz.hw q1 q6 q5 q4 q8
     ·exact FQ.g17 _k7 19 w7 w8 m2 w1 w4 m0 m5 ut ez erz q1 q6 q5 q4 j9 j4
     ·rcases h.neg hz with q0|⟨q0,j0⟩
      ·rcases h.alignedZero73 q4 j1 with ⟨q8,alignedPay⟩|⟨⟨q8,y3⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
       ·rcases alignedPay with j3|j3
        ·exact FQ.g17 _k7 20 w7 w8 m2 w1 w4 m0 m5 ut erz q1 q6 q5 q4 j4 q8 j3
        ·exact FQ.g17 _k7 5 w7 w8 m2 w1 w4 w6 m0 m5 m4 ut erz q1 q6 q5 q4 j3
       ·rcases alignedPay with j3|⟨j3,y1⟩
        ·exact FQ.g17 _k7 21 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 y3 j3
        ·exact FQ.g17 _k7 22 w7 w8 m2 w4 w6 m0 m5 m4 ut ez hz.hw q1 q6 q5 q4 y1
       ·exact FQ.g17 _k7 23 w7 w8 m2 w4 w6 m0 m5 ut erz hz.hw q1 q6 q5 q4 j4 q8
       ·rcases alignedPay with j3|j3
        ·exact FQ.g17 _k7 24 w7 w8 m2 w6 m0 m5 t7 ut ez ezr q1 q6 q5 j4 q8 j3
        ·exact FQ.g17 _k7 25 w7 w8 m2 w4 w6 m0 m5 m4 ut erz hz.hw q1 q6 q5 q4 j3
       ·rcases alignedPay with j3|j3
        ·exact FQ.g17 _k7 26 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 q8 j3
        ·exact FQ.g17 _k7 27 w7 w8 m2 w1 w4 w6 m0 m5 m4 ut erz q1 q6 q5 q4 j3
      ·rcases h.zero67 with q8|q8|q8|⟨q8,y3⟩|q8|q8|q8
       ·exact False.elim (FQ.f1 _k0 1 q4 q8)
       ·exact False.elim (FQ.f3 _k2 0 j1 q8)
       ·exact FQ.g17 _k7 28 w7 w8 m2 w1 w9 m0 m5 m4 t7 un ezr q1 q6 q5 q0 q8
       ·exact FQ.g17 _k7 29 w7 w8 m2 w4 w6 m0 m5 m4 t7 ut ezr q1 q6 q5 q0 y3
       ·exact FQ.g17 _k7 30 w7 w8 m2 w1 w6 m0 m1 m5 t7 ut ezr q1 q6 q5 q0 q8
       ·exact FQ.g17 _k7 31 w7 w8 m2 w1 w6 m0 m5 m4 t7 ut ezr q1 q6 q5 q0 q8
       ·exact FQ.g17 _k8 0 w7 w8 m2 w1 w6 m0 m5 m4 t7 ut ezr q1 q6 q5 q0 q8
     ·rcases h.alignedZero73 q4 j1 with ⟨q0,alignedPay⟩|⟨⟨q0,j0⟩,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩|⟨q0,alignedPay⟩
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k8 1 w7 w8 m2 w1 w4 m0 m5 ut erz q1 q6 q5 q4 j4 q0 q8
       ·exact FQ.g17 _k7 11 w7 w8 m2 w1 w4 m0 m5 m4 ut ez erz q1 q6 q5 q4 q8
      ·rcases alignedPay with q8|⟨q8,y3⟩
       ·exact FQ.g17 _k8 2 w7 w8 m2 w4 m0 m5 t7 ut ez ezr q1 q6 q5 j4 j0 q8
       ·exact FQ.g17 _k7 13 w7 w8 m2 w4 w6 m0 m5 m4 t7 ut ezr q1 q6 q5 q8 y3
      ·exact FQ.g17 _k8 3 w7 w8 m2 w4 w6 m0 m5 re ut hz.hw q1 q6 q5 q4 j4 q0
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k8 4 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 q0 q8
       ·exact FQ.g17 _k7 16 w7 w8 m2 w4 w6 m0 m5 m4 re ut hz.hw q1 q6 q5 q4 q8
      ·rcases alignedPay with q8|q8
       ·exact FQ.g17 _k8 5 w7 w8 m2 m0 m5 t7 re ut ez ezr q1 q6 q5 j4 q0 q8
       ·exact FQ.g17 _k7 27 w7 w8 m2 w1 w4 w6 m0 m5 m4 ut erz q1 q6 q5 q4 q8
   ·rcases h.noGPay with q3|⟨q3,q7⟩|q3
    ·exact FQ.g17 _k8 6 w7 w8 m2 w1 w4 w6 w0 um ut erz az q1 q6 q5 q9 q3
    ·exact FQ.g17 _k8 7 w7 w8 m2 w1 w4 w6 m0 h.pay.floor av ezr erz q1 q6 q5 q9 q7
    ·exact FQ.g17 _k8 8 w7 w8 m2 w1 w4 w6 t7 re ut av erz q1 q6 q5 q9 q3
  ·rcases h.fix with q2|⟨q2,q5,q9⟩
   ·have mixZ:=pickZero73_2 (by decide) q1 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q3,q7⟩
    ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
     ·exact False.elim (FQ.f8 _k5 0 w1 w4 w6 m7 m8 az hz.hw q1 q4)
     ·exact False.elim (FQ.f1 _k0 1 q2 q4)
     ·exact FQ.g17 _k8 9 w7 w8 m2 w1 w4 w6 m0 m1 m5 ut erz q1 q6 q2 q7 q4
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q3)
    ·have mixZ:=pickZero73_2 (by decide) q1 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q4,j1⟩
     ·exact FQ.g17 _k8 10 w7 w8 m2 w1 w4 m1 m5 ur erz az q1 q6 q2 q9 q7 j1
  ·rcases h.noGPay with q2|⟨q2,q5⟩|q2
   ·exact False.elim (FQ.f8 _k5 1 w1 w4 w6 m7 m8 az hz.hw q1 q2)
   ·rcases h.cash67 with q3|⟨q3,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q3)
    ·have mixZ:=pickZero73_3 (by decide) q1 mix
     try simp only[TSpec62,auxSpec] at mixZ
     rcases mixZ with ⟨q4,j1⟩
     ·exact FQ.g18 _k9 0 w7 w8 m2 w1 w9 w4 m1 m5 h.oddLimit av yn erz q1 q6 q5 q7 j1
   ·have mixZ:=pickZero73_3 (by decide) q1 mix
    try simp only[TSpec62,auxSpec] at mixZ
    rcases mixZ with ⟨q3,q7⟩
    ·exact FQ.g17 _k8 11 w7 w8 m2 w1 w4 w6 m5 t7 re ut av erz q1 q6 q2 q7
  ·have mixZ:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,q5,q9⟩|⟨q2,q5,q9⟩|⟨q2,q5⟩
   ·rcases h.fix with q3|⟨q3,q7,j7⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with q4|q4
     ·exact False.elim (FQ.f6 _k4 0 w4 ez kwz q1 q4)
     ·rcases h.neg hz with q0|⟨q0,j0⟩
      ·rcases h.vCases with q8|⟨q8,y3,o2,o6,o8,o4⟩
       ·rcases h.zeros60 with ⟨j3,y1⟩|⟨j3,y1⟩|⟨j3,y1,y6,o0⟩|⟨j3,y1,y6,o0⟩|⟨j3,y1,y6,o0⟩|⟨j3,y1,y6,o0⟩|⟨j3,y1,y6,o0⟩
        ·exact False.elim (FQ.f1 _k0 1 q3 j3)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j5|j5
         ·rcases step53 r (16) with y0|y0
          ·exact FQ.g16 _k6 2 w7 w8 h.q.hK m5 w0 ut q1 q6 q5 q9 q3 q4 q0 q8 y0
          ·exact FQ.g18 _k9 1 w7 w8 w9 w4 m5 w0 ut ay ez q6 q2 q5 q9 q3 y1 j5 y0
         ·rcases step53 w (0) with y0|y0
          ·exact FQ.g16 _k6 3 w7 w8 w1 w9 m5 w0 ut q6 q2 q5 q9 q3 q4 q8 y0
          ·exact FQ.g16 _k6 4 w7 w8 w3 w4 m7 m8 m5 w0 ut ez q1 q6 q5 q9 q3 y0
        ·exact FQ.g17 _k8 12 w7 w8 w3 w9 m7 m8 m5 w0 ut q1 q6 q5 q9 q3 q8 y1 y6
        ·exact FQ.g17 _k8 13 w7 w8 w3 m7 m8 m5 ut ez q1 q6 q5 q9 q3 q8 y1 y6 o0
        ·exact FQ.g17 _k8 12 w7 w8 w3 w9 m7 m8 m5 w0 ut q1 q6 q5 q9 q3 q8 y1 y6
        ·exact FQ.g17 _k8 14 w7 w8 w3 w4 m7 m8 m5 ut ez q1 q6 q5 q9 q3 y1 y6 o0
        ·exact FQ.g17 _k8 15 w7 w8 w3 w4 m7 m8 m5 ut ez q1 q6 q5 q9 q3 y1 y6 o0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exact FQ.g16 _k6 5 w7 w8 w9 m5 w0 t7 q1 q6 q5 q9 q0 q8 o6 o4 ve
      ·rcases h.vCases with q8|⟨q8,y3,o2,o6,o8,o4⟩
       ·exact FQ.g16 _k6 6 w7 w8 w9 m5 w0 ut kwz q6 q2 q5 q9 q3 q4 q0 q8
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q8
        exact FQ.g16 _k6 7 w7 w8 w9 m5 w0 t7 kz q1 q6 q5 q9 j0 q8 o4 ve
    ·rcases h.uCases with q4|⟨q4,j1,j9,j4,o9⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
      ·exact False.elim (FQ.f6 _k4 0 w4 ez kwz q1 q0)
      ·exact FQ.g16 _k6 8 w7 w8 w3 w9 m7 m8 m5 w0 q6 q2 q5 q9 q3 q7 q4 q0
     ·rcases h.cash67 with q0|⟨q0,j0⟩
      ·exact False.elim (FQ.f1 _k0 0 q3 q0)
      ·exact FQ.g17 _k8 16 w7 w8 w3 w9 m5 uk kwz q1 q6 q5 q9 q3 q7 q4 j9 j0
   ·exact FQ.g16 _k6 9 w7 w8 m2 w3 w9 w0 ut uv uk ez kwz q1 q6 q5 q9
   ·exact FQ.g16 _k6 10 w7 w8 m2 w3 w9 m5 w0 ut uv uk ez kwz q6 q2 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have t9:=h.pay.floor;have w0:=h.pay.pos;have w3:=h.q.he.2;have w4:=h.q.hv.1;have w6:=h.q.hv.2;have w8:=h.q.hL;have w9:=h.q.hi;have m1:=h.q.ha;have m2:=h.q.hX;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q6⟩|⟨q1,q6⟩|⟨q1,q6,y9⟩|⟨q1,q6,y9⟩|⟨q1,q6⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j7⟩|⟨q3,q7,j7⟩|⟨q3,q7⟩
    ·rcases step53 p (2509) with q4|q4
     ·rcases splitMultiple53 hb0 (by decide) (-49) with q0|q0
      ·exact FQ.g18 _k9 2 w8 m2 w3 w4 h.q.hK m5 t7 t9 ut av cm ie q6 q2 q7 q4 q0
      ·exact FQ.g18 _k9 3 w8 m2 w3 w4 m5 t7 t9 ut av uk cm hg ie q6 q2 q7 q0
     ·rcases h.uCases with q0|⟨q0,j0,j6,y4,t0⟩
      ·rcases h.fix with q8|⟨q8,y3,o2⟩
       ·rcases step53 w (-646) with j3|j3
        ·rcases h.bucket hg with j5|⟨j5,y5⟩|⟨j5,y5⟩|⟨j5,y5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y0|y0
          ·exact FQ.g17 _k8 17 h.q.hc w8 m2 w3 w4 h.q.hK m5 ie lf q6 q2 q7 q0 q8 j5 y0
          ·exact FQ.g17 _k8 18 h.q.hc w8 m2 w3 w4 w6 m5 hg lf q6 q2 q7 q0 q8 j3 y0
         ·exact FQ.g18 _k9 4 w8 m2 w3 w4 w6 m1 h.q.hK m5 t7 t9 lf q6 q2 q7 q0 j5 y5
         ·exact FQ.g18 _k9 5 w8 m2 w3 w4 w6 m1 h.q.hK m5 t7 t9 lf q6 q2 q7 q0 j5 y5
         ·exact FQ.g18 _k9 6 w8 m2 w3 w4 w6 m1 h.q.hK m5 t7 t9 lf q6 q2 q7 q0 j5 y5
        ·rcases h.vCases with j5|⟨j5,y5,o7,t3,t4,t5⟩
         ·rcases splitMultiple53 hb0 (by decide) (-49) with y0|y0
          ·exact FQ.g18 _k9 7 w8 m2 w3 m1 h.q.hK m5 t7 t9 cm q6 q2 q7 q4 q0 j3 j5 y0
          ·exact FQ.g18 _k9 8 w8 m2 w3 m1 h.q.hK m5 t7 t9 cm hg q6 q2 q7 q4 q0 j5 y0
         ·exact FQ.g18 _k9 9 w8 m2 w3 w6 m5 t7 t9 uk cm hg lf q6 q2 q7 q0 j5 y5
       ·exact FQ.g18 _k9 10 w8 m2 w3 w6 m1 h.q.hK m5 cm hg q6 q2 q7 q4 q0 q8 y3 o2
      ·rcases h.fix with q8|⟨q8,y3,o2⟩
       ·exact False.elim (FQ.f1 _k0 0 j0 q8)
       ·exact FQ.g18 _k9 11 w8 m2 w3 w6 m5 um uk cm hg q6 q2 q7 q4 j0 j6 y3 o2
    ·exact FQ.g17 _k8 19 w8 m2 w3 m7 m8 m5 w0 un ut uv cm hg ie q6 q2 q3 j7
    ·exact False.elim (FQ.f3 _k2 1 q1 q3)
    ·exact False.elim (FQ.f3 _k2 2 q1 q3)
   ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j7⟩|⟨q3,q7,j7⟩|⟨q3,q7⟩
    ·exact FQ.g18 _k9 12 w8 m2 w3 w9 w4 m1 m7 m8 m5 w0 t7 av cm hg q1 q6 q2 q7
    ·exact FQ.g18 _k9 13 w8 m2 w3 w9 w4 m1 m7 m8 m5 w0 t7 av cm hg q1 q6 q2 j7
    ·exact False.elim (FQ.f3 _k2 1 q1 q3)
    ·exact False.elim (FQ.f3 _k2 2 q1 q3)
  ·rcases h.far1 hg more q1 with q2|q2
   ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j7⟩|⟨q3,q7,j7⟩|⟨q3,q7⟩
    ·exact False.elim (FQ.f3 _k2 3 q1 q3)
    ·rcases hf with q4|q4
     ·exact FQ.g17 _k8 20 w8 w3 w9 w6 m7 m8 m5 w0 ut uv cm hg q1 q6 q2 j7 q4
     ·exact FQ.g18 _k9 14 w8 w3 w9 w4 m1 m7 m8 m5 w0 t7 av cm hg q1 q6 q2 j7 q4
    ·exact False.elim (FQ.f3 _k2 4 q1 q3)
    ·exact False.elim (FQ.f3 _k2 5 q1 q3)
   ·rcases hf with q3|q3
    ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 2 q2 q4)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g17 _k8 21 w8 m2 w3 w6 m7 m8 m5 w0 un ut uv q1 q6 q2 q3 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g17 _k8 22 w8 m2 w3 w6 m7 m8 m5 w0 un ut uv q1 q6 q3 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g17 _k8 23 w8 m2 w3 m7 m8 m5 w0 un ut uv ie q1 q6 q3 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
    ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 2 q2 q4)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g18 _k9 15 w8 m2 w3 w9 w4 m1 m7 m8 m5 w0 t7 av q1 q6 q2 q3 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g18 _k9 16 w8 m2 w3 w9 w4 m1 m7 m8 m5 w0 t7 av q1 q6 q3 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
     ·rcases costs53 mix hp with ⟨q0,j0⟩|⟨q0,j0,j6⟩|⟨q0,j0,j6⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f3 _k2 3 q1 q0)
      ·exact FQ.g18 _k9 17 w8 m2 w3 w9 w4 m1 m7 m8 m5 w0 t7 av q1 q6 q3 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q1 q0)
      ·exact False.elim (FQ.f3 _k2 5 q1 q0)
  ·rcases id hp with q2|⟨q2,q5⟩|q2
   ·exact False.elim (FQ.f3 _k2 6 q1 q2)
   ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j7⟩|⟨q3,q7,j7⟩|⟨q3,q7⟩
    ·exact False.elim (FQ.f3 _k2 7 q1 q3)
    ·exact False.elim (FQ.f3 _k2 6 q1 q7)
    ·rcases hf with q4|q4
     ·exact FQ.g17 _k8 24 m2 w3 m7 m8 m5 w0 un ut uv cm hg ie q1 y9 q5 j7 q4
     ·exact FQ.g18 _k9 18 m2 w9 m7 m8 m5 w0 t7 ut av cm hg gr her q1 y9 q5 j7 q4
    ·exact False.elim (FQ.f3 _k2 8 q2 q3)
   ·rcases costs53 mix hp with ⟨q3,q7⟩|⟨q3,q7,j7⟩|⟨q3,q7,j7⟩|⟨q3,q7⟩
    ·exact False.elim (FQ.f3 _k2 9 q2 q3)
    ·exact False.elim (FQ.f3 _k2 10 q2 q7)
    ·exact False.elim (FQ.f3 _k2 11 q2 q3)
    ·exact FQ.g18 _k9 19 w8 m2 w3 w6 m5 t9 um ut uv av cm gr her hw y9 q2 q7
  ·rcases costs53 mix hp with ⟨q2,q5⟩|⟨q2,q5,q9⟩|⟨q2,q5,q9⟩|⟨q2,q5⟩
   ·exact False.elim (FQ.f3 _k2 12 q1 q2)
   ·exact False.elim (FQ.f3 _k2 13 q1 q5)
   ·exact False.elim (FQ.f3 _k2 14 q1 q2)
   ·exact FQ.g18 _k9 20 w8 m2 w3 w6 m5 t9 um ut uv av cm gr her hw q1 y9 q5
  ·rcases costs53 mix hp with ⟨q2,q5⟩|⟨q2,q5,q9⟩|⟨q2,q5,q9⟩|⟨q2,q5⟩
   ·exact False.elim (FQ.f3 _k2 15 q1 q2)
   ·exact False.elim (FQ.f3 _k2 16 q1 q5)
   ·exact False.elim (FQ.f3 _k2 17 q1 q2)
   ·exact FQ.g18 _k9 21 w8 m2 w3 w6 m5 t9 um ut uv av cm gr her hw q1 q6 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w0:=h.pay.pos;have w3:=h.q.he.2;have w4:=h.q.hv.1;have w6:=h.q.hv.2;have w7:=h.q.hc;have w9:=h.q.hi;have m1:=h.q.ha;have m5:=h.cz;have m7:=h.b0;have m8:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q2|q2
    ·have q3:=q2
     obtain ⟨q4,j1⟩:=mixCell
     exact FQ.g19 _k11 0 w7 w3 w9 w4 m1 m7 m8 m5 w0 t7 av hg hk hL hX wax1 q2 q4 j1
    ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
     ·have q4:=q2
      obtain ⟨q0,j0⟩:=mixCell
      exact FQ.g18 _k9 22 w7 w3 w9 w6 m7 m8 m5 w0 ut uv hg hk hL hX wax1 q2 q0 j0
     ·have q4:=q2
      obtain ⟨q0,j0⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q7 q0)
   ·rcases nu with q2|q2
    ·have q3:=q2
     obtain ⟨q4,j1,j9,j4⟩:=mixCell
     exact FQ.g19 _k11 1 w7 w3 w9 w4 m1 m7 m8 m5 w0 t7 av hg hk wax1 wax2 wax3 q2 q4 j4
    ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
     ·have q4:=q2
      obtain ⟨q0,j0,j6,y4⟩:=mixCell
      exact FQ.g18 _k9 23 w7 w3 w9 w6 m7 m8 m5 w0 ut uv hg hk wax1 wax2 wax3 q2 q0 y4
     ·have q4:=q2
      obtain ⟨q0,j0,j6,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q7 q0)
   ·rcases nu with q2|q2
    ·have q3:=q2
     obtain ⟨q4,j1,j9,j4⟩:=mixCell
     exact FQ.g19 _k11 2 w7 w3 w9 w4 m1 m7 m8 m5 w0 t7 av hg hk wax1 wax2 wax3 q2 q4 j4
    ·rcases nearDiv53 nuq with q3|⟨q3,q7⟩
     ·have q4:=q2
      obtain ⟨q0,j0,j6,y4⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (15) with q8|q8
      ·rcases step53 k (9) with j3|j3
       ·exact False.elim (FQ.f8 _k5 2 w4 w6 m7 m8 hk q2 q3 j3)
       ·rcases h.cash67 with j5|⟨j5,y5⟩
        ·exact FQ.g18 _k9 24 w7 w3 m5 w0 ut ie hk j2 wax1 wax2 wax3 q2 q3 y4 q8 j3 j5
        ·exact FQ.g19 _k11 3 w7 w3 w6 m5 w0 av hk j2 wax1 wax2 wax3 q2 q3 y4 q8 j3 j5 y5
      ·rcases step53 k (10) with j3|j3
       ·exact FQ.g17 _k8 25 w7 w4 m7 m8 m5 w0 um ut ie hk j2 wax1 wax2 wax3 y4 q8 j3
       ·rcases h.fix with j5|⟨j5,y5,o7⟩
        ·exact FQ.g17 _k8 26 w7 w9 m7 m8 m5 w0 ut uv ie hk j2 wax1 wax2 wax3 y4 q8 j5
        ·exact FQ.g18 _k9 25 w7 h.q.he.1 w9 m5 w0 um av hk j2 wax1 wax2 wax3 y4 q8 j3 y5 o7
     ·have q4:=q2
      obtain ⟨q0,j0,j6,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q7 q0)
   ·rcases nu with q2|q2
    ·have q3:=q2
     obtain ⟨q4,j1,j9⟩:=mixCell
     exact FQ.g19 _k11 4 w7 w9 m7 m8 m5 w0 t7 un av ur ue hs rv lmu xmu j2 wax2 q2 j9
    ·have q3:=q2
     obtain ⟨q4,j1,j9⟩:=mixCell
     exact FQ.g17 _k8 27 w7 w9 m5 w0 t7 ut ur ue hk hs rv j2 wax0 wax1 wax2 j9
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q3|q3
    ·exact FQ.g20 _k12 0 w3 w9 w4 m1 m7 m8 m5 w0 t7 av cm hs hX lmu2 xmu2 j2 y2 y q2 q3
    ·exact FQ.g20 _k12 1 w3 w9 w4 m1 m7 m8 m5 w0 t7 av ue cm hs lmu2 xmu2 j2 y2 y q2 q3
   ·rcases nearDiv53 nuq2 with q3|⟨q3,q7⟩
    ·rcases nu with q4|q4
     ·exact FQ.g20 _k12 2 w3 w9 m1 m5 w0 un ut av cm hk hs lmu xmu j2 y2 y q2 q3 q4
     ·exact FQ.g19 _k11 5 w3 m5 w0 un ut uv cm ie hk hs lmu2 xmu2 j2 y2 y q2 q3 q4
    ·rcases nu with q4|q4
     ·exact FQ.g20 _k12 3 w3 w9 w4 m1 m7 m8 m5 w0 t7 av ue cm hk lmu xmu j2 y2 y q7 q4
     ·rcases h.bucket hg with q0|⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0⟩
      ·exact False.elim (FQ.f1 _k0 2 j2 q0)
      ·exact FQ.g19 _k11 6 w9 m5 w0 t7 ut ur ue hk hs rv xmu2 j2 y2 y q3 q7 q4 j0
      ·exact FQ.g19 _k11 7 w9 m5 w0 t7 ut ur ue hk hs rv xmu2 y2 y q3 q7 q4 q0 j0
      ·exact FQ.g19 _k11 8 w9 m5 w0 ut ur ue cm hk hs rv xmu y2 y q2 q3 q7 q4 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w0:=h.pay.pos;have w3:=h.q.he.2;have w4:=h.q.hv.1;have w6:=h.q.hv.2;have w7:=h.q.hc;have w8:=h.q.hL;have w9:=h.q.hi;have m1:=h.q.ha;have m2:=h.q.hX;have m5:=h.cz;have m7:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,o3⟩|⟨j2,o3⟩|⟨j2,o3⟩
  ·have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainY j2)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k5 3 w4 w6 m1 m7 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k5 4 w4 w6 m1 m7 h.so hg hw high.eq wax0)
   ·obtain ⟨q2,q5,q9⟩:=mixCell
    exact FQ.g18 _k9 26 w7 m2 w3 w4 m1 m7 m5 w0 t7 av hg la hw high.eq wax0 wax1 wax2 q9
   ·obtain ⟨q2,q5⟩:=mixCell
    exact FQ.g18 _k9 27 w7 w8 m2 w3 w9 w4 m1 m7 m5 w0 t7 av hg la high.eq wax0 wax1 q5
   ·obtain ⟨q2,q5,q9,j8⟩:=mixCell
    exact FQ.g18 _k9 28 w7 w3 w9 w4 m1 m7 m5 w0 t7 av hg la high.eq wax0 wax1 wax2 wax3 j8
   ·obtain ⟨q2,q5,q9⟩:=mixCell
    exact FQ.g18 _k9 29 w7 w8 w3 w9 w4 m7 m5 w0 t7 un av hg la high.eq wax0 wax1 wax2 q9
   ·obtain ⟨q2,q5,q9,_⟩:=mixCell
    rcases h.mains60 high with ⟨q3,q7⟩|⟨q3,q7,j7,y8⟩|⟨q3,q7,j7,y8⟩|⟨q3,q7,j7,y8,t1⟩|⟨q3,q7,j7,y8,t1⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 0 q3 q4)
     ·exact FQ.g18 _k9 30 w7 m2 h.q.he.1 w9 w4 m5 av lm high.eq high.w2 j2 wax0 wax1 wax2 q9 q7 j1
    ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
     ·exact False.elim (FQ.f6 _k4 1 w3 w4 w6 m1 hg lm q4)
     ·rcases h.vCases with q0|⟨q0,j0,j6,y4,t0,t2⟩
      ·rcases step53 r (42) with q8|q8
       ·exact False.elim (FQ.f5 _k3 0 m1 hg high.eq q7 q4 q8)
       ·rcases step53 p (158) with j3|j3
        ·exact FQ.g18 _k9 31 w7 m2 w3 w4 w6 m5 ut high.eq j2 wax0 wax1 wax2 q9 q3 q7 y8 j3
        ·rcases step53 i (0) with j5|j5
         ·exact FQ.g18 _k10 0 w7 m2 m5 ut lm high.eq j2 wax0 wax1 wax2 q9 q3 j7 y8 q0 q8 j5
         ·exact FQ.g18 _k10 1 w7 m2 w3 m5 ut high.eq j2 wax0 wax1 wax2 q9 q3 q7 q0 q8 j3 j5
      ·exact FQ.g18 _k10 2 w7 m2 w3 w6 m5 t7 high.eq high.w2 j2 wax0 wax1 wax2 q9 y8 q0 j0 t2
    ·rcases h.vCases with q4|⟨q4,j1,j9,j4,o9,t6⟩
     ·rcases step53 i (0) with q0|q0
      ·exact FQ.g18 _k10 3 w7 m2 w3 m1 m5 ut lm high.eq j2 wax0 wax1 wax2 q9 q3 y8 q4 q0
      ·exact False.elim (FQ.f3 _k2 18 w3 q7 q4 q0)
     ·exact False.elim (FQ.f6 _k4 2 w3 w9 high.w2 j7 q4 j1)
    ·exact FQ.g18 _k10 4 w7 m2 w4 w6 m5 ut ie lm high.eq j2 wax0 wax1 wax2 q9 q3 q7 y8
    ·exact FQ.g18 _k10 5 w7 m2 w3 w4 m5 ut ie lm high.eq j2 wax0 wax1 wax2 q9 q3 q7 y8
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,q9,j8⟩|⟨q2,q5,q9,j8⟩|⟨q2,q5,q9,j8,o1⟩|⟨q2,q5,q9,j8,o1⟩
     ·rcases h.cash67 with q3|⟨q3,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q2 q3)
      ·obtain ⟨q4,j1⟩:=mixCell
       exact FQ.g18 _k10 6 w7 w8 m2 h.q.he.1 w9 w4 m5 av lm high.eq high.w2 j2 wax0 y7 q5 q7 j1
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 7 w7 w8 m2 w3 w6 m1 m5 ut high.eq j2 wax0 y7 q2 q5 q9 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 8 w7 w8 m2 w3 m5 ut ie lm high.eq high.w2 high.w5 j2 wax0 y7 q2 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 9 w7 w8 m2 w4 w6 m5 ut ie lm high.eq j2 wax0 y7 q2 q5 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 10 w7 w8 m2 w3 w4 m5 ut ie lm high.eq j2 wax0 y7 q2 q5 j8 q7
    ·rcases h.mains60 high with ⟨q2,q5⟩|⟨q2,q5,q9,j8⟩|⟨q2,q5,q9,j8⟩|⟨q2,q5,q9,j8,o1⟩|⟨q2,q5,q9,j8,o1⟩
     ·rcases h.cash67 with q3|⟨q3,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q2 q3)
      ·obtain ⟨q4,j1⟩:=mixCell
       exact FQ.g18 _k10 11 w7 w8 m2 h.q.he.1 w9 w4 m5 av lm high.eq high.w2 j2 wax1 ge8 q5 q7 j1
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 12 w7 w8 m2 w3 w6 m1 m5 ut high.eq j2 wax1 ge8 q2 q5 q9 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 13 w7 w8 m2 w3 m5 ut ie lm high.eq high.w2 high.w5 j2 wax1 ge8 q2 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 14 w7 w8 m2 w4 w6 m5 ut ie lm high.eq j2 wax1 ge8 q2 q5 j8 q7
     ·obtain ⟨q3,q7⟩:=mixCell
      exact FQ.g18 _k10 15 w7 w8 m2 w3 w4 m5 ut ie lm high.eq j2 wax1 ge8 q2 q5 j8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k10 16 w8 m2 w3 w9 m1 m7 m5 w0 t7 un av lm la high.eq j2 o3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k10 17 w8 m2 w3 w9 m1 m7 m5 w0 t7 un av lm la high.eq j2 o3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k10 18 w8 m2 w3 w9 m1 m7 m5 w0 t7 un av lm la high.eq j2 o3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

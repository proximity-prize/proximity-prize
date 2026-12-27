import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsStationaryP64Fit65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F906_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ht:=a (a (a (a (a (a (a (m 276216666 (s v0 v1)) (m 88108458 v1)) (m (-134840195) v2)) (m 32258905 v3)) (m 35161792 (s v4 v5))) (m (-67420097) v6)) (m (-23000984) (s v7 v5))) (m 3691220 v8)
def hu:=m 4 (a (s v3 v4) v7)
def hv:=a (a (a (a (a (a (a (m 35266273 (s v0 v1)) (m 2633261 v1)) (m (-30632811) v2)) (m 7575410 v3)) (m 7741595 (s v4 v5))) (m (-15316406) v6)) (m (-5080118) (s v7 v5))) (m 616732 v8)
def hw:=m 2 (k 64)
def hx:=m 5000000000 v9
def hy:=m 3 (k 64)
def hz:=m (-2) (k 64)
def hA:=s v4 v6
def hB:=a z0 z1
def hC:=a (a ht (m 32970528 v6)) hx
def hD:=s (a (m 3 v6) v2) (m 2 v0)
def hE:=s v2 v3
def hF:=m 4 (k 64)
def hG:=s (m 2 v3) v7
def hH:=m 1588746 v12
def hI:=m 1519686 v13
def hJ:=m 328127 v11
def hK:=m 2 v15
def hL:=s (a (a (s (m 2 v4) v7) z1) v6) v14
def hM:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def M:=T (a (a (a (a (a hv hx) (m 828468 v10)) (m 103768 v11)) (m 176691 v12)) (m 426684 v13)) z0
def e:=L z0 v8
def b:=L v1 v0
def h:=L (a (s (m 4 v2) (m 3 v0)) v1) hG
def c:=L z0 v10
def de:=L v6 v4
def g:=L z0 v5
def b5:=L (a (a v6 v0) v2) z1
def cD:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bw:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bR:=E (a (s v3 v4) v7) z0
def o:=L z0 v11
def V:=L z0 v12
def ci:=L z0 v13
def cR:=L (k 2) v9
def cz:=L z0 v6
def x:=L z0 v2
def ca:=L z0 v4
def r:=L z0 v9
def d:=L (m 2 v5) v9
def fE:=L v3 (n z1)
def j:=L z0 v0
def gC:=L v4 z0
def eU:=L (a (n z1) z1) v3
def fN:=L v14 (a z1 (s v14 v15))
def eV:=L v3 (s v14 (m 2 v7))
def ea:=L hB v4
def y:=L v2 z0
def fT:=L (s v14 v15) (m 2 z0)
def q:=L (a v0 v2) z1
def eX:=L v6 z0
def h8:=L hB v6
def N:=E v2 z1
def bf:=E v14 z1
def U:=L v5 z0
def eY:=E v6 z0
def h9:=L (k 2) v4
def fU:=L (a (s v14 (m 2 v7)) z1) v3
def fV:=L (a v4 (m 2 v7)) (m 2 v14)
def dd:=L (k 64) v10
def bv:=L (m 0 (k 64)) v13
def l:=L (n (k 64)) v11
def i:=L hz v12
def eb:=E hu (k 64)
def ec:=L (m (-3) (k 64)) v13
def fW:=L hw hu
def z:=L (m (-6) (k 64)) v13
def f:=L v6 z1
def cS:=L z0 (a (a v3 v7) v0)
def ed:=E hu (n (k 64))
def J:=L (n (k 64)) v12
def w:=L hz v13
def bC:=L z0 v1
def ha:=L (a (a v4 v0) v1) z1
def hb:=L z0 (a (a v2 v5) v0)
def hc:=L (m 4 (a hE v5)) hz
def hd:=L (s v3 v4) (m 2 (k 15))
def bb:=L (a (m (-6) (k 64)) (m 1 hu)) v13
def he:=L hu (m 64 (n (k 3)))
def hf:=L v5 (a v3 v0)
def cT:=L hu hz
def ee:=L (m 2 (a (k 15) z1)) hA
def eZ:=L (n v0) v3
def fX:=L (m 64 (a (n (k 3)) z1)) hu
def f0:=L v7 z0
def dw:=L hB v7
def f1:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v5)
def hg:=L (a (a v4 v0) v2) z1
def hh:=L hB v5
def hi:=L v3 z0
def hj:=L hB v3
def hk:=L (k 4) hG
def hl:=L z0 v7
def hm:=L (m 4 (a (s v1 v2) v4)) hz
def hn:=E v0 z1
def ho:=E v3 z0
def hp:=L v0 (a v1 v4)
def hq:=L hE (m 2 (k 16))
def f2:=L (m 2 v2) (a v3 v0)
def hr:=L v7 (n z1)
def hs:=L (m 2 (a (k 16) z1)) hA
def b6:=T (a (a (a (a (a (a (a hv (m 11450859 v6)) hx) (m (-3505199) v14)) (m 828468 v10)) (m 103768 v11)) (m 176691 v12)) (m 426684 v13)) z0
def B:=L (a v2 v5) z1
def cb:=L (s v14 (k 64)) v8
def bT:=L (k 64) v14
def dx:=L (s (m 2 v14) v0) v4
def A:=T (a (a (a (a (a (a (a hv (m 11450859 v6)) hx) (m (-3505199) v15)) (m 828468 v10)) (m 103768 v11)) (m 176691 v12)) (m 426684 v13)) z0
def bm:=L z0 v14
def ck:=L (s v15 (k 64)) v8
def b0:=L (k 64) v15
def fY:=L hu z0
def bU:=L (a hK v14) (a v7 v4)
def f3:=L hu (k 64)
def bn:=E hu hw
def bg:=L (a v0 v2) v6
def fZ:=L v6 (s (a (s (s (a hG (m 4 v0)) (m 4 v2)) v1) v4) v7)
def f4:=L (a (k 64) v6) v4
def f5:=L v7 v4
def b8:=E v14 (k 64)
def cc:=E v15 hw
def bY:=E v8 v15
def b9:=E v15 hy
def ba:=L hK (m 3 v8)
def f9:=L hF v15
def e1:=L hF v8
def e2:=L (k 64) v4
def g0:=E (m 4 (a (s v0 v1) v2)) hw
def g1:=L (a (m 2 v4) v3) (a v2 v1)
def eB:=E v3 z1
def eC:=L (k 4) (s (m 2 v0) v2)
def g2:=L v1 (k 65)
def fa:=L v1 z1
def g3:=L (a (k 65) z1) v0
def g4:=L (s v0 v1) (m 2 (k 32))
def g5:=L (m 2 (a (k 32) z1)) hA
def eD:=L v14 v4
def fb:=L hy hu
def bB:=E v3 (s v4 v7)
def fc:=L v16 (k 64)
def e3:=L (m (-4) (k 64)) v13
def cw:=L (m 4 (s (s (a v14 hK) v7) v4)) v16
def bS:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fd:=L v15 (k 64)
def cx:=L (s (m 4 v14) (m 2 (a v4 v0))) v15
def fe:=L v16 hw
def cy:=L hw v11
def e4:=L (m 1 (k 64)) v13
def ff:=L v15 hw
def fg:=L v16 hy
def e5:=L (k 64) v12
def bZ:=L (m 6 (k 64)) v13
def fh:=L v15 hy
def g6:=L (s (s (m 2 v5) v3) (m 6 v0)) (m 4 v2)
def g7:=L v4 v3
def eE:=L (a v0 v1) v4
def fi:=E v2 (s v3 v5)
def fj:=L v5 z1
def g8:=L v2 (n z1)
def d8:=L hF v11
def d9:=L hy v12
def g9:=L (a z1 z1) v7
def ga:=L (k 2) v0
def gb:=L (s v0 v1) (m 2 z0)
def fk:=L (m 2 hB) hA
def gc:=L (s v16 (k 64)) v11
def fl:=L (s v16 hw) v12
def fm:=L hw v15
def fo:=L (a hz (m 2 v16)) v13
def fp:=L (m 2 v2) v4
def fq:=L (s v15 (k 64)) v11
def fr:=L (s v15 hw) v12
def fs:=L hw v14
def ft:=L (a hz hK) v13
def fu:=L (k 64) v7
def fv:=L (a v4 z1) v5
def fw:=E v5 (s (a (m 2 v7) v6) v4)
def gd:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def gf:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def bc:=L (a v6 v1) (a (a (s (s (a hG (m 3 v0)) (m 4 v2)) v1) v14) v0)
def fx:=L (a v4 z1) v7
def t:=E v7 (s (a hK v14) v4)
def fy:=E hu hy
def gg:=L v7 (k 77)
def fz:=E v2 (s (a (m 2 v4) v3) v1)
def fA:=E (m 4 (a (s v0 v1) v2)) hF
def fB:=L v1 (k 52)
def bt:=E v15 (k 64)
def da:=E hu hF
def eF:=L (a (k 52) z1) v4
def gh:=L (a (k 77) z1) v7
def e6:=E hu (m 5 (k 64))
def bd:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cA:=L (m 5 v7) (a (a (s (a (m 4 v14) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eG:=E hu (m 6 (k 64))
def cj:=L (m 7 (k 64)) hu
def db:=L v3 z1
def dc:=L (a v0 v1) z1
def gi:=L (k 64) v5
def fC:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def gj:=L hE (m 2 (k 20))
def gk:=L z0 v3
def gl:=E v2 (s (a (m 2 v4) v3) v0)
def gm:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def gn:=L (m 2 (a (k 20) z1)) (s v0 v1)
def go:=L v0 (k 42)
def gp:=L v14 z0
def fD:=L (a (k 42) z1) v4
def eH:=L z0 (s (a (s (m 2 v4) v7) v6) v14)
def eI:=L hD hL
def gq:=L hB v14
def cB:=G (m 2 (s (m 3 v4) hK)) (a (m 3 (s v14 v0)) v6)
def eJ:=L (k 2) hD
def eK:=L v1 z0
def gr:=L (k 2) (s (a (m 3 v3) v2) (m 2 v0))
def gs:=L hB v1
def e7:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def gu:=L hM (s (a (m 3 v3) v1) (m 2 v0))
def du:=E v1 z1
def e8:=E v5 z1
def gv:=L v5 (a z1 (s v5 v6))
def eL:=L (a v0 v1) v3
def gw:=G (m 2 (s (m 3 v2) (m 2 v7))) (a (m 3 (s v5 v0)) v3)
def gx:=E v4 (s (a (m 2 v7) v5) v2)
def eM:=L hM z0
def gy:=L (s v5 v6) (m 2 z0)
def fF:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def fG:=E v5 (s (a (m 2 v7) v6) v3)
def fH:=E v7 (k 64)
def fI:=L (m 7 (k 64)) (m 4 (a hE v5))
def gz:=L v2 (k 68)
def eN:=E hu (m 7 (k 64))
def eO:=L hL z0
def gA:=L hD z1
def gB:=L (a (k 68) z1) v3
def fJ:=L (m 8 (k 64)) hu
def eP:=L hu (m 9 (k 64))
def eQ:=E hu (m 10 (k 64))
def eR:=L (m 11 (k 64)) hu
def fK:=L hu (m 15 (k 64))
def be:=L (a v2 (m 3 v5)) v14
def bu:=E hu (m 16 (k 64))
def gD:=E v5 hy
def gE:=L hE (m 2 (k 63))
def dv:=L (m 2 (a (k 63) z1)) hA
def e9:=E v4 (s (a (m 2 v6) v5) v2)
def gF:=E v6 hy
def gG:=L hE hw
def fL:=L (m 2 (a (k 64) z1)) hA
def eS:=E v14 hy
def eT:=L (m 2 v14) (m 3 v8)
def fM:=L (m 17 (k 64)) hu
def cC:=T (a (a (a (a (a ht hx) (m 20 v10)) hJ) hH) hI) z0
def W:=T (a (a (a (a (a hC (m (-15196810) v14)) (m 20 v10)) hJ) hH) hI) z0
def D:=T (a (a (a (a (a hC (m (-15196810) v15)) (m 20 v10)) hJ) hH) hI) z0
def gH:=L v4 (k 65)
def gI:=L (a (k 65) z1) v4
def gJ:=L (k 4) (s (m 2 v2) v5)
def gK:=L (m 2 hB) (s v3 v4)
def gL:=L v2 (k 2)
def gM:=L (a (k 2) z1) v3
def gN:=L hA (m 2 (k 25))
def gO:=L v4 (k 52)
def gP:=L (m 2 (a (k 25) z1)) hA
def gQ:=L hA (m 2 (k 22))
def fO:=L (m 2 (a (k 22) z1)) hA
def fP:=L (k 64) v6
def fQ:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def gR:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def gS:=L v2 (k 42)
def gT:=L v3 (k 69)
def gU:=T (a (a (a (a (a hC (m (-15196810) v16)) (m 20 v10)) hJ) hH) hI) z0
def gV:=L z0 (s v14 v15)
def gW:=L (s v14 v15) v14
def gX:=E v7 (s (a (m 2 v16) v14) v4)
def gY:=E v16 (k 64)
def fR:=L (a (k 69) z1) v3
def gZ:=L hE (m 2 (k 21))
def h0:=L (m 2 (a (k 21) z1)) hA
def h1:=L v4 z1
def h2:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def h3:=L v2 (k 69)
def h4:=E v14 hw
def h5:=E v8 v14
def eW:=L v14 z1
def h6:=L v4 (k 128)
def h7:=L (a (k 128) z1) v4
def fS:=L (k 2) v14
def I:Int:=20639959
def b1:Int:=1060146
def b2:Int:=2560104
def b3:Int:=4970808
def b4:Int:=622608
def b7:Int:=14764880
def bh:Int:=1233464
def bi:Int:=20000000000
def bj:Int:=30000000000
def bk:Int:=3700392
def bl:Int:=5000000000
def bo:Int:=18236232
def bp:Int:=19064952
def bq:Int:=25311056
def br:Int:=3937524
def bs:Int:=60000000000
def bx:Int:=1312508
def bz:Int:=6078744
def bA:Int:=6354984
def bD:Int:=100000000000
def bE:Int:=1519686
def bF:Int:=1588746
def bG:Int:=1656936
def bH:Int:=207536
def bI:Int:=2133420
def bJ:Int:=25000000000
def bK:Int:=328127
def bL:Int:=353382
def bM:Int:=3691220
def bN:Int:=4142340
def bO:Int:=518840
def bP:Int:=853368
def bQ:Int:=883455
def bV:Int:=10000000000
def bW:Int:=2257298496
def bX:Int:=4517004
def cd:=-20639959
def ce:Int:=221039556
def cf:Int:=3083660
def cg:Int:=5322954
def ch:Int:=65266024
def cl:Int:=195798072
def cm:Int:=19994677046
def cn:Int:=27972533
def co:Int:=30580771
def cp:Int:=366945272
def cq:Int:=366969252
def cr:Int:=44294640
def cs:Int:=4581021
def ct:Int:=490722344
def cu:Int:=663118668
def cv:Int:=73824400
def cE:Int:=135192527
def cF:Int:=1504838
def cG:Int:=19327735
def cH:Int:=201224636868
def cI:Int:=2466928
def cJ:Int:=30393720
def cK:Int:=42778761
def cL:Int:=49986692615
def cM:Int:=6562540
def cN:Int:=688991380
def cO:Int:=82559836
def cP:Int:=91742313
def cQ:Int:=9997338523
def cU:Int:=11363115
def cV:Int:=15968862
def cW:Int:=1706736
def cX:Int:=188108208
def cY:Int:=23193282
def cZ:Int:=2661477
def d0:Int:=29992015569
def d1:Int:=31774920
def d2:Int:=32258905
def d3:Int:=3313872
def d4:Int:=41279918
def d5:Int:=415072
def d6:Int:=706764
def d7:Int:=752432832
def df:=-26837583
def dg:=-3083660
def dh:=-96776715
def di:Int:=103768
def dj:Int:=170487016
def dk:Int:=176691
def dl:Int:=19988102
def dm:Int:=426684
def dn:Int:=6034859
def dp:Int:=6080404
def dq:Int:=61265624
def dr:Int:=616732
def ds:Int:=7984431
def dt:Int:=828468
def dy:=-32258905
def dz:Int:=114552568
def dA:Int:=1245216
def dB:Int:=1280052
def dC:Int:=130532048
def dD:Int:=13307385
def dE:Int:=145929696
def dF:Int:=1472167032
def dG:Int:=15000000000
def dH:Int:=1850196
def dI:Int:=2120292
def dJ:Int:=244641372
def dK:Int:=2485404
def dL:Int:=2584826
def dM:Int:=3205180
def dN:Int:=3271441816
def dO:Int:=34449569
def dP:Int:=5120208
def dQ:Int:=527154368
def dR:Int:=540770108
def dS:Int:=61007398
def dT:Int:=678752980
def dU:Int:=72964848
def dV:Int:=73679852
def dW:Int:=7382440
def dX:Int:=780724472
def dY:Int:=9401024
def dZ:Int:=96776715
def e0:Int:=9941616
def ef:=-1504838
def eg:=-77429089
def eh:Int:=111890132
def ei:Int:=122531244
def ej:Int:=131394276
def ek:Int:=134840195
def el:Int:=137798276
def em:Int:=169688245
def en:Int:=171115044
def eo:Int:=199946770460
def ep:Int:=205074128
def er:Int:=232127858
def es:Int:=240998504
def et:Int:=394182828
def eu:Int:=39951356768
def ev:Int:=413394828
def ew:Int:=430002304
def ey:Int:=59927035152
def ez:Int:=75000000000
def eA:Int:=9987839192
def f6:=-366969252
def f7:Int:=119968062276
def f8:Int:=120543641212
@[reducible] def c0:List FQ.C:=[p [fa,g3,g4] [1,1,1],p [fa,ga,gb] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [db,b,gr,y,gs] [3,2,1,1,2]]
@[reducible] def c2:List FQ.C:=[p [hm,hn,ho,hp,hq] [1,-4,4,4,4],p [e2,g0,g1,eB,eC,g2] [12,1,6,-6,2,10],p [e2,fz,fA,eB,eC,fB] [12,-6,1,-6,2,10],p [gk,e2,gl,gm,gn,go] [2,2,-1,1,1,4],p [e2,fz,fA,fB,eB,eC] [12,-6,1,10,-6,2]]
@[reducible] def c3:List FQ.C:=[p [bC,ha,hb,hc,hd] [4,4,4,1,4],p [x,bC,f1,hg,hh,hi,ea] [7,1,1,3,1,2,3],p [bC,g6,g7,eE,fi,fj,g8] [6,1,6,6,-7,5,11],p [db,bC,dc,ca,gi,fC,gj] [5,3,3,3,4,1,6],p [db,j,e7,gu,du,e8] [2,1,1,1,-3,1],p [eL,e7,eM,du,e8] [1,1,1,-5,1],p [db,bC,dc,ca,fC,gD,gE] [5,3,3,3,1,-4,6],p [j,eE,fi,du,gJ,gK,gL] [1,1,-1,-1,1,1,3]]
@[reducible] def c4:List FQ.C:=[p [db,dc,e9,e7,gF,du,e8,gG] [3,1,-1,1,-2,-5,-1,3],p [bC,dc,g,fP,fQ,e9,gR,gS] [3,3,5,6,1,-1,1,9],p [db,dc,fP,e9,e7,du,e8,gZ] [3,1,2,-1,1,-5,-1,3],p [bC,eL,fQ,e9,fj,eM] [3,3,1,2,1,2]]
@[reducible] def c5:List FQ.C:=[p [x,q,cz,bC,f1,fu,fv,fw,gd] [14,6,1,2,2,2,5,-1,1],p [x,q,cz,bC,f1,fu,fv,fw,gf] [14,6,1,2,2,2,5,-1,1],p [bC,gv,eL,gw,gx,eM,gy] [3,1,3,1,2,2,1],p [bC,dc,eE,fF,fG,fH,fI,gz] [12,8,4,4,12,8,3,12],p [h1,fF,fG,fH,fI,h2,eK,h3] [14,4,12,8,3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [M,e,b,h,c,de,g,b5,cD,bw,bR,o,V,ci,cR] [3,dH,87876170,10022866,dK,10023766,7982631,20043935,7983531,7897986,-2680498,311304,530073,dB,dG],p [M,e,cz,x,ca,h,c,r,d,b5,bR,o,V,ci,fE] [2,bh,94632714,325064000,70588978,ch,bG,cQ,cZ,125265526,-55105788,bH,bL,bP,dj],p [M,e,j,b,c,r,de,g,cD,bR,o,V,ci,gC,eU] [2,bh,5266522,ch,bG,bV,1,55942668,30632811,10160236,bH,bL,bP,25309858,bq],p [M,e,q,b,h,c,r,d,bR,o,V,ci,ea,y,eX] [6,bk,34822546,dj,bq,b3,d0,ds,5169652,b4,b1,b2,d4,47730096,91898436],p [M,e,x,b,c,r,d,b5,bw,bR,o,V,ci,ea,h8] [2,bh,dY,ch,bG,cQ,cZ,20044534,bq,-15150820,bH,bL,bP,cg,14722778],p [M,e,b,h,de,g,d,b5,cD,bw,bR,o,V,dd,bv] [3,dH,87876170,10022866,10023766,30007982631,dG,20043935,7983531,7897986,-2680498,311304,530073,dK,dB],p [M,e,l,i,x,q,ca,b,c,g,d,b5,bw,eb,ec] [2,bh,bH,bL,dY,14722778,cg,ch,bG,cm,bV,5321756,bq,-3787705,bP],p [M,e,l,i,x,q,ca,b,g,d,b5,bw,eb,dd,bv] [2,bh,bH,bL,dY,14722778,cg,ch,cm,bV,5321756,bq,-3787705,bG,bP],p [M,e,l,i,x,q,ca,b,c,g,d,b5,bw,fW,z] [2,bh,bH,bL,dY,14722778,cg,ch,bG,cm,bV,5321756,bq,3787705,bP],p [M,e,l,f,j,b,h,c,g,d,b5,cS,ed,J,w] [12,7400784,dA,18691588,12900356,340974032,50622112,e0,f7,bs,165105284,cO,23224785,dI,dP],p [M,e,l,i,f,j,b,h,g,d,b5,cS,ed,dd,bv] [12,7400784,dA,dI,18691588,12900356,340974032,50622112,f7,bs,165105284,cO,23224785,e0,dP],p [M,e,l,i,f,b,h,c,g,d,b5,cS,bb,y,he] [12,7400784,dA,dI,31591944,340974032,50622112,e0,f7,bs,152204928,cO,dP,12900356,18104577],p [M,e,l,i,f,b,h,c,hf,b5,cT,bb,ee,y,cR] [12,7400784,dA,dI,31591944,351619940,39976204,e0,31937724,80291000,126095,dP,71913928,127397916,bs],p [M,e,l,i,j,eZ,b,c,r,d,bb,ee,y,fX,f0] [4,cI,d5,d6,10530648,2396,dC,d3,cm,cg,cW,dq,ei,9281547,50619716],p [M,e,l,i,j,b,c,r,d,cS,bb,ee,y,fX,f0] [4,cI,d5,d6,10530648,dC,d3,cm,cg,2396,cW,dq,ei,9281547,50622112],p [M,e,l,i,x,q,h,c,r,d,bb,ee,dw,eX,fE] [2,bh,bH,bL,325064000,125265526,ch,bG,cQ,cZ,bP,12069718,58519260,18563094,111967756],p [M,e,l,i,b,h,c,r,d,cT,bb,y,dw,eX,eU] [4,cI,d5,d6,125265526,5266522,d3,cm,cg,dn,cW,101465156,15912430,dq,50734976],p [M,e,l,i,f,j,b,c,r,d,cT,bb,y,dw,hj] [4,cI,d5,d6,dq,10533044,dC,d3,cm,cg,dn,cW,ei,10645908,61268020],p [M,e,l,i,j,b,c,r,cT,bb,N,hk,U,eY,hl] [4,cI,d5,d6,10533044,dC,d3,bi,dn,cW,ei,30634010,10645908,dq,d4],p [M,e,l,i,q,b,c,r,f2,bb,N,U,eY,hr,hs] [1,dr,di,dk,6648885,32633012,dt,bl,9282146,dm,5419634,cZ,9281547,3373382,dn],p [cC,e,j,x,b,c,g,d,cD,bw,f2,bR,o,V,ci] [1,bM,32848569,1199,cX,20,10012160808,bl,12160808,55259289,600,-32258305,bK,bF,bE],p [cC,e,j,x,b,g,d,cD,bw,f2,bR,o,V,dd,bv] [1,bM,32848569,1199,cX,10012160808,bl,12160808,55259289,600,-32258305,bK,bF,20,bE],p [cC,e,l,i,cz,j,ca,b,c,g,d,cD,bw,eb,ec] [4,b7,bx,bA,2,ej,2398,d7,80,40048638436,bi,48640834,ce,dy,bz],p [cC,e,l,i,cz,j,ca,b,g,d,cD,bw,eb,dd,bv] [4,b7,bx,bA,2,ej,2398,d7,40048638436,bi,48640834,ce,dy,80,bz],p [cC,e,l,i,cz,j,ca,b,c,g,d,cD,bw,fW,z] [4,b7,bx,bA,2,ej,2398,d7,80,40048638436,bi,48640834,ce,d2,bz],p [cC,e,l,f,j,b,h,c,g,d,b5,cS,ed,J,w] [1,bM,bK,6259754,81848104,em,18419963,20,eA,bl,61160343,co,8790448,bF,bE],p [cC,e,l,i,f,j,b,h,g,d,b5,cS,ed,dd,bv] [1,bM,bK,bF,6259754,81848104,em,18419963,eA,bl,61160343,co,8790448,20,bE],p [cC,e,l,i,f,j,b,h,c,g,d,b5,cS,cT,bb] [1,bM,bK,bF,6259754,81848104,em,18419963,20,eA,bl,61160343,co,7270762,bE]]
@[reducible] def c7:List FQ.C:=[p [M,e,j,b,c,r,bR,o,V,ci,eV,N,bf,U,eY,h9] [1,dr,2633261,32633012,dt,bl,-20230938,di,dk,dm,12655528,30632811,12655528,cZ,15316406,cn],p [M,e,cz,b,h,c,r,d,b5,bw,bR,o,V,ci,fU,fV] [6,bk,6564238,186397048,dY,b3,d0,ds,50732578,47730096,24089360,b4,b1,b2,50739772,25369886],p [M,e,l,i,f,b,h,c,r,d,b5,cT,bb,y,fU,fV] [6,bk,b4,b1,57075890,dj,bq,b3,d0,ds,34822546,19372268,b2,47730096,cO,d4],p [b6,l,i,f,q,eZ,b,h,c,g,d,B,cb,bT,bb,dx] [1,di,dk,3865547,12683744,2535382,29259630,3373382,dt,10001794062,bl,4455539,dr,9181251,dm,dn],p [b6,l,i,f,q,b,h,c,g,d,B,cb,bT,f3,z,dx] [6,b4,b1,cY,76102464,dj,bq,b3,59990481316,bj,6450178,bk,65229034,1292413,b2,d4],p [b6,i,f,q,b,h,c,g,d,B,cb,bT,bn,o,z,dx] [6,b1,cY,76102464,dj,bq,b3,59990481316,bj,6450178,bk,65229034,1292413,b4,b2,d4],p [b6,e,i,b,c,g,d,bg,fZ,f4,f5,bn,o,z,y,b8] [1,dr,dk,31203821,dt,cQ,bl,1654312,1429191,4090668,6938764,-1179257,di,dm,23261735,3505199],p [b6,e,i,q,b,h,c,r,bg,bn,o,z,N,U,b8,g5] [6,bk,b1,16735910,dj,bq,b3,bj,18086636,1292413,b4,b2,47730096,cV,21031194,d4],p [b6,l,i,f,j,b,c,g,d,B,cb,fZ,eD,f5,fb,z] [2,bH,bL,7277114,3904582,64812044,bG,20054126748,bV,59449702,bh,453980,5776934,23495136,3560715,bP],p [b6,e,b,h,c,de,g,d,bB,bS,b8,d8,d9,bZ,y,eU] [1,dr,31654063,978949,dt,3865547,cQ,bl,3425806,225121,3505199,di,dk,dm,25816531,9043318],p [b6,e,f,x,q,b,h,c,g,d,bB,b8,d8,d9,bZ,g9] [2,bh,7731094,25369886,25367488,49949019,15317005,bG,cm,bV,15483190,7010398,bH,bL,bP,I],p [b6,e,q,b,h,c,r,bg,bB,b8,d8,d9,bZ,N,U,fk] [3,dH,8367955,85243508,12655528,dK,dG,9043318,dL,10515597,311304,530073,dB,23865048,ds,I],p [b6,e,f,x,q,b,h,c,g,d,b8,da,o,J,w,gh] [4,cI,15462188,50739772,50734976,99898038,30634010,d3,39989354092,bi,14020796,7741595,d5,d6,cW,d4],p [b6,e,i,f,q,b,c,g,d,B,bd,cA,b8,eG,o,bv] [6,bk,b1,dM,60133602,cl,b3,60003842750,bj,19811612,25962913,9994051,dS,-11363115,b4,b2],p [b6,e,l,i,f,j,q,b,c,B,bd,cA,b8,cj,z,cR] [6,bk,b4,b1,dM,3842750,63976352,cl,b3,cV,25962913,9994051,dS,cU,b2,bj],p [b6,e,l,i,f,q,b,c,g,d,B,bd,cA,b8,z,fJ] [6,bk,b4,b1,dM,60133602,cl,b3,60003842750,bj,19811612,25962913,9994051,dS,b2,cU],p [b6,l,i,f,q,b,c,g,d,B,bd,cA,eS,eT,w,fM] [6,b4,b1,dM,60133602,cl,b3,60003842750,bj,19811612,25962913,9994051,58540470,bh,b2,cU],p [W,l,i,f,j,eZ,b,h,c,g,d,B,cb,bT,bb,dx] [1,bK,bF,dO,20687761,4493169,171185968,16922240,20,10054990427,bl,67151235,bM,46660506,bE,29083048],p [W,l,i,f,j,b,h,c,g,d,B,cb,eD,f4,f3,z] [4,bx,bA,61497552,ep,dT,dV,80,40195998140,bi,dJ,b7,46022360,76300724,cs,bz],p [W,i,f,j,b,h,c,g,d,B,cb,bT,bn,o,z,dx] [4,bA,el,82751044,dT,dV,80,40195998140,bi,dJ,b7,198623808,cs,bx,bz,122323084],p [W,l,i,f,j,b,c,g,d,B,cb,eD,f4,f5,fb,z] [4,bx,bA,135177404,352433832,d7,80,40490717548,bi,539360780,b7,46022360,2620872,ce,d2,bz],p [W,e,j,ca,b,c,de,g,d,bB,b8,d8,d9,bZ,y,f0] [1,bM,88108458,32971128,cX,20,dO,eA,bl,dy,15196810,bK,bF,bE,ek,55259889],p [W,e,f,x,bC,b,h,c,g,d,bS,b8,d8,d9,bZ,dw] [2,dW,68899138,2398,6213730,350171241,d2,40,19975678384,bV,35161792,30393620,656254,3177492,3039372,cP],p [W,e,f,j,b,c,r,bB,b8,d8,d9,bZ,N,U,fk,gM] [1,bM,22288761,88108458,cX,20,bl,23000984,15196810,bK,bF,bE,ek,12160808,12160808,55259889],p [W,e,j,b,h,c,g,d,b8,da,o,J,w,gO,y,gP] [4,b7,ep,dT,dV,80,eu,bi,60787240,cs,bx,bA,bz,15475192,dJ,el],p [W,e,f,j,b,h,c,g,d,b8,da,o,J,w,eF,y] [4,b7,el,ep,dT,dV,80,eu,bi,60787240,cs,bx,bA,bz,122323084,dJ],p [W,e,l,f,j,b,h,c,g,d,b8,e6,V,bv,fO,y] [4,b7,bx,15475192,ep,dT,dV,80,eu,bi,60787240,cs,bA,bz,122323084,dJ],p [W,e,l,i,f,j,q,b,c,B,bd,cA,b8,cj,z,cR] [12,cr,br,bp,es,937824040,543641212,bW,240,dE,er,86198162,dQ,dZ,bo,bs],p [W,e,l,i,f,j,b,c,g,d,B,bd,cA,b8,z,fJ] [12,cr,br,bp,es,et,bW,240,f8,bs,689570908,er,86198162,dQ,bo,dZ],p [W,l,i,f,j,b,c,g,d,B,bd,cA,h4,h5,w,eR] [12,br,bp,es,et,bW,240,f8,bs,689570908,er,86198162,482859728,-44294640,bo,dZ],p [W,j,x,b,c,r,d,bd,eS,eT,w,bu,o,J,dv,h6] [12,et,1034392332,bW,240,ey,dU,cu,152831960,b7,bo,dh,br,bp,ev,930583800],p [W,l,i,f,j,b,c,g,d,B,bd,cA,eS,eT,w,fM] [12,br,bp,es,et,bW,240,f8,bs,689570908,er,86198162,497624608,b7,bo,dZ]]
@[reducible] def c8:List FQ.C:=[p [M,e,b,c,r,d,fN,b5,bw,bR,o,V,ci,eV,ea,y,fT] [2,bh,ch,bG,cQ,cZ,7361389,12683145,17949667,-22512209,bH,bL,bP,7361389,20045732,12683143,7361389],p [M,e,l,i,x,q,h,c,r,d,fN,b5,cT,bb,eV,fT,dw] [4,cI,d5,d6,650128000,189265428,dC,d3,cm,cg,199796076,dq,dn,cW,199796076,199796076,dR],p [A,l,i,f,x,q,bm,b,h,c,g,d,ck,b0,fY,bb,bU] [5,bO,bQ,cG,cF,cK,I,cE,cn,bN,cL,bJ,cf,26837583,2383584,bI,I],p [A,l,i,f,x,q,bm,b,h,c,g,d,ck,b0,f3,z,bU] [5,bO,bQ,cG,cF,cK,I,cE,cn,bN,cL,bJ,cf,26837583,bX,bI,I],p [A,i,f,x,q,bm,b,h,c,g,d,bn,o,z,bU,cc,bY] [5,bQ,cG,cF,cK,I,cE,cn,bN,cL,bJ,bX,bO,bI,I,df,dg],p [A,i,f,x,q,bm,b,h,c,g,d,bn,o,z,bU,b9,ba] [15,2650365,57983205,4514514,128336283,61919877,405577581,83917599,12427020,149960077845,ez,13551012,1556520,6400260,61919877,eg,cf],p [A,i,f,x,q,bm,b,h,c,g,d,bn,o,z,bU,f9,e1] [5,bQ,cG,cF,cK,I,cE,cn,bN,cL,bJ,bX,bO,bI,I,23753923,cf],p [A,i,f,q,b,h,c,r,bn,o,z,bU,N,bf,U,cc,bY] [5,bQ,cG,cK,cE,cn,bN,bJ,bX,bO,bI,I,ef,cd,dD,df,dg],p [A,i,f,q,b,h,c,r,bn,o,z,bU,N,bf,U,b9,ba] [15,2650365,57983205,128336283,405577581,83917599,12427020,ez,13551012,1556520,6400260,61919877,-4514514,-61919877,39922155,eg,cf],p [A,i,f,q,b,h,c,r,bn,o,z,bU,N,bf,U,f9,e1] [5,bQ,cG,cK,cE,cn,bN,bJ,bX,bO,bI,I,ef,cd,dD,23753923,cf],p [b6,e,f,q,b,h,c,g,d,B,bT,bS,o,J,fd,e3,cx] [6,bk,cY,78687290,173071842,22726230,b3,59987896490,bj,3865352,61528642,dL,b4,b1,I,b2,I],p [b6,e,f,q,b,h,c,g,d,B,bT,bS,ff,cy,V,e4,cx] [6,bk,cY,78687290,173071842,22726230,b3,59987896490,bj,3865352,61528642,dL,I,b4,b1,b2,I],p [b6,e,f,q,b,h,c,g,d,B,bT,bS,fh,cy,e5,bZ,cx] [6,bk,cY,78687290,173071842,22726230,b3,59987896490,bj,3865352,61528642,dL,I,b4,b1,b2,I],p [b6,f,q,b,h,c,de,g,d,cb,bB,fp,fq,fr,fs,ft,cx] [3,6290687,24214235,85243508,12655528,dK,5305954,d0,dG,dH,dL,8531043,311304,530073,4940523,dB,3401481],p [A,e,i,x,q,h,c,g,d,b0,bg,bc,fx,t,bn,o,z] [3,dH,530073,275829066,93611463,27310058,dK,d0,dG,60073381,23697848,35294489,dz,-35294489,25620716,311304,dB],p [A,e,l,i,x,q,b,h,c,g,d,b0,bg,bc,t,fy,ec] [5,cf,bO,bQ,cF,41466537,dz,7332574,bN,cL,bJ,23753923,1312224,I,cd,bX,bI],p [A,e,f,q,bm,b,c,g,d,b0,bc,t,o,J,w,gg,y] [1,dr,77842,4942149,3953890,25057602,dt,cQ,bl,11977991,3787705,-7741595,di,dk,dm,9034008,10539842],p [A,e,f,j,b,c,r,t,bt,da,o,J,w,N,bf,U,eF] [2,bh,7731094,5266522,ch,bG,bV,bq,57632510,-3787705,bH,bL,bP,61265622,bq,cg,55945066],p [A,e,l,x,q,b,h,c,g,d,b0,bg,bc,t,e6,V,bv] [5,cf,bO,cF,41466537,dz,7332574,bN,cL,bJ,23753923,1312224,I,cd,bX,bQ,bI],p [A,e,l,i,f,j,b,c,r,d,t,bt,cj,z,y,gp,fD] [2,bh,bH,bL,7731094,5266522,ch,bG,cQ,cZ,bq,57632510,3787705,bP,61265622,bq,55945066],p [A,e,l,i,f,b,c,r,d,t,bt,cj,z,eH,eI,y,gq] [6,bk,b4,b1,55438999,cl,b3,d0,ds,dl,dS,cU,b2,48045283,7899783,175897083,35956964],p [A,e,l,i,f,q,b,c,r,t,bd,bt,cj,z,N,bf,U] [6,bk,b4,b1,cY,40145500,cl,b3,bj,dl,55945066,dS,cU,b2,-80128898,dl,cV],p [A,e,l,i,j,bm,c,r,d,cB,t,bt,cj,z,eJ,y,eK] [18,11101176,1867824,3180438,392598619,23953293,14912424,89976046707,23953293,83917599,227799504,183022194,34089345,7680312,4779251,556169849,587394216],p [A,e,l,i,b,c,r,d,b0,cB,t,z,eN,eO,gA,gB,y] [28,17268496,2905504,4947348,913724336,23197104,139962739322,37260678,6963996,21966572,-8621640,11947152,56346575,74521356,3915796,437497780,853802912],p [A,l,i,x,q,b,h,c,g,d,bg,bc,t,cc,bY,w,eP] [5,bO,bQ,cF,41466537,dz,7332574,bN,cL,bJ,1312224,I,cd,df,dg,bI,bX],p [A,i,x,q,b,h,c,g,d,bg,bc,t,cc,bY,w,eQ,o] [5,bQ,cF,41466537,dz,7332574,bN,cL,bJ,1312224,I,cd,df,dg,bI,bX,bO],p [A,l,i,f,q,b,c,g,d,cB,t,bd,cc,bY,w,y,eR] [6,b4,b1,dM,60133602,cl,b3,59984031138,bj,dl,59964306,cV,57307006,-3700392,b2,59787816,cU],p [A,l,i,f,q,b,h,c,r,t,cc,bY,w,N,bf,U,eP] [5,bO,bQ,cG,cK,cE,cn,bN,bJ,cd,df,dg,bI,ef,cd,dD,bX],p [A,i,f,q,b,h,c,r,t,cc,bY,w,N,bf,U,eQ,o] [5,bQ,cG,cK,cE,cn,bN,bJ,cd,df,dg,bI,ef,cd,dD,bX,bO],p [A,l,i,f,q,b,c,r,t,bd,cc,bY,w,N,bf,U,eR] [6,b4,b1,cY,40145500,cl,b3,bj,dl,55945066,57307006,-3700392,b2,-80128898,dl,cV,cU],p [A,l,i,x,q,b,h,c,g,d,bg,bc,t,b9,ba,w,fK] [15,1556520,2650365,4514514,124399611,343657704,21997722,12427020,149960077845,ez,3936672,61919877,-61919877,eg,cf,6400260,13551012],p [A,f,x,q,b,h,c,be,bc,t,b9,ba,w,bu,o,J,cR] [15,9370713,17821899,128336283,356965089,35305107,12427020,dD,48612492,-61919877,eg,cf,6400260,13551012,1556520,2650365,ez]]
@[reducible] def c9:List FQ.C:=[p [A,b,h,c,r,d,bc,t,b9,ba,w,bu,o,J,eH,y,dv] [12,374445852,14448840,e0,59984031138,cV,1350726,51558456,140245444,cI,dP,-14826447,dA,dI,52909182,304395468,97945020],p [A,j,b,c,r,bg,t,b9,ba,w,bu,o,J,N,bf,U,fL] [6,160441482,cl,b3,bj,144641916,75933168,170430602,bh,b2,-11363115,b4,b1,39154950,75933168,cV,167835198],p [A,j,c,r,d,cB,bc,t,b9,ba,w,bu,o,J,eJ,y,eK] [18,326061694,14912424,89976046707,23953293,43995444,47906586,84079746,47870514,bk,7680312,-10136052,1867824,3180438,7440728,367204982,491581044],p [A,x,q,b,h,c,r,d,bg,t,b9,ba,w,bu,o,J,eO] [6,447628920,99295746,87927180,107870892,b3,d0,ds,100646472,-123839754,-229115242,bh,b2,42572331,b4,b1,123839754],p [A,l,i,f,q,b,h,c,g,d,ck,cB,bc,t,bd,e1,w] [7,726376,1236837,5992692,60191233,185367850,9964636,5799276,69981369661,35000000000,471471,4516838,16549299,-2998785,12045676,3845653,2986788],p [D,l,i,f,j,b,h,c,g,d,B,be,ck,b0,fY,bb,bU] [20,cM,d1,cN,dX,dN,ct,400,cH,bD,cp,cq,cv,503826704,53672927,cJ,cq],p [D,i,f,j,b,h,c,g,d,be,ck,b0,bn,o,z,bU,gH] [28,44484888,964587932,946236152,4506629488,760400336,560,281861269724,140000000000,733924116,103354160,1145691712,154387833,9187556,42551208,733924116,cp],p [D,i,f,j,b,h,c,g,d,B,be,ck,bn,o,z,bU,gI] [12,bp,ev,569200024,2013247760,244050736,240,120634016780,bs,572845856,69033540,cr,25248653,br,bo,69033540,251913352],p [W,e,f,j,b,h,c,g,d,B,bT,bS,o,J,fd,e3,cx] [2,dW,68899138,36794501,343957511,d2,40,20097999070,bV,122320686,91929464,cs,656254,3177492,co,3039372,co],p [W,e,f,j,b,h,c,g,d,B,bT,bS,ff,cy,V,e4,cx] [2,dW,68899138,36794501,343957511,d2,40,20097999070,bV,122320686,91929464,cs,co,656254,3177492,3039372,co],p [W,e,f,j,b,h,c,g,d,B,bT,bS,fh,cy,e5,bZ,cx] [2,dW,68899138,36794501,343957511,d2,40,20097999070,bV,122320686,91929464,cs,co,656254,3177492,3039372,co],p [W,f,j,b,h,c,g,d,B,cb,bB,fp,fq,fr,fs,ft,cx] [1,dO,41356042,em,18419963,20,10007662973,bl,19823781,bM,cs,20668281,bK,bF,8319390,bE,4956245],p [D,e,i,x,q,h,c,g,d,b0,bg,bc,fx,t,bn,o,z] [12,cr,bp,6061950756,1467462132,655146368,240,119854070304,bs,1419790408,387681236,801076064,2904472564,-801076064,631334501,br,bo],p [D,e,l,i,f,j,b,h,c,g,d,B,be,b0,t,fy,ec] [20,cv,cM,d1,cN,dX,dN,ct,400,cH,bD,cp,cq,ew,f6,84066647,cJ],p [D,e,f,x,bm,b,c,g,d,b0,bc,t,da,o,J,w,gN] [4,b7,351943596,165506884,ej,399999000,80,eu,bi,554435144,176216916,-307611192,55849553,bx,bA,bz,390362236],p [D,e,f,j,b,c,r,t,bt,da,o,J,w,eF,N,bf,U] [4,b7,el,352433832,d7,80,bi,ce,502866352,dy,bx,bA,bz,ct,539360780,ce,48643232],p [D,e,l,f,j,b,c,g,d,be,b0,bc,t,e6,V,bv,gQ] [12,cr,br,462028468,296901160,1496898160,240,120145915308,bs,97281668,772601952,380200168,-477481836,93323369,bp,bo,428833808],p [D,e,l,j,b,c,r,bg,t,bt,e6,V,bv,fO,N,bf,U] [4,b7,bx,705357900,d7,80,bi,352924068,ce,502866352,dy,bA,bz,ct,186436712,ce,48643232],p [D,e,i,f,j,bm,b,c,g,d,cB,t,bt,eG,o,bv,y] [12,cr,bp,168033656,321217980,dU,bW,240,119854070304,bs,245361172,cu,dQ,dh,br,bo,1618082340],p [D,e,i,f,j,b,c,r,t,bd,bt,eG,o,bv,N,bf,U] [12,cr,bp,ev,566579152,bW,240,bs,172396324,ct,dQ,dh,br,bo,-344807036,172396324,dE],p [D,e,l,i,b,c,r,d,t,bt,cj,z,eH,eI,y,gT,fD] [1,bM,bK,bF,cX,20,4993919596,dp,97713118,210623046,43106313,bE,53658889,44054229,90785966,140166347,109873926],p [D,e,l,i,j,b,c,r,bg,t,bt,cj,z,N,bf,U,h0] [4,b7,bx,bA,705357900,d7,80,bi,352924068,ce,502866352,d2,bz,186436712,ce,48643232,ct],p [D,e,l,i,f,j,bm,b,c,r,d,t,bt,z,eN,y,fR] [1,bM,bK,bF,dO,88108458,dp,cX,20,4993919596,dp,-6080404,3036002,bE,7270347,ek,61340293],p [D,e,l,i,cz,j,b,c,r,d,cB,t,bt,cj,z,eO,y] [12,cr,br,bp,50860888,102323436,bW,240,ey,dU,318326020,809048364,dQ,dZ,bo,dE,1618082340],p [D,l,i,f,j,b,h,c,g,d,B,be,t,cc,bY,w,eP] [20,cM,d1,cN,dX,dN,ct,400,cH,bD,cp,cq,f6,-503826704,-73824400,cJ,84066647],p [D,i,f,j,b,h,c,g,d,B,be,t,cc,bY,w,eQ,o] [20,d1,cN,dX,dN,ct,400,cH,bD,cp,cq,f6,-503826704,-73824400,cJ,84066647,cM],p [D,l,i,f,j,b,h,c,g,d,B,be,t,b9,ba,w,fK] [60,19687620,95324760,2066974140,2342173416,9814325448,dF,1200,603673910604,300000000000,1100835816,1100907756,-1100907756,-1437655712,cv,91181160,252199941],p [D,f,j,b,h,c,be,cB,b9,ba,w,bu,o,J,y,dv,cR] [36,382492888,1699737456,6108776820,cu,720,dE,48643232,263922952,cr,54708696,41229189,11812572,57194856,2055842652,809048364,180000000000],p [D,j,b,h,c,be,t,b9,ba,w,bu,o,J,y,dv,eW,cR] [60,3168963072,10227720276,1058772204,1200,243216160,139276728,1042713256,cv,91181160,45502527,19687620,95324760,3612106724,2066974140,382492888,300000000000],p [D,f,j,b,c,r,d,t,b9,ba,w,bu,o,J,y,eW,h7] [12,ev,1057301496,bW,240,ey,dU,cu,1479069296,b7,bo,dh,br,bp,1618082340,cu,dF],p [D,j,b,c,r,d,t,b9,ba,w,bu,o,J,y,dv,eW,eJ] [12,1763149632,bW,240,ey,dU,cu,1479069296,b7,bo,dh,br,bp,1971006408,dF,cu,352924068],p [D,j,b,h,c,r,d,t,b9,ba,w,bu,o,J,y,fS,eI] [6,151538376,1043441769,85207479,120,29963517576,36482424,-27411810,21592360,dW,9118116,-5784618,1968762,9532476,364862547,130760517,103348707]]
@[reducible] def c10:List FQ.C:=[p [D,f,j,b,h,c,r,d,t,b9,ba,w,bu,o,J,y,fS] [60,2066974140,2342173416,9814325448,dF,1200,299635175760,364824240,-1100907756,-1437655712,cv,91181160,252199941,19687620,95324760,2201743572,1100907756],p [D,j,b,c,r,bg,t,b9,ba,w,bu,o,J,N,bf,U,fL] [12,2116073700,bW,240,bs,1058772204,cu,1479069296,b7,bo,dh,br,bp,559310136,cu,dE,dF],p [D,l,i,f,j,b,h,c,g,d,B,ck,bc,t,bd,e1,w] [6,1968762,9532476,163859956,251030671,989035075,53939257,120,60012702874,bj,85667722,5505944,42837458,-42837458,84066647,16641376,9118116]]
@[reducible] def c11:List FQ.C:=[p [A,e,f,x,q,bm,b,h,c,g,d,b0,bB,o,J,fc,e3,cw] [20,12334640,77310940,6019352,en,cO,dR,eh,16569360,eo,bD,95015692,72272064,2075360,3533820,I,8533680,I],p [A,e,f,x,q,bm,b,h,c,g,d,b0,bB,fe,cy,V,e4,cw] [20,12334640,77310940,6019352,en,cO,dR,eh,16569360,eo,bD,95015692,72272064,I,2075360,3533820,8533680,I],p [A,e,f,x,q,bm,b,h,c,g,d,b0,bB,fg,cy,e5,bZ,cw] [20,12334640,77310940,6019352,en,cO,dR,eh,16569360,eo,bD,95015692,72272064,I,2075360,3533820,8533680,I],p [A,f,x,q,bm,b,h,c,g,d,ck,bB,J,gc,fl,fm,fo,cw] [20,77310940,6019352,en,cO,dR,eh,16569360,eo,bD,12334640,72272064,2036581,2075360,1497239,107350332,8533680,I],p [D,e,f,j,b,h,c,g,d,B,be,b0,bS,o,J,fc,e3,cw] [20,cv,cN,612591178,3439575110,322589050,400,cH,bD,cp,cq,ew,168133294,cM,d1,cP,cJ,cP],p [D,e,f,j,b,h,c,g,d,B,be,b0,bS,fe,cy,V,e4,cw] [20,cv,cN,612591178,3439575110,322589050,400,cH,bD,cp,cq,ew,168133294,cP,cM,d1,cJ,cP],p [D,e,f,j,b,h,c,g,d,B,be,b0,bS,fg,cy,e5,bZ,cw] [20,cv,cN,612591178,3439575110,322589050,400,cH,bD,cp,cq,ew,168133294,cP,cM,d1,cJ,cP],p [D,f,j,b,h,c,g,d,B,be,ck,bB,o,J,fl,fm,fo,cw] [20,cN,dX,dN,ct,400,cH,bD,cp,cq,cv,336266588,cM,820047,30954873,503826704,cJ,cP],p [gU,e,l,i,f,j,b,c,r,d,gV,gW,gX,gY,z,eN,y,fR] [1,bM,bK,bF,dO,88108458,cX,20,4993919596,dp,dp,dp,-6080404,3036002,bE,7270347,ek,61340293]]
end _F906_0
private theorem _k0:FQ.allOk 2 _F906_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 4 _F906_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F906_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F906_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F906_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F906_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 14 _F906_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 15 _F906_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F906_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F906_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F906_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F906_0.c11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capP64variationx65:Rules53 .p 64 ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.hc;have m6:=h.q.hL;have m7:=h.q.hi;have x0:=h.q.hX;have x4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨j9,j7,y6,t4⟩|⟨j9,j7,y6,t4,t8⟩|⟨j9,j7⟩|⟨j9,j7,y6⟩|⟨j9,j7⟩|⟨j9,j7,y6⟩|⟨j9,j7,y6⟩|⟨j9,j7⟩
  ·exact FQ.g14 _k6 20 m5 m7 h.q.hv.1 x4 h.cz un ut ezr erz kz j9 j7 y6 t4
  ·exact FQ.g14 _k6 21 m5 m7 h.q.hv.1 x4 un ut ezr erz kz j9 j7 y6 t4 t8
  ·exact FQ.g14 _k6 22 m5 m6 x0 h.q.he.1 m7 h.q.hr x4 h.cz un ut ezr erz j9 j7
  ·exact FQ.g14 _k6 23 m5 m6 x0 h.q.he.1 m7 h.q.hr x4 un ut ezr erz j9 j7 y6
  ·exact FQ.g14 _k6 24 m5 m6 x0 h.q.he.1 m7 h.q.hr x4 h.cz un ut ezr erz j9 j7
  ·exact FQ.g14 _k6 25 m5 m6 h.q.he.2 m7 x4 h.so h.cz un ut ez kwz j9 j7 y6
  ·exact FQ.g14 _k6 26 m5 m6 x0 h.q.he.2 m7 x4 h.so un ut ez kwz j9 j7 y6
  ·exact FQ.g14 _k6 27 m5 m6 x0 h.q.he.2 m7 x4 h.so h.cz un ut ez kwz j9 j7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m7:=h.q.hi;have x0:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨j9,j7⟩|⟨j9,j7,y6⟩|⟨j9,j7,y6⟩|⟨j9,j7⟩
  ·rcases hf with q1|q1
   ·exact FQ.g15 _k7 17 h.q.hL x0 m2 m7 h.q.hK h.bi h.so h.cz un ut uv cm hg j7 q1
   ·exact FQ.g16 _k9 5 h.q.hL x0 m2 m7 h.bi h.so h.cz un ut uv av cm hg j9 j7 q1
  ·exact FQ.g15 _k7 18 h.q.hL x0 m2 m7 h.bi h.so h.cz un ut uv cm gr her j7 y6
  ·rcases hf with q1|q1
   ·exact FQ.g15 _k7 19 x0 m2 m7 h.bi h.so h.cz un ut uv cm hg j9 j7 y6 q1
   ·rcases step53 r (65) with q2|q2
    ·exact FQ.g16 _k9 6 x0 m2 m7 h.bi h.so h.cz un ut av cm hg j9 j7 y6 q1 q2
    ·exact FQ.g16 _k9 7 x0 m2 m7 h.bi h.so h.cz un ut uv av cm j9 j7 y6 q1 q2
  ·exact FQ.g15 _k7 20 h.q.hL x0 m2 m7 h.bi h.cz un ut uv cm gr her hw j9 j7
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m2:=h.q.he.2;have m5:=h.q.hc;have m7:=h.q.hi;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j2|j2
  ·specialize eqn j2
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k11 4 m5 m2 m7 x4 x6 x3 un ut uv av hg hs hL hX wax0 wax1 q1
    ·exact FQ.g16 _k9 8 m5 m2 m7 x4 x6 x3 un ut uv hg hs hL hX wax0 wax1 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k11 5 m5 m2 m7 x4 x6 x3 un ut uv av hg hs wax0 wax1 wax2 wax3 q1
    ·exact FQ.g16 _k9 9 m5 m2 m7 x4 x6 x3 un ut uv hg hs wax0 wax1 wax2 wax3 q1
   ·rcases nu with q1|q1
    ·exact FQ.g17 _k11 6 m5 m2 m7 x4 x6 x3 un ut uv av hg hs wax0 wax1 wax2 wax3 q1
    ·exact FQ.g16 _k9 10 m5 m2 m7 x4 x6 x3 un ut uv hg hs wax0 wax1 wax2 wax3 q1
   ·rcases h.vCases with q1|⟨q1,j5,y2,o7,t2,o5⟩
    ·rcases step53 w (0) with q2|q2
     ·exact FQ.g15 _k7 21 m5 m7 h.q.hr x4 x3 re un ut hk j2 wax0 wax1 wax2 q1 q2
     ·exact FQ.g15 _k7 22 m5 m2 h.q.hv.1 h.b0 x4 x6 x3 un ut hs j2 wax0 wax1 wax2 q2
    ·have vr:=hv q1
     rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
     ·exact _P fun z=>FQ.f2 _k0 1 m2 vr q2
     ·rcases step53 k (2) with q0|q0
      ·exact _P fun z=>FQ.f6 _k3 7 m7 ie hk q1 o7 q2 q0
      ·exact FQ.g15 _k7 23 m5 m2 m7 x4 x3 h.pay.pole.1 hk j2 wax0 wax1 wax2 q1 o5 q2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q1|q1
   ·exact FQ.g17 _k11 7 m2 m7 x4 x6 x3 un ut uv av cm hk hL hX xmu j2 y q1
   ·exact FQ.g16 _k9 11 m2 m7 x4 x6 x3 un ut uv cm hk rv lmu xmu j2 y q1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m6:=h.q.hL;have m7:=h.q.hi;have m9:=h.q.ha;have x0:=h.q.hX;have x3:=h.cz;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,y4⟩|⟨j2,y4⟩|⟨j2,y4⟩
  ·specialize one j2
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 0 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 1 m3 m4 m9 h.b0 x6 hg hw high.eq wax0
   ·exact FQ.g16 _k9 12 m5 x0 m3 m4 x6 x3 un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact FQ.g16 _k9 13 m5 m6 x0 m2 m7 x4 x6 x3 un ut uv av hg high.eq wax0 wax1
   ·rcases step53 r (52) with q1|q1
    ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with q0|q0
      ·exact FQ.g16 _k9 14 m5 m2 m3 m9 x4 x3 un ut hg la high.eq wax0 wax1 wax2 wax3 q0
      ·exact FQ.g15 _k7 24 m5 m7 x4 x6 x3 un ut j2 wax0 wax1 wax2 wax3 q1 q2 q0
     ·exact _P fun z=>FQ.f5 _k2 4 hg high.eq wax0 q1 q6 j6
    ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
     ·exact FQ.g15 _k7 25 m5 m2 m7 x4 x6 x3 un ut j2 wax0 wax1 wax2 wax3 q1 q2
     ·exact FQ.g16 _k9 15 m5 m2 m7 x4 x3 w7 high.eq j2 wax0 wax1 wax2 wax3 q1 q2 q6 y5
   ·rcases splitGap53 h.q.hp (by decide) (22) with q1|q1
    ·exact FQ.g16 _k9 16 m5 m6 m2 m7 x4 x3 un ut av hg la high.eq wax0 wax1 wax2 q1
    ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
     ·exact FQ.g15 _k7 26 m5 m6 m2 m7 x4 x6 x3 un ut j2 wax0 wax1 wax2 q1 q2
     ·exact FQ.g16 _k9 17 m5 m6 m7 x4 x3 w7 ie high.eq j2 wax0 wax1 wax2 q1 q2 q6 y5
   ·rcases h.vCases with q1|⟨q1,j5,y2,o7,t2,o5⟩
    ·exact FQ.g16 _k9 18 m5 x0 m2 m7 m9 x4 x3 un ut lm high.eq j2 wax0 wax1 wax2 q1
    ·exact FQ.g16 _k9 19 m5 x0 m2 m7 x4 x3 w7 high.eq high.w2 j2 wax0 wax1 wax2 q1 j5 o5
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,j5⟩|⟨q1,j5,y2,o7⟩|⟨q1,j5,y2,o7⟩|⟨q1,j5,y2,o7,t2⟩|⟨q1,j5,y2,o7,t2⟩
     ·exact FQ.g15 _k7 27 m5 m6 x0 m2 m7 m4 x4 x3 uv high.w2 high.w5 j2 wax0 wax1 q1
     ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
      ·rcases step53 k (69) with q0|q0
       ·rcases step53 r (42) with q3|q3
        ·exact _P fun z=>FQ.f7 _k4 1 m3 m4 m9 hg lm high.eq j5 q3
        ·exact FQ.g16 _k9 20 m5 m6 x0 x4 x3 w7 ut high.eq j2 wax0 wax1 j5 y2 q2 q0 q3
       ·exact FQ.g17 _k11 8 m5 m6 x0 m2 m7 x4 x3 w7 ut yn ya high.eq j2 wax1 eq7 q2 q0
      ·rcases splitGap53 h.q.hp (by decide) (21) with q0|q0
       ·exact _P fun z=>FQ.f7 _k4 2 m2 m4 hg high.eq high.w2 q2 q6 q0
       ·exact FQ.g16 _k9 21 m5 m6 x0 m7 x4 x3 w7 ie high.eq j2 wax0 wax1 q2 q6 y5 q0
     ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
      ·rcases step53 k (69) with q0|q0
       ·exact _P fun z=>FQ.f8 _k5 4 m2 lm high.eq j2 wax0 j5 q2 q0
       ·exact FQ.g16 _k9 22 m5 m6 x0 m2 m7 m9 x4 x3 w7 ut high.eq j2 wax1 eq7 q2 q0
      ·exact _P fun z=>FQ.f6 _k3 4 m2 m7 high.w2 y2 q2 q6
     ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
      ·exact FQ.g16 _k9 23 m5 m6 x0 h.q.he.1 m7 x4 x3 w7 ut lm high.eq j2 wax0 wax1 j5 q2
      ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 j5 q2 q6
     ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
      ·exact FQ.g16 _k9 23 m5 m6 x0 h.q.he.1 m7 x4 x3 w7 ut lm high.eq j2 wax0 wax1 j5 q2
      ·exact _P fun z=>FQ.f6 _k3 5 ie high.w2 j5 q2 q6
    ·exact FQ.g15 _k7 28 m5 m6 x0 m2 m7 x4 x3 un ut uv high.w2 high.w5 j2 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 j2 with q1|⟨q1,j5⟩|q1
   ·exact FQ.g16 _k9 24 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j2 y4 y q1
   ·exact FQ.g16 _k9 25 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j2 y4 y q1 j5
   ·exact FQ.g15 _k7 29 m6 x0 m2 m7 x4 x3 un ut uv high.w2 high.w5 j2 y4 y q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 j2 with q1|⟨q1,j5,y2⟩|q1
   ·exact FQ.g16 _k9 26 m6 x0 m2 m7 x4 x6 x3 un ut uv av high.eq j2 y4 y q1
   ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
     ·exact _P fun z=>FQ.f6 _k3 6 m2 m3 m4 m9 lm j2 q0
     ·rcases h.highCash64 high with ⟨q3,y1⟩|q3|⟨q3,y1,o0,t0⟩|⟨q3,y1,o0,t0⟩
      ·exact FQ.g16 _k9 27 m2 m7 x4 x6 x3 av lm j2 y4 y q1 j5 y2 q2 q0 q3
      ·rcases h.mains60 high with ⟨q4,j8⟩|⟨q4,j8,y8,o4⟩|⟨q4,j8,y8,o4⟩|⟨q4,j8,y8,o4,t3⟩|⟨q4,j8,y8,o4,t3⟩
       ·exact FQ.g16 _k9 28 m7 x4 x6 x3 av high.eq j2 y4 y q1 j5 y2 q2 q0 q3 q4
       ·rcases step53 r (128) with q5|q5
        ·exact FQ.g15 _k7 30 m7 m3 x4 x3 w7 ut high.w2 j2 y4 y q1 j5 y2 q0 q5
        ·exact FQ.g16 _k9 29 m2 m7 x4 x3 w7 ut high.eq j2 y4 y q1 j5 y2 q2 q3 q5
       ·exact FQ.g16 _k9 30 m7 x4 x3 w7 ut high.eq j2 y4 y q1 j5 y2 q2 q0 q3 j8
       ·exact _P fun z=>FQ.f7 _k4 3 m3 ie lm high.eq q3 j8
       ·exact _P fun z=>FQ.f7 _k4 3 m3 ie lm high.eq q3 j8
      ·exact FQ.g16 _k9 31 m7 x4 x6 x3 w7 ut high.eq j2 y4 y q1 j5 y2 q2 y1 o0
      ·exact FQ.g16 _k10 0 m2 m7 x4 x6 x3 w7 ut high.eq j2 y4 y q1 j5 y2 q2 y1
    ·rcases splitGap53 h.q.hp (by decide) (64) with q0|q0
     ·exact _P fun z=>FQ.f7 _k4 0 m2 m4 high.eq high.w2 j2 q2 q6 q0
     ·exact FQ.g16 _k10 1 m7 x4 x3 w7 ie high.eq j2 y4 y q1 j5 y2 q2 q6 y5 q0
   ·exact FQ.g15 _k7 31 m6 x0 m2 m7 x4 x3 un ut uv high.w2 high.w5 j2 y4 y q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g16 _k10 2 m6 x0 m2 m7 x4 x6 x3 un ut uv cm la high.eq high.w2 y4 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP64Fit65
section ProofsBranchE32Cert2x66
namespace ProximityPrize.SubmissionBinaryLower
namespace _F906_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def g0:=a (a (a (a (a (a (a (a (m 500000450 (s v0 v1)) (m 338353210 v1)) (m (-413396877) v2)) (m 170975940 v3)) (m 117119327 (s v4 v5))) (m (-243099613) v6)) (m (-166231801) (s v7 v5))) (m 13307648 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 44368934 v11)
def g1:=a (a (a (a (a (a (a (a (m 500000450 (s v0 v1)) (m 391308685 v1)) (m (-499999900) v2)) (m 193693297 v3)) (m 154320520 (s v4 v5))) (m (-348013218) v6)) (m (-195069341) (s v7 v5))) (m 20374585 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 36911204 v11)
def g2:=a (a (a (a (a (a (a (a (m 285267800 (s v0 v1)) (m 132620323 v1)) (m (-143324356) v2)) (m 72449621 v3)) (m 46318817 (s v4 v5))) (m (-117511566) v6)) (m (-69160102) (s v7 v5))) (m 11106749 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 19552365 v11)
def g3:=m 2 (a (s v3 v4) v7)
def g4:=s v4 v6
def g5:=m 5000000000 v10
def g6:=s (a (m 3 v6) v2) (m 2 v0)
def g7:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def g8:=a z0 z1
def g9:=a (s (m 4 v2) (m 3 v0)) v1
def ga:=s v2 v3
def gb:=s v0 v1
def gc:=a (k 2) z1
def gd:=m 2 (k 32)
def gf:=m 3 (k 32)
def gg:=s v8 v9
def gh:=s v3 v4
def gi:=m 2 (a (k 11) z1)
def gj:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def gk:=m 32 (a (k 7) z1)
def bi:=T (a g0 g5) z0
def c:=L z0 v11
def e:=L z0 v0
def o:=L z0 v2
def d:=L v1 v0
def j:=L g9 (s (m 2 v3) v7)
def b:=L z0 v5
def g:=L z0 gg
def x:=L v8 (a z1 gg)
def bm:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bD:=L (s (m 2 v7) (m 2 v0)) v8
def I:=E (a gh v7) z0
def bN:=L (k 2) v10
def h:=L z0 v10
def cS:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def co:=L z0 (a (a v3 v7) v0)
def ds:=L v7 z0
def be:=L (a (a v6 v0) v2) z1
def cf:=L v3 (s v8 (m 2 v7))
def dx:=L g8 v7
def bP:=L g4 (m 2 z0)
def f:=L v6 z1
def bv:=L (m 2 g8) g4
def t:=L z0 v1
def eh:=L (a (s v8 (m 2 v7)) z1) v3
def d1:=L (a v4 (m 2 v7)) (m 2 v8)
def ei:=L v3 z0
def fP:=L v4 (k 2)
def ej:=L g8 v3
def dC:=L gg (m 2 z1)
def fQ:=L gc v4
def bx:=L gg v8
def bG:=L (m 2 (a z1 z1)) gg
def b0:=L z0 v6
def l:=L (m 2 v5) v10
def dD:=L (k 32) g3
def dE:=L g3 (n (k 32))
def z:=T (a (a (a g0 (m 220602186 v6)) g5) (m 50 v12)) z0
def dF:=L z0 v4
def dG:=L v6 v4
def w:=L (k 32) v12
def b8:=L v7 (a v4 v0)
def q:=L v2 z0
def dH:=L v3 (k 2)
def b3:=E v2 z1
def dI:=L z1 v4
def d2:=L (k 4) (s (m 2 v3) v7)
def bH:=L (a v2 v5) z1
def d3:=L gc v3
def bk:=L (a v0 v2) v6
def d4:=L v5 z1
def bf:=L (a v0 v2) z1
def fR:=L z0 v7
def cr:=L g9 (s (m 2 v3) v6)
def fS:=L (k 32) v8
def cs:=E v6 (s (a (m 2 v8) v7) v4)
def fT:=L (s v4 v5) (m 2 (k 10))
def ek:=L (m 2 (a gh v6)) (m 32 (k 2))
def ct:=L z0 v8
def bI:=L (s v12 (k 32)) v11
def J:=G (m 2 (s (m 3 v4) (m 2 v12))) (a (m 3 (s v8 v0)) v6)
def b9:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dJ:=L g4 (m 2 (k 10))
def B:=L (m 32 gc) g3
def i:=E v7 (s (a (m 2 v12) v8) v4)
def bz:=L (m 2 (a (k 10) z1)) g4
def y:=E v12 (k 32)
def bl:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v8) v0)
def el:=L (a v4 z1) v7
def em:=L g3 (m 32 z1)
def en:=L v7 (k 38)
def eo:=L (m 32 (a z1 z1)) g3
def b4:=L g3 (m 32 (k 2))
def cu:=L g4 (m 2 (k 12))
def fU:=L (a v0 v2) v5
def ep:=E v8 (k 32)
def er:=L v7 z1
def fV:=L (a (k 38) z1) v6
def fW:=L (m 2 (a (k 12) z1)) (s v4 v5)
def cv:=L (a v0 v1) v4
def dK:=E v5 (s (a (m 2 v7) v6) v3)
def fX:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def es:=L (m 2 (a (k 10) z1)) gh
def dL:=E v7 (k 32)
def fY:=L v2 (k 21)
def d5:=L (m 32 gc) (m 2 (a ga v5))
def bQ:=L v8 z1
def dM:=L (a (k 21) z1) v3
def et:=L v0 (a z1 gb)
def dN:=L (k 2) v0
def fZ:=L gb (m 2 z0)
def bJ:=L (k 2) v8
def V:=L (m 2 g8) gg
def eu:=L v3 (k 19)
def ev:=L (a (k 19) z1) v3
def dO:=L v0 z0
def bn:=L g6 g7
def d6:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def d7:=L (k 2) g6
def ew:=L (k 2) v6
def dQ:=L (s (a (m 3 v4) v1) (m 2 v0)) (s (a (a (s (m 2 v3) v5) z1) v4) v6)
def dm:=L v2 (k 26)
def ey:=L (k 32) v4
def ez:=E v2 (s (a (m 2 v4) v3) v0)
def eA:=L (k 2) v3
def eB:=L (s (a (a (s (m 2 v0) v2) z1) v1) v3) z0
def eC:=L v2 (k 43)
def bE:=L (a (k 26) z1) v3
def dR:=L (a (k 43) z1) v7
def dS:=L g7 g6
def cQ:=L v1 z0
def eD:=L (k 2) (s (a (m 3 v2) v1) (m 2 v0))
def dT:=L v8 (k 3)
def dU:=L g8 v6
def eE:=L (a (k 3) z1) v0
def eF:=L gb (m 2 z1)
def bM:=L v3 z1
def eG:=L (k 32) v5
def dV:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def dn:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def eH:=L (a (k 3) z1) v4
def eI:=L ga (m 2 (k 11))
def bt:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dp:=L gi g4
def eJ:=L v6 (a z1 (s v6 v7))
def eK:=G (m 2 (s (m 3 v3) (m 2 v8))) (a (m 3 (s v6 v0)) v4)
def eL:=E v5 (s (a (m 2 v8) v6) v3)
def eM:=L (s v6 v7) (m 2 z1)
def dW:=L g7 z0
def cR:=L g4 (m 2 (k 11))
def eN:=L v5 (a z1 (s v5 v6))
def dq:=L (a v0 v1) v3
def eO:=E v4 (s (a (m 2 v7) v5) v2)
def eP:=L gj (s (a (m 3 v3) v1) (m 2 v0))
def eQ:=L (s v5 v6) (m 2 z1)
def eR:=L gi ga
def bu:=L (a v0 v1) z1
def eS:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) (m 2 v4)) (m 5 v0)) (k 2))
def eT:=E v6 (k 32)
def eU:=L gi gh
def dX:=L v7 (k 45)
def eV:=L g6 z1
def dY:=L (a (k 45) z1) v7
def dr:=L (m 2 (a (k 12) z1)) g4
def bO:=E v8 z1
def cT:=E v12 gd
def cU:=E v11 v12
def b1:=E v12 gf
def b2:=L (m 2 v12) (m 3 v11)
def cV:=L (m 4 (k 32)) v11
def bF:=T (a g1 g5) z0
def dZ:=L v2 z1
def eW:=E (a gb v3) z0
def eX:=L (a (s v4 (m 2 v3)) z1) v0
def eY:=L (a v1 (m 2 v3)) (m 2 v4)
def e0:=L (s v1 v2) (m 2 z0)
def eZ:=L (m 2 v2) (a v3 v0)
def r:=T (a (a (a g1 (m 50 v6)) g5) (m 3476224 v12)) z0
def f0:=L (n v0) v3
def f1:=L g3 (m 32 (n z1))
def f2:=L (a v6 v5) (a v4 v0)
def f3:=L (m 32 (a (n z1) z1)) g3
def f4:=L v3 (n z1)
def dt:=L g8 v0
def cp:=L g3 (m 32 z0)
def e1:=L (a (n z1) z1) v3
def cW:=L v4 (a v3 v0)
def cX:=L (m 32 g8) (m 2 (a ga v4))
def e2:=L v2 (k 2)
def f5:=L v7 (k 3)
def f6:=L (a (k 3) z1) v7
def e3:=L (a z1 z1) v3
def du:=L g4 (m 2 z1)
def e4:=L (m 2 (a z1 z1)) g4
def bj:=L v5 z0
def f7:=L v7 (n z1)
def f8:=L (k 4) (s (m 2 v0) v3)
def f9:=L (m 2 (a gb v3)) (m 32 z0)
def dv:=E v1 z1
def e5:=L (m 32 g8) g3
def fa:=L v2 (k 3)
def e6:=L (a (k 3) z1) v3
def fb:=L v3 (k 4)
def fc:=L (a (k 4) z1) v3
def fd:=L g4 (m 2 (k 2))
def fe:=L (m 2 gc) g4
def dw:=L (a v2 (m 3 v5)) v8
def e7:=L v4 (k 64)
def ff:=E v5 gf
def e8:=L ga (m 2 (k 31))
def fg:=L (m 2 (a (k 31) z1)) g4
def dy:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def cY:=E v4 (s (a (m 2 v6) v5) v2)
def e9:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def cZ:=E v6 gf
def ea:=L v2 (k 64)
def fh:=L (m 2 (a (k 31) z1)) ga
def fi:=L gj z0
def dz:=L (a (k 64) z1) v4
def fj:=L g3 (m 32 (k 7))
def fk:=L gk g3
def dA:=E v8 gf
def eb:=L (k 2) v7
def fl:=L (s v4 v5) gd
def ec:=L (m 2 (a gh v6)) (m 32 (k 7))
def fm:=E v7 gf
def cq:=L (a (k 64) z1) v3
def fo:=L v2 (k 63)
def fp:=L gk (m 2 (a ga v5))
def dB:=L g4 gd
def ed:=L (a (k 63) z1) v3
def d0:=L (m 2 (a (k 32) z1)) g4
def ee:=L (s (a (a (s (m 2 v4) v6) z1) v5) v7) (s (a (m 3 v5) v2) (m 2 v0))
def ef:=L v3 (k 64)
def fq:=L v6 (k 129)
def fr:=L (a (k 64) z1) v1
def fs:=L v2 (k 129)
def ft:=L v0 (k 63)
def fu:=L gk (m 2 (a gb v2))
def fv:=L v7 (k 129)
def fw:=L (a (k 129) z1) v4
def fx:=L v2 (k 65)
def fy:=L v1 z1
def fz:=L (a (k 65) z1) v0
def fA:=L gb gd
def fB:=L g8 v1
def fC:=L v7 (k 130)
def fD:=L (a (k 130) z1) v7
def fE:=E v5 z1
def fF:=L ga gd
def bw:=T (a g2 g5) z0
def eg:=L (a z1 z1) v7
def A:=T (a (a (a g2 (m 116883530 v6)) g5) (m 50 v12)) z0
def fG:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fH:=L (a (k 38) z1) v7
def fI:=L g9 (s (m 2 v3) v5)
def fJ:=L (k 32) v7
def fK:=E v5 (s (a (m 2 v7) v6) v4)
def fL:=L (m 2 (a gh v5)) (m 32 (k 2))
def fM:=L v4 (k 26)
def fN:=L (a (k 26) z1) v4
def fO:=E v0 z1
def D:Int:=73822408
def M:Int:=122247510
def N:Int:=13307648
def U:Int:=5026615296
def W:Int:=44368934
def b5:Int:=20374585
def b6:Int:=36911204
def b7:Int:=5040749170
def ba:Int:=161647240
def bb:Int:=3476224
def bc:Int:=39104730
def bd:Int:=10044426996
def bg:Int:=22213498
def bh:Int:=40749170
def bo:Int:=10081498340
def bp:Int:=195069341
def bq:Int:=22497178
def br:Int:=30244493973
def bs:Int:=40748821
def bA:Int:=10081497991
def bB:Int:=30244495020
def bC:Int:=337207741
def bK:Int:=193693297
def bL:Int:=348013168
def bR:Int:=10075727770
def bS:Int:=108691765
def bT:Int:=11106749
def bU:Int:=1255574
def bV:Int:=154320520
def bW:Int:=217383530
def bX:Int:=221467224
def bY:Int:=283219446
def bZ:Int:=413396877
def ca:Int:=581079891
def cb:Int:=625303008
def cc:Int:=652150590
def cd:Int:=6952448
def ce:Int:=85487970
def cg:Int:=1162159782
def ch:Int:=30133280988
def ci:Int:=338353210
def cj:Int:=39922944
def ck:Int:=499999900
def cl:Int:=60488987946
def cm:Int:=66640494
def cn:Int:=72449621
def cw:Int:=133106802
def cx:Int:=15079845888
def cy:Int:=19552365
def cz:Int:=196445385
def cA:Int:=20088853992
def cB:Int:=20090109566
def cC:Int:=2088079008
def cD:Int:=217348863
def cE:Int:=2999999400
def cF:Int:=305294954
def cG:Int:=44426996
def cH:Int:=5022213498
def cI:Int:=520756322
def cJ:Int:=67491534
def cK:Int:=67942944
def cL:Int:=777523978
def cM:Int:=777525276
def cN:Int:=78209460
def cO:Int:=81497642
def cP:Int:=999999800
def d8:Int:=10053230592
def d9:Int:=117119327
def da:Int:=152647477
def db:Int:=166231801
def dc:Int:=20162995982
def dd:Int:=21162995782
def de:Int:=256463910
def df:Int:=265240646
def dg:Int:=266516175
def dh:Int:=337004616
def di:Int:=391308685
def dj:Int:=505086425
def dk:Int:=60270328698
def dl:Int:=698535999
def dP:Int:=120977975892
@[reducible] def c0:List FQ.C:=[p [dO,dN] [1,1],p [dN,fO] [1,1]]
@[reducible] def c1:List FQ.C:=[p [et,dN,fZ] [1,1,1],p [et,eE,eF] [1,1,1],p [fy,fz,fA] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [e,cQ,eD,q] [2,1,1,3],p [fr,fs,ft,fu] [2,2,2,1]]
@[reducible] def c3:List FQ.C:=[p [dZ,f8,f9,e1,e0] [2,1,1,3,2],p [e,cQ,ea,dn,fh] [2,1,3,1,3]]
@[reducible] def c4:List FQ.C:=[p [t,ey,ez,eA,eB,eC] [1,4,-2,1,1,3],p [dZ,eW,eX,eY,e0] [1,2,2,1,1],p [t,bu,cW,q,cX] [2,2,2,2,1],p [t,bu,cW,e2,cX] [2,2,2,2,1],p [bu,cW,e2,dv,cX] [2,2,2,-2,1],p [bu,cW,fa,dv,cX] [2,2,2,-2,1]]
@[reducible] def c5:List FQ.C:=[p [bM,eG,dV,cQ,dn,eH,eI] [19,8,2,3,3,6,12],p [bM,t,bu,dF,dV,ff,e8] [5,3,3,3,1,-4,6]]
@[reducible] def c6:List FQ.C:=[p [t,bu,cv,eS,eT,d5,eU,dm] [10,4,6,2,8,5,2,10],p [bM,b,dy,cY,e9,cZ,dn,e8] [80,24,7,-3,3,-34,12,51],p [t,bu,dq,dy,cY,cZ,ea,fi] [6,1,5,2,3,-2,3,3],p [t,bu,dq,dy,cY,cZ,fw,fx] [3,2,1,1,3,2,3,3],p [bM,bu,cY,e9,dv,fE,cZ,fF] [3,1,-1,1,-5,-1,-2,3]]
@[reducible] def c7:List FQ.C:=[p [t,cv,dK,fX,es,dL,f,fY,d5] [5,5,1,1,3,6,1,6,3],p [t,cv,dK,dL,ew,dQ,d5,dm] [12,8,2,4,2,4,3,6],p [e,eN,dq,eO,dL,eP,eQ,eR] [3,2,1,1,2,1,2,3],p [t,cv,dK,fm,cq,dQ,fo,fp] [3,2,1,2,1,1,2,1],p [o,bf,t,fI,fJ,fK,ew,fL,fM] [7,3,1,1,6,-3,3,1,5]]
@[reducible] def c8:List FQ.C:=[p [d4,o,bf,fR,t,cr,fS,cs,fT,ek] [5,7,3,3,1,1,6,-3,5,1],p [o,t,cr,fU,cs,ep,er,ek,fV,fW] [7,1,1,3,5,10,5,1,8,3],p [t,eJ,cv,eK,eL,es,ep,d5,eM,dm] [3,1,3,1,4,2,4,2,1,4],p [d4,o,bf,t,cr,cs,dA,eb,fl,ec] [5,7,3,1,1,-3,-6,3,5,1],p [d4,o,t,cr,cs,dA,eb,ee,ef,dO] [2,11,3,3,-2,-4,1,1,6,7],p [d4,o,t,cr,cs,dA,ee,dt,fq,ec] [4,2,1,1,-2,-4,2,1,1,1]]
@[reducible] def c9:List FQ.C:=[p [bi,c,e,o,d,j,b,g,x,bm,bD,I,bN] [2,88737868,47286592,325587314,278298826,44995654,44994356,649,26614647,486199226,26614647,-251960572,d8],p [bi,c,e,o,d,h,b,g,cS,co,I,ds] [1,W,293357556,72802349,ba,U,508696404,N,243099613,44995654,-125980286,bC],p [bi,c,o,j,h,b,x,be,bm,I,cf,dx,bP] [1,W,1058283077,ba,U,bq,N,264991178,280049908,139010892,N,441091535,301941473],p [bi,c,f,e,o,d,j,h,b,x,I,cf,bv] [3,cw,472890280,367259444,55409741,161041627,323900093,cx,cJ,cj,94949422,cj,256408559],p [bi,c,o,t,j,h,b,x,be,I,eh,d1,ei] [1,W,820502820,86052781,247700021,U,bq,N,243099613,342322170,437098038,225202843,419199970],p [bi,c,e,d,h,b,x,be,bm,I,d1,fP,ej] [1,W,240858295,ba,U,bq,N,72802349,170297264,-17373111,6653824,29151002,153602829],p [bi,c,e,d,j,h,b,x,be,bD,I,dC,fQ] [2,88737868,573638796,238145848,85148632,d8,44994356,209484793,486199226,209484793,-171654616,182869497,405893270],p [bi,c,f,e,o,d,j,h,b,bx,I,eh,bG] [5,221844670,1215498065,441160034,434227647,182933192,cb,25133076480,112485890,189870319,585596635,189870319,256408559],p [bi,c,b0,e,o,d,j,b,l,x,bm,bD,dD] [1,W,1298,23642647,162793657,139150062,bq,bR,U,N,243100911,N,62990792],p [bi,c,f,o,t,d,j,b,l,g,co,dE] [6,266213604,1458597678,217280666,301547658,597015616,674415482,60454366620,30159691776,79845888,379740638,351357981],p [bF,c,e,o,d,j,g,x,cS,bm,bD,I,bN] [2,D,5092693,392055468,217382931,599,474,40748696,349,696026087,40748696,-387385396,bo],p [bF,c,e,o,d,h,b,g,cS,co,I,ds] [1,b6,391308086,196026536,bS,b7,696026087,b5,348013218,599,-193692698,388762638],p [bF,c,o,j,h,l,x,be,bm,I,cf,dx,bP] [2,D,1747285016,bW,bA,349,bh,394016692,741867002,6631296,bh,657241486,439857258],p [bF,c,f,e,t,j,h,l,x,be,I,cf,bv] [6,bX,1298406132,842569358,84625516,736776106,br,1047,M,52894976,189144920,M,736778200],p [bF,c,e,d,j,h,l,x,be,bD,I,bv,dC] [4,147644816,1010182790,101433394,333333666,dc,698,277524777,666664936,277524777,-108105856,725387936,196026437],p [bF,c,f,e,o,t,j,h,l,I,bv,bG] [2,D,518348986,222475624,36700568,41791562,259175092,bA,349,130963590,177677450,bh],p [bF,c,b0,e,o,d,b,l,g,x,bm,bD,dD] [2,D,1198,5092094,392055468,bW,dc,bo,349,bs,696027634,bs,bK],p [bF,c,f,e,o,d,j,b,l,g,eZ,dE] [1,b6,348013218,43294868,196027734,cK,bs,bA,b7,b5,dg,77160260],p [bw,c,o,d,j,b,g,x,be,bm,bD,I,bN] [2,bc,199572992,298464106,6830848,bU,2787637,19425861,11147952,223875180,19425861,-131237546,bd],p [bw,c,e,o,d,h,b,g,cS,co,I,ds] [1,cy,131363451,91698776,da,cH,235650919,bT,117511566,1256872,-71192749,141609723],p [bw,c,o,j,h,b,x,be,bm,I,cf,dx,bP] [1,cy,1000710289,da,cH,627787,bT,292931333,120256702,221738584,bT,447696159,295676469],p [bw,c,f,o,t,d,j,h,b,x,I,cf,bv] [3,58657095,223915085,92038828,136855021,464294478,130502974,15066640494,1883361,33320247,10336838,33320247,128619613],p [bw,c,t,d,j,h,b,x,be,I,d1,er,bv] [4,cN,503240306,1013740479,100089735,cA,2511148,cG,172938484,-89619014,bg,221742691,297107780],p [bw,c,o,d,j,h,b,x,be,I,d1,eg,dC] [2,bc,948901976,55163065,250131889,bd,bU,525453804,235023132,355364536,262726902,992630025,503240306],p [bw,c,f,o,t,d,j,h,b,I,eg,bG] [1,cy,117511566,94212520,13851885,107115143,59384219,cH,627787,46318817,36542934,bT],p [bw,c,b0,o,bf,d,j,b,l,x,bm,bD,dD] [2,bc,2596,205148266,16723226,304039380,bU,cB,bd,bg,235025728,bg,71194047],p [bw,c,f,o,t,d,j,b,l,g,co,dE] [2,bc,235023132,90977216,27703770,238592242,94406482,cB,bd,bg,48723912,46318817]]
@[reducible] def c10:List FQ.C:=[p [z,c,e,dF,d,j,dG,b,l,g,w,b8,q] [1,W,86633439,13878069,76159270,ce,22497427,bR,U,N,50,80743831,71444997],p [z,c,f,e,d,h,b,g,w,dH,b3,dI,d2] [1,W,22497427,ci,ba,U,bq,N,50,161487662,bZ,d9,db],p [z,c,f,e,d,b,l,bH,g,w,b8,d3,bP] [1,W,71609901,172121409,ba,10489124647,U,bZ,N,50,db,170975940,49112474],p [z,c,e,d,j,b,l,bH,g,w,bk,b8,bv] [1,W,100511508,76159270,ce,10133294698,U,57566928,N,50,13878069,80743831,36375496],p [z,f,o,ct,d,b,l,g,bI,w,J,b9,dJ,B] [1,410726757,935434087,1145469,ba,bR,U,N,W,45896276,381823,bC,388611153,ce],p [z,c,b0,e,d,j,b,x,J,i,bz,y,q,bN] [3,cw,188916278,299823261,228477810,de,cJ,cj,67436183,242231493,188972376,214718104,214334991,cx],p [z,c,o,ct,t,j,b,l,g,w,bl,el,i,em] [6,266213604,1339642922,195181039,120107168,820021484,60454366620,30159691776,79845888,660331502,134984562,511606091,-330165601,442078226],p [z,c,f,e,ct,d,b,l,g,w,i,q,en,eo] [1,W,22497427,ci,288095267,ba,bR,U,N,576190584,-288095267,bZ,cb,ce],p [z,c,f,o,bf,t,b,l,g,w,bl,i,b4,cu] [2,88737868,143219802,870867274,348830064,351121002,20151455540,d8,26615296,674415582,bC,-337207741,db,435432689],p [z,c,f,e,d,b,l,g,i,y,q,bQ,dM,b4] [1,W,22497427,ci,ba,bR,U,N,24556237,49112424,bZ,24556237,312651504,70837782],p [z,c,b0,e,d,b,l,g,i,bz,y,q,bQ,B] [1,W,602805581,ci,ba,bR,U,N,bC,cb,674415432,bZ,bC,ce],p [z,c,f,o,t,j,h,b,w,i,bJ,V,b4,eu] [6,266213604,134984562,1519622338,30117460,1000000900,30159691776,134983068,705326356,-352663028,352663028,79845888,175026467,624093226],p [z,c,f,e,d,j,h,b,x,i,y,q,b4,ev] [2,88737868,44994854,586717708,278300124,44994356,d8,44994356,26615296,26615296,53230492,646816330,130426975,512817118],p [z,c,e,d,h,b,i,y,q,bJ,bn,V,B,d6] [3,cw,553196104,484941720,cx,cJ,386320215,772640280,1009258868,238982793,230931763,cj,de,394371245],p [z,c,e,d,h,b,i,y,q,bJ,bn,V,B,d7] [3,cw,553196104,484941720,cx,cJ,386320215,772640280,1009258868,238982793,cb,cj,de,394371245],p [z,c,b0,e,d,h,b,i,y,q,bn,V,bE,dR] [1,W,211741227,104114556,ba,U,bq,d9,234238604,296277550,d9,N,170975940,68006853],p [z,c,f,e,o,t,j,h,b,x,w,i,dS,b4] [1,W,535314545,176100357,445817512,117258497,278905737,U,bq,N,486201872,-243100911,256408559,193417767],p [z,c,e,d,h,b,i,y,q,bJ,V,B,d6,bn] [3,cw,553196104,484941720,cx,cJ,386320215,772640280,1009258868,238982793,cj,de,394371245,230931763],p [z,c,e,d,h,b,i,bz,y,q,V,B,dT,dU] [1,W,ci,ba,U,bq,bC,cb,674415432,bZ,N,ce,bC,602805581],p [z,c,e,d,h,b,x,i,bt,y,q,B,d7,dp] [15,665534010,1710251263,2424708600,75399229440,337457670,199614720,199614720,971700279,4286029806,6947680409,1282319550,746727254,634242609],p [z,c,d,h,b,J,i,y,q,bJ,V,dW,cR,bE] [12,532427208,1939766880,60319383552,269966136,1353412840,2903986559,394321158,4960762524,247047014,159691776,909204947,1992648663,2051711280],p [z,c,d,h,b,bx,bk,i,bt,y,q,B,bG,cR] [4,177475736,646588960,20106461184,89988712,219767021,215185145,-219767021,313719597,815344146,1438402363,341951880,272997613,322264341],p [z,c,b0,e,d,h,b,w,q,bG,dp,bE,dX] [1,W,94621900,ci,ba,U,bq,50,bZ,N,d9,170975940,db],p [z,c,d,h,b,x,i,bt,y,q,eV,bE,dY,cu] [19,843009746,3071297560,95505690624,427446382,252845312,252845312,1230918726,5429364578,7717481983,137058680,3248542860,3249034723,2445562379],p [z,c,b0,e,d,h,b,x,i,bt,y,q,B,dr] [5,221844670,746727254,72265585,808236200,25133076480,112485890,66538240,66538240,323900093,1428676602,2066984385,427439850,211414203],p [z,c,f,e,d,j,h,b,g,w,i,b3,bO,b4] [5,221844670,112487135,441160034,182933192,cb,25133076480,112485890,66538240,379740888,-189870319,-434227647,-189870319,197863158],p [z,c,e,d,h,b,g,bk,i,bz,y,b3,bO,B] [1,W,941158791,ba,U,bq,N,602805581,bC,cb,674415432,-189408704,bC,ce],p [z,b0,e,d,j,b,l,g,bx,J,i,b9,cT,cU] [8,12393131,619010525,609274160,683903760,80605822160,40212922368,180518171,74056987,192372547,503060654,142889994,-118320752,-354951472],p [z,b0,e,d,j,b,l,g,bx,J,i,b9,b1,b2] [24,37179393,1857031575,1827822480,2051711280,241817466480,120638767104,541554513,222170961,577117641,1509181962,428669982,-10784,354951472],p [z,e,o,d,j,b,l,g,bI,J,bl,i,b9,cV] [1,82779448,43225059,72305279,81633979,bR,U,N,29578840,18643436,3853991,52076317,28667514,14790094],p [r,c,f,e,f0,d,j,b,l,g,w,q,f1] [1,b6,bL,43294868,dg,cK,bs,bA,b7,b5,bb,dh,77160260],p [r,c,o,t,j,b,l,f2,g,w,ei,dO,f3] [1,b6,1055048056,280070224,388761989,10429511159,b7,bL,b5,bb,777523329,1014298685,96846324]]
@[reducible] def c11:List FQ.C:=[p [r,c,f,o,bf,t,j,dG,b,l,g,w,f4] [1,b6,193692648,365485037,85207573,86377576,bp,bV,bA,b7,b5,bb,cz],p [r,c,f,d,j,b,l,g,w,q,dt,cp,e1] [1,b6,bL,cK,bs,bA,b7,b5,bb,dh,309811043,77160260,dg],p [r,c,f,e,d,b,l,g,w,q,ej,bP,cp] [2,D,cL,782617370,bW,dc,bo,bh,cd,cP,cM,cO,bp],p [r,c,f,o,t,j,b,l,g,w,bv,bM,f5] [3,110733612,581077944,500002100,173925155,500000450,br,15122247510,61123755,10428672,462961560,418921009,85207573],p [r,c,f,t,j,b,l,g,w,b8,q,bM,f6] [3,110733612,1044039504,19604635,345679930,br,15122247510,61123755,10428672,462961560,117279980,110279969,223433467],p [r,c,f,e,d,b,l,g,w,b8,q,e3,du] [1,b6,388761989,196239344,bS,bA,b7,b5,bb,bp,ck,bK,bs],p [r,c,f,o,t,j,b,l,g,w,b8,dH,e4] [2,D,472592869,219724636,87547579,304931109,dc,bo,bh,cd,85207573,222475624,223433467],p [r,c,f,e,d,h,g,w,b3,dI,d2,bj,bM] [1,b6,bL,di,bS,b7,b5,bb,ck,bV,bp,349,cz],p [r,c,f,e,d,h,g,w,b3,dI,bj,f7,e3] [1,b6,bL,di,bS,b7,b5,bb,ck,bV,349,bp,bK],p [r,c,f,bf,t,j,h,g,w,dH,b3,bj,bv] [1,b6,193692648,85207573,86377576,bp,b7,b5,bb,cz,-365485037,349,bV],p [r,c,f,e,d,b,l,bH,g,w,d3,bP,cp] [2,D,cL,782617370,bW,dd,bo,cP,bh,cd,cM,cO,bp],p [r,c,f,e,d,b,l,bH,g,w,b8,bP,e5] [2,D,cL,5092094,bW,dd,bo,cP,bh,cd,cM,cO,bK],p [r,c,f,e,d,j,b,l,g,w,b8,d3,q] [1,b6,bL,155490523,cK,bs,bA,b7,b5,bb,bV,112195655,dh],p [r,c,f,e,d,h,g,w,d3,b3,d2,bj,cp] [1,b6,bL,di,bS,b7,b5,bb,dg,ck,bs,349,77160260],p [r,c,f,e,d,b,l,bH,g,w,e6,du,cp] [2,D,cL,782617370,bW,dd,bo,cP,bh,cd,cM,cO,bp],p [r,c,f,e,d,b,l,bH,g,w,b8,du,e5] [2,D,cL,5092094,bW,dd,bo,cP,bh,cd,cM,cO,bK],p [r,c,f,e,d,j,b,l,g,w,b8,e6,q] [1,b6,bL,155490523,cK,bs,bA,b7,b5,bb,bV,112195655,dh],p [r,c,f,e,d,h,g,w,e4,fb,b3,d2,bj] [1,b6,193692648,di,bS,b7,b5,bb,bV,cz,ck,bp,349],p [r,c,f,e,d,b,l,bH,g,w,b8,fc,fd] [1,b6,388761989,196239344,bS,10581497891,b7,ck,b5,bb,bp,bK,bs],p [r,c,f,e,d,j,b,l,bH,g,w,b8,fe] [2,D,583830681,198785391,23690233,bK,20388222594,bo,225226612,bh,cd,cz,112195655],p [r,f,o,ct,d,b,l,g,bI,w,J,b9,dJ,B] [6,4690608232,6330303912,15276282,cc,cl,bB,M,bX,262692944,5092094,2332575828,2607621318,ca],p [r,c,f,o,ct,t,j,b,l,g,w,i,b4,cu] [6,bX,2667424778,1000004200,667426872,347850310,1000000900,cl,bB,M,1355711088,-667426872,418921009,579345770],p [r,c,f,e,t,j,b,l,x,i,q,y,b4,dr] [6,bX,1351300808,789674382,84625516,736776106,cl,bB,M,M,52894976,223637676,155696215,736778200],p [r,c,f,e,d,b,l,x,i,bt,q,bz,y,B] [10,369112040,1269799872,229206320,1086917650,100814979910,50407491700,203745850,203745850,736776106,4999999000,736779596,3319833884,968466485],p [r,f,e,t,j,b,l,g,J,bl,i,q,cT,cU] [12,3334484626,661679814,194445567,825572817,dP,60488990040,244495020,dj,336586965,1178672310,1351359672,-147650216,-442934448],p [r,f,t,j,dw,g,J,bl,i,q,b1,b2,e7,bN] [18,4340047823,787927164,742100412,2094,366742530,923049940,1001139261,1768008465,2027037414,-661689310,bX,992521815,90733485060],p [r,o,t,h,l,g,bk,J,bl,b9,b1,b2,e7,fg] [6,2176397694,510009192,br,1047,M,494732910,bK,ca,589336155,-943275348,D,3222947702,1808038730],p [r,f,e,d,j,dw,x,J,i,q,b1,b2,dz,bN] [18,5797147681,2155808955,213212097,1743239673,2094,366742530,467089343,1768008465,2027037414,1162153078,bX,1743241767,90733485060],p [r,f,e,o,t,j,b,l,g,bl,i,b1,b2,fj] [6,1768259598,27788052,536527584,551800566,564312336,cl,bB,M,319819410,-319819410,-808140980,D,303051855],p [r,f,e,d,b,l,g,i,q,b1,b2,dz,bQ,fk] [6,cC,2347852110,cc,cl,bB,M,2332575828,cE,4496649496,D,4420658730,2332575828,ca],p [r,f,d,h,l,i,q,b1,b2,bJ,bn,V,dB,ed] [6,1165665897,cc,br,1047,-3510009,1826073345,-175522178,D,1177436064,1173926055,M,1425438999,cg],p [r,f,e,d,j,h,l,x,i,q,b1,b2,bn,d0] [12,1612728111,1437207366,142141398,cg,cl,2094,244495020,711583665,884271027,1086163010,147644816,467088645,1629252615]]
@[reducible] def c12:List FQ.C:=[p [r,f,d,h,l,q,b1,b2,dz,V,dt,fv,ed] [6,cC,cc,br,1047,cE,-168502160,D,925923120,M,2347852110,1170416046,cg],p [r,f,o,bf,t,j,h,l,x,i,b1,b2,ef,d0] [6,1039908378,1337177652,144502908,396017946,1048168536,br,1047,M,M,75992860,D,934177290,1048170630],p [r,f,h,l,J,i,q,b1,b2,bJ,V,cq,dB,cQ] [6,4991744342,br,1047,1000000900,1170416046,cE,-1827673668,D,1829586654,M,cg,3903666234,cc],p [r,f,d,h,l,J,i,q,b1,b2,V,cq,dB,fB] [6,1942433252,1829586654,br,1047,390138682,1170416046,cE,611775204,D,M,cg,244492926,1177436064],p [r,f,e,d,h,l,x,i,q,b1,b2,cq,d0,fC] [6,1039908378,2347852110,cc,br,1047,M,M,cE,75992860,D,cg,1048170630,1048168536],p [r,f,d,j,h,l,x,i,bt,q,b1,b2,cq,fD] [24,6255974772,533324715,2075277645,dP,4188,488990040,488990040,1048170630,3698887020,4496653960,295289632,498083838,3123456651],p [r,f,e,t,j,b,l,g,bI,J,bl,i,q,cV] [12,3334484626,661679814,194445567,825572817,dP,60488990040,244495020,295284232,dj,336586965,1178672310,1351359672,147650216],p [r,f,e,t,j,h,g,bI,w,i,b3,bO,bj,b4] [2,696026336,115869154,77327052,294710582,bo,bh,D,293987796,-106606470,-178842528,-106606470,698,101017285],p [r,c,f,e,d,h,g,i,b9,b3,bO,bj,B,y] [6,bX,cC,874299200,cc,bB,M,859022918,1473552910,-2894212240,859022918,2094,ca,1697188492],p [r,f,e,d,j,h,g,i,b9,b3,bO,bj,cT,cU] [6,cC,680605903,71070699,ca,bB,M,84249730,dj,-1344665864,84249730,2094,-73825108,-221467224],p [r,f,e,d,j,h,g,i,b3,bO,bj,b1,b2,d0] [6,572819733,1185692328,71070699,ca,bB,M,589336155,675679836,589336155,2094,1010170150,D,1515259275],p [r,f,e,d,j,h,g,bI,i,b9,b3,bO,bj,cV] [6,cC,680605903,71070699,ca,bB,M,147642116,84249730,dj,-1344665864,84249730,2094,73825108],p [A,c,dF,fG,t,d,j,dG,b,l,g,w,b8] [4,cN,50234515,787443,107366756,574632308,143324356,2512144,40180219132,cA,cG,200,131741166],p [A,f,o,bf,d,b,l,g,bI,J,i,b9,dJ,B] [2,251948428,629578892,17978800,cF,cB,bd,bg,bc,19552415,58657245,224562201,270244771,cn],p [A,c,b0,e,o,d,j,b,x,J,i,bz,y,bN] [6,117314190,253471010,230052957,9449316,dl,cD,3766722,cm,43657085,197611749,213582141,220594858,ch],p [A,c,o,bf,j,b,l,g,w,bk,bl,el,i,em] [6,117314190,2281966794,260978850,396660094,dk,ch,cm,519225068,255844168,259612384,859546712,-259612384,438923615],p [A,c,f,e,d,j,b,l,dw,g,w,i,en,eo] [2,bc,1256072,216128810,280739036,24555918,20655384686,bd,188425040,bg,376850180,-188425040,397976732,47893703],p [A,c,f,o,bf,b,l,g,w,bl,i,b4,fH,cu] [2,bc,69014150,363995504,40054308,cB,bd,bg,305295054,da,-152647477,80197856,22075508,220405555],p [A,c,f,e,d,b,l,g,i,y,bQ,dM,q,b4] [4,cN,2512144,530481292,610589908,40180219132,cA,cG,45682570,91364940,45682570,cI,573297424,115478919],p [A,c,b0,e,d,b,l,g,i,bz,y,bQ,q,B] [2,bc,519500250,df,cF,cB,bd,bg,bY,cI,566438792,bY,286648712,cn],p [A,c,f,e,d,h,b,g,i,y,bQ,dM,b3,b4] [4,cN,2512144,530481292,610589908,cA,2511148,cG,45682570,91364940,45682570,cI,573297424,115478919],p [A,c,e,d,h,b,g,bk,i,bz,y,bQ,b3,B] [2,bc,784740896,cF,bd,bU,bg,519500250,bY,cI,566438792,bY,-232851538,cn],p [A,c,f,o,d,j,h,b,w,V,b4,eu,fN] [4,cN,2512144,487665160,345349262,df,cA,2511148,200,cG,5699881,229283046,173875506],p [A,c,f,e,d,j,h,b,x,i,y,b4,ev,q] [1,cy,628036,131364749,152019690,627787,cH,627787,bT,bT,22213448,28712783,128619613,140813208],p [A,c,e,d,h,b,bx,i,y,bn,V,B,d6,q] [18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,524524538,775484400,652046589,1037744428,2055313870],p [A,c,e,d,h,b,bx,bk,i,y,bn,V,B,d7] [12,234628380,1234630137,1831769724,60266561976,7533444,383708612,1027656935,657804032,1315607464,1041512644,516989600,434697726,349277307],p [A,c,e,d,h,b,x,bk,i,y,bn,V,bE,dR] [3,58657095,395976861,457942431,15066640494,1883361,4995941,286020676,148948333,297896516,143952392,28324306,cD,85420419],p [A,c,f,o,t,d,j,h,b,x,w,i,dS,b4] [2,bc,515734524,490091262,262729498,309529652,258494800,bd,bU,bg,470051556,-235025728,257239226,186045179],p [A,c,e,d,h,b,bx,i,y,V,B,q,d6,bn] [18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,775484400,652046589,2055313870,1037744428,524524538],p [A,c,e,d,h,b,i,bz,y,V,B,q,dT,dU] [2,bc,df,cF,bd,bU,bY,cI,566438792,bg,cn,286648712,bY,519500250],p [A,c,e,d,h,b,bx,i,bt,y,B,q,d7,bG] [54,1055827710,1410568604,8242963758,271199528892,33900498,164419788,-164419788,1562268966,5920233588,1956139767,8769723220,1030207996,764184234],p [A,c,d,h,b,J,i,y,bJ,V,q,dW,cR,bE] [6,117314190,915884862,ch,3766722,df,574235095,87507306,62212360,cm,859946136,159274483,420746913,434697726]]
@[reducible] def c13:List FQ.C:=[p [A,c,d,h,b,bx,bk,J,i,y,B,q,bG,cR] [2,bc,cF,bd,bU,11058390,29037190,98092612,bY,174068344,cn,257611522,33271888,67799350],p [A,c,b0,e,d,h,b,w,q,bG,dp,bE,dX] [1,cy,45690781,132620323,da,cH,627787,50,143324356,bT,46318817,cn,69160102],p [A,c,d,h,b,x,bk,i,bt,y,q,bE,dY,cu] [7,136866555,1068532339,35155494486,4394509,77747243,18747004,77747243,189417853,913165548,984523488,507147347,540715794,355692450],p [A,c,b0,e,d,h,b,x,i,bt,y,B,q,dr] [10,195523650,770459614,21173490,1526474770,50222134980,6277870,111067490,111067490,261005948,1266158272,362248105,1433243560,254728078],p [A,b0,e,o,d,j,b,l,g,J,i,b9,cT,cU] [6,35335316,163412463,330653928,dl,cD,dk,ch,cm,39103532,117310596,80301153,-39107426,-117314190],p [A,b0,e,o,d,j,b,l,g,J,i,b9,b1,b2] [6,35335316,163412463,330653928,dl,cD,dk,ch,cm,39103532,117310596,80301153,-2696,bc],p [A,b0,e,o,d,j,b,l,g,bI,J,i,b9,cV] [6,35335316,163412463,330653928,dl,cD,dk,ch,cm,78206764,39103532,117310596,80301153,39107426]]
end _F906_1
private theorem _k12:FQ.allOk 1 _F906_1.c0=true:=by decide +kernel
private theorem _k13:FQ.allOk 2 _F906_1.c1=true:=by decide +kernel
private theorem _k14:FQ.allOk 3 _F906_1.c2=true:=by decide +kernel
private theorem _k15:FQ.allOk 4 _F906_1.c3=true:=by decide +kernel
private theorem _k16:FQ.allOk 5 _F906_1.c4=true:=by decide +kernel
private theorem _k17:FQ.allOk 6 _F906_1.c5=true:=by decide +kernel
private theorem _k18:FQ.allOk 7 _F906_1.c6=true:=by decide +kernel
private theorem _k19:FQ.allOk 8 _F906_1.c7=true:=by decide +kernel
private theorem _k20:FQ.allOk 9 _F906_1.c8=true:=by decide +kernel
private theorem _k21:FQ.allOk 12 _F906_1.c9=true:=by decide +kernel
private theorem _k22:FQ.allOk 13 _F906_1.c10=true:=by decide +kernel
private theorem _k23:FQ.allOk 13 _F906_1.c11=true:=by decide +kernel
private theorem _k24:FQ.allOk 13 _F906_1.c12=true:=by decide +kernel
private theorem _k25:FQ.allOk 13 _F906_1.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE32spread0x66:EvenRules53 32 ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩
   ·exact FQ.g12 _k21 0 m5 m7 m3 x4 x6 un yn ay erz az q1 q2
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k21 1 m5 m7 m3 x4 w7 un yn ezr kwz q1 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact FQ.g12 _k21 2 m5 m3 x6 w7 un ay ez erz q1 q6 q0 q3
     ·exact FQ.g12 _k21 3 m5 m2 m7 m3 x4 x6 w7 un ay q1 q6 q3
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q3|q3
     ·rcases step53 k (0) with q4|q4
      ·exact FQ.g12 _k21 4 m5 m3 h.b0 x6 w7 un ay ez q1 q6 j1 q4
      ·exact FQ.g12 _k21 5 m5 m7 x4 w7 un ay ez erz q1 j1 q3 q4
     ·exact FQ.g12 _k21 6 m5 m7 x4 x6 w7 un ay ez az q1 q0 q3
    ·exact FQ.g12 _k21 7 m5 m2 m7 m3 x4 x6 w7 un ya q1 q6 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q3|q3
     ·rcases step53 k (0) with q4|q4
      ·exact FQ.g12 _k21 4 m5 m3 h.b0 x6 w7 un ay ez q1 q6 j1 q4
      ·exact FQ.g12 _k21 5 m5 m7 x4 w7 un ay ez erz q1 j1 q3 q4
     ·exact FQ.g12 _k21 6 m5 m7 x4 x6 w7 un ay ez az q1 q0 q3
    ·exact FQ.g12 _k21 7 m5 m2 m7 m3 x4 x6 w7 un ya q1 q6 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q3|q3
     ·rcases step53 k (0) with q4|q4
      ·exact FQ.g12 _k21 4 m5 m3 h.b0 x6 w7 un ay ez q1 q6 j1 q4
      ·exact FQ.g12 _k21 5 m5 m7 x4 w7 un ay ez erz q1 j1 q3 q4
     ·exact FQ.g12 _k21 6 m5 m7 x4 x6 w7 un ay ez az q1 q0 q3
    ·exact FQ.g12 _k21 7 m5 m2 m7 m3 x4 x6 w7 un ya q1 q6 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q3|q3
     ·rcases step53 k (0) with q4|q4
      ·exact FQ.g12 _k21 4 m5 m3 h.b0 x6 w7 un ay ez q1 q6 j1 q4
      ·exact FQ.g12 _k21 5 m5 m7 x4 w7 un ay ez erz q1 j1 q3 q4
     ·exact FQ.g12 _k21 6 m5 m7 x4 x6 w7 un ay ez az q1 q0 q3
    ·exact FQ.g12 _k21 7 m5 m2 m7 m3 x4 x6 w7 un ya q1 q6 q0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q0|q0
    ·rcases step53 r (2) with q3|q3
     ·rcases step53 k (0) with q4|q4
      ·exact FQ.g12 _k21 4 m5 m3 h.b0 x6 w7 un ay ez q1 q6 j1 q4
      ·exact FQ.g12 _k21 5 m5 m7 x4 w7 un ay ez erz q1 j1 q3 q4
     ·exact FQ.g12 _k21 6 m5 m7 x4 x6 w7 un ay ez az q1 q0 q3
    ·exact FQ.g12 _k21 7 m5 m2 m7 m3 x4 x6 w7 un ya q1 q6 q0
  ·exact FQ.g12 _k21 8 m5 h.q.he.1 m7 m3 x4 x6 un ut ay erz az q1
  ·exact FQ.g12 _k21 9 m5 m2 m3 h.b0 x4 x6 un ut yn kwz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
   ·exact FQ.g13 _k22 0 h.q.hc h.q.hi h.q.hr h.bi h.so re un ut yn hg hw q2
   ·exact FQ.g13 _k22 1 h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg q1 q2 j1 j6
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·exact FQ.g13 _k22 2 h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw q1 q2
   ·exact FQ.g13 _k22 3 h.q.hc h.q.hi h.bi h.so un ut uv yn hg ie hw q2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m1:=h.q.he.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·exact _P fun z=>FQ.f9 _k20 0 m2 m3 m4 h.q.ha h.b0 x6 hg high.eq q1 q2
   ·exact FQ.g13 _k22 4 m2 m3 h.q.ha x4 un ut yn cm hg lm high.w2 q1 q2
  ·rcases h.bucket hg with q2|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
   ·rcases h.vCases with q0|⟨q0,j3,o2,t6,w1,w3⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨q3,y1⟩|q3|⟨q3,y1,o0,t0⟩|⟨q3,y1,o0,t0⟩
     ·exact FQ.g13 _k22 5 m5 m1 m7 x4 x6 un ay lm high.eq q1 q2 q0 q3
     ·rcases step53 k (21) with q4|q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·rcases step53 w (38) with q9|q9
        ·rcases splitMultiple53 hb0 (by decide) (1) with q7|q7
         ·exact FQ.g13 _k22 6 m5 m3 h.q.ha h.b0 x6 un ut yn hg la hw high.eq q7
         ·exact FQ.g13 _k22 7 m5 m2 m7 h.q.ha x4 un ut yn hg high.eq q0 q9 q7
        ·rcases splitGap53 h.q.hp (by decide) (12) with q7|q7
         ·exact FQ.g13 _k22 8 m5 m2 m3 m4 h.b0 un ut yn hg la high.eq q5 q7
         ·exact _P fun z=>FQ.f9 _k20 1 m3 h.b0 x6 ie high.eq q2 q3 q5 q9 q7
       ·exact _P fun z=>FQ.f8 _k19 0 m3 ie high.eq high.w5 q1 q2 q3 q4 q5
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k22 9 m5 m2 m7 x4 un ut yn high.eq q2 q0 q3 q4 q5
       ·exact FQ.g13 _k22 10 m5 m1 m7 x4 un ut yn high.eq q1 q2 q0 q3 q5
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f2 _k13 0 ay y1 q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·rcases step53 k (19) with q9|q9
        ·exact FQ.g13 _k22 11 m5 m2 m3 h.b0 x6 w7 un hg high.eq y1 q4 q5 q9
        ·exact FQ.g13 _k22 12 m5 m2 m7 x4 x6 w7 un ay high.eq q2 q0 q5 q9
       ·rcases h.mains60 high.toHigh53 with ⟨q9,j4⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1,o8⟩|⟨q9,j4,y3,o1,o8⟩
        ·exact _P fun z=>FQ.f1 _k12 0 q3 q9
        ·exact FQ.g13 _k22 13 m5 m7 x4 w7 un high.eq q2 q0 y1 o0 q4 q5 j4
        ·exact FQ.g13 _k22 14 m5 m7 x4 w7 un high.eq q2 q0 y1 o0 q4 q5 j4
        ·rcases step53 k (26) with q7|q7
         ·exact _P fun z=>FQ.f8 _k19 1 m3 ie high.eq q2 y1 o0 q5 q7
         ·rcases step53 w (43) with q8|q8
          ·exact _P fun z=>FQ.f5 _k16 0 m1 hg high.eq y1 j4 q8
          ·exact FQ.g13 _k22 15 m5 m1 m7 x4 w7 un high.eq q2 q0 o0 q4 q7 q8
        ·rcases step53 k (26) with q7|q7
         ·exact _P fun z=>FQ.f8 _k19 1 m3 ie high.eq q2 y1 o0 q5 q7
         ·rcases step53 w (43) with q8|q8
          ·exact _P fun z=>FQ.f5 _k16 0 m1 hg high.eq y1 j4 q8
          ·exact FQ.g13 _k22 15 m5 m1 m7 x4 w7 un high.eq q2 q0 o0 q4 q7 q8
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f2 _k13 0 ay y1 q4
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k22 16 m5 m2 m7 m3 h.b0 x6 w7 un ay hg high.eq o0 q5
       ·rcases h.mains60 high.toHigh53 with ⟨q9,j4⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1,o8⟩|⟨q9,j4,y3,o1,o8⟩
        ·exact _P fun z=>FQ.f1 _k12 0 q3 q9
        ·exact FQ.g13 _k22 17 m5 m7 x4 w7 un high.eq q2 q0 y1 q4 q5 j4 y3
        ·rcases step53 a (3) with q7|q7
         ·rcases step53 p (58) with q8|q8
          ·rcases step53 e (0) with j0|j0
           ·exact _P fun z=>FQ.f3 _k14 0 m7 q0 j4 j0
           ·exact FQ.g13 _k22 18 m5 m7 x4 w7 un high.eq q1 q2 q0 q4 q5 q7 j0
          ·rcases step53 e (0) with j0|j0
           ·exact _P fun z=>FQ.f3 _k14 0 m7 q0 j4 j0
           ·exact FQ.g13 _k22 18 m5 m7 x4 w7 un high.eq q1 q2 q0 q4 q5 q7 j0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
          ·exact _P fun z=>FQ.f2 _k13 1 ay q7 q8
          ·rcases splitGap53 h.q.hp (by decide) (11) with j0|j0
           ·exact _P fun z=>FQ.f6 _k17 0 m2 hg lm q0 j4 q7 j0
           ·exact FQ.g13 _k22 19 m5 m7 x4 w7 un ay high.eq high.w5 q2 q0 q5 j4 j0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f9 _k20 2 m3 ay ie lm high.eq q1 q2 q5 q7 j0
           ·exact FQ.g13 _k22 20 m5 x4 w7 un lm high.eq q2 q0 y1 q4 j4 q8 j0
          ·exact _P fun z=>FQ.f8 _k19 2 m7 ay ie high.eq q2 o0 q7 q8
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·exact FQ.g13 _k22 21 m5 x4 w7 un ya ie high.eq high.w5 q2 q0 q5 q7 q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f7 _k18 0 m3 m4 ie high.w5 q2 q5 q8 j0
           ·rcases step53 w (45) with y0|y0
            ·exact FQ.g13 _k22 22 m5 m1 m7 x4 w7 un hg q0 q7 q8 j0 y0
            ·rcases splitGap53 h.q.hp (by decide) (12) with y9|y9
             ·exact FQ.g13 _k22 23 m5 x4 w7 un ay high.eq high.w5 q2 q0 y3 j0 y0 y9
             ·exact FQ.g13 _k22 24 m5 m1 m7 x4 w7 un ay high.eq high.w5 q2 q0 q5 y9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f9 _k20 2 m3 ay ie lm high.eq q1 q2 q5 q7 j0
           ·exact FQ.g13 _k22 20 m5 x4 w7 un lm high.eq q2 q0 y1 q4 j4 q8 j0
          ·exact _P fun z=>FQ.f8 _k19 2 m7 ay ie high.eq q2 o0 q7 q8
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·exact FQ.g13 _k22 21 m5 x4 w7 un ya ie high.eq high.w5 q2 q0 q5 q7 q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f7 _k18 0 m3 m4 ie high.w5 q2 q5 q8 j0
           ·rcases step53 w (45) with y0|y0
            ·exact FQ.g13 _k22 22 m5 m1 m7 x4 w7 un hg q0 q7 q8 j0 y0
            ·rcases splitGap53 h.q.hp (by decide) (12) with y9|y9
             ·exact FQ.g13 _k22 23 m5 x4 w7 un ay high.eq high.w5 q2 q0 y3 j0 y0 y9
             ·exact FQ.g13 _k22 24 m5 m1 m7 x4 w7 un ay high.eq high.w5 q2 q0 q5 y9
    ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
     ·exact FQ.g13 _k22 25 m5 m2 m7 x4 x6 w7 un yn hg high.eq q0 j3 q3
     ·exact FQ.g13 _k22 26 m5 m7 x4 w7 un yn ie high.eq q1 q2 q0 j3 q3
   ·exact FQ.g13 _k22 27 m1 m7 x4 x6 un ut yn ya lm high.eq high.w2 q2 q6
   ·exact FQ.g13 _k22 28 m1 m7 x4 x6 un ut yn ya lm high.eq high.w2 q2 q6
   ·exact FQ.g13 _k22 29 m7 m3 x4 x6 un ut yn cm lm la high.eq high.w2 q6
theorem planE32spread2x66:EvenRules53 32 ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩
   ·exact FQ.g12 _k21 10 m5 m7 m3 x4 x6 yn ay ezr erz az q1 q2
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k21 11 m5 m7 m3 x4 w7 un yn ezr kwz q1 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact FQ.g12 _k21 12 m5 m3 x6 w7 ut ay ez erz q1 q6 q0 q3
     ·exact FQ.g12 _k21 13 m5 m2 m7 h.b0 x6 w7 ut ay ez q1 q6 q3
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 14 m5 m7 x4 x6 w7 ut ay ez az q1 q0 q3
     ·exact FQ.g12 _k21 15 m5 m2 m7 m3 h.b0 x6 w7 ut q1 q0 q3
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 14 m5 m7 x4 x6 w7 ut ay ez az q1 q0 q3
     ·exact FQ.g12 _k21 15 m5 m2 m7 m3 h.b0 x6 w7 ut q1 q0 q3
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 14 m5 m7 x4 x6 w7 ut ay ez az q1 q0 q3
     ·exact FQ.g12 _k21 15 m5 m2 m7 m3 h.b0 x6 w7 ut q1 q0 q3
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 14 m5 m7 x4 x6 w7 ut ay ez az q1 q0 q3
     ·exact FQ.g12 _k21 15 m5 m2 m7 m3 h.b0 x6 w7 ut q1 q0 q3
   ·rcases splitGap53 h.q.hp (by decide) (0) with q0|q0
    ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 14 m5 m7 x4 x6 w7 ut ay ez az q1 q0 q3
     ·exact FQ.g12 _k21 15 m5 m2 m7 m3 h.b0 x6 w7 ut q1 q0 q3
  ·exact FQ.g12 _k21 16 m5 h.q.he.1 m7 m3 x4 un ut yn ay erz az q1
  ·exact FQ.g12 _k21 17 m5 m2 m7 m3 x4 x6 un ut yn kz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with q1|q1
  ·rcases h.vCases with q2|⟨q2,q6,j1,j6,o6,y5⟩
   ·rcases step53 k (0) with q0|q0
    ·rcases step53 i (0) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (-1) with q4|q4
      ·exact FQ.g13 _k22 30 m5 m2 m7 h.q.hK x4 x6 un ut yn hg q2 q4
      ·exact FQ.g13 _k22 31 m5 m3 h.b0 x6 un ut ue yn hg q0 q3 q4
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·rcases step53 k (-1) with q5|q5
       ·exact FQ.g13 _k23 0 m5 m2 m3 m4 h.b0 x6 re un ut yn hg q5
       ·exact FQ.g13 _k23 1 m5 m2 x4 x6 un ut yn hg q2 q3 q4 q5
      ·exact _P fun z=>FQ.f5 _k16 2 m3 m4 hw q0 q4
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k23 2 m5 m2 m7 x4 un ut yn hg q2 q0 q3 q4
      ·exact _P fun z=>FQ.f5 _k16 3 m3 m4 hw q1 q4
     ·rcases step53 k (1) with q4|q4
      ·rcases step53 w (3) with q5|q5
       ·exact FQ.g13 _k23 3 m5 m2 m3 h.b0 x6 un ut yn hg q3 q4 q5
       ·exact FQ.g13 _k23 4 m5 m2 h.b0 x6 un ut yn hg hw q2 q4 q5
      ·rcases splitGap53 h.q.hp (by decide) (1) with q5|q5
       ·exact FQ.g13 _k23 5 m5 m2 m7 x4 un ut yn hg hw q2 q4 q5
       ·exact FQ.g13 _k23 6 m5 m2 m3 h.b0 x6 un ut yn hg hw q1 q5
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·rcases step53 w (-1) with q3|q3
     ·rcases step53 k (1) with q4|q4
      ·exact FQ.g13 _k23 7 m5 m2 m7 x4 w7 yn hg q2 j1 j6 y5 q4
      ·exact FQ.g13 _k23 8 m5 m2 m7 x4 w7 yn hg q2 j1 y5 q3 q4
     ·rcases splitGap53 h.q.hp (by decide) (0) with q4|q4
      ·exact _P fun z=>FQ.f4 _k15 0 m2 j6 q0 q3 q4
      ·exact FQ.g13 _k23 9 m5 m2 m4 h.b0 x6 w7 yn hg q1 q2 y5 q4
    ·exact _P fun z=>FQ.f5 _k16 4 m4 hw q1 q2 q0
  ·rcases splitGap53 h.q.hp (by decide) (0) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (0) with q0|q0
    ·exact FQ.g13 _k23 10 m5 m2 m7 x4 un ut uv yn hg q1 q2 q0
    ·exact FQ.g13 _k23 11 m5 m2 m7 x4 un ut uv yn hg hw q2 q0
   ·rcases step53 k (3) with q0|q0
    ·rcases h.vCases with q3|⟨q3,y1,o0,t0,w4,t9⟩
     ·exact FQ.g13 _k23 12 m5 m2 m7 x4 x6 un ut yn hg hw q1 q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k23 13 m5 m2 m7 x4 w7 yn hg q1 q3 t0 t9 q4
      ·exact _P fun z=>FQ.f5 _k16 5 m4 hw q0 q3 q4
    ·rcases splitGap53 h.q.hp (by decide) (1) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (0) with q4|q4
      ·exact FQ.g13 _k23 14 m5 m2 m7 x4 un ut uv yn hg q0 q3 q4
      ·exact FQ.g13 _k23 15 m5 m2 m7 x4 un ut uv yn hg hw q3 q4
     ·rcases step53 k (4) with q4|q4
      ·rcases h.vCases with q5|⟨q5,o3,t1,o9,t5,t7⟩
       ·exact FQ.g13 _k23 16 m5 m2 m7 x4 x6 un ut yn hg hw q0 q5
       ·exact FQ.g13 _k23 17 m5 m2 m7 x4 w7 yn hg q3 q4 q5 o9 t7
      ·rcases splitGap53 h.q.hp (by decide) (2) with q5|q5
       ·exact FQ.g13 _k23 18 m5 m2 m7 x4 un ut uv yn hg hw q4 q5
       ·exact FQ.g13 _k23 19 m5 m2 m7 x4 x6 un ut uv yn hg hw q5
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m7:=h.q.hi;have m9:=h.q.ha;have x4:=h.bi;have x5:=h.b0;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with q1|⟨q1,j5,y2,o7,t2,o5⟩
  ·rcases splitGap53 h.q.hp (by decide) (10) with q2|q2
   ·rcases splitMultiple53 hb0 (by decide) (2) with q0|q0
    ·exact _P fun z=>FQ.f9 _k20 0 m2 m3 m4 m9 x5 x6 hg high.eq q2 q0
    ·exact FQ.g13 _k23 20 m2 m3 m9 x4 un ut yn cm hg lm high.w2 q2 q0
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with q3|q3
     ·rcases splitGap53 h.q.hp (by decide) (12) with q4|q4
      ·exact FQ.g13 _k23 21 h.q.hc m2 m3 m9 x5 x6 un ut yn hg high.eq q3 q4
      ·exact FQ.g13 _k23 22 h.q.hc m2 m7 x5 x6 un ut ay high.eq q1 q0 q3 q4
     ·exact FQ.g13 _k23 23 h.q.hc m2 m7 x4 un ut ay high.eq high.w5 q1 q2 q0 q3
    ·exact FQ.g13 _k23 24 m2 m7 x5 x6 un ut yn lm la high.eq q1 q0 j3
    ·rcases step53 r (64) with q3|q3
     ·rcases h.mains60 high.toHigh53 with ⟨q4,j8⟩|⟨q4,j8,y8,o4⟩|⟨q4,j8,y8,o4⟩|⟨q4,j8,y8,o4,t3⟩|⟨q4,j8,y8,o4,t3⟩
      ·exact FQ.g13 _k23 25 m2 x5 x6 av yn lm la high.eq q1 q0 j3 q3 q4
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·exact _P fun z=>FQ.f6 _k17 1 m2 m3 m4 m9 lm q0 q5
       ·exact FQ.g13 _k23 26 m3 x5 w7 ut yn ie lm la high.w2 q0 j3 q3 q5
      ·rcases splitGap53 h.q.hp (by decide) (31) with q5|q5
       ·exact _P fun z=>FQ.f7 _k18 1 m2 m9 lm high.eq high.w2 q0 j8 q5
       ·exact _P fun z=>FQ.f4 _k15 1 m7 q1 q3 j8 q5
      ·exact _P fun z=>FQ.f7 _k18 2 m3 m4 ie lm high.eq q0 q3 j8
      ·exact _P fun z=>FQ.f7 _k18 2 m3 m4 ie lm high.eq q0 q3 j8
     ·rcases h.highCash64 high.toHigh53 with ⟨q4,j8⟩|q4|⟨q4,j8,y8,o4⟩|⟨q4,j8,y8,o4⟩
      ·exact FQ.g13 _k23 27 m2 m7 x4 x6 av ay lm high.eq q1 q0 j3 q3 q4
      ·rcases splitMultiple53 hb0 (by decide) (7) with q5|q5
       ·exact FQ.g13 _k23 28 m2 m7 m3 x5 x6 un ut yn la high.eq q0 j3 q5
       ·exact FQ.g13 _k23 29 m2 m7 x4 un ut yn high.eq q1 q0 j3 q3 q4 q5
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f2 _k13 0 ay j8 q5
       ·rcases splitGap53 h.q.hp (by decide) (32) with q9|q9
        ·rcases step53 k (63) with q7|q7
         ·rcases splitMultiple53 hb0 (by decide) (7) with q8|q8
          ·exact _P fun z=>FQ.f9 _k20 3 m2 m3 m4 x5 x6 high.eq q0 j8 q9 q8
          ·exact _P fun z=>FQ.f8 _k19 3 m3 ie high.eq q0 q3 y8 q7 q8
         ·exact FQ.g13 _k23 30 m2 x4 w7 ut high.eq q1 q0 j3 j8 y8 q5 q9 q7
        ·exact FQ.g13 _k23 31 m2 m7 x4 x6 w7 ut ay high.eq q1 q0 j3 y8 q9
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q5|q5
       ·exact _P fun z=>FQ.f2 _k13 0 ay j8 q5
       ·rcases step53 k (64) with q9|q9
        ·rcases step53 i (0) with q7|q7
         ·exact _P fun z=>FQ.f9 _k20 4 m2 m3 x5 x6 high.eq q0 j8 y8 q9 q7
         ·rcases step53 w (129) with q8|q8
          ·rcases step53 k (63) with j0|j0
           ·rcases splitMultiple53 hb0 (by decide) (7) with y0|y0
            ·exact _P fun z=>FQ.f9 _k20 5 m2 m3 x5 x6 high.eq q0 y8 q7 q8 y0
            ·exact _P fun z=>FQ.f3 _k14 1 q3 q8 j0 y0
           ·exact FQ.g13 _k24 0 m2 x4 w7 ut q1 q0 j3 q3 q5 q7 q8 j0
          ·rcases step53 r (65) with j0|j0
           ·exact _P fun z=>FQ.f7 _k18 3 m3 m4 ie lm high.eq q0 q8 j0
           ·rcases splitGap53 h.q.hp (by decide) (32) with y0|y0
            ·exact _P fun z=>FQ.f2 _k13 2 m2 j0 y0
            ·exact FQ.g13 _k24 1 m2 m3 m4 x5 x6 w7 ut ay high.eq q0 j3 q9 y0
        ·rcases splitGap53 h.q.hp (by decide) (32) with q7|q7
         ·rcases step53 b (0) with q8|q8
          ·exact FQ.g13 _k24 2 m2 w7 ut lm high.eq q1 q0 j3 j8 q5 q9 q7 q8
          ·exact FQ.g13 _k24 3 m2 x4 w7 ut lm high.eq q1 q0 j3 q5 q9 q7 q8
         ·rcases step53 w (130) with q8|q8
          ·exact FQ.g13 _k24 4 m2 m7 x4 w7 ut ay high.eq q1 q0 j3 q9 q7 q8
          ·exact FQ.g13 _k24 5 m2 x4 x6 w7 ut ay high.eq high.w5 q1 q0 j3 q9 q8
    ·exact FQ.g13 _k24 6 m2 m7 x5 x6 un ut yn cm lm la high.eq q1 j3
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·exact FQ.g13 _k24 7 m2 m7 x5 x6 w7 yn cm hg high.eq q1 j5 o5 q2
   ·rcases h.bucket hg with q0|⟨q0,j3⟩|⟨q0,j3⟩|⟨q0,j3⟩
    ·exact FQ.g13 _k24 8 h.q.hc m2 m7 x4 w7 yn high.eq high.w2 q1 j5 o5 q2 q0
    ·exact FQ.g13 _k24 9 m2 m7 x4 x6 w7 yn high.eq high.w2 q1 j5 o5 q0 j3
    ·rcases splitGap53 h.q.hp (by decide) (32) with q3|q3
     ·exact _P fun z=>FQ.f7 _k18 4 m2 m4 high.eq high.w2 q1 j5 q0 q3
     ·exact FQ.g13 _k24 10 m2 m7 x4 x6 w7 yn high.eq q1 j5 o5 q0 j3 q3
    ·exact FQ.g13 _k24 11 m2 m7 x4 x6 w7 yn cm high.eq high.w2 q1 j5 o5 j3
theorem planE32volume0x66:EvenRules53 32 ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m5:=h.q.hc;have x4:=h.bi;have x5:=h.b0;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with q1|q1|q1
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩|⟨q2,q6,j1,j6⟩
   ·exact FQ.g12 _k21 18 m5 m3 x4 x6 un yn ay ez erz az q1 q2
   ·rcases step53 w (0) with q0|q0
    ·exact FQ.g12 _k21 19 m5 h.q.hi m3 x4 w7 un yn ezr kwz q1 q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact FQ.g12 _k21 20 m5 m3 x6 w7 un ay ez erz q1 q6 q0 q3
     ·exact FQ.g12 _k21 21 m5 m2 m3 x5 x4 x6 w7 un ay q1 q6 q3
   ·rcases step53 w (1) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q3
     ·exact FQ.g12 _k21 22 m5 x5 x4 x6 w7 un ay ez q1 j1 q0 q3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 23 m5 m3 x4 x6 w7 un ay ez q1 j1 q0 q3
     ·exact FQ.g12 _k21 24 m5 m2 m3 x5 x4 x6 w7 un q1 q0 q3
   ·rcases step53 w (1) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q3
     ·exact FQ.g12 _k21 22 m5 x5 x4 x6 w7 un ay ez q1 j1 q0 q3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 23 m5 m3 x4 x6 w7 un ay ez q1 j1 q0 q3
     ·exact FQ.g12 _k21 24 m5 m2 m3 x5 x4 x6 w7 un q1 q0 q3
   ·rcases step53 w (1) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q3
     ·exact FQ.g12 _k21 22 m5 x5 x4 x6 w7 un ay ez q1 j1 q0 q3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 23 m5 m3 x4 x6 w7 un ay ez q1 j1 q0 q3
     ·exact FQ.g12 _k21 24 m5 m2 m3 x5 x4 x6 w7 un q1 q0 q3
   ·rcases step53 w (1) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q3
     ·exact FQ.g12 _k21 22 m5 x5 x4 x6 w7 un ay ez q1 j1 q0 q3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 23 m5 m3 x4 x6 w7 un ay ez q1 j1 q0 q3
     ·exact FQ.g12 _k21 24 m5 m2 m3 x5 x4 x6 w7 un q1 q0 q3
   ·rcases step53 w (1) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f5 _k16 1 m2 q1 q6 j1 q3
     ·exact FQ.g12 _k21 22 m5 x5 x4 x6 w7 un ay ez q1 j1 q0 q3
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q3|q3
     ·exact FQ.g12 _k21 23 m5 m3 x4 x6 w7 un ay ez q1 j1 q0 q3
     ·exact FQ.g12 _k21 24 m5 m2 m3 x5 x4 x6 w7 un q1 q0 q3
  ·exact FQ.g12 _k21 25 m5 h.q.he.1 m3 h.q.hv.2 x4 x6 un ut ay erz az q1
  ·exact FQ.g12 _k21 26 m5 m2 m3 x5 x4 x6 un ut yn kwz q1
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact FQ.g13 _k24 12 h.q.hc h.q.hr h.q.hs h.b0 h.bi h.so re un ut yn hg hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w7:=h.pay.pole.1;have m1:=h.q.he.1;have m2:=h.q.he.2;have m3:=h.q.hv.1;have m4:=h.q.hv.2;have m5:=h.q.hc;have m7:=h.q.hi;have x4:=h.bi;have x6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with q1|q1
  ·rcases splitMultiple53 hb0 (by decide) (2) with q2|q2
   ·exact _P fun z=>FQ.f9 _k20 0 m2 m3 m4 h.q.ha h.b0 x6 hg high.eq q1 q2
   ·exact FQ.g13 _k24 13 m2 m3 m4 x4 un ut yn cm lm high.eq high.w2 q1 q2
  ·rcases h.bucket hg with q2|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨q0,j3⟩|q0|⟨q0,j3,o2,t6⟩|⟨q0,j3,o2,t6⟩
    ·exact FQ.g13 _k24 14 m5 m1 m7 m3 x4 x6 un ay lm high.eq q1 q2 q0
    ·rcases step53 k (21) with q3|q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 w (38) with q5|q5
       ·rcases splitMultiple53 hb0 (by decide) (1) with q9|q9
        ·exact FQ.g13 _k24 15 m5 m3 m4 x6 un ut yn hg ie la hw high.eq q9
        ·exact FQ.g13 _k24 16 m5 m2 m7 x4 x6 un ut av yn hg high.eq q5 q9
       ·rcases splitGap53 h.q.hp (by decide) (12) with q9|q9
        ·exact FQ.g13 _k24 17 m5 m2 m3 m4 un ut yn hg la high.eq q4 q5 q9
        ·exact _P fun z=>FQ.f9 _k20 1 m3 h.b0 x6 ie high.eq q2 q0 q4 q5 q9
      ·exact _P fun z=>FQ.f8 _k19 0 m3 ie high.eq high.w5 q1 q2 q0 q3 q4
     ·rcases h.vCases with q4|⟨q4,j8,y8,o4,t3,w6⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k24 18 m5 m2 m7 x4 un ut yn high.eq q2 q0 q3 q4 q5
       ·exact FQ.g13 _k24 19 m5 m1 m7 x4 un ut yn high.eq q1 q2 q0 q4 q5
      ·rcases splitMultiple53 hb0 (by decide) (2) with q5|q5
       ·exact FQ.g13 _k24 20 m5 m2 m7 x4 w7 un yn high.eq q2 q0 q3 q4 q5
       ·exact FQ.g13 _k24 21 m5 m7 x4 w7 un yn ie high.eq q1 q2 q0 q4 q5
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f2 _k13 0 ay j3 q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·rcases step53 k (19) with q5|q5
       ·rcases step53 r (26) with q9|q9
        ·exact _P fun z=>FQ.f8 _k19 4 m3 m4 h.b0 x6 hg high.eq j3 q4 q9
        ·exact FQ.g13 _k24 22 m5 m2 m3 x4 x6 w7 un hg q3 q4 q5 q9
       ·rcases h.vCases with q9|⟨q9,j4,y3,o1,o8,w0⟩
        ·exact FQ.g13 _k24 23 m5 m2 m7 x4 x6 w7 un ay high.eq q2 q4 q5 q9
        ·exact _P fun z=>FQ.f1 _k12 1 j3 j4
      ·rcases h.mains60 high.toHigh53 with ⟨q5,o3⟩|⟨q5,o3,t1,o9⟩|⟨q5,o3,t1,o9⟩|⟨q5,o3,t1,o9,t5⟩|⟨q5,o3,t1,o9,t5⟩
       ·exact _P fun z=>FQ.f1 _k12 0 q0 q5
       ·rcases h.vCases with q9|⟨q9,j4,y3,o1,o8,w0⟩
        ·exact FQ.g13 _k24 24 m5 m7 x4 w7 un ya high.eq q2 o2 q3 q4 o3 q9
        ·exact _P fun z=>FQ.f1 _k12 1 j3 j4
       ·exact FQ.g13 _k24 25 m5 m7 x4 w7 un ya ie high.eq q2 o2 q3 q4 o3
       ·rcases step53 k (26) with q9|q9
        ·exact _P fun z=>FQ.f8 _k19 1 m3 ie high.eq q2 j3 o2 q4 q9
        ·rcases step53 w (43) with q7|q7
         ·exact _P fun z=>FQ.f5 _k16 0 m1 hg high.eq j3 o3 q7
         ·exact FQ.g13 _k24 26 m5 m7 x4 w7 un ay ie high.eq q2 o2 q3 q9 q7
       ·rcases step53 k (26) with q9|q9
        ·exact _P fun z=>FQ.f8 _k19 1 m3 ie high.eq q2 j3 o2 q4 q9
        ·rcases step53 w (43) with q7|q7
         ·exact _P fun z=>FQ.f5 _k16 0 m1 hg high.eq j3 o3 q7
         ·exact FQ.g13 _k24 26 m5 m7 x4 w7 un ay ie high.eq q2 o2 q3 q9 q7
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q3|q3
     ·exact _P fun z=>FQ.f2 _k13 0 ay j3 q3
     ·rcases splitMultiple53 hb0 (by decide) (2) with q4|q4
      ·exact FQ.g13 _k24 27 m5 m2 m3 h.b0 x4 x6 w7 un ay hg high.eq o2 q4
      ·rcases h.vCases with q5|⟨q5,o3,t1,o9,t5,t7⟩
       ·rcases h.mains60 high.toHigh53 with ⟨q9,j4⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1⟩|⟨q9,j4,y3,o1,o8⟩|⟨q9,j4,y3,o1,o8⟩
        ·exact _P fun z=>FQ.f1 _k12 0 q0 q9
        ·exact FQ.g13 _k24 28 m5 m7 x4 w7 un ya high.eq q2 q3 q4 q5 j4 y3
        ·rcases step53 a (3) with q7|q7
         ·rcases step53 p (58) with q8|q8
          ·rcases step53 e (0) with j0|j0
           ·exact _P fun z=>FQ.f3 _k14 0 m7 q5 j4 j0
           ·exact FQ.g13 _k24 29 m5 m7 x4 w7 un high.eq q1 q2 q3 q4 q5 q7 j0
          ·rcases step53 e (0) with j0|j0
           ·exact _P fun z=>FQ.f3 _k14 0 m7 q5 j4 j0
           ·exact FQ.g13 _k24 29 m5 m7 x4 w7 un high.eq q1 q2 q3 q4 q5 q7 j0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q8|q8
          ·exact _P fun z=>FQ.f2 _k13 1 ay q7 q8
          ·exact FQ.g13 _k24 30 m5 m7 x4 w7 un ya high.eq high.w5 q2 q4 q5 j4 q8
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f9 _k20 2 m3 ay ie lm high.eq q1 q2 q4 q7 j0
           ·exact FQ.g13 _k24 31 m5 x4 w7 un lm high.eq q2 j3 q3 q5 j4 q8 j0
          ·exact _P fun z=>FQ.f8 _k19 2 m7 ay ie high.eq q2 o2 q7 q8
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·exact FQ.g13 _k25 0 m5 x4 w7 un ya ie lm high.eq q2 q4 q5 q7 q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f7 _k18 0 m3 m4 ie high.w5 q2 q4 q8 j0
           ·rcases step53 w (45) with y0|y0
            ·exact FQ.g13 _k25 1 m5 m1 m7 x4 w7 un hg q5 q7 q8 j0 y0
            ·rcases splitGap53 h.q.hp (by decide) (12) with y9|y9
             ·exact FQ.g13 _k25 2 m5 x4 w7 un ay ie high.eq high.w5 q2 q5 j0 y0 y9
             ·exact FQ.g13 _k25 3 m5 m1 m7 x4 w7 un ay high.eq high.w5 q2 q4 q5 y9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with q7|q7
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f9 _k20 2 m3 ay ie lm high.eq q1 q2 q4 q7 j0
           ·exact FQ.g13 _k24 31 m5 x4 w7 un lm high.eq q2 j3 q3 q5 j4 q8 j0
          ·exact _P fun z=>FQ.f8 _k19 2 m7 ay ie high.eq q2 o2 q7 q8
         ·rcases splitGap53 h.q.hp (by decide) (11) with q8|q8
          ·exact FQ.g13 _k25 0 m5 x4 w7 un ya ie lm high.eq q2 q4 q5 q7 q8
          ·rcases step53 k (26) with j0|j0
           ·exact _P fun z=>FQ.f7 _k18 0 m3 m4 ie high.w5 q2 q4 q8 j0
           ·rcases step53 w (45) with y0|y0
            ·exact FQ.g13 _k25 1 m5 m1 m7 x4 w7 un hg q5 q7 q8 j0 y0
            ·rcases splitGap53 h.q.hp (by decide) (12) with y9|y9
             ·exact FQ.g13 _k25 2 m5 x4 w7 un ay ie high.eq high.w5 q2 q5 j0 y0 y9
             ·exact FQ.g13 _k25 3 m5 m1 m7 x4 w7 un ay high.eq high.w5 q2 q4 q5 y9
       ·exact _P fun z=>FQ.f1 _k12 1 j3 o3
   ·exact FQ.g13 _k25 4 m1 m7 m3 x4 x6 un ut yn lm high.eq high.w2 q2 q6
   ·exact FQ.g13 _k25 5 m1 m7 m3 x4 x6 un ut yn lm high.eq high.w2 q2 q6
   ·exact FQ.g13 _k25 6 m1 m7 m3 x4 x6 un ut yn cm lm high.eq high.w2 q6
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert2x66

import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section ProofsPointG64Psi63
namespace ProximityPrize.SubmissionBinaryLower
namespace _F773_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def h1:=m 4 (a (s v3 v4) v7)
def h2:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def h3:=a (a (a (a (a (a (a (m 18158463 (s v0 v1)) (m 17644949 v1)) (m (-16572994) v2)) (m 4170276 v3)) (m 9523559 (s v4 v5))) (m (-13693234) v6)) (m (-3174463) (s v7 v5))) (m 297784 v8)
def h4:=m 4 (a (s v0 v1) v2)
def h5:=s (s (s h2 (m 42 v0)) (k 16)) (m 15 v15)
def h6:=m 2 (k 64)
def h7:=a (s (m 4 v2) (m 3 v0)) v1
def h8:=s (a (m 3 v6) v2) (m 2 v0)
def h9:=m 3 (k 64)
def ha:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def hb:=s (s (s (a h2 (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def hc:=a (a (a h3 (m 50 v6)) (m 249133 v9)) (m 2077499 v10)
def hd:=s (a (m 3 v4) v1) (m 2 v0)
def he:=m 2 v16
def hf:=a z0 z1
def hg:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hh:=a v4 v0
def hi:=m 4 (k 64)
def hj:=m (-3) (k 64)
def hk:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)
def hl:=m (-2) (k 64)
def hm:=s (a (a (s (m 2 v2) v4) z1) v3) v5
def y:=T (a (a (a (a (a (a h3 (m 249133 v9)) (m 2077499 v10)) (m 20 v11)) (m 377374 v12)) (m 171865 v13)) (m 278021 v14)) z0
def e:=L z0 v8
def d:=L z0 v0
def g:=L v1 v0
def b:=L z0 v11
def i:=L z0 v9
def j:=L z0 v10
def b1:=L z0 v5
def bv:=L (a v6 v5) hh
def bi:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b9:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cX:=L z0 (a (a v3 v7) v0)
def ep:=E (a (s v3 v4) v7) z0
def z:=L z0 v12
def et:=L z0 v13
def ft:=L z0 v14
def e9:=L (k 64) v11
def bK:=L (m 0 (k 64)) v14
def ec:=E h4 (k 64)
def eM:=L h6 h4
def f:=L (n (k 64)) v12
def bD:=L z0 v6
def q:=L z0 v2
def eV:=L v5 z1
def l:=L (m 2 v5) v10
def bk:=L (a (a v6 v0) v2) z1
def f3:=L (s (m 2 v7) (m 2 v0)) v15
def b3:=E h1 (k 64)
def b0:=L (m (-4) (k 64)) v13
def b5:=L hj v14
def gH:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def bF:=L z0 v4
def bp:=L (a (a hg v15) v6) v9
def t:=L (a v2 (m 3 v5)) v15
def ca:=L (a (s h2 (m 18 v10)) (m 10 v5)) v9
def bh:=L (a v0 v2) z1
def d5:=L (s (a (s h2 (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def c:=L v6 z1
def bq:=L v15 (a (a (m 2 v4) v0) z1)
def eh:=L v3 (s v15 (m 2 v7))
def A:=L v10 z0
def f6:=L (s h5 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def f7:=L (s h5 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def D:=L z0 v15
def ei:=L v6 v4
def f8:=L (a v4 (m 2 v7)) (m 2 v15)
def f9:=L (s h5 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def d6:=L (s h5 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fa:=L z0 v7
def gI:=L v9 (k 219)
def I:=L v2 z0
def gJ:=L v15 (k 3)
def gK:=L (a (k 3) z1) v15
def ej:=L (a v0 v1) z1
def gL:=E (m 4 (a (s v2 v3) v5)) (k 64)
def gM:=L (s (s (s (s hk (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def gN:=L v6 (k 219)
def dI:=E v1 z1
def gO:=E v7 z1
def gP:=L (k 2) v3
def gQ:=L (a (k 219) z1) v9
def gR:=L v7 (n z1)
def fb:=L (s h5 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dJ:=L (s (m 5 hg) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cH:=E h4 h6
def o:=L z0 v1
def gS:=L h7 (s (m 2 v3) v6)
def gT:=L (s (m 2 v6) (m 2 v0)) v7
def gU:=L v6 hh
def gV:=E (m 4 (a (s v3 v4) v6)) h6
def gW:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def ek:=E h1 h6
def cI:=L (m (-8) (k 64)) v13
def x:=L (m (-6) (k 64)) v14
def cJ:=L h9 h4
def bS:=L h9 h1
def b2:=L (m (-12) (k 64)) v13
def cb:=E v2 z1
def cK:=E v15 z1
def be:=L v5 z0
def gX:=E v6 z0
def gY:=L (k 2) v4
def cL:=L v5 (a v3 v0)
def el:=L (m 2 v2) (a v3 v0)
def fc:=L h1 (n (k 64))
def em:=L (m 3 h1) v13
def V:=L hl v14
def gZ:=L h1 hl
def en:=L (a (m (-6) (k 64)) (m 1 h1)) v14
def h:=T (a (a (a (a (a hc (m (-4724355) v16)) (m 20 v11)) (m 377374 v12)) (m 171865 v13)) (m 278021 v14)) z0
def bG:=L (s v16 (k 64)) v8
def bl:=L (k 64) v16
def dK:=L (a (m (-12) (k 64)) (m 3 h1)) v13
def h0:=L (s he v0) v4
def b6:=T (a (a (a (a (a hc (m (-4724355) v15)) (m 20 v11)) (m 377374 v12)) (m 171865 v13)) (m 278021 v14)) z0
def w:=L h7 (s (m 2 v3) v7)
def ba:=L (a v2 v5) z1
def cV:=L (s v15 (k 64)) v8
def cD:=L (k 64) v15
def bt:=L (a v0 v2) v6
def cW:=L (s (m 2 v15) v0) v4
def fd:=L z0 h1
def cl:=L h4 z0
def eo:=L h1 z0
def cE:=L (a he v15) (a v7 v4)
def fe:=L h6 v0
def ff:=E v0 (k 64)
def dY:=L h6 v15
def fg:=E v8 v15
def fh:=E v15 h9
def fi:=L (m 2 v15) (m 3 v8)
def fj:=L hi v15
def dZ:=L hi v8
def cY:=L h6 v16
def bu:=E v8 v16
def bI:=E v16 h9
def bJ:=L he (m 3 v8)
def er:=L hi v16
def dz:=L h4 (k 64)
def fk:=L v15 v4
def dA:=L (a (k 64) v6) v4
def fl:=L h6 h1
def es:=L (s (m 3 h1) (m 15 (k 64))) v13
def e0:=L v16 v4
def e1:=L v7 v4
def e2:=L (m 5 (k 64)) h4
def fm:=L (m 5 (k 64)) h1
def e3:=L (m 7 (k 64)) h4
def cZ:=L (m 7 (k 64)) h1
def b4:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def e4:=L (m (-5) (k 64)) v13
def cm:=L (m 4 (s (s (a v15 he) v7) v4)) v17
def fo:=L v17 (k 64)
def d0:=L (m (-4) (k 64)) v14
def cF:=L h6 v12
def cn:=L hi v12
def bV:=L (m 6 (k 64)) v14
def eu:=L v16 (k 64)
def bW:=L (s (m 4 v15) (m 2 hh)) v16
def e5:=L (k 64) v0
def e6:=L (m 4 v0) v1
def fp:=L v1 (k 64)
def fq:=L v1 h6
def fr:=L v1 h9
def fs:=L (m 4 v15) v12
def e7:=L h6 v13
def fu:=L v17 h6
def ev:=L v16 h6
def bC:=L (m 9 (k 64)) v13
def ew:=L v17 h9
def bX:=E v15 (k 64)
def dB:=L v16 (s (m 4 v15) (k 64))
def ey:=L (m 2 v2) v4
def e8:=L (s v17 (k 64)) v12
def bc:=E v16 (k 64)
def cG:=E v3 (s v4 v7)
def ez:=L v7 z0
def fv:=L h7 (s (m 2 v3) v4)
def fw:=L hf v4
def eA:=L v0 z0
def eB:=L v3 z0
def fx:=L hf v7
def fy:=L hf v3
def fz:=L hf v0
def fA:=L (m 2 v5) hh
def fB:=L z1 v5
def ea:=L (k 2) v10
def eC:=L v1 z1
def eD:=L (k 2) v0
def fC:=L (s v0 v1) (m 2 z0)
def fD:=L (m 2 hf) (s v4 v6)
def dC:=L (a hl (m 2 v17)) v14
def dD:=L (a hj (m 3 v18)) v13
def eb:=L (m 4 (s (s (a v15 he) v7) v4)) v18
def fE:=L z0 (s v15 v19)
def fF:=L (s v15 v19) v15
def fG:=L (s (m 4 v16) (m 2 hh)) v18
def eE:=L (s v18 (k 64)) v12
def fH:=L (s (m 4 v16) (m 2 hh)) v17
def fI:=L v17 (s (m 4 v16) (k 64))
def fJ:=L (s v16 (k 64)) v12
def eF:=L (a hl he) v14
def eG:=L (a hj (m 3 v17)) v13
def eH:=L (s (m 4 v15) (m 2 hh)) v17
def fK:=L (m 4 v16) v17
def fL:=L (m 4 v15) v16
def eI:=L h7 (s (m 2 v3) v5)
def eJ:=L (k 64) v7
def eK:=L (a v4 z1) v5
def eL:=E v5 (s (a (m 2 v7) v6) v4)
def fM:=E (m 4 (a (s v3 v4) v5)) (m 0 (k 64))
def fN:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 64))
def bR:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fO:=L (a v4 z1) v7
def r:=E v7 (s (a he v15) v4)
def fP:=L (m (-9) (k 64)) v13
def fQ:=E h4 (m 6 (k 64))
def eN:=E h1 h9
def eO:=L (m (-6) (k 64)) v13
def fR:=L (s v4 v6) (m 2 (k 28))
def fS:=L (m 2 (a (k 28) z1)) (s v4 v6)
def fT:=E h1 hi
def W:=L hj v13
def fU:=E h1 (m 5 (k 64))
def fV:=L (m 0 (k 64)) v13
def bd:=G (m 2 (s (m 3 v4) he)) (a (m 3 (s v15 v0)) v6)
def bL:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def co:=E h1 (m 6 (k 64))
def d1:=L v3 z1
def fW:=L (k 64) v5
def ed:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def fX:=L (s v2 v3) (m 2 (k 20))
def fY:=L z0 v3
def fZ:=L (k 64) v4
def g0:=E v2 (s (a (m 2 v4) v3) v0)
def g1:=L z0 (s (a (s (m 2 v0) v2) v1) v3)
def g2:=L (m 2 (a (k 20) z1)) (s v0 v1)
def g3:=L v0 (k 42)
def g4:=E v2 (s (a (m 2 v4) v3) v1)
def g5:=E v4 (k 64)
def g6:=L v0 (k 53)
def g7:=L (a (k 42) z1) v1
def eP:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def bY:=L h8 ha
def bZ:=L (s hb (m 20 ha)) (m 2 v9)
def eQ:=L hf v15
def dE:=L (a (k 53) z1) v3
def g8:=L v9 (k 194)
def eR:=L (a (k 194) z1) v9
def eS:=L v4 z1
def g9:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def ga:=E v5 (s (a (m 2 v7) v6) v3)
def gb:=E v7 (k 64)
def eT:=E (m 4 (a (s v2 v3) v5)) (m 6 (k 64))
def gc:=L (k 2) hd
def dF:=L v1 z0
def gd:=L v2 (k 53)
def gf:=E v5 (s (a (m 2 v8) v7) v3)
def gg:=E v8 (k 64)
def gh:=L (s (a (a (s (m 2 v3) v5) z1) v4) v7) hd
def gi:=L (s (s (s (s (a hk (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v7)) (m 20 hd)) (m 2 v6)
def gj:=L (a (k 53) z1) v2
def gk:=L v6 (k 194)
def dG:=L (s hb (m 20 h8)) (m 2 v9)
def ee:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def eU:=L hm (s (a (m 3 v3) v1) (m 2 v0))
def ef:=E v5 z1
def d2:=L ha z0
def dH:=L h8 z1
def d3:=L (s (s (a h2 (m 35 v6)) (k 25)) (m 21 v0)) v9
def d4:=L (m 8 (k 64)) h1
def bE:=E v16 h6
def eW:=L h1 (m 9 (k 64))
def eX:=E h1 (m 10 (k 64))
def cp:=L (m 11 (k 64)) h1
def gl:=L v9 (k 53)
def eY:=L (a (k 53) z1) v9
def gm:=L hf v1
def gn:=E v5 h6
def go:=L (k 2) (s (a (m 3 v3) v1) (m 2 v0))
def gp:=L v2 (k 85)
def gq:=L (a (k 85) z1) v0
def gr:=L (s v0 v1) (m 2 (k 42))
def gs:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gu:=L (m 2 (a (k 42) z1)) (s v4 v6)
def eZ:=L (a v0 v1) v3
def f0:=L hm z0
def gv:=L h1 (m 15 (k 64))
def gw:=E v5 h9
def gx:=L (s v2 v3) (m 2 (k 63))
def f1:=L v15 (a z1 (s v15 v17))
def cq:=E h1 (m 16 (k 64))
def eg:=L (m 2 (a (k 63) z1)) (s v4 v6)
def f2:=L (s v15 v17) (m 2 z0)
def gy:=L (k 2) h8
def gz:=L v5 (a z1 (s v5 v7))
def gA:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def gB:=E v4 (s (a (m 2 v6) v5) v2)
def gC:=L (s v5 v7) (m 2 z0)
def f4:=L (s v15 v17) v15
def f5:=L (m 2 hf) (s v15 v17)
def gD:=L v3 (k 128)
def gE:=L (a (k 128) z1) v3
def gF:=L (k 3) v15
def gG:=L (m 17 (k 64)) h1
def B:Int:=1668126
def J:Int:=1031190
def M:Int:=120
def N:Int:=2264244
def U:Int:=249133
def b7:Int:=1786704
def b8:Int:=747399
def bb:Int:=12464994
def bf:Int:=1494798
def bg:Int:=26392027
def bj:Int:=79176081
def bm:Int:=1132122
def bn:Int:=297784
def bo:Int:=515595
def br:Int:=2077499
def bs:Int:=834063
def bw:Int:=171865
def bx:Int:=278021
def bz:Int:=377374
def bA:Int:=595568
def bB:Int:=82159104
def bH:Int:=513514
def bM:Int:=19047288
def bN:Int:=3081084
def bO:Int:=343730
def bP:Int:=556042
def bQ:Int:=754748
def bT:Int:=1027028
def bU:Int:=893352
def cc:Int:=12098290
def cd:Int:=12510828
def ce:Int:=2178650
def cf:Int:=31745480
def cg:Int:=3736995
def ch:Int:=40680052
def ci:Int:=6232497
def cj:Int:=63115722
def ck:Int:=9429744
def cr:Int:=1089325
def cs:Int:=1540542
def ct:Int:=205397760
def cu:Int:=2577975
def cv:Int:=27515464
def cw:Int:=31162485
def cx:Int:=38094576
def cy:Int:=4170315
def cz:Int:=55413012
def cA:Int:=5660610
def cB:Int:=83029779
def cC:Int:=996532
def cM:=-26392027
def cN:Int:=11608394
def cO:Int:=1191136
def cP:Int:=13164588
def cQ:Int:=14689478
def cR:Int:=35613458
def cS:Int:=47430601
def cT:Int:=6349096
def cU:Int:=72189982
def d7:Int:=10311900
def d8:Int:=1112084
def d9:Int:=11573298
def da:Int:=12698192
def db:Int:=13729404
def dc:Int:=147928788
def dd:Int:=1509496
def de:Int:=15919326
def df:Int:=2054056
def dg:Int:=21038574
def dh:Int:=21921926
def di:Int:=2585476
def dj:Int:=28762586
def dk:Int:=3093570
def dl:Int:=3174548
def dm:Int:=3291147
def dn:Int:=39613754
def dp:Int:=4154998
def dq:Int:=4528488
def dr:Int:=4714872
def ds:Int:=52784054
def dt:Int:=6255414
def du:Int:=6582294
def dv:Int:=7344739
def dw:Int:=77221978
def dx:Int:=78451455
def dy:Int:=9523644
def dL:=-1488920
def dM:=-30651199
def dN:=-4576468
def dO:Int:=109674568
def dP:Int:=124649940
def dQ:Int:=125108280
def dR:Int:=126981920
def dS:Int:=127354608
def dT:Int:=142453832
def dU:Int:=189722404
def dV:Int:=332119116
def dW:Int:=349947348
def dX:Int:=821591040
@[reducible] def c0:List FQ.C:=[p [fe,ff] [1,1],p [eA,eD] [1,1]]
@[reducible] def c1:List FQ.C:=[p [e5,e6,fp] [4,1,1],p [e5,e6,fq] [4,1,1],p [e5,e6,fr] [4,1,1],p [eC,eD,fC] [1,1,1],p [eC,gq,gr] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [cl,cH] [1,-1],p [cl,cJ] [1,1],p [ec,cl] [-1,1],p [ec,cH] [1,-1],p [ec,cJ] [1,1],p [eM,dz] [1,1],p [eM,cl] [1,1],p [cH,cJ] [1,1],p [cJ,cl] [1,1],p [cJ,dz] [1,1],p [cJ,cH] [1,1],p [e2,cl] [1,1],p [e2,dz] [1,1]]
@[reducible] def c3:List FQ.C:=[p [e2,cH] [1,1],p [e3,cl] [1,1],p [e3,dz] [1,1],p [e3,cH] [1,1]]
@[reducible] def c4:List FQ.C:=[p [q,o,fv,fw,eA,eB] [4,1,1,1,3,2],p [fY,fZ,g0,g1,g2,g3] [2,2,-1,1,1,4],p [g4,g5,fQ,g6,eB,g7] [4,8,-1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [d1,o,ej,bF,fW,ed,fX] [5,3,3,3,4,1,6],p [d1,d,ee,eU,dI,ef] [2,1,1,1,-3,1],p [d1,bF,ed,gn,dF,go,gp] [7,6,2,-8,3,3,12],p [d1,d,ee,dI,ef,eU] [2,1,1,-3,1,1],p [eZ,ee,dI,ef,f0] [1,1,-5,1,1],p [d1,o,ej,bF,ed,gw,gx] [5,3,3,3,1,-4,6]]
@[reducible] def c6:List FQ.C:=[p [bF,ej,gL,gM,b1,gN,dI,gO,gP] [5,42,-10,1,60,2,-42,80,80],p [b1,q,bh,o,gS,gT,gU,gV,gW] [1,51,43,2,2,1,4,-1,1],p [q,bh,bD,o,eI,eJ,eK,eL,fM] [14,6,1,2,2,2,5,-1,1],p [q,bh,bD,o,eI,eJ,eK,eL,fN] [14,6,1,2,2,2,5,-1,1],p [eS,g9,ga,gb,eT,gc,dF,gd] [14,4,12,8,-3,6,6,12],p [o,gz,eZ,gA,gB,gC,f0] [3,1,3,1,2,1,2]]
@[reducible] def c7:List FQ.C:=[p [eS,gf,gg,eT,gh,gi,dF,gj,gk,ez] [336,76,152,23,8,8,168,412,16,164]]
@[reducible] def c8:List FQ.C:=[p [y,e,d,g,b,i,j,b1,bv,bi,b9,cX,ep,z,et,ft] [1,bn,4892872,bH,20,U,br,941157,5406737,941758,dv,601,-4169675,bz,bw,bx],p [y,e,d,g,i,j,b1,bv,bi,b9,cX,ep,z,et,e9,bK] [1,bn,4892872,bH,U,br,941157,5406737,941758,dv,601,-4169675,bz,bw,20,bx],p [y,e,f,c,d,g,b,i,l,cL,bk,el,cX,fc,em,V] [4,cO,dd,29686088,40891304,df,80,cC,8309996,8776392,25086848,20602564,25396384,7461179,687460,d8],p [y,e,f,c,d,g,i,l,cL,bk,el,cX,fc,em,e9,bK] [4,cO,dd,29686088,40891304,df,cC,8309996,8776392,25086848,20602564,25396384,7461179,687460,80,d8],p [y,e,f,c,d,g,b,i,l,cL,bk,el,cX,em,gZ,en] [4,cO,dd,29686088,40891304,df,80,cC,8309996,8776392,25086848,20602564,25396384,687460,6349095,d8]]
@[reducible] def c9:List FQ.C:=[p [y,e,f,bD,q,g,b,i,eV,l,bk,b9,f3,b3,b0,b5,gH] [1,bn,bz,154776887,187812798,bH,20,U,2194098,br,126205354,39090219,dl,-7391665,bw,bx,dl],p [y,e,f,bD,q,bF,g,b,bp,t,bk,bi,b9,b3,b0,b5,ca] [18,5360112,6792732,122359589,383824675,35543384,9243252,360,2406895,12794390,42742645,27562784,285737982,-44355022,dk,5004378,br],p [y,e,f,bD,q,bh,bF,g,b,t,bi,b9,b3,b0,b5,d5,ca] [54,16080336,20378196,258105992,1267004985,185993415,34423302,27729756,1080,67265910,39364242,914979426,-142692646,9280710,15013134,2406895,ci],p [y,e,f,c,d,g,b,bq,j,b1,bk,bi,b3,b0,b5,d5,eh] [12,3573408,dq,6753412,92370648,6162168,240,132980808,24929988,16397232,106289544,46293192,-59458345,2062380,3336252,cC,dc],p [y,e,f,bD,d,q,bF,g,b,bq,l,b9,b3,b0,b5,A,f6] [2,bA,bQ,3496655,2662844,21146268,2732872,bT,40,2491330,cT,29637458,dN,bO,bP,2194098,U],p [y,e,f,c,d,g,b,bq,j,b1,bv,bi,b9,b3,b0,b5,f7] [2,bA,bQ,3735793,1813488,bT,40,7473990,dp,6866176,5832016,6866176,9706818,dN,bO,bP,U],p [y,e,f,q,D,g,b,ei,l,bv,b9,b3,b0,b5,A,f8,f9] [2,bA,bQ,11185756,2404,bT,40,1314491,5018876,2660440,22165872,dN,bO,bP,863878,3735793,U],p [y,e,f,g,b,bq,l,bk,b3,b0,b5,A,d6,fa,gI,I,gJ] [174,51814416,65663076,89351436,3480,3150664885,552371352,2137710061,-671232316,29904510,48375654,190886526,48982531,1660967274,54615920,745990895,767937595],p [y,e,f,c,d,g,b,bq,l,b3,b0,b5,d5,A,d6,I,gK] [300,89335200,113212200,3921766705,182828610,154054200,6000,3533363130,952364400,-685177690,51559500,83406300,258502,329114700,36982197,4971898200,578664900],p [y,e,f,d,q,g,b,bq,l,b9,b3,b0,b5,A,d6,fa,gQ] [75,22333800,28303050,296308308,811004540,38513550,1500,48080,238091100,1026989545,-78198685,12889875,20851575,82278675,601,476170180,18683773],p [y,e,f,d,g,b,bq,j,b1,bv,bi,b3,b0,b5,d5,d6,gR] [295,87846280,111325330,1225946525,151486630,5900,417460045,612862205,4474011170,1457961260,2444516615,-581610165,50700175,82016195,18683773,8721458,2764436905],p [y,e,f,c,d,g,b,bq,j,b1,bk,bi,b9,b3,b0,b5,fb] [2,bA,bQ,5434505,10929452,bT,40,17439310,dp,2732872,8266608,7715532,4724158,dN,bO,bP,U],p [y,e,f,bD,q,g,bp,l,dJ,bk,bi,b9,f3,b3,b0,e9,bK] [84,25013856,31699416,503518867,1458561970,43135176,6665829,60419172,4753781,443475922,234765546,968843226,6665829,-148445264,14436660,1680,23353764],p [y,e,f,bD,q,bF,g,b,bp,t,bk,bi,b9,ek,cI,x,ca] [18,5360112,6792732,122359589,383824675,35543384,9243252,360,2406895,12794390,42742645,27562784,285737982,-44355022,dk,5004378,br],p [y,e,f,bD,q,bF,g,b,j,t,bk,bi,b9,ek,cI,x,d5] [6,b7,N,16566061,86070858,362313,bN,M,bb,7473990,14433438,7836303,73964394,-11238074,J,B,498266],p [y,e,f,bD,q,bh,bF,g,b,bp,t,bi,b9,bS,b2,ca,x] [18,5360112,6792732,79616944,383824675,42742645,35543384,9243252,360,2406895,12794390,27562784,285737982,44355022,dk,br,5004378],p [y,e,f,c,g,b,bq,l,bv,dJ,bk,bS,b2,A,eh,I,x] [12,3573408,dq,40872484,6162168,240,dc,35875152,16397232,cC,107049092,59458345,2062380,34861932,dc,91826836,3336252],p [y,e,f,d,g,b,j,dJ,bS,b2,eh,cb,cK,be,gX,gY,x] [12,3573408,dq,57276928,6162168,240,1013220,cC,59458345,2062380,dc,198875928,dc,88147536,164318808,312254808,3336252],p [y,e,f,bD,d,q,bF,g,b,bq,l,b9,bS,b2,A,f6,x] [2,bA,bQ,3496655,2662844,21146268,2732872,bT,40,2491330,cT,29637458,4576468,bO,2194098,U,bP],p [y,e,f,c,d,q,g,b,bq,j,b1,bi,b9,bS,b2,f7,x] [2,bA,bQ,3735793,7645504,11664032,bT,40,7473990,dp,da,da,9706818,4576468,bO,U,bP],p [y,e,f,q,D,g,b,ei,l,bv,b9,bS,b2,A,f8,f9,x] [2,bA,bQ,11185756,2404,bT,40,1314491,5018876,2660440,22165872,4576468,bO,863878,3735793,U,bP],p [y,e,f,c,d,g,b,bq,j,b1,dJ,bk,bi,bS,b2,d6,x] [300,89335200,113212200,100735755,3414337576,154054200,6000,2958575760,617045652,391318656,258502,2672748720,1149574740,685177690,51559500,36982197,83406300],p [y,e,f,c,d,g,b,bq,j,b1,bk,bi,b9,bS,b2,fb,x] [2,bA,bQ,5434505,10929452,bT,40,17439310,dp,2732872,8266608,7715532,4724158,4576468,bO,U,bP],p [b6,f,c,d,o,w,b,i,l,ba,cV,cD,bt,dK,cW,fd,x] [6,N,dO,dn,cN,cQ,M,bf,bb,cP,b7,79008682,cv,J,ds,2004245,B],p [b6,f,c,d,bh,o,w,b,i,l,ba,cV,cD,b3,b2,x,cW] [6,N,bB,dn,cv,cN,cQ,M,bf,bb,cP,b7,79008682,cr,J,B,ds],p [b6,f,c,d,o,w,b,i,l,ba,bt,b3,b2,dY,cW,fg,x] [6,N,dO,dn,cN,cQ,M,bf,bb,cP,cv,cr,J,79008682,ds,-1786704,B],p [b6,f,c,d,o,w,b,i,l,ba,bt,b3,b2,cW,fh,fi,x] [6,N,dO,dn,cN,cQ,M,bf,bb,cP,cv,cr,J,ds,-78413114,bA,B],p [b6,f,c,d,o,w,b,i,l,ba,bt,b3,b2,cW,fj,dZ,x] [6,N,dO,dn,cN,cQ,M,bf,bb,cP,cv,cr,J,ds,dw,b7,B],p [b6,c,d,bh,o,w,b,i,l,ba,cV,fk,dA,fl,es,z,x] [6,55934476,92397808,cv,cN,cQ,M,bf,bb,cP,b7,26559426,26224628,2004245,J,N,B],p [b6,e,d,g,b,i,j,b1,cL,bv,cG,bX,cn,bC,bV,I,ez] [1,bn,3951114,bH,20,U,br,dv,651,13693184,-4169625,4724355,bz,bw,bx,16572994,7344088],p [b6,e,c,d,g,b,i,j,cG,bX,cn,bC,bV,I,fx,be,fy] [1,bn,13693184,17644949,bH,20,U,br,9523559,4724355,bz,bw,bx,16572994,cT,cT,13693835],p [b6,e,c,o,w,b,i,j,ei,b4,bX,cn,bC,bV,I,be,fz] [3,bU,14687525,dr,dt,60,b8,ci,bg,cr,14173065,bm,bo,bs,20340026,bM,32441172]]
@[reducible] def c10:List FQ.C:=[p [b6,e,c,d,g,b,i,cL,fA,cG,bX,cn,bC,bV,I,fB,ea] [1,bn,13693184,3951114,bH,20,U,dv,cT,3174463,4724355,bz,bw,bx,16572994,13693835,br],p [b6,e,c,d,o,w,b,i,j,b4,bX,cn,bC,bV,cb,be,fD] [3,bU,14687525,32441172,dr,dt,60,b8,ci,cr,14173065,bm,bo,bs,20340026,bM,bg]]
@[reducible] def c11:List FQ.C:=[p [h,f,c,d,bh,g,b,i,j,bp,b1,t,cL,bG,bl,dK,h0,en] [4,dd,54772735,82096392,66291975,df,80,996531,8309996,1,3982587,1,29378968,cO,33086476,687460,25396380,d8],p [h,f,c,d,q,D,o,w,b,i,j,t,bG,bl,eo,dK,cE,en] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,4466760,91953597,4015086,cu,bj,cy],p [h,f,c,d,q,D,o,w,b,i,j,t,bG,bl,eo,dK,cE,x] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,4466760,91953597,8185401,cu,bj,cy],p [h,f,c,d,q,D,o,w,b,i,j,t,bG,bl,b3,b2,x,cE] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,4466760,91953597,de,cu,cy,bj],p [h,f,c,d,q,D,o,w,b,i,j,t,b3,b2,cY,cE,bu,x] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,de,cu,91953597,bj,-4466760,cy],p [h,f,c,d,q,D,o,w,b,i,j,t,b3,b2,cE,bI,bJ,x] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,de,cu,bj,-90464677,1488920,cy],p [h,f,c,d,q,D,o,w,b,i,j,t,b3,b2,cE,er,dZ,x] [15,cA,ct,cB,cR,cS,cz,cj,300,cg,cw,cf,de,cu,bj,87486837,4466760,cy],p [h,f,c,d,bh,g,b,bp,l,ba,t,bG,e0,dA,e1,es,bS,x] [1,bz,12518058,24798988,14877162,bH,20,U,br,1446699,U,bn,4426571,925993,10334335,bw,2056430,bx],p [h,f,c,d,g,b,bp,l,ba,t,bG,bt,e0,dA,e1,fm,b0,x] [1,bz,27395220,24798988,bH,20,U,br,1446699,U,bn,14877162,4426571,925993,10334335,1540835,bw,bx],p [h,f,c,d,g,b,bp,l,ba,t,bG,bt,e0,dA,e1,cZ,b2,x] [1,bz,27395220,24798988,bH,20,U,br,1446699,U,bn,14877162,4426571,925993,10334335,1540835,bw,bx],p [b6,e,c,d,o,w,b,i,j,b1,ba,cD,b4,z,eu,e4,bW,d0] [6,b7,bB,cc,ck,cd,M,bf,bb,di,ch,dw,ce,N,bg,J,bg,B],p [b6,e,c,d,o,w,b,i,j,b1,ba,cD,b4,z,e4,bW,eu,d0] [6,b7,bB,cc,ck,cd,M,bf,bb,di,ch,dw,ce,N,J,bg,bg,B],p [b6,e,c,d,o,w,b,i,j,b1,ba,cD,b4,ev,cF,e7,bW,bK] [6,b7,bB,cc,ck,cd,M,bf,bb,di,ch,dw,ce,bg,N,J,bg,B],p [b6,e,c,d,o,w,b,i,j,b1,ba,cD,b4,cF,e7,bW,ev,bK] [6,b7,bB,cc,ck,cd,M,bf,bb,di,ch,dw,ce,N,J,bg,bg,B],p [b6,e,c,d,o,w,b,i,j,b1,ba,b4,bX,cF,bC,bW,dB,bK] [6,b7,bB,cc,ck,cd,M,bf,bb,di,ch,ce,28346130,N,J,bg,bg,B],p [b6,e,c,d,o,w,b,i,j,b4,bX,cn,bC,bW,bV,I,be,dB] [6,b7,bB,cc,ck,cd,M,bf,bb,ce,28346130,N,J,bg,B,ch,cx,bg],p [b6,e,c,d,o,w,b,i,j,b4,bX,cn,bC,bW,bV,cb,be,dB] [6,b7,bB,cc,ck,cd,M,bf,bb,ce,28346130,N,J,bg,B,ch,cx,bg],p [h,e,c,q,o,b,i,j,l,t,bl,bR,fO,r,ek,z,fP,x] [16,4764544,146457092,39843346,137051480,320,3986128,4160979,29079005,14475842,98629708,72633852,13276038,-87109694,19635822,6037984,2749840,4448336]]
@[reducible] def c12:List FQ.C:=[p [h,e,f,c,q,o,w,b,i,j,t,bl,bR,r,eN,eO,d0,fR] [18,5360112,6792732,203800262,71215492,151891678,4582474,360,4484394,37394982,cx,147703218,78276228,-116370804,22663109,dk,5004378,35599178],p [h,e,f,c,d,o,w,b,i,l,t,bl,bR,r,eN,eO,d0,fS] [2,bA,bQ,17303058,4944252,14504018,310582,40,498266,dp,1462732,8697218,7610232,-9072964,1875269,bO,bP,2473078],p [h,e,c,d,q,o,b,i,j,l,t,bl,bR,r,fT,z,W,V] [10,2977840,94854692,13276038,13285558,79019156,200,2491330,5089869,15685121,10706906,58324558,42077148,-52784054,10612884,3773740,1718650,2780210],p [h,e,f,c,d,q,o,b,i,j,l,t,bl,bR,r,fU,fV,bK] [10,2977840,3773740,94854692,13276038,13285558,79019156,200,2491330,5089869,15685121,10706906,58324558,42077148,-52784054,10612884,1718650,2780210],p [h,e,c,bh,g,b,bp,ba,t,bd,r,bL,bc,co,z,b0,b5,ca] [162,48241008,1370477473,449457188,83189268,3240,21662055,301809963,179922893,732668825,2133233092,438408746,2101136394,-399195198,61134588,27842130,45039402,18697491],p [h,e,c,g,b,l,r,bc,co,z,b0,b5,A,eP,bY,bZ,I,eQ] [6,b7,22483168,bN,M,bM,dh,cU,-13729404,N,J,B,du,14803000,37239468,b8,62198496,37594532],p [h,e,c,g,b,l,r,bc,co,z,b0,b5,A,bY,bZ,I,dE,g8] [82,24418288,950367192,42108148,1640,260312936,389668358,1166733826,-53899835,30944668,14092930,22797722,89958018,86236948,30343141,1272748560,1340088932,40257376],p [h,e,c,d,D,g,b,l,r,bc,z,b0,b5,A,bY,I,dE,eR] [1,bn,5227836,9179601,5290885,bH,20,dl,-1058211,2607933,bz,bw,bx,1097049,4232674,12340320,4170276,U],p [h,e,c,d,g,b,j,r,bL,bc,co,z,b0,b5,bZ,cb,cK,be] [6,b7,bB,22436468,bN,M,bb,dh,52042468,cU,-13729404,N,J,B,b8,-108731908,14447936,cx],p [h,e,c,d,g,b,l,r,bc,co,z,b0,b5,A,dG,I,dE,eQ] [2,bA,37351688,34791632,bT,40,cT,-3857766,1733178,3797338,bQ,bO,bP,2194098,U,38128648,33495224,1366436],p [h,e,c,d,D,g,b,l,bl,r,co,z,b0,b5,A,I,dE,eR] [4,cO,54772736,70579796,da,df,80,da,6498964,-12698192,6349011,dd,687460,d8,4388196,66291976,42077148,cC],p [h,e,c,g,b,l,bt,bd,r,bc,co,z,b0,b5,A,d2,dH,d3] [3,bU,19672434,cs,60,dy,49495418,dj,dx,56025631,-10601697,bm,bo,bs,dm,d9,223564,b8],p [h,e,f,c,bh,g,b,bp,ba,t,bd,r,bL,bc,cZ,cI,ca,x] [162,48241008,61134588,1370477473,449457188,83189268,3240,21662055,301809963,179922893,732668825,2133233092,438408746,2101136394,399195198,27842130,18697491,45039402],p [h,e,f,c,q,D,g,b,l,r,bL,bc,cZ,cI,A,bY,bZ,x] [6,b7,N,37286168,41422504,7988532,bN,M,bM,dh,29606000,cU,db,J,du,22436468,b8,B],p [h,e,f,c,d,D,g,b,l,bd,r,bc,cZ,cI,A,dG,I,x] [6,b7,N,78559840,3889224,4099308,bN,M,bM,33495224,88912374,cU,db,J,du,b8,114385944,B],p [h,e,f,c,g,b,l,bt,bd,r,bc,cZ,cI,A,d2,dH,d3,x] [3,bU,bm,19672434,cs,60,dy,49495418,dj,dx,56025631,10601697,bo,dm,d9,223564,b8,bs],p [h,e,f,c,g,b,bp,ba,t,bt,bd,r,bL,bc,b2,d4,ca,x] [162,48241008,61134588,1819934661,83189268,3240,21662055,301809963,179922893,449457188,732668825,2133233092,438408746,2101136394,27842130,399195198,18697491,45039402],p [h,e,f,c,q,D,g,b,l,r,bL,bc,b2,d4,A,bY,bZ,x] [6,b7,N,37286168,41422504,7988532,bN,M,bM,dh,29606000,cU,J,db,du,22436468,b8,B],p [h,e,f,c,d,D,g,b,l,bd,r,bc,b2,d4,A,dG,I,x] [6,b7,N,78559840,3889224,4099308,bN,M,bM,33495224,88912374,cU,J,db,du,b8,114385944,B],p [h,e,f,c,g,b,l,bt,bd,r,bc,b2,d4,A,d2,dH,d3,x] [3,bU,bm,19672434,cs,60,dy,49495418,dj,dx,56025631,bo,10601697,dm,d9,223564,b8,bs],p [h,e,f,bh,g,b,l,bt,bd,r,bc,b2,d4,A,d2,dH,d3,x] [3,bU,bm,19672434,cs,60,dy,29822984,dj,dx,56025631,bo,10601697,dm,d9,223564,b8,bs],p [h,f,c,d,q,D,o,b,i,l,t,bR,r,bE,bu,W,V,eW] [5,1886870,47427346,6638019,4946156,1696623,39509578,100,1245665,10387495,3656830,dg,cM,dM,dL,859325,1390105,5306442],p [h,c,d,q,D,o,b,i,l,t,bR,r,bE,bu,W,V,eX,z] [5,47427346,6638019,4946156,1696623,39509578,100,1245665,10387495,3656830,dg,cM,dM,dL,859325,1390105,5306442,1886870],p [h,f,c,D,g,b,i,bp,t,bd,r,bE,bu,W,V,I,cp,ca] [2214,835506036,16699910177,1843768231,1136919996,44280,222887187,73160898,3833858258,12265976416,32471125542,25678773614,-659293776,380509110,615538494,32858750458,5009893332,255532377],p [h,f,q,bh,g,b,l,r,bE,bu,W,V,cp,A,eP,bY,bZ,gl] [30,11321220,2921769516,2944659836,15405420,600,95236440,1613390910,3359578950,-8933520,5155950,8340630,632565000,32911470,537803480,474299500,60128793,112783596],p [h,f,D,b,l,bd,r,bE,bu,W,V,I,cp,A,bY,bZ,eY,dF] [538,203027212,3067936544,10760,1707906824,399121352,1995256522,4775522834,-160207792,92463370,149575298,5432364952,942825312,590212362,3483905820,38192319,57648916,276270532],p [h,f,c,D,g,b,l,bd,r,bE,bu,W,V,I,cp,A,eY,gm] [1,bz,10186755,dl,7639176,20,dl,3506429,dv,5090333,-297784,bw,bx,16572994,1042569,1097049,U,7125662],p [h,f,c,d,g,b,l,bd,gs,bE,bu,W,V,I,cp,A,dG,gu] [30,11321220,240088468,39942660,15405420,600,95236440,12456650,88912374,438620026,-8933520,5155950,8340630,571929720,68647020,32911470,cg,129905454],p [h,f,bh,g,b,l,bt,bd,r,bE,bu,W,V,I,cp,A,d2,d3] [3,bm,19895998,cs,60,dy,29152292,dj,dx,55132279,-893352,bo,bs,670692,10601697,dm,d9,b8],p [h,f,c,d,o,w,b,i,j,r,bE,bu,W,V,cb,cK,be,eW] [5,1886870,68465920,27676593,18471004,dg,100,1245665,10387495,cM,dM,dL,859325,1390105,-1289326,cM,cf,5306442],p [h,c,d,o,w,b,i,j,r,bE,bu,W,V,cb,cK,be,eX,z] [5,68465920,27676593,18471004,dg,100,1245665,10387495,cM,dM,dL,859325,1390105,-1289326,cM,cf,5306442,1886870],p [h,f,c,d,g,b,j,r,bL,bE,bu,W,V,cb,cK,be,cp,bZ] [6,N,bB,22436468,bN,M,bb,dh,52042468,70403278,-1786704,J,B,-108731908,14447936,cx,db,b8]]
@[reducible] def c13:List FQ.C:=[p [h,f,c,d,q,o,b,i,j,l,t,bR,r,bI,bJ,W,V,gv] [30,11321220,284564076,39828114,39856674,237057468,600,7473990,15269607,47055363,32120718,126231444,-158352162,-180929354,2977840,5155950,8340630,31838652],p [h,d,o,w,b,i,j,r,bI,bJ,W,V,cq,z,eg,I,be,bY] [42,454176408,22508658,44076246,840,10463586,87254958,88125150,366335258,4168976,7218330,11676882,-21749775,15849708,398863428,431635614,266662032,88125150],p [h,c,d,q,o,w,b,i,eV,r,bI,bJ,W,V,cq,z,ea,gF] [15,ct,cB,3867978,cz,cj,300,cg,95236440,-79176081,-90464677,1488920,cu,cy,de,cA,cw,bj],p [h,c,d,g,b,i,j,r,bL,bI,bJ,W,V,cq,z,cb,cK,be] [3,41079552,31896273,cs,60,b8,ci,995643,dg,15568783,bn,bo,bs,-3127707,bm,-34435314,995643,bM],p [h,f,c,bh,g,b,j,bp,l,t,bd,r,bL,bI,bJ,W,V,gG] [6,N,65201860,7973958,bN,M,3908259,bf,8556735,6993702,15462446,40888434,21117576,47082078,bA,J,B,9245010],p [h,f,c,d,o,b,i,j,l,t,bd,bR,r,bL,er,dZ,W,V] [7,2641618,74975087,37680746,25597334,140,1743931,5555742,8986751,8823390,6281235,14595966,-4575651,12200926,1205757,2084488,1203055,1946147]]
@[reducible] def c14:List FQ.C:=[p [h,e,c,d,q,D,o,w,b,i,j,t,bl,b4,z,e4,cm,fo,d0] [60,17867040,dX,dV,dT,dU,94297440,dQ,1200,14947980,dP,dR,dW,dS,22642440,d7,bj,bj,16681260],p [h,e,c,d,q,D,o,w,b,i,j,t,bl,b4,cF,e7,cm,fu,bK] [60,17867040,dX,dV,dT,dU,94297440,dQ,1200,14947980,dP,dR,dW,dS,22642440,d7,bj,bj,16681260],p [h,e,c,d,q,D,o,w,b,i,j,t,bl,b4,cF,bC,cm,ew,bK] [60,17867040,dX,dV,dT,dU,94297440,dQ,1200,14947980,dP,dR,dW,dS,22642440,d7,bj,bj,16681260],p [h,e,c,d,q,D,o,w,b,i,j,t,bl,b4,ew,cF,bC,cm,bK] [60,17867040,dX,dV,dT,dU,94297440,dQ,1200,14947980,dP,dR,dW,dS,bj,22642440,d7,bj,16681260],p [h,e,c,d,o,w,b,i,j,b1,t,bv,b4,ey,e8,bc,bC,cm,bV] [3,bU,27121782,13954914,dr,dt,60,b8,ci,8495946,dq,13957770,2598821,4886777,bm,5116089,bo,bm,bs],p [b6,c,d,o,w,b,i,b1,l,ba,cV,b4,fJ,dY,eF,eG,bW,dB,eH] [6,bB,cc,ck,cd,M,bf,cv,bb,ch,b7,ce,N,8216838,B,J,23298457,17697961,dk],p [b6,c,d,o,w,b,i,j,l,bv,cV,b4,ey,dY,eF,eG,fs,fL,eH] [3,27951108,16219158,dr,dt,60,b8,3273075,2959422,13128444,bU,cr,10170013,4108419,bs,bo,bm,B,1546785],p [h,d,o,w,b,i,f1,r,bI,bJ,W,V,cq,z,eg,I,be,f2,ea] [3,41253687,2866692,4407234,60,b8,8812515,8812515,31202527,bn,bo,bs,-924090,bm,41079552,32090046,bM,8812515,ci],p [h,d,g,b,i,j,f1,r,bI,bJ,W,V,cq,z,eg,I,be,f2,gy] [3,67625627,cs,60,b8,ci,22034217,22034217,57645931,bn,bo,bs,-3127707,bm,cj,57064372,bM,22034217,7345390],p [h,c,q,o,w,b,i,j,f4,bd,bI,bJ,W,V,cq,z,be,f5,gD] [84,1001404452,46324344,316478784,359613960,1680,20927172,174509916,446469012,148823004,-215122100,8337952,14436660,23353764,-23239767,31699416,533324064,446469012,461883804],p [h,c,d,g,b,i,j,f4,r,bI,bJ,W,V,cq,z,I,be,f5,gE] [12,164318208,211739388,6162168,240,2989596,24929988,cx,-38094576,-21879164,cO,2062380,3336252,19047033,dq,198875928,76189152,cx,126231444]]
@[reducible] def c15:List FQ.C:=[p [h,c,d,q,D,g,b,i,l,t,bG,cG,b4,z,e8,cY,dC,dD,cm,eb] [20,273863680,100436092,19784624,90940788,10270280,400,4982660,41549980,14627320,5955680,-83405520,84154296,2588193,4959287,122604796,5560420,3437300,16080127,d7],p [h,c,d,q,D,g,b,i,j,t,bG,cG,b4,eE,cY,dC,dD,fH,fI,eb] [6,bB,23304710,593148,8733064,bN,M,bf,bb,da,b7,-25021656,21833230,N,29648094,B,J,8532647,5196395,5357814],p [h,c,d,q,o,w,b,i,j,b1,t,bv,bG,b4,eE,cY,dC,dD,fK,eb] [3,32546905,13192897,4663106,dr,dt,60,b8,ci,21632243,10715628,8532647,bU,4661201,bm,14824047,bs,bo,B,2678907]]
@[reducible] def c16:List FQ.C:=[p [h,c,d,g,b,i,j,b1,t,bv,fE,fF,bG,cG,b4,e8,cY,dC,dD,cm,fG] [1,12149805,3991977,bH,20,U,br,599653,1801790,1543379,1931874,1931874,bn,-4170276,3692801,bz,5103137,bx,bw,933416,bo]]
end _F773_0
private theorem _k0:FQ.allOk 1 _F773_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F773_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F773_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 3 _F773_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F773_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F773_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F773_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F773_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 15 _F773_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F773_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F773_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F773_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F773_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F773_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 18 _F773_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 19 _F773_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 20 _F773_0.c16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_psi_2_63:MixRules62 .psi 64 ⟨18158463,17644949,-16572994,4170276,9523559,-13693234,-3174463,0,297784,50,249133,2077499,-4724355,20,377374,0,171865⟩ 278021:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x7:=h.q.he.1;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u1:=h.q.hc;have u2:=h.q.hL;have u3:=h.q.hi;have u4:=h.q.hr;have u8:=h.limit;have u9:=h.cz;have k0:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q8,t7,m2⟩|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
  ·rcases compatibleZero67x0 (mix) q4 (by decide) with ⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩
   ·exact FQ.g15 _k8 0 u1 u3 k0 u9 x6 x3 un ue ezr erz kwz q4 q8 m2 t0
   ·exact FQ.g15 _k8 1 u1 u3 k0 x6 x3 un ue ezr erz kwz q4 q8 m2 t0 w0
  ·rcases compatibleZero67x1 (mix) q4 (by decide) with ⟨q2,q6⟩|⟨q2,q6,y1⟩
   ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
    ·exact FQ.g16 _k9 0 u1 u2 x7 x9 k0 u9 x6 um ut ez erz az q4 q8 q6 q0
    ·exact FQ.g16 _k9 1 u1 u2 x7 x9 u4 k0 u9 x5 av ez ezr erz q4 q8 q6 q5
    ·rcases h.zeros60 with ⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩
     ·exact FQ.g16 _k9 2 u1 u2 x7 x9 u0 u4 k0 u9 av ezr erz q4 q8 q6 q0 y0
     ·exact FQ.g16 _k9 3 u1 u2 x8 u3 k0 u9 u8 x3 un ez ezr q4 q8 q6 q0 y0
     ·exact FQ.g16 _k9 4 u1 u2 x7 u3 x9 u4 k0 u9 u8 ut erz q4 q8 q6 q3 y8
     ·exact FQ.g16 _k9 5 u1 u2 x8 u3 k0 u9 u8 x3 un ue ezr erz q4 q8 q6 y8
     ·exact FQ.g16 _k9 6 u1 u2 x9 h.q.ha k0 u9 re ut ue erz q4 q8 q6 q3 y5 y8
     ·rcases h.neg hz with q1|⟨q1,q9⟩
      ·rcases step53 p (219) with y4|y4
       ·rcases h.vCases with y3|⟨y3,t3,w6,w9,m3,m8⟩
        ·rcases step53 a (3) with t1|t1
         ·exact FQ.g16 _k9 7 u1 u2 k0 u9 u8 ut ez q4 q8 q6 q3 y8 q1 y4 y3 t1
         ·exact FQ.g16 _k9 8 u1 u2 x8 u3 k0 u9 u8 ut q4 q8 q6 q0 q3 y8 y3 t1
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
         exact _P fun z=>FQ.f8 _k6 0 x7 u0 q4 y8 q1 y4 y3 t3 vr
       ·exact FQ.g16 _k9 9 u1 u2 u3 x9 k0 u9 u8 ut erz q4 q8 q6 q3 y8 q1 y4
      ·exact FQ.g16 _k9 10 u1 u2 u3 k0 u9 u8 x3 un ue ezr q4 q8 q6 q0 y8 q1
     ·exact FQ.g16 _k9 11 u1 u2 x8 u3 k0 u9 u8 x3 un ez ezr erz q4 q8 q6 y8
   ·exact FQ.g16 _k9 12 u1 u2 x7 x9 k0 x5 ut rb ez ezr erz az q4 q8 q6 y1
  ·obtain ⟨q2,q6⟩:=compatibleZero67x2 (mix) q4 (by decide)
   rcases h.noGPay with q0|⟨q0,q5⟩|q0
   ·exact _P fun z=>FQ.f8 _k6 1 x7 x9 u0 h.b0 h.so az hz.hw q4 q0
   ·exact FQ.g16 _k9 13 u1 u2 x7 x9 u4 k0 u9 x5 av ez ezr erz q4 q8 q6 q5
   ·exact FQ.g16 _k9 14 u1 u2 x7 x9 u4 k0 u9 x3 av ez ezr erz q4 q8 q6 q0
  ·rcases h.zeros60 with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 15 u1 u2 x7 x9 u0 u4 k0 u9 x5 av ezr erz q4 q8 q6 q5
   ·rcases h.vCases with q0|⟨q0,q5,y6,t5,w8,m4⟩
    ·obtain ⟨q3,y0⟩:=compatibleZero67x3 (mix) q4 (by decide)
     exact FQ.g16 _k9 16 u1 u2 x8 k0 u9 u8 ut ue rb ez q4 q8 q2 q6 q0 y0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     obtain ⟨q3,y0⟩:=compatibleZero67x3 (mix) q4 (by decide)
     exact FQ.g16 _k9 17 u1 u2 u3 k0 u9 x3 rb q4 q8 q6 q0 q5 m4 ve vr y0
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 18 u1 u2 x7 u3 x9 u4 k0 u9 u8 ut erz q4 q8 q2 t0 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 19 u1 u2 x8 u3 x9 k0 u9 u8 x3 un ezr erz q4 q8 t0 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 20 u1 u2 x9 h.q.ha k0 u9 re ut ue erz q4 q8 q2 y1 t0 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 21 u1 u2 x8 u3 k0 u9 u8 x3 un rb ez ezr q4 q8 t0 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g16 _k9 22 u1 u2 x8 u3 k0 u9 u8 x3 un ez ezr erz q4 q8 t0 q5
  ·rcases compatibleZero67x4 (mix) q4 (by decide) with ⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·exact FQ.g15 _k8 2 u1 u2 x8 u3 k0 u9 x6 ut uk ez kz kwz q4 q8 y1
   ·exact FQ.g15 _k8 3 u1 u2 x8 u3 k0 x6 ut uk ez kz kwz q4 q8 q6 y1
   ·exact FQ.g15 _k8 4 u1 u2 x8 u3 k0 u9 x6 ut uk ez kz kwz q8 q2 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have nhp:=hp
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u2:=h.q.hL;have u3:=h.q.hi;have u5:=h.q.ha;have u9:=h.cz;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,t7⟩|⟨q4,q8,t7⟩|⟨q4,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact FQ.g17 _k11 0 u2 x8 u3 u0 h.bi u9 x6 x3 x5 un av uk cm hg q8 q2 q5
    ·exact FQ.g16 _k9 23 u2 x8 u3 k1 k2 u9 x6 ut uv cm hg ie q8 q2 q0 y6
    ·exact _P fun z=>FQ.f3 _k2 0 q4 q0
    ·exact _P fun z=>FQ.f3 _k2 1 q4 q0
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact FQ.g17 _k11 1 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hg q4 q8 q2 q5
    ·exact FQ.g17 _k11 2 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hg q4 q8 q2 y6
    ·exact _P fun z=>FQ.f3 _k2 0 q4 q0
    ·exact _P fun z=>FQ.f3 _k2 1 q4 q0
  ·rcases h.far1 hg more q4 with q2|q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k2 2 q4 q0
    ·rcases hf with q3|q3
     ·exact FQ.g16 _k9 24 u2 x8 u3 u0 k1 k2 u9 x6 ut uv cm hg q4 q8 y6 q3
     ·exact FQ.g17 _k11 3 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hg q4 q8 y6 q3
    ·exact _P fun z=>FQ.f3 _k2 3 q4 q0
    ·exact _P fun z=>FQ.f3 _k2 4 q4 q0
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q2 q3
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g16 _k9 25 u2 x8 u3 k1 k2 u9 x6 ut uv ie q4 q8 q2 q0 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g16 _k9 26 u2 x8 u3 k1 k2 u9 x6 ut uv ie q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g16 _k9 27 u2 x8 u3 k1 k2 u9 x6 ut uv ie q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
    ·rcases h.bucket hg with q3|⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0⟩
     ·exact _P fun z=>FQ.f1 _k0 0 q2 q3
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g17 _k11 4 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q2 q0 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g17 _k11 5 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k2 2 q4 q1
      ·exact FQ.g17 _k11 6 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k2 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k2 4 q4 q1
  ·rcases hp with q2|⟨q2,q6⟩|q2
   ·exact _P fun z=>FQ.f3 _k2 5 q4 q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k2 6 q4 q0
    ·exact _P fun z=>FQ.f3 _k2 5 q4 q5
    ·exact FQ.g16 _k9 28 x8 u3 u0 k1 k2 u9 x6 ut uv cm gr her q4 t7 q6 y6
    ·exact _P fun z=>FQ.f3 _k2 7 q2 q0
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k2 8 q2 q0
    ·exact _P fun z=>FQ.f3 _k2 9 q2 q5
    ·exact _P fun z=>FQ.f3 _k2 10 q2 q0
    ·exact FQ.g17 _k11 7 u2 x8 u3 u0 h.bi u9 x5 ut uv av cm gr her hw t7 q2 q5
  ·rcases costs53 mix nhp with ⟨q2,q6⟩|⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·exact _P fun z=>FQ.f3 _k2 11 q4 q2
   ·exact _P fun z=>FQ.f3 _k2 12 q4 q6
   ·exact _P fun z=>FQ.f3 _k3 0 q4 q2
   ·exact FQ.g17 _k11 8 u2 x8 u3 h.bi u9 x5 ut uv av cm ie gr her hw q4 t7 q6
  ·rcases costs53 mix nhp with ⟨q2,q6⟩|⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·exact _P fun z=>FQ.f3 _k3 1 q4 q2
   ·exact _P fun z=>FQ.f3 _k3 2 q4 q6
   ·exact _P fun z=>FQ.f3 _k3 3 q4 q2
   ·exact FQ.g17 _k11 9 u2 x8 u3 h.bi u9 x5 ut uv av cm ie gr her hw q4 q8 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u1:=h.q.hc;have u3:=h.q.hi;have u5:=h.q.ha;have u9:=h.cz;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0⟩:=eqn2
      exact FQ.g18 _k14 0 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hs hL wax1 q2 q3 y0
     ·obtain ⟨q3,y0⟩:=eqn2
      exact FQ.g17 _k11 10 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs hL wax0 wax1 q0 y0
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9⟩:=eqn2
       exact FQ.g17 _k11 11 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs hL wax1 q2 q1 q9
      ·obtain ⟨q1,q9⟩:=eqn2
       exact FQ.g17 _k11 11 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs hL wax1 q2 q1 q9
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg q5 q1
      ·obtain ⟨q1,q9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 0 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g18 _k14 1 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hs wax1 wax3 q2 q3 y8
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g17 _k11 12 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs wax0 wax1 wax3 q0 y8
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g17 _k11 13 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs wax1 wax3 q2 q1 t2
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g17 _k11 13 u1 x8 u3 k1 k2 u9 x6 x3 un uv hg hs wax1 wax3 q2 q1 t2
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg q5 q1
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 1 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g18 _k14 2 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hs wax1 wax3 q2 q3 y8
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g18 _k14 2 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hs wax1 wax3 q2 q3 y8
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g18 _k14 3 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hs wax0 wax1 wax3 q3 t2
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g17 _k11 14 u1 x8 u3 k1 k2 u9 x6 x3 un uv hs q7 wax1 wax3 q2 q0 t2
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg q5 q1
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k1 2 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g18 _k14 4 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu2 q7 wax2 q2 y5
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g18 _k14 4 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu2 q7 wax2 q2 y5
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g18 _k14 4 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu q7 wax2 q0 y5
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      rcases h.vCases with q1|⟨q1,q9,y9,t2,m0,t8⟩
      ·rcases step53 w (0) with y4|y4
       ·exact FQ.g16 _k9 29 u1 u3 h.bi u9 x6 x3 un uk ue hk q7 wax0 wax2 y5 q1 y4
       ·rcases h.uCases with y3|⟨y3,t3,w6,w9,m3⟩
        ·rcases step53 i (0) with t1|t1
         ·rcases nearDiv53 nuq2 with w1|⟨w1,m5⟩
          ·exact FQ.g17 _k11 15 u1 x8 u3 k1 k2 u9 x6 x3 hs q7 wax0 wax2 q2 y5 q1 y3 w1
          ·rcases step53 k (0) with w3|w3
           ·exact _P fun z=>FQ.f5 _k4 0 x9 k1 k2 y4 t1 w3
           ·exact FQ.g16 _k9 30 u1 x8 u3 h.bi u9 x6 x3 hk q7 wax0 wax2 y5 q1 y4 y3 w3
         ·exact FQ.g16 _k9 31 u1 x8 k1 k2 u9 x6 x3 re hs q7 wax0 wax2 y5 q1 y3 t1
        ·exact FQ.g16 _k10 0 u1 x8 u3 h.bi u9 x6 uk ur hk q7 wax0 wax2 y5 q1 y3 t3
      ·have vr:=hv q1
       rcases nearDiv53 nuq2 with y4|⟨y4,t6⟩
       ·exact FQ.g17 _k11 16 u1 x8 u3 k1 k2 u9 x6 x3 hs q7 wax0 wax2 q2 y5 q1 t8 y4
       ·rcases splitGap53 h.q.hp (by decide) (0) with y3|y3
        ·exact _P fun z=>FQ.f2 _k1 3 x8 vr y3
        ·exact FQ.g16 _k10 1 u1 x8 u3 k1 k2 u9 x6 x3 hs q7 wax0 wax2 y5 q1 t8 y3
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k15 0 x8 u3 x9 u5 h.bi u9 x6 ut av cm hk hs hL lmu2 q7 y2 y q2 q0
    ·exact FQ.g20 _k16 0 x8 u3 h.bi u9 x6 x3 un av ue yn ya cm hk hs lmu2 q7 y2 y q2 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k15 1 x8 u3 x9 u5 h.bi u9 x6 x3 av cm hk hs lmu q7 y2 y q2 q0 q3
     ·exact FQ.g18 _k14 5 x8 u3 k1 k2 u9 x6 un ut uv cm hs lmu2 q7 y2 y q2 q0 q3
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k15 2 x8 u3 x9 k1 k2 u9 x6 x3 un av ue cm hs lmu q7 y2 y q5 q3
     ·exact FQ.g18 _k14 6 x8 u3 k1 k2 u9 x6 x3 ut ue cm hs rv q7 y2 y q0 q5 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u1:=h.q.hc;have u2:=h.q.hL;have u3:=h.q.hi;have u5:=h.q.ha;have u9:=h.cz;have k0:=h.bi;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,t4⟩|⟨q7,t4⟩|⟨q7,t4⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k6 2 x9 u0 u5 k1 k2 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k6 3 x9 u0 u5 k1 k2 hg hw high.eq wax0
   ·obtain ⟨q2,q6,y1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact FQ.g17 _k11 17 u1 x8 x9 k1 u9 x6 x3 ut av hg la hw high.eq wax0 wax1 wax2 y1
   ·obtain ⟨q2,q6⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (28) with q0|q0
    ·exact FQ.g17 _k12 0 u1 u2 x8 x9 k1 k2 u9 x6 x3 av hg la high.eq wax0 wax1 q6 q0
    ·exact FQ.g17 _k12 1 u1 u2 x8 u3 k1 k2 u9 x6 ut av hg la high.eq wax0 wax1 q6 q0
   ·obtain ⟨q2,q6,y1,t0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g17 _k12 2 u1 x8 u3 x9 k1 u9 x6 x3 ut av hg la high.eq wax0 wax1 wax3 t0
   ·obtain ⟨q2,q6,y1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact FQ.g17 _k12 3 u1 u2 x8 u3 x9 k1 u9 x6 x3 ut av hg la high.eq wax0 wax2 y1
   ·obtain ⟨q2,q6,y1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,y6,t5⟩|⟨q0,q5,y6,t5⟩|⟨q0,q5,y6,t5,w8⟩|⟨q0,q5,y6,t5,w8⟩
    ·exact FQ.g17 _k12 4 u1 x8 u0 k0 u9 x5 uv av lm high.eq high.w2 q7 wax0 wax1 wax2 y1 q5
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exact _P fun z=>FQ.f6 _k5 0 x8 x9 u0 u5 hg lm q3
     ·rcases h.vCases with q1|⟨q1,q9,y9,t2,m0,t8⟩
      ·rcases step53 k (53) with y4|y4
       ·rcases step53 a (0) with y3|y3
        ·rcases step53 r (42) with t1|t1
         ·exact _P fun z=>FQ.f5 _k4 1 u5 hg high.eq q5 q3 t1
         ·exact _P fun z=>FQ.f5 _k4 2 high.eq q7 wax0 y4 y3 t1
        ·exact FQ.g17 _k12 5 u1 x8 k0 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 q5 y6 t5 q1 y3
       ·rcases step53 p (194) with y3|y3
        ·exact FQ.g17 _k12 6 u1 x8 k0 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 y6 t5 q1 y4 y3
        ·exact FQ.g17 _k12 7 u1 x8 u3 u5 k0 u9 ut high.eq q7 wax1 wax2 y1 q0 y6 q1 y4 y3
      ·exact FQ.g17 _k12 8 u1 x8 u3 k0 u9 x3 high.eq high.w2 q7 wax0 wax1 wax2 y1 t5 q1 q9 t8
    ·rcases h.vCases with q3|⟨q3,y0,y5,y8,w4,m1⟩
     ·rcases step53 k (53) with q1|q1
      ·exact _P fun z=>FQ.f8 _k6 4 x8 lm high.eq q7 wax0 q5 q3 q1
      ·rcases step53 p (194) with y4|y4
       ·rcases step53 a (0) with y3|y3
        ·exact _P fun z=>FQ.f9 _k7 0 x8 high.eq q7 wax0 y6 t5 q3 q1 y4 y3
        ·exact FQ.g17 _k12 9 u1 x8 u3 k0 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 t5 q3 q1 y3
       ·exact FQ.g17 _k12 10 u1 x8 u3 u5 k0 u9 ut hg high.eq wax0 wax1 wax2 y1 q0 q3 q1 y4
     ·exact _P fun z=>FQ.f6 _k5 1 x8 u3 high.w2 y6 q3 y0
    ·exact FQ.g17 _k12 11 u1 x8 k0 u9 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q0 q5 y6 t5
    ·exact FQ.g17 _k12 11 u1 x8 k0 u9 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q0 q5 y6 t5
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩|⟨q2,q6,y1,t0,w0⟩
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 12 u1 u2 x8 u0 k0 u9 x5 uv av lm high.eq high.w2 q7 wax0 y7 q6 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 13 u1 u2 x8 x9 u5 k0 u9 ut high.eq high.w2 q7 wax0 y7 q2 y1 t0 q5
     ·rcases h.vCases with q0|⟨q0,q5,y6,t5,w8,m4⟩
      ·obtain ⟨q3,y0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k12 14 u1 u2 x8 u3 u5 k0 u9 ut lm high.eq q7 wax0 y7 q2 t0 q0 y0
      ·exact _P fun z=>FQ.f6 _k5 1 x8 u3 high.w2 y1 q0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 15 u1 u2 x8 k0 u9 ut ie lm high.eq q7 wax0 y7 q2 q6 y1 t0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 15 u1 u2 x8 k0 u9 ut ie lm high.eq q7 wax0 y7 q2 q6 y1 t0 q5
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩|⟨q2,q6,y1,t0,w0⟩
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 16 u1 u2 x8 k0 u9 x5 uv av ie lm high.eq high.w2 q7 wax1 ge8 q6 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 17 u1 u2 x8 x9 u5 k0 u9 ut high.eq high.w2 q7 wax1 ge8 q2 y1 t0 q5
     ·rcases h.vCases with q0|⟨q0,q5,y6,t5,w8,m4⟩
      ·obtain ⟨q3,y0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g17 _k12 18 u1 u2 x8 u3 u5 k0 u9 ut lm high.eq q7 wax1 ge8 q2 t0 q0 y0
      ·exact _P fun z=>FQ.f6 _k5 1 x8 u3 high.w2 y1 q0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 19 u1 u2 x8 k0 u9 ut ie lm high.eq q7 wax1 ge8 q2 q6 y1 t0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g17 _k12 20 u1 u2 u0 k0 u9 ut ie lm high.eq q7 wax1 ge8 q2 q6 y1 t0 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,q6,y1,t0,w0,m6⟩
   ·rcases hb2 q7 with q0|⟨q0,q5⟩|q0
    ·exact FQ.g17 _k12 21 u2 x8 u3 x9 u5 k1 u9 x6 ut av la high.eq q7 t4 y y2 q0
    ·exact FQ.g17 _k12 22 x8 u3 x9 u5 k1 u9 x6 ut av la high.eq q7 t4 y y2 q0 q5
    ·rcases h.mains60 high with ⟨q3,y0⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8,w4⟩|⟨q3,y0,y5,y8,w4⟩
     ·exact FQ.g17 _k12 23 u2 x8 u5 k0 u9 x6 x5 av lm high.eq q7 t4 y y2 q2 q0 y0
     ·rcases step53 p (53) with q1|q1
      ·exact FQ.g17 _k12 24 u2 x9 u0 k0 u9 ut high.eq q7 t4 y y2 q0 q3 y0 y5 y8 q1
      ·rcases step53 b (0) with y4|y4
       ·exact FQ.g17 _k12 25 u2 u5 u9 ut lm high.eq q7 t4 y y2 q2 q0 q3 y5 y8 q1 y4
       ·exact FQ.g17 _k12 26 u2 x8 u5 k0 u9 ut lm high.eq q7 t4 y y2 q2 q0 q3 q1 y4
     ·rcases step53 r (85) with q1|q1
      ·exact _P fun z=>FQ.f6 _k5 2 x8 u5 lm q7 q2 y0 q1
      ·rcases splitGap53 h.q.hp (by decide) (42) with y4|y4
       ·exact _P fun z=>FQ.f2 _k1 4 x8 q1 y4
       ·exact FQ.g17 _k12 27 u2 x8 u3 k0 u9 ut lm high.w5 q7 t4 y y2 q2 q0 q3 y8 y4
     ·exact FQ.g17 _k12 28 u2 u0 k0 u9 ut ie lm high.eq q7 t4 y y2 q2 q0 q3 y0 y8
     ·exact FQ.g17 _k12 28 u2 u0 k0 u9 ut ie lm high.eq q7 t4 y y2 q2 q0 q3 y0 y8
   ·rcases hb2 q7 with q0|⟨q0,q5⟩|q0
    ·exact FQ.g17 _k12 29 u2 x8 u3 k1 k2 u9 x6 x3 high.eq q7 t4 y y2 q2 q6 m6 q0
    ·exact FQ.g17 _k12 30 x8 u3 k1 k2 u9 x6 x3 high.eq q7 t4 y y2 q2 q6 m6 q0 q5
    ·rcases h.mains60 high with ⟨q3,y0⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8,w4⟩|⟨q3,y0,y5,y8,w4⟩
     ·exact _P fun z=>FQ.f1 _k0 1 w0 q3
     ·exact FQ.g17 _k12 31 u2 x8 u3 k0 u9 x3 high.eq high.w2 q7 t4 y y2 q2 q6 m6 q0 y8
     ·exact _P fun z=>FQ.f6 _k5 3 x8 u3 high.w2 q2 q6 y5
     ·exact _P fun z=>FQ.f6 _k5 4 ie high.w2 q2 q6 y0
     ·exact _P fun z=>FQ.f6 _k5 4 ie high.w2 q2 q6 y0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 q7 with q2|⟨q2,q6,y1⟩|q2
   ·exact FQ.g17 _k13 0 u2 x8 u3 x9 k1 u9 x6 x3 ut av la high.eq q7 t4 y y2 q2
   ·rcases splitGap53 h.q.hp (by decide) (63) with q0|q0
    ·exact _P fun z=>FQ.f6 _k5 5 x8 x9 u0 u5 lm q7 q0
    ·rcases h.vCases with q3|⟨q3,y0,y5,y8,w4,m1⟩
     ·rcases h.uCases with q1|⟨q1,q9,y9,t2,m0⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y4|y4
       ·rcases h.mains60 high with ⟨y3,t3⟩|⟨y3,t3,w6,w9⟩|⟨y3,t3,w6,w9⟩|⟨y3,t3,w6,w9,m3⟩|⟨y3,t3,w6,w9,m3⟩
        ·exact FQ.g18 _k14 7 u3 k1 k2 u9 x6 ay high.eq q7 t4 y y2 q2 q6 q0 q3 q1 y4 y3
        ·exact FQ.g17 _k13 1 u3 k1 k2 u9 x6 x3 high.eq q7 t4 y y2 q2 q6 q0 q3 q1 w6
        ·exact FQ.g18 _k14 8 u3 k0 u9 x6 x3 ay high.eq q7 t4 y y2 q2 q6 q0 q3 q1 y4 t3
        ·exact _P fun z=>FQ.f8 _k6 5 x9 ay ie lm high.eq y4 t3
        ·exact _P fun z=>FQ.f8 _k6 5 x9 ay ie lm high.eq y4 t3
       ·rcases step53 k (128) with y3|y3
        ·exact FQ.g18 _k14 9 x8 x9 k1 k2 u9 x6 x3 ya lm q7 t4 y y2 q2 q6 q1 y4 y3
        ·exact FQ.g18 _k14 10 x8 u3 k0 u9 x6 x3 ya high.eq q7 t4 y y2 q2 q6 q3 q1 y4 y3
      ·exact FQ.g17 _k13 2 x8 u3 x9 k1 k2 u9 x6 um high.eq q7 t4 y y2 q2 q6 q9 y9
     ·exact FQ.g17 _k13 3 x8 u3 k0 u9 x6 x3 high.eq high.w2 q7 t4 y y2 q2 q6 q3 y0 m1
   ·exact FQ.g17 _k13 4 u2 x8 u0 k0 u9 x3 x5 ut av lm high.eq high.w2 q7 t4 y y2 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k13 5 u2 x8 u3 k1 u9 x6 x3 ut av lm la high.eq high.w2 q7 t4 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Psi63
section ProofsPointG64Aux63
namespace ProximityPrize.SubmissionBinaryLower
namespace _F773_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def lY:=a (a (a (a (a (a (a (m 17490687 (s v0 v1)) (m 17867660 v1)) (m (-16783686) v2)) (m 5818182 v3)) (m 8049029 (s v4 v5))) (m (-13866611) v6)) (m (-1005653) (s v7 v5))) (m 2926915 v8)
def lZ:=a (a (a (a (a (a (a (m 17828283 (s v0 v1)) (m 17755068 v1)) (m (-16677171) v2)) (m 5355542 v3)) (m 8424017 (s v4 v5))) (m (-13778960) v6)) (m (-916887) (s v7 v5))) (m 3717934 v8)
def o0:=m 4 (a (s v3 v4) v7)
def o1:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def o2:=a (a (a (a (a (a (a (m 18168937 (s v0 v1)) (m 17641456 v1)) (m (-16569690) v2)) (m 5183502 v3)) (m 8507612 (s v4 v5))) (m (-13690515) v6)) (m (-532528) (s v7 v5))) (m 4117170 v8)
def o3:=a (a (a lZ (m 18778975 v6)) (m 250692 v9)) (m 2365049 v10)
def o4:=a (a (a lY (m 50 v6)) (m 252285 v9)) (m 1835159 v10)
def o5:=m 2 (k 64)
def o6:=s (s (s o1 (m 42 v0)) (k 16)) (m 15 v15)
def o7:=a (a (a (a lY (m 252285 v9)) (m 1835159 v10)) (m 1591914 v11)) (m 372559 v12)
def o8:=m 4 (a (s v0 v1) v2)
def o9:=a (a (a o4 (m (-7053165) v15)) (m 1591914 v11)) (m 372559 v12)
def oa:=a (a (a o4 (m (-7053165) v16)) (m 1591914 v11)) (m 372559 v12)
def ob:=a (a (a o3 (m (-7322535) v15)) (m 1924587 v11)) (m 362263 v12)
def oc:=a (a (a o3 (m (-7322535) v16)) (m 1924587 v11)) (m 362263 v12)
def od:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def oe:=m 3 (k 64)
def og:=m 265316 v14
def oh:=m 320761 v14
def oi:=m 83804 v13
def oj:=m 76407 v13
def ol:=s (a (m 3 v6) v2) (m 2 v0)
def om:=a (a (a (a lZ (m 250692 v9)) (m 2365049 v10)) (m 1924587 v11)) (m 362263 v12)
def oo:=m (-2) (k 64)
def op:=a v4 v0
def oq:=s v4 v6
def os:=m 4 (a (s v3 v4) v5)
def ot:=a (a (a o2 (m 9782528 v6)) (m 249083 v9)) (m 2899739 v10)
def ou:=n (k 64)
def ov:=s (s (s (a o1 (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def ow:=a (s (m 4 v2) (m 3 v0)) v1
def ox:=s (a (m 3 v4) v1) (m 2 v0)
def oy:=m 2 v16
def oz:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def oA:=m 4 v15
def oB:=m 4 (a (s v2 v3) v5)
def oC:=m 4 (k 64)
def oD:=m (-4) (k 64)
def oE:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v7) v4)
def oF:=s (m 2 v3) v7
def bn:=T (a (a (a (a (a (a o2 (m 249083 v9)) (m 2899739 v10)) (m 2116351 v11)) (m 351873 v12)) (m 97315 v13)) (m 352725 v14)) z0
def d:=L z0 v8
def c:=L z0 v0
def o:=L v1 v0
def b:=L z0 v11
def f:=L z0 v9
def j:=L z0 v10
def b1:=L z0 v5
def bF:=L (a v6 v5) op
def b8:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b5:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dF:=L (m 2 v2) (a v3 v0)
def fN:=E (a (s v3 v4) v7) z0
def A:=L z0 v12
def fO:=L z0 v13
def iw:=L z0 v14
def ep:=L (k 64) v11
def l:=L (m (-6) (k 64)) v14
def iB:=E o8 (k 64)
def j3:=L o5 o8
def g:=L ou v12
def M:=L z0 v6
def r:=L z0 v2
def d2:=L v5 z1
def h:=L (m 2 v5) v10
def b9:=L (a (a v6 v0) v2) z1
def fo:=L (s (m 2 v7) (m 2 v0)) v15
def B:=E o0 (k 64)
def w:=L oD v13
def J:=L oD v14
def iQ:=L (a (a (s (m 8 v3) (m 4 v7)) v15) v6) (s (a (k 34) (m 31 v0)) z1)
def b3:=L (a v0 v2) z1
def cG:=L z0 v4
def bj:=L (a (a oz v15) v6) v9
def t:=L (a v2 (m 3 v5)) v15
def bE:=L (a (s o1 (m 18 v10)) (m 10 v5)) v9
def D:=L z0 v15
def d4:=L (s (a (s o1 (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def i:=L v6 z1
def be:=L v15 (a (a (m 2 v4) v0) z1)
def fr:=L v3 (s v15 (m 2 v7))
def I:=L v10 z0
def gR:=L (s o6 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def g0:=L (s o6 (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def bR:=L v6 v4
def ew:=L (a v4 (m 2 v7)) (m 2 v15)
def gS:=L (s o6 (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cH:=L (s o6 (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fs:=L z0 v7
def iS:=L v9 (k 219)
def N:=L v2 z0
def iT:=L v15 (k 3)
def jw:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def hQ:=L v15 (a z1 (s v15 v16))
def iU:=L (a (k 3) z1) v15
def gT:=L (a v0 v1) z1
def lM:=E oB (k 64)
def lN:=L (s (s (s (s oE (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v5)) (m 4 v3)) (k 3)))) (m 2 v6)
def lO:=L v6 (k 219)
def hR:=E v1 z1
def lP:=E v7 z1
def lQ:=L (k 2) v3
def iV:=L (a (k 219) z1) v9
def iW:=L v7 (n z1)
def g1:=L (s o6 (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dJ:=L (s (m 5 oz) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ft:=E o8 o5
def cS:=E o0 o5
def cs:=L (m (-8) (k 64)) v13
def g2:=L oe o8
def bS:=L oe o0
def V:=L (m (-12) (k 64)) v13
def e:=L z0 v1
def lR:=L (a op v1) z1
def lS:=L z0 (a (a v2 v5) v0)
def lT:=L oB ou
def lU:=L (s v3 v4) (m 2 (k 7))
def q:=L ow oF
def bT:=L v5 (a v3 v0)
def bM:=L (m 3 o0) v13
def gU:=E o0 ou
def f2:=L (m 2 (a (k 7) z1)) oq
def d5:=L o0 ou
def bY:=E v2 z1
def lV:=L (k 4) oF
def bf:=L v5 z0
def gV:=E v6 z0
def lW:=L v2 (a v3 v7)
def g3:=L z0 (a (a v3 v7) v0)
def iX:=L o0 oo
def ey:=L (a (m (-6) (k 64)) (m 0 o0)) v14
def b4:=T (a (a (a (a (a ot (m (-7574152) v16)) (m 2116351 v11)) (m 351873 v12)) (m 97315 v13)) (m 352725 v14)) z0
def bb:=L (s v16 (k 64)) v8
def b6:=L (k 64) v16
def dn:=L (a (m (-12) (k 64)) (m 3 o0)) v13
def lX:=L (s oy v0) v4
def bV:=T (a (a (a (a (a ot (m (-7574152) v15)) (m 2116351 v11)) (m 351873 v12)) (m 97315 v13)) (m 352725 v14)) z0
def W:=L (a v2 v5) z1
def cn:=L (s v15 (k 64)) v8
def bC:=L (k 64) v15
def bO:=L (s (m 2 v15) v0) v4
def io:=L z0 o0
def fl:=L o8 z0
def fL:=L o0 z0
def bh:=L (a oy v15) (a v7 v4)
def jx:=L v4 (k 70)
def jy:=L (a (k 70) z1) v4
def ej:=E v15 z1
def jz:=L o5 v0
def jA:=E v0 (k 64)
def ek:=L o5 v15
def fM:=E v8 v15
def de:=E v15 oe
def df:=L (m 2 v15) (m 3 v8)
def ip:=L oC v15
def cQ:=L oC v8
def cC:=L o5 v16
def eU:=E v8 v16
def eV:=E v16 oe
def eW:=L oy (m 3 v8)
def eX:=L oC v16
def hB:=L o8 (k 64)
def eY:=L o5 o0
def bW:=L (s (m 3 o0) (m 15 (k 64))) v13
def hC:=L v6 (s (a (s (s (a oF (m 4 v0)) (m 4 v2)) v1) v4) v7)
def cZ:=L (a (k 64) v6) v4
def e2:=L v16 v4
def el:=L v7 v4
def iq:=L (m 5 (k 64)) o8
def ir:=L (m 5 (k 64)) o0
def it:=L (m 7 (k 64)) o8
def cD:=L (m 7 (k 64)) o0
def bp:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def em:=L (m (-5) (k 64)) v13
def bJ:=L (m 4 (s (s (a v15 oy) v7) v4)) v17
def iu:=L v17 (k 64)
def d0:=L oo v14
def bk:=L o5 v12
def dg:=L (m 0 (k 64)) v14
def bD:=L oe v14
def en:=L oC v12
def dh:=L (m 15 (k 64)) v14
def y:=E v3 (s v4 v7)
def fP:=L v16 (k 64)
def bK:=L (s oA (m 2 op)) v16
def iv:=L (k 64) v0
def ix:=L (m 4 v0) v1
def jB:=L v1 (k 64)
def jC:=L v1 o5
def jD:=L v1 oe
def cE:=L oA v12
def eo:=L o5 v13
def iy:=L v17 o5
def fQ:=L v16 o5
def bg:=L (m 9 (k 64)) v13
def fR:=L v17 oe
def fS:=L ow (s (m 2 v3) v5)
def jE:=E v3 (s v4 v5)
def jF:=L (s (m 4 v6) (m 2 op)) v7
def jG:=L v7 (s (m 4 v6) (k 64))
def jH:=L v3 (k 9)
def bq:=E v15 (k 64)
def eZ:=L v16 (s oA (k 64))
def iz:=L oq (m 2 (k 15))
def iZ:=L (a (k 9) z1) v3
def b2:=L (a v0 v2) v6
def dG:=L (m 2 (a (k 15) z1)) oq
def j0:=L v3 (k 10)
def gF:=L (a (k 10) z1) v3
def U:=E v16 (k 64)
def jI:=L (a v0 v1) v4
def jJ:=E v2 (s v3 v5)
def jK:=L (m 2 (a (k 15) z1)) (s v3 v4)
def jL:=L v2 (k 12)
def jM:=L (k 4) (s (m 2 v2) v5)
def j1:=L (a (k 12) z1) v3
def e3:=L (m 2 v5) op
def cF:=L (m 2 v2) v4
def er:=L (s v17 (k 64)) v12
def di:=L (a oD (m 2 v17)) v14
def dj:=L (a (m (-3) (k 64)) (m 3 v18)) v13
def es:=L (m 4 (s (s (a v15 oy) v7) v4)) v18
def iA:=L (s (m 4 v16) (m 2 op)) v18
def fT:=L (s v18 (k 64)) v12
def gG:=L (s (m 4 v16) (m 2 op)) v17
def iC:=L v17 (s (m 4 v16) (k 64))
def iD:=L (s v16 (k 64)) v12
def ce:=L (a oD oy) v14
def cf:=L (a (m (-3) (k 64)) (m 3 v17)) v13
def d1:=L (s oA (m 2 op)) v17
def j2:=L (m 4 v16) v17
def cR:=L oA v16
def gH:=L (k 64) v7
def iE:=L (a v4 z1) v5
def gI:=E v5 (s (a (m 2 v7) v6) v4)
def jN:=E os (m 0 (k 64))
def jO:=E os (m 1 (k 64))
def bP:=L (a v6 v1) (a (a (s (s (a oF (m 3 v0)) (m 4 v2)) v1) v15) v0)
def j4:=L (a v4 z1) v7
def x:=E v7 (s (a oy v15) v4)
def j5:=L (m (-9) (k 64)) v13
def iF:=E o0 oe
def iG:=L (m (-6) (k 64)) v13
def iH:=E o0 oC
def dk:=L (m (-3) (k 64)) v13
def hD:=E o0 (m 5 (k 64))
def hE:=L (m 0 (k 64)) v13
def bc:=G (m 2 (s (m 3 v4) oy)) (a (m 3 (s v15 v0)) v6)
def bl:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bi:=E o0 (m 6 (k 64))
def j6:=L (k 64) v6
def jP:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v0)) v3)
def j7:=E v4 (s (a (m 2 v6) v5) v2)
def jQ:=L z0 (s (a (s (m 2 v2) v4) v3) v5)
def jR:=L v2 (k 42)
def dH:=L ol od
def bX:=L (s ov (m 20 od)) (m 2 v9)
def gJ:=L oq (m 2 (k 21))
def iI:=L v3 (k 53)
def iJ:=L (a (k 42) z1) v4
def dI:=L (a (k 53) z1) v3
def iK:=L v9 (k 194)
def fU:=L (a (k 194) z1) v9
def fV:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def fW:=L (m 2 (a (k 21) z1)) oq
def j8:=L v4 z1
def jS:=G (m 2 (s (m 3 v3) (m 2 v7))) (a (m 3 (s v6 v0)) v4)
def jT:=E v5 (s (a (m 2 v7) v6) v3)
def jU:=E v7 (k 64)
def j9:=E oB (m 6 (k 64))
def jV:=L (k 2) ox
def ja:=L v1 z0
def jW:=L v2 (k 53)
def jX:=E v5 (s (a (m 2 v8) v7) v3)
def jY:=E v8 (k 64)
def jZ:=L (s (a (a (s (m 2 v3) v5) z1) v4) v7) ox
def l0:=L (s (s (s (s (a oE (m 15 v4)) (m 42 v0)) (k 31)) (m 15 v7)) (m 20 ox)) (m 2 v6)
def l1:=L (a (k 53) z1) v2
def l2:=L v6 (k 194)
def hF:=L v7 z0
def et:=L (s ov (m 20 ol)) (m 2 v9)
def hG:=L (a z0 z1) v15
def hH:=L v3 z1
def jb:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def l3:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def jc:=E v5 z1
def e4:=L od z0
def e5:=L (s (s (a o1 (m 35 v6)) (k 25)) (m 21 v0)) v9
def gK:=L (m 5 v7) (a (a (s (a (m 4 v16) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dl:=L (m 8 (k 64)) o0
def gL:=E v16 o5
def eu:=T (a (a (a o7 (m 276335 v15)) oi) og) z0
def bQ:=T (a (a (a o7 (m 276335 v16)) oi) og) z0
def b0:=L oo v16
def d3:=L v7 op
def jd:=T (a (a (a o7 (m 276335 v17)) oi) og) z0
def z:=L oo v17
def fX:=L oo v15
def je:=L ow (s (m 2 v3) v6)
def l4:=L (s (m 2 v6) (m 2 v0)) v7
def l5:=L v6 op
def l6:=L oe (m 4 (a (s v3 v4) v6))
def l7:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def fY:=L ou v15
def hI:=L (k 2) v10
def fm:=L ou v17
def jf:=L (s v15 v16) (m 2 z0)
def jg:=L (n v0) v3
def iL:=L (a z0 z1) v7
def gM:=L ou v16
def hJ:=L (a (s v15 (m 2 v7)) z1) v3
def jh:=L (k 2) v0
def iM:=L v0 z0
def iN:=L z1 v5
def ji:=L (k 3) v15
def co:=T (a (a (a o9 (m 276335 v16)) oi) og) z0
def b7:=T (a (a (a oa (m 276335 v17)) oi) og) z0
def jj:=L z0 v16
def ev:=L z0 v17
def l8:=L v3 (k 32)
def l9:=L (a (k 32) z1) v3
def la:=L (k 64) v4
def lb:=L (a (m 2 v4) v3) (a v2 v1)
def lc:=E v3 z1
def ld:=L (k 4) (s (m 2 v0) v2)
def lf:=L v1 (k 65)
def iO:=L v1 z1
def lg:=L (a (k 65) z1) v0
def lh:=L (s v0 v1) (m 2 (k 32))
def li:=L (m 2 (a (k 32) z1)) oq
def gN:=T (a (a (a oa (m 276335 v18)) oi) og) z0
def jk:=L ou v18
def jl:=L z0 v18
def hK:=L (k 64) v18
def fp:=T (a (a (a o9 (m 276335 v17)) oi) og) z0
def iP:=L (k 64) v17
def jm:=L oe v17
def lj:=L v3 (k 12)
def f0:=L (s v17 o5) v18
def fZ:=L oe v16
def jn:=L (a z0 z1) v0
def lk:=L (s v0 v1) (m 2 z0)
def jo:=L (m 2 (a z0 z1)) oq
def hL:=T (a (a (a oa (m 276335 v19)) oi) og) z0
def hM:=L (s v17 o5) v19
def hN:=L (s v18 o5) v19
def e6:=T (a (a (a o9 (m 276335 v18)) oi) og) z0
def f1:=L (s v16 o5) v18
def jp:=L v17 (s oA (k 64))
def gO:=L oA v17
def jq:=E os o5
def ll:=L v4 (k 63)
def lm:=L (a (k 63) z1) v0
def ln:=L (s v0 v1) (m 2 (k 31))
def lo:=L (a v0 v2) v5
def lp:=L (a v4 z1) v6
def lq:=E (m 4 (a (s v3 v4) v6)) o5
def lr:=L (m 2 (a (k 31) z1)) (s v4 v5)
def ls:=L (k 3) v6
def jr:=L (k 64) v5
def js:=G (m 2 (s (m 3 v2) (m 2 v5))) (a (m 3 (s v4 v0)) v3)
def lu:=L (s v2 v3) (m 2 (k 20))
def jt:=L (m 2 (a (k 20) z1)) oq
def lv:=L (k 3) v4
def ju:=L (s v2 v3) (m 2 (k 21))
def lw:=L v15 z0
def fq:=T (a (a (a om (m 124817 v15)) oj) oh) z0
def bL:=T (a (a (a om (m 124817 v16)) oj) oh) z0
def lx:=L (k 2) v4
def dm:=T (a (a (a ob (m 124817 v16)) oj) oh) z0
def ba:=T (a (a (a oc (m 124817 v17)) oj) oh) z0
def gP:=T (a (a (a oc (m 124817 v18)) oj) oh) z0
def gQ:=T (a (a (a ob (m 124817 v17)) oj) oh) z0
def ly:=L v10 (k 2)
def lz:=L (a (k 2) z1) v10
def iR:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def hO:=T (a (a (a oc (m 124817 v19)) oj) oh) z0
def hP:=T (a (a (a ob (m 124817 v18)) oj) oh) z0
def lA:=E os (m 5 (k 64))
def lB:=L v4 (k 44)
def lC:=L oq (m 2 (k 22))
def lD:=L (a (k 44) z1) v4
def lE:=L (m 2 (a (k 22) z1)) oq
def lF:=T (a (a (a (a (a (a o3 (m (-7322535) v17)) (m 1924587 v11)) (m 362263 v12)) (m 124817 v18)) oj) oh) z0
def lG:=L oo v18
def lH:=E v7 (s (a (m 2 v17) v15) v4)
def lI:=E v17 (k 64)
def lJ:=L v9 (k 184)
def lK:=L (a (k 184) z1) v9
def lL:=L od ol
def jv:=L (k 2) ol
def bd:Int:=27953963
def bm:Int:=1591896
def bo:Int:=756855
def br:Int:=152814
def bs:Int:=1658010
def bt:Int:=2235354
def bu:Int:=249634
def bv:Int:=3849174
def bw:Int:=502824
def bx:Int:=641522
def bz:Int:=724526
def bA:Int:=7435868
def bB:Int:=9551484
def bG:Int:=146430
def bH:Int:=21130128
def bI:Int:=249083
def bN:Int:=17561490
def bU:Int:=251412
def bZ:Int:=1117677
def ca:Int:=4775742
def cb:Int:=5853830
def cc:Int:=795948
def cd:Int:=829005
def cg:Int:=1513710
def ch:Int:=194630
def ci:Int:=4232702
def cj:Int:=5505477
def ck:Int:=703746
def cl:Int:=705450
def cm:Int:=7507130
def cp:Int:=250692
def cq:Int:=501384
def cr:Int:=8234340
def ct:Int:=1055619
def cu:Int:=167608
def cv:Int:=3183828
def cw:Int:=530632
def cx:Int:=552670
def cy:Int:=583890
def cz:Int:=6823835
def cA:Int:=745118
def cB:Int:=7975084
def cI:Int:=1058175
def cJ:Int:=11010954
def cK:Int:=12351510
def cL:Int:=28793819
def cM:Int:=291945
def cN:Int:=498166
def cO:Int:=6349053
def cP:Int:=747249
def cT:Int:=1054962
def cU:Int:=12698106
def cV:Int:=2111238
def cW:Int:=2116350
def cX:Int:=2899739
def cY:Int:=7954754
def d6:Int:=252285
def d7:Int:=2926915
def d8:Int:=41382092
def d9:Int:=504570
def da:Int:=6272429
def db:Int:=7095147
def dc:Int:=753946
def dd:Int:=8699217
def dp:Int:=1086789
def dq:Int:=2116351
def dr:Int:=229221
def ds:Int:=2522850
def dt:Int:=2777032
def du:Int:=351873
def dv:Int:=352725
def dw:Int:=3670318
def dx:Int:=374451
def dy:Int:=4117170
def dz:Int:=55907926
def dA:Int:=5773761
def dB:Int:=752076
def dC:Int:=83199366
def dD:Int:=962283
def dE:Int:=97315
def dK:Int:=10556190
def dL:Int:=10581750
def dM:Int:=13647670
def dN:Int:=15919140
def dO:Int:=1835159
def dP:Int:=1924566
def dQ:Int:=2261838
def dR:Int:=24703020
def dS:Int:=2653160
def dT:Int:=2763350
def dU:Int:=2919450
def dV:Int:=29269150
def dW:Int:=3725590
def dX:Int:=63490530
def dY:Int:=7472490
def dZ:Int:=79750840
def e0:Int:=838040
def e1:Int:=8780745
def e7:Int:=11547522
def e8:Int:=1494498
def e9:Int:=1504152
def ea:Int:=15909508
def eb:Int:=2173578
def ec:Int:=2175606
def ed:Int:=22307604
def ee:Int:=458442
def ef:Int:=46111436
def eg:Int:=4730098
def eh:Int:=527481
def ei:Int:=748902
def ez:=-7613752
def eA:Int:=10119174
def eB:Int:=11723961
def eC:Int:=117239610
def eD:Int:=123515100
def eE:Int:=1283044
def eF:Int:=1449052
def eG:Int:=14820641
def eH:Int:=14871736
def eI:Int:=1610656
def eJ:Int:=18351590
def eK:Int:=195739518
def eL:Int:=292860
def eM:Int:=305628
def eN:Int:=48431596
def eO:Int:=499268
def eP:Int:=5716030
def eQ:Int:=7698348
def eR:Int:=8093186
def eS:Int:=86992170
def eT:Int:=98096852
def f3:Int:=138665610
def f4:Int:=1591914
def f5:Int:=23447922
def f6:Int:=265316
def f7:Int:=276335
def f8:Int:=28173504
def f9:Int:=3717934
def fa:Int:=372559
def fb:Int:=44461923
def fc:Int:=45151822
def fd:Int:=50760594
def fe:Int:=59282564
def ff:Int:=6052784
def fg:Int:=7043376
def fh:Int:=7520760
def fi:Int:=8331096
def fj:Int:=83804
def fk:Int:=86381457
def fu:Int:=1009140
def fv:Int:=1061264
def fw:Int:=1105340
def fx:Int:=11153802
def fy:Int:=11432060
def fz:Int:=11707660
def fA:Int:=1490236
def fB:Int:=15000045
def fC:Int:=17398434
def fD:Int:=2490830
def fE:Int:=3164886
def fF:Int:=335216
def fG:Int:=41599683
def fH:Int:=439290
def fI:Int:=5799478
def fJ:Int:=6367656
def fK:Int:=8267174
def g4:=-3806876
def g5:=-5184691
def g6:Int:=10867890
def g7:Int:=124817
def g8:Int:=13053636
def g9:Int:=14086752
def ga:Int:=14190294
def gb:Int:=150000450
def gc:Int:=15014260
def gd:Int:=1507892
def gf:Int:=1924587
def gg:Int:=1925590
def gh:Int:=2292210
def gi:Int:=23055718
def gj:Int:=2506920
def gk:Int:=26844950
def gl:Int:=32000556
def gm:Int:=320761
def gn:Int:=362263
def go:Int:=37179340
def gp:Int:=3744510
def gq:Int:=40636264
def gr:Int:=41171700
def gs:Int:=42260256
def gu:Int:=5184691
def gv:Int:=56071142
def gw:Int:=57737610
def gx:Int:=5972183
def gy:Int:=6145591
def gz:Int:=6526818
def gA:Int:=70951470
def gB:Int:=7340636
def gC:Int:=81806426
def gD:Int:=9622830
def gE:Int:=97691614
def gW:=-32133252
def gX:=-4118446
def gY:=-55907926
def gZ:=-59282564
def h0:Int:=100618434
def h1:Int:=101521188
def h2:Int:=116442864
def h3:Int:=12544858
def h4:Int:=128470824
def h5:Int:=13645720
def h6:Int:=1582443
def h7:Int:=1676080
def h8:Int:=177847692
def h9:Int:=21163510
def ha:Int:=22484444
def hb:Int:=23925252
def hc:Int:=2568815
def hd:Int:=277331220
def he:Int:=2919698
def hf:Int:=30000090
def hg:Int:=31838280
def hh:Int:=3518730
def hi:Int:=3527250
def hj:Int:=3631471
def hk:Int:=36703180
def hl:Int:=38814288
def hm:Int:=41284202
def hn:Int:=4133587
def ho:Int:=42338856
def hp:Int:=45145076
def hq:Int:=46955840
def hr:Int:=5045700
def hs:Int:=5306320
def ht:Int:=5526700
def hu:Int:=5554064
def hv:Int:=58538300
def hw:Int:=64860012
def hx:Int:=6663133
def hy:Int:=7568550
def hz:Int:=7717439
def hA:Int:=7815974
def hS:=-1865591
def hT:=-2059223
def hU:=-321332520
def hV:=-5082581
def hW:=-5431941
def hX:=-880442
def hY:=-951719
def hZ:Int:=103927698
def i0:Int:=112007764
def i1:Int:=115475220
def i2:Int:=118115478
def i3:Int:=120311928
def i4:Int:=122172026
def i5:Int:=124146276
def i6:Int:=135455466
def i7:Int:=141902940
def i8:Int:=150142600
def i9:Int:=152281782
def ia:Int:=158888766
def ib:Int:=167723778
def ic:Int:=172762914
def ie:Int:=195383228
def ig:Int:=200768436
def ih:Int:=223076040
def ii:Int:=240623856
def ij:Int:=251699556
def ik:Int:=300000900
def il:Int:=343432512
def im:Int:=415996830
def iY:=-182390906
@[reducible] def c0:List FQ.C:=[p [jz,jA] [1,1],p [jh,iM] [1,1]]
@[reducible] def c1:List FQ.C:=[p [iv,ix,jB] [4,1,1],p [iv,ix,jC] [4,1,1],p [iv,ix,jD] [4,1,1],p [iO,lg,lh] [1,1,1],p [iO,jh,lk] [1,1,1],p [iO,lm,ln] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fl,ft] [1,-1],p [fl,g2] [1,1],p [iB,fl] [-1,1],p [iB,ft] [1,-1],p [iB,g2] [1,1],p [j3,hB] [1,1],p [j3,fl] [1,1],p [ft,g2] [1,1],p [g2,fl] [1,1],p [g2,hB] [1,1],p [g2,ft] [1,1],p [iq,fl] [1,1],p [iq,hB] [1,1]]
@[reducible] def c3:List FQ.C:=[p [iq,ft] [1,1],p [it,fl] [1,1],p [it,hB] [1,1],p [it,ft] [1,1]]
@[reducible] def c4:List FQ.C:=[p [la,ft,lb,lc,ld,lf] [12,1,6,-6,2,10]]
@[reducible] def c5:List FQ.C:=[p [e,lR,lS,lT,lU] [4,4,4,1,4],p [c,jI,jJ,jK,jL,hR,jM] [1,1,-1,1,3,-1,1],p [hH,c,jb,l3,hR,jc] [2,1,1,1,-3,1],p [hH,e,gT,cG,jr,js,lu] [5,3,3,3,4,1,6],p [hH,e,gT,jr,js,lv,ju] [5,3,3,4,1,3,6]]
@[reducible] def c6:List FQ.C:=[p [e,gT,b1,j6,jP,j7,jQ,jR] [3,3,5,6,1,-1,1,9],p [r,b3,e,je,lo,lp,lq,lr] [14,4,2,2,2,6,1,2],p [hH,gT,j6,j7,jb,ju,hR,jc] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c7:List FQ.C:=[p [cG,gT,lM,lN,b1,lO,hR,lP,lQ] [5,42,-10,1,60,2,-42,80,80],p [r,b3,e,fS,jE,jF,jG,jH] [16,8,2,2,-2,1,1,6],p [r,b3,M,e,fS,gH,iE,gI,jN] [14,6,1,2,2,2,5,-1,1],p [r,b3,M,e,fS,gH,iE,gI,jO] [14,6,1,2,2,2,5,-1,1],p [j8,jS,jT,jU,j9,jV,ja,jW] [14,4,12,8,-3,6,6,12],p [b1,r,b3,e,je,l4,l5,l6,l7] [1,51,43,2,2,1,4,1,1],p [r,b3,M,e,fS,gH,gI,jq,ll] [14,6,6,2,2,12,-6,1,10],p [r,b3,e,fS,gH,iE,gI,jq,ls] [14,6,2,2,2,5,-1,1,1],p [r,b3,M,e,fS,gH,gI,lA,lB] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c8:List FQ.C:=[p [j8,jX,jY,j9,jZ,l0,ja,l1,l2,hF] [336,76,152,23,8,8,168,412,16,164]]
@[reducible] def c9:List FQ.C:=[p [bn,d,c,o,b,f,j,b1,bF,b8,b5,dF,fN,A,fO,iw] [1,dy,6519157,eh,dq,bI,cX,hc,5406269,hc,5715431,599,-5182903,du,dE,dv],p [bn,d,c,o,f,j,b1,bF,b8,b5,dF,fN,A,fO,ep,l] [1,dy,6519157,eh,bI,cX,hc,5406269,hc,5715431,599,-5182903,du,dE,dq,dv],p [bn,d,g,M,r,o,b,d2,h,dJ,b9,b8,b5,cS,cs,l] [6,dR,cV,35556728,100428362,fE,cU,7022508,5442450,cN,35553134,17960544,64186140,-12756913,cy,cW],p [bn,d,g,i,c,e,q,b,f,h,bT,bM,gU,J,f2,N] [3,cK,ct,13605869,37358721,1957981,3540424,cO,cP,dd,gz,cM,-1361545,cI,27465676,35547374],p [bn,d,g,c,o,b,f,j,d5,bM,J,bY,lV,bf,gV,fs] [1,dy,du,17641456,eh,dq,bI,cX,1834958,dE,dv,16569690,6845557,cB,13690515,eG],p [bn,d,g,c,o,b,f,j,dF,d5,bM,J,bY,bf,gV,lW] [1,dy,du,11925426,eh,dq,bI,cX,eP,1834958,dE,dv,-2837454,cB,13690515,cB],p [bn,d,g,i,c,o,f,h,bT,b9,dF,g3,d5,bM,ep,l] [1,dy,du,4201673,13439184,eh,bI,cX,ec,9488842,3540424,cB,1834958,dE,dq,dv],p [bn,d,g,i,c,o,b,f,h,bT,b9,dF,g3,bM,iX,ey] [1,dy,du,4201673,13439184,eh,dq,bI,cX,ec,9488842,3540424,cB,dE,1834958,dv]]
@[reducible] def c10:List FQ.C:=[p [bn,d,g,M,r,o,b,f,d2,h,b9,b5,fo,B,w,J,iQ] [2,cr,ck,390854714,468304180,cT,ci,cN,4351212,fI,319077760,91182900,cB,-18541919,ch,cl,cB],p [bn,d,g,M,r,b3,cG,o,b,bj,t,b8,b5,B,w,J,bE] [18,74109060,6333714,98684506,403318819,27428137,46068326,9494658,38094318,1583755,16082450,33153386,295877940,-55490659,1751670,6349050,cX],p [bn,d,g,M,r,D,o,b,t,b9,b8,b5,B,w,J,d4,bE] [54,222327180,19001142,519710417,1406899801,60461552,28483974,114282954,6790858,120294531,161644896,925643940,-172806997,5255010,19047150,1583755,dd],p [bn,d,g,i,c,o,b,be,j,b1,b9,b8,B,w,J,d4,fr] [3,cK,ct,6569822,18206370,h6,cO,28356825,dd,8980272,16803546,16452762,-14401724,cM,cI,bI,32093070],p [bn,d,g,M,c,r,cG,o,b,be,h,b5,B,w,J,I,gR] [2,cr,ck,241425,5916876,14633040,5986848,cT,ci,fD,cB,26377040,hV,ch,cl,ec,bI],p [bn,d,g,i,c,o,b,be,j,b1,bF,b8,b5,B,w,J,g0] [2,cr,ck,3735047,5067658,cT,ci,dY,fI,10119290,5830878,10119290,6450400,hV,ch,cl,bI],p [bn,d,g,r,D,o,b,j,bR,h,bF,b5,B,w,J,ew,gS] [2,cr,ck,4674512,2396,cT,ci,781634,1314189,5017844,5914480,18906946,hV,ch,cl,3735047,bI],p [bn,d,g,o,b,be,h,b9,B,w,J,I,cH,fs,iS,N,iT] [58,238795860,20408634,30593898,122748358,1050013346,231277436,712428490,-238403539,5644270,20458050,63092574,16324276,647926820,18201738,248613530,255928734],p [bn,d,g,c,r,o,b,be,h,b5,B,w,J,I,cH,fs,iV] [150,617575500,52780950,592500984,1621689020,79122150,317452650,95840,598131300,2053571260,-194393305,14597250,52908750,163170450,1198,1196238640,37360054],p [bn,d,g,c,r,o,b,be,j,b1,b8,B,w,J,d4,cH,iW] [590,2429130300,207605070,5366767540,5830696020,311213790,1248647090,834751510,1710846010,10901513560,7803406560,-1312561125,57415850,208107750,37360054,17439404,4567696700],p [bn,d,g,c,o,b,be,j,bR,b1,b9,b8,b5,B,w,J,g1] [4,16468680,1407492,39230486,2109924,8465404,34871620,11598956,5433483,1106730,27396734,16503533,2937480,-10165162,389260,1410900,cN],p [bn,d,g,M,r,o,bj,h,dJ,b9,b8,b5,fo,B,w,ep,l] [28,115280760,9852444,154422287,461253042,14769468,585209,30079772,2129705,149138634,94349634,293683230,585209,-58751982,2724820,59257828,9876300],p [bn,d,g,M,r,cG,o,b,bj,t,b9,b8,b5,bS,V,bE,l] [18,74109060,6333714,126112643,403318819,46068326,9494658,38094318,1583755,16082450,27428137,33153386,295877940,55490659,1751670,cX,6349050],p [bn,d,g,i,c,o,b,be,h,dJ,b9,b8,bS,V,I,fr,l] [3,cK,ct,342747,13971959,h6,cO,32093070,4476852,bI,31748526,8980272,14401724,cM,1755627,32093070,cI],p [bn,d,g,M,c,r,cG,o,b,be,h,b5,bS,V,I,gR,l] [2,cr,ck,241425,5916876,14633040,5986848,cT,ci,fD,cB,26377040,5082581,ch,ec,bI,cl],p [bn,d,g,i,c,r,o,b,be,j,b1,b8,b5,bS,V,g0,l] [2,cr,ck,3735047,10898536,11661756,cT,ci,dY,fI,15950168,15950168,6450400,5082581,ch,bI,cl],p [bn,d,g,r,D,o,b,j,bR,h,bF,b5,bS,V,ew,gS,l] [2,cr,ck,4674512,2396,cT,ci,781634,1314189,5017844,5914480,18906946,5082581,ch,3735047,bI,cl],p [bn,d,g,i,c,o,b,be,j,b1,dJ,b9,b8,bS,V,cH,l] [30,eD,dK,51567075,272370946,15824430,dX,256744560,78561162,64509696,351292,189112980,153988860,74482255,dU,3209307,dL],p [bn,d,g,i,c,o,b,be,j,b1,b9,b8,b5,bS,V,g1,l] [2,cr,ck,5433483,14181760,cT,ci,17435810,fI,5986848,8264884,10968508,1468740,5082581,ch,bI,cl],p [bV,g,i,c,b3,e,q,b,f,h,W,cn,bC,dn,bO,io,l] [6,cV,f5,gv,gq,fK,fy,cU,e8,fC,g8,dR,97823236,cy,fe,3810893,cW],p [bV,g,i,c,b3,e,q,b,f,h,W,cn,bC,B,V,l,bO] [6,cV,f5,gv,gq,fK,fy,cU,e8,fC,g8,dR,97823236,hT,cy,cW,fe],p [bV,g,i,c,b3,e,q,b,f,h,W,B,V,ek,bO,fM,l] [6,cV,f5,gv,gq,fK,fy,cU,e8,fC,g8,hT,cy,97823236,fe,-24703020,cW],p [bV,g,i,c,b3,e,q,b,f,h,W,B,V,bO,de,df,l] [6,cV,f5,gv,gq,fK,fy,cU,e8,fC,g8,hT,cy,fe,-89588896,cr,cW],p [bV,g,i,c,b3,e,q,b,f,h,W,B,V,bO,ip,cQ,l] [6,cV,f5,gv,gq,fK,fy,cU,e8,fC,g8,hT,cy,fe,73120216,dR,cW],p [bV,i,c,b3,e,q,b,f,h,W,cn,bC,eY,bW,A,l,bO] [6,f5,gv,gq,fK,fy,cU,e8,fC,g8,dR,97823236,3810893,cy,cV,cW,fe],p [bV,d,r,e,q,b,f,d2,h,b2,y,bq,bk,bg,bD,dG,j0] [1,dy,43087492,10590536,11118017,dq,bI,ec,cX,15185114,-10585489,7574152,du,dE,dv,19093101,27638021],p [bV,d,M,c,o,b,f,h,y,bq,bk,bg,bD,dG,N,gF,I] [1,dy,4067097,17641456,eh,dq,bI,3987542,532528,7574152,du,dE,dv,cB,16569690,eP,1087803],p [bV,d,c,b3,o,b,f,h,W,b2,y,bq,bk,bg,bD,dG,j1] [1,dy,32035540,10326987,eh,dq,bI,cX,ec,4067097,532528,7574152,du,dE,dv,cB,eP],p [bV,d,c,e,q,b,f,j,h,bT,bF,y,cF,bq,en,bg,dh] [2,cr,17089840,1756870,2811832,ci,cN,3230663,hc,2996564,hA,-1746776,10946026,15148304,ck,ch,cl],p [eu,d,c,e,q,b,f,j,b1,bF,b8,b5,fN,A,D,fO,iw] [1,d7,5191484,377273,300,f4,d6,dO,1568608,5475368,1568308,6822935,-5817582,fa,f7,fj,f6],p [eu,d,c,e,q,f,j,b1,bF,b8,b5,fN,A,D,fO,ep,l] [1,d7,5191484,377273,300,d6,dO,1568608,5475368,1568308,6822935,-5817582,fa,f7,fj,f4,f6],p [eu,d,g,fX,r,b3,cG,e,b,h,dJ,b9,b5,cS,cs,I,l] [2,cb,cA,cx,28737914,10832994,3995352,dc,cv,8052516,168190,3994152,23739070,-4590991,cu,8418758,cw]]
@[reducible] def c11:List FQ.C:=[p [eu,d,g,i,c,e,q,b,f,bM,gU,fY,J,f2,N,bf,hI] [3,e1,bZ,13645870,gl,cY,cz,ca,bo,bU,-1705955,cd,cc,bd,gi,bH,cj],p [eu,d,g,c,jg,e,b,f,j,bM,gU,fY,J,f2,N,bf,hF] [2,cb,cA,34980174,1200,dc,cv,d9,dw,cu,-3411615,cx,cw,27733222,33567372,g9,13646470],p [eu,d,g,i,r,e,q,b,f,j,b9,d5,bM,fY,J,bf,iL] [4,fz,fA,42225926,57043462,29242314,27734422,fJ,fu,gB,13240518,7043381,fF,fw,fv,f8,dz],p [eu,d,g,c,e,b,f,j,dF,d5,bM,fY,J,f2,bY,bf,gV] [4,fz,fA,42667408,gd,fJ,fu,gB,27295340,5,fF,fw,fv,f8,12544064,f8,27292940],p [eu,d,g,fX,i,c,e,f,h,bT,b9,dF,g3,d5,bM,ep,l] [4,fz,fA,fw,15937916,54022432,gd,fu,gB,13492232,39528528,13803108,f8,7043381,fF,fJ,fv],p [eu,d,g,fX,i,c,e,b,f,h,bT,b9,dF,g3,bM,iX,ey] [4,fz,fA,fw,15937916,54022432,gd,fJ,fu,gB,13492232,39528528,13803108,f8,fF,7043381,fv],p [fq,d,c,r,o,q,b,f,j,bR,b8,b5,fN,A,D,fO,iw] [2,bA,22965877,6748436,145831,599,bv,cq,eg,7507729,cm,12543061,-10709886,bz,bu,br,bx],p [fq,d,c,r,o,q,f,j,bR,b8,b5,fN,A,D,fO,ep,l] [2,bA,22965877,6748436,145831,599,cq,eg,7507729,cm,12543061,-10709886,bz,bu,br,bv,bx],p [fq,d,g,fX,r,o,b,d2,h,dJ,b9,b8,b5,d3,cS,cs,l] [2,bA,bz,bu,8794256,bG,bv,5608584,719026,167128,12967242,4986580,9604098,12968440,-4349051,br,bx],p [fq,d,g,i,c,e,q,b,f,h,bT,bM,gU,fY,J,f2,N] [3,fx,dp,15320093,34667562,3275752,3495397,dA,dB,db,fi,dr,-873847,dx,dD,26016787,36049925],p [fq,d,g,c,o,b,f,j,dF,d5,bM,fY,J,f2,bY,bf,gV] [4,eH,eF,45930556,eL,eQ,1002768,9460196,25089716,3,eM,eO,eE,30028520,16529252,30028520,25087320],p [fq,d,g,fX,i,c,o,f,h,bT,b9,dF,g3,d5,bM,ep,l] [4,eH,eF,eO,16370332,54647544,eL,1002768,9460196,11108128,38745508,13981588,30028520,7507133,eM,eQ,eE],p [fq,d,g,fX,i,c,o,b,f,h,bT,b9,dF,g3,bM,iX,ey] [4,eH,eF,eO,16370332,54647544,eL,eQ,1002768,9460196,11108128,38745508,13981588,30028520,eM,7507133,eE]]
@[reducible] def c12:List FQ.C:=[p [bn,d,g,i,o,b,be,jw,h,hQ,B,w,J,d4,I,cH,N,iU] [30,eD,dK,392912455,15824430,dX,305695350,28043640,119626260,28043640,-74482255,dU,dL,351292,32634090,3209307,497090700,82263810],p [b4,g,i,c,b3,o,b,f,j,bj,b1,t,bT,bb,b6,dn,lX,ey] [1,du,3749174,14167512,16410877,eh,dq,90270,cX,158813,123141,158813,7621786,dy,11222682,dE,7339832,dv],p [b4,g,i,c,r,D,e,q,b,f,j,t,bb,b6,fL,dn,bh,ey] [30,dK,eC,eK,eN,eT,h0,h2,dX,dY,eS,dZ,eD,251985924,10586817,dU,h8,dL],p [b4,g,i,c,r,D,e,q,b,f,j,t,bb,b6,fL,dn,bh,l] [30,dK,eC,eK,eN,eT,h0,h2,dX,dY,eS,dZ,eD,251985924,10586817,dU,h8,dL],p [b4,g,i,r,D,e,q,b,f,j,t,bb,b6,B,V,l,bh,jx] [3,ct,eB,30941762,29383637,16586494,18168937,cO,cP,dd,cB,cK,64346496,5196842,cM,cI,37358721,32623253],p [b4,g,i,c,D,e,q,b,f,h,t,bb,B,V,l,bh,jy,N] [1,du,3907987,10724416,1003289,1954026,2481507,dq,bI,cX,725202,dy,-55122,dE,dv,1728491,6999609,5918460],p [b4,g,i,c,e,q,b,f,j,bb,b6,B,V,l,bh,bY,ej,bf] [10,hh,39079870,65246506,33539478,hl,h9,fD,28997390,gr,83995308,6448389,973150,hi,fe,10439748,gZ,dZ],p [b4,g,i,c,r,D,e,q,b,f,j,t,B,V,cC,bh,eU,l] [30,dK,eC,eK,eN,eT,h0,h2,dX,dY,eS,dZ,19345167,dU,251985924,h8,-123515100,dL],p [b4,g,i,c,r,D,e,q,b,f,j,t,B,V,bh,eV,eW,l] [30,dK,eC,eK,eN,eT,h0,h2,dX,dY,eS,dZ,19345167,dU,h8,-210814224,gr,dL],p [b4,g,i,c,r,D,e,q,b,f,j,t,B,V,bh,eX,cQ,l] [30,dK,eC,eK,eN,eT,h0,h2,dX,dY,eS,dZ,19345167,dU,h8,h4,eD,dL],p [b4,M,c,D,e,b,f,h,t,bb,hC,cZ,eY,bW,A,l,bh,N] [8,34659004,85795328,8026312,10669194,16930808,1992664,23197912,5801616,32937360,14889042,51033858,5258043,778520,2814984,2821800,13827928,67199736],p [b4,i,c,e,q,b,f,j,bb,b6,bW,cS,A,l,bh,bY,ej,bf] [10,39079870,65246506,33539478,hl,h9,fD,28997390,gr,83995308,973150,3528939,hh,hi,fe,10439748,gZ,dZ],p [b4,g,i,c,b3,o,b,bj,h,W,t,bb,e2,cZ,el,bW,bS,l] [2,ck,274268,49624266,29784500,cT,ci,cN,fI,2856714,cN,cr,6913964,7043540,17410052,ch,4171973,cl],p [b4,g,i,c,b3,o,b,bj,h,W,t,bb,e2,cZ,el,ir,w,l] [2,ck,274268,49624266,29784500,cT,ci,cN,fI,2856714,cN,cr,6913964,7043540,17410052,3588083,ch,cl],p [b4,g,i,c,b3,o,b,bj,h,W,t,bb,e2,cZ,el,cD,V,l] [2,ck,274268,49624266,29784500,cT,ci,cN,fI,2856714,cN,cr,6913964,7043540,17410052,3588083,ch,cl],p [bV,d,i,c,e,q,b,f,j,b1,W,bC,y,A,fP,em,bK,d0] [3,cK,eB,hz,hn,eP,cO,cP,dd,he,gk,36560108,gX,ct,eG,cM,eG,cI],p [bV,d,i,c,e,q,b,f,j,b1,W,bC,y,A,em,bK,fP,d0] [3,cK,eB,hz,hn,eP,cO,cP,dd,he,gk,36560108,gX,ct,cM,eG,eG,cI],p [bV,d,i,c,e,q,b,f,j,b1,W,bC,y,fQ,bk,eo,bK,dg] [3,cK,eB,hz,hn,eP,cO,cP,dd,he,gk,36560108,gX,eG,ct,cM,eG,cI],p [bV,d,i,c,e,q,b,f,j,b1,W,bC,y,bk,eo,bK,fQ,dg] [3,cK,eB,hz,hn,eP,cO,cP,dd,he,gk,36560108,gX,ct,cM,eG,eG,cI],p [bV,d,i,b3,o,b,f,h,W,y,bq,bk,bg,bK,eZ,bD,iz,iZ] [1,dy,27968443,14394084,eh,dq,bI,cX,ec,532528,7574152,du,dE,16017770,16017770,dv,24060456,eP],p [b4,d,M,c,o,b,f,d2,t,y,U,bk,bg,bD,dG,N,gF,bE] [18,74109060,29711661,317546208,9494658,38094318,1583755,71058037,14498695,67580284,136334736,6333714,1751670,6349050,85556732,283755725,276872880,cX]]
@[reducible] def c13:List FQ.C:=[p [b4,d,r,e,q,b,f,j,h,t,b6,bP,j4,x,cS,A,j5,l] [2,cr,9802580,16268312,1691326,ci,cN,5193534,605944,4912760,10309164,hA,4361106,-12728734,2161899,ck,ch,cl],p [b4,d,g,i,c,r,e,b,f,j,h,t,b6,bP,x,iF,iG,dg] [10,gr,hh,265582,26432218,10028528,72353766,h9,fD,19824384,9173006,20468276,42823608,hl,gZ,6448389,973150,hi],p [b4,d,i,c,r,e,b,f,j,h,t,b6,bP,x,iH,A,dk,bD] [10,gr,265582,26432218,10028528,72353766,h9,fD,19824384,9173006,20468276,42823608,hl,gZ,6448389,hh,973150,hi],p [b4,d,g,i,c,r,e,b,f,j,h,t,b6,bP,x,hD,hE,d0] [10,gr,hh,265582,26432218,10028528,72353766,h9,fD,19824384,9173006,20468276,42823608,hl,gZ,6448389,973150,hi],p [b4,d,i,o,b,bj,W,t,b2,bc,x,bl,U,bi,A,w,l,bE] [162,666981540,85236393,85451922,342848862,14253795,211411587,273191837,375303020,778418471,2206805626,456095834,2526949992,-499415931,57003426,15765030,57141450,26097651],p [b4,d,o,b,h,x,U,bi,A,w,l,I,dH,bX,N,gJ,iI,iJ] [2,cr,cT,ci,cB,14901543,44951390,-6561800,ck,ch,cl,ec,12410713,bI,20728667,17005452,5916876,40384673],p [b4,d,i,o,b,h,x,U,bi,A,w,l,I,bX,N,gJ,dI,iK] [3,cK,13000789,h6,cO,11962626,12601040,47924536,-2750864,ct,cM,cI,3263409,1260104,49709070,1276828,54951210,1772959],p [b4,d,c,D,o,b,h,x,U,bi,A,w,l,I,dH,N,dI,fU] [16,65874720,219735504,79432620,8439696,33861616,63800672,-48168724,24848984,6356319,5629968,1557040,5643600,17404848,31263896,233851144,108361308,3985328],p [b4,d,M,c,o,b,h,x,U,bi,A,w,l,I,fV,bX,N,fW] [2,cr,3152534,24821426,cT,ci,cB,11943105,39034514,hV,ck,ch,cl,ec,9452275,bI,33139380,20420783],p [b4,d,i,c,o,b,j,x,bl,U,bi,A,w,l,bX,bY,ej,bf] [6,dR,f5,25686670,fE,cU,fC,15408532,48777608,76261976,-15247743,cV,cy,cW,cP,-95692292,7936042,47850504],p [b4,d,i,c,o,b,h,x,U,bi,A,w,l,I,et,N,dI,hG] [4,16468680,35558588,69569492,2109924,8465404,15950168,-10968508,8359592,5765485,1407492,389260,1410900,4351212,cN,76242080,63722588,5986848],p [b4,d,i,c,D,o,b,h,b6,x,bi,A,w,l,I,N,dI,fU] [2,cr,hA,35282912,cB,cT,ci,cB,801864,-7975084,2260035,ck,ch,cl,ec,33139380,19407144,cN],p [b4,d,M,r,o,b,h,b2,bc,x,U,bi,A,w,l,I,e4,e5] [6,dR,22165388,8422200,fE,cU,hb,107840340,60768206,156871584,116115256,-22720233,cV,cy,cW,gz,32905524,e8],p [b4,d,g,b3,o,b,bj,W,t,b2,bc,x,bl,U,cD,cs,bE,l] [162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,499415931,15765030,26097651,57141450],p [b4,d,g,c,o,b,j,h,t,bc,x,bl,U,cD,cs,dH,bX,l] [36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,91486458,3503340,38189602,4483494,12698100],p [b4,d,g,i,c,o,b,h,bc,x,bl,gK,U,cD,cs,I,et,l] [6,dR,cV,30456860,17750628,fE,cU,hb,1620550,-2610840,28590780,10630236,76261976,15247743,cy,gz,cP,cW],p [b4,d,g,M,r,o,b,h,b2,bc,x,U,cD,cs,I,e4,e5,l] [6,dR,cV,22165388,8422200,fE,cU,hb,107840340,60768206,156871584,116115256,22720233,cy,gz,32905524,e8,cW],p [b4,d,g,b3,o,b,bj,W,t,b2,bc,x,bl,U,V,dl,bE,l] [162,666981540,57003426,85236393,85451922,342848862,14253795,211411587,273191837,290066627,778418471,2206805626,456095834,2526949992,15765030,499415931,26097651,57141450],p [b4,d,g,c,o,b,j,h,t,bc,x,bl,U,V,dl,dH,bX,l] [36,148218120,12667428,51622090,18989316,76188636,43161609,61228995,54881678,64308328,221067848,125859390,457571856,3503340,91486458,38189602,4483494,12698100],p [b4,d,g,i,c,o,b,h,bc,x,bl,gK,U,V,dl,I,et,l] [6,dR,cV,30456860,17750628,fE,cU,hb,1620550,-2610840,28590780,10630236,76261976,cy,15247743,gz,cP,cW],p [b4,d,g,M,r,o,b,h,b2,bc,x,U,V,dl,I,e4,e5,l] [6,dR,cV,22165388,8422200,fE,cU,hb,107840340,60768206,156871584,116115256,cy,22720233,gz,32905524,e8,cW],p [b4,g,i,c,e,b,f,j,h,t,bc,bP,x,bl,gL,eU,dk,J] [7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,-21436600,7022039,-34722730,-28820190,681205,2469075],p [b4,g,i,c,e,b,f,j,h,t,bc,bP,x,bl,eV,eW,dk,J] [7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,-21436600,7022039,-25116000,9606730,681205,2469075],p [b4,g,i,c,e,b,f,j,h,t,bc,bP,x,bl,eX,cQ,dk,J] [7,2463111,5201551,35555189,32592147,14814457,1743581,15381348,4916825,15330646,4012101,18142257,-21436600,7022039,5902540,28820190,681205,2469075],p [bQ,d,g,b0,M,r,e,b,f,d2,h,b9,fo,d3,B,w,J,iQ] [2,cb,cA,cx,260841618,247964092,dc,cv,d9,6746116,dw,281531464,fg,84081430,-16995843,cu,cw,fg],p [bQ,d,g,b0,r,cG,e,b,bj,t,b9,b8,b5,d3,B,w,J,bE] [18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,-49945351,1508472,4775688,dO],p [bQ,d,g,b0,r,cG,e,b,t,b9,b8,b5,d3,B,w,J,d4,bE] [54,158053410,20118186,14922090,408945239,47406162,20356542,85963356,68116950,168332175,60468342,478939237,382234733,-160659937,4525416,14327064,2705971,cj]]
@[reducible] def c14:List FQ.C:=[p [bQ,d,g,b0,i,c,e,b,be,j,b1,b9,b8,B,w,J,d4,fr] [4,fz,fA,fw,4731904,27217504,gd,fJ,42432440,gB,7990704,30970536,18082104,-21051517,fF,fv,336380,47478140],p [bQ,d,g,b0,M,c,r,cG,e,b,be,h,b5,B,w,J,I,gR] [2,cb,cA,cx,2312973,3169184,18956468,3995352,dc,cv,ds,fg,28784770,hW,cu,cw,3373058,d6],p [bQ,d,g,b0,i,c,e,b,be,j,b1,bF,b8,b5,B,w,J,g0] [2,cb,cA,cx,3783075,2309848,dc,cv,hy,dw,8181716,5905036,8181716,8601970,hW,cu,cw,d6],p [bQ,d,g,b0,r,D,e,b,bR,h,bF,b5,B,w,J,I,ew,gS] [2,cb,cA,cx,8869868,2400,dc,cv,2086393,5459984,3166784,21218620,hW,cu,cw,1789666,3783075,d6],p [bQ,d,g,b0,e,b,be,h,b9,B,w,J,I,cH,fs,iS,N,iT] [174,509283210,64825266,48082290,65593302,276993036,3160342757,612773712,2168553389,-741564767,14581896,46164984,293456046,48847385,1743495810,53797180,751807975,747448043],p [bQ,d,g,b0,c,r,e,b,be,h,b5,B,w,J,I,cH,fs,iV] [2,cb,cA,cx,7246280,21898912,dc,cv,1280,fg,27733142,-2909251,cu,cw,3373058,16,14086432,504538],p [bQ,d,g,b0,c,e,b,be,j,b1,bF,b8,B,w,J,d4,cH,iW] [118,345375970,43961962,32607530,452082262,44482814,187845852,169095750,216548762,1739875304,590518724,990237474,-282644169,9888872,31307288,7568070,3532710,1047334130],p [bQ,d,g,b0,i,c,e,b,be,j,b1,b9,b8,b5,B,w,J,g1] [2,cb,cA,cx,5501747,11541912,dc,cv,17659950,dw,3995352,8372728,9041052,3556270,hW,cu,cw,d6],p [bQ,d,g,b0,r,e,bj,h,dJ,b9,b8,b5,fo,d3,B,w,ep,l] [84,245860860,31294956,23212140,473957132,31665732,6635109,37698708,4852277,432533674,287236746,438389795,6635109,492300055,-183974810,7039536,133720776,22286544],p [bQ,d,g,b0,M,r,b3,cG,e,b,bj,t,b8,b5,cS,cs,bE,l] [18,52684470,6706062,4974030,64084930,347842699,34462957,42861764,6785514,28654452,2705971,11881766,36391940,265410222,-49945351,1508472,dO,4775688],p [bQ,d,g,b0,r,cG,e,b,bj,t,b9,b8,b5,d3,bS,V,bE,l] [18,52684470,6706062,4974030,150746925,42861764,6785514,28654452,2705971,11881766,34462957,36391940,166862335,98547887,49945351,1508472,dO,4775688],p [bQ,d,g,b0,r,cG,e,b,h,t,b9,b5,fo,d3,bS,V,d4,l] [6,bN,bt,bs,54199534,13630924,dQ,bB,cJ,6746116,13198098,67478718,822434,2093624,13772973,bw,d9,bm],p [bQ,d,g,i,c,e,q,b,f,j,d5,bM,gM,J,N,bf,hJ,ew] [6,bN,bt,83199666,64001112,ea,dM,bB,cg,cJ,24542053,bw,bs,bm,ef,gs,111815852,dz],p [bQ,d,g,i,c,e,q,b,j,d5,bM,gM,J,N,bf,hJ,ew,g0] [12,35122980,4470708,158830782,49289304,36864716,32341040,19102968,22021908,50345531,1005648,3316020,3183792,72040072,84520512,279134404,116861552,cg],p [bQ,d,g,i,c,e,q,b,j,d5,bM,gM,J,N,bf,hJ,ew,cH] [6,bN,bt,79415391,17076102,20955208,18693370,bB,cJ,29587753,bw,bs,bm,25928636,gs,152181452,45816526,bo],p [bQ,d,g,i,c,e,q,b,j,d5,bM,gM,J,N,bf,hJ,ew,g1] [12,35122980,4470708,158830782,19015104,46956116,42432440,19102968,22021908,60436931,1005648,3316020,3183792,31674472,84520512,299317204,96678752,cg],p [bQ,d,g,i,c,e,b,f,bT,d5,bM,gM,J,f2,N,iN,ji,bE] [36,105368940,13412124,300691230,163787592,13571028,57308904,5411942,465877140,18351635,3016944,9948060,9551376,180155176,604212696,249018784,eJ,dw],p [co,g,b0,i,c,b3,jg,e,q,b,f,j,W,cn,bC,dn,bO,ey] [1,fa,f7,13866561,13363761,9740290,6823820,376978,5,f4,d6,dO,fg,d7,9960512,fj,7043381,f6],p [co,g,b0,i,c,b3,e,q,b,f,j,W,cn,bC,dn,bO,io,l] [3,bZ,cd,fG,gx,gg,cY,cz,ca,bo,cj,bH,e1,43529176,bU,bd,1705955,cc],p [co,g,i,c,b3,e,q,b,f,j,W,cn,bC,B,V,jj,l,bO] [3,bZ,fG,gx,gg,cY,cz,ca,bo,cj,bH,e1,43529176,hY,bU,cd,cc,bd],p [co,g,b0,i,c,b3,e,q,b,f,j,W,B,V,ek,bO,fM,l] [3,bZ,cd,fG,gx,gg,cY,cz,ca,bo,cj,bH,hY,bU,43529176,bd,-8780745,cc],p [co,g,b0,i,c,b3,e,q,b,f,j,W,B,V,bO,de,df,l] [3,bZ,cd,fG,gx,gg,cY,cz,ca,bo,cj,bH,hY,bU,bd,-40602261,d7,cc],p [co,g,b0,i,c,b3,e,q,b,f,j,W,B,V,bO,ip,cQ,l] [3,bZ,cd,fG,gx,gg,cY,cz,ca,bo,cj,bH,hY,bU,bd,34748431,e1,cc],p [co,b0,i,c,b3,e,q,b,f,j,W,cn,bC,eY,bW,A,l,bO] [3,cd,fG,gx,gg,cY,cz,ca,bo,cj,bH,e1,43529176,1705955,bU,bZ,cc,bd],p [co,d,b0,c,e,b,f,j,hC,cZ,eY,bW,A,l,N,bq,bf,l8] [2,cb,cx,7688634,7577131,cv,d9,dw,6823185,20909937,3411590,cu,cA,cw,6274632,14106330,g9,13645070],p [co,d,b0,i,c,e,b,f,j,cZ,bW,cS,A,l,N,bq,bf,l9] [4,fz,fw,27292740,69962748,gd,fJ,fu,gB,f8,fF,5,fA,fv,67134744,28212660,f8,27295340],p [co,d,b0,i,c,e,q,b,f,j,eY,bW,A,l,bY,bf,bq,li] [3,e1,cd,h5,gl,cY,cz,ca,bo,cj,1705955,bU,bZ,cc,gi,bH,21159495,bd],p [co,d,i,c,e,q,b,f,h,W,y,bq,bk,b6,bg,bD,dG,lj] [1,d7,3470528,7432716,3729630,3352657,f4,d6,dO,3373058,-2347004,7053165,fa,f7,fj,f6,10396033,3234136],p [co,d,i,c,e,b,f,j,b1,W,y,bq,bk,b6,bg,bD,dG,j1] [1,d7,6823185,17490687,376973,f4,d6,dO,9740310,16783686,1005653,7053165,fa,f7,fj,f6,fg,cz],p [co,d,c,e,b,f,bR,h,bT,bF,y,bq,en,fZ,bg,dh,N,hF] [1,d7,14117629,376973,f4,d6,10494153,dO,650,3372408,-5817532,7053165,fa,f7,fj,f6,16783686,6823185],p [co,d,i,r,e,q,b,f,j,y,bq,en,fZ,bg,dh,iL,bf,iM] [2,cb,27733122,21901472,14621157,13867211,cv,d9,dw,16098058,14106330,cA,cx,cu,cw,bd,g9,6620259],p [co,d,i,e,q,b,f,j,bR,y,bq,en,fZ,bg,dh,N,bf,jn] [3,e1,h5,cY,cz,ca,bo,cj,bd,g4,21159495,bZ,cd,bU,cc,gi,bH,gl]]
@[reducible] def c15:List FQ.C:=[p [co,d,i,c,e,b,f,bT,e3,y,bq,en,fZ,bg,dh,N,iN,hI] [1,d7,13866561,3623476,376973,f4,d6,cz,fg,1005653,7053165,fa,f7,fj,f6,16783686,13867211,dO],p [co,d,i,c,e,q,b,f,j,y,bq,en,fZ,bg,dh,bY,bf,jo] [3,e1,h5,gl,cY,cz,ca,bo,cj,g4,21159495,bZ,cd,bU,cc,gi,bH,bd],p [bL,d,g,b0,M,r,o,b,f,d2,h,b9,fo,d3,B,w,J,iQ] [2,bA,bz,bu,279790522,266486970,bG,bv,cq,hu,eg,299841312,cm,87616158,-17692031,br,bx,cm],p [bL,d,g,b0,r,o,b,bj,bR,t,b9,b8,b5,d3,B,w,J,bE] [18,66922812,6520734,2246706,65411321,1317870,34642566,2147407,44457785,13972652,27553939,34779947,127256957,153318589,-52045243,1375326,5773698,2365049],p [bL,d,g,b0,r,o,b,bR,t,b9,b8,b5,d3,B,w,J,d4,bE] [54,ig,19562202,6740118,290719871,3953610,hZ,68951145,67686840,134199585,65686515,429013825,464250581,-164725357,4125978,17321094,2147407,db],p [bL,d,g,b0,i,c,o,b,be,j,b1,b9,b8,B,w,J,d4,fr] [4,eH,eF,eO,6736716,26510232,eL,eQ,40131236,9460196,9973160,26707004,20000840,-19984371,eM,eE,334256,hp],p [bL,d,g,b0,M,c,r,cG,o,b,be,h,b5,B,w,J,I,gR] [2,bA,bz,bu,1281918,4915454,16804574,4986580,bG,bv,gj,cm,27586378,g5,br,bx,dt,cp],p [bL,d,g,b0,i,c,o,b,be,j,b1,bF,b8,b5,B,w,J,g0] [2,bA,bz,bu,3759182,4061187,bG,bv,fh,eg,9146153,5868107,9146153,7531018,g5,br,bx,cp],p [bL,d,g,b0,c,r,D,o,b,bR,h,b5,B,w,J,I,ew,gS] [2,bA,bz,bu,4913058,6781686,2396,bG,bv,6236446,cm,20068014,g5,br,bx,dt,3759182,cp],p [bL,d,g,b0,o,b,be,h,b9,B,w,J,I,cH,fs,iS,N,iT] [58,215640172,21011254,7239386,4246470,111626046,1056787171,217706770,717032185,-241950349,4431606,18604138,80533928,16429499,621969058,18318862,250243733,257572749],p [bL,d,g,b0,i,c,o,b,be,h,B,w,J,d4,I,cH,N,iU] [300,1115380200,108678900,37445100,3951910655,250974810,21964500,577376100,3421286130,1126069500,-765220340,22922100,96228300,2496662,416554800,33858807,5003151300,750031500],p [bL,d,g,b0,c,r,o,b,be,h,b5,B,w,J,I,cH,fs,iV] [150,557690100,54339450,18722550,596276034,1632100370,10982250,288688050,95840,563034750,2066838010,-200844805,11461050,48114150,208277400,1198,1126045540,37601404],p [bL,d,g,b0,c,r,o,b,be,j,b1,b8,B,w,J,d4,cH,iW] [590,2193581060,213735170,73642030,5401232460,5868107530,43196850,1135506330,840141660,1395378910,11278431720,7853819210,-1341476825,45080130,189248990,37601404,17552034,4903695310],p [bL,d,g,b0,c,o,b,be,j,bR,h,b9,b8,b5,B,w,J,g1] [2,bA,bz,bu,18702316,bG,bv,17548440,4489530,2733858,240568,13786862,7266562,2517178,g5,br,bx,cp],p [bL,d,g,b0,r,b3,o,bj,h,dJ,b8,b5,fo,d3,B,w,ep,l] [14,52051076,5071682,1747438,221601608,70673268,1025010,701073,10641766,936205,47525374,144678993,701073,6318043,-29508593,1069698,26944218,4490654],p [bL,d,g,b0,r,b3,o,b,bj,bR,t,b8,b5,d3,bS,V,bE,l] [18,66922812,6520734,2246706,120519199,27553939,1317870,34642566,2147407,44457785,13972652,34779947,154810896,125764650,52045243,1375326,2365049,5773698],p [bL,d,g,b0,i,o,b,be,bR,h,dJ,b9,bS,V,I,fr,N,l] [4,eH,eF,eO,19208196,eL,eQ,hp,9973160,17019796,334256,25934484,19984371,eM,15581744,hp,40774200,eE],p [bL,d,g,b0,c,o,b,j,dJ,bS,V,fr,bY,ej,bf,gV,lx,l] [4,eH,eF,eO,19210592,eL,eQ,1438052,334256,19984371,eM,hp,66708684,hp,34039592,55115840,100263312,eE],p [bL,d,g,b0,c,r,o,b,be,j,h,b8,b5,d3,bS,V,gR,l] [2,bA,bz,bu,4915454,14240738,bG,bv,gj,2209548,2520550,4986580,21317880,6268498,gu,br,cp,bx],p [bL,d,g,b0,i,c,r,o,b,be,j,b1,b8,b5,bS,V,g0,l] [2,bA,bz,bu,3759182,9929294,11736214,bG,bv,fh,eg,gc,gc,7531018,gu,br,cp,bx],p [bL,d,g,b0,c,r,D,o,b,bR,h,b5,bS,V,I,ew,gS,l] [2,bA,bz,bu,4913058,6781686,2396,bG,bv,6236446,cm,20068014,gu,br,dt,3759182,cp,bx],p [bL,d,g,b0,i,c,o,b,be,j,b1,dJ,b9,b8,bS,V,cH,l] [300,1115380200,108678900,37445100,386405805,2961588356,21964500,577376100,2708704560,649594812,568227336,2496662,2152825020,1425163140,765220340,22922100,33858807,96228300],p [bL,d,g,b0,i,c,o,b,be,j,b1,b9,b8,b5,bS,V,g1,l] [2,bA,bz,bu,5467716,13234600,bG,bv,17548440,eg,4986580,8319146,10000420,2517178,gu,br,cp,bx],p [dm,g,b0,c,b3,o,q,b,f,j,h,bT,cn,bC,b2,dn,bO,ey] [1,gn,g7,20652668,11677144,73212,3,gf,cp,1747694,617355,6272420,f9,11409665,5000015,76407,7507133,gm],p [dm,g,b0,c,b3,e,q,b,f,h,W,cn,bC,b2,dn,bO,io,l] [3,dp,dx,ha,eI,ff,da,dA,dB,db,fi,fx,46773835,fB,dr,cL,1568105,dD],p [dm,g,c,e,q,b,f,j,h,W,cn,bC,b2,B,V,jj,l,bO] [3,dp,20873788,ff,da,dA,dB,805328,6289819,9941752,fx,46773835,fB,hX,dr,dx,dD,cL],p [dm,g,b0,c,b3,e,q,b,f,h,W,b2,B,V,ek,bO,fM,l] [3,dp,dx,ha,eI,ff,da,dA,dB,db,fi,fB,hX,dr,46773835,cL,-11153802,dD],p [dm,g,b0,c,b3,e,q,b,f,h,W,b2,B,V,bO,de,df,l] [3,dp,dx,ha,eI,ff,da,dA,dB,db,fi,fB,hX,dr,cL,-43055901,f9,dD],p [dm,g,b0,i,c,e,q,b,f,h,W,b2,B,V,bO,ip,cQ,l] [3,dp,dx,eI,ha,ff,da,dA,dB,db,fi,16610701,hX,dr,cL,35620033,fx,dD],p [dm,b0,c,b3,e,q,b,f,h,W,cn,bC,b2,eY,bW,A,l,bO] [3,dx,ha,eI,ff,da,dA,dB,db,fi,fx,46773835,fB,1568105,dr,dp,dD,cL],p [dm,d,r,q,b,f,h,W,b2,y,bp,bq,bk,b6,bg,bD,dG,j0] [1,f9,74445576,73215,gf,cp,2365049,dt,27674859,-44439825,15094499,7322535,gn,g7,76407,gm,22674844,39230713],p [dm,d,M,c,o,b,f,h,y,bq,bk,b6,bg,bD,dG,gF,N,I] [1,f9,12507145,17755068,73215,gf,cp,3753565,916887,7322535,gn,g7,76407,gm,cm,da,16677171,1388516]]
@[reducible] def c16:List FQ.C:=[p [dm,d,M,c,o,b,f,d2,y,bq,bk,b6,bg,bD,dG,gF,N,lz] [1,f9,12507145,17755068,73215,gf,cp,cm,916887,7322535,gn,g7,76407,gm,cm,da,16677171,2365049],p [dm,d,c,e,q,b,f,j,b2,y,bq,bk,b6,bg,bD,dG,bY,bf] [3,fx,78461426,ff,da,dA,dB,db,43793864,-3521768,21967605,dp,dx,dr,dD,cL,-18852067,22521390],p [dm,d,M,c,iR,o,b,f,h,e3,b2,y,cF,bq,en,fZ,bg,dh] [6,ed,15905290,74659538,da,fH,e7,e9,ga,fi,14094800,-7043536,42984113,43935210,eb,ei,ee,dP]]
@[reducible] def c17:List FQ.C:=[p [b4,d,i,c,r,D,e,q,b,f,j,t,b6,bp,A,em,bJ,iu,d0] [30,eD,eC,eK,eN,eT,61928100,77752530,dX,dY,eS,dZ,h4,38690334,dK,dU,fb,fb,dL],p [b4,d,i,c,r,D,e,q,b,f,j,t,b6,bp,bk,eo,bJ,iy,dg] [30,eD,eC,eK,eN,eT,61928100,77752530,dX,dY,eS,dZ,h4,38690334,dK,dU,fb,fb,dL],p [b4,d,i,c,r,D,e,q,b,f,j,t,b6,bp,bk,bg,bJ,fR,bD] [30,eD,eC,eK,eN,eT,61928100,77752530,dX,dY,eS,dZ,h4,38690334,dK,dU,fb,fb,dL],p [b4,d,i,c,r,D,e,q,b,f,j,t,b6,bp,fR,bk,bg,bJ,bD] [30,eD,eC,eK,eN,eT,61928100,77752530,dX,dY,eS,dZ,h4,38690334,fb,dK,dU,fb,dL],p [b4,d,c,e,q,b,f,j,b1,t,e3,bF,y,cF,er,U,bg,bJ,dh] [3,cK,19028676,5541079,7123522,cO,cP,dd,5233353,4222476,2383608,eB,-1303462,8496253,ct,14277504,cM,ct,cI],p [bV,i,c,e,q,b,f,j,b1,W,cn,y,iD,ek,ce,cf,bK,eZ,d1] [3,eB,hz,hn,eP,cO,cP,dd,he,gk,cK,gX,ct,5820270,cI,cM,13944806,10772837,875835],p [bV,c,e,q,b,f,j,h,bT,bF,y,cF,ek,ce,cf,cE,cR,d1,fM] [2,15922060,2146130,3201092,ci,cN,2646773,3152705,1828784,hA,-2136036,10167506,3880180,cl,ch,ck,1410900,cy,-8234340],p [bV,c,e,q,b,f,j,h,bT,bF,y,cF,ce,cf,cE,cR,d1,de,df] [2,15922060,2146130,3201092,ci,cN,2646773,3152705,1828784,hA,-2136036,10167506,cl,ch,ck,1410900,cy,-1135400,2744780],p [bV,c,e,q,b,f,j,h,e3,bF,cn,y,cF,ce,cf,cE,cR,d1,cQ] [6,42279828,fK,fy,cU,e8,10683495,6714939,5486352,f5,13062480,-8236892,gk,cW,cy,cV,4232700,1751670,11640540],p [jd,d,g,z,i,e,b,be,jw,h,hQ,B,w,J,d4,I,cH,N,iU] [60,175614900,22353540,16580100,794898625,22618380,95514840,679144800,21740370,211301280,21740370,-161468800,5028240,15918960,297886,101191740,7121721,1007021160,135615780],p [jd,d,g,c,e,q,b,f,j,hQ,bM,gU,fm,J,f2,N,bf,fr,jf] [2,cb,cA,26792052,3483720,2729774,cv,d9,dw,5458348,cu,-3411615,cx,cw,27733222,22648276,g9,5458348,5458348],p [b7,g,z,i,c,r,e,q,b,f,j,b1,t,bb,b6,fL,dn,bh,ey] [10,dW,dT,f3,fd,53599434,fc,d8,dN,ds,eJ,97290018,dz,dV,70553352,hj,e0,dz,dS],p [b7,g,z,i,c,r,D,e,q,b,f,j,t,bb,b6,fL,dn,bh,l] [10,dW,dT,f3,fd,21169428,32430006,fc,d8,dN,ds,eJ,23477920,dV,70553352,hj,e0,dz,dS],p [b7,g,i,c,r,D,e,q,b,f,j,t,bb,b6,B,V,ev,l,bh] [10,dW,f3,fd,21169428,32430006,fc,d8,dN,ds,eJ,23477920,dV,70553352,gy,e0,dT,dS,dz],p [b7,g,z,i,c,r,D,e,q,b,f,j,t,B,V,cC,bh,eU,l] [10,dW,dT,f3,fd,21169428,32430006,fc,d8,dN,ds,eJ,23477920,gy,e0,70553352,dz,-29269150,dS]]
@[reducible] def c18:List FQ.C:=[p [b7,g,z,i,c,r,D,e,q,b,f,j,t,B,V,bh,eV,eW,l] [30,11176770,8290050,im,i9,63508284,97290018,i6,i5,47757420,hy,55054770,70433760,18436773,2514120,ib,iY,dV,7959480],p [b7,g,z,i,c,r,D,e,q,b,f,j,t,B,V,bh,eX,cQ,l] [10,dW,dT,f3,fd,21169428,32430006,fc,d8,dN,ds,eJ,23477920,gy,e0,dz,hm,dV,dS],p [b7,d,z,i,c,e,b,f,d2,b6,hC,eY,bW,A,l,bh,N,hI,ji] [14,40976810,3868690,152749762,79341250,46659714,22286796,3531990,98607264,41245046,d8,3192359,1173256,5215826,3714424,69994678,69443236,25692226,69994678],p [b7,z,i,c,r,e,q,b,f,b1,h,t,bW,cS,A,l,bh,gL,eU] [10,dT,f3,fd,53599434,fc,d8,dN,ds,133993198,eJ,dz,e0,hj,dW,dS,dz,-70553352,-29269150],p [b7,z,i,c,r,D,e,q,b,f,h,t,bW,cS,A,l,bh,eV,eW] [30,8290050,im,i9,26805104,133993198,i6,i5,47757420,hy,55054770,33730580,2514120,10894413,11176770,7959480,ib,iY,dV],p [b7,z,i,c,r,D,e,q,b,f,h,t,bW,cS,A,l,bh,eX,cQ] [30,8290050,im,i9,26805104,133993198,i6,i5,47757420,hy,55054770,33730580,2514120,10894413,11176770,7959480,ib,123852606,87807450],p [b7,z,i,c,e,q,b,f,j,bW,cS,A,l,bh,bY,ej,bf,gL,eU] [10,dT,f3,fd,fc,d8,dN,ds,eJ,e0,hj,dW,dS,dz,2308492,gY,70433760,-70553352,-29269150],p [b7,z,i,c,e,q,b,f,j,bW,cS,A,l,bh,bY,ej,bf,eV,eW] [30,8290050,im,i9,i6,i5,47757420,hy,55054770,2514120,10894413,11176770,7959480,ib,6925476,-167723778,211301280,iY,dV],p [b7,z,i,c,e,q,b,f,j,bW,cS,A,l,bh,bY,ej,bf,eX,cQ] [10,dT,f3,fd,fc,d8,dN,ds,eJ,e0,hj,dW,dS,dz,2308492,gY,70433760,hm,dV],p [b7,g,z,i,c,e,b,j,bj,b1,W,t,bb,e2,cZ,el,bW,bS,l] [2,cA,cx,23412580,19339704,dc,cv,dw,d9,20489760,33062802,d9,cb,8252500,3815972,19702510,cu,4421055,cw],p [b7,g,z,i,c,b3,e,b,j,bj,W,t,bb,e2,cZ,el,ir,w,l] [2,cA,cx,23412580,39829464,20489760,dc,cv,dw,d9,12573042,d9,cb,8252500,3815972,19702510,3918231,cu,cw],p [b7,g,z,i,c,b3,e,b,j,bj,W,t,bb,e2,cZ,el,cD,V,l] [2,cA,cx,23412580,39829464,20489760,dc,cv,dw,d9,12573042,d9,cb,8252500,3815972,19702510,3918231,cu,cw],p [fp,d,i,c,e,q,b,f,b1,h,W,bC,y,A,fm,fP,em,bK,d0] [6,bN,dC,eR,ea,dM,bB,cg,25873088,cJ,ef,69496862,ez,bt,bs,bd,bw,bd,bm],p [fp,d,i,c,e,q,b,f,b1,h,W,bC,y,A,fm,em,bK,fP,d0] [6,bN,dC,eR,ea,dM,bB,cg,25873088,cJ,ef,69496862,ez,bt,bs,bw,bd,bd,bm],p [fp,d,i,c,e,q,b,f,b1,h,W,bC,y,fQ,bk,ev,eo,bK,dg] [6,bN,dC,eR,ea,dM,bB,cg,25873088,cJ,ef,69496862,ez,bd,bt,bs,bw,bd,bm],p [fp,d,i,c,e,q,b,f,b1,h,W,bC,y,bk,ev,eo,bK,fQ,dg] [6,bN,dC,eR,ea,dM,bB,cg,25873088,cJ,ef,69496862,ez,bt,bs,bw,bd,bd,bm],p [fp,d,i,e,b,f,h,W,b2,y,bq,bk,iP,bg,bK,eZ,bD,iz,iZ] [2,cb,102270256,dc,cv,d9,dw,6746116,26821256,2011306,14106330,cA,cx,cu,30901315,30901315,cw,47715878,dM]]
@[reducible] def c19:List FQ.C:=[p [fp,d,i,c,e,q,b,f,d2,h,y,bq,en,jm,bg,bK,dh,N,eZ] [6,bN,dC,eR,ea,dM,bB,cg,20238348,cJ,ez,42318990,bt,bs,bw,bd,bm,ef,bd],p [fp,d,i,c,e,q,b,f,j,y,bq,en,jm,bg,bK,dh,bY,bf,eZ] [6,bN,dC,eR,ea,dM,bB,cg,cJ,ez,42318990,bt,bs,bw,bd,bm,ef,gs,bd],p [b7,d,g,z,i,c,r,e,b,f,j,h,t,b6,bP,x,iF,iG,dg] [10,dV,dW,dT,97283518,9378502,12217342,86533914,dN,ds,4923461,13428129,14525834,hm,d8,gY,gy,e0,dS],p [b7,d,i,c,r,e,b,f,j,h,t,b6,bP,x,iH,A,fm,dk,bD] [10,dV,97283518,9378502,12217342,86533914,dN,ds,4923461,13428129,14525834,hm,d8,gY,gy,dW,dT,e0,dS],p [b7,d,g,i,c,r,e,b,f,j,h,t,b6,bP,x,hD,ev,hE,d0] [10,dV,dW,97283518,9378502,12217342,86533914,dN,ds,4923461,13428129,14525834,hm,d8,gY,gy,dT,e0,dS],p [b7,d,z,i,b3,e,b,bj,bc,x,U,bi,A,w,l,bE,N,jt,bf] [54,158053410,14922090,150568832,67743573,20356542,85963356,8117913,253528456,796230666,959218418,-149836053,20118186,4525416,14327064,cj,838575471,309051708,325287534],p [b7,d,z,b3,e,b,bj,d2,b2,x,gK,U,bi,A,w,l,bE,N,fW] [90,263422350,24870150,25816067,33927570,143272260,13529855,542145890,87089888,59408830,253528456,1767716334,-249726755,33530310,7542360,23878440,9175795,1397625785,768614636],p [b7,d,z,e,b,h,bc,x,U,bi,A,w,l,I,bX,jt,N,iI,lw] [8,23415320,2210680,3015784,12735312,f8,32513872,128760220,183890272,-30178749,2980472,670432,2122528,13492232,fu,78418616,134269488,33803940,21127204],p [b7,d,z,i,e,b,h,x,U,bi,A,w,l,I,fV,dH,bX,N,hG] [6,bN,bs,24938540,dQ,bB,bH,19743718,gC,-16295823,bt,bw,bm,eA,14895386,36578106,bo,64124010,39298324],p [b7,d,z,i,e,b,h,x,U,bi,A,w,l,I,dH,bX,N,dI,iK] [82,240007030,22659470,1029074106,30911786,130536948,288778416,369766338,1317892206,-85323685,30549838,6871928,21755912,138295378,53991948,31577439,1322270304,1398893744,42467508],p [b7,d,z,i,c,D,e,b,h,x,U,A,w,l,I,dH,N,dI,fU] [3,e1,cd,23490319,34362697,15092405,1130919,ca,10565064,-6037723,9084049,bZ,bU,cc,5059587,9054682,41296376,17454546,bo],p [b7,d,z,i,c,e,b,j,x,bl,U,bi,A,w,l,bX,bY,ej,bf] [6,bN,bs,dC,21682720,dQ,bB,cJ,19743718,51473492,gC,-16295823,bt,bw,bm,bo,-105191852,12175168,gs],p [b7,d,z,i,c,e,b,h,x,U,bi,A,w,l,I,et,N,dI,hG] [2,cb,cx,37824522,34476804,dc,cv,fg,-4520526,5065278,2894383,cA,cu,cw,3373058,d6,38613072,33305296,1997676],p [b7,d,z,i,c,D,e,b,h,x,U,bi,A,w,l,I,N,dI,fU] [4,fz,fw,55466244,69962748,g9,gd,fJ,g9,-14086752,39156,4527341,fA,fF,fv,6746116,67134744,d8,fu],p [b7,d,z,r,b3,e,b,h,b2,bc,x,U,bi,A,w,l,I,e4,e5] [6,bN,bs,4585044,41333846,dQ,bB,bH,63953314,59481124,ia,i4,-23864373,bt,bw,bm,eA,27123156,cg],p [b7,d,z,i,r,e,b,h,b2,bc,x,U,bi,A,w,l,I,e4,e5] [6,bN,bs,41333846,4585044,dQ,bB,bH,105287160,59481124,ia,i4,-23864373,bt,bw,bm,eA,27123156,cg],p [b7,d,g,z,i,b3,e,b,bj,W,t,bc,x,bl,U,cD,cs,bE,l] [162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,449508159,13576248,16516431,42981192],p [b7,d,g,z,i,r,D,e,b,h,x,bl,U,cD,cs,I,dH,bX,l] [6,bN,bt,bs,39833926,40143692,9507552,dQ,bB,bH,19743718,29790772,gC,16295823,bw,eA,21682720,bo,bm],p [b7,d,g,z,i,c,D,e,b,h,bc,x,U,cD,cs,I,et,N,l] [6,bN,bt,bs,80168270,3514524,5993028,dQ,bB,bH,33305296,86354310,gC,16295823,bw,eA,bo,115839216,bm],p [b7,d,g,z,i,r,e,b,h,b2,bc,x,U,cD,cs,I,e4,e5,l] [6,bN,bt,bs,41333846,4585044,dQ,bB,bH,105287160,59481124,ia,i4,23864373,bw,eA,27123156,cg,bm],p [b7,d,g,z,i,b3,e,b,bj,W,t,bc,x,bl,U,V,dl,bE,l] [162,474160230,60354558,44766270,1446940363,444203684,61069626,257890068,24353739,252943707,240972965,692506625,1943482804,445209194,2259551838,13576248,449508159,16516431,42981192],p [b7,d,g,z,i,r,D,e,b,h,x,bl,U,V,dl,I,dH,bX,l] [6,bN,bt,bs,39833926,40143692,9507552,dQ,bB,bH,19743718,29790772,gC,bw,16295823,eA,21682720,bo,bm],p [b7,d,g,z,i,c,D,e,b,h,bc,x,U,V,dl,I,et,N,l] [6,bN,bt,bs,80168270,3514524,5993028,dQ,bB,bH,33305296,86354310,gC,bw,16295823,eA,bo,115839216,bm],p [b7,d,g,z,i,r,e,b,h,b2,bc,x,U,V,dl,I,e4,e5,l] [6,bN,bt,bs,41333846,4585044,dQ,bB,bH,105287160,59481124,ia,i4,bw,23864373,eA,27123156,cg,bm],p [b7,g,z,i,c,e,b,f,j,h,t,bc,bP,x,bl,gL,eU,dk,J] [21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,-58453275,18481077,-79331420,-61465215,1759884,5571636],p [b7,g,z,i,c,e,b,f,j,h,t,bc,bP,x,bl,eV,eW,dk,J] [21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,-58453275,18481077,-58843015,20488405,1759884,5571636]]
@[reducible] def c20:List FQ.C:=[p [b7,g,z,i,c,e,b,f,j,h,t,bc,bP,x,bl,eX,cQ,dk,J] [21,7823739,5803035,217837840,67652616,130098255,33430194,5297985,15837072,22701267,34169454,12269030,61090911,-58453275,18481077,17866205,61465215,1759884,5571636],p [ba,g,z,c,r,e,q,b,f,j,b1,t,bb,b6,b2,fL,dn,bh,ey] [10,3622630,1248170,107971052,101231982,39371826,40103976,19245870,gj,23650490,gE,57587638,go,79129266,50000150,4370923,764070,57587638,3207610],p [ba,g,z,c,r,D,e,q,b,f,j,t,bb,b6,b2,fL,dn,bh,l] [30,g6,gp,323913156,206004332,gE,i2,i3,gw,fh,gA,75071300,111538020,237387798,gb,13112769,gh,ic,gD],p [ba,g,M,c,r,e,q,b,f,j,b1,t,bb,b6,B,V,ev,l,bh] [10,3622630,50000150,57970902,51231832,39371826,40103976,19245870,gj,23650490,gE,57587638,go,79129266,hx,764070,1248170,3207610,57587638],p [ba,g,z,M,c,r,D,e,q,b,f,j,t,B,V,cC,bh,eU,l] [30,g6,gp,gb,173912706,56003882,gE,i2,i3,gw,fh,gA,75071300,19989399,gh,237387798,ic,-111538020,gD],p [ba,g,z,M,c,r,D,e,q,b,f,j,t,B,V,bh,eV,eW,l] [30,g6,gp,gb,173912706,56003882,gE,i2,i3,gw,fh,gA,75071300,19989399,gh,ic,-200208458,go,gD],p [ba,g,z,M,c,r,D,e,q,b,f,j,t,B,V,bh,eX,cQ,l] [30,g6,gp,gb,173912706,56003882,gE,i2,i3,gw,fh,gA,75071300,19989399,gh,ic,125849778,111538020,gD],p [ba,z,c,e,b,f,h,t,bb,b6,b2,hC,e2,cZ,eY,bW,A,l,bh] [24,2995608,460405536,41431478,46190088,6016608,56761176,22216256,89230416,94757036,205281296,43188638,136834948,42092298,16040237,1833768,8694312,7698264,22216256],p [ba,g,z,c,b3,o,b,bj,h,W,t,bb,b2,e2,cZ,el,bW,bS,l] [2,bz,bu,48770278,12502110,bG,bv,cq,eg,4049912,cq,bA,16300936,7209202,5799522,18561466,br,4138981,bx],p [ba,g,z,c,b3,o,b,bj,h,W,t,bb,b2,e2,cZ,el,ir,w,l] [2,bz,bu,48770278,12502110,bG,bv,cq,eg,4049912,cq,bA,16300936,7209202,5799522,18561466,3680539,br,bx],p [ba,g,z,c,b3,o,b,bj,h,W,t,bb,b2,e2,cZ,el,cD,V,l] [2,bz,bu,48770278,12502110,bG,bv,cq,eg,4049912,cq,bA,16300936,7209202,5799522,18561466,3680539,br,bx],p [gQ,d,c,o,b,f,j,h,W,bC,b2,y,bp,A,fm,fP,em,bK,d0] [6,ed,41308286,fH,e7,e9,eI,12579638,19883504,71240066,hf,gW,h3,eb,ei,cL,ee,cL,dP],p [gQ,d,c,o,b,f,j,h,W,bC,b2,y,bp,A,fm,em,bK,fP,d0] [6,ed,41308286,fH,e7,e9,eI,12579638,19883504,71240066,hf,gW,h3,eb,ei,ee,cL,cL,dP],p [gQ,d,c,o,b,f,j,h,W,bC,b2,y,bp,fQ,bk,ev,eo,bK,dg] [6,ed,41308286,fH,e7,e9,eI,12579638,19883504,71240066,hf,gW,h3,cL,eb,ei,ee,cL,dP],p [gQ,d,c,o,b,f,j,h,W,bC,b2,y,bp,bk,ev,eo,bK,fQ,dg] [6,ed,41308286,fH,e7,e9,eI,12579638,19883504,71240066,hf,gW,h3,eb,ei,ee,cL,cL,dP],p [gQ,d,i,q,b,f,h,W,b2,y,bp,bq,bk,iP,bg,bK,eZ,bD,iz] [6,ed,48190200,fH,e7,e9,ga,16662192,33221402,-31254672,12105568,43935210,eb,ei,ee,51278263,51278263,dP,44968888],p [ba,d,M,c,o,b,d2,t,y,U,bk,iP,bg,bD,dG,gF,N,bE,ly] [1,f9,8746765,17755068,73215,gf,1239830,1253460,5930727,7322535,gn,g7,76407,gm,2493290,21313949,15423711,cp,2147407]]
@[reducible] def c21:List FQ.C:=[p [ba,d,z,r,e,q,b,f,h,t,b6,b2,bP,j4,x,cS,A,j5,l] [6,ed,ei,157913136,85012930,5860972,e7,e9,ga,hu,46764166,69795714,39795624,53985526,-45349688,14794985,eb,ee,dP],p [ba,d,g,z,M,c,r,e,b,f,j,h,t,b6,bP,x,iF,iG,dg] [10,go,3622630,1248170,90104126,17866926,11127856,79475802,19245870,gj,12340333,11310157,17483662,41949926,40103976,-57587638,hx,764070,3207610],p [ba,d,M,c,r,e,b,f,j,h,t,b6,bP,x,iH,A,fm,dk,bD] [10,go,90104126,17866926,11127856,79475802,19245870,gj,12340333,11310157,17483662,41949926,40103976,-57587638,hx,3622630,1248170,764070,3207610],p [ba,d,g,c,D,e,b,f,h,t,b6,bP,x,hD,ev,hE,d0,lC,lD] [24,89230416,8694312,49842944,16263372,187260764,46190088,6016608,56761176,22216256,90236340,94508962,-132988590,15121229,2995608,1833768,7698264,214509322,223212224],p [ba,d,g,M,c,e,q,b,f,h,t,b2,x,U,hD,ev,hE,d0,lE] [9,33461406,3260367,62110265,151057757,20935384,21594319,17321283,2256228,21285441,fi,55386167,-8331096,49240623,-1252810,1123353,687663,2886849,72496297],p [ba,d,z,M,c,o,b,bj,t,b2,bc,x,bl,U,bi,A,w,l,bE] [54,ig,6740118,188100722,242494041,3953610,hZ,6442221,111477850,394715752,270897708,743133230,98593408,798092518,-156135729,19562202,4125978,17321094,db],p [ba,d,z,o,b,h,x,U,bi,A,w,l,I,dH,bX,gJ,iJ,N,iI] [4,eH,eO,eL,eQ,gc,29994912,89279964,-12827109,eF,eM,eE,hu,24981072,cq,69962204,114944116,41727612,9830908],p [ba,d,z,i,D,o,b,h,U,A,w,bi,l,I,bX,gJ,N,iK,dI] [28,104102152,3494876,123268420,118367120,2050020,53888436,105099820,205030980,10143364,2139396,6418209,8981308,38878448,11836712,263268840,466960788,16654048,649096492],p [ba,d,z,D,o,b,h,x,U,bi,A,w,l,I,dH,gJ,iJ,N,fU] [2,bA,bu,22965278,bG,bv,cm,-5210210,4224650,-2677771,bz,br,bx,dt,17755068,45510166,32348938,15599274,cq],p [ba,d,z,o,b,h,b2,x,U,bi,A,w,l,I,fV,bX,fW,N,lJ] [62,230511908,7738654,4539330,119324394,232721030,170198730,951000624,2355998418,-385633031,22460306,4737234,19887182,86087992,648378494,30262213,508576294,863785872,44981522],p [ba,d,z,M,c,o,b,h,x,U,bi,A,w,l,I,fV,fW,N,lK] [2,bA,bu,25014290,35510136,bG,bv,cm,da,27189928,-2677771,bz,br,bx,dt,da,21286689,33354342,cq],p [ba,d,z,c,o,b,j,b2,x,U,bi,A,w,l,bX,fW,bY,ej,bf] [2,bA,bu,85112758,bG,bv,eg,60131686,22572538,59790146,g5,bz,br,bx,cp,50131656,-26777344,20065618,gc],p [ba,d,z,i,c,o,b,h,x,U,bi,A,w,l,I,et,N,dI,hG] [1,f9,g7,13825,17504376,73215,gf,3753565,-2500105,2322325,1480978,gn,76407,gm,1388516,125346,19184091,16293294,1246645],p [ba,d,z,c,D,o,b,h,b6,x,bi,A,w,l,I,lL,N,dI,fU] [16,59486944,1997072,364081328,40056980,1171440,30793392,60057040,42953640,-80057100,33681853,5796208,1222512,5132176,22216256,40000120,306834856,220416084,4011072],p [ba,d,z,M,r,o,b,h,b2,bc,x,U,bi,A,w,l,I,e4,e5] [2,bA,bu,24955670,1786404,bG,bv,cm,35140746,20040606,52628318,39739282,-7691611,bz,br,bx,dt,10000420,cq],p [ba,d,g,z,M,c,o,b,bj,t,b2,bc,x,bl,U,cD,cs,bE,l] [54,ig,19562202,6740118,188100722,242494041,3953610,hZ,6442221,111477850,394715752,270897708,743133230,98593408,798092518,156135729,4125978,db,17321094],p [ba,d,g,z,M,c,r,o,b,h,x,bl,U,cD,cs,I,fV,bX,l] [2,bA,bz,bu,6644964,11625586,20067602,bG,bv,cm,5861986,13355486,26369042,gu,br,dt,3355066,cp,bx],p [ba,d,g,z,c,o,b,h,b2,bc,bl,gK,U,cD,cs,I,jv,et,l] [4,eH,eF,eO,24020457,eL,eQ,gc,9203623,1671280,17506426,7533266,52738084,10369382,eM,hu,2492963,cq,eE],p [ba,d,g,z,M,r,o,b,h,b2,bc,x,U,cD,cs,I,e4,e5,l] [2,bA,bz,bu,24955670,1786404,bG,bv,cm,35140746,20040606,52628318,39739282,7691611,br,dt,10000420,cq,bx],p [ba,d,g,z,M,c,o,b,bj,t,b2,bc,x,bl,U,V,dl,bE,l] [54,ig,19562202,6740118,188100722,242494041,3953610,hZ,6442221,111477850,394715752,270897708,743133230,98593408,798092518,4125978,156135729,db,17321094],p [ba,d,g,z,M,c,r,o,b,h,x,bl,U,V,dl,I,fV,bX,l] [2,bA,bz,bu,6644964,11625586,20067602,bG,bv,cm,5861986,13355486,26369042,br,gu,dt,3355066,cp,bx],p [ba,d,g,z,c,o,b,h,b2,bc,bl,gK,U,V,dl,I,jv,et,l] [4,eH,eF,eO,24020457,eL,eQ,gc,9203623,1671280,17506426,7533266,52738084,eM,10369382,hu,2492963,cq,eE],p [ba,d,g,z,M,r,o,b,h,b2,bc,x,U,V,dl,I,e4,e5,l] [2,bA,bz,bu,24955670,1786404,bG,bv,cm,35140746,20040606,52628318,39739282,br,7691611,dt,10000420,cq,bx],p [ba,g,z,M,c,r,e,b,f,j,h,t,bP,x,bl,gL,eU,dk,J] [3,dp,dx,23033358,14688464,12666743,15846981,dA,dB,1703160,5391987,3912472,8033313,-11945785,hx,-13077767,-11153802,dr,dD],p [ba,g,z,M,c,r,e,b,f,j,h,t,bP,x,bl,eV,eW,dk,J] [3,dp,dx,23033358,14688464,12666743,15846981,dA,dB,1703160,5391987,3912472,8033313,-11945785,hx,-9359833,f9,dr,dD],p [ba,g,z,M,c,e,b,f,j,h,t,bc,bP,x,bl,eX,cQ,dk,J] [42,15215046,5242314,347800498,180305010,221857734,80832654,10529064,61844469,37487589,80108094,25333486,112466382,-116574018,42616890,26935510,156153228,3209094,13471962]]
@[reducible] def c22:List FQ.C:=[p [b4,i,c,D,o,b,f,bR,b1,h,t,bb,y,bp,er,cC,di,dj,bJ,es] [3,9068039,19585062,10934554,h6,cO,cP,2655922,9243168,dd,5256662,cK,-15550506,11113102,ct,22011486,cI,cM,3171969,875835],p [b4,i,c,D,o,b,f,bR,b1,h,t,bb,y,bp,er,cC,di,dj,bJ,iA] [3,4980809,21336732,2760094,h6,cO,cP,6743152,23256528,dd,9927782,cK,-15550506,9945322,ct,18508146,cI,cM,3171969,875835],p [b4,i,c,e,q,b,f,j,b1,W,t,bb,y,fT,cC,di,dj,gG,iC,es] [3,eB,12867983,6708859,8291302,cO,cP,dd,8070242,8818046,7725816,cK,1032098,ct,13546086,cI,cM,8382461,6266111,1931454],p [b4,c,e,q,b,f,j,bR,h,t,bb,y,cF,fT,cC,di,dj,gG,j2,es] [3,29000967,6708859,8291302,cO,cP,8325315,eB,373902,7725816,cK,1032098,4409023,ct,13546086,cI,cM,315969,1800381,1931454],p [gN,d,i,c,r,D,e,q,b,f,j,t,b6,y,A,jk,em,bJ,iu,d0] [20,hv,hd,h1,ho,hw,90303644,82764184,hg,hr,hk,hq,82568404,49164728,7451180,ht,h7,bd,bd,hs],p [gN,d,i,c,r,D,e,q,b,f,j,t,b6,y,bk,jl,eo,bJ,iy,dg] [20,hv,hd,h1,ho,hw,90303644,82764184,hg,hr,hk,hq,82568404,49164728,7451180,ht,h7,bd,bd,hs],p [gN,d,i,c,r,D,e,q,b,f,j,t,b6,y,bk,hK,bg,bJ,fR,bD] [20,hv,hd,h1,ho,hw,90303644,82764184,hg,hr,hk,hq,82568404,49164728,7451180,ht,h7,bd,bd,hs],p [gN,d,i,c,r,D,e,q,b,f,j,t,b6,y,fR,bk,hK,bg,bJ,bD] [20,hv,hd,h1,ho,hw,90303644,82764184,hg,hr,hk,hq,82568404,49164728,bd,7451180,ht,h7,bd,hs],p [gN,d,i,c,e,q,b,f,j,b1,t,bF,bp,cF,er,f0,U,bg,bJ,dh] [3,e1,29066943,11681088,9858192,8727273,ca,bo,cj,14762796,7786728,12532740,692138,2443343,bZ,cd,5586039,bU,1946682,cc]]
@[reducible] def c23:List FQ.C:=[p [e6,i,c,e,q,b,f,j,b1,W,cn,y,iD,f1,ek,ce,cf,bK,eZ,d1] [6,dC,eR,ea,dM,bB,cg,cJ,3851180,ef,bN,ez,bt,bs,9585012,bm,bw,26445491,19368335,1508472],p [e6,i,c,e,q,b,f,j,h,bF,y,cF,f1,ek,ce,cf,cE,cR,d1,fM] [3,26682051,15574452,cY,cz,ca,bo,2399229,3106248,14917632,g4,11527859,cd,4792506,cc,bU,bZ,2420901,754236,-8780745],p [e6,i,c,e,q,b,f,d2,h,y,f1,ce,cf,cE,cR,d1,de,df,N,jp] [6,dC,eR,ea,dM,bB,cg,20238348,cJ,ez,bs,bm,bw,bt,4841802,bd,-3731182,cb,ef,26445491],p [e6,c,e,b,f,bR,h,bT,bF,y,f0,ce,cf,cR,de,df,N,cE,gO,hF] [3,42352887,1130919,ca,bo,31482459,cj,1950,10117224,-17452596,cd,cc,bU,bm,hS,d7,50351058,bZ,1583241,20469555],p [e6,i,r,e,q,b,f,j,y,f0,ce,cf,cR,de,df,cE,gO,iL,bf,iM] [6,dC,65704416,43863471,41601633,bB,cg,cJ,48294174,bs,bm,bw,3183792,-3731182,cb,bt,3166482,83861889,gs,19860777],p [e6,i,e,q,b,f,j,bR,y,f0,ce,cf,cR,de,df,N,cE,gO,bf,jn] [3,h5,cY,cz,ca,bo,cj,bd,g4,cd,cc,bU,bm,hS,d7,gi,bZ,1583241,bH,gl],p [e6,i,c,e,b,f,bT,e3,y,f0,ce,cf,cR,de,df,N,cE,gO,iN,hI] [3,fG,10870428,1130919,ca,bo,20471505,bH,3016959,cd,cc,bU,bm,hS,d7,50351058,bZ,1583241,41601633,cj],p [e6,i,c,e,q,b,f,j,y,f1,ce,cf,cE,cR,d1,de,df,bY,bf,jp] [6,dC,eR,ea,dM,bB,cg,cJ,ez,bs,bm,bw,bt,4841802,bd,-3731182,cb,ef,gs,26445491],p [e6,i,c,e,q,b,f,j,y,f0,ce,cf,cR,de,df,bY,bf,cE,gO,jo] [3,h5,gl,cY,cz,ca,bo,cj,g4,cd,cc,bU,bm,hS,d7,gi,bH,bZ,1583241,bd],p [e6,i,c,e,q,b,f,j,h,bF,cn,y,cF,f1,ce,cf,cE,cR,d1,cQ] [3,26682051,15574452,cY,cz,ca,bo,2399229,3106248,14917632,3988239,g4,11527859,cd,cc,bU,bZ,2420901,754236,4792506],p [gP,d,M,c,r,D,o,b,f,j,t,b6,y,bp,A,jk,em,bJ,iu,d0] [60,ih,ik,il,i0,ie,4392900,i1,15041520,i7,i8,ij,hU,ii,21735780,7489020,4584420,fk,fk,19245660],p [gP,d,M,c,r,D,o,b,f,j,t,b6,y,bp,bk,jl,eo,bJ,iy,dg] [60,ih,ik,il,i0,ie,4392900,i1,15041520,i7,i8,ij,hU,ii,21735780,7489020,4584420,fk,fk,19245660],p [gP,d,M,c,r,D,o,b,f,j,t,b6,y,bp,bk,hK,bg,bJ,fR,bD] [60,ih,ik,il,i0,ie,4392900,i1,15041520,i7,i8,ij,hU,ii,21735780,7489020,4584420,fk,fk,19245660],p [gP,d,M,c,r,D,o,b,f,j,t,b6,y,bp,fR,bk,hK,bg,bJ,bD] [60,ih,ik,il,i0,ie,4392900,i1,15041520,i7,i8,ij,hU,ii,fk,21735780,7489020,4584420,fk,19245660]]
@[reducible] def c24:List FQ.C:=[p [gP,d,M,c,D,e,q,b,f,j,t,e3,y,cF,er,f0,U,bg,bJ,dh] [24,89230416,120000360,145191663,43628742,64008832,65765992,46190088,6016608,56761176,3130938,85389153,2998976,67028599,8694312,2995608,82221480,1833768,11689920,7698264],p [hP,i,c,o,b,f,h,W,cn,b2,y,bp,iD,f1,ek,ce,cf,bK,eZ,d1] [6,3221312,44529598,fH,e7,e9,ga,16662192,ed,33221402,gW,h3,eb,ei,10960146,dP,ee,27418493,20646881,1375326],p [hP,M,c,iR,o,b,f,h,bT,y,bp,cF,f1,ek,ce,cf,cE,cR,d1,fM] [30,gb,330725910,13232997,2196450,gw,fh,gA,83310960,-24423312,8487976,233181613,gp,54800730,gD,gh,g6,22990170,6876630,-111538020],p [hP,M,c,iR,o,b,f,h,bT,y,bp,cF,f1,ce,cf,cE,cR,d1,de,df] [30,gb,330725910,13232997,2196450,gw,fh,gA,83310960,-24423312,8487976,233181613,gp,gD,gh,g6,22990170,6876630,-17621390,go],p [hP,c,cG,e,q,b,f,h,e3,cn,b2,y,cF,f0,ce,cf,bK,cE,d1,cQ] [3,39528699,13684035,ff,da,dA,dB,db,4165548,5673729,fB,-3521768,4970876,dx,dD,dr,dP,dp,1062114,5480073],p [lF,d,lG,M,c,o,b,h,hQ,lH,lI,bi,A,w,l,I,bX,fW,N,jf] [2,bA,bu,60131686,24981072,bG,bv,cm,20065618,22572538,59790146,g5,bz,br,bx,dt,cp,50131656,33354342,20065618]]
@[reducible] def c25:List FQ.C:=[p [hL,i,c,r,D,e,q,b,f,j,t,bb,bp,A,er,hM,cC,di,dj,bJ,es] [20,hd,h1,ho,hw,65721280,58181820,hg,hr,hk,hq,hv,24582364,664797,6786383,ht,141106704,hs,h7,22925723,5028240],p [hL,i,c,r,D,e,q,b,f,j,t,bF,bb,bp,er,hM,cC,di,dj,bJ,iA] [1,12914904,4494267,636139,2687531,3286064,2909091,f4,d6,dO,2030573,951657,d7,938222,fa,f7,6315606,f6,fj,1179526,bU],p [hL,i,c,D,e,q,b,f,j,b1,t,bb,y,fT,hN,cC,di,dj,gG,iC,es] [6,dC,22498082,4305700,23111956,20850118,bB,cg,cJ,9644676,17301644,bN,6791144,bt,bs,31192356,bm,bw,9947843,6764051,5401836],p [hL,i,c,D,e,q,b,f,j,b1,t,bF,bb,y,fT,hN,cC,di,dj,j2,es] [3,31651840,11249041,2152850,11555978,10425059,ca,bo,cj,14770181,8650822,9947843,e1,3395572,bZ,cd,15596178,cc,bU,bm,2700918],p [hO,M,c,r,D,e,q,b,f,j,t,e3,bb,bp,er,hM,cC,di,dj,bJ,es] [9,45000135,50208981,9596785,29634956,23441004,24099939,17321283,2256228,21285441,19246672,4912077,33461406,11011224,3260367,1123353,65321847,2886849,687663,10157418,2062989],p [hO,M,c,D,e,q,b,f,j,b1,t,e3,bb,bp,er,hM,cC,di,dj,bJ,iA] [3,fB,14902559,6659059,7813668,8033313,dA,dB,db,7824011,6884165,4846453,fx,2753524,dp,dx,19023297,dD,dr,3385806,687663],p [hO,M,c,e,q,b,f,j,b1,t,bb,b2,y,fT,hN,cC,di,dj,gG,iC,es] [6,20229352,32979040,17835976,18275266,e7,e9,ga,6530892,17191224,ed,9770738,4417280,eb,ei,28151370,dP,ee,14467799,10618667,4297806],p [hO,M,c,e,q,b,f,j,b1,t,e3,bb,y,cF,fT,hN,cC,di,dj,gG,es] [6,hf,28093671,17835976,18275266,e7,e9,ga,39234822,17191224,16351965,ed,4417280,4885369,eb,ei,28151370,dP,ee,3849132,4297806]]
end _F773_1
private theorem _k17:FQ.allOk 1 _F773_1.c0=true:=by decide +kernel
private theorem _k18:FQ.allOk 2 _F773_1.c1=true:=by decide +kernel
private theorem _k19:FQ.allOk 3 _F773_1.c2=true:=by decide +kernel
private theorem _k20:FQ.allOk 3 _F773_1.c3=true:=by decide +kernel
private theorem _k21:FQ.allOk 5 _F773_1.c4=true:=by decide +kernel
private theorem _k22:FQ.allOk 6 _F773_1.c5=true:=by decide +kernel
private theorem _k23:FQ.allOk 7 _F773_1.c6=true:=by decide +kernel
private theorem _k24:FQ.allOk 8 _F773_1.c7=true:=by decide +kernel
private theorem _k25:FQ.allOk 9 _F773_1.c8=true:=by decide +kernel
private theorem _k26:FQ.allOk 15 _F773_1.c9=true:=by decide +kernel
private theorem _k27:FQ.allOk 16 _F773_1.c10=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F773_1.c11=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F773_1.c12=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F773_1.c13=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F773_1.c14=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F773_1.c15=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F773_1.c16=true:=by decide +kernel
private theorem _k34:FQ.allOk 18 _F773_1.c17=true:=by decide +kernel
private theorem _k35:FQ.allOk 18 _F773_1.c18=true:=by decide +kernel
private theorem _k36:FQ.allOk 18 _F773_1.c19=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F773_1.c20=true:=by decide +kernel
private theorem _k38:FQ.allOk 18 _F773_1.c21=true:=by decide +kernel
private theorem _k39:FQ.allOk 19 _F773_1.c22=true:=by decide +kernel
private theorem _k40:FQ.allOk 19 _F773_1.c23=true:=by decide +kernel
private theorem _k41:FQ.allOk 19 _F773_1.c24=true:=by decide +kernel
private theorem _k42:FQ.allOk 20 _F773_1.c25=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_aux_1_63:MixRules62 .aux 64 ⟨17490687,17867660,-16783686,5818182,8049029,-13866611,-1005653,0,2926915,50,252285,1835159,-7053165,1591914,372559,276335,83804⟩ 265316:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x7:=h.q.he.1;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u1:=h.q.hc;have u2:=h.q.hL;have u3:=h.q.hi;have u4:=h.q.hr;have u6:=h.q.hX;have u8:=h.limit;have u9:=h.cz;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q4,q8,t7,m2⟩|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8⟩
  ·rcases compatibleZero67x0 (mix) q4 (by decide) with ⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩
   ·exact FQ.g16 _k27 29 u1 u3 k1 k2 u9 x6 x3 un ue ezr erz q4 q8 t7 m2 t0
   ·exact FQ.g16 _k27 30 u1 u3 k1 k2 x6 x3 un ue ezr erz q4 q8 t7 m2 t0 w0
  ·rcases compatibleZero67x1 (mix) q4 (by decide) with ⟨q2,q6⟩|⟨q2,q6,y1⟩
   ·rcases h.noGPay with q0|⟨q0,q5⟩|q0
    ·exact FQ.g17 _k30 24 u1 u2 u6 x7 x9 k1 u9 x6 um ut ez az hz.hw q4 q8 q6 q0
    ·exact FQ.g17 _k30 25 u1 u2 u6 x9 u4 k1 u9 x5 av ez ezr erz hz.hw q4 q8 q6 q5
    ·rcases h.zeros60 with ⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩|⟨q3,y0,y5,y8⟩
     ·exact FQ.g17 _k30 26 u1 u2 u6 x9 u4 k1 u9 av ez ezr erz hz.hw q4 q8 q6 q0 y0
     ·exact FQ.g17 _k31 0 u1 u2 u6 x8 u3 k1 u9 u8 x3 un ez ezr q4 q8 q6 q0 y0
     ·exact FQ.g17 _k31 1 u1 u2 u6 x7 u3 x9 u4 k1 u9 u8 ut erz q4 q8 q6 q3 y8
     ·exact FQ.g17 _k31 2 u1 u2 u6 x8 u3 k1 u9 u8 x3 un ue ezr erz q4 q8 q6 y8
     ·exact FQ.g17 _k31 3 u1 u2 u6 x9 h.q.ha k1 u9 re ut ue erz q4 q8 q6 q3 y5 y8
     ·rcases h.neg hz with q1|⟨q1,q9⟩
      ·rcases step53 p (219) with y4|y4
       ·rcases h.vCases with y3|⟨y3,t3,w6,w9,m3,m8⟩
        ·rcases step53 a (3) with t1|t1
         ·exact FQ.g17 _k31 4 u1 u2 u6 k1 u9 u8 ut ez q4 q8 q6 q3 y8 q1 y4 y3 t1
         ·exact FQ.g18 _k34 9 u1 u2 u6 x8 k1 u9 u8 h.oddLimit ut ay q4 q8 q6 q0 q3 y8 y3 t1
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y3
         exact _P fun z=>FQ.f8 _k24 0 x7 u0 q4 y8 q1 y4 y3 t3 vr
       ·exact FQ.g17 _k31 5 u1 u2 u6 u3 x9 k1 u9 u8 ut erz q4 q8 q6 q3 y8 q1 y4
      ·exact FQ.g17 _k31 6 u1 u2 u6 u3 k1 u9 u8 x3 un ue ezr q4 q8 q6 q0 y8 q1
     ·exact FQ.g17 _k31 7 u1 u2 u6 x8 u3 k1 u9 u8 x3 un ez ezr erz q4 q8 q6 y8
   ·exact FQ.g17 _k31 8 u1 u2 u6 x9 k1 x5 ut rb ez ezr erz az hz.hw q4 q8 q6 y1
  ·rcases h.fix with q2|⟨q2,q6,y1⟩
   ·obtain ⟨q0,q5⟩:=compatibleZero67x2 (mix) q4 (by decide)
    exact FQ.g16 _k27 31 u1 u2 u6 x9 u0 u4 k1 u9 ut rb ez erz q4 q8 q2 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x2 (mix) q4 (by decide)
    exact FQ.g17 _k31 9 u1 u2 u6 x7 x9 u0 u4 k1 u9 x5 av ezr erz q4 q8 y1 q5
  ·rcases h.noGPay with q2|⟨q2,q6⟩|q2
   ·exact _P fun z=>FQ.f8 _k24 5 x7 x9 u0 k1 k2 az hz.hw q4 q2
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g17 _k31 10 u1 u2 u6 x9 u4 k1 u9 x5 av ez ezr erz hz.hw q4 q8 q6 q5
   ·obtain ⟨q0,q5⟩:=compatibleZero67x3 (mix) q4 (by decide)
    exact FQ.g17 _k31 11 u1 u2 u6 x9 u4 k1 u9 ut av ez erz az hz.hw q4 q8 q2 q5
  ·rcases compatibleZero67x4 (mix) q4 (by decide) with ⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with q0|q0
    ·exact _P fun z=>FQ.f6 _k22 0 x9 ez kwz q4 q0
    ·rcases h.vCases with q3|⟨q3,y0,y5,y8,w4,m1⟩
     ·rcases h.uCases with q1|⟨q1,q9,y9,t2,m0⟩
      ·rcases h.zeros60 with ⟨y4,t6⟩|⟨y4,t6⟩|⟨y4,t6,t9,w7⟩|⟨y4,t6,t9,w7⟩|⟨y4,t6,t9,w7⟩|⟨y4,t6,t9,w7⟩|⟨y4,t6,t9,w7⟩
       ·exact FQ.g16 _k28 0 u1 u2 x8 u3 k1 k2 u9 x6 q8 q2 q6 y1 q0 q3 q1 y4
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y3|y3
        ·exact FQ.g18 _k34 10 u1 u2 u3 k1 k2 u9 x6 x3 ay q8 q2 q6 y1 q0 q3 q1 t6 y3
        ·rcases step53 w (0) with t1|t1
         ·exact FQ.g16 _k28 1 u1 u2 u3 h.q.hK k1 u9 x6 x3 q8 q2 q6 y1 q0 q3 q1 t1
         ·exact FQ.g16 _k28 2 u1 u2 x8 x9 k1 k2 u9 x6 x3 ez q4 q8 q6 y1 q1 t1
       ·exact FQ.g17 _k31 12 u1 u2 x8 u3 k1 k2 u9 x6 x3 q4 q8 q6 y1 q3 q1 t6 t9
       ·exact FQ.g17 _k31 13 u1 u2 x8 u3 k1 k2 u9 x3 q4 q8 q6 y1 q3 q1 t6 t9 w7
       ·exact FQ.g17 _k31 12 u1 u2 x8 u3 k1 k2 u9 x6 x3 q4 q8 q6 y1 q3 q1 t6 t9
       ·exact FQ.g17 _k31 14 u1 u2 x8 u3 k1 k2 u9 x3 q4 q8 q6 y1 q3 q1 t6 t9 w7
       ·exact FQ.g17 _k31 15 u1 u2 x8 u3 k1 k2 u9 x3 q4 q8 q6 y1 q3 q1 t6 t9 w7
      ·rcases h.fix with y4|⟨y4,t6,t9⟩
       ·exact _P fun z=>FQ.f1 _k17 1 q9 y4
       ·exact FQ.g17 _k31 16 u1 u2 x8 u3 k1 u9 x6 uk q4 q8 q6 y1 q0 q3 q1 y9 t9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q3
      exact FQ.g16 _k28 3 u1 u2 u3 k1 u9 x6 x3 kz q4 q8 q6 y1 q0 q3 m1 ve
   ·exact FQ.g16 _k28 4 u1 u2 u6 x8 u3 k1 x6 ut uk ez kz kwz q4 q8 q6 y1
   ·exact FQ.g16 _k28 5 u1 u2 u6 x8 u3 k1 u9 x6 ut uk ez kz kwz q8 q2 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have nhp:=hp
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u2:=h.q.hL;have u3:=h.q.hi;have u5:=h.q.ha;have u6:=h.q.hX;have u9:=h.cz;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q4,q8⟩|⟨q4,q8⟩|⟨q4,q8,t7⟩|⟨q4,q8,t7⟩|⟨q4,q8⟩
  ·rcases hf with q2|q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact FQ.g17 _k31 17 u2 u6 x8 u3 u0 h.q.hK k1 k2 u9 x6 x3 uv cm hg q8 q2 q5
    ·exact FQ.g17 _k31 18 u2 u6 x8 u3 u0 k1 k2 u9 x6 x3 uv cm hg q8 q2 q0 y6
    ·exact _P fun z=>FQ.f3 _k19 0 q4 q0
    ·exact _P fun z=>FQ.f3 _k19 1 q4 q0
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact FQ.g18 _k34 11 u2 u6 x8 u3 x9 k1 k2 u9 x6 x3 un av cm hg q4 q8 q2 q5
    ·exact FQ.g18 _k34 12 u2 u6 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hg q4 q8 q2 y6
    ·exact _P fun z=>FQ.f3 _k19 0 q4 q0
    ·exact _P fun z=>FQ.f3 _k19 1 q4 q0
  ·rcases h.far1 hg more q4 with q2|q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k19 2 q4 q0
    ·rcases hf with q3|q3
     ·exact FQ.g17 _k31 19 u2 x8 u3 u0 k1 k2 u9 x6 x3 uv cm hg q4 q8 q2 y6 q3
     ·exact FQ.g18 _k34 13 u2 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hg q4 q8 q2 y6 q3
    ·exact _P fun z=>FQ.f3 _k19 3 q4 q0
    ·exact _P fun z=>FQ.f3 _k19 4 q4 q0
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0⟩
     ·exact _P fun z=>FQ.f1 _k17 0 q2 q3
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g17 _k31 20 u2 u6 x8 u3 u0 k1 k2 u9 x6 x3 uv q4 q8 q2 q0 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g17 _k31 21 u2 u6 x8 u3 u0 k1 k2 u9 x6 x3 uv q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g17 _k31 22 u2 u6 x8 u3 u0 k1 k2 u9 x6 x3 uv q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
    ·rcases h.bucket hg with q3|⟨q3,y0⟩|⟨q3,y0⟩|⟨q3,y0⟩
     ·exact _P fun z=>FQ.f1 _k17 0 q2 q3
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g18 _k34 14 u2 u6 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q2 q0 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g18 _k35 0 u2 u6 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
     ·rcases costs53 mix nhp with ⟨q1,q9⟩|⟨q1,q9,y9⟩|⟨q1,q9,y9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f3 _k19 2 q4 q1
      ·exact FQ.g18 _k35 1 u2 u6 x8 u3 x9 u5 k1 k2 u9 x6 x3 av q4 q8 q0 q3 y0 y9
      ·exact _P fun z=>FQ.f3 _k19 3 q4 q1
      ·exact _P fun z=>FQ.f3 _k19 4 q4 q1
  ·rcases hp with q2|⟨q2,q6⟩|q2
   ·exact _P fun z=>FQ.f3 _k19 5 q4 q2
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k19 6 q4 q0
    ·exact _P fun z=>FQ.f3 _k19 5 q4 q5
    ·rcases hf with q3|q3
     ·exact FQ.g17 _k31 23 u6 x8 u3 u0 k1 k2 u9 x6 x3 uv cm hg q4 t7 q6 y6 q3
     ·rcases h.vCases with q1|⟨q1,q9,y9,t2,m0,t8⟩
      ·rcases h.bucket hg with y4|⟨y4,t6⟩|⟨y4,t6⟩|⟨y4,t6⟩
       ·rcases h.uCases with y3|⟨y3,t3,w6,w9,m3⟩
        ·rcases step53 k (32) with t1|t1
         ·exact FQ.g17 _k31 24 h.q.hc u6 u3 k1 u9 x6 x3 ef her q4 t7 q6 y6 q1 y4 y3 t1
         ·exact FQ.g17 _k31 25 h.q.hc u6 x8 u3 k1 u9 x6 x3 her t7 q2 q6 y6 q1 y4 y3 t1
        ·exact FQ.g18 _k35 2 h.q.hc u6 x8 u3 k1 u9 x6 um hg ef q4 t7 q6 y6 q3 q1 t3 w6
       ·exact FQ.g18 _k35 3 u6 x8 u3 x9 k1 k2 u9 x6 un ut av t7 q2 q6 y6 q3 y4 t6
       ·exact FQ.g18 _k35 4 u6 x8 u3 x9 u5 k1 k2 u9 x6 ut av t7 q2 q6 y6 q3 y4 t6
       ·exact FQ.g18 _k35 5 u6 x8 u3 x9 u5 k1 k2 u9 x6 ut av t7 q2 q6 y6 q3 y4 t6
      ·rcases step53 r (65) with y4|y4
       ·exact _P fun z=>FQ.f5 _k21 0 hg q2 q3 q9 t2 y4
       ·rcases h.bucket hg with y3|⟨y3,t3⟩|⟨y3,t3⟩|⟨y3,t3⟩
        ·rcases splitGap53 h.q.hp (by decide) (32) with t1|t1
         ·exact _P fun z=>FQ.f2 _k18 3 x8 y4 t1
         ·exact FQ.g17 _k31 26 h.q.hc u6 x8 u3 k1 k2 u9 x6 x3 q4 t7 q6 y6 q1 t8 y3 t1
        ·exact FQ.g18 _k35 6 u6 x8 u3 k1 k2 u9 x6 x3 t7 q2 q6 y6 q3 q1 q9 t8 y3 t3
        ·exact FQ.g18 _k35 7 u6 x8 u3 k1 k2 u9 x6 x3 t7 q2 q6 y6 q3 q1 q9 t8 y3 t3
        ·exact FQ.g18 _k35 8 u6 x8 u3 k1 k2 u9 x6 x3 t7 q2 q6 y6 q3 q1 q9 t8 y3 t3
    ·exact _P fun z=>FQ.f3 _k19 7 q2 q0
   ·rcases costs53 mix nhp with ⟨q0,q5⟩|⟨q0,q5,y6⟩|⟨q0,q5,y6⟩|⟨q0,q5⟩
    ·exact _P fun z=>FQ.f3 _k19 8 q2 q0
    ·exact _P fun z=>FQ.f3 _k19 9 q2 q5
    ·exact _P fun z=>FQ.f3 _k19 10 q2 q0
    ·exact FQ.g18 _k35 9 u2 u6 x8 u3 k1 u9 x3 x5 un uv av cm gr her hw t7 q2 q5
  ·rcases costs53 mix nhp with ⟨q2,q6⟩|⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·exact _P fun z=>FQ.f3 _k19 11 q4 q2
   ·exact _P fun z=>FQ.f3 _k19 12 q4 q6
   ·exact _P fun z=>FQ.f3 _k20 0 q4 q2
   ·exact FQ.g18 _k35 10 u2 u6 x8 u3 u0 k1 u9 x3 x5 uv av cm gr her hw q4 t7 q6
  ·rcases costs53 mix nhp with ⟨q2,q6⟩|⟨q2,q6,y1⟩|⟨q2,q6,y1⟩|⟨q2,q6⟩
   ·exact _P fun z=>FQ.f3 _k20 1 q4 q2
   ·exact _P fun z=>FQ.f3 _k20 2 q4 q6
   ·exact _P fun z=>FQ.f3 _k20 3 q4 q2
   ·exact FQ.g18 _k35 11 u2 u6 x8 u3 u0 k1 u9 x3 x5 uv av cm gr her hw q4 q8 q6
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u1:=h.q.hc;have u3:=h.q.hi;have u5:=h.q.ha;have u9:=h.cz;have k1:=h.b0;have k2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q7|q7
  ·specialize eqn2 q7
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn q7
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0⟩:=eqn2
      exact FQ.g19 _k39 4 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hk hL hX wax1 q2 q3 y0
     ·obtain ⟨q3,y0⟩:=eqn2
      exact FQ.g18 _k35 12 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk hL hX wax0 wax1 q0 y0
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9⟩:=eqn2
       exact FQ.g18 _k35 13 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk hL hX wax1 q2 q1 q9
      ·obtain ⟨q1,q9⟩:=eqn2
       exact FQ.g18 _k35 13 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk hL hX wax1 q2 q1 q9
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 0 hg q5 q1
      ·obtain ⟨q1,q9⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 0 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g19 _k39 5 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hk wax1 wax2 wax3 q2 q3 y8
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g18 _k35 14 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk wax0 wax1 wax2 wax3 q0 y8
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g18 _k35 15 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk wax1 wax2 wax3 q2 q1 t2
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g18 _k35 15 u1 x8 u3 k1 k2 u9 x6 un ut uv hg hk wax1 wax2 wax3 q2 q1 t2
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 1 hg q5 q1
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 1 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g19 _k39 6 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hk wax1 wax2 wax3 q2 q3 y8
     ·obtain ⟨q3,y0,y5,y8⟩:=eqn2
      exact FQ.g19 _k39 6 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hk wax1 wax2 wax3 q2 q3 y8
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact FQ.g19 _k39 7 u1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av hg hk wax0 wax1 wax2 wax3 q3 t2
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with y4|y4
       ·rcases step53 k (9) with y3|y3
        ·exact _P fun z=>FQ.f8 _k24 1 x9 h.q.hv.2 k1 k2 hk q2 q0 y3
        ·exact FQ.g18 _k35 16 u1 x8 k1 u9 x6 ut uv ie hk q7 wax1 wax2 wax3 q2 q0 t2 y4 y3
       ·rcases step53 k (12) with y3|y3
        ·exact FQ.g17 _k31 27 u1 x8 u3 k1 k2 u9 x6 ut uv hk q7 wax1 wax2 wax3 t2 y4 y3
        ·exact FQ.g17 _k31 28 u1 x8 u3 k1 u9 x6 x3 un uv hk q7 wax1 wax2 wax3 t2 y4 y3
     ·rcases nu with q3|q3
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 2 hg q5 q1
      ·obtain ⟨q1,q9,y9,t2⟩:=eqn2
       exact _P fun z=>FQ.f2 _k18 2 hg q5 q1
   ·rcases nu2 with q2|q2
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g19 _k39 8 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu2 xmu2 q7 wax2 q2 y5
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g19 _k39 8 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu2 xmu2 q7 wax2 q2 y5
    ·rcases nu with q0|q0
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      exact FQ.g19 _k39 8 u1 x8 u3 k1 k2 u9 x6 x3 un av ue hs rv lmu xmu q7 wax2 q0 y5
     ·obtain ⟨q3,y0,y5⟩:=eqn2
      rcases h.vCases with q1|⟨q1,q9,y9,t2,m0,t8⟩
      ·rcases nearDiv53 nuq2 with y4|⟨y4,t6⟩
       ·exact FQ.g18 _k36 0 u1 x8 u3 k1 k2 u9 x6 um ut hk q7 wax0 wax1 wax2 q2 y5 q1 y4
       ·rcases nearDiv53 nuq with y3|⟨y3,t3⟩
        ·exact FQ.g18 _k36 0 u1 x8 u3 k1 k2 u9 x6 um ut hk q7 wax0 wax1 wax2 q0 y5 q1 y3
        ·rcases step53 w (0) with t1|t1
         ·exact FQ.g17 _k31 29 u1 u3 k1 u9 x6 re ut uk ue hk q7 wax0 wax1 wax2 y5 q1 t1
         ·rcases h.uCases with w1|⟨w1,m5,m9,x0,x1⟩
          ·rcases step53 i (0) with w3|w3
           ·exact FQ.g17 _k31 30 u1 x8 x9 k1 k2 u9 x6 x3 hk q7 wax0 wax1 wax2 y5 t1 w1 w3
           ·exact FQ.g17 _k31 31 u1 x8 k1 k2 u9 x6 x3 re hk q7 wax0 wax1 wax2 y5 q1 w1 w3
          ·exact FQ.g17 _k32 0 u1 x8 u3 k1 u9 x6 uk ur hk q7 wax0 wax1 wax2 y5 q1 w1 m5
      ·have vr:=hv q1
       rcases nearDiv53 nuq2 with y4|⟨y4,t6⟩
       ·exact FQ.g18 _k36 1 u1 x8 u3 k1 k2 u9 x6 x3 hk q7 wax0 wax1 wax2 q2 y5 q1 t8 y4
       ·rcases nearDiv53 nuq with y3|⟨y3,t3⟩
        ·exact FQ.g18 _k36 1 u1 x8 u3 k1 k2 u9 x6 x3 hk q7 wax0 wax1 wax2 q0 y5 q1 t8 y3
        ·rcases splitGap53 h.q.hp (by decide) (0) with t1|t1
         ·exact _P fun z=>FQ.f2 _k18 4 x8 vr t1
         ·exact FQ.g17 _k32 1 u1 x8 u3 k1 k2 u9 x6 x3 hk q7 wax0 wax1 wax2 y5 q1 t8 t1
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k42 0 x8 u3 x9 u5 k1 k2 u9 x6 x3 av cm hs hL lmu2 xmu2 q7 y2 y q2 q0
    ·exact FQ.g20 _k42 1 x8 u3 x9 u5 k1 k2 u9 x6 x3 av ue cm hs lmu2 xmu2 q7 y2 y q2 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
    ·rcases nu with q3|q3
     ·exact FQ.g20 _k42 2 x8 u3 u5 k1 k2 u9 x6 x3 un av cm hk lmu xmu q7 y2 y q2 q0 q3
     ·exact FQ.g19 _k40 0 x8 u3 k1 k2 u9 x6 x3 un uv cm hk lmu2 xmu2 q7 y2 y q2 q0 q3
    ·rcases nu with q3|q3
     ·exact FQ.g20 _k42 3 x8 u3 u5 k1 k2 u9 x6 x3 un av ue cm hk lmu xmu q7 y2 y q5 q3
     ·rcases h.bucket hg with q1|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
      ·exact _P fun z=>FQ.f1 _k17 0 q7 q1
      ·exact FQ.g19 _k40 1 x8 u3 k1 k2 u9 x6 x3 ut ue hk rv xmu2 q7 y2 y q0 q5 q3 q9
      ·rcases h.vCases with y4|⟨y4,t6,t9,w7,x2,m7⟩
       ·rcases nearDiv53 nuq with y3|⟨y3,t3⟩
        ·exact FQ.g19 _k40 2 x8 u3 k1 k2 u9 x6 um ut hk xmu2 y2 y q0 q5 q3 q1 q9 y4 y3
        ·rcases step53 w (0) with t1|t1
         ·exact FQ.g19 _k40 3 u3 k1 u9 x6 re ut uk ue hk xmu y2 y q5 q1 q9 y4 y3 t3 t1
         ·rcases h.uCases with w1|⟨w1,m5,m9,x0,x1⟩
          ·rcases step53 i (0) with w3|w3
           ·exact FQ.g19 _k40 4 x8 x9 k1 k2 u9 x6 x3 hk xmu y2 y q5 q1 q9 y3 t3 t1 w1 w3
           ·exact FQ.g19 _k40 5 x8 k1 k2 u9 x6 x3 re hk xmu y2 y q5 q1 q9 y4 y3 t3 w1 w3
          ·exact FQ.g19 _k40 6 x8 u3 k1 u9 x6 uk ur hk xmu y2 y q5 q1 q9 y4 y3 t3 w1 m5
       ·have vr:=hv y4
        rcases nearDiv53 nuq with y3|⟨y3,t3⟩
        ·exact FQ.g19 _k40 7 x8 u3 k1 k2 u9 x6 x3 hk xmu2 y2 y q0 q5 q3 q1 q9 y4 m7 y3
        ·rcases splitGap53 h.q.hp (by decide) (0) with t1|t1
         ·exact _P fun z=>FQ.f2 _k18 4 x8 vr t1
         ·exact FQ.g19 _k40 8 x8 u3 k1 k2 u9 x6 x3 hk xmu y2 y q5 q1 q9 y4 m7 y3 t3 t1
      ·exact FQ.g19 _k40 9 x8 u3 k1 k2 u9 x6 x3 ut ue cm hk rv xmu2 y2 y q0 q5 q3 q9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x3:=h.pay.pole.1;have x5:=h.pay.floor;have x6:=h.pay.pos;have x8:=h.q.he.2;have x9:=h.q.hv.1;have u0:=h.q.hv.2;have u1:=h.q.hc;have u2:=h.q.hL;have u3:=h.q.hi;have u5:=h.q.ha;have u6:=h.q.hX;have u9:=h.cz;have k1:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q7|⟨q7,t4⟩|⟨q7,t4⟩|⟨q7,t4⟩
  ·have extra:=mainY q7
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one q7
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k24 2 x9 u0 u5 k1 h.so hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k24 3 x9 u0 u5 k1 h.so hg hw high.eq wax0
   ·obtain ⟨q2,q6,y1⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (63) with q0|q0
    ·exact _P fun z=>FQ.f8 _k24 6 x9 u0 u5 k1 h.so hg high.eq wax0 q0
    ·rcases h.uCases with q3|⟨q3,y0,y5,y8,w4⟩
     ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
      ·exact _P fun z=>FQ.f2 _k18 5 x8 q0 q1
      ·exact _P fun z=>FQ.f7 _k23 1 x9 u0 k1 h.so ie hw wax0 q1
     ·exact _P fun z=>FQ.f8 _k24 7 x9 u0 k1 h.so hg hw high.eq wax0 y5
   ·obtain ⟨q2,q6⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k36 2 u1 u2 u6 x8 u3 x9 k1 u9 x6 x3 ut av hg la high.eq wax0 wax1 q6
   ·obtain ⟨q2,q6,y1,t0⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k36 3 u1 x8 u3 x9 k1 u9 x6 x3 ut av hg la high.eq wax0 wax1 wax2 wax3 t0
   ·obtain ⟨q2,q6,y1⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    exact FQ.g18 _k36 4 u1 u2 x8 u3 x9 k1 u9 x6 x3 ut av hg la high.eq wax0 wax1 wax2 y1
   ·obtain ⟨q2,q6,y1,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨q0,q5⟩|⟨q0,q5,y6,t5⟩|⟨q0,q5,y6,t5⟩|⟨q0,q5,y6,t5,w8⟩|⟨q0,q5,y6,t5,w8⟩
    ·rcases h.vCases with q3|⟨q3,y0,y5,y8,w4,m1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with q1|q1
      ·exact _P fun z=>FQ.f6 _k22 3 x8 x9 u0 u5 hg lm q1
      ·rcases h.uCases with y4|⟨y4,t6,t9,w7,x2⟩
       ·exact FQ.g18 _k36 5 u1 u6 x8 u0 k1 u9 x5 lm high.eq q7 wax0 wax1 wax2 y1 q5 q3 q1 y4
       ·rcases splitGap53 h.q.hp (by decide) (21) with y3|y3
        ·exact _P fun z=>FQ.f6 _k22 4 x8 x9 u0 hg lm t9 y3
        ·exact FQ.g18 _k36 6 u1 u6 u0 k1 u9 x5 um ie high.eq high.w5 q7 wax0 wax1 wax2 y1 q5 q3 y3
     ·exact _P fun z=>FQ.f1 _k17 1 q0 w4
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exact _P fun z=>FQ.f6 _k22 3 x8 x9 u0 u5 hg lm q3
     ·rcases h.vCases with q1|⟨q1,q9,y9,t2,m0,t8⟩
      ·rcases step53 k (53) with y4|y4
       ·rcases step53 a (0) with y3|y3
        ·exact FQ.g18 _k36 7 u1 u6 k1 u9 ut lm high.eq q7 wax0 wax1 wax2 y1 q0 t5 q3 q1 y4 y3
        ·exact FQ.g18 _k36 8 u1 u6 x8 k1 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 q5 y6 t5 q1 y3
       ·rcases step53 p (194) with y3|y3
        ·exact FQ.g18 _k36 9 u1 u6 x8 k1 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 y6 t5 q1 y4 y3
        ·exact FQ.g18 _k36 10 u1 u6 x8 u3 u5 k1 u9 ut high.eq q7 wax1 wax2 y1 q0 y6 q1 y4 y3
      ·exact FQ.g18 _k36 11 u1 u6 x8 u3 k1 u9 x3 high.eq high.w2 q7 wax0 wax1 wax2 y1 t5 q1 q9 t8
    ·rcases h.vCases with q3|⟨q3,y0,y5,y8,w4,m1⟩
     ·rcases step53 k (53) with q1|q1
      ·exact _P fun z=>FQ.f8 _k24 4 x8 lm high.eq q7 wax0 q5 q3 q1
      ·rcases step53 p (194) with y4|y4
       ·rcases step53 a (0) with y3|y3
        ·exact _P fun z=>FQ.f9 _k25 0 x8 high.eq q7 wax0 y6 t5 q3 q1 y4 y3
        ·exact FQ.g18 _k36 12 u1 u6 x8 u3 k1 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 t5 q3 q1 y3
       ·exact FQ.g18 _k36 13 u1 u6 x8 u3 u5 k1 u9 ut high.eq q7 wax0 wax1 wax2 y1 q0 q3 q1 y4
     ·exact _P fun z=>FQ.f6 _k22 2 x8 u3 high.w2 y6 q3 y0
    ·exact FQ.g18 _k36 14 u1 u6 x9 u0 k1 u9 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q0 q5 t5
    ·exact FQ.g18 _k36 15 u1 u6 x8 x9 k1 u9 ut ie lm high.eq q7 wax0 wax1 wax2 y1 q0 q5 t5
   ·rcases se q7 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩|⟨q2,q6,y1,t0,w0⟩
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 16 u1 u2 u6 x8 u0 k1 u9 x5 uv av lm high.eq high.w2 q7 wax0 y7 q6 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 17 u1 u2 u6 x8 x9 u5 k1 u9 ut high.eq high.w2 q7 wax0 y7 q2 y1 t0 q5
     ·rcases h.vCases with q0|⟨q0,q5,y6,t5,w8,m4⟩
      ·obtain ⟨q3,y0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k36 18 u1 u2 u6 x8 u3 u5 k1 u9 ut lm high.eq q7 wax0 y7 q2 t0 q0 y0
      ·exact _P fun z=>FQ.f6 _k22 2 x8 u3 high.w2 y1 q0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 19 u1 u2 u6 x8 x9 k1 u9 ut ie lm high.eq q7 wax0 y7 q2 q6 t0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 19 u1 u2 u6 x8 x9 k1 u9 ut ie lm high.eq q7 wax0 y7 q2 q6 t0 q5
    ·rcases h.mains60 high with ⟨q2,q6⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0⟩|⟨q2,q6,y1,t0,w0⟩|⟨q2,q6,y1,t0,w0⟩
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 20 u1 u2 u6 x8 u0 k1 u9 x5 uv av lm high.eq high.w2 q7 wax1 ge8 q6 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 21 u1 u2 u6 x8 x9 u5 k1 u9 ut high.eq high.w2 q7 wax1 ge8 q2 y1 t0 q5
     ·rcases h.vCases with q0|⟨q0,q5,y6,t5,w8,m4⟩
      ·obtain ⟨q3,y0⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k36 22 u1 u2 u6 x8 u3 u5 k1 u9 ut lm high.eq q7 wax1 ge8 q2 t0 q0 y0
      ·exact _P fun z=>FQ.f6 _k22 2 x8 u3 high.w2 y1 q0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 23 u1 u2 u6 x8 x9 k1 u9 ut ie lm high.eq q7 wax1 ge8 q2 q6 t0 q5
     ·obtain ⟨q0,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k36 23 u1 u2 u6 x8 x9 k1 u9 ut ie lm high.eq q7 wax1 ge8 q2 q6 t0 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k36 24 u2 u6 x8 u3 k1 u9 x6 x3 ut av lm la high.eq high.w2 q7 t4 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k36 25 u2 u6 x8 u3 k1 u9 x6 x3 ut av lm la high.eq high.w2 q7 t4 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 0 u2 u6 x8 u3 k1 u9 x6 x3 ut av lm la high.eq high.w2 q7 t4 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG64Aux63

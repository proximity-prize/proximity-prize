import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F417_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hq:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)
def hr:=m 4 (a (s v3 v4) v7)
def hs:=a (a (a (s (s (m 2 v9) hq) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v14)
def ht:=a (a (a (a (a (a (a (m 40109760000 (s v0 v1)) (m 37345379200 v1)) (m (-38132419200) v2)) (m 8121678212 v3)) (m 22840241788 (s v4 v5))) (m (-30961920000) v6)) (m (-5072569980) (s v7 v5))) (m 27449541882 v8)
def hu:=s (s (s hq (m 42 v0)) (k 16)) (m 15 v14)
def hv:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)
def hw:=m 4 (a (s v0 v1) v2)
def hx:=m 2 (k 128)
def hy:=m 3 (k 128)
def hz:=s (s (s (m 8 v3) (m 4 v7)) (k 34)) (m 31 v0)
def hA:=m (-2) (k 128)
def hB:=m 2 v11
def hC:=s (m 4 v11) (m 2 (a v4 v0))
def hD:=m (-3) (k 128)
def hE:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def hF:=m 4 (s (s (a v15 hB) v7) v4)
def hG:=m 4 (s (s (a v16 hB) v7) v4)
def hH:=m 4 (k 128)
def hI:=s (s (s (a hv (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def hJ:=s (a (m 3 v6) v2) (m 2 v0)
def hK:=m (-6) (k 128)
def fQ:=L (k 2) v0
def fc:=L v0 z0
def ft:=T v0 z0
def fF:=L hH v0
def gK:=T v0 hH
def b:=L z0 v0
def gW:=L (a (s v0 (m 2 v1)) z1) v2
def h4:=L v2 (s v0 (m 2 v1))
def hf:=L v0 (s v1 (m 2 v2))
def ho:=L (a (s v1 (m 2 v2)) z1) v0
def cx:=L hw z0
def dy:=E hw hx
def ff:=L hy hw
def ey:=E hw (k 128)
def fh:=L hx hw
def eD:=L hw (k 128)
def eE:=L (m 5 (k 128)) hw
def eF:=L (m 7 (k 128)) hw
def g0:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def g2:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def fu:=L v3 z1
def fw:=E v5 z1
def gf:=E v4 z1
def gg:=L (k 128) v0
def gp:=G (m 2 (s (m 3 v1) (m 2 v0))) (a (m 3 (s v2 v3)) v4)
def d8:=L v5 z0
def fC:=L v4 z1
def gB:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def h:=L z0 v2
def gC:=L (s v1 v4) (m 2 (k 42))
def gD:=L v0 (s (a (m 2 v1) v2) (m 4 v3))
def gE:=L (s (a (a (s (m 2 v1) v0) z1) v4) v5) (s (a (m 3 v4) v3) (m 2 v2))
def gF:=E v3 z1
def gG:=L v0 (a v1 v2)
def dQ:=L z0 v3
def gH:=L (s (m 2 v0) (m 2 v2)) v4
def gI:=L (a (a (s (m 8 v5) (m 4 v0)) v4) v3) (s (a (k 34) (m 31 v2)) z1)
def j:=L z0 v6
def fG:=L z0 v7
def gJ:=L (a v2 v7) z1
def gL:=L (a (s (m 4 v7) (m 3 v2)) v6) (s (m 2 v5) v0)
def gM:=E (m 4 (a (s v5 v1) v0)) (k 128)
def fH:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def fI:=L v4 (a v5 v1)
def fJ:=L (s (m 2 v4) (m 2 v1)) v7
def fK:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def fL:=L (a v1 v0) z1
def gN:=E (m 4 (a (s v3 v5) v4)) hx
def gO:=L hy (m 4 (a (s v3 v5) v4))
def gP:=L (a v0 z1) v1
def gQ:=E v1 (s (a (m 2 v2) v3) v0)
def W:=L z0 v4
def fM:=L (a v5 v6) z1
def gR:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def gS:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 128))
def eR:=L (k 128) v2
def l:=L z0 v1
def gT:=L (a v2 v0) z1
def gU:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 128))
def gV:=L (a v4 z1) v5
def gX:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def gY:=E v5 (s (a (m 2 v7) v1) v4)
def gZ:=L (k 128) v7
def h0:=L v0 (k 69)
def fN:=E v1 (s (a (m 2 v2) v3) v4)
def h1:=L (a (s (m 4 v6) (m 3 v5)) v7) (s (m 2 v0) v1)
def h2:=E (m 4 (a (s v0 v4) v1)) hy
def h3:=L (a v5 v6) (a (a (s (s (a (s (m 2 v7) v1) (m 3 v0)) (m 4 v8)) v6) v3) v0)
def c:=L z0 v8
def cF:=L v5 z1
def h5:=L (s v4 v5) (m 2 (k 57))
def h6:=E (m 4 (a (s v7 v4) v1)) hy
def h7:=L (a v0 v1) z1
def h8:=E v2 (s (a (m 2 v3) v4) v5)
def h9:=L (a (s (m 4 v1) (m 3 v0)) v6) (s (m 2 v7) v2)
def ha:=L v8 z1
def hb:=L (a v5 z1) v2
def hc:=L (s (a (a (s (m 2 v5) v2) z1) v8) v4) (s (a (m 3 v8) v1) (m 2 v0))
def hd:=L (k 128) v3
def he:=E (m 4 (a (s v7 v5) v2)) hy
def hg:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)) (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def hh:=E v1 (s (a (m 2 v7) v2) v5)
def hi:=L (a v4 v8) z1
def hj:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def hk:=L v6 (k 1013)
def hl:=E v7 (k 128)
def hm:=L (s v5 v3) (m 2 (k 42))
def hn:=L (m 7 (k 128)) (m 4 (a (s v0 v5) v1))
def w:=T (a (a (a (a (a ht (m 565477248 v9)) (m 7321790400 v10)) (m 1086136200 v11)) (m 44544581 v12)) (m 1134508752 v13)) z0
def fO:=E (a (s v3 v4) v7) z0
def bd:=L v6 v4
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b5:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def f:=L v1 v0
def g:=L z0 v9
def b0:=L z0 v10
def fP:=L z0 v11
def bM:=L z0 v12
def hp:=L z0 v13
def cn:=L (m 0 (k 128)) v13
def bC:=L v7 (a v4 v0)
def bz:=L (a (a v6 v0) v2) z1
def d:=L (m 2 v5) v10
def fR:=L (s (m 5 hz) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def x:=L (n (k 128)) v11
def bc:=L (m (-4) (k 128)) v12
def b8:=E hr (k 128)
def cg:=L v6 z1
def ep:=L z0 (a (a v3 v7) v0)
def er:=L (m 2 v2) (a v3 v0)
def es:=L v5 (a v3 v0)
def et:=L (m 3 hr) v12
def fS:=L hA v13
def fd:=L hr (n (k 128))
def fT:=L (a hK (m 1 hr)) v13
def fU:=L hr hA
def cy:=L (a (s hq (m 18 v10)) (m 10 v5)) v9
def fe:=L (s (m 2 v7) (m 2 v0)) v14
def bj:=L (a v0 v2) z1
def fV:=L (a (a hz v14) v6) v9
def b7:=L hD v13
def cz:=L (s (a (s hq (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bf:=L v14 (a (a (m 2 v4) v0) z1)
def bq:=L z0 v5
def eu:=L v3 (s v14 (m 2 v7))
def ev:=L (s hu (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def b4:=L v10 z0
def ew:=L z0 (a hs (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def dz:=L z0 (a hs (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def dA:=L (s hu (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dB:=L z0 (a hs (m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)))
def fg:=L z0 v14
def dC:=L z0 (a (m 6 hs) (m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def dD:=L z0 (a (m 12 hs) (m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def dE:=L v14 (m 2 v4)
def ez:=L (s hu (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def eA:=L (a v4 (m 2 v7)) (m 2 v14)
def eB:=L (s hu (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def eC:=L (s hu (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cA:=L (m 2 v5) (a v4 v0)
def dF:=L (s (a (a (s hq (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dG:=L (a v2 (m 3 v5)) v14
def ch:=L (m (-8) (k 128)) v12
def bk:=L hK v13
def bG:=E hr hx
def ci:=L (m (-12) (k 128)) v12
def bR:=L hy hr
def e:=T (a (a (a (a (a (a (a ht (m 38132419200 v6)) (m 565477248 v9)) (m 7321790400 v10)) (m (-13724770941) v11)) (m 1086136200 v12)) (m 44544581 v13)) (m 1134508752 v14)) z0
def o:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def fW:=L z0 hr
def i:=L (a v0 v2) v6
def bL:=L (s hB v0) v4
def bg:=L (a v2 v5) z1
def A:=L (n (k 128)) v12
def cj:=L (a (m (-12) (k 128)) (m 3 hr)) v13
def dH:=L (a hK (m 1 hr)) v14
def N:=L (k 128) v11
def cY:=L hr z0
def b9:=L hK v14
def fi:=L (s (a hB v4) v0) (a (m 2 v3) (m 2 v7))
def bS:=L (m (-12) (k 128)) v13
def dI:=L (s (m 3 hr) (m 15 (k 128))) v13
def fX:=L hr hH
def ba:=E v3 (s v4 v7)
def fj:=L (m 2 (a (k 31) z1)) (s v4 v6)
def fY:=L v3 (k 21)
def B:=L (s v11 (k 128)) v8
def cB:=L hx v12
def bw:=L (m 0 (k 128)) v14
def bT:=L (m 9 (k 128)) v13
def eG:=E v2 z1
def fk:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fl:=L (m 6 (k 128)) v14
def eH:=L (m 6 (k 128)) v12
def fm:=L (m 2 v2) v4
def fo:=L (m 2 (a (k 57) z1)) (s v4 v6)
def eI:=L (k 2) v10
def ck:=L (m (-4) (k 128)) v14
def cZ:=E hr hy
def fZ:=L v3 (k 83)
def fp:=L (a (k 89) z1) v4
def d0:=E hr (m 5 (k 128))
def g1:=L (a v15 hB) (a v3 (m 2 v7))
def b3:=L (a v2 (m 3 v5)) v15
def dJ:=L (a hB v15) (a v7 v4)
def d1:=L (a (a hz v15) v6) v9
def eJ:=L (a (k 128) v6) v4
def d2:=L v7 v4
def bU:=L (m (-4) (k 128)) v13
def fq:=L (m 5 (k 128)) hr
def bV:=L (m 7 (k 128)) hr
def br:=L hC v15
def fr:=L v15 (k 128)
def eK:=L (m (-5) (k 128)) v13
def cl:=L (s v15 (k 128)) v12
def cC:=L (m 4 v11) v12
def eL:=L hx v13
def fs:=L v15 hx
def eM:=L v15 hy
def g3:=L (s v4 v6) (m 2 (k 31))
def fv:=L (a (k 21) z1) v3
def bW:=L v2 z0
def g4:=L (a v4 z1) v7
def bD:=L z0 v15
def b1:=E v7 (s (a hB v15) v4)
def g5:=L (m (-9) (k 128)) v13
def g6:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def g7:=L (a z0 z1) v0
def g8:=L (a (k 69) z1) v3
def g9:=L v15 z1
def bE:=E v11 (k 128)
def ga:=L (k 2) v15
def fx:=L (k 3) v15
def dK:=L hA v14
def gb:=E hr hH
def gc:=L v4 (k 89)
def gd:=L (a (k 83) z1) v3
def fy:=E v15 z1
def dL:=L (a (s hv (m 18 v10)) (m 10 v5)) v9
def bn:=G (m 2 (s (m 3 v4) hB)) (a (m 3 (s v15 v0)) v6)
def eN:=L (s (a (a (s hv (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cq:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cr:=L hD v14
def cs:=E hr (m 6 (k 128))
def d3:=L (s hI (m 20 hE)) (m 2 v9)
def dM:=L (s hI (m 20 hJ)) (m 2 v9)
def dN:=L (k 2) hJ
def cD:=L (s (s (a hv (m 35 v6)) (k 25)) (m 21 v0)) v9
def cE:=L hE z0
def ct:=L (m (-8) (k 128)) v13
def gh:=L hJ hE
def gi:=L (s v4 v6) (m 2 (k 42))
def gj:=L (a (k 1013) z1) v9
def gk:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def fz:=L (m 2 (a (k 42) z1)) (s v4 v6)
def d4:=L (m 8 (k 128)) hr
def gl:=E v8 v11
def gm:=E v11 hx
def gn:=L hB (m 3 v8)
def go:=E v11 hy
def gq:=L hH v8
def gr:=L hH v11
def d5:=L hF v16
def gs:=L v16 (k 128)
def d6:=L (s v16 (k 128)) v12
def gu:=L v16 hx
def fA:=L v16 hy
def eO:=L hC v16
def d7:=L (a hA (m 2 v15)) v14
def gv:=L (a hD (m 3 v16)) v13
def bF:=L hx v11
def gw:=L (a hA (m 2 v16)) v14
def fB:=L v15 (s (m 4 v11) (k 128))
def dO:=L (a hD (m 3 v17)) v13
def gx:=L hC v17
def d9:=L z0 v16
def gy:=L hG v15
def bX:=L (a v2 (m 3 v5)) v16
def bY:=L hG v17
def cm:=L (s v17 (k 128)) v12
def fD:=L (a hD (m 3 v15)) v13
def dP:=L (a hA (m 2 v17)) v14
def da:=L (a hD (m 3 v18)) v13
def gz:=L hF v18
def gA:=L hF v17
def fE:=L (a hA (m 2 v18)) v14
def eP:=L hG v18
def eQ:=L hC v18
def q:Int:=1086136200
def r:Int:=1134508752
def t:Int:=44544581
def y:Int:=3258408600
def z:Int:=2764380800
def D:Int:=133633743
def I:Int:=3403526256
def J:Int:=27449541882
def U:Int:=1696431744
def V:Int:=66497263616
def b2:Int:=82348625646
def b6:Int:=21965371200
def bb:Int:=7321790400
def be:Int:=13194248192
def bh:Int:=565477248
def bi:Int:=8883835904
def bl:=-4857805793
def bm:Int:=2827386240
def bo:Int:=21511497600
def bp:Int:=282738624
def bs:Int:=3793950080
def bt:Int:=4901105792
def bu:Int:=9372273024
def bv:Int:=8293142400
def bx:Int:=1562045504
def bA:Int:=30736494208
def bB:Int:=3124091008
def bH:Int:=137247709410
def bI:Int:=222722905
def bJ:Int:=5430681000
def bK:Int:=5672543760
def bN:Int:=13724770941
def bO:Int:=2023461748
def bP:Int:=44156168192
def bQ:Int:=91820214409
def bZ:Int:=30334264192
def ca:Int:=33248631808
def cb:Int:=35852496000
def cc:Int:=36608952000
def cd:Int:=400901229
def ce:Int:=64370672527
def cf:Int:=8482158720
def co:Int:=18849020672
def cp:Int:=4686136512
def cu:Int:=15620455040
def cv:Int:=6458126848
def cw:Int:=68080295424
def cG:=-66497263616
def cH:Int:=11925986331
def cI:Int:=129152815488
def cJ:Int:=14755557888
def cK:Int:=177707347200
def cL:Int:=19791703680
def cM:Int:=21676406912
def cN:Int:=23824683792
def cO:Int:=26651507712
def cP:Int:=36338697984
def cQ:Int:=40155199625
def cR:Int:=41174312823
def cS:Int:=576440379522
def cT:Int:=65075945344
def cU:Int:=6807052512
def cV:Int:=68521295488
def cW:Int:=84790295296
def cX:Int:=935436201
def db:Int:=10210578768
def dc:Int:=109826856000
def dd:Int:=110653431808
def de:Int:=132468504576
def df:Int:=1427659264
def dg:Int:=143111835972
def dh:Int:=15505762816
def di:Int:=17017631280
def dj:Int:=183871335808
def dk:Int:=19979975168
def dl:Int:=230732700928
def dm:Int:=24879427200
def dn:Int:=26491814656
def dp:Int:=411743128230
def dq:Int:=4241079360
def dr:Int:=4857805793
def ds:Int:=52459840384
def dt:Int:=668168715
def du:Int:=81065673344
def dv:Int:=848215872
def dw:Int:=91002792576
def dx:Int:=9775225800
def dR:Int:=1044716608
def dS:Int:=104964208
def dT:Int:=120674432
def dU:Int:=12586917696
def dV:Int:=1344856576
def dW:Int:=14058409536
def dX:Int:=1428400032
def dY:Int:=145505362880
def dZ:Int:=146748241920
def e0:Int:=17767671808
def e1:Int:=184354818624
def e2:Int:=188492416
def e3:Int:=1884924160
def e4:Int:=192146793174
def e5:Int:=19350665600
def e6:Int:=20733944832
def e7:Int:=2111419383
def e8:Int:=217188928
def e9:Int:=23055576099
def ea:Int:=2529940704
def eb:Int:=2544647616
def ec:Int:=271427090688
def ed:Int:=311812067
def ee:Int:=3161374049
def ef:Int:=32499295808
def eg:Int:=49872947712
def eh:Int:=5082980215
def ei:Int:=7602953400
def ej:Int:=77265645431
def ek:Int:=7941561264
def el:Int:=79954523136
def em:Int:=8666646976
def en:Int:=9406194208
def eo:Int:=942462080
def eS:Int:=104853848809
def eT:Int:=108645045888
def eU:Int:=124373702656
def eV:Int:=125436818412
def eW:Int:=143194745344
def eX:Int:=149013530948
def eY:Int:=150580483200
def eZ:Int:=153757598400
def f0:Int:=183488815212
def f1:Int:=193112017581
def f2:Int:=196422387972
def f3:Int:=231796936293
def f4:Int:=281086397375
def f5:Int:=282003058392
def f6:Int:=310068477824
def f7:Int:=351776165760
def f8:Int:=376829326720
def f9:Int:=417882603136
def fa:Int:=854665568913
def fb:Int:=904790249216
@[reducible] def c0:List FQ.C:=[p [fQ,fc] [1,1],p [ft,fF] [1,1],p [gK,fF] [1,1],p [ft,b] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gW,h4] [1,1],p [hf,ho] [1,1],p [cx,dy] [1,-1],p [cx,ff] [1,1],p [ey,cx] [-1,1],p [ey,dy] [1,-1],p [ey,ff] [1,1],p [cx,fh] [1,1],p [eD,fh] [1,1],p [cx,eE] [1,1],p [eD,eE] [1,1],p [dy,eE] [1,1],p [cx,eF] [1,1],p [eD,eF] [1,1],p [dy,eF] [1,1]]
@[reducible] def c2:List FQ.C:=[p [b,g0,g2,fu,fw,gf] [1,1,1,2,-3,1],p [gg,gp,d8,fC,gB,h,gC] [8,2,3,19,3,6,12],p [gD,gE,h,fC,gF,fw] [1,1,1,2,-3,1]]
@[reducible] def c3:List FQ.C:=[p [gG,dQ,gH,gI,j,fG,gJ,gL,gM] [4,1,1,1,2,51,43,2,-1],p [fH,fI,j,fJ,fK,h,b,fL,gN] [2,4,1,1,1,2,51,43,-1],p [fH,fI,j,fJ,fK,h,b,fL,gO] [2,4,1,1,1,2,51,43,1],p [gP,gQ,W,fM,j,gR,dQ,gS,eR] [5,-1,2,6,14,2,1,1,2],p [b,l,gT,gU,j,gV,gX,gY,gZ] [14,1,6,1,2,5,2,-1,2],p [h0,fN,fM,j,dQ,h1,fG,eR,h2] [20,-4,24,56,4,8,8,8,-1]]
@[reducible] def c4:List FQ.C:=[p [fc,fN,h3,c,dQ,j,cF,eR,h5,h6] [8,-6,2,8,4,4,8,12,10,1],p [h7,h8,h9,ha,hb,j,hc,hd,l,he] [2,-2,2,4,2,2,2,4,8,1],p [hg,hh,hi,hj,hk,c,hl,fu,hm,hn] [1,25,42,15,2,42,50,20,5,10]]
@[reducible] def c5:List FQ.C:=[p [w,fO,bd,M,b5,c,f,b,g,b0,h,fP,bM,hp] [1,-8121678212,bi,be,bi,J,z,24151131008,bh,bb,6023748992,q,t,r],p [w,fO,bd,M,b5,c,f,b,g,b0,h,fP,bM,cn] [1,-8121678212,bi,be,bi,J,z,24151131008,bh,bb,6023748992,q,t,r],p [w,bC,bz,b5,c,f,M,h,cF,d,fR,x,bc,cn,b8] [1,16374738432,16374738432,cv,J,z,8129054720,7416682368,1517382272,2797972416,e2,q,t,r,-3915343713],p [w,cg,bz,ep,c,f,b,er,g,es,d,x,et,fS,fd] [1,12969815168,17992104832,e0,J,z,24375564032,10070157184,bh,bB,bb,q,t,r,5576426704],p [w,bz,ep,c,f,b,er,g,es,d,cg,x,et,cn,fd] [1,17992104832,e0,J,z,24375564032,10070157184,bh,bB,bb,12969815168,q,t,r,5576426704],p [w,cg,bz,ep,c,f,b,er,g,es,d,x,et,fT,fU] [1,12969815168,17992104832,e0,J,z,24375564032,10070157184,bh,bB,bb,q,t,r,4441917952]]
@[reducible] def c6:List FQ.C:=[p [w,cy,bC,h,fe,W,c,f,M,bj,fV,b5,x,bc,b7,b8] [3,1220298400,39600879072,79457256480,6577625344,19597749024,b2,bv,65758118944,21238244768,476133344,20550015712,y,D,I,-19246509347],p [w,cy,bC,bz,fe,W,c,f,M,h,cz,x,bc,b7,b5,b8] [9,3660895200,194896838464,75141934560,25446476160,47366046816,247045876938,dm,121180155584,97610567200,476133344,dx,cd,db,61650047136,-59644061417],p [w,cz,bf,bz,b5,bq,c,f,eu,b0,bd,x,bc,b7,b,b8] [1,e2,cM,17906558592,10112930304,2458188800,J,z,24503793152,bb,1999969024,q,t,r,16045736192,-10041292001],p [w,ev,M,h,W,c,f,bC,b,b4,d,x,bc,b7,bf,b8] [1,bp,29548226880,15309262080,cv,J,z,610338752,bs,bx,bi,q,t,r,bm,bl],p [w,bf,b4,W,j,c,f,b,ew,M,h,d,x,bc,b7,b8] [1,bm,bx,cv,13333576832,J,z,bs,bp,30158565632,16529939584,bi,q,t,r,bl],p [w,bf,dz,W,M,b,c,f,b4,bd,b5,d,x,bc,b7,b8] [1,bm,bp,cf,co,bs,J,z,dV,3413551680,e8,em,q,t,r,bl],p [w,dA,dB,fg,b,c,f,b5,M,h,d,x,bc,b7,W,b8] [125,14895622336,20446705664,166532499840,605623706880,3431192735250,345547600000,195255688000,2578170917120,780300810240,915223800000,135767025000,5568072625,141813594000,1283704175040,-607225724125],p [w,dC,M,b4,bd,b,c,f,bf,b5,d,x,bc,b7,W,b8] [1,47123104,co,dV,2471089600,bs,J,z,e3,e8,em,q,t,r,9424620800,bl],p [w,dD,M,b,bf,j,c,f,h,b5,d,x,bc,b7,W,b8] [1,23561552,e6,bs,eo,758691136,J,z,6459561472,bx,bb,q,t,r,10550853824,bl],p [w,dE,M,b4,h,b,c,f,W,ew,d,x,bc,b7,j,b8] [1,bm,30158565632,bx,16529939584,6621336320,J,z,cv,bp,bi,q,t,r,13333576832,bl],p [w,dE,dz,b,h,W,c,f,b0,b5,d,x,bc,b7,M,b8] [1,bm,bp,6621336320,6827103360,cf,J,z,2068695104,3630740608,5253095296,q,t,r,co,bl],p [w,dA,dB,b,W,c,f,b5,fg,h,d,x,bc,b7,M,b8] [125,14895622336,20446705664,605623706880,1283704175040,3431192735250,345547600000,195255688000,166532499840,780300810240,915223800000,135767025000,5568072625,141813594000,2578170917120,-607225724125],p [w,dC,b,b0,h,c,f,dE,j,b5,W,x,bc,b7,M,b8] [1,47123104,5678874240,bb,17333293952,J,z,e3,6195557376,bi,3229063424,q,t,r,co,bl],p [w,dD,dE,b,h,W,c,f,bd,b4,d,x,bc,b7,M,b8] [1,23561552,eo,4736412160,3335470464,11309544960,J,z,803354368,bx,bi,q,t,r,e6,bl],p [w,ez,b4,b,bd,eA,c,f,M,h,d,x,bc,b7,b8] [1,bp,bx,bs,7871819968,dq,J,z,cM,5220394624,bi,q,t,r,bl],p [w,bf,b,W,b4,c,f,ew,M,h,d,x,bc,b7,j,b8] [1,bm,bs,cv,bx,J,z,bp,30158565632,16529939584,bi,q,t,r,13333576832,bl],p [w,bf,dz,M,b,j,c,f,W,b5,b0,h,x,bc,b7,b8] [1,bm,bp,co,bs,5253095296,J,z,3229063424,bi,bb,17333293952,q,t,r,bl],p [w,eB,dB,h,bC,W,c,f,M,b,b4,d,x,bc,b7,b8] [11,dv,2261908992,27032570880,6713726272,133241892608,301944960702,30408188800,223244591040,50215609600,17182500544,97722194944,11947498200,489990391,12479596272,-53435863723],p [w,dC,bd,b,W,c,f,M,bf,b4,d,x,bc,b7,b5,b8] [1,47123104,2471089600,bs,9424620800,J,z,co,e3,dV,em,q,t,r,e8,bl],p [w,dD,bd,b,W,c,f,M,bf,b4,d,x,bc,b7,h,b8] [1,23561552,803354368,bs,11309544960,J,z,e6,eo,bx,bi,q,t,r,3335470464,bl],p [w,bf,dz,W,j,c,f,b5,M,b,b0,h,x,bc,b7,b8] [1,bm,bp,3229063424,5253095296,J,z,bi,co,bs,bb,17333293952,q,t,r,bl],p [w,eC,dB,h,bC,W,c,f,M,b,b4,d,x,bc,b7,b8] [5,424107936,989585184,15757506240,5172233440,60564496640,bH,13821904000,103209801120,18969750400,7810227520,44419179520,bJ,bI,bK,-24289028965],p [w,dC,b,b5,bd,W,c,f,M,bf,b4,d,x,bc,b7,b8] [1,47123104,bs,e8,2471089600,9424620800,J,z,co,e3,dV,em,q,t,r,bl],p [w,dD,b,bd,W,c,f,M,bf,b4,d,x,bc,b7,h,b8] [1,23561552,bs,803354368,11309544960,J,z,e6,eo,bx,bi,q,t,r,3335470464,bl],p [w,cy,bC,W,cA,b5,c,f,M,dF,h,dG,x,ch,bk,bG] [7,ea,dY,ef,dT,dU,e4,e5,e1,dX,dZ,cL,ei,ed,ek,-53796344231],p [w,cy,bC,cA,dG,c,f,dF,M,b5,W,x,ch,bk,h,bG] [7,ea,dY,dT,cL,e4,e5,dX,e1,dU,ef,ei,ed,ek,dZ,-53796344231],p [w,cz,bf,bz,b5,bq,c,f,eu,b0,bd,x,ch,bk,b,bG] [1,e2,cM,17906558592,10112930304,2458188800,J,z,24503793152,bb,1999969024,q,t,r,16045736192,-10041292001],p [w,ev,M,h,W,c,f,bC,b,b4,d,x,ch,bk,bf,bG] [1,bp,29548226880,15309262080,cv,J,z,610338752,bs,bx,bi,q,t,r,bm,bl],p [w,dA,b5,bz,M,c,f,b,bq,b0,bd,x,ch,bk,bf,bG] [1,bp,en,dq,7539475712,J,z,13689801920,dR,bb,8361477600,q,t,r,cf,bl],p [w,ez,b4,b,bd,eA,c,f,M,h,d,x,ch,bk,bG] [1,bp,bx,bs,7871819968,dq,J,z,cM,5220394624,bi,q,t,r,bl],p [w,eB,cz,bz,b,c,f,b5,bq,b0,bd,x,ch,bk,bf,bG] [75,18377844864,1885034624,1312362152960,1724135818880,2058715641150,207328560000,773784643520,214993901440,549134280000,134682806080,81460215000,3340843575,85088156400,1441952069760,-354910261355],p [w,eC,M,bz,b,c,f,b5,bq,b0,bd,x,ch,bk,bf,bG] [1,bp,1884703232,15550624320,19344574400,J,z,en,dR,bb,2706705120,q,t,r,cL,bl]]
@[reducible] def c7:List FQ.C:=[p [w,cy,bC,W,cA,b5,c,f,M,dF,h,dG,x,ci,bk,bR] [7,ea,dY,ef,dT,dU,e4,e5,e1,dX,dZ,cL,ei,ed,ek,53796344231],p [w,cy,bC,b5,cA,h,c,f,dF,M,W,dG,x,ci,bk,bR] [7,ea,dY,dU,dT,dZ,e4,e5,dX,e1,ef,cL,ei,ed,ek,53796344231],p [w,cz,bf,bz,b5,bq,c,f,eu,b0,bd,x,ci,bk,b,bR] [1,e2,cM,17906558592,10112930304,2458188800,J,z,24503793152,bb,1999969024,q,t,r,16045736192,10041292001],p [w,ev,M,h,W,c,f,bC,b,b4,d,x,ci,bk,bf,bR] [1,bp,29548226880,15309262080,cv,J,z,610338752,bs,bx,bi,q,t,r,bm,dr],p [w,dA,b5,bz,M,c,f,b,bq,b0,bd,x,ci,bk,bf,bR] [1,bp,en,dq,7539475712,J,z,13689801920,dR,bb,8361477600,q,t,r,cf,dr],p [w,ez,b4,b,bd,eA,c,f,M,h,d,x,ci,bk,bR] [1,bp,bx,bs,7871819968,dq,J,z,cM,5220394624,bi,q,t,r,dr],p [w,eB,cz,bz,b,c,f,b5,bq,b0,bd,x,ci,bk,bf,bR] [75,18377844864,1885034624,1312362152960,1724135818880,2058715641150,207328560000,773784643520,214993901440,549134280000,134682806080,81460215000,3340843575,85088156400,1441952069760,354910261355],p [w,eC,M,bz,b,c,f,b5,bq,b0,bd,x,ci,bk,bf,bR] [1,bp,1884703232,15550624320,19344574400,J,z,en,dR,bb,2706705120,q,t,r,cL,dr],p [e,o,fW,i,b,bj,c,l,bL,g,bg,d,A,cj,dH,N] [3,be,3298562048,bo,V,bA,b2,bt,V,U,bu,b6,y,D,I,bQ],p [e,o,cY,i,b,bj,c,l,bL,g,bg,d,A,cj,b9,N] [3,be,dS,bo,V,bA,b2,bt,V,U,bu,b6,y,D,I,bQ],p [e,o,cY,i,bL,b,bj,c,l,g,bg,d,A,cj,b9,N] [3,be,dS,bo,V,V,bA,b2,bt,U,bu,b6,y,D,I,bQ],p [e,o,fi,i,b,bj,c,l,bL,g,bg,d,A,cj,dH,N] [3,be,6597124096,bo,V,bA,b2,bt,59900139520,U,bu,b6,y,D,I,bQ],p [e,o,cY,i,b,bj,c,l,fi,g,bg,d,A,cj,b9,N] [3,be,33353596016,bo,V,bA,b2,bt,V,U,bu,b6,y,D,I,bQ],p [e,o,b8,bj,b,c,l,i,bL,g,bg,d,A,bS,b9,N] [3,be,505865437,bA,V,b2,bt,bo,V,U,bu,b6,y,D,I,bQ],p [e,g,o,bL,i,b,c,l,N,bj,bg,d,bM,dI,b9,bG] [3,U,be,V,bo,V,b2,bt,bQ,bA,bu,b6,y,D,I,dS],p [e,g,o,bL,i,b,c,l,N,bj,bg,d,A,dI,b9,fX] [3,U,be,V,bo,V,b2,bt,bQ,bA,bu,b6,y,D,I,dS],p [e,ba,fj,o,c,l,fY,g,cF,d,B,i,cB,bw,h,bT] [1,-27451395524,50291637312,32523965504,bN,29759584704,84377648320,bh,bB,bb,bN,57462136512,q,r,149425579328,t],p [e,o,ba,bg,c,l,b,i,g,eG,d,B,cB,bw,fj,bT] [3,be,bO,bu,cR,bt,168755296640,88008761216,U,-35760769408,b6,cR,y,I,V,D],p [e,ba,fk,j,b,c,f,i,g,cA,d,B,fl,eH,fm,bT] [3,bO,6597124096,17542246016,71736508096,cR,bv,3969251584,U,cp,b6,cR,I,y,55214003008,D],p [e,j,fo,l,d8,c,eI,b,g,B,o,A,bk,ck,i,cZ] [3,26388496384,V,bt,53303015424,cR,b6,142366800256,U,cR,be,y,D,I,61620264832,505865437],p [e,i,g,h,fZ,c,l,B,fp,o,d8,d,A,cn,bw,d0] [1,7170499200,bh,32078425600,34086011008,bN,12995705600,bN,33527758208,15760086400,bB,bb,q,t,r,-2671879105]]
@[reducible] def c8:List FQ.C:=[p [e,g1,o,bL,b,b3,c,l,i,bj,g,b0,d,A,cj,dH,N] [5,be,26388496384,88838359040,104458814080,be,bH,12566592384,cb,36061366272,bm,11981144768,24627807232,bJ,bI,bK,135441359759],p [e,cY,dJ,j,o,h,c,l,b,b3,g,b0,bq,A,cj,dH,N] [5,5585273856,V,cb,bP,ds,bH,bZ,cw,V,bm,cc,dd,bJ,bI,bK,ce],p [e,o,cY,h,j,b,c,l,b3,dJ,g,b0,bq,A,cj,b9,N] [5,bP,11257817616,ds,cb,cw,bH,bZ,V,V,bm,cc,dd,bJ,bI,bK,ce],p [e,o,b8,h,j,b,c,l,b3,dJ,g,b0,bq,A,bS,b9,N] [5,bP,cH,ds,cb,cw,bH,bZ,V,V,bm,cc,dd,bJ,bI,bK,ce],p [e,g,o,dJ,b3,h,b,c,l,j,N,b0,bq,bM,dI,b9,bG] [5,bm,bP,V,V,ds,cw,bH,bZ,cb,ce,cc,dd,bJ,bI,bK,11257817616],p [e,d1,cg,b3,i,b,c,f,eJ,B,d2,d,A,dI,b9,bg,bR] [1,bh,12897543424,bh,36139282688,55954867200,bN,z,dh,bN,dk,bb,q,t,r,df,3295007792],p [e,d2,d1,i,b3,b,c,f,bL,N,bj,bg,d,A,bU,b9,fq] [1,dk,bh,7735976448,bh,40449104384,J,z,dh,17286754691,28403306240,df,bb,q,t,r,ee],p [e,d1,d2,b3,i,eJ,c,f,cg,B,b,bg,d,A,bU,b9,fq] [1,bh,dk,bh,36139282688,dh,bN,z,12897543424,bN,55954867200,df,bb,q,t,r,ee],p [e,d2,d1,i,b3,b,c,f,bL,N,bj,bg,d,A,bS,b9,bV] [1,dk,bh,7735976448,bh,40449104384,J,z,dh,17286754691,28403306240,df,bb,q,t,r,ee],p [e,bV,d1,i,bg,cg,eJ,c,f,b3,B,d2,b,d,A,bS,b9] [1,ee,bh,36139282688,df,12897543424,dh,bN,z,bh,bN,dk,55954867200,bb,q,t,r],p [e,o,ba,bj,b,br,c,l,i,g,bg,d,fr,eK,ck,cl,N] [3,be,bO,bA,V,ca,b2,bt,bo,U,bu,b6,29990223208,D,I,y,bQ],p [e,o,cC,bj,b,ba,c,l,g,bg,d,i,eK,ck,fr,br,N] [3,be,y,bA,V,bO,b2,bt,U,bu,b6,bo,D,I,ca,ca,eS],p [e,o,ba,bj,b,c,l,i,g,bg,d,eL,fs,N,bw,br,cB] [3,be,bO,bA,V,b2,bt,bo,U,bu,b6,D,ca,bQ,I,ca,y],p [e,o,bj,b,ba,c,l,i,g,bg,d,eL,fs,N,bw,cC,br] [3,be,bA,V,bO,b2,bt,bo,U,bu,b6,D,ca,eS,I,y,ca],p [e,o,ba,cg,cl,eM,c,l,g3,g,d,N,br,bw,bj,cF,bT] [3,be,bO,54358039040,y,67924991528,b2,bt,75869536640,U,b6,243559287689,71183400128,I,61620264832,bu,D],p [e,fv,ba,j,bW,eM,c,f,b,g,b4,d,N,br,bw,cl,bT] [1,be,5072569980,7170499200,38132419200,7797699704,J,z,19577707392,bh,bx,bi,21810572675,bi,r,q,t],p [e,o,bj,b,eM,c,l,i,g,bg,d,N,ba,bw,cC,br,bT] [3,be,bA,V,ca,b2,bt,bo,U,bu,b6,eS,bO,I,y,ca,D],p [e,g4,h,d,b3,i,o,c,l,bD,N,b1,g,bM,g5,b9,bG] [3,51966395712,99359367808,b6,bB,bo,47280259200,b2,38987116800,47167546304,59408961801,-50291637312,U,y,D,I,17548870941],p [e,i,b1,g6,bD,g7,c,g8,bj,N,g,b3,d,A,bk,ck,cZ] [3,25658068800,-28724793312,4146571200,21454131104,198429876992,b2,55867824288,69028812992,16275273801,U,bB,b6,y,D,I,9948983013],p [e,fo,b1,b,g9,bE,f,cZ,g,i,j,d,A,bk,ck,d8,B] [1,bP,be,75477798400,be,12663725443,z,-2030419553,bh,38132419200,be,bb,q,t,r,bB,J],p [e,cZ,ga,o,i,c,l,b1,N,g,b,d,A,bk,ck,j,d8] [5,cH,V,bP,14037423232,bH,bZ,cG,ce,bm,82117718656,cc,bJ,bI,bK,21815072768,cu],p [e,N,o,b1,fx,bg,c,l,cZ,j,b,eI,h,A,bk,ck,g] [5,ce,bP,cG,V,88838359040,bH,bZ,cH,cb,cw,cc,74800935808,bJ,bI,bK,bm],p [e,l,b1,o,j,b,c,h,g,N,b3,b0,bq,bM,b7,dK,gb] [5,bZ,cG,bP,cb,cw,bH,ds,bm,ce,V,cc,dd,bJ,bI,bK,cH],p [e,h,o,gc,bD,b1,c,l,g,N,i,b3,d,A,cn,bw,d0] [3,99359367808,47280259200,103932791424,99133942016,-102258033024,b2,38987116800,U,163341753225,bo,bB,b6,y,D,I,17548870941],p [e,j,b1,b,fp,gd,c,f,bW,B,g,b3,d,A,cn,bw,d0] [3,bo,-3124091008,112036137600,47054833408,42706835584,47422494839,bv,111273166592,34926130807,U,bB,b6,y,D,I,4585450237],p [e,b,b1,o,fx,l,c,bW,N,g,eI,cF,A,cn,bw,j,d0] [5,cw,cG,bP,V,bZ,bH,14037423232,ce,bm,cc,88838359040,bJ,bI,bK,cb,cH],p [e,i,b1,b,o,fy,g,c,eG,l,N,bg,d,A,cn,bw,d0] [5,cb,cG,103932791424,bP,cG,bm,bH,-37435527808,bZ,ce,cu,cc,bJ,bI,bK,cH],p [e,dL,B,b1,i,b,bE,f,bn,eN,cq,j,b3,bM,bU,cr,cs] [21,7589822112,cS,fb,f8,f7,f4,58051996800,f6,4285200096,cW,eW,cW,22808860200,cX,cN,-161389032693],p [e,d3,j,b,h,bn,b1,c,f,B,cB,b3,d,bU,cr,cq,cs] [3,dv,34199096192,8257759232,9088897280,12687598592,43420863488,eh,bv,ej,y,bB,b6,D,I,30090515968,-14573417379],p [e,eH,j,b,h,bn,b1,c,f,B,b3,d,d3,bU,cr,cq,cs] [3,y,34199096192,8257759232,9088897280,12687598592,43420863488,eh,bv,ej,bB,b6,dv,D,I,30090515968,-14573417379],p [e,dM,B,bD,bn,c,f,b,cB,bW,b4,d,dN,bU,cr,b1,cs] [9,eb,f3,29061570816,eT,15248940645,dm,52679735936,dx,f9,dW,el,23797878016,cd,db,ec,-43720252137],p [e,eH,B,bD,bn,c,f,b,dN,bW,b4,d,dM,bU,cr,b1,cs] [9,dx,f3,29061570816,eT,15248940645,dm,52679735936,23797878016,f9,dW,el,eb,cd,db,ec,-43720252137]]
@[reducible] def c9:List FQ.C:=[p [e,cD,h,B,b1,bn,cE,bE,f,j,b4,d,bM,bU,cr,i,cs] [3,U,cJ,b2,cK,cV,cP,cQ,bv,cT,cp,cO,y,D,I,cI,-23055576099],p [e,cD,j,h,cE,b1,bE,f,B,bn,b4,d,bM,bU,cr,i,cs] [3,U,cT,cJ,cP,cK,cQ,bv,b2,cV,cp,cO,y,D,I,cI,-23055576099],p [e,dL,B,b1,i,b,bE,f,bn,eN,cq,j,b3,A,ct,b9,bV] [21,7589822112,cS,fb,f8,f7,f4,58051996800,f6,4285200096,cW,eW,cW,22808860200,cX,cN,161389032693],p [e,b3,gh,gi,bD,b1,c,f,N,bj,bV,b0,h,A,ct,b9,gj] [3,e0,153980002176,329471501952,250609587968,-114397257600,b2,bv,187620202377,195923866752,6091258659,b6,253274283136,y,D,I,U],p [e,d3,gk,bW,B,j,bE,f,b,b1,b4,d,A,ct,b9,fz,bV] [1,bp,10838203456,38132419200,J,19283398528,13606408451,z,25470356992,13665589696,bx,bi,q,t,r,22951102784,dr],p [e,d3,i,cq,B,eG,c,f,b,b1,bg,d,A,ct,b9,fy,bV] [3,dv,bo,55465713152,ej,-138349365632,eh,bv,42456855424,18045666304,bu,b6,y,D,I,9563507584,14573417379],p [e,dM,b1,fz,B,bE,f,b,dN,bW,b4,d,A,ct,b9,bn,bV] [9,eb,ec,58123141632,247045876938,23499820443,dm,114031940992,39943195136,434027920256,dW,el,dx,cd,db,98957855616,43720252137],p [e,cD,h,j,b1,bn,bE,f,cE,B,b4,d,A,ct,b9,i,bV] [3,U,cJ,cT,cK,cV,cQ,bv,cP,b2,cp,cO,y,D,I,cI,e9],p [e,cD,h,B,cE,j,bE,f,b1,bn,b4,d,A,ct,b9,i,bV] [3,U,cJ,b2,cP,cT,cQ,bv,cK,cV,cp,cO,y,D,I,cI,e9],p [e,dL,B,j,i,b1,bE,f,b,eN,cq,bn,b3,A,bS,b9,d4] [21,7589822112,cS,eW,f8,fb,f4,58051996800,f7,4285200096,cW,f6,cW,22808860200,cX,cN,161389032693],p [e,d3,b1,cq,h,bn,j,c,f,B,b,b3,d,A,bS,b9,d4] [3,dv,43420863488,30090515968,9088897280,12687598592,34199096192,eh,bv,ej,8257759232,bB,b6,y,D,I,14573417379],p [e,dM,b,B,bD,c,f,bn,dN,bW,b4,d,A,bS,b9,b1,d4] [9,eb,52679735936,f3,29061570816,15248940645,dm,eT,23797878016,f9,dW,el,dx,cd,db,ec,43720252137],p [e,cD,bn,j,b1,cE,bE,f,h,B,b4,d,A,bS,b9,i,d4] [3,U,cV,cT,cK,cP,cQ,bv,cJ,b2,cp,cO,y,D,I,cI,e9],p [e,cD,h,B,cE,j,bE,f,b1,bn,b4,d,A,bS,b9,i,d4] [3,U,cJ,b2,cP,cT,cQ,bv,cK,cV,cp,cO,y,D,I,cI,e9],p [e,b3,b1,j,gl,b,bn,l,i,o,g,b0,bq,A,b7,dK,gm] [1,10914255457,1011730874,171020658,-27449541882,26976063670,3975328777,1296458306,10974807319,4060839106,bh,bb,14975094563,q,t,r,-27602624301],p [e,b3,gn,j,b,bn,b1,l,i,o,g,b0,bq,A,b7,dK,go] [1,10914255457,9149847294,171020658,26976063670,3975328777,1011730874,1296458306,10974807319,4060839106,bh,bb,14975094563,q,t,r,-18452777007],p [e,b3,b1,j,b,gq,bn,l,i,o,g,b0,bq,A,b7,dK,gr] [1,10914255457,1011730874,171020658,26976063670,J,3975328777,1296458306,10974807319,4060839106,bh,bb,14975094563,q,t,r,153082419]]
@[reducible] def c10:List FQ.C:=[p [e,ba,j,o,bD,d5,c,l,i,b,g,b3,d,gs,eK,ck,d6,N] [15,dg,du,de,dj,eg,dp,dw,dn,dl,cf,cu,dc,33580904712,dt,di,16292043000,f1],p [e,ba,j,o,bD,c,l,i,b,g,b3,d,eL,gu,N,bw,d5,cB] [15,dg,du,de,dj,dp,dw,dn,dl,cf,cu,dc,dt,eg,f1,di,eg,16292043000],p [e,ba,j,o,bD,fA,c,l,i,b,g,b3,d,N,d5,bw,d6,bT] [15,dg,du,de,dj,33580904712,dp,dw,dn,dl,cf,cu,dc,f1,eg,di,16292043000,dt],p [e,dL,ba,bW,d6,i,fA,c,f,b3,b,g,N,eO,bw,fv,cF,bT] [3,1220298400,39623677940,80682776000,y,27612989600,11190115112,b2,bv,6101492000,110752079776,476133344,16619782025,14448523712,I,112800648576,22795555424,D],p [e,ba,bd,o,bD,d5,c,l,i,b,g,b3,d,W,B,fl,d6,bT] [3,10712551348,19606497024,17538792992,9909543392,y,67241581623,9245650592,41117994624,108830895648,U,bB,b6,25168042592,15107044023,I,y,D],p [e,o,cC,b,h,ba,j,B,g,cA,d,fk,d7,fm,gv,eO,br,bF] [3,bv,y,61644491430,8664645452,bO,bo,b2,U,cp,b6,2450552896,I,44944666726,D,cd,cU,83039762187]]
@[reducible] def c11:List FQ.C:=[p [e,o,ba,bj,b,br,i,l,B,g,bg,d,gw,fB,dO,cl,gx,eO,bF] [3,be,bO,bA,V,26040678067,bo,bt,b2,U,bu,b6,I,22782269467,D,y,cd,cU,83039762187],p [e,cC,j,cl,d9,gy,b,l,i,B,g,bX,d,o,dO,d7,bY,ba,bF] [15,2458863993,du,13833179007,dj,47868441567,dl,dw,dn,dp,cf,cu,dc,de,dt,di,2004506145,dg,614690601783],p [e,B,cC,br,j,bY,o,l,b,cm,b0,d9,h,g,fD,dP,bX,ba,bF] [30,823486256460,e7,4009012290,215114976000,98543191737,263333404236,180401980236,405274562712,30472666617,219653712000,216496048868,87037759024,16964317440,1336337430,34035262560,177676718080,283016462112,1224570388818],p [e,B,W,br,bd,bY,o,l,b,cm,b0,d,i,g,dO,d7,bX,ba,bF] [3,b2,22532550904,cU,5955208828,3659309829,18073327964,9780185564,79961897512,y,17269722462,4695648738,27466706428,U,D,I,14637239316,11781621292,97677001503]]
@[reducible] def c12:List FQ.C:=[p [e,ba,j,o,bD,d5,b,l,i,B,g,b3,d,dP,da,bM,d6,gz,gA,bF] [15,dg,du,de,dj,13833179007,dl,dw,dn,dp,cf,cu,dc,di,dt,2458863993,13833179007,2004506145,34035262560,604855145811],p [e,B,ba,br,j,bY,o,l,b,h,b0,d9,fD,g,cm,cl,fE,bX,eP,bF] [21,cS,f2,4917727986,eY,20697440817,f0,eV,f5,57548160304,eZ,eX,cX,11875022208,20697440817,e7,cN,eU,47649367584,fa],p [e,B,ba,br,bd,bY,o,l,b,d,b0,i,d7,g,cm,W,da,bX,eP,bF] [3,b2,11781621292,cU,5955208828,y,18073327964,9780185564,79961897512,4695648738,17269722462,27466706428,I,U,y,22532550904,D,14637239316,cd,97677001503],p [e,B,ba,br,bd,bY,o,l,b,d,b0,i,d7,g,W,da,eQ,bX,cm,bF] [3,b2,10712551348,cU,9696953632,y,17538792992,9245650592,84505444774,7101056112,14864315088,31208451232,I,U,20661678502,D,cd,13033634400,y,96073396587],p [e,B,ba,br,j,bY,o,l,b,h,b0,d9,g,cm,da,dP,eP,bX,cl,bF] [21,cS,f2,4917727986,eY,65540499798,f0,eV,f5,57548160304,eZ,eX,11875022208,17891132214,cX,cN,2806308603,eU,4917727986,fa],p [e,B,ba,br,j,bY,o,l,b,h,b0,d9,da,g,cm,cl,dP,bX,eQ,bF] [21,cS,f2,e7,eY,68346808401,f0,eV,f5,57548160304,eZ,eX,cX,11875022208,20697440817,e7,cN,eU,2806308603,fa],p [e,B,ba,br,cg,bY,o,l,b,d,b0,i,fE,g,cm,fB,dO,bX,eQ,bF] [3,b2,11781621292,14243879866,5955208828,3659309829,18073327964,9780185564,51474137780,4695648738,17269722462,27466706428,I,U,y,14243879866,D,14637239316,cU,97677001503]]
end _F417_0
private theorem _k0:W.ok 1 _F417_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 3 _F417_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 6 _F417_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 8 _F417_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 9 _F417_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 14 _F417_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 15 _F417_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 15 _F417_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 16 _F417_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 16 _F417_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 17 _F417_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 18 _F417_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 19 _F417_0.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem geFarG128Jet73psizx149a0n0L {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Jet73psizx149a0n0L:JRules72 .z .psi 128 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w0:=h.pay.pos;have w1:=h.q.he.1;have w4:=h.q.hv.1;have w5:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m3:=h.limit;have m5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q8,y1,o2⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3,y4⟩
   ·exact W.g14 _k5 0 q3 re erz ezr w6 m5 w8 w0 t7 w4 q8 o2 j3
   ·exact W.g14 _k5 1 q3 re erz ezr w6 m5 w8 w0 t7 w4 q8 o2 y4
  ·have mixZ:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6⟩|⟨q1,q6,j2⟩
   ·rcases h.noGPay with q0|⟨q0,q4⟩|q0
    ·exact False.elim (W.f8 _k3 0 hz.hw w1 az q0 h.b0 w4 w5 h.so q3)
    ·exact W.g15 _k6 0 q4 hz.hw w4 az w9 w6 m5 erz w5 h.pay.floor ezr w7 q8 q6 q3
    ·rcases h.zeros60 with ⟨q2,q7⟩|⟨q2,q7⟩|⟨q2,q7,j4,j8⟩|⟨q2,q7,j4,j8⟩|⟨q2,q7,j4,j8⟩|⟨q2,q7,j4,j8⟩|⟨q2,q7,j4,j8⟩
     ·exact W.g15 _k6 1 q7 hz.hw ez az w9 w6 m5 erz w4 q0 w7 q8 q6 ezr q3
     ·exact W.g15 _k6 2 q0 m3 ez ezr un w6 m5 q7 t7 re w7 q8 q6 w8 q3
     ·exact W.g15 _k6 3 j8 erz w4 w9 w6 m5 hz.hw w8 q2 ut w7 q8 q6 m3 q3
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (W.f1 _k0 0 q5 q2)
      ·exact False.elim (W.f3 _k1 0 q7 q5)
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j7⟩|j0|j0|j0
       ·exact False.elim (W.f1 _k0 0 j0 q2)
       ·exact False.elim (W.f3 _k1 0 q7 j0)
       ·exact W.g15 _k6 4 m3 q2 w9 w1 w6 m5 w8 j0 erz w4 ut w7 q8 q6 q3
       ·exact W.g15 _k6 5 m3 j7 w9 erz w8 w6 m5 q2 re ezr ut w7 q8 q6 q3
       ·exact W.g15 _k6 6 j8 j0 h.q.ha w8 w6 m5 ezr erz w4 ut w7 q8 q6 w9 q3
       ·exact W.g15 _k6 7 j0 erz q2 re w8 w6 m5 m3 ezr ut w7 q8 q6 w9 q3
       ·exact W.g15 _k6 8 j0 erz w8 m3 w1 w6 m5 w4 ezr ut w7 q8 q6 w9 q3
      ·rcases h.zero67 with j0|j0|j0|⟨j0,j7⟩|j0|j0|j0
       ·exact False.elim (W.f1 _k0 0 j0 q2)
       ·exact False.elim (W.f3 _k1 0 q7 j0)
       ·exact W.g15 _k6 9 q5 erz q2 w4 w8 w6 m5 w9 j0 ut w7 q8 q6 w1 q3
       ·exact W.g15 _k6 10 q5 j7 w8 w4 w9 w6 m5 t7 ezr ut w7 q8 q6 erz q3
       ·exact W.g15 _k6 11 j8 j0 w8 w9 w6 m5 ezr h.q.ha w4 ut w7 q8 q6 erz q3
       ·exact W.g15 _k6 12 j0 w8 t7 w4 w6 m5 q5 w1 ezr w9 w7 q8 q6 erz q3
       ·exact W.g15 _k6 13 j0 q5 w8 w4 w9 w6 m5 re q2 ut w7 q8 q6 erz q3
     ·exact W.g15 _k6 14 j8 q2 w8 re j4 w6 m5 erz w4 ut w7 q8 q6 q3
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exact False.elim (W.f1 _k0 0 q5 q2)
      ·exact False.elim (W.f3 _k1 1 q5 q7)
      ·exact W.g15 _k6 15 m3 w8 w9 q2 w6 m5 q5 erz w4 ut w7 q8 q6 w1 q3
      ·exact W.g15 _k6 16 m3 j5 erz w8 w1 w6 m5 w9 ezr t7 w4 w7 q8 q6 q3
      ·exact W.g15 _k6 17 j8 q5 w4 hz.hw w9 w6 m5 erz w8 q2 ut w7 q8 q6 q3
      ·exact W.g15 _k6 18 q5 re w8 w9 w6 m5 erz m3 q2 ut w7 q8 q6 ezr q3
      ·exact W.g15 _k6 19 q5 re w8 w9 w6 m5 erz m3 q2 ut w7 q8 q6 w4 q3
     ·rcases h.zero67 with q5|q5|q5|⟨q5,j5⟩|q5|q5|q5
      ·exact False.elim (W.f1 _k0 0 q5 q2)
      ·exact False.elim (W.f3 _k1 1 q5 q7)
      ·exact W.g15 _k6 15 m3 w8 w9 q2 w6 m5 q5 erz w4 ut w7 q8 q6 w1 q3
      ·exact W.g15 _k6 20 m3 j5 w9 w1 w6 m5 ezr erz w8 t7 w4 w7 q8 q6 q3
      ·exact W.g15 _k6 21 j8 q5 w4 hz.hw w9 w6 m5 erz w8 q2 ut w7 q8 q6 q3
      ·exact W.g15 _k6 22 q5 w8 ezr re w9 w6 m5 erz m3 q2 ut w7 q8 q6 q3
      ·exact W.g15 _k6 23 q5 w8 re w9 w6 m5 erz m3 q2 ut w7 q8 q6 w4 q3
   ·exact W.g14 _k5 2 hz.hw ez ezr w6 m5 erz w4 um ut rb w7 q8 j2 q3
  ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
   ·exact False.elim (W.f8 _k3 1 h.so hz.hw w1 az q1 h.b0 w4 w5 q3)
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 24 q6 hz.hw w9 ur ezr w6 m5 erz q4 w4 av w7 q8 q7 q3
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,j5⟩
      ·exact W.g15 _k6 25 q4 hz.hw ur av w6 m5 q7 erz ezr w9 w7 q8 j5 w4 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 26 q1 m3 ez ezr un w6 m5 q4 t7 re w7 q8 q7 w8 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 27 j6 erz w4 w9 w6 m5 hz.hw w8 q0 ut w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 28 j6 ezr ez erz w6 m5 w8 un t7 re w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 29 j6 q0 w8 re q9 w6 m5 erz w4 ut w7 q8 q7 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 30 j6 q1 ez w8 w6 m5 ezr un t7 re w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k6 31 j6 erz ez w8 w6 m5 ezr un t7 re w7 q8 q7 m3 q3
  ·rcases h.noGPay with q1|⟨q1,q6⟩|q1
   ·exact False.elim (W.f8 _k3 2 h.so hz.hw w1 az q1 h.b0 w4 w5 q3)
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 0 q6 hz.hw w9 ur ezr w6 m5 erz q4 w4 av w7 q8 q7 q3
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩|⟨q0,q4,q9,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,j5⟩
      ·exact W.g15 _k7 1 q4 hz.hw ezr ur w4 w6 m5 q7 erz w9 av w7 q8 j5 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 2 q1 m3 ez ezr un w6 m5 q4 t7 re w7 q8 q7 w8 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 3 j6 erz w4 w9 w6 m5 hz.hw w8 q0 ut w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 4 j6 ezr ez erz w6 m5 w8 un t7 re w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 5 j6 q0 w8 re q9 w6 m5 erz w4 ut w7 q8 q7 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 6 j6 q1 ez w8 w6 m5 ezr un t7 re w7 q8 q7 m3 q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g15 _k7 7 j6 erz ez w8 w6 m5 ezr un t7 re w7 q8 q7 m3 q3
  ·have mixZ:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q6,j2⟩|⟨q1,q6,j2⟩|⟨q1,q6⟩
   ·exact W.g14 _k5 3 h.q.he.2 ez kwz w6 m5 w8 kz w0 uk ut w7 q8 j2 q3
   ·exact W.g14 _k5 4 ez kwz w6 m5 w8 kz w0 uk ut h.q.he.2 w7 q8 j2 q3
   ·exact W.g14 _k5 5 h.q.he.2 ez kwz w6 m5 w8 kz w0 uk ut w7 q8 q6 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have t9:=h.pay.floor;have w0:=h.pay.pos;have w1:=h.q.he.1;have w4:=h.q.hv.1;have w5:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q8⟩|⟨q3,q8⟩|⟨q3,q8,y1⟩|⟨q3,q8,y1⟩|⟨q3,q8⟩
  ·rcases hf with q1|q1
   ·rcases geFarG128Jet73psizx149a0n0L more with q0|q0|q0
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,j4⟩|⟨q2,q7,j4⟩|⟨q2,q7⟩
     ·exact W.g15 _k7 8 m7 q0 ie w8 w5 w6 m6 q1 w0 uv ut w7 q8 q7 hg
     ·exact W.g15 _k7 9 m7 q3 ie w8 w5 w6 m6 q1 w0 uv ut w7 q8 j4 hg
     ·exact False.elim (W.f3 _k1 2 q3 q2)
     ·exact False.elim (W.f3 _k1 3 q3 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,j4⟩|⟨q2,q7,j4⟩|⟨q2,q7⟩
     ·exact W.g16 _k8 0 q0 m7 q1 w8 av w6 m6 ie w5 w0 t7 ut w7 q8 q7 hg
     ·exact W.g15 _k7 10 m7 q3 ie q1 w8 w5 w6 m6 w0 uv ut w7 q8 j4 hg
     ·exact False.elim (W.f3 _k1 2 q3 q2)
     ·exact False.elim (W.f3 _k1 3 q3 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,j4⟩|⟨q2,q7,j4⟩|⟨q2,q7⟩
     ·exact W.g15 _k7 11 m7 q0 ie w8 w5 w6 m6 q1 w0 uv ut w7 q8 q7 hg
     ·exact W.g15 _k7 12 m7 q3 ie w8 w5 w6 m6 q0 w0 uv ut w7 q8 j4 hg
     ·exact False.elim (W.f3 _k1 2 q3 q2)
     ·exact False.elim (W.f3 _k1 3 q3 q2)
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact W.g16 _k8 1 q3 q1 w1 m7 w4 w6 m6 w8 av w0 t7 un w7 q8 q4 hg
    ·exact W.g16 _k8 2 m7 q3 w4 w1 w8 w6 m6 av q1 w0 t7 un w7 q8 q9 hg
    ·exact False.elim (W.f3 _k1 2 q3 q0)
    ·exact False.elim (W.f3 _k1 3 q3 q0)
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 4 q3 q0)
    ·exact W.g15 _k7 13 m7 q3 w5 w8 w6 m6 ie q1 w0 uv ut w7 q8 q9 hg
    ·exact False.elim (W.f3 _k1 5 q3 q0)
    ·exact False.elim (W.f3 _k1 6 q3 q0)
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 4 q3 q0)
    ·exact W.g16 _k8 3 m7 q3 w4 w1 w8 w6 m6 av q1 w0 t7 un w7 q8 q9 hg
    ·exact False.elim (W.f3 _k1 5 q3 q0)
    ·exact False.elim (W.f3 _k1 6 q3 q0)
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 7 q0 q3)
    ·exact False.elim (W.f3 _k1 8 q4 q3)
    ·exact W.g15 _k7 14 w0 m7 q1 ie w8 w6 m6 hg w5 uv ut q4 y1 q9 q0
    ·exact W.g15 _k7 15 w0 m7 q1 ie w8 w6 m6 hg w5 uv ut w7 y1 q4 q8
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 7 q0 q3)
    ·exact False.elim (W.f3 _k1 8 q4 q3)
    ·exact W.g16 _k8 4 w0 m7 q1 av w4 w8 w6 m6 w1 hg t7 un q4 y1 q9 q0
    ·exact W.g16 _k8 5 t9 h.q.he.2 av ie w8 w6 h.bi her cm hw ut w7 y1 q4 uv q0
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 9 q0 q3)
    ·exact False.elim (W.f3 _k1 10 q4 q3)
    ·exact False.elim (W.f3 _k1 11 q0 q3)
    ·exact W.g16 _k8 6 hw t9 ie av w8 w6 h.bi q1 hg w5 uv ut w7 y1 q4 q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 9 q0 q3)
    ·exact False.elim (W.f3 _k1 10 q4 q3)
    ·exact False.elim (W.f3 _k1 11 q0 q3)
    ·exact W.g16 _k8 7 t9 hw av ie her w6 h.bi h.q.he.2 cm w8 uv ut w7 y1 q4 q3
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 12 q0 q3)
    ·exact False.elim (W.f3 _k1 13 q4 q3)
    ·exact False.elim (W.f3 _k1 14 q0 q3)
    ·exact W.g16 _k8 8 hw t9 ie av w8 w6 h.bi q1 hg w5 uv ut w7 q8 q4 q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,q9⟩|⟨q0,q4,q9⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k1 12 q0 q3)
    ·exact False.elim (W.f3 _k1 13 q4 q3)
    ·exact False.elim (W.f3 _k1 14 q0 q3)
    ·exact W.g16 _k8 9 q3 t9 ie uv h.q.he.2 her w6 h.bi av cm hw w8 ut w7 q8 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t7:=h.pay.pole.1;have w0:=h.pay.pos;have w1:=h.q.he.1;have w4:=h.q.hv.1;have w5:=h.q.hv.2;have w6:=h.q.hc;have w8:=h.q.hi;have w9:=h.q.hr;have m0:=h.q.ha;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=w9;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl j1
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,j5⟩:=mixCell
     exact W.g17 _k10 0 hk w1 m7 m0 q1 w6 m6 ie w8 w0 av ut wax0 wax1 j5 lmu hg
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7⟩:=mixCell
      exact W.g16 _k8 10 m7 hk w5 w8 q1 w6 m6 ie w0 uv ut wax0 wax1 j7 lmu hg
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7⟩:=mixCell
      exact W.g16 _k8 11 m7 q0 w5 w8 hk w6 m6 w0 uv ut ie wax1 j7 wax0 q5 hg
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,j5,j9,y5⟩:=mixCell
     exact W.g17 _k10 1 hk w1 m7 m0 w6 m6 ie w8 w0 av ut wax3 wax0 hg y5 q2 wax1
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7,o1,y0⟩:=mixCell
      exact W.g16 _k8 12 m7 hk w5 w8 w6 m6 ie w0 uv ut wax3 wax0 hg y0 q5 wax1
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7,o1,y0⟩:=mixCell
      exact W.g16 _k8 13 m7 w5 w8 hk w6 m6 ie w0 uv ut wax3 wax0 hg y0 q0 q5
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,j5,j9,y5⟩:=mixCell
     exact W.g17 _k10 2 hk w1 m7 m0 wax0 w6 m6 ie w8 w0 av ut hg q1 y5 lmu wax3
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7,o1,y0⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (31) with y9|y9
      ·exact W.g16 _k8 14 m7 hk h.q.he.2 lmu wax0 w6 m6 y9 w0 ut hg q1 y0 w5 um wax3
      ·rcases step53 k (21) with o0|o0
       ·exact W.g15 _k7 16 hk y9 m7 w6 m6 o0 w0 um ut cm ie wax1 y0 w4 wax3
       ·rcases h.vCases with y6|⟨y6,o9,t0,t1,t2,t3⟩
        ·rcases h.fix with o3|⟨o3,t4,o6⟩
         ·exact W.g16 _k8 15 o0 hk w1 y6 wax0 w6 h.bi w8 w0 o3 ut hg q1 y0 lmu wax3
         ·exact W.g17 _k10 3 o6 hk y6 lmu ie wax0 w6 h.bi av w8 w0 hg q1 y0 o0 um wax3
        ·have vr:=hv y6
         exact W.g15 _k7 17 m7 hk uv w6 m6 w8 ie w0 y6 ut cm wax1 y0 y9 wax3
     ·have q2:=q1
      have q5:=q1
      obtain ⟨j0,j7,o1,y0⟩:=mixCell
      exact W.g16 _k8 16 m7 w5 w8 wax0 w6 m6 ie w0 uv ut hg hk y0 q0 q5 wax3
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,j5,j9⟩:=mixCell
     exact W.g17 _k10 4 hk re m7 m0 q1 w6 m6 ie w8 w0 av ut w9 cm j9 lmu wax2
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,j5,j9⟩:=mixCell
     rcases jlz with j0|⟨j0,j7⟩|j0
     ·exact False.elim (W.f1 _k0 1 j0 wax0)
     ·exact False.elim (W.f1 _k0 2 j7 wax0)
     ·exact W.g15 _k7 18 hk h.q.hs w1 w8 w6 h.bi ie w0 ur ut cm j9 j0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·exact W.g19 _k12 0 hk w1 m7 m0 q1 w8 m6 ie cm w0 av ut y2 y hL lmu3 q2 q0 j1
     ·exact W.g19 _k12 1 cm hk q2 w1 q1 m7 m6 w8 w4 t7 m0 y w0 lmu3 lmu y2 av q0 j1
    ·rcases nu with q2|q2
     ·exact W.g19 _k12 2 cm hk q0 re q1 m7 m6 w8 ut t7 ie y2 w0 lmu3 w9 y av q2 j1
     ·exact W.g19 _k12 3 cm hk q0 re q1 m7 m6 w8 ut t7 ie y2 w0 w9 y q2 av lmu3 j1
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q4⟩
    ·rcases nu2 with q2|q2
     ·rcases nu with q5|q5
      ·exact W.g19 _k12 4 cm hk q1 w1 q2 m7 m6 w8 w4 t7 m0 w0 lmu2 y y2 q5 av lmu3 j1
      ·exact W.g19 _k12 5 cm hk q1 w1 q2 m7 m6 w8 w4 t7 m0 y w0 lmu2 lmu3 y2 av q5 j1
     ·rcases nu with q5|q5
      ·exact W.g19 _k12 6 cm hk q1 h.q.he.2 q5 m7 m6 w8 ut t7 ie y2 w0 lmu q0 y av q2 j1
      ·exact W.g18 _k11 0 m7 hk w5 w8 q1 ie m6 cm w0 uv ut y2 q0 y lmu3 q5 q2 j1
    ·rcases nu2 with q2|q2
     ·rcases nu with q5|q5
      ·exact W.g18 _k11 1 q0 w1 lmu2 m0 q2 w8 m6 ie cm w0 av ut m7 y y2 q5 hk j1
      ·exact W.g18 _k11 2 cm q0 q5 w1 q2 m7 m6 w8 lmu2 t7 m0 w4 w0 y y2 av hk j1
     ·rcases nu with q5|q5
      ·exact W.g18 _k11 3 cm w9 q2 re q5 m7 m6 w8 lmu t7 ut ie w0 y y2 av hk j1
      ·exact W.g17 _k10 5 m7 q0 w8 w4 hk w1 cm w0 ur ut h.q.hs y2 rv y q5 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,y8⟩|⟨j1,y8⟩|⟨j1,y8⟩
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl j1
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one j1) (mainY j1) (mainJ j1)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k3 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k3 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    exact W.g16 _k8 17 hw h.q.hv.1 ut av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos wax1 wax2 j2 wax0
   ·obtain ⟨q1,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with q0|q0
    ·rcases step53 k (69) with q2|q2
     ·exact False.elim (W.f8 _k3 5 q2 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·rcases step53 i (0) with q5|q5
      ·exact False.elim (W.f9 _k4 0 q5 high.eq la h.q.hv.1 h.q.ha h.b0 h.q.he.2 hg q0 wax0)
      ·exact W.g16 _k8 18 ie high.eq la h.q.ha q5 h.q.hc q2 h.q.hv.2 hg h.pay.pos av ut h.q.hL wax1 q6 wax0
    ·rcases h.uCases with q2|⟨q2,q7,j4,j8,o7⟩
     ·rcases h.highCash64 high with ⟨q5,j5⟩|q5|⟨q5,j5,j9,y5⟩|⟨q5,j5,j9,y5⟩
      ·exact W.g15 _k7 19 h.q.he.1 q0 h.b0 q2 h.q.hc q5 h.q.hi h.pay.pos cm h.so h.q.hL wax1 q6 ie wax0
      ·exact W.g16 _k8 19 q0 high.eq h.q.hi q5 j1 h.bi wax0 h.pay.pos ie h.q.he.1 ut h.q.hL wax1 q6 q2 cm
      ·exact W.g16 _k8 20 wax0 j5 h.so ie h.q.hc h.b0 high.eq hg h.pay.pos h.q.hi ut h.q.hL wax1 q6 h.q.he.1 q2
      ·exact False.elim (W.f9 _k4 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 j9 hg h.q.hv.1 wax0)
     ·exact W.g16 _k8 21 hg h.so high.eq j4 uv h.q.hc h.b0 wax0 h.q.he.1 h.q.hi q7 h.q.hv.1 h.q.hL wax1 q6 h.pay.pos
   ·obtain ⟨q1,q6,j2,j3⟩:=mixCell
    exact W.g16 _k8 22 h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos hg av h.pay.pole.1 un wax1 wax3 j3 wax0
   ·obtain ⟨q1,q6,j2⟩:=mixCell
    rcases step53 r (89) with q0|q0
    ·exact W.g16 _k8 23 h.q.hv.1 h.so q0 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av ut h.q.hL wax2 j2 wax0
    ·rcases h.vCases with q2|⟨q2,q7,j4,j8,o7,t5⟩
     ·rcases h.uCases with q5|⟨q5,j5,j9,y5,o8⟩
      ·rcases step53 k (83) with j0|j0
       ·exact W.g15 _k7 20 ie h.pay.pos h.q.hv.1 j0 h.q.hc h.b0 cm q0 h.so q5 ut h.q.hL wax2 j2 wax0
       ·exact W.g16 _k8 24 h.q.he.1 high.eq h.q.hi q0 j0 h.q.hc h.bi q2 cm h.pay.pos av ut h.q.hL wax2 j2 wax0
      ·exact W.g16 _k8 25 h.q.hi high.eq h.so j9 h.b0 h.q.hc q2 hg h.pay.pos j5 um h.q.hL wax2 j2 h.q.he.1 wax0
     ·exact W.g16 _k8 26 ie high.eq h.q.hi h.so q7 h.pay.pos h.q.hc q2 h.b0 hg uv ut h.q.hL wax2 j2 wax0
   ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3,y4⟩|⟨q1,q6,j2,j3,y4⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·exact False.elim (W.f1 _k0 0 q1 q0)
     ·obtain ⟨q2,q7,j4,_⟩:=mixCell
      exact W.g16 _k8 27 q6 cm high.eq ie h.q.hi j1 h.bi lm q4 high.w2 h.q.he.1 av wax1 wax2 j4 wax0
    ·rcases jlz with q0|⟨q0,q4⟩|q0
     ·exact False.elim (W.f1 _k0 3 q0 wax1)
     ·obtain ⟨q2,q7,j4,_⟩:=mixCell
      exact W.g16 _k8 28 j3 h.q.he.1 h.q.hi h.q.hv.1 lm high.eq h.q.hc h.bi cm q0 av ut wax2 j4 high.w2 wax0
     ·obtain ⟨q2,q7,j4,_⟩:=mixCell
      exact W.g16 _k8 29 q0 h.q.he.1 h.q.hi h.q.hv.1 lm high.eq h.q.hc h.bi cm av ut j3 wax2 j4 high.w2 wax0
    ·rcases h.vCases with q0|⟨q0,q4,q9,j6,o4,o5⟩
     ·obtain ⟨q2,q7,j4,_⟩:=mixCell
      rcases jlz with q5|⟨q5,j5⟩|q5
      ·exact False.elim (W.f1 _k0 3 q5 wax1)
      ·exact W.g16 _k8 30 j3 cm h.q.ha lm h.q.hc h.bi h.q.hi q5 q0 q1 ut q6 wax2 j4 high.eq wax0
      ·exact W.g16 _k8 31 q5 cm h.q.ha lm h.q.hc h.bi h.q.hi q6 q0 q1 ut j3 wax2 j4 high.eq wax0
     ·exact False.elim (W.f6 _k2 0 h.q.hi j2 high.w2 h.q.he.2 q0 q4)
    ·obtain ⟨q0,q4,q9,_⟩:=mixCell
     exact W.g16 _k9 0 j3 h.q.hv.1 cm high.eq lm q6 j1 h.bi h.q.he.1 q1 ut wax1 wax2 q9 ie wax0
    ·obtain ⟨q0,q4,q9,_⟩:=mixCell
     exact W.g16 _k9 1 j3 h.q.he.1 h.q.hv.1 q6 high.eq j1 h.bi cm lm q1 ut wax1 wax2 q9 ie wax0
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3,y4⟩|⟨q1,q6,j2,j3,y4⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g16 _k9 2 q6 cm high.eq ie h.q.hi j1 h.bi lm q4 high.w2 h.q.he.1 av h.q.hL y7 q7 wax0
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·rcases step53 p (1013) with q5|q5
       ·exact False.elim (W.f9 _k4 2 j3 high.eq h.q.hv.2 q6 q5 h.q.hv.1 j1 h.q.he.2 q2 wax0)
       ·exact W.g16 _k9 3 av j2 q2 h.q.ha high.eq h.q.hc h.bi hg h.q.hv.2 wax0 h.pay.pole.1 h.q.hv.1 h.q.hL y7 q4 q5
      ·rcases h.vCases with q5|⟨q5,j5,j9,y5,o8,t6⟩
       ·exact W.g16 _k9 4 j3 q6 q5 cm h.q.he.1 j1 h.bi h.q.hi high.eq q1 ut h.q.hL y7 q4 q2 wax0
       ·exact W.g16 _k9 5 j3 ie high.w2 cm q5 h.q.hc h.bi h.q.hi high.eq uv ut h.q.hL y7 q4 j5 wax0
     ·rcases h.vCases with q0|⟨q0,q4,q9,j6,o4,o5⟩
      ·obtain ⟨q2,q7⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (42) with q5|q5
       ·exact False.elim (W.f6 _k2 1 hg lm q0 h.q.he.2 q6 h.q.ha q5)
       ·exact W.g16 _k9 6 j3 high.eq q5 cm j1 h.bi h.q.hi q6 q0 q1 ut h.q.hL y7 q7 lm wax0
      ·exact False.elim (W.f6 _k2 0 h.q.hi j2 high.w2 h.q.he.2 q0 q4)
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g16 _k9 7 j3 h.q.hv.1 h.q.he.1 high.eq lm j1 h.bi q6 cm q1 ut h.q.hL y7 q4 ie wax0
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g16 _k9 8 j3 h.q.hv.1 cm q6 h.q.he.1 j1 h.bi high.eq lm q1 ut h.q.hL y7 q4 ie wax0
    ·rcases h.mains60 high with ⟨q1,q6⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3⟩|⟨q1,q6,j2,j3,y4⟩|⟨q1,q6,j2,j3,y4⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g16 _k9 9 q6 cm h.q.he.1 ie high.eq j1 h.bi h.q.hi q4 high.w2 lm av h.q.hL wax1 q7 ge8
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g16 _k9 10 j3 high.eq high.w2 h.q.hv.1 lm h.q.he.1 h.q.hc h.bi cm h.q.hi av ut h.q.hL wax1 q4 ge8
     ·rcases h.vCases with q0|⟨q0,q4,q9,j6,o4,o5⟩
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g16 _k9 11 j3 h.q.hi cm h.q.ha h.q.hc h.bi lm q6 q0 q1 ut h.q.hL wax1 q7 high.eq ge8
      ·exact False.elim (W.f6 _k2 2 high.w2 j2 h.q.hi h.q.he.2 q0 q4)
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g16 _k9 12 j3 lm h.q.he.1 high.eq q6 j1 h.bi h.q.hv.1 cm q1 ut h.q.hL wax1 q4 ie ge8
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g16 _k9 13 j3 h.q.hv.1 cm q6 h.q.he.1 j1 h.bi high.eq lm q1 ut h.q.hL wax1 q4 ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g16 _k9 14 av high.eq h.q.he.1 y8 h.q.hi lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g16 _k9 15 av y8 h.q.he.1 h.q.hi lm high.eq h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g16 _k9 16 av high.eq h.q.he.1 h.q.hi y8 lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 j1

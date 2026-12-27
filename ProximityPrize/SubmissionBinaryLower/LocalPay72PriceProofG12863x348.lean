import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay72PriceProofG12863x348
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hd:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def he:=m 4 (a (s v3 v4) v7)
def hf:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def hg:=s (m 8 v3) (m 4 v7)
def hh:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m 2840075964 v3)) (m 19753986191 (s v4 v5))) (m (-8033693843) v6)) (m 2840067964 (s v7 v5))) (m 30000000000 v8)
def hi:=m 2 (k 128)
def hj:=a (a hd (k 21)) (m 15 v16)
def hk:=a (a hd (k 31)) (m 15 v16)
def hl:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hm:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hn:=m 3 (k 128)
def ho:=m 5 (a (a hg v17) v6)
def hp:=m 4 (a (s v4 v7) v5)
def hq:=s (s hg (k 34)) (m 31 v0)
def hr:=m (-4) (k 128)
def hs:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def ht:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def hu:=m 4 (a (s v0 v1) v2)
def hv:=m 4 v11
def hw:=s (s (s (a ho (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def hx:=s (a (m 3 v6) v2) (m 2 v0)
def hy:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def hz:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hA:=m (-6) (k 128)
def hB:=m (-2) (k 128)
def hC:=m 5 (a (a hg v16) v6)
def hD:=m 2 v11
def hE:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hF:=s hv (m 2 (a v4 v0))
def fq:=L v0 z0
def fr:=L (k 2) v0
def gl:=L hi v0
def gJ:=E v0 (k 128)
def eL:=L (k 128) v0
def eM:=L (m 4 v0) v1
def h2:=L v1 (k 128)
def h4:=L v1 hi
def h6:=L v1 hn
def h9:=L (a (s v0 (m 2 v1)) z1) v2
def g0:=L v2 (s v0 (m 2 v1))
def g1:=L hi hu
def g2:=L hu (k 128)
def ft:=E hu hi
def fv:=L hn hu
def fw:=L v0 z1
def J:=L z0 v1
def gb:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gd:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gh:=E v4 z1
def fH:=E v5 z1
def r:=L z0 v0
def dM:=L (a v1 v0) z1
def y:=L z0 v2
def gC:=L (n v1) v3
def fQ:=L (a (a (s (s (s (m 8 v3) (m 4 v4)) (k 34)) (m 31 v1)) v2) v5) v6
def fR:=L (a v1 v0) v5
def gI:=L v6 (k 5069)
def fS:=L v4 (n (k 1286))
def dQ:=L (a v2 v1) z1
def d5:=L z0 v3
def eH:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eI:=L (s (m 2 v5) (m 2 v2)) v6
def eJ:=L v5 (a v7 v2)
def gK:=E hp (k 128)
def eK:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gL:=E hp hi
def gM:=L hn hp
def fT:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fU:=L (k 128) v6
def fV:=L (a v7 z1) v5
def fW:=E v5 (s (a (m 2 v6) v2) v7)
def gN:=E hp (m 0 (k 128))
def gO:=E hp (m 1 (k 128))
def gP:=L (k 128) v7
def gQ:=L (s (m 2 v7) v1) v8
def gR:=L v6 (k 5073)
def gS:=L (m 128 (a (n (k 49)) z1)) (m 4 (a (s v3 v8) v4))
def fX:=E v3 (s (a (m 2 v4) v5) v6)
def fY:=E v4 (k 128)
def fZ:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def gT:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gU:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gV:=L (s v6 v0) (m 2 (k 42))
def gW:=L v8 (k 373)
def gX:=L (a v0 v1) z1
def gY:=L (a v0 v1) v2
def gZ:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v2)) (m 15 v2)) (m 42 v0)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v2) v5))) (m 2 v8)
def h0:=L (m 2 (a (k 42) z1)) (s v6 v2)
def h1:=L v8 (k 399)
def h3:=E v1 z1
def f:=T (a (a (a (a (a (a (a hh (m 1129702808 v9)) (m 10709880527 v10)) (m 30000000100 v11)) (m 1202760811 v12)) (m 916439842 v13)) (m 208656744 v14)) (m 517381728 v15)) z0
def b:=L z0 v8
def c:=L z0 v6
def t:=L z0 v4
def h:=L z0 v11
def z:=L z0 v9
def d:=L z0 v10
def bh:=L z0 v5
def B:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def d6:=L (m 2 v2) (a v3 v0)
def dR:=L z0 (a (a v3 v7) v0)
def j:=L z0 v12
def br:=L z0 v13
def bX:=L z0 v14
def h5:=L z0 v15
def V:=L (k 128) v11
def bm:=L hA v15
def g:=L (n (k 128)) v12
def d7:=L v6 z1
def e:=L (m 2 v5) v10
def d8:=L v5 (a v3 v0)
def eN:=L he (n (k 128))
def dS:=L (m 3 he) v14
def D:=L (n (k 128)) v13
def o:=L hr v15
def h7:=L z0 v7
def bD:=L (a v2 v5) z1
def bj:=L (a (a v6 v0) v2) z1
def h8:=L v7 (n z1)
def ha:=L v2 (a v3 v7)
def i:=L hB v13
def I:=L (a v0 v2) z1
def hb:=L he hB
def hc:=L (a hA (m 0 he)) v15
def eO:=L (a (a hq v16) v6) v9
def d9:=L (s (m 2 v7) (m 2 v0)) v16
def bk:=L v7 (a v4 v0)
def q:=E he (k 128)
def w:=L hr v14
def ds:=L (a (s hC (m 18 v10)) (m 10 v5)) v9
def bC:=L (s (a (s hC (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def W:=L v16 (a (a (m 2 v4) v0) z1)
def ec:=L v3 (s v16 (m 2 v7))
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def d0:=L (a v4 (m 2 v7)) (m 2 v16)
def ed:=L (s hf (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bx:=L v16 z1
def N:=L v10 z0
def cr:=L z0 (a hj hE)
def fs:=L z0 (a hj hy)
def d1:=L z0 (a hj hz)
def cd:=L z0 (a hj ht)
def dt:=L z0 (a (m 6 hj) hl)
def ee:=L z0 (a (m 12 hj) hm)
def bQ:=L (s hf (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def ef:=L z0 (a hk hE)
def du:=L z0 (a hk hy)
def eg:=L z0 (a hk hz)
def eh:=L z0 (a hk ht)
def dv:=L z0 (a (m 6 hk) hl)
def dw:=L z0 (a (m 12 hk) hm)
def ei:=L (s hf (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def bR:=L (s hf (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bS:=L (s hf (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ej:=L v5 z1
def g3:=L (s (m 5 hq) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def g4:=L z0 v16
def g5:=L (a v2 (m 3 v5)) v16
def ce:=E he hi
def cA:=L (m (-8) (k 128)) v14
def dx:=L (k 2) v10
def fu:=L (s (a (a (s hC (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dy:=L (m 2 v5) (a v4 v0)
def cs:=L hn he
def cB:=L (m (-12) (k 128)) v14
def l:=T (a (a (a (a (a (a (a (a (a hh (m 30000005000 v6)) (m 1129702808 v9)) (m 10709880527 v10)) (m (-17198993390) v11)) (m 30000000100 v12)) (m 1202760811 v13)) (m 916439842 v14)) (m 208656744 v15)) (m 517381728 v16)) z0
def A:=L hB v14
def bf:=L (s v11 (k 128)) v8
def x:=L (a v0 v2) v6
def dz:=L (a (s (m 5 hq) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bT:=L (a (m (-12) (k 128)) (m 3 he)) v15
def bU:=L (s hD v0) v4
def bV:=L (a hA (m 0 he)) v16
def ct:=L v5 z0
def g6:=L v7 (n (k 1286))
def ek:=L (m 128 (a (n (k 49)) z1)) he
def U:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bz:=L (m (-12) (k 128)) v15
def b6:=L hA v16
def cu:=L hi v11
def el:=E v8 v11
def em:=E v11 hn
def en:=L hD (m 3 v8)
def eo:=L (m 4 (k 128)) v11
def ep:=L (m 4 (k 128)) v8
def g7:=L hi he
def er:=L (s (m 3 he) (m 15 (k 128))) v15
def bA:=E v3 (s v4 v7)
def dA:=L (m 2 v2) v4
def bo:=E v11 (k 128)
def g8:=L (m 4 (k 128)) v13
def g9:=L hn v14
def dB:=L (m 9 (k 128)) v15
def fx:=L (m 15 (k 128)) v16
def dC:=E he (m 5 (k 128))
def dD:=L (m 0 (k 128)) v15
def cL:=L hB v16
def ga:=L (a (k 89) z1) v4
def cv:=L v2 z0
def bi:=L z0 v17
def bK:=L (a (a hq v17) v6) v9
def fy:=L (a (n (k 1286)) z1) v7
def dE:=L he (m 128 (n (k 49)))
def b7:=L (a v2 (m 3 v5)) v17
def dF:=L (n v0) v3
def gc:=L v9 (k 5073)
def fz:=L (a (k 5069) z1) v9
def fA:=E v2 z1
def fB:=E v17 z1
def fC:=L (k 3) v17
def gf:=L he z0
def cM:=L (a hD v17) (a v7 v4)
def dG:=L v11 v4
def es:=L (a (k 128) v6) v4
def et:=L v7 v4
def gg:=L (m 5 (k 128)) he
def d2:=L (m 7 (k 128)) he
def dH:=L (n (k 128)) v14
def fD:=L (m (-5) (k 128)) v15
def dI:=L hF v17
def gi:=L v17 (k 128)
def dJ:=L hi v13
def fE:=L hi v15
def gj:=L v17 hi
def eu:=L (m 0 (k 128)) v16
def fF:=L (k 128) v14
def fG:=L v17 (s hv (k 128))
def ev:=L hn v16
def gk:=L (a v4 z1) v7
def bg:=E v7 (s (a hD v17) v4)
def gm:=L (m (-9) (k 128)) v15
def gn:=E he hn
def go:=E he (m 4 (k 128))
def dK:=L (m (-3) (k 128)) v15
def gp:=L v4 (k 89)
def bW:=G (m 2 (s (m 3 v4) hD)) (a (m 3 (s v17 v0)) v6)
def cf:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cN:=E he (m 6 (k 128))
def ew:=L (a (s ho (m 18 v10)) (m 10 v5)) v9
def ey:=L (s (a (a (s ho (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gq:=L hx hs
def gr:=L (s v4 v6) (m 2 (k 42))
def gs:=L (a (k 373) z1) v9
def dL:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def ez:=L (s hw (m 20 hs)) (m 2 v9)
def fI:=L (m 2 (a (k 42) z1)) (s v4 v6)
def gu:=L v9 (k 399)
def gv:=L (a (k 399) z1) v9
def eA:=L (m 5 v7) (a (a (s (a hv (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eB:=L (k 2) hx
def eC:=L (s hw (m 20 hx)) (m 2 v9)
def eD:=L hs z0
def eE:=L (s (s (a ho (m 35 v6)) (k 25)) (m 21 v0)) v9
def dN:=L (m (-8) (k 128)) v15
def dO:=L (m 8 (k 128)) he
def gw:=E v11 hi
def eF:=L hr v16
def cw:=L (m 4 (s (s (a v17 hD) v7) v4)) v18
def gx:=L v18 (k 128)
def gy:=L v18 hi
def gz:=L v18 hn
def d3:=L (s v18 (k 128)) v13
def d4:=L (s v18 hi) v14
def gA:=L (s v17 (k 128)) v13
def fJ:=L (s v17 hi) v14
def fK:=L (a hr (m 2 v17)) v16
def dP:=L (a (m (-3) (k 128)) (m 3 v18)) v15
def fL:=L hF v18
def gB:=L hv v13
def gD:=L hv v17
def eG:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fM:=L (a hr (m 2 v18)) v16
def fN:=L (a (m (-3) (k 128)) (m 3 v19)) v15
def gE:=L (m 4 (s (s (a v17 hD) v7) v4)) v19
def gF:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def fO:=L hF v19
def fP:=L (a hr (m 2 v19)) v16
def gG:=L v19 (s hv (k 128))
def gH:=L hv v19
def b0:Int:=1034763456
def b1:Int:=1832879684
def b2:Int:=2405521622
def b3:Int:=417313488
def b4:Int:=60000000200
def b5:Int:=60000000000
def b8:Int:=2259405616
def b9:Int:=3104290368
def ba:Int:=1251940464
def bb:Int:=180000000000
def bc:Int:=180000000600
def bd:Int:=5498639052
def be:Int:=7216564866
def bl:Int:=3389108424
def bn:Int:=9037628062
def bp:Int:=8000
def bq:Int:=22594054155
def bs:Int:=1552145184
def bt:Int:=2749319526
def bu:Int:=3608282433
def bv:Int:=625970232
def bw:Int:=90000000300
def bB:Int:=120000000000
def bE:Int:=120000000400
def bF:Int:=16000
def bG:Int:=2069526912
def bH:Int:=4811043244
def bI:Int:=67782170465
def bJ:Int:=834626976
def bL:Int:=1129702808
def bM:Int:=21419761054
def bN:Int:=30000000000
def bO:Int:=3665759368
def bP:Int:=65898933471
def bY:Int:=10709880527
def bZ:Int:=1174293101
def ca:Int:=4518811232
def cb:Int:=67782162465
def cc:Int:=90000000000
def cg:Int:=1202760811
def ch:Int:=15062702770
def ci:Int:=208656744
def cj:Int:=282425702
def ck:Int:=30000000100
def cl:Int:=32129641581
def cm:Int:=3522879303
def cn:Int:=42839522108
def co:Int:=517381728
def cp:Int:=564851404
def cq:Int:=916439842
def cx:=-12717066062
def cy:=-38151198186
def cz:Int:=3098776049
def cC:Int:=12050165416
def cD:Int:=21338612176
def cE:Int:=24101025529
def cF:Int:=35145843332
def cG:Int:=41673900796
def cH:Int:=64015836528
def cI:Int:=6778216848
def cJ:Int:=8786778982
def cK:Int:=90376216620
def cO:=-17040423784
def cP:=-6358533031
def cQ:Int:=11297028080
def cR:Int:=131797866942
def cS:Int:=13556434093
def cT:Int:=158158365050
def cU:Int:=17250105263
def cV:Int:=18075256124
def cW:Int:=22594052150
def cX:Int:=27112868186
def cY:Int:=4260113946
def cZ:Int:=4697172404
def da:=-2130052973
def db:=-27112868186
def dc:=-63585330310
def dd:Int:=101673300720
def de:Int:=10289073113
def df:Int:=12027608110
def dg:Int:=16945542120
def dh:Int:=193570225000
def di:Int:=19827749592
def dj:Int:=2086567440
def dk:Int:=21840568468
def dl:Int:=22594072160
def dm:Int:=300000000000
def dn:Int:=300000001000
def dp:Int:=5173817280
def dq:Int:=88116748006
def dr:Int:=9164398420
def dT:Int:=17573557964
def dU:Int:=176233496012
def dV:Int:=20578146226
def dW:Int:=22594056160
def dX:Int:=24100330832
def dY:Int:=27112883392
def dZ:Int:=30125405540
def e0:Int:=34644209438
def e1:Int:=38151198186
def e2:Int:=43681136936
def e3:Int:=43932622314
def e4:Int:=45188108310
def e5:Int:=48202051058
def e6:Int:=5648510030
def e7:Int:=627599006
def e8:Int:=67782156450
def e9:Int:=67782216480
def ea:Int:=70291686664
def eb:Int:=83347801592
def eP:=-139887726682
def eQ:=-28274198083
def eR:=-50868264248
def eS:Int:=106693060880
def eT:Int:=118993858526
def eU:Int:=124774224760
def eV:Int:=1260000000000
def eW:Int:=1260000004200
def eX:Int:=131798005008
def eY:Int:=135564384960
def eZ:Int:=1560485883684
def f0:Int:=156902941116
def f1:Int:=158158405110
def f2:Int:=160648207905
def f3:Int:=169455501200
def f4:Int:=173967360760
def f5:Int:=200833649696
def f6:Int:=203346493290
def f7:Int:=218655752496
def f8:Int:=240000000000
def f9:Int:=240000000800
def fa:Int:=248534573650
def fb:Int:=248534595705
def fc:Int:=2620258719960
def fd:Int:=2688693047110
def fe:Int:=271128705840
def ff:Int:=279790068744
def fg:Int:=297235659744
def fh:Int:=338911018400
def fi:Int:=347402869668
def fj:Int:=450000000000
def fk:Int:=450000001500
def fl:Int:=469208048750
def fm:Int:=660000000000
def fo:Int:=660000002200
def fp:Int:=869871274160
@[reducible] def c0:List FQ.C:=[p [fq,fr] [1,1],p [fr,fq] [1,1],p [gl,gJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eL,eM,h2] [4,1,1],p [eL,eM,h4] [4,1,1],p [eL,eM,h6] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [h9,g0] [1,1],p [g1,g2] [1,1],p [ft,fv] [1,1],p [fv,ft] [1,1]]
@[reducible] def c3:List FQ.C:=[p [fw,J,gb,gd,gh,fH] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [r,dM,y,gC,fQ,fR,gI,fS] [39,38,1,8,1,1,1,4]]
@[reducible] def c5:List FQ.C:=[p [r,J,dQ,d5,eH,eI,eJ,gK,eK] [1,51,43,2,2,1,4,-1,1],p [r,J,dQ,d5,eH,eI,eJ,gL,eK] [1,51,43,2,2,1,4,-1,1],p [r,J,dQ,d5,eH,eI,eJ,gM,eK] [1,51,43,2,2,1,4,1,1],p [r,dM,y,d5,fT,fU,fV,fW,gN] [14,6,1,2,2,2,5,-1,1],p [r,dM,y,d5,fT,fU,fV,fW,gO] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c6:List FQ.C:=[p [r,dM,y,fQ,gP,fR,gQ,fS,gR,gS] [39,38,1,1,16,1,8,12,1,2],p [fw,J,dQ,fX,fY,fZ,gT,gU,gV,gW] [20,42,42,25,50,-10,15,1,5,2],p [gX,gY,fX,fY,fZ,gZ,h0,h1,h3,fH] [2,40,40,80,-10,1,40,2,-42,30]]
@[reducible] def c7:List FQ.C:=[p [f,b,c,r,t,h,z,d,bh,B,d6,dR,j,br,bX,h5] [1,bN,6966296657,27159927036,4753995691,ck,bL,bY,7405926845,14999990500,bp,2840067964,cg,cq,ci,co],p [f,b,c,r,t,z,d,bh,B,d6,dR,j,br,bX,V,bm] [1,bN,6966296657,27159927036,4753995691,bL,bY,7405926845,14999990500,bp,2840067964,cg,cq,ci,ck,co],p [f,b,g,d7,r,h,z,d,e,d8,d6,eN,dS,D,o,h7] [4,bB,bH,32134775372,29623763380,bE,ca,12839541108,29999981000,30376254620,59999994000,cU,bJ,bO,bG,cK],p [f,b,g,d7,r,h,z,e,bD,bj,eN,dS,D,o,h8,ha] [4,bB,bH,7208208396,144926578976,bE,ca,cn,cZ,24926566976,cU,bJ,bO,bG,32000,90376248620],p [f,b,g,i,r,I,z,e,bD,bj,d6,dR,eN,dS,V,bm] [4,bB,bH,bO,144926514976,83167976224,ca,cn,cZ,32134775372,32000,cK,cU,bJ,bE,bG],p [f,b,g,i,r,I,h,z,e,bD,bj,d6,dR,dS,hb,hc] [4,bB,bH,bO,144926514976,83167976224,bE,ca,cn,cZ,32134775372,32000,cK,bJ,cU,bG]]
@[reducible] def c8:List FQ.C:=[p [f,b,g,i,c,y,I,t,h,eO,B,d9,bk,q,w,o,ds] [18,540000000000,21649694598,16495917156,68364768238,276052255871,516458032351,130547544726,540000001800,9624770017,149797084760,63174172652,631741870520,-139128687142,3755821392,9312871104,bY],p [f,b,g,i,c,y,I,t,h,B,d9,bk,q,w,o,bC,ds] [54,1620000000000,64949083794,49487751468,224343844748,0xf69a557a95,1780368577461,160648153770,1620000005400,449391254280,305019758160,1895225611560,-455885141494,11267464176,27938613312,9624770017,cl],p [f,b,g,i,c,t,h,W,d,e,bj,B,q,w,o,bC,ec] [6,bb,be,bd,eT,43681167954,bc,dd,20578109193,43681173969,eX,24100988496,-60745266346,ba,b9,b8,eY],p [f,b,g,i,c,h,d,bh,B,M,bk,q,w,o,d0,ed,bx] [1,bN,cg,cq,15439075717,ck,bY,15062374139,18828214147,1820298393,27050001799,cP,ci,co,2510396024,cp,10669306088],p [f,b,g,i,c,y,I,h,W,eO,e,M,q,w,o,N,cr] [36,0xfb75043000,43299389196,32991834312,1947598701072,1337560677368,384095043228,0xfb75043e10,203346481380,4010,406692974790,1220079248460,-228907177086,7511642784,18625742208,21137275818,20334648539],p [f,b,g,i,c,t,h,W,d,bh,bj,B,q,w,o,fs,d1] [1,bN,cg,cq,26422240801,4455939639,ck,11297032080,bY,2385154797,5020788048,12489604476,cP,ci,co,282425902,282425502],p [f,b,g,i,c,h,d,e,bj,B,M,bk,q,w,o,d0,cd] [2,b5,b2,b1,81087055802,b4,4474216929,16945544125,cD,e6,13682180882,20208919358,cx,b3,b0,dg,bL],p [f,b,g,i,c,t,h,W,d,e,bj,B,bk,q,w,o,dt] [6,bb,be,bd,186776027006,9790083714,bc,dW,54469193433,9790089729,cH,57992072736,e9,cy,ba,b9,cp],p [f,b,g,i,c,I,t,h,W,d,e,B,bk,q,w,o,ee] [6,bb,be,bd,122760190478,cH,9790083714,bc,cQ,54469193433,9790089729,57992072736,90376272640,cy,ba,b9,cj],p [f,b,g,i,c,t,h,d,bh,B,bk,q,w,o,bQ,ef,bx] [5,150000000000,6013804055,4582199210,169768999155,9726478215,150000000500,53549402635,80962874505,96966572640,119247540720,-31792665155,1043283720,2586908640,e7,2196658014,40794550320],p [f,b,g,i,c,y,h,W,e,bj,M,q,w,o,N,bQ,cr] [8,f8,9622086488,7331518736,518154139335,fg,f9,45188120340,cK,85354440684,fe,eR,1669253952,4139053824,cZ,401,4518810831],p [f,b,g,i,c,y,t,h,W,e,bj,M,q,w,o,N,d1] [2,b5,b2,b1,61756380890,6526762496,cW,b4,cQ,bq,cD,dl,cx,b3,b0,bZ,bL],p [f,b,g,i,c,I,t,h,d,e,B,M,q,w,o,bQ,cd] [2,b5,b2,b1,39978644486,10041584096,31505947438,b4,1210839691,20208921363,2385132792,dl,cx,b3,b0,cp,cp],p [f,b,g,i,c,y,t,h,W,e,bj,M,q,w,o,N,dt] [6,bb,be,bd,196566170750,19580287488,e8,bc,dW,cb,cH,e9,cy,ba,b9,cm,cp],p [f,b,g,i,c,y,t,h,W,e,bj,M,q,w,o,N,ee] [6,bb,be,bd,219160226910,64768399808,e8,bc,cQ,cb,cH,90376272640,cy,ba,b9,cm,cj],p [f,b,g,i,c,t,h,d,bh,B,bk,q,w,o,du,eg,bx] [5,150000000000,6013804055,4582199210,119559233885,75626218635,150000000500,53549402635,37029714225,74999992500,31381220160,-31792665155,1043283720,2586908640,e7,2196658014,40794550320]]
@[reducible] def c9:List FQ.C:=[p [f,b,g,i,c,y,h,W,e,bj,M,q,w,o,N,du,cr] [8,f8,9622086488,7331518736,518154149360,fg,f9,45188120340,cK,85354440684,fe,eR,1669253952,4139053824,cZ,401,4518810831],p [f,b,g,i,c,I,t,h,W,d,e,B,bk,q,w,o,d1] [2,b5,b2,b1,37154387466,cD,3263361238,b4,cQ,18156397811,3263363243,19330690912,dl,cx,b3,b0,bL],p [f,b,g,i,c,I,t,h,d,bh,B,bk,q,w,o,du,cd] [1,bN,cg,cq,27049964793,5020792048,4455937639,ck,bY,2385150797,12489602476,11297036080,cP,ci,co,cj,cj],p [f,b,g,i,c,I,t,h,W,d,e,B,bk,q,w,o,dt] [6,bb,be,bd,122760190478,cH,9790083714,bc,dW,54469193433,9790089729,57992072736,e9,cy,ba,b9,cp],p [f,b,g,i,c,I,t,h,d,bh,B,bk,q,w,o,bQ,eh] [1,bN,cg,cq,19989322243,5020792048,4455937639,ck,bY,2385150797,12489602476,11297036080,cP,ci,co,cj,cj],p [f,b,g,i,c,t,h,d,bh,B,bk,q,w,o,bQ,dv,bx] [65,1950000000000,78179452715,59568589730,1383250233765,939207681975,1950000006500,696142234255,481386284925,974999902500,320089541520,-413304647015,13562688360,33629812320,10355445092,4393316028,486395993880],p [f,b,g,i,c,I,t,h,W,d,bh,B,q,w,o,fs,d1] [1,bN,cg,cq,21401452753,5020788048,4455939639,ck,11297032080,bY,2385154797,12489604476,cP,ci,co,282425902,282425502],p [f,b,g,i,c,I,t,h,d,bh,B,bk,q,w,o,bQ,cd] [1,bN,cg,cq,19989322243,5020792048,4455937639,ck,bY,2385150797,12489602476,11297036080,cP,ci,co,cj,cj],p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bQ,dw,bx] [70,2100000000000,84193256770,64150788940,1432203042150,1410237822570,2100000007000,569562554225,180129082665,610662812760,439337082240,-445097312170,14605972080,36216720960,13179702112,2196658014,483257383920],p [f,b,g,i,c,y,h,W,e,bj,M,q,w,o,N,dw,cr] [48,1440000000000,57732518928,43989112416,3108924944280,1783414118864,1440000004800,271128641840,542257299720,512126692224,1626772267120,-305209585488,10015523712,24834322944,28183034424,401,27112862580],p [f,b,g,i,c,t,h,d,e,bj,B,M,q,w,o,bQ,cd] [2,b5,b2,b1,50020228582,31505947438,b4,1210839691,20208921363,10041584096,2385132792,dl,cx,b3,b0,cp,cp],p [f,b,g,i,c,y,I,t,h,W,e,M,q,w,o,N,ee] [6,bb,be,bd,155144390382,64768399808,cH,e8,bc,cQ,cb,90376272640,cy,ba,b9,cm,cj],p [f,b,g,i,c,y,t,h,e,bj,M,q,w,o,N,d0,ei] [2,b5,b2,b1,44810838770,29120818656,e6,b4,bq,cD,33891100240,cx,b3,b0,bZ,dg,bL],p [f,b,g,i,c,y,t,h,e,M,q,w,o,N,bR,ef,bx] [10,dm,df,dr,437445849980,126779812680,213386101710,dn,112970270775,263599041680,dc,dj,dp,5871465505,e7,5020915034,100417070820],p [f,b,g,i,c,y,I,h,W,e,M,q,w,o,N,bR,cr] [4,bB,bH,bO,216399808223,148617769722,42677220342,bE,22594084230,e4,135564320840,-25434132124,bJ,bG,2348586202,401,2259405215],p [f,b,g,i,c,y,I,t,h,W,e,M,q,w,o,N,d1] [2,b5,b2,b1,40417768714,6526762496,cD,cW,b4,cQ,bq,dl,cx,b3,b0,bZ,bL]]
@[reducible] def c10:List FQ.C:=[p [f,b,g,i,c,y,t,h,e,bj,M,q,w,o,N,bR,cd] [22,fm,26460737842,20161676524,831830068870,f7,fa,fo,fb,f5,fh,eP,4590448368,11382398016,12917224111,bl,9037622464],p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bR,eg,bx] [10,dm,df,dr,223428492620,226566857710,dn,81366079175,25732726095,87237544680,62762440320,dc,dj,dp,e7,5020915034,100417070820],p [f,b,g,i,c,y,I,h,W,e,M,q,w,o,N,du,cr] [8,f8,9622086488,7331518736,432799708676,fg,85354440684,f9,45188120340,cK,fe,eR,1669253952,4139053824,cZ,401,4518810831],p [f,b,g,i,c,y,I,t,h,e,M,q,w,o,N,bR,cd] [22,fm,26460737842,20161676524,630996419174,f7,f5,fa,fo,fb,fh,eP,4590448368,11382398016,12917224111,bl,9037622464],p [f,b,g,i,c,y,I,t,h,W,e,M,q,w,o,N,dt] [6,bb,be,bd,132550334222,19580287488,cH,e8,bc,dW,cb,e9,cy,ba,b9,cm,cp],p [f,b,g,i,c,y,I,t,h,e,M,q,w,o,N,bR,eh] [22,fm,26460737842,20161676524,630996419174,f7,f5,fa,fo,fb,fh,eP,4590448368,11382398016,12917224111,bl,9037622464],p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bR,dv,bx] [250,7500000000000,300690202750,229109960500,5861862642370,5162079939350,7500000025000,2435825182095,241644949655,2582611819720,1167387805280,-1589633257750,52164186000,129345432000,20710890184,20083660136,2460217620160],p [f,b,g,i,c,y,h,W,e,bj,M,q,w,o,N,dv,cr] [24,720000000000,28866259464,21994556208,1554462456100,891707027352,720000002400,135564328940,271128649860,256063346112,813386117520,-152604792744,5007761856,12417161472,14091517212,401,13556431290],p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bR,dw,bx] [130,3900000000000,156358905430,119137179460,2979884129570,2844950849550,3900000013000,0xf64759e81b,334525439235,1134088080840,815911724160,-826609294030,27125376720,67259624640,13179702112,5020915034,1255212770320],p [f,b,g,i,c,t,h,d,bh,B,bk,q,w,o,bS,ef,bx] [15,fj,18041412165,13746597630,543824942795,48007404825,fk,f2,255440603635,297175707980,382846582400,-95377995465,3129851160,7760725920,1255198012,7217573048,160039591320],p [f,b,g,i,c,y,I,h,W,e,M,q,w,o,N,bS,cr] [4,bB,bH,bO,216399816243,148617789772,42677224352,bE,22594080220,e4,135564328860,-25434132124,bJ,bG,2348586202,401,2259405215],p [f,b,g,i,c,y,I,t,h,e,M,q,w,o,N,bS,cd] [10,dm,df,dr,295289325230,145604093280,eS,112970260750,dn,112970270775,f3,dc,dj,dp,5871465505,1694554212,3953959828],p [f,b,g,i,c,t,h,d,bh,B,bk,q,w,o,bS,eg,bx] [15,fj,18041412165,13746597630,327297751355,264534596265,fk,f2,111089142675,224999977500,94143660480,-95377995465,3129851160,7760725920,1255198012,7217573048,160039591320],p [f,b,g,i,c,I,t,h,d,e,B,bk,q,w,o,bS,cd] [10,dm,df,dr,222487278590,eS,16316806190,dn,90781989055,16316816215,96653454560,f3,dc,dj,dp,1694554212,3953959828],p [f,b,g,i,c,I,t,h,d,e,B,bk,q,w,o,bS,eh] [10,dm,df,dr,222487278590,eS,16316806190,dn,90781989055,16316816215,96653454560,f3,dc,dj,dp,1694554212,3953959828],p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bS,dv,bx] [190,5700000000000,228524554090,174123569980,4314181554950,4254554996850,5700000019000,1834658426245,200218873885,1946216270840,903783444160,-1208121275890,39644781360,98302528320,20710890184,14435146096,2027168156720]]
@[reducible] def c11:List FQ.C:=[p [f,b,g,i,c,t,h,d,e,B,M,q,w,o,bS,dw,bx] [50,1500000000000,60138040550,45821992100,1103021792930,1195594189150,1500000005000,406830395875,128663630475,436187723400,313812201600,-317926651550,10432837200,25869086400,6589851056,1804393262,533465304400],p [f,b,g,i,c,y,I,eO,ej,e,g3,M,d9,q,w,V,bm] [54,1620000000000,64949083794,49487751468,786259942983,3572108935510,2751949964530,6015,1283490739794,90301983522,20334648539,1220079404490,6015,-241687522934,11267464176,1620000005400,27938613312],p [f,b,g,i,c,g4,h,g5,M,d9,bk,ce,cA,dx,ds,fu,bm] [6,bb,be,bd,64391886107,11297026075,bc,cW,78702964925,6015,327990081925,-72042282426,ba,8370183488,2055445163,4722771685,b9],p [f,b,g,i,c,t,h,W,d,e,bj,B,ce,cA,bC,ec,bm] [6,bb,be,bd,eT,43681167954,bc,dd,20578109193,43681173969,eX,24100988496,-60745266346,ba,b8,eY,b9],p [f,b,g,i,c,h,W,e,bj,M,bk,ce,cA,bC,N,ed,bm] [12,360000000000,14433129732,10997278104,249284743127,360000001200,67782144420,135564324930,128031697116,183766289892,222926792928,-76302392362,2503880928,802,7045758606,6778215645,6208580736],p [f,b,g,i,c,I,t,h,W,d,bh,B,ce,cA,bC,bQ,bm] [3,cc,bu,bt,18074829599,20710874184,21840583977,bw,28242586200,cl,1506954351,34644558408,-17192762413,bv,376567336,1129703208,bs],p [f,b,g,i,c,y,t,h,e,bj,M,ce,cA,N,d0,ei,bm] [2,b5,b2,b1,44810838770,29120818656,e6,b4,bq,cD,33891100240,cx,b3,bZ,dg,bL,b0],p [f,b,g,i,c,I,t,h,W,d,e,B,ce,cA,bC,bR,bm] [30,900000000000,36082824330,27493195260,48949588390,455643447600,116732551050,900000003000,440584311120,204563834685,116732581125,222178231200,-156864914690,6259702320,6778215248,6778219248,15521451840],p [f,b,g,i,c,I,t,h,W,d,e,B,ce,cA,bC,bS,bm] [6,bb,be,bd,6965659658,97906908768,26735619834,bc,dd,37523657313,26735625849,41046536616,-32502686146,ba,1129702408,1694554812,b9],p [f,b,g,i,c,t,h,dy,M,d9,bk,cs,cB,dx,ds,fu,bm] [96,2880000000000,115465037856,87978224832,1211022594912,542257251600,2880000009600,542257251600,1439999856000,542257347840,3982574390400,1152676518816,20031047424,292081300858,21590096533,86861373035,49668645888],p [f,b,g,i,c,t,h,W,d,e,bj,B,cs,cB,bC,ec,bm] [6,bb,be,bd,eT,43681167954,bc,dd,20578109193,43681173969,eX,24100988496,60745266346,ba,b8,eY,b9],p [f,b,g,i,c,h,W,e,bj,M,bk,cs,cB,bC,N,ed,bm] [12,360000000000,14433129732,10997278104,249284743127,360000001200,67782144420,135564324930,128031697116,183766289892,222926792928,76302392362,2503880928,802,7045758606,6778215645,6208580736],p [f,b,g,i,c,I,t,h,W,d,bh,B,cs,cB,bC,bQ,bm] [3,cc,bu,bt,18074829599,20710874184,21840583977,bw,28242586200,cl,1506954351,34644558408,17192762413,bv,376567336,1129703208,bs],p [f,b,g,i,c,y,I,t,h,e,M,cs,cB,N,d0,ei,bm] [2,b5,b2,b1,23472226594,29120818656,cD,e6,b4,bq,33891100240,12717066062,b3,bZ,dg,bL,b0],p [f,b,g,i,c,I,t,h,W,d,e,B,cs,cB,bC,bR,bm] [30,900000000000,36082824330,27493195260,48949588390,455643447600,116732551050,900000003000,440584311120,204563834685,116732581125,222178231200,156864914690,6259702320,6778215248,6778219248,15521451840],p [f,b,g,i,c,I,t,h,W,d,e,B,cs,cB,bC,bS,bm] [6,bb,be,bd,6965659658,97906908768,26735619834,bc,dd,37523657313,26735625849,41046536616,32502686146,ba,1129702408,1694554812,b9]]
@[reducible] def c12:List FQ.C:=[p [l,D,A,y,I,j,d,bf,V,x,dz,bT,bU,bV,ct,g6,ek] [3,bu,bt,62886121705,86987179234,bw,5016774189,cc,173967392760,bP,bL,bv,67782186465,bs,81338596161,67782192480,15304995749],p [l,D,r,J,U,j,z,d,e,bD,bf,V,x,q,bz,bU,bX,b6] [3,bu,dq,bp,bp,bw,bl,de,dk,cE,cc,f4,bP,da,bv,bI,bt,bs],p [l,D,A,r,J,U,j,z,d,e,bD,x,q,bz,bU,cu,el,b6] [3,bu,bt,dq,bp,bp,bw,bl,de,dk,cE,bP,da,bv,bI,f4,-90000000000,bs],p [l,D,A,r,J,U,j,z,d,e,bD,x,q,bz,bU,em,en,b6] [3,bu,bt,dq,bp,bp,bw,bl,de,dk,cE,bP,da,bv,bI,-143967360760,bN,bs],p [l,D,A,r,J,U,j,z,d,e,bD,x,q,bz,bU,eo,ep,b6] [3,bu,bt,dq,bp,bp,bw,bl,de,dk,cE,bP,da,bv,bI,83967360760,cc,bs],p [l,A,r,J,U,j,z,d,e,bD,bf,V,x,g7,er,br,b6,bU] [3,bt,dq,bp,bp,bw,bl,de,dk,cE,cc,f4,bP,4007963669,bv,bu,bs,bI],p [l,b,r,J,U,j,z,d,bh,dy,x,bA,dA,bo,g8,g9,dB,fx] [6,bb,200334521541,bF,bF,bc,cI,64259283162,87362305872,111463315401,cR,cO,cE,103193960340,be,bd,ba,b9],p [l,b,D,c,r,J,U,j,z,d,bo,dC,bX,dD,cL,ga,cv,ct] [3,cc,bu,bP,89999985000,bp,bp,bw,bl,cl,51596980170,da,bt,bv,bs,bI,89999959000,cb]]
@[reducible] def c13:List FQ.C:=[p [l,D,A,y,I,bi,j,d,bK,bh,d8,bf,V,x,bT,bV,fy,dE] [4,bH,bO,26609886668,54225818808,ca,bE,cn,ca,36150521856,126526738476,bB,51204026440,92384055860,bJ,bG,72300971692,cU],p [l,D,A,y,I,j,d,bK,e,b7,d8,bf,V,x,bT,bU,bV,ek] [2,b2,b1,15564348950,27112909404,b4,15771257019,b8,5648504035,b8,dY,b5,97902984912,46192027930,b3,36150485846,b0,412568830],p [l,D,A,y,I,bi,dF,j,d,bK,bf,V,x,bT,bV,ct,gc,dE] [4,bH,bO,731544360665,741085049882,bq,271128681860,bE,cn,bq,bB,51204026440,110459298783,bJ,bG,cK,18075242923,cU],p [l,D,A,y,I,bi,dF,j,d,bK,bf,V,x,dz,bT,bV,ct,dE] [48,57732518928,43989112416,0xea44dfe4f2,1391794785539,6015,0xfc82221a08,1440000004800,80268435144,6015,1440000000000,614448317280,0xf57e1ee56f,18075242923,10015523712,24834322944,1301417514516,26248833926],p [l,D,A,bi,dF,j,d,bK,bf,V,x,bT,bV,fz,ct,fy,cv,dE] [76,91409821636,69649427992,58744504004,2187104755812,2280000007600,813950920052,58744504004,2280000000000,972876502360,1728184151936,15857912544,39321011328,27112909404,1717148115780,1482170099764,551815620064,327751999997],p [l,D,A,bi,dF,j,d,bK,bf,V,x,bT,bU,bV,fz,ct,cv,ek] [19,22852455409,17412356998,14686126001,176233664012,570000001900,203487730013,14686126001,570000000000,984304175472,432046037984,3964478136,370542524941,9830252832,6778227351,429287028945,137953905016,10697631236],p [l,D,A,I,j,d,bK,d8,bf,V,x,dz,bT,bU,bV,ct,fA,fB] [2,b2,b1,35570570419,b4,16468935094,1640552371,32063709352,b5,78099681072,45573174685,206284415,b3,26248833926,b0,15599811938,-21143751104,-1640552371],p [l,D,A,y,I,j,bK,ej,d8,bf,V,x,dz,bT,bU,bV,dx,fC] [2,b2,b1,21143751104,35570570419,b4,1640552371,15599811938,32063709352,b5,78099681072,45573174685,206284415,b3,26248833926,b0,16468935094,1640552371],p [l,D,A,c,r,bi,J,U,j,z,d,b7,bf,V,x,gf,bT,cM,bV] [2,b2,b1,cF,cG,cC,bn,bn,b4,b8,bM,ch,b5,79827749592,cJ,1846835585,b3,cX,b0],p [l,D,c,r,bi,J,U,j,z,d,b7,bf,V,x,q,bz,cM,bX,b6] [2,b2,cF,cG,cC,bn,bn,b4,b8,bM,ch,b5,79827749592,cJ,cz,b3,cX,b1,b0],p [l,D,A,c,r,bi,J,U,j,z,d,b7,x,q,bz,cM,cu,el,b6] [2,b2,b1,cF,cG,cC,bn,bn,b4,b8,bM,ch,cJ,cz,b3,cX,79827749592,-60000000000,b0],p [l,D,A,c,r,bi,J,U,j,z,d,b7,x,q,bz,cM,em,en,b6] [2,b2,b1,cF,cG,cC,bn,bn,b4,b8,bM,ch,cJ,cz,b3,cX,-59827749592,20000000000,b0],p [l,D,A,c,r,bi,J,U,j,z,d,b7,x,q,bz,cM,eo,ep,b6] [2,b2,b1,cF,cG,cC,bn,bn,b4,b8,bM,ch,cJ,cz,b3,cX,di,b5,b0],p [l,A,c,r,J,U,j,z,d,bh,b7,bf,V,dG,er,ce,br,b6,cM] [1,cq,21966311157,17142858000,4285715000,4285715000,ck,bL,bY,15977356845,12857137000,bN,39680775765,1165495155,ci,806868277,cg,co,12857137000],p [l,D,A,r,j,d,bK,e,b7,bf,V,x,dG,es,et,er,cs,b6] [2,b2,b1,47699020288,b4,2214815323,b8,19204945731,b8,b5,50203938612,57740588384,24601925392,11548560454,dY,b3,7190789678,b0],p [l,D,A,r,j,d,bK,e,b7,bf,V,x,dG,es,et,gg,o,b6] [2,b2,b1,47699020288,b4,2214815323,b8,19204945731,b8,b5,50203938612,57740588384,24601925392,11548560454,dY,5938849214,b3,b0]]
@[reducible] def c14:List FQ.C:=[p [l,D,A,r,j,d,bK,e,b7,bf,V,x,dG,es,et,d2,bz,b6] [2,b2,b1,47699020288,b4,2214815323,b8,19204945731,b8,b5,50203938612,57740588384,24601925392,11548560454,dY,5938849214,b3,b0],p [l,b,r,J,U,j,z,d,e,bD,V,x,bA,br,dH,fD,dI,gi,cL] [6,bb,dU,bF,bF,bc,cI,dV,e2,e5,167934721520,cR,cO,be,bd,ba,bI,bI,b9],p [l,b,r,J,U,j,z,d,e,bD,V,x,bA,dJ,bX,fE,dI,gj,eu] [6,bb,dU,bF,bF,bc,cI,dV,e2,e5,167934721520,cR,cO,be,bd,ba,bI,bI,b9],p [l,b,r,J,U,j,z,d,e,bD,x,bA,bo,dJ,fF,dB,dI,fG,ev] [6,bb,dU,bF,bF,bc,cI,dV,e2,e5,cR,cO,103193960340,be,bd,ba,bI,bI,b9],p [l,b,A,y,bi,J,U,j,z,d,b7,V,x,gk,bg,ce,br,gm,b6] [2,b5,b1,137572168836,24853456104,e0,e0,b4,b8,bM,ch,45434330968,e3,64016453440,-39916158874,15902066737,b2,b3,b0],p [l,b,D,A,c,r,bi,J,U,j,z,d,b7,V,x,bg,gn,bm,eu] [2,b5,b2,b1,cF,cG,cC,bn,bn,b4,b8,bM,ch,di,cJ,db,cz,b3,b0],p [l,b,c,r,bi,J,U,j,z,d,b7,V,x,bg,go,br,dH,dK,ev] [2,b5,cF,cG,cC,bn,bn,b4,b8,bM,ch,di,cJ,db,cz,b2,b1,b3,b0],p [l,b,D,y,bi,J,U,j,z,d,b7,V,x,bg,dC,bX,dD,cL,gp] [2,b5,b2,137572168836,88869909544,e0,e0,b4,b8,bM,ch,173467237848,e3,-103932612314,15902066737,b1,b3,b0,128032906880],p [l,b,D,c,r,J,U,j,z,ej,V,bg,dC,bX,dD,cL,cv,dx,fC] [2,b5,b2,e3,32887121814,bn,bn,b4,b8,e4,di,db,cz,b1,b3,b0,23849481752,bM,cX],p [l,b,D,r,J,U,j,z,d,V,x,bg,dC,bX,dD,cL,fA,fB,ct] [2,b5,b2,76819744128,bn,bn,b4,b8,bM,di,e3,db,cz,b1,b3,b0,-20083140562,db,e4],p [l,b,A,c,r,j,b7,x,bW,bg,cf,bo,cN,br,o,ew,ey,b6] [42,eV,38490473364,eZ,fi,eW,cT,fl,fp,fd,cT,fc,-504295976982,50515954062,8763583248,18573207885,28874310051,21730032576],p [l,b,A,bi,j,e,V,bW,bg,cf,cN,br,o,N,gq,b6,gr,gs] [2,b5,b1,59999990000,b4,bq,45952224040,8245167574,-23684770262,12105069246,-1420037982,b2,b3,bZ,11579717016,b0,75337223920,b8],p [l,b,A,j,e,x,bg,bo,cN,br,o,N,dL,ez,b6,fI,gu,cv] [62,1860000000000,56819270204,1860000006200,700415678805,1271535283104,1864009455800,4794356501780,-789624860562,74571170282,12936718128,36403086131,1118405772680,74560368312,32077667136,0xef5b5951d2,79079162528,588464530896],p [l,b,A,c,r,j,e,x,bg,bo,cN,br,o,N,dL,b6,fI,gv] [2,b5,b1,29120736624,bB,b4,bq,59999994000,bp,34398002780,-1420037982,b2,b3,bZ,bp,b0,45188116310,b8],p [l,b,A,d7,j,e,bW,bg,eA,bo,cN,br,o,N,eB,eC,cv,b6] [6,bb,bd,20711008240,bc,cb,79079192510,f6,12030,dh,cy,be,ba,cm,32007918264,bl,ff,b9],p [l,b,A,c,y,j,e,x,bW,bg,bo,cN,br,o,N,eD,eE,b6] [2,b5,b1,56485101048,96902947116,b4,bq,f0,56485143060,f1,eU,-24014094142,b2,b3,bZ,cW,b8,b0]]
@[reducible] def c15:List FQ.C:=[p [l,b,D,A,c,r,j,b7,x,bW,bg,cf,bo,d2,dN,ew,ey,b6] [42,eV,50515954062,38490473364,eZ,fi,eW,cT,fl,fp,fd,cT,fc,504295976982,8763583248,18573207885,28874310051,21730032576],p [l,b,D,A,c,y,j,e,x,bg,cf,bo,d2,dN,N,dL,ez,b6] [6,bb,be,bd,79079078504,177738576508,bc,cb,41421740348,45188132330,79079204540,dh,e1,ba,cm,11297048090,bl,b9],p [l,b,D,A,d7,j,e,bW,bg,eA,bo,d2,dN,N,eB,eC,cv,b6] [6,bb,be,bd,20711008240,bc,cb,79079192510,f6,12030,dh,e1,ba,cm,32007918264,bl,ff,b9],p [l,b,D,A,c,y,j,e,x,bW,bg,bo,d2,dN,N,eD,eE,b6] [2,b5,b2,b1,56485101048,96902947116,b4,bq,f0,56485143060,f1,eU,24014094142,b3,bZ,cW,b8,b0],p [l,b,D,A,c,r,j,b7,x,bW,bg,cf,bo,bz,dO,ew,ey,b6] [42,eV,50515954062,38490473364,eZ,fi,eW,cT,fl,fp,fd,cT,fc,8763583248,504295976982,18573207885,28874310051,21730032576],p [l,b,D,A,c,y,j,e,x,bg,cf,bo,bz,dO,N,dL,ez,b6] [6,bb,be,bd,79079078504,177738576508,bc,cb,41421740348,45188132330,79079204540,dh,ba,e1,cm,11297048090,bl,b9],p [l,b,D,A,d7,j,e,bW,bg,eA,bo,bz,dO,N,eB,eC,cv,b6] [6,bb,be,bd,20711008240,bc,cb,79079192510,f6,12030,dh,ba,e1,cm,32007918264,bl,ff,b9],p [l,b,D,A,c,y,j,e,x,bW,bg,bo,bz,dO,N,eD,eE,b6] [2,b5,b2,b1,56485101048,96902947116,b4,bq,f0,56485143060,f1,eU,b3,24014094142,bZ,cW,b8,b0],p [l,D,A,c,r,y,bi,J,U,j,z,d,b7,bg,cf,gw,el,dK,eF] [3,bu,bt,bP,61725786917,11610039919,5680143928,cY,cY,bw,bl,cl,bq,eQ,15493880245,-94951415996,-90000000000,bv,bs],p [l,D,A,c,r,y,bi,J,U,j,z,d,b7,bg,cf,em,en,dK,eF] [3,bu,bt,bP,61725786917,11610039919,5680143928,cY,cY,bw,bl,cl,bq,eQ,15493880245,-64951415996,bN,bv,bs],p [l,D,A,c,r,y,bi,J,U,j,z,d,b7,bg,cf,eo,ep,dK,eF] [3,bu,bt,bP,61725786917,11610039919,5680143928,cY,cY,bw,bl,cl,bq,eQ,15493880245,4951415996,cc,bv,bs]]
@[reducible] def c16:List FQ.C:=[p [l,b,c,r,bi,J,U,j,z,d,b7,V,x,bA,br,dH,fD,cw,gx,cL] [4,bB,ea,eb,dX,cV,cV,bE,ca,cn,dZ,39655499184,dT,24790208392,bH,bO,bJ,cS,cS,bG],p [l,b,c,r,bi,J,U,j,z,d,b7,V,x,bA,dJ,bX,fE,cw,gy,eu] [4,bB,ea,eb,dX,cV,cV,bE,ca,cn,dZ,39655499184,dT,24790208392,bH,bO,bJ,cS,cS,bG],p [l,b,c,r,bi,J,U,j,z,d,b7,V,x,bA,dJ,fF,dB,cw,gz,ev] [4,bB,ea,eb,dX,cV,cV,bE,ca,cn,dZ,39655499184,dT,24790208392,bH,bO,bJ,cS,cS,bG],p [l,b,c,r,t,J,U,j,z,d,bh,b7,x,bA,d3,d4,bo,dB,cw,fx] [3,cc,35236592755,95231917880,25398157405,8476810612,8476810612,bw,bl,cl,8509061043,25430407836,30662340716,8433393332,bu,bt,736164498,bv,6357601959,bs],p [l,r,J,U,j,z,d,e,bD,bf,x,bA,gA,fJ,cu,fK,dP,dI,fG,fL] [6,dU,bF,bF,bc,cI,dV,e2,e5,bb,cR,cO,be,bd,167524463844,b9,ba,64026349073,45102564419,3755821392],p [l,r,J,U,j,z,d,bh,dy,bf,x,bA,dA,fJ,cu,fK,dP,gB,gD,fL] [6,200334521541,bF,bF,bc,cI,64259283162,72339020304,103951672617,bb,cR,cO,cE,bd,167524463844,b9,ba,be,11707219788,3755821392]]
@[reducible] def c17:List FQ.C:=[p [l,c,r,bi,J,U,j,z,d,b7,bf,x,eG,dH,d3,d4,cu,fM,fN,cw,gE] [4,ea,eb,dX,5680151928,5680151928,bE,ca,cn,dZ,bB,dT,12395104196,1563303271,bH,2102456097,159655499184,bG,bJ,11052553165,2503880928],p [l,c,r,gF,J,U,j,z,d,bh,b7,bf,bA,dA,d3,d4,cu,fM,fN,cw,fO] [15,329494667355,241982971500,102584919,62874152342,62874152342,fk,dg,f2,228802727295,189237846540,fj,83557504900,4632749546,18041412165,13746597630,608049006150,7760725920,3129851160,47309461635,9389553480],p [l,c,r,j,z,d,bh,b7,bf,x,bA,eG,d3,d4,cu,fP,dP,fO,gG,cw] [6,105527518502,114628711670,bc,cI,64259283162,62087978790,65884101240,bb,26270348440,-17040455784,21961383080,be,bd,233408565084,b9,ba,12878752765,6670172029,16471025310],p [l,c,r,j,z,d,bh,b7,dy,bf,bA,eG,dA,d3,d4,cu,fP,dP,gH,cw] [3,bP,50746768725,bw,bl,cl,43666320705,32942050620,6311165655,cc,-8520227892,10980691540,6567587110,bu,bt,116704282542,bs,bv,b9,8235512655]]
end _F657_0
private theorem _k0:FQ.allOk 1 _F657_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F657_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F657_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F657_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F657_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F657_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F657_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 16 _F657_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 17 _F657_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _F657_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 17 _F657_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F657_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F657_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _F657_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 18 _F657_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 18 _F657_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 19 _F657_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 20 _F657_0.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x348:MixRules62 .aux 128 ⟨30000003000,30000003000,-29999997000,2840075964,19753986191,-8033693843,2840067964,0,30000000000,30000005000,1129702808,10709880527,-17198993390,30000000100,1202760811,916439842,208656744⟩ 517381728:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w8:=h.q.he.1;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi;have m5:=h.q.hr;have m7:=h.q.hX;have m9:=h.limit;have x0:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q9,y8,o5⟩|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩
   ·exact FQ.g16 _k7 0 m2 w8 m4 m5 x0 w7 w3 un ezr kz kwz q9 y8 o5 j3
   ·exact FQ.g16 _k7 1 m2 w8 m4 m5 w7 w3 un ezr kz kwz q9 y8 o5 j3 y5
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,q7⟩|⟨q0,q7,j4⟩
   ·rcases h.noGPay with q4|⟨q4,q5⟩|q4
    ·exact False.elim (FQ.f8 _k5 0 w8 m0 m1 h.b0 h.so az hz.hw q1 q4)
    ·exact FQ.g17 _k8 0 m2 m3 m7 w8 m0 m1 m5 x0 w6 ezr az hz.hw q1 q9 q7 q5
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩
     ·exact FQ.g17 _k8 1 m2 m3 m7 w8 m0 m1 m5 x0 ezr az hz.hw q1 q9 q7 q4 q8
     ·exact FQ.g17 _k8 2 m2 m3 m7 w8 m5 x0 m9 w3 ut ez ezr q1 q9 q7 q4 q8
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 0 q2 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·exact FQ.g17 _k8 3 m2 m3 m7 w8 x0 w3 un ezr erz hz.hw q1 q9 q7 j8 j2 q6
      ·exact FQ.g17 _k8 4 m2 m3 m7 w8 m0 m1 x0 m9 w6 ut erz q1 q9 q7 q2 q6
      ·exact FQ.g17 _k8 5 m2 m3 m7 w8 m5 x0 m9 w3 un ez ezr q1 q9 q7 q6 j7
      ·exact FQ.g17 _k8 6 m2 m3 m7 w8 x0 w3 ut ez ezr erz hz.hw q1 q9 q7 j8 q6
      ·exact FQ.g17 _k8 7 m2 m3 m7 w8 m5 x0 m9 w3 ut ez ezr hz.hw q1 q9 q7 q6
      ·exact FQ.g17 _k8 8 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr hz.hw q1 q9 q7 q6
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 0 q2 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k8 9 m2 m3 m7 w8 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k8 10 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k8 11 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k8 12 m2 m3 m7 w8 m1 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q3
       ·exact FQ.g17 _k8 13 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k8 14 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k8 15 m2 m3 m7 w8 m5 x0 w3 un ezr hz.hw q1 q9 q7 q6 j7 q3
       ·exact FQ.g17 _k9 0 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 1 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr hz.hw q1 q9 q7 y1
       ·exact FQ.g17 _k9 2 m2 m3 m7 w8 m1 m5 x0 w3 un ezr hz.hw q1 q9 q7 q6 q3
       ·exact FQ.g17 _k9 3 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr hz.hw q1 q9 q7 q3
       ·exact FQ.g17 _k8 14 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
      ·exact FQ.g17 _k9 4 m2 m3 m7 w8 m1 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 q6
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k9 5 m2 m3 m7 w8 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k8 10 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k9 6 m2 m3 m7 w8 m1 m5 x0 m9 w3 un ezr q1 q9 q7 q3 y1
       ·exact FQ.g17 _k9 7 m2 m3 m7 w8 m1 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 q3
       ·exact FQ.g17 _k9 3 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr hz.hw q1 q9 q7 q3
       ·exact FQ.g17 _k8 14 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k9 8 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k9 9 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k8 11 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k9 10 m2 m3 m7 w8 m5 x0 w3 ut ez ezr erz q1 q9 q7 j2 q3
       ·exact FQ.g17 _k8 13 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
     ·exact FQ.g17 _k9 12 m2 m3 m7 w8 m0 m5 x0 ut ez erz q1 q9 q7 q2 j8 j2
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 0 q2 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k9 13 m2 m3 m7 w8 m0 m5 x0 ut erz q1 q9 q7 q2 j2 q6 q3
       ·exact FQ.g17 _k9 14 m2 m3 m7 w8 m0 m1 x0 m9 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 0 m2 m3 m7 w8 m0 m5 x0 ut ez erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k8 13 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k8 14 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 1 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 j7 q3
       ·exact FQ.g17 _k10 2 m2 m3 m7 w8 m0 m1 x0 m9 ut erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 3 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
      ·exact FQ.g17 _k10 5 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q6
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 6 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k10 7 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 3 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 8 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k9 9 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 3 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
     ·rcases h.zero67 with q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k0 0 q2 q6)
      ·exact False.elim (FQ.f3 _k2 0 q8 q6)
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 9 m2 m3 m7 w8 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k10 10 m2 m3 m7 w8 m0 m1 x0 m9 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k8 11 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 11 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k8 13 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k8 14 m2 m3 m7 w8 m0 m5 x0 m9 ut ez erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 12 m2 m3 m7 w8 m5 x0 w3 un ezr hz.hw q1 q9 q7 j2 j7 q3
       ·exact FQ.g17 _k9 0 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 6 m2 m3 m7 w8 m1 m5 x0 m9 w3 un ezr q1 q9 q7 q3 y1
       ·exact FQ.g17 _k10 13 m2 m3 m7 w8 m1 m5 x0 w3 ut ezr hz.hw q1 q9 q7 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
      ·exact FQ.g17 _k10 14 m2 m3 m7 w8 m1 m5 x0 w3 ut ezr hz.hw q1 q9 q7 j2 q6
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k10 15 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k10 7 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 13 m2 m3 m7 w8 m1 m5 x0 w3 ut ezr hz.hw q1 q9 q7 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
      ·rcases h.zero67plus with q3|q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k0 0 q2 q3)
       ·exact False.elim (FQ.f3 _k2 0 q8 q3)
       ·exact FQ.g17 _k11 0 m2 m3 m7 w8 m5 x0 w3 ut ezr erz q1 q9 q7 j2 q6 q3
       ·exact FQ.g17 _k9 9 m2 m3 m7 w8 m0 x0 m9 ut ez erz q1 q9 q7 q2 q6 q3
       ·exact FQ.g17 _k9 15 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 y1
       ·exact FQ.g17 _k10 11 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q7 q2 j2 q3
       ·exact FQ.g17 _k10 4 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
       ·exact FQ.g17 _k9 11 m2 m3 m7 w8 m0 m1 m5 x0 m9 ut erz q1 q9 q7 q2 q3
   ·exact FQ.g17 _k11 1 m2 m3 m7 w8 m0 m1 w6 um ut rb erz az q1 q9 q7 j4
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f8 _k5 1 w8 m0 m1 h.b0 h.so az hz.hw q1 q0)
   ·rcases h.cash67 with q4|⟨q4,q5⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q4)
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 2 m2 m3 m7 w8 h.q.ha x0 av erz az hz.hw q1 q9 q0 q7 q5 q8
   ·rcases h.zeros60 with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k0 1 q4 q2)
     ·rcases fee73 with ⟨q6,j7⟩
      ·exact FQ.g17 _k11 2 m2 m3 m7 w8 h.q.ha x0 av erz az hz.hw q1 q9 q4 q5 q8 j7
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 3 m2 m3 m7 w8 m5 x0 m9 w3 ut ez ezr q1 q9 q0 q5 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 4 m2 m3 m7 w8 x0 m9 ut ez erz hz.hw q1 q9 q0 q4 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 5 m2 m3 m7 w8 m1 m5 x0 m9 w3 un ezr q1 q9 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 6 m2 m3 m7 w8 m0 m5 x0 ut ez erz q1 q9 q4 j5 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 7 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr q1 q9 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 8 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr q1 q9 q0 j6 q8
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f8 _k5 2 w8 m0 m1 h.b0 h.so az hz.hw q1 q0)
   ·rcases h.cash67 with q4|⟨q4,q5⟩
    ·exact False.elim (FQ.f1 _k0 1 q0 q4)
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 9 m2 m3 m7 w8 m5 x0 ur erz az hz.hw q1 q9 q0 q7 q5 q8
   ·rcases h.zeros60 with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k0 1 q4 q2)
     ·rcases fee73 with ⟨q6,j7⟩
      ·exact FQ.g17 _k11 9 m2 m3 m7 w8 m5 x0 ur erz az hz.hw q1 q9 q4 q5 q8 j7
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 10 m2 m3 m7 w8 m5 x0 m9 w3 ut ez ezr q1 q9 q0 q5 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 11 m2 m3 m7 w8 x0 m9 ut ez erz hz.hw q1 q9 q0 q4 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 12 m2 m3 m7 w8 m1 m5 x0 m9 w3 un ezr q1 q9 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 13 m2 m3 m7 w8 m0 m1 m5 x0 ut erz q1 q9 q4 j5 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 14 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr q1 q9 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g17 _k11 15 m2 m3 m7 w8 m1 m5 x0 m9 w3 ut ezr q1 q9 q0 j6 q8
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q0,q7,j4⟩|⟨q0,q7,j4⟩|⟨q0,q7⟩
   ·rcases h.neg hz with q4|⟨q4,q5⟩
    ·exact FQ.g16 _k7 2 m2 m3 h.q.he.2 m4 x0 w7 w3 ut uk kz q1 q9 q7 j4 q4
    ·exact FQ.g16 _k7 3 m2 m3 h.q.he.2 m4 x0 w7 ut uv ez q1 q9 q7 j4 q4 q5
   ·exact FQ.g16 _k7 4 m2 m3 m7 m4 m1 w7 ut uv ez kz kwz q1 q9 q7 j4
   ·exact FQ.g16 _k7 5 m2 m3 m7 m4 m1 x0 w7 ut uv ez kz kwz q9 q0 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w8:=h.q.he.1;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m3:=h.q.hL;have m4:=h.q.hi;have m6:=h.q.ha;have m7:=h.q.hX;have x0:=h.cz;have x2:=h.b0;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8⟩|⟨q1,q9,y8⟩|⟨q1,q9⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q4,q5⟩
    ·rcases step53 p (5069) with q2|q2
     ·rcases step53 w (-1286) with q6|q6
      ·exact False.elim (FQ.f7 _k4 0 m0 m1 m6 h.q.hK w6 ie q2 q6)
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q3|q3
       ·exact FQ.g18 _k13 0 m3 m7 m0 m1 m6 x0 w3 w6 un uk cm hg ie q9 q5 q6 q3
       ·exact FQ.g18 _k13 1 m3 m7 m0 m1 x0 w3 w6 ut av uk cm hg ie q9 q0 q5 q3
     ·rcases h.uCases with q6|⟨q6,j7,j9,y6,o6⟩
      ·rcases step53 w (-1286) with q3|q3
       ·rcases step53 p (5073) with j0|j0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y0|y0
         ·exact FQ.g18 _k13 2 m3 m7 m0 m1 m6 h.q.hK x0 w3 w6 cm hg ie q9 q5 q6 j0 y0
         ·exact False.elim (FQ.f9 _k6 0 m0 m1 m6 w6 hg ie q0 q3 j0 y0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y0|y0
         ·exact FQ.g18 _k13 3 m3 m7 m0 m1 m6 h.q.hK x0 w3 w6 cm hg ie lf q9 q5 q6 y0
         ·exact FQ.g17 _k12 0 m3 m7 m0 m1 x0 w3 cm hg ie lf q9 q0 q5 q6 q3 y0
       ·rcases h.vCases with j0|⟨j0,y4,t6,t7,t8,t9⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y0|y0
         ·exact FQ.g18 _k13 4 m3 m7 m6 h.q.hK x0 w3 w6 cm hg ie q9 q5 q2 q6 q3 j0 y0
         ·exact FQ.g18 _k13 5 m3 m7 m6 h.q.hK x0 w3 w6 cm hg ie q9 q0 q5 q2 q6 j0 y0
        ·exact FQ.g18 _k13 6 m3 m7 m1 x0 w3 w6 uk cm hg ie lf q9 q0 q5 q6 j0 y4
      ·exact FQ.g18 _k13 7 m3 m7 m0 m1 x0 w6 um uk cm hg ie lf q9 q0 q5 j7 j9
   ·rcases fee73 with ⟨q4,q5⟩
    ·exact FQ.g18 _k13 8 m3 m7 w8 m4 m6 x2 x3 x0 w7 w3 av cm hg ie q1 q9 q0 q5
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q4|q4
    ·rcases fee73 with ⟨q2,q8,j8⟩
     ·exact FQ.g17 _k12 1 m3 m4 x2 x3 x0 w7 w3 ut uv cm hg ie q1 q9 q0 q4 j8
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k0 2 q4 q2)
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g17 _k12 2 m3 m7 m4 x2 x3 x0 w7 w3 ut uv ie q1 q9 q0 q4 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g17 _k12 3 m3 m7 m4 x2 x3 x0 w7 w3 ut uv ie q1 q9 q0 q2 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g17 _k12 4 m3 m7 m4 x2 x3 x0 w7 w3 ut uv ie q1 q9 q0 q2 q8 j9
   ·rcases h.far1 hg more q1 with q4|q4
    ·rcases fee73 with ⟨q2,q8,j8⟩
     ·exact FQ.g18 _k13 9 m3 w8 m4 m6 x2 x3 x0 w7 w3 av cm hg ie q1 q9 q0 q4 j8
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k0 2 q4 q2)
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g18 _k13 10 m3 m7 w8 m4 m6 x2 x3 x0 w7 w3 av ie q1 q9 q0 q4 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g18 _k13 11 m3 m7 w8 m4 m6 x2 x3 x0 w7 w3 av ie q1 q9 q0 q2 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g18 _k13 12 m3 m7 w8 m4 m6 x2 x3 x0 w7 w3 av ie q1 q9 q0 q2 q8 j9
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f3 _k2 1 q1 q0)
   ·rcases fee73 with ⟨q4,q5,j5⟩|⟨q4,q5⟩
    ·rcases hf with q2|q2
     ·exact FQ.g17 _k12 5 m7 m4 x2 x3 x0 w7 w3 ut uv cm hg ie q1 y8 q7 j5 q2
     ·exact FQ.g18 _k13 13 m7 w8 m4 x2 x3 x0 w7 w3 un av cm hg gr y8 q0 q7 j5 q2
    ·exact False.elim (FQ.f3 _k2 2 q0 q4)
   ·rcases fee73 with ⟨q4,q5,j5⟩|⟨q4,q5⟩
    ·exact False.elim (FQ.f3 _k2 3 q0 q4)
    ·exact FQ.g18 _k13 14 m3 m7 m4 x0 w3 w6 ut av cm hg ie gr her hw y8 q0 q5
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,q7⟩
   ·exact FQ.g18 _k13 15 m3 m7 m4 x0 w3 w6 ut av cm hg ie gr her hw q1 y8 q7
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,q7⟩
   ·exact FQ.g18 _k14 0 m3 m7 m4 x0 w3 w6 ut av cm hg ie gr her hw q1 q9 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w7:=h.pay.pos;have w8:=h.q.he.1;have m2:=h.q.hc;have m4:=h.q.hi;have x0:=h.cz;have x2:=h.b0;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8⟩:=mixCell
     exact FQ.g19 _k16 0 m2 w8 m4 h.q.ha x2 x3 x0 w7 w3 av hg ie hk hL hX wax1 q0 q2 q8
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7⟩:=mixCell
      exact FQ.g18 _k14 1 m2 m4 x2 x3 x0 w7 w3 ut uv hg ie hk hL hX wax1 q0 q6 j7
     ·have q2:=q0
      obtain ⟨q6,j7⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8,j2⟩:=mixCell
     exact FQ.g19 _k16 1 m2 w8 m4 h.q.ha x2 x3 x0 w7 w3 av hg ie hk wax1 wax2 wax3 q0 q2 j2
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact FQ.g18 _k14 2 m2 m4 x2 x3 x0 w7 w3 ut uv hg ie hk wax1 wax2 wax3 q0 q6 y6
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8,j2⟩:=mixCell
     exact FQ.g19 _k16 2 m2 w8 m4 h.q.ha x2 x3 x0 w7 w3 av hg ie hk wax1 wax2 wax3 q0 q2 j2
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact FQ.g18 _k14 3 m2 m4 x2 x3 x0 w7 w3 ut uv ie hk j1 wax1 wax2 wax3 q0 q4 y6
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8⟩:=mixCell
     exact FQ.g19 _k16 3 m2 w8 m4 h.q.hr x2 x3 x0 w7 w3 un av ie hk lmu xmu j1 wax2 q0 j8
    ·have q4:=q0
     obtain ⟨q2,q8,j8⟩:=mixCell
     exact FQ.g17 _k12 6 m2 m4 x2 x3 x0 w7 w3 un ur ie hk rv j1 wax0 wax1 wax2 j8
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·rcases nu with q4|q4
    ·exact FQ.g20 _k17 0 w8 m4 h.q.ha x2 x3 x0 w7 w3 av cm ie hs hX lmu2 xmu2 j1 y2 y q0 q4
    ·exact FQ.g20 _k17 1 w8 m4 h.q.hs x2 x3 x0 w7 w3 un av cm hk rv lmu2 xmu2 j1 y2 y q0 q4
   ·rcases nearDiv53 nuq2 with q4|⟨q4,q5⟩
    ·rcases nu with q2|q2
     ·exact FQ.g20 _k17 2 w8 m4 x0 w7 w3 un av cm ie hk hs lmu xmu j1 y2 y q0 q4 q2
     ·exact FQ.g19 _k16 4 m4 x2 x3 x0 w7 w3 ut uv cm ie hk lmu2 xmu2 j1 y2 y q0 q4 q2
    ·rcases nu with q2|q2
     ·exact FQ.g20 _k17 3 w8 m4 x0 w7 w3 un av ur cm hk hs rv lmu xmu j1 y2 y q5 q2
     ·exact FQ.g19 _k16 5 m4 x2 x3 x0 w7 w3 un ur cm ie hk rv xmu2 j1 y2 y q4 q5 q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w7:=h.pay.pos;have w8:=h.q.he.1;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi;have m6:=h.q.ha;have m7:=h.q.hX;have x0:=h.cz;have x2:=h.b0;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,y3⟩|⟨j1,y3⟩|⟨j1,y3⟩
  ·have both73:=mainBands73 (by decide) (one j1) (mainY j1) (mainY j1)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k5 3 m0 m1 m6 x2 x3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k5 4 m0 m1 m6 x2 x3 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q0,q7,j4⟩
    ·exact FQ.g18 _k14 4 m2 m7 m0 m6 x2 x3 x0 w7 w3 av hg ie hw high.eq wax0 wax1 wax2 j4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k14 5 m2 m3 m7 w8 m4 m6 x2 x3 x0 w7 w3 av hg ie high.eq wax0 wax1 q7
   ·rcases fee73 with ⟨q0,q7,j4,j3⟩
    ·exact FQ.g18 _k14 6 m2 w8 m4 m6 x2 x3 x0 w7 w3 av hg ie high.eq wax0 wax1 wax2 wax3 j3
   ·rcases fee73 with ⟨q0,q7,j4⟩
    ·rcases step53 r (89) with q4|q4
     ·exact FQ.g18 _k14 7 m2 m3 m0 m6 x2 x3 x0 w7 w3 av hg ie high.eq wax0 wax1 wax2 j4 q4
     ·rcases h.vCases with q2|⟨q2,q8,j8,j2,o7,o2⟩
      ·rcases h.uCases with q6|⟨q6,j7,j9,y6,o6⟩
       ·exact FQ.g17 _k12 7 m2 m3 w8 m4 x2 x3 x0 w7 w3 j1 wax0 wax1 wax2 j4 q4 q2 q6
       ·exact FQ.g18 _k14 8 m2 m3 w8 m4 x2 x3 x0 w7 um hg high.eq wax0 wax1 wax2 j4 q2 j7 j9
      ·exact FQ.g18 _k14 9 m2 m3 m4 x2 x3 x0 w7 w3 hg ie high.eq wax0 wax1 wax2 j4 q2 q8 o2
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
    ·rcases h.cash67 with q4|⟨q4,q5⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q4)
     ·rcases fee73 with ⟨q2,q8,j8,_⟩
      ·exact FQ.g18 _k14 10 m2 m7 w8 m4 x0 av ie lm high.eq high.w2 j1 wax0 wax1 wax2 q7 q5 j8
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with q2|q2
      ·rcases step53 p (373) with q6|q6
       ·exact False.elim (FQ.f9 _k6 1 w9 m0 m1 high.eq j1 wax0 q7 j3 q2 q6)
       ·exact FQ.g18 _k14 11 m2 m7 m6 x0 ut hg lm high.eq high.w2 wax0 wax1 wax2 q0 j4 j5 q2 q6
      ·rcases step53 p (399) with q6|q6
       ·rcases h.vCases with q3|⟨q3,y1,o8,t2,t3,w0⟩
        ·exact FQ.g18 _k14 12 m2 m7 x0 ut ie high.eq j1 wax0 wax1 wax2 q0 q7 j3 j5 q2 q6 q3
        ·exact False.elim (FQ.f9 _k6 2 m1 ie high.eq j1 wax0 j3 q2 q6 q3 y1)
       ·exact FQ.g18 _k14 13 m2 m7 w8 m4 x0 ut ie high.eq j1 wax0 wax1 wax2 q0 q7 j5 q2 q6
    ·rcases h.vCases with q4|⟨q4,q5,j5,j6,o3,t0⟩
     ·rcases fee73 with ⟨q2,q8,j8,_⟩
      ·exact FQ.g18 _k14 14 m2 m7 w9 x0 ut lm high.eq high.w5 j1 wax0 wax1 wax2 q0 q7 j3 q4 j8
     ·exact False.elim (FQ.f6 _k3 0 w9 m4 high.w2 j4 q4 q5)
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·exact FQ.g18 _k14 15 m2 m7 w8 m0 x0 ut ie lm high.eq j1 wax0 wax1 wax2 q0 q7 j3 j5
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·exact FQ.g18 _k14 15 m2 m7 w8 m0 x0 ut ie lm high.eq j1 wax0 wax1 wax2 q0 q7 j3 j5
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
     ·rcases h.cash67 with q4|⟨q4,q5⟩
      ·exact False.elim (FQ.f1 _k0 1 q0 q4)
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g18 _k15 0 m2 m3 m7 w8 m4 x0 av ie lm high.eq high.w2 j1 wax0 y7 q7 q5 q8
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 1 m2 m3 m7 w8 m0 x0 ut ie high.eq high.w2 j1 wax0 y7 q0 q7 j3 q5
     ·rcases h.vCases with q4|⟨q4,q5,j5,j6,o3,t0⟩
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g18 _k15 2 m2 m3 m7 w9 x0 ut lm high.eq high.w5 j1 wax0 y7 q0 q7 j3 q4 q8
      ·exact False.elim (FQ.f6 _k3 0 w9 m4 high.w2 j4 q4 q5)
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 3 m2 m3 m7 w8 m0 x0 ut ie lm high.eq j1 wax0 y7 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 3 m2 m3 m7 w8 m0 x0 ut ie lm high.eq j1 wax0 y7 q0 q7 j3 q5
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
     ·rcases h.cash67 with q4|⟨q4,q5⟩
      ·exact False.elim (FQ.f1 _k0 1 q0 q4)
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g18 _k15 4 m2 m3 m7 w8 m4 x0 av ie lm high.eq high.w2 j1 wax1 ge8 q7 q5 q8
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 5 m2 m3 m7 w8 m0 x0 ut ie high.eq high.w2 j1 wax1 ge8 q0 q7 j3 q5
     ·rcases h.vCases with q4|⟨q4,q5,j5,j6,o3,t0⟩
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g18 _k15 6 m2 m3 m7 w9 x0 ut lm high.eq high.w5 j1 wax1 ge8 q0 q7 j3 q4 q8
      ·exact False.elim (FQ.f6 _k3 0 w9 m4 high.w2 j4 q4 q5)
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 7 m2 m3 m7 w8 m0 x0 ut ie lm high.eq j1 wax1 ge8 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g18 _k15 7 m2 m3 m7 w8 m0 x0 ut ie lm high.eq j1 wax1 ge8 q0 q7 j3 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k15 8 m3 m7 w8 m4 m0 m6 x2 x3 x0 w7 w3 av high.eq high.w2 j1 y3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k15 9 m3 m7 w8 m4 m0 m6 x2 x3 x0 w7 w3 av high.eq high.w2 j1 y3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k15 10 m3 m7 w8 m4 m0 m6 x2 x3 x0 w7 w3 av high.eq high.w2 j1 y3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x348
section ProofsLocalPay72PriceProofG12863x311
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gD:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def gE:=m 4 (a (s v3 v4) v7)
def gF:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def gG:=a (a (a (a (a (a (a (m 25037099071 (s v0 v1)) (m 3000 v1)) (m (-29999997000) v2)) (m 4483480467 v3)) (m 17221138210 (s v4 v5))) (m (-21704602677) v6)) (m (-3651019766) (s v7 v5))) (m 544725284 v8)
def gH:=m 2 (k 128)
def gI:=s (m 8 v3) (m 4 v7)
def gJ:=a (a gD (k 21)) (m 15 v14)
def gK:=a (a gD (k 31)) (m 15 v14)
def gL:=s v10 (m 2 v5)
def gM:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def gN:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def gO:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def gP:=m 4 (a (s v4 v7) v5)
def gQ:=s (a (m 3 v6) v2) (m 2 v0)
def gR:=s (s (s (a (m 5 (a (a gI v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def gS:=m 3 (k 128)
def gT:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def gU:=m 4 (a (s v0 v1) v2)
def gV:=m (-2) (k 128)
def gW:=s (s gI (k 34)) (m 31 v0)
def gX:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def gY:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def gZ:=m (-6) (k 128)
def h0:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def h1:=m 2 v11
def h2:=m 2 (a (k 84) z1)
def eo:=L v0 z0
def ep:=L (k 2) v0
def fE:=L gH v0
def gb:=E v0 (k 128)
def e4:=L (k 128) v0
def e5:=L (m 4 v0) v1
def gv:=L v1 (k 128)
def gA:=L v1 gH
def gB:=L v1 gS
def dm:=L v0 z1
def f3:=L (a (k 89) z1) v1
def f7:=L (s v1 v0) (m 2 (k 44))
def bd:=L z0 v0
def fb:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def fg:=L v1 z0
def fh:=L (a (s v0 (m 2 v1)) z1) v2
def fk:=L v2 (s v0 (m 2 v1))
def fo:=L gH gU
def fs:=L gU (k 128)
def eD:=E gU gH
def eF:=L gS gU
def fK:=E v1 (s (a (m 2 v2) v0) v3)
def fO:=E v2 gH
def fS:=L z0 (s (a (s (m 2 v3) v1) v4) v0)
def fX:=L h2 (s v3 v4)
def g6:=L v3 (k 170)
def ch:=L z0 v1
def g8:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def g9:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def ga:=E v4 z1
def gc:=E v5 z1
def cX:=L (a v2 v1) z1
def cD:=L z0 v3
def gd:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gf:=E v5 gH
def gg:=L (s v4 v0) (m 2 (k 84))
def gh:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def e3:=E v4 gH
def gi:=L (k 3) v5
def gj:=L (s v3 v0) (m 2 (k 85))
def gk:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def gl:=L (a v2 v0) v5
def gm:=E (m 4 (a (s v3 v6) v4)) (m 5 (k 128))
def gn:=L (a (k 89) z1) v6
def bw:=L v5 z0
def go:=L v3 (k 83)
def eS:=L (a v1 v0) v2
def eT:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def eU:=E v6 (s (a (m 2 v4) v5) v3)
def gp:=L h2 (s v3 v2)
def gq:=L (a (k 341) z1) v6
def e6:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def e7:=L (s (m 2 v5) (m 2 v2)) v6
def e8:=L v5 (a v7 v2)
def gr:=E gP (k 128)
def e9:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gs:=E gP gH
def gu:=L gS gP
def ea:=L (a v1 v0) z1
def d:=L z0 v2
def eV:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eW:=L (k 128) v6
def eX:=L (a v7 z1) v5
def eY:=E v5 (s (a (m 2 v6) v2) v7)
def gw:=E gP (m 0 (k 128))
def gx:=E gP (m 1 (k 128))
def gy:=L (m 11 (k 128)) (m 4 (a (s v7 v3) v6))
def gz:=L v7 (k 180)
def i:=T (a (a (a (a (a gG (m 599030425 v9)) (m 873060253 v10)) (m 8197469427 v11)) (m 967888010 v12)) (m 912754946 v13)) z0
def c:=L z0 v8
def e:=L (a v0 v2) z1
def b:=L v1 v0
def l:=L z0 v11
def o:=L z0 v9
def cE:=L v5 (a v3 v0)
def V:=L (a (a v6 v0) v2) z1
def b2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bH:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def b8:=L z0 v13
def eb:=L (k 2) v10
def gC:=L gL (m 4 z0)
def y:=L z0 v4
def U:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def b9:=L z0 v5
def ec:=L (m 4 (a z0 z1)) gL
def eZ:=L v3 (n z1)
def ct:=L v6 v4
def ed:=L (a (n z1) z1) v3
def f0:=L v4 z0
def b0:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def f1:=L (a z0 z1) v4
def h:=L (m 2 v5) v10
def t:=L v10 z0
def x:=L z0 v10
def bx:=L v6 z1
def bb:=L (k 128) v11
def dn:=L (m 0 (k 128)) v13
def r:=L (n (k 128)) v12
def f2:=L (s (m 5 gW) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def D:=E gE (k 128)
def bS:=L (a v2 v5) z1
def dQ:=L (m 2 v2) (a v3 v0)
def dR:=L z0 (a (a v3 v7) v0)
def er:=L gE (n (k 128))
def f4:=L gV v13
def f5:=L gE gV
def f6:=L (a gZ (m 1 gE)) v13
def dS:=L (a (s v14 (m 2 v7)) z1) v3
def cs:=L (a v4 (m 2 v7)) (m 2 v14)
def bT:=L (s gF (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bU:=L (s gF (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bj:=L v14 (a (a (m 2 v4) v0) z1)
def b4:=L (m (-3) (k 128)) v13
def dT:=L v3 (s v14 (m 2 v7))
def b7:=L z0 v6
def dU:=L (s gF (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bK:=L v14 z1
def es:=L z0 (a gJ h0)
def dV:=L z0 (a gJ gX)
def da:=L z0 (a gJ gT)
def f8:=L z0 (a (m 6 gJ) gN)
def f9:=L z0 (a (m 12 gJ) gO)
def db:=L (s gF (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dW:=L z0 (a gJ gY)
def cO:=L v7 (a v4 v0)
def dX:=L (s gF (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def et:=L z0 (a gK h0)
def fa:=L z0 (a gK gX)
def eu:=L z0 (a gK gT)
def ev:=L z0 (a (m 6 gK) gN)
def ew:=L z0 (a (m 12 gK) gO)
def fc:=L z0 (a gK gY)
def ey:=L (a v2 (m 3 v5)) v14
def cx:=L (s (a (a (s (m 5 (a (a gI v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fd:=L gL (m 4 (k 66))
def fe:=L z0 v14
def dc:=L (a (a gW v14) v6) v9
def ff:=L (m 4 (a (k 66) z1)) gL
def dd:=L (s (m 2 v7) (m 2 v0)) v14
def bV:=E gE gH
def br:=L gZ v13
def cf:=L (s (a (s (m 5 (a (a gI v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bW:=L gS gE
def g:=T (a (a (a (a (a (a (a gG (m 30000005000 v6)) (m 599030425 v9)) (m 873060253 v10)) (m (-9348075716) v11)) (m 8197469427 v12)) (m 967888010 v13)) (m 912754946 v14)) z0
def q:=L (n (k 128)) v13
def bL:=L v5 z1
def bM:=L (s v11 (k 128)) v8
def j:=L (a v0 v2) v6
def cP:=L (s h1 v0) v4
def be:=L gZ v14
def de:=L gH v11
def bo:=E v8 v11
def cQ:=E v11 gS
def cR:=L h1 (m 3 v8)
def dY:=L (m 4 (k 128)) v11
def dZ:=L (m 4 (k 128)) v8
def fi:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def df:=L v11 v4
def fj:=L gH gE
def ez:=L (m 2 v5) (a v4 v0)
def eA:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fl:=L (m 2 v2) v4
def bf:=E v11 (k 128)
def fm:=L (m 4 (k 128)) v13
def eB:=L (m 6 (k 128)) v14
def bX:=E gE (m 5 (k 128))
def bB:=L (m 0 (k 128)) v14
def bG:=L v2 z0
def cS:=L (a z0 z1) v6
def fp:=L (m 2 (a (k 44) z1)) (s v4 v6)
def bv:=L (a (a gW v15) v6) v9
def b1:=L (a v2 (m 3 v5)) v15
def eC:=L (a gZ (m 1 gE)) v14
def bg:=L z0 v15
def fq:=L gE z0
def cT:=L (a h1 v15) (a v7 v4)
def e0:=L (a (k 128) v6) v4
def e1:=L v7 v4
def fr:=L (m 5 (k 128)) gE
def cU:=L (m 7 (k 128)) gE
def cg:=E v3 (s v4 v7)
def dg:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def ft:=L v15 (k 128)
def dh:=L (m (-4) (k 128)) v14
def di:=L gH v13
def fu:=L v15 gH
def fv:=L v15 (s (m 4 v11) (k 128))
def fw:=L (a v6 v5) (a v4 v0)
def fx:=L (s v15 (k 128)) v13
def fy:=L (a gV (m 2 v15)) v14
def bY:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fz:=L (a v4 z1) v7
def w:=E v7 (s (a h1 v15) v4)
def eE:=E gE gS
def fA:=L (s v4 v6) (m 2 (k 57))
def fB:=L (m 2 (a (k 57) z1)) (s v4 v6)
def fC:=E gE (m 4 (k 128))
def bh:=L gV v14
def fD:=L v4 (k 89)
def eG:=L (a (k 89) z1) v4
def fF:=L v15 z0
def e2:=L (a z0 z1) v15
def fG:=L (a (k 83) z1) v3
def fH:=L v15 z1
def fI:=L (k 2) v15
def fJ:=L gM gQ
def eH:=L (k 3) v15
def eI:=E v2 z1
def eJ:=E v15 z1
def ba:=G (m 2 (s (m 3 v4) h1)) (a (m 3 (s v15 v0)) v6)
def bA:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cy:=E gE (m 6 (k 128))
def bZ:=L (s (a (a (s (m 5 (a (a gI v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cz:=L (m (-3) (k 128)) v14
def fL:=L gL (m 4 (k 46))
def fM:=L (m 4 (a (k 46) z1)) gL
def dj:=L gQ gM
def cA:=L (s gR (m 20 gM)) (m 2 v9)
def fN:=L v9 (k 373)
def fP:=L (a (k 373) z1) v9
def dk:=L (k 2) gQ
def dl:=L (s gR (m 20 gQ)) (m 2 v9)
def cB:=L gM z0
def cC:=L (s (s (a (m 5 (a (a gI v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cV:=L (m 8 (k 128)) gE
def bs:=E v11 gH
def fQ:=L gE (m 9 (k 128))
def fR:=E gE (m 10 (k 128))
def bC:=L (m 11 (k 128)) gE
def eK:=L gL (m 4 (k 23))
def eL:=L v7 (k 341)
def fT:=L (a (k 341) z1) v7
def eM:=L (m 4 (a (k 23) z1)) gL
def eN:=L v6 z0
def eO:=L h2 (s v4 v6)
def fU:=L gL (m 4 (k 24))
def fV:=L (a (k 180) z1) v3
def fW:=L (m 2 (a (k 85) z1)) (s v4 v6)
def eP:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def fY:=L v9 (k 158)
def eQ:=L (a (k 170) z1) v4
def fZ:=L (a (k 158) z1) v9
def g0:=L gE (m 15 (k 128))
def g1:=E gE (m 16 (k 128))
def g2:=L (m 17 (k 128)) gE
def cW:=L (m 4 (s (s (a v15 h1) v7) v4)) v16
def g3:=L v16 (k 128)
def g4:=L v16 gH
def g5:=L v16 gS
def eR:=L (s v16 (k 128)) v13
def g7:=L (a gV (m 2 v16)) v14
def z:Int:=10953059352
def A:Int:=98369633124
def B:Int:=11614656120
def I:Int:=2178901136
def J:Int:=32789877708
def M:Int:=3651019784
def N:Int:=3871552040
def W:Int:=100148384284
def b3:Int:=7188365100
def b5:Int:=6536703408
def b6:Int:=10476723036
def bc:Int:=54280473776
def bi:Int:=27140236888
def bk:Int:=300445152852
def bl:Int:=1198060850
def bm:Int:=2396121700
def bn:Int:=3594182550
def bp:Int:=23647995876
def bq:Int:=81420710664
def bt:=-16464088967
def bu:Int:=70943987628
def bz:Int:=599030425
def bD:Int:=123963786080
def bE:Int:=3492241012
def bF:Int:=43682906892
def bI:Int:=5807328060
def bJ:Int:=873060253
def bN:Int:=118798370132
def bO:Int:=11980608500
def bP:Int:=3268351704
def bQ:Int:=49184816562
def bR:Int:=5476529676
def ca:=-6536703408
def cb:Int:=228831267468
def cc:Int:=5238361518
def cd:Int:=62947179580
def ce:Int:=71613885384
def ci:Int:=143227734768
def cj:Int:=16269000466
def ck:Int:=22356501291
def cl:Int:=30319256776
def cm:Int:=32538000932
def cn:Int:=544725284
def co:Int:=8197469427
def cp:Int:=912754946
def cq:Int:=967888010
def cr:Int:=99544827876
def cu:Int:=25037096071
def cv:Int:=29306913339
def cw:Int:=90957770328
def cF:Int:=122844844864
def cG:Int:=141887975256
def cH:Int:=224963207984
def cI:Int:=2818559065
def cJ:Int:=465845291052
def cK:Int:=48844855565
def cL:Int:=49392266901
def cM:Int:=60345326199
def cN:Int:=619873679124
def cY:Int:=104421651932
def cZ:Int:=117227653356
def d0:Int:=122278398120
def d1:Int:=135758034996
def d2:Int:=195379422260
def d3:Int:=260381698904
def d4:Int:=267907151920
def d5:Int:=33181609292
def d6:Int:=35941825500
def d7:Int:=68479826432
def d8:Int:=85334092401
def d9:Int:=8576783932
def dp:=-117227653356
def dq:=-2178901136
def dr:=-39075884452
def ds:Int:=12348344026
def dt:Int:=128815101528
def du:Int:=129118339984
def dv:Int:=160910560248
def dw:Int:=1634175852
def dx:Int:=16464088967
def dy:Int:=17970912750
def dz:Int:=183680468996
def dA:Int:=185148360576
def dB:Int:=19264272688
def dC:Int:=24592408281
def dD:Int:=2738264838
def dE:Int:=27930978492
def dF:Int:=2903664030
def dG:Int:=30607427852
def dH:Int:=452071434904
def dI:Int:=5637118130
def dJ:Int:=61291461332
def dK:Int:=6358039776
def dL:Int:=703000410188
def dM:Int:=75111288213
def dN:Int:=8134500233
def dO:Int:=89426005164
def dP:Int:=9836412517
def ee:=-164640889670
def ef:Int:=0xe92d16b518
def eg:Int:=130227616062
def eh:Int:=133953575960
def ei:Int:=150222576426
def ej:Int:=162841421328
def ek:Int:=163949388540
def el:Int:=283384998764
def em:Int:=327898777080
def en:Int:=500741921420
@[reducible] def c0:List FQ.C:=[p [eo,ep] [1,1],p [ep,eo] [1,1],p [fE,gb] [1,1]]
@[reducible] def c1:List FQ.C:=[p [e4,e5,gv] [4,1,1],p [e4,e5,gA] [4,1,1],p [e4,e5,gB] [4,1,1],p [dm,f3,f7] [1,1,1],p [bd,fb,fg] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [fh,fk] [1,1],p [fo,fs] [1,1],p [eD,eF] [1,1],p [eF,eD] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bd,fK,fO,fS,fX,g6] [2,-1,-2,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [dm,ch,g8,g9,ga,gc] [2,1,1,1,-3,1],p [dm,ch,cX,cD,gd,gf,gg] [5,3,3,3,1,-4,6],p [dm,ch,cX,gh,e3,gi,gj] [5,3,3,1,-4,3,6]]
@[reducible] def c5:List FQ.C:=[p [bd,ch,gk,gl,gm,gn,bw,go] [28,4,4,12,-1,4,12,12],p [bd,eS,eT,eU,e3,gp,bw,gq] [3,3,1,8,12,2,5,8]]
@[reducible] def c6:List FQ.C:=[p [bd,ch,cX,cD,e6,e7,e8,gr,e9] [1,51,43,2,2,1,4,-1,1],p [bd,ch,cX,cD,e6,e7,e8,gs,e9] [1,51,43,2,2,1,4,-1,1],p [bd,ch,cX,cD,e6,e7,e8,gu,e9] [1,51,43,2,2,1,4,1,1],p [bd,ea,d,cD,eV,eW,eX,eY,gw] [14,6,1,2,2,2,5,-1,1],p [bd,ea,d,cD,eV,eW,eX,eY,gx] [14,6,1,2,2,2,5,-1,1],p [bd,ea,eS,eT,eU,e3,gy,gz] [12,8,4,4,12,8,3,12]]
@[reducible] def c7:List FQ.C:=[p [i,c,d,e,b,l,o,cE,V,b2,bH,f,b8,eb,gC] [2,1089450568,10549474242,26000,50074192142,16394938854,bl,cj,16268968466,bi,7302039532,1935776020,1825509892,23450739183,21704618677],p [i,c,d,e,y,U,l,o,b9,b2,bH,f,b8,ec,eZ] [1,cn,163631781780,50074189142,16902611838,cu,co,bz,31585207416,21704602677,-21386076305,cq,cp,bJ,66976787980],p [i,c,bd,b,l,o,ct,b9,b2,bH,f,b8,ec,ed,f0] [1,cn,3000,cu,co,bz,6704604177,18175999062,14999998500,3651019766,cq,cp,bJ,dN,8134484233],p [i,c,d,b,l,o,V,b2,b0,bH,f,b8,ec,ed,f1] [1,cn,5512908000,cu,co,bz,7896300354,5911998969,7896303354,-4245283588,cq,cp,bJ,238196879,7658119475],p [i,c,d,e,y,U,l,o,h,V,bH,f,b8,t,eZ] [1,cn,120222576426,28369586465,38607214515,cu,co,bz,6785059222,21704602677,-21386076305,cq,cp,5911998969,66976787980],p [i,c,bd,b,l,o,x,ct,b9,b2,bH,f,b8,ed,f0] [1,cn,3000,cu,co,bz,bJ,6704604177,16429878556,14999998500,3651019766,cq,cp,dN,8134484233],p [i,c,bx,b,l,o,h,V,b2,b0,bH,f,b8,t,f1] [2,1089450568,5274711121,50074192142,16394938854,bl,7973619143,16268994466,5596499301,cj,-8966960934,1935776020,1825509892,6227498637,21543737587],p [i,c,e,b,U,o,x,ct,b9,V,b2,bH,f,bb,dn] [3,dw,39000,66976787980,dN,1797091275,2619180759,28248356264,482643270,16268952466,20596499301,cI,dF,dC,dD],p [i,c,r,d,e,y,b,h,f2,V,b0,D,t,bb,dn] [12,b5,B,735542777888,593706204968,19074119328,bk,95797440864,bm,19073927328,241381304796,-37411658401,142827638628,A,z],p [i,c,r,e,b,l,o,h,bS,cE,V,dQ,dR,er,f4] [6,bP,bI,78000,ei,bQ,bn,cc,31348753466,39595234162,eg,9211767236,bq,25831707315,bR],p [i,c,r,e,b,o,h,bS,cE,V,dQ,dR,er,bb,dn] [6,bP,bI,78000,ei,bn,cc,31348753466,39595234162,eg,9211767236,bq,25831707315,bQ,bR],p [i,c,r,e,b,l,o,h,bS,cE,V,dQ,dR,f5,f6] [6,bP,bI,78000,ei,bQ,bn,cc,31348753466,39595234162,eg,9211767236,bq,20355177639,bR]]
@[reducible] def c8:List FQ.C:=[p [i,c,bd,b,l,o,h,V,b2,b0,bH,f,b8,t,dS,cs] [1,cn,5274711121,cu,co,bz,6624165132,13409208354,160894090,dN,22334968241,cq,cp,5751104879,26818448708,13409224354],p [i,c,d,b,l,o,h,V,b0,bH,f,b8,t,dS,cs,bT] [87,47391099708,67536292335,2178227358177,713179840149,41244436553,590300152314,0xf33d7ef111,816413624491,1971137808627,84206256870,79409680302,514343910303,2578624817696,0xf99183f2d8,5435605211],p [i,c,d,b,U,l,o,h,V,bH,f,b8,t,dS,cs,bU] [201,109489782084,2222240383296,3998996629010,0xf09eff47ed,1647691354827,22715482295,1363796903622,4118401055252,8199398600015,194545490010,183463744146,1188311792769,8987451473960,2784157157205,48844816565],p [i,c,r,d,e,y,b,l,bj,h,f2,V,D,t,b4,dT] [3,dw,dF,63195042074,88081225043,4768529832,dM,dC,cM,23949360216,bz,65113808031,-24439246150,35706909657,dD,cM],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,dU,bK] [4,I,N,23593545474,171699860496,106817761632,cl,W,J,bi,cY,bt,bp,M,bl,bO],p [i,c,r,b7,d,y,b,l,bj,h,V,b0,D,t,b4,es] [4,I,N,196304653856,dz,dK,W,J,bO,bi,bN,cY,bt,bp,M,bl],p [i,c,r,d,e,y,b,l,bj,x,b9,b2,b0,D,b4,dV] [4,I,N,76590335548,94837153132,11980672500,W,J,d6,bE,30319128776,42299801276,d9,bt,M,bl],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,cs,da] [4,I,N,41564458224,d1,bN,ds,W,J,bi,d7,bt,bp,M,dy,bl],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,D,t,b4,f8] [12,b5,B,28848506672,335390453988,356395110396,cw,bk,A,23961217000,bq,169497653796,-49392266901,bu,z,bz],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,D,t,b4,f9] [24,13073406816,23229312240,105619447344,766625775976,712790220792,181915540656,600890305704,196739266248,23961217000,ej,386917741592,-98784533802,cG,21906118704,bz],p [i,c,r,d,e,y,b,l,x,b9,b2,b0,D,b4,db,bK] [4,I,N,100551552548,58895327632,53912802250,W,J,bE,90222171276,72251322526,d9,bt,M,bl,d6],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,D,t,b4,es] [4,I,N,77506283724,dz,bN,dK,W,J,bO,bi,cY,bt,bp,M,bl],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,D,t,b4,dW] [4,I,N,5622632724,111796817996,bN,cl,W,J,bO,bi,56499217932,bt,bp,M,bl],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,db,da] [4,I,N,2627480599,99816209496,106817761632,42299865276,W,J,bi,56499217932,bt,bp,M,bz,bz],p [i,c,r,d,e,b,l,ct,h,b0,cO,D,t,b4,cs,dX] [4,I,N,135757906996,bN,W,J,ds,bi,68479762432,64000,bt,bp,M,dy,bl],p [i,c,r,d,e,y,b,l,x,b9,b2,D,b4,bT,et,bK] [120,65367034080,116146561200,1283781180930,1116099810320,3104239150085,3004451528520,983696331240,104767230360,2335995047670,1982204630475,-493922669010,109530593520,26105412983,dP,2186797163810]]
@[reducible] def c9:List FQ.C:=[p [i,c,r,b7,d,y,b,l,bj,h,V,b0,D,t,b4,dW] [4,I,N,124421002856,111796817996,cl,W,J,bO,bi,bN,56499217932,bt,bp,M,bl],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,bT,da] [44,23967912496,42587072440,259529000214,1385512908456,1270840245952,333511824536,1101632227124,360688654788,298542605768,717336265252,-181104978637,260127954636,40161217624,bn,9584486800],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bT,fa,bK] [40,21789011360,38715520400,289221906845,0xfc91501bc4,ef,em,34922410120,154009705240,213963530155,348407221500,ee,36510197840,2144195983,dP,466628054150],p [i,c,r,d,e,y,b,l,bj,h,b0,D,t,b4,dV,dW] [40,21789011360,38715520400,977402361860,1159870537700,331305731380,ef,em,147919248620,271402368880,508765852080,ee,236479958760,36510197840,1405658181,10574950319],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,bT,eu] [44,23967912496,42587072440,259529000214,1385512908456,1270840245952,333511824536,1101632227124,360688654788,298542605768,717336265252,-181104978637,260127954636,40161217624,bn,9584486800],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bT,ev,bK] [480,261468136320,464586244800,2290293380100,0xca4ee623cb2,0xaee1d107d20,3934785324960,419068921440,1651388212540,3944660114240,4082522532830,-1975690676040,438122374080,84748826898,dP,7173362652520],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bT,ew,bK] [1040,566514295360,0xea5e3ef0a0,4470481697700,30564751331480,26038579913840,8525368204080,907982663120,4004252336240,8612339664300,9058587759000,-4280663131420,949265143840,193458870796,dP,0xe6f0f9de388],p [i,c,r,b7,y,b,l,x,b9,V,b2,D,b4,bU,et,bK] [100,54472528400,96788801000,242892774145,3426337935260,2503709607100,819746942700,87306025300,615790759120,1104119261820,986401301760,-411602224175,91275494600,26105412983,3846108267,1865839991480],p [i,c,r,b7,y,b,l,bj,h,V,b2,b0,D,t,b4,dV] [4,I,N,56541985358,50275840274,W,J,d6,23135603386,94837153132,4004633502,d9,bt,19643362374,M,bl],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,bU,da] [4,I,N,25390636749,d1,bN,cl,W,J,bi,d7,bt,bp,M,359418255,838642595],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bU,fc,bK] [20,10894505680,19357760200,53706699185,662190937450,en,ek,17461205060,77004852620,197886019315,174203610750,-82320444835,18255098920,4708268161,1282036089,342399132160],p [i,c,r,b7,d,e,y,b,l,h,b0,D,t,b4,bU,eu] [4,I,N,25390636749,d1,bN,cl,W,J,bi,d7,bt,bp,M,359418255,838642595],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bU,ev,bK] [40,21789011360,38715520400,120233759260,1311561514010,ef,em,34922410120,145462797980,391498585000,344133767870,ee,36510197840,9416536322,427345363,676251357060],p [i,c,r,e,y,b,l,x,b9,V,b2,D,b4,bU,ew,bK] [800,435780227200,774310408000,2173908689180,26487637498000,20029676856800,6557975541600,698448202400,3080194104800,7889800050820,6968144430000,-3292817793400,730203956800,193458870796,3846108267,0xc74d7255000],p [i,c,r,b7,d,e,y,b,l,ey,b2,b0,D,cx,b4,fd] [4,I,N,104748462150,312444598548,61291449332,3077078350,W,J,bO,3280961426,176305302932,-28444697467,bm,M,6092245788],p [i,c,r,b7,d,e,y,fe,b,l,dc,b2,b0,D,b4,ff] [4,I,N,517168200,185450148448,135571222032,21047991100,bm,W,J,bm,bp,dJ,-9275723867,M,bE]]
@[reducible] def c10:List FQ.C:=[p [i,c,r,b7,d,e,y,b,dc,ey,b2,b0,D,cx,bb,dn] [4,I,N,36210697035,228676218963,108506354189,16784631373,W,1523061447,5888362712,13942391555,103198353476,-16260205891,bJ,J,M],p [i,c,r,d,e,b,l,dc,b9,V,b2,dd,cO,bV,cx,br] [4,I,N,73513862893,70080054545,W,J,1523061447,39457625458,38426299644,42503748352,5888362712,91421628052,-16260205891,bJ,M],p [i,c,r,d,e,b,l,b9,b2,b0,dd,cO,bV,cf,cx,br] [4,I,N,160520205161,120690845765,W,J,15088642306,cl,49595416922,bO,41826211130,-18290954487,507687149,bJ,M],p [i,c,r,d,e,y,b,l,bj,h,V,bV,cf,t,dT,br] [3,dw,dF,17069699349,44951034443,22739442582,dM,dC,51359869824,20355177666,62118655906,-24439246150,bz,17735996907,cM,dD],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,bV,t,dU,br] [4,I,N,23593545474,dz,bN,dK,W,J,bO,bi,cY,bt,bp,bl,M],p [i,c,r,d,e,b,l,bj,x,b9,V,b2,b0,bV,db,br] [4,I,N,100551680548,76866304382,W,J,d6,bE,bc,17970848750,bc,d9,bt,bl,M],p [i,c,r,d,e,y,b,l,h,V,b0,bV,t,cs,dX,br] [4,I,N,d1,106450090106,ds,W,J,bi,12348280026,d7,bt,bp,dy,bl,M],p [i,c,r,d,e,b,l,bj,x,b9,V,b2,bV,cf,bT,br] [300,163417585200,290366403000,4444498665330,5059263460195,7511128821300,2459240828100,4532533720410,261918075900,476852983200,3837345788735,2273944258200,-1136442547355,19672825034,cM,273826483800],p [i,c,r,d,e,y,b,l,bj,h,V,bV,cf,t,bU,br] [80,43578022720,77431040800,52889807980,829917258375,606385135520,2002967685680,655797554160,1369596528640,542804737760,1622972309605,-316461418450,2564072178,472959917520,20115108733,73020395680],p [i,c,r,d,e,b,l,dc,b9,V,b2,dd,cO,bW,cx,br] [4,I,N,73513862893,70080054545,W,J,1523061447,39457625458,38426299644,42503748352,5888362712,91421628052,16260205891,bJ,M],p [i,c,r,d,e,b,l,b9,b2,b0,dd,cO,bW,cf,cx,br] [4,I,N,160520205161,120690845765,W,J,15088642306,cl,49595416922,bO,41826211130,18290954487,507687149,bJ,M],p [i,c,r,d,e,y,b,l,bj,h,V,bW,cf,t,dT,br] [3,dw,dF,17069699349,44951034443,22739442582,dM,dC,51359869824,20355177666,62118655906,24439246150,bz,17735996907,cM,dD],p [i,c,r,b7,d,e,y,b,l,bj,h,b0,bW,t,dU,br] [4,I,N,23593545474,dz,bN,dK,W,J,bO,bi,cY,dx,bp,bl,M],p [i,c,r,d,e,b,l,bj,x,b9,V,b2,b0,bW,db,br] [4,I,N,100551680548,76866304382,W,J,d6,bE,bc,17970848750,bc,d9,dx,bl,M],p [i,c,r,d,e,y,b,l,h,V,b0,bW,t,cs,dX,br] [4,I,N,d1,106450090106,ds,W,J,bi,12348280026,d7,dx,bp,dy,bl,M],p [i,c,r,d,e,b,l,bj,x,b9,V,b2,bW,cf,bT,br] [300,163417585200,290366403000,4444498665330,5059263460195,7511128821300,2459240828100,4532533720410,261918075900,476852983200,3837345788735,2273944258200,1136442547355,19672825034,cM,273826483800]]
@[reducible] def c11:List FQ.C:=[p [i,c,r,d,e,y,b,l,bj,h,V,bW,cf,t,bU,br] [80,43578022720,77431040800,52889807980,829917258375,606385135520,2002967685680,655797554160,1369596528640,542804737760,1622972309605,316461418450,2564072178,472959917520,20115108733,73020395680],p [g,q,bx,d,b,U,f,o,bL,h,bM,bb,j,D,cP,be] [12,B,dv,dG,d4,cm,A,b3,cG,b6,b5,285118639336,260455388124,cI,d2,z],p [g,q,d,e,b,U,f,o,bL,h,j,D,cP,de,bo,be] [12,B,dG,dv,d4,cm,A,b3,cG,b6,cr,cI,d2,285118639336,ca,z],p [g,q,d,e,b,U,f,o,bL,h,j,D,cP,cQ,cR,be] [12,B,dG,dv,d4,cm,A,b3,cG,b6,cr,cI,d2,-282939738200,I,z],p [g,q,bx,d,b,U,f,o,bL,h,j,D,cP,dY,dZ,be] [12,B,dv,dG,d4,cm,A,b3,cG,b6,260455388124,cI,d2,278581935928,b5,z],p [g,bd,b,f,o,bL,h,bS,bM,bb,j,fi,df,fj,b8,be] [8,33825241652,184027768102,65579755416,4792243400,2300228418,6984482024,92291755086,4357802272,54403144562,82632219050,cj,124829948018,832460701,7743104080,7302039568],p [g,c,y,b,U,f,o,x,ct,ez,j,eA,fl,bf,fm,eB] [12,b5,22512662007,273544270050,26900882802,A,b3,b6,52588966782,bq,152133794658,dI,38857082807,112176908592,B,z],p [g,c,q,e,b,U,f,o,bf,bX,bB,bG,bw,cS,eb,fp] [12,b5,B,65075965864,d4,cm,A,b3,112176908592,cI,z,164771994408,ej,294924250136,b6,d2]]
@[reducible] def c12:List FQ.C:=[p [g,q,bd,e,b,f,o,bv,h,bS,b1,cE,bM,bb,j,cP,eC] [2,1935776020,9211767011,36030194061,50074192142,16394938854,1198060841,9,1746120506,7378995275,9,16269000574,1089450568,36673772840,16590804655,27140236852,1825509892],p [g,q,bx,d,bg,b,U,f,o,x,b1,bM,bb,j,fq,cT,eC] [12,B,bF,bD,cd,cb,ce,A,b3,b6,bc,b5,dt,ci,11403441939,cZ,z],p [g,q,bx,d,bg,b,U,f,o,x,b1,bM,bb,j,D,cT,be] [12,B,bF,bD,cd,cb,ce,A,b3,b6,bc,b5,dt,ci,ck,cZ,z],p [g,q,d,e,bg,b,U,f,o,x,b1,j,D,cT,de,bo,be] [12,B,bD,bF,cd,cb,ce,A,b3,b6,bc,cr,ck,cZ,dt,ca,z],p [g,q,d,e,bg,b,U,f,o,x,b1,j,D,cT,cQ,cR,be] [12,B,bD,bF,cd,cb,ce,A,b3,b6,bc,cr,ck,cZ,-126636200392,I,z],p [g,q,bx,d,bg,b,U,f,o,x,b1,j,D,cT,dY,dZ,be] [12,B,bF,bD,cd,cb,ce,A,b3,b6,bc,ci,ck,cZ,d0,b5,z],p [g,q,bd,e,b,f,bv,h,bS,b1,bM,j,df,e0,e1,bW,be] [4,N,3216478948,32435923408,W,J,bm,bE,40107626652,bm,I,45060316240,35213401728,9482585248,dJ,9275723867,M],p [g,q,bd,e,b,f,bv,h,bS,b1,bM,j,df,e0,e1,fr,be] [4,N,3216478948,32435923408,W,J,bm,bE,40107626652,bm,I,45060316240,35213401728,9482585248,dJ,9275723867,M],p [g,q,bd,e,b,f,bv,h,bS,b1,bM,j,df,e0,e1,cU,be] [4,N,3216478948,32435923408,W,J,bm,bE,40107626652,bm,I,45060316240,35213401728,9482585248,dJ,9275723867,M],p [g,c,d,e,b,U,f,o,bL,h,bb,j,cg,b8,dg,ft,dh] [6,bP,15303713926,80455280124,eh,cj,bQ,bn,bu,cc,139290967964,49772413938,dI,bI,cK,cK,bR],p [g,c,d,e,b,U,f,o,bL,h,bb,j,cg,di,dg,fu,bB] [6,bP,15303713926,80455280124,eh,cj,bQ,bn,bu,cc,139290967964,49772413938,dI,bI,cK,cK,bR],p [g,c,d,e,b,U,f,o,bL,h,j,cg,bf,di,dg,fv,bB] [6,bP,15303713926,80455280124,eh,cj,bQ,bn,bu,cc,49772413938,dI,56088454296,bI,cK,cK,bR],p [g,e,b,U,f,o,ct,h,cE,fw,bM,j,cg,fx,de,fy,dg] [1,3230266822,22938895028,2098201043,co,bz,97422849,bJ,1839897104,9984100834,cn,18376926006,1552818723,cq,2370241176,cp,2793397902],p [g,c,d,e,U,f,o,h,b1,bb,j,bY,fz,w,bV,b8,be] [12,b5,752577727512,132650851152,54648759068,A,b3,b6,47295991752,228211468696,222443024768,122898196892,264832676440,-170194188644,75323036579,B,z],p [g,c,q,d,bg,b,f,o,x,b1,bb,j,bY,w,eE,dh,fA] [6,bP,bI,75947382286,321810180,73953527960,bQ,bn,cc,bi,75104688306,76269030466,38134524233,-65596571301,12342041416,bR,11637907705],p [g,c,q,b7,bd,b,U,f,o,h,b1,j,w,bf,eE,dh,fB] [12,b5,B,96606951032,22884019152,252141821336,48303331516,A,b3,b6,47295991752,119490646184,-47295991752,17584925088,10701224357,z,116552769340]]
@[reducible] def c13:List FQ.C:=[p [g,c,d,bg,b,U,f,o,x,b1,bb,j,bY,w,fC,b8,bh] [12,b5,bD,dB,dA,dE,A,b3,b6,bc,d0,ci,bF,dp,ck,B,z],p [g,c,q,d,e,bg,f,o,x,b1,bb,j,bY,w,bX,bB,fD] [6,bP,bI,297807966166,25338856275,74275338140,bQ,bn,cc,bi,296965272186,124883702151,dM,-176526863241,30830423406,bR,196521727605],p [g,c,q,b7,bd,b,f,o,x,w,bf,bX,bB,eG,bG,bw,fF] [4,I,N,d5,12000,W,J,bm,bE,cm,102468304728,-4483480467,M,119356475640,119999988000,bc,cm],p [g,c,q,b7,bd,b,f,o,x,bb,w,bX,bB,bG,bw,e2,fG] [1,cn,cq,8295402323,3000,cu,co,bz,bJ,4222042728,-6785059222,2609019747,cp,29999997000,13570118444,6785059222,14919559455],p [g,c,q,b,U,f,o,x,w,bf,bX,bB,eG,bG,bw,cS,fH] [4,I,N,100148378284,6000,J,bm,bE,32537982932,102468268728,-4483477467,M,119356445640,119999964000,bc,d5,32537982932],p [g,c,q,d,e,b,U,f,o,x,bb,w,bX,bB,bw,cS,fI] [4,I,N,23227770768,47742578256,76277089156,23871295128,J,bm,bE,40759466040,dr,7452167097,M,bc,d5,39075884452],p [g,c,q,bx,d,ch,U,f,o,x,bv,bb,w,bX,bB,bw,fJ] [84,45756923856,81302592840,7813368718872,6006863603744,0xff52591b7c,3199714301896,688587431868,16513358024,73337061252,33805197676,7691138956184,-4238188658164,1438093665789,76671415464,1139889949296,4271993855840],p [g,c,q,d,e,b,U,f,o,bL,bb,j,w,bX,bB,eb,eH] [4,I,N,23227770768,14560968964,76277089156,23871295128,J,bm,bc,40759466040,d5,dr,7452167097,M,bE,39075884452],p [g,c,q,e,b,U,f,o,x,bb,j,w,bX,bB,eI,eJ,bw] [4,I,N,14560968964,76277089156,23871295128,J,bm,bE,40759466040,d5,dr,7452167097,M,-23227770768,dr,bc],p [g,c,d,b,f,bv,b1,j,ba,w,bA,bf,cy,b8,bZ,cz,fL] [2028,1104702875952,5524012751928,50775230831988,0xf1eaf827504,364678705608,7426252608560,45190603606664,23752074008552,68445423104164,3436787613176,60840447726168,-0xa767dbd3659,1962876884280,850154996292,1851067030488,1630053792084],p [g,c,d,e,b,f,bv,b1,j,ba,w,bA,bf,cy,b8,cz,fM] [12,b5,349608150996,el,bk,A,b3,47295991752,163436293984,56703101008,130001676372,53872707624,145367857304,-27827171601,B,z,b6],p [g,c,d,e,b,f,h,j,w,bf,cy,b8,t,dj,cA,cz,fN] [20,10894505680,5781839266044,2797169811704,en,ek,135701184440,2445082278380,1845081858380,3877125231080,-727912144755,19357760200,118239979380,1139587115960,70549474242,18255098920,du],p [g,c,d,e,bg,b,f,h,j,ba,bA,bf,cy,b8,t,cz,fP] [4,I,53561241082,6603870588,10871236422,W,J,bi,36805354766,3623745474,cm,22897320968,-4483480467,N,bp,M,bm],p [g,c,bx,bg,b,f,h,ba,w,bf,cy,b8,t,dk,dl,cz,bG] [12,b5,473539448894,9537059664,bk,A,bq,119581280320,313264955796,d3,-49392266901,B,bu,182966085030,bn,z,614849700030],p [g,c,d,e,b,f,h,j,ba,w,bf,cy,b8,t,cB,cC,cz] [12,b5,cJ,cF,bk,A,bq,dL,cH,cN,dH,-85334092401,B,bu,cw,b3,z],p [g,c,q,d,e,b,f,bv,b1,j,ba,w,bA,bf,cU,bZ,be] [12,b5,B,184599763179,135837816007,bk,A,4569184341,45549871246,217566029670,100356113658,273183557864,36411502564,257119569688,48780617673,2619180759,z]]
@[reducible] def c14:List FQ.C:=[p [g,c,q,d,e,b,f,h,j,w,bA,bf,cU,t,dj,cA,be] [12,b5,B,551029075988,180529143208,bk,A,bq,175865967188,74102395156,du,d3,cL,bu,38160569656,bn,z],p [g,c,q,bx,b,f,h,j,ba,w,bA,bf,cU,t,dk,dl,be] [12,b5,B,290842688100,bk,A,bq,355856461924,110044220656,294190836468,19074119328,d3,cL,bu,269324236,bn,z],p [g,c,q,d,e,b,f,h,j,ba,w,bf,cU,t,cB,cC,be] [12,b5,B,cJ,cF,bk,A,bq,dL,cH,cN,dH,d8,bu,cw,b3,z],p [g,c,q,d,e,b,f,bv,b1,j,ba,w,bA,bf,cV,bZ,be] [12,b5,B,184599763179,135837816007,bk,A,4569184341,45549871246,217566029670,100356113658,273183557864,36411502564,257119569688,48780617673,2619180759,z],p [g,c,q,d,e,b,f,h,j,w,bA,bf,cV,t,dj,cA,be] [12,b5,B,551029075988,180529143208,bk,A,bq,175865967188,74102395156,du,d3,cL,bu,38160569656,bn,z],p [g,c,q,bx,b,f,h,j,ba,w,bA,bf,cV,t,dk,dl,be] [12,b5,B,290842688100,bk,A,bq,355856461924,110044220656,294190836468,19074119328,d3,cL,bu,269324236,bn,z],p [g,c,q,d,e,b,f,h,j,ba,w,bf,cV,t,cB,cC,be] [12,b5,B,cJ,cF,bk,A,bq,dL,cH,cN,dH,d8,bu,cw,b3,z],p [g,c,q,bx,d,b,f,h,j,ba,w,bf,cV,t,cB,cC,be] [12,b5,B,cF,cJ,bk,A,bq,825845255052,cH,cN,dH,d8,bu,cw,b3,z],p [g,q,d,bg,b,U,f,o,x,b1,j,bY,w,bs,bo,bh,fQ] [12,B,bD,dB,dA,dE,A,b3,b6,bc,ci,bF,dp,-128815101528,ca,z,ck],p [g,d,bg,b,U,f,o,x,b1,j,bY,w,bs,bo,bh,fR,b8] [12,bD,dB,dA,dE,A,b3,b6,bc,ci,bF,dp,-128815101528,ca,z,ck,B],p [g,q,b7,bd,bg,b,f,b9,b1,w,bs,bo,bh,bC,bZ,eK,eL] [4,N,45162217792,115013853600,74643963208,W,J,317496215648,119999988000,-182663342708,-330113283688,dq,M,28444697467,bm,6092245788,358968645640],p [g,q,b,f,bv,j,ba,w,bA,bs,bo,bh,bC,bZ,bw,eK,fT] [1148,1111135435480,28742586289508,9410694902196,157045412836,27995722168592,0xe3eaca5e1e0,49797294929052,1611068596852,47051446899512,-625344626032,0xf3f84a64f8,6907264870341,530641515064,0xb61550c4cc8,1120292889812,8346921400548],p [g,q,bg,b,f,bv,j,w,bs,bo,bh,bC,bZ,bw,eM,bG,eL] [332,321338819320,0x972e72c9438,8312315895572,2721559849764,160176071392,3107759791168,-0x9208dd5279c,-0xf989c6f2bb8,-180848794288,303034642072,0xfb574ae9e1,38702029708,3848163256000,135047885164,6852239212832,0xf7189752498],p [g,q,d,b,f,bv,j,ba,w,bs,bo,bh,bC,bw,eM,e2,eN] [12,B,113757682560,bk,A,b3,473757646560,83639454820,183874383996,138831153896,ca,z,27827171601,cG,b6,74232345564,el],p [g,q,e,b,f,ba,w,bs,bo,bh,bC,bZ,eO,bw,bG,fU,cS] [4,N,49310840832,W,J,54774898144,176305302932,168724415016,dq,M,28444697467,bm,cl,42503748352,70689147168,6092245788,130256372712],p [g,q,b,f,bv,j,ba,w,bs,bo,bh,bZ,eO,bw,bG,e2,fV] [32,30972416320,801187074272,262319021664,12184491576,464876167833,140804054043,305260239296,329011476244,-17431209088,29208158272,6984482024,11512337758,364398969968,495123736167,164258824529,520326588512]]
@[reducible] def c15:List FQ.C:=[p [g,q,b,f,bv,bL,bS,j,ba,w,bs,bo,bh,bC,bZ,eH,fW] [32,30972416320,801187074272,262319021664,12184491576,259520175185,104878794783,855121109217,270885701171,825586827808,849338064756,-17431209088,29208158272,130081647128,6984482024,34177177401,271675632014],p [g,q,bx,d,e,b,f,h,w,bs,bo,bh,bC,t,eP,cA,fY] [20,19357760200,973679069500,2363077918164,2963077858164,en,ek,135701184440,1845081858380,3866230725400,-10894505680,18255098920,727912144755,118239979380,1139587115960,70549474242,du],p [g,q,b,f,h,j,w,bs,bo,bh,bC,t,eP,cA,bG,eQ,eN] [4,N,W,J,bi,50318543700,46220521716,127654445160,dq,M,dx,bp,34239913216,bl,69681444300,64559169992,51376847624],p [g,q,e,b,f,h,w,bs,bo,bh,bC,t,dj,bG,eQ,fZ,cS] [4,N,32537988932,W,J,bi,cj,67751402660,dq,M,4483480467,bp,cj,71192998602,70549474242,bm,65719610224],p [g,q,e,b,f,x,j,w,bA,bs,bo,bh,bC,cA,eI,eJ,bw] [12,B,218689712864,bk,A,b6,cr,74102395156,167278909640,253844995496,ca,z,cL,bn,-627350215300,38160569656,ej],p [g,q,bx,bg,b,f,h,ba,w,bs,bo,bh,bC,t,dk,dl,bG] [12,B,473539448894,9537059664,bk,A,bq,119581280320,313264955796,253844995496,ca,z,cL,bu,182966085030,bn,614849700030],p [g,q,d,e,b,f,h,j,ba,w,bs,bo,bh,bC,t,cB,cC] [12,B,cJ,cF,bk,A,bq,dL,cH,cN,445534731496,ca,z,d8,bu,cw,b3],p [g,q,bx,d,b,f,h,j,ba,w,bs,bo,bh,bC,t,cB,cC] [12,B,cF,cJ,bk,A,bq,825845255052,cH,cN,445534731496,ca,z,d8,bu,cw,b3],p [g,q,d,bg,b,U,f,o,x,b1,j,bY,w,cQ,cR,bh,g0] [12,B,bD,dB,dA,dE,A,b3,b6,bc,ci,bF,dp,-126636200392,I,z,ck],p [g,b,U,f,o,x,b9,b1,j,ba,bY,bA,cQ,cR,bh,g1,b8] [96,1898096687208,14992926636,786957064992,57506920800,83813784288,305662625034,536131331886,1302050139618,260455712124,245235804486,225829002,-179269997936,17431209088,87624474816,22510834353,92917248960],p [g,q,d,e,b,f,x,bv,b1,j,ba,w,bA,cQ,cR,bh,g2] [12,B,307701258852,el,bk,A,b6,b3,bc,170420776008,63687583032,143970640420,39903743576,141010055032,I,z,27827171601],p [g,q,d,e,bg,b,f,o,x,b1,j,ba,bY,bA,dY,dZ,bh] [6,bI,13329008704,938844948,2617059146,123321693624,bQ,bn,cc,bi,77625434484,14402579145,13450441401,8455677195,1521862284,bP,bR]]
@[reducible] def c16:List FQ.C:=[p [g,c,d,e,bg,b,U,f,o,x,b1,bb,j,cg,b8,cW,g3,dh] [12,b5,bD,bF,cd,cb,ce,A,b3,b6,bc,d0,cr,dO,B,cv,cv,z],p [g,c,d,e,bg,b,U,f,o,x,b1,bb,j,cg,di,cW,g4,bB] [12,b5,bD,bF,cd,cb,ce,A,b3,b6,bc,d0,cr,dO,B,cv,cv,z],p [g,c,d,e,bg,b,U,f,o,x,b1,bb,j,cg,di,cW,g5,bB] [12,b5,bD,bF,cd,cb,ce,A,b3,b6,bc,d0,cr,dO,B,cv,cv,z],p [g,c,y,b,U,f,o,x,ct,h,b1,ez,j,eA,eR,bf,cW,eB] [6,bP,45887955753,136772135025,13450441401,bQ,bn,1508371885,10949837638,3729989633,23229312240,2136397339,60722251576,10561663145,bI,9629829816,bI,bR],p [g,bx,d,bg,b,U,f,o,x,b1,bM,j,cg,b8,eR,de,g7,cW] [12,bF,bD,cd,cb,ce,A,b3,b6,bc,b5,ci,dO,4213861485,7400794635,dt,z,cv]]
end _F657_1
private theorem _k18:FQ.allOk 1 _F657_1.c0=true:=by decide +kernel
private theorem _k19:FQ.allOk 2 _F657_1.c1=true:=by decide +kernel
private theorem _k20:FQ.allOk 3 _F657_1.c2=true:=by decide +kernel
private theorem _k21:FQ.allOk 5 _F657_1.c3=true:=by decide +kernel
private theorem _k22:FQ.allOk 6 _F657_1.c4=true:=by decide +kernel
private theorem _k23:FQ.allOk 7 _F657_1.c5=true:=by decide +kernel
private theorem _k24:FQ.allOk 8 _F657_1.c6=true:=by decide +kernel
private theorem _k25:FQ.allOk 14 _F657_1.c7=true:=by decide +kernel
private theorem _k26:FQ.allOk 15 _F657_1.c8=true:=by decide +kernel
private theorem _k27:FQ.allOk 15 _F657_1.c9=true:=by decide +kernel
private theorem _k28:FQ.allOk 15 _F657_1.c10=true:=by decide +kernel
private theorem _k29:FQ.allOk 15 _F657_1.c11=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F657_1.c12=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F657_1.c13=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _F657_1.c14=true:=by decide +kernel
private theorem _k33:FQ.allOk 16 _F657_1.c15=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F657_1.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG12863x311:MixRules62 .psi 128 ⟨25037099071,3000,-29999997000,4483480467,17221138210,-21704602677,-3651019766,0,544725284,30000005000,599030425,873060253,-9348075716,8197469427,967888010,0,0⟩ 912754946:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w8:=h.q.he.1;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi;have m5:=h.q.hr;have m9:=h.limit;have x0:=h.cz;have x1:=h.bi;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q9,y8,o5⟩|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩
   ·rcases h.zeros60 with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q2|q2
     ·exact FQ.g14 _k25 0 m2 m0 m1 x1 x0 w7 uk ez ezr q1 q9 j3 q4 q2
     ·rcases step53 k (-1) with q6|q6
      ·exact FQ.g14 _k25 1 m2 m0 m1 m5 x3 x0 w7 un ezr q1 q9 j3 q2 q6
      ·rcases step53 r (0) with q3|q3
       ·exact FQ.g14 _k25 2 m2 m4 x1 x0 w7 re un ezr q1 q9 j3 q2 q6 q3
       ·exact FQ.g14 _k25 3 m2 m0 x1 x0 w7 ez ezr erz q1 q9 j3 q2 q6 q3
    ·rcases step53 k (-1) with q2|q2
     ·exact FQ.g14 _k25 4 m2 m0 m1 m5 x3 x0 w7 ut ez q1 q9 j3 q4 q2
     ·rcases step53 r (0) with q6|q6
      ·exact FQ.g14 _k25 5 m2 m4 x1 x0 w7 w3 re un ezr q1 q9 j3 q2 q6
      ·exact FQ.g14 _k25 6 m2 h.q.he.2 x1 x0 w7 ut ez ezr erz q1 q9 j3 q4 q6
    ·exact FQ.g15 _k26 0 m2 m4 x1 x0 w7 ut ez ezr erz q1 q9 j3 q4 q5 j5
    ·exact FQ.g15 _k26 0 m2 m4 x1 x0 w7 ut ez ezr erz q1 q9 j3 q4 q5 j5
    ·exact FQ.g15 _k26 0 m2 m4 x1 x0 w7 ut ez ezr erz q1 q9 j3 q4 q5 j5
    ·exact FQ.g15 _k26 1 m2 m0 x1 x0 w7 ut ez erz q1 q9 j3 q4 q5 j5 j6
    ·exact FQ.g15 _k26 2 m2 m0 x1 x3 x0 w7 ut ez q1 q9 j3 q4 q5 j5 j6
   ·exact FQ.g14 _k25 7 m2 m1 x1 x3 w7 w3 re un ez ezr q1 q9 j3 y5
  ·have fee73:=pickZero73_1 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.fix with q0|⟨q0,q7,j4⟩
   ·rcases fee73 with ⟨q4,q5⟩|⟨q4,q5,j5⟩
    ·rcases h.zeros60 with ⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩|⟨q2,q8,j8,j2⟩
     ·exact False.elim (FQ.f1 _k18 0 q0 q2)
     ·exact FQ.g15 _k26 3 m2 m3 m0 m1 m5 x1 x0 m9 ut rb ez q1 q0 q5 q8
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k18 0 q0 q6)
      ·exact False.elim (FQ.f3 _k20 0 q8 q6)
      ·exact FQ.g15 _k26 4 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 q6
      ·exact FQ.g15 _k26 5 m2 m3 w8 m0 m5 x1 x0 m9 ut ez erz q1 q0 q5 q6
      ·exact FQ.g15 _k26 6 m2 m3 m0 m1 m5 x1 x0 m9 w3 un ezr erz q1 q5 q6
      ·exact FQ.g15 _k26 7 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j8 q6
      ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 q6
      ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 q6
     ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j7⟩|q6|q6|q6
      ·exact False.elim (FQ.f1 _k18 0 q0 q6)
      ·exact False.elim (FQ.f3 _k20 0 q8 q6)
      ·exact FQ.g15 _k26 10 m2 m3 m0 m1 m5 x1 x0 w3 un ezr erz q1 q5 j2 q6
      ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 q6
      ·exact FQ.g15 _k26 12 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j7
      ·exact FQ.g15 _k26 13 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 q6
      ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 q6
      ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 q6
     ·exact FQ.g15 _k26 14 m2 m3 m0 m1 x1 x0 re ut erz hz.hw q1 q0 q5 j8 j2
     ·rcases h.noGPay with q6|⟨q6,j7⟩|q6
      ·exact False.elim (FQ.f8 _k24 0 w8 m0 m1 h.b0 x3 az hz.hw q1 q6)
      ·exact False.elim (FQ.f1 _k18 0 q0 q6)
      ·rcases h.zero67 with q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k18 0 q0 q3)
       ·exact False.elim (FQ.f3 _k20 0 q8 q3)
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k26 15 m2 m3 m0 m1 m5 x1 x0 w3 un ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 0 m2 m3 w8 m0 m5 x1 x0 m9 ut ez erz q1 q0 q5 y4
        ·exact FQ.g15 _k27 1 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 2 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 5 m2 m3 w8 m0 m5 x1 x0 m9 ut ez erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 3 m2 m3 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0 y4
        ·exact FQ.g15 _k27 1 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·exact FQ.g15 _k27 4 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 q3
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 5 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 3 m2 m3 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0 y4
        ·exact FQ.g15 _k27 1 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 6 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 3 m2 m3 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0 y4
        ·exact FQ.g15 _k27 1 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
     ·rcases h.noGPay with q6|⟨q6,j7⟩|q6
      ·exact False.elim (FQ.f8 _k24 0 w8 m0 m1 h.b0 x3 az hz.hw q1 q6)
      ·exact False.elim (FQ.f1 _k18 0 q0 q6)
      ·rcases h.zero67 with q3|q3|q3|⟨q3,y1⟩|q3|q3|q3
       ·exact False.elim (FQ.f1 _k18 0 q0 q3)
       ·exact False.elim (FQ.f3 _k20 0 q8 q3)
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 7 m2 m3 w8 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 8 m2 m3 w8 m5 x1 x0 m9 ut ez ezr erz q1 q0 q5 j0
        ·exact FQ.g15 _k27 9 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 10 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 y1 j0
        ·exact FQ.g15 _k26 5 m2 m3 w8 m0 m5 x1 x0 m9 ut ez erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 12 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 y4
        ·exact FQ.g15 _k27 9 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·exact FQ.g15 _k27 11 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 q3
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 12 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 12 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 y4
        ·exact FQ.g15 _k27 9 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
       ·rcases h.zero67plus with j0|j0|j0|j0|⟨j0,y4⟩|j0|j0|j0
        ·exact False.elim (FQ.f1 _k18 0 q0 j0)
        ·exact False.elim (FQ.f3 _k20 0 q8 j0)
        ·exact FQ.g15 _k27 13 m2 m3 m1 m5 x1 x0 w3 un ez ezr q1 q5 j2 q3 j0
        ·exact FQ.g15 _k26 11 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 12 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 y4
        ·exact FQ.g15 _k27 9 m2 m3 w8 m0 m1 m5 x1 x0 ut erz q1 q0 q5 j2 j0
        ·exact FQ.g15 _k26 8 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
        ·exact FQ.g15 _k26 9 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q0 q5 j0
    ·exact FQ.g14 _k25 8 m2 m3 m0 m1 m5 x1 ut rb ez erz q1 q0 q5 j5
   ·rcases h.cash67 with q4|⟨q4,q5⟩
    ·exact False.elim (FQ.f1 _k18 1 q0 q4)
    ·rcases fee73 with ⟨q2,q8⟩|⟨q2,q8,j8⟩
     ·rcases splitGap53 h.modT (by decide) (66) with q6|q6
      ·exact FQ.g15 _k27 14 m2 m3 w8 m0 m1 m5 x1 x0 av ezr erz q1 q5 q8 q6
      ·exact FQ.g15 _k27 15 m2 m3 w8 m0 m1 m5 h.q.ha x1 x0 w6 ezr erz q1 q8 q6
     ·exact FQ.g15 _k28 0 m2 m3 w8 m0 m1 m5 x1 w6 av ezr erz q1 q5 q8 j8
  ·have fee73:=pickZero73_2 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f8 _k24 1 w8 m0 m1 h.b0 x3 az hz.hw q1 q0)
   ·rcases h.cash67 with q4|⟨q4,q5⟩
    ·exact False.elim (FQ.f1 _k18 1 q0 q4)
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 1 m2 m3 m0 m1 x1 x0 w6 un ez ezr az hz.hw q1 q5 q8
   ·rcases h.zeros60 with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k18 1 q4 q2)
     ·rcases fee73 with ⟨q6,j7⟩
      ·exact FQ.g15 _k28 2 m2 m3 m0 m1 x1 x0 un ezr erz az hz.hw q1 q0 q8 j7
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 3 m2 m3 m0 m1 m5 x1 x0 m9 ut ez q1 q0 q4 q5 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 4 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q4 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 5 m2 m3 m0 m1 x1 x0 m9 w3 un ez ezr erz q1 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 6 m2 m3 m0 m1 m5 x1 x0 ut ez erz q1 q4 j5 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 7 m2 m3 m0 m1 x1 x0 m9 w3 un ez ezr q1 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 8 m2 m3 m0 m1 m5 x1 x0 m9 ut ez q1 q0 q4 j6 q8
  ·have fee73:=pickZero73_3 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f8 _k24 2 w8 m0 m1 h.b0 x3 az hz.hw q1 q0)
   ·rcases h.cash67 with q4|⟨q4,q5⟩
    ·exact False.elim (FQ.f1 _k18 1 q0 q4)
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 9 m2 m3 m0 m1 x1 x0 w6 un ez ezr az hz.hw q1 q5 q8
   ·rcases h.zeros60 with ⟨q4,q5⟩|⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k18 1 q4 q2)
     ·rcases fee73 with ⟨q6,j7⟩
      ·exact FQ.g15 _k28 10 m2 m3 m0 m1 x1 x0 un ezr erz az hz.hw q1 q0 q8 j7
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 11 m2 m3 m0 m1 m5 x1 x0 m9 ut ez q1 q0 q4 q5 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 12 m2 m3 w8 m0 m1 m5 x1 x0 m9 ut erz q1 q4 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 13 m2 m3 m0 m1 x1 x0 m9 w3 un ez ezr erz q1 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 14 m2 m3 m0 m1 m5 x1 x0 ut ez erz q1 q4 j5 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k28 15 m2 m3 m0 m1 x1 x0 m9 w3 un ez ezr q1 q0 j6 q8
    ·rcases fee73 with ⟨q2,q8⟩
     ·exact FQ.g15 _k29 0 m2 m3 m0 m1 m5 x1 x0 m9 ut ez q1 q0 q4 j6 q8
  ·have fee73:=pickZero73_4 (by decide) q1 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q0,q7,j4⟩|⟨q0,q7,j4⟩|⟨q0,q7⟩
   ·exact FQ.g14 _k25 9 m2 m3 m1 x1 x0 w7 ut uv uk ez kz kwz q1 j4
   ·exact FQ.g14 _k25 10 m2 m3 m1 x1 w7 ut uv uk ez kz kwz q1 q7 j4
   ·exact FQ.g14 _k25 11 m2 m3 m1 x1 x0 w7 ut uv uk ez kz kwz q0 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m3:=h.q.hL;have m4:=h.q.hi;have m6:=h.q.ha;have x0:=h.cz;have x1:=h.bi;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q9⟩|⟨q1,q9⟩|⟨q1,q9,y8⟩|⟨q1,q9,y8⟩|⟨q1,q9⟩
  ·have fee73:=LocalBands73.low mix q1
   rcases hf with q0|q0
   ·rcases fee73 with ⟨q4,q5⟩
    ·exact FQ.g16 _k30 0 m3 m4 m1 x1 x0 w7 w6 ut uv av uk cm hg ie q0 q5
   ·rcases fee73 with ⟨q4,q5⟩
    ·exact FQ.g16 _k30 1 m3 w9 m0 m6 x1 x3 x0 w7 w3 av cm hg ie q1 q0 q5
  ·have fee73:=LocalBands73.one mix q1 (by decide)
   rcases hf with q0|q0
   ·rcases h.far1 hg more q1 with q4|q4
    ·rcases fee73 with ⟨q2,q8,j8⟩
     ·exact FQ.g15 _k29 1 m3 w9 m0 x1 x3 x0 w7 um ut cm hg ie q1 q0 j8
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k18 2 q4 q2)
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g15 _k29 2 m3 m0 m1 x1 x3 x0 w7 um ut ie q1 q0 q4 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g15 _k29 3 m3 m0 m1 x1 x3 x0 w7 um ut ie q1 q0 q2 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g15 _k29 4 m3 w9 m0 x1 x3 x0 w7 um ut ie q1 q0 q2 q8 j9
   ·rcases h.far1 hg more q1 with q4|q4
    ·rcases fee73 with ⟨q2,q8,j8⟩
     ·exact FQ.g16 _k30 2 m3 w9 m0 m6 x1 x3 x0 w7 w3 av cm hg ie q1 q0 j8
    ·rcases h.bucket hg with q2|⟨q2,q8⟩|⟨q2,q8⟩|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k18 2 q4 q2)
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g16 _k30 3 m3 m0 m1 m6 x1 x3 x0 w7 w3 av ie q1 q0 q4 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g16 _k30 4 m3 m0 m1 m6 x1 x3 x0 w7 w3 av ie q1 q0 q2 q8 j9
     ·rcases fee73 with ⟨q6,j7,j9⟩
      ·exact FQ.g16 _k30 5 m3 w9 m0 m6 x1 x3 x0 w7 w3 av ie q1 q0 q2 q8 j9
  ·have fee73:=LocalBands73.middle mix q1 (by decide) hp
   rcases id hp with q0|⟨q0,q7⟩|q0
   ·exact False.elim (FQ.f3 _k20 1 q1 q0)
   ·rcases fee73 with ⟨q4,q5,j5⟩|⟨q4,q5⟩
    ·exact FQ.g15 _k29 5 m4 x1 x0 w7 um ut uv cm hg ie ef gr q1 q7 j5
    ·exact False.elim (FQ.f3 _k20 2 q0 q4)
   ·rcases fee73 with ⟨q4,q5,j5⟩|⟨q4,q5⟩
    ·exact False.elim (FQ.f3 _k20 3 q0 q4)
    ·exact FQ.g16 _k30 6 m3 m4 m1 x1 x0 w6 ut uv av cm ie gr her hw q0 q5
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,q7⟩
   ·exact FQ.g16 _k30 7 m3 m4 m1 x1 x0 w6 ut uv av cm ie gr her hw q1 q7
  ·have fee73:=LocalBands73.high mix q1 (by decide) (by decide)
   rcases fee73 with ⟨q0,q7⟩
   ·exact FQ.g16 _k30 8 m3 m4 m1 x1 x0 w6 ut uv av cm ie gr her hw q1 q7
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w7:=h.pay.pos;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have x0:=h.cz;have x1:=h.bi;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j1|j1
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j1 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8⟩:=mixCell
     exact FQ.g17 _k34 0 m2 m0 m1 h.q.ha x1 x3 x0 w7 w3 av hg ie hk hL q0 q2 q8
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7⟩:=mixCell
      exact FQ.g16 _k30 9 m2 m0 m1 x1 x3 x0 w7 um ut hg ie hk hL q0 q6 j7
     ·have q2:=q0
      obtain ⟨q6,j7⟩:=mixCell
      exact False.elim (FQ.f2 _k19 0 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8,j2⟩:=mixCell
     exact FQ.g17 _k34 1 m2 m0 m1 h.q.ha x1 x3 x0 w7 w3 av hg ie hk wax1 q0 q2 j2
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact FQ.g16 _k30 10 m2 m0 m1 x1 x3 x0 w7 um ut hg ie hk wax1 q0 q6 y6
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k19 1 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8,j2⟩:=mixCell
     exact FQ.g17 _k34 2 m2 m0 m1 h.q.ha x1 x3 x0 w7 w3 av hg ie hk wax1 q0 q2 j2
    ·rcases nearDiv53 nuq with q4|⟨q4,q5⟩
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact FQ.g16 _k30 11 m2 m0 m1 x1 x3 x0 w7 um ut ie hk j1 wax1 q0 q4 y6
     ·have q2:=q0
      obtain ⟨q6,j7,j9,y6⟩:=mixCell
      exact False.elim (FQ.f2 _k19 2 hg q5 q6)
   ·rcases nu with q0|q0
    ·have q4:=q0
     obtain ⟨q2,q8,j8⟩:=mixCell
     exact FQ.g17 _k34 3 m2 h.q.hr x1 x3 x0 w7 w3 re ut av ur ie hs lmu j1 q0 j8
    ·have q4:=q0
     obtain ⟨q2,q8,j8⟩:=mixCell
     exact FQ.g15 _k29 6 m2 h.q.hr x1 x3 x0 w7 w3 re ur ie hs rv j1 wax0 j8
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q0|q0
   ·exact FQ.g17 _k34 4 h.q.he.2 m0 h.q.ha x1 x3 x0 w7 w3 av cm ie hk hL lmu2 j1 y2 q0
   ·exact FQ.g16 _k30 12 m1 x1 x3 x0 w7 re ut uk ue cm ie hk lmu2 j1 y2 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w3:=h.pay.pole.1;have w6:=h.pay.floor;have w7:=h.pay.pos;have w8:=h.q.he.1;have w9:=h.q.he.2;have m0:=h.q.hv.1;have m1:=h.q.hv.2;have m2:=h.q.hc;have m3:=h.q.hL;have m4:=h.q.hi;have m6:=h.q.ha;have x0:=h.cz;have x1:=h.bi;have x3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,y3⟩|⟨j1,y3⟩|⟨j1,y3⟩
  ·have both73:=mainBands73 (by decide) (one j1) (mainY j1) (mainY j1)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k24 3 m0 m1 m6 h.b0 x3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k24 4 m0 m1 m6 h.b0 x3 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q0,q7,j4⟩
    ·exact FQ.g16 _k30 13 m2 m0 m1 x3 x0 w7 ut av hg ie la hw high.eq wax0 wax1 j4
   ·rcases fee73 with ⟨q0,q7⟩
    ·rcases splitGap53 h.q.hp (by decide) (57) with q4|q4
     ·exact FQ.g16 _k30 14 m2 m3 m0 m6 x1 x0 w7 w3 av hg ie la high.eq wax0 q7 q4
     ·exact FQ.g16 _k30 15 m2 m3 w8 m4 x1 x3 x0 w7 ut av ie high.eq j1 wax0 q7 q4
   ·rcases fee73 with ⟨q0,q7,j4,j3⟩
    ·exact FQ.g16 _k31 0 m2 m0 m6 x1 x3 x0 w7 w3 av hg ie la high.eq wax0 wax1 j3
   ·rcases fee73 with ⟨q0,q7,j4⟩
    ·rcases step53 r (89) with q4|q4
     ·exact FQ.g16 _k31 1 m2 m3 m0 m1 m6 x0 w7 w3 av hg ie la high.eq wax0 j4 q4
     ·rcases h.vCases with q2|⟨q2,q8,j8,j2,o7,o2⟩
      ·rcases h.uCases with q6|⟨q6,j7,j9,y6,o6⟩
       ·rcases step53 a (0) with q3|q3
        ·exact FQ.g16 _k31 2 m2 m3 w8 m4 x1 x0 w7 w3 high.eq j1 wax0 j4 q4 q2 q6 q3
        ·rcases step53 e (0) with j0|j0
         ·rcases step53 k (83) with y0|y0
          ·exact False.elim (FQ.f7 _k23 0 m0 h.b0 x3 ie wax0 q4 j0 y0)
          ·exact FQ.g16 _k31 3 m2 m3 w8 m4 x1 x0 w7 w3 hg high.eq wax0 j4 q2 q6 q3 y0
         ·rcases h.highCash64 high with ⟨y0,o4⟩|y0|⟨y0,o4,o9,t1⟩|⟨y0,o4,o9,t1⟩
          ·rcases splitGap53 h.q.hp (by decide) (44) with y9|y9
           ·exact False.elim (FQ.f2 _k19 3 w9 q4 y9)
           ·exact FQ.g15 _k29 7 m2 m3 m1 x1 x3 x0 w7 j1 wax0 j4 q2 q6 j0 y0 y9
          ·exact FQ.g16 _k31 4 m2 m3 x1 x3 x0 w7 w3 high.eq j1 wax0 j4 q4 q2 q6 j0 y0
          ·exact FQ.g16 _k31 5 m2 m3 m0 m1 x1 x3 x0 w7 w3 hg high.eq wax0 j4 q6 j0 o4
          ·exact FQ.g16 _k31 6 m2 m3 w9 m0 h.b0 x3 x0 w7 w3 w6 hg high.eq wax0 j4 q6 o9
       ·exact FQ.g16 _k31 7 m2 m3 m0 m1 x1 x3 x0 w7 um hg ie high.eq wax0 j4 j7 j9
      ·exact FQ.g16 _k31 8 m2 m3 m1 x1 x3 x0 w7 w3 hg ie high.eq wax0 j4 q2 q8 o2
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
    ·rcases h.cash67 with q4|⟨q4,q5⟩
     ·exact False.elim (FQ.f1 _k18 1 q0 q4)
     ·rcases fee73 with ⟨q2,q8,j8,_⟩
      ·rcases splitGap53 h.modT (by decide) (46) with q6|q6
       ·exact FQ.g16 _k31 9 m2 m0 x1 x0 w6 av ie lm high.eq high.w2 j1 wax0 wax1 q5 j8 q6
       ·exact FQ.g16 _k31 10 m2 m0 m1 x1 x0 w6 av ie lm high.eq high.w2 j1 wax0 wax1 j8 q6
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·rcases step53 p (373) with q2|q2
      ·exact FQ.g16 _k31 11 m2 m0 m1 x1 x0 ut ie high.eq j1 wax0 wax1 q0 j4 j3 j5 q2
      ·exact FQ.g16 _k31 12 m2 m0 m1 m6 x1 x0 ut ie lm high.w2 j1 wax0 wax1 q0 j5 q2
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·rcases h.vCases with q2|⟨q2,q8,j8,j2,o7,o2⟩
      ·exact FQ.g16 _k31 13 m2 w9 m6 x1 x0 ut lm high.eq j1 wax0 wax1 q0 q7 j3 j5 q2
      ·exact False.elim (FQ.f6 _k22 0 w9 m4 high.w2 j4 q2 q8)
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·exact FQ.g16 _k31 14 m2 m0 m1 x1 x0 ut ie lm high.eq j1 wax0 wax1 q0 q7 j3 j5
    ·rcases fee73 with ⟨q4,q5,j5,_⟩
     ·exact FQ.g16 _k31 14 m2 m0 m1 x1 x0 ut ie lm high.eq j1 wax0 wax1 q0 q7 j3 j5
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
     ·rcases h.cash67 with q4|⟨q4,q5⟩
      ·exact False.elim (FQ.f1 _k18 1 q0 q4)
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g16 _k31 15 m2 m3 m0 m1 x1 x0 w6 av ie lm high.eq high.w2 j1 wax0 q5 q8
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 0 m2 m3 m0 m1 x1 x0 ut ie high.eq high.w2 j1 wax0 q0 j4 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 1 m2 m3 w9 x1 x0 ut ie lm high.eq high.w2 j1 wax0 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 2 m2 m3 m0 m1 x1 x0 ut ie lm high.eq j1 wax0 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 2 m2 m3 m0 m1 x1 x0 ut ie lm high.eq j1 wax0 q0 q7 j3 q5
    ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3⟩|⟨q0,q7,j4,j3,y5⟩|⟨q0,q7,j4,j3,y5⟩
     ·rcases h.cash67 with q4|⟨q4,q5⟩
      ·exact False.elim (FQ.f1 _k18 1 q0 q4)
      ·rcases fee73 with ⟨q2,q8⟩
       ·exact FQ.g16 _k32 3 m2 m3 m0 m1 x1 x0 w6 av ie lm high.eq high.w2 j1 ge8 q5 q8
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 4 m2 m3 m0 m1 x1 x0 ut ie high.eq high.w2 j1 ge8 q0 j4 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 5 m2 m3 w9 x1 x0 ut ie lm high.eq high.w2 j1 ge8 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 6 m2 m3 m0 m1 x1 x0 ut ie lm high.eq j1 ge8 q0 q7 j3 q5
     ·rcases fee73 with ⟨q4,q5⟩
      ·exact FQ.g16 _k32 7 m2 m3 w9 m0 x1 x0 ut ie lm high.eq j1 ge8 q0 q7 j3 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j1 with q0|⟨q0,q7⟩|q0
   ·exact FQ.g16 _k32 8 m3 m0 m6 x1 x3 x0 w7 w3 av ie la high.eq j1 y3 y2 q0
   ·exact FQ.g16 _k32 9 m0 m6 x1 x3 x0 w7 w3 av ie la high.eq j1 y3 y2 q0 q7
   ·rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6⟩|⟨q4,q5,j5,j6,o3⟩|⟨q4,q5,j5,j6,o3⟩
    ·rcases h.cash67 with q2|⟨q2,q8⟩
     ·exact False.elim (FQ.f1 _k18 1 q4 q2)
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k22 1 w9 m0 m1 m6 lm j1 q6)
      ·rcases h.uCases with q3|⟨q3,y1,o8,t2,t3⟩
       ·rcases splitGap53 h.modT (by decide) (23) with j0|j0
        ·rcases step53 w (341) with y0|y0
         ·exact FQ.g16 _k32 10 m3 w8 m4 m6 x1 x0 un av high.eq j1 y3 y2 q0 q8 j0 y0
         ·exact FQ.g16 _k32 11 m3 x1 x0 w6 ie lm high.eq high.w2 j1 y3 y2 q0 q8 q3 j0 y0
        ·rcases h.vCases with y0|⟨y0,o4,o9,t1,t4,w1⟩
         ·rcases step53 a (0) with y9|y9
          ·rcases step53 w (341) with o1|o1
           ·exact FQ.g16 _k32 12 m3 m6 x1 x0 w6 ie high.eq j1 y3 y2 q0 q8 q3 j0 y0 o1
           ·exact False.elim (FQ.f7 _k23 1 m0 ie lm high.eq j1 q6 y9 o1)
          ·rcases splitGap53 h.modT (by decide) (24) with o1|o1
           ·rcases step53 e (0) with o0|o0
            ·exact FQ.g16 _k32 13 m3 m0 x1 x0 w6 ie lm high.eq j1 y3 y2 q0 q3 j0 y9 o0
            ·exact FQ.g16 _k32 14 m3 m1 x1 x0 lm high.eq j1 y3 y2 q0 q8 q6 q3 y0 o1 o0
           ·rcases step53 k (180) with o0|o0
            ·exact False.elim (FQ.f8 _k24 5 m0 m1 ie lm high.eq j1 q0 o0)
            ·exact FQ.g16 _k32 15 m3 x1 x0 w6 ie lm high.eq j1 y3 y2 q8 q6 q3 y0 y9 o0
         ·exact False.elim (FQ.f2 _k19 4 un j0 t4)
       ·rcases splitGap53 h.q.hp (by decide) (85) with j0|j0
        ·exact False.elim (FQ.f6 _k22 2 w9 m0 m1 lm j1 o8 j0)
        ·exact FQ.g16 _k33 0 m3 x1 x0 w6 um uv ie lm high.eq j1 y3 y2 q0 q8 o8 j0
    ·rcases splitGap53 h.q.hp (by decide) (84) with q2|q2
     ·exact False.elim (FQ.f6 _k22 1 w9 m0 m1 m6 lm j1 q2)
     ·rcases h.vCases with q6|⟨q6,j7,j9,y6,o6,t5⟩
      ·rcases step53 r (170) with q3|q3
       ·exact False.elim (FQ.f5 _k21 0 m6 high.eq j1 q5 q2 q3)
       ·rcases step53 p (158) with j0|j0
        ·exact FQ.g16 _k33 1 m3 w9 m0 m1 x1 x0 ut high.eq j1 y3 y2 q0 q4 q5 j6 j0
        ·rcases step53 e (0) with y0|y0
         ·exact FQ.g16 _k33 2 m3 x1 x0 ut ie high.eq j1 y3 y2 q0 q4 q5 j6 q6 q3 y0
         ·exact FQ.g16 _k33 3 m3 m1 x1 x0 ut high.eq j1 y3 y2 q0 q4 j5 q6 q3 j0 y0
      ·exact FQ.g16 _k33 4 m3 m1 x1 x0 w3 ie high.eq high.w2 j1 y3 y2 q0 j6 q6 j7 t5
    ·rcases h.vCases with q2|⟨q2,q8,j8,j2,o7,o2⟩
     ·exact FQ.g16 _k33 5 m3 w9 m6 x1 x0 ut lm high.eq j1 y3 y2 q0 q4 q5 j6 q2
     ·exact False.elim (FQ.f6 _k22 0 w9 m4 high.w2 j5 q2 q8)
    ·exact FQ.g16 _k33 6 m3 m0 m1 x1 x0 ut ie lm high.eq j1 y3 y2 q0 q4 q5 j6
    ·exact FQ.g16 _k33 7 m3 w9 m0 x1 x0 ut ie lm high.eq j1 y3 y2 q0 q4 q5 j6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j1 with q0|⟨q0,q7,j4⟩|q0
   ·exact FQ.g16 _k33 8 m3 m0 m6 x1 x3 x0 w7 w3 av ie la high.eq j1 y3 y2 q0
   ·exact FQ.g16 _k33 9 x1 x3 x0 w7 w3 un av ie lm la high.w2 j1 y3 y2 q0 q7
   ·exact FQ.g16 _k33 10 m3 m0 m1 x1 x0 w3 w6 av ie lm high.eq high.w2 j1 y3 y2 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k33 11 m3 m0 m1 m6 x1 x0 w7 w3 av ie lm la high.w2 j1 y3 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x311
section ProofsLocalPay71PriceProofG12863x201
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ij:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def ik:=m 4 (a (s v3 v4) v7)
def il:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def im:=a (a (a (a (a (a (a (m 24119753800 (s v0 v1)) (m 22821408159 v1)) (m (-25096510666) v2)) (m 4911151660 v3)) (m 15563350517 (s v4 v5))) (m (-20474486177) v6)) (m (-3754668539) (s v7 v5))) (m 567838602 v8)
def io:=s (m 8 v3) (m 4 v7)
def ip:=m 2 (k 128)
def iq:=a (a ij (k 21)) (m 15 v15)
def ir:=a (a ij (k 31)) (m 15 v15)
def it:=m 4 (a (s v4 v7) v5)
def iu:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iv:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iw:=m 3 (k 128)
def ix:=s (s (s (a (m 5 (a (a io v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iy:=m (-2) (k 128)
def iz:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iA:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iB:=m 4 (a (s v0 v1) v2)
def iC:=s v10 (m 2 v5)
def iD:=s (m 4 v11) (m 2 (a v4 v0))
def iE:=s (a (m 3 v6) v2) (m 2 v0)
def iF:=s (s io (k 34)) (m 31 v0)
def iG:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def iH:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iI:=m (-6) (k 128)
def iJ:=m (-3) (k 128)
def iK:=m 2 v11
def iL:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iM:=s v1 (m 2 v0)
def iN:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def iO:=s v4 v6
def iP:=m 2 (a (k 42) z1)
def dI:=L v0 z0
def fZ:=L (k 2) v0
def gV:=L ip v0
def hF:=E v0 (k 128)
def fu:=L (k 128) v0
def fz:=L (m 4 v0) v1
def hV:=L v1 (k 128)
def i3:=L v1 ip
def ic:=L v1 iw
def ih:=L (k 2) v1
def gB:=L iM (m 4 z0)
def gC:=L v0 (a z1 (s v0 v1))
def gG:=L (a z1 z1) v0
def gH:=L (s v0 v1) (m 2 z0)
def f:=L z0 v0
def gJ:=L v1 (k 174)
def gK:=L (m 4 (a (k 43) z1)) iM
def gL:=L (a (k 174) z1) v1
def gO:=L iM (m 4 (k 43))
def gS:=L z1 v0
def gW:=L v1 (k 180)
def h0:=L (m 4 (a (k 44) z1)) iM
def h7:=L (a (s v0 (m 2 v1)) z1) v2
def hd:=L v2 (s v0 (m 2 v1))
def he:=L ip iB
def hn:=L iB (k 128)
def gm:=E iB ip
def gn:=L iw iB
def hC:=L (k 128) v1
def gu:=L (a v2 v0) v3
def hG:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def hH:=L iP (s v4 v3)
def hI:=L (k 3) v5
def hJ:=L v4 (k 86)
def ft:=L v0 z1
def B:=L z0 v1
def hK:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hL:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hM:=E v4 z1
def hN:=E v5 z1
def dk:=L (a v2 v1) z1
def cL:=L z0 v3
def e5:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fv:=L (s (m 2 v5) (m 2 v2)) v6
def fw:=L v5 (a v7 v2)
def hO:=E it (k 128)
def fx:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hP:=E it ip
def hQ:=L iw it
def fy:=L (a v1 v0) z1
def e:=L z0 v2
def fA:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def e6:=L (k 128) v6
def fB:=L (a v7 z1) v5
def fC:=E v5 (s (a (m 2 v6) v2) v7)
def hR:=E it (m 0 (k 128))
def hS:=E it (m 1 (k 128))
def gv:=E it iw
def hT:=L v4 (k 69)
def hU:=E v5 (s (a (m 2 v6) v8) v7)
def hW:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def gw:=E v3 (s (a (m 2 v4) v5) v6)
def gx:=E v4 (k 128)
def gy:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def hX:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def hY:=L (s (s (s (s (a iN (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def hZ:=L (s v6 v0) (m 2 (k 42))
def i0:=L v8 (k 373)
def i1:=L (s (a (a (s iN (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def i2:=L iP (s v6 v0)
def i4:=L (s v8 (m 2 v2)) (m 4 (k 42))
def gz:=L v9 (k 146)
def bG:=L v5 z1
def i5:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def i6:=E v7 (s (a (m 2 v5) v6) v4)
def i7:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def i8:=E v5 (k 128)
def i9:=E (m 4 (a (s v8 v4) v7)) (m 6 (k 128))
def ia:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def ib:=L (s v9 (m 2 v1)) (m 4 (k 42))
def ie:=L v10 (k 146)
def ig:=L v8 (k 106)
def j:=T (a (a (a (a (a (a im (m 456632531 v9)) (m 677170546 v10)) (m 100 v11)) (m 840560609 v12)) (m 59803153 v13)) (m 759257675 v14)) z0
def b:=L z0 v8
def fD:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def o:=L z0 v11
def y:=L z0 v9
def M:=L z0 v10
def be:=L z0 v5
def fE:=L (a v6 v5) (a v4 v0)
def b2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def gA:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def b6:=L z0 v13
def ii:=L z0 v14
def b8:=L (k 128) v11
def bW:=L (m 0 (k 128)) v14
def l:=L (n (k 128)) v12
def b9:=L (a v0 v2) z1
def x:=L z0 v4
def d:=L (m 2 v5) v10
def g0:=L (s (m 5 iF) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def b7:=L (a (a v6 v0) v2) z1
def w:=E ik (k 128)
def z:=L (m (-4) (k 128)) v13
def q:=L v10 z0
def bd:=L (a v2 v5) z1
def cI:=L v5 (a v3 v0)
def fd:=L (m 2 v2) (a v3 v0)
def fe:=L z0 (a (a v3 v7) v0)
def g1:=L ik (n (k 128))
def ff:=L (m 3 ik) v13
def gD:=L iy v14
def gE:=L ik iy
def gF:=L (a iI (m 1 ik)) v14
def b5:=L v15 (a (a (m 2 v4) v0) z1)
def t:=L iJ v14
def fg:=L v3 (s v15 (m 2 v7))
def h:=L z0 v6
def cW:=L (a v4 (m 2 v7)) (m 2 v15)
def fh:=L (s il (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bq:=L v15 z1
def fi:=L z0 (a iq iL)
def dJ:=L z0 (a iq iG)
def cJ:=L z0 (a iq iH)
def cX:=L z0 (a iq iA)
def g2:=L z0 (a (m 6 iq) iu)
def fj:=L z0 (a (m 12 iq) iv)
def dK:=L v7 (a v4 v0)
def bM:=L (s il (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dL:=L z0 (a ir iL)
def co:=L v6 z0
def dM:=L z0 (a ir iH)
def dN:=L z0 (a ir iA)
def dO:=L z0 (a (m 6 ir) iu)
def dP:=L z0 (a (m 12 ir) iv)
def da:=L v15 (m 2 v4)
def cp:=L v6 v4
def gI:=L z0 (a ir iG)
def fk:=L (s il (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ce:=L (s il (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cf:=L (s il (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dQ:=L (a (a iF v15) v6) v9
def g3:=L (a v2 (m 3 v5)) v15
def cY:=L (s (a (a (s (m 5 (a (a io v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dR:=L (s (m 2 v7) (m 2 v0)) v15
def cg:=E ik ip
def cq:=L (m (-8) (k 128)) v13
def ba:=L iI v14
def cr:=L (s (a (s (m 5 (a (a io v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bC:=L v6 z1
def ch:=L iw ik
def cs:=L (m (-12) (k 128)) v13
def i:=T (a (a (a (a (a (a (a (a im (m 30000005000 v6)) (m 456632531 v9)) (m 677170546 v10)) (m (-8456010864) v11)) (m 100 v12)) (m 840560609 v13)) (m 59803153 v14)) (m 759257675 v15)) z0
def D:=L (n (k 128)) v13
def N:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bl:=L (s v11 (k 128)) v8
def J:=L (a v0 v2) v6
def g4:=L (a (m (-12) (k 128)) (m 3 ik)) v14
def db:=L (s iK v0) v4
def g5:=L (a iI (m 1 ik)) v15
def br:=L (m (-12) (k 128)) v14
def bb:=L iI v15
def ct:=L ip v11
def cu:=E v8 v11
def dc:=E v11 iw
def dd:=L iK (m 3 v8)
def fl:=L (m 4 (k 128)) v11
def fm:=L (m 4 (k 128)) v8
def gM:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dS:=L v11 v4
def dT:=L (a (k 128) v6) v4
def gN:=L ip ik
def g6:=L (s (m 3 ik) (m 15 (k 128))) v14
def g7:=L (m 2 v5) (a v4 v0)
def bs:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fo:=L (m 2 v2) v4
def U:=E v11 (k 128)
def gP:=L (m 4 (k 128)) v13
def dU:=L (m 9 (k 128)) v14
def g8:=L (m 6 (k 128)) v15
def cZ:=E ik iw
def cv:=L (m (-4) (k 128)) v15
def g9:=L (m 2 (a (k 57) z1)) iO
def bk:=L v5 z0
def ga:=L (m 4 (a z0 z1)) iC
def gQ:=L v7 (k 141)
def gR:=L (a (k 141) z1) v7
def d0:=E ik (m 5 (k 128))
def bV:=L (m 0 (k 128)) v15
def gb:=L (a (k 89) z1) v4
def gT:=L v3 (k 83)
def bt:=L z0 v16
def V:=L (a v2 (m 3 v5)) v16
def gU:=L ik z0
def de:=L (a iK v16) (a v7 v4)
def bD:=L (a (a iF v16) v6) v9
def fp:=L v7 v4
def gX:=L (m 5 (k 128)) ik
def bf:=L (m (-4) (k 128)) v14
def df:=L (m 7 (k 128)) ik
def gc:=L (m (-5) (k 128)) v14
def dg:=L iD v16
def gY:=L v16 (k 128)
def dV:=L ip v13
def gd:=L ip v14
def gZ:=L v16 ip
def gf:=L v16 (s (m 4 v11) (k 128))
def cK:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def h1:=L (a v4 z1) v7
def I:=E v7 (s (a iK v16) v4)
def h2:=L (m (-9) (k 128)) v14
def h3:=L iO (m 2 (k 57))
def h4:=L (a (k 69) z1) v3
def h5:=L v16 z1
def h6:=L (k 2) v16
def gg:=L (k 2) v10
def fq:=L (k 3) v16
def h8:=E ik (m 4 (k 128))
def bN:=L iy v15
def h9:=L v4 (k 89)
def bE:=L v2 z0
def ha:=L v16 z0
def hb:=L (a z0 z1) v16
def hc:=L (a (k 83) z1) v3
def gh:=E v2 z1
def gi:=E v16 z1
def bg:=G (m 2 (s (m 3 v4) iK)) (a (m 3 (s v16 v0)) v6)
def bm:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bi:=E ik (m 6 (k 128))
def bF:=L (s (a (a (s (m 5 (a (a io v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bj:=L iJ v15
def gj:=L iO (m 2 (k 42))
def fr:=L iC (m 4 (k 42))
def dW:=L (a (k 106) z1) v3
def d1:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cw:=L iP iO
def gk:=L v3 (k 106)
def hf:=L iC (m 4 (k 43))
def hg:=L (m 4 (a (k 43) z1)) iC
def gl:=L iO (m 2 (k 43))
def hh:=L iC (m 4 (k 44))
def hi:=L (a (k 180) z1) v10
def hj:=L (a (k 86) z1) v4
def hk:=L (m 2 (a (k 43) z1)) iO
def hl:=L iE iz
def hm:=L (a (k 373) z1) v9
def dh:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def di:=L (s ix (m 20 iz)) (m 2 v9)
def ho:=L v9 (k 399)
def hp:=L (a (k 399) z1) v9
def dX:=L (k 2) iE
def dY:=L (s ix (m 20 iE)) (m 2 v9)
def dZ:=L iz z0
def e0:=L (s (s (a (m 5 (a (a io v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e1:=L (m (-8) (k 128)) v14
def e2:=L (m 8 (k 128)) ik
def d2:=E v11 ip
def hq:=L ik (m 9 (k 128))
def hr:=E ik (m 10 (k 128))
def e3:=L (m 11 (k 128)) ik
def hs:=L ik (m 15 (k 128))
def ht:=E ik (m 16 (k 128))
def hu:=L (m 17 (k 128)) ik
def cx:=L (m 4 (s (s (a v16 iK) v7) v4)) v17
def hv:=L v17 (k 128)
def hw:=L v17 ip
def hx:=L v17 iw
def dj:=L (s v17 (k 128)) v13
def hy:=L (s v16 (k 128)) v13
def go:=L (a iy (m 2 v16)) v15
def e4:=L (a iJ (m 3 v17)) v14
def gp:=L iD v17
def hz:=L (m 4 v11) v13
def hA:=E v3 (s v4 v7)
def gq:=L (a iy (m 2 v17)) v15
def gr:=L (a iJ (m 3 v18)) v14
def hB:=L (m 4 (s (s (a v16 iK) v7) v4)) v18
def hD:=L (s v18 (k 128)) v13
def fs:=L iD v18
def gs:=L (a iy (m 2 v18)) v15
def hE:=L v18 (s (m 4 v11) (k 128))
def A:Int:=456632531
def W:Int:=119606306
def b0:Int:=1518515350
def b1:Int:=200
def b3:Int:=1681121218
def b4:Int:=1135677204
def bc:Int:=2596691282
def bh:Int:=1369897593
def bn:Int:=11808681978
def bo:Int:=44091866133
def bp:Int:=567838602
def bu:=-7021901140
def bv:Int:=10454340886
def bw:Int:=358818918
def bx:Int:=4555546050
def bz:Int:=59803153
def bA:Int:=759257675
def bB:Int:=840560609
def bH:Int:=1298345641
def bI:Int:=1354341092
def bJ:Int:=2283162655
def bK:Int:=4566366312
def bL:Int:=5043363654
def bO:Int:=10086727308
def bP:Int:=1200
def bQ:Int:=15580147692
def bR:Int:=29140322376
def bS:Int:=677170546
def bT:Int:=717637836
def bU:Int:=9111092100
def bX:Int:=299015765
def bY:Int:=3385852730
def bZ:Int:=3407031612
def ca:Int:=3796288375
def cb:Int:=4202803045
def cc:Int:=6814063224
def cd:Int:=913265062
def ci:Int:=179409459
def cj:Int:=20501
def ck:Int:=22648594171
def cl:Int:=2277773025
def cm:Int:=2521681827
def cn:Int:=2839193010
def cy:Int:=11356772040
def cz:Int:=1196063060
def cA:Int:=12875551950
def cB:Int:=15185153500
def cC:Int:=4566325310
def cD:Int:=47627594115
def cE:Int:=6849487965
def cF:Int:=7790073846
def cG:Int:=8431221613
def cH:Int:=9132630119
def cM:Int:=16811212180
def cN:Int:=1703515806
def cO:Int:=23617363956
def cP:Int:=25096510666
def cQ:Int:=2739795186
def cR:Int:=33177801872
def cS:Int:=3653060248
def cT:Int:=3895036923
def cU:Int:=8665820199
def cV:Int:=9132650620
def d3:Int:=141704183736
def d4:Int:=14697288711
def d5:Int:=18265301240
def d6:Int:=19051037646
def d7:Int:=20908681772
def d8:Int:=574679789
def d9:Int:=70852091868
def dl:=-44091866133
def dm:Int:=1015755819
def dn:Int:=10759872804
def dp:Int:=13628126448
def dq:Int:=1435275672
def dr:Int:=18222184200
def ds:Int:=19681136630
def dt:Int:=20173454616
def du:Int:=20564327426
def dv:Int:=2314460378
def dw:Int:=24410729503
def dx:Int:=31030616328
def dy:Int:=31160295384
def dz:Int:=4063023276
def dA:Int:=45903677946
def dB:Int:=4911151660
def dC:Int:=5352062716
def dD:Int:=62726045316
def dE:Int:=7592576750
def dF:Int:=8033129822
def dG:Int:=8126046552
def dH:Int:=897047295
def e7:=-132275598399
def e8:=-140438022800
def e9:=-70219011400
def ea:=-84262813680
def eb:Int:=10157558190
def ec:Int:=104543408860
def ed:Int:=105099593196
def ee:Int:=11388865125
def ef:Int:=118086819780
def eg:Int:=12608409135
def eh:Int:=12983456410
def ei:Int:=129918386181
def ej:Int:=132711207488
def ek:Int:=13543410920
def el:Int:=13698955429
def em:Int:=13698975930
def en:Int:=147949676482
def eo:Int:=15681511329
def ep:Int:=17713022967
def er:Int:=18265280739
def es:Int:=1826530124
def et:Int:=18265547252
def eu:Int:=190510376460
def ev:Int:=19529511647
def ew:Int:=209086817720
def ey:Int:=213581649828
def ez:Int:=21727070004
def eA:Int:=222886676314
def eB:Int:=2267606154
def eC:Int:=22713544080
def eD:Int:=236173639560
def eE:Int:=2392126120
def eF:Int:=25293664839
def eG:Int:=25507912952
def eH:Int:=25966912820
def eI:Int:=29394577422
def eJ:Int:=29810061198
def eK:Int:=30370307000
def eL:Int:=3180522184
def eM:Int:=33622424360
def eN:Int:=338585273
def eO:Int:=43039491216
def eP:Int:=433030903
def eQ:Int:=44729592258
def eR:Int:=4542708816
def eS:Int:=4566448316
def eT:Int:=463078283
def eU:Int:=478425224
def eV:Int:=48265259737
def eW:Int:=48265322740
def eX:Int:=51933825640
def eY:Int:=52271704430
def eZ:Int:=54796395744
def f0:Int:=5678386020
def f1:Int:=5777213466
def f2:Int:=598031530
def f3:Int:=6074061400
def f4:Int:=6724484872
def f5:Int:=7417073159
def f6:Int:=78724546520
def f7:Int:=80003893969
def f8:Int:=8405606090
def f9:Int:=866061806
def fa:Int:=86908280016
def fb:Int:=91326916220
def fc:Int:=97642918012
def fF:=-1227787915
def fG:=-280876045600
def fH:=-6990788138
def fI:=-77240912540
def fJ:Int:=103867651280
def fK:Int:=114997749746
def fL:Int:=116845310246
def fM:Int:=125452090632
def fN:Int:=129895501758
def fO:Int:=139683426206
def fP:Int:=144847133360
def fQ:Int:=159331846696
def fR:Int:=164345776360
def fS:Int:=173816560032
def fT:Int:=183614711784
def fU:Int:=245693834124
def fV:Int:=273856705908
def fW:Int:=310306163280
def fX:Int:=327637803678
def fY:Int:=354102094696
@[reducible] def c0:List FQ.C:=[p [dI,fZ] [1,1],p [fZ,dI] [1,1],p [gV,hF] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fu,fz,hV] [4,1,1],p [fu,fz,i3] [4,1,1],p [fu,fz,ic] [4,1,1],p [dI,ih,gB] [2,1,1],p [gC,gG,gH] [1,1,1],p [f,gJ,gK] [2,1,1],p [dI,gL,gO] [2,1,1],p [gS,gW,h0] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [h7,hd] [1,1],p [he,hn] [1,1],p [gm,gn] [1,1],p [gn,gm] [1,1]]
@[reducible] def c3:List FQ.C:=[p [f,hC,gu,hG,hH,hI,hJ] [3,4,3,1,2,3,8],p [ft,B,hK,hL,hM,hN] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [f,B,dk,cL,e5,fv,fw,hO,fx] [1,51,43,2,2,1,4,-1,1],p [f,B,dk,cL,e5,fv,fw,hP,fx] [1,51,43,2,2,1,4,-1,1],p [f,B,dk,cL,e5,fv,fw,hQ,fx] [1,51,43,2,2,1,4,1,1],p [f,fy,e,cL,fA,e6,fB,fC,hR] [14,6,1,2,2,2,5,-1,1],p [f,fy,e,cL,fA,e6,fB,fC,hS] [14,6,1,2,2,2,5,-1,1],p [f,fy,e,cL,fA,e6,fC,gv,hT] [56,24,4,8,8,8,-4,-1,20]]
@[reducible] def c5:List FQ.C:=[p [ft,B,dk,cL,e5,e6,fB,hU,gv,hW] [4,8,2,2,2,4,2,-2,1,2],p [ft,B,dk,gw,gx,gy,hX,hY,hZ,i0] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c6:List FQ.C:=[p [f,B,e,gw,gx,gy,i1,i2,i4,gz,bG] [105,48,2,60,120,-10,1,100,4,1,55]]
@[reducible] def c7:List FQ.C:=[p [f,B,gu,i5,i6,i7,i8,i9,ia,ib,ie,ig] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c8:List FQ.C:=[p [j,b,f,fD,c,o,y,M,be,fE,b2,r,gA,g,b6,ii] [1,bp,6229357116,3200,bH,100,A,bS,3882457534,7926230844,3882454334,8665800999,-4911138860,bB,bz,bA],p [j,b,f,fD,c,y,M,be,fE,b2,r,gA,g,b6,b8,bW] [1,bp,6229357116,3200,bH,A,bS,3882457534,7926230844,3882454334,8665800999,-4911138860,bB,bz,100,bA],p [j,b,l,e,b9,x,c,d,g0,b7,r,w,z,q,b8,bW] [3,cN,cm,87210523201,47681184211,8028094074,cT,20452818153,A,8028046074,53395412457,-8249689055,ci,29380487259,300,cl],p [j,b,l,f,c,o,y,d,bd,cI,b7,fd,fe,g1,ff,gD] [12,cc,bO,fV,bQ,bP,5479590372,dG,32796263452,92655827180,fU,11334015208,d3,44537138043,bT,bU],p [j,b,l,f,c,y,d,bd,cI,b7,fd,fe,g1,ff,b8,bW] [12,cc,bO,fV,bQ,5479590372,dG,32796263452,92655827180,fU,11334015208,d3,44537138043,bT,bP,bU],p [j,b,l,f,c,o,y,d,bd,cI,b7,fd,fe,ff,gE,gF] [12,cc,bO,fV,bQ,bP,5479590372,dG,32796263452,92655827180,fU,11334015208,d3,bT,35426045943,bU]]
@[reducible] def c9:List FQ.C:=[p [j,b,l,b9,c,o,b5,d,bd,g0,b7,b2,w,z,q,t,fg] [12,cc,bO,9255463312,bQ,bP,ey,42650669186,14096454260,es,213581457828,32112376296,-86394168677,bT,78361345610,bU,ey],p [j,b,l,h,e,x,c,o,d,r,w,z,q,t,cW,fh,bq] [2,b4,b3,6063741557,30133430560,14484774839,bc,b1,bn,44729551256,bu,W,bv,b0,cj,A,bK],p [j,b,l,h,e,b9,x,c,o,b5,d,r,w,z,q,t,fi] [2,b4,b3,26612246454,34699878876,bK,dC,bc,b1,cC,bn,eQ,bu,W,bv,b0,A],p [j,b,l,h,e,c,o,b5,M,be,b2,r,w,z,t,dJ,cJ] [10,f0,f8,45663208090,112861273760,eh,1000,45663458110,6771705460,72423976700,95255398240,86657791970,-35109505700,f2,dE,1141591578,1141571077],p [j,b,l,h,e,b9,x,c,o,d,r,w,z,q,t,cW,cX] [2,b4,b3,12913270524,16434577636,bK,7635225371,bc,b1,bn,dx,bu,W,bv,b0,cE,A],p [j,b,l,h,e,b9,x,c,o,b5,d,r,w,z,q,t,g2] [12,cc,bO,4418418184,43811562096,27398197872,fa,bQ,bP,d5,d9,158785746108,-42131406840,bT,dD,bU,A],p [j,b,l,h,e,b9,c,o,b5,M,be,b2,r,w,z,t,fj] [24,dp,dt,219183998880,508317449216,eZ,dy,2400,d5,16252093104,64224752592,fS,fY,ea,dq,dr,A],p [j,b,l,h,x,c,o,d,r,dK,w,z,q,t,bM,dL,bq] [40,eC,eM,230908675885,289695906800,eX,4000,eD,593256514510,301333690570,e8,eE,ew,eK,cj,cH,fb],p [j,b,l,h,b9,x,c,o,b5,d,r,dK,w,z,q,t,fi] [2,b4,b3,9262307016,bK,dC,bc,b1,cC,bn,27379652820,17349939438,bu,W,bv,b0,A],p [j,b,l,x,c,o,b5,d,b2,r,w,z,q,t,co,dJ,cJ] [10,f0,f8,56430636880,eh,1000,45663458110,20218648530,38824761360,86657791970,-35109505700,f2,13446943070,dE,10767428790,1141591578,1141571077],p [j,b,l,e,b9,x,c,o,d,r,w,z,q,t,bM,co,cX] [4,2271354408,3362242436,5471203412,82004,38102077292,5193382564,400,cO,52928582036,-14043802280,239212612,d7,3037030700,A,3854573467,A],p [j,b,l,h,e,b9,x,c,o,b5,d,r,w,z,q,t,fj] [24,dp,dt,45367438848,160684329152,eZ,fS,dy,2400,d5,d3,fY,ea,dq,fM,dr,A],p [j,b,l,e,x,c,o,d,r,w,z,q,t,bM,co,dM,bq] [40,eC,eM,54709574000,472348509180,eX,4000,eD,529285000320,e8,eE,ew,eK,cj,15715440685,cH,fb],p [j,b,l,b9,x,c,o,b5,d,r,w,z,q,t,co,dJ,cJ] [50,28391930100,42028030450,77649522720,398627468480,64917282050,5000,150667767830,295217049450,588588005290,-175547528500,2990157650,261358522150,37962883750,92661905310,1825481754,9590331521],p [j,b,l,e,b9,x,c,o,d,r,w,z,q,t,bM,co,dN] [4,2271354408,3362242436,5471203412,82004,38102077292,5193382564,400,cO,52928582036,-14043802280,239212612,d7,3037030700,A,3854573467,A],p [j,b,l,x,c,o,d,b2,r,w,z,q,t,bM,co,dO,bq] [260,147638036520,218545758340,2974092521600,337569866660,26000,1530282170260,4846486880,3257699899700,-912847148200,15548819780,1354217828300,197406995500,eS,211461754060,cH,502298654240]]
@[reducible] def c10:List FQ.C:=[p [j,b,l,e,x,c,o,d,r,w,z,q,t,bM,co,dP,bq] [560,317989617120,470713941040,765934036000,6247573923760,727073558960,56000,3306430953840,7409990004480,-1966132319200,33489765680,2927215448080,425184298000,et,311342470780,cH,913271622320],p [j,b,l,e,b9,x,c,o,b5,d,r,w,z,q,t,co,cJ] [2,b4,b3,7301927016,bK,14484713336,bc,b1,cC,bn,26464291018,bu,W,bv,b0,785705406,A],p [j,b,l,h,e,x,c,o,d,r,w,z,q,t,bM,da,dL] [40,eC,eM,532242366455,602667381140,107042074360,eX,4000,eD,894590205080,e8,eE,ew,eK,cj,fb,cH],p [j,b,l,e,x,c,o,cp,d,r,w,z,q,t,da,gI,dM] [40,eC,eM,54709574000,273979748580,eX,4000,15714928160,eD,529285000320,e8,eE,ew,eK,fb,cj,cH],p [j,b,l,e,x,c,o,d,b2,r,w,z,q,t,bM,da,dN] [80,45427088160,67244848720,263607211930,684947923895,fJ,8000,395253247155,77094031965,0xf677b05900,fG,4784252240,341079603475,60740614000,9132671121,1230060,cH],p [j,b,l,e,x,c,o,d,b2,r,w,z,q,t,bM,da,dO] [260,147638036520,218545758340,422923508120,1758033459060,337569866660,26000,1318820416200,216308240940,3257699899700,-912847148200,15548819780,1142756074240,197406995500,eS,502298654240,cH],p [j,b,l,h,e,x,c,o,d,r,w,z,q,t,cW,da,dP] [24,dp,dt,8836344344,32825744400,155551012780,dy,2400,d3,317571000192,ea,dq,fM,dr,et,eZ,A],p [j,b,l,e,x,c,o,d,b7,b2,r,w,z,q,t,cW,fk] [2,b4,b3,22572231754,4566398312,bc,b1,8739854919,bK,3068827059,dx,bu,W,7385513827,b0,cE,A],p [j,b,l,h,e,x,c,o,d,r,w,z,q,t,ce,dL,bq] [80,45427088160,67244848720,0xf7d85696e7,1205335992340,579391813600,fJ,8000,472347279120,1789181230200,fG,4784252240,418173635440,60740614000,cj,er,182654447470],p [j,b,l,h,e,x,c,o,b5,d,b7,r,w,z,q,t,fi] [2,b4,b3,31178612766,34699878876,dC,bc,b1,cC,bn,bK,eQ,bu,W,bv,b0,A],p [j,b,l,h,e,x,c,o,b5,d,b7,r,w,z,q,t,cJ] [2,b4,b3,3780660906,7301927016,14484713336,bc,b1,cC,bn,bK,26464291018,bu,W,bv,b0,A],p [j,b,l,h,e,x,c,o,d,b7,r,w,z,q,t,ce,cX] [22,12492449244,18492333398,103232661651,fO,fQ,28563604102,2200,fN,36531053502,fX,fI,1315669366,fK,16703668850,bh,cS],p [j,b,l,h,e,x,c,o,b5,d,b7,r,w,z,q,t,g2] [12,cc,bO,31816616056,43811562096,fa,bQ,bP,d5,d9,27398197872,158785746108,-42131406840,bT,dD,bU,A],p [j,b,l,h,e,x,c,o,b5,d,b7,r,w,z,q,t,fj] [24,dp,dt,100163834592,160684329152,fS,dy,2400,d5,d3,eZ,fY,ea,dq,fM,dr,A],p [j,b,l,e,x,c,o,cp,d,r,w,z,q,t,ce,dM,bq] [80,45427088160,67244848720,109419148000,913267059535,fJ,8000,31430368845,472347279120,0xf677b05900,fG,4784252240,418173635440,60740614000,cj,er,182654447470],p [j,b,l,e,x,c,o,b5,d,b7,r,w,z,q,t,dJ,cJ] [20,cy,cM,10008255060,157449336380,eH,2000,58265456120,ef,33061460100,239438504140,e9,cz,ec,cB,630110151,3936215159]]
@[reducible] def c11:List FQ.C:=[p [j,b,l,h,e,b9,x,c,o,d,r,w,z,q,t,ce,cX] [22,12492449244,18492333398,66701608149,fO,36531053502,fQ,28563604102,2200,fN,fX,fI,1315669366,fK,16703668850,bh,cS],p [j,b,l,h,e,b9,x,c,o,d,r,w,z,q,t,ce,dN] [22,12492449244,18492333398,66701608149,fO,36531053502,fQ,28563604102,2200,fN,fX,fI,1315669366,fK,16703668850,bh,cS],p [j,b,l,x,c,o,cp,d,b2,r,w,z,q,t,ce,dO,bq] [500,283919301000,420280304500,5502434713780,649172820500,50000,287227032620,2928799717220,23370777280,6250756889220,-1755475285000,29901576500,2590214444220,379628837500,eS,er,0xff2a585e38],p [j,b,l,e,x,c,o,cp,d,r,w,z,q,t,ce,dP,bq] [1040,590552146080,874183033360,1422448924000,0xab702fc1e94,1350279466640,104000,134615583900,6140514628560,0xc8413f48500,-3651388592800,62195279120,5436257260720,789627982000,et,er,2191855009720],p [j,b,l,e,b9,x,c,o,b5,d,b7,r,w,z,q,t,cJ] [2,b4,b3,7301927016,3780660906,14484713336,bc,b1,cC,bn,785705406,26464291018,bu,W,bv,b0,A],p [j,b,l,h,e,x,c,o,d,r,w,z,q,t,cf,dL,bq] [60,34070316120,50433636540,798364420975,904001686740,434544270220,77900738460,6000,354260459340,1341885717640,-210657034200,3588189180,313630226580,45555460500,cj,el,136990989360],p [j,b,l,h,e,x,c,o,d,b7,r,w,z,q,t,cf,cX] [20,cy,cM,113150976675,fR,fP,eH,2000,ef,45663663120,fW,e9,cz,ec,cB,bh,3196427717],p [j,b,l,e,x,c,o,cp,d,r,w,z,q,t,cf,dM,bq] [60,34070316120,50433636540,82064361000,684950474035,77900738460,6000,23572904765,354260459340,793927500480,-210657034200,3588189180,313630226580,45555460500,cj,el,136990989360],p [j,b,l,h,e,b9,x,c,o,d,r,w,z,q,t,cf,cX] [20,cy,cM,67487313555,fR,45663663120,fP,eH,2000,ef,fW,e9,cz,ec,cB,bh,3196427717],p [j,b,l,h,e,b9,x,c,o,d,r,w,z,q,t,cf,dN] [20,cy,cM,67487313555,fR,45663663120,fP,eH,2000,ef,fW,e9,cz,ec,cB,bh,3196427717],p [j,b,l,x,c,o,cp,d,b2,r,w,z,q,t,cf,dO,bq] [380,215778668760,319413031420,4223861706980,493371343580,38000,249344393340,2229540943740,14108632080,4754228394460,-1334161216600,22725198140,1972216136260,288517916500,eS,el,867609599280],p [j,b,l,e,x,c,o,cp,d,r,w,z,q,t,cf,dP,bq] [800,454270881600,672448487200,0xfec2e4fcc0,9223999356660,0xf1d5f1d020,80000,222979027340,4723472791200,0x9a0ace37a00,-2808760456000,47842522400,4181736354400,607406140000,et,el,1826546524800],p [j,b,l,h,e,b9,x,c,o,dQ,g3,b2,r,w,z,cY,t] [2,b4,b3,12575894428,55052184361,eT,7832592958,bc,b1,d8,eB,6714346382,44542914246,fH,W,eN,b0],p [j,b,l,h,e,b9,x,c,dQ,g3,b2,r,w,z,cY,b8,bW] [2,b4,b3,12575894428,55052184361,eT,7832592958,bc,d8,eB,6714346382,44542914246,fH,W,eN,b1,b0],p [j,b,l,e,x,c,o,dQ,b7,b2,r,dR,dK,cg,cq,cY,ba] [2,b4,b3,26706632785,8966396035,bc,b1,d8,eT,10115755613,28102532304,eB,11905169634,fH,W,eN,b0],p [j,b,l,h,e,b9,x,c,o,b2,r,dR,cg,cq,cr,cY,ba] [6,bZ,bL,35475633631,165343231095,15181549785,13106873169,cF,600,30347266839,120023105814,em,-23271083570,bw,d8,dm,bx]]
@[reducible] def c12:List FQ.C:=[p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,cg,cq,cr,fg,ba] [12,cc,bO,22311335528,45147466368,bQ,bP,186183697968,dG,32112376296,127341567960,fa,-86394168677,bT,es,ey,bU],p [j,b,l,h,e,b9,c,o,b5,d,b2,r,cg,cq,q,fh,ba] [2,b4,b3,11415845275,45404004308,bK,bc,b1,cC,6456619262,dC,eQ,bu,W,5102278170,A,b0],p [j,b,l,bC,f,e,c,o,b5,M,be,b2,r,cg,cq,bM,ba] [2,b4,b3,6849455965,4566284308,13439686136,bc,b1,em,bI,cO,cO,8198989778,bu,W,A,b0],p [j,b,l,e,x,c,o,d,b7,b2,r,cg,cq,q,cW,fk,ba] [2,b4,b3,22572231754,4566398312,bc,b1,8739854919,bK,3068827059,dx,bu,W,7385513827,cE,A,b0],p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,cg,cq,cr,ce,ba] [100,56783860200,84056060900,156263678035,910183010970,129834564100,10000,1373546108210,67717054600,267603135800,0xf7133db408,724235666800,-334317871230,5980315300,3355437154,17798470819,75925767500],p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,cg,cq,cr,cf,ba] [240,136281264480,201734546160,357234356465,1970857576500,311602953840,24000,3723673959360,162520931040,642247525920,2546831359200,1738165600320,-837959832590,14352756720,933660842,53395412457,182221842000],p [j,b,l,e,x,c,o,dQ,b7,b2,r,dR,dK,ch,cs,cY,ba] [2,b4,b3,26706632785,8966396035,bc,b1,d8,eT,10115755613,28102532304,eB,11905169634,6990788138,W,eN,b0],p [j,b,l,h,e,b9,x,c,o,b2,r,dR,ch,cs,cr,cY,ba] [6,bZ,bL,35475633631,165343231095,15181549785,13106873169,cF,600,30347266839,120023105814,em,23271083570,bw,d8,dm,bx],p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,ch,cs,cr,fg,ba] [12,cc,bO,22311335528,45147466368,bQ,bP,186183697968,dG,32112376296,127341567960,fa,86394168677,bT,es,ey,bU],p [j,b,l,h,e,b9,c,o,b5,d,b2,r,ch,cs,q,fh,ba] [2,b4,b3,11415845275,45404004308,bK,bc,b1,cC,6456619262,dC,eQ,7021901140,W,5102278170,A,b0],p [j,b,l,bC,f,e,c,o,b5,M,be,b2,r,ch,cs,bM,ba] [2,b4,b3,6849455965,4566284308,13439686136,bc,b1,em,bI,cO,cO,8198989778,7021901140,W,A,b0],p [j,b,l,e,x,c,o,cp,d,b7,r,ch,cs,q,cW,fk,ba] [2,b4,b3,16434577636,4566398312,bc,b1,3068827059,bn,bK,dx,7021901140,W,bv,cE,A,b0],p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,ch,cs,cr,ce,ba] [100,56783860200,84056060900,156263678035,910183010970,129834564100,10000,1373546108210,67717054600,267603135800,0xf7133db408,724235666800,334317871230,5980315300,3355437154,17798470819,75925767500],p [j,b,l,bC,f,c,o,b5,M,be,b7,b2,ch,cs,cr,cf,ba] [240,136281264480,201734546160,357234356465,1970857576500,311602953840,24000,3723673959360,162520931040,642247525920,2546831359200,1738165600320,837959832590,14352756720,933660842,53395412457,182221842000],p [i,D,bC,f,c,N,g,y,d,bd,cI,bl,b8,J,g4,db,g5] [1,bB,13782471135,25654895940,1298345638,3,100,A,bS,1788520696,8665820190,bp,15729191700,23307989958,bz,11808681981,bA],p [i,D,f,B,N,g,y,bG,d,bd,bl,b8,J,w,br,db,bb] [2,b3,du,eL,f1,b1,cd,cA,bI,dF,b4,43012810320,d6,eP,W,eI,b0]]
@[reducible] def c13:List FQ.C:=[p [i,D,f,B,N,g,y,bG,d,bd,J,w,br,db,ct,cu,bb] [2,b3,du,eL,f1,b1,cd,cA,bI,dF,d6,eP,W,eI,43012810320,-1135677204,b0],p [i,D,f,B,N,g,y,bG,d,bd,J,w,br,db,dc,dd,bb] [2,b3,du,eL,f1,b1,cd,cA,bI,dF,d6,eP,W,eI,-42634251252,378559068,b0],p [i,D,f,B,N,g,y,bG,d,bd,J,w,br,db,fl,fm,bb] [2,b3,du,eL,f1,b1,cd,cA,bI,dF,d6,eP,W,eI,41877133116,b4,b0],p [i,f,B,g,y,bG,d,bl,b8,J,gM,dS,dT,gN,g6,b6,bb] [8,255076992544,6944875270,800,cS,83634727088,5417364368,eR,10785985372,131445523736,17331640398,73891363468,37909732754,2591758793,eU,f4,f3],p [i,b,h,f,c,g,y,M,d,cI,g7,bs,fo,U,gP,dU,g8] [3,cN,28576556469,33421478328,cT,300,bh,730501713,1301009925,14733454980,9045285552,3754668539,30135428921,25368032592,cm,ci,cl],p [i,b,D,h,f,c,g,y,J,U,cZ,ba,cv,g9,bk,ga,gQ] [1,bp,bB,4903510334,47917918825,bH,100,A,cP,8456010864,fF,bz,bA,20474502177,bv,bS,cU],p [i,b,D,h,e,B,N,g,y,J,U,cZ,ba,cv,bk,ga,gR] [4,2271354408,3362242436,11734077430,89777972614,35755621790,40949004354,400,es,26367997862,33824043456,15563350517,239212612,3037030700,41817363544,2708682184,88183732266],p [i,b,D,e,B,N,g,y,M,J,U,d0,bW,bV,gb,bk,gT] [6,bZ,bL,175736229926,59500471400,67290545246,600,cQ,dz,57153112938,50736065184,-11190633503,bw,bx,138142637114,d9,149876714544]]
@[reducible] def c14:List FQ.C:=[p [i,D,h,f,e,bt,B,N,g,y,M,V,bl,b8,gU,g4,de,g5] [5,cb,cD,cR,dn,dw,ck,bR,500,bJ,bY,ds,cn,48742870956,3737885943,bX,bo,ca],p [i,D,h,f,e,bt,B,N,g,y,M,V,bl,b8,w,br,de,bb] [5,cb,cD,cR,dn,dw,ck,bR,500,bJ,bY,ds,cn,48742870956,cG,bX,bo,ca],p [i,D,h,f,e,bt,B,N,g,y,M,V,w,br,de,ct,cu,bb] [5,cb,cD,cR,dn,dw,ck,bR,500,bJ,bY,ds,cG,bX,bo,48742870956,-2839193010,ca],p [i,D,h,f,e,bt,B,N,g,y,M,V,w,br,de,dc,dd,bb] [5,cb,cD,cR,dn,dw,ck,bR,500,bJ,bY,ds,cG,bX,bo,-47796473286,946397670,ca],p [i,D,h,f,e,bt,B,N,g,y,M,V,w,br,de,fl,fm,bb] [5,cb,cD,cR,dn,dw,ck,bR,500,bJ,bY,ds,cG,bX,bo,dA,cn,ca],p [i,D,bC,f,c,g,bD,d,bd,V,bl,J,dS,dT,fp,g6,ch,bb] [1,bB,3479303896,24221234540,bH,100,A,bS,9084443293,A,bp,15555434842,7888172262,2093979592,14145410571,bz,2320462436,bA],p [i,D,bC,f,c,g,bD,d,bd,V,bl,J,dS,dT,fp,gX,bf,bb] [1,bB,3479303896,24221234540,bH,100,A,bS,9084443293,A,bp,15555434842,7888172262,2093979592,14145410571,2141052977,bz,bA],p [i,D,bC,f,c,g,bD,d,bd,V,bl,J,dS,dT,fp,df,br,bb] [1,bB,3479303896,24221234540,bH,100,A,bS,9084443293,A,bp,15555434842,7888172262,2093979592,14145410571,2141052977,bz,bA],p [i,b,h,f,B,N,g,y,d,bd,b8,J,bs,b6,gc,dg,gY,cv] [2,b4,cA,7688775476,dv,dB,b1,cd,bI,d7,41877133116,6175485696,f9,b3,W,d4,d4,b0],p [i,b,h,f,B,N,g,y,d,bd,b8,J,bs,dV,gd,dg,gZ,bV] [2,b4,cA,7688775476,dv,dB,b1,cd,bI,d7,41877133116,6175485696,f9,b3,W,d4,d4,b0],p [i,b,h,f,B,N,g,y,d,bd,J,bs,U,dV,dU,dg,gf,bV] [2,b4,cA,7688775476,dv,dB,b1,cd,bI,d7,6175485696,f9,16912021728,b3,W,d4,d4,b0],p [i,b,e,B,N,g,y,d,V,b8,J,cK,h1,I,cg,b6,h2,bb] [6,bZ,244807548483,107663108185,19127908461,600,cQ,dz,d7,87406571930,105315749723,48162636785,80805395987,-69071318557,26278545133,bL,bw,bx],p [i,b,D,e,B,g,y,M,be,V,b8,cK,I,cZ,ba,cv,h3,h4] [8,eR,f4,77522748276,86092250072,800,cS,5417364368,161540953788,85336803204,199504534696,48239507600,-133576310804,28843537879,eU,f3,124443658184,58184349596],p [i,b,D,h,f,c,g,y,M,J,I,U,cZ,ba,cv,g9,bk,h5] [1,bp,bB,13569330533,47917918825,bH,100,A,bS,cP,cU,25787651262,fF,bz,bA,bR,bn,cU],p [i,b,D,h,f,B,N,g,y,M,b8,J,I,cZ,ba,cv,bk,h6] [5,cn,cb,38706330289,42099065698,ck,bR,500,bJ,bY,dA,8921263826,dl,cG,bX,ca,59043409890,bo],p [i,b,D,h,f,B,N,g,y,bG,bd,b8,I,cZ,ba,cv,gg,fq] [5,cn,cb,cD,cR,ck,bR,500,bJ,50122146064,8921263826,dA,dl,cG,bX,ca,bY,bo]]
@[reducible] def c15:List FQ.C:=[p [i,b,h,f,e,B,N,g,y,d,V,b8,cK,I,h8,b6,t,bN] [15,8517579030,eA,ev,eG,en,f5,1500,cE,eb,eY,137711033838,f7,e7,eF,eg,dH,ee],p [i,b,D,e,B,N,g,y,M,be,V,b8,J,I,d0,bW,bV,h9] [6,bZ,bL,325612944470,59500471400,67290545246,600,cQ,dz,378778051764,149876714544,249017363904,57153112938,-149876714544,26278545133,bw,bx,161610791974],p [i,b,D,h,f,c,g,y,M,I,U,d0,bW,bV,gb,bk,bE,ha] [1,bp,bB,9525518823,22821408159,bH,100,A,bS,cU,25787651262,fF,bz,bA,bR,bn,cP,cU],p [i,b,D,h,f,c,g,y,M,b8,I,d0,bW,bV,bk,bE,hb,hc] [1,bp,bB,9525518823,22821408159,bH,100,A,bS,3352671114,-5904340989,2414752382,bz,bA,bn,cP,5904340989,14570161188],p [i,b,D,f,B,N,g,y,M,b8,J,I,d0,bW,bV,bk,gh,gi] [5,cn,cb,80805395987,ck,bR,500,bJ,bY,dA,cD,dl,cG,bX,ca,59043409890,-38706330289,dl],p [i,b,D,h,f,B,N,g,y,bG,bd,b8,I,d0,bW,bV,gg,fq] [5,cn,cb,cD,cR,ck,bR,500,bJ,50122146064,8921263826,dA,dl,cG,bX,ca,bY,bo],p [i,b,bt,c,g,bD,V,J,bg,I,bm,U,bi,b6,bf,bF,bj,gj] [24,dp,131024068104,dy,2400,6896157468,80926044904,190295778556,212160067327,451741362821,82773608131,257786717070,-83889457656,dt,dq,dz,dr,277688014371],p [i,b,h,f,c,g,I,U,bi,b6,bf,bF,bj,bE,bk,fr,gz,dW] [10,f0,154298598120,795030816534,eh,1000,59043409890,202646928420,53669228765,f8,f2,bn,dE,250965106660,80926044904,40463022452,7242356668,736135710780],p [i,b,e,c,g,J,I,d1,U,bi,b6,bf,bF,bj,cw,bk,fr,gk] [8,eR,717125913356,10386765128,800,917897998684,d5,255163231172,1124831614080,-297745725957,f4,eU,cS,f3,313102084516,76328606592,9194876624,0xea20b80ef4],p [i,b,h,f,c,g,I,U,bi,b6,bf,bF,bj,cw,bE,bk,fr,dW] [1,bp,19051038146,44739769647,bH,100,bJ,13022336174,2651039126,bB,bz,A,bA,7242356668,cP,9541075824,1149359578,33780609404],p [i,b,e,c,g,bD,J,I,d1,U,bi,b6,bf,bF,bj,cw,bk,gk] [16,9085417632,935429769860,20773530256,1600,4597438312,1336973940516,18140849232,337922525644,1523267974864,-393778845975,13448969744,956850448,2708682184,12148122800,490579738828,161852089808,1351410163484],p [i,b,h,f,c,g,I,U,bi,b6,bf,bF,bj,cw,bE,bk,dW,hf] [1,bp,19051038146,44739769647,bH,100,bJ,13022336174,2651039126,bB,bz,A,bA,7242356668,cP,9541075824,33780609404,1149359578],p [i,b,h,f,c,g,bD,I,U,bi,b6,bf,bj,cw,bE,bk,dW,hg] [1,bp,20877568270,8665799698,bH,100,A,A,9369275926,1281141533,bB,bz,bA,10895416916,cP,bv,13688778040,bS],p [i,b,c,g,bG,J,bg,I,U,bi,b6,bf,bF,bj,bE,fq,gl,hh] [8,eR,10386765128,800,76328606592,36137922627,131352026601,288510176472,119260333452,-46352905800,f4,eU,cS,f3,164634162701,123811204571,189683555798,9194876624],p [i,b,c,g,bD,bG,bg,I,U,bi,b6,bf,bF,bj,bE,gl,hi,hj] [105,59623053210,136326292305,10500,32877480729,0xfd9ab4ab16,700118278448,2208576991203,2504562009334,-345362042793,88258863945,6279331065,15068935026,79722055875,2635133619930,1808519910722,10827167226,2831987206694],p [i,b,h,f,c,g,bD,bG,I,d1,U,bi,b6,bf,bF,bj,bE,hk] [10,f0,328829901516,9022639355,eh,1000,2873398945,101157556130,11338030770,42275308092,276337402548,-34953940690,f8,f2,1692926365,dE,250965106660,137686066332]]
@[reducible] def c16:List FQ.C:=[p [i,b,e,bt,c,g,d,b8,bg,bm,bi,b6,bf,q,hl,bj,gj,hm] [11,6246224622,6916077448,155711467560,14281802051,1100,64947750879,70902106584,40979556522,62551224195,-13505667065,9246166699,657834683,57498874873,32772797994,8351834425,211305859563,5022957841],p [i,b,c,g,d,J,I,U,bi,b6,bf,q,dh,di,bj,cw,bE,ho] [62,35205993324,80497429742,6200,366069141318,439608270462,1372530650169,3269333973906,-517678940330,52114757758,3707795486,324084567466,930974560569,44155608960,47073975850,780000664005,1116375390830,60000000998],p [i,b,h,f,c,g,d,I,U,bi,b6,bf,q,dh,bj,cw,bE,hp] [2,b4,42668401602,45642816318,bc,b1,bn,cU,34243662126,-2455575830,b3,W,bv,cU,b0,32283184155,50193021332,cd],p [i,b,f,c,g,M,J,I,U,bi,b6,bf,di,bj,cw,gh,gi,bk] [2,b4,122061233654,bc,b1,bI,95596983638,35596941638,88105905004,bu,b3,W,A,b0,76545945992,-45403962306,dx,cO],p [i,b,f,bt,c,g,d,bg,I,U,bi,b6,bf,q,dX,dY,bj,bE] [18,10221094836,43476737258,24084282222,23370221538,1800,106278137802,155915846778,402566330322,333677469084,-63197110260,15130090962,1076456754,94089067974,54329158144,4109692779,13666638150,588260205712],p [i,b,h,e,c,g,d,J,bg,I,U,bi,b6,bf,q,dZ,e0,bj] [3,cN,eV,eJ,cT,300,ep,ed,eW,ei,92143513994,-17382339675,cm,ci,eo,ez,bh,cl],p [i,b,D,h,f,c,g,bD,V,J,bg,I,bm,U,df,e1,bF,bb] [6,bZ,bL,44166776268,48395895189,cF,600,1724039367,20231511226,63213822802,43424667670,fL,16783432492,110728014996,20972364414,bw,dm,bx],p [i,b,D,h,f,e,c,g,d,I,bm,U,df,e1,q,dh,di,bb] [6,bZ,bL,40607209946,19392707048,89421108004,cF,600,35426045934,30244878922,60000043000,111225823028,21065703420,bw,31363022658,16545902992,bh,bx],p [i,b,D,f,c,g,d,J,bg,bm,d1,U,df,e1,q,dX,dY,bb] [12,cc,bO,59552000323,bQ,bP,d9,75646338305,cV,71489905838,39377529542,222451646056,42131406840,bT,dD,5651929945,cQ,bU],p [i,b,D,h,e,c,g,d,J,bg,I,U,df,e1,q,dZ,e0,bb] [3,cN,cm,eV,eJ,cT,300,ep,ed,eW,ei,92143513994,17382339675,ci,eo,ez,bh,cl],p [i,b,D,h,f,c,g,bD,V,J,bg,I,bm,U,br,e2,bF,bb] [6,bZ,bL,44166776268,48395895189,cF,600,1724039367,20231511226,63213822802,43424667670,fL,16783432492,110728014996,bw,20972364414,dm,bx],p [i,b,D,h,f,e,c,g,d,I,bm,U,br,e2,q,dh,di,bb] [6,bZ,bL,40607209946,19392707048,89421108004,cF,600,35426045934,30244878922,60000043000,111225823028,bw,21065703420,31363022658,16545902992,bh,bx],p [i,b,D,f,c,g,d,J,bg,bm,d1,U,br,e2,q,dX,dY,bb] [12,cc,bO,59552000323,bQ,bP,d9,75646338305,cV,71489905838,39377529542,222451646056,bT,42131406840,dD,5651929945,cQ,bU],p [i,b,D,h,e,c,g,d,J,bg,I,U,br,e2,q,dZ,e0,bb] [3,cN,cm,eV,eJ,cT,300,ep,ed,eW,ei,92143513994,ci,17382339675,eo,ez,bh,cl],p [i,D,h,f,e,B,N,g,y,d,V,cK,I,d2,cu,t,bN,hq] [15,eg,eA,ev,eG,en,f5,1500,cE,eb,eY,f7,e7,-146228612868,-8517579030,dH,ee,eF],p [i,h,f,e,B,N,g,y,d,V,cK,I,d2,cu,t,bN,hr,b6] [15,eA,ev,eG,en,f5,1500,cE,eb,eY,f7,e7,-146228612868,-8517579030,dH,ee,eF,eg]]
@[reducible] def c17:List FQ.C:=[p [i,D,h,f,c,g,bD,V,J,bg,I,bm,d2,cu,t,bN,e3,bF] [6,bL,44166776268,48395895189,cF,600,1724039367,20231511226,63213822802,43424667670,fL,16783432492,107320983384,-3407031612,bw,bx,20972364414,dm],p [i,D,h,f,e,c,g,d,I,bm,d2,cu,t,bN,e3,q,dh,di] [6,bL,40607209946,19392707048,89421108004,cF,600,35426045934,30244878922,60000043000,107818791416,-3407031612,bw,bx,21065703420,31363022658,16545902992,bh],p [i,D,f,c,g,d,J,bg,bm,d1,d2,cu,t,bN,e3,q,dX,dY] [12,bO,59552000323,bQ,bP,d9,75646338305,cV,71489905838,39377529542,215637582832,-6814063224,bT,bU,42131406840,dD,5651929945,cQ],p [i,D,h,e,c,g,d,J,bg,I,d2,cu,t,bN,e3,q,dZ,e0] [3,cm,eV,eJ,cT,300,ep,ed,eW,ei,90439998188,-1703515806,ci,cl,17382339675,eo,ez,bh],p [i,D,h,f,e,B,N,g,y,d,V,cK,I,dc,dd,t,bN,hs] [15,eg,eA,ev,eG,en,f5,1500,cE,eb,eY,f7,e7,-143389419858,cn,dH,ee,eF],p [i,h,f,N,g,y,M,be,V,bg,I,bm,dc,dd,t,bN,ht,b6] [42,478514264008,453915316998,54530516922,4200,19178566302,28441162932,89485039656,195149894244,78442473442,40177526082,160195371510,105838133828,7949740428,2511732426,31888822350,-24301833969,35303545578],p [i,D,h,c,g,M,bD,d,V,J,bg,I,bm,dc,dd,t,bN,hu] [3,cm,17670880160,cT,300,1949590176,bh,81921462,11754067670,26823002696,14547428794,33258116305,9178115408,32558872822,bp,ci,cl,6423158931],p [i,D,h,f,e,B,N,g,y,d,V,cK,I,bm,fl,fm,t,bN] [3,cm,31087380682,30885811491,32081491752,5982514780,4855903277,300,bh,2031511638,bv,2510824213,-12965165099,16862443226,562297606,cN,ci,cl]]
@[reducible] def c18:List FQ.C:=[p [i,b,h,f,e,bt,B,N,g,y,M,V,b8,bs,b6,gc,cx,hv,cv] [20,cy,eu,ej,eO,fc,23144603780,49111516600,2000,cV,ek,f6,fT,67449772904,cM,cz,bo,bo,cB],p [i,b,h,f,e,bt,B,N,g,y,M,V,b8,bs,dV,gd,cx,hw,bV] [20,cy,eu,ej,eO,fc,23144603780,49111516600,2000,cV,ek,f6,fT,67449772904,cM,cz,bo,bo,cB],p [i,b,h,f,e,bt,B,N,g,y,M,V,b8,bs,dV,dU,cx,hx,bV] [20,cy,eu,ej,eO,fc,23144603780,49111516600,2000,cV,ek,f6,fT,67449772904,cM,cz,bo,bo,cB],p [i,b,h,f,fD,c,g,y,M,V,cI,g7,bs,fo,dj,U,dU,cx,g8] [9,5110547418,85729669407,93920061405,8785717383,11685110769,900,4109692779,6094534914,30260181924,9057495408,3220048311,15493588003,66817031029,7565045481,15583733928,538228377,7565045481,6833319075],p [i,f,B,N,g,y,bG,d,bd,bl,J,bs,hy,ct,go,e4,dg,gf,gp] [2,du,dv,dB,b1,cd,cA,bI,dF,b4,d6,f9,b3,4531538820,b0,W,14338469793,9620317875,bw],p [i,f,c,N,g,y,M,be,cI,fE,bl,J,bs,ct,go,e4,dg,hz,gp] [5,102776853702,5141160328,1350567877,500,bJ,bY,12033533939,21854622546,49222321283,cn,96849915398,5807591606,11328847050,ca,bX,dE,cb,dH]]
@[reducible] def c19:List FQ.C:=[p [i,h,f,e,bt,B,N,g,y,M,V,bl,hA,b6,dj,ct,gq,gr,cx,hB] [20,eu,ej,eO,fc,90594376684,116561289504,2000,cV,ek,f6,cy,134899545808,6677842227,10133369953,194971483824,cB,cz,40503676953,3588189180],p [i,h,f,e,bt,B,N,g,y,M,V,bl,bs,dj,hD,ct,gq,gr,cx,fs] [2,d6,12507938780,2777585184,8619518848,dv,dB,b1,cd,bI,7872454652,b4,6363386306,1085962675,595158543,21023512320,b0,W,4122993375,953977461],p [i,h,f,B,N,g,y,M,be,V,bl,J,bs,dj,ct,gs,e4,fs,hE,cx] [6,33018934342,44993569024,6943381134,14733454980,600,cQ,dz,2585753028,24479281632,bZ,24134178596,10757945962,bL,38073898092,bx,bw,23692464773,14581372673,6119820408],p [i,h,f,x,B,N,g,y,M,be,V,bl,bs,fo,dj,ct,gs,e4,fs,cx] [3,28576556469,25011067887,8547828024,3471690567,7366727490,300,bh,2031511638,1292876514,12239640816,cN,5378972981,6033544649,cm,19036949046,cl,ci,bx,3059910204]]
end _F657_2
private theorem _k35:FQ.allOk 1 _F657_2.c0=true:=by decide +kernel
private theorem _k36:FQ.allOk 2 _F657_2.c1=true:=by decide +kernel
private theorem _k37:FQ.allOk 3 _F657_2.c2=true:=by decide +kernel
private theorem _k38:FQ.allOk 6 _F657_2.c3=true:=by decide +kernel
private theorem _k39:FQ.allOk 8 _F657_2.c4=true:=by decide +kernel
private theorem _k40:FQ.allOk 9 _F657_2.c5=true:=by decide +kernel
private theorem _k41:FQ.allOk 10 _F657_2.c6=true:=by decide +kernel
private theorem _k42:FQ.allOk 11 _F657_2.c7=true:=by decide +kernel
private theorem _k43:FQ.allOk 15 _F657_2.c8=true:=by decide +kernel
private theorem _k44:FQ.allOk 16 _F657_2.c9=true:=by decide +kernel
private theorem _k45:FQ.allOk 16 _F657_2.c10=true:=by decide +kernel
private theorem _k46:FQ.allOk 16 _F657_2.c11=true:=by decide +kernel
private theorem _k47:FQ.allOk 16 _F657_2.c12=true:=by decide +kernel
private theorem _k48:FQ.allOk 16 _F657_2.c13=true:=by decide +kernel
private theorem _k49:FQ.allOk 17 _F657_2.c14=true:=by decide +kernel
private theorem _k50:FQ.allOk 17 _F657_2.c15=true:=by decide +kernel
private theorem _k51:FQ.allOk 17 _F657_2.c16=true:=by decide +kernel
private theorem _k52:FQ.allOk 17 _F657_2.c17=true:=by decide +kernel
private theorem _k53:FQ.allOk 18 _F657_2.c18=true:=by decide +kernel
private theorem _k54:FQ.allOk 19 _F657_2.c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x201
section ProofsLocalPay72PriceProofG12863x334
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def i8:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def i9:=m 4 (a (s v3 v4) v7)
def ia:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def ib:=a (a (a (a (a (a (a (m 29671865192 (s v0 v1)) (m 27962190160 v1)) (m (-29999997000) v2)) (m 5733882935 v3)) (m 18923144641 (s v4 v5))) (m (-24657011577) v6)) (m (-4136983897) (s v7 v5))) (m 433870982 v8)
def ic:=s (m 8 v3) (m 4 v7)
def ie:=m 2 (k 128)
def ig:=a (a i8 (k 21)) (m 15 v14)
def ih:=a (a i8 (k 31)) (m 15 v14)
def ii:=m 3 (k 128)
def ij:=m 4 (a (s v4 v7) v5)
def ik:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def il:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def im:=s (s (s (a (m 5 (a (a ic v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def io:=m (-2) (k 128)
def ip:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def iq:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def ir:=m 4 (a (s v0 v1) v2)
def it:=s (a (m 3 v6) v2) (m 2 v0)
def iu:=s (s ic (k 34)) (m 31 v0)
def iv:=a z0 z1
def iw:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def ix:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iy:=m (-6) (k 128)
def iz:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iA:=m 11 (k 128)
def iB:=s v4 v6
def iC:=m 2 v11
def fN:=L v0 z0
def fO:=L (k 2) v0
def gC:=L ie v0
def hk:=E v0 (k 128)
def dU:=L (k 128) v0
def f1:=L (m 4 v0) v1
def hI:=L v1 (k 128)
def hP:=L v1 ie
def hU:=L v1 ii
def cg:=L v0 z1
def gg:=L (k 2) v1
def gq:=L (s v1 v0) (m 2 z0)
def gr:=L (a (k 115) z1) v1
def gs:=L (s v1 v0) (m 2 (k 57))
def gv:=L (a (s v0 (m 2 v1)) z1) v2
def gx:=L v2 (s v0 (m 2 v1))
def gy:=L ie ir
def gz:=L ir (k 128)
def fZ:=E ir ie
def g1:=L ii ir
def gD:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def d5:=L v1 z0
def gJ:=L iv v2
def gO:=L v1 v2
def gY:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dS:=L v3 z0
def eY:=L iv v1
def h8:=E v1 (s (a (m 2 v0) v2) v3)
def hi:=E (m 4 (a (s v4 v3) v1)) ii
def cv:=E v2 z1
def hl:=L (k 4) (s (m 2 v4) v1)
def hm:=L v3 (k 116)
def e:=L z0 v0
def hn:=E v1 (s (a (m 2 v2) v0) v3)
def f0:=E v2 ie
def ho:=L z0 (s (a (s (m 2 v3) v1) v4) v0)
def hp:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hq:=L v3 (k 170)
def hr:=E v0 (s (a (m 2 v1) v2) v3)
def gb:=E v1 ie
def hs:=L iA (m 4 (a (s v4 v3) v0))
def bk:=L v2 z0
def ht:=L v4 (k 181)
def hu:=L (a (k 170) z1) v3
def hv:=L (a (a v1 v2) v0) z1
def hw:=L z0 (a (a v3 v4) v2)
def hx:=L (m 4 (a (s v3 v5) v4)) io
def hy:=L (s v5 v1) (m 2 (k 31))
def B:=L z0 v1
def hz:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hA:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hB:=E v4 z1
def hC:=E v5 z1
def df:=L (a v2 v1) z1
def cf:=L z0 v3
def hD:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def hE:=E v5 ie
def hF:=L (s v4 v0) (m 2 (k 84))
def hG:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v0 v3)) v4)
def hH:=E v5 (s (a (m 2 v2) v0) v1)
def hJ:=L v5 (s (a (m 2 v1) v3) (m 4 v6))
def hK:=L (k 2) (s (a (m 3 v4) v6) (m 2 v3))
def hL:=L v1 (k 170)
def dV:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def f2:=L (s (m 2 v5) (m 2 v2)) v6
def f3:=L v5 (a v7 v2)
def hM:=E ij (k 128)
def f4:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hN:=E ij ie
def hO:=L ii ij
def cR:=L (a v1 v0) z1
def d:=L z0 v2
def f5:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dg:=L (k 128) v6
def f6:=L (a v7 z1) v5
def f7:=E v5 (s (a (m 2 v6) v2) v7)
def hQ:=E ij (m 0 (k 128))
def hR:=E ij (m 1 (k 128))
def hS:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def hT:=E v5 (s (a (m 2 v6) v1) v7)
def f8:=E ij ii
def f9:=L v7 (k 115)
def hV:=L v7 (k 114)
def fa:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def gc:=L (k 128) v5
def gd:=E v4 (s (a (m 2 v5) v6) v7)
def gf:=E (m 4 (a (s v3 v7) v4)) ii
def hW:=L iv v6
def hX:=L (k 3) v6
def hY:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def hZ:=E v5 (s (a (m 2 v1) v2) v0)
def i0:=L iA (m 4 (a (s v6 v0) v5))
def i1:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def fb:=L v7 z0
def i2:=L v6 (k 181)
def i3:=L (s v5 v6) v5
def i4:=L (k 128) v7
def i5:=E v4 (s (a (m 2 v7) v5) v8)
def i6:=E (m 4 (a (s v3 v8) v4)) ii
def i7:=L v8 (k 115)
def gh:=L (m 2 iv) (s v5 v6)
def gi:=E v5 (s (a (m 2 v6) v8) v7)
def gj:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def gk:=E v1 (s (a (m 2 v2) v3) v4)
def gl:=L iA (m 4 (a (s v5 v4) v1))
def gm:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v5) (m 4 v1)) v3) v0)) (m 15 v0)) (m 42 v6)) (k 31)) (m 15 v3)) (m 20 (s (a (m 3 v0) v7) (m 2 v6)))) (m 2 v8)
def bX:=L v6 z0
def gn:=L (a (k 181) z1) v5
def go:=L v8 (k 192)
def gp:=L v1 (k 341)
def i:=T (a (a (a (a (a ib (m 583591736 v9)) (m 1652593792 v10)) (m 100 v11)) (m 1052636805 v12)) (m 1034245976 v13)) z0
def b:=L z0 v8
def fP:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def q:=L z0 v11
def x:=L z0 v9
def t:=L z0 v10
def bf:=L z0 v5
def cn:=L (a v6 v5) (a v4 v0)
def bd:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fQ:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def br:=L z0 v13
def bl:=L (k 128) v11
def dC:=L (m 0 (k 128)) v13
def l:=L (n (k 128)) v12
def U:=L (a v0 v2) z1
def y:=L z0 v4
def f:=L (m 2 v5) v10
def fR:=L (s (m 5 iu) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bg:=L (a (a v6 v0) v2) z1
def w:=E i9 (k 128)
def o:=L v10 z0
def bj:=L (a v2 v5) z1
def cY:=L v5 (a v3 v0)
def eO:=L (m 2 v2) (a v3 v0)
def cK:=L z0 (a (a v3 v7) v0)
def fS:=L i9 (n (k 128))
def gu:=L io v13
def h:=L v6 z1
def eP:=L (n v0) v3
def dD:=L (a iy (m 1 i9)) v13
def fT:=L (m 2 (a (k 31) z1)) iB
def dE:=L (k 2) v10
def bG:=L v5 z0
def fU:=L i9 io
def gw:=E v6 z0
def bc:=L v14 (a (a (m 2 v4) v0) z1)
def z:=L (m (-3) (k 128)) v13
def eQ:=L v3 (s v14 (m 2 v7))
def b4:=L z0 v6
def co:=L (a v4 (m 2 v7)) (m 2 v14)
def eR:=L (s ia (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bA:=L v14 z1
def fV:=L z0 (a ig iz)
def dF:=L z0 (a ig iw)
def cp:=L z0 (a ig ix)
def cL:=L z0 (a ig iq)
def fW:=L z0 (a (m 6 ig) ik)
def fX:=L z0 (a (m 12 ig) il)
def cZ:=L v7 (a v4 v0)
def bH:=L (s ia (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dG:=L z0 (a ih iz)
def dH:=L z0 (a ih ix)
def dI:=L z0 (a ih iq)
def dJ:=L z0 (a (m 6 ih) ik)
def dK:=L z0 (a (m 12 ih) il)
def d0:=L v14 (m 2 v4)
def bD:=L v6 v4
def gA:=L z0 (a ih iw)
def eS:=L (s ia (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bY:=L (s ia (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bZ:=L (s ia (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def fY:=L z0 v14
def dL:=L (a (a iu v14) v6) v9
def cq:=L (m 2 v5) (a v4 v0)
def cr:=L (s (a (a (s (m 5 (a (a ic v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dM:=L (s (m 2 v7) (m 2 v0)) v14
def bP:=E i9 ie
def bs:=L iy v13
def cd:=L (s (a (s (m 5 (a (a ic v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ca:=L ii i9
def g0:=L z1 v5
def gB:=L (k 3) v14
def j:=T (a (a (a (a (a (a (a ib (m 5000 v6)) (m 583591736 v9)) (m 1652593792 v10)) (m (-10416017080) v11)) (m 100 v12)) (m 1052636805 v13)) (m 1034245976 v14)) z0
def A:=L (n (k 128)) v13
def b3:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bQ:=L (s v11 (k 128)) v8
def d1:=L (s iC v0) v4
def be:=L iy v14
def dN:=L ie v11
def bB:=E v8 v11
def d2:=E v11 ii
def d3:=L iC (m 3 v8)
def eT:=L (m 4 (k 128)) v11
def eU:=L (m 4 (k 128)) v8
def dO:=L v11 v4
def dP:=L (a (k 128) v6) v4
def g2:=E v3 (s v4 v7)
def b5:=E v11 (k 128)
def d4:=L (m 4 (k 128)) v13
def cM:=L (m 6 (k 128)) v14
def bE:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gE:=L iv v7
def gF:=L (m 2 iv) iB
def cN:=E i9 ii
def ce:=L (m (-4) (k 128)) v14
def g3:=L (m 2 (a (k 57) z1)) iB
def cb:=L (a (a iu v15) v6) v9
def b2:=L (a v2 (m 3 v5)) v15
def g4:=L (a iy (m 1 i9)) v14
def bv:=L z0 v15
def gG:=L i9 z0
def d6:=L (a iC v15) (a v7 v4)
def eV:=L v7 v4
def gH:=L (m 5 (k 128)) i9
def d7:=L (m 7 (k 128)) i9
def d8:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def gI:=L v15 (k 128)
def dQ:=L ie v13
def gK:=L v15 ie
def cO:=L (m 0 (k 128)) v14
def g5:=L v15 (s (m 4 v11) (k 128))
def g6:=L (m 2 v2) v4
def gL:=L (s v15 (k 128)) v13
def gM:=L (a io (m 2 v15)) v14
def cs:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def gN:=L (a v4 z1) v7
def D:=E v7 (s (a iC v15) v4)
def gP:=L iv v0
def gQ:=L (a (k 114) z1) v4
def gR:=L v15 z0
def gS:=L (a (k 115) z1) v4
def gT:=L v15 z1
def gU:=L (k 2) v15
def gV:=L v5 z1
def gW:=L (k 3) v15
def eW:=E v15 z1
def gX:=L (a (k 116) z1) v4
def gZ:=E i9 (m 4 (k 128))
def bt:=L io v14
def g7:=E i9 (m 5 (k 128))
def h0:=L iB (m 2 (k 44))
def h1:=L (m 2 (a (k 44) z1)) iB
def bp:=G (m 2 (s (m 3 v4) iC)) (a (m 3 (s v15 v0)) v6)
def bR:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def ct:=E i9 (m 6 (k 128))
def dR:=L (s (a (a (s (m 5 (a (a ic v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cu:=L (m (-3) (k 128)) v14
def d9:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def cP:=L it ip
def cc:=L (s im (m 20 ip)) (m 2 v9)
def h2:=L v9 (k 373)
def g8:=L (a (k 373) z1) v9
def eX:=L (k 2) it
def dT:=L (s im (m 20 it)) (m 2 v9)
def da:=L (a v0 v2) v6
def db:=L ip z0
def dc:=L (s (s (a (m 5 (a (a ic v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dd:=L (m 8 (k 128)) i9
def bI:=E v11 ie
def h3:=L i9 (m 9 (k 128))
def h4:=E i9 (m 10 (k 128))
def cQ:=L iA i9
def eZ:=L (a (k 181) z1) v3
def h5:=L v9 (k 158)
def h6:=L iv v15
def g9:=L (a (k 158) z1) v9
def h7:=L (m 2 (a (k 84) z1)) iB
def h9:=L (a (k 341) z1) v7
def ha:=L (a (k 192) z1) v9
def hb:=L (a (k 170) z1) v4
def hc:=L i9 (m 15 (k 128))
def hd:=E i9 (m 16 (k 128))
def he:=L (m 17 (k 128)) i9
def de:=L (m 4 (s (s (a v15 iC) v7) v4)) v16
def hf:=L v16 (k 128)
def hg:=L v16 ie
def hh:=L v16 ii
def ga:=L (s v16 (k 128)) v13
def hj:=L (a io (m 2 v16)) v14
def I:Int:=400
def J:Int:=4136983904
def M:Int:=4210547220
def N:Int:=1735483928
def V:Int:=1200
def W:Int:=12410951712
def b0:Int:=12631641660
def b1:Int:=6838700128
def b6:Int:=2000
def b7:Int:=20516100384
def b8:Int:=20684919520
def b9:Int:=21052736100
def ba:Int:=5206451784
def bb:Int:=8677419640
def bh:Int:=1167183472
def bi:Int:=2334366944
def bm:Int:=29572321488
def bn:Int:=11671834720
def bo:Int:=34193500640
def bq:Int:=88716964464
def bu:Int:=68885838960
def bw:Int:=6610375168
def bx:=-87028588275
def bz:Int:=22961946320
def bC:=-17405717655
def bF:Int:=40386374141
def bJ:Int:=107402920608
def bK:Int:=11671916672
def bL:Int:=138111577632
def bM:Int:=3501550416
def bN:Int:=7003100832
def bO:Int:=846694953
def bS:Int:=114809731600
def bT:Int:=147861607440
def bU:Int:=19831125504
def bV:Int:=583591736
def bW:Int:=59144642976
def ch:Int:=1652593792
def ci:Int:=18076449688
def cj:Int:=2105273610
def ck:Int:=5733882935
def cl:Int:=62054758560
def cm:Int:=63158208300
def cw:=-52217152965
def cx:Int:=179102570944
def cy:Int:=2068491952
def cz:Int:=216917396256
def cA:Int:=2314532871
def cB:Int:=27114674532
def cC:Int:=3305187584
def cD:Int:=33051875840
def cE:Int:=35015504160
def cF:Int:=35015750016
def cG:Int:=39483467328
def cH:Int:=681773152
def cI:Int:=8262968960
def cJ:Int:=867741964
def cS:Int:=103918076992
def cT:Int:=119999988000
def cU:Int:=272419209184
def cV:Int:=493140131540
def cW:Int:=52217152965
def cX:Int:=98628026308
def dh:=-216917396256
def di:Int:=102580501920
def dj:Int:=1034245976
def dk:Int:=103424597600
def dl:Int:=1052636805
def dm:Int:=105263680500
def dn:Int:=111848760640
def dp:Int:=13161155776
def dq:Int:=169945660512
def dr:Int:=1709675032
def ds:Int:=170967503200
def dt:Int:=198827153228
def du:Int:=239475596320
def dv:Int:=258512418624
def dw:Int:=26032258920
def dx:Int:=43387098200
def dy:Int:=62827136768
def dz:Int:=6322455648
def dA:Int:=646039372512
def dB:Int:=67355364896
def dW:=-5733882935
def dX:=-8677419640
def dY:Int:=10342459760
def dZ:Int:=109514475648
def e0:Int:=11572664355
def e1:Int:=116993645888
def e2:Int:=118342991296
def e3:Int:=118636441696
def e4:Int:=12457304096
def e5:Int:=14786160737
def e6:Int:=16525937920
def e7:Int:=17405717655
def e8:Int:=1750775208
def e9:Int:=17507752080
def ea:Int:=177433928928
def eb:Int:=204853795712
def ec:Int:=225514450912
def ed:Int:=243562625268
def ee:Int:=246570065770
def ef:Int:=25510387744
def eg:Int:=28270608160
def eh:Int:=28669414675
def ei:Int:=291795868
def ej:Int:=29999997000
def ek:Int:=314135274080
def el:Int:=331118471284
def em:Int:=3408865760
def en:Int:=37371912288
def eo:Int:=38697997952
def ep:Int:=39928584392
def er:Int:=433870982
def es:Int:=4338709820
def et:Int:=43819676032
def eu:Int:=459168564704
def ev:Int:=49287202480
def ew:Int:=49314013154
def ey:Int:=51020775488
def ez:Int:=5835907116
def eA:Int:=5835917360
def eB:Int:=58359378480
def eC:Int:=59171495648
def eD:Int:=615465421664
def eE:Int:=72305798752
def eF:Int:=73713502112
def eG:Int:=74498971488
def eH:Int:=81634497184
def eI:Int:=8210721920
def eJ:Int:=87232657125
def eK:Int:=8944742112
def eL:Int:=89551285472
def eM:Int:=98574404960
def eN:Int:=9870866832
def fc:=-1735483928
def fd:=-191462894205
def fe:=-23623367159
def ff:=-261085764825
def fg:=-435142941375
def fh:=-693898192016
def fi:Int:=105007464288
def fj:Int:=112757225456
def fk:Int:=118116835795
def fl:Int:=118687460768
def fm:Int:=120631002976
def fo:Int:=121159122423
def fp:Int:=127414962416
def fq:Int:=179004867680
def fr:Int:=179005687200
def fs:Int:=203349358240
def ft:Int:=234191870552
def fu:Int:=242029654624
def fv:Int:=252581409520
def fw:Int:=295723214880
def fx:Int:=295884078924
def fy:Int:=325295536368
def fz:Int:=328543426944
def fA:Int:=342322075648
def fB:Int:=344429194800
def fC:Int:=355028553908
def fD:Int:=372494857440
def fE:Int:=389083692388
def fF:Int:=393810708896
def fG:Int:=414334732896
def fH:Int:=443584822320
def fI:Int:=456881825400
def fJ:Int:=574048658000
def fK:Int:=619836002080
def fL:Int:=739308037200
def fM:Int:=784473182208
@[reducible] def c0:List FQ.C:=[p [fN,fO] [1,1],p [fO,fN] [1,1],p [gC,hk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dU,f1,hI] [4,1,1],p [dU,f1,hP] [4,1,1],p [dU,f1,hU] [4,1,1],p [cg,gg,gq] [1,1,1],p [cg,gr,gs] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gv,gx] [1,1],p [gy,gz] [1,1],p [fZ,g1] [1,1],p [g1,fZ] [1,1],p [cg,gD,d5,gJ] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [cg,gO,gY,dS,eY] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [dU,h8,hi,cv,hl,hm] [12,-6,1,-6,2,10],p [e,hn,f0,ho,hp,hq] [2,-1,-2,1,1,4],p [hr,gb,hs,bk,ht,hu] [4,8,1,4,4,8]]
@[reducible] def c5:List FQ.C:=[p [e,hv,hw,hx,hy] [4,4,4,1,4],p [cg,B,hz,hA,hB,hC] [2,1,1,1,-3,1],p [cg,B,df,cf,hD,hE,hF] [5,3,3,3,1,-4,6]]
@[reducible] def c6:List FQ.C:=[p [e,hG,hH,hJ,f0,hK,dS,hL] [37,12,-1,1,-50,4,29,75]]
@[reducible] def c7:List FQ.C:=[p [e,B,df,cf,dV,f2,f3,hM,f4] [1,51,43,2,2,1,4,-1,1],p [e,B,df,cf,dV,f2,f3,hN,f4] [1,51,43,2,2,1,4,-1,1],p [e,B,df,cf,dV,f2,f3,hO,f4] [1,51,43,2,2,1,4,1,1],p [e,cR,d,cf,f5,dg,f6,f7,hQ] [14,6,1,2,2,2,5,-1,1],p [e,cR,d,cf,f5,dg,f6,f7,hR] [14,6,1,2,2,2,5,-1,1],p [e,B,d,hS,dg,hT,f8,f9,dS] [8,6,2,2,12,-6,1,10,6],p [e,cR,d,cf,f5,dg,f7,f8,hV] [14,6,6,2,2,12,-6,1,10],p [e,cR,d,fa,gc,gd,gf,f9,hW] [14,6,2,2,12,-6,1,10,6],p [e,cR,d,fa,gc,gd,gf,f9,hX] [14,6,2,2,12,-6,1,10,6],p [hY,hZ,gb,i0,i1,fb,dS,i2] [12,36,24,9,4,4,28,36]]
@[reducible] def c8:List FQ.C:=[p [e,cR,d,fa,i3,i4,i5,i6,i7,gh] [14,6,2,2,6,12,-6,1,10,6],p [cg,B,df,cf,dV,dg,f6,gi,f8,gj] [4,8,2,2,2,4,2,-2,1,2],p [cg,gk,f0,gl,gm,fb,bX,gn,go,gp] [80,-20,-40,5,2,40,4,60,4,80]]
@[reducible] def c9:List FQ.C:=[p [i,b,e,fP,c,q,x,t,bf,cn,bd,r,fQ,g,br] [5,2169354910,42171551255,15999,8548375160,500,2917958680,cI,25645770333,48285065385,25645754334,49354238166,-28669350679,5263184025,5171229880],p [i,b,e,fP,c,x,t,bf,cn,bd,r,fQ,g,bl,dC] [5,2169354910,42171551255,15999,8548375160,2917958680,cI,25645770333,48285065385,25645754334,49354238166,-28669350679,5263184025,500,5171229880],p [i,b,l,d,U,y,c,f,fR,bg,r,w,o,bl,dC] [12,ba,b0,441817886272,247421292724,en,b7,102723166128,bi,37371720300,dv,-40545318245,138916847280,V,W],p [i,b,l,e,c,q,x,f,bj,cY,bg,eO,cK,fS,gu] [12,ba,b0,335546089932,b7,V,bN,bU,34252792316,103518885604,295884138924,14931516380,ea,56769433923,W],p [i,b,l,e,c,x,f,bj,cY,bg,eO,cK,fS,bl,dC] [12,ba,b0,335546089932,b7,bN,bU,34252792316,103518885604,295884138924,14931516380,ea,56769433923,V,W],p [i,b,l,h,e,eP,c,q,x,f,cK,dD,bk,o,fT] [1,er,dl,9870850840,18091323321,eN,dr,100,bV,7393080372,7,dj,ej,5740486580,e5],p [i,b,l,h,e,eP,c,q,x,cK,dD,bk,dE,bG,fT] [1,er,dl,9870850840,18091323321,eN,dr,100,bV,7,dj,ej,ch,14786160744,e5],p [i,b,l,e,c,q,x,t,eO,cK,fU,dD,cv,bG,gw] [4,N,M,13220650336,b1,I,bi,bw,cG,bW,e5,J,41033053344,bW,98628046308]]
@[reducible] def c10:List FQ.C:=[p [i,b,l,U,c,q,bc,f,bj,fR,bg,bd,w,o,z,eQ] [12,ba,b0,26280786388,b7,V,dv,65119690640,463126400,bi,258512226636,en,-105173422901,101313371792,W,dv],p [i,b,l,b4,d,y,c,q,f,r,w,o,z,co,eR,bA] [4,N,M,16722264748,75685129952,35801096464,b1,I,bm,109514393696,bC,bz,J,40976,bh,bK],p [i,b,l,b4,d,U,y,c,q,bc,f,r,w,o,z,fV] [4,N,M,69245602940,87357210528,bK,e4,b1,I,bn,bm,dZ,bC,bz,J,bh],p [i,b,l,b4,d,c,q,bc,t,bf,bd,r,w,z,dF,cp] [20,bb,b9,116718257420,269561996320,bo,b6,116718756960,cD,fr,237364451040,197416517120,bx,b8,2917979168,2917938192],p [i,b,l,b4,d,U,y,c,q,f,r,w,o,z,co,cL] [4,N,M,34230098780,40669871648,bK,18293221456,b1,I,bm,eG,bC,bz,J,e9,bh],p [i,b,l,b4,d,U,y,c,q,bc,f,r,w,o,z,fW] [12,ba,b0,9315618580,51978606624,cF,bJ,b7,V,23343669440,bq,188481410304,cw,bu,W,bV],p [i,b,l,b4,d,U,y,c,q,bc,f,r,w,o,z,fX] [12,ba,b0,32659288020,98665945504,cF,bJ,b7,V,bn,bq,211825079744,cw,bu,W,ei],p [i,b,l,b4,y,c,q,f,r,cZ,w,o,z,bH,dG,bA] [20,bb,b9,157014216640,fr,bo,b6,bT,358359041160,189212517560,bx,bS,b8,10244,ez,eB],p [i,b,l,y,c,q,bc,f,bd,r,w,o,z,bX,dF,cp] [20,bb,b9,134780998160,bo,b6,116718756960,45278154560,102583452880,197416517120,bx,12226278720,b8,18062740740,2917979168,2917938192],p [i,b,l,d,U,y,c,q,f,r,w,o,z,bH,bX,cL] [4,N,M,5654367488,81952,47472808256,b1,I,bm,dy,bC,bz,J,bV,3703364060,bV],p [i,b,l,d,y,c,q,f,r,w,o,z,bH,bX,dH,bA] [20,bb,b9,eg,295723829520,bo,b6,bT,ek,bx,bS,b8,10244,3927692760,ez,eB],p [i,b,l,U,y,c,q,bc,f,r,w,o,z,bX,dF,cp] [100,dx,dm,205166905760,981655349440,ds,10000,378426879040,fL,1397416397120,fg,fJ,dk,192897156580,4331550552,24848036248],p [i,b,l,d,U,y,c,q,f,r,w,o,z,bH,bX,dI] [4,N,M,5654367488,81952,47472808256,b1,I,bm,dy,bC,bz,J,bV,3703364060,bV],p [i,b,l,y,c,q,f,bd,r,w,o,z,bH,bX,dJ,bA] [20,bb,b9,282924177680,bo,b6,144040274240,3821333200,296178636800,bx,110988398400,b8,448926176,11329257860,897831864,49381059840],p [i,b,l,d,y,c,q,f,r,w,o,z,bH,bX,dK,bA] [140,60741937480,147369152700,197894257120,1953348664320,239354504480,14000,0xf0fcab8c70,2198946918560,-609200117925,803668121200,144794436640,5835978824,56673384900,2917953558,291797507040],p [i,b,l,d,U,y,c,q,bc,f,r,w,o,z,bX,cp] [4,N,M,17326202208,bK,35800973536,b1,I,bn,bm,dy,bC,bz,J,785405380,bh]]
@[reducible] def c11:List FQ.C:=[p [i,b,l,b4,d,y,c,q,f,r,w,o,z,bH,d0,dG] [20,bb,b9,346226734200,378425035120,62286930240,bo,b6,bT,547571558720,bx,bS,b8,10244,eB,ez],p [i,b,l,d,y,c,q,bD,f,r,w,o,z,d0,gA,dH] [20,bb,b9,eg,175077635900,bo,b6,3927436660,bT,ek,bx,bS,b8,eB,10244,ez],p [i,b,l,d,y,c,q,f,r,w,o,z,co,bH,d0,dI] [60,dw,cm,84811824480,638022588960,di,6000,fH,942405822240,ff,fB,cl,49379894800,7519394036,24690869360,9988358044],p [i,b,l,d,y,c,q,f,bd,r,w,o,z,bH,d0,dJ] [20,bb,b9,22658515720,172832800140,bo,b6,132711016380,15150591060,296178636800,bx,99659140540,b8,448926176,49381059840,897831864],p [i,b,l,b4,d,y,c,q,f,r,w,o,z,co,d0,dK] [12,ba,b0,9315372724,16962364896,95730962960,b7,V,bq,188481164448,cw,bu,W,11671957648,cF,ei],p [i,b,l,d,y,c,q,bD,f,bg,r,w,o,z,co,eS] [4,N,M,40669871648,11671980668,b1,I,6621240788,bm,bK,eG,bC,bz,J,e9,bh],p [i,b,l,b4,d,y,c,q,f,r,w,o,z,bY,dG,bA] [20,bb,b9,346227169570,378425342440,fr,bo,b6,bT,547571763600,bx,bS,b8,5122,5835912238,58359532140],p [i,b,l,b4,d,y,c,q,bc,f,bg,r,w,o,z,fV] [4,N,M,80917519612,87357210528,e4,b1,I,bn,bm,bK,dZ,bC,bz,J,bh],p [i,b,l,b4,d,y,c,q,bc,f,bg,r,w,o,z,cp] [4,N,M,10886511292,17326202208,35800973536,b1,I,bn,bm,bK,dy,bC,bz,J,bh],p [i,b,l,b4,d,y,c,q,f,bg,r,w,o,z,bY,cL] [44,19090323208,46316019420,277321392932,fA,fF,75225701408,4400,fy,93375579232,fM,fd,fv,45506822944,bM,9337467776],p [i,b,l,b4,d,y,c,q,bc,f,bg,r,w,o,z,fW] [12,ba,b0,44331368596,51978606624,bJ,b7,V,23343669440,bq,cF,188481410304,cw,bu,W,bV],p [i,b,l,b4,d,y,c,q,bc,f,bg,r,w,o,z,fX] [12,ba,b0,67675038036,98665945504,bJ,b7,V,bn,bq,cF,211825079744,cw,bu,W,ei],p [i,b,l,d,y,c,q,bD,f,r,w,o,z,bY,dH,bA] [20,bb,b9,eg,291796367250,bo,b6,3927564710,bT,ek,bx,bS,b8,5122,5835912238,58359532140],p [i,b,l,b4,y,c,q,bc,f,bg,r,w,o,z,dF,cp] [100,dx,dm,12269749180,981655349440,ds,10000,378426879040,fL,205166905760,1397416397120,fg,fJ,dk,4331550552,24848036248],p [i,b,l,b4,d,U,y,c,q,f,r,w,o,z,bY,cL] [44,19090323208,46316019420,183945813700,fA,93375579232,fF,75225701408,4400,fy,fM,fd,fv,45506822944,bM,9337467776],p [i,b,l,b4,d,U,y,c,q,f,r,w,o,z,bY,dI] [44,19090323208,46316019420,183945813700,fA,93375579232,fF,75225701408,4400,fy,fM,fd,fv,45506822944,bM,9337467776]]
@[reducible] def c12:List FQ.C:=[p [i,b,l,y,c,q,bD,f,bd,r,w,o,z,bY,dJ,bA] [500,216935491000,526318402500,7032293130540,854837516000,50000,130596546660,3583049808960,113490377040,7386508872960,-2175714706875,2756752912960,517122988000,5836040288,23343648952,1400629181120],p [i,b,l,b4,d,y,c,q,f,r,w,o,z,bY,dK,bA] [20,bb,b9,2806180180,eg,286745605440,bo,b6,bT,ek,bx,bS,b8,448921448,448916326,53870368880],p [i,b,l,b4,d,y,c,q,f,r,w,o,z,bZ,dG,bA] [60,dw,cm,0xf1d63766bc,1135275720000,537017471360,di,6000,fH,1642715085920,ff,fB,cl,20488,17507731592,175078750080],p [i,b,l,b4,d,y,c,q,f,bg,r,w,o,z,bZ,cL] [20,bb,b9,150725192900,fs,fq,bo,b6,bT,58359583360,fD,bx,bS,b8,e8,4085142152],p [i,b,l,d,y,c,q,bD,f,r,w,o,z,bZ,dH,bA] [60,dw,cm,84811824480,875389281020,di,6000,11782822180,fH,942405822240,ff,fB,cl,20488,17507731592,175078750080],p [i,b,l,d,U,y,c,q,bc,f,bg,r,w,o,z,cp] [4,N,M,17326202208,10886511292,35800973536,b1,I,bn,bm,785405380,dy,bC,bz,J,bh],p [i,b,l,b4,d,U,y,c,q,f,r,w,o,z,bZ,cL] [20,bb,b9,92365609540,fs,58359583360,fq,bo,b6,bT,fD,bx,bS,b8,e8,4085142152],p [i,b,l,b4,d,U,y,c,q,f,r,w,o,z,bZ,dI] [20,bb,b9,92365609540,fs,58359583360,fq,bo,b6,bT,fD,bx,bS,b8,e8,4085142152],p [i,b,l,y,c,q,bD,f,bd,r,w,o,z,bZ,dJ,bA] [380,164870973160,400001985900,5398234349860,649676512160,38000,138938449420,2727786687040,81583854320,5618415575680,-1653543177225,2099801046080,393013470880,5836040288,17507731592,1108832083840],p [i,b,l,d,y,c,q,bD,f,r,w,o,z,bZ,dK,bA] [100,dx,dm,141353040800,1473571911360,ds,10000,5048260640,fL,1570676370400,fg,fJ,dk,2917989412,2188466449,291797916800],p [i,b,l,b4,e,d,y,fY,c,q,dL,cq,r,w,cr,z] [4,N,M,57137068476,1908569744,173640757344,2056322000,eK,b1,I,cH,21309352528,146820372672,fe,ch,J],p [i,b,l,b4,e,d,y,fY,c,dL,cq,r,w,cr,bl,dC] [4,N,M,57137068476,1908569744,173640757344,2056322000,eK,b1,cH,21309352528,146820372672,fe,ch,I,J],p [i,b,l,d,y,c,q,dL,cq,cn,r,dM,cZ,bP,cr,bs] [4,N,M,51732341416,18037236480,b1,I,cH,19400782784,3817139488,85866164708,eK,43064723740,fe,ch,J],p [i,b,l,d,c,q,bD,cq,bd,r,dM,cZ,bP,cd,cr,bs] [12,ba,b0,88423042520,b7,V,43474863024,53291211168,10636846416,213574656844,cE,173218008500,-73597194085,cH,4957781376,W],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,bP,cd,eQ,bs] [12,ba,b0,31615260812,40147364448,b7,V,223496914464,bU,en,145194122784,bJ,-105173422901,bi,dv,W],p [i,b,l,b4,d,U,c,q,bc,f,bd,r,bP,o,eR,bs] [4,N,M,29179650796,112271818720,bK,b1,I,bn,17115017392,e4,dZ,bC,10504642224,bh,J]]
@[reducible] def c13:List FQ.C:=[p [i,b,l,h,e,d,c,q,bc,t,bf,bd,r,bP,bH,bs] [4,N,M,17507688084,11671752768,30568893728,b1,I,cE,bw,bW,bW,16139797888,bC,bh,J],p [i,b,l,d,y,c,q,f,bg,bd,r,bP,o,co,eS,bs] [4,N,M,53912353224,11671980668,b1,I,22951080700,bK,6621240788,eG,bC,16340705532,e9,bh,J],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,bP,cd,bY,bs] [100,dx,dm,227556004180,980842416960,ds,10000,1647047271680,165259379200,311432602400,1209951023200,895024338400,-409686657215,5091256832,21542701552,dk],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,bP,cd,bZ,bs] [60,dw,cm,131147927120,523877345520,di,6000,1117484572320,99155627520,186859561440,725970613920,537014603040,-256583345105,900483944,16157026164,cl],p [i,b,l,d,y,c,q,dL,cq,cn,r,dM,cZ,ca,cr,bs] [4,N,M,51732341416,18037236480,b1,I,cH,19400782784,3817139488,85866164708,eK,43064723740,23623367159,ch,J],p [i,b,l,d,c,q,bD,cq,bd,r,dM,cZ,ca,cd,cr,bs] [12,ba,b0,88423042520,b7,V,43474863024,53291211168,10636846416,213574656844,cE,173218008500,73597194085,cH,4957781376,W],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,ca,cd,eQ,bs] [12,ba,b0,31615260812,40147364448,b7,V,223496914464,bU,en,145194122784,bJ,105173422901,bi,dv,W],p [i,b,l,b4,d,U,c,q,bc,f,bd,r,ca,o,eR,bs] [4,N,M,29179650796,112271818720,bK,b1,I,bn,17115017392,e4,dZ,e7,10504642224,bh,J],p [i,b,l,h,e,d,c,q,bc,t,bf,bd,r,ca,bH,bs] [4,N,M,17507688084,11671752768,30568893728,b1,I,cE,bw,bW,bW,16139797888,e7,bh,J],p [i,b,l,d,y,c,q,bD,f,bg,r,ca,o,co,eS,bs] [4,N,M,40669871648,11671980668,b1,I,6621240788,bm,bK,eG,e7,bz,e9,bh,J],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,ca,cd,bY,bs] [100,dx,dm,227556004180,980842416960,ds,10000,1647047271680,165259379200,311432602400,1209951023200,895024338400,409686657215,5091256832,21542701552,dk],p [i,b,l,h,e,c,q,bc,t,bf,bg,bd,ca,cd,bZ,bs] [60,dw,cm,131147927120,523877345520,di,6000,1117484572320,99155627520,186859561440,725970613920,537014603040,256583345105,900483944,16157026164,cl],p [i,b,l,h,e,c,q,x,cY,cK,fU,dD,bk,g0,gB,cr] [4,N,M,90365077348,26441400672,b1,I,cH,138639094848,26092767136,e5,J,cT,96020389792,cI,ch],p [j,A,h,e,B,b3,g,x,t,bf,bj,bQ,bl,w,d1,be] [4,M,cX,6898194688,dz,dp,I,bi,bw,eI,dB,N,104683013112,bO,eE,J],p [j,A,h,e,B,b3,g,x,t,bf,bj,w,d1,dN,bB,be] [4,M,cX,6898194688,dz,dp,I,bi,bw,eI,dB,bO,eE,104683013112,fc,J],p [j,A,h,e,B,b3,g,x,t,bf,bj,w,d1,d2,d3,be] [12,b0,fx,20694584064,18967366944,cG,V,bN,bU,24632165760,202066094688,2540084859,cz,-312313555408,N,W]]
@[reducible] def c14:List FQ.C:=[p [j,A,h,e,B,b3,g,x,t,bf,bj,w,d1,eT,eU,be] [4,M,cX,6898194688,dz,dp,I,bi,bw,eI,dB,bO,eE,102947529184,N,J],p [j,h,e,B,b3,g,x,t,bf,bj,bQ,dO,dP,bP,br,be] [4,66250811948,79203993440,dz,dp,I,bi,bw,eI,dB,N,ep,32377214360,bO,M,J],p [j,b,e,c,g,x,t,bD,cY,cn,g2,b5,d4,cM,bk,fb] [1,er,13176029416,dr,100,bV,ch,eN,20999,14786139745,-5733861936,10416017080,dl,dj,ej,9870845833],p [j,b,h,d,B,b3,g,x,t,bD,bE,b5,d4,cM,gE,bG] [6,2603225892,118687334774,57374939536,6943598613,17201648805,600,bM,9915562752,29254704688,42142081579,62496102480,6315820830,6205475856,118805990160,bq],p [j,b,h,e,c,g,x,cY,cq,g2,b5,d4,cM,bk,g0,dE] [1,er,24657006577,3305162584,dr,100,bV,eN,14786160744,4136983897,10416017080,dl,dj,ej,24657027576,ch],p [j,b,h,e,B,b3,g,x,t,bE,b5,d4,cM,cv,bG,gF] [2,cJ,13161113778,39601996720,cA,ck,200,bh,cC,bO,20832034160,cj,cy,33677682448,bm,36152899376],p [j,b,A,h,e,B,b3,g,x,b5,cN,ce,bk,bG,dE,g3] [4,N,M,26322227556,79203993440,dz,dp,I,bi,41664068320,bO,J,dB,bW,bw,eE]]
@[reducible] def c15:List FQ.C:=[p [j,A,h,e,eP,c,g,x,t,cb,bf,bj,b2,bQ,bl,d1,g4] [4,M,98628026301,13220650063,39483467412,b1,I,2334366937,bw,7,60855345038,119999987993,7,N,78360701504,59144642948,J],p [j,A,h,e,d,bv,B,b3,g,x,t,b2,bQ,bl,gG,d6,g4] [20,b9,cV,cx,ey,e2,cS,bL,b6,bn,cD,eM,bb,ft,19701454621,cz,b8],p [j,A,h,e,d,bv,B,b3,g,x,t,b2,bQ,bl,w,d6,be] [20,b9,cV,cx,ey,e2,cS,bL,b6,bn,cD,eM,bb,ft,bF,cz,b8],p [j,A,h,e,d,bv,B,b3,g,x,t,b2,w,d6,dN,bB,be] [20,b9,cV,cx,ey,e2,cS,bL,b6,bn,cD,eM,bF,cz,ft,dX,b8],p [j,A,h,e,d,bv,B,b3,g,x,t,b2,w,d6,d2,d3,be] [60,cm,1479420394620,537307712832,153062326464,355028973888,311754230976,fG,6000,cE,99155627520,fw,fo,650752188768,fh,bb,cl],p [j,A,h,e,d,bv,B,b3,g,x,t,b2,w,d6,eT,eU,be] [20,b9,cV,cx,ey,e2,cS,bL,b6,bn,cD,eM,bF,cz,ec,bb,b8],p [j,A,h,e,U,c,g,t,cb,bj,b2,bQ,dO,dP,eV,ca,be] [4,M,86415068556,fi,65524078912,b1,I,bw,bi,52141542144,bi,N,ep,9878590808,67495870656,10402616823,J],p [j,A,h,e,U,c,g,t,cb,bj,b2,bQ,dO,dP,eV,gH,be] [4,M,86415068556,fi,65524078912,b1,I,bw,bi,52141542144,bi,N,ep,9878590808,67495870656,10402616823,J],p [j,A,h,e,U,c,g,t,cb,bj,b2,bQ,dO,dP,eV,d7,be] [4,M,86415068556,fi,65524078912,b1,I,bw,bi,52141542144,bi,N,ep,9878590808,67495870656,10402616823,J],p [j,b,h,e,U,B,b3,g,x,t,bj,bl,bE,br,d8,gI,ce] [2,cJ,ew,7554458304,4105360960,cA,ck,200,bh,cC,bm,51473764592,bO,cj,ci,ci,cy],p [j,b,h,e,U,B,b3,g,x,t,bj,bl,bE,dQ,d8,gK,cO] [2,cJ,ew,7554458304,4105360960,cA,ck,200,bh,cC,bm,51473764592,bO,cj,ci,ci,cy],p [j,b,h,e,U,B,b3,g,x,t,bj,bE,b5,dQ,d8,g5,cO] [2,cJ,ew,7554458304,4105360960,cA,ck,200,bh,cC,bm,bO,20832034160,cj,ci,ci,cy],p [j,b,h,e,B,b3,g,x,t,bE,b5,d4,d8,cM,cv,bG,g5] [2,cJ,ew,3449097344,cA,ck,200,bh,cC,bO,20832034160,cj,ci,cy,33677682448,bm,ci],p [j,h,e,B,b3,g,x,f,bj,cn,bQ,bE,g6,gL,dN,gM,d8] [2,37107002298,14910470836,cA,ck,200,bh,cC,10754935464,12207010856,cJ,bO,11461373492,cj,5004737860,cy,6242257514],p [j,b,h,d,B,b3,g,x,f,b2,bl,cs,gN,D,bP,br,be] [12,ba,208338248460,43945997760,156535247360,1959686816,V,bN,bU,45923892640,141947241248,87545830464,16596426752,-133469723104,27551109835,b0,W],p [j,b,A,h,c,g,x,t,bf,b2,D,b5,cN,ce,gP,gQ,gR] [4,N,M,cX,b1,I,bi,bw,300855321024,cT,cG,fm,dW,J,dn,bL,159483455328]]
@[reducible] def c16:List FQ.C:=[p [j,b,A,e,c,g,x,t,D,b5,cN,ce,gS,bk,bG,gT,g3] [4,N,M,dn,b1,I,bi,bw,cG,fm,dW,J,39483551324,cT,bW,cG,cX],p [j,b,A,h,e,B,b3,g,x,t,bl,D,cN,ce,bk,bG,gU] [20,bb,b9,cV,cx,cS,bL,b6,bn,cD,ec,dh,bF,b8,47553629472,fw,cz],p [j,b,A,h,e,B,b3,g,x,gV,bl,D,cN,ce,bk,dE,gW] [20,bb,b9,cV,cx,cS,bL,b6,bn,fw,ec,dh,bF,b8,47553629472,cD,cz],p [j,b,A,h,e,c,g,x,t,D,b5,cN,ce,cv,eW,bG,gX] [4,N,M,cX,dn,b1,I,bi,bw,cG,fm,dW,J,cT,cG,bW,bL],p [j,b,h,e,d,B,g,x,t,f,b2,bl,cs,D,gZ,br,bt] [20,bb,fC,40990993312,31252189152,fu,b6,bn,3398996336,29652879504,78805818624,ec,bL,dh,bF,b9,b8],p [j,b,A,h,d,B,b3,g,x,t,bf,b2,bl,D,g7,cO,h0] [12,ba,b0,474986649868,352361859392,98171360384,fl,V,bN,bU,535402012032,237611980320,350231755680,-237611980320,42142081579,W,cx],p [j,b,A,h,e,B,b3,g,x,t,bf,b2,bl,D,g7,cO,h1] [28,12148387496,29473830540,521032417372,352361859392,111612554432,159483455328,2800,16340568608,46272626176,192185783232,202066094688,112483711136,-202066094688,39604547119,28958887328,169363766784],p [j,b,h,e,c,g,cb,bj,b2,bp,D,bR,b5,ct,br,dR,cu] [20,bb,ed,e1,bo,b6,em,eH,et,eb,eD,e3,fK,-118116835795,b9,cI,b8],p [j,b,d,U,c,g,f,D,b5,ct,br,o,d9,cP,cc,cu,h2] [12,ba,2357477115084,2362448189192,b7,V,bq,1242520850592,2610033906144,-490519908645,b0,bu,414173700860,355028889892,47331825984,W,87660551136],p [j,b,bv,g,f,bp,D,b5,ct,br,o,cP,cc,cu,g8,bk,d5] [1076,466845176632,0xc2dd7a4da10,107600,7954954480272,389497981540,1947467312776,0xc5197b490e0,-2641698296815,1132637202180,6176763560080,0xbe343a7bb48,109928378730,1112848670176,408087950476,19209276224344,1839610334432],p [j,b,h,bv,c,g,f,D,b5,ct,br,o,d9,cu,g8,bk,eY] [4,N,144665218852,52590917760,fl,I,bm,-6553725216,28556617888,dW,M,bz,46037192544,J,bi,cT,dn],p [j,b,h,e,c,g,t,D,bR,b5,ct,br,cc,cu,cv,eW,bG] [12,ba,fx,3682247936,b7,V,bU,eF,184798916512,cU,cw,b0,bM,W,-379195702048,eo,ea],p [j,b,h,bv,c,g,f,bp,D,b5,ct,br,o,eX,dT,bk,cu] [12,ba,fE,18685956144,b7,V,bq,fp,fz,cU,cw,b0,bu,26850853080,bM,fI,W],p [j,b,d,U,c,g,f,da,bp,D,b5,ct,br,o,db,dc,cu] [12,ba,dq,dt,b7,V,bq,el,du,dA,eu,-87232657125,b0,bu,bJ,bN,W],p [j,b,A,h,e,c,g,cb,bj,b2,bp,D,bR,b5,d7,dR,be] [20,bb,b9,ed,e1,bo,b6,em,eH,et,eb,eD,e3,fK,fk,cI,b8],p [j,b,A,h,d,U,c,g,f,D,bR,b5,d7,o,cP,cc,be] [12,ba,b0,218488083020,298117458208,cF,b7,V,bq,eF,146100918560,cU,cW,bu,eo,bM,W]]
@[reducible] def c17:List FQ.C:=[p [j,b,A,h,bv,c,g,f,bp,D,b5,d7,o,eX,dT,bk,be] [12,ba,b0,fE,18685956144,b7,V,bq,fp,fz,cU,cW,bu,26850853080,bM,fI,W],p [j,b,A,d,U,c,g,f,da,bp,D,b5,d7,o,db,dc,be] [12,ba,b0,dq,dt,b7,V,bq,el,du,dA,eu,eJ,bu,bJ,bN,W],p [j,b,A,h,e,c,g,cb,bj,b2,bp,D,bR,b5,dd,dR,be] [20,bb,b9,ed,e1,bo,b6,em,eH,et,eb,eD,e3,fK,fk,cI,b8],p [j,b,A,h,d,U,c,g,f,D,bR,b5,dd,o,cP,cc,be] [12,ba,b0,218488083020,298117458208,cF,b7,V,bq,eF,146100918560,cU,cW,bu,eo,bM,W],p [j,b,A,h,bv,c,g,f,bp,D,b5,dd,o,eX,dT,bk,be] [12,ba,b0,fE,18685956144,b7,V,bq,fp,fz,cU,cW,bu,26850853080,bM,fI,W],p [j,b,A,h,d,c,g,f,da,bp,D,b5,dd,o,db,dc,be] [12,ba,b0,dt,dq,b7,V,bq,529945624512,du,dA,eu,eJ,bu,bJ,bN,W],p [j,b,A,d,U,c,g,f,da,bp,D,b5,dd,o,db,dc,be] [12,ba,b0,dq,dt,b7,V,bq,el,du,dA,eu,eJ,bu,bJ,bN,W],p [j,A,h,e,d,B,g,x,t,f,b2,cs,D,bI,bB,bt,h3] [20,b9,fC,40990993312,31252189152,fu,b6,bn,3398996336,29652879504,78805818624,bL,dh,-234191870552,dX,b8,bF],p [j,h,e,d,B,g,x,t,f,b2,cs,D,bI,bB,bt,h4,br] [20,fC,40990993312,31252189152,fu,b6,bn,3398996336,29652879504,78805818624,bL,dh,-234191870552,dX,b8,bF,b9],p [j,A,h,e,c,g,cb,bj,b2,bp,D,bR,bI,bB,bt,cQ,dR] [20,b9,ed,e1,bo,b6,em,eH,et,eb,eD,e3,611158582440,dX,b8,fk,cI],p [j,A,h,e,bv,c,g,f,D,bI,bB,bt,o,cP,cc,bk,eZ] [3,3157910415,51194432095,24343703476,19119511985,5129025096,300,22179241116,1022657873,31991754040,-1301612946,3102737928,17221459740,11388293818,875387604,78611697182,cW],p [j,A,h,d,U,c,g,f,D,bI,bB,bt,cQ,o,d9,cc,h5] [4,M,355028889892,430796815136,550796803136,b1,I,bm,414173616864,868275818120,fc,J,163506636215,bz,256400863584,15777275328,29220183712],p [j,A,g,f,D,bI,bB,bt,cQ,o,d9,cP,cc,bk,h6,g9,d5] [916,964215313380,91600,6772061620752,1168474709536,0xa7108cd2728,-397425819512,947369314016,2314038361115,5258285707280,389497981540,0xa72adc64a5c,100097916900,0xe8b81b33744,0xaa65e26b588,334374196376,1566062329312],p [j,A,h,c,g,f,D,bI,bB,bt,cQ,o,d9,h7,bk,g9,eY] [4,M,39483383332,fl,I,bm,19741733664,79412051720,fc,J,ck,bz,19741733664,78886376640,cT,bi,dn],p [j,A,h,e,c,g,t,D,bR,bI,bB,bt,cQ,cc,cv,eW,bG] [12,b0,fx,3682247936,b7,V,bU,eF,184798916512,267212757400,-5206451784,W,cW,bM,-379195702048,eo,ea],p [j,A,h,e,g,f,bp,D,bI,bB,bt,o,dT,bk,d5,eZ,h9] [1,dl,30993779310,13083087495,100,7393080372,5335061987,13087227281,14816352712,-433870982,dj,5740486580,ei,35835914360,dr,e7,3114326024]]
@[reducible] def c18:List FQ.C:=[p [j,A,h,e,g,f,bp,D,bI,bB,bt,o,bk,d5,eZ,ha,hb] [3,3157910415,69834035834,76604643885,300,22179241116,4136983897,12410951691,38220406088,-1301612946,3102737928,17221459740,89999991000,5129025096,17201648805,e8,44358482232],p [j,A,d,U,c,g,f,da,bp,D,bI,bB,bt,cQ,o,db,dc] [12,b0,dq,dt,b7,V,bq,el,du,dA,453962112920,-5206451784,W,eJ,bu,bJ,bN],p [j,A,h,e,d,B,g,x,t,f,b2,cs,D,d2,d3,bt,hc] [60,cm,0xf7fc0d721c,122972979936,93756567456,726088963872,6000,cE,10196989008,88958638512,236417455872,fG,-650752188768,fh,bb,cl,fo],p [j,h,e,d,B,g,x,t,f,b2,cs,D,d2,d3,bt,hd,br] [60,0xf7fc0d721c,122972979936,93756567456,726088963872,6000,cE,10196989008,88958638512,236417455872,fG,-650752188768,fh,bb,cl,fo,cm],p [j,A,h,d,U,c,g,t,cb,b2,bp,D,bR,d2,d3,bt,he] [12,b0,219050740492,15877442208,136178997984,b7,V,bU,bN,bW,69830237600,157349170656,45138441312,156898628016,N,W,31207850469],p [j,A,h,e,B,g,x,t,f,b2,bp,cs,D,bR,eT,eU,bt] [42,44210745810,849266154056,415950971994,169016731926,4200,24510852912,21201377424,48207561840,174867875856,65916580543,120411541635,-97529675862,150871457901,21252956536,18222581244,43438330992]]
@[reducible] def c19:List FQ.C:=[p [j,b,h,e,d,bv,B,b3,g,x,t,b2,bl,bE,br,de,hf,ce] [10,es,ee,eL,ef,eC,e0,eh,1000,eA,e6,ev,fj,bF,10526368050,cB,cB,dY],p [j,b,h,e,d,bv,B,b3,g,x,t,b2,bl,bE,dQ,de,hg,cO] [10,es,ee,eL,ef,eC,e0,eh,1000,eA,e6,ev,fj,bF,10526368050,cB,cB,dY],p [j,b,h,e,d,bv,B,b3,g,x,t,b2,bl,bE,dQ,de,hh,cO] [10,es,ee,eL,ef,eC,e0,eh,1000,eA,e6,ev,fj,bF,10526368050,cB,cB,dY],p [j,b,h,e,B,b3,g,x,t,bf,b2,cn,bE,g6,ga,b5,de,cM] [2,cJ,34210502222,16077391348,cA,ck,200,bh,cC,10794472764,8421094440,15103510932,3653726433,7014231044,cj,3989845280,cj,cy],p [j,h,e,d,bv,B,b3,g,x,t,b2,bQ,bE,br,ga,dN,hj,de] [10,ee,eL,ef,eC,e0,eh,1000,eA,e6,ev,es,bF,4096613038,6429755012,117095935276,dY,cB]]
end _F657_3
private theorem _k55:FQ.allOk 1 _F657_3.c0=true:=by decide +kernel
private theorem _k56:FQ.allOk 2 _F657_3.c1=true:=by decide +kernel
private theorem _k57:FQ.allOk 3 _F657_3.c2=true:=by decide +kernel
private theorem _k58:FQ.allOk 4 _F657_3.c3=true:=by decide +kernel
private theorem _k59:FQ.allOk 5 _F657_3.c4=true:=by decide +kernel
private theorem _k60:FQ.allOk 6 _F657_3.c5=true:=by decide +kernel
private theorem _k61:FQ.allOk 7 _F657_3.c6=true:=by decide +kernel
private theorem _k62:FQ.allOk 8 _F657_3.c7=true:=by decide +kernel
private theorem _k63:FQ.allOk 9 _F657_3.c8=true:=by decide +kernel
private theorem _k64:FQ.allOk 14 _F657_3.c9=true:=by decide +kernel
private theorem _k65:FQ.allOk 15 _F657_3.c10=true:=by decide +kernel
private theorem _k66:FQ.allOk 15 _F657_3.c11=true:=by decide +kernel
private theorem _k67:FQ.allOk 15 _F657_3.c12=true:=by decide +kernel
private theorem _k68:FQ.allOk 15 _F657_3.c13=true:=by decide +kernel
private theorem _k69:FQ.allOk 15 _F657_3.c14=true:=by decide +kernel
private theorem _k70:FQ.allOk 16 _F657_3.c15=true:=by decide +kernel
private theorem _k71:FQ.allOk 16 _F657_3.c16=true:=by decide +kernel
private theorem _k72:FQ.allOk 16 _F657_3.c17=true:=by decide +kernel
private theorem _k73:FQ.allOk 16 _F657_3.c18=true:=by decide +kernel
private theorem _k74:FQ.allOk 17 _F657_3.c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG12863x334
section ProofsLocalPay71PriceProofG12863x194hh0u0r2
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def h5:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def h6:=m 4 (a (s v3 v4) v7)
def h7:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def h8:=a (a (a (a (a (a (a (m 12816883297 (s v0 v1)) (m 3000 v1)) (m (-16299609573) v2)) (m 2191376432 v3)) (m 8768351966 (s v4 v5))) (m (-10959727998) v6)) (m (-1936788871) (s v7 v5))) (m 379479865 v8)
def h9:=s (m 8 v3) (m 4 v7)
def ha:=a (a h5 (k 21)) (m 15 v14)
def hb:=a (a h5 (k 31)) (m 15 v14)
def hc:=m 2 (k 128)
def hd:=m 4 (a (s v4 v7) v5)
def he:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hf:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hg:=m 3 (k 128)
def hh:=s (s (s (a (m 5 (a (a h9 v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def hi:=m (-2) (k 128)
def hj:=s v10 (m 2 v5)
def hk:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def hl:=m 4 (a (s v0 v1) v2)
def hm:=s (s h9 (k 34)) (m 31 v0)
def hn:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def ho:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hp:=m (-6) (k 128)
def hq:=s v4 v6
def hr:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hs:=s v1 (m 2 v0)
def ht:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def hu:=m 2 v11
def hv:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def hw:=m 2 (a (k 42) z1)
def df:=L v0 z0
def eU:=L (k 2) v0
def fL:=L hc v0
def gq:=E v0 (k 128)
def eG:=L (k 128) v0
def eJ:=L (m 4 v0) v1
def gH:=L v1 (k 128)
def gP:=L v1 hc
def gY:=L v1 hg
def h4:=L (k 2) v1
def fp:=L hs (m 4 z0)
def fq:=L v0 (a z1 (s v0 v1))
def fr:=L (a z1 z1) v0
def fu:=L (s v0 v1) (m 2 z0)
def V:=L z0 v0
def fy:=L v1 (k 174)
def fB:=L (m 4 (a (k 43) z1)) hs
def fE:=L (a (k 174) z1) v1
def fF:=L hs (m 4 (k 43))
def fI:=L z1 v0
def fM:=L v1 (k 180)
def fU:=L (m 4 (a (k 44) z1)) hs
def g2:=L (a (s v0 (m 2 v1)) z1) v2
def g4:=L v2 (s v0 (m 2 v1))
def gb:=L hc hl
def gg:=L hl (k 128)
def fd:=E hl hc
def fe:=L hg hl
def go:=L (a (a v1 v2) v0) z1
def gp:=L z0 (a (a v3 v4) v2)
def gr:=L (m 4 (a (s v3 v5) v4)) hi
def gs:=L (s v5 v1) (m 2 (k 31))
def gu:=L (k 128) v1
def ff:=L (a v2 v0) v3
def gv:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def gw:=L hw (s v4 v3)
def gx:=L (k 3) v5
def gy:=L v4 (k 86)
def eF:=L v0 z1
def cc:=L z0 v1
def gz:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gA:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gB:=E v4 z1
def gC:=E v5 z1
def cZ:=L (a v2 v1) z1
def cx:=L z0 v3
def dD:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eH:=L (s (m 2 v5) (m 2 v2)) v6
def eI:=L v5 (a v7 v2)
def gD:=E hd (k 128)
def eK:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gE:=E hd hc
def gF:=L hg hd
def fg:=L (a v1 v0) z1
def d:=L z0 v2
def fh:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eL:=L (k 128) v6
def eM:=L (a v7 z1) v5
def fi:=E v5 (s (a (m 2 v6) v2) v7)
def gG:=E hd (m 0 (k 128))
def gI:=E hd (m 1 (k 128))
def gJ:=E v5 (s (a (m 2 v6) v8) v7)
def gK:=E hd hg
def gL:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def fj:=E v3 (s (a (m 2 v4) v5) v6)
def fk:=E v4 (k 128)
def fl:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def gM:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gN:=L (s (s (s (s (a ht (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gO:=L (s v6 v0) (m 2 (k 42))
def gQ:=L v8 (k 373)
def gR:=L (s (a (a (s ht (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def gS:=L hw (s v6 v0)
def gT:=L (s v8 (m 2 v2)) (m 4 (k 42))
def fm:=L v9 (k 146)
def bi:=L v5 z1
def gU:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def gV:=E v7 (s (a (m 2 v5) v6) v4)
def gW:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def gX:=E v5 (k 128)
def gZ:=E (m 4 (a (s v8 v4) v7)) (m 6 (k 128))
def h0:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def h1:=L (s v9 (m 2 v1)) (m 4 (k 42))
def h2:=L v10 (k 146)
def h3:=L v8 (k 106)
def g:=T (a (a (a (a (a h8 (m 310790159 v9)) (m 460887872 v10)) (m 10 v11)) (m 437276320 v12)) (m 484197220 v13)) z0
def c:=L z0 v8
def b:=L v1 v0
def o:=L z0 v11
def l:=L z0 v9
def cm:=L v5 (a v3 v0)
def x:=L (a (a v6 v0) v2) z1
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def J:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b9:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def b2:=L z0 v13
def d0:=L (k 2) v10
def fo:=L hj (m 4 z0)
def f:=L z0 v6
def z:=L z0 v4
def B:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ci:=L (m 4 (a z0 z1)) hj
def dg:=L v3 (n z1)
def dh:=L v6 v4
def ba:=L z0 v5
def di:=L v4 z0
def dj:=L (a (n z1) z1) v3
def dk:=L (a z0 z1) v4
def i:=L (m 2 v5) v10
def r:=L v10 z0
def A:=L z0 v10
def b1:=L (k 128) v11
def bp:=L (m 0 (k 128)) v13
def q:=L (n (k 128)) v12
def M:=L (a v0 v2) z1
def eV:=L (s (m 5 hm) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def U:=E h6 (k 128)
def cP:=L (a v2 v5) z1
def eo:=L (m 2 v2) (a v3 v0)
def cs:=L z0 (a (a v3 v7) v0)
def eW:=L h6 (n (k 128))
def fs:=L hi v13
def ct:=L v6 z1
def dl:=L (a hp (m 1 h6)) v13
def dm:=L v2 z0
def eX:=L (m 2 (a (k 31) z1)) hq
def bt:=L v5 z0
def eY:=L h6 hi
def ft:=E v2 z1
def fv:=E v6 z0
def bZ:=L (a (s v14 (m 2 v7)) z1) v3
def bv:=L (a v4 (m 2 v7)) (m 2 v14)
def cu:=L (a v2 (m 3 v5)) v14
def bE:=L (s h7 (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bF:=L (s h7 (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bb:=L v14 (a (a (m 2 v4) v0) z1)
def b4:=L (m (-3) (k 128)) v13
def ep:=L v3 (s v14 (m 2 v7))
def er:=L (s h7 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bG:=L v14 z1
def es:=L z0 (a ha hr)
def et:=L z0 (a ha hn)
def dn:=L z0 (a ha hk)
def fw:=L z0 (a (m 6 ha) he)
def fx:=L z0 (a (m 12 ha) hf)
def dp:=L (s h7 (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def eu:=L z0 (a ha ho)
def ev:=L (s h7 (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def eZ:=L z0 (a hb hr)
def fz:=L z0 (a hb hn)
def f0:=L z0 (a hb hk)
def f1:=L z0 (a (m 6 hb) he)
def f2:=L z0 (a (m 12 hb) hf)
def fA:=L z0 (a hb ho)
def ew:=L v7 (a v4 v0)
def dq:=L (a (a hm v14) v6) v9
def cj:=L (s (a (a (s (m 5 (a (a h9 v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def f3:=L (s (m 2 v7) (m 2 v0)) v14
def bH:=E h6 hc
def bk:=L hp v13
def ca:=L (s (a (s (m 5 (a (a h9 v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bO:=L hg h6
def fC:=L z1 v5
def fD:=L (k 3) v14
def h:=T (a (a (a (a (a (a (a h8 (m 30000000120 v6)) (m 310790159 v9)) (m 460887872 v10)) (m (-4654288401) v11)) (m 10 v12)) (m 437276320 v13)) (m 484197220 v14)) z0
def W:=L (n (k 128)) v13
def bI:=L (s v11 (k 128)) v8
def j:=L (a v0 v2) v6
def cQ:=L (s hu v0) v4
def bc:=L hp v14
def dr:=L hc v11
def cb:=E v8 v11
def cR:=E v11 hg
def cS:=L hu (m 3 v8)
def ey:=L (m 4 (k 128)) v11
def ez:=L (m 4 (k 128)) v8
def ds:=L v11 v4
def eA:=L (m 2 v5) (a v4 v0)
def bJ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b5:=E v11 (k 128)
def fG:=L (m 4 (k 128)) v13
def f4:=L (m 6 (k 128)) v14
def cT:=E h6 hg
def ck:=L (m (-4) (k 128)) v14
def f5:=L (m 2 (a (k 57) z1)) hq
def cU:=E h6 (m 5 (k 128))
def bP:=L (m 0 (k 128)) v14
def f6:=L (a (k 89) z1) v4
def fH:=L v3 (k 83)
def bu:=L (a (a hm v15) v6) v9
def b6:=L (a v2 (m 3 v5)) v15
def f7:=L (a hp (m 1 h6)) v14
def bd:=L z0 v15
def fJ:=L h6 z0
def cV:=L (a hu v15) (a v7 v4)
def eB:=L v7 v4
def fK:=L (m 5 (k 128)) h6
def cW:=L (m 7 (k 128)) h6
def dt:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def fN:=L v15 (k 128)
def du:=L hc v13
def fO:=L v15 hc
def fP:=L v15 (s (m 4 v11) (k 128))
def fQ:=E v3 (s v4 v7)
def f8:=L (m 2 v2) v4
def fR:=L (s v15 (k 128)) v13
def fS:=L (a hi (m 2 v15)) v14
def eC:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fT:=L (a v4 z1) v7
def I:=E v7 (s (a hu v15) v4)
def fV:=L hq (m 2 (k 57))
def fW:=L v15 z1
def fX:=L (k 2) v15
def eD:=L (k 3) v15
def fY:=E h6 (m 4 (k 128))
def bA:=L hi v14
def fZ:=L v4 (k 89)
def g0:=L v15 z0
def g1:=L (a z0 z1) v15
def g3:=L (a (k 83) z1) v3
def bq:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bl:=E h6 (m 6 (k 128))
def bw:=L (s (a (a (s (m 5 (a (a h9 v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bm:=L (m (-3) (k 128)) v14
def f9:=L hq (m 2 (k 42))
def eE:=L hj (m 4 (k 42))
def dv:=L (a (k 106) z1) v3
def cv:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cl:=L hw hq
def fa:=L v3 (k 106)
def g5:=L hj (m 4 (k 43))
def g6:=L (m 4 (a (k 43) z1)) hj
def bj:=G (m 2 (s (m 3 v4) hu)) (a (m 3 (s v15 v0)) v6)
def fb:=L hq (m 2 (k 43))
def g7:=L hj (m 4 (k 44))
def g8:=L (a (k 86) z1) v4
def g9:=L (m 2 (a (k 43) z1)) hq
def ga:=L (a (k 373) z1) v9
def cX:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def dw:=L (s hh (m 20 hv)) (m 2 v9)
def gc:=L v9 (k 399)
def gd:=L (a (k 399) z1) v9
def dx:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def dy:=L (s hh (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def dz:=L hv z0
def dA:=L (s (s (a (m 5 (a (a h9 v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dB:=L (m 8 (k 128)) h6
def cw:=E v11 hc
def gf:=L h6 (m 9 (k 128))
def gh:=E h6 (m 10 (k 128))
def dC:=L (m 11 (k 128)) h6
def gi:=L h6 (m 15 (k 128))
def gj:=L (m 17 (k 128)) h6
def cY:=L (m 4 (s (s (a v15 hu) v7) v4)) v16
def gk:=L v16 (k 128)
def gl:=L v16 hc
def gm:=L v16 hg
def fc:=L (s v16 (k 128)) v13
def gn:=L (a hi (m 2 v16)) v14
def t:Int:=874552640
def w:Int:=968394440
def y:Int:=758959730
def D:Int:=25633760594
def N:Int:=310790159
def b3:Int:=621580318
def b7:Int:=5909787351
def b8:Int:=6831563095
def be:Int:=921775744
def bf:Int:=379479865
def bg:Int:=437276320
def bh:Int:=484197220
def bn:=-4203589806
def bo:Int:=12816880297
def br:Int:=68315630950
def bs:Int:=9323704770
def bx:Int:=13663126190
def bz:Int:=28828357863
def bB:Int:=3107901590
def bC:Int:=460887872
def bD:Int:=932370477
def bK:Int:=2623657920
def bL:Int:=2905183320
def bM:Int:=293979046704
def bN:Int:=8256330606
def bQ:Int:=122491426996
def bR:Int:=13118289600
def bS:Int:=13826636160
def bT:Int:=14525916600
def bU:Int:=16299609573
def bV:Int:=181054634412
def bW:Int:=390153529248
def bX:Int:=79421496578
def bY:Int:=90527362206
def cd:Int:=280366885
def ce:Int:=30633216054
def cf:Int:=4661852385
def cg:Int:=5247315840
def ch:Int:=76901281782
def cn:Int:=18467140941
def co:Int:=2276879190
def cp:Int:=4553758380
def cq:Int:=5810366640
def cr:Int:=7447323010
def cy:Int:=11239693646
def cz:Int:=11819574702
def cA:Int:=12610769418
def cB:Int:=1311828960
def cC:Int:=1452591660
def cD:Int:=17729362053
def cE:Int:=20494689285
def cF:Int:=22881650392
def cG:Int:=2486321272
def cH:Int:=2752110202
def cI:Int:=2983368240
def cJ:Int:=3035838920
def cK:Int:=3498210560
def cL:Int:=38450640891
def cM:Int:=3873577760
def cN:Int:=4103809098
def cO:Int:=5679343415
def d1:Int:=1231519830
def d2:Int:=1243160636
def d3:Int:=147737127528
def d4:Int:=153802563564
def d5:Int:=16415236392
def d6:Int:=2040527426
def d7:Int:=26903740146
def d8:Int:=345665904
def d9:Int:=35458724106
def da:Int:=3794798650
def db:Int:=40989378570
def dc:Int:=4128165303
def dd:Int:=586704573
def de:Int:=68644951176
def dE:=-147737127528
def dF:=-21760182852
def dG:Int:=102535042376
def dH:Int:=11239692846
def dI:Int:=1138439595
def dJ:Int:=11384395950
def dK:Int:=115221968
def dL:Int:=119355675069
def dM:Int:=124127621796
def dN:Int:=1517919460
def dO:Int:=1553950795
def dP:Int:=16435323240
def dQ:Int:=16489765906
def dR:Int:=166248406761
def dS:Int:=1749105280
def dT:Int:=17580035376
def dU:Int:=175817881215
def dV:Int:=1864740954
def dW:Int:=19112631372
def dX:Int:=19112636552
def dY:Int:=1936788880
def dZ:Int:=2087637877
def e0:Int:=2423432544
def e1:Int:=27326252380
def e2:Int:=2785470625
def e3:Int:=33194067660
def e4:Int:=34157815475
def e5:Int:=3486354807
def e6:Int:=37791855648
def e7:Int:=3873577742
def e8:Int:=39710748289
def e9:Int:=4408130551
def ea:Int:=45125083718
def eb:Int:=45625674020
def ec:Int:=49245709176
def ed:Int:=51267515188
def ee:Int:=51267521188
def ef:Int:=52998472696
def eg:Int:=5619846423
def eh:Int:=5692197975
def ei:Int:=66838564678
def ej:Int:=6913318080
def ek:Int:=70391074794
def el:Int:=7262958300
def em:Int:=8256329806
def en:Int:=90074071361
def eN:=-11384395950
def eO:=-4382752864
def eP:=-49245709176
def eQ:Int:=103735291576
def eR:Int:=1281688029700
def eS:Int:=130051176416
def eT:Int:=167229998976
@[reducible] def c0:List FQ.C:=[p [df,eU] [1,1],p [eU,df] [1,1],p [fL,gq] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eG,eJ,gH] [4,1,1],p [eG,eJ,gP] [4,1,1],p [eG,eJ,gY] [4,1,1],p [df,h4,fp] [2,1,1],p [fq,fr,fu] [1,1,1],p [V,fy,fB] [2,1,1],p [df,fE,fF] [2,1,1],p [fI,fM,fU] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [g2,g4] [1,1],p [gb,gg] [1,1],p [fd,fe] [1,1],p [fe,fd] [1,1]]
@[reducible] def c3:List FQ.C:=[p [V,go,gp,gr,gs] [4,4,4,1,4],p [V,gu,ff,gv,gw,gx,gy] [3,4,3,1,2,3,8],p [eF,cc,gz,gA,gB,gC] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [V,cc,cZ,cx,dD,eH,eI,gD,eK] [1,51,43,2,2,1,4,-1,1],p [V,cc,cZ,cx,dD,eH,eI,gE,eK] [1,51,43,2,2,1,4,-1,1],p [V,cc,cZ,cx,dD,eH,eI,gF,eK] [1,51,43,2,2,1,4,1,1],p [V,fg,d,cx,fh,eL,eM,fi,gG] [14,6,1,2,2,2,5,-1,1],p [V,fg,d,cx,fh,eL,eM,fi,gI] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c5:List FQ.C:=[p [eF,cc,cZ,cx,dD,eL,eM,gJ,gK,gL] [4,8,2,2,2,4,2,-2,1,2],p [eF,cc,cZ,fj,fk,fl,gM,gN,gO,gQ] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c6:List FQ.C:=[p [V,cc,d,fj,fk,fl,gR,gS,gT,fm,bi] [105,48,2,60,120,-10,1,100,4,1,55]]
@[reducible] def c7:List FQ.C:=[p [V,cc,ff,gU,gV,gW,gX,gZ,h0,h1,h2,h3] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c8:List FQ.C:=[p [g,c,d,b,o,l,cm,x,b0,J,b9,e,b2,d0,fo] [1,bf,1491684120,bo,10,N,4128162703,4128162303,b8,2600,1936786271,bg,bh,5940750771,5479862899],p [g,c,f,d,z,B,o,l,x,b0,e,b9,b2,ci,dg] [2,y,35257846543,133022913120,33387099433,D,20,b3,ed,b7,t,dF,w,be,de],p [g,c,V,b,o,l,dh,ba,b0,b9,e,b2,ci,di,dj] [2,y,6000,D,20,b3,eg,20779644444,bU,e7,t,w,be,em,bN],p [g,c,d,b,B,o,l,x,b0,J,b9,e,b2,ci,dk] [8,cJ,14448405795,102032055809,502986567,80,cG,32522311857,23639149404,31516362723,-16525038322,cK,cM,3687102976,31516341923],p [g,c,f,d,z,B,o,l,i,x,e,b9,b2,r,dg] [2,y,29348059192,121203338418,39296886784,D,20,b3,b8,ed,t,dF,w,b7,de],p [g,c,V,b,o,l,A,dh,ba,b0,b9,e,b2,di,dj] [2,y,6000,D,20,b3,be,eg,18936092956,bU,e7,t,w,em,bN],p [g,c,V,b,o,l,i,x,b0,J,b9,e,b2,r,dk] [2,y,cI,D,20,b3,e9,dH,e0,bN,eO,t,w,e5,cy],p [g,c,d,b,l,cm,x,b0,J,b9,e,b1,bp,d0,fo] [1,bf,1491684120,bo,N,4128162703,4128162303,b8,2600,1936786271,bg,10,bh,5940750771,5479862899],p [g,c,f,d,z,B,l,x,b0,e,b9,b1,bp,ci,dg] [2,y,35257846543,133022913120,33387099433,D,b3,ed,b7,t,dF,20,w,be,de],p [g,c,V,b,l,dh,ba,b0,b9,e,b1,bp,ci,di,dj] [2,y,6000,D,b3,eg,20779644444,bU,e7,t,20,w,be,em,bN],p [g,c,d,b,B,l,x,b0,J,b9,e,b1,bp,ci,dk] [8,cJ,14448405795,102032055809,502986567,cG,32522311857,23639149404,31516362723,-16525038322,cK,80,cM,3687102976,31516341923],p [g,c,f,d,z,B,l,i,x,e,b9,b1,bp,r,dg] [2,y,29348059192,121203338418,39296886784,D,b3,b8,ed,t,dF,20,w,b7,de],p [g,c,V,b,l,A,dh,ba,b0,b9,e,b1,bp,di,dj] [2,y,6000,D,b3,be,eg,18936092956,bU,e7,t,20,w,em,bN],p [g,c,V,b,l,i,x,b0,J,b9,e,b1,bp,r,dk] [2,y,cI,D,b3,e9,dH,e0,bN,eO,t,20,w,e5,cy],p [g,c,q,d,M,z,b,i,eV,x,J,U,r,b1,bp] [6,co,bK,184738706546,154714185098,3694559490,ch,24224171193,b3,3694557090,62063810898,-9502867828,36376771593,60,bL],p [g,c,q,V,b,o,l,i,cP,cm,x,eo,cs,eW,fs] [2,y,t,5200,D,20,b3,be,5935417114,5884157588,21919455996,2372173018,bx,4384175983,w]]
@[reducible] def c9:List FQ.C:=[p [g,c,q,V,b,l,i,cP,cm,x,eo,cs,eW,b1,bp] [2,y,t,5200,D,b3,be,5935417114,5884157588,21919455996,2372173018,bx,4384175983,20,w],p [g,c,q,ct,b,B,o,l,i,x,cs,dl,dm,r,eX] [2,y,t,5200,cF,cH,20,b3,b8,8256324624,2752110220,w,13334453714,b7,13663126172],p [g,c,q,ct,b,B,o,l,x,cs,dl,dm,d0,bt,eX] [1,bf,bg,2600,11440825196,1376055101,10,N,4128162312,1376055110,bh,6667226857,bC,b8,6831563086],p [g,c,q,M,b,o,l,A,eo,cs,eY,dl,ft,bt,fv] [2,y,t,21919450796,D,20,b3,be,bN,bx,3415781543,w,-5832892862,bx,21919455996]]
@[reducible] def c10:List FQ.C:=[p [g,c,V,b,o,l,i,x,b0,J,b9,e,b2,r,bZ,bv] [2,y,cI,D,20,b3,e9,dH,e0,bN,18096634428,t,w,e5,22479387292,cy],p [g,c,V,b,o,l,i,cu,x,J,b9,e,b2,r,bZ,bv] [2,y,cI,D,20,b3,5013988687,1211716272,12451409118,9468046878,19308350700,t,w,4092212943,23691103564,cy],p [g,c,b,B,o,l,i,x,J,b9,e,b2,r,bZ,bv,bE] [98,37189026770,1212808729250,43245539856,980,20390414942,334746591655,673392005678,375493786526,1297213635708,42853079360,47451327560,289579580199,1626817859132,612068516766,5033510320],p [g,c,d,b,B,o,l,i,x,b9,e,b2,r,bZ,bv,bF] [134,50850301910,596554858806,1368918160344,348543799454,1340,8815398122,457714727365,1386527343772,2767237249468,58595026880,64882427480,395955752517,3020403756128,935668422344,16415241592],p [g,c,V,b,l,i,x,b0,J,b9,e,b1,bp,r,bZ,bv] [2,y,cI,D,b3,e9,dH,e0,bN,18096634428,t,20,w,e5,22479387292,cy],p [g,c,V,b,l,i,cu,x,J,b9,e,b1,bp,r,bZ,bv] [2,y,cI,D,b3,5013988687,1211716272,12451409118,9468046878,19308350700,t,20,w,4092212943,23691103564,cy],p [g,c,b,B,l,i,x,J,b9,e,b1,bp,r,bZ,bv,bE] [98,37189026770,1212808729250,43245539856,20390414942,334746591655,673392005678,375493786526,1297213635708,42853079360,980,47451327560,289579580199,1626817859132,612068516766,5033510320],p [g,c,d,b,B,l,i,x,b9,e,b1,bp,r,bZ,bv,bF] [134,50850301910,596554858806,1368918160344,348543799454,8815398122,457714727365,1386527343772,2767237249468,58595026880,1340,64882427480,395955752517,3020403756128,935668422344,16415241592],p [g,c,q,d,M,z,b,o,bb,i,eV,x,U,r,b4,ep] [12,cp,cg,121222169500,185300748400,7389118980,d4,120,dM,48448342386,d2,131516735976,-50037641105,72753543186,cq,dM],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,er,bG] [2,y,t,6538234945,42517772430,27525314464,cr,D,20,b8,d7,bn,b7,w,N,bB],p [g,c,q,f,d,z,b,o,bb,i,x,J,U,r,b4,es] [2,y,t,51157008154,eb,d1,D,20,bB,b8,ce,d7,bn,b7,w,N],p [g,c,q,d,M,z,b,o,bb,A,ba,b0,J,U,b4,et] [2,y,t,17009696180,24417412874,3107902390,D,20,bs,be,7447321410,10555223800,d6,bn,w,N],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,bv,dn] [2,y,t,11200087330,e3,ce,e2,D,20,b8,dT,bn,b7,w,cf,N],p [g,c,q,f,d,M,z,b,o,bb,i,J,U,r,b4,fw] [12,cp,cg,17474098540,161869586880,183799296324,44683938060,d4,120,12431606360,db,86832802716,-25221538836,d9,cq,N],p [g,c,q,f,d,M,z,b,o,bb,i,J,U,r,b4,fx] [24,9107516760,10494631680,59811409800,373465599200,367598592648,89367876120,307605127128,240,12431606360,81978757140,198528818152,-50443077672,70917448212,11620733280,N],p [g,c,q,d,M,z,b,o,A,ba,b0,J,U,b4,dp,bG] [2,y,t,23225499360,15093708104,13985557955,D,20,be,22986829360,18324977775,d6,bn,w,N,bs]]
@[reducible] def c11:List FQ.C:=[p [g,c,q,f,d,M,z,b,o,bb,i,J,U,r,b4,es] [2,y,t,20523792100,eb,ce,d1,D,20,bB,b8,d7,bn,b7,w,N],p [g,c,q,f,d,M,z,b,o,bb,i,J,U,r,b4,eu] [2,y,t,1876382560,26978264480,ce,cr,D,20,bB,b8,14472133786,bn,b7,w,N],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,dp,dn] [4,dN,dS,2198814325,47740725780,55050628928,21110449200,ee,40,bx,28944267572,-8407179612,cz,dY,N,N],p [g,c,q,d,M,z,b,o,i,x,J,U,r,b4,bv,ev] [2,y,t,e3,27847746229,e2,D,20,b8,2785469825,dT,bn,b7,w,cf,N],p [g,c,q,f,z,b,o,A,ba,x,b0,U,b4,bE,eZ,bG] [40,15179194600,17491052800,109828521335,618963751410,512675211880,400,18435514880,221569034900,191789754000,247415779350,-84071796120,19367888800,4483956691,1731846489,376035000170],p [g,c,q,f,d,z,b,o,bb,i,x,J,U,r,b4,eu] [2,y,t,32509598614,26978264480,cr,D,20,bB,b8,ce,14472133786,bn,b7,w,N],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,bE,dn] [22,8348557030,9620079040,71920584395,337163629950,327641671824,81920553110,281971366534,220,75147194045,184056684366,-46239487866,65007660861,10652338840,bD,cG],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bE,fz,bG] [40,15179194600,17491052800,179102380895,532371426960,512675211880,400,18435514880,117658245560,81961232665,195460384680,-84071796120,19367888800,1020263713,5195539467,237487281050],p [g,c,q,d,M,z,b,o,bb,i,J,U,r,b4,et,eu] [2,y,t,22287308080,29695024774,8385514290,D,20,4046092870,b8,12595751226,bn,b7,w,46909564,263880595],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,bE,f0] [22,8348557030,9620079040,71920584395,337163629950,327641671824,81920553110,281971366534,220,75147194045,184056684366,-46239487866,65007660861,10652338840,bD,cG],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bE,f1,bG] [160,60716778400,69964211200,508587944900,2285351891850,2050700847520,1600,73742059520,435996052460,570303439120,764523073830,-336287184480,77471555200,14472133786,1731846489,1227044562440],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bE,f2,bG] [1040,394659059600,454767372800,3046044668500,0xdb915d7c4f0,0xc1f876bce90,10400,479323386880,3059114384560,3741609284060,5081970001680,-2185866699120,503565108800,99264409076,5195539467,8148974304760],p [g,c,q,f,z,b,o,A,ba,x,b0,U,b4,bF,eZ,bG] [100,37947986500,43727632000,196102061245,1704347862710,eR,1000,46088787200,419403886520,569153518820,551280098010,-210179490300,48419722000,13451870073,dZ,962507283880],p [g,c,q,f,z,b,o,bb,i,x,b0,J,U,r,b4,et] [2,y,t,15912564784,11612750480,D,20,bs,4781187385,24417412874,2050375710,d6,bn,3859411641,w,N],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,bF,dn] [20,7589597300,8745526400,70044201835,331940676600,306332160540,74473230100,256337605940,200,br,175800353760,-42035898060,59097873510,9683944400,bD,2175531113],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bF,fA,bG] [60,22768791900,26236579200,126011788255,985031235840,769012817820,600,27653272320,176487368340,265583632085,293190577020,-126107694180,29051833200,7236066893,dZ,527401061280]]
@[reducible] def c12:List FQ.C:=[p [g,c,q,f,z,b,o,bb,i,x,J,ew,U,r,b4,es] [2,y,t,28344171144,d1,D,20,bB,b8,ce,4090903136,22812837010,bn,b7,w,N],p [g,c,q,f,d,M,z,b,o,i,J,U,r,b4,bF,f0] [20,7589597300,8745526400,70044201835,331940676600,306332160540,74473230100,256337605940,200,br,175800353760,-42035898060,59097873510,9683944400,bD,2175531113],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bF,f1,bG] [360,136612751400,157419475200,818699865840,5847558278730,4614076906920,3600,165919633920,0xecd424a254,1572625413740,1738267083350,-756646165080,174310999200,43416401358,dZ,3122653610140],p [g,c,q,M,z,b,o,A,ba,x,b0,U,b4,bF,f2,bG] [800,303583892000,349821056000,1694074762580,0xbf1f07df800,0x953547a5020,8000,368710297600,2353164911200,3527197508620,3909207693600,-1681435922400,387357776000,99264409076,dZ,7032014150400],p [g,c,q,f,d,M,z,b,o,dq,cu,b0,J,U,cj,b4] [1,bf,bg,4882406369,28533239262,13920258132,2062696310,bo,10,195568191,771678031,1682154661,13388301675,-2091200170,dK,bh],p [g,c,q,f,d,M,z,b,dq,cu,b0,J,U,cj,b1,bp] [1,bf,bg,4882406369,28533239262,13920258132,2062696310,bo,195568191,771678031,1682154661,13388301675,-2091200170,dK,10,bh],p [g,c,q,f,d,z,b,o,dq,x,b0,f3,ew,bH,cj,bk] [2,y,t,13143759745,6599983948,4897070651,D,20,391136382,27840516264,cO,1543356062,23689891226,-4182400340,230443936,w],p [g,c,q,f,d,M,z,b,o,cu,b0,J,bH,ca,cj,bk] [1,bf,bg,5403921545,31662330318,15484803660,107014400,bo,10,dO,508745515,14952847203,-2351957758,65189397,dK,bh],p [g,c,q,d,M,z,b,o,bb,i,x,bH,ca,r,ep,bk] [12,cp,cg,25498800528,95793182608,44683938060,d4,120,105480212256,db,125300932796,-50037641105,d2,d9,dM,cq],p [g,c,q,f,d,M,z,b,o,bb,i,J,bH,r,er,bk] [2,y,t,6538234945,eb,ce,d1,D,20,bB,b8,d7,bn,b7,N,w],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,J,bH,dp,bk] [2,y,t,23225500960,19755561289,D,20,bs,be,bx,4661851585,bx,d6,bn,N,w],p [g,c,q,d,M,z,b,o,i,x,J,bH,r,bv,ev,bk] [2,y,t,e3,27847746229,e2,D,20,b8,2785469825,dT,bn,b7,cf,N,w],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,bH,ca,bE,bk] [100,37947986500,43727632000,646903250910,877563565215,eR,1000,775562083970,46088787200,61575991500,654568341995,372366150500,-192861025410,3463692978,10343968483,48419722000],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,bH,ca,bF,bk] [240,91075167600,104946316800,1676695423980,2240624146795,3076051271280,2400,2109604245120,110613089280,147782379600,1560620052305,893678761200,-483554397950,4175275754,31031905449,116207332800],p [g,c,q,f,d,z,b,o,dq,x,b0,f3,ew,bO,cj,bk] [2,y,t,13143759745,6599983948,4897070651,D,20,391136382,27840516264,cO,1543356062,23689891226,4182400340,230443936,w],p [g,c,q,f,d,M,z,b,o,cu,b0,J,bO,ca,cj,bk] [1,bf,bg,5403921545,31662330318,15484803660,107014400,bo,10,dO,508745515,14952847203,2351957758,65189397,dK,bh]]
@[reducible] def c13:List FQ.C:=[p [g,c,q,d,M,z,b,o,bb,i,x,bO,ca,r,ep,bk] [12,cp,cg,25498800528,95793182608,44683938060,d4,120,105480212256,db,125300932796,50037641105,d2,d9,dM,cq],p [g,c,q,f,d,M,z,b,o,bb,i,J,bO,r,er,bk] [2,y,t,6538234945,eb,ce,d1,D,20,bB,b8,d7,4203589806,b7,N,w],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,J,bO,dp,bk] [2,y,t,23225500960,19755561289,D,20,bs,be,bx,4661851585,bx,d6,4203589806,N,w],p [g,c,q,d,M,z,b,o,i,x,J,bO,r,bv,ev,bk] [2,y,t,e3,27847746229,e2,D,20,b8,2785469825,dT,4203589806,b7,cf,N,w],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,bO,ca,bE,bk] [100,37947986500,43727632000,646903250910,877563565215,eR,1000,775562083970,46088787200,61575991500,654568341995,372366150500,192861025410,3463692978,10343968483,48419722000],p [g,c,q,d,M,b,o,bb,A,ba,x,b0,bO,ca,bF,bk] [240,91075167600,104946316800,1676695423980,2240624146795,3076051271280,2400,2109604245120,110613089280,147782379600,1560620052305,893678761200,483554397950,4175275754,31031905449,116207332800],p [g,c,q,ct,b,o,l,cm,x,cs,eY,dl,dm,cj,fC,fD] [2,y,t,691337008,D,20,391136382,22082966766,20075899308,9054247470,3415781543,w,12523319838,230443936,10724279936,1152219680],p [h,W,V,d,b,B,e,l,bi,i,bI,b1,j,U,cQ,bc] [2,t,16161093448,dQ,cF,cH,20,b3,cz,be,y,24280855712,38080544244,cd,d5,w],p [h,W,f,d,b,B,e,l,bi,i,j,U,cQ,dr,cb,bc] [2,t,16161093448,328672458,cF,cH,20,b3,cz,be,21919450796,cd,d5,24280855712,-758959730,w],p [h,W,f,d,b,B,e,l,bi,i,j,U,cQ,cR,cS,bc] [6,bK,48483280344,986017374,de,bN,60,dV,d9,2765327232,65758352388,841100655,ec,-72083607406,y,bL],p [h,W,V,d,b,B,e,l,bi,i,j,U,cQ,ey,ez,bc] [2,t,16161093448,dQ,cF,cH,20,b3,cz,be,38080544244,cd,d5,23521895982,y,w],p [h,f,V,b,B,e,l,bi,i,bI,b1,j,ds,bH,b2,bc] [2,dQ,16086563934,cF,cH,20,b3,cz,be,y,7865619320,21590778338,d5,cd,t,w],p [h,c,f,V,z,b,B,e,l,A,eA,j,bJ,b5,fG,f4] [2,y,dQ,8694267069,9583673297,23442384162,2191376432,20,b3,be,b8,21590778338,560733770,9308576802,t,w],p [h,c,W,f,V,b,B,e,l,j,b5,cT,ck,f5,bt,ci] [2,y,t,32905002298,16086563934,cF,cH,20,b3,21590778338,9308576802,cd,w,d5,cz,be],p [h,c,W,d,b,B,e,l,A,j,b5,cU,bP,f6,bt,fH] [2,y,t,81642425586,6593485472,19040275122,20,b3,be,38080544244,9308576802,-3791674345,w,32703401312,bx,48864494760]]
@[reducible] def c14:List FQ.C:=[p [h,W,f,V,b,e,l,bu,bi,i,b6,cm,bI,b1,j,cQ,f7] [4,dS,10962650214,21359536340,ee,40,1243160627,9,7126488057,1843551488,9,16512661320,dN,37553270544,65198438283,27326252344,dY],p [h,W,f,d,bd,b,B,e,l,A,b6,bI,b1,j,fJ,cV,f7] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,dJ,eT,bV,14302441263,d3,bT],p [h,W,f,d,bd,b,B,e,l,A,b6,bI,b1,j,U,cV,bc] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,dJ,eT,bV,bz,d3,bT],p [h,W,f,d,bd,b,B,e,l,A,b6,j,U,cV,dr,cb,bc] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,bz,d3,eT,eN,bT],p [h,W,f,d,bd,b,B,e,l,A,b6,j,U,cV,cR,cS,bc] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,bz,d3,-163435200326,da,bT],p [h,W,f,d,bd,b,B,e,l,A,b6,j,U,cV,ey,ez,bc] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,bz,d3,155845603026,dJ,bT],p [h,W,f,V,b,e,bu,bi,i,b6,bI,b1,j,ds,eB,bO,bc] [1,bg,3362242867,6354327485,bo,10,N,4977416874,bC,N,bf,1313593923,15988819414,5588402459,7857647211,1169424426,bh],p [h,W,f,V,b,e,bu,bi,i,b6,bI,b1,j,ds,eB,fK,bc] [1,bg,3362242867,6354327485,bo,10,N,4977416874,bC,N,bf,1313593923,15988819414,5588402459,7857647211,1169424426,bh],p [h,W,f,V,b,e,bu,bi,i,b6,bI,b1,j,ds,eB,cW,bc] [1,bg,3362242867,6354327485,bo,10,N,4977416874,bC,N,bf,1313593923,15988819414,5588402459,7857647211,1169424426,bh],p [h,c,f,d,b,B,e,l,bi,i,b1,j,bJ,b2,dt,fN,ck] [1,bf,7800179839,444703114,11721192081,1095688216,10,N,b7,bC,11760947991,11240092283,cd,bg,cN,cN,bh],p [h,c,f,d,b,B,e,l,bi,i,b1,j,bJ,du,dt,fO,bP] [1,bf,7800179839,444703114,11721192081,1095688216,10,N,b7,bC,11760947991,11240092283,cd,bg,cN,cN,bh],p [h,c,f,d,b,B,e,l,bi,i,j,bJ,b5,du,dt,fP,bP] [1,bf,7800179839,444703114,11721192081,1095688216,10,N,b7,bC,11240092283,cd,4654288401,bg,cN,cN,bh],p [h,f,b,e,l,A,cm,eA,bI,j,fQ,bJ,f8,fR,dr,fS,dt] [1,9858615571,bo,10,N,bC,2347257639,2242152728,bf,9181656551,155881207,593635888,2371704735,bg,1347874504,bh,1405670760],p [h,c,d,bd,B,e,l,A,b6,b1,j,eC,fT,I,bH,b2,bc] [6,co,298151315780,25501747570,50527339894,60,dV,2765327232,bx,76777959002,127428603676,13186970944,114022095992,-52351844704,28570090771,bK,bL],p [h,c,W,d,bd,b,e,l,A,b6,b1,j,eC,I,cT,ck,fV] [12,cp,cg,241268927380,59648439276,17289888272,120,3729481908,5530654464,e1,254610597792,136512639292,68256337646,-155231029302,27554039527,cq,160226963818],p [h,c,W,f,V,b,e,l,A,j,I,b5,cT,ck,f5,bt,fW] [1,bf,bg,17828556250,16299612573,bo,10,N,bC,bU,dc,12910619007,-547844108,bh,15087893701,b8,dc]]
@[reducible] def c15:List FQ.C:=[p [h,c,W,f,d,b,B,e,l,A,b1,j,I,cT,ck,bt,fX] [10,da,4372763200,eS,18058598682,97993015568,30175787402,100,bB,4608878720,51948534342,60351544804,eP,9609452621,4841972200,br,ec],p [h,c,W,f,d,b,B,e,l,bi,b1,j,I,cT,ck,d0,eD] [10,da,4372763200,eS,18058598682,97993015568,30175787402,100,bB,br,51948534342,60351544804,eP,9609452621,4841972200,4608878720,ec],p [h,c,f,d,bd,b,B,e,l,A,b6,b1,j,I,fY,b2,bA] [30,dJ,bW,bQ,bX,bM,bY,300,bs,bS,br,155845603026,bV,dE,bz,bR,bT],p [h,c,W,ct,d,bd,B,e,l,A,b6,b1,j,I,cU,bP,fZ] [6,co,bK,39560912832,377273141444,192271727338,ch,60,dV,2765327232,bx,383943976650,153802545564,-205934853528,35163576243,bL,bM],p [h,c,W,f,V,b,e,l,A,ba,b6,I,b5,cU,bP,f6,g0] [1,bf,bg,19040272122,3000,bo,10,N,bC,42067265624,bU,dc,12910619007,-547844108,bh,15087893701,20427774876],p [h,c,W,f,V,b,e,l,A,b1,j,I,cU,bP,bt,g1,g3] [8,cJ,cK,21925300392,130396900584,dG,80,cG,3687102976,17418197552,130396876584,-27326252380,10705140837,cM,54652504760,e1,60351574804],p [h,c,W,f,d,b,B,e,l,bi,b1,j,I,cU,bP,d0,eD] [10,da,4372763200,eS,18058598682,97993015568,30175787402,100,bB,br,51948534342,60351544804,eP,9609452621,4841972200,4608878720,ec],p [h,c,ct,d,b,e,bu,b6,j,I,bq,b5,bl,b2,bw,bm,f9] [3,dI,24712513337,176022455802,cL,30,dd,cO,ea,-3364309322,43529214347,7234246559,-6273600510,cB,d8,cC,39023280078],p [h,c,f,V,b,e,j,I,b5,bl,b2,bw,bm,bt,eE,fm,dv] [8,cJ,49251552772,392728923432,dG,80,130396876584,e1,91886811968,24368267027,cK,5465250476,cM,36347797856,18173898928,2978929204,333614098604],p [h,c,d,b,e,j,I,cv,b5,bl,b2,bw,bm,cl,bt,eE,fa] [4,dN,267487989720,ee,40,332686428012,6215803180,78471630108,344935280396,-91490896379,dS,d2,dY,93366276128,21152828132,3129091056,307471654348],p [h,c,f,V,b,e,j,I,b5,bl,b2,bw,bm,cl,bt,eE,dv] [1,bf,8018274849,31217540205,bo,10,bU,dO,7762189991,1649660314,bg,N,bh,3723661505,5288207033,782272764,21221624048],p [h,c,d,b,e,bu,j,I,cv,b5,bl,b2,bw,bm,cl,bt,fa] [8,cJ,365222789652,dG,80,1564545528,495619666236,6173424248,98272802916,442672367368,-114337357717,cK,be,cM,140578459180,45434747320,390431025428],p [h,c,f,V,b,e,j,I,b5,bl,b2,bw,bm,cl,bt,dv,g5] [1,bf,8018274849,31217540205,bo,10,bU,dO,7762189991,1649660314,bg,N,bh,3723661505,5288207033,21221624048,782272764],p [h,c,f,V,b,e,bu,j,I,b5,bl,b2,bm,cl,bt,dv,g6] [1,bf,9261435485,6665117644,bo,10,N,bU,N,5275868719,717289837,bg,bh,6209982777,b7,7546857052,bC],p [h,c,b,e,bi,cP,j,bj,I,b5,bl,b2,bw,bm,eD,fb,g7] [4,dN,ee,40,18801262037,2351566095,62846872197,40839531575,91102299372,37463626048,-14622982792,dS,d2,dY,37632098533,60369551046,3129091056],p [h,c,M,b,e,bu,bi,cP,bj,I,b5,bl,b2,bw,bm,fb,g8] [3,dI,39445740303,cL,30,dd,7584941829,9453088416,12616623644,40164905025,43826180677,-6273600510,cB,d8,cC,72052474103,87917095202]]
@[reducible] def c16:List FQ.C:=[p [h,c,f,b,e,bu,bi,cP,j,I,cv,b5,bl,b2,bw,bm,g9] [5,1897399325,97607756357,64084401485,50,977840955,12641569715,15755147360,65742900505,3858390155,12616623644,81454716891,-10456000850,2186381600,576109840,2420986100,39057658809],p [h,c,d,bd,b,e,i,b1,j,bj,bq,bl,b2,r,bm,f9,ga] [8,cJ,87576234369,52846522833,dG,80,e1,33227723236,85871821257,17615507611,33025322424,eO,cK,23639149404,cM,84065863330,cG],p [h,c,d,b,e,i,j,I,b5,bl,b2,r,cX,dw,bm,cl,gc] [62,23527751630,76041225588,794646578414,620,211778455945,0xfcff6be2ea,774769079818,1838104040498,-292684716866,27111131840,183203407881,516050697648,25871838217,30020227640,422170845198,32474686576],p [h,c,f,V,b,e,i,j,I,b5,bl,b2,r,cX,bm,cl,gd] [2,y,19144451288,32599225146,D,20,b8,32599219146,dc,17564907408,-1095688216,t,b7,dc,w,17791291493,b3],p [h,c,ct,bd,b,e,i,bj,I,b5,bl,b2,r,dx,dy,bm,dm] [12,cp,66092353115,3694559490,d4,120,db,61254803302,161422440876,133677129356,-25221538836,cg,d9,93746927907,dV,cq,326637061863],p [h,c,f,d,b,e,i,j,bj,I,b5,bl,b2,r,dz,dA,bm] [2,y,dX,e6,D,20,b8,ek,dW,ef,38854996706,-7311491396,t,b7,cr,b3,w],p [h,c,W,f,d,b,e,bu,b6,j,bj,I,bq,b5,cW,bw,bc] [3,dI,cB,27318526767,19929335490,cL,30,dd,cO,ea,13007760026,35658970756,4505934269,33249766611,6273600510,d8,cC],p [h,c,W,f,d,b,e,i,j,I,bq,b5,cW,r,cX,dw,bc] [6,co,bK,32474696936,eQ,ch,60,cE,71634223430,19456417136,32474681396,ei,cA,cD,10132712366,bD,bL],p [h,c,W,b,e,i,j,bj,I,bq,cv,b5,cW,r,dx,dy,bc] [6,co,bK,ch,60,cE,64245073370,3155600384,143096382,16506820251,12812260761,ei,cA,cD,13827287396,bD,bL],p [h,c,W,f,d,b,e,i,j,bj,I,b5,cW,r,dz,dA,bc] [2,y,t,dX,e6,D,20,b8,ek,dW,ef,38854996706,7311491396,b7,cr,b3,w],p [h,c,W,f,d,b,e,bu,b6,j,bj,I,bq,b5,dB,bw,bc] [3,dI,cB,27318526767,19929335490,cL,30,dd,cO,ea,13007760026,35658970756,4505934269,33249766611,6273600510,d8,cC],p [h,c,W,f,d,b,e,i,j,I,bq,b5,dB,r,cX,dw,bc] [6,co,bK,32474696936,eQ,ch,60,cE,71634223430,19456417136,32474681396,ei,cA,cD,10132712366,bD,bL],p [h,c,W,b,e,i,j,bj,I,bq,cv,b5,dB,r,dx,dy,bc] [6,co,bK,ch,60,cE,64245073370,3155600384,143096382,16506820251,12812260761,ei,cA,cD,13827287396,bD,bL],p [h,c,W,f,d,b,e,i,j,bj,I,b5,dB,r,dz,dA,bc] [2,y,t,dX,e6,D,20,b8,ek,dW,ef,38854996706,7311491396,b7,cr,b3,w],p [h,W,f,d,bd,b,B,e,l,A,b6,j,I,cw,cb,bA,gf] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,dE,-167229998976,eN,bT,bz],p [h,f,d,bd,b,B,e,l,A,b6,j,I,cw,cb,bA,gh,b2] [30,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,dE,-167229998976,eN,bT,bz,bR]]
@[reducible] def c17:List FQ.C:=[p [h,W,f,d,b,e,bu,b6,j,bj,I,bq,cw,cb,bA,dC,bw] [3,cB,27318526767,19929335490,cL,30,dd,cO,ea,13007760026,35658970756,4505934269,32111327016,-1138439595,cC,6273600510,d8],p [h,W,f,d,b,e,i,j,I,bq,cw,cb,bA,dC,r,cX,dw] [6,bK,32474696936,eQ,ch,60,cE,71634223430,19456417136,32474681396,64561685488,-2276879190,bL,cA,cD,10132712366,bD],p [h,W,b,e,i,j,bj,I,bq,cv,cw,cb,bA,dC,r,dx,dy] [6,bK,ch,60,cE,64245073370,3155600384,143096382,16506820251,12812260761,64561685488,-2276879190,bL,cA,cD,13827287396,bD],p [h,W,f,d,b,e,i,j,bj,I,cw,cb,bA,dC,r,dz,dA] [2,t,dX,e6,D,20,b8,ek,dW,ef,38096036976,-758959730,w,7311491396,b7,cr,b3],p [h,W,f,d,bd,b,B,e,l,A,b6,j,I,cR,cS,bA,gi] [30,bR,bW,bQ,bX,bM,bY,300,bs,bS,br,bV,dE,-163435200326,da,bT,bz],p [h,f,bd,b,B,e,l,A,b6,j,bj,I,bq,cR,cS,bA,b2] [21,286560704143,27484489296,246145033701,23009452536,210,6526593339,9678645312,47820941665,138987386788,25702376369,1801698146,15861415609,-6778770873,2656359055,10168141620,9182802720],p [h,W,f,d,b,e,bu,i,b6,j,bj,I,bq,cR,cS,bA,gj] [3,cB,7846014175,41706287442,cL,30,bD,1382663616,b7,57453834294,7246661626,16762568004,6810373629,17742394977,bf,cC,3508273278],p [h,W,f,bd,b,e,l,A,b6,j,bj,eC,I,bq,ey,ez,bA] [21,9182802720,309570156679,4475036760,223135581165,210,6526593339,9678645312,47820941665,138987386788,25702376369,23009452536,1801698146,15861415609,1466052763,7969077165,10168141620]]
@[reducible] def c18:List FQ.C:=[p [h,c,f,d,bd,b,B,e,l,A,b6,b1,j,bJ,b2,cY,gk,ck] [15,eh,dR,en,e8,dU,dP,150,cf,ej,e4,77922801513,dL,bz,6559144800,cn,cn,el],p [h,c,f,d,bd,b,B,e,l,A,b6,b1,j,bJ,du,cY,gl,bP] [15,eh,dR,en,e8,dU,dP,150,cf,ej,e4,77922801513,dL,bz,6559144800,cn,cn,el],p [h,c,f,d,bd,b,B,e,l,A,b6,b1,j,bJ,du,cY,gm,bP] [15,eh,dR,en,e8,dU,dP,150,cf,ej,e4,77922801513,dL,bz,6559144800,cn,cn,el],p [h,c,f,z,bd,b,B,e,l,A,eA,j,bJ,f8,fc,b5,cY,f4] [12,cp,130114934490,20924606895,20989263360,140654304972,13148258592,120,3729481908,5530654464,db,98368330974,10360823740,1595327287,cg,13872934092,cg,cq],p [h,f,d,bd,b,B,e,l,A,b6,bI,j,bJ,b2,fc,dr,gn,cY] [15,dR,en,e8,dU,dP,150,cf,ej,e4,eh,dL,bz,2617920459,3941224341,83614999488,el,cn]]
end _F657_4
private theorem _k75:FQ.allOk 1 _F657_4.c0=true:=by decide +kernel
private theorem _k76:FQ.allOk 2 _F657_4.c1=true:=by decide +kernel
private theorem _k77:FQ.allOk 3 _F657_4.c2=true:=by decide +kernel
private theorem _k78:FQ.allOk 6 _F657_4.c3=true:=by decide +kernel
private theorem _k79:FQ.allOk 8 _F657_4.c4=true:=by decide +kernel
private theorem _k80:FQ.allOk 9 _F657_4.c5=true:=by decide +kernel
private theorem _k81:FQ.allOk 10 _F657_4.c6=true:=by decide +kernel
private theorem _k82:FQ.allOk 11 _F657_4.c7=true:=by decide +kernel
private theorem _k83:FQ.allOk 14 _F657_4.c8=true:=by decide +kernel
private theorem _k84:FQ.allOk 14 _F657_4.c9=true:=by decide +kernel
private theorem _k85:FQ.allOk 15 _F657_4.c10=true:=by decide +kernel
private theorem _k86:FQ.allOk 15 _F657_4.c11=true:=by decide +kernel
private theorem _k87:FQ.allOk 15 _F657_4.c12=true:=by decide +kernel
private theorem _k88:FQ.allOk 15 _F657_4.c13=true:=by decide +kernel
private theorem _k89:FQ.allOk 16 _F657_4.c14=true:=by decide +kernel
private theorem _k90:FQ.allOk 16 _F657_4.c15=true:=by decide +kernel
private theorem _k91:FQ.allOk 16 _F657_4.c16=true:=by decide +kernel
private theorem _k92:FQ.allOk 16 _F657_4.c17=true:=by decide +kernel
private theorem _k93:FQ.allOk 17 _F657_4.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x194hh0u0r2
section ProofsLocalPay71PriceProofG12863x189hh0u0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_5
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hl:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hm:=m 4 (a (s v3 v4) v7)
def hn:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def ho:=a (a (a (a (a (a (a (m 3011892738 (s v0 v1)) (m 2600947939 v1)) (m (-3258174469) v2)) (m 579315896 v3)) (m 2055243867 (s v4 v5))) (m (-2634559363) v6)) (m (-463904892) (s v7 v5))) (m 30000000000 v8)
def hp:=s (m 8 v3) (m 4 v7)
def hq:=a (a hl (k 21)) (m 15 v15)
def hr:=m 2 (k 128)
def hs:=a (a hl (k 31)) (m 15 v15)
def ht:=m 4 (a (s v4 v7) v5)
def hu:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hv:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hw:=m 3 (k 128)
def hx:=s (s (s (a (m 5 (a (a hp v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def hy:=m (-2) (k 128)
def hz:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def hA:=m 4 (a (s v0 v1) v2)
def hB:=s v10 (m 2 v5)
def hC:=m 4 v11
def hD:=s v1 (m 2 v0)
def hE:=s (s hp (k 34)) (m 31 v0)
def hF:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hG:=m (-6) (k 128)
def hH:=m (-3) (k 128)
def hI:=m 2 v11
def hJ:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hK:=s hC (m 2 (a v4 v0))
def hL:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def hM:=s v4 v6
def hN:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hO:=m 2 (a (k 42) z1)
def dz:=L v0 z0
def f2:=L (k 2) v0
def g2:=L hr v0
def gI:=E v0 (k 128)
def eP:=L (k 128) v0
def eT:=L (m 4 v0) v1
def gY:=L v1 (k 128)
def h6:=L v1 hr
def hf:=L v1 hw
def hj:=L (k 2) v1
def fK:=L hD (m 4 z0)
def fL:=L v0 (a z1 (s v0 v1))
def fP:=L (a z1 z1) v0
def fQ:=L (s v0 v1) (m 2 z0)
def d:=L z0 v0
def fS:=L v1 (k 174)
def fT:=L (m 4 (a (k 43) z1)) hD
def fU:=L (a (k 174) z1) v1
def fW:=L hD (m 4 (k 43))
def fZ:=L (m 4 (a (k 42) z1)) hD
def g3:=L v1 z0
def g9:=L z1 v0
def gh:=L v1 (k 180)
def gj:=L (m 4 (a (k 44) z1)) hD
def go:=L (a (s v0 (m 2 v1)) z1) v2
def gu:=L v2 (s v0 (m 2 v1))
def gA:=L hr hA
def gF:=L hA (k 128)
def fx:=E hA hr
def fy:=L hw hA
def gJ:=L (k 128) v1
def fz:=L (a v2 v0) v3
def gK:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def gL:=L hO (s v4 v3)
def gM:=L (k 3) v5
def gN:=L v4 (k 86)
def eO:=L v0 z1
def b9:=L z0 v1
def gO:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gP:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gQ:=E v4 z1
def gR:=E v5 z1
def dh:=L (a v2 v1) z1
def cS:=L z0 v3
def dP:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eQ:=L (s (m 2 v5) (m 2 v2)) v6
def eR:=L v5 (a v7 v2)
def gS:=E ht (k 128)
def eS:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gT:=E ht hr
def gU:=L hw ht
def fA:=L (a v1 v0) z1
def g:=L z0 v2
def fB:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eU:=L (k 128) v6
def eV:=L (a v7 z1) v5
def fC:=E v5 (s (a (m 2 v6) v2) v7)
def gV:=E ht (m 0 (k 128))
def gW:=E ht (m 1 (k 128))
def gX:=E v5 (s (a (m 2 v6) v8) v7)
def gZ:=E ht hw
def h0:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def fD:=E v3 (s (a (m 2 v4) v5) v6)
def fE:=E v4 (k 128)
def fF:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def h1:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def h2:=L (s (s (s (s (a hL (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def h3:=L (s v6 v0) (m 2 (k 42))
def h4:=L v8 (k 373)
def h5:=L (s (a (a (s hL (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def h7:=L hO (s v6 v0)
def h8:=L (s v8 (m 2 v2)) (m 4 (k 42))
def fG:=L v9 (k 146)
def bI:=L v5 z1
def h9:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def ha:=E v7 (s (a (m 2 v5) v6) v4)
def hb:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hc:=E v5 (k 128)
def hd:=E (m 4 (a (s v8 v4) v7)) (m 6 (k 128))
def he:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hg:=L (s v9 (m 2 v1)) (m 4 (k 42))
def hh:=L v10 (k 146)
def hi:=L v8 (k 106)
def j:=T (a (a (a (a (a (a ho (m 65281437 v9)) (m 96809596 v10)) (m 10 v11)) (m 109956181 v12)) (m 2443975 v13)) (m 108644299 v14)) z0
def c:=L z0 v8
def fH:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def o:=L z0 v11
def w:=L z0 v9
def z:=L z0 v10
def bo:=L z0 v5
def fI:=L (a v6 v5) (a v4 v0)
def b0:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fJ:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def b7:=L z0 v13
def hk:=L z0 v14
def b2:=L (k 128) v11
def bT:=L (m 0 (k 128)) v14
def l:=L (n (k 128)) v12
def b4:=L (a v0 v2) z1
def y:=L z0 v4
def h:=L (m 2 v5) v10
def f3:=L (s (m 5 hE) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def b6:=L (a (a v6 v0) v2) z1
def t:=E hm (k 128)
def B:=L (m (-4) (k 128)) v13
def r:=L v10 z0
def bd:=L (a v2 v5) z1
def dA:=L v5 (a v3 v0)
def el:=L (m 2 v2) (a v3 v0)
def em:=L z0 (a (a v3 v7) v0)
def f4:=L hm (n (k 128))
def en:=L (m 3 hm) v13
def fM:=L hy v14
def fN:=L hm hy
def fO:=L (a hG (m 1 hm)) v14
def b8:=L v15 (a (a (m 2 v4) v0) z1)
def A:=L hH v14
def eo:=L v3 (s v15 (m 2 v7))
def i:=L z0 v6
def db:=L (a v4 (m 2 v7)) (m 2 v15)
def ep:=L (s hn (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bq:=L v15 z1
def er:=L z0 (a hq hJ)
def f5:=L z0 (a hq (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cL:=L z0 (a hq hz)
def f6:=L z0 (a (m 6 hq) hu)
def f7:=L z0 (a (m 12 hq) hv)
def f8:=L v7 (a v4 v0)
def bZ:=L (s hn (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def es:=L z0 (a hs hJ)
def cM:=L v6 z0
def et:=L z0 (a hs hF)
def eu:=L z0 (a hs hz)
def ev:=L z0 (a (m 6 hs) hu)
def ew:=L z0 (a (m 12 hs) hv)
def bG:=L v6 z1
def fR:=L v15 (m 2 v4)
def ey:=L (s hn (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ca:=L (s hn (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def f9:=L z0 (a hq hF)
def cN:=L v6 v4
def cb:=L (s hn (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cO:=L z0 v15
def dB:=L (a (a hE v15) v6) v9
def cP:=L (s (a (a (s (m 5 (a (a hp v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bR:=E hm hr
def ci:=L (m (-8) (k 128)) v13
def ba:=L hG v14
def fa:=L (a v2 (m 3 v5)) v15
def cj:=L (s (a (s (m 5 (a (a hp v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def cc:=L hw hm
def ck:=L (m (-12) (k 128)) v13
def f:=T (a (a (a (a (a (a (a (a ho (m 4365491133 v6)) (m 65281437 v9)) (m 96809596 v10)) (m (-1113686091) v11)) (m 10 v12)) (m 109956181 v13)) (m 2443975 v14)) (m 108644299 v15)) z0
def I:=L (n (k 128)) v13
def D:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def br:=L (s v11 (k 128)) v8
def x:=L (a v0 v2) v6
def bA:=L (m (-12) (k 128)) v14
def dc:=L (s hI v0) v4
def bb:=L hG v15
def cl:=L hr v11
def ez:=E v8 v11
def eA:=E v11 hw
def eB:=L hI (m 3 v8)
def eC:=L (m 4 (k 128)) v11
def eD:=L (m 4 (k 128)) v8
def dC:=L v11 v4
def dD:=L (a (k 128) v6) v4
def fb:=L (s (m 3 hm) (m 15 (k 128))) v14
def dE:=L (m 2 v5) (a v4 v0)
def bs:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eE:=L (m 2 v2) v4
def W:=E v11 (k 128)
def fV:=L (m 4 (k 128)) v13
def dF:=L (m 9 (k 128)) v14
def fc:=L (m 6 (k 128)) v15
def dd:=E hm hw
def cz:=L (m (-4) (k 128)) v15
def fd:=L (m 2 (a (k 57) z1)) hM
def bt:=L v5 z0
def fX:=L (m 4 (a z0 z1)) hB
def cQ:=E hm (m 5 (k 128))
def bS:=L (m 0 (k 128)) v15
def fe:=L (a (k 89) z1) v4
def fY:=L v3 (k 83)
def bN:=L (a (a hE v16) v6) v9
def b5:=L (a v2 (m 3 v5)) v16
def ff:=L (a (m (-12) (k 128)) (m 3 hm)) v14
def fg:=L (a hG (m 1 hm)) v15
def bc:=L z0 v16
def g0:=L hm z0
def de:=L (a hI v16) (a v7 v4)
def eF:=L v7 v4
def g1:=L (m 5 (k 128)) hm
def bg:=L (m (-4) (k 128)) v14
def df:=L (m 7 (k 128)) hm
def fh:=L (m (-5) (k 128)) v14
def dG:=L hK v16
def g4:=L v16 (k 128)
def dH:=L hr v13
def fi:=L hr v14
def g5:=L v16 hr
def fj:=L v16 (s hC (k 128))
def g6:=L (a v4 z1) v7
def J:=E v7 (s (a hI v16) v4)
def g7:=L (m (-9) (k 128)) v14
def g8:=L hM (m 2 (k 57))
def ga:=L v16 z1
def gb:=L (k 2) v16
def fk:=L (k 2) v10
def eG:=L (k 3) v16
def gc:=E hm (m 4 (k 128))
def dI:=L hy v15
def gd:=L v4 (k 89)
def cA:=L v2 z0
def gf:=L v16 z0
def gg:=L (a z0 z1) v16
def gi:=L (a (k 83) z1) v3
def fl:=E v2 z1
def fm:=E v16 z1
def bB:=G (m 2 (s (m 3 v4) hI)) (a (m 3 (s v16 v0)) v6)
def bH:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bj:=E hm (m 6 (k 128))
def bO:=L (s (a (a (s (m 5 (a (a hp v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bk:=L hH v15
def fo:=L hM (m 2 (k 42))
def cR:=L (m 5 v7) (a (a (s (a hC (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eH:=L hB (m 4 (k 42))
def dJ:=L (a (k 106) z1) v3
def cm:=L hO hM
def fp:=L v3 (k 106)
def gk:=L hB (m 4 (k 43))
def gl:=L (m 4 (a (k 43) z1)) hB
def eI:=L z1 v5
def fq:=L hM (m 2 (k 43))
def gm:=L hB (m 4 (k 44))
def gn:=L (a (k 86) z1) v4
def gp:=L (m 2 (a (k 43) z1)) hM
def gq:=L (a (k 373) z1) v9
def dK:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def dL:=L (s hx (m 20 hN)) (m 2 v9)
def gr:=L v9 (k 399)
def gs:=L (a (k 399) z1) v9
def eJ:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def eK:=L (s hx (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def eL:=L hN z0
def eM:=L (s (s (a (m 5 (a (a hp v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dM:=L (m (-8) (k 128)) v14
def dN:=L (m 8 (k 128)) hm
def gv:=E v11 hr
def eN:=E v3 (s v4 v7)
def cn:=L (m 4 (s (s (a v16 hI) v7) v4)) v17
def gw:=L v17 (k 128)
def gx:=L v17 hr
def gy:=L v17 hw
def dg:=L (s v17 (k 128)) v13
def gz:=L (s v16 (k 128)) v13
def fr:=L (a hy (m 2 v16)) v15
def dO:=L (a hH (m 3 v17)) v14
def fs:=L hK v17
def gB:=L hC v13
def gC:=L hC v16
def ft:=L (a hy (m 2 v17)) v15
def fu:=L (a hH (m 3 v18)) v14
def gD:=L (m 4 (s (s (a v16 hI) v7) v4)) v18
def gE:=L (s v18 (k 128)) v13
def fv:=L hK v18
def fw:=L (a hy (m 2 v18)) v15
def gG:=L v18 (s hC (k 128))
def gH:=L hC v18
def M:Int:=217288598
def N:Int:=219912362
def U:Int:=4887950
def V:Int:=60000000000
def b1:Int:=65281437
def b3:Int:=821889598
def be:Int:=1591338975
def bf:Int:=195844311
def bh:Int:=5817237713
def bi:Int:=652814370
def bl:Int:=325932897
def bm:Int:=329868543
def bn:Int:=7331925
def bp:=-942472318
def bu:Int:=14663850
def bv:Int:=180000000000
def bw:Int:=391688622
def bx:Int:=651865794
def bz:Int:=659737086
def bC:Int:=1086442990
def bD:Int:=1099561810
def bE:Int:=1397719783
def bF:Int:=24439750
def bJ:Int:=1043220788
def bK:Int:=193619192
def bL:Int:=3182677950
def bM:Int:=90000000000
def bP:Int:=2229490811
def bQ:Int:=300000000000
def bU:Int:=290428788
def bV:Int:=30000000000
def bW:Int:=3246113112
def bX:Int:=7355561102
def bY:Int:=968095960
def cd:Int:=1584809162
def ce:Int:=17309317700
def cf:Int:=2172885980
def cg:Int:=48879500
def ch:Int:=600000000000
def co:Int:=108644299
def cp:Int:=109956181
def cq:Int:=11634475426
def cr:Int:=2199123620
def cs:Int:=2443975
def ct:Int:=410944799
def cu:Int:=4193159349
def cv:Int:=5192795310
def cw:Int:=580857576
def cx:Int:=8218895980
def cy:Int:=96809596
def cB:Int:=10385590620
def cC:Int:=130562874
def cD:Int:=1305628740
def cE:Int:=1737947688
def cF:Int:=408844945
def cG:Int:=4774016925
def cH:Int:=571420470
def cI:Int:=727721106
def cJ:Int:=8052244074
def cK:Int:=879649448
def cT:=-11634475426
def cU:Int:=12132089942
def cV:Int:=1232834397
def cW:Int:=1303731588
def cX:Int:=1349314985
def cY:Int:=15913389750
def cZ:Int:=189613609
def d0:Int:=19551800
def d1:Int:=21760479
def d2:Int:=240000000000
def d3:Int:=2465668794
def d4:Int:=3287558392
def d5:Int:=348493888
def d6:Int:=434577196
def d7:Int:=522251496
def d8:Int:=5304463250
def d9:Int:=6330012176
def da:Int:=869154392
def di:=-9424723180
def dj:Int:=120000000000
def dk:Int:=1319474172
def dl:Int:=1643779196
def dm:Int:=1958443110
def dn:Int:=2144962968
def dp:Int:=29327700
def dq:Int:=360000000000
def dr:Int:=4044884686
def ds:Int:=439824724
def dt:Int:=4931337588
def du:Int:=72607197
def dv:Int:=780812836
def dw:Int:=87123472
def dx:Int:=9775900
def dy:Int:=979221555
def dQ:Int:=10608926500
def dR:Int:=116499349
def dS:Int:=12328343970
def dT:Int:=12660024352
def dU:Int:=13977197830
def dV:Int:=1936191920
def dW:Int:=242573702
def dX:Int:=279180422
def dY:Int:=3158229596
def dZ:Int:=324182066
def e0:Int:=3259328970
def e1:Int:=3298685430
def e2:Int:=34618635400
def e3:Int:=3784314404
def e4:Int:=4289925936
def e5:Int:=4697699056
def e6:Int:=5091959838
def e7:Int:=536634701
def e8:Int:=5769487076
def e9:Int:=579315896
def ea:Int:=5976626368
def eb:Int:=6003327796
def ec:Int:=746222857
def ed:Int:=7568628808
def ee:Int:=817689890
def ef:Int:=870419160
def eg:Int:=897827655
def eh:Int:=900000000000
def ei:Int:=9133734310
def ej:Int:=9835425788
def ek:Int:=998200542
def eW:=-10367195498
def eX:=-1884944636
def eY:=-4712361590
def eZ:=-938022080
def f0:Int:=312132089942
def f1:Int:=660000000000
@[reducible] def c0:List FQ.C:=[p [dz,f2] [1,1],p [f2,dz] [1,1],p [g2,gI] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eP,eT,gY] [4,1,1],p [eP,eT,h6] [4,1,1],p [eP,eT,hf] [4,1,1],p [dz,hj,fK] [2,1,1],p [fL,fP,fQ] [1,1,1],p [d,fS,fT] [2,1,1],p [dz,fU,fW] [2,1,1],p [d,fZ,g3] [2,1,1],p [g9,gh,gj] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [go,gu] [1,1],p [gA,gF] [1,1],p [fx,fy] [1,1],p [fy,fx] [1,1]]
@[reducible] def c3:List FQ.C:=[p [d,gJ,fz,gK,gL,gM,gN] [3,4,3,1,2,3,8],p [eO,b9,gO,gP,gQ,gR] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [d,b9,dh,cS,dP,eQ,eR,gS,eS] [1,51,43,2,2,1,4,-1,1],p [d,b9,dh,cS,dP,eQ,eR,gT,eS] [1,51,43,2,2,1,4,-1,1],p [d,b9,dh,cS,dP,eQ,eR,gU,eS] [1,51,43,2,2,1,4,1,1],p [d,fA,g,cS,fB,eU,eV,fC,gV] [14,6,1,2,2,2,5,-1,1],p [d,fA,g,cS,fB,eU,eV,fC,gW] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c5:List FQ.C:=[p [eO,b9,dh,cS,dP,eU,eV,gX,gZ,h0] [4,8,2,2,2,4,2,-2,1,2],p [eO,b9,dh,fD,fE,fF,h1,h2,h3,h4] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c6:List FQ.C:=[p [d,b9,g,fD,fE,fF,h5,h7,h8,fG,bI] [105,48,2,60,120,-10,1,100,4,1,55]]
@[reducible] def c7:List FQ.C:=[p [d,b9,fz,h9,ha,hb,hc,hd,he,hg,hh,hi] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c8:List FQ.C:=[p [j,c,d,fH,b,o,w,z,bo,fI,b0,q,fJ,e,b7,hk] [2,V,1104510045,160,b3,20,cC,bK,1171734013,2010944257,1171733853,2086440616,-1158631152,N,U,M],p [j,c,d,fH,b,w,z,bo,fI,b0,q,fJ,e,b7,b2,bT] [2,V,1104510045,160,b3,cC,bK,1171734013,2010944257,1171733853,2086440616,-1158631152,N,U,20,M],p [j,c,l,g,b4,y,b,h,f3,b6,q,t,B,r,b2,bT] [2,V,N,9120600842,5670131998,cH,b3,1852464723,43520958,571419670,e5,-724867528,U,2703348523,20,M],p [j,c,l,d,b,o,w,h,bd,dA,b6,el,em,f4,en,fM] [12,dq,dk,31211370468,dt,120,783377244,1161715152,5330452384,11442185012,31614712356,1076464444,19096067700,6077748501,dp,cW],p [j,c,l,d,b,w,h,bd,dA,b6,el,em,f4,en,b2,bT] [12,dq,dk,31211370468,dt,783377244,1161715152,5330452384,11442185012,31614712356,1076464444,19096067700,6077748501,dp,120,cW],p [j,c,l,d,b,o,w,h,bd,dA,b6,el,em,en,fN,fO] [12,dq,dk,31211370468,dt,120,783377244,1161715152,5330452384,11442185012,31614712356,1076464444,19096067700,dp,4774016913,cW]]
@[reducible] def c9:List FQ.C:=[p [j,c,l,g,b4,b,o,b8,h,f3,b6,b0,t,B,r,A,eo] [2,V,N,868043670,1543853412,b3,20,e5,1281044253,43520958,4697698256,cH,-1899292292,U,2131928053,M,e5],p [j,c,l,i,g,y,b,o,h,q,t,B,r,A,db,ep,bq] [2,V,N,128621463,2320688330,3275041398,b3,20,be,5071333004,bp,U,bE,M,465997396,b1,cd],p [j,c,l,i,g,b4,y,b,o,b8,h,q,t,B,r,A,er] [2,V,N,3998280920,e8,cd,cH,b3,20,bi,be,eb,bp,U,bE,M,b1],p [j,c,l,g,b4,y,b,o,b8,z,bo,b0,q,t,B,A,f5] [2,V,N,384182716,dX,652815170,b3,20,dm,bK,1877047610,2529862780,dv,bp,U,M,b1],p [j,c,l,i,g,b4,y,b,o,h,q,t,B,r,A,db,cL] [2,V,N,2039837810,dY,cd,eg,b3,20,be,dr,bp,U,bE,M,dy,b1],p [j,c,l,i,g,b4,y,b,o,b8,h,q,t,B,r,A,f6] [4,dj,ds,597998980,3705201712,3169618324,3754098420,dl,40,ef,bL,6784140632,eX,dx,2795439566,d6,d1],p [j,c,l,i,g,y,b,o,b8,h,b6,q,t,B,r,A,f7] [8,d2,cK,9276072928,10892080064,7508196840,d4,80,ef,6365355900,6339236648,15309119584,-3769889272,d0,5590879132,da,d1],p [j,c,l,i,y,b,o,h,q,f8,t,B,r,A,bZ,bq,es] [10,bQ,bD,3122245620,18705193970,4109447990,100,7956694875,18389950705,2306740355,eY,bF,6988598915,bC,dR,5594058830,209907836],p [j,c,l,y,b,o,h,b0,q,t,B,r,A,bZ,cM,bq,et] [10,bQ,bD,18912855965,4109447990,100,3966200150,3990494725,12300377620,eY,bF,2998104190,bC,dR,3174989460,5594058830,209907836],p [j,c,l,y,b,o,h,b0,q,t,B,r,A,bZ,cM,bq,eu] [10,bQ,bD,16813777605,4109447990,100,3966200150,3990494725,12300377620,eY,bF,2998104190,bC,221453267,3699759050,3494980470,104953918],p [j,c,l,y,b,o,h,b0,q,t,B,r,A,bZ,cM,bq,ev] [130,3900000000000,14294303530,233272657385,53422823870,1300,43164288510,60272744865,151508595620,-61260700670,317716750,30579041030,14123758870,1724399373,38126245440,68524608070,419815672],p [j,c,l,y,b,o,h,b0,q,t,B,r,A,bZ,cM,bq,ew] [70,2100000000000,7696932670,128191835035,28766135930,700,27763401050,27933463075,86102643340,-32986531130,171078250,20986729330,7605100930,1025403279,23274465400,34960255090,104953918],p [j,c,l,i,b4,y,b,o,b8,h,q,f8,t,B,r,A,er] [2,V,N,1113537382,cd,cH,b3,20,bi,be,3118584258,2884743538,bp,U,bE,M,b1],p [j,c,l,b4,y,b,o,b8,z,bo,b0,q,t,B,A,cM,f5] [2,V,N,dX,844906528,b3,20,dm,bK,1492864894,2337771422,dv,bp,U,M,192091358,b1],p [j,c,l,g,b4,y,b,o,h,q,t,B,r,A,bZ,cM,cL] [4,dj,ds,2399572972,1863989584,5059727160,dl,40,bL,6784140632,eX,dx,2795439566,d6,b1,163617785,b1],p [j,c,l,i,g,b4,y,b,o,b8,h,q,t,B,r,A,f7] [8,d2,cK,2936836280,10892080064,6339236648,7508196840,d4,80,ef,6365355900,15309119584,-3769889272,d0,5590879132,da,d1]]
@[reducible] def c10:List FQ.C:=[p [j,c,l,bG,d,g,b,o,z,bo,b0,q,t,B,A,bZ,fR] [2,V,N,979220755,1679262688,1410632634,b3,20,bK,bL,bL,dv,bp,U,M,b1,dm],p [j,c,l,g,b4,y,b,o,h,b6,q,t,B,r,A,db,ey] [2,V,N,dY,686982307,eg,b3,20,be,897826855,dr,bp,U,bE,M,dy,b1],p [j,c,l,i,g,y,b,o,h,q,t,B,r,A,ca,es,bq] [20,ch,cr,20760416615,16216922360,37410387940,cx,200,cY,46053356080,di,cg,dU,cf,dR,536315021,14683098130],p [j,c,l,i,g,y,b,o,b8,h,b6,q,t,B,r,A,er] [2,V,N,5583090082,e8,cH,b3,20,bi,be,cd,eb,bp,U,bE,M,b1],p [j,c,l,i,g,y,b,o,b8,h,b6,q,t,B,r,A,f9] [2,V,N,1666203862,1852600856,1877049210,b3,20,bi,be,cd,3392070316,bp,U,bE,M,b1],p [j,c,l,i,g,y,b,o,h,b6,q,t,B,r,A,ca,cL] [22,f1,2419035982,27141236477,28865196226,20647541310,9040785578,220,17504728725,15474457672,42535288436,eW,53767450,15374917613,2390174578,bf,d7],p [j,c,l,i,g,y,b,o,b8,h,b6,q,t,B,r,A,f6] [4,dj,ds,3767617304,3705201712,3754098420,dl,40,ef,bL,3169618324,6784140632,eX,dx,2795439566,d6,d1],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,ca,et,bq] [20,ch,cr,36718203715,cx,200,3437495195,7932400300,7980989450,24600755240,di,cg,5996208380,cf,dR,536315021,14683098130],p [j,c,l,i,g,b4,y,b,o,b8,h,q,t,B,r,A,f9] [2,V,N,81394700,1852600856,cd,1877049210,b3,20,bi,be,3392070316,bp,U,bE,M,b1],p [j,c,l,i,g,b4,y,b,o,h,q,t,B,r,A,ca,cL] [22,f1,2419035982,11666778805,28865196226,15474457672,20647541310,9040785578,220,17504728725,42535288436,eW,53767450,15374917613,2390174578,bf,d7],p [j,c,l,i,g,b4,y,b,o,h,q,t,B,r,A,ca,eu] [22,f1,2419035982,11666778805,28865196226,15474457672,20647541310,9040785578,220,17504728725,42535288436,eW,53767450,15374917613,2390174578,bf,d7],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,ca,ev,bq] [250,7500000000000,27489045250,446910458465,102736199750,2500,28220026860,77702402910,121214968965,286056839660,-117809039750,610993750,53500003910,27161074750,1724399373,1072630042,180857151520],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,ca,ew,bq] [260,7800000000000,28588607060,474655073190,106845647740,2600,36642712220,103121203900,103752862850,319809818120,-122521401340,635433500,77950708940,28247517740,2050806558,536315021,185517125480],p [j,c,l,i,g,y,b,o,h,q,t,B,r,A,cb,es,bq] [30,eh,e1,26189402590,20830403070,60775555870,dS,300,23870084625,66750047140,-14137084770,73319250,20965796745,e0,232998698,ec,23772137430],p [j,c,l,i,g,y,b,o,h,b6,q,t,B,r,A,cb,cL] [20,ch,cr,27433475725,31582295960,18770492100,cx,200,cY,15848091620,40448846860,di,cg,dU,cf,bf,456970059],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,cb,et,bq] [30,eh,e1,57116044180,dS,300,6612484655,11898600450,11971484175,36901132860,-14137084770,73319250,8994312570,e0,232998698,ec,23772137430]]
@[reducible] def c11:List FQ.C:=[p [j,c,l,i,g,b4,y,b,o,h,q,t,B,r,A,cb,cL] [20,ch,cr,11585384105,31582295960,15848091620,18770492100,cx,200,cY,40448846860,di,cg,dU,cf,bf,456970059],p [j,c,l,i,g,b4,y,b,o,h,q,t,B,r,A,cb,eu] [20,ch,cr,11585384105,31582295960,15848091620,18770492100,cx,200,cY,40448846860,di,cg,dU,cf,bf,456970059],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,cb,ev,bq] [190,5700000000000,20891674390,355516422665,78079511810,1900,33173136150,60433345710,90743856915,218782717640,-89534870210,464355250,42039522470,20642416810,1724399373,ec,150556870390],p [j,c,l,y,b,o,cN,h,b0,q,t,B,r,A,cb,ew,bq] [400,0xae9f7bcc000,43982472400,766522074780,164377919600,4000,83191643020,158648006000,159619789000,492015104800,-188494463600,977590000,119924167600,43457719600,4101613116,ec,316961832400],p [j,c,l,i,g,b4,y,cO,b,o,dB,b0,q,t,B,cP,A] [2,V,N,2381004693,ei,ek,e7,dZ,b3,20,82158076,cX,ea,eZ,U,48404798,M],p [j,c,l,i,g,b4,y,cO,b,dB,b0,q,t,B,cP,b2,bT] [2,V,N,2381004693,ei,ek,e7,dZ,b3,82158076,cX,ea,eZ,U,48404798,20,M],p [j,c,l,i,g,b4,y,cO,b,o,dB,b0,q,bR,ci,cP,ba] [2,V,N,2381004693,ei,ek,e7,dZ,b3,20,82158076,cX,ea,eZ,U,48404798,M],p [j,c,l,i,g,cO,b,o,fa,b6,b0,q,bR,ci,cj,cP,ba] [3,bM,bm,5955917980,15102503171,201327040,cV,30,777894515,2483197725,857130705,9950836464,-1571349272,bn,41079038,du,bl],p [j,c,l,bG,g,b,o,b8,z,bo,b6,b0,bR,ci,cj,eo,ba] [1,bV,cp,142013412,64093692,ct,10,2022442343,cy,285710235,1445218951,938524605,-949646146,cs,d1,2348849528,co],p [j,c,l,i,g,b4,y,b,o,b8,h,q,bR,ci,r,ep,ba] [2,V,N,1060616255,e8,cd,cH,b3,20,bi,be,eb,bp,U,bE,b1,M],p [j,c,l,bG,g,b,o,b8,z,bo,b6,b0,q,bR,ci,bZ,ba] [2,V,N,700040333,1689813056,b3,20,dm,bK,bL,dX,bL,dv,bp,U,b1,M],p [j,c,l,g,b4,y,b,o,h,b6,q,bR,ci,r,db,ey,ba] [2,V,N,dY,686982307,eg,b3,20,be,897826855,dr,bp,U,bE,dy,b1,M],p [j,c,l,bG,d,b,o,b8,z,bo,b6,b0,bR,ci,cj,ca,ba] [75,2250000000000,8246713575,12521970890,48042087480,30820859925,750,134066804265,7260719700,21428267625,103584394425,70389345375,-33054656120,183298125,457611161,1761637146,8148322425],p [j,c,l,bG,d,b,o,b8,z,bo,b6,b0,bR,ci,cj,cb,ba] [30,eh,e1,4715182165,15693560700,dS,300,60673270290,2904287880,8571307050,41433757770,28155738150,-13809074830,73319250,65601988,880818573,e0],p [j,c,l,i,g,y,cO,b,o,dB,b6,b0,q,cc,ck,cP,ba] [2,V,N,3379205235,ei,e7,dZ,b3,20,82158076,ek,cX,ea,938022080,U,48404798,M],p [j,c,l,i,g,b4,cO,b,o,fa,b0,q,cc,ck,cj,cP,ba] [3,bM,bm,3472720255,15102503171,2483197725,201327040,cV,30,777894515,857130705,9950836464,1571349272,bn,41079038,du,bl]]
@[reducible] def c12:List FQ.C:=[p [j,c,l,bG,g,b,o,b8,z,bo,b6,b0,cc,ck,cj,eo,ba] [1,bV,cp,142013412,64093692,ct,10,2022442343,cy,285710235,1445218951,938524605,949646146,cs,d1,2348849528,co],p [j,c,l,i,g,b4,y,b,o,b8,h,q,cc,ck,r,ep,ba] [2,V,N,1060616255,e8,cd,cH,b3,20,bi,be,eb,942472318,U,bE,b1,M],p [j,c,l,bG,g,b,o,b8,z,bo,b6,b0,q,cc,ck,bZ,ba] [2,V,N,700040333,1689813056,b3,20,dm,bK,bL,dX,bL,dv,942472318,U,b1,M],p [j,c,l,g,b4,y,b,o,h,b6,q,cc,ck,r,db,ey,ba] [2,V,N,dY,686982307,eg,b3,20,be,897826855,dr,942472318,U,bE,dy,b1,M],p [j,c,l,bG,d,b,o,b8,z,bo,b6,b0,cc,ck,cj,ca,ba] [75,2250000000000,8246713575,12521970890,48042087480,30820859925,750,134066804265,7260719700,21428267625,103584394425,70389345375,33054656120,183298125,457611161,1761637146,8148322425],p [j,c,l,bG,d,b,o,b8,z,bo,b6,b0,cc,ck,cj,cb,ba] [30,eh,e1,4715182165,15693560700,dS,300,60673270290,2904287880,8571307050,41433757770,28155738150,13809074830,73319250,65601988,880818573,e0],p [f,I,d,b,D,e,w,bI,h,bd,br,b2,x,t,bA,dc,bb] [3,bm,e6,cZ,bJ,30,bf,e3,bU,cF,bM,98293417153,cv,dw,bn,bh,bl],p [f,I,d,b,D,e,w,bI,h,bd,x,t,bA,dc,cl,ez,bb] [3,bm,e6,cZ,bJ,30,bf,e3,bU,cF,cv,dw,bn,bh,98293417153,-90000000000,bl],p [f,I,d,b,D,e,w,bI,h,bd,x,t,bA,dc,eA,eB,bb] [3,bm,e6,cZ,bJ,30,bf,e3,bU,cF,cv,dw,bn,bh,-68293417153,bV,bl],p [f,I,d,b,D,e,w,bI,h,bd,x,t,bA,dc,eC,eD,bb] [3,bm,e6,cZ,bJ,30,bf,e3,bU,cF,cv,dw,bn,bh,8293417153,bM,bl],p [f,d,b,D,e,w,bI,h,br,b2,x,dC,dD,fb,bR,b7,bb] [3,11318042496,cZ,bJ,30,bf,cu,bU,bM,92067334495,5601640255,5408392768,cF,bn,65127697,bm,bl],p [f,c,d,b,D,e,w,z,bo,dE,x,bs,eE,W,fV,dF,fc] [6,bv,10244270733,cI,cE,60,bw,cw,12903227112,11225630481,cB,d5,cF,6682116546,bz,bu,bx],p [f,c,I,i,d,b,D,e,w,x,W,dd,ba,cz,fd,bt,fX] [3,bM,bm,5408392768,11318042496,cZ,bJ,30,bf,5601640255,3341058273,dw,bn,bl,bh,cu,bU],p [f,c,I,g,b9,D,e,w,z,x,W,cQ,bT,bS,fe,bt,fY] [3,bM,bm,14389569935,3509990111,4742824508,30,bf,bU,cv,3341058273,-837777458,bn,bl,9516841433,cG,11098811160]]
@[reducible] def c13:List FQ.C:=[p [f,I,bG,d,b,e,w,z,bN,bd,b5,dA,br,b2,x,ff,dc,fg] [1,cp,979124525,2676444433,ct,10,65281436,cy,1,548118172,1,1043220800,bV,32068991851,2710056296,cs,1591338971,co],p [f,I,d,g,bc,b9,D,e,w,z,b5,br,b2,x,g0,ff,de,fg] [10,bD,25361561774,19454280668,d9,bW,bX,100,bi,bY,d8,bQ,f0,ce,1069728571,bF,cq,bC],p [f,I,i,d,g,bc,b9,D,e,w,z,b5,br,b2,t,bA,de,bb] [10,bD,ce,cJ,dn,d9,bW,bX,100,bi,bY,d8,bQ,f0,bP,bF,cq,bC],p [f,I,i,d,g,bc,b9,D,e,w,z,b5,t,bA,de,cl,ez,bb] [10,bD,ce,cJ,dn,d9,bW,bX,100,bi,bY,d8,bP,bF,cq,f0,-300000000000,bC],p [f,I,i,d,g,bc,b9,D,e,w,z,b5,t,bA,de,eA,eB,bb] [10,bD,ce,cJ,dn,d9,bW,bX,100,bi,bY,d8,bP,bF,cq,-212132089942,100000000000,bC],p [f,I,i,d,g,bc,b9,D,e,w,z,b5,t,bA,de,eC,eD,bb] [10,bD,ce,cJ,dn,d9,bW,bX,100,bi,bY,d8,bP,bF,cq,cU,bQ,bC],p [f,I,d,b,e,bN,h,bd,b5,br,b2,x,dC,dD,eF,fb,cc,bb] [1,cp,2568240952,ct,10,b1,cy,1201875472,b1,bV,30021722783,1991017560,1135408874,194804353,1826598032,cs,282723773,co],p [f,I,d,b,e,bN,h,bd,b5,br,b2,x,dC,dD,eF,g1,bg,bb] [1,cp,2568240952,ct,10,b1,cy,1201875472,b1,bV,30021722783,1991017560,1135408874,194804353,1826598032,275391848,cs,co],p [f,I,d,b,e,bN,h,bd,b5,br,b2,x,dC,dD,eF,df,bA,bb] [1,cp,2568240952,ct,10,b1,cy,1201875472,b1,bV,30021722783,1991017560,1135408874,194804353,1826598032,275391848,cs,co],p [f,c,d,b,D,e,w,bI,h,bd,b2,x,bs,b7,fh,dG,g4,cz] [6,bv,ej,cI,cE,60,bw,ed,cw,ee,16586834306,cB,d5,bz,bu,bh,bh,bx],p [f,c,d,b,D,e,w,bI,h,bd,b2,x,bs,dH,fi,dG,g5,bS] [6,bv,ej,cI,cE,60,bw,ed,cw,ee,16586834306,cB,d5,bz,bu,bh,bh,bx],p [f,c,d,b,D,e,w,bI,h,bd,x,bs,W,dH,dF,dG,fj,bS] [6,bv,ej,cI,cE,60,bw,ed,cw,ee,cB,d5,6682116546,bz,bu,bh,bh,bx],p [f,c,g,bc,b9,D,e,w,z,b5,b2,x,g6,J,bR,b7,g7,bb] [6,bv,31961817820,6334163483,7019980222,9485649016,60,bw,cw,bL,12351566320,cB,12680780887,-9516841433,3873850664,bz,bu,bx],p [f,c,I,g,bc,b9,D,e,w,z,b5,b2,x,J,dd,ba,cz,g8] [16,480000000000,1759298896,26054536714,25344956546,10266093334,16841210118,160,1044502992,1548953536,8487141200,49845218036,2333346546,-33832097746,6103341475,39103600,1738308784,25361561774],p [f,c,I,i,d,b,e,w,z,x,J,W,dd,ba,cz,fd,bt,ga] [1,bV,cp,2150537852,5859122408,ct,10,b1,cy,3258174469,bJ,3200127667,-144828974,cs,co,3677780551,be,bJ],p [f,c,I,i,d,b9,D,e,w,z,b2,x,J,dd,ba,cz,bt,gb] [10,bQ,bD,14149817418,11211744356,bW,bX,100,bi,bY,cU,3159500282,cT,bP,bF,bC,cY,cq]]
@[reducible] def c14:List FQ.C:=[p [f,c,I,i,d,b9,D,e,w,bI,bd,b2,J,dd,ba,cz,fk,eG] [10,bQ,bD,ce,cJ,bW,bX,100,bi,12753889468,3159500282,cU,cT,bP,bF,bC,bY,cq],p [f,c,i,d,g,bc,b9,D,e,w,z,b5,b2,J,gc,b7,A,dI] [10,bQ,ce,cJ,dn,d9,bW,bX,100,bi,bY,d8,cU,cT,bP,bD,bF,bC],p [f,c,I,g,bc,b9,D,e,w,z,b5,b2,x,J,cQ,bT,bS,gd] [3,bM,bm,15980908910,9507472185,3509990111,4742824508,30,bf,bU,be,18856564047,cv,-11098811160,1936925332,bn,bl,12680780887],p [f,c,I,i,d,b,e,w,z,J,W,cQ,bT,bS,fe,bt,cA,gf] [1,bV,cp,1730931770,2600947939,ct,10,b1,cy,bJ,3200127667,-144828974,cs,co,3677780551,be,3258174469,bJ],p [f,c,I,i,d,b,e,w,z,b2,J,cQ,bT,bS,bt,cA,gg,gi] [8,d2,cK,13847454160,20807583512,d4,80,d7,774476768,3821223072,-6365355900,2519148759,d0,da,12730711800,26065395752,6365355900,14711122204],p [f,c,I,d,b9,D,e,w,z,b2,x,J,cQ,bT,bS,bt,fl,fm] [10,bQ,bD,25361561774,bW,bX,100,bi,bY,cU,ce,cT,bP,bF,bC,cY,-14149817418,cT],p [f,c,I,i,d,b9,D,e,w,bI,bd,b2,J,cQ,bT,bS,fk,eG] [10,bQ,bD,ce,cJ,bW,bX,100,bi,12753889468,3159500282,cU,cT,bP,bF,bC,bY,cq],p [f,c,bG,g,b,e,bN,b5,x,bB,bH,W,bj,b7,bg,bO,bk,fo] [9,270000000000,12767077369,89384677455,3698503191,90,369711342,4047944955,7081028097,863041886,26894818656,6571007275,-4221099360,989605629,21995775,217821591,977798691,23586296385],p [f,c,d,b,e,x,J,cR,W,bj,b7,bg,bO,bk,bt,eH,fG,dJ] [25,750000000000,335975590777,10273619975,250,81454361725,23549603245,7315732115,104204287225,11416942865,2748904525,61099375,4709920649,2716107475,25523153277,16419442696,3077884724,248547494820],p [f,c,g,b,e,x,J,cR,W,bj,b7,bg,bO,bk,cm,bt,eH,fp] [8,d2,102665358428,d4,80,128730754180,2611257480,34921281900,153817131288,-40765349481,cK,d0,d7,da,42429478740,10137255272,1314529216,137536810916],p [f,c,d,b,e,x,J,bH,W,bj,b7,bg,bO,bk,cm,bt,eH,dJ] [3,bM,25666339607,cV,30,8725279771,dy,262310909,5299501383,1016767108,bm,bn,bf,bl,2553262906,3801470727,492948456,13638788560],p [f,c,g,b,e,bN,x,J,cR,W,bj,b7,bg,bO,bk,cm,bt,fp] [8,d2,67008753444,d4,80,328632304,93074149196,1296728264,22597570500,101893227256,-26346607143,cK,d0,bK,da,32734825772,10794519880,90378075292],p [f,c,i,d,b,e,J,W,bj,b7,bg,bO,bk,cm,bt,dJ,cA,gk] [4,dj,11983454240,22937827660,dl,40,cD,7066001844,1443126447,ds,dx,261125748,d6,3754098420,5068627636,18534799292,13032697876,657264608],p [f,c,i,d,b,e,bN,J,W,bj,b7,bg,bk,cm,bt,dJ,cA,gl] [4,dj,13027957232,2308893568,dl,40,261125748,261125748,4976995860,659749203,ds,dx,d6,5843104404,5590879132,7045266380,13032697876,387238384],p [f,c,b,e,bd,x,bB,J,W,bj,b7,bg,bO,bk,eI,eG,fq,gm] [8,d2,d4,80,17947890709,8117505043,17997720121,39680856064,16280320372,-6381146752,cK,d0,d7,da,7810635437,16923561779,26338926718,1314529216],p [f,c,b4,b,e,bN,bd,bB,J,W,bj,b7,bg,bO,bk,eI,fq,gn] [3,bM,1011027714,cV,30,123237114,8763495693,2826222151,8964939552,9966048773,-1407033120,bm,bn,du,bl,4715550738,8505290560,12306761287]]
@[reducible] def c15:List FQ.C:=[p [f,c,i,b,e,bN,bd,x,J,cR,W,bj,b7,bg,bO,bk,eI,gp] [5,150000000000,22594518823,2054723995,50,205395190,14605826155,1685046190,810455165,2826222151,18494229389,-2345055200,549780905,12219875,121011995,543221495,7859251230,9162006696],p [f,c,bG,g,bc,b,e,h,b2,bB,bH,bj,b7,bg,r,bk,fo,gq] [6,bv,1902971768,5488252098,9346362906,d3,60,cG,5779700662,3115454302,6259324728,-868973844,bz,bu,cu,bx,15404016690,bw],p [f,c,b,e,h,x,J,W,bj,b7,bg,r,dK,dL,bk,cm,cA,gr] [62,1860000000000,25478577538,620,49331508225,87516412510,180420311528,429889160698,-68211583228,6817283222,151526450,43329313273,121188124688,5923218684,6735946538,101386767458,114490404568,7798988274],p [f,c,i,d,b,e,h,J,W,bj,b7,bg,r,dK,bk,cm,cA,gs] [2,V,6644541490,5201895878,b3,20,be,bJ,4313813758,-289657948,N,U,bE,bJ,M,4225898738,6516348938,cC],p [f,c,d,b,e,z,x,J,W,bj,b7,bg,dL,bk,cm,fl,fm,bt] [2,V,15888757646,b3,20,bK,13428682122,e5,11622770294,bp,N,U,b1,M,9966818582,-6912333184,dr,bL],p [f,c,d,bc,b,e,h,bB,J,W,bj,b7,bg,r,eJ,eK,bk,cA] [18,540000000000,2152666589,2571392115,7397006382,180,14322050775,20825557203,54029950164,44804021154,-8482250862,1979211258,43991550,12579478047,9493670581,587532933,1955597382,79891469683],p [f,c,i,g,b,e,h,x,bB,J,W,bj,b7,bg,r,eL,eM,bk] [6,bv,13021513570,12135220812,d3,60,cG,31684267626,13021498066,35391789678,25379703638,-4785860064,bz,bu,cu,5631147630,bw,bx],p [f,c,I,i,d,b,e,bN,b5,x,bB,J,bH,W,df,dM,bO,bb] [3,bM,bm,4573603242,1653502695,cV,30,123237114,cX,4013845394,2908380227,7862098795,1102840757,7431734955,1407033120,bn,du,bl],p [f,c,I,i,g,b,e,h,x,J,bH,W,df,dM,r,dK,dL,bb] [6,bv,bz,7798998610,12065642144,d3,60,cG,418756534,4126278586,7798983106,14934673718,2827416954,bu,cu,2167835476,bf,bx],p [f,c,I,d,b,e,h,x,bB,bH,cR,W,df,dM,r,eJ,eK,bb] [12,dq,dk,6318491213,dt,120,9548033850,12935879051,cD,8860430146,5431907326,29869347436,5654833908,dp,8386318698,1445733567,bw,cW],p [f,c,I,i,g,b,e,h,x,bB,J,W,df,dM,r,eL,eM,bb] [6,bv,bz,13021513570,12135220812,d3,60,cG,31684267626,13021498066,35391789678,25379703638,4785860064,bu,cu,5631147630,bw,bx],p [f,c,I,i,d,b,e,bN,b5,x,bB,J,bH,W,bA,dN,bO,bb] [3,bM,bm,4573603242,1653502695,cV,30,123237114,cX,4013845394,2908380227,7862098795,1102840757,7431734955,bn,1407033120,du,bl],p [f,c,I,i,g,b,e,h,x,J,bH,W,bA,dN,r,dK,dL,bb] [6,bv,bz,7798998610,12065642144,d3,60,cG,418756534,4126278586,7798983106,14934673718,bu,2827416954,cu,2167835476,bf,bx],p [f,c,I,d,b,e,h,x,bB,bH,cR,W,bA,dN,r,eJ,eK,bb] [12,dq,dk,6318491213,dt,120,9548033850,12935879051,cD,8860430146,5431907326,29869347436,dp,5654833908,8386318698,1445733567,bw,cW],p [f,c,I,i,g,b,e,h,x,bB,J,W,bA,dN,r,eL,eM,bb] [6,bv,bz,13021513570,12135220812,d3,60,cG,31684267626,13021498066,35391789678,25379703638,bu,4785860064,cu,5631147630,bw,bx],p [f,I,i,d,g,bc,b,D,e,w,z,b5,J,bH,gv,ez,A,dI] [3,bm,cv,3835405318,4210674188,115411004,363860553,868973844,30,bf,bU,be,-1706749979,bP,-90072441685,-90000000000,bn,bl]]
@[reducible] def c16:List FQ.C:=[p [f,I,i,d,g,bc,b,D,e,w,z,b5,J,bH,eA,eB,A,dI] [3,bm,cv,3835405318,4210674188,115411004,363860553,868973844,30,bf,bU,be,-1706749979,bP,-60072441685,bV,bn,bl],p [f,I,i,d,bc,b,D,e,w,z,b5,bB,J,bH,eC,eD,A,dI] [6,bz,11438259167,6618142089,1283490555,cI,cE,60,bw,cw,bL,1052668547,-1308162864,2353644528,144883370,bv,bu,bx]]
@[reducible] def c17:List FQ.C:=[p [f,c,i,d,g,bc,D,e,w,z,b5,b2,eN,bs,b7,fh,cn,gw,cz] [20,ch,e2,16104488148,e4,dT,cx,200,cD,dV,dQ,24264179884,4851474040,6492226224,cr,cg,bh,bh,cf],p [f,c,i,d,g,bc,D,e,w,z,b5,b2,eN,bs,dH,fi,cn,gx,bS] [20,ch,e2,16104488148,e4,dT,cx,200,cD,dV,dQ,24264179884,4851474040,6492226224,cr,cg,bh,bh,cf],p [f,c,i,d,g,bc,D,e,w,z,b5,b2,eN,bs,dH,dF,cn,gy,bS] [20,ch,e2,16104488148,e4,dT,cx,200,cD,dV,dQ,24264179884,4851474040,6492226224,cr,cg,bh,bh,cf],p [f,c,i,d,bc,b,D,e,w,z,dE,x,bs,eE,dg,W,dF,cn,fc] [2,V,2541776808,2143868507,cK,dW,e9,20,cC,bK,be,920086732,409381112,820737087,N,468073286,U,N,M],p [f,d,b,D,e,w,bI,h,bd,br,x,bs,gz,cl,fr,dO,dG,fj,fs] [6,ej,cI,cE,60,bw,ed,cw,ee,bv,cB,d5,bz,181347724350,bx,bu,5773246163,3809777489,43991550],p [f,d,b,D,e,w,z,bo,dE,br,x,bs,eE,cl,fr,dO,gB,gC,fs] [6,10244270733,cI,cE,60,bw,cw,12727260912,11137647381,bv,cB,d5,cF,181347724350,bx,bu,bz,cW,43991550]]
@[reducible] def c18:List FQ.C:=[p [f,i,d,g,bc,b,D,e,w,z,b5,br,bs,b7,dg,cl,ft,fu,cn,gD] [20,e2,13678751128,e4,dT,2425737020,5793158960,200,cD,dV,dQ,ch,8917963244,874296367,1324827253,624264179884,cf,cg,5670599213,146638500],p [f,i,d,g,bc,b,D,e,w,z,b5,br,bs,dg,gE,cl,ft,fu,cn,fv] [2,3461863540,1267955528,229153424,1116123058,dW,e9,20,cC,bK,1060892650,V,841836532,109676731,110235631,62626257158,M,U,544253927,124899481],p [f,i,d,b,D,e,w,z,h,b5,br,x,bs,dg,cl,fw,dO,fv,gG,cn] [2,1916814682,1987197146,dW,e9,20,cC,9737489,183881703,938304848,V,1545048858,428932912,N,61387546298,M,U,1157158531,722581335,234576212],p [f,i,d,y,bc,b,D,e,w,z,dE,br,x,bs,dg,cl,fw,dO,gH,cn] [2,978509834,3648480081,722978087,938304848,dW,e9,20,cC,bK,be,V,2483353706,428932912,N,61387546298,M,U,d6,234576212]]
end _F657_5
private theorem _k94:FQ.allOk 1 _F657_5.c0=true:=by decide +kernel
private theorem _k95:FQ.allOk 2 _F657_5.c1=true:=by decide +kernel
private theorem _k96:FQ.allOk 3 _F657_5.c2=true:=by decide +kernel
private theorem _k97:FQ.allOk 6 _F657_5.c3=true:=by decide +kernel
private theorem _k98:FQ.allOk 8 _F657_5.c4=true:=by decide +kernel
private theorem _k99:FQ.allOk 9 _F657_5.c5=true:=by decide +kernel
private theorem _k100:FQ.allOk 10 _F657_5.c6=true:=by decide +kernel
private theorem _k101:FQ.allOk 11 _F657_5.c7=true:=by decide +kernel
private theorem _k102:FQ.allOk 15 _F657_5.c8=true:=by decide +kernel
private theorem _k103:FQ.allOk 16 _F657_5.c9=true:=by decide +kernel
private theorem _k104:FQ.allOk 16 _F657_5.c10=true:=by decide +kernel
private theorem _k105:FQ.allOk 16 _F657_5.c11=true:=by decide +kernel
private theorem _k106:FQ.allOk 16 _F657_5.c12=true:=by decide +kernel
private theorem _k107:FQ.allOk 17 _F657_5.c13=true:=by decide +kernel
private theorem _k108:FQ.allOk 17 _F657_5.c14=true:=by decide +kernel
private theorem _k109:FQ.allOk 17 _F657_5.c15=true:=by decide +kernel
private theorem _k110:FQ.allOk 17 _F657_5.c16=true:=by decide +kernel
private theorem _k111:FQ.allOk 18 _F657_5.c17=true:=by decide +kernel
private theorem _k112:FQ.allOk 19 _F657_5.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x189hh0u0r1
section ProofsLocalPay71PriceProofG12863x217
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F657_6
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gK:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def gL:=m 4 (a (s v3 v4) v7)
def gM:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def gN:=a (a (a (a (a (a (a (m 29366169488 (s v0 v1)) (m 29366169488 v1)) (m (-29999997000) v2)) (m 5409195738 v3)) (m 19455161349 (s v4 v5))) (m (-24864341086) v6)) (m (-4228296577) (s v7 v5))) (m 646794100 v8)
def gO:=s (m 8 v3) (m 4 v7)
def gP:=a (a gK (k 21)) (m 15 v14)
def gQ:=m 2 (k 128)
def gR:=a (a gK (k 31)) (m 15 v14)
def gS:=m 4 (a (s v4 v7) v5)
def gT:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def gU:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def gV:=m 3 (k 128)
def gW:=s (s (s (a (m 5 (a (a gO v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def gX:=m (-2) (k 128)
def gY:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def gZ:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def h0:=m 4 (a (s v0 v1) v2)
def h1:=s (a (m 3 v6) v2) (m 2 v0)
def h2:=s (s gO (k 34)) (m 31 v0)
def h3:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def h4:=m (-6) (k 128)
def h5:=m 5 (a (a gO v14) v6)
def h6:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def h7:=m 2 v11
def f8:=L v0 z0
def f9:=L (k 2) v0
def fY:=L gQ v0
def gg:=E v0 (k 128)
def eR:=L (k 128) v0
def eT:=L (m 4 v0) v1
def gD:=L v1 (k 128)
def gE:=L v1 gQ
def gF:=L v1 gV
def gH:=L (a (s v0 (m 2 v1)) z1) v2
def fv:=L v2 (s v0 (m 2 v1))
def fw:=L gQ h0
def fx:=L h0 (k 128)
def fc:=E h0 gQ
def fd:=L gV h0
def d:=L z0 v0
def fC:=L (a (a v1 v2) v0) z1
def fF:=L z0 (a (a v3 v4) v2)
def fM:=L (m 4 (a (s v3 v5) v4)) gX
def fT:=L (s v5 v1) (m 2 (k 31))
def du:=L v0 z1
def z:=L z0 v1
def g7:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gc:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gd:=E v4 z1
def gf:=E v5 z1
def cX:=L (a v2 v1) z1
def bV:=L z0 v3
def dD:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eL:=L (s (m 2 v5) (m 2 v2)) v6
def eM:=L v5 (a v7 v2)
def gh:=E gS (k 128)
def eN:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gi:=E gS gQ
def gj:=L gV gS
def eO:=L (a v1 v0) z1
def f:=L z0 v2
def eP:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dE:=L (k 128) v6
def eQ:=L (a v7 z1) v5
def eS:=E v5 (s (a (m 2 v6) v2) v7)
def gk:=E gS (m 0 (k 128))
def gl:=E gS (m 1 (k 128))
def fo:=E gS gV
def gm:=L v4 (k 69)
def gn:=L (k 128) v4
def go:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def gp:=E v6 (s (a (m 2 v4) v2) v8)
def gq:=E (m 4 (a (s v5 v8) v6)) gV
def gr:=L (s v8 v0) (m 2 (k 57))
def gs:=L v7 z0
def gu:=E v5 (s (a (m 2 v6) v8) v7)
def gv:=L (s (a (a (s (m 2 v7) v5) z1) v0) v8) (s (a (m 3 v0) v1) (m 2 v2))
def gw:=E v3 (s (a (m 2 v4) v5) v6)
def gx:=E v4 (k 128)
def gy:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 128))
def gz:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gA:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gB:=L (s v6 v0) (m 2 (k 42))
def gC:=L v8 (k 373)
def g:=T (a (a (a (a (a gN (m 621681476 v9)) (m 1751694716 v10)) (m 100 v11)) (m 1080633435 v12)) (m 1057074142 v13)) z0
def b:=L z0 v8
def i:=L z0 v11
def w:=L z0 v9
def t:=L z0 v10
def b5:=L z0 v5
def dF:=L (a v6 v5) (a v4 v0)
def b1:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def o:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cu:=L z0 (a (a v3 v7) v0)
def fp:=E (a (s v3 v4) v7) z0
def j:=L z0 v12
def bm:=L z0 v13
def b2:=L (k 128) v11
def dG:=L (m 0 (k 128)) v13
def h:=L (n (k 128)) v12
def ba:=L (a v0 v2) z1
def e:=L (m 2 v5) v10
def fq:=L (s (m 5 h2) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bb:=L (a (a v6 v0) v2) z1
def bj:=L v7 (a v4 v0)
def r:=E gL (k 128)
def q:=L v10 z0
def bl:=L (a v2 v5) z1
def eU:=L v5 (a v3 v0)
def eV:=L (m 2 v2) (a v3 v0)
def fr:=L gL (n (k 128))
def gG:=L gX v13
def bn:=L v6 z1
def fs:=L (n v0) v3
def eW:=L (a h4 (m 1 gL)) v13
def bx:=L v2 z0
def gI:=L (m 2 (a (k 31) z1)) (s v4 v6)
def ft:=L gL gX
def fu:=E v2 z1
def bW:=L v5 z0
def gJ:=E v6 z0
def V:=L v14 (a (a (m 2 v4) v0) z1)
def x:=L (m (-3) (k 128)) v13
def eX:=L v3 (s v14 (m 2 v7))
def c:=L z0 v6
def y:=L z0 v4
def eA:=L (s gM (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bB:=L v14 z1
def eB:=L z0 (a gP h6)
def df:=L z0 (a gP (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cg:=L z0 (a gP h3)
def cr:=L (a v4 (m 2 v7)) (m 2 v14)
def ch:=L z0 (a gP gZ)
def cK:=L z0 (a (m 6 gP) gT)
def eC:=L z0 (a (m 12 gP) gU)
def eD:=L z0 (a gR h6)
def eE:=L v6 z0
def bQ:=L (s gM (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def fa:=L z0 (a gR h3)
def dg:=L z0 (a gR gZ)
def dh:=L z0 (a (m 6 gR) gT)
def di:=L z0 (a (m 12 gR) gU)
def dj:=L v14 (m 2 v4)
def eF:=L z0 v14
def cL:=L v6 v4
def eG:=L (s gM (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bR:=L (s gM (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ci:=L (s gM (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dk:=L (a (a h2 v14) v6) v9
def fb:=L (s (m 2 v7) (m 2 v0)) v14
def cs:=L (s (a (a (s h5 (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dl:=L (a v2 (m 3 v5)) v14
def cj:=L (m 2 v5) (a v4 v0)
def bJ:=E gL gQ
def bi:=L h4 v13
def bS:=L (s (a (s h5 (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bK:=L gV gL
def dm:=L (k 2) v10
def fy:=L (a (s h5 (m 18 v10)) (m 10 v5)) v9
def l:=T (a (a (a (a (a (a (a gN (m 30000005000 v6)) (m 621681476 v9)) (m 1751694716 v10)) (m (-10664972593) v11)) (m 100 v12)) (m 1080633435 v13)) (m 1057074142 v14)) z0
def I:=L (n (k 128)) v13
def U:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bC:=L (s v11 (k 128)) v8
def N:=L (a v0 v2) v6
def cM:=L (s h7 v0) v4
def fe:=L (a h4 (m 1 gL)) v14
def b9:=L h4 v14
def dn:=L gQ v11
def bT:=E v8 v11
def cN:=E v11 gV
def cO:=L h7 (m 3 v8)
def eH:=L (m 4 (k 128)) v11
def eI:=L (m 4 (k 128)) v8
def fz:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dp:=L v11 v4
def dq:=L (a (k 128) v6) v4
def fA:=L gQ gL
def bD:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eJ:=L (m 2 v2) v4
def bg:=E v11 (k 128)
def fB:=L (m 4 (k 128)) v13
def ff:=L (m 6 (k 128)) v14
def cP:=E gL gV
def ck:=L (m (-4) (k 128)) v14
def fg:=L (m 2 (a (k 57) z1)) (s v4 v6)
def bh:=L z0 v15
def W:=L (a v2 (m 3 v5)) v15
def fD:=L gL z0
def cQ:=L (a h7 v15) (a v7 v4)
def bU:=L (a (a h2 v15) v6) v9
def eK:=L v7 v4
def fE:=L (m 5 (k 128)) gL
def cR:=L (m 7 (k 128)) gL
def dr:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def fG:=L v15 (k 128)
def ds:=L gQ v13
def fH:=L v15 gQ
def bE:=L (m 0 (k 128)) v14
def fI:=L v15 (s (m 4 v11) (k 128))
def fJ:=L (s v15 (k 128)) v13
def fK:=L (a gX (m 2 v15)) v14
def cS:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fL:=L (a v4 z1) v7
def M:=E v7 (s (a h7 v15) v4)
def fN:=L (a (k 69) z1) v3
def fO:=L (a z0 z1) v0
def fP:=L v15 z1
def fQ:=L (k 2) v15
def fh:=L v5 z1
def fi:=L (k 3) v15
def fR:=E gL (m 4 (k 128))
def bv:=L gX v14
def cT:=E gL (m 5 (k 128))
def fS:=L v4 (k 89)
def fj:=L (a (k 89) z1) v4
def fU:=L v15 z0
def fk:=L (a z0 z1) v15
def fV:=L v3 (k 83)
def fW:=L (a (k 83) z1) v3
def fX:=E v15 z1
def bk:=G (m 2 (s (m 3 v4) h7)) (a (m 3 (s v15 v0)) v6)
def bw:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cU:=E gL (m 6 (k 128))
def dt:=L (s (a (a (s (m 5 (a (a gO v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cV:=L (m (-3) (k 128)) v14
def fl:=L h1 gY
def fZ:=L (s v4 v6) (m 2 (k 42))
def g0:=L (a (k 373) z1) v9
def dv:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def dw:=L (s gW (m 20 gY)) (m 2 v9)
def g1:=L (m 2 (a (k 42) z1)) (s v4 v6)
def dx:=L (k 2) h1
def dy:=L (s gW (m 20 h1)) (m 2 v9)
def dz:=L gY z0
def dA:=L (s (s (a (m 5 (a (a gO v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dB:=L (m 8 (k 128)) gL
def ct:=E v11 gQ
def g2:=L gL (m 9 (k 128))
def g3:=E gL (m 10 (k 128))
def dC:=L (m 11 (k 128)) gL
def g4:=L gL (m 15 (k 128))
def g5:=E gL (m 16 (k 128))
def g6:=L (m 17 (k 128)) gL
def cW:=L (m 4 (s (s (a v15 h7) v7) v4)) v16
def g8:=L v16 (k 128)
def g9:=L v16 gQ
def ga:=L v16 gV
def fm:=L (s v16 (k 128)) v13
def gb:=L (a gX (m 2 v16)) v14
def A:Int:=200
def B:Int:=2114148284
def D:Int:=2161266870
def J:Int:=1293588200
def b0:Int:=621681476
def b3:Int:=6216814760
def b4:Int:=15226864772
def b6:Int:=600
def b7:Int:=6342444852
def b8:Int:=6483800610
def bc:Int:=11723475340
def bd:Int:=3880764600
def be:=-8921412629
def bf:Int:=1865044428
def bo:Int:=1243362952
def bp:Int:=45680594316
def bq:Int:=69003698804
def br:Int:=35170426020
def bs:Int:=207011096412
def bt:Int:=5303711926
def bu:Int:=9637492315
def bz:Int:=18020100024
def bA:Int:=55318086631
def bF:=-26764237887
def bG:Int:=10570741420
def bH:Int:=10806334350
def bI:Int:=6467941000
def bL:Int:=152268647720
def bM:Int:=15911135778
def bN:Int:=3503389432
def bO:Int:=367515594
def bP:Int:=875847358
def bX:=-110636173262
def bY:Int:=12967601220
def bZ:Int:=162275872140
def ca:Int:=18650444280
def cb:Int:=20978860057
def cc:Int:=30453729544
def cd:Int:=3171222426
def ce:Int:=3241900305
def cf:Int:=54060300072
def cl:Int:=12684889704
def cm:Int:=165954259893
def cn:Int:=310840738
def co:Int:=5586470504
def cp:Int:=7761529200
def cq:Int:=913102834
def cv:Int:=105101682960
def cw:Int:=15406991742
def cx:Int:=16227587214
def cy:Int:=19274984630
def cz:Int:=1940382300
def cA:Int:=21020336592
def cB:Int:=26764237887
def cC:Int:=31712224260
def cD:Int:=32419003050
def cE:Int:=38807646000
def cF:Int:=4973451808
def cG:Int:=56575873190
def cH:Int:=63424448520
def cI:Int:=646794100
def cJ:Int:=8113793607
def cY:Int:=1057074142
def cZ:Int:=1080633435
def d0:Int:=114622620594
def d1:Int:=12433629520
def d2:Int:=141101381890
def d3:Int:=154069917420
def d4:Int:=16759411512
def d5:Int:=17516947160
def d6:Int:=179639872066
def d7:Int:=2486725904
def d8:Int:=259951795404
def d9:Int:=331908519786
def da:Int:=52550841480
def db:Int:=62936580171
def dc:Int:=64838006100
def dd:Int:=761849354
def de:Int:=80313123368
def dH:=-12198102637
def dI:=-98135538919
def dJ:Int:=10510168296
def dK:Int:=111896861774
def dL:Int:=12145420767
def dM:Int:=12198102637
def dN:Int:=12311485414
def dO:Int:=14229470200
def dP:Int:=14638132735
def dQ:Int:=155420369
def dR:Int:=160626246736
def dS:Int:=169727619570
def dT:Int:=1751694716
def dU:Int:=19274936630
def dV:Int:=198221100264
def dW:Int:=21154575746
def dX:Int:=229446291327
def dY:Int:=23255631124
def dZ:Int:=23773935570
def e0:Int:=24074764014
def e1:Int:=251746320684
def e2:Int:=264853462020
def e3:Int:=26781358812
def e4:Int:=28180898224
def e5:Int:=304537295440
def e6:Int:=308139834840
def e7:Int:=31078436054
def e8:Int:=31708614150
def e9:Int:=3477506258
def ea:Int:=359279744132
def eb:Int:=36043029998
def ec:Int:=3730088856
def ed:Int:=37300888560
def ee:Int:=37440374716
def ef:Int:=37925428910
def eg:Int:=37931264818
def eh:Int:=39690386906
def ei:Int:=41233382346
def ej:Int:=436301989
def ek:Int:=4746752384
def el:Int:=4818782159
def em:Int:=519903590808
def en:Int:=5255084148
def eo:Int:=60907459088
def ep:Int:=630376258
def er:Int:=6496720800
def es:Int:=65585923202
def et:Int:=69739292438
def eu:Int:=7231751988
def ev:Int:=7460177712
def ew:Int:=8379705756
def ey:Int:=91078430054
def ez:Int:=9325222140
def eY:=-44607063145
def eZ:=-89214126290
def f0:Int:=110636173262
def f1:Int:=115862533832
def f2:Int:=120360337944
def f3:Int:=128958228740
def f4:Int:=138007397608
def f5:Int:=167495512492
def f6:Int:=363271684782
def f7:Int:=687735723564
@[reducible] def c0:List FQ.C:=[p [f8,f9] [1,1],p [f9,f8] [1,1],p [fY,gg] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eR,eT,gD] [4,1,1],p [eR,eT,gE] [4,1,1],p [eR,eT,gF] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [gH,fv] [1,1],p [fw,fx] [1,1],p [fc,fd] [1,1],p [fd,fc] [1,1]]
@[reducible] def c3:List FQ.C:=[p [d,fC,fF,fM,fT] [4,4,4,1,4],p [du,z,g7,gc,gd,gf] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [d,z,cX,bV,dD,eL,eM,gh,eN] [1,51,43,2,2,1,4,-1,1],p [d,z,cX,bV,dD,eL,eM,gi,eN] [1,51,43,2,2,1,4,-1,1],p [d,z,cX,bV,dD,eL,eM,gj,eN] [1,51,43,2,2,1,4,1,1],p [d,eO,f,bV,eP,dE,eQ,eS,gk] [14,6,1,2,2,2,5,-1,1],p [d,eO,f,bV,eP,dE,eQ,eS,gl] [14,6,1,2,2,2,5,-1,1],p [d,eO,f,bV,eP,dE,eS,fo,gm] [56,24,4,8,8,8,-4,-1,20]]
@[reducible] def c5:List FQ.C:=[p [du,z,f,bV,gn,go,gp,gq,gr,gs] [8,8,4,4,12,2,-6,1,10,8],p [du,z,cX,bV,dD,dE,eQ,gu,fo,gv] [4,8,2,2,2,4,2,-2,1,2],p [du,z,cX,gw,gx,gy,gz,gA,gB,gC] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c6:List FQ.C:=[p [g,b,d,i,w,t,b5,dF,b1,o,cu,fp,j,bm] [1,cI,9864318586,100,b0,dT,5362490184,9864342586,5362506185,bu,16001,-5409179737,cZ,cY],p [g,b,d,w,t,b5,dF,b1,o,cu,fp,j,b2,dG] [1,cI,9864318586,b0,dT,5362490184,9864342586,5362506185,bu,16001,-5409179737,cZ,100,cY],p [g,b,h,f,ba,e,fq,bb,b1,bj,r,q,b2,dG] [6,bd,b8,2469812666,16524336638,36381360516,bo,132426635004,d4,132426731010,-20547423127,55711903068,b6,b7],p [g,b,h,d,i,w,e,bl,eU,bb,eV,cu,fr,gG] [12,cp,bY,352393841844,1200,ev,cA,37230487856,103451216224,298372093032,12198691556,182722377264,58365484047,cl],p [g,b,h,d,w,e,bl,eU,bb,eV,cu,fr,b2,dG] [12,cp,bY,352393841844,ev,cA,37230487856,103451216224,298372093032,12198691556,182722377264,58365484047,1200,cl],p [g,bj,b,h,bn,d,fs,i,w,e,eW,bx,q,gI] [1,9,cI,cZ,9637476314,19728677173,9637492306,100,b0,7613432386,cY,29999997000,5861737670,b4],p [g,b,h,d,i,w,t,eV,cu,ft,eW,fu,bW,gJ] [4,2587176400,4322533740,18007249604,400,d7,7006778864,38549969260,eo,15226864781,4228296568,42900049480,eo,99457364344]]
@[reducible] def c7:List FQ.C:=[p [g,b,h,f,ba,i,V,e,fq,bb,b1,r,q,x,eX] [12,cp,bY,4939625332,33048673276,1200,e2,72762721032,d7,264853270008,33518823024,-107308211759,111423806136,cl,e2],p [g,b,h,c,d,f,y,i,e,o,r,q,x,eA,bB] [2,J,D,9955598398,cq,40718122860,bz,A,b4,cG,be,bc,B,b0,b3],p [g,b,h,c,f,ba,y,i,V,e,o,r,q,x,eB] [2,J,D,eg,46021834786,bt,co,A,b3,b4,cG,be,bc,B,b0],p [g,b,h,c,f,i,V,t,b5,b1,o,r,x,df,cg] [20,12935882000,21612668700,133467643560,288500104960,2000,115205266860,35033894320,161938943560,233238119500,211011902980,eZ,21141482840,2651855963,3564958797],p [g,b,h,c,f,ba,y,i,e,o,r,q,x,cr,ch] [2,J,D,19280820538,dW,bt,8694877884,A,b4,ef,be,bc,B,ez,b0],p [g,b,h,c,f,ba,i,V,t,b5,b1,o,r,x,cK] [6,bd,b8,62168243606,134283438822,bM,b6,d1,dJ,d4,cf,95125842450,bF,b7,cn],p [g,b,h,c,f,ba,y,i,V,e,o,r,q,x,eC] [6,bd,b8,20541573054,51030097718,bM,cf,b6,b3,bp,107559471970,bF,br,b7,dQ],p [g,b,h,c,d,y,i,e,o,bj,r,q,x,eD,bB] [2,J,D,17572203388,cq,bz,A,b4,36216811760,20359061430,be,bc,B,b0,b3],p [g,b,h,c,ba,y,i,V,e,o,bj,r,q,x,eB] [2,J,D,14920347425,bt,co,A,b3,b4,33564955797,23010917393,be,bc,B,b0],p [g,b,h,y,i,V,e,b1,o,r,q,x,eE,df,cg] [20,12935882000,21612668700,144250052480,2000,115205266860,63280580700,88988067020,211011902980,eZ,28246686380,21141482840,10782408920,2651855963,3564958797],p [g,b,h,c,f,y,i,e,o,r,q,x,cr,bQ,ch] [20,12935882000,21612668700,20437567785,52434399680,219541576990,2000,bL,326217169840,eZ,117234753400,21141482840,13696542510,2651855963,3564958797],p [g,b,h,c,f,ba,y,i,V,e,o,r,q,x,cK] [6,bd,b8,8107943534,26162838678,bM,cf,b6,d1,bp,95125842450,bF,br,b7,cn],p [g,b,h,c,d,f,y,i,e,o,r,q,x,fa,bB] [2,J,D,ep,cq,3417234300,cc,A,b4,e8,be,bc,B,b0,b3],p [g,b,h,ba,y,i,V,e,o,r,q,x,eE,df,cg] [100,64679410000,108063343500,177976134040,988214463460,10000,398050200260,761343238600,1411011782980,-446070631450,586173767000,105707414200,142900111620,4360473113,26723600687],p [g,b,h,d,f,y,i,e,o,r,q,x,bQ,eE,dg] [2,J,D,cq,3417234300,24236914784,A,b4,e8,be,bc,B,cn,923827432,cn],p [g,b,h,c,f,y,i,e,o,r,q,x,bQ,dh,bB] [260,168166466000,280964693100,113714625510,166039958360,3652027978720,26000,1979492420360,3983019589180,-1159783641770,1524051794200,274839276920,e9,12890180937,619932425220]]
@[reducible] def c8:List FQ.C:=[p [g,b,h,c,f,y,i,e,o,r,q,x,bQ,di,bB] [560,362204696000,605154723600,463065332340,1468163191040,7627933844560,56000,4263522136160,9134080755520,-2497995536120,3282573095200,591961519520,19388642036,12890180937,0xff7a2e0c00],p [g,b,h,c,f,ba,y,i,V,e,o,r,q,x,cg] [2,J,D,ep,8720946226,bt,bz,A,b3,b4,e8,be,bc,B,b0],p [g,b,h,c,d,f,y,i,e,o,r,q,x,dj,eD] [2,J,D,eg,cq,40718122860,co,A,b4,cG,be,bc,B,b3,b0],p [g,b,h,c,d,f,y,i,e,o,r,q,x,dj,fa] [2,J,D,ep,cq,3417234300,bz,A,b4,e8,be,bc,B,b3,b0],p [g,b,h,d,f,y,eF,i,e,o,r,q,x,bQ,dg] [250,161698525000,270158358750,40231659690,574966676620,2900278507520,55429645920,25000,1903358096500,4037482963310,-1115176578625,1465434417500,264268535500,eg,39778919682],p [g,b,h,c,f,y,i,e,o,r,q,x,bQ,dj,dh] [260,168166466000,280964693100,113714625510,166039958360,2412163128280,26000,1979492420360,3983019589180,-1159783641770,1524051794200,274839276920,e9,619932425220,12890180937],p [g,b,h,c,f,y,i,e,o,r,q,x,cr,dj,di] [6,bd,b8,10847252036,15730319904,49213139563,b6,bp,97865150952,bF,br,b7,4847160509,bM,dQ],p [g,b,h,f,y,i,cL,e,bb,o,r,q,x,cr,eG] [2,J,D,dW,5303743928,A,3391133956,b4,bt,ef,be,bc,B,ez,b0],p [g,b,h,c,d,f,y,i,e,o,r,q,x,eD,bB] [2,J,D,eg,cq,40718122860,bz,A,b4,cG,be,bc,B,b0,b3],p [g,b,h,c,i,V,t,b5,bb,b1,o,bj,r,x,cg] [2,J,D,1573615071,A,b3,bN,co,bt,bz,9328041013,22380573137,be,B,b0],p [g,b,h,c,i,t,b5,bb,b1,o,bj,r,x,bR,ch] [22,dO,dZ,60827469101,2200,38537283752,61451175544,eh,dV,111933673283,286595600447,dI,dY,bf,cF],p [g,b,h,c,i,V,t,b5,bb,b1,o,bj,r,x,cK] [6,bd,b8,10937659973,b6,d1,dJ,d4,bM,cf,27984123039,67141719411,bF,b7,cn],p [g,b,h,c,i,V,t,b5,bb,b1,o,bj,r,x,eC] [6,bd,b8,10937659973,b6,b3,dJ,d4,bM,cf,27984123039,79575348931,bF,b7,dQ],p [g,b,h,c,i,V,e,bb,b1,o,bj,r,q,x,eB] [2,J,D,20224059351,A,b3,9640394268,bt,co,27978485293,28597387897,be,6137004836,B,b0],p [g,b,h,c,y,i,V,e,bb,o,r,q,x,df,cg] [100,64679410000,108063343500,35076022420,988214463460,10000,398050200260,761343238600,177976134040,1411011782980,-446070631450,586173767000,105707414200,4360473113,26723600687],p [g,b,h,c,f,ba,y,i,e,o,r,q,x,bR,ch] [22,dO,dZ,109511582378,176749000366,eh,dV,2200,f5,398529273730,dI,f3,dY,bf,cF]]
@[reducible] def c9:List FQ.C:=[p [g,b,h,c,f,y,i,V,e,bb,o,r,q,x,cK] [6,bd,b8,24019079312,26162838678,cf,b6,d1,bp,bM,95125842450,bF,br,b7,cn],p [g,b,h,c,f,y,i,V,e,bb,o,r,q,x,eC] [6,bd,b8,36452708832,51030097718,cf,b6,b3,bp,bM,107559471970,bF,br,b7,dQ],p [g,b,h,c,ba,y,i,e,o,bj,r,q,x,bR,dg] [22,dO,dZ,21137082195,eh,dV,2200,f5,310154773547,88374500183,dI,f3,dY,bf,cF],p [g,b,h,c,f,y,i,e,o,r,q,x,bR,dh,bB] [500,323397050000,540316717500,298932116550,297907573720,7087330843840,50000,3806716193000,7648953036860,-2230353157250,2930868835000,528537071000,e9,25323810457,1291152918920],p [g,b,h,c,ba,y,i,e,o,bj,r,q,x,bR,ch] [22,dO,dZ,21137082195,eh,dV,2200,f5,310154773547,88374500183,dI,f3,dY,bf,cF],p [g,b,h,f,ba,y,i,V,e,o,bj,r,q,x,cK] [6,bd,b8,9946951610,bM,cf,b6,d1,bp,87017898916,8107943534,bF,br,b7,cn],p [g,b,h,c,f,y,i,e,o,r,q,x,bR,di,bB] [1040,672665864000,1123858772400,1330845495220,2726588783360,0xd2fb44d1610,104000,7917969681440,0xf6d930b1fc0,-4639134567080,6096207176800,0xfff6ca35e0,19388642036,25323810457,2564043781160],p [g,b,h,c,i,t,b5,bb,b1,o,bj,r,x,ci,ch] [10,bI,bH,28072723325,1000,d5,27932352520,26518559630,90100500120,46640205065,142986939485,eY,bG,932522214,2175885166],p [g,b,h,f,ba,y,i,V,e,o,bj,r,q,x,cg] [2,J,D,7460193710,bt,bz,A,b3,b4,31078237892,ep,be,bc,B,b0],p [g,b,h,c,f,ba,y,i,e,o,r,q,x,ci,ch] [10,bI,bH,54440603060,105772878730,26518559630,90100500120,1000,76134323860,189627144550,eY,58617376700,bG,932522214,2175885166],p [g,b,h,c,f,ba,y,i,e,o,r,q,x,ci,dg] [10,bI,bH,54440603060,105772878730,26518559630,90100500120,1000,76134323860,189627144550,eY,58617376700,bG,932522214,2175885166],p [g,b,h,c,f,y,i,e,o,r,q,x,ci,dh,bB] [380,245781758000,410640705300,206323371030,231973766040,5439229536440,38000,2893104306680,5815986313020,-1695068399510,2227460314600,401688173960,e9,19106995697,0xea9fea1714],p [g,b,h,c,f,y,i,e,o,r,q,x,ci,di,bB] [800,517435280000,864506748000,896955413780,2097375987200,0xa6a255b4840,80000,6090745908800,0xbde22575380,-3568565051600,4689390136000,845659313600,19388642036,19106995697,2121484770400],p [g,b,h,i,dk,cL,dF,b1,o,fb,bj,r,bx,cs,x] [2,J,D,A,bO,3540589040,13144015508,4275620228,24021705012,ek,42720803458,dH,3405343520,bP,B],p [g,b,h,dk,cL,dF,b1,o,fb,bj,r,bx,cs,b2,dG] [2,J,D,bO,3540589040,13144015508,4275620228,24021705012,ek,42720803458,dH,3405343520,bP,A,B],p [g,b,h,c,d,f,y,i,dk,dl,cj,o,bJ,cs,bi] [2,J,D,31254083450,9416516102,97218784860,7739220602,A,bO,ek,3727499406,76236013238,dH,bP,B]]
@[reducible] def c10:List FQ.C:=[p [g,b,h,c,d,f,y,i,dl,cj,o,bJ,bS,cs,bi] [2,J,D,34439218598,8681484914,104569096740,4064064662,A,b3,1522405842,79176137990,-12688123429,122505198,bP,B],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bJ,bS,eX,bi] [12,cp,bY,34059099656,37334715036,1200,227552573460,cA,33518823024,143758763712,108120600144,-107308211759,d7,e2,cl],p [g,b,h,c,f,ba,i,V,e,b1,o,bJ,q,eA,bi] [2,J,D,15542068902,57194775794,bt,A,b3,9640394268,co,cG,be,6137004836,b0,B],p [g,b,h,bn,d,f,i,V,t,b5,b1,o,bJ,bQ,bi] [2,J,D,9325190138,7129917594,14590175308,A,ca,bN,cc,cc,6841355110,be,b0,B],p [g,b,h,f,y,i,cL,e,bb,o,bJ,q,cr,eG,bi] [2,J,D,dW,5303743928,A,3391133956,b4,bt,ef,be,bc,ez,b0,B],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bJ,bS,bR,bi] [60,cE,dc,148224376445,583953768210,6000,0xea12b40a62,cv,167594115120,718793818560,540603000720,-249616474940,3605180786,13242673101,cH],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bJ,bS,ci,bi] [16,10348705600,17290134960,38055092263,138064107388,1600,303403431280,28027115456,44691764032,191678351616,144160800192,-69507209562,372818294,4414224367,16913186272],p [g,b,h,c,d,f,y,eF,i,dk,cj,o,bK,cs,bi] [2,J,D,31254083450,2296387526,92472032476,619092026,ek,A,bO,10847627982,76236013238,dM,bP,B],p [g,b,h,c,d,f,eF,i,dl,cj,o,bK,bS,cs,bi] [6,bd,b8,103317655794,13852260756,305579160896,8128129324,b6,10522314956,d4,237528413970,38064370287,bO,2627542074,b7],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bK,bS,eX,bi] [12,cp,bY,34059099656,37334715036,1200,227552573460,cA,33518823024,143758763712,108120600144,107308211759,d7,e2,cl],p [g,b,h,c,f,ba,i,V,e,b1,o,bK,q,eA,bi] [2,J,D,15542068902,57194775794,bt,A,b3,9640394268,co,cG,8921412629,6137004836,b0,B],p [g,b,h,bn,d,f,i,V,t,b5,b1,o,bK,bQ,bi] [2,J,D,9325190138,7129917594,14590175308,A,ca,bN,cc,cc,6841355110,8921412629,b0,B],p [g,b,h,f,ba,y,i,cL,e,o,bK,q,cr,eG,bi] [2,J,D,dW,bt,32002,A,8694845882,b4,ef,8921412629,bc,ez,b0,B],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bK,bS,bR,bi] [60,cE,dc,148224376445,583953768210,6000,0xea12b40a62,cv,167594115120,718793818560,540603000720,249616474940,3605180786,13242673101,cH],p [g,b,h,bn,d,i,V,t,b5,bb,b1,bK,bS,ci,bi] [16,10348705600,17290134960,38055092263,138064107388,1600,303403431280,28027115456,44691764032,191678351616,144160800192,69507209562,372818294,4414224367,16913186272],p [g,b,h,bn,d,i,w,dl,eU,cu,ft,eW,bx,dm,fy] [340,219909994000,367415367900,8342088520100,636316623220,34000,189014212012,111787449140,4618196776780,4729984225920,1294283506385,359405208280,0x92cd843c46c,193141386536,22357489828]]
@[reducible] def c11:List FQ.C:=[p [l,I,d,fs,z,U,j,w,t,b5,bl,bC,b2,N,cM,fe] [1,cZ,9637476306,9637492288,9,9,100,b0,dT,9637468278,24864333050,cI,20435551069,5135663914,15226864781,cY],p [l,I,d,z,U,j,w,t,e,bl,bC,b2,N,r,cM,b9] [3,ce,dU,bu,bu,300,bf,ej,el,eb,cz,80581637783,cw,dd,bA,cd],p [l,I,d,z,U,j,w,t,e,bl,N,r,cM,dn,bT,b9] [3,ce,dU,bu,bu,300,bf,ej,el,eb,cw,dd,bA,80581637783,-1940382300,cd],p [l,I,d,z,U,j,w,t,e,bl,N,r,cM,cN,cO,b9] [3,ce,dU,bu,bu,300,bf,ej,el,eb,cw,dd,bA,-79934843683,cI,cd],p [l,I,d,z,U,j,w,t,e,bl,N,r,cM,eH,eI,b9] [3,ce,dU,bu,bu,300,bf,ej,el,eb,cw,dd,bA,78641255483,cz,cd],p [l,d,z,j,w,e,bl,bC,b2,N,fz,dp,dq,fA,bm,b9] [8,226941652144,cy,800,cF,14013557728,93787802720,5174352800,52192536044,69112234760,cy,132337963988,8751938818,1180899161,8645067480,8456593136],p [l,b,c,d,y,z,U,j,w,t,cj,bD,eJ,bg,fB,ff] [3,cz,cw,36345734361,6752778603,cJ,cJ,300,bf,en,22840297158,1523698708,25725010870,31994917779,ce,cd],p [l,b,I,c,d,z,U,j,w,N,bg,cP,ck,fg,bW,dm] [3,cz,ce,19275056633,110636053259,bu,bu,300,bf,51450021740,31994917779,dd,cd,bA,bp,en]]
@[reducible] def c12:List FQ.C:=[p [l,I,c,d,f,bh,z,U,j,w,t,W,bC,b2,fD,cQ,fe] [30,cD,d3,d8,de,d6,bs,bs,3000,ca,da,bL,19403823000,f6,31224355911,d9,cC],p [l,I,c,d,f,bh,z,U,j,w,t,W,bC,b2,r,cQ,b9] [30,cD,d3,d8,de,d6,bs,bs,3000,ca,da,bL,19403823000,f6,db,d9,cC],p [l,I,c,d,f,bh,z,U,j,w,t,W,r,cQ,dn,bT,b9] [30,cD,d3,d8,de,d6,bs,bs,3000,ca,da,bL,db,d9,f6,-19403823000,cC],p [l,I,c,d,f,bh,z,U,j,w,t,W,r,cQ,cN,cO,b9] [30,cD,d3,d8,de,d6,bs,bs,3000,ca,da,bL,db,d9,-356803743782,bI,cC],p [l,I,c,d,f,bh,z,U,j,w,t,W,r,cQ,eH,eI,b9] [30,cD,d3,d8,de,d6,bs,bs,3000,ca,da,bL,db,d9,343867861782,19403823000,cC],p [l,I,d,j,t,bU,b5,bl,W,bC,N,dp,dq,eK,bK,b9] [2,D,37146698994,A,bN,bo,15074378830,41798019518,bo,J,16958611530,20036356986,5443920750,34195340054,5191323773,B],p [l,I,d,j,t,bU,b5,bl,W,bC,N,dp,dq,eK,fE,b9] [2,D,37146698994,A,bN,bo,15074378830,41798019518,bo,J,16958611530,20036356986,5443920750,34195340054,5191323773,B],p [l,I,d,j,t,bU,b5,bl,W,bC,N,dp,dq,eK,cR,b9] [2,D,37146698994,A,bN,bo,15074378830,41798019518,bo,J,16958611530,20036356986,5443920750,34195340054,5191323773,B],p [l,b,d,z,U,j,w,t,e,bl,b2,N,bD,bm,dr,fG,ck] [6,bd,38549873260,cx,cx,b6,ec,872603978,9637564318,72086059996,157282510966,30813983484,3047397416,b8,bA,bA,b7],p [l,b,d,z,U,j,w,t,e,bl,b2,N,bD,ds,dr,fH,bE] [6,bd,38549873260,cx,cx,b6,ec,872603978,9637564318,72086059996,157282510966,30813983484,3047397416,b8,bA,bA,b7],p [l,b,d,z,U,j,w,t,e,bl,N,bD,bg,ds,dr,fI,bE] [6,bd,38549873260,cx,cx,b6,ec,872603978,9637564318,72086059996,30813983484,3047397416,63989835558,b8,bA,bA,b7],p [l,c,d,z,U,j,w,e,cj,bC,N,bD,eJ,fJ,dn,fK,dr] [3,1085336616,36753783321,cJ,cJ,300,bf,en,17585213010,cz,14321655126,1523698708,18564183307,ce,8282845149,cd,9584345157],p [l,b,f,z,U,j,w,e,W,b2,N,cS,fL,M,bJ,bm,b9] [6,bd,207011096418,125739143842,12268189766,b6,ec,dJ,23446950680,96375019878,87549460522,56735477038,69003618804,-80182427718,26388039795,b8,b7],p [l,b,I,ba,bh,j,w,e,W,b2,N,M,cP,ck,fN,fO] [12,cp,bY,251478095672,44467287272,1200,ev,cA,46893901360,54742706148,61627966968,-91361188632,35525186889,cl,bs,665500096496],p [l,b,I,c,d,j,w,t,N,M,bg,cP,ck,fg,bW,fP] [2,J,D,19275032632,118732332976,A,bo,bN,59999994000,cy,59879914446,-2704597869,B,bq,cc,cy],p [l,b,I,c,d,z,U,j,w,t,b2,N,M,cP,ck,bW,fQ] [10,bI,bH,27371464356,110635773252,bq,bq,1000,b3,d5,d0,23985174784,bX,cb,bG,bL,f0]]
@[reducible] def c13:List FQ.C:=[p [l,b,I,c,d,z,U,j,w,fh,bl,b2,M,cP,ck,dm,fi] [10,bI,bH,51356639140,86650598468,bq,bq,1000,b3,128283472936,23985174784,d0,bX,cb,bG,d5,f0],p [l,b,c,d,f,z,j,w,t,e,W,b2,cS,M,fR,bm,bv] [10,bI,f2,17646899664,17647299674,f4,1000,b3,3831334987,13685612173,41632474458,d0,bq,bX,cb,bH,bG],p [l,b,I,f,z,U,j,w,t,b5,W,b2,N,M,cT,bE,fS] [2,J,D,92004905074,23001222268,23001222268,A,bo,bN,118732316978,49728682174,78127419162,10271327828,-49728682174,8796013265,B,46002412536],p [l,b,I,c,d,j,w,t,M,bg,cT,bE,fj,bx,bW,fU] [2,J,D,10271327828,58732338976,A,bo,bN,cy,59879914446,-2704597869,B,bq,59999994000,cc,cy],p [l,b,I,f,z,U,j,w,t,b2,N,M,bE,fj,bW,fk,fV] [1,cI,cZ,21138111450,11500611134,11500611134,100,b0,dT,3879656521,5135663914,-7272314557,cY,12182846792,b4,7272314557,17592026530],p [l,b,I,c,d,j,w,t,b2,M,cT,bE,bx,bW,fk,fW] [4,2587176400,4322533740,20542655656,117464677952,400,d7,7006778864,18247568716,-30453729544,11841728963,4228296568,119999988000,eo,cc,bq],p [l,b,I,c,d,z,U,j,w,fh,b2,M,cT,bE,bx,dm,fi] [10,bI,bH,51356639140,86650598468,bq,bq,1000,b3,bL,d0,bX,cb,bG,23985174784,d5,f0],p [l,b,I,d,z,U,j,w,t,b2,N,M,cT,bE,fu,fX,bW] [10,bI,bH,138007237608,bq,bq,1000,b3,d5,d0,51356639140,bX,cb,bG,-27371464356,bX,bL],p [l,b,c,d,j,bU,W,N,bk,M,bw,bg,cU,bm,dt,cV] [2,J,dN,ee,A,bO,eu,e3,e0,et,er,64509474006,dH,D,bP,B],p [l,b,bh,j,e,b2,bk,M,bw,cU,bm,q,fl,cV,fZ,g0] [8,5174352800,157829417384,800,eo,65454225678,24524109681,-26338783849,45520417877,-10818391476,8645067480,46893901360,57918304492,8456593136,181446029977,cF],p [l,b,d,j,e,N,M,bg,cU,bm,q,dv,fl,dw,cV,g1] [2,J,68840286373,A,b4,52072852463,25179529215,71689003616,be,D,bc,11035572918,7927141537,b0,B,36982814479],p [l,b,bn,bh,j,e,bk,M,bg,cU,bm,q,dx,dy,bx,cV] [6,bd,dP,ew,b6,bp,es,dS,d2,bF,b8,br,dL,bf,dX,b7],p [l,b,c,f,j,e,N,bk,M,bg,cU,bm,q,dz,dA,cV] [2,J,e4,e7,A,b4,ey,ei,dK,80190139350,-15138227389,D,bc,bz,bo,B],p [l,b,I,c,d,j,bU,W,N,bk,M,bw,bg,cR,dt,b9] [2,J,D,dN,ee,A,bO,eu,e3,e0,et,er,64509474006,dM,bP,B],p [l,b,I,c,d,f,j,e,M,bw,bg,cR,q,dv,dw,b9] [6,bd,b8,10908654598,23899521994,f1,b6,bp,38555773166,73965628958,d2,cB,br,19905328886,bf,b7],p [l,b,I,bn,bh,j,e,bk,M,bg,cR,q,dx,dy,bx,b9] [6,bd,b8,dP,ew,b6,bp,es,dS,d2,cB,br,dL,bf,dX,b7]]
@[reducible] def c14:List FQ.C:=[p [l,b,I,c,f,j,e,N,bk,M,bg,cR,q,dz,dA,b9] [2,J,D,e4,e7,A,b4,ey,ei,dK,80190139350,15138227389,bc,bz,bo,B],p [l,b,I,c,d,j,bU,W,N,bk,M,bw,bg,dB,dt,b9] [2,J,D,dN,ee,A,bO,eu,e3,e0,et,er,64509474006,dM,bP,B],p [l,b,I,c,d,f,j,e,M,bw,bg,dB,q,dv,dw,b9] [6,bd,b8,10908654598,23899521994,f1,b6,bp,38555773166,73965628958,d2,cB,br,19905328886,bf,b7],p [l,b,I,bn,bh,j,e,bk,M,bg,dB,q,dx,dy,bx,b9] [6,bd,b8,dP,ew,b6,bp,es,dS,d2,cB,br,dL,bf,dX,b7],p [l,b,I,c,f,j,e,N,bk,M,bg,dB,q,dz,dA,b9] [2,J,D,e4,e7,A,b4,ey,ei,dK,80190139350,15138227389,bc,bz,bo,B],p [l,I,c,d,f,z,j,w,t,e,W,cS,M,ct,bT,bv,g2] [10,bH,f2,17646899664,17647299674,f4,1000,b3,3831334987,13685612173,41632474458,bq,bX,-121090561594,-6467941000,bG,cb],p [l,c,d,f,z,j,w,t,e,W,cS,M,ct,bT,bv,g3,bm] [10,f2,17646899664,17647299674,f4,1000,b3,3831334987,13685612173,41632474458,bq,bX,-121090561594,-6467941000,bG,cb,bH],p [l,I,c,d,j,bU,W,N,bk,M,bw,ct,bT,bv,dC,dt] [2,D,dN,ee,A,bO,eu,e3,e0,et,er,63215885806,-1293588200,B,dM,bP],p [l,I,c,d,f,j,e,M,bw,ct,bT,bv,dC,q,dv,dw] [6,b8,10908654598,23899521994,f1,b6,bp,38555773166,73965628958,137220617290,-3880764600,b7,cB,br,19905328886,bf],p [l,I,bn,bh,j,e,bk,M,ct,bT,bv,dC,q,dx,dy,bx] [6,b8,dP,ew,b6,bp,es,dS,137220617290,-3880764600,b7,cB,br,dL,bf,dX],p [l,I,c,f,j,e,N,bk,M,ct,bT,bv,dC,q,dz,dA] [2,D,e4,e7,A,b4,ey,ei,dK,78896551150,-1293588200,B,15138227389,bc,bz,bo],p [l,I,c,d,f,z,j,w,t,e,W,cS,M,cN,cO,bv,g4] [30,cD,361081013832,52940698992,52941899022,414022192824,3000,ca,11494004961,41056836519,124897423374,bs,-331908519786,-356803743782,bI,cC,db],p [l,c,d,j,w,t,e,W,bk,M,bw,cN,cO,bv,g5,bm] [42,322891442518,643159668738,4200,26110621992,31974176652,41597001420,185444772528,107193558130,136135901862,268638775368,273316185310,9055117400,44397113964,-56796555249,45386604270],p [l,I,c,bh,j,t,bU,W,N,bk,M,bw,cN,cO,bv,g6] [42,45386604270,8661638216,11173353330,4200,73571178072,26110621992,213176106808,492391142536,259244274372,579493984970,138608156164,551829486558,9055117400,44397113964,109017799233],p [l,I,c,d,f,bh,z,U,j,w,t,W,M,bw,eH,eI,bv] [3,ce,cw,42778267586,41597488428,1180899161,cJ,cJ,300,bf,en,b4,-16407763933,cb,820610087,cz,cd]]
@[reducible] def c15:List FQ.C:=[p [l,b,c,d,f,bh,z,U,j,w,t,W,b2,bD,bm,cW,g8,ck] [60,cE,e6,em,dR,ea,bZ,bZ,6000,ed,cv,e5,f7,e1,dc,cm,cm,cH],p [l,b,c,d,f,bh,z,U,j,w,t,W,b2,bD,ds,cW,g9,bE] [60,cE,e6,em,dR,ea,bZ,bZ,6000,ed,cv,e5,f7,e1,dc,cm,cm,cH],p [l,b,c,d,f,bh,z,U,j,w,t,W,b2,bD,ds,cW,ga,bE] [60,cE,e6,em,dR,ea,bZ,bZ,6000,ed,cv,e5,f7,e1,dc,cm,cm,cH],p [l,b,c,d,bh,z,U,j,w,e,W,cj,bD,eJ,fm,bg,cW,ff] [12,cp,61627966968,117412084563,49950927942,32455174428,32455174428,1200,ev,cA,1919476938,67461636633,23384929792,67360035091,bY,24238861356,bY,cl],p [l,c,d,f,bh,z,U,j,w,t,W,bC,bD,bm,fm,dn,gb,cW] [60,e6,em,dR,ea,bZ,bZ,6000,ed,cv,e5,cE,e1,25732643247,39105362853,726543369564,cH,cm]]
end _F657_6
private theorem _k113:FQ.allOk 1 _F657_6.c0=true:=by decide +kernel
private theorem _k114:FQ.allOk 2 _F657_6.c1=true:=by decide +kernel
private theorem _k115:FQ.allOk 3 _F657_6.c2=true:=by decide +kernel
private theorem _k116:FQ.allOk 6 _F657_6.c3=true:=by decide +kernel
private theorem _k117:FQ.allOk 8 _F657_6.c4=true:=by decide +kernel
private theorem _k118:FQ.allOk 9 _F657_6.c5=true:=by decide +kernel
private theorem _k119:FQ.allOk 14 _F657_6.c6=true:=by decide +kernel
private theorem _k120:FQ.allOk 15 _F657_6.c7=true:=by decide +kernel
private theorem _k121:FQ.allOk 15 _F657_6.c8=true:=by decide +kernel
private theorem _k122:FQ.allOk 15 _F657_6.c9=true:=by decide +kernel
private theorem _k123:FQ.allOk 15 _F657_6.c10=true:=by decide +kernel
private theorem _k124:FQ.allOk 15 _F657_6.c11=true:=by decide +kernel
private theorem _k125:FQ.allOk 16 _F657_6.c12=true:=by decide +kernel
private theorem _k126:FQ.allOk 16 _F657_6.c13=true:=by decide +kernel
private theorem _k127:FQ.allOk 16 _F657_6.c14=true:=by decide +kernel
private theorem _k128:FQ.allOk 17 _F657_6.c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG12863x217

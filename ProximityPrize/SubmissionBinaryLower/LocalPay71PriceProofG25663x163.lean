import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofG25663x163
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F640_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def h7:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def h8:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def h9:=m 4 (a (s v3 v4) v7)
def ha:=a (a (a (a (a (a (a (m 17020467237 (s v0 v1)) (m 19243717980 v1)) (m (-17922038227) v2)) (m 3163826564 v3)) (m 11836189436 (s v4 v5))) (m (-15000000000) v6)) (m (-2543346116) (s v7 v5))) (m 30000000000 v8)
def hb:=s (m 8 v3) (m 4 v7)
def hc:=a (a h7 (k 21)) (m 15 v14)
def hd:=m 2 (k 512)
def he:=a (a h7 (k 31)) (m 15 v14)
def hf:=m 4 (a (s v4 v7) v5)
def hg:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hh:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hi:=m 3 (k 512)
def hj:=s (s (s (a (m 5 (a (a hb v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def hk:=m 5 (k 512)
def hl:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def hm:=m 4 (a (s v0 v1) v2)
def hn:=m (-2) (k 512)
def ho:=s v4 v6
def hp:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hq:=m (-6) (k 512)
def hr:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hs:=m 2 (a (k 170) z1)
def ht:=m 2 v11
def hu:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def eP:=L (k 2) v0
def ed:=L v0 z0
def fI:=L hd v0
def gk:=E v0 (k 512)
def dy:=L (k 512) v0
def eD:=L (m 4 v0) v1
def gB:=L v1 (k 512)
def gH:=L v1 hd
def gS:=L v1 hi
def gY:=L v0 (a z1 (s v0 v1))
def fg:=L (a z1 z1) v0
def fo:=L (s v0 v1) (m 2 z0)
def d:=L z0 v0
def fr:=L v1 (k 686)
def ft:=L (m 4 (a (k 171) z1)) (s v1 (m 2 v0))
def fu:=L (a (k 686) z1) v1
def fw:=L (s v1 (m 2 v0)) (m 4 (k 171))
def fy:=L (a (s v0 (m 2 v1)) z1) v2
def fz:=L v2 (s v0 (m 2 v1))
def fE:=L hd hm
def fJ:=L hm (k 512)
def eX:=E hm hd
def eZ:=L hi hm
def fZ:=E v1 (s (a (m 2 v0) v2) v3)
def g3:=E (m 4 (a (s v4 v3) v1)) hk
def g8:=L (k 3) v2
def gd:=L (a (k 333) z1) v4
def gi:=L v3 (k 360)
def ew:=L v0 z1
def gj:=L (k 512) v1
def gl:=E v2 (s (a (m 2 v1) v3) v4)
def gm:=E (m 4 (a (s v5 v4) v2)) hk
def gn:=L (s v4 v0) (m 2 (k 179))
def go:=E v3 z1
def gp:=L (k 4) (s (m 2 v5) v2)
def b:=L z0 v1
def gq:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gr:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gs:=E v4 z1
def f4:=E v5 z1
def dz:=L (a v2 v1) z1
def cr:=L z0 v3
def ey:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def ez:=L (s (m 2 v5) (m 2 v2)) v6
def eA:=L v5 (a v7 v2)
def gu:=E hf (k 512)
def eB:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gv:=E hf hd
def gw:=L hi hf
def eC:=L (a v1 v0) z1
def e:=L z0 v2
def eE:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dA:=L (k 512) v6
def f5:=L (a v7 z1) v5
def eF:=E v5 (s (a (m 2 v6) v2) v7)
def gx:=E hf (m 0 (k 512))
def gy:=E hf (m 1 (k 512))
def gz:=E hf hi
def gA:=L v7 (k 460)
def f6:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def f7:=L (k 512) v5
def f8:=L (a v2 v0) v6
def f9:=E v4 (s (a (m 2 v5) v7) v8)
def gC:=E (m 4 (a (s v3 v8) v4)) hi
def gD:=L (m 2 (a (k 230) z1)) (s v8 v6)
def fa:=L (k 3) v7
def gE:=L v8 (k 462)
def A:=L z0 v4
def gF:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gG:=L (k 512) v7
def gI:=E v6 (s (a (m 2 v7) v3) v8)
def gJ:=E (m 4 (a (s v5 v8) v6)) hk
def gK:=L (s v8 v0) (m 2 (k 178))
def gL:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def gM:=L (a v3 v0) v7
def gN:=E v5 (s (a (m 2 v6) v1) v8)
def gO:=E (m 4 (a (s v4 v8) v5)) hk
def gP:=L v8 (k 358)
def gQ:=L (m 2 (a (k 178) z1)) (s v8 v7)
def gR:=E (m 4 (a (s v3 v8) v4)) hk
def fb:=L v3 (k 333)
def cj:=L v6 z0
def gT:=L (a v0 v1) z1
def gU:=L (a v0 v1) v2
def fc:=E v3 (s (a (m 2 v4) v5) v6)
def fd:=E v4 (k 512)
def fe:=E (m 4 (a (s v7 v6) v3)) (m 6 (k 512))
def gV:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v2)) (m 15 v2)) (m 42 v0)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v2) v5))) (m 2 v8)
def gW:=L hs (s v6 v2)
def gX:=L v8 (k 1679)
def gZ:=E v1 z1
def h0:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def h1:=L hs (s v6 v0)
def h2:=L (s v8 (m 2 v2)) (m 4 (k 170))
def ff:=L v9 (k 658)
def bm:=L v5 z1
def h3:=L (a v2 v0) v3
def h4:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def h5:=E v7 (s (a (m 2 v5) v6) v4)
def h6:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def fh:=E v5 (k 512)
def fi:=E (m 4 (a (s v8 v4) v7)) (m 6 (k 512))
def fj:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def fk:=L (s v9 (m 2 v1)) (m 4 (k 170))
def fl:=L v10 (k 658)
def fm:=L v8 (k 426)
def f:=T (a (a (a (a (a ha (m 359870434 v9)) (m 538241701 v10)) (m 1365518499 v11)) (m 652571225 v12)) (m 635836545 v13)) z0
def c:=L z0 v8
def j:=L z0 v11
def I:=L z0 v9
def D:=L z0 v10
def be:=L z0 v5
def dd:=L (a v6 v5) (a v4 v0)
def J:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cO:=L z0 (a (a v3 v7) v0)
def eQ:=E (a (s v3 v4) v7) z0
def l:=L z0 v12
def bf:=L z0 v13
def b5:=L (k 512) v11
def bG:=L (m 0 (k 512)) v13
def g:=L (n (k 512)) v12
def i:=L (m 2 v5) v10
def ce:=L (a v2 v5) z1
def cI:=L v5 (a v3 v0)
def b0:=L (a (a v6 v0) v2) z1
def ee:=L (m 2 v2) (a v3 v0)
def eR:=L h9 (n (k 512))
def fp:=L hn v13
def fq:=L h9 hn
def fs:=L (a hq (m 1 h9)) v13
def de:=L (a (a (s (s hb (k 34)) (m 31 v0)) v14) v6) v9
def bv:=L v6 v4
def cP:=L (m 2 v5) (a v4 v0)
def cf:=L (s (m 2 v7) (m 2 v0)) v14
def bj:=L v7 (a v4 v0)
def r:=E h9 (k 512)
def cg:=L (s (a (a (s (m 5 (a (a hb v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def B:=L (m (-3) (k 512)) v13
def bp:=L (s (a (s (m 5 (a (a hb v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bw:=L v6 z1
def b3:=L v14 (a (a (m 2 v4) v0) z1)
def df:=L v3 (s v14 (m 2 v7))
def h:=L z0 v6
def t:=L v10 z0
def dg:=L (s h8 (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bB:=L v14 z1
def ef:=L z0 (a hc hr)
def cQ:=L z0 (a hc hp)
def bq:=L (a v0 v2) z1
def cp:=L (a v4 (m 2 v7)) (m 2 v14)
def cJ:=L z0 (a hc hl)
def eg:=L z0 (a (m 6 hc) hg)
def eS:=L z0 (a (m 12 hc) hh)
def eh:=L z0 (a he hr)
def bX:=L (s h8 (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def ei:=L z0 (a he hp)
def fv:=L z0 (a hc (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def dh:=L z0 (a he hl)
def di:=L z0 (a (m 6 he) hg)
def dj:=L z0 (a (m 12 he) hh)
def dk:=L v14 (m 2 v4)
def fx:=L z0 v14
def dl:=L (s h8 (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def ch:=L (s h8 (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ci:=L (s h8 (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bY:=E h9 hd
def bl:=L hq v13
def bZ:=L hi h9
def o:=T (a (a (a (a (a (a (a ha (m 30000005000 v6)) (m 359870434 v9)) (m 538241701 v10)) (m (-6425298173) v11)) (m 1365518499 v12)) (m 652571225 v13)) (m 635836545 v14)) z0
def U:=L (n (k 512)) v13
def b7:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bH:=L (s v11 (k 512)) v8
def M:=L (a v0 v2) v6
def cR:=L (s ht v0) v4
def bg:=L hq v14
def dm:=L hd v11
def ej:=E v8 v11
def ek:=E v11 hi
def el:=L ht (m 3 v8)
def em:=L (m 4 (k 512)) v11
def en:=L (m 4 (k 512)) v8
def fA:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dn:=L v11 v4
def fB:=L hd h9
def fC:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bI:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b1:=E v11 (k 512)
def fD:=L (m 4 (k 512)) v13
def eT:=L (m 6 (k 512)) v14
def eo:=E h9 hi
def cS:=L (m (-4) (k 512)) v14
def fF:=L (m 2 (a (k 230) z1)) ho
def bJ:=L v5 z0
def eU:=L z1 v5
def eV:=L (k 2) v10
def fG:=L (a (k 462) z1) v4
def cT:=E h9 hk
def ca:=L (m 0 (k 512)) v14
def fH:=L (a (k 358) z1) v4
def fK:=L ho (m 2 (k 179))
def dp:=L v2 z0
def fL:=L (m 2 (a (k 179) z1)) ho
def fM:=L v7 (k 666)
def fN:=L (a (k 666) z1) v7
def bC:=L (a (a (s (s hb (k 34)) (m 31 v0)) v15) v6) v9
def bc:=L (a v2 (m 3 v5)) v15
def eW:=L (a hq (m 1 h9)) v14
def br:=L z0 v15
def fO:=L h9 z0
def cU:=L (a ht v15) (a v7 v4)
def eY:=L (a (k 512) v6) v4
def ep:=L v7 v4
def fP:=L hk h9
def cV:=L (m 7 (k 512)) h9
def dq:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def fQ:=L v15 (k 512)
def dr:=L hd v13
def fR:=L v15 hd
def fS:=L v15 (s (m 4 v11) (k 512))
def fT:=L (s v15 (k 512)) v13
def fU:=L (a hn (m 2 v15)) v14
def ds:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def fV:=L (a v4 z1) v7
def b4:=E v7 (s (a ht v15) v4)
def fW:=L ho (m 2 (k 230))
def fX:=L (a (k 460) z1) v4
def fY:=E h9 (m 4 (k 512))
def dt:=L hn v14
def f0:=L (k 3) v15
def g0:=L (a z0 z1) v6
def g1:=L (a (k 333) z1) v3
def bD:=L (s (a (a (s (m 5 (a (a hb v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def g2:=L (a (k 360) z1) v4
def bK:=G (m 2 (s (m 3 v4) ht)) (a (m 3 (s v15 v0)) v6)
def bE:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bs:=E h9 (m 6 (k 512))
def bt:=L (m (-3) (k 512)) v14
def f1:=L ho (m 2 (k 170))
def er:=L (s v10 (m 2 v5)) (m 4 (k 170))
def du:=L (a (k 426) z1) v3
def cW:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cq:=L hs ho
def f2:=L v3 (k 426)
def g4:=L (s v10 (m 2 v5)) (m 4 (k 171))
def g5:=L (m 4 (a (k 171) z1)) (s v10 (m 2 v5))
def g6:=L ho (m 2 (k 171))
def g7:=L (m 2 (a (k 171) z1)) ho
def dv:=L (s hj (m 20 hu)) (m 2 v9)
def dw:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def g9:=L v9 (k 1679)
def ga:=L (a (k 1679) z1) v9
def es:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def et:=L (s hj (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def eu:=L hu z0
def ev:=L (s (s (a (m 5 (a (a hb v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dx:=L (m 8 (k 512)) h9
def gb:=E v11 hd
def cX:=L (m 4 (s (s (a v15 ht) v7) v4)) v16
def gc:=L v16 (k 512)
def gf:=L v16 hd
def gg:=L v16 hi
def f3:=L (s v16 (k 512)) v13
def gh:=L (a hn (m 2 v16)) v14
def w:Int:=1365518499
def x:Int:=635836545
def y:Int:=652571225
def z:Int:=30000000000
def N:Int:=2223250743
def V:Int:=359870434
def W:Int:=538241701
def b2:Int:=179935217
def b6:Int:=1957713675
def b8:Int:=1614725103
def b9:Int:=1907509635
def ba:Int:=4096555497
def bb:Int:=90000000000
def bd:=-2590308811
def bh:Int:=4646421660
def bi:Int:=4108179959
def bk:Int:=1079611302
def bn:Int:=1642041067
def bo:Int:=6669752229
def bu:Int:=1799352170
def bx:Int:=3097614440
def bz:Int:=5694138980
def bA:Int:=9292843320
def bF:Int:=7197408680
def bL:Int:=120000000000
def bM:Int:=1271673090
def bN:Int:=1305142450
def bO:Int:=15000005000
def bP:Int:=2543346180
def bQ:Int:=2610284900
def bR:Int:=2731036998
def bS:Int:=30937423961
def bT:Int:=4446501486
def bU:Int:=5462073996
def bV:Int:=60000000000
def bW:Int:=8893002972
def cb:Int:=1741327157
def cc:Int:=24649079754
def cd:Int:=3619526088
def ck:Int:=2095434640
def cl:Int:=27878529960
def cm:Int:=4596154029
def cn:Int:=5707172680
def co:Int:=7830854700
def cs:Int:=12376924909
def ct:Int:=14062591039
def cu:Int:=16386221988
def cv:Int:=16503285700
def cw:Int:=1679285132
def cx:Int:=16792851320
def cy:Int:=17082416940
def cz:Int:=19601280801
def cA:Int:=26679008916
def cB:Int:=31291604992
def cC:Int:=33315687570
def cD:Int:=360000000000
def cE:Int:=480716417
def cF:Int:=6286303920
def cG:Int:=719740868
def cH:Int:=7630038540
def cK:Int:=1581913282
def cL:Int:=2402961785
def cM:Int:=33585702640
def cN:Int:=3805164025
def cY:Int:=11105229190
def cZ:Int:=1279762227
def d0:Int:=13127869900
def d1:Int:=180000000000
def d2:Int:=19275894519
def d3:Int:=2699028255
def d4:Int:=3592448540
def d5:Int:=3598704340
def d6:Int:=3815019270
def d7:Int:=3915427350
def d8:Int:=539805651
def d9:Int:=7008982883
def da:Int:=8193110994
def db:Int:=8216359918
def dc:Int:=901240035
def dB:=-10348723644
def dC:=-5180617622
def dD:Int:=11485828833
def dE:Int:=12942953882
def dF:Int:=1353053658
def dG:Int:=14091998065
def dH:Int:=157311103
def dI:Int:=15853521824
def dJ:Int:=15894478135
def dK:Int:=1642057067
def dL:Int:=18992177093
def dM:Int:=1956663273
def dN:Int:=2159222604
def dO:Int:=2559524454
def dP:Int:=25861204881
def dQ:Int:=26462031571
def dR:Int:=2654837722
def dS:Int:=2755126301
def dT:Int:=296066470
def dU:Int:=300413345
def dV:Int:=314622206
def dW:Int:=32291144549
def dX:Int:=32891971239
def dY:Int:=3293368002
def dZ:Int:=38713744080
def e0:Int:=3879044580
def e1:Int:=4141437736
def e2:Int:=49298159508
def e3:Int:=55757059920
def e4:Int:=6364688479
def e5:Int:=6516950089
def e6:Int:=6717140528
def e7:Int:=6882077785
def e8:Int:=7168963969
def e9:Int:=7354719783
def ea:Int:=8636568536
def eb:Int:=9305877020
def ec:Int:=961432834
def eG:=-11550377024
def eH:=-15541852866
def eI:=-15650010283
def eJ:=-25903088110
def eK:=-31083705732
def eL:=-3304441256
def eM:Int:=147221565810
def eN:Int:=300000000000
def eO:Int:=450000000000
@[reducible] def c0:List FQ.C:=[p [eP,ed] [1,1],p [ed,eP] [1,1],p [fI,gk] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dy,eD,gB] [4,1,1],p [dy,eD,gH] [4,1,1],p [dy,eD,gS] [4,1,1],p [gY,fg,fo] [1,1,1],p [d,fr,ft] [2,1,1],p [ed,fu,fw] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [fy,fz] [1,1],p [fE,fJ] [1,1],p [eX,eZ] [1,1],p [eZ,eX] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dy,fZ,g3,g8,gd,gi] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [ew,gj,gl,gm,gn,go,gp] [10,12,-6,1,10,-6,2],p [ew,b,gq,gr,gs,f4] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [d,b,dz,cr,ey,ez,eA,gu,eB] [1,51,43,2,2,1,4,-1,1],p [d,b,dz,cr,ey,ez,eA,gv,eB] [1,51,43,2,2,1,4,-1,1],p [d,b,dz,cr,ey,ez,eA,gw,eB] [1,51,43,2,2,1,4,1,1],p [d,eC,e,cr,eE,dA,f5,eF,gx] [14,6,1,2,2,2,5,-1,1],p [d,eC,e,cr,eE,dA,f5,eF,gy] [14,6,1,2,2,2,5,-1,1],p [d,eC,e,cr,eE,dA,eF,gz,gA] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c6:List FQ.C:=[p [d,b,f6,f7,f8,f9,gC,gD,fa,gE] [14,2,2,12,6,-6,1,6,6,16],p [ew,b,dz,cr,A,gF,gG,gI,gJ,gK] [10,14,6,6,2,2,12,-6,1,10],p [d,b,e,gL,dA,gM,gN,gO,gP,gQ] [14,6,2,2,12,6,-6,1,16,6],p [d,b,f6,f7,f8,f9,gR,fa,fb,cj] [56,8,8,8,24,-4,-1,4,20,24],p [gT,gU,fc,fd,fe,gV,gW,gX,gZ,f4] [2,40,40,80,-10,1,40,2,-42,30]]
@[reducible] def c7:List FQ.C:=[p [d,b,e,fc,fd,fe,h0,h1,h2,ff,bm] [105,48,2,60,120,-10,1,100,4,1,55]]
@[reducible] def c8:List FQ.C:=[p [d,b,h3,h4,h5,h6,fh,fi,fj,fk,fl,fm] [292,16,292,92,316,80,584,-139,8,32,8,236]]
@[reducible] def c9:List FQ.C:=[p [f,c,d,b,j,I,D,be,dd,J,q,cO,eQ,l,bf] [2,bV,10548595341,bT,bR,cG,1076483402,6507660867,12077961773,6507692867,11414345360,32000,-6327621128,bN,bM],p [f,c,d,b,I,D,be,dd,J,q,cO,eQ,l,b5,bG] [2,bV,10548595341,bT,cG,1076483402,6507660867,12077961773,6507692867,11414345360,32000,-6327621128,bN,bR,bM],p [f,c,g,d,b,j,I,i,ce,cI,b0,ee,cO,eR,fp] [3,bb,b6,51061353711,bo,ba,bk,b8,7940412703,16708667051,45000000000,412850989,cl,8877142077,b9],p [f,c,g,d,b,I,i,ce,cI,b0,ee,cO,eR,b5,bG] [3,bb,b6,51061353711,bo,bk,b8,7940412703,16708667051,45000000000,412850989,cl,8877142077,ba,b9],p [f,c,g,d,b,j,I,i,ce,cI,b0,ee,cO,fq,fs] [3,bb,b6,51061353711,bo,ba,bk,b8,7940412703,16708667051,45000000000,412850989,cl,6969632442,b9]]
@[reducible] def c10:List FQ.C:=[p [f,c,g,e,b,j,de,bv,cP,J,q,cf,bj,r,cg,B] [4,bL,bQ,dE,bW,bU,dc,dG,40956311,dI,dQ,d4,dW,dB,W,bP],p [f,c,g,e,b,de,bv,cP,J,q,cf,bj,r,cg,b5,bG] [4,bL,bQ,dE,bW,dc,dG,40956311,dI,dQ,d4,dW,dB,W,bU,bP],p [f,c,g,e,b,j,bv,b0,J,q,cf,bj,r,bp,cg,B] [4,bL,bQ,dL,bW,bU,e7,e8,dJ,dP,bF,dX,eG,dU,W,bP],p [f,c,g,e,b,bv,b0,J,q,cf,bj,r,bp,cg,b5,bG] [4,bL,bQ,dL,bW,e7,e8,dJ,dP,bF,dX,eG,dU,W,bU,bP],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,r,bp,df,B] [3,bb,b6,e5,e0,bo,ba,cC,b8,cF,cz,cy,eI,V,dZ,b9],p [f,c,g,bw,d,b,b3,D,be,b0,J,r,bp,df,b5,bG] [3,bb,b6,e5,e0,bo,cC,b8,cF,cz,cy,eI,V,dZ,ba,b9],p [f,c,g,h,d,e,A,b,j,i,q,r,t,dg,B,bB] [1,z,y,cL,dH,dD,bz,N,w,bh,cv,bd,bi,b2,x,bu],p [f,c,g,h,e,A,b,j,b3,i,b0,q,r,t,B,ef] [1,z,y,12142087617,d0,ck,N,w,bu,bh,bn,cv,bd,bi,x,b2],p [f,c,g,h,A,b,j,b3,i,b0,q,bj,r,t,B,cQ] [1,z,y,180096157,bz,N,w,bu,bh,bn,8139998580,1165878440,bd,bi,x,b2],p [f,c,g,h,e,bq,A,b,j,i,q,r,t,cp,B,cJ] [1,z,y,5101990040,5930461220,bn,2995110725,N,w,bh,cY,bd,bi,d3,x,b2],p [f,c,g,h,e,A,b,j,b3,i,b0,q,r,t,B,eg] [6,d1,d7,11674551922,13990541280,34164833880,13339504458,da,bF,cl,9852246402,55835262120,eH,cc,d6,b2],p [f,c,g,h,e,bq,A,b,j,b3,i,q,r,t,B,eS] [12,cD,co,18039428400,56770717280,19704492804,68329667760,cA,cu,bF,e3,126065341600,eK,e2,cH,b2],p [f,c,g,h,e,bq,A,b,b3,i,q,r,t,dg,b5,bG] [1,z,y,cL,d0,bn,ck,N,bu,bh,cv,bd,bi,b2,w,x],p [f,c,g,h,d,A,b,j,i,q,bj,r,t,B,eh,bB] [2,bV,bN,9514264267,dV,11388277960,bT,bR,bA,21520742567,dD,dC,db,bM,V,d5],p [f,c,g,h,e,bq,A,b,j,b3,i,q,r,t,B,ef] [1,z,y,10500046550,d0,bn,ck,N,w,bu,bh,cv,bd,bi,x,b2],p [f,c,g,e,bq,A,b,j,b3,i,q,r,t,B,cj,cQ] [1,z,y,2331756880,bn,bz,N,w,bu,bh,eb,bd,bi,x,dT,b2]]
@[reducible] def c11:List FQ.C:=[p [f,c,g,e,A,b,j,i,q,r,t,cp,bX,B,cj,cJ] [20,600000000000,13051424500,20086760380,142004267850,44465014860,27310369980,92928433200,189263762460,-51806176220,82163599180,4719333090,bn,12716730900,4692868555,dM],p [f,c,g,h,e,bq,A,b,j,b3,i,q,r,t,B,eg] [6,d1,d7,1822305520,13990541280,9852246402,34164833880,13339504458,da,bF,cl,55835262120,eH,cc,d6,b2],p [f,c,g,d,e,A,b,j,i,q,r,t,B,cj,ei,bB] [1,z,y,dH,689715813,bA,N,w,bh,eb,bd,bi,x,dT,b2,bu],p [f,c,g,bq,A,b,j,b3,i,q,r,t,B,cj,fv,cQ] [5,150000000000,3262856125,5878448455,30802451780,11116253715,6827592495,11328517730,23232108300,41865871340,-12951544055,20540899795,3179182725,6143846110,116587844,783088241],p [f,c,g,d,e,A,b,j,i,q,r,t,bX,B,cj,dh] [2,bV,bN,dV,1379431626,14986982300,bT,bR,bA,18611754040,dC,db,b2,bM,1491809025,b2],p [f,c,g,A,b,j,i,J,q,r,t,bX,B,cj,di,bB] [260,7800000000000,169668518500,2264710282010,578045193180,355034809740,1191539178410,16530453190,2313334516320,-673480290860,0xf4d806ac16,dR,165317501700,85916885280,e9,373833922980],p [f,c,g,e,A,b,j,i,q,r,t,bX,B,cj,dj,bB] [560,0xf478e084000,365439886000,562429290640,4777662141360,1245020416080,764690359440,2601996129600,5299385348880,-1450572934160,2300580777040,12507084124,356068465200,96191317300,e9,669401315040],p [f,c,g,h,d,A,b,j,i,q,bj,r,t,B,dk,eh] [2,bV,bN,9514264267,dV,4190869280,bT,bR,bA,21520742567,dD,dC,db,bM,d5,V],p [f,c,g,d,e,A,b,j,i,J,q,r,t,B,dk,ei] [1,z,y,dH,1281848753,5398072510,N,w,4350355190,dT,eb,bd,3812113489,x,bu,b2],p [f,c,g,e,A,fx,b,j,bv,i,q,r,t,bX,B,dh] [80,2400000000000,52205698000,80347041520,537447264455,9438666180,177860059440,109241479920,40008473125,371713732800,757055049840,-207224704880,328654396720,7040097577,50866923600,e9],p [f,c,g,A,b,j,bv,i,J,q,r,t,bX,B,dk,di] [260,7800000000000,169668518500,1431125550770,578045193180,355034809740,85916885280,1191539178410,16530453190,2313334516320,-673480290860,0xf4d806ac16,dR,165317501700,373833922980,e9],p [f,c,g,h,e,A,b,j,i,q,r,t,cp,B,dk,dj] [12,cD,co,5532344276,12052056228,62076125698,cA,cu,e3,113558257476,eK,e2,6253542062,cH,19704492804,b2],p [f,c,g,bw,d,e,b,b3,D,be,J,q,r,bX,b5,bG] [1,z,y,2699012255,dM,4880585093,N,5398056510,W,bA,bA,2108468340,bd,b2,w,x],p [f,c,g,e,A,b,j,i,b0,J,q,r,t,cp,dl,B] [1,z,y,ea,dK,N,w,dY,bn,dF,cY,bd,dS,d3,b2,x],p [f,c,g,e,A,b,i,b0,J,q,r,t,cp,dl,b5,bG] [1,z,y,ea,dK,N,dY,bn,dF,cY,bd,dS,d3,b2,w,x],p [f,c,g,h,d,e,A,b,j,i,q,r,t,B,eh,bB] [1,z,y,10500046550,dH,dD,bz,N,w,bh,cv,bd,bi,x,b2,bu]]
@[reducible] def c12:List FQ.C:=[p [f,c,g,h,b,j,b3,D,be,b0,J,q,bj,r,B,cQ] [1,z,y,180096157,N,w,bu,W,ck,bn,bz,2445859600,6860017420,bd,x,b2],p [f,c,g,h,b,j,D,be,b0,J,q,bj,r,ch,B,cJ] [1,z,y,1325138447,N,w,W,ck,1151308657,bz,2691225805,7923270975,bd,49073241,x,130861976],p [f,c,g,h,b,j,b3,D,be,b0,J,q,bj,r,B,eg] [6,d1,d7,4679281282,13339504458,da,bF,3229450206,12572607840,9852246402,34164833880,14675157600,41160104520,eH,d6,b2],p [f,c,g,h,b,j,b3,D,be,b0,J,q,bj,r,B,eS] [12,cD,co,9358562564,cA,cu,bF,6458900412,25145215680,19704492804,68329667760,29350315200,96715026400,eK,cH,b2],p [f,c,g,e,A,b,j,bv,i,dd,q,r,t,B,ei,bB] [2,bV,bN,1379431626,17993553700,bT,bR,277510734,9135532217,dV,18611754040,dC,8059048815,bM,V,d5],p [f,c,g,h,b,j,b3,i,b0,J,q,bj,r,t,B,ef] [1,z,y,5578152667,N,w,bu,2550987020,bn,ck,7843916110,8659369590,bd,2012745319,x,b2],p [f,c,g,e,bq,A,b,j,b3,i,b0,q,r,t,B,cQ] [1,z,y,2331756880,1345974597,bz,N,w,bu,bh,dT,eb,bd,bi,x,b2],p [f,c,g,h,e,bq,A,b,j,i,q,r,t,ch,B,cJ] [1,z,y,cL,4458263990,1151308657,bz,N,w,bh,10614496780,bd,bi,49073241,x,130861976],p [f,c,g,h,e,bq,A,b,j,i,q,r,t,ch,B,dh] [1,z,y,cL,4458263990,1151308657,bz,N,w,bh,10614496780,bd,bi,49073241,x,130861976],p [f,c,g,A,b,j,bv,i,J,q,r,t,ch,B,di,bB] [500,0xda475abf000,326285612500,4300265176010,1111625371500,682759249500,95790562040,2283252765490,39958064510,4440551492240,-1295154405500,2014131914990,dR,317918272500,14552128463,794472156280],p [f,c,g,h,e,A,b,j,i,q,r,t,ch,B,dj,bB] [1040,31200000000000,678674074000,125102453740,0xf331bd4230,9087208276080,2312180772720,1420139238960,4832278526400,9841715647920,-2693921163440,4272507157360,12507084124,661270006800,14552128463,1582651868440],p [f,c,g,bw,d,b,b3,D,be,b0,J,r,bp,ch,b5,bG] [15,eO,9788568375,29358605105,77465839020,33348761145,eM,8073625515,31431519600,98006404005,85412084700,-36310161995,508894034,1935687204,20482777485,9537548175],p [f,c,g,h,b,j,D,be,b0,J,q,bj,r,ci,B,cJ] [10,eN,6525712250,13496750675,22232507430,13655184990,5382417010,20954346400,16420410670,56941389800,24458596000,86593695900,eJ,d8,6358365450,1259546519],p [f,c,g,h,e,bq,A,b,j,i,q,r,t,ci,B,cJ] [10,eN,6525712250,26728646105,59304612200,16420410670,56941389800,22232507430,13655184990,46464216600,111052291900,eJ,41081799590,d8,6358365450,1259546519],p [f,c,g,h,e,bq,A,b,j,i,q,r,t,ci,B,dh] [10,eN,6525712250,26728646105,59304612200,16420410670,56941389800,22232507430,13655184990,46464216600,111052291900,eJ,41081799590,d8,6358365450,1259546519],p [f,c,g,A,b,j,bv,i,J,q,r,t,ci,B,di,bB] [380,0xa5e44f35000,247977065500,3292626040810,844835282340,518897029620,90853723660,1737395971950,28244258850,3376943004280,-984317348180,1532864125570,dR,241617887100,10953424123,623975605460]]
@[reducible] def c13:List FQ.C:=[p [f,c,g,h,e,A,b,j,i,q,r,t,ci,B,dj,bB] [800,24000000000000,522056980000,14455568220,803470415200,7182576891200,1778600594400,0xfe58fefd60,3717137328000,7570550498400,-2072247048800,3286543967200,12507084124,508669236000,10953424123,1313632853600],p [f,c,g,bw,d,b,b3,D,be,b0,J,r,bp,ci,b5,bG] [3,bb,b6,5710413754,13557480600,bo,cC,b8,cF,cz,cy,-7584646933,37255900,483921801,ba,b9],p [f,c,g,e,b,j,de,bv,cP,J,q,cf,bj,bY,cg,bl] [4,bL,bQ,dE,bW,bU,dc,dG,40956311,dI,dQ,d4,dW,dB,W,bP],p [f,c,g,e,b,j,bv,b0,J,q,cf,bj,bY,bp,cg,bl] [4,bL,bQ,dL,bW,bU,e7,e8,dJ,dP,bF,dX,eG,dU,W,bP],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bY,bp,df,bl] [3,bb,b6,e5,e0,bo,ba,cC,b8,cF,cz,cy,eI,V,dZ,b9],p [f,c,g,h,e,bq,A,b,j,b3,i,q,bY,t,dg,bl] [1,z,y,cL,d0,bn,ck,N,w,bu,bh,cv,bd,bi,b2,x],p [f,c,g,bw,d,e,b,j,b3,D,be,J,q,bY,bX,bl] [1,z,y,2699012255,dM,4880585093,N,w,5398056510,W,bA,bA,2108468340,bd,b2,x],p [f,c,g,e,A,b,j,i,b0,J,q,bY,t,cp,dl,bl] [1,z,y,ea,dK,N,w,dY,bn,dF,cY,bd,dS,d3,b2,x],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bY,bp,ch,bl] [15,eO,9788568375,29358605105,77465839020,33348761145,20482777485,eM,8073625515,31431519600,98006404005,85412084700,-36310161995,508894034,1935687204,9537548175],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bY,bp,ci,bl] [3,bb,b6,5710413754,13557480600,bo,ba,cC,b8,cF,cz,cy,-7584646933,37255900,483921801,b9],p [f,c,g,e,b,j,de,bv,cP,J,q,cf,bj,bZ,cg,bl] [4,bL,bQ,dE,bW,bU,dc,dG,40956311,dI,dQ,d4,dW,10348723644,W,bP],p [f,c,g,e,b,j,bv,b0,J,q,cf,bj,bZ,bp,cg,bl] [4,bL,bQ,dL,bW,bU,e7,e8,dJ,dP,bF,dX,11550377024,dU,W,bP],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bZ,bp,df,bl] [3,bb,b6,e5,e0,bo,ba,cC,b8,cF,cz,cy,15650010283,V,dZ,b9],p [f,c,g,h,e,bq,A,b,j,b3,i,q,bZ,t,dg,bl] [1,z,y,cL,d0,bn,ck,N,w,bu,bh,cv,2590308811,bi,b2,x],p [f,c,g,bw,d,e,b,j,b3,D,be,J,q,bZ,bX,bl] [1,z,y,2699012255,dM,4880585093,N,w,5398056510,W,bA,bA,2108468340,2590308811,b2,x],p [f,c,g,e,A,b,j,i,b0,J,q,bZ,t,cp,dl,bl] [1,z,y,ea,dK,N,w,dY,bn,dF,cY,2590308811,dS,d3,b2,x]]
@[reducible] def c14:List FQ.C:=[p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bZ,bp,ch,bl] [15,eO,9788568375,29358605105,77465839020,33348761145,20482777485,eM,8073625515,31431519600,98006404005,85412084700,36310161995,508894034,1935687204,9537548175],p [f,c,g,bw,d,b,j,b3,D,be,b0,J,bZ,bp,ci,bl] [3,bb,b6,5710413754,13557480600,bo,ba,cC,b8,cF,cz,cy,7584646933,37255900,483921801,b9],p [o,U,h,d,b,b7,l,I,bm,i,bH,b5,M,r,cR,bg] [3,b6,ct,cB,cs,cn,ba,bk,cc,b8,bb,137895510761,bS,cE,cM,b9],p [o,U,h,d,b,b7,l,I,bm,i,M,r,cR,dm,ej,bg] [3,b6,ct,cB,cs,cn,ba,bk,cc,b8,bS,cE,cM,137895510761,-90000000000,b9],p [o,U,h,d,b,b7,l,I,bm,i,M,r,cR,ek,el,bg] [3,b6,ct,cB,cs,cn,ba,bk,cc,b8,bS,cE,cM,-107895510761,z,b9],p [o,U,h,d,b,b7,l,I,bm,i,M,r,cR,em,en,bg] [3,b6,ct,cB,cs,cn,ba,bk,cc,b8,bS,cE,cM,47895510761,bb,b9],p [o,h,d,b,l,I,bm,i,bH,b5,M,fA,dn,fB,bf,bg] [1,4211932623,23528160104,3650043913,w,V,db,W,z,34294338317,12214865547,1426793170,10719636490,77560056,y,x],p [o,c,h,d,A,fC,b,l,I,D,dd,M,bI,b1,fD,eT] [3,bb,22958161615,55981737056,3334302757,2372869923,bo,ba,bk,b8,cl,49920383345,ec,d2,b6,b9],p [o,c,U,h,d,b,b7,l,I,D,M,b1,eo,cS,fF,bJ] [3,bb,b6,47648293679,64877307632,cs,cn,ba,bk,b8,bS,d2,cE,b9,cM,cl],p [o,c,U,h,d,b,b7,l,I,ce,b1,eo,cS,eU,eV,fG] [3,bb,b6,45000015000,33939883671,cs,cn,ba,bk,bS,d2,cE,b9,3058894001,b8,cM],p [o,c,U,d,b,b7,l,I,D,b1,cT,ca,fH,bJ,fK,dp] [3,bb,b6,33939883671,cs,cn,ba,bk,b8,d2,cE,b9,78585717640,cl,45000015000,bS],p [o,c,U,h,d,b,l,I,D,M,b1,cT,ca,bJ,fL,fM] [1,z,y,12077982773,34942505464,N,w,V,W,17922038227,6425298173,-790956641,x,bA,15000016000,cn],p [o,c,U,h,e,b,b7,l,I,D,M,b1,cT,ca,bJ,fN] [1,z,y,9520448237,17557550536,9723258743,7500008000,w,V,W,5479556763,6425298173,2959047359,x,bA,cx]]
@[reducible] def c15:List FQ.C:=[p [o,U,d,b,l,I,D,bC,i,ce,bc,cI,bH,b5,M,cR,eW] [2,bN,34040911258,bT,bR,719740836,412846197,32,663637205,5844066390,32,11414345744,bV,84320776678,30000010032,18585686512,bM],p [o,U,h,d,e,br,b,b7,l,I,i,bc,bH,b5,fO,cU,eW] [3,b6,45000015000,13788462087,4147498069,11935061666,19094065437,12424313208,ba,bk,b8,db,bb,111026948649,1931777046,20151421584,b9],p [o,U,h,d,e,br,b,b7,l,I,D,bc,bH,b5,r,cU,bg] [1,y,bO,cm,cb,cd,e4,e1,w,V,W,bx,z,37008982883,cZ,e6,x],p [o,U,h,d,e,br,b,b7,l,I,D,bc,r,cU,dm,ej,bg] [1,y,bO,cm,cb,cd,e4,e1,w,V,W,bx,cZ,e6,37008982883,-30000000000,x],p [o,U,h,d,e,br,b,b7,l,I,D,bc,r,cU,ek,el,bg] [1,y,bO,cm,cb,cd,e4,e1,w,V,W,bx,cZ,e6,-27008982883,10000000000,x],p [o,U,h,d,e,br,b,b7,l,I,D,bc,r,cU,em,en,bg] [1,y,bO,cm,cb,cd,e4,e1,w,V,W,bx,cZ,e6,d9,z,x],p [o,U,d,b,l,bC,bm,i,bc,bH,b5,M,dn,eY,ep,bZ,bg] [1,y,23426651576,N,w,V,7136748616,W,V,z,29225771052,17562167793,5651069225,2202292359,10025617888,1510697509,x],p [o,U,d,b,l,bC,bm,i,bc,bH,b5,M,dn,eY,ep,fP,bg] [1,y,23426651576,N,w,V,7136748616,W,V,z,29225771052,17562167793,5651069225,2202292359,10025617888,1510697509,x],p [o,U,d,b,l,bC,bm,i,ce,bc,bH,b5,M,dn,ep,cV,bg] [1,y,21224359217,N,w,V,4934456257,W,2202292359,V,z,31428063411,15359875434,7853361584,10025617888,1510697509,x],p [o,c,h,d,b,b7,l,I,bm,i,b5,M,bI,bf,dq,fQ,cS] [3,bb,ct,cB,11415492075,4745739846,ba,bk,cc,b8,47895510761,bS,ec,b6,cx,cx,b9],p [o,c,h,d,b,b7,l,I,bm,i,b5,M,bI,dr,dq,fR,ca] [3,bb,ct,cB,11415492075,4745739846,ba,bk,cc,b8,47895510761,bS,ec,b6,cx,cx,b9],p [o,c,h,d,b,b7,l,I,bm,i,M,bI,b1,dr,dq,fS,ca] [3,bb,ct,cB,11415492075,4745739846,ba,bk,cc,b8,bS,ec,d2,b6,cx,cx,b9],p [o,h,d,A,b,l,I,D,cI,cP,bH,M,bI,fT,dm,fU,dq] [3,1407284783,56793622864,9682885052,bo,ba,bk,b8,9491479692,9193525134,bb,43592730217,2543346116,b6,93815037261,b9,5772732945],p [o,c,e,b,b7,l,I,D,bc,b5,M,ds,fV,b4,bY,bf,bg] [6,d1,298530580731,118693764489,22727628917,da,dN,3229450206,18585686640,81246215356,131313345557,41313315557,97980795145,-59899002197,27274732391,d7,d6],p [o,c,U,d,e,b,l,I,i,bc,b5,ds,b4,eo,cS,fW,fX] [6,d1,d7,771291590,10252002306,64015260374,da,dN,3229450206,16432719836,44989406550,25337877958,-41770597794,7923199133,d6,115337907958,112891650248],p [o,c,h,d,e,b,b7,l,I,D,bc,b5,ds,b4,fY,bf,dt] [1,z,18619531088,976627941,cb,9984214567,521911648,w,V,W,bx,d9,cd,-6717140528,cZ,y,x]]
@[reducible] def c16:List FQ.C:=[p [o,c,U,e,b,b7,l,I,bm,b5,b4,cT,ca,eV,f0,fb,g0] [8,240000000000,5220569800,38175344712,63173918576,45387912632,10924147992,2878963472,74342746560,68328273808,-59865329596,8706046473,5086692360,4305933608,59865329596,30641026860,120000040000],p [o,c,U,h,d,b,l,I,bm,b4,b1,cT,ca,g1,dp,bD,g2] [16,480000000000,10441139600,250764914020,375669882384,35572011888,21848295984,3604960140,127155825080,10764834020,124334438808,18247009979,10173384720,209727937100,286752611632,2152966804,127155825080],p [o,c,br,b,l,bC,bc,M,bK,b4,bE,b1,bs,bf,bD,bt,f1] [336,0x92aeed1c000,2580998437608,747012249648,458814215664,75704162940,890090775560,3165883205684,2738887989617,5047340433043,491457715757,1298029093746,-869292786096,219263931600,45212302884,213641079120,4914772141293],p [o,c,h,d,b,l,M,b4,b1,bs,bf,bD,bt,bJ,er,ff,du] [1,z,1724388433,79548153400,N,w,17922038227,bh,15718141493,4120652774,y,929284332,x,6357791254,3178895627,569413898,56817810940],p [o,c,e,b,l,M,b4,cW,b1,bs,bf,bD,bt,cq,bJ,er,f2] [8,240000000000,718024594012,17786005944,10924147992,861400899828,14394817360,227150976876,988795927608,-268055915843,5220569800,2878963472,5086692360,272704088716,59972952400,7209920280,931754511980],p [o,c,h,d,b,l,M,b4,b1,bs,bf,bD,bt,cq,bJ,er,du] [2,bV,9142915846,104432572592,bT,bR,35844076454,d5,20048005026,3970701313,bN,cG,bM,11388277960,14993238100,1802480070,51000093100],p [o,c,e,b,l,bC,M,b4,cW,b1,bs,bf,bD,bt,cq,bJ,f2] [32,960000000000,2089822025668,71144023776,43696591968,7209920280,2663327248932,28739588320,638231897004,2816016306192,-755888411087,20882279200,4305933608,20346769440,878123706604,254311650160,2692394487740],p [o,c,h,d,b,l,M,b4,b1,bs,bf,bD,bt,cq,bJ,du,g4] [2,bV,9142915846,104432572592,bT,bR,35844076454,d5,20048005026,3970701313,bN,cG,bM,11388277960,14993238100,51000093100,1802480070],p [o,c,h,d,b,l,bC,M,b4,b1,bs,bf,bt,cq,bJ,du,g5] [2,bV,12021879318,47573044020,bT,bR,cG,35844076454,cG,14290078082,1811478709,bN,bM,17146204904,16432719836,19331494908,1076483402],p [o,c,b,l,bC,bm,ce,M,bK,b4,b1,bs,bf,bD,bt,f0,g6] [32,960000000000,71144023776,43696591968,7209920280,5721861521,248589788639,324915434625,284249223571,527504585600,123621818452,-82789789152,20882279200,4305933608,20346769440,353982673433,468073537266],p [o,c,h,d,b,l,bC,ce,b4,cW,b1,bs,bf,bD,bt,eU,g7] [4,bL,130986319536,3633404851,bW,bU,dc,71688152908,d4,12469124932,82762589500,dB,bQ,W,bP,39899196638,42455601132],p [o,c,e,br,b,l,i,M,b4,bE,b1,bs,bf,t,dv,bt,f1] [4,bL,152298047015,7946873723,bW,bU,18585686640,14515037991,-749465043,52367790483,24202262606,-10361235244,bQ,16432719836,cG,bP,45484982009],p [o,c,b,l,i,M,b4,b1,bs,bf,t,dw,dv,bt,cq,g9,dp] [62,1860000000000,137841546066,84662146938,288078142920,679890284700,1209755242005,2817878970736,-462172467312,40459415950,254707157458,796622086435,41313315557,39421865790,546512061135,60314664206,431276085374],p [o,c,h,d,b,l,i,M,b4,b1,bs,bf,t,dw,bt,cq,ga] [1,z,6370810093,34942505464,N,w,bh,17922038227,2853586340,12132470853,-790956641,y,bi,2853586340,x,12146429660,V],p [o,c,d,br,b,l,i,bK,b4,b1,bs,bf,t,es,et,bt,dp] [9,270000000000,61308462817,9429455880,20009256687,12289666491,41817794940,58051065570,148529571300,122682563877,-23312779299,5873141025,36973619631,42758144150,1619416953,5722528905,236444827253],p [o,c,h,e,b,l,i,M,bK,b4,b1,bs,bf,t,eu,ev,bt] [1,z,19959933123,9503098160,N,w,bh,27425136387,12296108170,32993537700,23227940893,-4389660981,y,bi,bz,V,x]]
@[reducible] def c17:List FQ.C:=[p [o,c,U,h,d,b,l,bC,bc,M,bK,b4,bE,b1,cV,bD,bg] [12,cD,co,177176072136,56860696497,cA,cu,2703720105,31788956270,77749438214,64148104730,171432703540,26381516060,163376566236,31046170932,b8,cH],p [o,c,U,h,d,e,b,l,i,b4,bE,b1,cV,t,dw,dv,bg] [3,bb,b6,39588924790,5896057219,36207913919,bo,ba,13939264980,10809146720,22493507150,40894187959,7770926433,12324539877,5411090210,d8,b9],p [o,c,U,d,b,l,i,M,bK,bE,cW,b1,cV,t,es,et,bg] [12,cD,co,109741793667,cA,cu,e3,71418921893,bF,53960917800,28815702120,163576751836,31083705732,e2,29013682289,dN,cH],p [o,c,U,h,e,b,l,i,M,bK,b4,b1,cV,t,eu,ev,bg] [1,z,y,19959933123,9503098160,N,w,bh,27425136387,12296108170,32993537700,23227940893,4389660981,bi,bz,V,x],p [o,c,U,h,d,b,l,bC,bc,M,bK,b4,bE,b1,dx,bD,bg] [12,cD,co,177176072136,56860696497,cA,cu,2703720105,31788956270,77749438214,64148104730,171432703540,26381516060,163376566236,31046170932,b8,cH],p [o,c,U,h,d,e,b,l,i,b4,bE,b1,dx,t,dw,dv,bg] [3,bb,b6,39588924790,5896057219,36207913919,bo,ba,13939264980,10809146720,22493507150,40894187959,7770926433,12324539877,5411090210,d8,b9],p [o,c,U,d,b,l,i,M,bK,bE,cW,b1,dx,t,es,et,bg] [12,cD,co,109741793667,cA,cu,e3,71418921893,bF,53960917800,28815702120,163576751836,31083705732,e2,29013682289,dN,cH],p [o,c,U,h,e,b,l,i,M,bK,b4,b1,dx,t,eu,ev,bg] [1,z,y,19959933123,9503098160,N,w,bh,27425136387,12296108170,32993537700,23227940893,4389660981,bi,bz,V,x],p [o,U,h,d,e,b,b7,l,I,D,bc,ds,b4,bE,gb,ej,dt] [1,y,15206831816,7802026485,8566725701,4011990841,1375086466,w,V,W,bx,206826816,eL,4265874090,-30183584339,-30000000000,x],p [o,U,h,d,e,br,b,b7,l,I,D,bc,b4,bE,ek,el,dt] [1,y,bO,8008853301,8566725701,206826816,cN,cK,w,V,W,bx,eL,4265874090,-20183584339,10000000000,x],p [o,U,h,d,e,br,b,b7,l,I,D,bc,b4,bE,em,en,dt] [1,y,bO,8008853301,8566725701,206826816,cN,cK,w,V,W,bx,eL,4265874090,183584339,z,x]]
@[reducible] def c18:List FQ.C:=[p [o,c,h,d,e,br,b,b7,l,I,D,bc,b5,bI,bf,cX,gc,cS] [1,z,bO,cm,cb,cd,cN,cK,w,V,W,bx,d9,dO,y,cw,cw,x],p [o,c,h,d,e,br,b,b7,l,I,D,bc,b5,bI,dr,cX,gf,ca] [1,z,bO,cm,cb,cd,cN,cK,w,V,W,bx,d9,dO,y,cw,cw,x],p [o,c,h,d,e,br,b,b7,l,I,D,bc,b5,bI,dr,cX,gg,ca] [1,z,bO,cm,cb,cd,cN,cK,w,V,W,bx,d9,dO,y,cw,cw,x],p [o,c,h,d,A,b,l,I,D,be,bc,cI,M,bI,f3,b1,cX,eT] [3,bb,19679279083,51429764888,17370451576,bo,ba,bk,b8,5105513832,co,9491479692,25320735917,5153631016,b6,3614185119,b6,b9],p [o,h,d,e,br,b,b7,l,I,D,bc,bH,bI,bf,f3,dm,gh,cX] [1,bO,cm,cb,cd,cN,cK,w,V,W,bx,z,dO,244959183,407612042,37008982883,x,cw]]
end _F640_0
private theorem _k0:FQ.allOk 1 _F640_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F640_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F640_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F640_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F640_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F640_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F640_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 10 _F640_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F640_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F640_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F640_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F640_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F640_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F640_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F640_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F640_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F640_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F640_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 17 _F640_0.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x163:MixRules62 .psi 512 ⟨17020467237,19243717980,-17922038227,3163826564,11836189436,-15000000000,-2543346116,0,30000000000,30000005000,359870434,538241701,-6425298173,1365518499,652571225,0,0⟩ 635836545:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w4:=h.q.he.2;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m1:=h.q.hr;have m5:=h.limit;have m6:=h.cz;have m8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,y4,o5,t2⟩|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩
   ·exact FQ.g14 _k9 0 w8 m0 m8 m6 w1 t8 un ue ezr erz kwz q3 y4 j4
   ·exact FQ.g14 _k9 1 w8 m0 m8 w1 t8 un ue ezr erz kwz q3 y4 j4 y8
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k5 0 w3 w6 w7 m8 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g15 _k10 0 w8 w9 w6 m8 m6 w0 re ur ezr erz az hz.hw q3 q5 q1
     ·exact FQ.g15 _k10 1 w8 w9 w6 m8 w0 re ur ezr erz az hz.hw q3 q5 q1 j2
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩|⟨q7,j6,y0⟩
      ·exact FQ.g15 _k10 2 w8 w9 w6 m8 m6 re ez ezr erz az hz.hw q3 q2 q1 j6
      ·exact FQ.g15 _k10 3 w8 w9 w6 m8 re ez ezr erz az hz.hw q3 q2 q1 j6 y0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g15 _k10 4 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 q5 q1
     ·exact FQ.g15 _k10 5 w8 w9 w4 m0 m8 m5 t8 un ez ezr q3 q2 q5 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j6⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q5 q7)
      ·exact FQ.g15 _k10 6 w8 w9 w3 m0 w6 m1 m8 m6 ut erz q3 q0 j1 q1 q7
      ·exact FQ.g15 _k10 7 w8 w9 w3 w6 m1 m8 m6 m5 ut ez erz q3 q0 q1 q7
      ·exact FQ.g15 _k10 8 w8 w9 w3 m1 m8 m6 m5 ut ez erz hz.hw q3 q0 q1 j6
      ·exact FQ.g15 _k10 9 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j3 q1 q7
      ·exact FQ.g15 _k10 10 w8 w9 w3 w6 m1 m8 m6 m5 ut ez erz q3 q0 q1 q7
      ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q7
     ·exact FQ.g15 _k10 12 w8 w9 w3 w6 w7 m1 m8 m5 ut erz q3 q0 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q5 q7)
      ·rcases h.zero67 with q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q5 q9)
        ·exact FQ.g15 _k10 13 w8 w9 w3 m0 m1 m8 m6 ut erz hz.hw q3 q0 q1 q4 q9
        ·exact FQ.g15 _k10 14 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k10 15 w8 w9 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q7 o3
        ·exact FQ.g15 _k11 0 w8 w9 w6 m1 m8 m6 ut erz q3 q0 j3 j1 q1 q7 q9
        ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q5 q9)
        ·exact FQ.g15 _k11 2 w8 w9 m0 w6 m1 m8 m6 ut erz q3 q0 q1 q7 y1 q9
        ·exact FQ.g15 _k10 14 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k11 3 w8 w9 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q7 q9 o3
        ·exact FQ.g15 _k11 0 w8 w9 w6 m1 m8 m6 ut erz q3 q0 j3 j1 q1 q7 q9
        ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
       ·exact FQ.g15 _k11 4 w8 w9 m0 w6 m1 m8 m6 ut erz q3 q0 j1 q1 q7 q4
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q5 q9)
        ·exact FQ.g15 _k11 5 w8 w9 m1 m8 m6 ut ezr erz q3 q0 j1 q1 q7 q4 q9
        ·exact FQ.g15 _k10 14 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k11 3 w8 w9 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q7 q9 o3
        ·exact FQ.g15 _k11 0 w8 w9 w6 m1 m8 m6 ut erz q3 q0 j3 j1 q1 q7 q9
        ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
       ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
        ·exact False.elim (FQ.f1 _k0 1 q0 q9)
        ·exact False.elim (FQ.f3 _k2 0 q5 q9)
        ·exact FQ.g15 _k11 6 w8 w9 w6 m1 m8 m6 ut erz q3 q0 j1 q1 q7 q4 q9
        ·exact FQ.g15 _k10 14 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k11 3 w8 w9 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q7 q9 o3
        ·exact FQ.g15 _k11 0 w8 w9 w6 m1 m8 m6 ut erz q3 q0 j3 j1 q1 q7 q9
        ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
        ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q9
      ·rcases h.zero67 with q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k11 7 w8 w9 w3 m0 m1 m8 m6 ut erz hz.hw q3 q0 q1 q7 q4
       ·exact FQ.g15 _k11 8 w8 w9 m0 w6 m1 m8 m6 ut ezr erz q3 q0 q1 q7 y1
       ·exact FQ.g15 _k11 9 w8 w9 w6 m1 h.q.ha m8 m6 re ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 10 w8 w9 m1 m8 m6 re ut ezr erz q3 q0 j1 q1 q7 q4
       ·exact FQ.g15 _k11 11 w8 w9 w3 w6 m1 m8 m6 ut erz q3 q0 j3 q1 q7 q4
     ·exact FQ.g15 _k11 12 w8 w9 w4 m0 w6 m8 m5 t8 un ezr erz q3 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g15 _k11 13 w8 w9 w6 m1 m8 m6 ut ez ezr erz q3 q0 j3 j1 q1
     ·exact FQ.g15 _k11 14 w8 w9 w6 m1 m8 ut ez ezr erz q3 q0 j3 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,j6⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q5 q7)
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k11 15 w8 w9 w3 m0 w6 m1 m8 m6 ut erz q3 q0 q1 q7 q4
       ·exact FQ.g15 _k10 7 w8 w9 w3 w6 m1 m8 m6 m5 ut ez erz q3 q0 q1 q4
       ·exact FQ.g15 _k12 0 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 y1
       ·exact FQ.g15 _k12 1 w8 w9 w3 m8 m6 t8 un ez ezr erz hz.hw q3 j1 q1 q4
       ·exact FQ.g15 _k12 2 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 q4
       ·exact FQ.g15 _k12 3 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 q4
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k12 4 w8 w9 w6 m1 m8 m6 re ut ue erz q3 q0 q1 j6 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 7 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
      ·exact FQ.g15 _k12 8 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q7
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k12 9 w8 w9 m1 m8 m6 re ut ezr erz q3 q0 j1 q1 q7 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 7 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k12 10 w8 w9 w3 w6 m1 m8 m6 ut erz q3 q0 j1 q1 q7 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 7 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
     ·exact FQ.g15 _k12 11 w8 w9 w4 m0 m8 m5 t8 un ez ezr q3 q2 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·rcases h.zero67 with q7|q7|q7|⟨q7,j6⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k0 1 q0 q7)
      ·exact False.elim (FQ.f3 _k2 0 q5 q7)
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k11 15 w8 w9 w3 m0 w6 m1 m8 m6 ut erz q3 q0 q1 q7 q4
       ·exact FQ.g15 _k10 7 w8 w9 w3 w6 m1 m8 m6 m5 ut ez erz q3 q0 q1 q4
       ·exact FQ.g15 _k12 0 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 y1
       ·exact FQ.g15 _k12 12 w8 w9 w3 m8 m6 t8 un ez ezr erz hz.hw q3 j1 q1 q4
       ·exact FQ.g15 _k12 2 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 q4
       ·exact FQ.g15 _k12 3 w8 w9 w3 m8 m6 m5 t8 un ez ezr erz hz.hw q3 q1 q4
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k12 4 w8 w9 w6 m1 m8 m6 re ut ue erz q3 q0 q1 j6 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 13 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
      ·exact FQ.g15 _k12 14 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q7
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k12 15 w8 w9 m1 m8 m6 re ut ezr erz q3 q0 j1 q1 q7 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 13 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
      ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,y1⟩|q4|q4|q4
       ·exact False.elim (FQ.f1 _k0 1 q0 q4)
       ·exact False.elim (FQ.f3 _k2 0 q5 q4)
       ·exact FQ.g15 _k13 0 w8 w9 w3 w6 m1 m8 m6 ut erz q3 q0 j1 q1 q7 q4
       ·exact FQ.g15 _k12 5 w8 w9 w3 m8 m6 m5 ut ez ezr erz hz.hw q3 q0 q1 q4
       ·exact FQ.g15 _k12 6 w8 w9 w6 w7 m1 m8 m6 m5 ut ez erz q3 q0 q1 y1
       ·exact FQ.g15 _k12 13 w8 w9 w3 w6 w7 m1 m8 m6 ut erz q3 q0 j1 q1 q4
       ·exact FQ.g15 _k11 1 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
       ·exact FQ.g15 _k10 11 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 q1 q4
     ·exact FQ.g15 _k13 1 w8 w9 w4 m0 m8 m5 t8 un ez ezr q3 q2 j1 q1 j2
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k5 1 w3 w6 w7 m8 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 2 w8 w9 w6 m8 m6 w0 re ur ezr erz az hz.hw q3 q5 q1
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩
      ·exact FQ.g15 _k13 3 w8 w9 w6 m8 m6 re ez ezr erz az hz.hw q3 q2 q1 j6
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 4 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 q5 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 5 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 6 w8 w9 w4 m0 w6 m8 m6 m5 t8 un ezr erz q3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 7 w8 w9 w6 m1 m8 m6 ut ez ezr erz q3 q0 j3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 8 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 9 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 j1 q1
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k5 2 w3 w6 w7 m8 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 10 w8 w9 w6 m8 m6 w0 re ur ezr erz az hz.hw q3 q5 q1
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩
      ·exact FQ.g15 _k13 11 w8 w9 w6 m8 m6 re ez ezr erz az hz.hw q3 q2 q1 j6
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 12 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 q5 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 13 w8 w9 w3 w6 w7 m1 m8 m6 m5 ut erz q3 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 14 w8 w9 w4 m0 w6 m8 m6 m5 t8 un ezr erz q3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k13 15 w8 w9 w6 m1 m8 m6 ut ez ezr erz q3 q0 j3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k14 0 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g15 _k14 1 w8 w9 w4 m0 m8 m6 m5 t8 un ez ezr q3 q2 j1 q1
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·exact FQ.g14 _k9 2 w8 w9 m0 m8 m6 w1 ut uv uk ez kz kwz q3 j5
   ·exact FQ.g14 _k9 3 w8 w9 m0 m8 w1 ut uv uk ez kz kwz q3 j0 j5
   ·exact FQ.g14 _k9 4 w8 w9 m0 m8 m6 w1 ut uv uk ez kz kwz q2 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w6:=h.q.hv.1;have w9:=h.q.hL;have m0:=h.q.hi;have m2:=h.q.ha;have m6:=h.cz;have m8:=h.b0;have m9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4,o5⟩|⟨q3,y4,o5⟩|⟨q3,y4⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q2|q2
   ·rcases fee73 with ⟨q0,q5⟩
    ·exact FQ.g16 _k15 0 w9 m0 m8 m6 w1 t8 w0 ut uv av uk cm hg ie q2 q5
   ·rcases fee73 with ⟨q0,q5⟩
    ·exact FQ.g16 _k15 1 w9 w3 m0 w6 m2 m8 m9 m6 w1 ut av cm hg q3 q2 q5
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q2|q2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q1,j2⟩
     ·exact FQ.g15 _k14 2 w9 w3 m0 m8 m9 m6 w1 um ut cm hg ie q3 q2 j2
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g15 _k14 3 w9 w3 m0 m8 m9 m6 w1 um ut ie q3 q2 q0 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g15 _k14 4 w9 w3 m0 m8 m9 m6 w1 um ut ie q3 q2 q6 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g15 _k14 5 w9 w3 m0 m8 m9 m6 w1 um ut ie q3 q2 q6 q1 y0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q1,j2⟩
     ·exact FQ.g16 _k15 2 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av cm hg q3 q2 j2
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k15 3 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av q3 q2 q0 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k15 4 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av q3 q2 q6 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k15 5 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av q3 q2 q6 q1 y0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f3 _k2 1 q3 q2)
   ·rcases fee73 with ⟨q0,q5,j3⟩|⟨q0,q5⟩
    ·exact FQ.g15 _k14 6 w3 m0 m8 m6 w1 um ut cm hg ie ef gr q3 j0 j3
    ·exact False.elim (FQ.f3 _k2 2 q2 q0)
   ·rcases fee73 with ⟨q0,q5,j3⟩|⟨q0,q5⟩
    ·exact False.elim (FQ.f3 _k2 3 q2 q0)
    ·exact FQ.g16 _k15 6 w9 m0 m8 m6 w0 um ut av cm hg ie gr her hw q2 q5
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q2,j0⟩
   ·exact FQ.g16 _k15 7 w9 m0 m8 m6 w0 um ut av cm hg ie gr her hw q3 j0
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q2,j0⟩
   ·exact FQ.g16 _k15 8 w9 m0 m8 m6 w0 um ut uv av cm hg ie gr hw q3 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w1:=h.pay.pos;have w3:=h.q.he.1;have w6:=h.q.hv.1;have w8:=h.q.hc;have m0:=h.q.hi;have m6:=h.cz;have m8:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g17 _k18 0 w8 w3 m0 w6 h.q.ha m8 h.so m6 w1 t8 av hg hs hL q2 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6⟩:=mixCell
      exact FQ.g16 _k15 9 w8 w3 m0 m8 h.so m6 w1 um ut hg ie hs hL q2 q7 j6
     ·have q6:=q2
      obtain ⟨q7,j6⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2,o0⟩:=mixCell
     exact FQ.g17 _k18 1 w8 w3 m0 w6 h.q.ha m8 h.so m6 w1 t8 av hg hs wax1 q2 q6 o0
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact FQ.g16 _k15 10 w8 w3 m0 m8 h.so m6 w1 um ut hg ie hs wax1 q2 q7 y5
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2,o0⟩:=mixCell
     exact FQ.g17 _k18 2 w8 w3 m0 w6 h.q.ha m8 h.so m6 w1 t8 av hg hs wax1 q2 q6 o0
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact FQ.g16 _k15 11 w8 w3 m0 m8 h.so m6 w1 um ut ie hs q8 wax1 q2 q0 y5
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2⟩:=mixCell
     exact FQ.g17 _k18 3 w8 w3 m0 h.q.hr m8 m6 w1 t8 un av uk ie hs lmu q8 q2 j2
    ·have q0:=q2
     obtain ⟨q6,q1,j2⟩:=mixCell
     exact FQ.g15 _k14 7 w8 w3 m0 h.q.hr h.q.hs m8 m6 w1 t8 ue ie hs q8 wax0 j2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·exact FQ.g17 _k18 4 w3 m0 w6 h.q.ha m8 h.so m6 w1 t8 av cm hs hL lmu2 q8 y2 q2
   ·exact FQ.g16 _k15 12 w3 m0 h.q.hr m8 m6 w1 t8 uk ur cm ie hs lmu2 q8 y2 q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m2:=h.q.ha;have m6:=h.cz;have m8:=h.b0;have m9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o1⟩|⟨q8,o1⟩|⟨q8,o1⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k5 3 w6 w7 m2 m8 m9 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k5 4 w6 w7 m2 m8 m9 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q2,j0,j5⟩
    ·exact FQ.g16 _k15 13 w8 w6 m8 m9 m6 w1 t8 av hg ie la hw high.eq wax0 wax1 j5
   ·rcases fee73 with ⟨q2,j0⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·rcases step53 r (460) with q6|q6
      ·exact False.elim (FQ.f8 _k5 5 w6 w7 m2 m8 m9 hg high.eq wax0 q6)
      ·exact FQ.g16 _k15 14 w8 w9 m0 w6 m8 m6 w1 ut av hg la high.eq wax0 j0 q0 q6
     ·rcases h.uCases with q6|⟨q6,q1,j2,o0,o7⟩
      ·exact FQ.g15 _k14 8 w8 w9 w3 m0 m8 m9 m6 w1 t8 ie q8 wax0 j0 q0 q6
      ·rcases step53 r (462) with q7|q7
       ·exact False.elim (FQ.f9 _k6 0 w6 m8 m9 hg ie high.eq wax0 q0 j2 q7)
       ·exact FQ.g15 _k14 9 w8 w9 w3 m0 m8 m9 m6 w1 uv q8 wax0 j0 q6 q1 q7
   ·rcases fee73 with ⟨q2,j0,j5,j4⟩
    ·exact FQ.g16 _k15 15 w8 w3 m0 w6 m8 m9 m6 w1 t8 av hg la high.eq wax0 wax1 j4
   ·rcases fee73 with ⟨q2,j0,j5⟩
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exact False.elim (FQ.f9 _k6 1 h.q.he.2 w6 w7 m2 m8 m9 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k6 2 w6 m2 m8 m9 hg ie high.eq wax0 q0 q6)
     ·rcases h.uCases with q6|⟨q6,q1,j2,o0,o7⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with q7|q7
       ·rcases h.vCases with q4|⟨q4,y1,o4,o6,o8,o9⟩
        ·exact FQ.g15 _k14 10 w8 w9 m0 m8 m9 m6 w1 t8 q8 wax0 j5 q0 q6 q7 q4
        ·exact False.elim (FQ.f6 _k4 0 h.q.he.2 hg high.eq wax0 q7 y1 o6)
       ·rcases step53 w (666) with q4|q4
        ·exact FQ.g15 _k14 11 w8 w9 w3 m0 m8 m6 w1 t8 ie q8 wax0 j5 q6 q7 q4
        ·exact FQ.g15 _k14 12 w8 w9 w3 w6 m8 m9 m6 w1 t8 ie q8 wax0 j5 q6 q4
      ·rcases step53 k (333) with q7|q7
       ·rcases step53 e (0) with q4|q4
        ·exact False.elim (FQ.f9 _k6 3 w6 m8 m9 hg ie high.eq wax0 j2 q7 q4)
        ·exact FQ.g16 _k16 0 w8 w9 w6 m8 m9 m6 w1 um hg high.eq wax0 j5 q1 j2 q7 q4
       ·rcases h.fix with q4|⟨q4,y1,o4⟩
        ·exact False.elim (FQ.f1 _k0 0 q1 q4)
        ·rcases h.cash67 with q9|⟨q9,o3⟩
         ·exact False.elim (FQ.f1 _k0 0 q1 q9)
         ·rcases step53 r (360) with j7|j7
          ·exact False.elim (FQ.f5 _k3 0 hg high.eq wax0 j2 q7 j7)
          ·exact FQ.g16 _k16 1 w8 w9 w3 m0 m8 m6 w1 um high.eq q8 wax0 j5 q7 y1 o3 j7
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exact False.elim (FQ.f1 _k0 0 q2 q0)
     ·rcases fee73 with ⟨q6,q1,j2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with q7|q7
       ·exact FQ.g16 _k16 2 w8 m2 m8 m6 w0 av ie lm high.eq high.w2 q8 wax0 wax1 q5 j2 q7
       ·rcases h.uCases with q4|⟨q4,y1,o4,o6,o8⟩
        ·rcases splitGap53 h.modT (by decide) (170) with q9|q9
         ·rcases step53 p (658) with j7|j7
          ·rcases step53 a (1) with j8|j8
           ·exact False.elim (FQ.f10 _k7 0 w3 m0 un high.eq q8 wax0 q5 q7 q9 j7 j8)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j9|j9
            ·exact False.elim (FQ.f2 _k1 3 ay j8 j9)
            ·rcases step53 k (426) with y3|y3
             ·exact False.elim (FQ.f11 _k8 0 w6 un ie lm high.eq high.w5 q8 wax0 q5 q9 j7 y3)
             ·exact FQ.g16 _k16 3 w8 w3 m0 m8 m6 ie high.eq q8 wax0 wax1 q5 j2 q4 q9 j7 y3
          ·rcases step53 k (426) with j8|j8
           ·exact FQ.g16 _k16 4 w8 w6 m8 m6 ie high.eq high.w5 q8 wax0 wax1 q5 j2 q7 q4 q9 j8
           ·exact FQ.g16 _k16 5 w8 w3 m0 m8 m6 ie high.eq q8 wax0 wax1 q5 j2 q7 q4 q9 j8
         ·rcases step53 k (426) with j7|j7
          ·exact FQ.g16 _k16 6 w8 w6 m8 m6 w0 ie high.eq high.w5 q8 wax0 wax1 q5 j2 q7 q4 j7
          ·rcases step53 T (686) with j8|j8
           ·rcases splitGap53 h.modT (by decide) (171) with j9|j9
            ·exact FQ.g16 _k16 7 w8 w3 m0 m8 m6 ie high.eq q8 wax0 wax1 q5 j2 q7 q4 j7 j9
            ·exact False.elim (FQ.f2 _k1 4 un j8 j9)
           ·rcases splitGap53 h.modT (by decide) (171) with j9|j9
            ·exact False.elim (FQ.f2 _k1 5 q4 j8 j9)
            ·exact FQ.g16 _k16 8 w8 w3 m0 m8 m6 w0 ie high.eq q8 wax0 wax1 j2 q7 q4 j7 j9
        ·rcases splitGap53 h.q.hp (by decide) (171) with q9|q9
         ·exact FQ.g16 _k16 9 w8 m8 m6 w0 um uv ie lm high.eq q8 wax0 wax1 q5 j2 o4 q9
         ·exact FQ.g16 _k16 10 w8 w3 m0 m8 m6 w0 uv high.eq high.w5 q8 wax0 wax1 q5 j2 q4 q9
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (170) with q6|q6
      ·exact FQ.g16 _k16 11 w8 w6 m2 m8 m6 ut ie high.eq high.w2 q8 wax0 wax1 q2 j4 j3 q6
      ·rcases step53 p (1679) with q7|q7
       ·rcases h.vCases with q4|⟨q4,y1,o4,o6,o8,o9⟩
        ·exact FQ.g16 _k16 12 w8 m8 m6 ut ie high.eq q8 wax0 wax1 q2 j0 j4 j3 q6 q7 q4
        ·exact False.elim (FQ.f9 _k6 4 w7 ie high.eq q8 wax0 j4 q6 q7 q4 y1)
       ·exact FQ.g16 _k16 13 w8 w3 m0 m8 m6 ut ie high.eq q8 wax0 wax1 q2 j0 j3 q6 q7
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q1,j2,o0,o7,t3⟩
      ·exact FQ.g16 _k16 14 w8 m0 m2 m8 m6 ut lm high.eq q8 wax0 wax1 q2 j0 j4 j3 q6
      ·exact False.elim (FQ.f6 _k4 1 h.q.he.2 m0 high.w2 j5 q6 q1)
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·exact FQ.g16 _k16 15 w8 w3 w6 m8 m6 ut ie lm high.eq q8 wax0 wax1 q2 j0 j4 j3
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·exact FQ.g16 _k16 15 w8 w3 w6 m8 m6 ut ie lm high.eq q8 wax0 wax1 q2 j0 j4 j3
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exact False.elim (FQ.f1 _k0 0 q2 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g16 _k17 0 w8 w9 w3 m0 m8 m6 w0 av ie lm high.eq high.w2 q8 wax0 q5 q1
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 1 w8 w9 w3 m0 w6 m8 m6 ut high.eq high.w2 q8 wax0 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 2 w8 w9 m0 m8 m6 ut ie lm high.w2 high.w5 q8 wax0 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 3 w8 w9 w3 w6 m8 m6 ut ie lm high.eq q8 wax0 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 3 w8 w9 w3 w6 m8 m6 ut ie lm high.eq q8 wax0 q2 j0 j4 q5
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exact False.elim (FQ.f1 _k0 0 q2 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g16 _k17 4 w8 w9 w3 m0 m8 m6 w0 av ie lm high.eq high.w2 q8 ge8 q5 q1
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 5 w8 w9 w3 m0 w6 m8 m6 ut high.eq high.w2 q8 ge8 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 6 w8 w9 m0 m8 m6 ut ie lm high.w2 high.w5 q8 ge8 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 7 w8 w9 w3 w6 m8 m6 ut ie lm high.eq q8 ge8 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g16 _k17 7 w8 w9 w3 w6 m8 m6 ut ie lm high.eq q8 ge8 q2 j0 j4 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k17 8 w9 w3 m0 w6 m8 m9 m6 w1 t8 av la high.eq high.w2 q8 o1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k17 9 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av high.eq high.w2 q8 o1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k17 10 w9 w3 m0 w6 m2 m8 m9 m6 w1 t8 av high.eq high.w2 q8 o1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x163
section ProofsLocalPay71PriceProofG25663x289
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F640_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iA:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 21)) (m 15 v15)
def iB:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def iC:=m 4 (a (s v3 v4) v7)
def iD:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)
def iE:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 5065773702 v1)) (m (-29999997000) v2)) (m (-56999867) v3)) (m 17589901218 (s v4 v5))) (m (-17532885351) v6)) (m (-57007867) (s v7 v5))) (m 2651908758 v8)
def iF:=m 2 (k 256)
def iG:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iH:=s (m 8 v3) (m 4 v7)
def iI:=m 3 (k 256)
def iJ:=s v10 (m 2 v5)
def iK:=m 4 (a (s v4 v7) v5)
def iL:=s (a (m 3 v6) v2) (m 2 v0)
def iM:=m 4 (a (s v0 v1) v2)
def iN:=s v4 v6
def iO:=m (-4) (k 256)
def iP:=m (-2) (k 256)
def iQ:=m (-6) (k 256)
def iR:=s v1 (m 2 v0)
def iS:=s z1 v6
def iT:=m 2 v11
def iU:=m 2 (a (k 85) z1)
def iV:=m 2 (a (k 84) z1)
def fM:=L (k 2) v0
def cX:=L v0 z0
def gY:=L iF v0
def hG:=E v0 (k 256)
def f0:=L (k 256) v0
def f1:=L (m 4 v0) v1
def i4:=L v1 (k 256)
def i7:=L v1 iF
def ii:=L v1 iI
def ip:=L (a (k 341) z1) v1
def gl:=L iR (m 4 (k 85))
def fN:=L v0 (a z1 (s v0 v1))
def gE:=L (a z1 z1) v0
def gF:=L (s v0 v1) (m 2 z0)
def r:=L z0 v0
def gI:=L (m 4 (a (k 87) z1)) iR
def cx:=L v1 z0
def gS:=L (a (k 356) z1) v1
def gU:=L iR (m 4 (k 89))
def gV:=L (m 4 (a (k 88) z1)) iR
def gZ:=L (a (k 3) z1) v0
def h2:=L (s v0 v1) (m 2 z1)
def h5:=L (a (s v0 (m 2 v1)) z1) v2
def h8:=L v2 (s v0 (m 2 v1))
def he:=L iF iM
def hh:=L iM (k 256)
def g5:=E iM iF
def g7:=L iI iM
def d6:=L v0 z1
def hB:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def hH:=L (a z0 z1) v2
def hJ:=L v1 v2
def hK:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def gb:=L v3 z0
def gc:=L (a z0 z1) v1
def ce:=L z0 v1
def cF:=L (a v2 v1) z1
def cG:=L z0 v3
def hL:=L (k 256) v4
def hM:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hN:=L (s v5 v0) (m 2 (k 84))
def hO:=L (k 256) v3
def hP:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hQ:=L (k 3) v5
def hR:=L (s v4 v0) (m 2 (k 85))
def hS:=L (k 256) v1
def gd:=L (a v2 v0) v3
def hT:=G (m 2 (s (m 3 v4) (m 2 v1))) (a (m 3 (s v5 v2)) v3)
def hU:=L iU (s v4 v3)
def hV:=L (a (k 3) z1) v5
def hW:=L v4 (k 172)
def hX:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hY:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hZ:=E v4 z1
def i0:=E v5 z1
def i1:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v1 v2)) v3)
def i2:=E v6 (s (a (m 2 v5) v1) v4)
def gf:=L (a (k 341) z1) v6
def i3:=L (s v4 v3) (m 2 (k 85))
def dI:=L (a v1 v0) v2
def dJ:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def dK:=E v6 (s (a (m 2 v4) v5) v3)
def dL:=E v4 (k 256)
def i5:=L iV (s v3 v2)
def bv:=L v5 z0
def f2:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def f3:=L (s (m 2 v5) (m 2 v2)) v6
def f4:=L v5 (a v7 v2)
def i6:=E iK (k 256)
def f5:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def i8:=L v3 (a (a (m 2 v4) v2) z1)
def i9:=L v5 (a v4 v2)
def ia:=E (m 4 (a (s v6 v4) v5)) (k 256)
def ib:=L z0 (a (a (a (a (s (s (m 2 v7) (m 5 (a (a (s (m 8 v6) (m 4 v5)) v3) v0))) (m 15 (s z1 v0))) (m 42 v2)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 (s z1 v0)) v1) (m 2 v2))))
def ic:=L v7 (k 351)
def ie:=L (s v4 v0) (m 2 (k 21))
def ig:=E iK iF
def ih:=L iI iK
def f6:=L (a v1 v0) z1
def g:=L z0 v2
def gg:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def gh:=L (k 256) v6
def gi:=L (a v7 z1) v5
def gj:=E v5 (s (a (m 2 v6) v2) v7)
def ij:=E iK (m 0 (k 256))
def ik:=E iK (m 1 (k 256))
def f7:=E (m 4 (a (s v7 v3) v6)) (m 6 (k 256))
def il:=L v7 (k 212)
def im:=L iU (s v3 v2)
def io:=L v5 (k 3)
def gk:=L v7 (k 213)
def iq:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v5)
def ir:=E v6 (s (a (m 2 v2) v3) v1)
def it:=E v2 (k 256)
def iu:=E (m 4 (a (s v7 v1) v6)) (m 6 (k 256))
def iv:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v3) v5)) (m 4 v8)) (m 10 v0)) (m 48 v4)) (k 28)) v9
def iw:=L iV (s v1 v5)
def ix:=L (s v8 (m 2 v0)) (m 4 (k 88))
def iy:=L (a z0 z1) v5
def iz:=L v9 (k 283)
def gm:=L v3 z1
def gn:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v5) v6
def go:=L z0 v7
def gp:=L (a v3 v0) v5
def gq:=E v2 (s (a (m 2 v8) v4) v9)
def gr:=E v8 (k 256)
def gs:=E (m 4 (a (s v1 v9) v2)) (m 6 (k 256))
def gu:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) (m 4 v2)) v4) v5)) (m 4 v10)) (m 10 v7)) (m 48 v3)) (k 28)) v6
def gv:=L (a (k 212) z1) v1
def gw:=L v6 (k 277)
def gx:=L v10 (k 356)
def gy:=L v4 z1
def gz:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def gA:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def gB:=L z1 v9
def gC:=L (s v8 (m 2 v9)) (m 4 (k 85))
def gD:=L v10 (k 305)
def t:=T (a (a (a (a (a (a iE (m 1394903185 v9)) (m 2038113812 v10)) (m 1660168856 v11)) (m 542416359 v12)) (m 1613552303 v13)) (m 276694793 v14)) z0
def c:=L z0 v8
def w:=L (n (k 256)) v12
def bB:=L v6 z1
def b:=L v1 v0
def U:=L z0 v11
def M:=L z0 v9
def f:=L (m 2 v5) v10
def bo:=L (a v2 v5) z1
def eH:=L v5 (a v3 v0)
def bb:=L (a (a v6 v0) v2) z1
def eI:=L z0 (a (a v3 v7) v0)
def fO:=L iC (n (k 256))
def b0:=L (n (k 256)) v13
def bq:=L iO v14
def y:=L iP v13
def b7:=L (k 256) v11
def ba:=L iQ v14
def gG:=L iC iP
def gH:=L (a iQ (m 0 iC)) v14
def z:=L z0 v6
def i:=L (a v0 v2) z1
def ca:=L z0 v4
def bV:=L (a (a (s (s iH (k 34)) (m 31 v0)) v15) v6) v9
def dl:=L (a v2 (m 3 v5)) v15
def bh:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bc:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b1:=E iC (k 256)
def cb:=L (s (a (a (s (m 5 (a (a iH v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bM:=L v5 z1
def bN:=L (s (m 2 v7) (m 2 v0)) v15
def be:=L (s (a (s (m 5 (a (a iH v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bk:=L v15 (a (a (m 2 v4) v0) z1)
def o:=L v10 z0
def dm:=L v3 (s v15 (m 2 v7))
def dn:=L (s iB (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def gJ:=L v15 z1
def fP:=L (m 2 (a (k 21) z1)) iN
def gK:=L z0 (a iA (m 20 (s (a (m 3 iS) v2) (m 2 v0))))
def gL:=L iN (m 2 (k 21))
def gM:=L (a (k 351) z1) v9
def gN:=L z0 (a iA (m 20 (s (a (a v15 (m 3 iS)) v6) (m 4 v7))))
def gO:=L z0 (a iA (m 20 (s (a (a (m 2 iS) v4) z1) (m 2 v7))))
def cY:=L (a v4 (m 2 v7)) (m 2 v15)
def gP:=L z0 (a iA (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 iS)) v6) z1)))
def gQ:=L z0 (a (m 6 iA) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 iS)) (m 3 v6)) v0) (k 8))))
def gR:=L z0 (a (m 12 iA) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 iS)) (m 7 v6)) (k 16))))
def dp:=L v6 v4
def dq:=L (s iB (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dr:=L (s iB (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def ds:=L (s iB (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dt:=L (s iB (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bS:=E iC iF
def gT:=L z0 v15
def bW:=L iI iC
def e:=T (a (a (a (a (a (a (a (a iE (m 30000005000 v6)) (m 1394903185 v9)) (m 2038113812 v10)) (m (-11160738234) v11)) (m 1660168856 v12)) (m 542416359 v13)) (m 1613552303 v14)) (m 276694793 v15)) z0
def j:=L iP v14
def bt:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def d:=L z0 v12
def b9:=L z0 v10
def bO:=L (s v11 (k 256)) v8
def h:=L (a v0 v2) v6
def fQ:=L iC z0
def cZ:=L (s iT v0) v4
def fR:=L (a iQ (m 0 iC)) v15
def cc:=L z0 v14
def l:=L iQ v15
def d0:=L iF v11
def du:=E v8 v11
def dv:=E v11 iI
def dw:=L iT (m 3 v8)
def eJ:=L (m 4 (k 256)) v11
def dx:=L (m 4 (k 256)) v8
def gW:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dy:=L v11 v4
def dz:=L (a (k 256) v6) v4
def A:=L z0 v13
def dA:=L (m 2 v5) (a v4 v0)
def bC:=E v3 (s v4 v7)
def bD:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def d1:=L (m 2 v2) v4
def x:=E v11 (k 256)
def gX:=L (m 4 (k 256)) v13
def h0:=L iI v14
def fS:=L (m 15 (k 256)) v15
def eK:=E iC (m 5 (k 256))
def d2:=L iP v15
def h1:=L (m 2 (a (k 89) z1)) iN
def fT:=L (s v15 v16) (a (m 2 v4) (m 2 v0))
def bj:=L z0 v5
def fU:=L (a v6 v5) (a v4 v0)
def fV:=L z0 (s v15 v16)
def fW:=E (a (s v3 v4) v7) z0
def bd:=L (a v2 (m 3 v5)) v16
def d3:=L (a iT v16) (a v7 v4)
def bf:=L (a (a (s (s iH (k 34)) (m 31 v0)) v16) v6) v9
def eL:=L v7 v4
def h3:=L (m 5 (k 256)) iC
def cy:=L (m 7 (k 256)) iC
def dB:=L (n (k 256)) v14
def dC:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def h4:=L v16 (k 256)
def dD:=L iF v13
def h6:=L v16 iF
def eM:=L (m 0 (k 256)) v15
def fX:=L (k 256) v14
def fY:=L v16 (s (m 4 v11) (k 256))
def eN:=L iI v15
def h7:=L (s v16 (k 256)) v13
def dE:=L (s v16 iF) v14
def dF:=L (a iO (m 2 v16)) v15
def eO:=L (m 4 v11) v13
def eP:=L (m 4 v11) v16
def fZ:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def h9:=L (a v4 z1) v7
def q:=E v7 (s (a iT v16) v4)
def ha:=E iC iI
def hb:=E iC (m 4 (k 256))
def hc:=L iN (m 2 (k 89))
def hd:=L (k 2) v10
def eQ:=L (k 3) v16
def eR:=L z0 v16
def V:=E iC (m 6 (k 256))
def br:=L (s (a (a (s (m 5 (a (a iH v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def g0:=L iJ (m 4 (k 87))
def g1:=L v7 (k 341)
def bl:=G (m 2 (s (m 3 v4) iT)) (a (m 3 (s v16 v0)) v6)
def g2:=L iU iN
def hf:=L (a (k 341) z1) v7
def dG:=L v6 z0
def hg:=L (m 4 (a (k 85) z1)) iJ
def bX:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bY:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cz:=L (a z0 z1) v6
def eS:=L (m 4 (a (k 87) z1)) iJ
def cd:=L (a z0 z1) v16
def bu:=L v2 z0
def g3:=L (a z1 z1) v16
def cA:=L (a (k 212) z1) v3
def g4:=L iJ (m 4 (k 88))
def dH:=L (m 4 (a (k 88) z1)) iJ
def d4:=L iV iN
def hi:=L (m 4 (a (k 89) z1)) iJ
def hj:=L (a (k 277) z1) v9
def eT:=L z1 v5
def eU:=L iJ (m 4 (k 85))
def hk:=L v9 (k 305)
def eV:=L (a (k 213) z1) v3
def hl:=L v3 (k 213)
def g6:=L (a (k 172) z1) v4
def d5:=L iL iG
def cB:=L (s (s (s iD (k 31)) (m 15 v16)) (m 20 iG)) (m 2 v9)
def hm:=L v9 (k 798)
def hn:=L v16 z0
def ho:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def hp:=L (a (k 798) z1) v9
def hq:=E v2 z1
def hr:=E v16 z1
def cC:=L (k 2) iL
def eW:=L (s (s (s iD (k 31)) (m 15 v16)) (m 20 iL)) (m 2 v9)
def hs:=L v16 z1
def ht:=L (k 2) v16
def hu:=L (s (s (s iD (k 21)) (m 15 v16)) (m 20 iG)) (m 2 v9)
def eX:=L (s (s (s iD (k 21)) (m 15 v16)) (m 20 iL)) (m 2 v9)
def hv:=L v3 (k 220)
def g8:=L iN (m 2 (k 104))
def eY:=L (a (k 220) z1) v3
def hw:=L v9 (k 324)
def hx:=L v16 (k 68)
def hy:=L (a (k 324) z1) v9
def hz:=L (a (k 68) z1) v16
def hA:=L (m 2 (a (k 104) z1)) iN
def cD:=L iG z0
def cE:=L (s (s (a (m 5 (a (a iH v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def d7:=L (m 8 (k 256)) iC
def hC:=E v11 iF
def eZ:=L iO v15
def d8:=L (m 4 (s (s (a v16 iT) v7) v4)) v17
def hD:=L v17 (k 256)
def hE:=L v17 iF
def hF:=L v17 iI
def g9:=L (s v17 (k 256)) v13
def ga:=L (s v17 iF) v14
def hI:=L (a iO (m 2 v17)) v15
def B:Int:=19362627636
def D:Int:=19922026272
def I:Int:=3320337516
def J:Int:=6508996308
def N:Int:=31822905096
def W:Int:=10607635032
def b2:Int:=1106779172
def b3:Int:=2169665436
def b4:Int:=299210751576
def b5:Int:=6454209212
def b6:Int:=6640675424
def b8:Int:=99736917192
def bg:Int:=5579612740
def bi:Int:=210394752212
def bm:Int:=43006338012
def bn:Int:=16738838220
def bp:Int:=35065786702
def bs:Int:=80739994362
def bw:Int:=26913331454
def bx:Int:=27898063700
def bz:Int:=52598688053
def bA:Int:=8369419110
def bE:Int:=10848327180
def bF:Int:=14335446004
def bG:Int:=33203377120
def bH:Int:=5533895860
def bI:Int:=105197360106
def bJ:Int:=32271046060
def bK:Int:=40762276240
def bL:Int:=70131637404
def bP:Int:=16000
def bQ:Int:=2789806370
def bR:Int:=53038175160
def bT:Int:=280526389616
def bU:Int:=3541498928
def bZ:Int:=62191022094
def cf:Int:=12228682872
def cg:Int:=149605375788
def ch:Int:=1660168758
def ci:Int:=2038113812
def cj:Int:=3254498154
def ck:Int:=341999202
def cl:Int:=35350818037
def cm:Int:=37733656350
def cn:Int:=428552948556
def co:Int:=9681313818
def cp:Int:=9961013136
def cq:=-27841063833
def cr:Int:=109078638172
def cs:Int:=140263754808
def ct:Int:=197574739744
def cu:Int:=6114341436
def cv:Int:=70130837404
def cw:Int:=886403814400
def cH:Int:=0xf3da2232ac
def cI:Int:=12908418424
def cJ:Int:=13281350848
def cK:Int:=149605435788
def cL:Int:=171015601
def cM:Int:=199473834384
def cN:Int:=21215270064
def cO:Int:=2213558344
def cP:Int:=24457365744
def cQ:Int:=299210719576
def cR:Int:=335549624708
def cS:Int:=4339330872
def cT:Int:=440034795200
def cU:Int:=8152455248
def cV:Int:=937375228320
def cW:Int:=99660265012
def d9:=-83523191499
def da:Int:=112365115108
def db:Int:=153052968196
def dc:Int:=15911452548
def dd:Int:=172968154940
def de:Int:=210394304212
def df:Int:=24457157744
def dg:Int:=28670924008
def dh:Int:=498684585960
def di:Int:=53826662908
def dj:Int:=55023299092
def dk:Int:=74802717894
def dM:Int:=109079438172
def dN:Int:=1104369228096
def dO:Int:=1139997340
def dP:Int:=117171955540
def dQ:Int:=12577885450
def dR:Int:=133910608160
def dS:Int:=139490222500
def dT:Int:=1394903185
def dU:Int:=1394903585
def dV:Int:=1402242652888
def dW:Int:=140262954808
def dX:Int:=161479988724
def dY:Int:=164329150007
def dZ:Int:=167217382599
def e0:Int:=16738843020
def e1:Int:=19526988924
def e2:Int:=20730340698
def e3:Int:=208114709378
def e4:Int:=217604983260
def e5:Int:=242219983086
def e6:Int:=24457141744
def e7:Int:=24457205744
def e8:Int:=250612914904
def e9:Int:=251082669300
def ea:Int:=27511585546
def eb:Int:=292853051260
def ec:Int:=315592080318
def ed:Int:=3347767004
def ee:Int:=3347768604
def ef:Int:=334776860400
def eg:Int:=334777023600
def eh:Int:=378038496288
def ei:Int:=4076227624
def ej:Int:=411962135640
def ek:Int:=41460681396
def el:Int:=418471147500
def em:Int:=435210081720
def en:Int:=44171901525
def eo:Int:=463795874436
def ep:Int:=474853703416
def er:Int:=5303817516
def es:Int:=554432244792
def et:Int:=55795735400
def eu:Int:=5579609540
def ev:Int:=569707147196
def ew:Int:=58087882908
def ey:Int:=59766078816
def ez:Int:=63238629828
def eA:Int:=66955384880
def eB:Int:=83694191100
def eC:Int:=83694223100
def eD:Int:=897632254728
def eE:Int:=929935190
def eF:Int:=95468715288
def eG:Int:=9961012548
def f8:=-11102225613
def f9:=-133536138502
def fa:=-139319342899
def fb:=-167217382599
def fc:=-210394752212
def fd:=-222671526797
def fe:=-23191387883
def ff:=-27407136109
def fg:=-33306676839
def fh:=-66784356479
def fi:=-96387404039
def fj:Int:=0xf23cebcba4
def fk:Int:=112662490100
def fl:Int:=116175765816
def fm:Int:=119532157632
def fo:Int:=1197714927308
def fp:Int:=1297375192320
def fq:Int:=139692700138
def fr:Int:=142258558153
def fs:Int:=146744194464
def ft:Int:=1496053757880
def fu:Int:=156478756840
def fv:Int:=159114525480
def fw:Int:=164784847856
def fx:Int:=1795264509456
def fy:Int:=181723892204
def fz:Int:=1888915992060
def fA:Int:=210394720212
def fB:Int:=239999976000
def fC:Int:=3127515892980
def fD:Int:=318683550712
def fE:Int:=388334763860
def fF:Int:=403699971810
def fG:Int:=420106114020
def fH:Int:=4754690190080
def fI:Int:=525986800530
def fJ:Int:=560824811764
def fK:Int:=822768540738
def fL:Int:=994352497005
@[reducible] def c0:List FQ.C:=[p [fM,cX] [1,1],p [cX,fM] [1,1],p [gY,hG] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f0,f1,i4] [4,1,1],p [f0,f1,i7] [4,1,1],p [f0,f1,ii] [4,1,1],p [cX,ip,gl] [2,1,1],p [fN,gE,gF] [1,1,1],p [r,gI,cx] [2,1,1],p [cX,gS,gU] [2,1,1],p [r,gV,cx] [2,1,1],p [fN,gZ,h2] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [h5,h8] [1,1],p [he,hh] [1,1],p [g5,g7] [1,1],p [g7,g5] [1,1],p [d6,hB,cx,hH] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [d6,hJ,hK,gb,gc] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [d6,ce,cF,cG,hL,hM,hN] [5,3,3,3,4,1,6],p [d6,ce,cF,hO,hP,hQ,hR] [5,3,3,4,1,3,6],p [r,hS,gd,hT,hU,hV,hW] [3,4,3,1,2,3,8],p [d6,ce,hX,hY,hZ,i0] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [r,ce,gd,i1,i2,gf,gb,i3] [3,1,3,1,2,2,6,4],p [r,dI,dJ,dK,dL,i5,bv,gf] [3,3,1,8,12,2,5,8]]
@[reducible] def c6:List FQ.C:=[p [r,ce,cF,cG,f2,f3,f4,i6,f5] [1,51,43,2,2,1,4,-1,1],p [r,ce,cF,i8,i9,ia,ib,ic,ie] [10,52,72,10,60,-10,1,2,40],p [r,ce,cF,cG,f2,f3,f4,ig,f5] [1,51,43,2,2,1,4,-1,1],p [r,ce,cF,cG,f2,f3,f4,ih,f5] [1,51,43,2,2,1,4,1,1],p [r,f6,g,cG,gg,gh,gi,gj,ij] [14,6,1,2,2,2,5,-1,1],p [r,f6,g,cG,gg,gh,gi,gj,ik] [14,6,1,2,2,2,5,-1,1],p [r,f6,dI,dJ,dK,dL,f7,il] [12,8,4,4,12,8,-3,12],p [r,dI,dJ,dK,dL,f7,im,io,gk] [3,3,1,4,4,-1,2,1,4]]
@[reducible] def c7:List FQ.C:=[p [r,iq,ir,it,iu,iv,iw,ix,iy,iz,gm] [2,16,60,56,-10,1,4,4,25,1,7]]
@[reducible] def c8:List FQ.C:=[p [r,gn,go,gp,gq,gr,gs,gu,gv,gw,gx,gy] [406,106,600,406,812,1624,203,60,4060,166,240,406],p [r,dI,dJ,dK,gz,dL,f7,gA,gB,gC,gD,gk] [292,292,92,316,80,584,-139,8,16,32,8,236]]
@[reducible] def c9:List FQ.C:=[p [t,c,w,bB,r,b,U,M,f,bo,eH,bb,eI,fO,b0,bq] [2,er,1084832718,1979092156,8152423248,49868458596,3320337712,bQ,ei,26913315454,bP,33086678546,bp,8794950609,3227104606,553389586],p [t,c,w,y,bB,r,b,M,f,bo,eH,bb,eI,fO,b7,ba] [2,er,1084832718,3227104606,1979092156,8152423248,49868458596,bQ,ei,26913315454,bP,33086678546,bp,8794950609,3320337712,553389586],p [t,c,w,y,bB,r,b,U,M,f,bo,eH,bb,eI,gG,gH] [2,er,1084832718,3227104606,1979092156,8152423248,49868458596,3320337712,bQ,ei,26913315454,bP,33086678546,bp,8794950609,553389586]]
@[reducible] def c10:List FQ.C:=[p [t,c,w,y,z,g,i,ca,b,U,bV,dl,bh,bc,b1,cb,bq] [4,W,b3,b5,fk,fE,fu,10926185792,b8,b6,bU,13732067988,4277115660,fw,ff,ci,b2],p [t,c,w,y,z,g,i,ca,b,bV,dl,bh,bc,b1,cb,b7,ba] [4,W,b3,b5,fk,fE,fu,10926185792,b8,bU,13732067988,4277115660,fw,ff,ci,b6,b2],p [t,c,w,y,z,g,i,b,U,bM,bh,bc,bN,b1,be,cb,bq] [12,N,J,B,eb,dN,es,b4,D,ez,bm,ej,eB,fi,bU,cu,I],p [t,c,w,y,z,g,i,b,bM,bh,bc,bN,b1,be,cb,b7,ba] [12,N,J,B,eb,dN,es,b4,ez,bm,ej,eB,fi,bU,cu,D,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,b1,be,o,dm,bq] [12,N,J,B,em,ev,b4,D,e9,bZ,dS,bm,fa,bg,cm,ef,I],p [t,c,w,y,g,i,b,bk,f,bb,bh,b1,be,o,dm,b7,ba] [12,N,J,B,em,ev,b4,e9,bZ,dS,bm,fa,bg,cm,ef,D,I],p [t,c,w,y,z,g,i,ca,b,U,f,bc,b1,o,dn,bq,gJ] [4,W,b3,b5,111205904646,311685645132,152704932132,bF,b8,b6,bp,167388414200,cq,bw,bQ,b2,bx],p [t,c,w,y,z,g,b,U,bV,f,bb,bc,bN,b1,o,bq,fP] [4,W,b3,b5,269876863672,211252615812,b8,b6,bg,bp,219660285012,55796159400,bg,f8,bw,b2,58972347924],p [t,c,w,y,z,g,b,U,bk,f,bb,bc,b1,o,bq,gK,gL] [4,W,b3,b5,375889505732,339583708832,b8,b6,bx,bp,180602995832,167388414200,cq,bw,b2,bQ,ek],p [t,c,w,y,z,i,b,U,bV,f,bc,bN,b1,o,bq,gM,fP] [4,W,b3,b5,20037633544,75471991680,b8,b6,2226396616,bp,22263998160,2226396616,-4395793365,bw,b2,3353216124,65678780172],p [t,c,w,y,z,g,i,ca,b,U,bk,f,b1,o,bq,gN,gO] [4,W,b3,b5,13562649696,32704928132,152704916132,42233525704,b8,b6,55796143400,bp,cq,bw,b2,1394903985,1394902385],p [t,c,w,y,z,g,i,b,U,f,bc,bN,b1,o,cY,bq,gP] [4,W,b3,b5,98029701104,dd,235626294924,b8,b6,bp,dg,dj,cq,bw,bF,b2,bQ],p [t,c,w,y,z,g,i,ca,b,U,bk,f,bc,b1,o,bq,gQ] [12,N,J,B,235974490988,516585979896,541808987496,bm,b4,D,55796127400,bI,167388478200,d9,bs,I,dT],p [t,c,w,y,z,g,i,ca,b,U,bk,f,bc,b1,o,bq,gR] [24,63645810192,13017992616,38725255272,583541236776,1256356469392,0xfc4caa1ad0,86012676024,598421503152,39844052544,55796127400,fA,446369211200,-167046382998,dX,6640675032,dT],p [t,c,w,y,z,g,i,b,bV,f,bc,b1,be,o,dn,b7,ba] [60,fv,32544981540,96813138180,fL,fH,fC,ft,16953272120,fI,fz,-313964254005,10558377426,fF,17532893351,99610131360,16601687580],p [t,c,w,y,g,i,b,U,bk,dp,f,bb,b1,be,o,dq,bq] [36,eF,e1,ew,eh,dV,eD,ey,el,eo,ec,et,fd,eu,e5,e0,eG]]
@[reducible] def c11:List FQ.C:=[p [t,c,w,y,g,i,b,bk,dp,f,bb,b1,be,o,dq,b7,ba] [36,eF,e1,ew,eh,dV,eD,el,eo,ec,et,fd,eu,e5,e0,ey,eG],p [t,c,w,y,g,i,b,U,f,bb,bc,bN,b1,o,cY,dr,bq] [4,W,b3,b5,dd,e3,b8,b6,bp,ea,dg,dj,cq,bw,bF,bQ,b2],p [t,c,w,y,g,i,b,f,bb,bc,bN,b1,o,cY,dr,b7,ba] [4,W,b3,b5,dd,e3,b8,bp,ea,dg,dj,cq,bw,bF,bQ,b6,b2],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,b1,be,o,ds,bq] [12,N,J,B,eg,ep,b4,D,e4,bZ,dR,bm,fh,ed,cm,ee,I],p [t,c,w,y,g,i,b,bk,f,bb,bh,b1,be,o,ds,b7,ba] [12,N,J,B,eg,ep,b4,e4,bZ,dR,bm,fh,ed,cm,ee,D,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,b1,be,o,dt,bq] [4,W,b3,b5,dP,dY,b8,b6,eC,e2,en,bF,fe,eE,dQ,dU,b2],p [t,c,w,y,g,i,b,bk,f,bb,bh,b1,be,o,dt,b7,ba] [4,W,b3,b5,dP,dY,b8,eC,e2,en,bF,fe,eE,dQ,dU,b6,b2],p [t,c,w,y,z,g,i,ca,b,U,bV,dl,bh,bc,bS,cb,ba] [4,W,b3,b5,fk,fE,fu,10926185792,b8,b6,bU,13732067988,4277115660,fw,ff,ci,b2],p [t,c,w,y,z,g,i,b,U,bM,bh,bc,bN,bS,be,cb,ba] [12,N,J,B,eb,dN,es,b4,D,ez,bm,ej,eB,fi,bU,cu,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bS,be,o,dm,ba] [12,N,J,B,em,ev,b4,D,e9,bZ,dS,bm,fa,bg,cm,ef,I],p [t,c,w,y,z,g,i,b,U,bV,f,bc,bS,be,o,dn,ba] [60,fv,32544981540,96813138180,fL,fH,fC,ft,99610131360,16953272120,fI,fz,-313964254005,10558377426,fF,17532893351,16601687580],p [t,c,w,y,g,i,b,U,bk,dp,f,bb,bS,be,o,dq,ba] [36,eF,e1,ew,eh,dV,eD,ey,el,eo,ec,et,fd,eu,e5,e0,eG],p [t,c,w,y,g,i,b,U,f,bb,bc,bN,bS,o,cY,dr,ba] [4,W,b3,b5,dd,e3,b8,b6,bp,ea,dg,dj,cq,bw,bF,bQ,b2],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bS,be,o,ds,ba] [12,N,J,B,eg,ep,b4,D,e4,bZ,dR,bm,fh,ed,cm,ee,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bS,be,o,dt,ba] [4,W,b3,b5,dP,dY,b8,b6,eC,e2,en,bF,fe,eE,dQ,dU,b2],p [t,c,w,y,z,g,i,gT,b,U,bV,dl,bh,bc,bW,cb,ba] [12,N,J,B,370766027676,1208709034748,469436270520,21852371584,b4,D,10624496784,19343832380,45609904356,494354543568,82221408327,cu,I]]
@[reducible] def c12:List FQ.C:=[p [t,c,w,y,z,g,i,b,U,bM,bh,bc,bN,bW,be,cb,ba] [12,N,J,B,eb,dN,es,b4,D,ez,bm,ej,eB,96387404039,bU,cu,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bW,be,o,dm,ba] [12,N,J,B,em,ev,b4,D,e9,bZ,dS,bm,139319342899,bg,cm,ef,I],p [t,c,w,y,z,g,i,b,U,bV,f,bc,bW,be,o,dn,ba] [60,fv,32544981540,96813138180,fL,fH,fC,ft,99610131360,16953272120,fI,fz,313964254005,10558377426,fF,17532893351,16601687580],p [t,c,w,y,g,i,b,U,bk,dp,f,bb,bW,be,o,dq,ba] [36,eF,e1,ew,eh,dV,eD,ey,el,eo,ec,et,222671526797,eu,e5,e0,eG],p [t,c,w,y,g,i,b,U,f,bb,bc,bN,bW,o,cY,dr,ba] [4,W,b3,b5,dd,e3,b8,b6,bp,ea,dg,dj,27841063833,bw,bF,bQ,b2],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bW,be,o,ds,ba] [12,N,J,B,eg,ep,b4,D,e4,bZ,dR,bm,66784356479,ed,cm,ee,I],p [t,c,w,y,g,i,b,U,bk,f,bb,bh,bW,be,o,dt,ba] [4,W,b3,b5,dP,dY,b8,b6,eC,e2,en,bF,23191387883,eE,dQ,dU,b2],p [e,b0,j,i,b,bt,d,M,b9,f,bo,bO,b7,h,fQ,cZ,fR] [12,J,B,96000,cQ,32000,D,bn,df,208000,de,N,fD,cK,cL,bi,I],p [e,b0,i,b,bt,d,M,b9,f,bo,bO,b7,h,b1,cZ,cc,l] [12,J,96000,cQ,32000,D,bn,df,208000,de,N,fD,cK,cL,bi,B,I],p [e,b0,j,i,b,bt,d,M,b9,f,bo,h,b1,cZ,d0,du,l] [12,J,B,96000,cQ,32000,D,bn,df,208000,de,cK,cL,bi,fD,-31822905096,I],p [e,b0,j,i,b,bt,d,M,b9,f,bo,h,b1,cZ,dv,dw,l] [12,J,B,96000,cQ,32000,D,bn,df,208000,de,cK,cL,bi,-308075915680,W,I],p [e,b0,j,i,b,bt,d,M,b9,f,bo,h,b1,cZ,eJ,dx,l] [12,J,B,96000,cQ,32000,D,bn,df,208000,de,cK,cL,bi,286860645616,N,I],p [e,j,r,b,d,M,f,bo,bO,b7,h,gW,dy,dz,bS,A,l] [4,b5,86436363900,99736909192,b6,bg,cU,di,W,19791457004,66173293092,8000,53826774908,16304806496,57003867,b3,b2],p [e,c,z,r,b,d,M,f,dA,h,bC,bD,d1,x,gX,h0,fS] [6,dc,24457557744,40369757181,cg,cp,bA,cf,40369997181,50345160150,ck,bP,64827378925,66964429404,cj,co,ch],p [e,c,b0,z,r,b,bt,d,M,b9,h,x,eK,cc,d2,h1,bv] [12,N,J,352000,420789056424,cQ,32000,D,bn,cP,359999836000,133928858808,cL,B,I,bi,fA]]
@[reducible] def c13:List FQ.C:=[p [t,c,r,b,U,M,b9,fT,bj,fU,fV,bh,bc,fW,d,A,cc] [1,2651908758,2532862851,24934229298,1660168856,dT,ci,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,276694793],p [t,c,r,b,M,b9,fT,bj,fU,fV,bh,bc,fW,d,A,b7,ba] [1,2651908758,2532862851,24934229298,dT,ci,8000,14999974500,2532886851,8000,14999990500,8000,56999867,542416359,1613552303,1660168856,276694793],p [e,b0,j,z,r,b,bt,d,M,b9,bj,bd,bO,b7,h,fQ,d3,fR] [20,bE,bJ,cs,cv,cn,bL,bG,bx,bK,bT,bi,bR,e8,cr,cl,bi,bH],p [e,b0,z,r,b,bt,d,M,b9,bj,bd,bO,b7,h,b1,d3,cc,l] [20,bE,cs,cv,cn,bL,bG,bx,bK,bT,bi,bR,e8,cr,cl,bi,bJ,bH],p [e,b0,j,z,r,b,bt,d,M,b9,bj,bd,h,b1,d3,d0,du,l] [20,bE,bJ,cs,cv,cn,bL,bG,bx,bK,bT,bi,cr,cl,bi,e8,-53038175160,bH],p [e,b0,j,z,r,b,bt,d,M,b9,bj,bd,h,b1,d3,dv,dw,l] [20,bE,bJ,cs,cv,cn,bL,bG,bx,bK,bT,bi,cr,cl,bi,-232933523184,17679391720,bH],p [e,b0,j,z,r,b,bt,d,M,b9,bj,bd,h,b1,d3,eJ,dx,l] [20,bE,bJ,cs,cv,cn,bL,bG,bx,bK,bT,bi,cr,cl,bi,ct,bR,bH],p [e,b0,j,g,i,b,d,bf,bM,f,bd,bO,h,dy,dz,eL,bW,l] [4,b3,b5,38284524872,83479004256,b8,b6,bg,37087824688,cU,bg,W,69225895876,34035317904,13777804540,eA,11102225613,b2],p [e,b0,j,g,i,b,d,bf,bM,f,bd,bO,h,dy,dz,eL,h3,l] [4,b3,b5,38284524872,83479004256,b8,b6,bg,37087824688,cU,bg,W,69225895876,34035317904,13777804540,eA,11102225613,b2],p [e,b0,j,g,i,b,d,bf,bM,f,bd,bO,h,dy,dz,eL,cy,l] [4,b3,b5,38284524872,83479004256,b8,b6,bg,37087824688,cU,bg,W,69225895876,34035317904,13777804540,eA,11102225613,b2],p [e,c,r,i,b,d,M,f,bo,b7,h,bC,bD,A,dB,dC,h4,d2] [6,dc,e6,e7,cg,cp,bA,cf,bs,143430322808,dk,ck,bP,cj,co,bz,bz,ch],p [e,c,r,i,b,d,M,f,bo,b7,h,bC,bD,dD,cc,dC,h6,eM] [6,dc,e6,e7,cg,cp,bA,cf,bs,143430322808,dk,ck,bP,cj,co,bz,bz,ch],p [e,c,r,i,b,d,M,f,bo,h,bC,bD,x,dD,fX,dC,fY,eN] [6,dc,e6,e7,cg,cp,bA,cf,bs,dk,ck,bP,66964429404,cj,co,bz,bz,ch],p [e,r,i,b,d,M,f,bo,bO,h,bC,bD,h7,dE,d0,dF,dC,fY] [6,e6,e7,cg,cp,bA,cf,bs,dc,dk,ck,bP,cj,co,13971621096,ch,bz,36342538565],p [e,z,r,b,d,M,f,dA,h,bC,bD,d1,dE,d0,dF,eO,eP,du] [6,24457557744,40369757181,cg,cp,bA,cf,40369997181,50345160150,ck,bP,64827378925,co,13971621096,ch,cj,13001651334,-15911452548],p [e,z,r,b,d,M,f,dA,h,bC,bD,d1,dE,dF,eO,eP,dv,dw] [6,24457557744,40369757181,cg,cp,bA,cf,40369997181,50345160150,ck,bP,64827378925,co,ch,cj,13001651334,-8667803580,er]]
@[reducible] def c14:List FQ.C:=[p [e,r,b,d,M,b9,bj,dA,bO,h,bC,bD,d1,dE,dF,eO,eP,dx] [6,52598536053,cg,cp,bA,cf,192000,52598776053,1939831452,dk,ck,bP,52598600053,co,ch,cj,13001651334,13971621096],p [e,c,j,g,bt,d,M,b9,f,bd,b7,h,fZ,h9,q,bS,A,l] [12,N,B,659211039576,40526229616,D,bn,10444022274,14013343470,60789344424,246334352000,278947696768,129342260980,319473770384,-190131605404,85105244899,J,I],p [e,c,b0,j,z,r,b,bt,d,M,b9,bj,bd,b7,h,q,ha,eM] [20,bR,bE,bJ,cs,cv,cn,bL,bG,bx,bK,bT,bi,ct,cr,fc,cl,bH],p [e,c,z,r,b,bt,d,M,b9,bj,bd,b7,h,q,hb,A,dB,eN] [20,bR,cs,cv,cn,bL,bG,bx,bK,bT,bi,ct,cr,fc,cl,bE,bJ,bH],p [e,c,b0,g,b,d,M,b9,bj,bd,b7,h,fZ,q,eK,cc,d2,hc] [12,N,J,140263498808,158947540768,D,bn,cP,210394624212,140263114808,286860581616,79473926384,70131605404,-210394720212,35236802303,B,I,140263114808],p [e,c,b0,z,b,bt,d,M,bM,bo,b7,h,q,eK,cc,d2,hd,eQ] [20,bR,bE,210394592212,cn,bL,bG,bx,70132277404,280525589616,ct,38947800768,fc,cl,bJ,bH,bK,bi],p [e,c,j,r,eR,b,d,bj,bd,b7,h,q,V,A,br,l,g0,g1] [4,W,b5,365851048624,278980733000,b8,b6,84032899684,42233445704,541989277072,77766542296,-293316115004,-55739127533,b3,bg,b2,14165995712,628092911404],p [e,c,j,z,g,b,d,bf,h,bl,q,x,V,A,br,l,bv,g2] [12,N,B,41616665348,68240102556,b4,D,10624496784,428240066556,151052779868,494354543568,518426826472,-82221408327,J,cu,I,149251305852,128002312284],p [e,c,j,g,b,d,bf,h,bl,q,x,V,A,l,bv,hf,dG,hg] [12,N,B,459159096588,b4,D,bn,819159060588,120348120064,377783198412,408102775376,fg,J,I,dX,176917043772,532466666516,cP],p [e,c,j,i,b,d,bl,q,bX,bY,x,V,A,br,l,bv,g0,cz] [12,N,B,56382679116,b4,D,226747320278,763936151934,75904321221,32897983209,cw,fb,J,bn,I,128002312284,42497987136,525842913584],p [e,c,j,eR,b,d,bf,bj,bd,b7,h,q,V,A,br,l,eS,g1] [332,880433707656,535699364596,8521358894040,8278164126936,551176060192,365851048624,0x9abbe8fe94c,4968780187928,21570642885040,4991218816072,-0xb7e83bd0b74,-1699539196247,180082231188,97256808796,91862671276,287626550400,22863627756612],p [e,c,j,g,b,d,bf,h,bl,q,x,V,A,l,bv,eS,cd,dG] [12,N,B,370700574702,b4,D,bn,730700538702,90861946102,200866154640,172213383680,fg,J,I,dX,cP,88458521886,473494318592],p [e,c,j,b,d,bf,q,x,V,A,br,l,bv,eS,cz,bu,g3,cA] [632,1676006335056,0xed6ebbe008,0xe550bcbd370,0xf44ac92740,576169012656,-1333958270964,4385670021960,2445714824703,342807138888,305409800264,174871109176,7893793138936,66448728128,9982437632144,18959998104000,3437176284940,26572579494676],p [e,c,j,b,d,bl,q,x,V,A,br,l,bv,cd,g4,cz,bu,cA] [8,cN,cI,cM,cJ,192056337552,617629694052,556319943768,-98497280379,cS,11159225480,cO,85334874856,bF,28331991424,347589422144,fB,51923898748],p [e,c,j,b,d,bf,h,q,x,V,A,br,l,bv,dH,cA,bu,g3] [664,1760867415312,0xf9745735e8,0xf0ed21079b0,1102352120384,731702097248,9982437632144,-2412380222116,2585969743144,2316828546659,360164462376,194513617592,183725342552,8546198807544,575253100800,22863627756612,9937560375856,4116650407324],p [e,c,j,g,i,b,d,bf,h,x,V,A,l,d4,bv,cd,cA,hi] [4,W,b5,32704912132,49443686352,b8,b6,bg,103261213780,44642952936,5636620607,b3,b2,47813122444,di,bg,eA,cU]]
@[reducible] def c15:List FQ.C:=[p [e,c,j,g,b,d,bf,h,bl,q,x,V,A,l,bv,cd,dH,dG] [12,N,B,370700574702,b4,D,bn,730700538702,90861946102,200866154640,172213383680,fg,J,I,dX,88458521886,cP,473494318592],p [e,c,j,d,bf,x,V,A,br,l,d4,bv,cd,dH,cA,bu,cz,cx] [316,838003167528,509882527748,524613358496,387821423520,3526793281944,657164959713,171403569444,52967982940,87435554588,2929748946036,4146370403852,652661338220,432172032832,7831938586640,9479999052000,7522020093340,7879216458168],p [e,c,j,b,d,x,V,A,br,l,d4,bv,cd,cA,bu,hj,cz,gc] [4,W,b5,217829474976,b6,44642952936,10247576927,b3,ci,b2,29369297164,49750435284,10190569060,122286860720,119999988000,bU,89428344820,118092557784],p [e,c,j,z,r,b,d,bo,q,x,V,A,br,l,eT,eU,hk,eV] [40,106076350320,64542092120,849342652980,3568946471472,997369171920,66406754240,1199999880000,350657867020,1147745263400,263563478935,21696654360,70131573404,11067791720,801996397728,199001741136,bF,3857236857220],p [e,c,j,g,b,d,bM,h,q,bY,x,V,A,br,l,g2,eU,hl] [8,cN,cI,0xfc90f13144,cM,cJ,85334874856,1324763460484,55796127400,380186494628,1721624139184,-433272007001,cS,11159225480,cO,408857386636,28331991424,1287175007740],p [e,c,j,z,r,b,d,bo,q,x,V,A,br,l,eT,eQ,eU,eV] [8,cN,cI,155533084592,576169012656,cM,cJ,fB,ek,172207268664,45544972785,cS,11159225480,cO,154665101144,bF,28331991424,628092911404],p [e,c,j,z,r,b,d,bf,bo,q,x,V,A,br,l,eT,eQ,eV] [8,cN,cI,127201093168,16612182032,cM,cJ,7082997856,fB,-15203301452,58879302968,31378977073,cS,ei,cO,140499105432,42667437428,344772997164],p [e,c,j,g,b,d,bf,bM,h,q,bY,x,V,A,br,l,g6,g4] [1132,3001960714056,1826541206996,3160436034976,28225547565336,1879311144992,908619045020,0xca2830cb074,37120432638976,4260675847020,9373488674644,58649262073504,-8505220731679,614015318388,670411360400,313218505676,20699372253936,374500606416],p [e,c,j,g,i,b,d,bf,bM,h,q,bY,x,V,A,l,g6,dH] [4,W,b5,94080684272,134082272080,b8,b6,bg,di,79998400192,bg,12275154428,104902796128,f8,b3,b2,71247502352,cU],p [e,c,j,g,i,b,d,f,h,q,x,V,A,o,d5,cB,l,hm] [20,bR,bJ,5400133104108,2594868887948,dh,bG,175328933510,2353290235100,1753289815100,3729794394880,-701030894705,bE,134566657270,0xf4ee882924,70131589404,bH,da],p [e,c,j,g,b,d,f,h,bl,q,x,V,A,o,cB,l,d4,hn] [8,cN,cI,54830268015,cM,cJ,70131573404,294830244015,33670899517,223184573600,400971455004,-55682127666,cS,di,bg,cO,161422387306,66375747649],p [e,c,j,b,d,f,h,q,x,V,A,o,ho,cB,l,bu,cd,dG] [12,N,B,b4,D,bI,290726318196,db,cT,d9,J,bs,fy,bA,I,69273645804,da,322844774612],p [e,c,j,b,d,f,q,x,V,A,o,d5,l,d4,hp,bu,cd,cz] [4,W,b5,b8,b6,bp,-10131515404,24379922128,56999867,b3,bw,10131547404,b2,39736995192,bg,109868440596,20263062808,109868568596],p [e,c,j,i,b,d,b9,h,q,bX,x,V,A,cB,l,hq,hr,bv] [12,N,B,322844774612,b4,D,cP,cK,db,fy,cT,d9,J,bA,I,-839345815216,69358777096,fA],p [e,c,j,bB,b,d,f,bl,q,x,V,A,o,cC,eW,l,bu,hs] [12,N,B,730042139513,b4,D,bI,174556137202,502165242600,cT,d9,J,bs,239808982701,bA,I,767197328901,bZ],p [e,c,j,bB,b,d,f,q,x,V,A,o,cC,l,bu,ht,d5,hu] [12,N,B,468207933710,b4,D,bI,db,cT,d9,J,bs,327087051302,I,505363123098,da,fy,bA]]
@[reducible] def c16:List FQ.C:=[p [e,c,j,d,f,q,bY,x,V,A,o,cC,l,bu,eX,hv,cx,cX] [4,W,b5,b6,bp,-27898063700,ek,154689551120,-30845296103,b3,bw,7065862196,b2,182861977596,bQ,12016929080,b8,78751283328],p [e,c,j,bB,b,d,f,b7,q,V,A,o,l,bu,eX,g8,eY,hw] [4,W,b5,690523740320,b8,b6,bp,157987995144,-101315474040,76043613397,b3,bw,b2,322630936080,10131547404,335130322756,709208350280,14683482068],p [e,c,j,bB,r,b,d,f,q,x,V,A,o,l,bu,eX,eY,hx] [8,cN,cI,123447552408,29366964136,cM,cJ,70131573404,-14335446004,60615013864,31595940935,cS,di,cO,351592230800,bg,349112274404,ek],p [e,c,j,b,d,f,b7,q,bY,V,A,o,l,bu,g8,eY,hy,hz] [10,26519087580,16135523030,249342292980,16601688560,87664466755,178261200256,-165197386106,10131547404,28777431939,5424163590,67283328635,2766947930,299999970000,144934291298,114539729086,13949031850,165197386106],p [e,c,j,bB,d,bf,f,q,bY,x,V,A,o,cC,l,bu,hA,cx] [4,W,b5,20269730076,b6,bg,bp,bg,12275154428,104902796128,f8,b3,bw,57171877540,b2,177171865540,71247502352,b8],p [e,c,j,g,i,b,d,f,h,bl,q,x,V,A,o,cD,cE,l] [12,N,B,cV,cW,b4,D,bI,fo,cR,cH,cw,fb,J,bs,bm,bn,I],p [e,c,j,bB,g,b,d,f,h,bl,q,x,V,A,o,cD,cE,l] [12,N,B,cW,cV,b4,D,bI,fp,cR,cH,cw,fb,J,bs,bm,bn,I],p [e,c,b0,j,g,i,b,d,bf,bd,h,bl,q,bX,x,cy,br,l] [4,W,b3,b5,93915579996,43017694788,b8,b6,bU,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,ci,b2],p [e,c,b0,j,g,i,b,d,f,h,q,bX,x,cy,o,d5,cB,l] [12,N,J,B,700628261024,253485997516,b4,D,bI,288322989980,db,da,cT,83523191499,bs,69358777096,bA,I],p [e,c,b0,j,bB,b,d,bf,f,h,q,bY,x,cy,o,cC,eW,l] [396,0xf4822ae008,214796878164,638966711988,0xeedc8584ce8,9873954802008,657426866976,18025393620,3471512883498,0xfe57d4ab480,-2653755944580,3780150373044,0xcf1d1871980,2702189138607,2664419813946,254762486896,267178133820,109571138028],p [e,c,b0,j,g,i,b,d,f,h,bl,q,x,cy,o,cD,cE,l] [12,N,J,B,cV,cW,b4,D,bI,fo,cR,cH,cw,dZ,bs,bm,bn,I],p [e,c,b0,j,bB,g,b,d,f,h,bl,q,x,cy,o,cD,cE,l] [12,N,J,B,cW,cV,b4,D,bI,fp,cR,cH,cw,dZ,bs,bm,bn,I],p [e,c,b0,j,g,i,b,d,bf,bd,h,bl,q,bX,x,d7,br,l] [4,W,b3,b5,93915579996,43017694788,b8,b6,bU,16583478428,116312472492,52711925908,155284367284,9500480572,144363983872,27407136109,ci,b2],p [e,c,b0,j,g,i,b,d,f,h,q,bX,x,d7,o,d5,cB,l] [12,N,J,B,700628261024,253485997516,b4,D,bI,288322989980,db,da,cT,83523191499,bs,69358777096,bA,I],p [e,c,b0,j,bB,b,d,bf,f,h,q,bY,x,d7,o,cC,eW,l] [396,0xf4822ae008,214796878164,638966711988,0xeedc8584ce8,9873954802008,657426866976,18025393620,3471512883498,0xfe57d4ab480,-2653755944580,3780150373044,0xcf1d1871980,2702189138607,2664419813946,254762486896,267178133820,109571138028],p [e,c,b0,j,g,i,b,d,f,h,bl,q,x,d7,o,cD,cE,l] [12,N,J,B,cV,cW,b4,D,bI,fo,cR,cH,cw,dZ,bs,bm,bn,I]]
@[reducible] def c17:List FQ.C:=[p [e,c,b0,j,bB,g,b,d,f,h,bl,q,x,d7,o,cD,cE,l] [12,N,J,B,cW,cV,b4,D,bI,fp,cR,cH,cw,dZ,bs,bm,bn,I],p [e,b0,j,r,b,d,M,b9,bf,bj,bd,h,bl,q,bX,hC,du,eZ] [72,39053977848,fl,fK,fx,fm,99920030517,fs,512998803,fG,fJ,fj,fr,f9,fq,-223470787344,-190937430576,19922025096],p [e,b0,j,r,b,d,M,b9,bf,bj,bd,h,bl,q,bX,dv,dw,eZ] [72,39053977848,fl,fK,fx,fm,99920030517,fs,512998803,fG,fJ,fj,fr,f9,fq,-159824977152,63645810192,19922025096],p [e,b0,j,r,b,d,M,b9,bf,bj,bd,h,bl,q,bX,eJ,dx,eZ] [72,39053977848,fl,fK,fx,fm,99920030517,fs,512998803,fG,fJ,fj,fr,f9,fq,32533356768,190937430576,19922025096]]
@[reducible] def c18:List FQ.C:=[p [e,c,z,g,b,d,M,b9,bj,bd,b7,h,bC,bD,A,dB,d8,hD,d2] [20,bR,dW,800000,dh,bG,bx,bK,bT,bi,ct,dM,dO,bL,bE,bJ,bz,bz,bH],p [e,c,z,g,b,d,M,b9,bj,bd,b7,h,bC,bD,dD,cc,d8,hE,eM] [20,bR,dW,800000,dh,bG,bx,bK,bT,bi,ct,dM,dO,bL,bE,bJ,bz,bz,bH],p [e,c,z,g,b,d,M,b9,bj,bd,b7,h,bC,bD,dD,fX,d8,hF,eN] [20,bR,dW,800000,dh,bG,bx,bK,bT,bi,ct,dM,dO,bL,bE,bJ,bz,bz,bH],p [e,c,z,ca,b,d,M,b9,bj,bd,b7,h,bC,bD,d1,g9,ga,d8,fS] [3,7955726274,26727032109,60000,74802687894,4980506568,4184709555,cu,25016191779,25871623944,18261033186,10674326838,170999601,8623882648,9479254813,1627249077,4840656909,6467905986,830084379],p [e,z,eR,b,d,M,b9,bj,bd,bO,h,bC,bD,dB,g9,ga,d0,hI,d8] [20,dW,800000,dh,bG,bx,bK,280523989616,210393952212,bR,dM,dO,bL,1588476907,bE,30682569153,e8,bH,bz]]
end _F640_1
private theorem _k19:FQ.allOk 1 _F640_1.c0=true:=by decide +kernel
private theorem _k20:FQ.allOk 2 _F640_1.c1=true:=by decide +kernel
private theorem _k21:FQ.allOk 3 _F640_1.c2=true:=by decide +kernel
private theorem _k22:FQ.allOk 4 _F640_1.c3=true:=by decide +kernel
private theorem _k23:FQ.allOk 6 _F640_1.c4=true:=by decide +kernel
private theorem _k24:FQ.allOk 7 _F640_1.c5=true:=by decide +kernel
private theorem _k25:FQ.allOk 8 _F640_1.c6=true:=by decide +kernel
private theorem _k26:FQ.allOk 10 _F640_1.c7=true:=by decide +kernel
private theorem _k27:FQ.allOk 11 _F640_1.c8=true:=by decide +kernel
private theorem _k28:FQ.allOk 15 _F640_1.c9=true:=by decide +kernel
private theorem _k29:FQ.allOk 16 _F640_1.c10=true:=by decide +kernel
private theorem _k30:FQ.allOk 16 _F640_1.c11=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F640_1.c12=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F640_1.c13=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F640_1.c14=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F640_1.c15=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F640_1.c16=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F640_1.c17=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F640_1.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x289:MixRules62 .aux 256 ⟨30000003000,5065773702,-29999997000,-56999867,17589901218,-17532885351,-57007867,0,2651908758,30000005000,1394903185,2038113812,-11160738234,1660168856,542416359,1613552303,0⟩ 276694793:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m1:=h.q.hr;have m3:=h.q.hX;have m5:=h.limit;have m6:=h.cz;have m7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,y4,o5,t2⟩|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩
   ·exact FQ.g17 _k32 0 w8 m0 m7 m6 w1 h.pay.pole.1 h.oddLimit un ue yn ezr erz q3 y4 o5 j4
   ·exact FQ.g17 _k32 1 w8 m0 m7 w1 h.pay.pole.1 h.oddLimit un ue yn ezr erz q3 y4 o5 j4 y8
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k25 0 w3 w6 w7 h.b0 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k19 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k29 0 w8 w9 m3 w3 w6 w7 m1 m7 m6 w0 av ezr erz q3 q5 q1
     ·exact FQ.g16 _k29 1 w8 w9 m3 w3 w6 w7 m1 m7 w0 av ezr erz q3 q5 q1 j2
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩|⟨q7,j6,y0⟩
      ·exact FQ.g16 _k29 2 w8 w9 m3 w3 w6 w7 m7 m6 um ezr erz az q3 q2 q1 j6
      ·exact FQ.g16 _k29 3 w8 w9 m3 w3 w6 w7 m7 um ezr erz az q3 q2 q1 j6 y0
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k29 4 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 q5 q1
     ·exact FQ.g16 _k29 5 w8 w9 m3 w6 w7 m7 m5 ut ez ezr q3 q2 q0 q5 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,j6⟩|q7|q7|q7
      ·exact False.elim (FQ.f1 _k19 1 q0 q7)
      ·exact False.elim (FQ.f3 _k21 0 q5 q7)
      ·exact FQ.g16 _k29 6 w8 w9 m3 w3 w6 w7 m1 m7 m6 ut erz q3 q0 j1 q1 q7
      ·rcases step53 p (351) with q4|q4
       ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
        ·exact False.elim (FQ.f8 _k25 1 w3 w6 w7 m5 hz.hw q3 q7 q4 q9)
        ·exact FQ.g16 _k29 7 w8 w9 m3 w3 w6 m7 m6 w0 ut ez erz az q3 q0 q1 q9
       ·rcases splitGap53 h.q.hp (by decide) (21) with q9|q9
        ·exact FQ.g16 _k29 8 w8 w9 m3 w3 w6 m7 m6 m5 ut ez erz q3 q0 q1 q7 q9
        ·exact FQ.g16 _k29 9 w8 w9 m3 w3 w7 m7 m6 w0 ut erz az q3 q0 q1 q4 q9
      ·exact FQ.g16 _k29 10 w8 w9 m3 w3 w6 w7 m1 m7 m6 m5 ut q3 q0 q1 q7 j6
      ·exact FQ.g16 _k29 11 w8 w9 m3 w3 w6 w7 m7 m6 ut erz az q3 q0 j3 q1 q7
      ·exact FQ.g16 _k29 12 w8 w9 m3 w3 w6 w7 m1 m7 m6 m5 ut erz q3 q0 q1 q7
      ·exact FQ.g16 _k29 13 w8 w9 m3 w3 w6 w7 m1 m7 m6 m5 ut erz q3 q0 q1 q7
     ·exact FQ.g16 _k29 14 w8 w9 m3 w3 w6 w7 m7 w0 ut erz q3 q2 q0 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k29 15 w8 w9 m3 w6 w7 m7 m6 m5 re ut ez q3 q2 q0 j1 q1
     ·exact FQ.g16 _k30 0 w8 w9 m3 w6 w7 m7 m5 re ut ez q3 q2 q0 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k30 1 w8 w9 m3 w6 w7 m7 m6 ut ez erz az q3 q0 j3 j1 q1
     ·exact FQ.g16 _k30 2 w8 w9 m3 w6 w7 m7 ut ez erz az q3 q0 j3 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k30 3 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
     ·exact FQ.g16 _k30 4 w8 w9 m3 w6 w7 m7 m5 ut ez ezr q3 q2 q0 j1 q1 j2
    ·rcases fee73 with ⟨q6,q1⟩|⟨q6,q1,j2⟩
     ·exact FQ.g16 _k30 5 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
     ·exact FQ.g16 _k30 6 w8 w9 m3 w6 w7 m7 m5 ut ez ezr q3 q2 q0 j1 q1 j2
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k25 2 w3 w6 w7 h.b0 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k19 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 7 w8 w9 m3 w3 w6 w7 m1 m7 m6 w0 av ezr erz q3 q5 q1
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩
      ·exact FQ.g16 _k30 8 w8 w9 m3 w3 w6 w7 m7 m6 um ezr erz az q3 q2 q1 j6
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 9 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 q5 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 10 w8 w9 m3 w3 w6 w7 m7 m6 w0 ut erz q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 11 w8 w9 m3 w6 w7 m7 m6 m5 re ut ez q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 12 w8 w9 m3 w6 w7 m7 m6 ut ez erz az q3 q0 j3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 13 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 14 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f8 _k25 3 w3 w6 w7 h.b0 h.so az hz.hw q3 q2)
   ·rcases h.cash67 with q0|⟨q0,q5⟩
    ·exact False.elim (FQ.f1 _k19 0 q2 q0)
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k30 15 w8 w9 m3 w3 w6 w7 h.q.ha m7 m6 w0 av ezr erz q3 q5 q1
   ·rcases h.zeros60 with ⟨q0,q5⟩|⟨q0,q5⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩|⟨q0,q5,j3,j1⟩
    ·rcases h.cash67 with q6|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 0 q0 q6)
     ·rcases fee73 with ⟨q7,j6⟩
      ·exact FQ.g16 _k31 0 w8 w9 m3 w3 w6 w7 m7 m6 um ezr erz az q3 q2 q1 j6
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 1 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 q5 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 2 w8 w9 m3 w3 w6 w7 m7 m6 w0 ut erz q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 3 w8 w9 m3 w6 w7 m7 m6 m5 re ut ez q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 4 w8 w9 m3 w6 w7 m7 m6 ut ez erz az q3 q0 j3 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 5 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
    ·rcases fee73 with ⟨q6,q1⟩
     ·exact FQ.g16 _k31 6 w8 w9 m3 w6 w7 m7 m6 m5 ut ez ezr q3 q2 q0 j1 q1
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q2,j0,j5⟩|⟨q2,j0,j5⟩|⟨q2,j0⟩
   ·exact FQ.g15 _k28 0 w8 w9 h.q.he.2 m0 m7 m6 w1 ut uv uk ez kwz q3 j0 j5
   ·exact FQ.g15 _k28 1 w8 w9 m3 h.q.he.2 m0 m7 w1 ut uv uk ez kwz q3 j0 j5
   ·exact FQ.g15 _k28 2 w8 w9 m3 h.q.he.2 m0 m7 m6 w1 ut uv uk ez kwz q2 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w7:=h.q.hv.2;have w9:=h.q.hL;have m0:=h.q.hi;have m3:=h.q.hX;have m6:=h.cz;have m7:=h.bi;have m9:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,y4⟩|⟨q3,y4⟩|⟨q3,y4,o5⟩|⟨q3,y4,o5⟩|⟨q3,y4⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q2|q2
   ·rcases fee73 with ⟨q0,q5⟩
    ·exact FQ.g16 _k31 7 w9 m3 w7 m7 m9 m6 w1 t8 ut uv cm hg ie q3 q2 q5
   ·rcases fee73 with ⟨q0,q5⟩
    ·exact FQ.g17 _k32 2 w9 m3 w3 m0 m7 m9 m6 w1 t8 un av cm hg ie q3 q2 q5
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q2|q2
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q1,j2⟩
     ·exact FQ.g16 _k31 8 w9 w7 m7 m9 m6 w1 t8 ut uv cm hg ie q3 q2 q0 j2
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 2 q0 q6)
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k31 9 w9 m3 w7 m7 m9 m6 w1 t8 ut uv ie q3 q2 q0 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k31 10 w9 m3 w7 m7 m9 m6 w1 t8 ut uv ie q3 q2 q6 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g16 _k31 11 w9 m3 w7 m7 m9 m6 w1 t8 ut uv ie q3 q2 q6 q1 y0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q1,j2⟩
     ·exact FQ.g17 _k32 3 w9 w3 m0 m7 m9 m6 w1 t8 un av cm hg ie q3 q2 q0 j2
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 2 q0 q6)
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g17 _k32 4 w9 m3 w3 m0 m7 m9 m6 w1 t8 un av ie q3 q2 q0 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g17 _k32 5 w9 m3 w3 m0 m7 m9 m6 w1 t8 un av ie q3 q2 q6 q1 y0
     ·rcases fee73 with ⟨q7,j6,y0⟩
      ·exact FQ.g17 _k32 6 w9 m3 w3 m0 m7 m9 m6 w1 t8 un av ie q3 q2 q6 q1 y0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q2|⟨q2,j0⟩|q2
   ·exact False.elim (FQ.f3 _k21 1 q3 q2)
   ·rcases fee73 with ⟨q0,q5,j3⟩|⟨q0,q5⟩
    ·exact FQ.g16 _k31 12 m3 m0 m7 m6 w1 ut uv cm hg ie ef gr her q2 j0 j3
    ·exact False.elim (FQ.f3 _k21 2 q2 q0)
   ·rcases fee73 with ⟨q0,q5,j3⟩|⟨q0,q5⟩
    ·exact False.elim (FQ.f3 _k21 3 q2 q0)
    ·exact FQ.g17 _k32 7 w9 m3 h.q.hv.1 w7 m7 m6 w0 um ut av cm ie gr her hw q2 q5
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q2,j0⟩
   ·exact FQ.g17 _k32 8 w9 m3 h.q.hv.1 w7 m7 m6 w0 um ut av cm ie gr her hw q3 j0
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q2,j0⟩
   ·exact FQ.g17 _k32 9 w9 m3 h.q.hv.1 w7 m7 m6 w0 um ut av cm ie gr her hw q3 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w1:=h.pay.pos;have w3:=h.q.he.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have m0:=h.q.hi;have m6:=h.cz;have m7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q8|q8
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) q8 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1⟩:=mixCell
     exact FQ.g18 _k37 0 w8 w3 h.q.hv.1 m7 m6 w1 t8 un av hg ie hk hs hL hX q2 q6 q1
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6⟩:=mixCell
      exact FQ.g17 _k32 10 w8 m0 w7 m7 m6 w1 ut uv hg ie hk hs hL hX q2 q7 j6
     ·have q6:=q2
      obtain ⟨q7,j6⟩:=mixCell
      exact False.elim (FQ.f2 _k20 0 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2,o0⟩:=mixCell
     exact FQ.g18 _k37 1 w8 w3 h.q.hv.1 m7 m6 w1 t8 un av hg ie hk hs wax1 wax2 q2 q6 o0
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact FQ.g17 _k32 11 w8 m0 w7 m7 m6 w1 ut uv hg ie hk hs wax1 wax2 q2 q7 y5
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact False.elim (FQ.f2 _k20 1 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2,o0⟩:=mixCell
     exact FQ.g18 _k37 2 w8 w3 h.q.hv.1 m7 m6 w1 t8 un av hg ie hk hs wax1 wax2 q2 q6 o0
    ·rcases nearDiv53 nuq with q0|⟨q0,q5⟩
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact FQ.g17 _k32 12 w8 m0 w7 m7 m6 w1 ut uv ie hk hs q8 wax1 wax2 q2 q0 y5
     ·have q6:=q2
      obtain ⟨q7,j6,y0,y5⟩:=mixCell
      exact False.elim (FQ.f2 _k20 2 hg q5 q7)
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q6,q1,j2⟩:=mixCell
     exact FQ.g18 _k37 3 w8 w3 h.q.hr m7 m6 w1 t8 un av hg ie hk hs rv lmu xmu q2 j2
    ·have q0:=q2
     obtain ⟨q6,q1,j2⟩:=mixCell
     exact FQ.g16 _k31 13 w8 w3 m0 m7 m6 w1 ut ur ie hk hs rv q8 wax0 wax1 j2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·exact FQ.g18 _k37 4 w3 h.q.ha m7 m6 w1 t8 un av cm ie hk hs hX lmu2 xmu2 q8 y2 q2
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q5⟩
    ·exact FQ.g17 _k32 13 m0 w7 m7 m6 w1 ut uv cm ie hk hs lmu2 xmu2 q8 y2 q2 q0
    ·rcases h.bucket hg with q6|⟨q6,q1⟩|⟨q6,q1⟩|⟨q6,q1⟩
     ·exact False.elim (FQ.f1 _k19 2 q8 q6)
     ·exact FQ.g17 _k32 14 w3 m0 m7 m6 w1 ut ur ie hk hs rv xmu2 q8 y2 q0 q5 q1
     ·exact FQ.g17 _k32 15 w3 m0 m7 m6 w1 ut ur ie hk hs rv xmu2 y2 q0 q5 q6 q1
     ·exact FQ.g17 _k33 0 m0 m7 m6 w1 t8 un ur cm ie hk hs rv xmu2 y2 q0 q5 q1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t8:=h.pay.pole.1;have w0:=h.pay.floor;have w1:=h.pay.pos;have w3:=h.q.he.1;have w4:=h.q.he.2;have w6:=h.q.hv.1;have w7:=h.q.hv.2;have w8:=h.q.hc;have w9:=h.q.hL;have m0:=h.q.hi;have m2:=h.q.ha;have m3:=h.q.hX;have m6:=h.cz;have m7:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q8|⟨q8,o1⟩|⟨q8,o1⟩|⟨q8,o1⟩
  ·have both73:=mainBands73 (by decide) (one q8) (mainY q8) (mainY q8)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k25 4 w6 w7 m2 h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k25 5 w6 w7 m2 h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨q2,j0,j5⟩
    ·exact FQ.g17 _k33 1 w8 m3 w6 h.so m6 w1 t8 ut av hg ie la hw high.eq wax0 wax1 j5
   ·rcases fee73 with ⟨q2,j0⟩
    ·exact FQ.g17 _k33 2 w8 w9 m3 w3 m0 m7 h.so m6 w1 t8 un av hg ie high.eq wax0 j0
   ·rcases fee73 with ⟨q2,j0,j5,j4⟩
    ·exact FQ.g17 _k33 3 w8 w3 m0 m7 h.so m6 w1 t8 un av hg ie high.eq wax0 wax1 wax2 j4
   ·rcases fee73 with ⟨q2,j0,j5⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·exact FQ.g17 _k33 4 w8 w9 w6 m7 m6 w1 t8 un av hg ie la high.eq wax0 wax1 j5 q0
     ·rcases h.uCases with q6|⟨q6,q1,j2,o0,o7⟩
      ·exact FQ.g16 _k31 14 w8 w9 w3 m0 m7 h.so m6 w1 t8 ie q8 wax0 wax1 j5 q0 q6
      ·exact FQ.g17 _k33 5 w8 w9 w3 m7 h.so m6 w1 um uv hg ie high.eq wax0 wax1 j5 q1 j2
   ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
    ·rcases h.cash67 with q0|⟨q0,q5⟩
     ·exact False.elim (FQ.f1 _k19 0 q2 q0)
     ·rcases fee73 with ⟨q6,q1,j2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with q7|q7
       ·exact False.elim (FQ.f6 _k23 0 w4 w6 w7 m2 hg lm q7)
       ·rcases h.uCases with q4|⟨q4,y1,o4,o6,o8⟩
        ·rcases splitGap53 h.modT (by decide) (87) with q9|q9
         ·rcases step53 w (341) with j7|j7
          ·exact FQ.g17 _k33 6 w8 m3 m0 m2 m7 m6 un av hg ie high.eq wax0 wax1 q5 j2 q9 j7
          ·rcases step53 e (0) with j8|j8
           ·rcases step53 T (341) with j9|j9
            ·rcases splitGap53 h.q.hp (by decide) (85) with y3|y3
             ·exact False.elim (FQ.f7 _k24 0 w6 m2 ie lm high.eq j7 j8 y3)
             ·exact FQ.g17 _k33 7 w8 m3 w3 w6 m7 m6 w0 ie lm high.eq q8 wax0 wax1 q5 j2 q4 y3
            ·rcases splitGap53 h.modT (by decide) (85) with y3|y3
             ·exact False.elim (FQ.f2 _k20 3 q4 j9 y3)
             ·exact FQ.g17 _k33 8 w8 m3 w6 m7 m6 w0 ie lm high.eq q8 wax0 wax1 j2 q4 j7 j8 y3
           ·exact FQ.g17 _k33 9 w8 m3 w7 m7 m6 lm high.eq high.w2 high.w5 q8 wax0 wax1 q5 j2 q4 q9 j8
         ·rcases step53 a (0) with j7|j7
          ·rcases step53 w (341) with j8|j8
           ·exact FQ.g17 _k33 10 w8 m3 m2 m7 m6 w0 un av hg ie high.eq wax0 wax1 q5 j2 q9 j8
           ·exact False.elim (FQ.f7 _k24 1 w6 ie lm high.eq q8 q7 j7 j8)
          ·rcases splitGap53 h.modT (by decide) (88) with j8|j8
           ·rcases step53 e (0) with j9|j9
            ·exact FQ.g17 _k33 11 w8 m3 w6 m7 m6 w0 ie lm high.eq q8 wax0 wax1 j2 q4 q9 j7 j9
            ·rcases h.vCases with y3|⟨y3,t4,t5,t6,t0,t7⟩
             ·rcases step53 p (283) with o2|o2
              ·rcases step53 a (1) with y6|y6
               ·exact False.elim (FQ.f10 _k26 0 un lm high.eq q8 wax0 q5 q7 j8 j9 o2 y6)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y9|y9
                ·exact False.elim (FQ.f2 _k20 4 ay y6 y9)
                ·rcases step53 k (212) with t1|t1
                 ·exact False.elim (FQ.f8 _k25 6 w6 w7 ie lm high.eq q8 wax0 t1)
                 ·exact FQ.g17 _k33 12 w8 m3 m7 m6 w0 high.eq q8 wax0 wax1 q5 j2 q4 q9 j9 y3 y6 t1
              ·rcases step53 k (212) with y6|y6
               ·exact False.elim (FQ.f8 _k25 6 w6 w7 ie lm high.eq q8 wax0 y6)
               ·exact FQ.g17 _k33 13 w8 m3 m7 m6 lm high.eq q8 wax0 wax1 q5 j2 q4 j7 j8 j9 y3 y6
             ·exact False.elim (FQ.f2 _k20 5 un q9 t0)
           ·rcases step53 k (212) with j9|j9
            ·exact False.elim (FQ.f8 _k25 6 w6 w7 ie lm high.eq q8 wax0 j9)
            ·rcases h.vCases with y3|⟨y3,t4,t5,t6,t0,t7⟩
             ·rcases step53 p (277) with o2|o2
              ·rcases step53 T (356) with y6|y6
               ·rcases step53 a (1) with y9|y9
                ·exact False.elim (FQ.f11 _k27 0 w6 w0 un ie high.eq q8 wax0 q5 j9 o2 y6 y9)
                ·exact FQ.g17 _k33 14 w8 m3 m7 m6 w0 ie high.eq q8 wax0 wax1 q5 j2 q4 j8 j9 y3 y9
               ·rcases splitGap53 h.modT (by decide) (89) with y9|y9
                ·exact False.elim (FQ.f2 _k20 6 q4 y6 y9)
                ·exact FQ.g17 _k33 15 w8 m3 w6 w7 m7 m6 w0 ie q8 wax0 wax1 j2 q7 q4 j7 j9 y9
              ·rcases step53 e (0) with y6|y6
               ·exact FQ.g17 _k34 0 w8 m3 w6 m7 m6 w0 ie lm high.eq q8 wax0 wax1 j2 q4 j7 j8 y6
               ·rcases step53 b (0) with y9|y9
                ·exact FQ.g17 _k34 1 w8 m3 m6 w0 q8 wax0 wax1 q5 j2 q7 q4 j7 j8 j9 y3 y6 y9
                ·exact FQ.g17 _k34 2 w8 m3 m7 m6 q8 wax0 wax1 q5 j2 q7 q4 j7 j9 y3 o2 y6 y9
             ·exact False.elim (FQ.f2 _k20 7 un j8 t0)
        ·rcases splitGap53 h.q.hp (by decide) (85) with q9|q9
         ·exact False.elim (FQ.f6 _k23 1 w4 w6 w7 hg lm o4 q9)
         ·rcases splitGap53 h.modT (by decide) (85) with j7|j7
          ·rcases step53 p (305) with j8|j8
           ·rcases step53 k (213) with j9|j9
            ·exact False.elim (FQ.f11 _k27 1 w6 ie lm high.eq high.w5 q8 wax0 q5 q4 j7 j8 j9)
            ·exact FQ.g17 _k34 3 w8 m3 w3 m0 m7 m6 uv high.eq q8 wax0 wax1 q5 j2 q4 j7 j8 j9
           ·rcases step53 k (213) with j9|j9
            ·exact FQ.g17 _k34 4 w8 m3 w6 m7 m6 um ie high.eq high.w5 q8 wax0 wax1 q5 j2 q9 j7 j9
            ·exact FQ.g17 _k34 5 w8 m3 w3 m0 m7 m6 uv high.eq q8 wax0 wax1 q5 j2 q4 o4 j7 j9
          ·rcases step53 a (3) with j8|j8
           ·rcases step53 k (213) with j9|j9
            ·exact False.elim (FQ.f8 _k25 7 w6 ie lm high.eq q8 wax0 q9 j8 j9)
            ·exact FQ.g17 _k34 6 w8 m3 w3 m0 m7 m6 w0 uv high.eq q8 wax0 wax1 q5 j2 q4 o4 j9
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j9|j9
            ·exact False.elim (FQ.f2 _k20 8 ay j8 j9)
            ·rcases step53 r (172) with y3|y3
             ·exact False.elim (FQ.f6 _k23 2 w6 hg ie lm q9 j8 y3)
             ·rcases splitGap53 h.modT (by decide) (88) with o2|o2
              ·exact FQ.g17 _k34 7 w8 m3 w6 m7 m6 w0 um ie high.eq high.w5 q8 wax0 wax1 q5 j2 y3 o2
              ·exact FQ.g17 _k34 8 w8 m3 w6 w7 m7 m6 w0 um ie high.eq high.w5 q8 wax0 wax1 j2 y3 o2
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k23 0 w4 w6 w7 m2 hg lm q6)
      ·rcases step53 p (798) with q7|q7
       ·exact FQ.g17 _k34 9 w8 m3 w6 w7 m7 m6 ut ie high.eq q8 wax0 wax1 q2 j5 j4 j3 q7
       ·rcases h.vCases with q4|⟨q4,y1,o4,o6,o8,o9⟩
        ·rcases step53 a (0) with q9|q9
         ·exact FQ.g17 _k34 10 w8 m3 w6 m7 m6 ut ie lm high.eq q8 wax0 wax1 q2 j4 j3 q6 q9
         ·rcases step53 e (0) with j7|j7
          ·exact FQ.g17 _k34 11 w8 m3 m7 m6 ut ie high.eq q8 wax0 wax1 q2 j0 j4 j3 q4 q9 j7
          ·exact FQ.g17 _k34 12 w8 m3 m7 m6 ut high.eq q8 wax0 wax1 q2 j5 j3 q6 q7 q4 q9 j7
        ·exact FQ.g17 _k34 13 w8 m3 w7 m7 m6 t8 ie high.eq high.w2 q8 wax0 wax1 j4 j3 q4 y1 o9
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·rcases h.vCases with q6|⟨q6,q1,j2,o0,o7,t3⟩
      ·rcases h.highCash64 high with ⟨q7,j6⟩|q7|⟨q7,j6,y0,y5⟩|⟨q7,j6,y0,y5⟩
       ·exact False.elim (FQ.f1 _k19 1 q2 q7)
       ·exact FQ.g17 _k34 14 w8 m3 w4 m7 m6 ut lm high.eq q8 wax0 wax1 q2 j0 j4 j3 q6 q7
       ·exact FQ.g17 _k34 15 w8 m3 w4 m7 m6 ut high.eq q8 wax0 wax1 q2 j0 j3 q6 j6 y0 y5
       ·rcases splitGap53 h.q.hp (by decide) (104) with q4|q4
        ·rcases step53 k (220) with q9|q9
         ·rcases step53 b (0) with j7|j7
          ·rcases step53 i (0) with j8|j8
           ·exact FQ.g17 _k35 0 w8 m3 m6 ut high.eq high.w5 q8 wax0 wax1 q2 j0 j3 q6 y5 q9 j7 j8
           ·exact False.elim (FQ.f3 _k21 4 w4 j0 q6 j8)
          ·exact False.elim (FQ.f4 _k22 0 w4 m7 j0 q6 j7)
         ·rcases step53 p (324) with j7|j7
          ·exact FQ.g17 _k35 1 w8 m3 w4 m7 m6 ut hg high.eq wax0 wax1 q2 j3 q6 y5 q4 q9 j7
          ·rcases step53 a (68) with j8|j8
           ·exact FQ.g17 _k35 2 w8 m3 w4 m0 m7 m6 ut high.eq q8 wax0 wax1 q2 j3 q6 y5 q9 j8
           ·exact FQ.g17 _k35 3 w8 m3 m7 m6 ut hg high.eq high.w5 wax0 wax1 q2 j3 q6 q4 q9 j7 j8
        ·rcases step53 b (0) with q9|q9
         ·exact FQ.g17 _k35 4 w8 m3 w4 m6 w0 ut high.eq high.w5 q8 wax0 wax1 q2 j0 j3 q6 q4 q9
         ·exact False.elim (FQ.f4 _k22 0 w4 m7 j0 q6 q9)
      ·exact False.elim (FQ.f6 _k23 3 w4 m0 high.w2 j5 q6 q1)
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·exact FQ.g17 _k35 5 w8 m3 w6 w7 m7 m6 ut ie lm high.eq q8 wax0 wax1 q2 j0 j4 j3
    ·rcases fee73 with ⟨q0,q5,j3,_⟩
     ·exact FQ.g17 _k35 6 w8 m3 w4 w6 m7 m6 ut ie lm high.eq q8 wax0 wax1 q2 j0 j4 j3
   ·rcases se q8 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exact False.elim (FQ.f1 _k19 0 q2 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k35 7 w8 w9 m3 w6 w7 m7 m6 w0 av ie lm high.eq high.w2 q8 wax0 q5 q1
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 8 w8 w9 m3 w6 w7 m7 m6 ut ie high.eq high.w2 q8 wax0 q2 j5 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 9 w8 w9 m3 w4 m7 m6 w0 ut ie high.eq high.w5 q8 wax0 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 10 w8 w9 m3 w6 w7 m7 m6 ut ie lm high.eq q8 wax0 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 11 w8 w9 m3 w4 w6 m7 m6 ut ie lm high.eq q8 wax0 q2 j0 j4 q5
    ·rcases h.mains60 high with ⟨q2,j0⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4⟩|⟨q2,j0,j5,j4,y8⟩|⟨q2,j0,j5,j4,y8⟩
     ·rcases h.cash67 with q0|⟨q0,q5⟩
      ·exact False.elim (FQ.f1 _k19 0 q2 q0)
      ·rcases fee73 with ⟨q6,q1⟩
       ·exact FQ.g17 _k35 12 w8 w9 m3 w6 w7 m7 m6 w0 av ie lm high.eq high.w2 q8 ge8 q5 q1
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 13 w8 w9 m3 w6 w7 m7 m6 ut ie high.eq high.w2 q8 ge8 q2 j5 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 14 w8 w9 m3 w4 m7 m6 w0 ut ie high.eq high.w5 q8 ge8 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k35 15 w8 w9 m3 w6 w7 m7 m6 ut ie lm high.eq q8 ge8 q2 j0 j4 q5
     ·rcases fee73 with ⟨q0,q5⟩
      ·exact FQ.g17 _k36 0 w8 w9 m3 w4 w6 m7 m6 ut ie lm high.eq q8 ge8 q2 j0 j4 q5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 1 w9 m3 m0 m7 m6 w1 t8 w0 un av ie lm high.eq high.w2 q8 o1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 2 w9 m3 m0 m7 m6 w1 t8 w0 un av ie lm high.eq high.w2 q8 o1 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 3 w9 m3 m0 m7 m6 w1 t8 w0 un av ie lm high.eq high.w2 q8 o1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x289
section ProofsLocalPay71PriceProofG25663x312
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F640_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hQ:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hR:=m 4 (a (s v3 v4) v7)
def hS:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hT:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 3000 v1)) (m 30000003000 v2)) (m 8163169160 v3)) (m 30000008000 (s v4 v5))) (m (-30000000000) v6)) (m 309 (s v7 v5))) (m 4457474023 v8)
def hU:=m 2 (k 1024)
def hV:=s (m 8 v3) (m 4 v7)
def hW:=a (a hQ (k 21)) (m 15 v15)
def hX:=a (a hQ (k 31)) (m 15 v15)
def hY:=m 4 (a (s v4 v7) v5)
def hZ:=m 3 (k 1024)
def i0:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def i1:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def i2:=s (s (s (a (m 5 (a (a hV v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def i3:=s v10 (m 2 v5)
def i4:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def i5:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def i6:=m 4 (a (s v0 v1) v2)
def i7:=s (a (m 3 v6) v2) (m 2 v0)
def i8:=n (k 1024)
def i9:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def ia:=m (-6) (k 1024)
def ib:=m (-2) (k 1024)
def ic:=m (-4) (k 1024)
def ie:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def ig:=m 4 (k 1024)
def ih:=m 2 v11
def eB:=L (k 2) v0
def g1:=L v0 z0
def h2:=L hU v0
def hl:=E v0 (k 1024)
def hv:=L v1 z0
def hC:=L (s v0 (m 2 v1)) (m 4 z0)
def eS:=L (k 1024) v0
def eU:=L (m 4 v0) v1
def hN:=L v1 (k 1024)
def hO:=L v1 hU
def gw:=L v1 hZ
def gz:=L z1 v0
def gC:=L v1 (k 7)
def gJ:=L (m 4 (a z1 z1)) (s v1 (m 2 v0))
def dP:=L v0 z1
def gO:=L (a (k 7) z1) v1
def gQ:=L (s v1 (m 2 v0)) (m 4 z1)
def gS:=L (a (s v0 (m 2 v1)) z1) v2
def gV:=L v2 (s v0 (m 2 v1))
def h0:=L hU i6
def h3:=L i6 (k 1024)
def gk:=E i6 hU
def gm:=L hZ i6
def bO:=L z0 v0
def hh:=L (a (a v1 v2) v0) z1
def hi:=L z0 (a (a v3 v4) v2)
def hj:=L (m 4 (a (s v3 v5) v4)) i8
def hk:=L (s v5 v1) (m 2 (k 127))
def cW:=L z0 v1
def dd:=L (a v2 v1) z1
def cX:=L z0 v3
def hm:=L (k 1024) v4
def hn:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def ho:=L (s v5 v0) (m 2 (k 340))
def hp:=L (k 1024) v3
def hq:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hr:=L (k 3) v5
def hs:=L (s v4 v0) (m 2 (k 341))
def ht:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hu:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hw:=E v4 z1
def hx:=E v5 z1
def eL:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def eM:=L (s (m 2 v5) (m 2 v2)) v6
def eN:=L v5 (a v7 v2)
def hy:=E hY (k 1024)
def eO:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hz:=L v3 (a (a (m 2 v4) v2) z1)
def hA:=L v5 (a v4 v2)
def hB:=E (m 4 (a (s v6 v4) v5)) (k 1024)
def hD:=L z0 (a (a (a (a (s (s (m 2 v7) (m 5 (a (a (s (m 8 v6) (m 4 v5)) v3) v0))) (m 15 (s z1 v0))) (m 42 v2)) (k 21)) (m 15 v3)) (m 20 (s (a (m 3 (s z1 v0)) v1) (m 2 v2))))
def hE:=L v7 (k 1631)
def hF:=L (s v4 v0) (m 2 (k 85))
def hG:=E hY hU
def hH:=L hZ hY
def eP:=L (a v1 v0) z1
def b:=L z0 v2
def eQ:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def eR:=L (k 1024) v6
def gr:=L (a v7 z1) v5
def eT:=E v5 (s (a (m 2 v6) v2) v7)
def hI:=E hY (m 0 (k 1024))
def hJ:=E hY (m 1 (k 1024))
def hK:=E hY (m 5 (k 1024))
def hL:=L v7 (k 716)
def h:=T (a (a (a (a (a (a hT (m 1761725639 v9)) (m 2642593709 v10)) (m 3304648615 v11)) (m 1781785486 v12)) (m 3072142914 v13)) (m 479762867 v14)) z0
def e:=L z0 v8
def D:=L z0 v6
def d:=L (a v0 v2) z1
def c:=L v1 v0
def r:=L z0 v11
def q:=L z0 v9
def bP:=L v5 (a v3 v0)
def ca:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cY:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bd:=L z0 v13
def bF:=L z0 v14
def dx:=L (k 2) v10
def hM:=L i3 (m 4 z0)
def be:=L z0 v4
def x:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def de:=L z0 v5
def gs:=L (m 4 (a z0 z1)) i3
def f:=L (m 2 v5) v10
def V:=L (a (a v6 v0) v2) z1
def i:=L v10 z0
def gu:=L v3 (n z1)
def I:=L v6 v4
def eV:=L z0 (a (a v3 v7) v0)
def gv:=L (a (n z1) z1) v3
def eW:=L z0 v10
def z:=L (k 1024) v11
def y:=L ia v14
def l:=L i8 v12
def o:=L ib v13
def ba:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def w:=E hR (k 1024)
def W:=L ic v14
def hP:=L (a (k 1631) z1) v9
def g2:=L (m 2 (a (k 85) z1)) (s v4 v6)
def U:=L v5 z1
def cP:=L hR i8
def B:=L i8 v13
def dK:=E hR i8
def dL:=L (m 2 (a (k 127) z1)) (s v4 v6)
def d5:=L v5 z0
def d6:=L z1 v5
def gx:=L z0 v7
def gy:=L (m 4 (a (k 2) z1)) i3
def gA:=L hR ib
def gB:=L (a ia (m 0 hR)) v14
def bv:=L (s (m 2 v7) (m 2 v0)) v15
def cQ:=L (a (s v15 (m 2 v7)) z1) v3
def bE:=L (a v4 (m 2 v7)) (m 2 v15)
def cR:=L (s hS (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cS:=L (s hS (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def d7:=L (a (a (s (s hV (k 34)) (m 31 v0)) v15) v6) v9
def bo:=L v7 (a v4 v0)
def ch:=L (s (a (a (s (m 5 (a (a hV v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def b4:=L (s (a (s (m 5 (a (a hV v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def M:=L v15 (a (a (m 2 v4) v0) z1)
def dM:=L v3 (s v15 (m 2 v7))
def dN:=L (s hS (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def gD:=L v15 z1
def gE:=L z0 (a hW ie)
def gF:=L (s v4 v6) (m 2 (k 85))
def gG:=L z0 (a hW (m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gH:=L z0 (a hW i9)
def gI:=L z0 (a hW i5)
def gK:=L z0 (a (m 6 hW) i0)
def gL:=L z0 (a (m 12 hW) i1)
def dp:=L (s hS (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dO:=L (s hS (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def g3:=L z0 (a hX ie)
def g4:=L z0 (a hX i9)
def g5:=L z0 (a hX i5)
def g6:=L z0 (a (m 6 hX) i0)
def g7:=L z0 (a (m 12 hX) i1)
def g8:=L z0 v15
def cs:=E hR hU
def g9:=L (a v2 (m 3 v5)) v15
def ct:=L hZ hR
def ga:=L (k 3) v15
def gM:=L i3 (m 4 (k 2))
def gN:=L v7 (n z1)
def j:=T (a (a (a (a (a (a (a (a hT (m 5000 v6)) (m 1761725639 v9)) (m 2642593709 v10)) (m (-23536517334) v11)) (m 3304648615 v12)) (m 1781785486 v13)) (m 3072142914 v14)) (m 479762867 v15)) z0
def t:=L v6 z1
def bZ:=L (s v11 (k 1024)) v8
def dq:=L (s ih v0) v4
def N:=L ia v15
def A:=L ib v14
def dr:=L hU v11
def dQ:=E v8 v11
def cI:=E v11 hZ
def cJ:=L ih (m 3 v8)
def eC:=L ig v11
def dR:=L ig v8
def gP:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dS:=L v11 v4
def dT:=L (a (k 1024) v6) v4
def dU:=L v7 v4
def gR:=L hU hR
def bM:=L (a v0 v2) v6
def b1:=E v3 (s v4 v7)
def b0:=E v11 (k 1024)
def d8:=L ig v13
def d9:=L hZ v14
def cT:=L (m 15 (k 1024)) v15
def dV:=L (m 2 v5) (a v4 v0)
def gb:=L (m 4 (a z1 z1)) i3
def eD:=E hR hZ
def ds:=L (m 0 (k 1024)) v15
def gT:=L (a (k 921) z1) v4
def gc:=E hR (m 5 (k 1024))
def dW:=L ib v15
def gU:=L (a (k 716) z1) v4
def cK:=L (a (a (s (s hV (k 34)) (m 31 v0)) v16) v6) v9
def b2:=L (a v2 (m 3 v5)) v16
def gd:=L (a ia (m 0 hR)) v15
def bp:=L z0 v16
def gW:=L hR z0
def dt:=L (a ih v16) (a v7 v4)
def gX:=L (m 5 (k 1024)) hR
def du:=L (m 7 (k 1024)) hR
def dX:=L i8 v14
def dv:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def gY:=L v16 (k 1024)
def dY:=L hU v13
def gZ:=L v16 hU
def gf:=L (k 1024) v14
def eE:=L v16 (s (m 4 v11) (k 1024))
def eF:=L hZ v15
def da:=L (s (a (a (s (m 5 (a (a hV v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def dZ:=L (k 3) v16
def gg:=L z1 (a v3 v0)
def gh:=L i3 (m 4 z1)
def gi:=L v4 z1
def gj:=L (a z1 z1) v4
def h1:=L (s v16 (k 1024)) v13
def cL:=L (s v16 hU) v14
def cM:=L (a ic (m 2 v16)) v15
def cU:=L (m 4 v11) v13
def cV:=L (m 4 v11) v16
def db:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def h4:=L (a v4 z1) v7
def b3:=E v7 (s (a ih v16) v4)
def h5:=L v4 (k 921)
def h6:=E hR ig
def bN:=G (m 2 (s (m 3 v4) ih)) (a (m 3 (s v16 v0)) v6)
def dc:=E hR (m 6 (k 1024))
def gl:=L (m 2 (a (k 340) z1)) (s v4 v6)
def e0:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def h7:=L (m 2 (a (k 341) z1)) (s v4 v6)
def e1:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def h8:=L i7 i4
def e2:=L (s i2 (m 20 i4)) (m 2 v9)
def h9:=L v9 (k 3358)
def ha:=L (a (k 3358) z1) v9
def eG:=L (k 2) i7
def eH:=L (s i2 (m 20 i7)) (m 2 v9)
def hb:=L v2 z0
def eI:=L i4 z0
def eJ:=L (s (s (a (m 5 (a (a hV v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e3:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e4:=L (m 8 (k 1024)) hR
def hc:=E v11 hU
def eK:=L ic v15
def dw:=L (m 4 (s (s (a v16 ih) v7) v4)) v17
def hd:=L v17 (k 1024)
def he:=L v17 hU
def hf:=L v17 hZ
def gn:=L (s v17 (k 1024)) v13
def go:=L (s v17 hU) v14
def hg:=L (a ic (m 2 v17)) v15
def gp:=L (s (a (a (s (m 5 (a (a hV v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gq:=L (k 3) v17
def J:Int:=1761725639
def b5:Int:=10690712916
def b6:Int:=18432857484
def b7:Int:=19827891690
def b8:Int:=2878577202
def b9:Int:=5285176917
def bb:Int:=2642593709
def bc:Int:=30000008309
def bf:Int:=24714820891
def bg:Int:=247148208910
def bh:Int:=60000000000
def bi:Int:=8914948046
def bj:Int:=10570353834
def bk:Int:=17829896092
def bl:Int:=26744844138
def bm:Int:=74144462673
def bn:Int:=7927781127
def bq:Int:=12288571656
def br:Int:=13218594460
def bs:Int:=1919051468
def bt:Int:=7127141944
def bu:Int:=8163168851
def bw:Int:=148288925346
def bx:Int:=30000000000
def bz:Int:=3563570972
def bA:Int:=6144285828
def bB:Int:=6609297230
def bC:Int:=90000024927
def bD:Int:=959525734
def bG:Int:=120000000000
def bH:Int:=1439288601
def bI:Int:=4457474023
def bJ:Int:=5345356458
def bK:Int:=9216428742
def bL:Int:=9913945845
def bQ:Int:=16326337702
def bR:Int:=1781785486
def bS:Int:=21381425832
def bT:Int:=3072142914
def bU:Int:=3304648615
def bV:Int:=36865714968
def bW:Int:=39655783380
def bX:Int:=479762867
def bY:Int:=5757154404
def cb:Int:=14392886010
def cc:Int:=196326387556
def cd:Int:=360000000000
def ce:Int:=53453564580
def cf:Int:=53489688276
def cg:Int:=99139458450
def ci:Int:=13372422069
def cj:Int:=15855562254
def ck:Int:=163673662298
def cl:Int:=180000049854
def cm:Int:=277958076066
def cn:Int:=2814896665306
def co:Int:=52851769170
def cp:Int:=555916062132
def cq:Int:=79277811270
def cr:Int:=92164287420
def cu:=-8163169778
def cv:Int:=133724220690
def cw:Int:=300000083090
def cx:Int:=341830953758
def cy:Int:=35635709720
def cz:Int:=49081596889
def cA:Int:=600000000000
def cB:Int:=61442858280
def cC:Int:=622041923934
def cD:Int:=66092972300
def cE:Int:=81836831149
def cF:Int:=89149480460
def cG:Int:=899999850000
def cH:Int:=9595257340
def cN:=-21698840970
def cO:Int:=180000000000
def cZ:=-4081584889
def d0:Int:=147244790667
def d1:Int:=3523451278
def d2:Int:=4404308847
def d3:Int:=49429641782
def d4:Int:=7046902556
def df:Int:=114489522480
def dg:Int:=130193044893
def dh:Int:=148593023028
def di:Int:=179999970000
def dj:Int:=24765503838
def dk:Int:=60000016618
def dl:Int:=70469025560
def dm:Int:=77755269333
def dn:Int:=89999985000
def dy:Int:=13212926541
def dz:Int:=146491339204
def dA:Int:=17617256390
def dB:Int:=237142206884
def dC:Int:=25918423111
def dD:Int:=277958026212
def dE:Int:=3320761494
def dF:Int:=335747848412
def dG:Int:=338206035960
def dH:Int:=471862805316
def dI:Int:=588979162668
def dJ:Int:=65857345378
def e5:Int:=10469008942
def e6:Int:=1205415149820
def e7:Int:=1430430578940
def e8:Int:=14465893877
def e9:Int:=14665973573
def ea:Int:=1468102949
def eb:Int:=158909940290
def ec:Int:=176172464192
def ed:Int:=17617277392
def ee:Int:=1805415209820
def ef:Int:=19079043311
def eg:Int:=19806927015
def eh:Int:=2100908342
def ei:Int:=228979044960
def ej:Int:=253749068333
def ek:Int:=288983539109
def el:Int:=311021077332
def em:Int:=402463191180
def en:Int:=415068641232
def eo:Int:=474284413768
def ep:Int:=51560850482
def er:Int:=517165988905
def es:Int:=520772179572
def et:Int:=5234504471
def eu:Int:=5487919206
def ev:Int:=605587026006
def ew:Int:=65096522910
def ey:Int:=68163177160
def ez:Int:=894258078748
def eA:Int:=90000000000
def eX:=-130193045820
def eY:=-206483867990
def eZ:=-216988409700
def f0:=-225151577933
def f1:=-24489509334
def f2:=-260386091640
def f3:=-43397723944
def f4:=-49270135740
def f5:=-8066845652
def f6:Int:=0xe187a03fb47
def f7:Int:=0xf914ad6890
def f8:Int:=106907129160
def f9:Int:=106979376552
def fa:Int:=115143088080
def fb:Int:=1180918927518
def fc:Int:=126734266293
def fd:Int:=129592039409
def fe:Int:=131020985040
def ff:Int:=1337242206900
def fg:Int:=141219104004
def fh:Int:=143170577710
def fi:Int:=143928860100
def fj:Int:=1718046932520
def fk:Int:=1800000000000
def fl:Int:=184328574840
def fm:Int:=18667649030065
def fo:Int:=198278916900
def fp:Int:=209054493996
def fq:Int:=214447423440
def fr:Int:=259647165668
def fs:Int:=26004750680940
def ft:Int:=267448441380
def fu:Int:=296577850692
def fv:Int:=2965778506920
def fw:Int:=2971860460560
def fx:Int:=309365102892
def fy:Int:=31854973126710
def fz:Int:=3306460875685
def fA:Int:=3346826013000
def fB:Int:=360000099708
def fC:Int:=3600000997080
def fD:Int:=3707223133650
def fE:Int:=3714825575700
def fF:Int:=4187323196645
def fG:Int:=424161048976
def fH:Int:=427628516640
def fI:Int:=4500001246350
def fJ:Int:=454121955995
def fK:Int:=534535645800
def fL:Int:=576757860542
def fM:Int:=617623950652
def fN:Int:=720000000000
def fO:Int:=7200000000000
def fP:Int:=737314299360
def fQ:Int:=741444626730
def fR:Int:=757496754660
def fS:Int:=759668256904
def fT:Int:=793115667600
def fU:Int:=8301372824640
def fV:Int:=859023466260
def fW:Int:=9000000000000
def fX:Int:=900000249270
def fY:Int:=9074785581870
def fZ:Int:=921642874200
def g0:Int:=991394584500
@[reducible] def c0:List FQ.C:=[p [eB,g1] [1,1],p [g1,eB] [1,1],p [h2,hl] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eB,hv,hC] [1,2,1],p [eS,eU,hN] [4,1,1],p [eS,eU,hO] [4,1,1],p [eS,eU,gw] [4,1,1],p [gz,gC,gJ] [2,1,1],p [dP,gO,gQ] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gS,gV] [1,1],p [h0,h3] [1,1],p [gk,gm] [1,1],p [gm,gk] [1,1]]
@[reducible] def c3:List FQ.C:=[p [bO,hh,hi,hj,hk] [4,4,4,1,4],p [dP,cW,dd,cX,hm,hn,ho] [5,3,3,3,4,1,6],p [dP,cW,dd,hp,hq,hr,hs] [5,3,3,4,1,3,6],p [dP,cW,ht,hu,hw,hx] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [bO,cW,dd,cX,eL,eM,eN,hy,eO] [1,51,43,2,2,1,4,-1,1],p [bO,cW,dd,hz,hA,hB,hD,hE,hF] [10,52,72,10,60,-10,1,2,40],p [bO,cW,dd,cX,eL,eM,eN,hG,eO] [1,51,43,2,2,1,4,-1,1],p [bO,cW,dd,cX,eL,eM,eN,hH,eO] [1,51,43,2,2,1,4,1,1],p [bO,eP,b,cX,eQ,eR,gr,eT,hI] [14,6,1,2,2,2,5,-1,1],p [bO,eP,b,cX,eQ,eR,gr,eT,hJ] [14,6,1,2,2,2,5,-1,1],p [bO,eP,b,cX,eQ,eR,eT,hK,hL] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c5:List FQ.C:=[p [h,e,D,b,d,c,r,q,bP,ca,cY,g,bd,bF,dx,hM] [1,bI,8309,98163185469,8163165851,bx,bU,J,bu,bc,-309,bR,bT,bX,21724182289,19081588580],p [h,e,b,d,be,c,x,r,q,de,ca,cY,g,bd,bF,gs] [3,ci,318979013106,16326328702,8163193778,cE,bu,bL,b9,105855537327,eA,cu,bJ,bK,bH,bn],p [h,e,b,d,be,x,r,q,f,V,g,bd,cY,bF,i,gu] [2,bi,420000000000,59999994000,120000016618,bh,bB,d1,bc,bh,bz,bA,-60000000618,bD,bf,ck],p [h,e,bO,b,be,c,r,q,I,f,eV,g,bd,bF,i,gv] [2,bi,5382,60000006000,16000,bh,bB,d1,bh,bc,618,bz,bA,bD,bf,bQ],p [h,e,b,d,be,c,x,q,eW,de,ca,cY,g,bd,z,y] [3,ci,318979013106,16326328702,8163193778,cE,bu,b9,bn,89999975073,eA,cu,bJ,bK,bL,bH],p [h,e,l,o,D,b,d,c,r,f,ba,w,i,W,hP,g2] [2,bi,bz,bA,16326354320,108979013106,16326331702,bh,bB,bc,bQ,-4081584580,bf,bD,d1,dk],p [h,e,l,b,d,c,r,q,U,f,bP,V,eV,cP,B,W] [1,bI,bR,ey,8163174160,bx,bU,J,16551652040,bb,bu,bx,bc,7500002000,bT,bX],p [h,e,l,o,D,b,d,x,q,f,dK,z,y,i,dL,gu] [4,bk,bt,bq,120000033236,840000000000,239999988000,bG,d4,dk,-30000000309,br,bs,d3,240000033236,327347324596],p [h,e,l,o,D,bO,b,c,q,f,dK,z,y,i,dL,gv] [4,bk,bt,bq,33236,12000,120000012000,bG,d4,dk,-309,br,bs,d3,120000033236,32652675404],p [h,e,l,o,D,b,d,c,x,q,dK,z,y,d5,dL,gs] [6,bl,b5,b6,16326387556,dD,32652657404,ck,bQ,bj,cZ,b7,b8,bw,cc,cj],p [h,e,l,o,b,d,c,q,bP,V,cP,z,y,d6,gx,gy] [1,bI,bR,bT,ey,8163174160,bx,J,38163177160,bx,7500002000,bU,bX,13448356269,bc,bb],p [h,e,l,o,b,d,c,r,q,U,f,bP,V,eV,gA,gB] [1,bI,bR,bT,ey,8163174160,bx,bU,J,16551652040,bb,bu,bx,bc,7500002000,bX]]
@[reducible] def c6:List FQ.C:=[p [h,e,bO,b,c,r,q,f,V,bv,cY,g,bd,bF,i,cQ,bE] [2,bi,27347330596,120000006000,bh,bB,d1,bc,bh,bQ,120000032618,bz,bA,bD,bf,136326370938,dk],p [h,e,b,c,r,q,f,V,bv,cY,g,bd,bF,i,cQ,bE,cR] [174,775600480002,0x95eea62085c,5220000000000,575008859010,251845599994,2610000722883,5083263347020,1967337991994,0x9fe193817d6,310030674564,534552867036,83478738858,2150189417517,0xc47804353e6,4673054833846,27347330596],p [h,e,b,c,x,r,q,f,V,cY,g,bd,bF,i,cQ,bE,cS] [402,1791904557246,33652616700996,9492661948006,2567338051994,1328468743230,413519021686,6030001670109,0xa4c6715feec,29634291460132,716277765372,1235001451428,192864672534,4967678999091,33675103062304,0xa9f8dc47504,147347342596],p [h,e,l,o,b,d,c,r,d7,de,ca,ba,bv,bo,w,ch,W] [4,bk,bt,bq,578514525549,ej,bG,br,d2,75956860758,84765478452,17617244156,ed,191208205168,f3,bb,bs],p [h,e,l,o,b,d,c,d7,de,ca,ba,bv,bo,w,ch,z,y] [4,bk,bt,bq,578514525549,ej,bG,d2,75956860758,84765478452,17617244156,ed,191208205168,f3,bb,br,bs],p [h,e,l,o,b,d,c,r,de,ca,ba,bv,bo,w,b4,ch,W] [4,bk,bt,bq,607876584529,ek,bG,br,eu,49531007676,49915509034,35234512780,eb,f4,ea,bb,bs],p [h,e,l,o,b,d,c,de,ca,ba,bv,bo,w,b4,ch,z,y] [4,bk,bt,bq,607876584529,ek,bG,eu,49531007676,49915509034,35234512780,eb,f4,ea,bb,br,bs],p [h,e,l,o,b,d,c,r,M,I,f,V,w,b4,i,dM,W] [12,cf,bS,bV,e7,ez,cd,bW,en,dh,cl,ec,f0,d4,bw,es,bY],p [h,e,l,o,b,d,c,M,I,f,V,w,b4,i,dM,z,y] [12,cf,bS,bV,e7,ez,cd,en,dh,cl,ec,f0,d4,bw,es,bW,bY],p [h,e,l,o,b,d,be,c,r,I,f,w,i,bE,dN,W,gD] [2,bi,bz,bA,28288938498,3523445278,156618946096,bh,bB,51191371805,bc,cN,bf,61014938021,J,bD,139647132432],p [h,e,l,o,D,b,d,c,r,d7,f,ba,bv,w,i,W,g2] [2,bi,bz,bA,48037415822,330956443620,167834736656,bh,bB,d1,bc,ep,d1,-11128487136,bf,bD,52953114062],p [h,e,l,o,D,b,d,c,r,M,f,ba,w,i,W,gE,gF] [2,bi,bz,bA,139647149050,411995823014,fh,bh,bB,dA,bc,122029876042,cN,bf,bD,J,e5],p [h,e,l,o,b,d,be,c,r,M,f,V,w,i,W,gG,gH] [40,178298960920,71271419440,122885716560,3547803169380,2204838432780,0xeb5f71654c,1200000000000,132185944600,867953632620,600000166180,142964616600,-433976819400,494296417820,19190514680,25780425241,9454087539],p [h,e,l,o,D,b,d,c,r,f,ba,bv,w,i,bE,W,gI] [2,bi,bz,bA,93943627328,dG,dz,bh,bB,bc,dJ,dE,cN,bf,dj,bD,J],p [h,e,l,o,D,b,d,be,c,r,M,f,ba,w,i,W,gK] [12,cf,bS,bV,301710230692,1837753708044,fV,dh,cd,bW,dl,cl,fx,eX,bw,bY,J],p [h,e,l,o,D,b,d,be,c,r,M,f,ba,w,i,W,gL] [24,f9,42762851664,73731429936,744358512504,3957383518328,fj,297186046056,fN,79311566760,dl,fB,fS,f2,fu,11514308808,J]]
@[reducible] def c7:List FQ.C:=[p [h,e,l,o,b,d,c,M,f,V,bo,w,b4,i,dN,z,y] [60,ft,f8,fl,5666222664420,3047273923055,fk,fq,fX,1561913676505,fA,-598620184390,e5,fQ,37148255757,fo,28785772020],p [h,e,l,o,b,d,be,c,r,M,I,f,w,b4,i,dp,W] [20,cF,cy,cB,ee,e6,eg,cA,cD,em,er,cw,eY,eh,bg,e8,cH],p [h,e,l,o,b,d,be,c,M,I,f,w,b4,i,dp,z,y] [20,cF,cy,cB,ee,e6,eg,cA,em,er,cw,eY,eh,bg,e8,cD,cH],p [h,e,l,o,D,b,d,c,r,f,ba,bv,w,i,bE,dO,W] [2,bi,bz,bA,e9,dG,dz,bh,bB,bc,dJ,dE,cN,bf,dj,J,bD],p [h,e,l,o,D,b,d,c,f,ba,bv,w,i,bE,dO,z,y] [2,bi,bz,bA,e9,dG,dz,bh,bc,dJ,dE,cN,bf,dj,J,bB,bD],p [h,e,l,o,D,b,d,c,r,M,f,bo,w,i,cR,W,g3] [20,cF,cy,cB,45310118305,1731705754010,1379360732390,cA,cD,542587876870,cw,592158223900,eZ,bg,et,cH,12382751919],p [h,e,l,o,b,d,be,c,r,M,I,f,bo,w,i,W,g4] [2,bi,bz,bA,203170583710,fh,17617273008,bh,bB,dA,7148230830,bc,ep,cN,bf,bD,J],p [h,e,l,o,D,b,d,be,c,r,f,bo,w,i,cR,W,g5] [22,98064428506,39199280692,67587144108,71116140185,2182024651640,1522024585640,272420542218,660000000000,72702269530,330000091399,708107406422,-238687250670,271863029801,b9,10554783074,14093805112],p [h,e,l,o,b,d,be,c,r,M,I,f,bo,w,i,W,g6] [12,cf,bS,bV,1219023502260,fV,140938150828,cd,bW,dl,7654872200,cl,fx,eX,bw,bY,J],p [h,e,l,o,b,d,be,c,r,M,I,f,bo,w,i,W,g7] [24,f9,42762851664,73731429936,2438047004520,fj,281876301656,fN,79311566760,dl,15309744400,fB,fS,f2,fu,11514308808,J],p [h,e,l,o,b,d,c,M,I,f,V,w,b4,i,cR,z,y] [300,ff,fK,fZ,fy,fm,fW,fY,fE,fI,fF,-2807940142310,89377200638,fD,dg,g0,fi],p [h,e,l,o,D,b,d,c,r,M,f,bo,w,i,cS,W,g3] [20,cF,cy,cB,45310118305,1784050798720,1431705777100,cA,cD,490242832160,cw,696848313320,eZ,bg,et,cH,12382751919],p [h,e,l,o,D,b,d,c,r,M,I,f,bo,w,i,W,g4] [2,bi,bz,bA,17617273008,203170583710,fh,bh,bB,dA,dj,bc,ep,cN,bf,bD,J],p [h,e,l,o,D,b,d,c,r,I,f,bo,w,i,cS,W,g5] [20,cF,cy,cB,290684896615,2031705837100,1431705777100,cA,cD,247655038380,cw,691781068720,eZ,bg,b9,cH,12332079473],p [h,e,l,o,D,b,d,c,r,M,I,f,bo,w,i,W,g6] [12,cf,bS,bV,140938150828,1219023502260,fV,cd,bW,dl,dh,cl,fx,eX,bw,bY,J],p [h,e,l,o,D,b,d,c,r,M,I,f,bo,w,i,W,g7] [24,f9,42762851664,73731429936,281876301656,2438047004520,fj,fN,79311566760,dl,297186046056,fB,fS,f2,fu,11514308808,J]]
@[reducible] def c8:List FQ.C:=[p [h,e,l,o,b,d,c,M,I,f,V,w,b4,i,cS,z,y] [240,f7,fH,fP,fs,f6,fO,fU,fw,fC,fz,-2333147477110,54142687858,fv,dg,fT,fa],p [h,e,l,o,D,b,d,be,g8,c,r,d7,ca,ba,cs,ch,y] [4,bk,bt,bq,188464329573,955443184695,ej,2743875595,ed,bG,br,d2,46787048073,244060004108,f3,bb,bs],p [h,e,l,o,D,b,d,c,r,g9,ca,ba,bv,cs,b4,ch,y] [4,bk,bt,bq,eb,931184384315,ek,bG,br,eu,38555169264,219801287736,29746593574,f4,ea,bb,bs],p [h,e,l,o,b,d,c,r,M,I,f,V,cs,b4,i,dM,y] [12,cf,bS,bV,e7,ez,cd,bW,en,dh,cl,ec,f0,d4,bw,es,bY],p [h,e,l,o,D,b,d,c,r,M,f,ba,cs,b4,i,dN,y] [60,ft,f8,fl,1784912336495,0xb3dc1f0bd74,4609187599560,fk,fo,fq,fX,fA,-598620184390,e5,fQ,37148255757,28785772020],p [h,e,l,o,b,d,be,c,r,M,I,f,cs,b4,i,dp,y] [20,cF,cy,cB,ee,e6,eg,cA,cD,em,er,cw,eY,eh,bg,e8,cH],p [h,e,l,o,D,b,d,c,r,f,ba,bv,cs,i,bE,dO,y] [2,bi,bz,bA,e9,dG,dz,bh,bB,bc,dJ,dE,cN,bf,dj,J,bD],p [h,e,l,o,b,d,c,r,M,I,f,V,cs,b4,i,cR,y] [300,ff,fK,fZ,fy,fm,fW,g0,fY,fE,fI,fF,-2807940142310,89377200638,fD,dg,fi],p [h,e,l,o,b,d,c,r,M,I,f,V,cs,b4,i,cS,y] [240,f7,fH,fP,fs,f6,fO,fT,fU,fw,fC,fz,-2333147477110,54142687858,fv,dg,fa],p [h,e,l,o,D,b,d,be,g8,c,r,d7,ca,ba,ct,ch,y] [4,bk,bt,bq,188464329573,955443184695,ej,2743875595,ed,bG,br,d2,46787048073,244060004108,43397723944,bb,bs],p [h,e,l,o,D,b,d,c,r,g9,ca,ba,bv,ct,b4,ch,y] [4,bk,bt,bq,eb,931184384315,ek,bG,br,eu,38555169264,219801287736,29746593574,49270135740,ea,bb,bs],p [h,e,l,o,b,d,c,r,M,I,f,V,ct,b4,i,dM,y] [12,cf,bS,bV,e7,ez,cd,bW,en,dh,cl,ec,225151577933,d4,bw,es,bY],p [h,e,l,o,D,b,d,c,r,M,f,ba,ct,b4,i,dN,y] [60,ft,f8,fl,1784912336495,0xb3dc1f0bd74,4609187599560,fk,fo,fq,fX,fA,598620184390,e5,fQ,37148255757,28785772020],p [h,e,l,o,b,d,be,c,r,M,I,f,ct,b4,i,dp,y] [20,cF,cy,cB,ee,e6,eg,cA,cD,em,er,cw,206483867990,eh,bg,e8,cH],p [h,e,l,o,D,b,d,c,r,f,ba,bv,ct,i,bE,dO,y] [2,bi,bz,bA,e9,dG,dz,bh,bB,bc,dJ,dE,21698840970,bf,dj,J,bD],p [h,e,l,o,b,d,c,r,M,I,f,V,ct,b4,i,cR,y] [300,ff,fK,fZ,fy,fm,fW,g0,fY,fE,fI,fF,2807940142310,89377200638,fD,dg,fi]]
@[reducible] def c9:List FQ.C:=[p [h,e,l,o,b,d,c,r,M,I,f,V,ct,b4,i,cS,y] [240,f7,fH,fP,fs,f6,fO,fT,fU,fw,fC,fz,2333147477110,54142687858,fv,dg,fa],p [h,e,l,o,D,b,c,x,d7,f,V,cP,z,y,i,cQ,bE] [4,bk,bt,bq,178946605472,558791186276,83277132160,36722867840,d4,dk,291899702916,65657281991,br,bs,d3,278211289372,142629095964],p [h,e,l,o,D,b,c,x,f,V,cP,z,y,i,cQ,bE,dp] [4,bk,bt,bq,90860323522,403759330044,97370937272,22629062728,dk,193243067132,65657281991,br,bs,d3,390961730268,142629095964,d1],p [h,e,l,o,b,d,c,x,f,V,cP,z,y,i,cQ,bE,cR] [6,bl,b5,b6,711342533406,171524998063,128439149518,ep,bC,153574115415,129316121669,b7,b8,bm,674528877352,125857361996,b9],p [h,e,l,o,b,d,c,x,f,V,cP,z,y,i,cQ,bE,cS] [12,cf,bS,bV,1634092143492,413519021686,221643786256,138356213744,cl,307148230830,267440871533,bW,bY,bw,1313823241924,286949236772,bj],p [h,e,l,o,b,d,c,q,bP,V,cP,z,y,ch,d6,ga,gM] [20,cF,cy,cB,1123263476728,73263458273,cA,et,1963263875560,449999958455,150000040000,cD,cH,bc,1528967474358,150000041545,67148159056],p [h,e,l,o,D,bO,b,c,q,U,dK,z,y,ch,ga,gN,dL] [4,bk,bt,bq,151569425545,126844510032,120000012000,bG,d2,93574096146,-34589106250,br,bs,bb,13212968545,191208297944,258356457000],p [j,B,t,b,d,c,x,g,q,U,f,bZ,z,w,dq,bF,N] [6,b5,di,eo,ei,ck,bQ,b7,bj,bw,cj,bl,278178515246,cZ,cc,b6,b8],p [j,B,A,t,b,d,c,x,g,q,U,f,w,dq,dr,dQ,N] [6,b5,b6,di,eo,ei,ck,bQ,b7,bj,bw,cj,cZ,cc,278178515246,-26744844138,b8],p [j,B,A,t,b,d,c,x,g,q,U,f,w,dq,cI,cJ,N] [6,b5,b6,di,eo,ei,ck,bQ,b7,bj,bw,cj,cZ,cc,-269263567200,bi,b8],p [j,B,A,t,b,d,c,x,g,q,U,f,w,dq,eC,dR,N] [6,b5,b6,di,eo,ei,ck,bQ,b7,bj,bw,cj,cZ,cc,251433671108,bl,b8],p [j,A,t,b,c,g,q,U,f,bZ,gP,dS,dT,dU,gR,bd,N] [1,bT,19079028002,30000007000,29999999000,bU,J,bf,bb,bI,1000,ef,10920965998,8163164851,2040791790,bR,bX],p [j,e,b,d,c,x,g,q,I,f,bM,b1,b0,d8,d9,cT,i] [6,bl,dD,16326239848,ck,bQ,b7,bj,cc,bC,16326417556,-16326339556,fg,b5,b6,b8,bm],p [j,e,b,d,c,x,g,q,I,bM,b1,b0,d8,d9,cT,dx,d5] [3,ci,138979013106,8163119924,cE,bu,bL,b9,98163193778,8163208778,cu,70609552002,bJ,bK,bH,bn,bC],p [j,e,t,b,d,c,g,q,bP,dV,b1,b0,d8,d9,cT,d6,gb] [1,bI,29999995000,ey,38163174160,bx,bU,J,bu,bc,-309,23536517334,bR,bT,bX,43448364578,bb],p [j,e,B,A,t,b,d,c,x,g,q,eW,b0,eD,ds,gT,d5] [6,bl,b5,b6,di,dD,32652657404,ck,bQ,b7,bj,cj,fg,cZ,b8,cc,cl]]
@[reducible] def c10:List FQ.C:=[p [j,e,B,t,b,d,c,x,g,q,eW,b0,gc,bF,dW,gU,d5] [6,bl,b5,di,dD,32652657404,ck,bQ,b7,bj,cj,fg,cZ,b6,b8,cc,cl]]
@[reducible] def c11:List FQ.C:=[p [j,B,A,t,b,d,c,g,q,cK,U,f,b2,bP,bZ,z,dq,gd] [4,bt,bq,119999979691,272652721000,152652708691,bG,br,7046902247,309,66206603525,10570374836,309,32652679112,bk,163683890756,120000032000,bs],p [j,B,A,t,b,d,bp,c,x,g,q,f,b2,bZ,z,gW,dt,gd] [30,ce,cr,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,cv,ev,dm,dI,cb],p [j,B,t,b,d,bp,c,x,g,q,f,b2,bZ,z,w,dt,bF,N] [30,ce,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,cv,ev,dm,dI,cr,cb],p [j,B,A,t,b,d,bp,c,x,g,q,f,b2,w,dt,dr,dQ,N] [30,ce,cr,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dm,dI,ev,-133724220690,cb],p [j,B,A,t,b,d,bp,c,x,g,q,f,b2,w,dt,cI,cJ,N] [30,ce,cr,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dm,dI,-561012285776,44574740230,cb],p [j,B,A,t,b,d,bp,c,x,g,q,f,b2,w,dt,eC,dR,N] [30,ce,cr,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dm,dI,dH,cv,cb],p [j,B,A,t,b,d,c,g,cK,U,f,b2,bZ,dS,dT,dU,ct,N] [1,bR,bT,24364206919,86375220448,54613491809,bx,bU,J,19429643974,bb,J,bI,ef,3874062442,29303876519,5564243568,bX],p [j,B,A,t,b,d,c,g,cK,U,f,b2,bZ,dS,dT,dU,gX,N] [1,bR,bT,24364206919,86375220448,54613491809,bx,bU,J,19429643974,bb,J,bI,ef,3874062442,29303876519,5564243568,bX],p [j,B,A,t,b,d,c,g,cK,U,f,b2,bZ,dS,dT,dU,du,N] [1,bR,bT,24364206919,86375220448,54613491809,bx,bU,J,19429643974,bb,J,bI,ef,3874062442,29303876519,5564243568,bX],p [j,e,t,b,d,c,x,g,q,U,f,z,b1,bd,dX,dv,gY,dW] [3,ci,dn,dB,df,cE,bu,bL,b9,bm,bn,125716835554,cu,bJ,bK,cz,cz,bH],p [j,e,t,b,d,c,x,g,q,U,f,z,b1,dY,bF,dv,gZ,ds] [3,ci,dn,dB,df,cE,bu,bL,b9,bm,bn,125716835554,cu,bJ,bK,cz,cz,bH],p [j,e,t,b,d,c,x,g,q,U,f,b1,b0,dY,gf,dv,eE,eF] [3,ci,dn,dB,df,cE,bu,bL,b9,bm,bn,cu,70609552002,bJ,bK,cz,cz,bH],p [j,e,t,b,d,c,x,g,q,U,f,b1,b0,d8,d9,dv,cT,eE] [3,ci,dn,dB,df,cE,bu,bL,b9,bm,bn,cu,70609552002,bJ,bK,cz,bH,cz],p [j,e,t,b,d,c,g,U,b1,b0,d8,d9,cT,da,dZ,gg,gh,gi] [1,bI,21191366805,59303876519,29303873519,bx,bU,21191369613,35234512471,23536517334,bR,bT,bX,J,8808628195,113866707191,d2,et],p [j,e,t,b,d,c,g,q,bP,b1,b0,d8,d9,cT,da,d6,dZ,gj] [4,bk,106787011455,184363799912,64363787912,bG,br,d2,191208297944,52851872944,94146069336,bt,bq,bs,bb,97634201798,13212968545,67148159056],p [j,t,b,d,c,x,g,q,U,f,bZ,b1,h1,cL,dr,cM,dv,eE] [3,dn,dB,df,cE,bu,bL,b9,bm,bn,ci,cu,bJ,bK,12524319675,bH,cz,31641234487]]
@[reducible] def c12:List FQ.C:=[p [j,b,d,c,g,q,I,U,f,bP,dV,b1,cL,dr,cM,cU,cV,dQ] [1,38163182160,8163179160,bx,bU,J,29999995000,16551625422,bb,bu,13309,-309,bT,4174773225,bX,bR,4031668648,-4457474023],p [j,b,d,c,x,g,q,I,f,bM,b1,cL,cM,cU,cV,cI,cJ,i] [6,dD,16326239848,ck,bQ,b7,bj,cc,bC,16326417556,-16326339556,b6,b8,b5,24190011888,-16133691304,bi,bm],p [j,b,d,c,x,g,q,I,bM,b1,cL,cM,cU,cV,cI,cJ,dx,d5] [3,138979013106,8163119924,cE,bu,bL,b9,98163193778,8163208778,cu,bK,bH,bJ,12095005944,f5,bI,bn,bC],p [j,t,b,d,c,g,q,bP,dV,b1,cL,cM,cU,cV,cI,cJ,d6,gb] [3,dn,204489531480,df,eA,bL,b9,24489506553,bC,-927,bK,bH,bJ,12095005944,f5,bI,130345093734,bn],p [j,b,d,c,g,q,I,U,f,bP,dV,bZ,b1,cL,cM,cU,cV,dR] [1,38163182160,8163179160,bx,bU,J,29999995000,16551625422,bb,bu,13309,282700798,-309,bT,bX,bR,4031668648,4174773225],p [j,e,A,t,b,d,x,g,q,f,b2,z,db,h4,b3,cs,bd,N] [18,80234532414,55298572452,278859143710,2361444327606,557718413420,17718467420,59483675070,31711061502,47566686762,bw,395202071260,261140766290,280210970176,-409429691636,102695355635,32072138748,8635731606],p [j,e,B,A,t,b,d,bp,g,q,f,b2,z,db,b3,eD,ds,h5] [3,ci,bJ,bK,44999985000,384714820891,89999991000,40795672556,bL,b9,bn,bf,150411434892,45000000000,-110510493447,16377623130,bH,86020961967],p [j,e,B,A,t,b,d,c,x,g,q,U,z,b3,eD,ds,dx,dZ] [10,44574740230,17817854860,30721429140,299999950000,855916152132,185305354044,207347307978,92652692022,33046486150,dA,cw,157287601772,-196326387556,dC,4797628670,26425937090,cc],p [j,e,t,b,d,bp,c,g,q,f,b2,z,db,b3,h6,bd,dX,eF] [30,cv,622041773934,cn,cp,63872877692,344083847868,cg,co,cq,bg,dH,cm,-588979162668,dm,ce,cr,cb],p [j,e,B,t,b,d,c,x,g,q,U,z,b3,gc,bF,dW,dx,dZ] [10,44574740230,17817854860,299999950000,855916152132,185305354044,207347307978,92652692022,33046486150,dA,cw,157287601772,-196326387556,dC,30721429140,4797628670,26425937090,cc],p [j,e,A,b,d,c,g,cK,bM,bN,b3,b0,dc,bd,da,N,gl,d5] [12,cf,bV,0xf8c1542db7,534804318575,cd,bW,dy,173591054248,226442726716,732180012324,841027325792,-130193171832,bS,bn,bY,254296435356,280722288438],p [j,e,A,b,d,c,g,cK,U,bM,b3,e0,b0,dc,bd,da,N,h7] [20,cF,cB,1780659014705,589416895337,cA,cD,22021544235,467870480730,591242059368,88086386960,226442726716,1552674027464,-216988619720,cy,13212968545,cH,650270118976],p [j,e,A,b,d,c,g,f,b3,b0,dc,bd,i,e1,h8,e2,N,h9] [30,cv,cr,0xc5974da7aac,0xa4a7fd39a3a,900000000000,cg,450000124635,5234686442940,0xa29fdd3148c,-2106119332770,ce,370722313365,1826527302580,1363263576290,204489556407,cb,356127343644],p [j,e,A,b,c,g,f,bM,b3,b0,dc,bd,i,e1,e2,N,gl,ha] [62,276363389426,190472860668,1860000684978,1860000000000,204888214130,930000257579,498978,253058642106,1965381358920,-126529285070,110470700132,766159447621,253058479016,16309,29745297754,2113058667994,109226957000],p [j,e,A,t,c,g,f,bN,b3,e0,b0,dc,bd,i,eG,eH,N,hb] [6,bl,b6,885558505001,cO,b7,bC,87302087722,fp,31407026826,dF,-65096522910,b5,bm,214755866565,b9,b8,140459386905],p [j,e,A,b,d,c,g,f,bM,bN,b3,b0,dc,bd,i,eI,eJ,N] [6,bl,b6,fb,fG,cO,b7,bC,fL,fr,fR,fM,-117948292080,b5,bm,74296511514,bj,b8]]
@[reducible] def c13:List FQ.C:=[p [j,e,B,A,t,b,d,c,g,cK,b2,bN,b3,e3,b0,du,da,N] [12,cf,bS,bV,71896763414,1524136573371,801969468969,cd,bW,dy,93574096146,235251344410,665031769260,67148243064,671496368888,130193171832,bn,bY],p [j,e,B,A,t,b,d,c,g,f,b3,e3,b0,du,i,e1,e2,N] [6,bl,b5,b6,224412573034,995523003254,340686527062,cO,b7,bC,97264372204,118709114548,dF,ew,bm,44412603034,b9,b8],p [j,e,B,A,t,c,g,f,bM,bN,b3,e0,b0,du,i,eG,eH,N] [6,bl,b5,b6,838738709366,cO,b7,bC,93639591270,87302087722,fp,31407026826,dF,ew,bm,167936070930,b9,b8],p [j,e,B,A,b,d,c,g,f,bM,bN,b3,b0,du,i,eI,eJ,N] [6,bl,b5,b6,fb,fG,cO,b7,bC,fL,fr,fR,fM,117948292080,bm,74296511514,bj,b8],p [j,e,B,A,t,b,d,c,g,cK,b2,bN,b3,e3,b0,e4,da,N] [12,cf,bS,bV,71896763414,1524136573371,801969468969,cd,bW,dy,93574096146,235251344410,665031769260,67148243064,671496368888,130193171832,bn,bY],p [j,e,B,A,t,b,d,c,g,f,b3,e3,b0,e4,i,e1,e2,N] [6,bl,b5,b6,224412573034,995523003254,340686527062,cO,b7,bC,97264372204,118709114548,dF,ew,bm,44412603034,b9,b8],p [j,e,B,A,t,c,g,f,bM,bN,b3,e0,b0,e4,i,eG,eH,N] [6,bl,b5,b6,838738709366,cO,b7,bC,93639591270,87302087722,fp,31407026826,dF,ew,bm,167936070930,b9,b8],p [j,e,B,A,b,d,c,g,f,bM,bN,b3,b0,e4,i,eI,eJ,N] [6,bl,b5,b6,fb,fG,cO,b7,bC,fL,fr,fR,fM,117948292080,bm,74296511514,bj,b8],p [j,B,A,t,b,d,bp,c,g,q,f,b2,bN,db,b3,hc,dQ,eK] [6,b5,b6,fd,fJ,fc,28325629405,fe,b7,bj,cj,d3,dC,24489507480,f1,-38178451246,-26744844138,b8],p [j,B,A,t,b,d,bp,c,g,q,f,b2,bN,db,b3,cI,cJ,eK] [6,b5,b6,fd,fJ,fc,28325629405,fe,b7,bj,cj,d3,dC,24489507480,f1,-29263503200,bi,b8],p [j,B,A,t,b,d,bp,c,g,q,f,b2,bN,db,b3,eC,dR,eK] [6,b5,b6,fd,fJ,fc,28325629405,fe,b7,bj,cj,d3,dC,24489507480,f1,11433607108,bl,b8]]
@[reducible] def c14:List FQ.C:=[p [j,e,t,b,d,bp,c,x,g,q,f,b2,z,b1,bd,dX,dw,hd,dW] [30,cv,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dH,el,ce,cr,d0,d0,cb],p [j,e,t,b,d,bp,c,x,g,q,f,b2,z,b1,dY,bF,dw,he,ds] [30,cv,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dH,el,ce,cr,d0,d0,cb],p [j,e,t,b,d,bp,c,x,g,q,f,b2,z,b1,dY,gf,dw,hf,eF] [30,cv,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,dH,el,ce,cr,d0,d0,cb],p [j,e,t,b,d,bp,c,x,g,q,I,f,b2,z,b1,gn,go,dw,cT] [3,ci,88915359222,280188115597,55157755902,33532319909,62421117549,27578882451,bL,b9,1084625778,bn,bf,45884729598,30668257422,bJ,bK,14561785200,bH],p [j,t,b,d,bp,c,x,g,q,f,b2,bZ,b1,dX,gn,go,dr,hg,dw] [30,cG,cn,cp,cx,cC,cm,cg,co,cq,bg,cv,el,27158833353,ce,65005454067,ev,cb,d0],p [j,t,b,d,c,g,U,b1,cL,cM,cU,cV,cI,cJ,gp,gq,gg,gh,gi] [3,63574100415,177911629557,87911620557,eA,bL,63574108839,105703537413,bK,bH,bJ,12095005944,f5,bI,b9,26425884585,341600121573,dy,15703513413],p [j,t,b,d,c,g,q,bP,b1,cL,cM,cU,cV,cI,cJ,gp,d6,gq,gj] [12,320361034365,553091399736,193091363736,cd,bW,dy,573624893832,158555618832,bV,bY,bS,48380023776,-32267382608,bk,bn,292902605394,39638905635,201444477168]]
end _F640_2
private theorem _k38:FQ.allOk 1 _F640_2.c0=true:=by decide +kernel
private theorem _k39:FQ.allOk 2 _F640_2.c1=true:=by decide +kernel
private theorem _k40:FQ.allOk 3 _F640_2.c2=true:=by decide +kernel
private theorem _k41:FQ.allOk 6 _F640_2.c3=true:=by decide +kernel
private theorem _k42:FQ.allOk 8 _F640_2.c4=true:=by decide +kernel
private theorem _k43:FQ.allOk 15 _F640_2.c5=true:=by decide +kernel
private theorem _k44:FQ.allOk 16 _F640_2.c6=true:=by decide +kernel
private theorem _k45:FQ.allOk 16 _F640_2.c7=true:=by decide +kernel
private theorem _k46:FQ.allOk 16 _F640_2.c8=true:=by decide +kernel
private theorem _k47:FQ.allOk 16 _F640_2.c9=true:=by decide +kernel
private theorem _k48:FQ.allOk 16 _F640_2.c10=true:=by decide +kernel
private theorem _k49:FQ.allOk 17 _F640_2.c11=true:=by decide +kernel
private theorem _k50:FQ.allOk 17 _F640_2.c12=true:=by decide +kernel
private theorem _k51:FQ.allOk 17 _F640_2.c13=true:=by decide +kernel
private theorem _k52:FQ.allOk 18 _F640_2.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x312
section ProofsLocalPay71PriceProofG25663x680
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F640_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hs:=m 4 (a (s v3 v4) v7)
def ht:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v15)
def hu:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hv:=a (a (a (a (a (a (a (m 1000003000 (s v0 v1)) (m 979067899 v1)) (m (-939808584) v2)) (m 202335912 v3)) (m 565300465 (s v4 v5))) (m (-767620377) v6)) (m (-148274337) (s v7 v5))) (m 15878258 v8)
def hw:=m 2 (k 1024)
def hx:=s (m 8 v3) (m 4 v7)
def hy:=m 4 (a (s v4 v7) v5)
def hz:=m (-2) (k 1024)
def hA:=s (s (s (a (m 5 (a (a hx v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def hB:=m 3 (k 1024)
def hC:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hD:=m 4 (a (s v0 v1) v2)
def hE:=m 4 v11
def hF:=m 6 (k 1024)
def hG:=m (-6) (k 1024)
def hH:=m (-3) (k 1024)
def hI:=m 2 v11
def hJ:=s hE (m 2 (a v4 v0))
def hK:=m 4 (k 1024)
def fj:=L (k 2) v0
def eO:=L v0 z0
def gd:=L hw v0
def gR:=E v0 (k 1024)
def f7:=L (k 1024) v0
def f9:=L (m 4 v0) v1
def h7:=L v1 (k 1024)
def hi:=L v1 hw
def hq:=L v1 hB
def cS:=L v0 z1
def fQ:=L (k 2) v1
def fU:=L (s v1 v0) (m 2 z0)
def fV:=L (a (s v0 (m 2 v1)) z1) v2
def fX:=L v2 (s v0 (m 2 v1))
def fY:=L hw hD
def fZ:=L hD (k 1024)
def fo:=E hD hw
def fp:=L hB hD
def b:=L z0 v0
def dO:=L (a v1 v0) z1
def h:=L z0 v2
def fw:=L (k 1024) v3
def gk:=L (a v1 v0) v4
def gs:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def gx:=L v5 (k 682)
def r:=L z0 v1
def dk:=L (a v2 v1) z1
def gO:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def gP:=L (k 3) v5
def gQ:=L (s v4 v0) (m 2 (k 341))
def cR:=L z0 v3
def gS:=L (k 1024) v4
def gT:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def gU:=L (s v5 v0) (m 2 (k 340))
def gV:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gW:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gX:=E v4 z1
def gY:=E v5 z1
def gZ:=G (m 2 (s (m 3 v2) (m 2 v3))) (a (m 3 (s v1 v4)) v0)
def h0:=E v3 hw
def h1:=L (k 2) (s (a (m 3 v0) v5) (m 2 v4))
def bu:=L v5 z0
def h2:=L v2 (k 1365)
def fF:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def fG:=E v5 (s (a (m 2 v2) v3) v1)
def fH:=E v2 (k 1024)
def fI:=E (m 4 (a (s v6 v1) v5)) hF
def fJ:=L v6 (k 853)
def h3:=L v4 z0
def f8:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fa:=L (s (m 2 v5) (m 2 v2)) v6
def fb:=L v5 (a v7 v2)
def h4:=E hy (k 1024)
def fc:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def h5:=E hy hw
def h6:=L hB hy
def fK:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fL:=L (k 1024) v6
def fM:=L (a v7 z1) v5
def fN:=E v5 (s (a (m 2 v6) v2) v7)
def h8:=E hy (m 0 (k 1024))
def h9:=E hy (m 1 (k 1024))
def ha:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v0) v5
def hb:=E v2 (s (a (m 2 v6) v4) v7)
def hc:=L (m 5 v2) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v0)) (m 5 v3)) (k 2))
def hd:=E v6 (k 1024)
def he:=E (m 4 (a (s v1 v7) v2)) hF
def hf:=L (a (k 682) z1) v7
def hg:=L v5 (k 1307)
def hh:=L v3 z0
def hj:=L (a v1 v0) v2
def hk:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def hl:=E v6 (s (a (m 2 v4) v5) v3)
def hm:=E v4 (k 1024)
def hn:=E (m 4 (a (s v7 v3) v6)) hF
def ho:=L v7 (k 852)
def hp:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def fO:=L v7 z0
def j:=T (a (a (a (a (a (a hv (m 13957234 v9)) (m 20859957 v10)) (m 100 v11)) (m 30026756 v12)) (m 4290587 v13)) (m 24196824 v14)) z0
def c:=L z0 v8
def e:=L v1 v0
def x:=L z0 v11
def o:=L z0 v9
def i:=L z0 v10
def b9:=L z0 v5
def bx:=L (a v6 v5) (a v4 v0)
def ba:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def y:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dl:=L z0 (a (a v3 v7) v0)
def fP:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def b2:=L z0 v13
def hr:=L z0 v14
def b5:=L (k 1024) v11
def bM:=L (m 0 (k 1024)) v14
def q:=L (n (k 1024)) v12
def l:=L (m 2 v5) v10
def bc:=L (a v2 v5) z1
def cT:=L v5 (a v3 v0)
def bD:=L (a (a v6 v0) v2) z1
def eP:=L (m 2 v2) (a v3 v0)
def fk:=L hs (n (k 1024))
def eQ:=L (m 3 hs) v13
def fR:=L hz v14
def fS:=L hs hz
def fT:=L (a hG (m 1 hs)) v14
def bh:=L z0 v6
def b7:=L z0 v4
def cc:=L z0 v15
def dD:=L (a (a (s (s hx (k 34)) (m 31 v0)) v15) v6) v9
def M:=E hs (k 1024)
def b3:=L (m (-4) (k 1024)) v13
def ct:=L (s (a (a (s (m 5 (a (a hx v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def b1:=L hH v14
def cN:=L (a v2 (m 3 v5)) v15
def bR:=L (s (a (s (m 5 (a (a hx v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d:=L v6 z1
def b8:=L v15 (a (a (m 2 v4) v0) z1)
def dE:=L v3 (s v15 (m 2 v7))
def D:=L v10 z0
def dF:=L (s hu (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def fW:=L v7 (a v4 v0)
def eR:=L z0 (a ht (m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))))
def eS:=L v6 z0
def eT:=L z0 (a ht (m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))))
def d6:=L (s hu (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dG:=L z0 (a ht (m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)))
def eU:=L z0 (a (m 6 ht) (m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))))
def fl:=L z0 (a (m 12 ht) (m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))))
def dH:=L v15 (m 2 v4)
def d7:=L v6 v4
def dI:=L (a v4 (m 2 v7)) (m 2 v15)
def dJ:=L (s hu (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def dK:=L (s hu (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def dL:=L (s hu (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ck:=E hs hw
def cu:=L (m (-8) (k 1024)) v13
def bi:=L hG v14
def cl:=L hB hs
def cv:=L (m (-12) (k 1024)) v13
def g:=T (a (a (a (a (a (a (a (a hv (m 5000 v6)) (m 13957234 v9)) (m 20859957 v10)) (m (-303897248) v11)) (m 100 v12)) (m 30026756 v13)) (m 4290587 v14)) (m 24196824 v15)) z0
def U:=L (n (k 1024)) v13
def I:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bv:=L (s v11 (k 1024)) v8
def bw:=L (a v0 v2) v6
def bA:=L (m (-12) (k 1024)) v14
def d8:=L (s hI v0) v4
def bd:=L hG v15
def cm:=L (a v0 v2) z1
def cw:=L hw v11
def cx:=E v8 v11
def d9:=E v11 hB
def da:=L hI (m 3 v8)
def eV:=L hK v11
def eW:=L hK v8
def dM:=L v11 v4
def dN:=L (a (k 1024) v6) v4
def g0:=L hw hs
def fm:=L (s (m 3 hs) (m 15 (k 1024))) v14
def eX:=E v3 (s v4 v7)
def N:=E v11 (k 1024)
def cO:=L hK v13
def cn:=L (m 9 (k 1024)) v14
def cE:=L hF v15
def b4:=L v2 z0
def bl:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def g1:=L (a z0 z1) v7
def db:=L (a z0 z1) v0
def g2:=L (m 2 v5) (a v4 v0)
def g3:=L z1 v5
def eY:=L (k 2) v10
def eZ:=E v2 z1
def g4:=L (m 2 (a z0 z1)) (s v4 v6)
def f0:=E hs hB
def dc:=L (m (-4) (k 1024)) v15
def g5:=L (m 2 (a (k 460) z1)) (s v4 v6)
def bB:=L (a (a (s (s hx (k 34)) (m 31 v0)) v16) v6) v9
def W:=L (a v2 (m 3 v5)) v16
def fq:=L (a (m (-12) (k 1024)) (m 3 hs)) v14
def fr:=L (a hG (m 1 hs)) v15
def be:=L z0 v16
def g6:=L hs z0
def dd:=L (a hI v16) (a v7 v4)
def f1:=L v7 v4
def g7:=L (m 5 (k 1024)) hs
def bf:=L (m (-4) (k 1024)) v14
def de:=L (m 7 (k 1024)) hs
def fs:=L (m (-5) (k 1024)) v14
def df:=L hJ v16
def g8:=L v16 (k 1024)
def dP:=L hw v13
def ft:=L hw v14
def g9:=L v16 hw
def cP:=L (m 0 (k 1024)) v15
def f2:=L v16 (s hE (k 1024))
def cy:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def ga:=L (a v4 z1) v7
def t:=E v7 (s (a hI v16) v4)
def gb:=L (m (-9) (k 1024)) v14
def gc:=L (s v4 v6) (m 2 (k 460))
def f3:=L v5 z1
def fu:=L (k 3) v16
def gf:=E hs hK
def bS:=L hz v15
def fv:=E hs (m 5 (k 1024))
def bb:=G (m 2 (s (m 3 v4) hI)) (a (m 3 (s v16 v0)) v6)
def bj:=E hs hF
def bC:=L (s (a (a (s (m 5 (a (a hx v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bg:=L hH v15
def cz:=L (a (k 682) z1) v4
def dQ:=L v1 z0
def f4:=L v10 (k 1379)
def gg:=L (a (k 1379) z1) v10
def dg:=L (a z0 z1) v1
def gh:=L v9 (k 1295)
def gi:=L v9 (k 1307)
def fx:=L (a (k 852) z1) v3
def dR:=L (a (k 1307) z1) v9
def fy:=L (a (k 1376) z1) v10
def gj:=L (m 5 v7) (a (a (s (a hE (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def f5:=L v3 (k 853)
def gl:=L (m 2 (a (k 341) z1)) (s v4 v6)
def gm:=L v9 (k 1335)
def dh:=L (a (k 853) z1) v3
def gn:=L (a (k 1335) z1) v9
def go:=L v10 (k 1374)
def gp:=L (a (k 1374) z1) v10
def cF:=L (s hA (m 20 hC)) (m 2 v9)
def gq:=L (m 2 (a (k 340) z1)) (s v4 v6)
def gr:=L v16 z0
def gu:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def di:=L (s (a (m 3 v6) v2) (m 2 v0)) hC
def gv:=L (a z0 z1) v16
def cG:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def gw:=E v16 z1
def dS:=L (s hA (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def dT:=L hC z0
def dU:=L (s (s (a (m 5 (a (a hx v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dV:=L (m (-8) (k 1024)) v14
def dW:=L (m 8 (k 1024)) hs
def cQ:=E v11 hw
def gy:=L hs (m 9 (k 1024))
def gz:=E hs (m 10 (k 1024))
def dX:=L (m 11 (k 1024)) hs
def gA:=L (a (k 1365) z1) v4
def gB:=L hs (m 15 (k 1024))
def gC:=E hs (m 16 (k 1024))
def gD:=L (m 17 (k 1024)) hs
def cA:=L (m 4 (s (s (a v16 hI) v7) v4)) v17
def gE:=L v17 (k 1024)
def gF:=L v17 hw
def gG:=L v17 hB
def f6:=L (m 2 v2) v4
def dj:=L (s v17 (k 1024)) v13
def gH:=L (s v16 (k 1024)) v13
def fz:=L (a hz (m 2 v16)) v15
def dY:=L (a hH (m 3 v17)) v14
def fA:=L hJ v17
def gI:=L hE v13
def gJ:=L hE v16
def fB:=L (a hz (m 2 v17)) v15
def fC:=L (a hH (m 3 v18)) v14
def gK:=L (m 4 (s (s (a v16 hI) v7) v4)) v18
def gL:=L (s v18 (k 1024)) v13
def fD:=L hJ v18
def fE:=L (a hz (m 2 v18)) v15
def gM:=L v18 (s hE (k 1024))
def gN:=L hE v18
def w:Int:=100
def z:Int:=24196824
def A:Int:=30026756
def B:Int:=4290587
def J:Int:=15878258
def V:Int:=20935101
def b0:Int:=6978617
def b6:Int:=20859957
def bk:Int:=360321072
def bm:=-120370148
def bn:Int:=1200
def bo:Int:=190539096
def bp:Int:=290361888
def bq:Int:=51487044
def br:Int:=13957234
def bs:Int:=251221212
def bt:Int:=417026128
def bz:Int:=48393648
def bE:Int:=12871761
def bF:Int:=187653107
def bG:Int:=208513064
def bH:Int:=31756516
def bI:Int:=60053512
def bJ:Int:=69786170
def bK:Int:=8581174
def bL:Int:=90080268
def bN:Int:=209358510
def bO:Int:=27914468
def bP:Int:=72590472
def bQ:Int:=834052256
def bT:Int:=120107024
def bU:Int:=17162348
def bV:Int:=34968979
def bW:Int:=41719914
def bX:Int:=47634774
def bY:Int:=4805065899
def bZ:Int:=62579871
def ca:Int:=63513032
def cb:Int:=96787296
def cd:Int:=125997226
def ce:Int:=137881448
def cf:Int:=362952360
def cg:Int:=41871702
def ch:Int:=450401340
def ci:Int:=533896211
def cj:Int:=64358805
def co:Int:=110604248
def cp:Int:=120370148
def cq:Int:=250319484
def cr:Int:=312899355
def cs:Int:=83740404
def cB:Int:=62805303
def cC:Int:=769327269
def cD:Int:=918610269
def cH:Int:=104663255
def cI:Int:=1459504942
def cJ:Int:=15702127
def cK:Int:=1654577376
def cL:Int:=55828936
def cM:Int:=625539192
def cU:Int:=1406961392
def cV:Int:=145180944
def cW:Int:=1645835002
def cX:Int:=2085130640
def cY:Int:=233740166
def cZ:Int:=25743522
def d0:Int:=3329445456
def d1:Int:=341597328
def d2:Int:=350610249
def d3:Int:=459273614
def d4:Int:=562959321
def d5:Int:=832361364
def dm:Int:=11514230655
def dn:Int:=139268764
def dp:Int:=160465710
def dq:Int:=180160536
def dr:Int:=1876531070
def ds:Int:=191869964
def dt:Int:=202335912
def du:Int:=238173870
def dv:Int:=2719935259
def dw:Int:=279144680
def dx:Int:=3040713363
def dy:Int:=3354739878
def dz:Int:=4935825366
def dA:Int:=631812902
def dB:Int:=79391290
def dC:Int:=837434040
def dZ:=-4805065899
def e0:Int:=10060253988
def e1:Int:=104299785
def e2:Int:=1067792422
def e3:Int:=1084050122
def e4:Int:=10879741036
def e5:Int:=1198361822
def e6:Int:=124670494
def e7:Int:=1251597420
def e8:Int:=125965226
def e9:Int:=142173378
def ea:Int:=1440279561
def eb:Int:=1451809440
def ec:Int:=145530451
def ed:Int:=163957827
def ee:Int:=1673165695
def ef:Int:=167486808
def eg:Int:=180192934
def eh:Int:=19743301464
def ei:Int:=2007290537
def ej:Int:=220168883
def ek:Int:=245628219
def el:Int:=2502156768
def em:Int:=257435220
def en:Int:=277453788
def eo:Int:=2928534829
def ep:Int:=303897248
def er:Int:=3073666164
def es:Int:=426205049
def et:Int:=4396494231
def eu:Int:=4455910728
def ev:Int:=46056922620
def ew:Int:=4618812096
def ey:Int:=4813971300
def ez:Int:=560000759
def eA:Int:=5627845568
def eB:Int:=5969248192
def eC:Int:=6070077360
def eD:Int:=607794496
def eE:Int:=649392751
def eF:Int:=6719625108
def eG:Int:=7348882152
def eH:Int:=7557059148
def eI:Int:=759845019
def eJ:Int:=8340522560
def eK:Int:=8585695826
def eL:Int:=939808584
def eM:Int:=952695480
def eN:Int:=984042292
def fd:=-1582496236
def fe:=-1601688633
def ff:=-238173870
def fg:=-3054561883
def fh:=-480873440
def fi:=-722220888
@[reducible] def c0:List FQ.C:=[p [fj,eO] [1,1],p [eO,fj] [1,1],p [gd,gR] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f7,f9,h7] [4,1,1],p [f7,f9,hi] [4,1,1],p [f7,f9,hq] [4,1,1],p [cS,fQ,fU] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [fV,fX] [1,1],p [fY,fZ] [1,1],p [fo,fp] [1,1],p [fp,fo] [1,1]]
@[reducible] def c3:List FQ.C:=[p [b,dO,h,fw,gk,gs,gx] [3,2,3,4,1,1,6],p [cS,r,dk,fw,gO,gP,gQ] [5,3,3,4,1,3,6],p [cS,r,dk,cR,gS,gT,gU] [5,3,3,3,4,1,6],p [cS,r,gV,gW,gX,gY] [2,1,1,1,-3,1],p [cS,r,gZ,h0,h1,bu,h2] [7,6,2,-8,3,3,12]]
@[reducible] def c4:List FQ.C:=[p [b,fF,fG,fH,fI,fJ,h3] [4,4,12,8,-3,12,12]]
@[reducible] def c5:List FQ.C:=[p [b,r,dk,cR,f8,fa,fb,h4,fc] [1,51,43,2,2,1,4,-1,1],p [b,r,dk,cR,f8,fa,fb,h5,fc] [1,51,43,2,2,1,4,-1,1],p [b,r,dk,cR,f8,fa,fb,h6,fc] [1,51,43,2,2,1,4,1,1],p [b,dO,h,cR,fK,fL,fM,fN,h8] [14,6,1,2,2,2,5,-1,1],p [b,dO,h,cR,fK,fL,fM,fN,h9] [14,6,1,2,2,2,5,-1,1],p [b,ha,hb,hc,hd,he,hf,hg,hh] [27,5,5,11,54,-10,1,5,210],p [b,dO,hj,hk,hl,hm,hn,ho] [12,8,4,4,12,8,-3,12],p [cS,fF,fG,fH,fI,hp,fO,fJ] [14,4,12,8,-3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [j,c,b,e,x,o,i,b9,bx,ba,y,dl,fP,f,b2,hr] [1,J,330725565,V,w,br,b6,119278043,297716085,119294043,d2,16000,-202319912,A,B,z],p [j,c,b,e,o,i,b9,bx,ba,y,dl,fP,f,b2,b5,bM] [1,J,330725565,V,br,b6,119278043,297716085,119294043,d2,16000,-202319912,A,B,w,z],p [j,c,q,b,e,x,o,l,bc,cT,bD,eP,dl,fk,eQ,fR] [12,bo,bk,11748622788,bs,bn,ef,cq,886320548,3617354020,9211444524,589968968,5004313536,1541440263,bq,bp],p [j,c,q,b,e,o,l,bc,cT,bD,eP,dl,fk,eQ,b5,bM] [12,bo,bk,11748622788,bs,ef,cq,886320548,3617354020,9211444524,589968968,5004313536,1541440263,bq,bn,bp],p [j,c,q,b,e,x,o,l,bc,cT,bD,eP,dl,eQ,fS,fT] [12,bo,bk,11748622788,bs,bn,ef,cq,886320548,3617354020,9211444524,589968968,5004313536,bq,1251078375,bp]]
@[reducible] def c7:List FQ.C:=[p [j,c,q,bh,b,h,b7,cc,e,x,dD,ba,y,M,b3,ct,b1] [4,ca,bT,872205891,eI,3847602934,381276985,dn,cs,400,bV,729752471,er,fh,bU,b6,cb],p [j,c,q,bh,b,h,b7,cc,e,dD,ba,y,M,b3,ct,b5,bM] [4,ca,bT,872205891,eI,3847602934,381276985,dn,cs,bV,729752471,er,fh,bU,b6,400,cb],p [j,c,q,bh,b,h,cc,e,x,cN,ba,y,M,b3,bR,ct,b1] [12,bo,bk,2991131090,ea,12508413078,480980682,bs,bn,356453358,cK,e0,fd,bq,bV,bZ,bp],p [j,c,q,bh,b,h,cc,e,cN,ba,y,M,b3,bR,ct,b5,bM] [12,bo,bk,2991131090,ea,12508413078,480980682,bs,356453358,cK,e0,fd,bq,bV,bZ,bn,bp],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,M,b3,bR,dE,b1] [12,bo,bk,eN,eu,bs,bn,eF,cq,cK,ew,d0,fg,bq,cL,eH,bp],p [j,c,q,d,b,e,b8,i,b9,bD,ba,M,b3,bR,dE,b5,bM] [12,bo,bk,eN,eu,bs,eF,cq,cK,ew,d0,fg,bq,cL,eH,bn,bp],p [j,c,q,bh,b,h,b7,e,x,b8,l,y,M,b3,D,dF,b1] [1,J,A,36599977,cd,d3,ce,V,w,bJ,bG,cC,bm,B,bF,b0,z],p [j,c,q,bh,b,h,b7,e,b8,l,y,M,b3,D,dF,b5,bM] [1,J,A,36599977,cd,d3,ce,V,bJ,bG,cC,bm,B,bF,b0,w,z],p [j,c,q,bh,b,b7,e,x,b8,l,y,fW,M,b3,D,b1,eR] [1,J,A,121000935,cd,ce,V,w,bJ,bG,539690462,229636807,bm,B,bF,z,b0],p [j,c,q,b,h,b7,e,x,b8,l,y,M,b3,D,b1,eS,eT] [1,J,A,cd,40556594,en,V,w,bJ,bG,490182589,bm,B,bF,z,68079278,b0],p [j,c,q,b,h,b7,e,x,l,y,M,b3,D,d6,b1,eS,dG] [2,bH,bI,391566792,81113188,694479916,41870202,200,bt,980365178,-240740296,bK,375306214,b0,bz,171051641,b0],p [j,c,q,b,h,b7,e,x,b8,l,y,M,b3,D,b1,eS,eU] [6,95269548,dq,755983356,243339564,1664722728,125610606,600,dw,1251078384,2941095534,fi,cZ,1125918642,cV,268903328,b0],p [j,c,q,bh,b,h,b7,e,x,b8,l,y,M,b3,D,b1,fl] [12,bo,bk,20482704,1511966712,1603257848,d0,bs,bn,dw,el,6440480428,-1444441776,bq,2251837284,bp,b0],p [j,c,q,bh,b,h,b7,e,x,l,y,M,b3,D,b1,dH,eR] [1,J,A,350637742,195783396,d3,ce,V,w,bG,cC,bm,B,bF,z,bJ,b0],p [j,c,q,b,h,b7,e,x,l,bx,y,M,b3,D,b1,dH,eT] [1,J,A,127704118,40556594,209374510,V,w,174473425,68079278,490182589,bm,B,153613468,z,bJ,b0],p [j,c,q,b,h,b7,cc,e,x,l,y,M,b3,D,d6,b1,dG] [125,1984782250,3753344500,17630858860,18753705530,31431379880,5131549230,2616887625,12500,26064133000,68114889265,-15046268500,536323375,23456638375,350637742,3024603000,521689383]]
@[reducible] def c8:List FQ.C:=[p [j,c,q,b,h,b7,e,x,l,bx,y,M,b3,D,b1,dH,eU] [6,95269548,dq,766224708,243339564,1395819400,125610606,600,1116626720,268903328,2941095534,fi,cZ,991466978,cV,dw,b0],p [j,c,q,bh,b,h,b7,e,x,l,y,M,b3,D,b1,dH,fl] [12,bo,bk,20482704,1791111392,1603257848,d0,bs,bn,el,6440480428,-1444441776,bq,2251837284,bp,dw,b0],p [j,c,q,d,b,h,e,b8,i,b9,ba,y,M,b3,d6,b5,bM] [1,J,A,cH,265569566,316319490,V,bN,b6,bt,bt,211037909,bm,B,b0,w,z],p [j,c,q,h,cc,e,x,d7,l,bx,y,M,b3,D,dI,dJ,b1] [1,J,A,eg,32000,V,w,46761307,ec,e8,ez,bm,B,e6,cH,b0,z],p [j,c,q,h,cc,e,d7,l,bx,y,M,b3,D,dI,dJ,b5,bM] [1,J,A,eg,32000,V,46761307,ec,e8,ez,bm,B,e6,cH,b0,w,z],p [j,c,q,bh,b,h,b7,e,x,b8,l,y,M,b3,D,b1,eR] [1,J,A,350637742,cd,d3,ce,V,w,bJ,bG,cC,bm,B,bF,z,b0],p [j,c,q,b,h,b7,e,x,b8,l,bx,y,M,b3,D,b1,eT] [1,J,A,57917948,40556594,209374510,V,w,bJ,174473425,68079278,490182589,bm,B,153613468,z,b0],p [j,c,q,bh,b,h,b7,e,x,l,y,M,b3,D,dK,b1,dG] [11,174660838,330294316,402599747,1595327996,1562701254,3051991668,230286111,1100,2293643704,5950297839,-1324071628,47196457,2064184177,20935851,266165064,cL],p [j,c,q,b,h,b7,e,x,b8,l,bx,y,M,b3,D,b1,eU] [6,95269548,dq,487080028,243339564,1395819400,125610606,600,dw,1116626720,268903328,2941095534,fi,cZ,991466978,cV,b0],p [j,c,q,d,b,e,b8,i,b9,bD,ba,M,b3,bR,dK,b5,bM] [w,1587825800,3002675600,7150760885,56025237270,2093510100,49699326610,2085995700,13788144800,38490100800,27745378800,-11809992230,429058700,45404514,629754929,10000,2419682400],p [j,c,q,bh,b,h,b7,e,x,l,y,M,b3,D,dL,b1,dG] [10,158782580,300267560,470679025,1259972260,1801289340,2774537880,209351010,1000,cX,5599687590,-1203701480,42905870,dr,20935851,241968240,48850319],p [j,c,q,d,b,e,b8,i,b9,bD,ba,y,M,b3,dL,b5,bM] [1,J,A,141838065,367967096,V,488503190,b6,ce,241969870,en,71465569,bm,B,b0,w,z],p [j,c,q,bh,b,h,b7,e,x,dD,cN,ba,y,ck,cu,ct,bi] [4,ca,bT,663302745,eI,3569065406,590180131,cs,400,bV,dn,520849325,er,fh,bU,b6,cb],p [j,c,q,bh,b,h,b7,e,x,cN,ba,y,ck,cu,bR,ct,bi] [12,bo,bk,2269660067,ea,11546451714,721471023,bs,bn,dC,933106353,e0,fd,bq,bV,bZ,bp],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,ck,cu,bR,dE,bi] [12,bo,bk,eN,eu,bs,bn,eF,cq,cK,ew,d0,fg,bq,cL,eH,bp],p [j,c,q,bh,b,h,b7,e,x,b8,l,y,ck,cu,D,dF,bi] [1,J,A,36599977,cd,d3,ce,V,w,bJ,bG,cC,bm,B,bF,b0,z]]
@[reducible] def c9:List FQ.C:=[p [j,c,q,d,b,h,e,x,b8,i,b9,ba,y,ck,cu,d6,bi] [1,J,A,cH,265569566,316319490,V,w,bN,b6,bt,bt,211037909,bm,B,b0,z],p [j,c,q,h,cc,e,x,d7,l,bx,y,ck,cu,D,dI,dJ,bi] [1,J,A,eg,32000,V,w,46761307,ec,e8,ez,bm,B,e6,cH,b0,z],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,ck,cu,bR,dK,bi] [w,1587825800,3002675600,7150760885,56025237270,2093510100,10000,49699326610,2085995700,13788144800,38490100800,27745378800,-11809992230,429058700,45404514,629754929,2419682400],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,y,ck,cu,dL,bi] [1,J,A,141838065,367967096,V,w,488503190,b6,ce,241969870,en,71465569,bm,B,b0,z],p [j,c,q,bh,b,h,b7,e,x,dD,cN,ba,y,cl,cv,ct,bi] [4,ca,bT,663302745,eI,3569065406,590180131,cs,400,bV,dn,520849325,er,480873440,bU,b6,cb],p [j,c,q,bh,b,h,cc,e,x,cN,ba,y,cl,cv,bR,ct,bi] [12,bo,bk,2991131090,ea,12508413078,480980682,bs,bn,356453358,cK,e0,1582496236,bq,bV,bZ,bp],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,cl,cv,bR,dE,bi] [12,bo,bk,eN,eu,bs,bn,eF,cq,cK,ew,d0,3054561883,bq,cL,eH,bp],p [j,c,q,bh,b,h,b7,e,x,b8,l,y,cl,cv,D,dF,bi] [1,J,A,36599977,cd,d3,ce,V,w,bJ,bG,cC,cp,B,bF,b0,z],p [j,c,q,d,b,h,e,x,b8,i,b9,ba,y,cl,cv,d6,bi] [1,J,A,cH,265569566,316319490,V,w,bN,b6,bt,bt,211037909,cp,B,b0,z],p [j,c,q,h,cc,e,x,d7,l,bx,y,cl,cv,D,dI,dJ,bi] [1,J,A,eg,32000,V,w,46761307,ec,e8,ez,cp,B,e6,cH,b0,z],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,cl,cv,bR,dK,bi] [w,1587825800,3002675600,7150760885,56025237270,2093510100,10000,49699326610,2085995700,13788144800,38490100800,27745378800,11809992230,429058700,45404514,629754929,2419682400],p [j,c,q,d,b,e,x,b8,i,b9,bD,ba,y,cl,cv,dL,bi] [1,J,A,141838065,367967096,V,w,488503190,b6,ce,241969870,en,71465569,cp,B,b0,z],p [g,U,d,b,r,I,f,o,i,bc,bv,b5,bw,M,bA,d8,bd] [2,bI,cW,d1,ds,cY,200,bO,bW,bQ,bH,1559546864,co,cJ,bK,e2,bz],p [g,U,d,b,cm,r,I,f,o,i,bc,M,bA,d8,cw,cx,bd] [2,bI,1535230754,d1,co,ds,cY,200,bO,bW,bQ,cJ,bK,e2,1559546864,-31756516,bz],p [g,U,d,b,cm,r,I,f,o,i,bc,M,bA,d8,d9,da,bd] [6,dq,4605692262,1024791984,331812744,575609892,701220498,600,83743404,125159742,el,47106381,cZ,3203377266,-4646884076,bH,cV],p [g,U,d,b,r,I,f,o,i,bc,bw,M,bA,d8,eV,eW,bd] [2,bI,cW,d1,ds,cY,200,bO,bW,bQ,co,cJ,bK,e2,1527790348,bH,bz]]
@[reducible] def c10:List FQ.C:=[p [g,d,b,cm,r,I,f,o,i,bc,bv,dM,dN,g0,fm,b2,bd] [2,1043476312,1409389750,co,ds,cY,200,bO,bW,bQ,bH,576037980,491754442,10041395,bK,bI,bz],p [g,c,b,e,f,o,i,b9,cT,bx,eX,N,cO,cn,cE,b4,fO] [1,J,211431522,V,w,br,b6,d2,21000,767615377,-202314912,ep,A,B,z,eL,350589249],p [g,c,d,h,r,I,f,o,i,bl,N,cO,cn,cE,g1,bu,eO] [2,bH,1535230754,1190928340,dp,dt,200,bO,bW,565300465,eD,bI,bK,bz,1601688633,bQ,302903131],p [g,c,d,r,I,f,o,i,d7,bl,N,cO,cn,cE,b4,bu,db] [1,J,233719166,80232855,101167956,w,br,b6,ci,cJ,ep,A,B,z,472328252,bt,eE],p [g,c,d,b,e,f,o,cT,g2,eX,N,cO,cn,cE,b4,g3,eY] [1,J,767615377,211431522,V,w,br,d2,bt,148274337,ep,A,B,z,eL,767636377,b6],p [g,c,d,b,r,I,f,o,i,bl,N,cO,cn,cE,eZ,bu,g4] [1,J,233719166,eE,80232855,101167956,w,br,b6,cJ,ep,A,B,z,472328252,bt,ci],p [g,c,U,d,b,r,I,f,o,i,b9,bc,N,f0,bi,dc,g5] [2,bH,bI,467438332,1298785502,ds,cY,200,bO,bW,co,944656504,eD,cJ,bK,bz,e2]]
@[reducible] def c11:List FQ.C:=[p [g,U,d,b,cm,e,f,o,i,bB,bc,W,cT,bv,b5,fq,d8,fr] [4,bT,3070461505,4339296833,3493570862,cs,400,55828933,83439828,3,265663471,3,1402441032,ca,2184133040,bU,1668104500,cb],p [g,U,d,b,h,be,r,I,f,o,i,W,bv,b5,g6,fq,dd,fr] [15,ch,dm,dz,cU,dv,dx,dy,1500,bN,cr,cX,du,5289846948,362581494,cj,bY,cf],p [g,U,d,b,h,be,r,I,f,o,i,W,bv,b5,M,bA,dd,bd] [15,ch,dm,dz,cU,dv,dx,dy,1500,bN,cr,cX,du,5289846948,cD,cj,bY,cf],p [g,U,d,b,h,be,r,I,f,o,i,W,M,bA,dd,cw,cx,bd] [15,ch,dm,dz,cU,dv,dx,dy,1500,bN,cr,cX,cD,cj,bY,5289846948,ff,cf],p [g,U,d,b,h,be,r,I,f,o,i,W,M,bA,dd,d9,da,bd] [15,ch,dm,dz,cU,dv,dx,dy,1500,bN,cr,cX,cD,cj,bY,-5210455658,dB,cf],p [g,U,d,b,h,be,r,I,f,o,i,W,M,bA,dd,eV,eW,bd] [15,ch,dm,dz,cU,dv,dx,dy,1500,bN,cr,cX,cD,cj,bY,5051673078,du,cf],p [g,U,d,b,cm,e,f,i,bB,bc,W,bv,dM,dN,f1,fm,cl,bd] [1,A,680479941,1097090569,550696924,V,w,b6,br,375154426,br,J,288018990,73178202,518097057,B,91370207,z],p [g,U,d,b,cm,e,f,i,bB,bc,W,bv,dM,dN,f1,g7,bf,bd] [1,A,680479941,1097090569,550696924,V,w,b6,br,375154426,br,J,288018990,73178202,518097057,78498446,B,z],p [g,U,d,b,e,f,i,bB,bc,W,bv,bw,dM,dN,f1,de,bA,bd] [1,A,1231176865,1097090569,V,w,b6,br,375154426,br,J,550696924,288018990,73178202,518097057,78498446,B,z],p [g,c,d,b,r,I,f,o,i,bc,b5,bw,bl,b2,fs,df,g8,dc] [2,bH,cW,d1,dp,dt,200,bO,bW,bQ,1527790348,co,31404254,bI,bK,ci,ci,bz],p [g,c,d,b,r,I,f,o,i,bc,b5,bw,bl,dP,ft,df,g9,cP] [2,bH,cW,d1,dp,dt,200,bO,bW,bQ,1527790348,co,31404254,bI,bK,ci,ci,bz],p [g,c,d,b,r,I,f,o,i,bc,bw,bl,N,dP,cn,df,f2,cP] [2,bH,cW,d1,dp,dt,200,bO,bW,bQ,co,31404254,eD,bI,bK,ci,ci,bz],p [g,c,d,b,r,I,f,o,i,bl,N,cO,cn,df,cE,eZ,bu,f2] [2,bH,1535230754,230993080,dp,dt,200,bO,bW,31404254,eD,bI,bK,ci,bz,944656504,bQ,ci],p [g,c,d,h,r,I,f,o,l,W,b5,cy,ga,t,ck,b2,gb,bd] [3,bX,1659788007,698481630,1365903113,142592168,300,cg,bZ,375306214,1125036932,643058124,286755791,-1018364338,241073212,bL,bE,bP],p [g,c,U,d,h,be,r,I,f,o,i,b5,t,f0,bi,dc,bu,gc] [3,bX,bL,3948121253,1180586248,1948178253,937197697,1000003000,300,cg,bZ,2984664762,-1948178253,348249566,bE,bP,1251078384,1645275122],p [g,c,U,d,b,r,I,f,o,f3,bc,b5,t,f0,bi,dc,eY,fu] [5,dB,150133780,3838076885,1645275122,1013571121,1118246626,500,bJ,1859074224,226056416,1683891026,fe,306203423,21452935,120984120,e1,1601688633]]
@[reducible] def c12:List FQ.C:=[p [g,c,d,b,h,r,I,f,o,l,W,b5,cy,t,gf,b2,b1,bS] [15,du,eK,ei,e5,eB,es,1500,bN,cr,dr,5051673078,eo,dZ,cD,ch,cj,cf],p [g,c,U,d,b,be,r,f,o,i,W,b5,cy,t,fv,bM,cP,bu] [5,dB,150133780,2719830259,527028496,257385591,2131817747,500,bJ,e1,226056416,1683891026,1118246626,fe,306203423,21452935,120984120,cU],p [g,c,U,d,b,r,I,f,o,f3,bc,b5,t,fv,bM,cP,eY,fu] [5,dB,150133780,3838076885,1645275122,1013571121,1118246626,500,bJ,1859074224,226056416,1683891026,fe,306203423,21452935,120984120,e1,1601688633],p [g,c,d,f,bb,t,N,bj,b2,bf,bC,bg,b4,cz,bu,dQ,db,f4] [3,bX,975229502,300,1118258119,3564132867,3566925002,-570468954,bL,bE,cg,bP,2819425752,d5,d5,cB,1655076339,104906937],p [g,c,d,f,bB,bb,t,N,bj,b2,bf,bg,b4,cz,bu,dQ,db,gg] [3,bX,1756834606,300,cg,504139823,1554291171,2003714794,-235495338,bL,bE,bP,2819425752,1167334980,1251078384,cB,189566769,bZ],p [g,c,e,f,bw,bb,t,N,bj,b2,bf,bC,bg,b4,dg,f4,gh] [15,du,10196851991,1500,4834735070,13221269765,42791505255,37256390170,-7014151590,ch,cj,cM,cf,9262393690,9882825476,2189257413,416180682],p [g,c,d,e,f,t,N,bj,b2,bf,bC,bg,b4,gi,dg,f4,fx] [20,317565160,11182046260,60034568288,2000,4170261280,14418467520,3869067645,600535120,85811740,bQ,483936480,18796171680,554907576,59615866268,2919009884,52885079060],p [g,c,d,e,f,bB,t,N,bj,b2,bf,bC,bg,b4,cz,bu,dg,fx] [4,ca,2931192744,3917251587,400,bV,dn,1494126520,252725910,bT,bU,b6,cb,3759234336,1389566984,cI,3833511183,2934397400],p [g,c,d,f,bb,t,N,bj,b2,bf,bC,bg,b4,cz,bu,dR,dQ,db] [4,ca,2116248846,400,849912877,2654038416,3124014316,-410935482,bT,bU,b6,cb,3759234336,cI,cI,bV,cs,2451551305],p [g,c,d,e,f,bb,t,N,bj,b2,bf,bC,bg,b4,cz,bu,dR,dg] [4,ca,2116248846,2451551305,400,849912877,2654038416,3124014316,-410935482,bT,bU,b6,cb,3759234336,cI,cI,bV,2367810901],p [g,c,d,f,bb,t,N,bj,b2,bf,bg,b4,cz,bu,dR,fy,dQ,db] [1,J,650745294,w,116870083,d2,537637414,-50583978,A,B,z,eL,bt,bt,br,b6,V,eE],p [g,c,d,e,f,bb,t,N,bj,b2,bf,bg,b4,cz,bu,dR,fy,dg] [1,J,650745294,eE,w,116870083,d2,537637414,-50583978,A,B,z,eL,bt,bt,br,b6,628457650],p [g,c,e,f,bB,f3,bw,t,gj,N,bj,b2,bf,bC,bg,b4,f5,gl] [32,508104256,669923232,3200,279751832,11676039536,15169618996,1114150112,9167541692,48623178928,-9437619835,960856192,137298784,166879656,774298368,14904255692,22362529260,20284077564],p [g,c,d,e,f,bB,b9,W,t,N,bj,b2,bf,bC,bg,b4,gm,dh] [248,3937807984,174066927762,5191905048,24800,9835099064,15739356010,35409554138,-19107868404,37150780696,30271661729,7446635488,1064065576,1293317334,6000812352,197662974694,7667022366,301679438964],p [g,c,d,e,f,W,bb,t,N,bj,b2,bf,bC,bg,b4,gn,f5,cz] [48,762156384,15923742548,1004884848,4800,5838019768,19670198128,54424172036,44754619464,-10575153545,1441284288,205948176,cq,1161447552,39272792264,419627748,22575711044,5838019768],p [g,c,d,b,e,f,b9,W,t,N,bj,b2,bf,bC,bg,b4,dh,go] [4,ca,2791316828,6596060524,cs,400,554907576,554907576,-275762896,664063200,496359741,bT,bU,cL,cb,3204326760,5027940052,139875916]]
@[reducible] def c13:List FQ.C:=[p [g,c,d,b,e,f,bB,b9,W,b5,t,bj,b2,bf,bg,b4,dh,gp] [4,ca,3014632572,2185574580,cs,400,cL,666565448,778223320,229199776,-722394384,384701869,bT,bU,cb,2981011016,2794782612,83439828],p [g,c,e,f,l,bb,t,N,bj,b2,bf,D,cF,bg,gq,b4,f5,gr] [12,bo,bs,bn,el,2743863940,10638063424,13947438064,-2214692845,bk,bq,2251837284,83743404,bp,6467520584,11277703008,3081004276,1569037564],p [g,c,d,e,f,l,t,N,bj,b2,bf,D,gu,di,cF,bg,b4,gv] [2,bH,408927003,41870202,200,bt,327915654,1263625804,-240740296,bI,bK,375306214,ek,685965985,br,bz,1193651183,743250890],p [g,c,d,b,be,e,f,l,t,N,b2,bf,D,di,cF,bg,b4,dh] [3,bX,1433985887,1189037711,633395743,cB,300,cM,10392889,932477522,bL,bE,d4,434430122,20935851,bP,2384995630,1444441776],p [g,c,d,b,e,f,i,t,cG,N,bj,b2,bf,cF,bg,eZ,gw,bu] [1,J,767615377,ej,V,w,b6,ed,465797102,dA,bm,A,B,b0,z,-923379824,94171657,bt],p [g,c,d,b,be,e,f,l,t,N,bj,b2,bf,D,dS,b4,bg,dh] [4,ca,4187040228,3860442660,275762896,cs,400,bQ,-554907576,105773840,426573571,bT,bU,750612428,bO,4317523696,cb,3632216652],p [g,c,d,h,e,f,l,bw,bb,t,N,bj,b2,bf,D,dT,dU,bg] [3,bX,e3,e9,cB,300,cM,2961599130,ee,et,3012017426,-570468954,bL,bE,d4,d5,cg,bP],p [g,c,U,d,b,be,e,f,bB,W,bb,t,N,de,dV,bC,bd,b4] [12,bo,bk,5164397340,612990873,624845534,bs,bn,104906937,cI,3629180892,9220998492,7572040392,1442620320,bq,bZ,bp,9818198066],p [g,c,U,d,h,be,e,f,l,t,cG,N,de,dV,D,di,cF,bd] [1,J,A,327277611,262873175,cd,V,w,bG,ed,ek,dA,cp,B,bF,ej,b0,z],p [g,c,U,d,b,be,e,f,l,bb,t,N,de,dV,D,dS,b4,bd] [1,J,A,744075336,57056502,68940724,V,w,bG,302684721,cC,dA,cp,B,bF,b0,1079380924,z],p [g,c,U,d,h,e,f,l,bw,bb,t,N,de,dV,D,dT,dU,bd] [3,bX,bL,e3,e9,cB,300,cM,2961599130,ee,et,3012017426,570468954,bE,d4,d5,cg,bP],p [g,c,U,d,b,e,f,bB,bc,W,bb,t,cG,N,bA,dW,bC,bd] [20,317565160,600535120,10451977089,2866299644,418702020,2000,174844895,2409716897,1629269271,4203986631,11679034442,3689296378,12620067320,85811740,2404367200,e1,483936480],p [g,c,U,d,h,be,e,f,l,t,cG,N,bA,dW,D,di,cF,bd] [1,J,A,327277611,262873175,cd,V,w,bG,ed,ek,dA,B,cp,bF,ej,b0,z],p [g,c,U,d,b,be,e,f,l,bb,t,N,bA,dW,D,dS,b4,bd] [1,J,A,744075336,57056502,68940724,V,w,bG,302684721,cC,dA,B,cp,bF,b0,1079380924,z],p [g,c,U,h,cm,e,f,l,bw,bb,t,N,bA,dW,D,dT,dU,bd] [3,bX,bL,e9,e3,cB,300,cM,1877549008,ee,et,3012017426,bE,570468954,d4,d5,cg,bP],p [g,U,d,b,h,r,I,f,o,l,W,cy,t,cQ,cx,b1,bS,gy] [15,ch,eK,ei,e5,eB,es,1500,bN,cr,dr,eo,dZ,-5289846948,ff,cj,cf,cD]]
@[reducible] def c14:List FQ.C:=[p [g,d,b,h,r,I,f,o,l,W,cy,t,cQ,cx,b1,bS,gz,b2] [15,eK,ei,e5,eB,es,1500,bN,cr,dr,eo,dZ,-5289846948,ff,cj,cf,cD,ch],p [g,U,d,b,be,e,f,bB,W,bb,t,cQ,cx,b1,bS,dX,bC,b4] [12,bk,5164397340,612990873,624845534,bs,bn,104906937,cI,3629180892,9220998492,7381501296,-190539096,bq,bp,1442620320,bZ,9818198066],p [g,U,d,h,be,e,f,l,t,cG,cQ,cx,b1,bS,dX,D,di,cF] [1,A,327277611,262873175,cd,V,w,bG,ed,ek,615934644,-15878258,B,z,cp,bF,ej,b0],p [g,U,d,b,e,f,l,bb,t,cQ,cx,b1,bS,dX,D,dS,b4,gA] [3,bL,2301166732,377991678,cB,300,cM,839113439,2307981807,2123566828,-47634774,bE,bP,361110444,d4,20935851,3238142772,413644344],p [g,U,h,cm,e,f,l,bw,bb,t,cQ,cx,b1,bS,dX,D,dT,dU] [3,bL,e9,e3,cB,300,cM,1877549008,ee,et,2964382652,-47634774,bE,bP,570468954,d4,d5,cg],p [g,U,d,b,h,r,I,f,o,l,W,cy,t,d9,da,b1,bS,gB] [15,ch,eK,ei,e5,eB,es,1500,bN,cr,dr,eo,dZ,-5210455658,dB,cj,cf,cD],p [g,d,b,r,I,f,o,l,W,bb,cy,t,d9,da,b1,bS,gC,b2] [36,20365997618,5536514382,13247670021,663383571,3600,502460424,750958452,4503674568,599180911,6668975043,-9375106878,-10587714664,bo,154461132,871085664,1845156099,1080963216],p [g,U,d,cm,e,f,bB,l,bc,W,bb,t,cG,d9,da,b1,bS,gD] [9,270240804,5488148350,569406050,188415909,900,125615106,187739613,528684582,949690448,1294774937,3060249469,1602624044,3581204874,bX,38615283,217771416,706486014],p [g,U,d,b,r,I,f,o,l,W,bb,cy,t,cG,eV,eW,b1,bS] [12,bk,7608735250,4305712926,1955681875,221127857,bn,ef,cq,1501224856,609761659,992887615,-664827494,1230104066,121934648,bo,bq,bp]]
@[reducible] def c15:List FQ.C:=[p [g,c,d,b,h,be,r,I,f,o,i,W,b5,bl,b2,fs,cA,gE,dc] [60,eM,ev,eh,eA,e4,ey,eC,6000,dC,e7,eJ,20206692312,eG,1801605360,em,bY,bY,eb],p [g,c,d,b,h,be,r,I,f,o,i,W,b5,bl,dP,ft,cA,gF,cP] [60,eM,ev,eh,eA,e4,ey,eC,6000,dC,e7,eJ,20206692312,eG,1801605360,em,bY,bY,eb],p [g,c,d,b,h,be,r,I,f,o,i,W,b5,bl,dP,cn,cA,gG,cP] [60,eM,ev,eh,eA,e4,ey,eC,6000,dC,e7,eJ,20206692312,eG,1801605360,em,bY,bY,eb],p [g,c,d,b,r,I,f,o,i,b9,W,bx,bl,f6,dj,N,cn,cA,cE] [3,bX,1589810412,874821462,240698565,303503868,300,cg,bZ,542920551,bk,713035719,167213405,288117794,bL,191049600,bE,bL,bP],p [g,d,b,e,f,o,i,bc,bv,bw,eX,bl,gH,cw,fz,dY,df,f2,fA] [2,cW,299727126,41870202,200,bO,bW,bQ,bH,co,-404671824,cY,bI,154299340,bz,bK,508152689,351311881,cZ],p [g,d,b,r,I,f,o,l,bc,bx,bv,bl,f6,cw,fz,dY,gI,gJ,fA] [1,461187597,317221449,80232855,101167956,w,br,b6,68878434,306427780,J,cJ,201724909,77149670,z,B,A,bz,bE]]
@[reducible] def c16:List FQ.C:=[p [g,d,b,h,be,r,I,f,o,i,W,bv,bl,b2,dj,cw,fB,fC,cA,gK] [60,ev,eh,eA,e4,ey,eC,6000,dC,e7,eJ,eM,eG,672464001,1129141359,21159387792,eb,em,4032760239,772305660],p [g,d,b,h,be,r,I,f,o,i,W,bv,bl,dj,gL,cw,fB,fC,cA,fD] [42,32239845834,13282339824,2863549496,6808861924,3369779910,4249054152,4200,586203828,876118194,5838365792,666886836,4875231906,1129273713,131850039,15887513856,1016266608,180204654,3161806929,672464001],p [g,d,b,r,I,f,o,i,b9,W,bv,bw,bl,dj,cw,fE,dY,fD,gM,cA] [6,5037344822,1811008072,481397130,607007736,600,83743404,125159742,586536456,1029564408,95269548,431652560,437400898,dq,1492462428,cV,cZ,743718293,453356405,257391102],p [g,d,b,r,I,f,o,i,b9,W,bx,bv,bl,f6,dj,cw,fE,dY,gN,cA] [3,1667040978,797590896,240698565,303503868,300,cg,bZ,929073381,514782204,635805153,bX,218700449,107913140,bL,746231214,bP,bE,cV,128695551]]
end _F640_3
private theorem _k53:FQ.allOk 1 _F640_3.c0=true:=by decide +kernel
private theorem _k54:FQ.allOk 2 _F640_3.c1=true:=by decide +kernel
private theorem _k55:FQ.allOk 3 _F640_3.c2=true:=by decide +kernel
private theorem _k56:FQ.allOk 6 _F640_3.c3=true:=by decide +kernel
private theorem _k57:FQ.allOk 7 _F640_3.c4=true:=by decide +kernel
private theorem _k58:FQ.allOk 8 _F640_3.c5=true:=by decide +kernel
private theorem _k59:FQ.allOk 15 _F640_3.c6=true:=by decide +kernel
private theorem _k60:FQ.allOk 16 _F640_3.c7=true:=by decide +kernel
private theorem _k61:FQ.allOk 16 _F640_3.c8=true:=by decide +kernel
private theorem _k62:FQ.allOk 16 _F640_3.c9=true:=by decide +kernel
private theorem _k63:FQ.allOk 16 _F640_3.c10=true:=by decide +kernel
private theorem _k64:FQ.allOk 17 _F640_3.c11=true:=by decide +kernel
private theorem _k65:FQ.allOk 17 _F640_3.c12=true:=by decide +kernel
private theorem _k66:FQ.allOk 17 _F640_3.c13=true:=by decide +kernel
private theorem _k67:FQ.allOk 17 _F640_3.c14=true:=by decide +kernel
private theorem _k68:FQ.allOk 18 _F640_3.c15=true:=by decide +kernel
private theorem _k69:FQ.allOk 19 _F640_3.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x680

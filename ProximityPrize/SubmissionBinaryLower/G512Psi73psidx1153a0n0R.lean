import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F432_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hl:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hm:=m 4 (a (s v3 v4) v7)
def hn:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def ho:=m 4 (a (s v0 v1) v2)
def hp:=a (a (a (a (a (a (a (m 421072896 (s v0 v1)) (m 421072896 v1)) (m (-802616320) v2)) (m 123302204 v3)) (m 278005956 (s v4 v5))) (m (-401308160) v6)) (m (-71578820) (s v7 v5))) (m 333092710 v8)
def hq:=s (m 8 v3) (m 4 v7)
def hr:=m (-2) (k 512)
def hs:=a (a hl (k 31)) (m 15 v16)
def ht:=m 2 (k 512)
def hu:=a (a hl (k 21)) (m 15 v16)
def hv:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hw:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hx:=m 5 (k 512)
def hy:=s (s (s (a (m 5 (a (a hq v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def hz:=m (-3) (k 512)
def hA:=m 3 (k 512)
def hB:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def hC:=s (s hq (k 34)) (m 31 v0)
def hD:=s v4 v6
def hE:=m 2 v12
def hF:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hG:=m 4 (k 512)
def hH:=m (-6) (k 512)
def hI:=m 5 (a (a hq v16) v6)
def hJ:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hK:=s v0 (m 2 v1)
def hL:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def eD:=L (k 2) v0
def ec:=L v0 z0
def fL:=L v1 z0
def gx:=L hK (m 4 z0)
def gF:=L (m 4 (a z0 z1)) hK
def b2:=L z0 v1
def gW:=L (a hK z1) v2
def h5:=L v2 hK
def hf:=E ho (n (k 512))
def fl:=L ho hr
def fs:=L z0 ho
def cI:=L ho z0
def dl:=E ho ht
def eH:=L hA ho
def ee:=E ho (k 512)
def eN:=L ht ho
def eh:=L ho (k 512)
def ei:=L hx ho
def ej:=L (m 7 (k 512)) ho
def fI:=L ho ht
def eX:=E ho hA
def fO:=L hG ho
def fQ:=E v0 z1
def fS:=L v0 (a v1 v2)
def fX:=E v3 z0
def g3:=L (s v4 v3) (m 2 (k 128))
def g7:=L (m 4 (a (s v1 v4) v2)) hr
def gf:=L (k 3) v0
def go:=L v1 (k 360)
def gv:=E v2 (s (a (m 2 v3) v0) v1)
def gy:=L (a (k 333) z1) v4
def gz:=L (k 512) v3
def gA:=E (m 4 (a (s v4 v1) v2)) hx
def ew:=L z0 (a (a v0 v1) v2)
def gB:=L (s v3 v4) (m 2 (k 127))
def b5:=L z0 v5
def gC:=L (a (a v4 v2) v5) z1
def gD:=L (m 4 (a (s v0 v3) v1)) hr
def d7:=L z0 v3
def gE:=L (s v4 v5) (m 2 (k 127))
def gG:=L (a (a v5 v2) v3) z1
def gH:=L (m 4 (a (s v0 v4) v1)) hr
def gI:=L (a (a v4 v2) v3) z1
def gJ:=L (s v5 v4) (m 2 (k 127))
def gK:=L (m 4 (a (s v0 v5) v1)) hr
def gL:=L v0 z1
def ey:=E v1 (s (a (m 2 v2) v3) v4)
def fe:=E v3 z1
def gM:=L (s v4 v0) (m 2 (k 179))
def gN:=L (k 4) (s (m 2 v5) v1)
def dM:=L (k 512) v2
def gO:=E (m 4 (a (s v5 v4) v1)) hx
def e:=L z0 v0
def gP:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def gQ:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def gR:=L v3 z1
def gS:=E v5 z1
def gT:=E v4 z1
def gU:=L (k 2) v1
def gV:=L (a v2 v3) z1
def gX:=L (a v1 (m 2 v0)) (m 2 v4)
def gY:=L (a (a (s (m 8 v6) (m 4 v0)) v4) v5) (s (a (k 34) (m 31 v2)) z1)
def gZ:=E (m 4 (a (s v6 v1) v0)) (k 512)
def h0:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def h1:=L v4 (a v5 v1)
def d:=L z0 v6
def h2:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def h3:=L (a v1 v0) z1
def bx:=L z0 v2
def h4:=L (s (m 2 v4) (m 2 v1)) v7
def h6:=E (m 4 (a (s v3 v5) v4)) (k 512)
def h7:=L (a v0 z1) v1
def h8:=E v1 (s (a (m 2 v2) v3) v0)
def b8:=L z0 v4
def h9:=L (a v5 v6) z1
def ha:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def hb:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 512))
def hc:=L (a v2 v0) z1
def hd:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 512))
def he:=L (a v4 z1) v5
def hg:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def hh:=E v5 (s (a (m 2 v7) v1) v4)
def ez:=L (k 512) v7
def ff:=L (a v0 v1) z1
def fg:=L (a (s (m 4 v1) (m 3 v0)) v2) (s (m 2 v3) v4)
def cw:=L v5 z1
def fh:=E v4 (s (a (m 2 v7) v6) v8)
def fi:=L (s v8 v5) (m 2 (k 178))
def fj:=E (m 4 (a (s v3 v8) v4)) hx
def fk:=L (m 2 (a (k 178) z1)) (s v4 v5)
def fm:=L (a (s (m 4 v0) (m 3 v6)) v7) (s (m 2 v8) v1)
def fo:=L v4 (k 358)
def fp:=L (a v6 v0) v5
def eA:=L z0 v7
def fq:=E (m 4 (a (s v8 v4) v1)) hx
def fr:=E v0 (s (a (m 2 v1) v2) v3)
def hi:=L v4 z0
def hj:=L v6 (k 333)
def hk:=L (a (s (m 4 v5) (m 3 v7)) v8) (s (m 2 v6) v0)
def c:=L z0 v8
def eE:=L (k 3) v2
def ft:=L (a v7 v5) v4
def eF:=L (k 512) v1
def fu:=E (m 4 (a (s v6 v3) v0)) hx
def fv:=L v4 z1
def fw:=L (s v3 v4) (m 2 (k 179))
def fx:=L (a (s (m 4 v6) (m 3 v7)) v5) (s (m 2 v8) v0)
def fy:=L (a v7 v6) z1
def fz:=E (m 4 (a (s v8 v3) v0)) hx
def f:=T (a (a (a (a (a (a hp (m 7296512 (a v9 (m 25 v10)))) (m (-91206400) v11)) (m 9010505 v12)) (m 16253618 v13)) (m 648483 v14)) (m 15949256 v15)) z0
def ed:=E (a (s v3 v4) v7) z0
def t:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def b1:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def q:=L z0 v9
def bM:=L (s v11 (m 2 v5)) (m 4 z0)
def l:=L z0 v12
def g:=L z0 v13
def br:=L z0 v14
def eG:=L z0 v15
def b:=L z0 v10
def o:=L (s v11 (k 2)) v10
def bN:=L (m 4 (a z0 z1)) (s v11 (m 2 v5))
def bw:=L (m 0 (k 512)) v15
def bb:=L (k 512) v12
def bf:=L (a v0 v2) z1
def cY:=L (s (m 5 hC) (m 40 v4)) (m 3 (a (a v9 (m 8 v11)) (m 4 v5)))
def h:=L (n (k 512)) v13
def b0:=L (m (-4) (k 512)) v14
def V:=E hm (k 512)
def fA:=L (m (-12) (k 512)) v14
def bY:=L hH v15
def eI:=L hA hm
def bt:=L (a (a v6 v0) v2) z1
def cJ:=L z0 (a (a v3 v7) v0)
def cZ:=L (m 2 v2) (a v3 v0)
def bh:=L (a v2 v5) z1
def bJ:=L (m 3 hm) v14
def fB:=L hr v15
def cq:=L v5 (a v3 v0)
def eJ:=L hm (n (k 512))
def bO:=L v6 z1
def b9:=L (m 2 v5) v11
def eK:=L (n v0) v3
def i:=L v11 z0
def bl:=L v2 z0
def cf:=L (a hH (m 1 hm)) v15
def eL:=L hm (m 512 (n (k 3)))
def b4:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def ef:=L (m 2 (a (k 127) z1)) hD
def eM:=L (m 512 (a (n (k 3)) z1)) hm
def cr:=L v5 z0
def dm:=E v2 z1
def eg:=L hm hr
def fC:=L (m 2 (a (k 128) z1)) hD
def fD:=L hm hz
def bP:=L (m (-4) (k 512)) v15
def eO:=L (a (s hI (m 18 v11)) (m 10 v5)) v9
def dn:=L v7 (a v4 v0)
def eP:=L (s (m 2 v7) (m 2 v0)) v16
def I:=L hz v15
def eQ:=L (a (a hC v16) v6) v9
def bn:=L v16 (a (a (m 2 v4) v0) z1)
def eR:=L v3 (s v16 (m 2 v7))
def eS:=L (s hn (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bF:=L v16 z1
def dp:=L z0 (a hu hJ)
def dq:=L z0 (a hu hF)
def fE:=L z0 (a hu hB)
def dr:=L (a v4 (m 2 v7)) (m 2 v16)
def ds:=L z0 (a (m 6 hu) hv)
def dt:=L z0 (a (m 12 hu) hw)
def du:=L z0 (a hs hJ)
def eT:=L z0 (a hs hF)
def cs:=L (s hn (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def dv:=L z0 (a hs hB)
def dw:=L z0 (a (m 6 hs) hv)
def dx:=L z0 (a (m 12 hs) hw)
def eU:=L (a v2 (m 3 v5)) v16
def dy:=L v16 (m 2 v4)
def cK:=L v6 v4
def fF:=L z0 (a hs (m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))))
def ek:=L (k 2) v4
def el:=E v16 z1
def eV:=L (s hn (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def d0:=L (s hn (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def fG:=L (s (a (s hI (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def d1:=L (s hn (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def ct:=L (m (-8) (k 512)) v14
def bQ:=E hm ht
def fH:=L (s (a (a (s hI (m 4 v11)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fJ:=L z1 (a v3 v0)
def j:=T (a (a (a (a (a (a (a (a hp (m 802616320 v6)) (m 7296512 (a v9 (m 25 v10)))) (m (-91206400) v11)) (m (-166546355) v12)) (m 9010505 v13)) (m 16253618 v14)) (m 648483 v15)) (m 15949256 v16)) z0
def dz:=L (s hE v0) v4
def x:=L (a v0 v2) v6
def bc:=L (n (k 512)) v14
def dA:=L (a (m (-12) (k 512)) (m 3 hm)) v15
def eW:=L (a hH (m 1 hm)) v16
def fK:=L z0 hm
def bs:=L hH v16
def dB:=L (m (-12) (k 512)) v15
def dC:=L (s (m 3 hm) (m 15 (k 512))) v15
def fM:=L ht hm
def bu:=E v3 (s v4 v7)
def em:=L (m 2 v5) (a v4 v0)
def en:=L (m 6 (k 512)) v16
def eY:=L hG v14
def eo:=L (m 2 v2) v4
def ba:=L (s v12 (k 512)) v8
def cL:=L (m 9 (k 512)) v15
def fN:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def eZ:=L hD (m 2 (k 179))
def f0:=L (a (k 358) z1) v4
def bq:=L (m 0 (k 512)) v16
def bG:=E hm hx
def dD:=L v3 (k 333)
def cM:=L (m 2 (a (k 179) z1)) hD
def d2:=L (a (k 333) z1) v3
def fP:=L (a z0 z1) v6
def f1:=L hm z0
def d3:=L (a hE v17) (a v7 v4)
def cu:=L z0 v17
def bm:=L (a v2 (m 3 v5)) v17
def ep:=L v7 v4
def cv:=L (a (a hC v17) v6) v9
def er:=L (a (k 512) v6) v4
def fR:=L hx hm
def cN:=L (m 7 (k 512)) hm
def bZ:=L (s (m 4 v12) (m 2 (a v4 v0))) v17
def f2:=L v17 (k 512)
def es:=L (m (-5) (k 512)) v15
def et:=L (m (-4) (k 512)) v16
def d4:=L (s v17 (k 512)) v14
def eu:=L (m 4 v12) v14
def ev:=L ht v15
def f3:=L v17 (s (m 4 v12) (k 512))
def fT:=L v17 ht
def fU:=L v17 hA
def fV:=L (a v4 z1) v7
def bk:=E v7 (s (a hE v17) v4)
def fW:=L (m (-9) (k 512)) v15
def ca:=L hz v16
def fY:=E hm hA
def dE:=L hr v16
def fZ:=E hm hG
def bC:=E v12 (k 512)
def f4:=E v17 z1
def dF:=L (a (s (m 5 (a (a hq v17) v6)) (m 18 v11)) (m 10 v5)) v9
def g0:=L (a (k 360) z1) v4
def g1:=L hD (m 2 (k 180))
def g2:=L (m 2 (a (k 180) z1)) hD
def g4:=L z1 v5
def f5:=L (k 3) v17
def cO:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bD:=G (m 2 (s (m 3 v4) hE)) (a (m 3 (s v17 v0)) v6)
def cg:=E hm (m 6 (k 512))
def dG:=L (s hy (m 20 hL)) (m 2 v9)
def dH:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def g5:=L hD (m 2 (k 170))
def g6:=L v9 (k 1679)
def f6:=L (m 2 (a (k 170) z1)) hD
def g8:=L (a (k 1679) z1) v9
def f7:=L (s hy (m 20 (s (a (m 3 v6) v2) (m 2 v0)))) (m 2 v9)
def g9:=L (k 2) (s (a (m 3 v6) v2) (m 2 v0))
def dI:=L (s (s (a (m 5 (a (a hq v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dJ:=L hL z0
def d5:=L (m (-8) (k 512)) v15
def ga:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gb:=L (m 8 (k 512)) hm
def gc:=E v8 v12
def gd:=E v12 ht
def gg:=L hE (m 3 v8)
def gh:=E v12 hA
def gi:=L hG v8
def gj:=L hG v12
def d6:=L (m 4 (s (s (a v17 hE) v7) v4)) v18
def gk:=L v18 (k 512)
def dK:=L (s v18 (k 512)) v14
def gl:=L v18 ht
def gm:=L ht v14
def gn:=L v18 hA
def f8:=L (a hr (m 2 v17)) v16
def gp:=L (a hz (m 3 v18)) v15
def gq:=L (s (m 4 v12) (m 2 (a v4 v0))) v18
def dL:=L ht v12
def gr:=L (a hr (m 2 v18)) v16
def f9:=L (a hz (m 3 v19)) v15
def gs:=L (m 4 (s (s (a v17 hE) v7) v4)) v19
def fa:=L z0 v18
def fb:=L (m 4 (s (s (a v18 hE) v7) v4)) v19
def gu:=L (a hz (m 3 v17)) v15
def fc:=L (s v19 (k 512)) v14
def gw:=L (a hr (m 2 v19)) v16
def fd:=L (a v2 (m 3 v5)) v18
def r:Int:=194881024
def w:Int:=273619200
def y:Int:=48760854
def z:Int:=1945449
def A:Int:=27031515
def B:Int:=47847768
def D:Int:=36482560
def J:Int:=15949256
def M:Int:=16253618
def N:Int:=648483
def U:Int:=9010505
def W:Int:=182412800
def b3:Int:=999278130
def b6:Int:=333092710
def b7:Int:=91206400
def bd:Int:=21889536
def be:Int:=7296512
def bg:Int:=3648256
def bi:Int:=547238400
def bj:=-67308111
def bo:Int:=109447680
def bp:Int:=814162432
def bv:Int:=166546355
def bz:Int:=206427136
def bA:Int:=596189184
def bB:Int:=619281408
def bE:Int:=583259904
def bH:=-201924333
def bI:Int:=309640704
def bK:Int:=24014336
def bL:Int:=456032000
def bR:Int:=103213568
def bS:Int:=1203924480
def bT:Int:=1368096000
def bU:Int:=1788567552
def bV:Int:=1824128
def bW:Int:=407081216
def bX:Int:=54723840
def cb:Int:=1009043456
def cc:Int:=1410351616
def cd:Int:=19855436
def ce:Int:=873456640
def ch:Int:=1665463550
def ci:Int:=267846144
def cj:Int:=3242415
def ck:Int:=400386048
def cl:Int:=45052525
def cm:Int:=499639065
def cn:Int:=79746280
def co:Int:=81268090
def cp:Int:=97440512
def cx:Int:=1022433792
def cy:Int:=10944768
def cz:Int:=133462016
def cA:Int:=194419968
def cB:Int:=200654080
def cC:Int:=389762048
def cD:Int:=401308160
def cE:Int:=413776384
def cF:Int:=60496896
def cG:Int:=72965120
def cH:Int:=802616320
def cP:Int:=1130959360
def cQ:Int:=1192378368
def cR:Int:=143966837
def cS:Int:=181490688
def cT:Int:=184953306
def cU:Int:=421072896
def cV:Int:=514404096
def cW:Int:=678575616
def cX:Int:=795593089
def d8:Int:=1032135680
def d9:Int:=135157575
def da:Int:=188646912
def db:Int:=2166783488
def dc:Int:=239238840
def dd:Int:=304328704
def de:Int:=3852838912
def df:Int:=388839936
def dg:Int:=4803229696
def dh:Int:=4996390650
def di:Int:=5773056
def dj:Int:=803538432
def dk:Int:=9727245
def dN:Int:=1128685799
def dO:Int:=115220736
def dP:Int:=1263218688
def dQ:Int:=1628324864
def dR:Int:=1727602044
def dS:Int:=226191872
def dT:Int:=2298401280
def dU:Int:=2386779267
def dV:Int:=2407848960
def dW:Int:=243804270
def dX:Int:=282439168
def dY:Int:=343858176
def dZ:Int:=364825600
def e0:Int:=424400384
def e1:Int:=437790720
def e2:Int:=448735488
def e3:Int:=610621824
def e4:Int:=622047744
def e5:Int:=644710631
def e6:Int:=822381056
def e7:Int:=863113216
def e8:Int:=876503552
def e9:Int:=890174464
def ea:Int:=912064000
def eb:Int:=935156224
def eB:=-123302204
def eC:=-875005443
@[reducible] def c0:List FQ.C:=[p [eD,ec] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eD,fL,gx] [1,2,1],p [gF,b2,ec] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [gW,h5] [1,1],p [hf,fl] [-1,1],p [fs,fl] [1,1],p [cI,dl] [1,-1],p [cI,eH] [1,1],p [ee,cI] [-1,1],p [ee,dl] [1,-1],p [ee,eH] [1,1],p [cI,eN] [1,1],p [eh,eN] [1,1],p [cI,ei] [1,1],p [eh,ei] [1,1],p [dl,ei] [1,1],p [cI,ej] [1,1],p [eh,ej] [1,1],p [dl,ej] [1,1],p [fI,eX] [1,-1],p [eX,fO] [1,1]]
@[reducible] def c3:List FQ.C:=[p [fQ,fS,fX,g3,g7] [-4,4,4,4,1],p [gf,go,gv,gy,gz,gA] [4,8,-4,4,8,1]]
@[reducible] def c4:List FQ.C:=[p [ew,gB,b5,gC,gD] [4,4,4,4,1],p [ew,d7,gE,gG,gH] [4,4,4,4,1],p [ew,d7,gI,gJ,gK] [4,4,4,4,1],p [gL,ey,fe,gM,gN,dM,gO] [10,-6,-6,10,2,12,1],p [e,gP,gQ,gR,gS,gT] [1,1,1,2,-3,1]]
@[reducible] def c5:List FQ.C:=[p [ec,gU,gV,gX,fe,b5,gY,gZ] [22,17,62,1,-62,2,2,-4]]
@[reducible] def c6:List FQ.C:=[p [h0,h1,d,h2,h3,bx,h4,e,h6] [2,4,1,1,43,2,1,51,-1],p [h7,h8,b8,h9,d,ha,d7,hb,dM] [5,-1,2,6,14,2,1,1,2],p [e,b2,hc,hd,d,he,hg,hh,ez] [14,1,6,1,2,5,2,-1,2]]
@[reducible] def c7:List FQ.C:=[p [ff,b2,fg,cw,d,fh,bx,ez,fi,fj] [6,14,2,10,6,-6,2,12,10,1],p [e,ey,fk,dM,d7,fm,fo,fp,eA,fq] [14,-6,6,12,6,2,16,6,2,1],p [fr,hi,b5,hj,hk,c,eE,ft,eF,fu] [-4,24,56,20,8,8,4,24,8,-1],p [fr,fv,b5,fw,d,fx,eE,fy,eF,fz] [-6,10,2,10,14,2,6,6,12,1],p [ff,fg,cw,d,fh,bx,ez,fi,b2,fj] [6,2,10,6,-6,2,12,10,14,1],p [e,ey,fk,dM,d7,fo,fp,eA,fm,fq] [14,-6,6,12,6,16,6,2,2,1]]
@[reducible] def c8:List FQ.C:=[p [f,ed,t,b1,c,e,q,bM,b5,l,g,br,eG,b] [1,eB,r,bz,b6,dS,be,b7,bK,U,M,N,J,W],p [f,ed,t,b1,c,e,q,o,b5,l,g,br,eG,bN] [1,eB,r,bz,b6,dS,be,W,df,U,M,N,J,b7],p [f,ed,t,b1,c,e,q,o,b5,g,br,bw,b,bb] [1,eB,r,bz,b6,dS,be,b7,bz,M,N,J,b7,U],p [f,bb,b1,c,t,bf,cw,o,cY,h,b0,bw,bx,b,V] [3,A,cS,b3,cx,e9,dY,e2,be,y,z,B,e9,98502912,-165441773],p [f,cY,b1,c,t,bf,cw,o,l,h,fA,bY,bx,b,eI] [3,be,cS,b3,cx,e9,dY,e2,A,y,z,B,e9,98502912,165441773],p [f,bt,cJ,c,e,cZ,q,bh,o,l,h,bJ,fB,cq,b,eJ] [3,bS,bB,b3,dP,cC,bd,e0,w,A,y,z,B,r,w,202668120],p [f,bb,bt,cJ,c,e,cZ,q,bh,o,h,bJ,bw,cq,b,eJ] [3,A,bS,bB,b3,dP,cC,bd,e0,w,y,z,B,r,w,202668120],p [f,bO,bb,b9,c,e,eK,q,i,bl,cJ,h,bJ,cf,b,eL] [1,cD,U,bR,b6,19764736,r,be,cA,cH,bz,M,N,J,W,51606784],p [f,i,bb,bl,c,b2,b4,e,q,b9,ef,h,bJ,cf,bO,b,eM] [3,bE,A,dQ,b3,r,r,cW,bd,bI,bp,y,z,B,cC,bi,48720256],p [f,bl,bO,bb,cq,c,e,bN,q,o,cJ,h,bJ,cf,eK,eL] [1,cH,cD,U,bK,b6,19764736,b7,be,W,bz,M,N,J,170866688,51606784],p [f,bN,cr,bb,bl,c,b2,b4,e,q,o,ef,h,bJ,cf,bO,eM] [3,w,72043008,A,dQ,b3,r,r,cW,bd,bi,bp,y,z,B,cC,48720256],p [f,eA,b9,bt,bb,e,c,b2,b4,q,dm,i,h,bJ,cf,b,eg] [1,bW,bR,cD,U,220418816,b6,cB,cB,be,-401308160,cA,M,N,J,W,51606784],p [f,bt,b9,bb,e,c,dm,q,i,fC,h,bJ,cf,b,cZ] [1,r,bR,U,cU,b6,217973248,be,cA,bz,M,N,J,W,r],p [f,bt,cJ,c,e,cZ,q,bh,o,l,h,bJ,cf,cq,b,fD] [3,bS,bB,b3,dP,cC,bd,e0,w,A,y,z,B,r,w,154820352],p [f,bt,cJ,c,e,cZ,q,bh,o,l,h,bJ,bP,cq,eg,b] [3,bS,bB,b3,dP,cC,bd,e0,w,A,y,z,B,r,202668120,w]]
@[reducible] def c9:List FQ.C:=[p [f,eO,dn,bx,eP,b8,c,t,bf,o,b1,l,h,b0,I,eQ,V] [9,45603200,1571957376,1067114880,248081408,660775296,2997834390,2662785920,1563277696,1641715200,700906112,81094545,146282562,5836347,143543304,20065408,-773592775],p [f,cY,bn,bt,b1,i,c,eR,bh,d,l,h,b0,I,e,b,V] [3,be,cx,1701009408,cS,e2,b3,cx,dY,cW,A,y,z,B,810834944,bi,-421050221],p [f,eS,b1,d,t,c,dn,i,b5,l,h,b0,I,bF,b,V] [1,bg,cz,bX,dd,b6,bo,b7,cF,U,M,N,J,D,W,bj],p [f,dp,t,bf,c,b1,b8,d,i,b9,l,h,b0,I,bn,b,V] [1,bg,cE,D,b6,di,bX,cB,da,cp,U,M,N,J,D,W,bj],p [f,b8,t,bf,c,bn,b5,dq,b1,i,l,h,b0,I,d,b,V] [1,18241280,ci,D,b6,D,bK,bg,dO,b7,U,M,N,J,b7,W,bj],p [f,fE,b9,b1,dr,c,t,d,i,l,h,b0,I,bf,b,V] [1,bg,24475392,78738176,bX,b6,dd,164171520,115681792,U,M,N,J,D,W,bj],p [f,ds,bf,t,b5,c,d,bx,b1,i,l,h,b0,I,bn,b,V] [3,bV,bo,dj,cS,b3,dZ,bo,ck,w,A,y,z,B,cG,bi,bH],p [f,dt,bf,t,bn,c,d,bx,b5,i,l,h,b0,I,b1,b,V] [3,912064,bo,e8,D,b3,e1,255377920,cS,w,A,y,z,B,ck,bi,bH],p [f,b8,d,t,c,b1,du,i,bx,l,h,b0,I,bF,b,V] [1,30248448,298094592,cE,b6,bR,bg,b7,158398464,U,M,N,J,D,W,bj],p [f,dp,t,d,b8,c,bn,b1,i,b9,l,h,b0,I,bf,b,V] [1,bg,cE,cB,bX,b6,D,di,da,cp,U,M,N,J,D,W,bj],p [f,eT,d,b8,c,b1,t,i,b5,l,h,b0,I,bF,b,V] [1,bg,bo,cG,b6,cz,ci,b7,cF,U,M,N,J,D,W,bj],p [f,bn,dq,t,c,b1,bf,d,i,b5,l,h,b0,I,b8,b,V] [1,D,bg,ci,b6,dO,D,b7,b7,bK,U,M,N,J,18241280,W,bj],p [f,cs,dv,t,c,b1,b8,d,i,b5,l,h,b0,I,b,V] [1,bV,bV,ci,b6,cz,D,100327040,b7,cF,U,M,N,J,W,bj],p [f,dw,b8,d,t,c,b1,cs,i,b5,l,h,b0,I,bF,b,V] [13,be,729651200,1477543680,3336069632,4330205230,1880936448,bg,1185683200,1078320128,117136565,211297034,8430279,207340328,cD,2371366400,eC],p [f,ds,t,d,bf,c,b1,bn,i,b5,l,h,b0,I,b8,b,V] [3,bV,dj,310101760,bo,b3,345662208,cG,w,72043008,A,y,z,B,bX,bi,bH],p [f,dx,b8,cs,d,c,b1,t,i,b5,l,h,b0,I,bF,b,V] [7,bV,e1,bg,747892480,2331648970,934234112,1874923008,638444800,423478272,63073535,113775326,4539381,111644792,W,1276889600,-471156777],p [f,dt,t,bn,d,c,b1,bf,i,b9,l,h,b0,I,b8,b,V] [3,912064,e8,D,310101760,b3,272697088,bo,310562816,36943616,A,y,z,B,127688960,bi,bH],p [f,eU,d,b1,c,dy,du,i,b9,l,h,b0,I,t,b,V] [3,cG,620203520,35560448,b3,W,cy,438251776,164632576,A,y,z,B,1241329152,bi,bH],p [f,cK,d,fF,dy,t,c,bl,e,i,b9,l,h,b0,I,b,V] [1,bz,D,bg,bo,121915904,b6,558784512,145930240,cA,bR,U,M,N,J,W,bj],p [f,cs,dv,t,d,c,b5,b1,i,b8,l,h,b0,I,b,V] [1,bV,bV,ci,100327040,b6,cF,cz,b7,D,U,M,N,J,W,bj],p [f,dw,dy,t,b8,cK,c,bl,cs,i,b9,l,h,b0,I,b,V] [13,be,cD,3336069632,1404578560,403392768,4330205230,3761872896,bg,2527459584,1341776384,117136565,211297034,8430279,207340328,2371366400,eC],p [f,dx,dy,cK,t,b8,c,bl,dr,i,b9,l,h,b0,I,b,V] [3,912064,bo,35560448,dj,328343040,b3,800772096,D,bE,bI,A,y,z,B,bi,bH],p [f,cs,ek,bt,t,c,e,bf,i,b9,l,h,b0,I,el,b,V] [1,bg,425322496,261150976,121915904,b6,704714752,297633536,cA,bR,U,M,N,J,bo,W,bj],p [f,eV,b9,bt,b1,t,c,dr,d,i,l,h,b0,I,b,V] [1,bg,24475392,D,78738176,dd,b6,bX,D,115681792,U,M,N,J,W,bj],p [f,i,d,b1,c,dn,du,t,b8,l,h,b0,I,bF,b,V] [1,b7,218895360,bR,b6,79199232,bg,334577152,30248448,U,M,N,J,D,W,bj],p [f,bn,dp,b8,b1,c,d,bf,i,b9,l,h,b0,I,t,b,V] [1,D,bg,bX,di,b6,cB,D,da,cp,U,M,N,J,cE,W,bj],p [f,eT,t,d,c,b8,b1,i,b5,l,h,b0,I,bF,b,V] [1,bg,ci,bo,b6,cG,cz,b7,cF,U,M,N,J,D,W,bj],p [f,dq,t,b8,d,c,bn,b1,i,b5,l,h,b0,I,bf,b,V] [1,bg,ci,18241280,b7,b6,D,dO,b7,bK,U,M,N,J,D,W,bj],p [f,d0,dv,d,bf,c,t,b8,bl,i,b9,l,h,b0,I,b,V] [11,cy,29186048,337804544,291860480,3664019810,3238168064,1468082176,2060582912,2138619648,1135349248,99115555,178789798,7133313,175441816,2006540800,-740389221],p [f,dw,b8,d,t,c,b1,d0,i,b5,l,h,b0,I,bF,b,V] [25,14593024,1459302400,2936846080,6404293120,8327317750,3628410880,bg,2280160000,2096143360,225262625,406340450,16212075,398731400,875581440,4560320000,-1682702775],p [f,ds,bf,cK,b8,c,t,bn,bl,i,b9,l,h,b0,I,b,V] [3,bV,bo,35560448,dZ,b3,dj,cG,691324416,bE,bI,A,y,z,B,bi,bH],p [f,dx,b8,d0,d,c,b1,t,i,b5,l,h,b0,I,bF,b,V] [13,bg,875581440,bg,1477543680,4330205230,1735006208,3481999872,1185683200,786459648,117136565,211297034,8430279,207340328,e1,2371366400,eC]]
@[reducible] def c10:List FQ.C:=[p [f,dt,bf,bn,d,c,t,b8,bl,i,b9,l,h,b0,I,b,V] [3,912064,bo,D,37404672,b3,e8,ck,545394176,bE,bI,A,y,z,B,bi,bH],p [f,d0,fG,bt,e,c,ek,bf,bh,i,l,h,b0,I,el,b,V] [75,255608448,12007168,28760033920,64442434560,24981953250,50546787840,15954154880,15482035200,6840480000,675787875,1219021350,48636225,1196194200,20268568320,13680960000,-4988072485],p [f,du,d,t,b9,c,b8,b1,i,l,h,b0,I,bF,b,V] [1,bg,218895360,cE,79199232,b6,bo,bK,170405632,U,M,N,J,D,W,bj],p [f,bn,dp,d,c,b8,bf,b1,i,b9,l,h,b0,I,t,b,V] [1,D,bg,cB,b6,bX,D,di,da,cp,U,M,N,J,cE,W,bj],p [f,dq,d,b8,bn,c,b1,t,i,b5,l,h,b0,I,bf,b,V] [1,bg,b7,18241280,D,b6,dO,ci,b7,bK,U,M,N,J,D,W,bj],p [f,d1,dv,bl,bf,c,t,b8,i,b9,l,h,b0,I,d,b,V] [5,5472384,12768896,787381760,W,ch,1521643520,667310080,972099840,516067840,cl,co,cj,cn,180909440,ea,-336540555],p [f,dw,t,d,b8,c,b1,d1,i,b5,l,h,b0,I,bF,b,V] [19,cy,4870181376,2207194880,1167441920,6328761490,2754673664,bg,1732921600,1587231744,171199595,308818742,12321177,303035864,693168640,3465843200,-1278854109],p [f,ds,b8,bl,bf,c,t,bn,i,b9,l,h,b0,I,cK,b,V] [3,bV,dZ,691324416,bo,b3,dj,cG,bE,bI,A,y,z,B,35560448,bi,bH],p [f,dx,d,d1,b8,c,b1,t,i,b5,l,h,b0,I,bF,b,V] [5,1368096,556359040,bV,dZ,ch,667310080,1339230720,bL,302484480,cl,co,cj,cn,W,ea,-336540555],p [f,dt,bl,bn,bf,c,t,b8,i,b9,l,h,b0,I,d,b,V] [3,912064,545394176,D,bo,b3,e8,ck,bE,bI,A,y,z,B,37404672,bi,bH],p [f,d1,t,b9,ek,bf,c,e,i,bt,l,h,b0,I,el,b,V] [1,bg,48950784,bR,644217856,370598656,b6,923610112,cA,334116096,U,M,N,J,255377920,W,bj],p [f,eO,dn,bx,eP,b8,c,t,bf,o,b1,l,h,ct,bY,eQ,bQ] [9,45603200,1571957376,1067114880,248081408,660775296,2997834390,2662785920,1563277696,1641715200,700906112,81094545,146282562,5836347,143543304,20065408,-773592775],p [f,cY,bn,bt,b1,i,c,eR,bh,d,l,h,ct,bY,e,b,bQ] [3,be,cx,1701009408,cS,e2,b3,cx,dY,cW,A,y,z,B,810834944,bi,-421050221],p [f,eS,t,d,bf,c,b1,b8,i,b9,l,h,ct,bY,bn,b,bQ] [1,bg,cE,D,D,b6,di,bX,da,cp,U,M,N,J,D,W,bj],p [f,cs,b1,bt,t,c,e,i,b5,d,l,h,ct,bY,bn,b,bQ] [1,bg,bz,145930240,121915904,b6,W,b7,bz,b7,U,M,N,J,bo,W,bj],p [f,eV,b9,bt,b1,t,c,dr,d,i,l,h,ct,bY,b,bQ] [1,bg,24475392,D,78738176,dd,b6,bX,D,115681792,U,M,N,J,W,bj],p [f,d0,cY,bt,b1,bf,c,bn,b5,i,l,h,ct,bY,e,b,bQ] [75,255608448,12007168,19170633600,9649436160,21726718080,24981953250,20448675840,3672751104,7128652032,675787875,1219021350,48636225,1196194200,39432477184,13680960000,-4988072485],p [f,d1,t,bt,b1,bf,c,bn,b5,i,l,h,ct,bY,e,b,bQ] [1,bg,48950784,cB,cz,237136640,b6,255377920,cF,b7,U,M,N,J,cD,W,bj],p [f,bO,fH,ef,bb,e,c,fJ,o,eU,bl,h,bJ,cf,cw,b,eg] [1,dd,be,cF,U,138633728,b6,632671744,120392448,D,766133760,M,N,J,bK,62020352,D],p [j,e,dz,x,bO,c,cq,q,o,g,bc,dA,eW,bh,b,bb] [1,810834944,bz,791070208,cC,b6,r,be,b7,U,M,N,J,11546112,b7,246307917],p [j,b4,fK,x,e,c,b2,dz,q,bh,o,g,bc,dA,bs,d,b,bb] [3,r,872488,cb,ce,b3,r,bp,bd,bB,w,A,y,z,B,r,w,dN],p [j,b4,V,e,c,b2,x,dz,q,bh,o,g,bc,dB,bs,d,b,bb] [3,r,4963859,ce,b3,r,cb,bp,bd,bB,w,A,y,z,B,r,w,dN],p [j,q,b4,dz,x,e,c,b2,bb,bh,o,g,br,dC,bs,d,b,fM] [3,bd,r,bp,cb,ce,b3,r,dN,bB,w,A,y,z,B,r,w,872488],p [j,b4,bu,e,c,b2,d,x,q,em,bM,g,en,eY,eo,ba,b,cL] [3,r,cd,1261835520,cm,r,37404672,1166519808,bd,bE,w,A,B,y,230902528,cm,bi,z],p [j,bu,fN,d,bN,e,c,x,q,o,em,g,en,eY,eo,ba,cL] [3,cd,cp,157476352,w,1689002240,cm,1046448128,bd,bi,36021504,A,B,y,680700416,cm,z],p [j,e,q,b4,ba,c,b2,bl,eZ,f0,cr,bM,g,bc,bw,bq,b,bG] [3,cW,bd,r,cm,cm,r,dQ,bS,2018086912,1166519808,w,A,y,z,B,bi,4963859],p [j,dD,ba,cr,q,c,b2,cM,b4,x,bM,g,bc,bw,bq,bx,b,bG] [1,1348331264,bv,df,be,bv,cV,720831232,cV,1122139392,b7,U,M,N,J,2377139456,W,-110706319],p [j,ba,cM,q,e,c,bl,d,cr,bM,g,bc,bw,bq,d2,b,bG] [1,bv,bz,be,cU,bv,cH,607735296,df,b7,U,M,N,J,r,W,17894705],p [j,dD,ba,bx,fP,c,b4,b2,cM,bh,q,bM,g,bc,bw,bq,b,bG] [1,dS,bv,147654144,748092928,bv,140357632,140357632,346784768,df,be,b7,U,M,N,J,W,-17194703],p [j,e,q,b4,o,c,b2,bl,eZ,bN,cr,f0,g,bc,bw,bq,ba,bG] [3,cW,bd,r,bi,cm,r,dQ,bS,w,72043008,2018086912,A,y,z,B,cm,4963859],p [j,dD,o,cr,q,c,b2,cM,b4,bN,x,g,bc,bw,bq,bx,ba,bG] [1,1348331264,W,bK,be,bv,cV,720831232,cV,b7,1122139392,U,M,N,J,2377139456,bv,-110706319],p [j,ba,cM,cr,q,e,c,bl,o,bN,d,g,bc,bw,bq,d2,bG] [1,bv,bz,bK,be,cU,bv,cH,W,b7,607735296,U,M,N,J,r,17894705]]
@[reducible] def c11:List FQ.C:=[p [j,f1,d3,x,b4,cu,c,b2,d,e,q,bm,o,g,bc,dA,eW,b,bb] [15,163479936,2442487296,de,bU,cc,dh,bU,db,dg,bo,d8,bT,d9,dW,dk,dc,bT,dU],p [j,b4,f1,x,d,e,c,b2,bm,d3,q,o,b5,g,bc,dA,bs,b,bb] [5,bA,134239592,bp,cQ,cP,ch,bA,bp,bp,D,bL,cc,cl,co,cj,cn,bL,cX],p [j,b4,V,x,d,e,c,b2,bm,d3,q,o,b5,g,bc,dB,bs,b,bb] [5,bA,cR,bp,cQ,cP,ch,bA,bp,bp,D,bL,cc,cl,co,cj,cn,bL,cX],p [j,q,b4,d3,bm,x,e,c,b2,d,bb,bM,b5,g,br,dC,bs,b,bQ] [5,D,bA,bp,bp,bp,cP,ch,bA,cQ,cX,bL,498287616,cl,co,cj,cn,ea,134239592],p [j,bN,b4,d3,o,x,e,c,b2,d,bb,b5,q,g,br,dC,bs,bm,bQ] [5,bL,bA,bp,ea,bp,cP,ch,bA,cQ,cX,2322415616,D,cl,co,cj,cn,bp,134239592],p [j,ep,cv,x,er,c,bm,ba,e,bh,o,g,bc,dC,bs,bO,b,eI] [1,dX,be,610782208,177241088,bv,be,bv,805663232,184537600,b7,U,M,N,J,24936448,b7,47364024],p [j,ep,cv,x,bm,er,c,o,ba,bh,e,g,bc,bP,bs,bO,b,fR] [1,dX,be,610782208,be,177241088,bv,b7,bv,184537600,805663232,U,M,N,J,24936448,b7,45418575],p [j,ep,cv,x,bm,er,c,bh,ba,e,o,g,bc,dB,bs,bO,b,cN] [1,dX,be,610782208,be,177241088,bv,184537600,bv,805663232,b7,U,M,N,J,24936448,b7,45418575],p [j,b4,bu,e,bZ,c,b2,x,q,bh,o,g,f2,es,et,d4,d,b,bb] [3,r,cd,ce,bW,b3,r,cb,bd,bB,w,A,358320362,z,B,y,r,w,dN],p [j,b4,eu,e,bu,c,b2,q,bh,o,g,x,es,et,f2,d,bZ,b,bb] [3,r,y,ce,cd,b3,r,bd,bB,w,A,cb,z,B,bW,r,bW,w,1323729215],p [j,b4,bu,e,bZ,c,b2,x,q,bh,o,g,ev,d4,ba,bq,d,b,f3] [3,r,cd,ce,bW,694682481,r,cb,bd,bB,w,A,z,y,304595649,B,r,w,358320362],p [j,b4,e,bu,c,b2,x,q,bh,o,g,ev,fT,bb,bq,eu,d,bZ,b] [3,r,ce,cd,b3,r,cb,bd,bB,w,A,z,bW,1323729215,B,y,r,bW,w],p [j,b4,bu,e,f3,c,b2,x,q,bh,o,g,ba,bZ,bq,d,d4,b,cL] [3,r,cd,ce,358320362,694682481,r,cb,bd,bB,w,A,304595649,bW,B,r,y,w,z],p [j,b4,e,fU,c,b2,x,q,bh,o,g,bb,bu,bq,eu,d,bZ,b,cL] [3,r,ce,bW,b3,r,cb,bd,bB,w,A,1323729215,cd,B,y,r,bW,w,z],p [j,fV,bx,o,bm,x,b4,c,b2,cu,bb,bk,q,g,br,fW,bs,b,bQ] [3,1161668864,2292026880,w,bz,bS,e6,b3,e6,cV,942023399,-720831232,bd,A,y,z,B,w,318713875],p [j,x,bk,bm,b4,d,e,c,b2,q,bb,o,b5,g,bc,bY,ca,b,fY] [5,bp,-814162432,bp,bA,cQ,cP,ch,bA,D,cX,bL,cc,cl,co,cj,cn,bL,cR],p [j,b2,bk,b4,d,e,c,x,q,bb,bm,o,b5,g,br,I,dE,b,fZ] [5,bA,-814162432,bA,cQ,cP,ch,bp,D,cX,bp,bL,cc,cl,co,cj,cn,bL,cR],p [j,bk,cv,bh,cM,e,bC,dm,x,ba,bM,g,bc,bw,bq,f4,b,bG] [1,dX,be,df,742119424,1345605120,398331981,-736947712,1150724096,b6,b7,U,M,N,J,275142656,W,-45418575],p [j,dF,g0,d2,bk,e,ba,c,g1,bl,bh,bG,g,bc,bw,bq,o,bM] [1,be,571252736,bA,D,cU,239511475,93581235,e1,588892672,213723648,45256625,U,M,N,J,W,40130816],p [j,dF,e,bk,g2,x,c,g4,ba,bh,o,g,bc,bw,bq,d2,bM,bG] [1,be,992325632,D,cz,571252736,93581235,17639936,239511475,231363584,W,U,M,N,J,bA,40130816,45256625],p [j,bk,x,bN,b2,bx,dD,c,b4,f5,cw,q,g,bc,bw,bq,o,bb,bG] [3,-720831232,bS,w,e6,2085599744,1161668864,b3,e6,720831232,72043008,bd,A,y,z,B,bi,942023399,28296659],p [j,bk,bN,d2,f5,c,bl,e,bb,cw,q,g,bc,bw,bq,o,d,bG] [1,-103213568,b7,298094592,bR,b6,cH,cU,39880781,bK,be,U,M,N,J,W,cD,43698097],p [j,dF,bm,d,cO,bD,bC,x,ba,bk,o,e,g,br,bP,ca,cv,cg] [27,136809600,1401812224,959370752,1281419776,4522955520,3234023455,15143149312,8993503170,12911298560,4925145600,9795748224,243283635,438847686,17509041,430629912,60196224,-2320778325],p [j,dG,bm,bf,dH,bD,c,bb,bO,i,b5,g,br,bP,ca,g5,b,cg] [3,cy,2171634432,236214528,cx,346584320,b3,886698215,2392374016,w,5895621888,A,y,z,B,2920449024,bi,bH],p [j,dG,x,bl,g6,bk,bC,dH,ba,i,b9,g,br,bP,ca,f6,b,cg] [31,cV,8551712256,16329393664,cH,15880758272,26598579539,10736717312,10325874010,6027019008,3199620608,279325655,503862158,20102973,494426936,6847876608,5654796800,-6099633041],p [j,bk,d,bl,f6,bC,ba,g8,e,i,b9,g,br,bP,ca,dH,b,cg] [1,cp,607735296,cH,303867648,28334669,b6,be,cU,cA,bR,U,M,N,J,cp,W,-30825551],p [j,dG,e,cO,dm,bk,bC,x,ba,bh,i,g,br,bP,ca,f4,b,cg] [3,cy,1265343488,742119424,-2383834624,280314368,60989671,bS,b3,bB,w,A,y,z,B,170866688,bi,bH],p [j,f7,ba,cu,bD,bC,e,g9,bl,i,b9,g,br,bP,ca,bk,b,cg] [9,32834304,2997834390,272236032,1441522176,182969013,1892703232,1246641152,9126874112,1749779712,928922112,81094545,146282562,5836347,143543304,3723987456,1641715200,-605772999],p [j,dI,e,d,bk,bD,bC,dJ,ba,i,b9,g,br,bP,ca,x,b,cg] [3,bd,e4,eb,dT,e7,e5,ck,b3,bE,bI,A,y,z,B,dV,bi,-311372013],p [j,dI,d,ba,dJ,bk,bC,e,bD,i,b9,g,br,bP,ca,x,b,cg] [3,bd,eb,b3,ck,dT,e5,e4,e7,bE,bI,A,y,z,B,dV,bi,-311372013],p [j,dF,bm,d,cO,x,bC,bD,ba,bk,o,e,g,bc,d5,bs,cv,cN] [27,136809600,1401812224,959370752,1281419776,15143149312,3234023455,4522955520,8993503170,12911298560,4925145600,9795748224,243283635,438847686,17509041,430629912,60196224,2320778325],p [j,dG,bk,e,dH,d,bC,ba,x,i,b9,g,bc,d5,bs,cO,b,cN] [3,cy,280314368,355123712,170866688,910219776,60989671,b3,122838016,bE,bI,A,y,z,B,571252736,bi,201924333]]
@[reducible] def c12:List FQ.C:=[p [j,f7,e,ba,ga,cO,bC,x,bD,i,b9,g,bc,d5,bs,bk,b,cN] [3,cy,1046448128,b3,186221440,367712128,60989671,1155895808,17319168,bE,bI,A,y,z,B,-57490176,bi,201924333],p [j,dI,e,d,bk,bD,bC,dJ,ba,i,b9,g,bc,d5,bs,x,b,cN] [3,bd,e4,eb,dT,e7,e5,ck,b3,bE,bI,A,y,z,B,dV,bi,311372013],p [j,dI,e,ba,dJ,d,bC,bk,bD,i,b9,g,bc,d5,bs,x,b,cN] [3,bd,e4,b3,ck,eb,e5,dT,e7,bE,bI,A,y,z,B,dV,bi,311372013],p [j,gb,cv,bD,o,e,bm,c,x,ba,cO,bk,g,bc,dB,bs,bh,b] [27,1226301525,197005824,2572341248,2462572800,9615038976,1822564352,2603186145,13604667392,6390317025,1534392320,6091465216,243283635,438847686,17509041,430629912,105839616,2462572800],p [j,bm,bk,d,gc,e,bD,b2,x,b4,q,o,b5,g,bc,I,dE,b,gd] [3,402117357,29783154,81972938,-999278130,1542376638,cR,cT,1265918379,cT,bd,w,587070663,A,y,z,B,w,-1015940105],p [j,bm,gg,d,e,bD,bk,b2,x,b4,q,o,b5,g,bc,I,dE,b,gh] [3,402117357,b6,81972938,1542376638,cR,29783154,cT,1265918379,cT,bd,w,587070663,A,y,z,B,w,-682847395],p [j,bm,bk,d,e,gi,bD,b2,x,b4,q,o,b5,g,bc,I,dE,b,gj] [3,402117357,29783154,81972938,1542376638,b3,cR,cT,1265918379,cT,bd,w,587070663,A,y,z,B,w,16661975]]
@[reducible] def c13:List FQ.C:=[p [j,bu,d,b4,cu,d6,c,b2,x,e,q,bm,o,g,gk,es,et,dK,b,bb] [15,dR,db,bU,cc,e3,dh,bU,de,dg,bo,d8,bT,d9,366817554,dk,dc,dW,bT,dU],p [j,bu,d,b4,cu,c,b2,x,e,q,bm,o,g,ev,gl,bb,bq,d6,b,gm] [15,dR,db,bU,cc,dh,bU,de,dg,bo,d8,bT,d9,dk,e3,dU,dc,e3,bT,dW],p [j,bu,d,b4,cu,gn,c,b2,x,e,q,bm,o,g,bb,d6,bq,dK,b,cL] [15,dR,db,bU,cc,366817554,dh,bU,de,dg,bo,d8,bT,d9,dU,e3,dc,dW,bT,dk],p [j,bu,cK,b4,cq,d6,c,b2,x,e,q,bm,o,g,b8,ba,en,dK,b,cL] [3,161268100,14833960,248511776,34151160,y,889725897,248511776,1218758440,1702290640,bd,195043416,w,A,462872392,109552233,B,y,w,z],p [j,b4,bu,e,bZ,x,b2,ba,q,bh,o,g,f8,eo,gp,d4,gq,em,b,dL] [3,r,cd,1276405887,144456390,bS,r,b3,bd,8263938,w,A,B,208068223,z,y,5836347,305508735,w,1100810013]]
@[reducible] def c14:List FQ.C:=[p [j,bu,d,b4,cu,d6,e,b2,x,ba,q,bm,o,g,gr,f9,br,dK,gs,b,dL] [15,dR,db,bU,cc,581440089,dg,bU,de,dh,bo,d8,bT,d9,dc,dk,140841861,102962409,29181735,bT,7383169917],p [j,ba,bu,bZ,fa,fb,b4,b2,d,x,e,o,g,gu,q,fc,d4,gw,fd,b,dL] [21,6994946910,2193295884,281683722,1636471796,770365437,2391321084,2391321084,2582802928,5844668432,6949868552,1915334400,189220605,13618143,153226752,100496685,240829293,334934376,1444989952,1915334400,10787131839],p [j,ba,bu,bZ,fa,fb,b4,b2,d,x,e,o,g,f8,q,fc,b8,f9,fd,b,dL] [3,b3,165447972,95695536,11961668,54597201,267677292,267677292,73211824,1130712656,1399508396,w,A,B,bd,y,258790020,z,bz,w,1319198817]]
end _F432_0
private theorem _k0:W.ok 1 _F432_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F432_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F432_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 5 _F432_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 6 _F432_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 7 _F432_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 8 _F432_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 9 _F432_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 16 _F432_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 17 _F432_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 17 _F432_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 18 _F432_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 18 _F432_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 19 _F432_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 20 _F432_0.c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem G512Psi73psidx1153a0n0R:JRulesB72 .d .psi 512 ⟨421072896,421072896,-802616320,123302204,278005956,-401308160,-71578820,0,333092710,802616320,7296512,-91206400,-166546355,9010505,16253618,0,648483⟩ 15949256 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have t8:=h.q.hv.1;have t9:=h.q.hv.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have w4:=h.q.hr;have w9:=h.limit;have m0:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 512≤z ∨ 4*(k-r+w)≤ -3*512 ∨ (4*(k-r+w)= -2*512 ∧ 4*512≤yJ ∧ -4*512≤yW) ∨ (4*(k-r+w)= -512 ∧ 2*512≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q3,j9,o2⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1,q9,j5⟩|⟨q6,q1,q9,j5,o9⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact W.g16 _k8 0 q2 erz ezr w0 w3 t5 q0 un m0 q3 o2 j5 bzero
    ·exact W.g16 _k8 1 q2 erz ezr w0 w3 t5 bone un m0 q3 o2 j5 q0
   ·exact W.g16 _k8 2 q2 erz ezr w0 w3 t5 bone un q3 o2 o9 bzero j5
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩|⟨q6,q1,q9⟩
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩
    ·exact W.g17 _k9 0 j0 hz.hw t8 az w4 w0 erz t9 bone ezr m0 w1 q3 q1 h.pay.floor q2
    ·exact W.g17 _k9 1 rb w9 ez ezr q0 w0 j0 uv t6 m0 w1 q3 q1 w3 bzero q2
    ·rcases h.zero67plus with q4|q4|q4|q4|⟨q4,j6⟩|q4|q4|q4
     ·exact False.elim (W.f1 _k0 0 q4 q0)
     ·exact False.elim (W.f3 _k2 0 j0 q4)
     ·exact W.g17 _k9 2 j1 ezr t6 erz w0 hz.hw q0 un m0 w1 q3 q1 q4 bzero q2
     ·exact W.g17 _k9 3 q4 erz t9 w0 ezr w4 t6 q0 ut m0 w1 q3 q1 w9 bzero q2
     ·exact W.g17 _k9 4 w4 erz t9 w0 w9 un j6 ezr q0 m0 w1 q3 q1 t6 bzero q2
     ·exact W.g17 _k9 5 q4 ut ezr j3 w0 erz t6 q0 m0 w1 q3 q1 t9 bzero q2
     ·exact W.g17 _k9 6 q4 t9 erz un w0 t6 t8 ezr q0 m0 w1 q3 q1 w9 bzero q2
     ·exact W.g17 _k9 7 q4 t9 erz w9 w0 t6 t8 un q0 m0 w1 q3 q1 ezr bzero q2
    ·rcases h.vCases with q4|⟨q4,j6,y9,o0,y4,o1⟩
     ·rcases h.zero66 with q7|q7|q7|q7
      ·exact False.elim (W.f1 _k0 0 q7 q0)
      ·exact False.elim (W.f3 _k2 0 j0 q7)
      ·rcases h.alignedZero73 q0 j0 with ⟨q5,alignedPay⟩|⟨⟨q5,j7⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 8 w4 t6 erz w0 ezr q5 q0 t8 m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 9 q8 erz t6 w4 w0 w9 ezr q0 ut m0 w1 q3 q1 t9 bzero q2
       ·rcases alignedPay with q8|⟨q8,y0⟩
        ·exact W.g17 _k9 10 j7 t6 w4 w0 ezr erz q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 11 w9 y0 erz w0 ezr t9 t6 q0 un m0 w1 q3 q1 w4 bzero q2
       ·exact W.g17 _k9 12 j1 q5 erz w0 ezr w4 t6 q0 un m0 w1 q3 q1 bzero q2
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 13 q5 w4 t6 erz w0 ezr j1 q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 14 q8 erz t6 t9 w0 ezr w9 q0 un m0 w1 q3 q1 w4 bzero q2
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 15 q5 w4 j1 t6 w0 ezr erz q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 16 q8 erz w9 t6 w0 ezr t9 q0 ut m0 w1 q3 q1 w4 bzero q2
      ·rcases h.zero67 with q5|q5|q5|⟨q5,j7⟩|q5|q5|q5
       ·exact False.elim (W.f1 _k0 0 q5 q0)
       ·exact False.elim (W.f3 _k2 0 j0 q5)
       ·exact W.g17 _k9 17 av t6 ezr w0 q7 q5 q0 ut m0 w1 q3 q1 erz bzero q2
       ·exact W.g17 _k9 18 re t6 q5 q7 erz w0 q4 w3 q0 ut m0 w1 q3 q1 bzero q2
       ·exact W.g17 _k9 19 j1 q5 erz t6 w0 un ezr q0 w4 m0 w1 q3 q1 bzero q2
       ·exact W.g17 _k9 20 q5 q7 erz w4 re w0 q4 j1 q0 ut m0 w1 q3 q1 bzero q2
       ·exact W.g17 _k9 21 q5 q7 re erz w4 w0 q4 j3 q0 ut m0 w1 q3 q1 bzero q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exact W.g17 _k9 22 j1 vr ez erz w0 w3 t9 q0 ut m0 w1 q3 q1 j6 bzero q2
    ·exact W.g17 _k9 23 j1 ut ez ezr erz w0 j3 t6 q0 m0 w1 q3 q1 bzero q2
    ·rcases h.vCases with q4|⟨q4,j6,y9,o0,y4,o1⟩
     ·rcases h.noGPay with q7|⟨q7,j8⟩|q7
      ·exact False.elim (W.f8 _k6 0 h.so hz.hw t6 q7 t9 h.b0 az t8 q2)
      ·exact False.elim (W.f1 _k0 0 q7 q0)
      ·rcases h.alignedZero73 q0 j0 with ⟨q5,alignedPay⟩|⟨⟨q5,j7⟩,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩|⟨q5,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 24 q0 t6 ezr w0 hz.hw q5 erz w4 m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 25 w9 q8 w4 ezr w0 t6 t9 q0 ut m0 w1 q3 q1 erz bzero q2
       ·rcases alignedPay with q8|⟨q8,y0⟩
        ·exact W.g17 _k9 26 j7 erz t6 w0 w4 ezr q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 27 y0 erz w4 t6 w0 w9 ezr q0 un m0 w1 q3 q1 t9 bzero q2
       ·exact W.g17 _k9 28 j1 q5 t6 t9 w0 erz w4 q4 q0 ut m0 w1 q3 q1 bzero q2
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 29 q5 w4 t6 erz w0 ezr j1 q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k9 30 q8 t9 re w4 w0 erz w9 q4 q0 ut m0 w1 q3 q1 bzero q2
       ·rcases alignedPay with q8|q8
        ·exact W.g17 _k9 31 q5 w4 j1 t6 w0 ezr erz q0 un m0 w1 q3 q1 q8 bzero q2
        ·exact W.g17 _k10 0 q8 t9 w9 t6 w0 erz w4 q4 q0 ut m0 w1 q3 q1 bzero q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      rcases h.noGPay with q7|⟨q7,j8⟩|q7
      ·exact False.elim (W.f7 _k5 0 vw vr t9 j3 q4 t6 q7 q2)
      ·exact False.elim (W.f1 _k0 0 q7 q0)
      ·exact W.g17 _k10 1 j1 q7 ez w3 w0 vr t9 uv q0 m0 w1 q3 q1 j6 bzero q2
    ·rcases h.vCases with q4|⟨q4,j6,y9,o0,y4,o1⟩
     ·rcases h.alignedZero73 q0 j0 with ⟨q7,alignedPay⟩|⟨⟨q7,j8⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
      ·rcases alignedPay with q5|q5
       ·exact W.g17 _k10 2 q7 t6 erz ut w0 w4 ezr q0 m0 w1 q3 q1 q5 bzero q2
       ·exact W.g17 _k10 3 w9 q5 t6 w0 w4 t9 ezr q0 ut m0 w1 q3 q1 erz bzero q2
      ·rcases alignedPay with q5|⟨q5,j7⟩
       ·exact W.g17 _k9 10 j8 t6 w4 w0 ezr erz q0 un m0 w1 q3 q1 q5 bzero q2
       ·exact W.g17 _k10 4 j7 t6 w4 w9 w0 ezr erz q0 un m0 w1 q3 q1 t9 bzero q2
      ·exact W.g17 _k10 5 j1 q7 q4 t9 w0 erz w4 q0 ut m0 w1 q3 q1 t6 bzero q2
      ·rcases alignedPay with q5|q5
       ·exact W.g17 _k10 6 q7 erz t6 w4 w0 ezr j1 q0 un m0 w1 q3 q1 q5 bzero q2
       ·exact W.g17 _k10 7 q5 w4 q4 t9 w0 erz w9 q0 ut m0 w1 q3 q1 re bzero q2
      ·rcases alignedPay with q5|q5
       ·exact W.g17 _k10 8 q7 t6 j1 w4 w0 ezr erz q0 un m0 w1 q3 q1 q5 bzero q2
       ·exact W.g17 _k10 9 q5 q4 w9 t9 w0 erz w4 q0 ut m0 w1 q3 q1 t6 bzero q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      exact W.g17 _k10 10 j1 erz ut vr t9 w0 w3 q0 ez m0 w1 q3 q1 j6 bzero q2
   ·exact W.g16 _k8 3 q1 ezr w0 erz t9 um bone rb w1 q3 q9 t8 bzero q2
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩
   ·rcases h.zeros60 with ⟨q0,j0⟩|⟨q0,j0⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩
    ·exact W.g17 _k10 11 j0 hz.hw t8 az w4 w0 erz t9 bone ezr m0 w1 q3 q1 h.pay.floor q2
    ·exact W.g17 _k10 12 rb w9 ez ezr q0 w0 j0 uv t6 m0 w1 q3 q1 w3 bzero q2
    ·exact W.g17 _k10 13 j1 erz t6 t9 w0 ezr w4 q0 ut m0 w1 q3 q1 w9 bzero q2
    ·exact W.g17 _k10 14 j1 ezr ez erz w0 w3 q0 un t6 m0 w1 q3 q1 w9 bzero q2
    ·exact W.g17 _k10 15 j1 ut ez ezr erz w0 j3 t6 q0 m0 w1 q3 q1 bzero q2
    ·exact W.g17 _k10 16 j1 rb ez ezr t9 w0 w9 un q0 m0 w1 q3 q1 w3 bzero q2
    ·exact W.g17 _k10 17 j1 erz ez ezr t9 w0 w9 un q0 m0 w1 q3 q1 w3 bzero q2
  ·have mixZ:=pickZero73_3 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1⟩
   ·exact W.g16 _k8 4 rb ezr w0 erz t9 um bone m0 w1 q3 q1 t8 bzero q2
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·exact W.g16 _k8 5 ez kwz w0 w3 kz t5 uv bone m0 w1 q3 q9 uk bzero q2
   ·exact W.g16 _k8 6 q1 ez kwz w0 w3 kz t5 uv bone w1 q3 q9 uk bzero q2
   ·rcases cashZ with q0|q0|⟨q0,j0,j3⟩|⟨q0,j0⟩|q0
    ·rcases h.vCases with q4|⟨q4,j6,y9,o0,y4,o1⟩
     ·rcases h.fix with q7|⟨q7,j8,y5⟩
      ·rcases splitGap53 h.q.hp (by decide) (127) with q5|q5
       ·exact False.elim (W.f6 _k4 0 kwz q5 t8 ez q6)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with q8|q8
        ·exact W.g16 _k8 7 t7 q0 ut w0 w3 h.q.hK t5 q7 q4 kwz w1 q3 q1 bzero q8
        ·exact W.g16 _k8 8 q7 q0 q4 w0 h.b0 h.so w3 t5 ut q5 w1 q3 q1 t7 bzero q8
      ·rcases h.uCases with q5|⟨q5,j7,y6,o3,o4⟩
       ·rcases splitGap53 h.q.hp (by decide) (127) with q8|q8
        ·exact False.elim (W.f6 _k4 1 kwz t8 q8 ez q6)
        ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
         ·exact False.elim (W.f2 _k1 0 q7 q5 j4)
         ·rcases splitMultiple53 hb0 (by decide) (-3) with y1|y1
          ·exact W.g16 _k8 9 q4 t7 q0 uk w0 w3 j4 t5 bone kwz w1 q3 q1 h.q.hK y1
          ·exact W.g16 _k8 10 j4 q5 q0 q4 w0 h.b0 h.so w3 t5 bone q8 w1 q3 q1 t7 y1
       ·rcases h.cash67 with q8|⟨q8,y0⟩
        ·exact False.elim (W.f1 _k0 0 q7 q8)
        ·rcases splitGap53 h.q.hp (by decide) (127) with j4|j4
         ·exact False.elim (W.f6 _k4 2 kwz t8 ez j4 q6)
         ·exact W.g17 _k10 18 t7 y0 j4 q0 w3 w0 o4 bone av q4 w1 q3 q1 um bzero q6
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q4
      rcases h.neg hz with q7|⟨q7,j8⟩
      ·exact W.g16 _k8 11 q7 ut ez q0 w3 w0 h.b0 h.so t5 q4 y4 w1 q3 q1 bzero q6
      ·rcases splitGap53 h.q.hp (by decide) (128) with q5|q5
       ·exact False.elim (W.f5 _k3 0 q4 j8 ve q5 q6)
       ·exact W.g16 _k8 12 ez ut q0 w3 w0 q4 t5 y4 q5 w1 q3 q1 bzero kz
    ·exact W.g16 _k8 13 ez kwz w0 w3 kz t5 uv bone m0 w1 q3 q1 uk bzero q0
    ·exact W.g16 _k8 14 ez kwz w0 w3 kz t5 uv bone m0 w1 q3 j3 uk q6 bzero
    ·exact False.elim (W.f3 _k2 1 q0 q6)
    ·exact False.elim (W.f3 _k2 2 q0 q6)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t4:=h.pay.floor;have t5:=h.pay.pos;have t6:=h.q.he.1;have t7:=h.q.he.2;have w0:=h.q.hc;have w1:=h.q.hL;have w3:=h.q.hi;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q3⟩|⟨q2,q3⟩|⟨q2,q3,j9⟩|⟨q2,q3,j9⟩|⟨q2,q3⟩
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·rcases hf with q0|q0
    ·exact W.g17 _k10 19 w3 q0 ie t7 w0 uk t5 bone m0 w1 q3 q1 uv bzero hg
    ·exact W.g18 _k11 0 q2 q0 ie m3 h.q.ha w0 m2 t6 w3 t5 av bone m0 w1 q3 q1 bzero hg
   ·rcases hf with q0|q0
    ·exact W.g17 _k10 20 m3 q6 ie w3 w0 m2 q0 t5 uv bone m0 w1 q3 q9 t6 bzero hg
    ·exact W.g18 _k11 1 m3 q2 ie t6 w3 w0 m2 av q0 t5 bone un m0 w1 q3 q9 bzero hg
   ·exact False.elim (W.f3 _k2 3 q2 q6)
   ·exact False.elim (W.f3 _k2 4 q2 q6)
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·exact False.elim (W.f3 _k2 5 q2 q6)
   ·rcases hf with q0|q0
    ·exact W.g17 _k10 21 m3 q2 w3 w0 m2 ie q0 t5 uv bone m0 w1 q3 q9 t6 bzero hg
    ·exact W.g18 _k11 2 m3 q2 ie t6 w3 w0 m2 av q0 t5 bone un m0 w1 q3 q9 bzero hg
   ·exact False.elim (W.f3 _k2 6 q2 q6)
   ·exact False.elim (W.f3 _k2 7 q2 q6)
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·exact False.elim (W.f3 _k2 8 q6 q2)
   ·exact False.elim (W.f3 _k2 9 q1 q2)
   ·rcases hf with q0|q0
    ·exact W.g17 _k10 22 t5 m3 q0 ie w3 w0 m2 hg uv bone m0 q1 j9 q9 t6 bzero q2
    ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
     ·exact W.g18 _k11 3 t5 m3 q0 av ie w3 w0 m2 t6 hg q4 un m0 q1 j9 q9 bzero q6
     ·exact W.g18 _k11 4 q4 m3 q0 bone ie w3 w0 m2 t6 hg un t5 m0 q1 j9 q9 av q6
   ·exact W.g18 _k11 5 hw t4 ie her w0 av cm w3 uv bone m0 w1 j9 q1 t7 bzero q6
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·exact False.elim (W.f3 _k2 10 q6 q2)
   ·exact False.elim (W.f3 _k2 11 q1 q2)
   ·exact False.elim (W.f3 _k2 12 q6 q2)
   ·exact W.g18 _k11 6 hw t4 ie av her w0 bone cm uv w3 m0 w1 j9 q1 t7 bzero q2
  ·rcases costs53 mix hp with ⟨q6,q1⟩|⟨q6,q1,q9⟩|⟨q6,q1,q9⟩|⟨q6,q1⟩
   ·exact False.elim (W.f3 _k2 13 q6 q2)
   ·exact False.elim (W.f3 _k2 14 q1 q2)
   ·exact False.elim (W.f3 _k2 15 q6 q2)
   ·exact W.g18 _k11 7 hw t4 ie av her w0 uv cm w3 bone m0 w1 q3 q1 t7 bzero q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t5:=h.pay.pos;have t6:=h.q.he.1;have w0:=h.q.hc;have w3:=h.q.hi;have w6:=h.q.ha;have m0:=h.cz;have m2:=h.b0;have m3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with j2|j2
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j2 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·obtain ⟨q6,q1⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     exact W.g19 _k13 0 hk t6 m3 w6 q0 w0 m2 ie w3 t5 av bone m0 q6 wax1 q1 lmu bzero hg
    ·rcases nearDiv53 nuq with q4|⟨q4,j6⟩
     ·have q7:=q0
      exact W.g18 _k11 8 m3 hk w3 q0 w0 m2 ie t5 uv bone m0 q6 wax1 q1 lmu t6 bzero hg
     ·have q7:=q0
      exact W.g18 _k11 9 m3 q4 w3 hk w0 m2 t5 uv bone m0 ie wax1 q1 q6 t6 q7 bzero hg
   ·obtain ⟨q6,q1,q9,j5⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     exact W.g19 _k13 1 hk t6 m3 w6 w0 m2 ie w3 t5 av bone m0 wax3 q6 hg j5 q4 bzero wax1
    ·rcases nearDiv53 nuq with q4|⟨q4,j6⟩
     ·exact W.g18 _k11 10 m3 hk w3 q0 w0 m2 ie t5 uv bone m0 wax3 lmu cm j5 t6 bzero q4
     ·have q7:=q0
      exact W.g18 _k11 11 m3 w3 hk w0 m2 ie t5 uv bone m0 wax3 q6 hg j5 q4 t6 q7 bzero
   ·obtain ⟨q6,q1,q9,j5⟩:=mixCell
    rcases nu with q0|q0
    ·have q4:=q0
     exact W.g19 _k13 2 hk t6 m3 w6 q6 w0 m2 ie w3 t5 av bone m0 hg q0 j5 lmu bzero wax3
    ·rcases nearDiv53 nuq with q4|⟨q4,j6⟩
     ·exact W.g18 _k11 12 m3 hk w3 q4 w0 m2 ie t5 uv bone m0 cm q0 j5 t6 lmu bzero wax3
     ·have q7:=q0
      exact W.g18 _k11 13 m3 w3 q6 w0 m2 ie t5 uv bone m0 hg hk j5 q4 t6 q7 bzero wax3
   ·obtain ⟨q6,q1,q9⟩:=mixCell
    rcases nu with q0|q0
    ·exact W.g19 _k13 3 hk re m3 uk q0 w0 m2 ie w3 t5 av bone m0 h.q.hr cm q9 lmu bzero wax2
    ·have q4:=q0
     have q7:=q0
     obtain ⟨q5,j7,y6⟩:=jetCell
     rcases splitGap53 h.modT (by decide) (0) with q8|q8
     ·exact W.g17 _k10 23 m3 hk w3 w0 m2 t6 ie t5 ur q8 m0 q9 wax0 rv cm bzero wax2
     ·exact W.g17 _k10 24 hk h.q.hs t6 q8 w3 w0 ie t5 bone ur m0 q9 wax0 rv cm wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q6|q6
   ·rcases nu with q0|q0
    ·exact W.g20 _k14 0 hk t6 m3 w6 q6 w3 m2 ie cm t5 av bone m0 y2 y hL lmu2 q0 bzero j2
    ·exact W.g20 _k14 1 cm hk q0 w6 q6 m3 m2 t6 ie w3 bone m0 y t5 lmu2 lmu y2 av bzero j2
   ·rcases nu with q0|q0
    ·exact W.g20 _k14 2 cm hk q6 w6 q0 m3 m2 t6 ie w3 bone m0 y2 t5 lmu h.q.hr y av bzero j2
    ·exact W.g19 _k13 4 m3 hk w3 q6 ie m2 cm t5 uv bone m0 y2 rv y lmu2 q0 ur bzero j2
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j2|⟨j2,y8⟩|⟨j2,y8⟩|⟨j2,y8⟩
  ·have fresh73:4*(k-r+w)≤2*512 ∨ 4*(k-r+w)=3*512 ∧ -3*512≤yW ∨ 4*512≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl j2
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one j2) (mainY j2) (mainJ j2)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k6 1 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k6 2 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨q6,q1,q9⟩:=mixCell
    exact W.g18 _k11 14 hw h.q.hv.1 bone av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 wax2 q9 bzero wax0
   ·obtain ⟨q6,q1⟩:=mixCell
    rcases fresh73 with q0|⟨q0,j0⟩|q0
    ·exact False.elim (W.f3 _k2 16 q0 wax0)
    ·exact W.g18 _k11 15 ie high.eq av h.so h.q.he.1 h.q.hi h.q.hc h.b0 h.pay.pos hg bone un h.cz h.q.hL wax1 j0 bzero wax0
    ·exact False.elim (W.f3 _k2 17 wax0 q0)
   ·obtain ⟨q6,q1,q9,j5⟩:=mixCell
    exact W.g18 _k11 16 h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc ie h.pay.pos hg av bone un h.cz wax1 wax3 j5 bzero wax0
   ·obtain ⟨q6,q1,q9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases step53 r (358) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (178) with q7|q7
      ·exact False.elim (W.f9 _k7 0 h.q.hv.2 h.q.hv.1 h.so h.q.he.2 h.q.ha high.eq h.b0 hg q7 wax0)
      ·exact False.elim (W.f9 _k7 1 h.q.hv.1 high.eq q7 hg h.q.ha h.so q4 ie h.b0 wax0)
     ·rcases h.uCases with q7|⟨q7,j8,y5,o7,o5⟩
      ·rcases h.vCases with q5|⟨q5,j7,y6,o3,o4,t1⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
        ·exact W.g17 _k10 25 h.q.hi h.pay.pos h.so cm h.q.hc h.b0 q5 q8 q4 q7 q0 h.cz h.q.hL wax2 q9 bzero wax0
        ·rcases step53 k (333) with j4|j4
         ·exact W.g17 _k10 26 j4 cm q7 h.pay.pos h.q.hc h.b0 q8 h.so ie q0 h.cz h.q.hL wax2 q9 h.q.hv.1 bzero wax0
         ·exact W.g17 _k10 27 cm q8 h.pay.pos h.q.hi h.q.hc q5 h.q.he.1 q7 q0 h.cz h.q.hL wax2 q9 j4 bzero wax0
       ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
        ·exact False.elim (W.f6 _k4 3 h.q.he.2 high.eq j7 q8 o3 hg wax0)
        ·exact W.g18 _k11 17 high.eq h.pay.floor uv q8 h.q.hi j2 q5 ie cm q0 h.cz h.q.hL wax2 q9 j7 bzero wax0
      ·rcases step53 k (333) with q5|q5
       ·rcases step53 e (0) with q8|q8
        ·exact False.elim (W.f9 _k7 2 high.eq q8 h.q.hv.1 q5 h.so h.b0 y5 ie hg wax0)
        ·rcases splitGap53 h.q.hp (by decide) (179) with j4|j4
         ·exact False.elim (W.f9 _k7 3 high.eq h.q.he.2 h.b0 j4 h.q.hv.1 h.so y5 h.q.hv.2 hg wax0)
         ·exact W.g17 _k10 28 q5 cm h.q.hv.1 q8 h.q.hc h.so h.b0 j4 uv h.pay.pos q0 h.cz h.q.hL wax2 q9 bzero wax0
       ·rcases h.fix with q8|⟨q8,y0,o8⟩
        ·exact False.elim (W.f1 _k0 0 j8 q8)
        ·rcases step53 r (360) with j4|j4
         ·exact False.elim (W.f5 _k3 1 y5 j4 high.eq q5 hg wax0)
         ·rcases splitGap53 h.q.hp (by decide) (180) with y1|y1
          ·exact W.g18 _k11 18 o8 j4 q5 high.eq h.q.hi cm h.q.hc y1 y0 uv wax0 h.cz h.q.hL wax2 q9 bone q0
          ·exact W.g18 _k11 19 o8 h.q.hi high.eq y1 ie h.q.hc q7 cm uv bone h.cz h.q.hL wax2 q9 q5 q0 wax0
    ·rcases step53 r (358) with q4|q4
     ·rcases splitGap53 h.q.hp (by decide) (178) with q7|q7
      ·exact False.elim (W.f9 _k7 4 h.q.hv.2 h.so h.q.he.2 h.q.ha high.eq h.b0 hg q7 h.q.hv.1 wax0)
      ·exact False.elim (W.f9 _k7 5 h.q.hv.1 high.eq q7 hg h.q.ha q4 ie h.b0 h.so wax0)
     ·rcases h.vCases with q7|⟨q7,j8,y5,o7,o5,t0⟩
      ·rcases h.uCases with q5|⟨q5,j7,y6,o3,o4⟩
       ·rcases splitGap53 h.q.hp (by decide) (179) with q8|q8
        ·exact W.g17 _k10 29 h.q.hi h.pay.pos h.so bone h.q.hc h.b0 q7 q8 q0 q5 q4 h.cz h.q.hL wax2 q9 cm wax0
        ·rcases step53 k (333) with j4|j4
         ·exact W.g17 _k10 30 j4 bone q5 h.pay.pos h.q.hc h.b0 q8 h.so q0 ie h.cz h.q.hL wax2 q9 h.q.hv.1 cm wax0
         ·exact W.g17 _k10 31 cm q8 q5 h.pay.pos h.q.hi h.q.hc q7 bone q0 h.q.he.1 h.cz h.q.hL wax2 q9 j4 wax0
       ·rcases step53 k (333) with q8|q8
        ·exact W.g18 _k11 20 high.eq ie q0 h.b0 h.q.hv.1 q8 h.q.hc h.so y6 um h.pay.pos h.cz h.q.hL wax2 q9 bone hg wax0
        ·exact W.g18 _k11 21 high.eq q0 q8 y6 h.q.hc q7 h.q.hi hg um h.pay.pos h.cz h.q.hL wax2 q9 bone h.q.he.1 wax0
      ·exact False.elim (W.f2 _k1 1 q0 un o5)
   ·obtain ⟨q6,q1,q9,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1,o6⟩|⟨q0,j0,j3,j1,o6⟩
    ·exact W.g18 _k11 22 j0 av h.q.he.1 high.w2 lm j2 ie cm high.eq bone h.q.hi h.cz wax1 wax2 q9 h.pay.floor wax0
    ·rcases splitGap53 h.q.hp (by decide) (170) with q4|q4
     ·exact W.g18 _k11 23 j1 av h.q.hv.2 j0 lm h.q.hc hg h.q.he.2 q0 un h.cz wax1 wax2 q9 q4 bzero wax0
     ·rcases h.vCases with q7|⟨q7,j8,y5,o7,o5,t0⟩
      ·rcases step53 p (1679) with q5|q5
       ·exact W.g18 _k11 24 j1 ie q7 q5 high.eq j2 j0 cm q0 ut h.cz wax1 wax2 q9 q4 bzero wax0
       ·exact W.g18 _k11 25 high.eq h.q.he.1 q7 q4 j2 cm q5 h.q.hi q0 ut h.cz wax1 wax2 q9 j0 bzero wax0
      ·exact W.g18 _k11 26 j1 h.q.hi high.w2 q7 high.eq j2 ie cm uv q0 h.cz wax1 wax2 q9 j8 bzero wax0
    ·rcases h.vCases with q4|⟨q4,j6,y9,o0,y4,o1⟩
     ·exact W.g18 _k11 27 j1 cm h.q.ha lm j2 h.q.hi j0 q4 q0 ut h.cz wax1 wax2 q9 high.eq bzero wax0
     ·exact False.elim (W.f6 _k4 4 h.q.hi j3 high.w2 h.q.he.2 q4 j6)
    ·exact W.g18 _k11 28 j1 h.q.hi h.q.he.1 high.eq lm j2 j0 cm q0 ut h.cz wax1 wax2 q9 ie bzero wax0
    ·exact W.g18 _k11 29 j1 h.q.he.1 cm j0 high.eq j2 h.q.hi lm q0 ut h.cz wax1 wax2 q9 ie bzero wax0
   ·rcases se j2 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q6,q1⟩:=mixCell
     rcases h.mains60 high with ⟨q0,j0⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1⟩|⟨q0,j0,j3,j1,o6⟩|⟨q0,j0,j3,j1,o6⟩
     ·exact W.g18 _k11 30 j0 av h.q.he.1 high.w2 ie j2 lm cm high.eq bone h.q.hi h.cz h.q.hL y7 q1 h.pay.floor wax0
     ·exact W.g18 _k11 31 j1 high.eq h.q.hi j0 h.q.he.1 j2 cm ie q0 ut h.cz h.q.hL y7 q1 high.w2 bzero wax0
     ·exact W.g18 _k12 0 j1 h.q.hi cm high.w5 high.w2 j2 ie lm q0 ut h.cz h.q.hL y7 q1 high.eq bzero wax0
     ·exact W.g18 _k12 1 j1 h.q.hi h.q.he.1 high.eq lm j2 j0 cm q0 ut h.cz h.q.hL y7 q1 ie bzero wax0
     ·exact W.g18 _k12 2 j1 h.q.hi cm j0 h.q.he.1 j2 high.eq lm q0 ut h.cz h.q.hL y7 q1 ie bzero wax0
    ·obtain ⟨q6,q1⟩:=mixCell
     exact W.g18 _k12 3 ge8 h.pay.floor lm bone h.q.hi av h.q.hc ie cm high.w2 high.eq h.cz h.q.hL wax1 q1 uv bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k12 4 av high.eq h.q.he.1 y8 h.q.hi lm h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero j2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k12 5 av y8 h.q.he.1 h.q.hi lm high.eq h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero j2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k12 6 av high.eq h.q.he.1 h.q.hi y8 lm h.b0 ie h.so h.pay.pos bone un h.cz h.q.hL y y2 bzero j2

import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.ZeroJoin73
import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.Strong53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hd:=m 4 (a (s v3 v4) v7)
def he:=a (a (a (a (a (a (a (m 520843550297 (s v0 v1)) (m 520843550297 v1)) (m (-958455877721) v2)) (m 373536881248 v3)) (m 418575416893 (s v4 v5))) (m (-728731249180) v6)) (m (-147306666061) (s v7 v5))) (m 179558737857 v8)
def hf:=m 2 (k 16)
def hg:=m (-4) (k 16)
def hh:=m 6 (k 16)
def hi:=s (m 4 v9) (m 2 (a v4 v0))
def hj:=s (a (m 3 v6) v2) (m 2 v0)
def hk:=m 3 (k 16)
def hl:=a (k 5) z1
def hm:=m 4 (a (s v4 v7) v5)
def hn:=m (-6) (k 16)
def ho:=m 2 (k 5)
def hp:=s v1 v2
def hq:=a z0 z1
def hr:=s (a (a (s (m 2 v4) v7) z1) v6) v14
def hs:=m 4 (s (s (a v14 (m 2 v9)) v7) v4)
def eP:=L hf v0
def eQ:=E v0 (k 16)
def fx:=L (k 2) v0
def eD:=L v0 z0
def gw:=L (k 2) v1
def gE:=L (s v1 (m 2 v0)) (m 4 z0)
def e:=L z0 v0
def bz:=L (a v1 v0) z1
def i:=L z0 v2
def h5:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def eR:=L hl v4
def f0:=L v3 z1
def f9:=L (k 16) v0
def fb:=E v1 (s (a (m 2 v0) v2) v3)
def fe:=E (m 4 (a (s v4 v3) v1)) hh
def fh:=L (k 3) v2
def fq:=L (a (k 13) z1) v4
def ei:=L v3 (k 12)
def fr:=L (a (a v1 v2) v0) z1
def ft:=L z0 (a (a v3 v4) v2)
def fy:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def fB:=L (s v5 v1) (m 2 z1)
def bU:=L (k 16) v3
def fL:=L (a v1 v0) v4
def fT:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def fZ:=L v5 (k 10)
def cl:=L v0 z1
def g:=L z0 v1
def dv:=L (a v2 v1) z1
def gl:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def gm:=L (s v4 v0) ho
def gn:=L (k 3) v5
def eE:=L hp v1
def go:=E v4 (s (a (m 2 v3) v1) v5)
def gp:=L (s (a (a (s (m 2 v5) v4) z1) v0) v1) z0
def gq:=L (m 2 hq) hp
def gr:=L v4 (k 22)
def gs:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gu:=E v5 (s (a (m 2 v1) v2) v0)
def gv:=E v1 (k 16)
def gx:=E (m 4 (a (s v6 v0) v5)) hh
def gy:=L (s v0 v4) ho
def gz:=L (a (k 10) z1) v0
def eF:=L v6 (k 13)
def gA:=L v3 z0
def gB:=L (s v3 v4) v3
def eG:=L (k 16) v5
def gC:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def eH:=L (s v6 v0) ho
def gD:=L (m 2 hq) (s v3 v4)
def gF:=L (a v4 v0) v5
def gG:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def gH:=L (m 2 hl) (s v6 v5)
def gI:=L (m 2 (a z1 z1)) hp
def gJ:=L v6 (k 12)
def gK:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def gL:=E v6 (s (a (m 2 v3) v2) v4)
def gM:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def gN:=L v4 (k 10)
def gO:=L (s v2 v3) v2
def eI:=L (k 16) v4
def gP:=L (a v1 v0) v5
def gQ:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def gR:=L (m 2 hq) (s v2 v3)
def gS:=L v6 (k 11)
def dw:=L (a v1 v0) v2
def dx:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def dy:=E v6 (s (a (m 2 v4) v5) v3)
def dz:=E v4 (k 16)
def gT:=L (a (k 22) z1) v6
def x:=L v2 z0
def cR:=L z0 v3
def dA:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dB:=L (k 16) v6
def eJ:=L (a v7 z1) v5
def dC:=E v5 (s (a (m 2 v6) v2) v7)
def gU:=E hm (m 0 (k 16))
def gV:=E hm (m 1 (k 16))
def gW:=E hm (m 5 (k 16))
def gX:=L v4 (k 9)
def eK:=E (m 4 (a (s v7 v3) v6)) hh
def eL:=L v7 (k 13)
def gY:=L (a v1 (m 3 v3)) v4
def gZ:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v4 v2)) v0)
def eM:=L (k 2) v7
def h0:=L (s v7 (m 2 v3)) (m 4 z0)
def h1:=L (a v0 (m 3 v1)) v2
def h2:=E v4 (s (a (m 2 v3) v2) v5)
def h3:=E (m 4 (a (s v6 v5) v4)) hh
def h4:=L (s v7 (m 2 v1)) (m 4 z0)
def h6:=L (a (k 13) z1) v6
def h7:=L v5 (k 12)
def h8:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def h9:=E v5 (s (a (m 2 v2) v3) v1)
def ha:=E v2 (k 16)
def hb:=E (m 4 (a (s v6 v1) v5)) hh
def cS:=L v7 z0
def hc:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def eN:=L v1 (a z1 hp)
def eO:=L (a v3 v0) v4
def ea:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def eb:=E v7 (s (a (m 2 v6) v1) v5)
def eS:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def eT:=L hp (m 2 z0)
def eU:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def eV:=E v6 (s (a (m 2 v4) v2) v8)
def eW:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 16))
def eX:=L (s v8 v0) ho
def eY:=E v6 (k 16)
def eZ:=E (m 4 (a (s v8 v5) v7)) hh
def f1:=L (m 2 hl) (s v5 v4)
def f2:=L v8 (k 13)
def f3:=L hp (m 2 z1)
def f4:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def f5:=L (k 2) v8
def f6:=L (s v8 (m 2 v9)) (m 4 z0)
def f7:=L v10 (k 65)
def f8:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def b2:=T (a (a (a (a he (m 91892760948 v9)) (m 16276360853 v10)) (m 3961504706 v11)) (m 15315460158 v12)) z0
def d:=L z0 v8
def bj:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bd:=L z0 v9
def be:=L z0 v5
def bM:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bN:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def ec:=E (a (s v3 v4) v7) z0
def b:=L z0 v10
def r:=L z0 v11
def fa:=L z0 v12
def y:=L (k 16) v9
def bO:=L hn v12
def ba:=L (n (k 16)) v10
def bP:=L z0 v4
def bo:=E hd (k 16)
def ed:=L hg v11
def q:=L hg v12
def ee:=E hd hf
def fc:=L (m (-8) (k 16)) v11
def ef:=L hk hd
def fd:=L (m (-12) (k 16)) v11
def ff:=L (n v0) v3
def bk:=L (m 3 hd) v11
def de:=E hd (n (k 16))
def ce:=L (m 2 (a z1 z1)) (s v4 v6)
def U:=L v5 z0
def bl:=L v6 z1
def h:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def df:=L (a (a v6 v0) v2) z1
def cf:=L hd (n (k 16))
def fg:=L hq v7
def dg:=L z0 (a (a v3 v7) v0)
def bQ:=L v5 (a v3 v0)
def fi:=L z1 v5
def fj:=L (m 2 v2) (a v3 v0)
def dh:=E v2 z1
def fk:=E v6 z0
def fl:=L hd (m (-2) (k 16))
def fm:=L (a hn (m 0 hd)) v12
def fo:=L (a (s v13 (m 2 v7)) z1) v3
def fp:=L (a v4 (m 2 v7)) (m 2 v13)
def c:=T (a (a (a (a (a (a he (m 1000000000010 v6)) (m (-330490888124) v9)) (m 91892760948 v10)) (m 16276360853 v11)) (m 3961504706 v12)) (m 15315460158 v13)) z0
def w:=L (n (k 16)) v11
def bm:=L (a v0 v2) z1
def bp:=L (a v2 v5) z1
def bb:=L (s v9 (k 16)) v8
def f:=L (a v0 v2) v6
def eg:=L (a (m (-12) (k 16)) (m 3 hd)) v12
def eh:=L (a hn (m 0 hd)) v13
def cE:=L (s (m 2 v9) v0) v4
def b3:=L v5 z1
def bq:=L (m (-12) (k 16)) v12
def l:=L hn v13
def o:=L z0 v6
def cg:=L v9 v4
def ch:=L hf v9
def di:=E v8 v9
def cF:=E v9 hk
def cG:=L (m 2 v9) (m 3 v8)
def dj:=L (m 4 (k 16)) v9
def cH:=L (m 4 (k 16)) v8
def ej:=L hf hd
def dk:=L (s (m 3 hd) (m 15 (k 16))) v12
def dl:=L (a (k 16) v6) v4
def cI:=L v7 v4
def fs:=L (m 5 (k 16)) hd
def ek:=L (m 7 (k 16)) hd
def W:=E v3 (s v4 v7)
def t:=E v9 (k 16)
def bR:=L hf v11
def bS:=L (m 9 (k 16)) v12
def ci:=L hk v13
def fu:=L hl v7
def fv:=L (a z1 z1) v3
def cJ:=L (m 2 v5) (a v4 v0)
def cK:=L (m 2 v2) v4
def fw:=L (m 4 (k 16)) v11
def el:=L (m 15 (k 16)) v13
def bu:=E hd (m 5 (k 16))
def bv:=L (m 0 (k 16)) v12
def bn:=L (m (-2) (k 16)) v13
def br:=L (m 2 hl) (s v4 v6)
def fz:=L v3 (k 10)
def fA:=L (a (k 10) z1) v3
def cj:=L (m 5 v7) (a (a (s (a (m 4 v9) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def V:=E hd hh
def dm:=L v3 (k 13)
def dn:=L hq v6
def bT:=L (a (k 13) z1) v3
def dp:=L (a (k 12) z1) v4
def em:=L (s v4 v6) ho
def dq:=L (a (k 10) z1) v4
def fC:=L v13 (a z1 (s v13 v14))
def fD:=L v3 (s v13 (m 2 v7))
def fE:=L (s v13 v14) (m 2 z0)
def b0:=L z0 v14
def D:=L (a v2 (m 3 v5)) v14
def fF:=L hd z0
def cL:=L (a (m 2 v9) v14) (a v7 v4)
def fG:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def en:=L (m (-5) (k 16)) v12
def bw:=L hi v14
def fH:=L v14 (k 16)
def eo:=L hf v12
def fI:=L v14 hf
def dr:=L (m 0 (k 16)) v13
def ep:=L v14 hk
def fJ:=L v7 (k 5)
def er:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fK:=L (a v4 z1) v7
def M:=E v7 (s (a (m 2 v9) v14) v4)
def fM:=L (m (-9) (k 16)) v12
def fN:=E hd hk
def fO:=E hd (m 4 (k 16))
def cM:=L (m (-3) (k 16)) v12
def fP:=L (a (k 9) z1) v3
def es:=L hq v0
def fQ:=L v14 z1
def fR:=L (k 2) v14
def et:=L hr hj
def fS:=L (k 3) v14
def bV:=L (m 2 v5) v14
def bW:=L v14 z0
def eu:=L hj z1
def fU:=L (s v4 v6) (m 2 (k 6))
def fV:=L (m 2 (a (k 6) z1)) (s v4 v6)
def ds:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fW:=E v14 z1
def ck:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v14 v0)) v6)
def fX:=L (m (-8) (k 16)) v12
def fY:=L (m 8 (k 16)) hd
def g0:=E v9 hf
def dt:=L hg v13
def bx:=L hs v15
def g1:=L v15 (k 16)
def g2:=L v15 hf
def g3:=L v15 hk
def cN:=L (s v15 (k 16)) v11
def ev:=L v6 v4
def du:=L (s v14 (k 16)) v11
def cO:=L (a hg (m 2 v14)) v13
def cm:=L (a (m (-3) (k 16)) (m 3 v15)) v12
def cP:=L hi v15
def g4:=L v14 (s (m 4 v9) (k 16))
def g5:=L (m 4 v9) v11
def g6:=L (m 4 v9) v14
def g7:=L v14 (a z1 (s v14 v15))
def g8:=L (s v14 v15) (m 2 z0)
def ew:=L (m 2 v5) v15
def ey:=L v15 z0
def g9:=L hj hr
def cQ:=E v7 (s (a (m 2 v9) v15) v4)
def ga:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def ez:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v15 v0)) v6)
def gb:=L (a (k 11) z1) v4
def gc:=L (a (k 22) z1) v7
def eA:=L (a hg (m 2 v15)) v13
def eB:=L (a (m (-3) (k 16)) (m 3 v16)) v12
def gd:=L hs v16
def eC:=L hi v16
def gf:=L (a hg (m 2 v16)) v13
def gg:=L (s v15 (m 2 v5)) (m 4 z0)
def gh:=L v16 (k 65)
def gi:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 4 v15)) (m 10 v5)) (m 48 v0)) (k 28)) v16
def gj:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v16
def gk:=L v16 (k 71)
def j:Int:=91892760948
def z:Int:=15315460158
def A:Int:=16276360853
def B:Int:=3961504706
def I:Int:=179558737857
def J:Int:=520843547309
def N:Int:=0xf28963a55a
def b1:Int:=0xfca38297c0
def b4:Int:=367571043792
def b5:Int:=15846018824
def b6:Int:=262591169090
def b7:Int:=61261840632
def b8:Int:=65105443412
def b9:Int:=718234951428
def bc:Int:=271268750832
def bf:Int:=266929959961
def bg:Int:=97658165118
def bh:Int:=23769028236
def bi:Int:=551356565688
def bs:Int:=459463804740
def bt:Int:=90422916944
def bA:=-39461774563
def bB:Int:=0xf289635f5e
def bC:Int:=0xfad7356e86
def bD:Int:=1334649799805
def bE:Int:=1627612504992
def bF:Int:=183785521896
def bG:Int:=2083374189236
def bH:Int:=266929956973
def bI:Int:=2669299599610
def bJ:Int:=359117475714
def bK:Int:=3833823510884
def bL:Int:=4338793857
def bX:Int:=0xf48e9d0908
def bY:Int:=0xfcb1ad7644
def bZ:Int:=1627612504980
def ca:Int:=186768440624
def cb:Int:=37911364233
def cc:Int:=542537501664
def cd:Int:=63381048961
def cn:=-93384220312
def co:Int:=11884514118
def cp:Int:=176507043017
def cq:Int:=19807523530
def cr:Int:=203369031798
def cs:Int:=275678282844
def ct:Int:=30630920316
def cu:Int:=32552721706
def cv:Int:=449261672556
def cw:Int:=45946380474
def cx:Int:=48829082559
def cy:Int:=538676213571
def cz:Int:=76577300790
def cA:Int:=7923009412
def cB:Int:=81381804265
def cC:Int:=897793689285
def cD:Int:=998299185908
def cT:=-266929959961
def cU:Int:=0xfca38297b8
def cV:Int:=106960627062
def cW:Int:=1321963552496
def cX:Int:=144506652910
def cY:Int:=147306666061
def cZ:Int:=207887701871
def d0:Int:=2083374201188
def d1:Int:=2481104545596
def d2:Int:=2712687508320
def d3:Int:=3355653870476
def d4:Int:=3493974504985
def d5:Int:=361691667776
def d6:Int:=406903126248
def d7:Int:=413517424266
def d8:Int:=439461743031
def d9:Int:=499006620639
def da:Int:=678171877080
def db:Int:=735142087584
def dc:Int:=813806252496
def dd:Int:=99768609589
def dD:=-157847098252
def dE:=-280152660936
def dF:=-357693888759
def dG:Int:=0xf8990fa1b4
def dH:Int:=105435765145
def dI:Int:=108059394459
def dJ:Int:=118845141180
def dK:Int:=120336600565
def dL:Int:=1208030677186
def dM:Int:=122523681264
def dN:Int:=130210886824
def dO:Int:=1312955845450
def dP:Int:=138595678784
def dQ:Int:=1436469902856
def dR:Int:=150932150267
def dS:Int:=1797046690224
def dT:Int:=1829849993392
def dU:Int:=2170150006648
def dV:Int:=2170150006656
def dW:Int:=229018592740
def dX:Int:=264037433709
def dY:Int:=2669299581682
def dZ:Int:=271268750830
def e0:Int:=2756782828440
def e1:Int:=2914924996720
def e2:Int:=295581775494
def e3:Int:=4253524207836
def e4:Int:=488290825590
def e5:Int:=606581827728
def e6:Int:=681235158188
def e7:Int:=706028172068
def e8:Int:=792112298141
def e9:Int:=813476127192
@[reducible] def c0:List FQ.C:=[p [eP,eQ] [1,1],p [fx,eD] [1,1]]
@[reducible] def c1:List FQ.C:=[p [eD,gw,gE] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [e,bz,i,h5,eR,f0] [7,3,1,1,1,2],p [f9,fb,fe,fh,fq,ei] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [e,fr,ft,fy,fB] [4,4,4,1,4],p [e,bz,i,bU,fL,fT,fZ] [3,2,3,4,1,1,6],p [cl,g,dv,bU,gl,gm,gn] [5,3,3,4,1,6,3],p [e,eE,bU,go,gp,gq,gr] [1,1,4,-2,1,1,3]]
@[reducible] def c4:List FQ.C:=[p [gs,gu,gv,gx,gy,gz,eF,gA] [4,12,8,-3,4,4,12,12],p [cl,g,dv,gB,eG,gC,eH,gD] [5,3,3,3,4,1,6,3],p [e,eE,bU,gF,gG,gH,gI,gJ] [3,3,4,3,1,2,3,8],p [e,bz,i,bU,gK,gL,gM,gN] [3,3,5,6,1,-1,1,9],p [e,bz,gO,eI,gP,gQ,gR,gS] [3,2,3,4,1,1,3,6],p [e,dw,dx,dy,dz,gT,ei,x] [3,3,1,3,2,3,3,2]]
@[reducible] def c5:List FQ.C:=[p [e,bz,i,cR,dA,dB,eJ,dC,gU] [14,6,1,2,2,2,5,-1,1],p [e,bz,i,cR,dA,dB,eJ,dC,gV] [14,6,1,2,2,2,5,-1,1],p [e,bz,i,cR,dA,dB,dC,gW,gX] [56,24,4,8,8,8,-4,-1,20],p [e,dw,dx,dy,dz,eK,eL,x] [12,12,4,12,8,-3,12,8],p [cl,g,dv,gY,eG,gZ,eM,h0,eH] [10,12,6,6,8,2,9,9,12],p [e,h1,bU,h2,h3,eM,h4,h6,h7] [4,4,8,-4,1,6,6,4,8],p [cl,h8,h9,ha,hb,cS,hc,eF] [14,4,12,8,-3,6,6,12],p [e,eN,eO,ea,eb,eS,eT] [3,1,3,1,2,2,1]]
@[reducible] def c6:List FQ.C:=[p [cl,g,i,cR,eI,eU,eV,eW,eX,cS] [8,8,4,4,12,2,-6,1,10,8],p [e,eN,eO,ea,eb,eY,eZ,f1,f2,f3] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [e,dw,dx,dy,f4,dz,eK,f5,f6,f7,f8,eL] [292,292,92,316,80,584,-139,8,40,8,8,236]]
@[reducible] def c8:List FQ.C:=[p [b2,d,e,i,bj,bd,be,bM,bN,ec,b,r,fa] [5,cC,14940,2495033103195,cd,bs,1483105852082,1419724803121,2223931442779,-1614160210396,cB,cq,cz],p [b2,d,e,i,bj,be,bM,bN,ec,b,r,y,bO] [5,cC,14940,2495033103195,cd,1483105852082,1419724803121,2223931442779,-1614160210396,cB,cq,bs,cz],p [b2,d,ba,e,i,bP,bd,be,bM,bN,bo,ed,q] [1,I,A,2988,d9,cd,j,cX,cZ,J,cn,B,z],p [b2,d,ba,e,i,bP,be,bM,bN,bo,ed,y,bO] [1,I,A,2988,d9,cd,cX,cZ,J,cn,B,j,z],p [b2,d,ba,e,i,bP,bd,be,bM,bN,ee,fc,bO] [1,I,A,2988,d9,cd,j,cX,cZ,J,cn,B,z],p [b2,d,ba,e,i,bP,bd,be,bM,bN,ef,fd,bO] [1,I,A,2988,d9,cd,j,cX,cZ,J,93384220312,B,z],p [b2,d,ba,e,ff,bd,bk,de,q,ce,x,U,cS] [4,b9,b8,1829850005344,253524195844,b4,b5,dF,b7,e1,bK,b1,dT],p [b2,d,ba,bl,i,g,h,bd,df,cf,bk,q,U,fg] [4,b9,b8,245625409062,5172374461902,1584224596282,1584224596282,b4,2669299587658,371037360421,b5,b7,b1,bI],p [b2,d,ba,e,bd,dg,bk,de,q,ce,x,U,cS] [4,b9,b8,1829850005344,b4,253524195844,b5,dF,b7,e1,bK,b1,bG],p [b2,d,ba,bl,e,bd,bQ,cf,bk,q,ce,x,fi] [4,b9,b8,dT,11952,b4,bG,dd,b5,b7,b1,bK,cD],p [b2,d,ba,e,bd,fj,cf,bk,q,ce,dh,U,fk] [4,b9,b8,11952,b4,bG,dd,b5,b7,b1,-332924867588,b1,dT],p [b2,d,ba,bl,e,g,h,bQ,df,dg,cf,bk,y,bO] [12,2154704854284,195316330236,1236501201140,3254749628984,cD,cD,3255225009984,7508273789020,4253524195892,1113112081263,47538056472,1102713131376,bF],p [b2,d,ba,bl,e,g,h,bd,bQ,df,dg,bk,fl,fm] [12,2154704854284,195316330236,1236501201140,3254749628984,cD,cD,1102713131376,3255225009984,7508273789020,4253524195892,47538056472,1113112081263,bF]]
@[reducible] def c9:List FQ.C:=[p [b2,d,ba,bl,e,g,h,bd,cf,bk,q,x,U,fo,fp] [3,cy,cx,2186193747540,8964,J,J,cs,611940470267,co,cw,791993443927,dc,bI,bD],p [c,w,bm,g,h,b,be,bp,bQ,bb,y,f,eg,eh,cE] [1,A,99768606603,dd,dd,j,138613049642,188344081932,221537718542,I,591142570575,dZ,B,z,371037360421],p [c,w,i,bm,g,h,b,b3,bb,y,f,bo,bq,l,cE] [6,bg,bY,bB,N,N,bi,bE,bC,4433006297618,bZ,bA,bh,j,bI],p [c,w,o,e,g,h,b,b3,bp,cg,bo,bq,ch,di,l] [6,bg,bZ,17928,N,N,bi,43625617138,1583986887854,bI,bA,bh,1763706698008,-0xfad7356e86,j],p [c,w,o,e,g,h,b,b3,bp,cg,bo,bq,cF,cG,l] [6,bg,bZ,17928,N,N,bi,43625617138,1583986887854,bI,bA,bh,-1404589222294,bJ,j],p [c,w,i,bm,g,h,b,b3,f,bo,bq,dj,cH,cE,l] [6,bg,bY,bB,N,N,bi,bE,bZ,bA,bh,d3,bC,bI,j],p [c,i,bm,g,h,b,b3,bb,y,f,ej,dk,r,l,cE] [6,bY,bB,N,N,bi,bE,bC,4433006297618,bZ,110768859271,bh,bg,j,bI],p [c,w,bl,e,b,bp,bb,f,cg,dl,cI,dk,ef,l] [1,A,e2,dL,j,bc,I,687187126889,dR,dK,J,B,105268734430,z],p [c,w,e,bm,b,bp,bb,f,cg,dl,cI,fs,q,l] [1,A,dL,e2,j,bc,I,391605351395,dR,dK,J,93384220312,B,z],p [c,w,e,bm,b,bp,bb,f,cg,dl,cI,ek,bq,l] [1,A,dL,e2,j,bc,I,391605351395,dR,dK,J,93384220312,B,z],p [c,d,i,g,h,b,b3,f,W,t,bR,bS,ci,fu,fv] [1,I,368962607945,dX,dX,j,bc,dZ,418575416893,330490888124,A,B,z,535306184541,264037430723],p [c,d,o,bj,g,h,b,bQ,cJ,W,cK,t,fw,bS,el] [30,5386762135710,8138062524900,249693668619,1996360687292,1996360687292,e0,8138062345680,89640,1923451957300,0x971bd97b7bf,9914726643720,e4,dJ,bs],p [c,d,w,i,g,h,b,f,t,bu,bv,bn,br,U,fz] [8,dQ,dN,17940274030708,e3,e3,db,8593824221132,2643927104992,-768767719837,31692037648,dM,6423674214492,dV,8593824245036],p [c,d,w,o,e,b,t,bu,bv,bn,br,U,fA,x] [4,b9,b8,dU,d0,b4,cW,cY,b5,b7,b1,b1,bG,bK],p [c,d,b,b3,cj,t,V,r,q,l,x,dm,dn,br] [5,cC,bs,1356343754160,520843550297,3735828641808,-466921105295,cB,cq,cz,4792279388605,14940,4275218159201,1877187304457],p [c,d,o,e,b,b3,t,V,r,q,l,x,bT,dp] [4,b9,cU,d0,b4,b1,cW,cY,b8,b5,b7,bK,bG,b1],p [c,d,e,b,t,r,q,V,l,x,em,dq,U,bT] [4,b9,d0,b4,cW,b8,b5,cY,b7,bK,cU,dU,b1,bG],p [c,d,i,b,f,cj,t,V,r,q,l,br,U,dm] [8,dQ,9433225615036,db,0xf8d9b705984,e3,19658023936336,-5022291927673,dN,31692037648,dM,6423674214492,dV,0xf8d9b70b6e4],p [c,d,o,e,b,t,V,r,q,l,x,br,U,bT] [4,b9,dU,d0,b4,cW,cY,b8,b5,b7,bK,b1,b1,bG],p [c,d,b,b3,f,cj,t,V,r,q,l,x,dm,dp] [1,I,j,bc,799343618248,dX,1386640622960,-293220125621,A,B,z,159112259473,799343621236,535306184541]]
@[reducible] def c10:List FQ.C:=[p [b2,d,ba,e,g,h,bd,fC,bk,de,q,ce,x,U,fD,fE] [4,b9,b8,681235170140,467379677016,467379677016,b4,e6,b5,dF,b7,e1,1964304802820,b1,e6,e6],p [c,w,o,i,b0,g,h,b,D,bb,y,f,fF,eg,eh,cL] [1,A,bL,cv,cp,b6,b6,j,bt,I,382927769655,bH,26026850115,B,z,bf],p [c,w,o,i,b0,g,h,b,D,bb,y,f,bo,bq,l,cL] [1,A,bL,cv,cp,b6,b6,j,bt,I,382927769655,bH,cb,B,z,bf],p [c,w,o,i,b0,g,h,b,D,f,bo,bq,dj,cH,cL,l] [1,A,bL,cv,cp,b6,b6,j,bt,bH,cb,B,cr,I,bf,z],p [c,o,g,b,be,D,bb,y,f,fG,cI,ej,dk,r,l,cL] [17,5403918803547,2687330105204,1562176936116,6336779539878,3649449434674,3052498543569,4733052314809,1894980065767,2687330105204,1754469318111,445903432708,67345580002,276698134501,260362822686,3649449434674],p [c,d,bl,i,g,h,b,b3,y,f,W,r,en,bw,fH,bn] [6,bC,bB,bY,N,N,bi,bE,d3,dY,dD,bg,bh,bD,bD,j],p [c,d,bl,i,g,h,b,b3,y,f,W,bR,eo,bw,fI,dr] [6,bC,bB,bY,N,N,bi,bE,d3,dY,dD,bg,bh,bD,bD,j],p [c,d,e,b,b3,y,f,W,bR,bS,bw,ep,ci,fJ,x] [2,bJ,5972,bF,cc,2507467416316,542537501660,-747073762496,cu,cA,e8,e8,ct,N,1374374253782],p [c,d,bm,b,y,f,W,er,ep,bR,bS,bw,ci,dh,U] [6,bC,bB,bi,d3,bZ,-2241221287488,N,bD,bg,bh,bD,j,-0xfcb1ad7644,bE],p [c,d,i,b0,g,h,b,D,y,f,fK,M,ee,r,fM,l] [2,bJ,918771049778,354460350653,528074867418,528074867418,bF,180845833888,409630592834,542537501660,7231323095,-535306184541,77268993085,cu,cA,ct],p [c,d,w,o,i,b0,g,h,b,D,y,f,M,fN,bO,dr] [1,I,A,bL,cv,cp,b6,b6,j,bt,cr,bH,cT,cb,B,z],p [c,d,o,i,b0,g,h,b,D,y,f,M,fO,r,cM,ci] [1,I,bL,cv,cp,b6,b6,j,bt,cr,bH,cT,cb,A,B,z],p [c,d,w,bm,b0,b,D,f,M,t,bu,bv,bn,fP,es] [4,b9,b8,2387056839788,180845833888,b4,d5,cU,-542537501664,236888549168,282941041477,b5,b7,2625911690900,5555506044296],p [c,d,w,o,e,b,f,M,t,bu,bv,bn,br,U,fQ] [1,I,A,625768718559,1479299428018,j,958455877721,J,1372177982742,cn,B,z,dO,bc,J],p [c,d,w,o,i,g,h,b,y,f,M,bu,bv,bn,U,fR] [1,I,A,bL,358838755612,b6,b6,j,cr,bH,cT,cb,B,z,bc,bf],p [c,d,w,e,i,g,h,b,y,M,bu,bv,bn,br,U,et] [2,bJ,cu,5976,495078681332,756458755786,756458755786,bF,566707396492,-613844586370,191460937269,cA,ct,685151671080,cc,613844586370],p [c,d,w,o,i,g,h,b,b3,y,f,M,bu,bv,bn,fS] [1,I,A,bL,358838755612,b6,b6,j,bc,cr,bH,cT,cb,B,z,bf],p [c,d,b,bV,cj,t,r,q,V,l,x,bW,eu,dp,fU] [5,cC,bs,da,J,3735828629856,cB,cq,-466921101560,cz,4792279381135,da,7470,4275218172647,2398030871178],p [c,d,o,e,b,bV,cj,t,V,r,q,l,x,bW,fV] [5,cC,4275218150237,14940,bs,da,J,3735828629856,-466921101560,cB,cq,cz,4792279388605,da,1877187301469],p [c,d,e,b,f,M,ds,t,V,r,q,l,dh,fW,U] [3,cy,0xf79673418b,cs,813806252490,249574796477,dO,1490622257326,dE,cx,co,cw,-3190262001127,249574796477,dc],p [c,d,w,e,b,bp,D,f,ck,M,ds,t,ek,fX,l] [27,4848085922139,d8,9570429521379,d1,553122237612,2257044678284,0xac1cc64b94b,4503217846577,0xa3bf3c10507,2810166915896,0xc3390175e1e,2521373948424,cV,d7],p [c,d,w,e,b,bp,D,f,ck,M,ds,t,bq,fY,l] [27,4848085922139,d8,9570429521379,d1,553122237612,2257044678284,0xac1cc64b94b,4503217846577,0xa3bf3c10507,2810166915896,0xc3390175e1e,cV,2521373948424,d7],p [c,w,o,i,b0,g,h,b,D,f,ck,M,g0,di,cM,dt] [1,A,dH,dI,dP,ca,ca,j,bt,dW,63185607055,bA,-180733827079,-179558737857,B,z],p [c,w,o,i,b0,g,h,b,D,f,ck,M,cF,cG,cM,dt] [1,A,dH,dI,dP,ca,ca,j,bt,dW,63185607055,bA,-120880914460,59852912619,B,z],p [c,w,o,i,b0,g,h,b,D,f,ck,M,dj,cH,cM,dt] [1,A,dH,dI,dP,ca,ca,j,bt,dW,63185607055,bA,1175089222,I,B,z]]
@[reducible] def c11:List FQ.C:=[p [c,d,o,i,b0,g,h,b,D,y,f,W,r,en,bx,g1,bn] [4,b9,17355175428,dS,e7,bX,bX,b4,d5,e9,dG,e5,b8,b5,bf,bf,b7],p [c,d,o,i,b0,g,h,b,D,y,f,W,bR,eo,bx,g2,dr] [4,b9,17355175428,dS,e7,bX,bX,b4,d5,e9,dG,e5,b8,b5,bf,bf,b7],p [c,d,o,i,b0,g,h,b,D,y,f,W,bR,bS,bx,g3,ci] [4,b9,17355175428,dS,e7,bX,bX,b4,d5,e9,dG,e5,b8,b5,bf,bf,b7],p [c,d,o,bP,g,h,b,D,cJ,f,W,cK,cN,t,bS,bx,el] [6,bC,0xeaf464e6c8,1763377515825,1171897981442,1171897981442,bi,390632660472,227857261788,618489904332,102574675396,27010387877,bg,1201680007800,bh,bg,j],p [c,e,bj,g,h,b,ev,cJ,f,W,du,ch,cO,cm,bw,cP,di] [27,5065525677473,596808710398,d4,d4,d1,4578154406117,3662128136232,0xad33ef5e0ff,-710311942134,d8,2274345833787,d7,cV,1266496591563,320881881186,-4848085922139],p [c,bl,i,g,h,b,b3,f,W,du,cO,cm,bw,cP,cF,cG,g4] [6,bB,bY,N,N,bi,bE,dY,dD,bg,j,bh,1263342715097,71307084708,-146292709572,bJ,981899028083],p [c,o,bj,g,h,b,bQ,f,W,cK,cO,cm,cP,cF,cG,g5,g6] [30,7424991767460,178386557019,2138974850732,2138974850732,e0,8138062524960,713070757440,1923452017060,9742353085631,bs,dJ,356535423540,-731463547860,1795587378570,e4,918927609480],p [c,e,bj,g,h,b,ev,cJ,bb,f,W,du,cO,cm,bw,cP,cH] [27,5065525677473,596808710398,d4,d4,d1,4578154406117,3662128136232,2573740088352,0xad33ef5e0ff,-710311942134,d8,d7,cV,1266496591563,320881881186,2274345833787],p [c,d,b,g7,f,M,t,r,q,V,l,x,dq,U,es,g8] [1,I,j,J,dZ,J,1372177982742,A,B,cn,z,687187126891,dO,bc,792112301127,J],p [c,d,b0,b,ew,M,t,V,r,q,l,x,ey,g9,em,dq] [2,bJ,5976,bF,bc,520843544321,1702668864890,-186768440624,cu,cA,ct,1396068205145,bc,520843550297,1584224602254,2647605642263],p [c,d,o,e,b,bV,cQ,t,V,r,q,l,x,bW,ga,br] [2,bJ,0xfca38297bc,0xf28963bcb2,bF,bc,J,1702668870866,-186768440624,cu,cA,ct,1916911755442,bc,J,0xf796731e8d],p [c,d,e,b0,b,ew,y,M,V,r,q,l,x,ey,et,bT] [8,dQ,6336898409016,542537501668,db,b1,611297904984,-1627612504988,972785209199,dN,31692037648,dM,8752722025088,b1,cU,6879435886780],p [c,d,b,bV,ez,cQ,t,V,r,q,l,x,bW,eu,gb,dn] [3,cy,cs,d6,J,1562530641927,2033159758990,dE,cx,co,cw,2875367628681,d6,4482,dc,1334649813245],p [c,d,bm,b,bV,ez,cQ,t,V,r,q,l,x,bW,gc,dn] [3,cy,813806243532,cs,d6,e8,2376336894423,2575697260654,dE,cx,co,cw,2061561389631,d6,dc,1605918550631]]
@[reducible] def c12:List FQ.C:=[p [c,o,b0,bj,g,h,b,be,D,bb,f,er,cN,ch,eA,eB,bx,gd] [3,108304718010,289167206069,158813894065,242677533742,242677533742,cs,435196759629,416334337375,cy,705501534480,195705406585,cx,958206636087,cw,co,140721843507,35653542354],p [c,o,bj,g,h,b,be,D,bb,f,W,cK,cN,ch,eA,eB,bx,eC] [30,1796118027180,1805999062011,3472728595828,3472728595828,e0,8748558695880,5628873740280,5386762135710,6341944497720,2963347002260,1445971855159,e4,8155924666710,bs,dJ,1407218435070,356535423540],p [c,o,bP,bj,g,h,b,be,D,bb,f,W,cN,ch,gf,cm,eC,bx] [24,2336721919248,4182947160067,518227067845,4031442241854,4031442241854,2205426262752,1599881971680,2703443997216,4309409708568,4173728100672,1170907605136,390632660472,4725084738360,b4,95076112944,db,675860999304],p [c,d,o,e,b,b3,M,t,V,r,q,l,x,gg,gh,gi,bT] [20,3591174757140,8138062524920,36458671085812,1837855218960,4340300013312,d2,0xaf22963f170,2771048961545,325527217060,79230094120,306309203160,19169117554420,dV,cc,cc,40256433537700],p [c,d,o,b,bV,f,cQ,t,V,r,q,l,x,bW,gj,gk,bT] [20,3591174757140,26150458554156,1837855218960,d2,976416529004,d2,0xaf22963f170,2771048961545,325527217060,79230094120,306309203160,18192701025416,d2,cc,cc,40256433537700]]
end _F555_0
private theorem _k0:FQ.allOk 1 _F555_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F555_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F555_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F555_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F555_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F555_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 9 _F555_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 11 _F555_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 13 _F555_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F555_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F555_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F555_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F555_0.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at125:MixRules62 .aux 16 ⟨520843550297,520843550297,-958455877721,373536881248,418575416893,-728731249180,-147306666061,0,179558737857,1000000000010,0,0,-330490888124,91892760948,16276360853,0,3961504706⟩ 15315460158:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6,y9⟩|⟨q2,j1,q6,y9,t2⟩
   ·exact FQ.g13 _k8 0 m9 x1 m7 h.q.hs x7 un ezr erz q5 j2 o7 y9
   ·exact FQ.g13 _k8 1 m9 x1 m7 h.q.hs un ezr erz q5 j2 o7 y9 t2
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩|⟨q2,j1,q6⟩
   ·exact FQ.g13 _k8 2 m9 x0 x1 m7 h.q.hr x7 un ezr erz q5 j2 j1
   ·exact FQ.g13 _k8 3 m9 x0 x1 m7 h.q.hr un ezr erz q5 j2 j1 q6
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k8 4 m9 x0 x1 m7 h.q.hr x7 un ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k8 5 m9 x0 x1 m7 h.q.hr x7 un ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6⟩|⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact False.elim (FQ.f6 _k3 0 m7 ez kwz q5 q0)
    ·rcases h.vCases with q1|⟨q1,j0,j4,j5,o2,w1⟩
     ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact False.elim (FQ.f2 _k1 0 q4 q9 q7)
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g13 _k8 6 m9 x0 x1 h.q.hK x7 j2 q2 q6 q0 q1 q4 q8
         ·exact FQ.g13 _k8 7 m9 x0 m6 m7 x9 u0 x7 ez q5 j2 q6 q4 q8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact FQ.g15 _k10 0 m9 x0 x1 x9 u0 x7 ay j2 q2 q6 q0 q1 q4 j7 q7
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g13 _k8 8 m9 x0 x1 x7 kwz j2 q2 q6 q0 q1 q4 q8
         ·exact FQ.g13 _k8 7 m9 x0 m6 m7 x9 u0 x7 ez q5 j2 q6 q4 q8
       ·exact FQ.g14 _k9 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g14 _k9 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g14 _k9 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g14 _k9 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g14 _k9 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q1 q4 j7 y4
      ·exact FQ.g13 _k8 9 m9 x0 m6 x1 x7 uk q5 j2 q6 q0 q1 q4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      exact FQ.g13 _k8 10 m9 x0 x1 x7 kz q5 j2 q6 q0 q1 w1 ve
   ·exact FQ.g13 _k8 11 m9 x0 m6 x1 x9 u0 uk ez kwz q5 j2 j1 q6
   ·exact FQ.g13 _k8 12 m9 x0 m6 x1 x9 u0 x7 uk ez kwz j2 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·obtain ⟨q2,j1⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·exact FQ.g14 _k9 1 x0 m8 x9 u0 x7 un uv uk cm hg ie j2 j1 q0
   ·exact FQ.g15 _k10 1 x0 m5 m7 h.q.ha x9 u0 x7 av cm hg ie q5 j2 j1 q0
  ·rcases h.far1 hg more q5 with q2|q2
   ·obtain ⟨q0,j9,o1⟩:=jointFarOne73 mix q5 (by decide)
    rcases hf with q1|q1
    ·exact FQ.g14 _k9 2 x0 m7 m8 x9 u0 x7 um cm hg ie q5 j2 o1 q1
    ·exact FQ.g15 _k10 2 x0 m5 m7 h.q.ha x9 u0 x7 av cm hg ie q5 j2 o1 q1
   ·rcases h.bucket hg with q0|⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9⟩
    ·exact False.elim (FQ.f1 _k0 0 q2 q0)
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k9 3 x0 m5 x1 x9 u0 x7 um uv gr q5 j2 q2 j9 j4
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k9 4 x0 m5 x1 x9 u0 x7 um uv gr q5 j2 q0 j9 j4
    ·rcases hf with q1|q1
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g14 _k9 5 x0 m7 m8 x9 u0 x7 um ie q5 j2 q0 j9 q1 y3
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g15 _k10 3 x0 m5 m7 h.q.ha x9 u0 x7 av ie q5 j2 q0 j9 q1 y3
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases hf with q0|q0
    ·exact FQ.g14 _k9 6 m7 m8 x9 u0 x7 um cm hg ie q5 y6 j1 q6 q0
    ·exact FQ.g15 _k10 4 m5 x9 x7 un av cm hg ie ef hw q5 y6 j1 q6 q0
   ·exact FQ.g14 _k9 7 x0 h.q.he.2 x1 x7 uv cm ie gr her hw y6 q2 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k9 8 x0 x1 m8 x7 uv cm ie gr her hw q5 y6 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k9 9 x0 x1 m8 x7 uv cm ie gr her hw q5 j2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m7:=h.q.hv.1;have m9:=h.q.hc;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q3|q3
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q3 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g16 _k11 0 m9 m5 m7 h.q.ha x9 u0 x7 av hg ie hk hL wax1 q2 q1 j0
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g15 _k10 5 m9 h.q.he.2 m7 x9 u0 x7 um hg ie hk hL wax1 q2 q1 j0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k11 1 m9 m5 m7 h.q.ha x9 u0 x7 av hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g15 _k10 6 m9 h.q.he.2 m7 x9 u0 x7 um hg ie hk wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k11 2 m9 m5 m7 h.q.ha x9 u0 x7 av hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     rcases step53 w (5) with q4|q4
     ·rcases h.vCases with q9|⟨q9,j7,y4,o0,w3,t9⟩
      ·exact FQ.g15 _k10 7 m9 h.q.hi x7 um hg ie hk wax1 wax3 q2 q1 j5 q4 q9
      ·have vr:=hv q9
       exact FQ.g15 _k10 8 m9 h.q.hv.2 x7 hg ie hk hs wax0 wax1 wax3 q0 j5 q9 t9
     ·rcases step53 k (1) with q9|q9
      ·exact False.elim (FQ.f5 _k2 0 m7 h.q.hv.2 x9 u0 q4 q9)
      ·exact FQ.g14 _k9 10 m9 m7 x9 u0 x7 um ie hk q3 wax1 wax3 j5 q4 q9
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g16 _k11 3 m9 m5 h.q.hr x9 u0 x7 av ur ie hk rv lmu q3 wax2 q2 j4
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g14 _k9 11 m9 m5 h.q.hs x9 u0 x7 uk ur hk rv q3 wax0 wax2 j4
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k12 0 m5 h.q.ha h.q.hs x9 u0 x7 un av cm ie hs lmu2 q3 y2 y q2 q0
    ·exact FQ.g17 _k12 1 m5 h.q.hs x9 u0 x7 un av cm ie hk rv lmu2 q3 y2 y q2 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k12 2 m5 h.q.hr h.q.hs x9 u0 x7 un av cm ie hk lmu q3 y2 y q2 q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact False.elim (FQ.f1 _k0 0 q3 q1)
     ·exact FQ.g16 _k11 4 h.q.hi h.q.hs x9 u0 x7 re ur ie hk lmu2 q3 y2 y q2 q0 j0
     ·rcases nearDiv53 nuq2 with q4|⟨q4,y1⟩
      ·exact FQ.g16 _k11 5 h.q.he.2 m7 x9 u0 x7 um ie hk lmu2 y2 y q2 q0 q1 j0 q4
      ·exact FQ.g16 _k11 6 m5 h.q.hs x9 u0 x7 uk ie hk rv y2 y q0 q1 j0 q4 y1
     ·exact FQ.g16 _k11 7 h.q.hi h.q.hs x9 u0 x7 re ur cm ie hk lmu2 y2 y q2 q0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x3:=h.q.ha;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have paired:=mainBands73 (by decide) (one q3) (mainY q3) (mainY q3)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k5 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k5 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    exact FQ.g15 _k10 9 m9 m7 x3 x9 u0 x7 av hg ie hw high.eq wax0 wax1 wax2 q6
   ·obtain ⟨q2,j1⟩:=mixCell
    exact FQ.g15 _k10 10 m9 x0 m5 m7 x3 x9 u0 x7 av hg ie high.eq wax0 wax1 j1
   ·obtain ⟨q2,j1,q6,y9⟩:=mixCell
    exact FQ.g15 _k10 11 m9 m5 m7 x3 x9 u0 x7 av hg ie high.eq wax0 wax1 wax3 y9
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·exact False.elim (FQ.f8 _k5 2 m7 m8 x3 x9 u0 hg high.eq wax0 q1)
     ·rcases step53 i (0) with q4|q4
      ·exact False.elim (FQ.f9 _k6 0 m6 m7 x3 x9 hg la high.eq wax0 q0 q4)
      ·exact FQ.g15 _k10 12 m9 x0 m8 x3 x7 av ie high.eq q3 wax0 wax2 q6 q1 q4
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases h.highCash64 high with ⟨q4,y1⟩|q4|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exact False.elim (FQ.f2 _k1 0 q1 q4 q9)
       ·rcases step53 k (10) with q7|q7
        ·exact FQ.g14 _k9 12 m9 x0 m7 x9 u0 x7 ie q3 wax0 wax2 q6 q0 q1 q7
        ·rcases h.vCases with q8|⟨q8,t0,o6,t8,t3,w4⟩
         ·exact FQ.g14 _k9 13 m9 x0 m5 x1 x7 q3 wax0 wax2 q6 q0 q1 q7 q8
         ·exact False.elim (FQ.f1 _k0 1 q4 t3)
      ·exact FQ.g15 _k10 13 m9 x0 m5 x1 x7 ie high.eq q3 wax0 wax2 q6 q0 q1 q4
      ·exact FQ.g15 _k10 14 m9 x0 m5 m7 x9 u0 x7 hg ie high.eq wax0 wax2 q6 q1 y1
      ·exact FQ.g15 _k10 15 m9 x0 x1 m7 x9 u0 x7 hg high.eq wax0 wax2 q6 q0 q1 y3
     ·exact FQ.g15 _k10 16 m9 x0 m5 m7 x9 u0 x7 um hg ie high.eq wax0 wax2 q6 j4
   ·obtain ⟨q2,j1,q6,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 p (65) with q9|q9
       ·rcases h.cash67 with q7|⟨q7,t1⟩
        ·exact False.elim (FQ.f1 _k0 1 q1 q7)
        ·rcases step53 k (13) with q8|q8
         ·exact False.elim (FQ.f11 _k7 0 m7 ie lm high.eq high.w5 q3 wax0 q1 q4 q9 t1 q8)
         ·exact FQ.g17 _k12 3 m9 m5 x1 x7 um high.eq q3 wax0 wax1 wax2 q6 q0 q4 q9 t1 q8
       ·rcases step53 k (13) with q7|q7
        ·rcases h.cash67 with q8|⟨q8,t0⟩
         ·exact False.elim (FQ.f1 _k0 1 q1 q8)
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k5 3 m7 ie lm high.eq q3 wax0 q7 j3)
          ·rcases splitGap53 h.q.hp (by decide) (5) with j8|j8
           ·exact False.elim (FQ.f8 _k5 4 m6 m7 m8 av hg lm q1 q4 j8)
           ·exact FQ.g14 _k9 14 m9 x7 um high.w5 q3 wax0 wax1 wax2 q6 q0 q7 j3 j8
        ·rcases step53 r (12) with q8|q8
         ·exact False.elim (FQ.f8 _k5 5 m7 av hg high.eq wax0 q1 q4 q7 q8)
         ·exact FQ.g14 _k9 15 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 q7 q8
      ·rcases h.cash67 with q9|⟨q9,j7⟩
       ·exact False.elim (FQ.f1 _k0 1 q1 q9)
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·rcases step53 r (10) with q8|q8
         ·exact False.elim (FQ.f6 _k3 1 m7 m8 x3 hg ie lm q8)
         ·rcases h.uCases with j3|⟨j3,t7,t4,w0,w6⟩
          ·rcases step53 p (82) with j8|j8
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k4 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
              ·exact FQ.g16 _k11 8 m9 x7 ay ie high.eq q3 wax1 wax2 q2 q6 q0 q8 j3 y0 y8
              ·exact False.elim (FQ.f7 _k4 1 m6 m7 m8 ya hg lm q7 y8)
            ·exact FQ.g14 _k9 16 m9 x1 x7 q3 wax1 wax2 q2 q6 q0 q7 q8 j3 j6
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k4 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
              ·exact FQ.g16 _k11 8 m9 x7 ay ie high.eq q3 wax1 wax2 q2 q6 q0 q8 j3 y0 y8
              ·exact False.elim (FQ.f7 _k4 1 m6 m7 m8 ya hg lm q7 y8)
            ·exact FQ.g14 _k9 16 m9 x1 x7 q3 wax1 wax2 q2 q6 q0 q7 q8 j3 j6
          ·exact False.elim (FQ.f6 _k3 2 m6 m7 m8 hg lm q7 t4)
        ·rcases h.uCases with q8|⟨q8,t0,o6,t8,t3⟩
         ·rcases step53 k (13) with j3|j3
          ·exact FQ.g14 _k9 17 m9 m7 x7 ie high.w5 q3 wax0 wax1 wax2 q6 q7 q8 j3
          ·exact FQ.g14 _k9 18 m9 m5 x1 x7 q3 wax0 wax1 wax2 q6 q0 q7 q8 j3
         ·rcases step53 p (49) with j3|j3
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k6 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k4 2 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g14 _k9 19 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 j8 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k2 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g14 _k9 15 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 j8 j6
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k6 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k4 2 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g14 _k9 19 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 j8 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k2 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g14 _k9 15 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 j8 j6
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·rcases step53 r (10) with q9|q9
       ·exact False.elim (FQ.f7 _k4 3 m7 m8 x3 hg lm high.eq j0 q9)
       ·exact FQ.g16 _k11 9 m9 x3 x7 ut high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q4 q9
      ·exact FQ.g16 _k11 10 m9 m5 x1 x7 ut high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact False.elim (FQ.f8 _k5 6 m6 lm high.eq q3 wax0 q0 j0 q4)
      ·exact FQ.g16 _k11 11 m9 x1 x3 x7 ut hg high.eq wax0 wax1 wax2 q6 q0 q1 j4 q4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k5 7 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k4 4 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k5 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g16 _k11 12 m9 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g17 _k12 4 m9 m5 x7 ut ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k3 3 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k4 5 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g16 _k11 13 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g15 _k10 17 m9 x7 ut high.w5 q3 wax1 wax2 q2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g15 _k10 18 m9 m5 x1 x7 ut high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k5 7 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k4 4 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k5 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g16 _k11 12 m9 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g17 _k12 4 m9 m5 x7 ut ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k3 3 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k4 5 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g16 _k11 13 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g15 _k10 17 m9 x7 ut high.w5 q3 wax1 wax2 q2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g15 _k10 18 m9 m5 x1 x7 ut high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
    ·exact FQ.g15 _k10 19 m9 x1 x7 ie high.eq high.w2 q3 wax0 wax1 wax2 q6 q0 j9 o3
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g15 _k10 20 m9 x0 x1 x7 uv av ie lm high.eq high.w2 q3 wax0 y7 j1
    ·obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g15 _k10 21 m9 x0 x1 x7 uv av ie lm high.eq high.w2 q3 wax1 ge8 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k10 22 x0 m5 m7 x3 x9 u0 x7 av ie lm high.eq q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k10 23 x0 m5 m7 x3 x9 u0 x7 av ie lm high.eq q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k10 24 x0 m5 m7 x3 x9 u0 x7 av ie lm high.eq q3 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gS:=m 4 (a (s v3 v4) v7)
def gT:=a (a (a (a (a (a (a (m 3592193596 (s v0 v1)) (m 3592193596 v1)) (m (-9999999700) v2)) (m 2576237525 v3)) (m 2886862715 (s v4 v5))) (m (-5025968972) v6)) (m (-1015955791) (s v7 v5))) (m 1238394327 v8)
def gU:=m 2 (k 16)
def gV:=m (-4) (k 16)
def gW:=m 6 (k 16)
def gX:=s (m 4 v9) (m 2 (a v4 v0))
def gY:=s (a (m 3 v6) v2) (m 2 v0)
def gZ:=m 3 (k 16)
def h0:=s v4 v6
def h1:=m 4 (a (s v4 v7) v5)
def h2:=m (-6) (k 16)
def h3:=m 2 (k 5)
def h4:=s v1 v2
def h5:=a z0 z1
def h6:=s (a (a (s (m 2 v4) v7) z1) v6) v14
def h7:=m 4 (s (s (a v14 (m 2 v9)) v7) v4)
def ej:=L gU v0
def ek:=E v0 (k 16)
def dS:=L (k 2) v0
def ds:=L v0 z0
def g7:=L (k 2) v1
def gj:=L (s v1 (m 2 v0)) (m 4 z0)
def bz:=L v0 z1
def g:=L z0 v1
def cW:=L (a v2 v1) z1
def gK:=L (m 3 v3) (s (a (m 2 v4) (m 3 v2)) (m 4 v1))
def el:=L (s v4 v0) (m 2 (k 3))
def ew:=L (a (k 5) z1) v3
def eE:=L (k 16) v0
def eP:=E v1 (s (a (m 2 v0) v2) v3)
def eQ:=E (m 4 (a (s v4 v3) v1)) gW
def eS:=L (k 3) v2
def eW:=L (a (k 13) z1) v4
def dN:=L v3 (k 12)
def d:=L z0 v0
def f6:=L (a (a v1 v2) v0) z1
def f8:=L z0 (a (a v3 v4) v2)
def fb:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def ff:=L (s v5 v1) (m 2 z1)
def ca:=L (a v1 v0) z1
def b4:=L z0 v2
def bH:=L (k 16) v3
def fz:=L (a v1 v0) v4
def fG:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def fJ:=L v5 (k 10)
def fP:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def fW:=L (s v4 v0) h3
def g0:=L (k 3) v5
def eb:=L h4 v1
def g1:=E v4 (s (a (m 2 v3) v1) v5)
def g2:=L (s (a (a (s (m 2 v5) v4) z1) v0) v1) z0
def g3:=L (m 2 h5) h4
def g4:=L v4 (k 22)
def g5:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def g6:=E v4 z1
def dt:=E v5 z1
def g8:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def g9:=L (a v0 v1) v2
def ga:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def gb:=E v1 z1
def gc:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def gd:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gf:=E v5 (s (a (m 2 v1) v2) v0)
def gg:=E v1 (k 16)
def gh:=E (m 4 (a (s v6 v0) v5)) gW
def gi:=L (s v0 v4) h3
def gk:=L (a (k 10) z1) v0
def ec:=L v6 (k 13)
def gl:=L v3 z0
def gm:=L (s v3 v4) v3
def ed:=L (k 16) v5
def gn:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def du:=L (s v6 v0) h3
def go:=L (m 2 h5) (s v3 v4)
def gp:=L (a v4 v0) v5
def gq:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def gr:=L (m 2 (a (k 5) z1)) (s v6 v5)
def gs:=L (m 2 (a z1 z1)) h4
def gu:=L v6 (k 12)
def gv:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def gw:=E v6 (s (a (m 2 v3) v2) v4)
def gx:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def gy:=L v4 (k 10)
def gz:=L (s v2 v3) v2
def ee:=L (k 16) v4
def gA:=L (a v1 v0) v5
def gB:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def gC:=L (m 2 h5) (s v2 v3)
def gD:=L v6 (k 11)
def dv:=L (a v1 v0) v2
def dw:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def dx:=E v6 (s (a (m 2 v4) v5) v3)
def dy:=E v4 (k 16)
def gE:=L (a (k 22) z1) v6
def r:=L v2 z0
def gF:=L (a v1 v2) z1
def gG:=E v4 (s (a (m 2 v3) v5) v6)
def gH:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def bA:=E v2 z1
def cX:=L z0 v3
def dz:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dA:=L (k 16) v6
def ef:=L (a v7 z1) v5
def dB:=E v5 (s (a (m 2 v6) v2) v7)
def gI:=E h1 (m 0 (k 16))
def gJ:=E h1 (m 1 (k 16))
def gL:=E h1 (m 5 (k 16))
def gM:=L v4 (k 9)
def eg:=E (m 4 (a (s v7 v3) v6)) gW
def eh:=L v7 (k 13)
def gN:=L (a v1 (m 3 v3)) v4
def gO:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v4 v2)) v0)
def ei:=L (k 2) v7
def gP:=L (s v7 (m 2 v3)) (m 4 z0)
def gQ:=L (a v0 (m 3 v1)) v2
def gR:=E v4 (s (a (m 2 v3) v2) v5)
def em:=E (m 4 (a (s v6 v5) v4)) gW
def en:=L (s v7 (m 2 v1)) (m 4 z0)
def eo:=L (a (k 13) z1) v6
def ep:=L v5 (k 12)
def er:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def es:=E v5 (s (a (m 2 v2) v3) v1)
def et:=E v2 (k 16)
def eu:=E (m 4 (a (s v6 v1) v5)) gW
def cK:=L v7 z0
def ev:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def dE:=L v1 (a z1 h4)
def dF:=L (a v3 v0) v4
def dG:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def dH:=E v7 (s (a (m 2 v6) v1) v5)
def ey:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def ez:=L h4 (m 2 z0)
def eA:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def eB:=E v6 (s (a (m 2 v4) v2) v8)
def eC:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 16))
def eD:=L (s v8 v0) h3
def eF:=E v6 (k 16)
def eG:=E (m 4 (a (s v8 v5) v7)) gW
def eH:=L (m 2 (a (k 5) z1)) (s v5 v4)
def eI:=L v8 (k 13)
def eJ:=L h4 (m 2 z1)
def eK:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def eL:=L (k 2) v8
def eM:=L (s v8 (m 2 v9)) (m 4 z0)
def eN:=L v10 (k 65)
def eO:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def b2:=T (a (a (a (a gT (m 633772968 v9)) (m 112256041 v10)) (m 27322006 v11)) (m 105628828 v12)) z0
def e:=L z0 v8
def cm:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b9:=L z0 v9
def z:=L z0 v5
def bR:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bS:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dI:=E (a (s v3 v4) v7) z0
def b:=L z0 v10
def B:=L z0 v11
def eR:=L z0 v12
def J:=L (k 16) v9
def bT:=L h2 v12
def b6:=L (n (k 16)) v10
def bU:=L z0 v4
def cL:=L v6 v4
def bt:=E gS (k 16)
def dJ:=L gV v11
def x:=L gV v12
def dK:=E gS gU
def eT:=L (m (-8) (k 16)) v11
def dL:=L gZ gS
def eU:=L (m (-12) (k 16)) v11
def eV:=L (n v0) v3
def bl:=L (m 3 gS) v11
def cM:=E gS (n (k 16))
def cN:=L (m 2 (a z1 z1)) h0
def M:=L v5 z0
def bV:=L v6 z1
def h:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def da:=L (a (a v6 v0) v2) z1
def cn:=L gS (n (k 16))
def eX:=L h5 v7
def db:=L z0 (a (a v3 v7) v0)
def co:=L v5 (a v3 v0)
def eY:=L z1 v5
def eZ:=L (k 4) (s (m 2 v3) v7)
def dM:=E v6 z0
def f0:=L z0 v7
def dc:=L (m 2 v2) (a v3 v0)
def f1:=L v2 (a v3 v7)
def U:=L (a v2 v5) z1
def f2:=L gS (m (-2) (k 16))
def f3:=L (a h2 (m 0 gS)) v12
def f4:=L (a (s v13 (m 2 v7)) z1) v3
def f5:=L (a v4 (m 2 v7)) (m 2 v13)
def c:=T (a (a (a (a (a (a gT (m 6896875887 v6)) (m (-2279354613) v9)) (m 633772968 v10)) (m 112256041 v11)) (m 27322006 v12)) (m 105628828 v13)) z0
def D:=L (n (k 16)) v11
def ba:=L (a v0 v2) z1
def bb:=L (s v9 (k 16)) v8
def f:=L (a v0 v2) v6
def dO:=L (a (m (-12) (k 16)) (m 3 gS)) v12
def dP:=L (a h2 (m 0 gS)) v13
def cO:=L (s (m 2 v9) v0) v4
def bu:=L (m (-12) (k 16)) v12
def q:=L h2 v13
def cp:=L v9 v4
def cq:=L gU v9
def dd:=E v8 v9
def bW:=E v9 gZ
def bX:=L (m 2 v9) (m 3 v8)
def de:=L (m 4 (k 16)) v9
def cP:=L (m 4 (k 16)) v8
def dQ:=L gU gS
def df:=L (s (m 3 gS) (m 15 (k 16))) v12
def dg:=L (a (k 16) v6) v4
def dh:=L v7 v4
def f7:=L (m 5 (k 16)) gS
def dR:=L (m 7 (k 16)) gS
def bv:=L v5 z1
def b3:=E v3 (s v4 v7)
def w:=E v9 (k 16)
def bE:=L gU v11
def bF:=L (m 9 (k 16)) v12
def bY:=L gZ v13
def di:=L (m 2 (a (k 3) z1)) h0
def f9:=L v3 (k 2)
def I:=L z0 v6
def fa:=L (a (k 2) z1) v3
def dj:=L (m 2 v5) (a v4 v0)
def cr:=L (m 2 v2) v4
def fc:=L (m 4 (k 16)) v11
def dT:=L (m 15 (k 16)) v13
def bw:=E gS (m 5 (k 16))
def bx:=L (m 0 (k 16)) v12
def bm:=L (m (-2) (k 16)) v13
def bn:=L (m 2 (a (k 5) z1)) h0
def fd:=L v3 (k 10)
def fe:=L (a (k 10) z1) v3
def cs:=L (m 5 v7) (a (a (s (a (m 4 v9) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b0:=E gS gW
def dk:=L v3 (k 13)
def dl:=L h5 v6
def bZ:=L (a (k 13) z1) v3
def dm:=L (a (k 12) z1) v4
def dU:=L h0 h3
def dn:=L (a (k 10) z1) v4
def fg:=L v13 (a z1 (s v13 v14))
def fh:=L v3 (s v13 (m 2 v7))
def fi:=L (s v13 v14) (m 2 z0)
def N:=L (a v2 (m 3 v5)) v14
def fj:=L gS z0
def cQ:=L (a (m 2 v9) v14) (a v7 v4)
def bh:=L z0 v14
def fk:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dV:=L (m (-5) (k 16)) v12
def bG:=L gX v14
def fl:=L v14 (k 16)
def dW:=L gU v12
def fm:=L v14 gU
def dp:=L (m 0 (k 16)) v13
def fo:=L v14 gZ
def fp:=L h0 (m 2 (k 3))
def fq:=L v7 (k 5)
def fr:=L (a v4 z1) v7
def V:=E v7 (s (a (m 2 v9) v14) v4)
def fs:=L (m (-9) (k 16)) v12
def ft:=E gS gZ
def fu:=E gS (m 4 (k 16))
def cR:=L (m (-3) (k 16)) v12
def fv:=L (a (k 9) z1) v3
def dX:=L h5 v0
def fw:=L v14 z1
def fx:=L (k 2) v14
def dY:=L h6 gY
def dZ:=E v14 z1
def fy:=L (k 3) v14
def cb:=L (m 2 v5) v14
def cc:=L v14 z0
def e0:=L gY z1
def fA:=L h0 (m 2 (k 6))
def fB:=L (m 2 (a (k 6) z1)) h0
def dq:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v14 v0)) v6)
def ct:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fC:=L (m (-8) (k 16)) v12
def fD:=L (m 8 (k 16)) gS
def fE:=E v9 gU
def dr:=L gV v13
def bI:=L h7 v15
def fF:=L v15 (k 16)
def fH:=L v15 gU
def fI:=L v15 gZ
def e1:=L (a v6 v5) (a v4 v0)
def cS:=L (s v15 (k 16)) v11
def cT:=L (s v14 (k 16)) v11
def cd:=L (a gV (m 2 v14)) v13
def bJ:=L (a (m (-3) (k 16)) (m 3 v15)) v12
def ce:=L gX v15
def e2:=L v14 (s (m 4 v9) (k 16))
def cU:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def e3:=L (m 4 v9) v11
def e4:=L (m 4 v9) v14
def fK:=L (k 2) v4
def fL:=L v14 (a z1 (s v14 v15))
def fM:=L (s v14 v15) (m 2 z0)
def e5:=L (m 2 v5) v15
def e6:=L v15 z0
def fN:=L gY h6
def cV:=E v7 (s (a (m 2 v9) v15) v4)
def fO:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def e7:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v15 v0)) v6)
def fQ:=L (a (k 11) z1) v4
def fR:=L (a (k 22) z1) v7
def e8:=L (a gV (m 2 v15)) v13
def e9:=L (a (m (-3) (k 16)) (m 3 v16)) v12
def fS:=L h7 v16
def ea:=L gX v16
def fT:=L (a gV (m 2 v16)) v13
def fU:=L (s v15 (m 2 v5)) (m 4 z0)
def fV:=L v16 (k 65)
def fX:=L (s (a (a (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 4 v15)) (m 10 v5)) (m 48 v0)) (k 28)) v16
def fY:=L (s (s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v16
def fZ:=L v16 (k 71)
def i:Int:=109288024
def j:Int:=2535091872
def l:Int:=422515312
def o:Int:=449024164
def t:Int:=4953577308
def y:Int:=7483627696
def A:Int:=14368773264
def W:Int:=36221174224
def b1:Int:=4789591088
def b5:Int:=633772968
def b7:Int:=1197397772
def b8:Int:=3741813848
def bc:Int:=12675459360
def bd:Int:=2112576560
def be:Int:=2245120820
def bf:Int:=24767886540
def bg:Int:=546440120
def bi:=-181441981
def bj:=-2576237525
def bk:Int:=5229399487
def bo:Int:=105628828
def bp:Int:=112256041
def bq:Int:=27322006
def br:Int:=39999998800
def bs:Int:=7483627660
def bB:Int:=1238394327
def bC:Int:=14368774384
def bD:Int:=18709069240
def bK:Int:=1267545936
def bL:Int:=1870906924
def bM:Int:=327864072
def bN:Int:=36819650752
def bO:Int:=36819656352
def bP:Int:=598487548
def bQ:Int:=7728712575
def cf:Int:=1015955791
def cg:Int:=12273218784
def ch:Int:=163932036
def ci:Int:=1748525072
def cj:Int:=2301228522
def ck:Int:=3168864840
def cl:Int:=9055293556
def cu:Int:=1347072492
def cv:Int:=136610030
def cw:Int:=14860731924
def cx:Int:=14967255392
def cy:Int:=18295646352
def cz:Int:=18524010000
def cA:Int:=20103875888
def cB:Int:=2576237525
def cC:Int:=28052220444
def cD:Int:=3778824576
def cE:Int:=3802637808
def cF:Int:=528144140
def cG:Int:=561280205
def cH:Int:=6191971635
def cI:Int:=673536246
def cJ:Int:=7605275616
def cY:=-36819656352
def cZ:Int:=103876488
def d0:Int:=1197397501
def d1:Int:=14967255356
def d2:Int:=1534152348
def d3:Int:=1870906915
def d4:Int:=2142104196
def d5:Int:=21852402044
def d6:Int:=2558998643
def d7:Int:=37854964980
def d8:Int:=5631226136
def d9:Int:=9117418452
def dC:=-168160465
def dD:Int:=199999994000
@[reducible] def c0:List FQ.C:=[p [ej,ek] [1,1],p [dS,ds] [1,1],p [ds,dS] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ds,g7,gj] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [bz,g,cW,gK,el,ew] [2,7,3,1,2,3],p [eE,eP,eQ,eS,eW,dN] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [d,f6,f8,fb,ff] [4,4,4,1,4],p [d,ca,b4,bH,fz,fG,fJ] [3,2,3,4,1,1,6],p [bz,g,cW,bH,fP,fW,g0] [5,3,3,4,1,6,3],p [d,eb,bH,g1,g2,g3,g4] [1,1,4,-2,1,1,3],p [bz,g,g5,g6,dt,g8] [2,1,1,-3,1,1],p [g9,ga,gb,dt,gc] [1,1,-5,1,1]]
@[reducible] def c4:List FQ.C:=[p [gd,gf,gg,gh,gi,gk,ec,gl] [4,12,8,-3,4,4,12,12],p [bz,g,cW,gm,ed,gn,du,go] [5,3,3,3,4,1,6,3],p [d,eb,bH,gp,gq,gr,gs,gu] [3,3,4,3,1,2,3,8],p [d,ca,b4,bH,gv,gw,gx,gy] [3,3,5,6,1,-1,1,9],p [d,ca,gz,ee,gA,gB,gC,gD] [3,2,3,4,1,1,3,6],p [d,dv,dw,dx,dy,gE,dN,r] [3,3,1,3,2,3,3,2],p [bz,gF,bH,gG,gH,bA,dt,du] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [d,ca,b4,cX,dz,dA,ef,dB,gI] [14,6,1,2,2,2,5,-1,1],p [d,ca,b4,cX,dz,dA,ef,dB,gJ] [14,6,1,2,2,2,5,-1,1],p [d,ca,b4,cX,dz,dA,dB,gL,gM] [56,24,4,8,8,8,-4,-1,20],p [d,dv,dw,dx,dy,eg,eh,r] [12,12,4,12,8,-3,12,8],p [bz,g,cW,gN,ed,gO,ei,gP,du] [10,12,6,6,8,2,9,9,12],p [d,gQ,bH,gR,em,ei,en,eo,ep] [4,4,8,-4,1,6,6,4,8],p [bz,er,es,et,eu,cK,ev,ec] [14,4,12,8,-3,6,6,12],p [d,dE,dF,dG,dH,ey,ez] [3,1,3,1,2,2,1]]
@[reducible] def c6:List FQ.C:=[p [bz,g,b4,cX,ee,eA,eB,eC,eD,cK] [8,8,4,4,12,2,-6,1,10,8],p [d,dE,dF,dG,dH,eF,eG,eH,eI,eJ] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [d,dv,dw,dx,eK,dy,eg,eL,eM,eN,eO,eh] [292,292,92,316,80,584,-139,8,40,8,8,236]]
@[reducible] def c8:List FQ.C:=[p [b2,e,d,b4,cm,b9,z,bR,bS,dI,b,B,eR] [5,cH,1400,259691220,437131268,ck,10228797156,9791665888,15338178972,-11132662553,cG,cv,cF],p [b2,e,d,b4,cm,z,bR,bS,dI,b,B,J,bT] [5,cH,1400,259691220,437131268,10228797156,9791665888,15338178972,-11132662553,cG,cv,ck,cF],p [b2,e,b6,d,bU,b9,cL,z,bR,bS,bt,dJ,x] [4,t,o,1120,ci,j,cZ,cD,d8,A,bj,i,l],p [b2,e,b6,d,bU,cL,z,bR,bS,bt,dJ,J,bT] [4,t,o,1120,ci,cZ,cD,d8,A,bj,i,j,l],p [b2,e,b6,d,bU,b9,cL,z,bR,bS,dK,eT,bT] [4,t,o,1120,ci,j,cZ,cD,d8,A,bj,i,l],p [b2,e,b6,d,bU,b9,cL,z,bR,bS,dL,eU,bT] [4,t,o,1120,ci,j,cZ,cD,d8,A,cB,i,l],p [b2,e,b6,d,eV,b9,bl,cM,x,r,cN,M,cK] [4,t,o,12620249312,ci,j,i,-2466970329,l,br,cA,y,12620248192],p [b2,e,b6,bV,b4,g,h,b9,da,cn,bl,x,M,eX] [4,t,o,1694048832,22114630176,10926200480,10926200480,j,18409827056,d6,i,l,y,18409828176],p [b2,e,b6,d,b9,db,bl,cM,x,r,cN,M,cK] [4,t,o,12620249312,j,ci,i,-2466970329,l,br,cA,y,A],p [b2,e,b6,bV,d,b9,co,cn,bl,x,r,cN,eY] [4,t,o,12620248192,1120,j,A,688091719,i,l,br,y,6885145568],p [b2,e,b6,d,b9,bl,cM,x,bA,eZ,M,dM,f0] [4,t,o,bC,j,i,d6,l,br,10926200480,y,cA,18409828176],p [b2,e,b6,d,b9,dc,cn,bl,x,bA,M,dM,f1] [4,t,o,1120,j,A,d6,i,l,cD,y,cA,y],p [b2,e,b6,d,U,co,da,dc,db,cn,bl,J,bT] [12,cw,cu,37860747936,6125831776,16325051312,60311627664,26781268480,22450883088,7676995929,bM,cJ,bK],p [b2,e,b6,d,b9,U,co,da,dc,db,bl,f2,f3] [12,cw,cu,37860747936,cJ,6125831776,16325051312,60311627664,26781268480,22450883088,bM,7676995929,bK]]
@[reducible] def c9:List FQ.C:=[p [b2,e,b6,bV,d,g,h,b9,cn,bl,x,r,M,f4,f5] [4,t,o,cA,1120,b1,b1,j,5627303339,i,l,20841634448,y,24546437568,cg],p [c,D,d,ba,g,h,b,U,co,bb,J,f,dO,dP,cO] [1,bp,4345645696,5033737144,688091719,688091719,b5,342988765,1527918159,bB,4077037000,d3,bq,bo,d6],p [c,D,ba,g,h,b,z,U,bb,J,f,bt,bu,q,cO] [4,o,4789590004,b1,b1,j,1084789088,8568416784,t,20382596424,bs,bi,i,l,cg],p [c,D,d,ba,g,h,b,U,f,cp,bt,bu,cq,dd,q] [4,o,13358007872,5874379092,b1,b1,j,y,bs,cg,bi,i,8109377640,-4953577308,l],p [c,D,d,ba,g,h,b,U,f,cp,bt,bu,bW,bX,q] [4,o,13358007872,5874379092,b1,b1,j,y,bs,cg,bi,i,-6458185204,1651192436,l],p [c,D,ba,g,h,b,z,U,f,bt,bu,de,cP,cO,q] [4,o,4789590004,b1,b1,j,1084789088,8568416784,bs,bi,i,15429019116,t,cg,l],p [c,d,ba,g,h,b,U,bb,J,f,dQ,df,B,q,cO] [4,1084789088,5874379092,b1,b1,j,y,t,20382596424,bs,509306053,i,o,l,cg],p [c,D,d,ba,b,U,bb,f,cp,dg,dh,df,dL,q] [4,o,46885145488,21712956892,j,y,t,10803414212,4163841144,3319786552,A,i,2904101597,l],p [c,D,d,ba,b,U,bb,f,cp,dg,dh,f7,x,q] [4,o,46885145488,21712956892,j,y,t,10803414212,4163841144,3319786552,A,cB,i,l],p [c,D,d,ba,b,U,bb,f,cp,dg,dh,dR,bu,q] [4,o,46885145488,21712956892,j,y,t,10803414212,4163841144,3319786552,A,cB,i,l],p [c,e,b4,g,h,b,bv,f,b3,w,bE,bF,bY,di,f9] [2,2476788654,24153665453,7334007435,7334007435,bK,b8,14817635113,-5302095853,4558709226,224512082,54644012,211257656,11075821283,14817635673],p [c,e,I,d,b,bv,b3,w,bE,bF,bY,di,fa,r] [1,bB,3741813839,3592193596,b5,bL,cf,2279354613,bp,bq,bo,bL,3592193316,9999999700],p [c,e,d,g,h,b,f,b3,w,bE,bF,bY,di,bA,M] [1,bB,4939211891,b7,b7,b5,4939211611,bi,2279354613,bp,bq,bo,3068304696,271197001,bL],p [c,e,I,d,g,h,b,dj,f,b3,cr,w,fc,bF,dT] [1,bB,926200771,9252962,b7,b7,b5,935453462,944706144,bi,2132851234,2279354613,bp,bq,bo],p [c,e,D,b4,g,h,b,f,w,bw,bx,bm,bn,M,fd] [8,9907154616,898048328,96614661812,29336029740,29336029740,5070183744,59270540452,18234836904,-5302095853,218576048,845030624,44303285132,cx,59270542692],p [c,e,D,I,d,b,w,bw,bx,bm,bn,M,r,fe] [4,t,o,d1,bC,j,d9,cf,i,l,y,y,br,A],p [c,e,b,bv,cs,w,b0,B,x,q,r,dk,dl,bn] [20,bf,bc,37418138480,bC,103062189796,-12881189025,be,bg,bd,dD,5600,117942599932,51786912864],p [c,e,I,d,b,bv,w,b0,B,x,q,r,bZ,dm] [4,t,bs,bC,j,y,d9,cf,o,i,l,br,A,y],p [c,e,d,b,w,B,x,b0,q,r,dU,dn,M,bZ] [4,t,bC,j,d9,o,i,cf,l,br,bs,d1,y,A],p [c,e,b4,b,f,cs,w,b0,B,x,q,bn,M,dk] [8,9907154616,37942602332,5070183744,117942599932,29336029740,135578955864,-34638125593,898048328,218576048,845030624,44303285132,cx,117942602172],p [c,e,I,d,b,w,b0,B,x,q,r,bn,M,bZ] [4,t,d1,bC,j,d9,cf,o,i,l,br,y,y,A],p [c,e,b,bv,f,cs,w,b0,B,x,q,r,dk,dm] [6,7430365962,cE,11225441544,33077843534,10926201022,57380931766,-12133817591,cI,ch,b5,26922154666,33077845214,22151642566]]
@[reducible] def c10:List FQ.C:=[p [b2,e,b6,d,g,h,b9,fg,bl,cM,x,r,cN,M,fh,fi] [20,bf,be,23491976912,16117298336,16117298336,bc,23491971312,bg,-12334851645,bd,135530800656,100519379440,37418138480,23491971312,23491971312],p [c,D,I,b4,g,h,b,z,N,bb,J,f,fj,dO,dP,cQ] [20,be,bP,cz,W,W,bc,73040830576,bO,bf,52820106984,bN,3590079127,bg,bd,bO],p [c,D,I,b4,g,h,b,z,N,bb,J,f,bt,bu,q,cQ] [20,be,bP,cz,W,W,bc,73040830576,bO,bf,52820106984,bN,bk,bg,bd,bO],p [c,D,I,bh,g,h,b,z,N,f,bt,bu,de,cP,cQ,q] [20,be,bP,cz,W,W,bc,17468800576,cy,bN,bk,bg,cC,bf,bO,bd],p [c,d,g,h,b,z,N,bb,J,f,fk,dQ,df,B,q,cQ] [4,5856446774,5331985090,551360703,j,11739791483,6407806393,t,8651771642,12264252047,4780624387,238109052,i,o,l,6407806393],p [c,e,bV,g,h,b,z,U,J,f,b3,B,dV,bG,fl,bm] [1,bB,d0,b7,b7,b5,271197272,d4,3857254779,3068304416,bi,bp,bq,d2,d2,bo],p [c,e,bV,g,h,b,z,U,J,f,b3,bE,dW,bG,fm,dp] [1,bB,d0,b7,b7,b5,271197272,d4,3857254779,3068304416,bi,bp,bq,d2,d2,bo],p [c,e,bV,b,U,J,f,b3,bE,bF,bG,fo,bY,fp,fq] [1,bB,12516371993,b5,bL,21163218131,8129092776,bj,bp,bq,5860643186,5860643186,bo,6258186132,3592193316],p [c,e,bh,g,h,b,z,N,J,f,fr,V,dK,B,fs,q] [12,cw,12012137322,d5,d5,cJ,7967632644,10139505244,16951029776,22450882980,299243774,-22151642566,3197488447,cu,bM,bK],p [c,e,D,I,bh,g,h,b,z,N,J,f,V,ft,bT,dp] [20,bf,be,bP,cz,W,W,bc,17468800576,cy,cC,bN,cY,bk,bg,bd],p [c,e,I,bh,g,h,b,z,N,J,f,V,fu,B,cR,bY] [20,bf,bP,cz,W,W,bc,17468800576,cy,cC,bN,cY,bk,be,bg,bd],p [c,e,D,ba,bh,b,N,f,V,w,bw,bx,bm,fv,dX] [12,cw,cu,90065485724,b8,cJ,y,22450882980,-11225441544,4901372268,5854227759,bM,bK,54331761336,155622691856],p [c,e,D,I,d,b,V,w,bw,bx,bm,bn,M,r,fw] [4,t,o,43704801884,bC,j,A,d7,bj,i,l,W,y,br,A],p [c,e,D,I,g,h,b,J,f,V,bw,bx,bm,M,r,fx] [20,bf,be,bP,W,W,bc,cC,bN,cY,bk,bg,bd,37418138480,cy,bO],p [c,e,D,d,g,h,b,J,V,bw,bx,bm,bn,M,r,dY] [28,34675041156,3143169148,7840,73040830504,73040830504,17745643104,54719149500,-59270539332,18486752577,765016168,2957607184,66155685044,52385393872,47107208916,59270539332],p [c,e,D,d,b,f,V,w,bw,bx,bm,bn,M,bA,dZ] [4,t,o,58073576268,j,43704801884,A,d7,bj,i,l,W,y,-3704803084,A],p [c,e,D,I,g,h,b,bv,U,J,f,V,bw,bx,bm,fy] [20,bf,be,bP,W,W,bc,19122492128,cy,cC,bN,cY,bk,bg,bd,bO],p [c,e,b,cb,cs,w,B,x,b0,q,r,cc,e0,dm,fA] [20,bf,bc,bD,A,103062185316,be,bg,-12881187625,bd,199999991200,bD,2800,117942604972,66155693228],p [c,e,I,d,b,cb,cs,w,b0,B,x,q,r,cc,fB] [20,bf,117942596572,5600,bc,bD,A,103062185316,-12881187625,be,bg,bd,dD,bD,51786911744],p [c,e,d,b,f,V,w,b0,B,x,q,bA,dZ,M,bn] [4,t,58073576268,j,43704801884,A,d7,bj,o,i,l,-3704803084,A,y,W],p [c,e,D,d,b,U,N,f,dq,V,ct,w,dR,fC,q] [108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,69558413175,2950776648,11407913424],p [c,e,D,d,b,U,N,f,dq,V,ct,w,bu,fD,q] [108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,2950776648,69558413175,11407913424],p [c,D,I,b4,bh,g,h,b,N,f,V,ct,fE,dd,cR,dr] [6,cI,4363065854,2436639532,3120563468,bQ,bQ,cE,b8,6862375636,-6862377316,bk,-7478992916,-7430365962,ch,b5],p [c,D,I,b4,bh,g,h,b,N,f,V,ct,bW,bX,cR,dr] [6,cI,4363065854,2436639532,3120563468,bQ,bQ,cE,b8,6862375636,-6862377316,bk,-5002204262,2476788654,ch,b5],p [c,D,I,g,h,b,z,N,f,dq,V,ct,de,cP,cR,dr] [6,cI,4363065854,bQ,bQ,cE,12140291904,7788577816,7788576136,926200500,-5009976316,3376998487,48626954,7430365962,ch,b5]]
@[reducible] def c11:List FQ.C:=[p [c,e,I,bh,g,h,b,z,N,J,f,b3,B,dV,bI,fF,bm] [5,cH,149621887,4631002500,cl,cl,ck,4367200144,4573911588,7013055111,9204912688,bk,cG,cv,cj,cj,cF],p [c,e,I,bh,g,h,b,z,N,J,f,b3,bE,dW,bI,fH,dp] [5,cH,149621887,4631002500,cl,cl,ck,4367200144,4573911588,7013055111,9204912688,bk,cG,cv,cj,cj,cF],p [c,e,I,bh,g,h,b,z,N,J,f,b3,bE,bF,bI,fI,bY] [5,cH,149621887,4631002500,cl,cl,ck,4367200144,4573911588,7013055111,9204912688,bk,cG,cv,cj,cj,cF],p [c,e,d,cm,g,h,b,z,N,e1,f,b3,cS,w,bF,bI,dT] [27,33436646829,38390841837,84457325,36202042670,36202042670,17111870136,48410152423,12123652428,62553682087,113068168792,3183501465,3030913107,37295269695,737694162,3030913107,2851978356],p [c,d,g,h,b,U,dj,f,b3,cr,cT,cq,cd,bJ,bG,ce,dd] [4,1193695301,b1,b1,j,1391436178,3046095759,bs,-725767924,5983285305,o,2323834296,l,i,1294054788,bM,-4953577308],p [c,ba,g,h,b,bv,f,b3,cT,cd,bJ,bG,ce,bW,bX,r,e2] [1,d0,b7,b7,b5,bL,d3,bi,bp,bo,bq,1452186330,81966018,dC,412798109,d4,1128672633],p [c,I,bU,b,z,co,f,cU,cd,bJ,ce,bW,bX,r,e3,e4] [3,5120925477,6136880455,1901318904,2115991803,bQ,491795268,cf,316886484,81966018,245898054,-504481395,bB,25444380668,336768123,b5],p [c,ba,g,h,b,f,b3,cT,cd,bJ,bG,ce,bW,bX,bA,M,e2] [1,d0,b7,b7,b5,d3,bi,bp,bo,bq,1452186330,81966018,dC,412798109,d4,bL,1128672633],p [c,d,g,h,b,f,b3,cd,bJ,ce,bW,bX,bA,M,fK,e3,e4] [1,1706975159,b7,b7,b5,d3,bi,bo,bq,81966018,dC,412798109,3339501697,bL,2904372660,bp,211257656],p [c,d,g,h,b,U,dj,bb,f,b3,cr,cT,cd,bJ,bG,ce,cP] [4,1193695301,b1,b1,j,1391436178,3046095759,2629743012,bs,-725767924,5983285305,o,l,i,1294054788,bM,2323834296],p [c,e,b,fL,f,V,w,B,x,b0,q,r,dn,M,dX,fM] [4,t,j,A,bs,A,d7,o,i,bj,l,32516371140,W,y,d5,A],p [c,e,bh,b,e5,V,w,b0,B,x,q,r,e6,fN,dU,dn] [4,t,1120,j,b8,7184386072,23486190596,bj,o,i,l,32815611608,b8,7184387192,d5,36520414692],p [c,e,I,d,b,cb,cV,w,b0,B,x,q,r,cc,fO,bn] [4,t,d1,bC,j,b8,7184386632,23486191716,bj,o,i,l,br,b8,7184386632,14668014328],p [c,e,d,bh,b,e5,J,V,b0,B,x,q,r,e6,dY,bZ] [16,19814309232,87409608176,7483627732,10140367488,cx,8432092296,-22450883052,13418357757,1796096656,437152096,1690061248,174967250520,cx,14967255320,94893231428],p [c,e,b,cb,e7,cV,w,b0,B,x,q,r,cc,e0,fQ,dl] [4,t,j,b8,b1,A,18696600628,bj,o,i,l,39999998240,b8,560,y,12273220428],p [c,e,ba,b,cb,e7,cV,w,b0,B,x,q,r,cc,fR,dl] [12,cw,22450879728,cJ,11225441544,21852400960,65557202880,71057057276,-7728712575,cu,bM,bK,97549116672,11225441544,22450883088,44303283940]]
@[reducible] def c12:List FQ.C:=[p [c,d,cm,g,h,b,z,N,e1,bb,f,cU,cS,cq,e8,e9,bI,fS] [6,1493930010,540054826,6648602923,6648602923,cE,19619682686,9731513160,1650584750,7430365962,12876026240,2699511777,cI,13217264604,b5,ch,1941082182,491796108],p [c,d,bU,g,h,b,z,N,bb,f,cU,cr,cS,cq,e8,e9,bI,ea] [2,825840742,1175188835,cB,cB,bK,4022514880,2588109576,2476788654,3741813830,681261211,320040525,224512082,3750026724,211257656,54644012,647027394,ch],p [c,I,cm,g,h,b,z,N,bb,f,cU,cr,cS,cq,fT,bJ,ea,bI] [30,20145109410,1511055564,35621451747,35621451747,19013189040,13792733520,23306647080,37151829810,35982098040,5047252645,39018214156,3367681230,40735404300,ck,819660180,6337729680,5826661770],p [c,e,I,d,b,bv,V,w,b0,B,x,q,r,fU,fV,fX,bZ] [20,bf,56127207540,251450936624,bc,29934510784,bD,83005230740,19111580885,be,bg,bd,dD,cx,b8,b8,277643627960],p [c,e,I,b,cb,f,cV,w,b0,B,x,q,r,cc,fY,fZ,bZ] [20,bf,180356473332,bc,bD,6734218888,bD,83005230740,19111580885,be,bg,bd,193265775112,bD,b8,b8,277643627960]]
end _F555_1
private theorem _k13:FQ.allOk 1 _F555_1.c0=true:=by decide +kernel
private theorem _k14:FQ.allOk 2 _F555_1.c1=true:=by decide +kernel
private theorem _k15:FQ.allOk 5 _F555_1.c2=true:=by decide +kernel
private theorem _k16:FQ.allOk 6 _F555_1.c3=true:=by decide +kernel
private theorem _k17:FQ.allOk 7 _F555_1.c4=true:=by decide +kernel
private theorem _k18:FQ.allOk 8 _F555_1.c5=true:=by decide +kernel
private theorem _k19:FQ.allOk 9 _F555_1.c6=true:=by decide +kernel
private theorem _k20:FQ.allOk 11 _F555_1.c7=true:=by decide +kernel
private theorem _k21:FQ.allOk 13 _F555_1.c8=true:=by decide +kernel
private theorem _k22:FQ.allOk 14 _F555_1.c9=true:=by decide +kernel
private theorem _k23:FQ.allOk 15 _F555_1.c10=true:=by decide +kernel
private theorem _k24:FQ.allOk 16 _F555_1.c11=true:=by decide +kernel
private theorem _k25:FQ.allOk 17 _F555_1.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at128:MixRules62 .aux 16 ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ 105628828:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6,y9⟩|⟨q2,j1,q6,y9,t2⟩
   ·exact FQ.g13 _k21 0 m9 x1 m7 h.q.hs x7 un ezr erz q5 j2 o7 y9
   ·exact FQ.g13 _k21 1 m9 x1 m7 h.q.hs un ezr erz q5 j2 o7 y9 t2
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩|⟨q2,j1,q6⟩
   ·exact FQ.g13 _k21 2 m9 x0 x1 h.q.hr x7 re un ezr erz q5 j2 j1
   ·exact FQ.g13 _k21 3 m9 x0 x1 h.q.hr re un ezr erz q5 j2 j1 q6
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k21 4 m9 x0 x1 h.q.hr x7 re un ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k21 5 m9 x0 x1 h.q.hr x7 re un ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6⟩|⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·exact False.elim (FQ.f6 _k16 0 m7 ez kwz q5 q1)
     ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact False.elim (FQ.f2 _k14 0 q4 q9 q7)
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g13 _k21 6 m9 x0 x1 h.q.hK x7 j2 q2 q6 q0 q1 q4 q8
         ·exact FQ.g13 _k21 7 m9 x0 m6 m7 x9 u0 x7 ez q5 j2 q6 q4 q8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact FQ.g15 _k23 0 m9 x0 x1 x9 u0 x7 ay j2 q2 q6 q0 q1 q4 j7 q7
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g13 _k21 8 m9 x0 x1 x7 kwz j2 q2 q6 q0 q1 q4 q8
         ·exact FQ.g13 _k21 7 m9 x0 m6 m7 x9 u0 x7 ez q5 j2 q6 q4 q8
       ·exact FQ.g14 _k22 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g14 _k22 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g14 _k22 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g14 _k22 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g14 _k22 0 m9 x0 m6 x1 x9 u0 x7 q5 j2 q6 q0 q4 j7 y4
      ·exact FQ.g13 _k21 9 m9 x0 m6 x1 x7 uk q5 j2 q6 q0 q1 q4
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j0⟩
     ·exact FQ.g13 _k21 10 m9 x0 x1 x7 j2 q2 q6 q0 o5 o3 ve q1
     ·exact FQ.g13 _k21 11 m9 x0 x1 x7 kz q5 j2 q6 q0 o3 ve j0
   ·exact FQ.g13 _k21 12 m9 x0 x1 uv uk ez kz kwz q5 j2 j1 q6
   ·exact FQ.g13 _k21 13 m9 x0 x1 x7 uv uk ez kz kwz j2 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.q.hv.2;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·obtain ⟨q2,j1⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·exact FQ.g14 _k22 1 x0 x1 m8 x9 u0 x7 uv uk cm hg ie j2 j1 q0
   ·exact FQ.g15 _k23 1 x0 h.q.he.1 h.q.hv.1 x9 u0 x7 un av cm hg ie q5 j2 j1 q0
  ·rcases h.far1 hg more q5 with q2|q2
   ·obtain ⟨q0,j9,o1⟩:=jointFarOne73 mix q5 (by decide)
    rcases hf with q1|q1
    ·exact FQ.g14 _k22 2 x0 m8 x9 u0 x7 un uv cm hg ie q5 j2 o1 q1
    ·exact FQ.g15 _k23 2 x0 h.q.he.1 h.q.hv.1 x9 u0 x7 un av cm hg ie q5 j2 o1 q1
   ·rcases h.bucket hg with q0|⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9⟩
    ·exact False.elim (FQ.f1 _k13 0 q2 q0)
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k22 3 x0 x1 m8 x9 u0 x7 uv ie gr q5 j2 q2 j9 j4
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k22 4 x0 x1 m8 x9 u0 x7 uv ie gr q5 j2 q0 j9 j4
    ·rcases hf with q1|q1
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g14 _k22 5 x0 m8 x9 u0 x7 un uv ie q5 j2 q0 j9 q1 y3
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g15 _k23 3 x0 h.q.he.1 h.q.ha x9 u0 x7 un av ie q5 j2 q0 j9 q1 y3
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases hf with q0|q0
    ·exact FQ.g14 _k22 6 x1 m8 x9 u0 x7 uv cm hg ie q5 y6 j1 q6 q0
    ·exact FQ.g15 _k23 4 x1 x9 u0 x7 un av cm hg ie ef q5 y6 j1 q6 q0
   ·exact FQ.g14 _k22 7 x0 x1 m8 x7 uv cm ie gr her hw y6 q2 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k22 8 x0 x1 m8 x7 uv cm ie gr her hw q5 y6 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k22 9 x0 x1 m8 x7 uv cm ie gr her hw q5 j2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m6:=h.q.he.2;have m9:=h.q.hc;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q3|q3
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q3 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g16 _k24 0 m9 m5 h.q.ha x9 u0 x7 un av hg ie hk hL wax1 q2 q1 j0
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g15 _k23 5 m9 m6 x9 u0 x7 un uv hg ie hk hL wax1 q2 q1 j0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k24 1 m9 m5 h.q.ha x9 u0 x7 un av hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g15 _k23 6 m9 m6 x9 u0 x7 un uv hg ie hk wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k24 2 m9 m5 h.q.ha x9 u0 x7 un av hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (3) with q4|q4
     ·rcases step53 w (5) with q9|q9
      ·exact FQ.g15 _k23 7 m9 m6 x7 uv hg ie hk wax1 wax3 q2 q1 j5 q4 q9
      ·exact False.elim (FQ.f5 _k15 0 m6 h.q.hv.1 h.q.hv.2 hs q4 q9)
     ·rcases step53 k (2) with q9|q9
      ·exact FQ.g14 _k22 10 m9 h.q.hv.1 x9 u0 x7 um ie hk q3 wax1 wax3 j5 q4 q9
      ·rcases h.vCases with q7|⟨q7,t1,w7,w8,w9,m0⟩
       ·exact FQ.g14 _k22 11 m9 m5 x1 x7 um hk q3 wax1 wax3 j5 q4 q9 q7
       ·have vr:=hv q7
        exact FQ.g14 _k22 12 m9 x1 x9 u0 x7 ie hk q3 wax1 wax3 j5 q4 q7 m0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g16 _k24 3 m9 x1 h.q.hs x9 u0 x7 un av ue ie hk lmu q3 wax2 q2 j4
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g14 _k22 13 m9 m5 x1 x9 u0 x7 ur ie hk rv q3 wax0 wax2 j4
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k25 0 x1 h.q.hs x9 u0 x7 un av ue cm ie hs lmu2 q3 y2 y q2 q0
    ·exact FQ.g17 _k25 1 x1 h.q.hr x9 u0 x7 un av cm ie hs rv lmu2 q3 y2 y q2 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k25 2 m5 h.q.hs x9 u0 x7 un av cm ie hs rv lmu q3 y2 y q2 q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact False.elim (FQ.f1 _k13 0 q3 q1)
     ·exact FQ.g16 _k24 4 x1 x9 u0 x7 uv ur ie hk rv lmu2 q3 y2 y q2 q0 j0
     ·rcases h.vCases with q4|⟨q4,y1,y3,o4,o9,t5⟩
      ·rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·exact FQ.g16 _k24 5 h.q.hv.2 x9 u0 x7 um ie hk lmu2 y2 y q2 q0 q1 j0 q4 q9
       ·exact FQ.g16 _k24 6 m5 h.q.hr x7 un uk ie hs y2 y q0 q1 j0 q4 q9 j7
      ·have vr:=hv q4
       rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·exact FQ.g16 _k24 7 h.q.hv.2 x9 u0 x7 ie hk lmu2 y2 y q2 q0 q1 j0 q4 t5 q9
       ·exact FQ.g16 _k24 8 x1 x9 u0 x7 ie hk y2 y q0 q1 j0 q4 t5 vr q9 j7
     ·exact FQ.g16 _k24 9 x1 x9 u0 x7 uv ur cm ie hk rv lmu2 y2 y q2 q0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x3:=h.q.ha;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have paired:=mainBands73 (by decide) (one q3) (mainY q3) (mainY q3)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k18 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k18 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    exact FQ.g15 _k23 8 m9 x3 x9 u0 x7 un av hg ie hw high.eq wax0 wax1 wax2 q6
   ·obtain ⟨q2,j1⟩:=mixCell
    exact FQ.g15 _k23 9 m9 x0 m5 x3 x9 u0 x7 un av hg ie high.eq wax0 wax1 j1
   ·obtain ⟨q2,j1,q6,y9⟩:=mixCell
    exact FQ.g15 _k23 10 m9 m5 x3 x9 u0 x7 un av hg ie high.eq wax0 wax1 wax3 y9
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·exact False.elim (FQ.f8 _k18 2 m7 m8 x3 x9 u0 hg high.eq wax0 q1)
     ·rcases step53 i (0) with q4|q4
      ·exact False.elim (FQ.f9 _k19 0 m6 m7 x3 x9 hg la high.eq wax0 q0 q4)
      ·exact FQ.g15 _k23 11 m9 x0 m8 x3 x7 av ie high.eq q3 wax0 wax2 q6 q1 q4
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases h.vCases with q4|⟨q4,y1,y3,o4,o9,t5⟩
      ·rcases h.highCash64 high with ⟨q9,j7⟩|q9|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact False.elim (FQ.f2 _k14 0 q1 q9 q7)
        ·rcases step53 k (10) with q8|q8
         ·exact FQ.g14 _k22 14 m9 x0 m7 x9 u0 x7 ie q3 wax0 wax2 q6 q0 q1 q8
         ·exact FQ.g14 _k22 15 m9 x0 m5 x1 x7 q3 wax0 wax2 q6 q0 q1 q4 q8
       ·exact FQ.g15 _k23 12 m9 x0 m5 x1 x7 high.eq q3 wax0 wax2 q6 q0 q1 q4 q9
       ·exact FQ.g15 _k23 13 m9 x0 m5 x9 u0 x7 hg ie high.eq wax0 wax2 q6 q1 q4 j7
       ·exact FQ.g15 _k23 14 m9 x0 x1 x9 u0 x7 hg high.eq wax0 wax2 q6 q0 q1 q4 y4
      ·exact FQ.g15 _k23 15 m9 x0 x1 x7 ie high.eq q3 wax0 wax2 q6 q0 q1 q4 y1
     ·exact FQ.g15 _k23 16 m9 x0 m5 x9 u0 x7 um uv hg ie high.eq wax0 wax2 q6 j4
   ·obtain ⟨q2,j1,q6,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 p (65) with q9|q9
       ·rcases h.cash67 with q7|⟨q7,t1⟩
        ·exact False.elim (FQ.f1 _k13 1 q1 q7)
        ·rcases step53 k (13) with q8|q8
         ·exact False.elim (FQ.f11 _k20 0 m7 ie lm high.eq high.w5 q3 wax0 q1 q4 q9 t1 q8)
         ·exact FQ.g17 _k25 3 m9 m5 x1 x7 um high.eq q3 wax0 wax1 wax2 q6 q0 q4 q9 t1 q8
       ·rcases step53 k (13) with q7|q7
        ·rcases h.cash67 with q8|⟨q8,t0⟩
         ·exact False.elim (FQ.f1 _k13 1 q1 q8)
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k18 3 m7 ie lm high.eq q3 wax0 q7 j3)
          ·rcases splitGap53 h.q.hp (by decide) (5) with j8|j8
           ·exact False.elim (FQ.f8 _k18 4 m6 m7 m8 av hg lm q1 q4 j8)
           ·exact FQ.g14 _k22 16 m9 x7 um high.w5 q3 wax0 wax1 wax2 q6 q0 q7 j3 j8
        ·rcases step53 r (12) with q8|q8
         ·exact False.elim (FQ.f8 _k18 5 m7 av hg high.eq wax0 q1 q4 q7 q8)
         ·exact FQ.g14 _k22 17 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 q7 q8
      ·rcases h.cash67 with q9|⟨q9,j7⟩
       ·exact False.elim (FQ.f1 _k13 1 q1 q9)
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·rcases step53 r (10) with q8|q8
         ·exact False.elim (FQ.f6 _k16 1 m7 m8 x3 hg ie lm q8)
         ·rcases h.uCases with j3|⟨j3,t7,t4,w0,w6⟩
          ·rcases step53 p (82) with j8|j8
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k17 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
              ·exact FQ.g16 _k24 10 m9 x7 ay ie high.eq q3 wax1 wax2 q2 q6 q0 q8 j3 y0 y8
              ·exact False.elim (FQ.f7 _k17 1 m6 m7 m8 ya hg lm q7 y8)
            ·exact FQ.g14 _k22 18 m9 x1 x7 q3 wax1 wax2 q2 q6 q0 q7 q8 j3 j6
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k17 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with y8|y8
              ·exact FQ.g16 _k24 10 m9 x7 ay ie high.eq q3 wax1 wax2 q2 q6 q0 q8 j3 y0 y8
              ·exact False.elim (FQ.f7 _k17 1 m6 m7 m8 ya hg lm q7 y8)
            ·exact FQ.g14 _k22 18 m9 x1 x7 q3 wax1 wax2 q2 q6 q0 q7 q8 j3 j6
          ·exact False.elim (FQ.f6 _k16 2 m6 m7 m8 hg lm q7 t4)
        ·rcases h.uCases with q8|⟨q8,t0,o6,t8,t3⟩
         ·rcases step53 k (13) with j3|j3
          ·exact FQ.g14 _k22 19 m9 m7 x7 ie high.w5 q3 wax0 wax1 wax2 q6 q7 q8 j3
          ·exact FQ.g14 _k22 20 m9 m5 x1 x7 q3 wax0 wax1 wax2 q6 q0 q7 q8 j3
         ·rcases step53 p (49) with j3|j3
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k19 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k17 2 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g14 _k22 21 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 j8 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k15 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g14 _k22 17 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 j8 j6
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k19 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k17 2 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g14 _k22 21 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 j8 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k15 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g14 _k22 17 m9 m5 x1 x7 um q3 wax0 wax1 wax2 q6 q0 j8 j6
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·rcases step53 r (10) with q9|q9
       ·exact False.elim (FQ.f7 _k17 3 m7 m8 x3 hg lm high.eq j0 q9)
       ·exact FQ.g16 _k24 11 m9 x3 x7 ut high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q4 q9
      ·exact FQ.g16 _k24 12 m9 m5 x1 x7 ut high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact False.elim (FQ.f8 _k18 6 m6 lm high.eq q3 wax0 q0 j0 q4)
      ·exact FQ.g16 _k24 13 m9 x1 x3 x7 ut hg high.eq wax0 wax1 wax2 q6 q0 q1 j4 q4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k18 7 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k17 4 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k18 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g16 _k24 14 m9 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g17 _k25 4 m9 m5 x7 ut ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k16 3 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k17 5 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g16 _k24 15 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g15 _k23 17 m9 x7 ut high.w5 q3 wax1 wax2 q2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g15 _k23 18 m9 m5 x1 x7 ut high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k18 7 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k17 4 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k18 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g16 _k24 14 m9 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g17 _k25 4 m9 m5 x7 ut ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k16 3 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k17 5 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g16 _k24 15 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g15 _k23 17 m9 x7 ut high.w5 q3 wax1 wax2 q2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g15 _k23 18 m9 m5 x1 x7 ut high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·exact False.elim (FQ.f1 _k13 2 o8 q1)
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·exact False.elim (FQ.f7 _k17 6 m6 m8 hg high.eq high.w2 q0 j9 q4)
      ·exact FQ.g15 _k23 19 m9 x1 x7 ie high.eq q3 wax0 wax1 wax2 q6 q0 j9 o3 q4
     ·exact False.elim (FQ.f6 _k16 4 m6 x1 high.w2 q0 j9 j4)
     ·exact False.elim (FQ.f6 _k16 5 ie high.w2 q0 j9 j0)
     ·exact False.elim (FQ.f6 _k16 5 ie high.w2 q0 j9 j0)
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g15 _k23 20 m9 x0 x1 x7 uv av ie lm high.eq high.w2 q3 wax0 y7 j1
    ·obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g15 _k23 21 m9 x0 x1 x7 uv av ie lm high.eq high.w2 q3 wax1 ge8 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k23 22 x0 m5 m7 x3 x9 u0 x7 av ie high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k23 23 x0 m5 m7 x3 x9 u0 x7 av ie high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g15 _k23 24 x0 m5 x9 u0 x7 un av ie lm high.eq high.w2 q3 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def gU:=m 4 (a (s v3 v4) v7)
def gV:=a (a (a (a (a (a (a (a (m 3984967057 (s v0 v1)) (m 3984967057 v1)) (m (-9999999700) v2)) (m 2866962215 v3)) (m 3204577454 (s v4 v5))) (m (-6071539629) v6)) (m (-1118004562) (s v7 v5))) (m 67799782 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1400273041 v11)
def gW:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def gX:=m 2 (k 16)
def gY:=m 6 (k 16)
def gZ:=m (-4) (k 16)
def h0:=s (a (m 3 v6) v2) (m 2 v0)
def h1:=m 3 (k 16)
def h2:=a z0 z1
def h3:=m 2 v12
def h4:=a (k 5) z1
def h5:=m 4 (a (s v4 v7) v5)
def h6:=m (-6) (k 16)
def h7:=m 2 (k 5)
def h8:=s v1 v2
def h9:=s v4 v6
def ha:=m 4 v12
def hb:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def et:=L gX v0
def eu:=E v0 (k 16)
def e4:=L (k 2) v0
def dI:=L v0 z0
def g8:=L (k 2) v1
def gj:=L (s v1 (m 2 v0)) (m 4 z0)
def e:=L z0 v0
def bK:=L (a v1 v0) z1
def B:=L z0 v2
def gM:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def ev:=L h4 v4
def eG:=L v3 z1
def eN:=L (k 16) v0
def eX:=E v1 (s (a (m 2 v0) v2) v3)
def eZ:=E (m 4 (a (s v4 v3) v1)) gY
def f1:=L (k 3) v2
def f4:=L (a (k 13) z1) v4
def dZ:=L v3 (k 12)
def fc:=L (a (a v1 v2) v0) z1
def fi:=L z0 (a (a v3 v4) v2)
def fj:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def fl:=L (s v5 v1) (m 2 z1)
def bR:=L v0 z1
def e7:=L (a v1 v2) z1
def bI:=L (k 16) v3
def fB:=L (s (m 4 v3) (m 2 (a v4 v1))) v5
def fC:=L v5 h1
def cp:=E v2 z1
def fN:=L (s v4 v0) (m 2 (k 3))
def fT:=L (a v1 v0) v4
def g1:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def g2:=L v5 (k 10)
def i:=L z0 v1
def ek:=L (a v2 v1) z1
def g3:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def g4:=L (s v4 v0) h7
def g5:=L (k 3) v5
def el:=L h8 v1
def g6:=E v4 (s (a (m 2 v3) v1) v5)
def g7:=L (s (a (a (s (m 2 v5) v4) z1) v0) v1) z0
def g9:=L (m 2 h2) h8
def ga:=L v4 (k 22)
def gb:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gc:=E v4 z1
def dJ:=E v5 z1
def gd:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gf:=L (a v0 v1) v2
def gg:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def gh:=E v1 z1
def gi:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def gk:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gl:=E v5 (s (a (m 2 v1) v2) v0)
def gm:=E v1 (k 16)
def gn:=E (m 4 (a (s v6 v0) v5)) gY
def go:=L (s v0 v4) h7
def gp:=L (a (k 10) z1) v0
def em:=L v6 (k 13)
def gq:=L v3 z0
def gr:=L (a v4 v0) v5
def gs:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def gu:=L (m 2 h4) (s v6 v5)
def gv:=L (m 2 (a z1 z1)) h8
def gw:=L v6 (k 12)
def gx:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def gy:=E v6 (s (a (m 2 v3) v2) v4)
def gz:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def gA:=L v4 (k 10)
def gB:=L (s v2 v3) v2
def en:=L (k 16) v4
def gC:=L (a v1 v0) v5
def gD:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def gE:=L (m 2 h2) (s v2 v3)
def gF:=L v6 (k 11)
def d9:=L (a v1 v0) v2
def da:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def db:=E v6 (s (a (m 2 v4) v5) v3)
def dc:=E v4 (k 16)
def gG:=L (a (k 22) z1) v6
def z:=L v2 z0
def gH:=E v4 (s (a (m 2 v3) v5) v6)
def gI:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def eo:=L (s v6 v0) h7
def dd:=L z0 v3
def dK:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dL:=L (k 16) v6
def ep:=L (a v7 z1) v5
def dM:=E v5 (s (a (m 2 v6) v2) v7)
def gJ:=E h5 (m 0 (k 16))
def gK:=E h5 (m 1 (k 16))
def gL:=E h5 (m 5 (k 16))
def gN:=L v4 (k 9)
def dN:=E (m 4 (a (s v7 v3) v6)) gY
def er:=L v7 (k 13)
def gO:=L (a v1 (m 3 v3)) v4
def gP:=L (k 16) v5
def gQ:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v4 v2)) v0)
def es:=L (k 2) v7
def gR:=L (s v7 (m 2 v3)) (m 4 z0)
def gS:=L (a v0 (m 3 v1)) v2
def gT:=E v4 (s (a (m 2 v3) v2) v5)
def ew:=E (m 4 (a (s v6 v5) v4)) gY
def ey:=L (s v7 (m 2 v1)) (m 4 z0)
def ez:=L (a (k 13) z1) v6
def eA:=L v5 (k 12)
def eB:=L v7 (k 12)
def eC:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def eD:=E v5 (s (a (m 2 v2) v3) v1)
def eE:=E v2 (k 16)
def eF:=E (m 4 (a (s v6 v1) v5)) gY
def cS:=L v7 z0
def eH:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def dQ:=L v1 (a z1 h8)
def dR:=L (a v3 v0) v4
def dS:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def dT:=E v7 (s (a (m 2 v6) v1) v5)
def eI:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def eJ:=L h8 (m 2 z0)
def eK:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def eL:=E v6 (s (a (m 2 v4) v2) v8)
def eM:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 16))
def eO:=L (s v8 v0) h7
def eP:=E v6 (k 16)
def eQ:=E (m 4 (a (s v8 v5) v7)) gY
def eR:=L (m 2 h4) (s v5 v4)
def eS:=L v8 (k 13)
def eT:=L h8 (m 2 z1)
def eU:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def dU:=L (k 2) v8
def eV:=L (s v8 (m 2 v9)) (m 4 z0)
def eW:=L v10 (k 65)
def eY:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def ba:=T (a (a (a (a gV (m 713973212 v12)) (m 124530211 v13)) (m 29057049 v14)) (m 118995535 v15)) z0
def d:=L z0 v11
def bv:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def be:=L z0 v12
def b3:=L z0 v5
def f:=L (m 2 v5) v10
def cT:=L (a v6 v5) (a v4 v0)
def h:=L z0 (s v8 v9)
def cg:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def ch:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def dV:=E (a (s v3 v4) v7) z0
def b:=L z0 v13
def x:=L z0 v14
def f0:=L z0 v15
def W:=L (k 16) v12
def ci:=L h6 v15
def bd:=L (n (k 16)) v13
def cU:=L v6 v4
def bP:=L (m 2 v5) (a v4 v0)
def bG:=E gU (k 16)
def dW:=L gZ v14
def r:=L gZ v15
def dt:=L z0 v4
def dX:=E gU gX
def f2:=L (m (-8) (k 16)) v14
def dY:=L h1 gU
def f3:=L (m (-12) (k 16)) v14
def du:=L z0 (a (a v3 v7) v0)
def bm:=L (m 3 gU) v14
def cV:=E gU (n (k 16))
def cW:=L (m 2 (a z1 z1)) h9
def b1:=L v5 z0
def bw:=L (m 4 h2) (s v10 (m 2 v5))
def bQ:=L v6 z1
def l:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def y:=L v8 (a z1 (s v8 v9))
def cX:=L (a (a v6 v0) v2) z1
def f5:=L (s (m 2 v7) (m 2 v0)) v8
def cj:=L gU (n (k 16))
def e0:=L h2 v7
def bn:=L z0 v10
def f6:=L v3 (s v8 (m 2 v7))
def f7:=L (s v8 v9) (m 2 z0)
def f8:=L (n v0) v3
def dv:=L (m 2 h2) (s v8 v9)
def f9:=L (a (s v8 (m 2 v7)) z1) v3
def fa:=L (a v4 (m 2 v7)) (m 2 v8)
def cY:=L v5 (a v3 v0)
def fb:=L z1 v5
def cZ:=L (k 2) v10
def dw:=L (k 3) v8
def fd:=L (k 4) (s (m 2 v3) v7)
def e1:=E v6 z0
def fe:=L z0 v7
def dx:=L (m 2 v2) (a v3 v0)
def ff:=L v2 (a v3 v7)
def fg:=L gU (m (-2) (k 16))
def fh:=L (a h6 (m 0 gU)) v15
def c:=T (a (a (a (a (a (a gV (m 8158112512 v6)) (m (-2544567295) v12)) (m 713973212 v13)) (m 124530211 v14)) (m 29057049 v15)) (m 118995535 v16)) z0
def I:=L (n (k 16)) v14
def bj:=L (a v0 v2) z1
def bf:=L (a v2 v5) z1
def bk:=L (s v12 (k 16)) v11
def g:=L (a v0 v2) v6
def e2:=L (a (m (-12) (k 16)) (m 3 gU)) v15
def e3:=L (a h6 (m 0 gU)) v16
def d0:=L (s h3 v0) v4
def D:=L z0 v6
def A:=L (a v2 (m 3 v5)) v8
def fk:=L gU z0
def d1:=L (a h3 v8) (a v7 v4)
def bb:=L v5 z1
def bH:=L (m (-12) (k 16)) v15
def o:=L h6 v16
def cD:=L v12 v4
def cE:=L gX v12
def dy:=E v11 v12
def d2:=E v12 h1
def d3:=L h3 (m 3 v11)
def dz:=L (m 4 (k 16)) v12
def d4:=L (m 4 (k 16)) v11
def ck:=L z0 v8
def e5:=L gX gU
def dA:=L (s (m 3 gU) (m 15 (k 16))) v15
def fm:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dB:=L (a (k 16) v6) v4
def dC:=L v7 v4
def fo:=L (m 5 (k 16)) gU
def e6:=L (m 7 (k 16)) gU
def bg:=E v3 (s v4 v7)
def d5:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def w:=E v12 (k 16)
def cl:=L gX v14
def cm:=L (m 9 (k 16)) v15
def cF:=L h1 v16
def fp:=L (m 2 (a (k 3) z1)) h9
def fq:=L h4 v7
def fr:=L (a z1 z1) v3
def cn:=L (m 2 v2) v4
def fs:=L (m 4 (k 16)) v14
def e8:=L (m 15 (k 16)) v16
def ft:=L (a v4 z1) v7
def t:=E v7 (s (a h3 v8) v4)
def fu:=L (m (-9) (k 16)) v15
def fv:=E gU h1
def dD:=L (m 0 (k 16)) v16
def fw:=E gU (m 4 (k 16))
def d6:=L (m (-3) (k 16)) v15
def bS:=E gU (m 5 (k 16))
def bT:=L (m 0 (k 16)) v15
def bA:=L (m (-2) (k 16)) v16
def fx:=L (a (k 9) z1) v3
def dE:=L h2 v0
def bB:=L (m 2 h4) h9
def fy:=L v3 (k 10)
def fz:=L (a (k 10) z1) v3
def fA:=L v8 z1
def e9:=L hb h0
def co:=L (m 5 v7) (a (a (s (a ha (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b0:=E gU gY
def d7:=L v3 (k 13)
def dF:=L h2 v6
def bC:=L (a (k 13) z1) v3
def cG:=L (a (k 12) z1) v4
def cH:=L (a (k 10) z1) v4
def ea:=L (a (k 12) z1) v3
def dG:=L h9 h7
def eb:=L (m 2 (a z1 z1)) (s v8 v9)
def bJ:=L v10 z0
def fD:=L h0 hb
def fE:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def cI:=G (m 2 (s (m 3 v4) h3)) (a (m 3 (s v8 v0)) v6)
def ec:=L h0 z1
def fF:=L (a (k 11) z1) v4
def fG:=L (a (k 22) z1) v7
def fH:=L h9 (m 2 (k 6))
def fI:=L (m 2 (a (k 6) z1)) h9
def fJ:=E v8 z1
def cJ:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fK:=L (m (-8) (k 16)) v15
def fL:=L (m 8 (k 16)) gU
def fM:=E v12 gX
def dH:=L gZ v16
def ed:=L (m (-5) (k 16)) v15
def bU:=L (m 4 (s (s (a v8 h3) v7) v4)) v17
def ee:=L v17 (k 16)
def cq:=L (s ha (m 2 (a v4 v0))) v17
def ef:=L gX v15
def eg:=L v17 gX
def eh:=L v17 h1
def fO:=L v7 (k 5)
def bV:=L (s v17 (k 16)) v14
def fP:=L (a (s gW (m 18 v10)) (m 10 v5)) v17
def fQ:=L (s v10 (m 2 v5)) (m 4 z0)
def fR:=L v17 (k 65)
def d8:=L (s (a (a (s gW (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v17
def ei:=L v17 (k 82)
def ej:=L v17 (k 49)
def fS:=L (s (s (a gW (m 35 v6)) (k 25)) (m 21 v0)) v17
def fU:=L v17 (k 71)
def cr:=L (a gZ (m 2 v17)) v16
def cs:=L (a (m (-3) (k 16)) (m 3 v18)) v15
def fV:=L (m 4 (s (s (a v8 h3) v7) v4)) v18
def ct:=L (s ha (m 2 (a v4 v0))) v18
def fW:=L (a gZ (m 2 v18)) v16
def fX:=L (a (m (-3) (k 16)) (m 3 v17)) v15
def fY:=L v17 (s ha (k 16))
def fZ:=L ha v14
def g0:=L ha v17
def j:Int:=271199128
def q:Int:=135599564
def J:Int:=116228196
def M:Int:=2855892848
def N:Int:=475982140
def U:Int:=498120844
def V:Int:=5601092164
def b2:Int:=2800546082
def b4:Int:=40226025784
def b5:Int:=1427946424
def b6:Int:=237991070
def b7:Int:=249060422
def b8:Int:=542398256
def b9:Int:=58114098
def bc:Int:=67799782
def bh:Int:=1355995640
def bi:Int:=15939867108
def bl:Int:=3901946656
def bo:Int:=14279464240
def bp:Int:=2379910700
def bq:Int:=2490604220
def br:Int:=2711991280
def bs:Int:=28005460820
def bt:Int:=581140980
def bu:Int:=813597384
def bx:=-2866962215
def bz:Int:=40978741812
def bD:Int:=406798692
def bE:Int:=40978736212
def bF:Int:=752721448
def bL:Int:=10244685453
def bM:Int:=5313289036
def bN:Int:=7969933554
def bO:Int:=83916758876
def bW:Int:=118995535
def bX:Int:=124530211
def bY:Int:=1400273041
def bZ:Int:=29057049
def ca:Int:=31066137724
def cb:Int:=42861587160
def cc:Int:=4444344912
def cd:Int:=5778201817
def ce:Int:=6071539669
def cf:Int:=713973212
def cu:Int:=1427946420
def cv:Int:=1427946433
def cw:Int:=174342294
def cx:Int:=19999999400
def cy:Int:=348684588
def cz:Int:=4283839272
def cA:Int:=713973210
def cB:Int:=747181266
def cC:Int:=8600886645
def cK:Int:=1494362532
def cL:Int:=2222172456
def cM:Int:=3414895151
def cN:Int:=39999998800
def cO:Int:=4173145766
def cP:Int:=4173145784
def cQ:Int:=7803893312
def cR:Int:=8567678544
def de:=-40978741812
def df:Int:=1111086228
def dg:Int:=12323403628
def dh:Int:=13659580604
def di:Int:=16803276492
def dj:Int:=2656644518
def dk:Int:=338998910
def dl:Int:=44443449120
def dm:Int:=5089134590
def dn:Int:=677997820
def dp:Int:=7969934114
def dq:Int:=8346291532
def dr:Int:=871711470
def ds:Int:=8888689824
def dO:=-210317697
def dP:=-2103176970
@[reducible] def c0:List FQ.C:=[p [et,eu] [1,1],p [e4,dI] [1,1],p [dI,e4] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dI,g8,gj] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [e,bK,B,gM,ev,eG] [7,3,1,1,1,2],p [eN,eX,eZ,f1,f4,dZ] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [e,fc,fi,fj,fl] [4,4,4,1,4],p [bR,e7,bI,fB,fC,cp,fN] [2,2,4,1,1,-2,2],p [e,bK,B,bI,fT,g1,g2] [3,2,3,4,1,1,6],p [bR,i,ek,bI,g3,g4,g5] [5,3,3,4,1,6,3],p [e,el,bI,g6,g7,g9,ga] [1,1,4,-2,1,1,3],p [bR,i,gb,gc,dJ,gd] [2,1,1,-3,1,1],p [gf,gg,gh,dJ,gi] [1,1,-5,1,1]]
@[reducible] def c4:List FQ.C:=[p [gk,gl,gm,gn,go,gp,em,gq] [4,12,8,-3,4,4,12,12],p [e,el,bI,gr,gs,gu,gv,gw] [3,3,4,3,1,2,3,8],p [e,bK,B,bI,gx,gy,gz,gA] [3,3,5,6,1,-1,1,9],p [e,bK,gB,en,gC,gD,gE,gF] [3,2,3,4,1,1,3,6],p [e,d9,da,db,dc,gG,dZ,z] [3,3,1,3,2,3,3,2],p [bR,e7,bI,gH,gI,cp,dJ,eo] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [e,bK,B,dd,dK,dL,ep,dM,gJ] [14,6,1,2,2,2,5,-1,1],p [e,bK,B,dd,dK,dL,ep,dM,gK] [14,6,1,2,2,2,5,-1,1],p [e,bK,B,dd,dK,dL,dM,gL,gN] [56,24,4,8,8,8,-4,-1,20],p [e,d9,da,db,dc,dN,er,z] [12,12,4,12,8,-3,12,8],p [bR,i,ek,gO,gP,gQ,es,gR,eo] [10,12,6,6,8,2,9,9,12],p [e,gS,bI,gT,ew,es,ey,ez,eA] [4,4,8,-4,1,6,6,4,8],p [e,bK,d9,da,db,dc,dN,eB] [12,8,4,4,12,8,-3,12],p [bR,eC,eD,eE,eF,cS,eH,em] [14,4,12,8,-3,6,6,12],p [e,dQ,dR,dS,dT,eI,eJ] [3,1,3,1,2,2,1]]
@[reducible] def c6:List FQ.C:=[p [bR,i,B,dd,en,eK,eL,eM,eO,cS] [8,8,4,4,12,2,-6,1,10,8],p [e,dQ,dR,dS,dT,eP,eQ,eR,eS,eT] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [e,d9,da,db,eU,dc,dN,dU,eV,eW,eY,er] [292,292,92,316,80,584,-139,8,40,8,8,236]]
@[reducible] def c8:List FQ.C:=[p [ba,d,B,bv,be,b3,f,cT,h,cg,ch,dV,b,x,f0] [1,bY,2143078998,8,cf,2222172192,q,280,bc,2086572620,3984966729,-2866962183,bX,bZ,bW],p [ba,d,B,bv,b3,f,cT,h,cg,ch,dV,b,x,W,ci] [1,bY,2143078998,8,2222172192,q,280,bc,2086572620,3984966729,-2866962183,bX,bZ,cf,bW],p [ba,d,bd,e,be,cU,b3,f,bP,h,cg,ch,bG,dW,r] [4,V,U,960,M,4286159116,316371592,b8,160,j,4060132292,bi,bx,J,N],p [ba,d,bd,e,cU,b3,f,bP,h,cg,ch,bG,dW,W,ci] [4,V,U,960,4286159116,316371592,b8,160,j,4060132292,bi,bx,J,M,N],p [ba,d,bd,dt,be,cU,b3,f,cT,h,cg,ch,dX,f2,ci] [4,V,U,160,M,4286157996,316372392,b8,1120,j,4060132292,bi,bx,J,N],p [ba,d,bd,B,dt,be,b3,f,cT,h,cg,ch,dY,f3,ci] [4,V,U,8572315992,160,M,8888688384,b8,1120,j,8346290288,bi,2866962215,J,N],p [ba,d,bd,e,be,h,du,bm,cV,r,cW,z,b1,bw,cS] [4,V,U,15939868068,M,j,160,J,-3215646763,N,24286158516,cN,cQ,b8,bi],p [ba,d,bd,bQ,B,i,l,be,y,cX,f5,cj,bm,r,b1,bw,e0] [2,b2,b7,1627195237,14802043297,ce,ce,b5,q,10515884021,q,cv,b9,b6,bl,j,10515884581],p [ba,d,bd,e,i,l,be,bn,y,bm,cV,r,cW,z,b1,f6,f7] [20,bs,bq,31879739336,15939867268,15939867268,bo,br,31879733736,bt,-16078233815,bp,121430792580,136240524928,dl,31879733736,30523738096],p [ba,d,bd,e,f8,be,bn,bm,cV,r,cW,z,b1,dv,cS] [4,V,U,15939868068,160,M,b8,J,-3215646763,N,24286158516,cN,ds,j,15939866948],p [ba,d,bd,bQ,B,i,l,be,bn,cX,cj,bm,r,b1,dv,e0] [2,b2,b7,1898394365,14530844169,ce,ce,b5,j,10244684893,cv,b9,b6,cc,q,bL],p [ba,d,bd,bQ,e,i,l,be,bn,y,cj,bm,r,z,b1,f9,fa] [12,di,cK,72858475548,813600744,15668667980,15668667980,cR,1627194768,bu,19151362961,cy,cu,57325324480,26666069472,83855877520,42334737452],p [ba,d,bd,bQ,e,be,cY,y,cj,bm,r,cW,z,fb,cZ,dw] [2,b2,b7,7969933474,560,b5,bN,q,384659987,b9,b6,cP,cx,3525588642,j,q],p [ba,d,bd,e,be,bn,h,bm,cV,r,cp,fd,b1,e1,fe] [2,b2,b7,dp,b5,j,q,b9,cv,b6,cx,ce,cc,12143079258,bL],p [ba,d,bd,e,be,bn,h,dx,cj,bm,r,cp,b1,e1,ff] [2,b2,b7,560,b5,j,q,bN,cv,b9,b6,-113013492,cc,12143079258,cP],p [ba,d,bd,bQ,e,f,cY,h,cX,dx,du,cj,bm,W,ci] [2,b2,b7,279053654,7690880380,j,bl,q,11864025604,4067986898,cP,cv,b9,b5,b6],p [ba,d,bd,e,i,l,be,f,cY,h,cX,dx,du,bm,fg,fh] [2,b2,b7,7830407207,139526827,139526827,b5,j,bl,q,12143079258,3649406417,4312672611,b9,cv,b6]]
@[reducible] def c9:List FQ.C:=[p [c,I,e,bj,i,l,b,f,bf,cY,h,bk,W,g,e2,e3,d0] [1,bX,3792860745,4562180448,769319974,769319974,cf,q,273966473,1677006855,bc,bY,4567491478,2086572883,bZ,bW,2855892866],p [c,I,D,B,i,l,b,b3,f,A,h,bk,W,g,fk,e2,e3,d1] [20,bq,bF,cb,b4,b4,bo,bO,br,bz,bh,bs,59071598544,bE,4034778877,bt,bp,bz],p [c,I,bj,i,l,b,bb,f,bf,A,y,bk,W,g,bG,bH,o,d0] [4,U,5313287952,bM,bM,M,2174231884,b8,4816064044,j,j,V,22741984192,dq,dO,J,N,dh],p [c,I,D,B,i,l,b,b3,f,A,h,bk,W,g,bG,bH,o,d1] [20,bq,bF,cb,b4,b4,bo,bO,br,bz,bh,bs,59071598544,bE,cd,bt,bp,bz],p [c,I,e,bj,i,l,b,f,bf,h,g,cD,bG,bH,cE,dy,o] [4,U,10942950464,2596657812,bM,bM,M,b8,cQ,j,dq,dh,dO,J,9082403588,-5601092164,N],p [c,I,e,bj,i,l,b,f,bf,h,g,cD,bG,bH,d2,d3,o] [12,cK,32828851392,7789973436,bi,bi,cR,1627194768,23411679936,bu,25038874596,bz,-630953091,cy,-21646118600,V,cu],p [c,I,bj,i,l,b,bb,f,bf,A,y,g,bG,bH,dz,d4,d0,o] [4,U,5313287952,bM,bM,M,2174231884,b8,4816064044,j,j,dq,dO,J,17140892028,V,dh,N],p [c,I,D,B,ck,i,l,b,f,A,h,g,bG,bH,dz,d4,d1,o] [60,7471812660,2258164344,44668002604,bO,120678077352,120678077352,42838392720,8135973840,39019466560,4067986920,122936208636,17334605451,1743422940,93198413172,84016382460,122936225436,7139732100],p [c,bj,i,l,b,bb,f,bf,A,y,bk,W,g,e5,dA,x,o,d0] [4,5313287952,bM,bM,M,2174231884,b8,4816064044,j,j,V,22741984192,dq,559002285,J,U,N,dh],p [c,D,e,i,b,b3,f,A,h,bk,W,g,fm,e5,dA,x,o,d1] [4,4125601632,2920832792,5746575112,M,13335406708,b8,7046433340,j,V,9515689664,9967265012,5746575112,342359247,J,U,N,7046433340],p [c,I,e,bj,b,f,bf,h,bk,g,cD,dB,dC,dA,dY,o] [4,U,48135973716,20080699404,M,b8,cQ,j,V,12115406084,4577177016,3769114552,bi,J,3215646803,N],p [c,I,e,bj,b,f,bf,h,bk,g,cD,dB,dC,fo,r,o] [4,U,48135973716,20080699404,M,b8,cQ,j,V,12115406084,4577177016,3769114552,bi,2866962215,J,N],p [c,I,e,bj,b,f,bf,h,bk,g,cD,dB,dC,e6,bH,o] [4,U,48135973716,20080699404,M,b8,cQ,j,V,12115406084,4577177016,3769114552,bi,2866962215,J,N],p [c,d,e,b,bn,h,g,bg,d5,w,cl,cm,cF,cp,b1,fp] [1,bY,5501468314,cf,q,bc,5501468034,bx,1328322259,2544567295,bX,bZ,bW,-814757370,cL,cM],p [c,d,B,i,l,b,bb,f,A,y,g,bg,w,cl,cm,cF,fq,fr] [3,4200819123,749278655,6071539940,6071539940,2141919636,5242721946,bD,203399346,203399346,6259718649,9613732362,7633701885,373590633,87171147,356986605,12331258616,6071539127],p [c,d,e,bv,i,l,b,f,bP,h,g,bg,cn,w,fs,cm,e8] [10,14002730410,11110864990,2278679193,8725864204,8725864204,7139732120,bh,9754866640,dn,20865728830,dP,22115405677,25445672950,1245302110,290570490,1189955350],p [c,d,B,i,l,b,b3,f,A,h,W,g,ft,t,dX,x,fu,o] [12,di,26846034468,24286159760,24286159760,cR,50575871760,1627194768,24662517232,bu,18790226924,25038874596,376360724,-24662517232,3542193235,cK,cy,cu],p [c,d,I,D,B,i,l,b,b3,f,A,h,W,g,t,fv,ci,dD] [20,bs,bq,bF,cb,b4,b4,bo,bO,br,bz,bh,ca,bE,de,cd,bt,bp],p [c,d,D,B,i,l,b,b3,f,A,h,W,g,t,fw,x,d6,cF] [20,bs,bF,cb,b4,b4,bo,bO,br,bz,bh,ca,bE,de,cd,bq,bt,bp],p [c,d,I,bj,ck,b,f,A,h,g,t,w,bS,bT,bA,fx,dE] [3,4200819123,373590633,21789307123,1178886010,2141919636,bD,1950973328,203399346,6259718649,-3129859338,1373983209,1620968256,87171147,356986605,15084759669,40003926943],p [c,d,I,B,i,l,b,y,g,t,w,bS,bT,bA,bB,b1,bw,fy] [2,b2,b7,30086053258,8293712396,8293712396,b5,q,16911203074,q,5360333718,-1548325709,b9,b6,12738057308,bl,j,17046803198],p [c,d,I,D,e,b,h,w,bS,bT,bA,bB,b1,bw,fz,z] [2,b2,b7,8346291550,dp,b5,q,dm,559002281,b9,b6,cP,bl,j,bN,cx],p [c,d,I,D,e,b,bn,h,g,t,w,bS,bT,bA,bB,b1,fA] [4,V,U,8572318516,55939867028,M,b8,j,cN,bi,42058003396,bx,J,N,b4,ds,bi],p [c,d,I,D,B,i,l,b,bn,y,W,g,t,bS,bT,bA,b1,dU] [20,bs,bq,bF,1882845348,b4,b4,bo,br,bh,ca,bE,de,cd,bt,bp,dl,42334737452],p [c,d,I,bQ,e,i,l,b,bn,y,W,t,bS,bT,bA,bB,b1,e9] [4,V,U,4293947408,271200248,12866265924,12866265924,M,b8,j,12209462356,-11193865768,3566170747,J,N,10289890852,ds,11465064896],p [c,d,I,D,B,i,l,b,bb,y,W,g,t,bS,bT,bA,cZ,dw] [20,bs,bq,bF,1882845348,b4,b4,bo,dl,bh,ca,bE,de,cd,bt,bp,br,42334737452],p [c,d,b,bb,y,t,co,w,b0,x,r,o,z,cZ,d7,dF,bB] [20,bs,bo,dl,bh,bh,15939868228,117362810092,-14673811385,bq,bt,bp,199999994000,br,1356001240,133994511464,60383317348],p [c,d,D,e,b,bb,y,t,w,b0,x,r,o,z,cZ,bC,cG] [1,bY,2086572883,3984967057,cf,cL,bc,bc,2680166859,262551195,bX,bZ,bW,9999999700,q,3917166995,cL],p [c,d,b,h,g,w,x,r,b0,o,z,bw,cH,b1,dE,ea] [2,b2,b5,q,cO,dm,b7,b9,559002281,b6,15826853634,j,cP,bl,12143079880,bN],p [c,d,e,b,h,w,x,r,b0,o,z,bw,dG,cH,b1,bC] [2,b2,dp,b5,q,dm,b7,b9,559002281,b6,cx,j,cO,8346291550,bl,bN],p [c,d,B,b,y,g,t,co,w,b0,x,r,o,bw,bB,b1,d7] [2,b2,13498628466,b5,q,33498627866,q,8293712396,38535183302,-9842038105,b7,b9,b6,j,12738057308,bl,33634227990],p [c,d,D,e,b,y,t,w,b0,x,r,o,z,bw,bB,b1,bC] [1,bY,4308745339,3984967057,cf,bc,bc,2680166859,262551195,bX,bZ,bW,9999999700,q,cL,1950973328,3917166995]]
@[reducible] def c10:List FQ.C:=[p [c,d,b,bb,g,co,w,b0,x,r,o,z,bw,d7,eb,cG] [6,8401638246,cz,11705839968,36805597058,12143079880,63839723290,-13501843007,cB,cw,cA,23194401142,bu,36805598738,bD,24662517232],p [c,d,D,e,b,bb,y,t,w,b0,x,r,o,z,bw,bC,cG] [1,bY,2086572883,3984967057,cf,1950973328,bc,bc,2680166859,262551195,bX,bZ,bW,9999999700,q,3917166995,cL],p [c,d,ck,b,f,h,t,w,b0,x,r,o,z,bJ,fD,dG,cH] [4,V,1120,M,cc,j,7969932994,26118135168,bx,U,J,N,32030064686,bl,dp,24286159760,40602383202],p [c,d,D,e,b,f,y,t,w,b0,x,r,o,z,bJ,fE,bB] [4,V,17234981356,15939868228,M,cc,j,8105533118,26389335416,bx,U,J,N,cN,bl,7834333990,16723023814],p [c,d,e,ck,b,f,h,W,t,b0,x,r,o,z,bJ,e9,bC] [16,22404368656,97144639040,8346291604,11423571392,17777379648,1084796512,9364672616,-25038874668,14904882681,1992483376,464912784,1903928560,176692578264,15607786624,16692583064,105490926164],p [c,d,b,f,y,cI,t,w,b0,x,r,o,z,bJ,ec,fF,dF] [12,di,cR,13333034736,bu,15668667980,47819601324,63499338268,-8600886645,cK,cy,cu,119593196028,11705839968,406800372,26666069472,41927943692],p [c,d,bj,b,f,cI,t,w,b0,x,r,o,z,bJ,dv,fG,dF] [12,di,25038871344,cR,13333034736,24286158676,72858476028,79107124892,-8600886645,cK,cy,cu,94961125056,11705839968,bu,25038874704,49325033272],p [c,d,b,f,y,t,co,w,b0,x,r,o,z,bJ,ec,cG,fH] [4,V,M,cc,j,j,3133733596,23255601820,bx,U,J,N,39864398676,bl,135600124,27042982516,15020559096],p [c,d,D,e,b,f,y,t,co,w,b0,x,r,o,z,bJ,fI] [4,V,26636182144,271200248,M,cc,j,j,3133733596,23255601820,bx,U,J,N,cN,bl,12022423420],p [c,d,e,b,bn,h,g,t,w,b0,x,r,o,cp,fJ,b1,bB] [4,V,64512185544,M,b8,j,48572317316,bi,42058003396,bx,U,J,N,-8572318516,bi,ds,b4],p [c,d,I,e,b,f,bf,A,y,g,cI,t,cJ,w,e6,fK,o] [108,151229488428,13449262788,293692081464,77109106896,14644752912,85020676896,41894814176,7322376456,328264488944,102914617580,274171415020,156204996896,411497627580,77407979805,3138161292,12851517780],p [c,d,I,e,b,f,bf,A,y,g,cI,t,cJ,w,bH,fL,o] [108,151229488428,13449262788,293692081464,77109106896,14644752912,85020676896,41894814176,7322376456,328264488944,102914617580,274171415020,156204996896,411497627580,3138161292,77407979805,12851517780],p [c,I,D,B,ck,i,l,b,f,A,h,g,t,cJ,fM,dy,d6,dH] [6,cB,4848377888,9089361714,3769114434,cC,cC,cz,bu,bl,bD,7671059410,-7671061090,cd,-8476356656,-8401638246,cw,cA],p [c,I,D,B,i,l,b,b3,f,A,h,g,t,cJ,d2,d3,d6,dH] [6,cB,4848377888,12858476148,cC,cC,cz,11307343302,bu,7671061090,bD,7671059410,-7671061090,cd,-5675810574,b2,cw,cA],p [c,I,D,i,l,b,b3,f,A,h,g,cI,t,cJ,dz,d4,d6,dH] [6,cB,4848377888,cC,cC,cz,17736581376,bu,9814140448,bD,9814138768,2143079358,-3384902374,1492043101,74718410,8401638246,cw,cA]]
@[reducible] def c11:List FQ.C:=[p [c,d,D,B,i,l,b,b3,f,A,h,W,g,bg,x,ed,bU,ee,bA] [20,bs,bF,cb,b4,b4,bo,bO,br,bz,bh,ca,bE,23112807268,bq,bt,bL,bL,bp],p [c,d,bj,i,l,b,bb,f,bf,A,y,W,g,bg,x,ed,cq,ee,bA] [2,b2,2656643976,dj,dj,b5,1087115942,j,2408032022,q,q,8570446014,cO,-420635394,b7,b9,cM,cM,b6],p [c,d,D,B,i,l,b,b3,f,A,h,W,g,bg,cl,ef,bU,eg,dD] [20,bs,bF,cb,b4,b4,bo,bO,br,bz,bh,ca,bE,23112807268,bq,bt,bL,bL,bp],p [c,d,bj,i,l,b,bb,f,bf,A,y,W,g,bg,cl,ef,cq,eg,dD] [2,b2,2656643976,dj,dj,b5,1087115942,j,2408032022,q,q,8570446014,cO,-420635394,b7,b9,cM,cM,b6],p [c,d,D,B,i,l,b,b3,f,A,h,W,g,bg,cl,cm,bU,eh,cF] [20,bs,bF,cb,b4,b4,bo,bO,br,bz,bh,ca,bE,23112807268,bq,bt,bL,bL,bp],p [c,d,e,b,bb,f,A,y,W,g,bg,cl,cm,cq,eh,cF,fO,z] [2,b2,542,b5,3495147964,j,q,q,19197024086,cO,-5733924430,b7,b9,ce,ce,b6,bN,15691254070],p [c,d,e,bv,i,l,b,f,A,bP,h,g,bg,cn,bV,w,cm,bU,e8] [30,42008191230,40804407630,9824762643,25181350924,25181350924,21419196360,4067986920,14943625320,6849161940,2033993460,62597186490,3652885970,60866887747,3735906330,46449768210,dr,3735906330,3569866050],p [c,d,D,e,b,bb,y,t,w,b0,x,r,o,z,fP,fQ,fR,bC] [5,7001365205,15988295555,19924835285,3569866060,38643108568,dk,5894430050,24511696575,5479329330,622651055,145285245,594977675,49999998500,df,19321554284,df,80695577515],p [c,d,b,h,g,t,w,x,r,b0,o,z,d8,cH,b1,ei,dE,ea] [4,V,M,j,9024289352,dn,11534264820,U,J,1626502927,N,30975709448,q,6990295928,7532694184,q,31472936652,23397843128],p [c,d,e,ck,b,h,w,x,r,b0,o,z,d8,dG,cH,b1,ei,bC] [2,b2,11224323650,dk,b5,q,dm,b7,b9,898001191,b6,cx,bc,4512144676,7329294820,3766347092,bc,12037920474],p [c,d,b,bb,g,t,co,w,b0,x,r,o,z,d8,ej,d7,eb,cG] [2,b2,b5,3766347092,15003123560,dk,5245489442,26749090178,-5743610339,b7,b9,b6,4996875840,bc,bc,14528525646,q,8740637406],p [c,d,D,e,b,bb,y,t,w,b0,x,r,o,z,d8,dw,ej,bC] [2,b2,4512144676,11224323650,b5,3766347092,q,-1408575072,2271984446,1250144959,b7,b9,b6,cx,bc,1883173546,bc,13446495546],p [c,d,D,b,f,y,g,t,w,b0,x,r,o,z,bJ,fS,fU,bC] [5,7001365205,51468338032,3569866060,5555431140,dk,3407975503,5894430050,24511696575,5479329330,622651055,145285245,594977675,46592022997,4877433320,df,df,80695577515]]
@[reducible] def c12:List FQ.C:=[p [c,e,bv,i,l,b,cU,b3,f,A,h,bk,g,d5,bV,cE,cr,cs,bU,fV] [18,8657609120,4027874356,17746911223,17746911223,12851517816,3477147002,62016044544,2440792152,32377854816,1220396076,25204914738,41035458896,8899758999,2241543798,44158413060,2141919630,523026882,6525383058,1569080646],p [c,D,dt,bv,i,l,b,b3,f,A,h,bk,g,d5,bV,cE,cr,cs,bU,ct] [4,1848582980,3134353053,160624215,5412676000,5412676000,M,9597128176,b8,5800340496,j,V,6497708552,1512811438,U,8418242328,N,J,1450085124,cy],p [c,D,bv,i,l,b,b3,f,A,h,bk,g,d5,cn,bV,cE,fW,fX,ct,bU] [30,22913567730,5001291654,33001849917,33001849917,21419196360,17683289040,4067986920,25404162960,2033993460,42008191230,39683618760,5313288865,40825827076,3735906330,45038426700,3569866050,dr,7139732100,6351040740],p [c,e,bv,i,l,b,f,bP,h,g,bg,cn,bV,cE,cr,cs,cq,ct,dy] [10,2117016430,479909481,dg,dg,7139732120,bh,9754866640,dn,20865728830,dP,14920326829,1245302110,6544754580,1189955350,290570490,3625212810,dr,-14002730410],p [c,bQ,i,l,b,bb,f,bf,A,y,g,bg,bV,cr,cs,cq,ct,d2,d3,fY] [6,7969931928,bN,bN,cz,3261347826,bu,7224096066,bD,bD,20489369226,-1261906182,cB,cA,cw,9721658571,523026882,-1126306666,b2,7546530885],p [c,e,bv,i,l,b,f,bP,h,g,bg,cn,cr,cs,ct,d2,d3,fZ,g0] [6,5620465230,1157996763,5653940028,5653940028,cz,bu,5852919984,bD,12519437298,-1261906182,12432400395,cA,cw,523026882,-1126306666,b2,cB,cu],p [c,e,bv,i,l,b,f,bP,h,bk,g,bg,cn,bV,cr,cs,cq,ct,d4] [10,2117016430,479909481,dg,dg,7139732120,bh,9754866640,dn,7457975830,20865728830,dP,14920326829,1245302110,1189955350,290570490,3625212810,dr,6544754580]]
end _F555_2
private theorem _k26:FQ.allOk 1 _F555_2.c0=true:=by decide +kernel
private theorem _k27:FQ.allOk 2 _F555_2.c1=true:=by decide +kernel
private theorem _k28:FQ.allOk 5 _F555_2.c2=true:=by decide +kernel
private theorem _k29:FQ.allOk 6 _F555_2.c3=true:=by decide +kernel
private theorem _k30:FQ.allOk 7 _F555_2.c4=true:=by decide +kernel
private theorem _k31:FQ.allOk 8 _F555_2.c5=true:=by decide +kernel
private theorem _k32:FQ.allOk 9 _F555_2.c6=true:=by decide +kernel
private theorem _k33:FQ.allOk 11 _F555_2.c7=true:=by decide +kernel
private theorem _k34:FQ.allOk 16 _F555_2.c8=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F555_2.c9=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F555_2.c10=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F555_2.c11=true:=by decide +kernel
private theorem _k38:FQ.allOk 19 _F555_2.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at133:MixRules62 .aux 16 ⟨3984967057,3984967057,-9999999700,2866962215,3204577454,-6071539629,-1118004562,67799782,1400273041,8158112512,0,0,-2544567295,713973212,124530211,0,29057049⟩ 118995535:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6,y9⟩|⟨q2,j1,q6,y9,t2⟩
   ·exact FQ.g16 _k34 0 m9 m7 h.q.hs x7 un ut ue yn ezr erz q5 j2 o7 y9
   ·exact FQ.g16 _k34 1 m9 m7 h.q.hs un ut ue yn ezr erz q5 j2 o7 y9 t2
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩|⟨q2,j1,q6⟩
   ·exact FQ.g16 _k34 2 m9 x0 x1 x7 re un ut ur yn ezr erz q5 j2 j1
   ·exact FQ.g16 _k34 3 m9 x0 x1 re un ut ur yn ezr erz q5 j2 j1 q6
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g16 _k34 4 m9 x0 h.q.hr x7 re un ut ue yn ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g16 _k34 5 m9 x0 m7 h.q.hr x7 un ut ue yn ezr erz q5 j2 j1
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6⟩|⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact False.elim (FQ.f6 _k29 0 m7 ez kwz q5 q0)
    ·rcases h.vCases with q1|⟨q1,j0,j4,j5,o2,w1⟩
     ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact False.elim (FQ.f2 _k27 0 q4 q9 q7)
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g16 _k34 6 m9 x0 x1 x7 yn kwz j2 q2 q6 q0 q1 q4 q7 q8
         ·exact FQ.g16 _k34 7 m9 x0 m6 m7 x9 u0 x7 ay ez az q5 j2 q6 q4 q7 q8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact FQ.g16 _k34 8 m9 x0 x1 x9 u0 x7 m1 ay j2 q2 q6 q0 q1 q4 j7 q7
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g16 _k34 9 m9 x0 x1 h.q.hK x7 m1 j2 q2 q6 q0 q1 q4 q7 q8
         ·exact FQ.g16 _k34 10 m9 x0 m6 m7 x9 u0 x7 m1 ez q5 j2 q6 q4 q7 q8
       ·exact FQ.g16 _k34 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g16 _k34 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g16 _k34 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g16 _k34 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q1 q4 j7 y4
       ·exact FQ.g16 _k34 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q1 q4 j7 y4
      ·exact FQ.g16 _k34 12 m9 x0 m6 x1 x7 uk ay q5 j2 q6 q0 q1 q4 y1 y3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
      rcases h.neg hz with q4|⟨q4,y1⟩
      ·exact FQ.g16 _k34 13 m9 x0 x1 x7 m1 yn j2 q2 q6 q1 j5 w1 ve q4
      ·exact FQ.g16 _k34 14 m9 x0 x1 x7 m1 yn kz q5 j2 q6 q1 w1 ve y1
   ·exact FQ.g16 _k34 15 m9 x0 m6 x1 ut uk yn ez kz kwz q5 j2 j1 q6
   ·exact FQ.g16 _k34 16 m9 x0 x1 x9 u0 x7 ut uk yn ez kz kwz j2 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m8:=h.q.hv.2;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·obtain ⟨q2,j1⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·exact FQ.g17 _k35 0 x0 x1 m8 x9 u0 x7 ut uv uk yn cm hg ie j2 j1 q0
   ·exact FQ.g17 _k35 1 x0 m5 h.q.hv.1 x9 u0 x7 un ut av yn cm hg ie q5 j2 j1 q0
  ·rcases h.far1 hg more q5 with q2|q2
   ·obtain ⟨q0,j9,o1⟩:=jointFarOne73 mix q5 (by decide)
    rcases hf with q1|q1
    ·exact FQ.g17 _k35 2 x0 m8 x9 u0 x7 um ut uv av ay cm hg ie q5 j2 o1 q1
    ·exact FQ.g17 _k35 3 x0 m5 h.q.hv.1 x9 u0 x7 un ut av yn cm hg ie q5 j2 o1 q1
   ·rcases h.bucket hg with q0|⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9⟩
    ·exact False.elim (FQ.f1 _k26 0 q2 q0)
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g17 _k35 4 x0 x1 m8 x9 u0 x7 ut uv yn ie gr q5 j2 q2 j9 j4
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g17 _k35 5 x0 x1 m8 x9 u0 x7 ut uv yn ie gr q5 j2 q0 j9 j4
    ·rcases hf with q1|q1
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g17 _k35 6 x0 m8 x9 u0 x7 um ut uv av ay ie q5 j2 q0 j9 q1 y3
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g17 _k35 7 x0 m5 h.q.hv.1 h.q.ha x9 u0 x7 ut av yn ie q5 j2 q0 j9 q1 y3
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases hf with q0|q0
    ·exact FQ.g17 _k35 8 m8 x9 u0 x7 um ut uv av ay cm hg ie q5 y6 j1 q6 q0
    ·exact FQ.g17 _k35 9 m5 x1 x9 x7 un ut av yn cm hg ie ef q5 y6 j1 q6 q0
   ·exact FQ.g17 _k35 10 x0 x1 m8 x7 ut uv yn cm ie gr her hw y6 q2 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g17 _k35 11 x0 x1 m8 x7 ut uv yn cm ie gr her hw q5 y6 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g17 _k35 12 x0 x1 m8 x7 ut uv yn cm ie gr her hw q5 j2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q3|q3
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q3 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g18 _k37 0 m9 m5 m7 x9 u0 x7 un ut av yn hg ie hk hL wax1 q2 q1 j0
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g18 _k37 1 m9 m8 x9 u0 x7 um ut uv av ay hg ie hk hL wax1 q2 q1 j0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k37 2 m9 m5 m7 x9 u0 x7 un ut av yn hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k37 3 m9 m8 x9 u0 x7 um ut uv av ay hg ie hk wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k37 4 m9 m5 m7 x9 u0 x7 un ut av yn hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     rcases step53 w (5) with q4|q4
     ·rcases h.vCases with q9|⟨q9,j7,y4,o0,w3,t9⟩
      ·exact FQ.g18 _k37 5 m9 x1 x7 um ut av ay hg ie hk wax1 wax3 q2 q1 j5 q4 q9
      ·have vr:=hv q9
       rcases splitGap53 h.q.hp (by decide) (3) with q7|q7
       ·exact False.elim (FQ.f6 _k29 1 h.q.he.2 m8 hg q2 q1 q9 q7)
       ·exact FQ.g17 _k35 13 m9 x1 x7 h.pay.pole.1 yn ie hk hs q3 wax1 wax3 j5 q9 t9 q7
     ·rcases step53 k (1) with q9|q9
      ·exact False.elim (FQ.f5 _k28 0 m7 m8 x9 u0 q4 q9)
      ·exact FQ.g17 _k35 14 m9 m7 x9 u0 x7 um ut av ay ie hk q3 wax1 wax3 j5 q4 q9
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g18 _k37 6 m9 x1 h.q.hs x9 u0 x7 ut av ur yn ie hk rv lmu q3 wax2 q2 j4
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g17 _k35 15 m9 x1 h.q.hs x9 u0 x7 ut ur yn ie hk rv q3 wax0 wax2 j4
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k38 0 x1 h.q.hs x9 u0 x7 re un ut av yn cm ie hs lmu2 q3 y2 y q2 q0
    ·exact FQ.g19 _k38 1 m5 h.q.hr h.q.hs x9 u0 x7 un ut av yn cm ie hs lmu2 q3 y2 y q2 q0
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k38 2 m5 h.q.hs x9 u0 x7 un ut av yn cm ie hs rv lmu q3 y2 y q2 q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact False.elim (FQ.f1 _k26 0 q3 q1)
     ·exact FQ.g19 _k38 3 x1 h.q.hs x9 u0 x7 ut ur yn ie hk rv lmu2 q3 y2 y q2 q0 j0
     ·rcases nearDiv53 nuq2 with q4|⟨q4,y1⟩
      ·exact FQ.g19 _k38 4 h.q.he.2 x9 u0 x7 um ut uv av ay ie hk lmu2 y2 y q2 q0 q1 j0 q4
      ·exact FQ.g19 _k38 5 x1 h.q.hs x9 u0 x7 ut ur yn ie hk rv y2 y q0 q1 j0 q4 y1
     ·exact FQ.g19 _k38 6 x1 h.q.hs x9 u0 x7 ut ur yn cm ie hk rv lmu2 y2 y q2 q0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x3:=h.q.ha;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have paired:=mainBands73 (by decide) (one q3) (mainY q3) (mainY q3)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k31 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k31 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    exact FQ.g17 _k35 16 m9 m7 x9 u0 x7 un ut av yn hg ie hw high.eq wax0 wax1 wax2 q6
   ·obtain ⟨q2,j1⟩:=mixCell
    exact FQ.g17 _k35 17 m9 x0 m5 m7 x9 u0 x7 un ut av yn hg ie high.eq wax0 wax1 j1
   ·obtain ⟨q2,j1,q6,y9⟩:=mixCell
    exact FQ.g17 _k35 18 m9 m5 m7 x9 u0 x7 un ut av yn hg ie high.eq wax0 wax1 wax3 y9
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·exact False.elim (FQ.f8 _k31 2 m7 m8 x3 x9 u0 hg high.eq wax0 q1)
     ·rcases step53 i (0) with q4|q4
      ·exact False.elim (FQ.f9 _k32 0 m6 m7 x3 x9 hg la high.eq wax0 q0 q4)
      ·exact FQ.g17 _k35 19 m9 x0 m8 x3 x7 ut av yn ie high.eq q3 wax0 wax2 q6 q1 q4
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases h.highCash64 high with ⟨q4,y1⟩|q4|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exact False.elim (FQ.f2 _k27 0 q1 q4 q9)
       ·rcases step53 k (10) with q7|q7
        ·exact FQ.g17 _k35 20 m9 x0 m7 x9 u0 x7 ay ie high.eq q3 wax0 wax2 q6 q0 q1 q9 q7
        ·rcases h.vCases with q8|⟨q8,t0,o6,t8,t3,w4⟩
         ·exact FQ.g17 _k35 21 m9 x0 m5 x1 x7 yn q3 wax0 wax2 q6 q0 q1 q9 q7 q8
         ·exact False.elim (FQ.f1 _k26 1 q4 t3)
      ·exact FQ.g17 _k35 22 m9 x0 m5 x1 x7 m1 yn ie high.eq q3 wax0 wax2 q6 q0 q1 q4
      ·exact FQ.g17 _k35 23 m9 x0 m5 m7 x9 u0 x7 m1 ay hg ie high.eq wax0 wax2 q6 q1 y1
      ·exact FQ.g17 _k35 24 m9 x0 m6 x1 x9 u0 x7 m1 ay hg high.eq wax0 wax2 q6 q0 q1 y3
     ·exact FQ.g17 _k35 25 m9 x0 m5 m7 x9 u0 x7 um ay hg ie high.eq wax0 wax2 q6 j0 j4
   ·obtain ⟨q2,j1,q6,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 p (65) with q9|q9
       ·rcases h.cash67 with q7|⟨q7,t1⟩
        ·exact False.elim (FQ.f1 _k26 1 q1 q7)
        ·rcases step53 k (13) with q8|q8
         ·exact False.elim (FQ.f11 _k33 0 m7 ie lm high.eq high.w5 q3 wax0 q1 q4 q9 t1 q8)
         ·exact FQ.g18 _k37 7 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 j0 q4 q9 q8
       ·rcases step53 k (13) with q7|q7
        ·rcases h.cash67 with q8|⟨q8,t0⟩
         ·exact False.elim (FQ.f1 _k26 1 q1 q8)
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k31 3 m7 ie lm high.eq q3 wax0 q7 j3)
          ·rcases splitGap53 h.q.hp (by decide) (5) with j8|j8
           ·exact False.elim (FQ.f8 _k31 4 m6 m7 m8 av hg lm q1 q4 j8)
           ·exact FQ.g17 _k35 26 m9 x7 um ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 q7 j3 j8
        ·rcases step53 r (12) with q8|q8
         ·exact False.elim (FQ.f8 _k31 5 m7 av hg high.eq wax0 q1 q4 q7 q8)
         ·exact FQ.g17 _k35 27 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 q8
      ·rcases h.cash67 with q9|⟨q9,j7⟩
       ·exact False.elim (FQ.f1 _k26 1 q1 q9)
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·rcases step53 r (10) with q8|q8
         ·exact False.elim (FQ.f6 _k29 2 m7 m8 x3 hg ie lm q8)
         ·rcases h.uCases with j3|⟨j3,t7,t4,w0,w6⟩
          ·rcases step53 p (82) with j8|j8
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k30 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases step53 k (12) with y8|y8
              ·exact False.elim (FQ.f8 _k31 6 m7 m8 ie lm high.eq q3 wax0 y8)
              ·exact FQ.g18 _k37 8 m9 x7 yn ie high.eq q3 wax1 wax2 q2 q6 q0 j7 q8 j3 j8 y0 y8
            ·exact FQ.g18 _k37 9 m9 x1 x3 x7 yn q3 wax1 wax2 q2 q6 q0 j7 q7 q8 j3 j8 j6
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k30 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases step53 k (12) with y8|y8
              ·exact False.elim (FQ.f8 _k31 6 m7 m8 ie lm high.eq q3 wax0 y8)
              ·exact FQ.g17 _k35 28 m9 x7 yn ie q3 wax1 wax2 q2 q6 q0 q4 q8 j3 y0 y8
            ·exact FQ.g17 _k35 29 m9 x1 x7 yn q3 wax1 wax2 q2 q6 q0 q4 q7 q8 j3 j6
          ·exact False.elim (FQ.f6 _k29 3 m6 m7 m8 hg lm q7 t4)
        ·rcases h.uCases with q8|⟨q8,t0,o6,t8,t3⟩
         ·rcases step53 k (13) with j3|j3
          ·exact FQ.g17 _k35 30 m9 m7 x7 ay ie high.eq high.w5 q3 wax0 wax1 wax2 q6 q4 q7 q8 j3
          ·exact FQ.g17 _k35 31 m9 m5 x1 x7 ay high.eq q3 wax0 wax1 wax2 q6 q0 q4 q7 q8 j3
         ·rcases step53 p (49) with j3|j3
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k32 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k30 1 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g18 _k37 10 m9 x7 um ie high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 j7 j3 j8 j6 y0
           ·exact FQ.g18 _k37 11 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 j7 o6 j3 j8
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k32 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k30 1 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g17 _k36 0 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 q4 j8 j6 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k28 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g17 _k36 1 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 q4 j8 j6
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·rcases step53 r (10) with q9|q9
       ·exact False.elim (FQ.f7 _k30 2 m7 m8 x3 hg lm high.eq j0 q9)
       ·exact FQ.g17 _k36 2 m9 x3 x7 ut yn high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q4 q9
      ·exact FQ.g17 _k36 3 m9 m5 x1 x7 ut ay high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact False.elim (FQ.f8 _k31 7 m6 lm high.eq q3 wax0 q0 j0 q4)
      ·exact FQ.g17 _k36 4 m9 x1 x3 x7 ut yn hg high.eq wax0 wax1 wax2 q6 q0 q1 j4 q4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k31 8 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k30 3 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k31 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g17 _k36 5 m9 x7 ut ay lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g18 _k37 12 m9 m5 x7 ut ay ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k29 4 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k30 4 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g17 _k36 6 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q4 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g17 _k36 7 m9 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g17 _k36 8 m9 m5 x1 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k31 8 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k30 3 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k31 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g17 _k36 5 m9 x7 ut ay lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g18 _k37 12 m9 m5 x7 ut ay ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k29 4 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k30 4 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g17 _k36 6 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q4 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g17 _k36 7 m9 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g17 _k36 8 m9 m5 x1 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·exact False.elim (FQ.f1 _k26 2 o8 q1)
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·exact False.elim (FQ.f7 _k30 5 m6 m8 hg high.eq high.w2 q0 j9 q4)
      ·exact FQ.g17 _k36 9 m9 x1 x7 m1 yn ie high.eq q3 wax0 wax1 wax2 q6 q0 j9 o3 q4
     ·exact False.elim (FQ.f6 _k29 5 m6 x1 high.w2 q0 j9 j4)
     ·exact False.elim (FQ.f6 _k29 6 ie high.w2 q0 j9 j0)
     ·exact False.elim (FQ.f6 _k29 6 ie high.w2 q0 j9 j0)
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g17 _k36 10 m9 x0 x1 x7 ut uv av ay ie lm high.eq high.w2 q3 wax0 y7 j1
    ·obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g17 _k36 11 m9 x0 x1 x7 ut uv av ay ie lm high.eq high.w2 q3 wax1 ge8 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 12 x0 m5 m7 x3 x9 u0 x7 ut av yn ie high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 13 x0 m5 m7 x9 u0 x7 un ut av yn ie high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k36 14 x0 m5 x9 u0 x7 un ut av yn ie lm high.eq high.w2 q3 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def h8:=m 4 (a (s v3 v4) v7)
def h9:=a (a (a (a (a (a (a (a (m 3988745929 (s v0 v1)) (m 3988745929 v1)) (m (-9999999700) v2)) (m 2866201591 v3)) (m 3206822106 (s v4 v5))) (m (-5991335457) v6)) (m (-1122544058) (s v7 v5))) (m 41759779 (s (a (s v8 v9) (m 2 v10)) (m 2 v5)))) (m 1391408779 v11)
def ha:=m 5 (a (a (s (m 8 v3) (m 4 v7)) v8) v6)
def hb:=m 2 (k 16)
def hc:=m 6 (k 16)
def hd:=m (-4) (k 16)
def he:=s (a (m 3 v6) v2) (m 2 v0)
def hf:=m 3 (k 16)
def hg:=a z0 z1
def hh:=m 2 v12
def hi:=a (k 5) z1
def hj:=m 4 (a (s v4 v7) v5)
def hk:=m (-6) (k 16)
def hl:=m 2 (k 5)
def hm:=s v1 v2
def hn:=s v4 v6
def ho:=m 4 v12
def hp:=s (a (a (s (m 2 v4) v7) z1) v6) v8
def eI:=L hb v0
def eJ:=E v0 (k 16)
def ei:=L (k 2) v0
def dW:=L v0 z0
def gn:=L (k 2) v1
def gy:=L (s v1 (m 2 v0)) (m 4 z0)
def e:=L z0 v0
def bE:=L (a v1 v0) z1
def B:=L z0 v2
def h0:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def eK:=L hi v4
def eU:=L v3 z1
def f1:=L (k 16) v0
def fb:=E v1 (s (a (m 2 v0) v2) v3)
def fd:=E (m 4 (a (s v4 v3) v1)) hc
def ff:=L (k 3) v2
def fj:=L (a (k 13) z1) v4
def ee:=L v3 (k 12)
def fr:=L (a (a v1 v2) v0) z1
def fx:=L z0 (a (a v3 v4) v2)
def fz:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def fA:=L (s v5 v1) (m 2 z1)
def bL:=L v0 z1
def el:=L (a v1 v2) z1
def bC:=L (k 16) v3
def fP:=L (s (m 4 v3) (m 2 (a v4 v1))) v5
def fR:=L v5 hf
def ck:=E v2 z1
def g1:=L (s v4 v0) (m 2 (k 3))
def g8:=L (a v1 v0) v4
def gg:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def gh:=L v5 (k 10)
def j:=L z0 v1
def eA:=L (a v2 v1) z1
def gi:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def gj:=L (s v4 v0) hl
def gk:=L (k 3) v5
def eB:=L hm v1
def gl:=E v4 (s (a (m 2 v3) v1) v5)
def gm:=L (s (a (a (s (m 2 v5) v4) z1) v0) v1) z0
def go:=L (m 2 hg) hm
def gp:=L v4 (k 22)
def gq:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gr:=E v4 z1
def dX:=E v5 z1
def gs:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gu:=L (a v0 v1) v2
def gv:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def gw:=E v1 z1
def gx:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def gz:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gA:=E v5 (s (a (m 2 v1) v2) v0)
def gB:=E v1 (k 16)
def gC:=E (m 4 (a (s v6 v0) v5)) hc
def gD:=L (s v0 v4) hl
def gE:=L (a (k 10) z1) v0
def eC:=L v6 (k 13)
def gF:=L v3 z0
def gG:=L (a v4 v0) v5
def gH:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def gI:=L (m 2 hi) (s v6 v5)
def gJ:=L (m 2 (a z1 z1)) hm
def gK:=L v6 (k 12)
def gL:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def gM:=E v6 (s (a (m 2 v3) v2) v4)
def gN:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def gO:=L v4 (k 10)
def gP:=L (s v2 v3) v2
def eD:=L (k 16) v4
def gQ:=L (a v1 v0) v5
def gR:=G (m 2 (s (m 3 v6) (m 2 v4))) (a (m 3 (s v2 v1)) v5)
def gS:=L (m 2 hg) (s v2 v3)
def gT:=L v6 (k 11)
def dd:=L (a v1 v0) v2
def de:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def df:=E v6 (s (a (m 2 v4) v5) v3)
def dg:=E v4 (k 16)
def gU:=L (a (k 22) z1) v6
def z:=L v2 z0
def gV:=E v4 (s (a (m 2 v3) v5) v6)
def gW:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def eE:=L (s v6 v0) hl
def dh:=L z0 v3
def dY:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dZ:=L (k 16) v6
def eF:=L (a v7 z1) v5
def e0:=E v5 (s (a (m 2 v6) v2) v7)
def gX:=E hj (m 0 (k 16))
def gY:=E hj (m 1 (k 16))
def gZ:=E hj (m 5 (k 16))
def h1:=L v4 (k 9)
def e1:=E (m 4 (a (s v7 v3) v6)) hc
def eG:=L v7 (k 13)
def h2:=L (a v1 (m 3 v3)) v4
def h3:=L (k 16) v5
def h4:=G (m 2 (s (m 3 v6) (m 2 v5))) (a (m 3 (s v4 v2)) v0)
def eH:=L (k 2) v7
def h5:=L (s v7 (m 2 v3)) (m 4 z0)
def h6:=L (a v0 (m 3 v1)) v2
def h7:=E v4 (s (a (m 2 v3) v2) v5)
def eL:=E (m 4 (a (s v6 v5) v4)) hc
def eM:=L (s v7 (m 2 v1)) (m 4 z0)
def eN:=L (a (k 13) z1) v6
def eO:=L v5 (k 12)
def eP:=L v7 (k 12)
def eQ:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def eR:=E v5 (s (a (m 2 v2) v3) v1)
def eS:=E v2 (k 16)
def eT:=E (m 4 (a (s v6 v1) v5)) hc
def cX:=L v7 z0
def eV:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def e3:=L v1 (a z1 hm)
def e4:=L (a v3 v0) v4
def e5:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def e6:=E v7 (s (a (m 2 v6) v1) v5)
def eW:=L (s (a (a (s (m 2 v5) v7) z1) v4) v1) z0
def eX:=L hm (m 2 z0)
def eY:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def eZ:=E v6 (s (a (m 2 v4) v2) v8)
def f0:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 16))
def f2:=L (s v8 v0) hl
def f3:=E v6 (k 16)
def f4:=E (m 4 (a (s v8 v5) v7)) hc
def f5:=L (m 2 hi) (s v5 v4)
def f6:=L v8 (k 13)
def f7:=L hm (m 2 z1)
def f8:=L (m 5 v6) (a (a (s (a (m 4 v4) (m 4 v3)) (m 2 v2)) (m 5 v1)) (k 2))
def e7:=L (k 2) v8
def f9:=L (s v8 (m 2 v9)) (m 4 z0)
def fa:=L v10 (k 65)
def fc:=L (s (a (a (s (m 5 (a (a (s (m 8 v7) (m 4 v6)) v5) v2)) (m 4 v8)) (m 10 v9)) (m 48 v1)) (k 28)) v10
def b4:=T (a (a (a (a h9 (m 710452394 v12)) (m 124648301 v13)) (m 29566791 v14)) (m 118408732 v15)) z0
def d:=L z0 v11
def b9:=L z0 v12
def e8:=L v6 v4
def b3:=L z0 v5
def f:=L (m 2 v5) v10
def h:=L z0 (s v8 v9)
def cd:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def ce:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def cz:=L (m 2 v2) (a v3 v0)
def e9:=E (a (s v3 v4) v7) z0
def b:=L z0 v13
def x:=L z0 v14
def fe:=L z0 v15
def b0:=L (k 16) v12
def cf:=L hk v15
def b6:=L (n (k 16)) v13
def cY:=L v7 (a v4 v0)
def bx:=E h8 (k 16)
def ea:=L hd v14
def q:=L hd v15
def eb:=E h8 hb
def fg:=L (m (-8) (k 16)) v14
def ec:=L hf h8
def fh:=L (m (-12) (k 16)) v14
def fi:=L (n v0) v3
def bj:=L (m 3 h8) v14
def cZ:=E h8 (n (k 16))
def d0:=L (m 2 (a z1 z1)) hn
def b2:=L v5 z0
def bm:=L (m 4 hg) (s v10 (m 2 v5))
def bk:=L v6 z1
def l:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r:=L v8 (a z1 (s v8 v9))
def d1:=L (a (a v6 v0) v2) z1
def fk:=L (s (m 2 v7) (m 2 v0)) v8
def cg:=L h8 (n (k 16))
def ed:=L hg v7
def bl:=L z0 v10
def fl:=L v3 (s v8 (m 2 v7))
def fm:=L (s v8 v9) (m 2 z0)
def dI:=L z0 (a (a v3 v7) v0)
def dJ:=L (m 2 hg) (s v8 v9)
def fo:=L (a (s v8 (m 2 v7)) z1) v3
def fp:=L (a v4 (m 2 v7)) (m 2 v8)
def d2:=L v5 (a v3 v0)
def fq:=L z1 v5
def d3:=L (k 2) v10
def dK:=L (k 3) v8
def fs:=L (k 4) (s (m 2 v3) v7)
def ef:=E v6 z0
def ft:=L z0 v7
def fu:=L v2 (a v3 v7)
def y:=L (a v2 (m 3 v5)) v8
def fv:=L h8 (m (-2) (k 16))
def fw:=L (a hk (m 0 h8)) v15
def c:=T (a (a (a (a (a (a h9 (m 8075613497 v6)) (m (-2540825283) v12)) (m 710452394 v13)) (m 124648301 v14)) (m 29566791 v15)) (m 118408732 v16)) z0
def W:=L (n (k 16)) v14
def ba:=L (a v2 v5) z1
def bg:=L (s v12 (k 16)) v11
def g:=L (a v0 v2) v6
def eg:=L (a (m (-12) (k 16)) (m 3 h8)) v15
def eh:=L (a hk (m 0 h8)) v16
def d4:=L (s hh v0) v4
def A:=L z0 v6
def bh:=L z0 v8
def fy:=L h8 z0
def d5:=L (a hh v8) (a v7 v4)
def b5:=L v5 z1
def bz:=L (m (-12) (k 16)) v15
def o:=L hk v16
def cA:=L v12 v4
def cB:=L hb v12
def dL:=E v11 v12
def d6:=E v12 hf
def d7:=L hh (m 3 v11)
def dM:=L (a v0 v2) z1
def dN:=L (m 4 (k 16)) v12
def d8:=L (m 4 (k 16)) v11
def ej:=L hb h8
def dO:=L (s (m 3 h8) (m 15 (k 16))) v15
def fB:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def d9:=L (a (k 16) v6) v4
def dP:=L v7 v4
def fC:=L (m 5 (k 16)) h8
def ek:=L (m 7 (k 16)) h8
def b7:=E v3 (s v4 v7)
def dQ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def w:=E v12 (k 16)
def ch:=L hb v14
def ci:=L (m 9 (k 16)) v15
def cC:=L hf v16
def fD:=L (m 2 (a (k 3) z1)) hn
def fE:=L hi v7
def fF:=L (a z1 z1) v3
def bA:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def cD:=L (m 2 v5) (a v4 v0)
def bB:=L (m 2 v2) v4
def fG:=L (m 4 (k 16)) v14
def em:=L (m 15 (k 16)) v16
def fH:=L (a v4 z1) v7
def t:=E v7 (s (a hh v8) v4)
def fI:=L (m (-9) (k 16)) v15
def fJ:=E h8 hf
def dR:=L (m 0 (k 16)) v16
def fK:=E h8 (m 4 (k 16))
def da:=L (m (-3) (k 16)) v15
def bM:=E h8 (m 5 (k 16))
def bN:=L (m 0 (k 16)) v15
def br:=L (m (-2) (k 16)) v16
def fL:=L (a (k 9) z1) v3
def dS:=L hg v0
def bs:=L (m 2 hi) hn
def fM:=L v3 (k 10)
def fN:=L (a (k 10) z1) v3
def fO:=L v8 z1
def en:=L hp he
def cj:=L (m 5 v7) (a (a (s (a ho (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def b1:=E h8 hc
def db:=L v3 (k 13)
def dT:=L hg v6
def bt:=L (a (k 13) z1) v3
def cE:=L (a (k 12) z1) v4
def cF:=L (a (k 10) z1) v4
def eo:=L (a (k 12) z1) v3
def dU:=L hn hl
def ep:=L (m 2 (a z1 z1)) (s v8 v9)
def bD:=L v10 z0
def fQ:=L he hp
def fS:=L z0 (s (a (s (m 2 v4) v7) v6) v8)
def bO:=G (m 2 (s (m 3 v4) hh)) (a (m 3 (s v8 v0)) v6)
def er:=L he z1
def fT:=L (a (k 11) z1) v4
def fU:=L (a (k 22) z1) v7
def fV:=L hn (m 2 (k 6))
def fW:=L (m 2 (a (k 6) z1)) hn
def fX:=E v8 z1
def cG:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def fY:=L (m (-8) (k 16)) v15
def fZ:=L (m 8 (k 16)) h8
def g0:=E v12 hb
def dV:=L hd v16
def es:=L (m (-5) (k 16)) v15
def bP:=L (m 4 (s (s (a v8 hh) v7) v4)) v17
def et:=L v17 (k 16)
def cl:=L (s ho (m 2 (a v4 v0))) v17
def eu:=L hb v15
def ev:=L v17 hb
def ew:=L v17 hf
def g2:=L v7 (k 5)
def bQ:=L (s v17 (k 16)) v14
def g3:=L (a (s ha (m 18 v10)) (m 10 v5)) v17
def g4:=L (s v10 (m 2 v5)) (m 4 z0)
def g5:=L v17 (k 65)
def dc:=L (s (a (a (s ha (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v17
def ey:=L v17 (k 82)
def ez:=L v17 (k 49)
def g6:=L (s (s (a ha (m 35 v6)) (k 25)) (m 21 v0)) v17
def g7:=L v17 (k 71)
def cm:=L (a hd (m 2 v17)) v16
def cn:=L (a (m (-3) (k 16)) (m 3 v18)) v15
def g9:=L (m 4 (s (s (a v8 hh) v7) v4)) v18
def co:=L (s ho (m 2 (a v4 v0))) v18
def ga:=L (a hd (m 2 v18)) v16
def gb:=L (a (m (-3) (k 16)) (m 3 v17)) v15
def gc:=L v17 (s ho (k 16))
def gd:=L ho v14
def gf:=L ho v17
def i:Int:=167039116
def D:Int:=83519558
def I:Int:=118267164
def J:Int:=2841809576
def M:Int:=334078232
def N:Int:=473634928
def U:Int:=498593204
def V:Int:=5565635116
def b8:Int:=2782817558
def bb:Int:=120741232152
def bc:Int:=1420904788
def bd:Int:=236817464
def be:Int:=249296602
def bf:Int:=59133582
def bi:Int:=8671190424
def bn:=-2866201591
def bo:Int:=15954982596
def bp:Int:=2505586740
def bq:Int:=501117348
def bu:Int:=39999998800
def bv:Int:=4001516980
def bw:Int:=41759779
def bF:Int:=250558674
def bG:Int:=40247077384
def bH:Int:=5318327532
def bI:Int:=7104523920
def bJ:Int:=7977491298
def bK:Int:=82883787716
def bR:Int:=122898940716
def bS:Int:=1774007460
def bT:Int:=2157741684
def bU:Int:=2866201591
def bV:Int:=40015169800
def bW:Int:=42627143640
def bX:Int:=4335595212
def bY:Int:=45879057124
def bZ:Int:=5011173480
def ca:Int:=6073023697
def cb:Int:=7478898060
def cc:Int:=83484526740
def cp:Int:=118408732
def cq:Int:=124648301
def cr:Int:=1391408779
def cs:Int:=29566791
def ct:Int:=30724739379
def cu:Int:=326752960
def cv:Int:=710452394
def cw:Int:=747889806
def cx:Int:=835195580
def cy:Int:=93348398052
def cH:Int:=1083898803
def cI:Int:=1252793370
def cJ:Int:=1420904784
def cK:Int:=1495779612
def cL:Int:=15628229636
def cM:Int:=177400746
def cN:Int:=19999999400
def cO:Int:=208798895
def cP:Int:=3413859931
def cQ:Int:=354801492
def cR:Int:=417597790
def cS:Int:=4262714364
def cT:Int:=710452392
def cU:Int:=7977491858
def cV:Int:=8003033960
def cW:Int:=8525428728
def di:Int:=13655439724
def dj:Int:=14209047880
def dk:Int:=1426010307
def dl:Int:=147833955
def dm:Int:=15787943480
def dn:Int:=15954983716
def dp:Int:=16006067920
def dq:Int:=16696905348
def dr:Int:=1670391160
def ds:Int:=2368174640
def dt:Int:=2492966020
def du:Int:=2659163766
def dv:Int:=27828175580
def dw:Int:=28415056773
def dx:Int:=3552261960
def dy:Int:=3552261970
def dz:Int:=4168556096
def dA:Int:=5081650566
def dB:Int:=591335820
def dC:Int:=592043660
def dD:Int:=6219006723
def dE:Int:=623241505
def dF:Int:=7930684856
def dG:Int:=8337112160
def dH:Int:=8337112192
def e2:=-207037825
@[reducible] def c0:List FQ.C:=[p [eI,eJ] [1,1],p [ei,dW] [1,1],p [dW,ei] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dW,gn,gy] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [e,bE,B,h0,eK,eU] [7,3,1,1,1,2],p [f1,fb,fd,ff,fj,ee] [8,-4,1,4,4,8]]
@[reducible] def c3:List FQ.C:=[p [e,fr,fx,fz,fA] [4,4,4,1,4],p [bL,el,bC,fP,fR,ck,g1] [2,2,4,1,1,-2,2],p [e,bE,B,bC,g8,gg,gh] [3,2,3,4,1,1,6],p [bL,j,eA,bC,gi,gj,gk] [5,3,3,4,1,6,3],p [e,eB,bC,gl,gm,go,gp] [1,1,4,-2,1,1,3],p [bL,j,gq,gr,dX,gs] [2,1,1,-3,1,1],p [gu,gv,gw,dX,gx] [1,1,-5,1,1]]
@[reducible] def c4:List FQ.C:=[p [gz,gA,gB,gC,gD,gE,eC,gF] [4,12,8,-3,4,4,12,12],p [e,eB,bC,gG,gH,gI,gJ,gK] [3,3,4,3,1,2,3,8],p [e,bE,B,bC,gL,gM,gN,gO] [3,3,5,6,1,-1,1,9],p [e,bE,gP,eD,gQ,gR,gS,gT] [3,2,3,4,1,1,3,6],p [e,dd,de,df,dg,gU,ee,z] [3,3,1,3,2,3,3,2],p [bL,el,bC,gV,gW,ck,dX,eE] [3,1,2,-1,1,-5,-1,3]]
@[reducible] def c5:List FQ.C:=[p [e,bE,B,dh,dY,dZ,eF,e0,gX] [14,6,1,2,2,2,5,-1,1],p [e,bE,B,dh,dY,dZ,eF,e0,gY] [14,6,1,2,2,2,5,-1,1],p [e,bE,B,dh,dY,dZ,e0,gZ,h1] [56,24,4,8,8,8,-4,-1,20],p [e,dd,de,df,dg,e1,eG,z] [12,12,4,12,8,-3,12,8],p [bL,j,eA,h2,h3,h4,eH,h5,eE] [10,12,6,6,8,2,9,9,12],p [e,h6,bC,h7,eL,eH,eM,eN,eO] [4,4,8,-4,1,6,6,4,8],p [e,bE,dd,de,df,dg,e1,eP] [12,8,4,4,12,8,-3,12],p [bL,eQ,eR,eS,eT,cX,eV,eC] [14,4,12,8,-3,6,6,12],p [e,e3,e4,e5,e6,eW,eX] [3,1,3,1,2,2,1]]
@[reducible] def c6:List FQ.C:=[p [bL,j,B,dh,eD,eY,eZ,f0,f2,cX] [8,8,4,4,12,2,-6,1,10,8],p [e,e3,e4,e5,e6,f3,f4,f5,f6,f7] [3,1,3,1,4,4,-1,2,4,1]]
@[reducible] def c7:List FQ.C:=[p [e,dd,de,df,f8,dg,e1,e7,f9,fa,fc,eG] [292,292,92,316,80,584,-139,8,40,8,8,236]]
@[reducible] def c8:List FQ.C:=[p [b4,d,e,b9,e8,b3,f,h,cd,ce,cz,e9,b,x,fe] [1,cr,280,cv,1073023847,21749912,D,bw,1011254201,3907057409,81688240,-2784513351,cq,cs,cp],p [b4,d,e,e8,b3,f,h,cd,ce,cz,e9,b,x,b0,cf] [1,cr,280,1073023847,21749912,D,bw,1011254201,3907057409,81688240,-2784513351,cq,cs,cv,cp],p [b4,d,b6,e,B,b9,b3,f,h,cd,ce,cY,bx,ea,q] [4,V,U,1120,dF,J,bi,M,i,dH,cL,cu,bn,I,N],p [b4,d,b6,e,B,b3,f,h,cd,ce,cY,bx,ea,b0,cf] [4,V,U,1120,dF,bi,M,i,dH,cL,cu,bn,I,J,N],p [b4,d,b6,e,B,b9,b3,f,h,cd,ce,cY,eb,fg,cf] [4,V,U,1120,dF,J,bi,M,i,dH,cL,cu,bn,I,N],p [b4,d,b6,e,B,b9,b3,f,h,cd,ce,cY,ec,fh,cf] [4,V,U,1120,dF,J,bi,M,i,dH,cL,cu,bU,I,N],p [b4,d,b6,e,fi,b9,h,bj,cZ,q,z,d0,b2,bm,cX] [4,V,U,15628230756,cu,J,i,I,-3139314843,N,bu,23965341828,cV,M,cL],p [b4,d,b6,bk,B,j,l,b9,r,d1,fk,cg,bj,q,b2,bm,ed] [2,b8,be,1574052565,14700713737,ca,ca,bc,D,10408618349,D,dk,bf,bd,bv,i,10408618909],p [b4,d,b6,e,j,l,b9,bl,r,bj,cZ,q,z,d0,b2,fl,fm] [20,dv,dt,30929711912,16281735556,16281735556,dj,dr,30929706312,dB,-15696574215,ds,134873051776,119826709140,43355952120,30929706312,30094510732],p [b4,d,b6,e,b9,bl,dI,bj,cZ,q,z,d0,b2,dJ,cX] [4,V,U,15628230756,J,M,cu,I,-3139314843,N,bu,23965341828,bi,i,bo],p [b4,d,b6,bk,B,j,l,b9,bl,d1,cg,bj,q,b2,dJ,ed] [2,b8,be,1741091681,14533674621,ca,ca,bc,i,10241579233,dk,bf,bd,bX,D,10241579793],p [b4,d,b6,bk,e,j,l,b9,bl,r,cg,bj,q,z,b2,fo,fp] [6,8348452674,cw,35948012742,250560354,7893971740,7893971740,cS,bq,bF,9503220265,cM,cT,28424111240,13006785636,41550956078,20900757376],p [b4,d,b6,bk,e,b9,d2,r,cg,bj,q,z,d0,fq,d3,dK] [2,b8,be,7814114818,560,bc,bJ,D,383871283,bf,bd,cN,dz,3641896086,i,D],p [b4,d,b6,e,b9,bl,h,bj,cZ,q,ck,fs,b2,ef,ft] [2,b8,be,cU,bc,i,D,bf,dk,bd,cN,ca,bX,11982670914,10241579793],p [b4,d,b6,e,b9,bl,h,cz,cg,bj,q,ck,b2,ef,fu] [2,b8,be,560,bc,i,D,bJ,dk,bf,bd,-123539292,bX,11982670914,dz],p [b4,d,b6,e,f,y,d2,h,r,d1,cz,dI,cg,bj,b0,cf] [14,19479722906,1745076214,54698807646,1169273812,65379850,27814479310,519257056,65379850,83878696398,28027959776,29179892672,9982072149,413935074,9946333516,1657722248],p [b4,d,b6,e,b9,f,y,d2,h,r,d1,cz,dI,bj,fv,fw] [14,19479722906,1745076214,54698807646,9946333516,1169273812,65379850,27814479310,519257056,65379850,83878696398,28027959776,29179892672,413935074,9982072149,1657722248]]
@[reducible] def c9:List FQ.C:=[p [c,W,bk,j,l,b,b3,f,ba,d2,h,bg,b0,g,eg,eh,d4] [1,cq,767742294,767742566,767742566,cv,3761768563,D,4077009102,1685517951,bw,cr,4554624724,2852020334,cs,cp,2852020614],p [c,W,A,B,bh,j,l,b,f,y,h,bg,b0,g,fy,eg,eh,d5] [60,cb,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cc,176832924792,bR,12055569831,bS,bI,122898957516],p [c,W,bk,j,l,b,b5,f,ba,y,r,bg,b0,g,bx,bz,o,d4] [4,U,5318326444,bH,bH,J,2597705660,M,4904210952,i,i,V,22713213432,13655438604,e2,I,N,di],p [c,W,A,B,j,l,b,b3,f,y,h,bg,b0,g,bx,bz,o,d5] [20,dt,719247228,42920948280,bG,bG,dj,bK,dr,40966319172,cx,dv,58944308264,40966313572,5792530737,dB,ds,40966319172],p [c,W,e,j,l,b,b3,f,ba,h,g,cA,bx,bz,cB,dL,o] [4,U,8337113280,bH,bH,J,2386542552,M,10389576512,i,dG,di,e2,I,9057773708,-5565635116,N],p [c,W,e,j,l,b,b3,f,ba,h,g,cA,bx,bz,d6,d7,o] [12,cK,25011339840,bo,bo,cW,7159627656,1002234696,31168729536,bq,25011336480,40966319172,-621113475,cQ,-21607686008,V,cJ],p [c,W,dM,j,l,b,b5,f,ba,y,r,g,bx,bz,dN,d8,d4,o] [4,U,5318326444,bH,bH,J,2597705660,M,4904210952,i,i,dG,e2,I,17147578316,V,di,N],p [c,W,A,B,bh,j,l,b,f,y,h,g,bx,bz,dN,d8,d5,o] [60,cb,bT,bY,bK,bb,bb,bW,bZ,bV,bp,bR,17377592211,bS,cy,cc,122898957516,bI],p [c,bk,j,l,b,b5,f,ba,y,r,bg,b0,g,ej,dO,x,o,d4] [4,5318326444,bH,bH,J,2597705660,M,4904210952,i,i,V,22713213432,13655438604,561839317,I,U,N,di],p [c,A,e,j,b,f,y,h,bg,b0,g,fB,d9,ej,dO,x,o,d5] [24,11643230636,96251900184,27933990874,17050857456,2004469392,dp,1002234696,33393810696,4426139744,112257961384,27933990874,45944528186,5359023061,709602984,2991559224,2841809568,dp],p [c,W,e,b,b3,f,ba,h,bg,g,cA,d9,dP,dO,ec,o] [4,U,28031542052,J,19920406504,M,27923440464,i,V,12076558336,4597666016,3739446176,bo,I,3221003083,N],p [c,W,e,b,b3,f,ba,h,bg,g,cA,d9,dP,fC,q,o] [4,U,28031542052,J,19920406504,M,27923440464,i,V,12076558336,4597666016,3739446176,bo,bU,I,N],p [c,W,e,b,b3,f,ba,h,bg,g,cA,d9,dP,ek,bz,o] [4,U,28031542052,J,19920406504,M,27923440464,i,V,12076558336,4597666016,3739446176,bo,bU,I,N],p [c,d,e,b,bl,h,g,b7,dQ,w,ch,ci,cC,ck,b2,fD] [1,cr,5498138251,cv,D,bw,5498137971,bn,1329581883,2540825283,cq,cs,cp,-816465803,2167797606,cP],p [c,d,B,j,l,b,b5,f,y,r,g,b7,w,ch,ci,cC,fE,fF] [1,cr,223403411,2024341323,2024341323,cv,1875479153,D,bw,bw,2084278040,3206822106,2540825283,cq,cs,cp,4108619371,2024341051],p [c,d,A,bA,j,l,b,f,cD,h,g,b7,bB,w,fG,ci,em] [10,13914087790,10838990750,1145668169,11004482492,11004482492,7104523940,cx,10003792450,cR,10003789650,-2070378250,22989138691,25408252830,1246483010,295667910,1184087320],p [c,d,B,bh,j,l,b,f,y,h,b0,g,fH,t,eb,x,fI,o] [12,dq,10182757544,16648682266,24292095876,24292095876,cW,1002234696,cV,bq,18813529056,25011336480,359623614,-24651716226,3547443165,cK,cQ,cJ],p [c,d,W,A,B,bh,j,l,b,f,y,h,b0,g,t,fJ,cf,dR] [60,cc,cb,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cy,bR,-122898957516,17377592211,bS,bI],p [c,d,A,B,bh,j,l,b,f,y,h,b0,g,t,fK,x,da,cC] [60,cc,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cy,bR,-122898957516,17377592211,cb,bS,bI],p [c,d,W,dM,bh,b,f,y,h,g,t,w,bM,bN,br,fL,dS] [6,8348452674,cw,43492812980,2251317164,cS,bq,bv,bF,12505668240,-6252834144,2739283410,3247024623,cM,cT,30185308038,79930956794],p [c,d,W,B,j,l,b,r,g,t,w,bM,bN,br,bs,b2,bm,fM] [8,11131270232,997186408,118833039068,32963286300,32963286300,5683619152,M,66979891468,M,20994758728,-6079253017,236534328,947269856,50305667148,dp,668156464,67313971940],p [c,d,W,A,e,b,h,w,bM,bN,br,bs,b2,bm,fN,z] [2,b8,be,8337112176,cU,bc,D,dA,561272029,bf,bd,dz,bv,i,bJ,cN],p [c,d,W,A,e,b,bl,h,g,t,w,bM,bN,br,bs,b2,fO] [4,V,U,8584190744,55954982516,J,M,i,bu,bo,42073266324,bn,I,N,bG,bi,bo],p [c,d,W,A,B,j,l,b,bl,r,b0,g,t,bM,bN,br,b2,e7] [20,dv,dt,719247228,1954629108,bG,bG,dj,dr,cx,31116132684,40966313572,-40966319172,5792530737,dB,ds,43355952120,41801514752],p [c,d,W,bk,e,j,l,b,bl,r,b0,t,bM,bN,br,bs,b2,en] [4,V,U,4258220080,167040236,12842410824,12842410824,J,M,i,12241909628,-11202605380,3555003821,I,N,10143956752,bi,11369644496],p [c,d,W,A,B,j,l,b,b5,r,b0,g,t,bM,bN,br,d3,dK] [20,dv,dt,719247228,1954629108,bG,bG,dj,43355952120,cx,31116132684,40966313572,-40966319172,5792530737,dB,ds,dr,41801514752],p [c,d,b,b5,r,t,cj,w,b1,x,q,o,z,d3,db,dT,bs] [10,13914087790,7104523940,21677976060,cR,cR,cU,58153415842,-7269904125,1246483010,295667910,1184087320,99999997000,cx,417600590,66453232034,29655467918],p [c,d,A,e,b,b5,r,t,w,b1,x,q,o,z,d3,bt,cE] [4,V,dG,dn,J,bi,i,i,10497379364,1080784279,U,I,N,bu,M,dm,bi],p [c,d,b,h,g,w,x,q,b1,o,z,bm,cF,b2,dS,eo] [2,b8,bc,D,4168556080,dA,be,bf,561272029,bd,15831443320,i,dz,bv,12146047938,bJ],p [c,d,e,b,h,w,x,q,b1,o,z,bm,dU,cF,b2,bt] [2,b8,cU,bc,D,dA,be,bf,561272029,bd,cN,i,4168556080,8337112176,bv,bJ],p [c,d,B,b,r,g,t,cj,w,b1,x,q,o,bm,bs,b2,db] [8,11131270232,52906466468,5683619152,M,132906464068,M,32963286300,152847903928,-39042539317,997186408,236534328,947269856,668156464,50305667148,dp,133240544540],p [c,d,A,e,b,r,t,w,b1,x,q,o,z,bm,bs,b2,bt] [4,V,17008302584,dn,J,i,i,10497379364,1080784279,U,I,N,bu,M,bi,cV,dm]]
@[reducible] def c10:List FQ.C:=[p [c,d,b,b5,g,cj,w,b1,x,q,o,z,bm,db,ep,cE] [4,V,J,cV,24531842744,8097365292,42552762300,-8999162557,U,I,N,15468156056,M,24531843864,i,16434477484],p [c,d,A,e,b,b5,r,t,w,b1,x,q,o,z,bm,bt,cE] [4,V,dG,dn,J,cV,i,i,10497379364,1080784279,U,I,N,bu,M,dm,bi],p [c,d,bh,b,f,h,t,w,b1,x,q,o,z,bD,fQ,dU,cF] [4,V,1120,J,bX,i,7977490738,26118282608,bn,U,I,N,32022506942,bv,cU,24292095876,40606697686],p [c,d,A,e,b,f,r,t,w,b1,x,q,o,z,bD,fS,bs] [4,V,17008302584,dn,J,bX,i,8061010856,26285322844,bn,U,I,N,bu,bv,7893971740,16565162164],p [c,d,e,bh,b,f,h,b0,t,b1,x,q,o,z,bD,en,bt] [1,cr,6073023969,521069514,cv,cH,bw,585591785,-1563208534,931972903,cq,cs,cp,11042138720,1000379245,1042139020,6594093203],p [c,d,b,f,r,bO,t,w,b1,x,q,o,z,bD,er,fT,dT] [12,dq,cW,13006785636,bq,dm,47864947788,63068025052,-8598604773,cK,cQ,cJ,119749436046,12004550940,250560354,26013571272,41550961022],p [c,d,dM,b,f,bO,t,w,b1,x,q,o,z,bD,dJ,fU,dT] [12,dq,25011333216,cW,13006785636,24292094788,72876284364,79074092972,-8598604773,cK,cQ,cJ,94988663184,12004550940,bq,25011336576,49303431268],p [c,d,b,f,r,t,cj,w,b1,x,q,o,z,bD,er,cE,fV] [4,V,J,bX,i,i,3157588696,23127734148,bn,U,I,N,39916478682,bv,83520118,26731629026,14902849906],p [c,d,A,e,b,f,r,t,cj,w,b1,x,q,o,z,bD,fW] [4,V,26481068672,167040236,J,bX,i,i,3157588696,23127734148,bn,U,I,N,bu,bv,11828779120],p [c,d,e,b,bl,h,g,t,w,b1,x,q,o,ck,fX,b2,bs] [4,V,64539173260,J,M,i,48584189544,bo,42073266324,bn,U,I,N,-8584190744,bo,bi,bG],p [c,d,W,e,b,f,ba,y,r,g,bO,t,cG,w,ek,fY,o] [108,150272148132,13462016508,293662892196,76728858552,9020112264,95507476608,40191480104,4510056132,329344285928,104242257608,277045348852,153739181240,411530797836,77387442957,3193213428,12788143056],p [c,d,W,e,b,f,ba,y,r,g,bO,t,cG,w,bz,fZ,o] [108,150272148132,13462016508,293662892196,76728858552,9020112264,95507476608,40191480104,4510056132,329344285928,104242257608,277045348852,153739181240,411530797836,3193213428,77387442957,12788143056],p [c,W,A,j,l,b,b3,f,y,h,g,bO,t,cG,g0,dL,da,dV] [2,be,1616599586,bU,bU,bc,5800401596,i,3267306192,D,3267305632,715349138,-1121258778,500145303,-2805081100,-2782817558,bf,bd],p [c,W,A,j,l,b,b3,f,y,h,g,bO,t,cG,d6,d7,da,dV] [6,cw,4849798758,8598604773,8598604773,cS,17401204788,bq,9801918576,bF,9801916896,2146047414,-3363776334,1500435909,-5632425742,b8,cM,cT],p [c,W,A,j,l,b,b3,f,y,h,g,bO,t,cG,dN,d8,da,dV] [2,be,1616599586,bU,bU,bc,5800401596,i,3267306192,D,3267305632,715349138,-1121258778,500145303,22263542,b8,bf,bd]]
@[reducible] def c11:List FQ.C:=[p [c,d,A,B,bh,j,l,b,f,y,h,b0,g,b7,x,es,bP,et,br] [60,cc,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cy,bR,69510368844,cb,bS,ct,ct,bI],p [c,d,bk,j,l,b,b5,f,ba,y,r,b0,g,b7,x,es,cl,et,br] [2,b8,2659163222,du,du,bc,1298852830,i,2452105476,D,D,8573789158,6827719302,-414075650,be,bf,cP,cP,bd],p [c,d,A,B,bh,j,l,b,f,y,h,b0,g,b7,ch,eu,bP,ev,dR] [60,cc,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cy,bR,69510368844,cb,bS,ct,ct,bI],p [c,d,bk,j,l,b,b5,f,ba,y,r,b0,g,b7,ch,eu,cl,ev,dR] [2,b8,2659163222,du,du,bc,1298852830,i,2452105476,D,D,8573789158,6827719302,-414075650,be,bf,cP,cP,bd],p [c,d,A,B,bh,j,l,b,f,y,h,b0,g,b7,ch,ci,bP,ew,cC] [60,cc,bT,bY,bK,bb,bb,bW,bZ,bV,bp,cy,bR,69510368844,cb,bS,ct,ct,bI],p [c,d,e,b,b5,f,y,r,b0,g,b7,ch,ci,cl,ew,cC,g2,z] [2,b8,544,bc,3750958306,i,D,D,19210444222,4168556080,-5732403182,be,bf,ca,ca,bd,bJ,15747923762],p [c,d,A,bA,j,l,b,f,y,cD,h,g,b7,bB,bQ,w,ci,bP,em] [6,8348452674,7999174062,1136134785,6702408136,6702408136,cS,bq,2991559224,1514936634,bF,4506494178,752145866,12846156127,cw,9261833250,cM,cw,cT],p [c,d,A,e,b,b5,r,t,w,b1,x,q,o,z,g3,g4,g5,bt] [5,6957043895,15840884215,19943729645,dy,38185161328,cO,5628292910,23960712235,5415600860,dE,dl,dC,49999998500,cH,19092580664,cH,79349363515],p [c,d,b,h,g,t,w,x,q,b1,o,z,dc,cF,b2,ey,dS,eo] [8,11131270232,5683619152,M,17509419900,cx,21996993424,997186408,236534328,2871484801,947269856,62490577700,i,15003833224,15671989688,i,57437264900,41097116572],p [c,d,e,bh,b,h,w,x,q,b1,o,z,dc,dU,cF,b2,ey,bt] [2,b8,9981961250,cO,bc,D,dA,be,bf,770070924,bd,cN,bw,4377354975,7710715491,3917997422,bw,10483078038],p [c,d,b,b5,g,t,cj,w,b1,x,q,o,z,dc,ez,db,ep,cE] [12,dq,cW,23507984532,83701394750,cI,28718632450,147870019936,-31591063361,cK,cQ,cJ,36298601650,bF,bF,81947487392,bq,51224382286],p [c,d,A,e,b,b5,r,t,w,b1,x,q,o,z,dc,dK,ez,bt] [4,V,8754709950,19963922500,J,7835994844,i,-3333360516,3496580100,2373481977,U,I,N,bu,D,3917997422,D,24299516592],p [c,d,A,b,f,r,g,t,w,b1,x,q,o,z,bD,g6,g7,bt] [5,6957043895,50959197102,dy,5419494015,cO,2818145218,5628292910,23960712235,5415600860,dE,dl,dC,47181853282,5001896225,cH,cH,79349363515]]
@[reducible] def c12:List FQ.C:=[p [c,e,bA,j,l,b,b3,f,y,h,bg,g,dQ,bB,bQ,cB,cm,cn,bP,g9] [30,8508413040,7288983546,dw,dw,21313571820,102037054980,bp,54019936560,cI,41742263370,62528341200,14901078145,5093586784,3739449030,73557378000,dx,887003730,10843972950,2661011190],p [c,e,bA,j,l,b,b3,f,y,h,bg,g,dQ,bB,bQ,cB,cm,cn,bP,co] [30,13830435420,7288983546,dw,dw,21313571820,70104920700,bp,43375891800,cI,41742263370,62528341200,11353063225,17511639004,3739449030,62913333240,dx,887003730,10843972950,2661011190],p [c,A,bA,j,l,b,b3,f,y,h,bg,g,b7,bB,bQ,cB,ga,gb,co,bP] [15,11358730440,2508618729,19193464267,19193464267,10656785910,8391383970,cI,12800920440,626396685,20871131685,19905440160,5428379585,20259888916,1869724515,22569641160,1776130980,443501865,dx,3200230110],p [c,e,bA,j,l,b,f,cD,h,g,b7,bB,bQ,cB,cm,cn,cl,co,dL] [5,917833995,214451346,dD,dD,dy,cR,5001896225,cO,10421390200,-1035189125,7351290704,dE,3256240240,dC,dl,1807328825,443501865,-6957043895],p [c,bk,j,l,b,b5,f,ba,y,r,g,b7,bQ,cm,cn,cl,co,d6,d7,gc] [6,7977489666,bJ,bJ,cS,3896558490,bq,7356316428,bF,bF,20483157906,-1242226950,cw,cT,cM,9709377555,532202238,-1124670730,b8,7540582965],p [c,A,bA,j,l,b,f,cD,h,g,b7,bB,cm,cn,co,d6,d7,gd,gf] [30,27194949870,2904802269,34077851952,34077851952,21313571820,bp,30011377350,cI,35333391330,-6211134750,64177595931,dx,887003730,2661011190,-5623353650,13914087790,3739449030,bI],p [c,e,bA,j,l,b,f,cD,h,bg,g,b7,bB,bQ,cm,cn,cl,co,d8] [5,917833995,214451346,dD,dD,dy,cR,5001896225,cO,3700803655,10421390200,-1035189125,7351290704,dE,dC,dl,1807328825,443501865,3256240240]]
end _F555_3
private theorem _k39:FQ.allOk 1 _F555_3.c0=true:=by decide +kernel
private theorem _k40:FQ.allOk 2 _F555_3.c1=true:=by decide +kernel
private theorem _k41:FQ.allOk 5 _F555_3.c2=true:=by decide +kernel
private theorem _k42:FQ.allOk 6 _F555_3.c3=true:=by decide +kernel
private theorem _k43:FQ.allOk 7 _F555_3.c4=true:=by decide +kernel
private theorem _k44:FQ.allOk 8 _F555_3.c5=true:=by decide +kernel
private theorem _k45:FQ.allOk 9 _F555_3.c6=true:=by decide +kernel
private theorem _k46:FQ.allOk 11 _F555_3.c7=true:=by decide +kernel
private theorem _k47:FQ.allOk 16 _F555_3.c8=true:=by decide +kernel
private theorem _k48:FQ.allOk 17 _F555_3.c9=true:=by decide +kernel
private theorem _k49:FQ.allOk 17 _F555_3.c10=true:=by decide +kernel
private theorem _k50:FQ.allOk 18 _F555_3.c11=true:=by decide +kernel
private theorem _k51:FQ.allOk 19 _F555_3.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at134:MixRules62 .aux 16 ⟨3988745929,3988745929,-9999999700,2866201591,3206822106,-5991335457,-1122544058,41759779,1391408779,8075613497,0,0,-2540825283,710452394,124648301,0,29566791⟩ 118408732:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·have mixZ:=pickZero73_0 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6,y9⟩|⟨q2,j1,q6,y9,t2⟩
   ·exact FQ.g16 _k47 0 m9 x1 x7 re un ut yn ezr erz kz q5 j2 o7 y9
   ·exact FQ.g16 _k47 1 m9 x1 re un ut yn ezr erz kz q5 j2 o7 y9 t2
  ·have mixZ:=pickZero73_1 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩|⟨q2,j1,q6⟩
   ·exact FQ.g16 _k47 2 m9 x0 x1 m7 x7 un ut yn ezr erz hz.hw q5 j2 j1
   ·exact FQ.g16 _k47 3 m9 x0 x1 m7 un ut yn ezr erz hz.hw q5 j2 j1 q6
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g16 _k47 4 m9 x0 x1 m7 x7 un ut yn ezr erz hz.hw q5 j2 j1
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g16 _k47 5 m9 x0 x1 m7 x7 un ut yn ezr erz hz.hw q5 j2 j1
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,auxSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6⟩|⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with q1|q1
     ·exact False.elim (FQ.f6 _k42 0 m7 ez kwz q5 q1)
     ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
      ·rcases h.zeros60 with ⟨q9,j7⟩|⟨q9,j7⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
        ·exact False.elim (FQ.f2 _k40 0 q4 q9 q7)
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g16 _k47 6 m9 x0 x1 h.q.hK x7 yn j2 q2 q6 q0 q1 q4 q7 q8
         ·exact FQ.g16 _k47 7 m9 x0 m6 m7 x9 u0 x7 ay ez az q5 j2 q6 q4 q7 q8
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact FQ.g16 _k47 8 m9 x0 x1 x9 u0 x7 m1 ay j2 q2 q6 q0 q1 q4 j7 q7
        ·rcases step53 w (0) with q8|q8
         ·exact FQ.g16 _k47 9 m9 x0 x1 x7 m1 kwz j2 q2 q6 q0 q1 q4 q7 q8
         ·exact FQ.g16 _k47 10 m9 x0 m6 m7 x9 u0 x7 m1 ez q5 j2 q6 q4 q7 q8
       ·exact FQ.g16 _k47 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g16 _k47 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g16 _k47 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g16 _k47 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q0 q4 j7 y4
       ·exact FQ.g16 _k47 11 m9 x0 m6 x1 x9 u0 x7 m1 ay q5 j2 q6 q0 q4 j7 y4
      ·exact FQ.g16 _k47 12 m9 x0 m6 x1 x7 uk ay q5 j2 q6 q0 q1 q4 y1 y3
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j0⟩
     ·exact FQ.g16 _k47 13 m9 x0 x1 x7 m1 yn j2 q2 q6 q0 o5 o3 ve q1
     ·exact FQ.g16 _k47 14 m9 x0 x1 x7 m1 yn kz q5 j2 q6 q0 o3 ve j0
   ·exact FQ.g16 _k47 15 m9 x0 x1 ut av uk yn ay ez kz kwz q5 j2 j1 q6
   ·exact FQ.g16 _k47 16 m9 x0 x1 x7 ut av uk yn ay ez kz kwz j2 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have x0:=h.q.hL;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·obtain ⟨q2,j1⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·exact FQ.g17 _k48 0 x0 h.q.he.2 x9 u0 x7 un ut uv uk yn cm hg ie j2 j1 q0
   ·exact FQ.g17 _k48 1 x0 m5 h.q.hv.1 h.q.ha x9 u0 x7 ut av yn cm hg ie q5 j2 j1 q0
  ·rcases h.far1 hg more q5 with q2|q2
   ·obtain ⟨q0,j9,o1⟩:=jointFarOne73 mix q5 (by decide)
    rcases hf with q1|q1
    ·exact FQ.g17 _k48 2 x0 h.q.he.2 x9 u0 x7 um ut uv av ay cm hg ie q5 j2 o1 q1
    ·exact FQ.g17 _k48 3 x0 m5 h.q.hv.1 x9 u0 x7 un ut av yn cm hg ie q5 j2 o1 q1
   ·rcases h.bucket hg with q0|⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9⟩
    ·exact False.elim (FQ.f1 _k39 0 q2 q0)
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g17 _k48 4 x0 x1 x9 u0 x7 un ut uv yn ie gr q5 j2 q2 j9 j4
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g17 _k48 5 x0 x1 x9 u0 x7 un ut uv yn ie gr q5 j2 q0 j9 j4
    ·rcases hf with q1|q1
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g17 _k48 6 x0 h.q.hv.2 x9 u0 x7 um ut uv av ay ie q5 j2 q0 j9 q1 y3
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g17 _k48 7 x0 m5 h.q.hv.1 h.q.ha x9 u0 x7 ut av yn ie q5 j2 q0 j9 q1 y3
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases hf with q0|q0
    ·exact FQ.g17 _k48 8 h.q.he.2 x9 u0 x7 um ut uv av ay cm hg ie q5 y6 j1 q6 q0
    ·exact FQ.g17 _k48 9 m5 x1 x9 x7 ut av yn cm hg ie ef her q5 y6 j1 q6 q0
   ·exact FQ.g17 _k48 10 x0 x1 x7 un ut uv yn cm ie gr her hw y6 q2 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g17 _k48 11 x0 x1 x7 un ut uv yn cm ie gr her hw q5 y6 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g17 _k48 12 x0 x1 x7 un ut uv yn cm ie gr her hw q5 j2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x1:=h.q.hi;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q3|q3
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q3 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g18 _k50 0 m9 m5 m7 h.q.ha x9 u0 x7 ut av yn hg ie hk hL wax1 q2 q1 j0
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g18 _k50 1 m9 m6 x9 u0 x7 um ut uv av ay hg ie hk hL wax1 q2 q1 j0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k50 2 m9 m5 m7 h.q.ha x9 u0 x7 ut av yn hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k50 3 m9 m6 x9 u0 x7 um ut uv av ay hg ie hk wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g18 _k50 4 m9 m5 m7 h.q.ha x9 u0 x7 ut av yn hg ie hk wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     rcases step53 w (5) with q4|q4
     ·rcases h.vCases with q9|⟨q9,j7,y4,o0,w3,t9⟩
      ·exact FQ.g18 _k50 5 m9 x1 x7 um ut av ay hg ie hk wax1 wax3 q2 q1 j5 q4 q9
      ·have vr:=hv q9
       rcases splitGap53 h.q.hp (by decide) (3) with q7|q7
       ·exact False.elim (FQ.f6 _k42 1 m6 h.q.hv.2 hg q2 q1 q9 q7)
       ·exact FQ.g17 _k48 13 m9 x1 x7 h.pay.pole.1 yn ie hk hs q3 wax1 wax3 j5 q9 t9 q7
     ·rcases step53 k (1) with q9|q9
      ·exact False.elim (FQ.f5 _k41 0 m7 h.q.hv.2 x9 u0 q4 q9)
      ·exact FQ.g17 _k48 14 m9 m7 x9 u0 x7 um ut av ay ie hk q3 wax1 wax3 j5 q4 q9
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g18 _k50 6 m9 m5 h.q.hs x9 u0 x7 ut av ur yn ie hk rv lmu q3 wax2 q2 j4
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g17 _k48 15 m9 m5 h.q.hs x9 u0 x7 ut ur yn ie hk rv q3 wax0 wax2 j4
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k51 0 x1 h.q.hs x9 u0 x7 un ut av yn cm ie hs rv lmu2 q3 y2 y q2 q0
    ·exact FQ.g19 _k51 1 x1 h.q.hs x9 u0 x7 un ut av yn cm ie hs rv lmu2 q3 y2 y q2 q0
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k51 2 m5 h.q.hs x9 u0 x7 un ut av yn cm ie hk rv lmu q3 y2 y q2 q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact False.elim (FQ.f1 _k39 0 q3 q1)
     ·exact FQ.g19 _k51 3 x1 h.q.hs x9 u0 x7 ut ur yn ie hk rv lmu2 q3 y2 y q2 q0 j0
     ·rcases nearDiv53 nuq2 with q4|⟨q4,y1⟩
      ·exact FQ.g19 _k51 4 m6 x9 u0 x7 um ut uv av ay ie hk lmu2 y2 y q2 q0 q1 j0 q4
      ·exact FQ.g19 _k51 5 m5 h.q.hs x9 u0 x7 ut ur yn ie hk rv y2 y q0 q1 j0 q4 y1
     ·exact FQ.g19 _k51 6 x1 h.q.hs x9 u0 x7 ut ur yn cm ie hk rv lmu2 y2 y q2 q0 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x3:=h.q.ha;have x7:=h.cz;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have paired:=mainBands73 (by decide) (one q3) (mainY q3) (mainY q3)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k44 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k44 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    exact FQ.g17 _k48 16 m9 m7 x3 x9 u0 x7 ut av yn hg ie hw high.eq wax0 wax1 wax2 q6
   ·obtain ⟨q2,j1⟩:=mixCell
    exact FQ.g17 _k48 17 m9 x0 m5 m7 x3 x9 u0 x7 ut av yn hg ie high.eq wax0 wax1 j1
   ·obtain ⟨q2,j1,q6,y9⟩:=mixCell
    exact FQ.g17 _k48 18 m9 m5 m7 x3 x9 u0 x7 ut av yn hg ie high.eq wax0 wax1 wax3 y9
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·exact False.elim (FQ.f8 _k44 2 m7 m8 x3 x9 u0 hg high.eq wax0 q1)
     ·rcases step53 i (0) with q4|q4
      ·exact False.elim (FQ.f9 _k45 0 m6 m7 x3 x9 hg la high.eq wax0 q0 q4)
      ·exact FQ.g17 _k48 19 m9 x0 m8 x3 x7 ut av yn ie high.eq q3 wax0 wax2 q6 q1 q4
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases h.highCash64 high with ⟨q4,y1⟩|q4|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exact False.elim (FQ.f2 _k40 0 q1 q4 q9)
       ·rcases step53 k (10) with q7|q7
        ·exact FQ.g17 _k48 20 m9 x0 m7 x9 u0 x7 ay ie high.eq q3 wax0 wax2 q6 q0 q1 q9 q7
        ·rcases h.vCases with q8|⟨q8,t0,o6,t8,t3,w4⟩
         ·exact FQ.g17 _k48 21 m9 x0 m5 x1 x7 yn q3 wax0 wax2 q6 q0 q1 q9 q7 q8
         ·exact False.elim (FQ.f1 _k39 1 q4 t3)
      ·exact FQ.g17 _k48 22 m9 x0 m5 x1 x7 m1 yn ie high.eq q3 wax0 wax2 q6 q0 q1 q4
      ·exact FQ.g17 _k48 23 m9 x0 m5 m7 x9 u0 x7 m1 ay hg ie high.eq wax0 wax2 q6 q1 y1
      ·exact FQ.g17 _k48 24 m9 x0 m6 x1 x9 u0 x7 m1 ay hg high.eq wax0 wax2 q6 q0 q1 y3
     ·exact FQ.g17 _k48 25 m9 x0 m5 m7 x9 u0 x7 um ay hg ie high.eq wax0 wax2 q6 j0 j4
   ·obtain ⟨q2,j1,q6,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·rcases step53 p (65) with q9|q9
       ·rcases h.cash67 with q7|⟨q7,t1⟩
        ·exact False.elim (FQ.f1 _k39 1 q1 q7)
        ·rcases step53 k (13) with q8|q8
         ·exact False.elim (FQ.f11 _k46 0 m7 ie lm high.eq high.w5 q3 wax0 q1 q4 q9 t1 q8)
         ·exact FQ.g18 _k50 7 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 j0 q4 q9 q8
       ·rcases step53 k (13) with q7|q7
        ·rcases h.cash67 with q8|⟨q8,t0⟩
         ·exact False.elim (FQ.f1 _k39 1 q1 q8)
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k44 3 m7 ie lm high.eq q3 wax0 q7 j3)
          ·rcases splitGap53 h.q.hp (by decide) (5) with j8|j8
           ·exact False.elim (FQ.f8 _k44 4 m6 m7 m8 av hg lm q1 q4 j8)
           ·exact FQ.g17 _k48 26 m9 x7 um ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 q7 j3 j8
        ·rcases step53 r (12) with q8|q8
         ·exact False.elim (FQ.f8 _k44 5 m7 av hg high.eq wax0 q1 q4 q7 q8)
         ·exact FQ.g17 _k48 27 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 q1 q7 q8
      ·rcases h.cash67 with q9|⟨q9,j7⟩
       ·exact False.elim (FQ.f1 _k39 1 q1 q9)
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·rcases step53 r (10) with q8|q8
         ·exact False.elim (FQ.f6 _k42 2 m7 m8 x3 hg ie lm q8)
         ·rcases h.uCases with j3|⟨j3,t7,t4,w0,w6⟩
          ·rcases step53 p (82) with j8|j8
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k43 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases step53 k (12) with y8|y8
              ·exact False.elim (FQ.f8 _k44 6 m7 m8 ie lm high.eq q3 wax0 y8)
              ·exact FQ.g18 _k50 8 m9 x7 yn ie high.eq q3 wax1 wax2 q2 q6 q0 j7 q8 j3 j8 y0 y8
            ·exact FQ.g18 _k50 9 m9 x1 x3 x7 yn q3 wax1 wax2 q2 q6 q0 j7 q7 q8 j3 j8 j6
           ·rcases step53 k (13) with j6|j6
            ·rcases step53 i (0) with y0|y0
             ·exact False.elim (FQ.f7 _k43 0 lm high.eq q3 wax0 q7 q8 j6 y0)
             ·rcases step53 k (12) with y8|y8
              ·exact False.elim (FQ.f8 _k44 6 m7 m8 ie lm high.eq q3 wax0 y8)
              ·exact FQ.g17 _k48 28 m9 x7 yn ie q3 wax1 wax2 q2 q6 q0 q4 q8 j3 y0 y8
            ·exact FQ.g17 _k48 29 m9 x1 x7 yn q3 wax1 wax2 q2 q6 q0 q4 q7 q8 j3 j6
          ·exact False.elim (FQ.f6 _k42 3 m6 m7 m8 hg lm q7 t4)
        ·rcases h.uCases with q8|⟨q8,t0,o6,t8,t3⟩
         ·rcases step53 k (13) with j3|j3
          ·exact FQ.g17 _k48 30 m9 m7 x7 ay ie high.eq high.w5 q3 wax0 wax1 wax2 q6 q4 q7 q8 j3
          ·exact FQ.g17 _k48 31 m9 m5 x1 x7 ay high.eq q3 wax0 wax1 wax2 q6 q0 q4 q7 q8 j3
         ·rcases step53 p (49) with j3|j3
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k45 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k43 1 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g18 _k50 10 m9 x7 um ie high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 j7 j3 j8 j6 y0
           ·exact FQ.g18 _k50 11 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 j7 o6 j3 j8
          ·rcases step53 k (13) with j8|j8
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j6|j6
            ·exact False.elim (FQ.f9 _k45 1 m7 ay ie lm high.eq q3 wax0 q7 j8 j6)
            ·rcases step53 r (12) with y0|y0
             ·exact False.elim (FQ.f7 _k43 1 m7 ya hg ie lm q7 j6 y0)
             ·exact FQ.g17 _k49 0 m9 x7 um ie high.w5 q3 wax0 wax1 wax2 q6 q0 q4 j8 j6 y0
           ·rcases step53 r (12) with j6|j6
            ·exact False.elim (FQ.f5 _k41 1 hg high.eq wax0 o6 j8 j6)
            ·exact FQ.g17 _k49 1 m9 m5 x1 x7 um ay high.eq q3 wax0 wax1 wax2 q6 q0 q4 j8 j6
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·rcases step53 r (10) with q9|q9
       ·exact False.elim (FQ.f7 _k43 2 m7 m8 x3 hg lm high.eq j0 q9)
       ·exact FQ.g17 _k49 2 m9 x3 x7 ut yn high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q4 q9
      ·exact FQ.g17 _k49 3 m9 m5 x1 x7 ut ay high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact False.elim (FQ.f8 _k44 7 m6 lm high.eq q3 wax0 q0 j0 q4)
      ·exact FQ.g17 _k49 4 m9 x1 x3 x7 ut yn hg high.eq wax0 wax1 wax2 q6 q0 q1 j4 q4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k44 8 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k43 3 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k44 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g17 _k49 5 m9 x7 ut ay lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g18 _k50 12 m9 m5 x7 ut ay ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k42 4 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k43 4 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g17 _k49 6 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q4 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g17 _k49 7 m9 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g17 _k49 8 m9 m5 x1 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q4|q4
      ·exact False.elim (FQ.f8 _k44 8 m7 ay ie lm high.eq j0 q4)
      ·rcases step53 p (71) with q9|q9
       ·rcases step53 r (11) with q7|q7
        ·exact False.elim (FQ.f7 _k43 3 m7 m8 ya hg ie lm q4 q7)
        ·rcases step53 k (13) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f8 _k44 3 m7 ie lm high.eq q3 wax0 q8 j3)
          ·exact FQ.g17 _k49 5 m9 x7 ut ay lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q7 j3
         ·exact FQ.g18 _k50 12 m9 m5 x7 ut ay ie high.eq q3 wax0 wax1 wax2 q6 q0 q1 j5 q9 q8
       ·rcases step53 w (22) with q7|q7
        ·exact False.elim (FQ.f6 _k42 4 m5 ya hg high.eq j0 q4 q7)
        ·rcases step53 r (12) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact False.elim (FQ.f7 _k43 4 m7 ie lm high.eq q3 q7 q8 j3)
          ·exact FQ.g17 _k49 6 m9 m8 x7 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 q4 q7 j3
         ·rcases splitGap53 h.q.hp (by decide) (6) with j3|j3
          ·exact FQ.g17 _k49 7 m9 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j4 q8 j3
          ·exact FQ.g17 _k49 8 m9 m5 x1 x7 ut ay high.eq high.w5 q3 wax0 wax1 wax2 q6 q0 q1 j3
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·exact False.elim (FQ.f1 _k39 2 o8 q1)
     ·rcases splitGap53 h.q.hp (by decide) (5) with q4|q4
      ·exact False.elim (FQ.f7 _k43 5 m6 m8 hg high.eq high.w2 q0 j9 q4)
      ·exact FQ.g17 _k49 9 m9 x1 x7 m1 yn ie high.eq q3 wax0 wax1 wax2 q6 q0 j9 o3 q4
     ·exact False.elim (FQ.f6 _k42 5 m6 x1 high.w2 q0 j9 j4)
     ·exact False.elim (FQ.f6 _k42 6 ie high.w2 q0 j9 j0)
     ·exact False.elim (FQ.f6 _k42 6 ie high.w2 q0 j9 j0)
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g17 _k49 10 m9 x0 x1 x7 ut uv av ay ie lm high.eq high.w2 q3 wax0 y7 j1
    ·obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g17 _k49 11 m9 x0 x1 x7 ut uv av ay ie lm high.eq high.w2 q3 wax1 ge8 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k49 12 x0 m5 x9 u0 x7 un ut av yn ie lm high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k49 13 x0 m5 x9 u0 x7 un ut av yn ie lm high.eq high.w2 q3 y5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g17 _k49 14 x0 m5 x9 u0 x7 un ut av yn ie lm high.eq high.w2 q3 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ej:=m 4 (a (s v3 v4) v7)
def ek:=a (a (a (a (a (a (a (m 400 (s v0 v1)) (m 400 v1)) (m (-896) v2)) (m 216 v3)) (m 232 (s v4 v5))) (m (-448) v6)) (m (-184) (s v7 v5))) (m 55 v8)
def el:=m 3 (k 16)
def em:=m 5 (k 16)
def en:=m 4 (k 16)
def eo:=m 2 (k 16)
def ep:=s v4 v6
def er:=m 4 (a (s v4 v7) v5)
def es:=m 4 (a (s v5 v8) v6)
def et:=s (m 2 v4) v5
def eu:=m 2 (k 6)
def ev:=a z0 z1
def ck:=L v0 z0
def cl:=L (k 2) v1
def d9:=L (s v1 (m 2 v0)) (m 4 z0)
def dz:=L v0 (a z1 (s v0 v1))
def dF:=L (k 2) v0
def dO:=L (s v0 v1) (m 2 z0)
def f:=L z0 v0
def e:=L z0 v1
def ch:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def ea:=L ev v4
def bE:=L v3 z0
def j:=L v2 z0
def bn:=L (k 16) v1
def cw:=E v2 (s (a (m 2 v1) v0) v3)
def cG:=E (m 4 (a (s v4 v3) v2)) el
def cJ:=L (a (k 8) z1) v4
def cO:=L v3 (k 14)
def cS:=L (k 16) v0
def cY:=E v1 (s (a (m 2 v0) v2) v3)
def d4:=E (m 4 (a (s v4 v3) v1)) em
def bb:=E v2 z1
def dh:=L (k 4) (s (m 2 v4) v1)
def dr:=L v3 (k 12)
def ds:=L (a (a v1 v2) v0) z1
def dt:=L z0 (a (a v3 v4) v2)
def du:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def dv:=L (s v5 v1) (m 2 z1)
def dw:=L v1 (a z1 (s v1 v2))
def dx:=L (a (a v3 v4) v0) z1
def dy:=L (s (m 2 v5) (m 2 v4)) v1
def dA:=L ev v5
def dB:=L (s v1 v2) (m 2 z0)
def bV:=L ev v3
def z:=L v0 z1
def bW:=E v2 (s (a (m 2 v1) v3) v4)
def dC:=E (m 4 (a (s v5 v4) v2)) el
def bX:=E v3 z1
def bY:=L (k 4) (s (m 2 v5) v2)
def dD:=L (s v4 v0) (m 2 (k 7))
def dE:=E (m 4 (a (s v5 v4) v2)) en
def dG:=L (s v4 v0) eu
def dH:=L (a v0 v1) v2
def dI:=L (a v3 z1) v4
def dJ:=E v4 (s (a (m 2 v5) v6) v3)
def dK:=E v5 (k 16)
def dL:=E v1 z1
def dM:=E v6 z1
def dN:=L (m 2 (a (k 7) z1)) (s v3 v2)
def A:=L z0 v2
def bZ:=L (a (s (m 4 v1) (m 3 v3)) v2) et
def dP:=E (m 4 (a ep v5)) en
def dQ:=L (s v6 v0) eu
def dR:=L (a (k 19) z1) v5
def b6:=L (a v2 v1) z1
def N:=L z0 v3
def bk:=L (a (s (m 4 v1) (m 3 v2)) v3) et
def dS:=E (m 4 (a ep v5)) em
def dT:=L (s v6 v0) (m 2 (k 5))
def dU:=L (a (k 21) z1) v5
def bl:=L (a v1 v0) z1
def bw:=L (a (s (m 4 v0) (m 3 v1)) v3) et
def b4:=L (k 16) v6
def ca:=L (a v7 z1) v5
def bx:=E v5 (s (a (m 2 v6) v2) v7)
def dV:=E er (m 0 (k 16))
def dW:=E er (m 1 (k 16))
def dX:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def cb:=L (k 16) v5
def dY:=E v4 (s (a (m 2 v5) v6) v7)
def dZ:=E (m 4 (a (s v3 v7) v4)) el
def cc:=L v3 (k 8)
def e0:=L (k 3) v6
def e1:=E er em
def e2:=L v7 (k 10)
def cd:=L z0 v4
def ce:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def cf:=L (k 16) v7
def cg:=E v6 (s (a (m 2 v7) v3) v8)
def e3:=E es el
def bz:=L (s v8 v0) eu
def e4:=E es en
def bA:=L (s v8 v0) (m 2 (k 5))
def e5:=L (a (s (m 4 v0) (m 3 v3)) v2) et
def e6:=L (a v3 v0) v7
def e7:=E v5 (s (a (m 2 v6) v1) v8)
def bB:=E (m 4 (a (s v4 v8) v5)) en
def e8:=L (m 2 (a (k 5) z1)) (s v8 v7)
def ci:=L v8 (k 12)
def bC:=E v5 (s (a (m 2 v6) v7) v8)
def e9:=L (k 2) v7
def eb:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v3))
def ec:=L (k 16) v4
def ed:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def ee:=E v6 (s (a (m 2 v4) v2) v8)
def ef:=E es em
def bD:=L v7 z0
def eg:=E (m 4 (a (s v4 v8) v5)) em
def cj:=L (k 3) v7
def eh:=L (a v2 v0) v6
def ei:=E v4 (s (a (m 2 v5) v7) v8)
def cm:=E (m 4 (a (s v3 v8) v4)) em
def cn:=L (m 2 (a (k 5) z1)) (s v8 v6)
def t:=T (a ek (m 27 v9)) z0
def c:=L z0 v8
def B:=L z0 v5
def bc:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bd:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def co:=E (a (s v3 v4) v7) z0
def cp:=L z0 v9
def w:=L (m (-2) (k 16)) v9
def bF:=E ej (k 16)
def bG:=E ej eo
def cq:=L el ej
def U:=L v6 z1
def bm:=L (n v0) v3
def be:=L (a (a v6 v0) v2) z1
def bH:=L z0 (a (a v3 v7) v0)
def h:=L v5 z0
def bI:=L ej (m 16 (n (k 2)))
def b7:=L (m 2 (a z1 z1)) ep
def cr:=L (m 16 (a (n (k 2)) z1)) ej
def b2:=L ej (n (k 16))
def cs:=L v6 z0
def bJ:=L (m 2 v2) (a v3 v0)
def bf:=L ev v0
def bK:=L ev v7
def ct:=L v5 (a v3 v0)
def cu:=L z1 v5
def cv:=L (k 4) (s (m 2 v3) v7)
def bL:=E v6 z0
def cx:=L z0 v7
def cy:=L v2 (a v3 v7)
def cz:=L (s v6 v7) v6
def cA:=L (k 16) v8
def cB:=E v5 (s (a (m 2 v8) v6) v9)
def cC:=E (m 4 (a (s v4 v9) v5)) en
def cD:=L (s v9 v0) eu
def cE:=L (m 2 ev) (s v6 v7)
def i:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def cF:=L (a (s v10 (m 2 v7)) z1) v3
def cH:=L (a v4 (m 2 v7)) (m 2 v10)
def d:=T (a (a (a ek (m 496 v6)) (m (-81) v9)) (m 27 v10)) z0
def q:=L (m (-2) (k 16)) v10
def x:=L (a v0 v2) z1
def y:=L (a v2 v5) z1
def W:=L (s v9 (k 16)) v8
def g:=L (a v0 v2) v6
def b8:=L v9 v4
def b9:=L (a (k 16) v6) v4
def cI:=L ej z0
def cK:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def bM:=L v7 v4
def cL:=L em ej
def bo:=L (m 7 (k 16)) ej
def cM:=L (m 2 v5) (a v4 v0)
def b0:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def bp:=L (m 2 v2) v4
def o:=E v9 (k 16)
def cN:=L el v10
def bg:=E ej el
def bq:=L (m 2 (a (k 6) z1)) ep
def bN:=L (a (k 8) z1) v3
def cP:=L (a (k 14) z1) v4
def cQ:=L ep (m 2 (k 7))
def D:=L z0 v6
def cR:=L (m 2 (a (k 7) z1)) ep
def b5:=E ej en
def V:=L (n (k 16)) v10
def ba:=L (a (k 12) z1) v4
def br:=L ep eu
def cT:=L v7 (k 19)
def b1:=E ej em
def I:=L z0 v10
def cU:=L (a (k 10) z1) v4
def cV:=L ep (m 2 (k 5))
def cW:=L v7 (k 21)
def bh:=L (m 2 (a (k 5) z1)) ep
def cX:=L v3 (k 10)
def bO:=L (a (k 10) z1) v3
def bs:=L v5 z1
def b3:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bP:=L (m 5 v7) (a (a (s (a (m 4 v9) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cZ:=L (m 8 (k 16)) ej
def bt:=E v9 el
def bu:=L (m 2 v9) (m 3 v8)
def d0:=L (m 17 (k 16)) ej
def d1:=L v10 (a z1 (s v10 v11))
def d2:=L v3 (s v10 (m 2 v7))
def d3:=L (s v10 v11) (m 2 z0)
def J:=L (k 16) v9
def d5:=L v11 (k 16)
def bi:=L (s (m 4 v9) (m 2 (a v4 v0))) v11
def d6:=L v11 eo
def d7:=L v11 el
def bQ:=L (k 16) v10
def d8:=L (s v11 eo) v10
def bR:=L eo v9
def M:=L (a v2 (m 3 v5)) v11
def r:=E v7 (s (a (m 2 v9) v11) v4)
def bS:=L (k 3) v11
def bT:=L v11 z1
def bv:=E v11 z1
def da:=L (k 2) v11
def db:=L (s (a (a (s (m 2 v4) v7) z1) v6) v11) (s (a (m 3 v6) v2) (m 2 v0))
def dc:=G (m 2 (s (m 3 v4) (m 2 v9))) (a (m 3 (s v11 v0)) v6)
def bU:=L z0 v11
def dd:=E v9 eo
def de:=E v8 v9
def df:=L ej (m 15 (k 16))
def dg:=E ej (m 16 (k 16))
def di:=L en v8
def dj:=L v12 (k 16)
def bj:=L (m 4 (s (s (a v11 (m 2 v9)) v7) v4)) v12
def dk:=L v12 eo
def dl:=L v12 el
def dm:=E v3 (s v4 v7)
def dn:=L (s v12 eo) v10
def dp:=L v11 (a z1 (s v11 v12))
def dq:=L (s v11 v12) (m 2 z0)
def b:Int:=400
def l:Int:=144
@[reducible] def c0:List FQ.C:=[p [ck,cl,d9] [2,1,1],p [dz,dF,dO] [1,1,1]]
@[reducible] def c1:List FQ.C:=[p [f,e,ch,ea,bE,j] [4,1,1,1,2,3],p [f,bn,cw,cG,cJ,cO] [4,8,-4,1,4,8],p [cS,cY,d4,bb,dh,dr] [12,-6,1,-6,2,10]]
@[reducible] def c2:List FQ.C:=[p [f,ds,dt,du,dv] [4,4,4,1,4],p [f,dw,dx,dy,dA,dB,bV] [2,1,2,1,2,1,2],p [z,bn,bW,dC,bX,bY,dD] [10,12,-6,1,-6,2,10],p [z,bn,bW,dE,bX,bY,dG] [10,12,-6,1,-6,2,10]]
@[reducible] def c3:List FQ.C:=[p [f,dH,dI,dJ,dK,dL,dM,dN] [2,2,1,1,2,-2,1,2],p [z,e,A,bZ,dP,dQ,dR,bE] [4,8,2,2,1,4,6,6],p [z,e,b6,N,bk,dS,dT,dU] [4,14,6,2,2,1,4,6]]
@[reducible] def c4:List FQ.C:=[p [f,bl,A,N,bw,b4,ca,bx,dV] [14,6,1,2,2,2,5,-1,1],p [f,bl,A,N,bw,b4,ca,bx,dW] [14,6,1,2,2,2,5,-1,1],p [f,bl,A,dX,cb,dY,dZ,cc,e0] [56,24,8,8,8,-4,-1,20,4],p [f,bl,A,N,bw,b4,bx,e1,e2] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c5:List FQ.C:=[p [z,e,b6,N,cd,ce,cf,cg,e3,bz] [10,14,6,6,2,2,12,-6,1,10],p [z,e,b6,N,cd,ce,cf,cg,e4,bA] [10,14,6,6,2,2,12,-6,1,10],p [f,e,A,e5,b4,e6,e7,bB,e8,ci] [14,6,2,2,12,6,-6,1,6,16],p [z,e,b6,N,bk,b4,bC,bB,bz,e9] [10,14,6,2,2,12,-6,1,10,6],p [z,e,A,bZ,b4,bC,bB,bz,eb] [7,5,2,2,6,-3,1,1,3],p [z,e,A,N,ec,ed,ee,ef,bA,bD] [8,8,4,4,12,2,-6,1,10,8],p [z,e,b6,N,bk,b4,bC,eg,bA,cj] [10,14,6,2,2,12,-6,1,10,6],p [f,e,ch,cb,eh,ei,cm,cn,cj,ci] [14,2,2,12,6,-6,1,6,6,16]]
@[reducible] def c6:List FQ.C:=[p [t,c,B,bc,bd,co,cp] [1,55,48,48,b,-216,27],p [t,c,w,B,bc,bd,bF] [1,55,27,48,48,b,-54],p [t,c,w,B,bc,bd,bG] [1,55,27,48,48,b,-54],p [t,c,w,B,bc,bd,cq] [1,55,27,48,48,b,54],p [t,c,w,U,bm,be,bH,j,h,bI] [1,55,27,b,b,48,48,848,48,58],p [t,c,w,f,b7,j,h,bD,cr] [1,55,27,b,448,896,48,b,54],p [t,c,w,bm,b2,b7,j,h,cs] [1,55,27,b,46,48,896,48,b],p [t,c,w,A,be,bJ,b2,b7,h,bf] [1,55,27,304,b,b,46,48,48,b],p [t,c,w,U,f,b2,j,h,bK,bV] [1,55,27,448,b,58,896,48,48,448],p [t,c,w,U,be,bH,j,h,bD,bI] [1,55,27,b,48,448,848,48,b,58],p [t,c,w,U,ct,b2,b7,j,cu] [1,55,27,b,b,46,48,896,352],p [t,c,w,f,b2,bb,cv,h,bL,cx] [1,55,27,b,58,896,224,48,448,272],p [t,c,w,bJ,b2,bb,h,bL,cy] [1,55,27,b,58,48,48,448,48],p [z,e,b6,N,bk,cz,cA,cB,cC,cD,cE] [10,14,6,2,2,6,12,-6,1,10,6]]
@[reducible] def c7:List FQ.C:=[p [t,c,w,U,e,i,b2,j,h,cF,cH] [3,165,81,1344,b,b,310,1088,l,1088,544],p [d,q,f,x,e,i,y,W,g,b8,b9,cI] [3,81,944,334,b,b,l,165,610,78,466,38],p [d,q,f,x,e,i,y,W,g,b8,b9,bF] [3,81,944,334,b,b,l,165,610,78,466,38],p [d,q,f,x,e,i,y,W,g,cK,b8,b9] [1,27,416,162,108,32,48,55,254,76,26,130],p [d,q,f,x,y,W,g,b8,b9,bM,cL] [1,27,1248,778,48,55,70,26,22,b,54],p [d,q,f,x,y,W,g,b8,b9,bM,bo] [1,27,1248,778,48,55,70,26,22,b,54],p [d,c,f,e,i,cM,g,b0,bp,o,cN] [3,165,72,324,324,72,l,76,472,243,81],p [d,c,q,A,e,i,g,o,bg,bq,cc,h] [1,55,27,440,248,248,344,81,-16,296,344,48],p [d,c,q,f,o,bg,j,bN,cP,h,cQ] [1,55,27,b,81,46,896,b,96,48,48],p [d,c,q,D,e,i,o,bg,j,h,cR] [3,165,81,688,b,b,243,38,1088,l,544],p [d,c,f,o,b5,V,j,ba,h,br,cT] [1,55,b,81,-54,27,896,496,48,48,b],p [d,c,D,e,i,o,b5,V,j,h,bq] [3,165,688,b,b,243,38,81,1088,l,544],p [d,c,o,b1,I,cU,j,cV,h,cW,bf] [1,55,81,-54,27,496,896,48,48,b,b],p [d,c,A,e,i,g,o,b1,I,bh,h,cX] [1,55,440,248,248,344,81,-16,27,296,48,344],p [d,c,D,f,o,b1,I,j,bh,h,bO] [1,55,96,b,81,46,27,896,48,48,b],p [d,c,D,e,i,bs,o,b1,I,j,ba] [3,165,l,b,b,l,243,38,81,1088,544],p [d,c,q,U,f,y,g,b3,bP,o,cZ] [3,165,81,768,1264,l,1264,320,176,947,162],p [d,q,U,f,y,g,b3,bP,bt,bu,d0] [3,81,768,1264,l,1264,320,176,837,55,162]]
@[reducible] def c8:List FQ.C:=[p [t,c,w,bm,d1,be,b7,j,h,d2,d3,bK] [1,55,27,616,b,216,232,680,48,b,b,616],p [d,c,f,x,e,i,y,J,g,b0,V,d5,bi] [3,165,b,800,324,324,l,845,l,76,81,272,272],p [d,c,f,x,e,i,y,J,g,b0,d6,I,bi] [3,165,b,800,324,324,l,845,l,76,272,81,272],p [d,c,f,x,e,i,y,J,g,b0,d7,bQ,bi] [3,165,b,800,324,324,l,845,l,76,272,81,272],p [d,f,x,e,i,y,W,g,b0,bp,d8,bR,bi] [3,18,36,324,324,l,165,l,76,382,81,246,81],p [d,c,q,U,e,i,B,M,J,g,r,bG] [5,275,135,304,848,848,1392,544,683,544,-544,154],p [d,c,q,e,i,bs,J,g,r,bg,j,bN,bS] [3,165,81,448,448,l,349,l,-296,100,752,152,296],p [d,c,r,o,b5,V,j,ba,h,br,bf,bT] [1,55,b,881,-54,27,896,896,48,48,b,b],p [d,c,x,e,i,bs,J,g,r,b5,V,j,bS] [5,275,304,848,848,240,683,240,-544,154,135,544,544],p [d,c,f,g,r,o,b5,V,bv,h,bq] [1,55,1296,896,b,881,-54,27,b,48,848],p [d,c,D,f,r,o,b1,I,j,bh,h,bT] [1,55,896,b,b,881,-54,27,896,848,48,b],p [d,c,D,f,r,o,b1,I,j,h,da,bO] [1,55,48,b,-24,33,52,27,896,48,24,424],p [d,c,e,i,J,r,b1,I,j,bh,h,db] [7,385,1392,1392,809,-688,318,189,1392,1040,336,688],p [d,c,f,g,r,o,b1,I,bb,bv,h,ba] [1,55,448,48,b,881,-54,27,848,b,48,848],p [d,c,q,D,M,g,dc,r,b3,o,bo,j] [3,165,81,496,48,48,b,1152,48,947,162,2400],p [d,c,q,f,g,r,b3,o,bo,bb,bv,h] [3,165,81,496,l,352,848,947,162,-848,352,l],p [d,q,D,f,bU,e,i,M,g,r,b3,dd,de] [3,81,32,32,32,324,324,48,112,-80,308,-82,-165],p [d,q,x,e,i,B,M,g,r,bt,bu,df] [15,405,912,2544,2544,4176,1632,720,-1632,-2599,275,462],p [d,D,e,i,M,g,r,b3,bt,bu,dg,V] [3,96,300,300,48,48,-48,348,37,55,-12,81],p [d,q,D,f,bU,e,i,M,W,g,r,b3,di] [3,81,32,32,32,324,324,48,83,112,-80,308,82]]
@[reducible] def c9:List FQ.C:=[p [d,c,x,e,i,B,M,J,g,b0,V,dj,bj] [5,275,304,540,540,1392,544,683,240,308,135,136,136],p [d,c,x,e,i,B,M,J,g,b0,dk,I,bj] [5,275,304,540,540,1392,544,683,240,308,136,135,136],p [d,c,x,e,i,B,M,J,g,b0,dl,bQ,bj] [5,275,304,540,540,1392,544,683,240,308,136,135,136],p [d,U,e,i,B,M,W,g,dm,bp,dn,bR,bj] [3,180,508,508,828,324,165,324,368,4,81,570,81],p [d,c,dp,r,o,b5,V,j,ba,h,br,bf,dq] [1,55,b,b,881,-54,27,896,896,48,48,b,b]]
end _F555_4
private theorem _k52:FQ.allOk 2 _F555_4.c0=true:=by decide +kernel
private theorem _k53:FQ.allOk 5 _F555_4.c1=true:=by decide +kernel
private theorem _k54:FQ.allOk 6 _F555_4.c2=true:=by decide +kernel
private theorem _k55:FQ.allOk 7 _F555_4.c3=true:=by decide +kernel
private theorem _k56:FQ.allOk 8 _F555_4.c4=true:=by decide +kernel
private theorem _k57:FQ.allOk 9 _F555_4.c5=true:=by decide +kernel
private theorem _k58:FQ.allOk 10 _F555_4.c6=true:=by decide +kernel
private theorem _k59:FQ.allOk 11 _F555_4.c7=true:=by decide +kernel
private theorem _k60:FQ.allOk 12 _F555_4.c8=true:=by decide +kernel
private theorem _k61:FQ.allOk 13 _F555_4.c9=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at200:MixRules62 .skip 16 ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x1:=h.q.hi;have x4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·exact FQ.g10 _k58 0 m9 un ezr erz q5 y6
  ·exact FQ.g10 _k58 1 m9 x4 un ezr erz q5
  ·exact FQ.g10 _k58 2 m9 x4 un ezr erz q5
  ·exact FQ.g10 _k58 3 m9 x4 un ezr erz q5
  ·rcases splitGap53 h.q.hp (by decide) (1) with q2|q2
   ·exact False.elim (FQ.f6 _k54 0 m7 ez kwz q5 q2)
   ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases h.zeros60 with ⟨q4,y1⟩|⟨q4,y1⟩|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩|⟨q4,y1,y3,o4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q9|q9
       ·exact False.elim (FQ.f2 _k52 0 q1 q4 q9)
       ·rcases step53 w (0) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q8|q8
         ·exact FQ.g10 _k58 4 m9 x4 m6 h.q.hK ez kwz q0 q1 q8
         ·exact FQ.g10 _k58 5 m9 x4 x1 q2 q0 q1 q7 q8
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q8|q8
         ·rcases step53 e (0) with j3|j3
          ·exact FQ.g10 _k58 6 m9 x4 h.q.hK q5 q2 q0 q1 j3
          ·exact False.elim (FQ.f6 _k54 1 m7 ay ez az q7 q8 j3)
         ·rcases step53 k (0) with j3|j3
          ·rcases step53 i (0) with j8|j8
           ·exact False.elim (FQ.f5 _k53 0 m7 h.b0 h.so q7 j3 j8)
           ·exact FQ.g10 _k58 7 m9 x4 m7 ez kz q5 q2 q1 j8
          ·exact FQ.g10 _k58 8 m9 x4 m6 x1 q5 q0 q1 q7 j3
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q9|q9
       ·rcases step53 w (0) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q8|q8
         ·exact FQ.g10 _k58 9 m9 x4 m6 ez kwz q0 q1 q7 q8
         ·exact FQ.g10 _k58 5 m9 x4 x1 q2 q0 q1 q7 q8
        ·exact FQ.g12 _k60 0 m9 x4 h.q.hK ay ez q2 q0 q1 y1 q9 q7
       ·rcases step53 w (0) with q7|q7
        ·rcases splitMultiple53 hb0 (by decide) (-2) with q8|q8
         ·exact FQ.g10 _k58 9 m9 x4 m6 ez kwz q0 q1 q7 q8
         ·exact FQ.g10 _k58 5 m9 x4 x1 q2 q0 q1 q7 q8
        ·rcases step53 k (0) with q8|q8
         ·rcases step53 i (0) with j3|j3
          ·exact False.elim (FQ.f5 _k53 0 m7 h.b0 h.so q7 q8 j3)
          ·exact FQ.g10 _k58 7 m9 x4 m7 ez kz q5 q2 q1 j3
         ·exact FQ.g10 _k58 8 m9 x4 m6 x1 q5 q0 q1 q7 q8
      ·exact FQ.g11 _k59 0 m9 x4 m6 h.b0 h.so q5 q0 q1 y1 y3
      ·exact FQ.g11 _k59 0 m9 x4 m6 h.b0 h.so q5 q0 q1 y1 y3
      ·exact FQ.g11 _k59 0 m9 x4 m6 h.b0 h.so q5 q0 q1 y1 y3
      ·exact FQ.g11 _k59 0 m9 x4 m6 h.b0 h.so q5 q0 q1 y1 y3
      ·exact FQ.g11 _k59 0 m9 x4 m6 h.b0 h.so q5 q0 q1 y1 y3
     ·exact FQ.g10 _k58 10 m9 x4 m6 uk q5 q2 q0 q1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q1|⟨q1,j0⟩
     ·exact FQ.g10 _k58 11 m9 x4 x1 q5 q0 o5 o3 ve q1
     ·exact FQ.g10 _k58 12 m9 x4 kz q5 q0 o3 ve j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.q.hv.2;have x1:=h.q.hi;have x4:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·exact FQ.g11 _k59 1 x4 x1 m8 h.b0 h.so uv cm ie gr her q5
  ·exact FQ.g11 _k59 2 x4 x1 m8 h.b0 h.so uv cm ie gr her q5
  ·exact FQ.g11 _k59 3 x4 x1 m8 h.b0 h.so uv cm ie ef gr her
  ·exact FQ.g11 _k59 4 x4 x1 m8 uv cm ie gr her hw q5
  ·exact FQ.g11 _k59 5 x4 x1 m8 uv cm ie gr her hw q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m8:=h.q.hv.2;have m9:=h.q.hc;have x1:=h.q.hi;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q3|q3
  ·specialize eqn q3
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q2|q2
    ·exact FQ.g13 _k61 0 m9 m8 x9 u0 un av hg ie hs hX wax0 q2
    ·exact FQ.g12 _k60 1 m9 x1 m8 x9 u0 uv hg ie hs hX wax0 q2
   ·rcases nu with q2|q2
    ·exact FQ.g13 _k61 1 m9 m8 x9 u0 un av hg ie hs wax0 wax2 q2
    ·exact FQ.g12 _k60 2 m9 x1 m8 x9 u0 uv hg ie hs wax0 wax2 q2
   ·rcases nu with q2|q2
    ·exact FQ.g13 _k61 2 m9 m8 x9 u0 un av hg ie hs wax0 wax2 q2
    ·exact FQ.g12 _k60 3 m9 x1 m8 x9 u0 uv hg ie hs wax0 wax2 q2
   ·exact FQ.g11 _k59 6 m9 x1 x9 u0 ur ie hs rv q3 wax1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q2|q2
   ·exact FQ.g13 _k61 3 h.q.he.2 x9 u0 un av cm ie hk rv xmu q3 q2
   ·exact FQ.g12 _k60 4 x1 m8 x9 u0 uv cm ie hs rv xmu q3 q2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.q.he.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x1:=h.q.hi;have x3:=h.q.ha;have x4:=h.q.hX;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have extra:=mainY q3
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q3
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k56 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k56 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact FQ.g12 _k60 5 m9 x4 m6 x9 u0 un av hg ie high.eq wax0
   ·rcases splitGap53 h.q.hp (by decide) (6) with q2|q2
    ·exact False.elim (FQ.f9 _k57 0 m6 m7 m8 x3 x9 u0 hg high.eq wax0 q2)
    ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
     ·rcases step53 k (8) with q1|q1
      ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
       ·exact FQ.g11 _k59 7 m9 x4 m7 x9 u0 ie q3 wax0 q2 q1 q4
       ·exact False.elim (FQ.f8 _k56 2 m7 m8 x9 u0 hg high.eq wax0 q1 y3)
      ·rcases step53 r (14) with q4|q4
       ·exact False.elim (FQ.f5 _k53 1 x3 hg high.eq wax0 q1 q4)
       ·rcases h.uCases with q9|⟨q9,j7,y4,o0,w3⟩
        ·rcases splitGap53 h.q.hp (by decide) (7) with q7|q7
         ·exact FQ.g11 _k59 8 m9 x4 x1 q3 wax0 q0 q1 q4 q9 q7
         ·exact FQ.g11 _k59 9 m9 x4 m5 x9 u0 q3 wax0 q0 q9 q7
        ·exact FQ.g12 _k60 6 m9 x4 x9 u0 um hg ie high.eq wax0 q0 q1 y4
     ·rcases splitGap53 h.q.hp (by decide) (7) with q1|q1
      ·exact False.elim (FQ.f6 _k54 2 m6 hg high.eq wax0 j9 o5 q1)
      ·exact False.elim (FQ.f7 _k55 0 x1 ie hw high.eq q3 q0 j9 q1)
   ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
    ·exact False.elim (FQ.f9 _k57 1 m6 m7 m8 x3 x9 u0 hg high.eq wax0 q2)
    ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
     ·rcases step53 r (12) with q1|q1
      ·exact False.elim (FQ.f9 _k57 2 m7 x3 x9 u0 hg ie high.eq wax0 q2 q1)
      ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
       ·rcases splitGap53 h.q.hp (by decide) (6) with q9|q9
        ·rcases step53 w (19) with q7|q7
         ·exact FQ.g11 _k59 10 m9 x1 q3 wax0 wax2 q0 q1 q4 q9 q7
         ·rcases step53 i (0) with q8|q8
          ·exact False.elim (FQ.f7 _k55 1 m6 m7 x9 u0 wax0 q9 q7 q8)
          ·rcases h.highCash64 high with ⟨j3,t7⟩|j3|⟨j3,t7,t4,w0⟩|⟨j3,t7,t4,w0⟩
           ·rcases splitGap53 h.modT (by decide) (0) with j8|j8
            ·exact False.elim (FQ.f2 _k52 0 q4 j3 j8)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j6|j6
             ·exact FQ.g13 _k61 4 m9 ay high.eq q3 wax0 wax2 q0 q1 q4 q9 q8 j6
             ·exact False.elim (FQ.f10 _k58 13 m6 m7 m8 x9 u0 ya hg high.eq wax0 q9 j6)
           ·exact FQ.g12 _k60 7 m9 high.eq q3 wax0 wax2 q0 q1 q4 q9 q8 j3
           ·exact False.elim (FQ.f9 _k57 3 m6 m7 m8 x9 u0 hg high.eq wax0 q9 t7)
           ·exact False.elim (FQ.f9 _k57 4 m6 m7 x9 u0 hg high.eq wax0 q9 t4)
        ·exact FQ.g11 _k59 11 m9 m5 x9 u0 q3 wax0 wax2 q0 q4 q9
       ·exact FQ.g12 _k60 8 m9 m8 x9 u0 um hg ie high.eq wax0 wax2 q0 y3
     ·rcases splitGap53 h.q.hp (by decide) (6) with q1|q1
      ·exact False.elim (FQ.f6 _k54 3 m6 hg high.eq wax0 j9 o5 q1)
      ·exact FQ.g12 _k60 9 m9 x1 ie high.eq q3 wax0 wax2 j9 o3 q1
   ·rcases step53 r (10) with q2|q2
    ·exact False.elim (FQ.f8 _k56 3 m7 m8 x3 x9 u0 hg high.eq wax0 q2)
    ·rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q1|q1
      ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
       ·rcases step53 w (21) with q9|q9
        ·rcases step53 i (0) with q7|q7
         ·exact False.elim (FQ.f9 _k57 5 m6 m7 x3 x9 hg la high.eq wax0 q1 q7)
         ·exact FQ.g11 _k59 12 m9 q3 wax0 wax1 q2 q0 q1 q4 q9 q7
        ·exact False.elim (FQ.f7 _k55 2 m6 m7 m8 x9 u0 wax0 q1 q9)
       ·exact False.elim (FQ.f9 _k57 6 m6 m7 m8 x9 u0 hg high.eq wax0 q1 y3)
      ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
       ·rcases h.highCash64 high with ⟨q9,j7⟩|q9|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
        ·rcases splitGap53 h.modT (by decide) (0) with q7|q7
         ·exact False.elim (FQ.f2 _k52 0 q4 q9 q7)
         ·rcases step53 k (10) with q8|q8
          ·exact FQ.g11 _k59 13 m9 m7 x9 u0 ie q3 wax0 wax1 q1 q4 q8
          ·exact FQ.g11 _k59 14 m9 m5 x1 q3 wax0 wax1 q0 q1 q4 q8
        ·exact FQ.g12 _k60 10 m9 m5 x1 high.eq q3 wax0 wax1 q0 q1 q4 q9
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
         ·exact False.elim (FQ.f2 _k52 1 ay j7 q7)
         ·rcases step53 k (10) with q8|q8
          ·exact FQ.g11 _k59 13 m9 m7 x9 u0 ie q3 wax0 wax1 q1 q4 q8
          ·exact FQ.g12 _k60 11 m9 m5 x1 high.eq q3 wax0 wax1 q0 q4 j7 q8
        ·exact FQ.g12 _k60 12 m9 x9 u0 hg high.eq wax0 wax1 q0 q1 q4 y4
       ·rcases step53 r (12) with q9|q9
        ·exact False.elim (FQ.f9 _k57 7 m7 x9 u0 hg ie high.eq wax0 q1 y3 q9)
        ·exact FQ.g11 _k59 15 m9 m5 x9 u0 um q3 wax0 wax1 q0 q9
     ·rcases step53 r (12) with q1|q1
      ·exact False.elim (FQ.f5 _k53 2 hg high.eq wax0 j9 o5 q1)
      ·exact FQ.g12 _k60 13 m9 x1 ie high.eq q3 wax0 wax1 q0 j9 o3 q1
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q2|⟨q2,j1,q6,y9,t2,t6⟩
     ·exact FQ.g12 _k60 14 m9 x4 m5 av ie lm high.eq high.w2 q3 wax0 q2
     ·exact FQ.g12 _k60 15 m9 x4 x1 ie high.eq high.w2 q3 wax0 q2 j1 t6
    ·exact FQ.g11 _k59 16 m9 x4 m6 x1 uv ie high.w2 high.w5 q3 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g12 _k60 16 x4 m5 x1 x3 x9 u0 av ie high.eq high.w2 q3 y5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q3 with q2|⟨q2,j1,q6⟩|q2
   ·exact FQ.g12 _k60 17 x4 m8 x9 u0 un av ie high.eq q3 y5 q2
   ·exact FQ.g12 _k60 18 m5 x9 u0 av ie high.eq high.w2 q3 y5 q2 q6
   ·exact FQ.g11 _k59 17 x4 m6 x1 uv ie high.w2 high.w5 q3 y5 q2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g12 _k60 19 x4 m5 x1 x3 x9 u0 av cm ie high.eq high.w2 y5
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F555_5
open ProximityPrize.SubmissionBinaryLower.FQ.S
def fa:=m 4 (a (s v3 v4) v7)
def fb:=a (a (a (a (a (a (a (a (m 56211552 (s v0 v1)) (m 56211552 v1)) (m (-53220640) v2)) (m 17961592 v3)) (m 26022408 (s v4 v5))) (m (-43984000) v6)) (m (-11477896) (s v7 v5))) (m 558562 v8)) (m 6113776 v9)
def fc:=m 2 (k 16)
def fd:=s (a (a (s (m 2 v4) v7) z1) v6) v14
def fe:=m (-2) (k 16)
def ff:=s (m 4 v10) (m 2 (a v4 v0))
def fg:=m 3 (k 16)
def fh:=m 2 v10
def fi:=m 4 (a (s v4 v7) v5)
def fj:=m 5 (k 16)
def fk:=m (-3) (k 16)
def fl:=m (-6) (k 16)
def fm:=a z0 z1
def dK:=L fc v0
def dL:=E v0 (k 16)
def cb:=L v0 z1
def es:=L (k 2) v1
def eD:=L (s v1 v0) (m 2 z0)
def eJ:=L (a (k 21) z1) v1
def eU:=L (s v1 v0) (m 2 (k 10))
def d:=L z0 v0
def e:=L z0 v1
def f6:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def dM:=L fm v4
def J:=L v2 z0
def dP:=L v3 z0
def dS:=L (a (a v1 v2) v0) z1
def dW:=L z0 (a (a v3 v4) v2)
def e0:=L (m 4 (a (s v3 v5) v4)) (n (k 16))
def e4:=L (s v5 v1) (m 2 z1)
def dj:=L (a v2 v1) z1
def eb:=L (k 16) v3
def eh:=E v4 (s (a (m 2 v3) v5) v6)
def el:=L (k 2) v5
def ep:=L (s (a (m 3 v0) v1) (m 2 v2)) (s (a (a (s (m 2 v6) v4) z1) v0) v5)
def er:=L (s v6 v0) (m 2 (k 5))
def cU:=L (a v1 v0) z1
def x:=L z0 v2
def cB:=L z0 v3
def d7:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def d8:=L (k 16) v6
def dA:=L (a v7 z1) v5
def d9:=E v5 (s (a (m 2 v6) v2) v7)
def et:=E fi (m 0 (k 16))
def eu:=E fi (m 1 (k 16))
def ev:=E fi fj
def ew:=L v7 (k 10)
def ey:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def ez:=E v4 (s (a (m 2 v5) v6) v7)
def eA:=E v5 (k 16)
def eB:=E (m 4 (a (s v3 v7) v4)) fj
def eC:=L (a (k 21) z1) v4
def c:=L v6 z1
def dB:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def dC:=E v5 (s (a (m 2 v2) v3) v1)
def dD:=E v2 (k 16)
def eE:=E (m 4 (a (s v6 v1) v5)) (m 6 (k 16))
def cV:=L v7 z0
def dE:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def eF:=L v6 (k 13)
def eG:=L (m 7 (k 16)) (m 4 (a (s v6 v1) v5))
def eH:=L v6 (k 17)
def eI:=L z0 v4
def eK:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def eL:=L (k 16) v7
def eM:=E v6 (s (a (m 2 v7) v3) v8)
def eN:=E (m 4 (a (s v5 v8) v6)) fg
def eO:=L (s v8 v0) (m 2 (k 6))
def eP:=L (k 16) v4
def eQ:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def eR:=E v6 (s (a (m 2 v4) v2) v8)
def eS:=E (m 4 (a (s v5 v8) v6)) fj
def eT:=L (s v8 v0) (m 2 (k 5))
def cc:=T (a (a (a fb (m 1756611 v10)) (m 565255 v11)) (m 157589 v12)) z0
def h:=L z0 v8
def bM:=L z0 v5
def f:=L (m 2 v5) v9
def eV:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cW:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def eW:=E (a (s v3 v4) v7) z0
def eX:=L z0 v10
def b8:=L z0 v11
def eY:=L z0 v12
def cr:=L (n (k 16)) v10
def bC:=L (a v6 v5) (a v4 v0)
def cd:=E fa (k 16)
def eZ:=L (m (-4) (k 16)) v11
def b9:=L fk v12
def dF:=E fa fc
def f0:=L (m (-8) (k 16)) v11
def cX:=L fl v12
def dG:=L fg fa
def f1:=L (m (-12) (k 16)) v11
def g:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def cC:=L v5 (a v3 v0)
def da:=L (a (a v6 v0) v2) z1
def db:=L (m 3 fa) v11
def f2:=E fa (n (k 16))
def f3:=L fe v12
def f4:=L (m 2 (a z1 z1)) (s v4 v6)
def dH:=L z0 (a (a v3 v7) v0)
def f5:=L fa (n (k 16))
def bN:=L (m 0 (k 16)) v12
def f7:=L fa fe
def f8:=L (a fl (m 1 fa)) v12
def b:=T (a (a (a (a fb (m (-13059273) v10)) (m 1756611 v11)) (m 565255 v12)) (m 157589 v13)) z0
def i:=L (n (k 16)) v11
def bi:=L (a v0 v2) z1
def f9:=L (n v0) v3
def bm:=L (s v10 (k 16)) v8
def b0:=L (k 16) v10
def dI:=L (a (m (-12) (k 16)) (m 3 fa)) v12
def dJ:=L (a fl (m 1 fa)) v13
def d1:=L (s fh v0) v4
def bj:=L (a v2 v5) z1
def bz:=L (a v0 v2) v6
def bE:=L (m (-12) (k 16)) v12
def b2:=L fl v13
def ci:=L v10 v4
def bF:=L fc v10
def bg:=E v8 v10
def bG:=E v10 fg
def bH:=L fh (m 3 v8)
def cI:=L (m 4 (k 16)) v10
def cJ:=L (m 4 (k 16)) v8
def cK:=L (a (k 16) v6) v4
def dN:=L fc fa
def dd:=L (s (m 3 fa) (m 15 (k 16))) v12
def d2:=L v7 v4
def dO:=L fj fa
def bV:=L (m (-4) (k 16)) v12
def cj:=L (m 7 (k 16)) fa
def ck:=E v3 (s v4 v7)
def M:=E v10 (k 16)
def bW:=L (m 4 (k 16)) v11
def bu:=L (m 9 (k 16)) v12
def bI:=L (m 6 (k 16)) v13
def U:=L z0 v9
def dQ:=L fm v7
def N:=L v5 z0
def dR:=L fm v3
def cL:=L v6 v4
def b7:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def de:=L fm v0
def dT:=L (m 2 v5) (a v4 v0)
def dU:=L z1 v5
def bX:=L (k 2) v9
def bh:=E v2 z1
def dV:=L (m 2 fm) (s v4 v6)
def bY:=E fa fj
def bl:=L (m 0 (k 16)) v13
def df:=L v7 (k 21)
def d3:=L (m 2 (a (k 5) z1)) (s v4 v6)
def dX:=L (a (k 10) z1) v4
def d4:=L (a (k 21) z1) v7
def cM:=L (m 5 v7) (a (a (s (a (m 4 v10) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def bJ:=E v10 fc
def bc:=L fe v13
def cN:=L (m 11 (k 16)) fa
def dY:=L (m 2 (a (k 10) z1)) (s v4 v6)
def b3:=L z0 v14
def D:=L (a v2 (m 3 v5)) v14
def dZ:=L fa z0
def d5:=L (a fh v14) (a v7 v4)
def dg:=L (m (-5) (k 16)) v12
def bA:=L ff v14
def e1:=L v14 (k 16)
def cO:=L (m (-4) (k 16)) v13
def cP:=L fc v11
def dh:=L fc v12
def e2:=L v14 fc
def e3:=L v14 fg
def cQ:=L v14 (s (m 4 v10) (k 16))
def bK:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v14) v0)
def r:=E v7 (s (a fh v14) v4)
def e5:=L (m (-9) (k 16)) v12
def di:=E fa fg
def e6:=L (m 2 (a (k 6) z1)) (s v4 v6)
def cR:=L v5 z1
def d6:=L (k 3) v14
def e7:=E fa (m 4 (k 16))
def bB:=E v14 z1
def e8:=L fd (s (a (m 3 v6) v2) (m 2 v0))
def be:=G (m 2 (s (m 3 v4) fh)) (a (m 3 (s v14 v0)) v6)
def cl:=E fa (m 6 (k 16))
def cm:=L fk v13
def dk:=L (s v9 (m 2 v5)) (m 4 z0)
def dl:=L (m 4 fm) (s v9 (m 2 v5))
def cn:=L v9 z0
def dm:=L (s (a (m 3 v6) v2) (m 2 v0)) fd
def e9:=L v3 (k 13)
def ea:=L (a (k 13) z1) v3
def dn:=L fd z0
def bL:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def co:=L (m (-8) (k 16)) v12
def ec:=L v3 (k 17)
def ed:=E fa (m 7 (k 16))
def ee:=L (a (k 17) z1) v3
def ef:=L (m 8 (k 16)) fa
def dp:=L fa (m 9 (k 16))
def dq:=E fa (m 10 (k 16))
def eg:=L v4 (k 21)
def dr:=L fa (m 15 (k 16))
def ds:=E fa (m 16 (k 16))
def dt:=L (m 17 (k 16)) fa
def bZ:=L (m 4 (s (s (a v14 fh) v7) v4)) v15
def ei:=L v15 (k 16)
def ej:=L v15 fc
def ek:=L v15 fg
def cS:=L (s v15 (k 16)) v11
def cT:=L (s v14 (k 16)) v11
def cp:=L (a fe (m 2 v14)) v13
def ca:=L (a fk (m 3 v15)) v12
def cq:=L ff v15
def du:=L (m 4 v10) v11
def dv:=L (m 4 v10) v14
def em:=L (k 2) v4
def dw:=L (m 2 v2) v4
def dx:=L (a fe (m 2 v15)) v13
def dy:=L (a fk (m 3 v16)) v12
def en:=L (m 4 (s (s (a v14 fh) v7) v4)) v16
def dz:=L ff v16
def eo:=L (a fe (m 2 v16)) v13
def j:Int:=29439488
def l:Int:=558562
def o:Int:=1695765
def q:Int:=5269833
def t:Int:=18341328
def w:Int:=472767
def y:Int:=157589
def z:Int:=1756611
def A:Int:=565255
def B:Int:=6113776
def I:Int:=26942388
def V:Int:=2826275
def W:Int:=787945
def b1:Int:=8783055
def b4:Int:=14544512
def b5:Int:=1675686
def b6:Int:=30568880
def ba:Int:=43984000
def bb:Int:=73423488
def bd:Int:=2792810
def bf:Int:=6950880
def bk:Int:=131952000
def bn:Int:=219920000
def bo:Int:=2316960
def bp:Int:=36536512
def bq:Int:=3861600
def br:Int:=60787296
def bs:Int:=69211424
def bt:Int:=73073024
def bv:=-73073024
def bw:Int:=14259754
def bx:Int:=2497100
def bD:Int:=43633536
def bO:=-4490398
def bP:Int:=12227552
def bQ:Int:=34953088
def bR:Int:=41903968
def bS:Int:=44903980
def bT:Int:=7272256
def bU:Int:=80849683
def ce:Int:=13059273
def cf:Int:=31452352
def cg:Int:=4490398
def ch:Int:=53220640
def cs:=-1675686
def ct:=-2792810
def cu:Int:=1158480
def cv:Int:=18268256
def cw:Int:=22989257
def cx:Int:=27122528
def cy:Int:=4964992
def cz:Int:=5087295
def cA:Int:=72722560
def cD:Int:=26772064
def cE:Int:=4212064
def cF:Int:=42196256
def cG:Int:=50903680
def cH:Int:=7243168
def cY:=-83642493
def cZ:Int:=106968229
def d0:Int:=142634912
def dc:=-219219072
@[reducible] def c0:List FQ.C:=[p [dK,dL] [1,1]]
@[reducible] def c1:List FQ.C:=[p [cb,es,eD] [1,1,1],p [cb,eJ,eU] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [d,e,f6,dM,J,dP] [4,1,1,1,3,2]]
@[reducible] def c3:List FQ.C:=[p [d,dS,dW,e0,e4] [4,4,4,1,4]]
@[reducible] def c4:List FQ.C:=[p [cb,e,dj,eb,eh,el,ep,er] [1,3,2,2,-1,2,1,3]]
@[reducible] def c5:List FQ.C:=[p [d,cU,x,cB,d7,d8,dA,d9,et] [14,6,1,2,2,2,5,-1,1],p [d,cU,x,cB,d7,d8,dA,d9,eu] [14,6,1,2,2,2,5,-1,1],p [d,cU,x,cB,d7,d8,d9,ev,ew] [14,6,6,2,2,12,-6,1,10],p [d,cU,x,ey,ez,eA,eB,eC,c] [14,6,2,2,4,8,1,10,4],p [cb,dB,dC,dD,eE,cV,dE,eF] [14,4,12,8,-3,6,6,12],p [cb,dB,dC,dD,eG,cV,dE,eH] [14,4,12,8,3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [cb,e,dj,cB,eI,eK,eL,eM,eN,eO] [10,14,6,6,2,2,12,-6,1,10],p [cb,e,x,cB,eP,eQ,eR,eS,cV,eT] [8,8,4,4,12,2,-6,1,8,10]]
@[reducible] def c7:List FQ.C:=[p [cc,h,d,x,bM,f,eV,cW,eW,eX,b8,eY] [1,l,cD,34747360,cD,B,b4,j,-17961592,z,A,y],p [cc,h,cr,d,x,bM,f,bC,cW,cd,eZ,b9] [1,l,z,bP,5658336,bP,B,b4,j,bO,A,y],p [cc,h,cr,d,x,bM,f,bC,cW,dF,f0,cX] [1,l,z,bP,5658336,bP,B,b4,j,bO,A,y],p [cc,h,cr,d,x,bM,f,bC,cW,dG,f1,cX] [1,l,z,bP,5658336,bP,B,b4,j,cg,A,y],p [cc,h,cr,c,d,e,g,f,cC,da,db,f2,f3,f4] [3,b5,q,10024128,131488000,cx,cx,t,bf,51171808,o,-3259505,w,70756064],p [cc,h,cr,c,d,e,g,f,cC,da,dH,f5,db,bN] [3,b5,q,80780192,60731936,cx,cx,t,bf,51171808,70756064,14429511,o,w],p [cc,h,cr,c,d,e,g,f,cC,da,dH,db,f7,f8] [3,b5,q,80780192,60731936,cx,cx,t,bf,51171808,70756064,o,13956744,w]]
@[reducible] def c8:List FQ.C:=[p [b,i,c,d,bi,f9,e,g,f,cC,bm,b0,dI,dJ,d1] [1,z,ba,45125792,36962720,14929088,4064480,4064480,B,bo,l,24717273,A,y,18608992],p [b,i,c,d,e,g,f,bj,bm,b0,bz,cd,bE,b2,d1] [3,q,166905088,cF,j,j,t,bf,b5,108643915,bQ,1248550,o,w,bt],p [b,i,c,d,bi,e,g,f,bj,ci,cd,bE,bF,bg,b2] [3,q,bk,115269280,bQ,j,j,t,bf,bt,1248550,o,35570891,cs,w],p [b,i,c,d,bi,e,g,f,bj,ci,cd,bE,bG,bH,b2] [3,q,bk,115269280,bQ,j,j,t,bf,bt,1248550,o,-35012329,l,w],p [b,i,c,d,e,g,f,bj,bz,cd,bE,cI,cJ,d1,b2] [3,q,166905088,cF,j,j,t,bf,bQ,1248550,o,cZ,b5,bt,w],p [b,c,d,e,g,f,bj,bm,bz,ci,cK,dN,dd,b8,b2] [3,131334197,115269280,j,j,t,bf,b5,bQ,37502133,35570891,3838745,o,q,w],p [b,i,c,d,f,bj,bm,bz,ci,cK,d2,dd,dG,b2] [1,z,92843879,107115232,B,bo,l,cG,12500711,2043801,j,A,6186163,y],p [b,i,c,d,f,bj,bm,bz,ci,cK,d2,dO,bV,b2] [1,z,92843879,107115232,B,bo,l,cG,12500711,2043801,j,cg,A,y],p [b,i,c,d,f,bj,bm,bz,ci,cK,d2,cj,bE,b2] [1,z,92843879,107115232,B,bo,l,cG,12500711,2043801,j,cg,A,y],p [b,h,d,bM,f,bC,ck,M,bW,bu,bI,J,cV] [1,l,bP,41667040,B,ba,-17961592,ce,z,A,y,ch,j],p [b,h,c,d,U,ck,M,bW,bu,bI,J,dQ,N,dR] [1,l,ba,56211552,B,26022408,ce,z,A,y,ch,b4,b4,ba],p [b,h,c,e,g,U,cL,b7,M,bW,bu,bI,J,N,de] [3,b5,58878976,I,I,t,bt,bx,39177819,q,o,w,bR,bD,80316192],p [b,h,c,d,cC,dT,ck,M,bW,bu,bI,J,dU,bX] [1,l,ba,bP,j,b4,11477896,ce,z,A,y,ch,ba,B],p [b,h,c,d,e,g,U,ck,M,bW,bu,bI,bh,N,dV] [3,b5,58878976,80316192,j,j,t,4994200,39177819,q,o,w,bR,bD,bt],p [b,h,i,d,U,M,bY,bN,bl,N,df,d3,J] [1,l,z,56211552,B,ce,bO,A,y,b4,j,ba,ch],p [b,h,i,c,bi,U,M,bY,bN,bl,dX,N,df,de] [1,l,z,ba,ch,B,ce,bO,A,y,ba,b4,j,109432192],p [b,h,i,c,x,bi,e,g,M,bY,bN,bl,N,d4,bX] [1,l,z,ba,44511808,9764448,21992000,21992000,ce,6505602,A,y,b4,bp,B],p [b,h,i,c,x,e,g,U,M,bY,bN,bl,N,d4,d3] [1,l,z,37474368,21728096,18737184,18737184,B,ce,4878194,A,y,b4,cD,6509632],p [b,i,c,d,U,cM,bJ,bg,b9,bc,J,cN,N,dY] [5,b1,58878976,133860320,b6,j,180261507,ct,V,W,266103200,22451990,cA,102162048]]
@[reducible] def c9:List FQ.C:=[p [b,i,c,d,x,b3,e,g,f,D,bm,b0,dZ,dI,dJ,d5] [5,b1,bn,br,cf,bs,bb,bb,b6,bq,bd,83642493,4992984,V,W,bt],p [b,i,c,d,x,b3,e,g,f,D,bm,b0,cd,bE,b2,d5] [5,b1,bn,br,cf,bs,bb,bb,b6,bq,bd,83642493,bw,V,W,bt],p [b,i,c,d,x,b3,e,g,f,D,cd,bE,cI,cJ,d5,b2] [5,b1,bn,br,cf,bs,bb,bb,b6,bq,bw,V,bU,bd,bt,W],p [b,h,c,d,bi,e,g,f,bj,b0,b7,b8,dg,bA,e1,cO] [3,b5,bk,cF,bQ,I,I,t,bf,cZ,bx,q,o,bp,bp,w],p [b,h,c,d,bi,e,g,f,bj,b0,b7,cP,dh,bA,e2,bl] [3,b5,bk,cF,bQ,I,I,t,bf,cZ,bx,q,o,bp,bp,w],p [b,h,c,d,bi,e,g,f,bj,b0,b7,cP,bu,bA,e3,bl] [3,b5,bk,cF,bQ,I,I,t,bf,cZ,bx,q,o,bp,bp,w],p [b,h,c,d,e,g,U,b7,M,bW,bu,bA,bI,J,N,cQ] [3,b5,bk,cH,I,I,t,bx,39177819,q,o,bp,w,bR,bD,bp],p [b,h,c,d,e,g,U,ck,M,bW,bu,bA,bI,bh,N,cQ] [3,b5,bk,cH,j,j,t,4994200,39177819,q,o,bp,w,bR,bD,bp],p [b,h,c,x,e,g,f,D,b0,bz,bK,r,dF,b8,e5,b2] [5,bd,159132704,39876480,d0,cE,b6,bq,bU,8424128,bs,bv,bw,b1,V,W],p [b,h,i,c,x,e,g,U,b0,bK,r,di,cX,cO,e6,N] [3,b5,q,85651040,11640160,82983616,2667424,t,41138373,40158096,-40158096,7941566,o,w,6142864,bD],p [b,h,i,c,d,x,e,g,cR,b0,r,di,cX,cO,bX,d6] [5,bd,b1,bn,br,27590752,bb,bb,cA,bU,bv,bw,V,W,b6,bt],p [b,h,c,x,e,g,f,D,b0,bz,bK,r,e7,b8,b9,bc] [5,bd,159132704,39876480,d0,cE,b6,bq,bU,8424128,bs,bv,bw,b1,V,W],p [b,h,i,d,U,bz,r,M,bY,bN,bl,N,d3,bh,bB] [1,l,z,85651040,B,j,j,71938249,bO,A,y,b4,bb,23781152,j],p [b,h,i,c,x,e,g,U,b0,r,bY,bN,bl,N,d4,e8] [1,l,z,83041792,54276256,31756448,31756448,B,25998519,-19528896,11387826,A,y,b4,cD,19528896],p [b,h,i,c,d,x,e,g,cR,b0,r,bY,bN,bl,bX,d6] [5,bd,b1,bn,br,27590752,bb,bb,cA,bU,bv,bw,V,W,b6,bt],p [b,h,c,d,D,be,cM,M,cl,b8,bV,cm,J,bX,dk] [5,bd,144014016,82779296,51081024,17027008,j,114946285,-22451990,b1,V,W,215022176,70829136,40260256],p [b,h,c,d,b3,D,be,r,M,cl,b8,bV,cm,J,dl] [1,l,31746752,19499808,6499936,772320,12237248,j,cw,bO,z,A,y,52448320,B],p [b,h,b3,f,be,r,M,cl,b8,bV,cm,J,cn,dm,e9] [1,l,16739812,bT,B,20536628,29677425,-6998461,z,A,y,34285528,cu,18935112,10032252],p [b,h,c,d,b3,f,b0,r,cl,b8,bV,cm,J,cn,ea] [1,l,ba,56211552,bT,bT,1485239,-7272256,4687538,z,A,y,ch,cu,36711744],p [b,h,c,bi,f,be,r,M,cl,b8,bV,cm,J,cn,dn] [1,l,9929984,bo,bT,19509504,ba,cw,bO,z,A,y,cG,cu,b4],p [b,h,c,d,U,r,bL,M,cl,b8,bV,cm,bh,bB,N] [1,l,ba,31737056,B,cy,24474496,cw,bO,z,A,y,-44677344,cy,b4],p [b,h,i,c,d,D,be,cM,M,cj,co,b2,J,bX,dk] [5,bd,b1,144014016,82779296,51081024,17027008,j,114946285,22451990,V,W,215022176,70829136,40260256],p [b,h,i,c,d,b3,D,be,r,M,cj,co,b2,J,dl] [1,l,z,31746752,19499808,6499936,772320,12237248,j,cw,cg,A,y,52448320,B],p [b,h,i,b3,f,be,r,M,cj,co,b2,J,cn,dm,ec] [1,l,z,16739812,bT,B,20536628,29677425,6998461,A,y,34285528,cu,18935112,10032252],p [b,h,i,c,d,b3,f,b0,r,ed,co,b2,J,cn,ee] [1,l,z,ba,56211552,bT,bT,1485239,-7272256,4687538,A,y,ch,cu,36711744],p [b,h,i,c,bi,f,be,r,M,cj,co,b2,J,cn,dn] [1,l,z,9929984,bo,bT,19509504,ba,cw,cg,A,y,cG,cu,b4],p [b,h,i,c,d,U,r,bL,M,cj,co,b2,bh,bB,N] [1,l,z,ba,31737056,B,cy,24474496,cw,cg,A,y,-44677344,cy,b4],p [b,h,i,c,d,f,bj,D,be,r,bL,M,bE,ef,b2] [5,bd,b1,191457856,130223136,b6,673248,3637184,28462144,81749248,65448192,114946285,V,22451990,W],p [b,i,c,x,bi,e,g,f,D,bK,r,bJ,bg,b9,bc,dp] [5,b1,150708576,39876480,8424128,d0,cE,b6,bq,bs,bv,cY,ct,V,W,bw],p [b,c,x,bi,e,g,f,D,bK,r,bJ,bg,b9,bc,dq,b8] [5,150708576,39876480,8424128,d0,cE,b6,bq,bs,bv,cY,ct,V,W,bw,b1],p [b,i,c,x,b3,f,D,be,bL,bJ,bg,b9,bc,cN,eg] [3,q,105179936,195928896,77999232,t,bo,cD,88318464,-69586123,cs,o,w,13471194,205317312],p [b,i,c,d,cR,be,cM,bJ,bg,b9,bc,J,cN,bX,d6] [5,b1,144014016,82779296,cA,17027008,j,112153475,ct,V,W,266103200,22451990,b6,51081024]]
@[reducible] def c10:List FQ.C:=[p [b,i,c,d,e,g,U,r,bJ,bg,b9,bc,bh,bB,N,dp] [5,b1,bn,br,bb,bb,b6,bv,cY,ct,V,W,-27590752,bv,cA,bw],p [b,c,d,e,g,U,r,bJ,bg,b9,bc,bh,bB,N,dq,b8] [5,bn,br,bb,bb,b6,bv,cY,ct,V,W,-27590752,bv,cA,bw,b1],p [b,i,c,d,U,r,bL,bJ,bg,b9,bc,bh,bB,N,cN] [1,z,ba,31737056,B,cy,24474496,22430695,-558562,A,y,-44677344,cy,b4,cg],p [b,i,c,x,bi,e,g,f,D,bK,r,bG,bH,b9,bc,dr] [15,26349165,452125728,119629440,25272384,427904736,12636192,91706640,11584800,207634272,dc,-248134669,bd,8478825,2363835,42779262],p [b,c,e,f,D,be,bK,r,bG,bH,b9,bc,J,ds,b8] [3,88740320,77999232,t,bo,cE,38999616,-28680384,-36148329,l,o,w,1346496,6028614,q],p [b,i,c,d,b3,f,D,be,r,bG,bH,b9,bc,J,dt] [3,q,95240256,58499424,19499808,t,bo,36711744,88318464,67850647,l,o,w,157344960,13471194],p [b,i,c,d,e,g,U,r,bG,bH,b9,bc,bh,bB,N,dr] [15,26349165,659760000,182361888,220270464,220270464,91706640,dc,-248134669,bd,8478825,2363835,-82772256,dc,218167680,42779262],p [b,c,d,U,r,bL,bG,bH,b9,bc,bh,bB,N,ds,b8] [3,bk,95211168,t,14894976,bb,67850647,l,o,w,-134032032,14894976,bD,-13471194,q],p [b,i,c,d,U,r,bL,bG,bH,b9,bc,bh,bB,N,dt] [3,q,bk,95211168,t,14894976,bb,67850647,l,o,w,-134032032,14894976,bD,13471194],p [b,i,c,d,e,g,f,D,be,bK,r,bL,cI,cJ,b9,bc] [3,q,97115096,24451080,53716464,168312,t,bo,8062828,26774076,-4902552,12393852,2878597,b5,o,w]]
@[reducible] def c11:List FQ.C:=[p [b,h,c,d,x,b3,e,g,f,D,b0,b7,b8,dg,bZ,ei,cO] [5,bd,bn,br,cf,bs,bS,bS,b6,bq,bU,28519508,b1,V,cv,cv,W],p [b,h,c,d,x,b3,e,g,f,D,b0,b7,cP,dh,bZ,ej,bl] [5,bd,bn,br,cf,bs,bS,bS,b6,bq,bU,28519508,b1,V,cv,cv,W],p [b,h,c,d,x,b3,e,g,f,D,b0,b7,cP,bu,bZ,ek,bl] [5,bd,bn,br,cf,bs,bS,bS,b6,bq,bU,28519508,b1,V,cv,cv,W],p [b,h,c,d,b3,e,g,bM,f,D,bC,b0,b7,cS,bu,bZ,bI] [3,b5,94011196,21296056,7281140,I,I,72384500,t,13798192,37940804,2980845,9523544,q,o,q,w],p [b,c,d,e,g,cR,f,b7,cT,bF,cp,ca,bA,cq,bg,J,cQ] [3,bk,cH,I,I,bf,t,bx,q,7708515,w,o,31449217,cz,cs,bR,25233850],p [b,c,d,e,g,bM,f,bC,b7,bF,cp,ca,cq,bg,J,du,dv] [3,69053566,cH,I,I,55947554,t,62898434,bx,7708515,w,o,cz,cs,bR,q,945534],p [b,c,d,e,g,U,b7,cT,bF,cp,ca,bA,cq,bg,bh,N,cQ] [3,bk,cH,I,I,t,bx,q,7708515,w,o,31449217,cz,cs,bR,bD,25233850],p [b,c,d,e,g,U,ck,bF,cp,ca,cq,bg,bh,N,em,du,dv] [3,bk,70141602,j,j,t,4994200,7708515,w,o,cz,cs,bR,bD,62898434,q,945534],p [b,c,d,e,g,cL,f,bC,b7,dw,cT,cp,ca,bA,cq,bG,bH] [3,102436284,50759988,I,I,22564836,t,bf,bx,20951984,q,w,o,6215367,cz,-7149953,l],p [b,c,d,e,g,cL,f,bC,b7,dw,cT,cp,ca,bA,cq,cI,cJ] [3,102436284,50759988,I,I,22564836,t,bf,bx,20951984,q,w,o,6215367,cz,6032829,b5]]
@[reducible] def c12:List FQ.C:=[p [b,c,d,x,b3,e,g,f,D,bm,b7,b8,cS,bF,dx,dy,bZ,en] [5,bn,br,cf,bs,bS,bS,b6,bq,bd,28519508,569514,8213541,83642493,W,V,9789431,8478825],p [b,c,d,b3,e,g,bM,f,D,bC,bm,b7,cS,bF,dx,dy,bZ,dz] [1,36829782,7939160,5368708,8980796,8980796,13592602,B,2918448,7154218,l,3594752,z,10856661,y,A,2071789,o],p [b,c,d,x,b3,e,g,cL,f,D,bm,b7,cS,bF,eo,ca,dz,bZ] [3,129817564,36996612,15651008,39111552,I,I,2134436,t,bo,b5,16306604,q,49137027,w,o,945534,10357128]]
end _F555_5
private theorem _k62:FQ.allOk 1 _F555_5.c0=true:=by decide +kernel
private theorem _k63:FQ.allOk 2 _F555_5.c1=true:=by decide +kernel
private theorem _k64:FQ.allOk 5 _F555_5.c2=true:=by decide +kernel
private theorem _k65:FQ.allOk 6 _F555_5.c3=true:=by decide +kernel
private theorem _k66:FQ.allOk 7 _F555_5.c4=true:=by decide +kernel
private theorem _k67:FQ.allOk 8 _F555_5.c5=true:=by decide +kernel
private theorem _k68:FQ.allOk 9 _F555_5.c6=true:=by decide +kernel
private theorem _k69:FQ.allOk 13 _F555_5.c7=true:=by decide +kernel
private theorem _k70:FQ.allOk 14 _F555_5.c8=true:=by decide +kernel
private theorem _k71:FQ.allOk 15 _F555_5.c9=true:=by decide +kernel
private theorem _k72:FQ.allOk 15 _F555_5.c10=true:=by decide +kernel
private theorem _k73:FQ.allOk 16 _F555_5.c11=true:=by decide +kernel
private theorem _k74:FQ.allOk 17 _F555_5.c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem early73at46:MixRules62 .psi 16 ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ 157589:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m7:=h.q.hv.1;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q5,j2,y6,o7⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2⟩
  ·have mixZ:=rootZero73 (by decide) q5 mix (by decide)
   obtain ⟨q2,j1,q6,y9⟩:=mixZ
   exact FQ.g13 _k69 0 m9 x1 m7 un ut ezr erz q5 j2 o7 y9
  ·have mixZ:=rootOne73 (by decide) q5 mix (by decide)
   try simp only[TSpec62,psiSpec] at mixZ
   obtain ⟨q2,j1⟩:=mixZ
   exact FQ.g13 _k69 1 m9 x0 x1 m7 un ut ue erz q5 j2 j1
  ·have mixZ:=pickZero73_2 (by decide) q5 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k69 2 m9 x0 x1 m7 un ut ue erz q5 j2 j1
  ·have mixZ:=pickZero73_3 (by decide) q5 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q2,j1⟩
   ·exact FQ.g13 _k69 3 m9 x0 x1 m7 un ut ue erz q5 j2 j1
  ·have mixZ:=pickZero73_4 (by decide) q5 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q2,j1,q6⟩|⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with q0|q0
    ·exact False.elim (FQ.f6 _k65 0 m7 ez kwz q5 q0)
    ·exact FQ.g13 _k69 4 m9 x0 h.q.he.2 x1 h.b0 h.so ut uk ez j2 q2 q6 q0
   ·exact FQ.g13 _k69 5 m9 x0 h.q.he.2 x1 h.b0 h.so ut uk ez kwz q5 j2 q6
   ·exact FQ.g13 _k69 6 m9 x0 h.q.he.2 x1 h.b0 h.so ut uk ez kwz j2 q2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.q.he.2;have x0:=h.q.hL;have x1:=h.q.hi;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q5,j2⟩|⟨q5,j2⟩|⟨q5,j2,y6⟩|⟨q5,j2,y6⟩|⟨q5,j2⟩
  ·obtain ⟨q2,j1⟩:=jointFarLeft73 mix q5
   rcases hf with q0|q0
   ·exact FQ.g14 _k70 0 x0 m6 x1 h.q.hv.2 h.q.hK x9 u0 ut uk cm hg j2 j1 q0
   ·exact FQ.g15 _k71 0 x0 m6 x1 h.q.hv.1 h.q.ha x9 u0 ut av cm hg q5 j2 j1 q0
  ·rcases h.far1 hg more q5 with q2|q2
   ·obtain ⟨q0,j9,o1⟩:=jointFarOne73 mix q5 (by decide)
    rcases hf with q1|q1
    ·exact FQ.g14 _k70 1 x0 m6 x1 x9 u0 ut uv cm hg ie q5 j2 o1 q1
    ·exact FQ.g15 _k71 1 x0 m6 x1 h.q.hv.1 h.q.ha x9 u0 ut av cm hg q5 j2 o1 q1
   ·rcases h.bucket hg with q0|⟨q0,j9⟩|⟨q0,j9⟩|⟨q0,j9⟩
    ·exact False.elim (FQ.f1 _k62 0 q2 q0)
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k70 2 x0 m6 x1 h.q.hv.2 x9 u0 ut uv gr q5 j2 q2 j9 j4
    ·obtain ⟨q1,j0,j4⟩:=jointFarOne73 mix q5 (by decide)
     exact FQ.g14 _k70 3 x0 m6 x1 h.q.hv.2 x9 u0 ut uv gr q5 j2 q0 j9 j4
    ·rcases hf with q1|q1
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g14 _k70 4 x0 m6 x1 x9 u0 ut uv ie q5 j2 q0 j9 q1 y3
     ·obtain ⟨q4,y1,y3⟩:=jointFarOne73 mix q5 (by decide)
      exact FQ.g15 _k71 2 x0 m6 x1 h.q.hv.1 h.q.ha x9 u0 ut av q5 j2 q0 j9 q1 y3
  ·rcases jointFarTwo73 mix q5 hp (by decide) with ⟨q2,j1,q6⟩|⟨q2,j1⟩
   ·exact FQ.g14 _k70 5 m6 x1 x9 u0 ut uv cm ie gr her q5 y6 j1 q6
   ·exact FQ.g14 _k70 6 x0 m6 x1 ut uv cm ie gr her hw y6 q2 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k70 7 x0 m6 x1 ut uv cm ie gr her hw q5 y6 j1
  ·obtain ⟨q2,j1⟩:=jointFarRest73 mix q5 (by decide) (by decide)
   exact FQ.g14 _k70 8 x0 m6 x1 ut uv cm ie gr her hw q5 j2 j1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m9:=h.q.hc;have x1:=h.q.hi;have x3:=h.q.ha;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with q3|q3
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=commonBands73 (by decide) q3 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g16 _k73 0 m9 m6 x1 m7 x3 x9 u0 ut av hg hs hL wax1 q2 q1 j0
    ·have q0:=q2
     obtain ⟨q1,j0⟩:=mixCell
     exact FQ.g15 _k71 3 m9 m6 x1 h.q.hv.2 x9 u0 ut uv hg hs hL wax1 q2 q1 j0
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k73 1 m9 m6 x1 m7 x3 x9 u0 ut av hg hs wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g15 _k71 4 m9 m6 x1 h.q.hv.2 x9 u0 ut uv hg hs wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g16 _k73 2 m9 m6 x1 m7 x3 x9 u0 ut av hg hs wax1 wax3 q2 q1 j5
    ·have q0:=q2
     obtain ⟨q1,j0,j4,j5⟩:=mixCell
     exact FQ.g15 _k71 5 m9 m6 x1 h.q.hv.2 x9 u0 ut uv hg hs wax1 wax3 q2 q1 j5
   ·rcases nu with q2|q2
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     exact FQ.g16 _k73 3 m9 m6 x1 x3 x9 u0 un ut av ue hg hs lmu wax2 q2 j4
    ·have q0:=q2
     obtain ⟨q1,j0,j4⟩:=mixCell
     rcases h.vCases with q4|⟨q4,y1,y3,o4,o9,t5⟩
     ·rcases step53 w (0) with q9|q9
      ·exact FQ.g14 _k70 9 m9 x1 un ut ue hk q3 wax0 wax2 j4 q4 q9
      ·rcases h.uCases with q7|⟨q7,t1,w7,w8,w9⟩
       ·rcases step53 i (0) with q8|q8
        ·rcases nearDiv53 nuq with j3|⟨j3,t7⟩
         ·exact FQ.g15 _k71 6 m9 m6 x1 x9 u0 m1 hs q3 wax0 wax2 q2 j4 q4 q7 j3
         ·rcases step53 k (0) with j8|j8
          ·exact False.elim (FQ.f5 _k64 0 m7 x9 u0 q9 q8 j8)
          ·exact FQ.g14 _k70 10 m9 m6 x1 m1 hk q3 wax0 wax2 j4 q4 q9 q7 j8
        ·exact FQ.g14 _k70 11 m9 m6 x9 u0 m1 re hs q3 wax0 wax2 j4 q4 q7 q8
       ·exact FQ.g14 _k70 12 m9 m6 x1 uk ur hk q3 wax0 wax2 j4 q4 q7 t1
     ·have vr:=hv q4
      rcases nearDiv53 nuq with q9|⟨q9,j7⟩
      ·exact FQ.g15 _k71 7 m9 m6 x1 x9 u0 m1 hk q3 wax0 wax2 q2 j4 q4 t5 q9
      ·rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exact False.elim (FQ.f2 _k63 0 m6 vr q7)
       ·exact FQ.g14 _k70 13 m9 m6 x1 x9 u0 m1 hk q3 wax0 wax2 j4 q4 t5 q7
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q2|q2
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k74 0 m6 x1 m7 x3 x9 u0 ut av cm hs hL lmu2 q3 y2 y q2 q0
    ·exact FQ.g17 _k74 1 m6 x1 x3 x9 u0 un ut av ue cm hs lmu2 q3 y2 y q2 q0
   ·rcases nu with q0|q0
    ·exact FQ.g17 _k74 2 m6 x1 m7 x3 x9 u0 re ut av cm hs lmu q3 y2 y q2 q0
    ·rcases h.bucket hg with q1|⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0⟩
     ·exact False.elim (FQ.f1 _k62 0 q3 q1)
     ·rcases h.vCases with q4|⟨q4,y1,y3,o4,o9,t5⟩
      ·rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·exact FQ.g16 _k73 4 m6 x1 x9 u0 um ut hs lmu2 q3 y2 y q2 q0 j0 q4 q9
       ·exact FQ.g16 _k73 5 m6 x1 x9 u0 un ut ue hs q3 y2 y q0 j0 q4 q9 j7
      ·have vr:=hv q4
       rcases nearDiv53 nuq2 with q9|⟨q9,j7⟩
       ·exact FQ.g16 _k73 6 m6 x1 x9 u0 m1 hs lmu2 q3 y2 y q2 q0 j0 q4 t5 q9
       ·exact FQ.g16 _k73 7 m6 x1 x9 u0 m1 hk q3 y2 y q0 j0 q4 t5 vr q9 j7
     ·exact FQ.g16 _k73 8 m6 x1 x9 u0 re ut ue hs rv lmu2 y2 y q2 q0 q1 j0
     ·exact FQ.g16 _k73 9 m6 x1 x9 u0 re ut ue hs rv lmu2 y2 y q2 q0 q1 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m1:=h.pay.pole.1;have m6:=h.q.he.2;have m7:=h.q.hv.1;have m8:=h.q.hv.2;have m9:=h.q.hc;have x0:=h.q.hL;have x1:=h.q.hi;have x3:=h.q.ha;have x9:=h.b0;have u0:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q3|⟨q3,y5⟩|⟨q3,y5⟩|⟨q3,y5⟩
  ·have paired:=mainBands73 (by decide) (one q3) (mainY q3) (mainY q3)
   simp only[Mode53.spec,gSpec45,pSpec45,TSpec62,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact False.elim (FQ.f8 _k67 0 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k67 1 m7 m8 x3 x9 u0 hg hw high.eq wax0)
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    exact FQ.g15 _k71 8 m9 m6 m7 x9 u0 ut av hg ie la high.eq wax0 wax1 wax2 q6
   ·obtain ⟨q2,j1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·exact False.elim (FQ.f9 _k68 0 m6 m7 m8 x3 x9 u0 hg high.eq wax0 q0)
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·exact FQ.g15 _k71 9 m9 x0 m6 m7 x9 u0 m1 hg la high.eq wax0 wax1 j1 q0 q1
     ·exact FQ.g15 _k71 10 m9 x0 m6 x1 m7 x9 u0 um hg high.eq wax0 wax1 j1 j0 j4
   ·obtain ⟨q2,j1,q6,y9⟩:=mixCell
    exact FQ.g15 _k71 11 m9 m6 m7 x9 u0 ut av hg ie la high.eq wax0 wax1 wax3 y9
   ·obtain ⟨q2,j1,q6⟩:=mixCell
    rcases step53 r (10) with q0|q0
    ·exact False.elim (FQ.f8 _k67 2 m7 m8 x3 x9 u0 hg high.eq wax0 q0)
    ·rcases h.uCases with q1|⟨q1,j0,j4,j5,o2⟩
     ·rcases step53 w (21) with q4|q4
      ·rcases step53 i (0) with q9|q9
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·exact False.elim (FQ.f9 _k68 1 m6 m7 x3 x9 hg la high.eq wax0 q9 q7)
        ·rcases h.vCases with q8|⟨q8,t0,o6,t8,t3,w4⟩
         ·exact FQ.g14 _k70 14 m9 x0 x1 m1 q3 wax0 wax2 q6 q1 q4 q7 q8
         ·exact FQ.g15 _k71 12 m9 x0 x1 m1 ie high.eq q3 wax0 wax2 q6 q1 q7 q8 t0
       ·exact FQ.g14 _k70 15 m9 x0 m6 m8 m1 q3 wax0 wax2 q6 q0 q1 q4 q9
      ·rcases h.highCash64 high with ⟨q9,j7⟩|q9|⟨q9,j7,y4,o0⟩|⟨q9,j7,y4,o0⟩
       ·exact FQ.g14 _k70 16 m9 x0 m6 m7 m8 x9 u0 q3 wax0 wax2 q6 q1 q4 q9
       ·exact False.elim (FQ.f8 _k67 3 m7 m8 x9 u0 high.eq q3 wax0 q4 q9)
       ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
        ·exact False.elim (FQ.f7 _k66 0 m6 m7 m8 hg high.eq j7 y4 q7)
        ·exact FQ.g14 _k70 17 m9 x0 m6 m7 x9 u0 m1 q3 wax0 wax2 q6 q1 q4 q7
       ·exact FQ.g15 _k71 13 m9 x0 m6 m7 x9 u0 m1 hg high.eq wax0 wax2 q6 q1 q4 y4
     ·exact FQ.g15 _k71 14 m9 x0 m6 x1 m7 x9 u0 um hg high.eq wax0 wax2 q6 j0 j4
   ·obtain ⟨q2,j1,q6,_⟩:=mixCell
    rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
    ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
     ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
      ·exact FQ.g15 _k71 15 m9 m6 x1 av lm high.w5 q3 wax0 wax1 wax2 q6 q0 q1 q4
      ·exact FQ.g15 _k71 16 m9 m6 x1 x3 av lm high.eq q3 wax0 wax1 wax2 q6 q0 q4
     ·rcases step53 k (13) with q4|q4
      ·exact FQ.g15 _k71 17 m9 x3 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j4 q4
      ·exact FQ.g15 _k71 18 m9 m6 x1 x3 ut hg high.eq wax0 wax1 wax2 q6 q0 q1 q4
     ·rcases step53 k (13) with q4|q4
      ·exact False.elim (FQ.f8 _k67 4 m6 lm high.eq q3 wax0 q0 j0 q4)
      ·exact FQ.g15 _k71 18 m9 m6 x1 x3 ut hg high.eq wax0 wax1 wax2 q6 q0 q1 q4
     ·exact FQ.g15 _k71 19 m9 m6 m8 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0
     ·exact FQ.g15 _k71 19 m9 m6 m8 ut lm high.eq q3 wax0 wax1 wax2 q6 q0 q1 j0
    ·exact FQ.g15 _k71 20 m9 m6 x1 m1 high.eq high.w2 q3 wax0 wax1 wax2 q6 q0 j9 o3
   ·rcases se q3 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨q2,j1⟩:=mixCell
     rcases h.vCases with q0|⟨q0,j9,o1,o5,o8,o3⟩
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5⟩|⟨q1,j0,j4,j5,o2⟩|⟨q1,j0,j4,j5,o2⟩
      ·rcases splitGap53 h.modT (by decide) (0) with q4|q4
       ·exact FQ.g15 _k71 21 m9 x0 m6 x1 av lm high.w5 q3 wax0 y7 j1 q0 q1 q4
       ·exact FQ.g15 _k71 22 m9 x0 m6 x1 x3 av lm high.eq q3 wax0 y7 j1 q0 q4
      ·rcases step53 k (17) with q4|q4
       ·exact FQ.g15 _k71 23 m9 x0 x3 ut lm high.eq q3 wax0 y7 j1 q0 q1 j4 q4
       ·exact FQ.g15 _k71 24 m9 x0 m6 x1 x3 ut hg high.eq eq7 y7 j1 q0 q1 q4
      ·rcases step53 k (17) with q4|q4
       ·exact False.elim (FQ.f8 _k67 5 m6 lm high.eq q3 wax0 q0 j0 q4)
       ·exact FQ.g15 _k71 24 m9 x0 m6 x1 x3 ut hg high.eq eq7 y7 j1 q0 q1 q4
      ·exact FQ.g15 _k71 25 m9 x0 m6 m8 ut lm high.eq q3 wax0 y7 j1 q0 q1 j0
      ·exact FQ.g15 _k71 25 m9 x0 m6 m8 ut lm high.eq q3 wax0 y7 j1 q0 q1 j0
     ·exact FQ.g15 _k71 26 m9 x0 m6 x1 m1 high.eq high.w2 q3 wax0 y7 j1 q0 j9 o3
    ·obtain ⟨q2,j1⟩:=mixCell
     exact FQ.g15 _k71 27 m9 x0 m6 x1 ut uv av lm high.eq high.w2 q3 wax1 ge8 j1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,j1,q6,y9,t2,t6⟩
   ·rcases hb2 q3 with q0|⟨q0,j9⟩|q0
    ·exact FQ.g15 _k71 28 x0 m6 m7 m8 x9 u0 ut av la high.eq q3 y5 y y2 q0
    ·exact FQ.g15 _k71 29 m6 m7 m8 x9 u0 ut av la high.eq q3 y5 y y2 q0 j9
    ·rcases step53 r (21) with q1|q1
     ·exact FQ.g15 _k71 30 x0 m6 m7 x3 ut av lm high.w2 q3 y5 y y2 q0 q1
     ·rcases h.uCases with q4|⟨q4,y1,y3,o4,o9⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with q9|q9
       ·exact False.elim (FQ.f2 _k63 1 m6 q1 q9)
       ·exact FQ.g14 _k70 18 x0 m6 x1 m1 high.w5 q3 y5 y y2 q2 q0 q4 q9
      ·exact FQ.g15 _k71 31 x0 m6 x1 um lm high.w5 q3 y5 y y2 q2 q0 y1 y3
   ·rcases hb2 q3 with q0|⟨q0,j9⟩|q0
    ·exact FQ.g15 _k72 0 x0 m6 x1 x9 u0 m1 high.eq q3 y5 y y2 q2 j1 t6 q0
    ·exact FQ.g15 _k72 1 m6 x1 x9 u0 m1 high.eq q3 y5 y y2 q2 j1 t6 q0 j9
    ·exact FQ.g15 _k72 2 x0 m6 x1 m1 high.eq high.w2 q3 y5 y y2 q2 j1 t6 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with q2|⟨q2,j1,q6,y9,t2,t6⟩
   ·rcases hb3 q3 with q0|⟨q0,j9,o1⟩|q0
    ·exact FQ.g15 _k72 3 x0 m6 m7 m8 x9 u0 ut av la high.eq q3 y5 y y2 q0
    ·exact FQ.g15 _k72 4 m6 x9 ut av lm la high.eq q3 y5 y y2 q2 q0 j9
    ·exact FQ.g15 _k72 5 x0 m6 x1 x3 ut av lm high.eq q3 y5 y y2 q2 q0
   ·rcases hb3 q3 with q0|⟨q0,j9,o1⟩|q0
    ·exact FQ.g15 _k72 6 x0 m6 x1 x9 u0 m1 high.eq q3 y5 y y2 q2 j1 t6 q0
    ·exact FQ.g15 _k72 7 m6 x1 m1 high.eq high.w2 q3 y5 y y2 q2 j1 t6 q0 j9
    ·exact FQ.g15 _k72 8 x0 m6 x1 m1 high.eq high.w2 q3 y5 y y2 q2 j1 t6 q0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g15 _k72 9 x0 m6 x1 x9 u0 ut av lm la high.eq high.w2 q3 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

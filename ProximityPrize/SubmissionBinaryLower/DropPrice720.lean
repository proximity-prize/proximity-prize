import ProximityPrize.SubmissionBinaryLower.TMoveShape69
import ProximityPrize.SubmissionBinaryLower.TLongNarrow68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
-- certificate form after dadon's public ticket f742c3a6
set_option Elab.async false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
noncomputable section
namespace _FC_DropPrice720
open ProximityPrize.SubmissionBinaryLower.FQ.S hiding a s m u n v k L T G H E p
private noncomputable def a:=FQ.E.add
private noncomputable def s:=FQ.E.sub
private noncomputable def m:=FQ.E.mul
private noncomputable def u:=FQ.E.mulr
private noncomputable def n:=FQ.E.neg
private noncomputable def v:=FQ.E.v
private noncomputable def k:=FQ.E.k
private noncomputable def L:=FQ.R.le
private noncomputable def T:=FQ.R.lt
private noncomputable def G:=FQ.R.ge
private noncomputable def H:=FQ.R.gt
private noncomputable def E:=FQ.R.eq
private noncomputable def p:=FQ.C.mk
private noncomputable def I(x:Int):Int:=x
private noncomputable def N(x:Int):Int:=-x
private noncomputable def W(l:List Int):List Int:=l
def gX:=a (s v3 v4) v7
def aL:=m 4 gX
def gY:=a (a (a (a (a (a (a (m 0x5e71923a5958 (s v0 v1)) (m 0x5e71923a5958 v1)) (m (-400429363393032) v2)) (m 94641501663204 v3)) (m 0x6004abe4c920 (s v4 v5))) (m (-0xb6181cfb3904) v6)) (m (-9200375949684) (s v7 v5))) (m 38643844461618 v8)
def dt:=m 4 v10
def d2:=s dt (m 2 (a v4 v0))
def bo:=m 2 (k 32)
def bp:=m 2 v10
def d3:=m (-2) (k 32)
def bO:=m 3 (k 32)
def bE:=s v4 v6
def fz:=m 4 (s (s (a v15 bp) v7) v4)
def du:=m (-3) (k 32)
def dV:=m 4 (k 32)
def fA:=m (-12) (k 32)
def gZ:=m 4 (s (s (a v13 bp) v7) v4)
def fB:=s (m 2 v3) v7
def fC:=m (-6) (k 32)
def fD:=m (-4) (k 32)
def h0:=m 410039668114464768 v9
def fE:=s dt (k 32)
def fF:=m 6 (k 32)
def dW:=m 4 v2
def dX:=m 2 v2
def fG:=n (k 32)
def b:=L z0 v9
def d:=L v6 z1
def f:=L z0 v1
def g:=L (a (s dW (m 3 v0)) v1) fB
def h:=L (a v0 v2) z1
def i:=E v3 (s v4 v7)
def j:=T (a (a (a (a (a (a (a (a (a (a (a (a (a (a (m 0x4b2640ce942c0 (s v0 v1)) (m 0x4b2640ce942c0 v1)) (m (-0xc8b66752946c0) v2)) (m 862501468938392 v3)) (m 902984475607752 (s v4 v5))) (m (-0x645b33a94a360) v6)) (m (-459541220991528) (s v7 v5))) (m 33260487484900 v8)) (m 0x53ef6ea5eca60 v6)) (m 0x322d99d4a51b0000 v9)) (m (-547689866076844) v10)) (m 55171435767067 v11)) (m 0xf71e07333e0 v12)) (m 27213778234695 v13)) (m 5442755646939 v14)) z0
def l:=L z0 v8
def o:=L (k 32) v10
def q:=L bo v14
def r:=L (m 2 v5) v9
def t:=L z0 v0
def x:=L z0 v5
def y:=L (a v2 (m 3 v5)) v15
def B:=L dV v11
def F:=L fz v16
def K:=T (a (a (a (a (a gY (m 0x91aaa320edb8 v6)) h0) (m (-0x63b40d70081d) v10)) (m 0xdad19052d1d v11)) (m 2155818785719 v12)) z0
def M:=L d2 v15
def O:=L (m 9 (k 32)) v12
def V:=L (m 0 (k 32)) v13
def a1:=L (s v10 (k 32)) v8
def a4:=L (m (-5) (k 32)) v12
def a7:=L bo v11
def aa:=L fG v11
def ad:=L bo v12
def au:=L fD v13
def av:=L fF v13
def ay:=E v10 (k 32)
def aD:=L d3 v14
def aE:=L (a v2 (m 3 v5)) v13
def aF:=L v16 (k 32)
def aG:=L v15 (k 32)
def aM:=L dX v4
def aO:=L (a v0 v2) v6
def aP:=L v15 bo
def aQ:=L v16 bo
def aR:=L d2 v13
def aS:=L fC v13
def aT:=L v16 bO
def aU:=L fA v12
def b0:=E aL (k 32)
def b1:=L v2 z0
def b2:=E v10 bO
def b3:=L z0 v11
def b6:=L bo v10
def b7:=L gZ v14
def b8:=L (s v14 (k 32)) v11
def b9:=L (s v16 (k 32)) v11
def ba:=L bp (m 3 v8)
def bc:=L du v12
def bd:=L (a du (m 3 v13)) v12
def bj:=L (s v15 (k 32)) v11
def bk:=L d2 v14
def bq:=L v15 bO
def bs:=L (a bp v15) (a v7 v4)
def bt:=E v8 v10
def bu:=L (s (m 3 aL) (m 15 (k 32))) v12
def bv:=L v7 (s (a (m 2 v4) v0) dW)
def bF:=L d3 v13
def bG:=E v7 (s (a bp v13) v4)
def bK:=L (a fA (m 3 aL)) v12
def bL:=E v10 bo
def bM:=E v7 (s (a bp v15) v4)
def bP:=L dV v8
def bQ:=L v10 v4
def bR:=L (a d3 (m 2 v17)) v13
def bS:=L (a du (m 3 v16)) v12
def bT:=L (a d3 (m 0 v18)) v14
def bU:=L dt v11
def d4:=L (s bp v0) v4
def d5:=L v7 v4
def d6:=T (a (a (a gY h0) (m 0xdad19052d1d v10)) (m 2155818785719 v11)) z0
def d7:=L (a du (m 3 v14)) v12
def dv:=L (n v0) v3
def dw:=L aL z0
def dx:=L dV v10
def dy:=L bo aL
def dz:=L v6 (s (a (s (s (a fB (m 4 v0)) dW) v1) v4) v7)
def dA:=L (a (k 32) v6) v4
def dB:=E aL bo
def dC:=L (s v18 (k 32)) v11
def dD:=L d2 v16
def dE:=L fG v10
def dF:=L (a bp v13) (a v7 v4)
def dG:=L gZ v15
def dH:=L v13 fE
def dI:=L fC v12
def dJ:=E aL bO
def dY:=L (a z0 z1) v0
def dZ:=L (a (k 36) z1) v4
def f0:=L v6 v4
def f1:=L (m 2 (a z0 z1)) bE
def f2:=L fz v18
def f3:=L fz v17
def f4:=L d2 v17
def f5:=L (m 5 v7) (a (a (s (a dt (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def f6:=L (a v6 dX) (a (s v4 v7) v0)
def f7:=L (a (a v6 dX) (m 2 v5)) v4
def f8:=L v14 (k 32)
def f9:=L v13 (k 32)
def fa:=L v13 bo
def fb:=L dt v13
def fH:=L z0 v15
def fI:=L bO aL
def fJ:=L fD v12
def fK:=L (m 7 (k 32)) aL
def fL:=L v15 fE
def fM:=L (s v17 (k 32)) v11
def fN:=L z0 v6
def fO:=E v2 z1
def fP:=L v14 bo
def fQ:=L v14 fE
def fR:=L (m 2 (a (k 13) z1)) bE
def fS:=L (m 0 (k 32)) v12
def fT:=E aL (m 5 (k 32))
def h1:=L (a fC (m 1 aL)) v13
def h2:=L z0 aL
def h3:=L (a (k 14) z1) v3
def h4:=L (a (k 13) z1) v3
def h5:=L (a (k 34) z1) v4
def h6:=L (a (k 16) z1) v3
def h7:=L (m 5 (k 32)) aL
def h8:=L (m 11 (k 32)) aL
def h9:=G (m 2 (s (m 3 v4) bp)) (a (m 3 (s v15 v0)) v6)
def ha:=E v15 z1
def hb:=E aL (m 16 (k 32))
def hc:=L (a (a v6 v0) v2) z1
def hd:=L (m 3 aL) v11
def he:=L aL fG
def hf:=L v13 bO
def hg:=L fF v11
def hh:=L (a v6 v1) (a (a (s (s (a fB (m 3 v0)) dW) v1) v13) v0)
def hi:=L (a (k 28) z1) v4
def hj:=L (m 2 (a (k 14) z1)) bE
def hk:=L (m 2 (a (k 10) z1)) bE
def hP:=L (a (k 33) z1) v4
def hQ:=L (m 2 (a (k 16) z1)) bE
def hR:=L d2 v18
def hS:=L (a d3 (m 2 v16)) v13
def hT:=L (a du (m 3 v15)) v12
def hU:=L (a d3 (m 0 v17)) v14
def hV:=L aL (m 9 (k 32))
def hW:=E aL (m 10 (k 32))
def hX:=L aL (m 15 (k 32))
def hY:=L (m 17 (k 32)) aL
def hZ:=E gX z0
def i0:=L z0 v10
def i1:=L fD v11
def i2:=L (m (-8) (k 32)) v11
def i3:=L fA v11
def i4:=L z0 v7
def i5:=L dX (a v3 v0)
def i6:=L (m 2 (a (k 3) z1)) bE
def i7:=L v2 (a v3 v7)
def i8:=L v7 (n z1)
def i9:=L (a v13 bp) (a v3 (m 2 v7))
def ia:=L (s (a bp v4) v0) (a (m 2 v3) (m 2 v7))
def ib:=L z0 v13
def ic:=L (s v13 (k 32)) v11
def ie:=L v14 bO
def ig:=L bE (m 2 (k 7))
def ih:=L (m 2 (a (k 7) z1)) bE
def ii:=L (m (-9) (k 32)) v12
def ij:=L (k 2) v9
def ik:=L v13 z1
def il:=L (a (k 17) z1) v3
def im:=E v13 z1
def io:=E aL dV
def ip:=L z0 v2
def iq:=L v3 (k 20)
def ir:=L (a (k 22) z1) v4
def it:=L (m 2 (a (k 11) z1)) bE
def iu:=E aL fF
def iv:=L (m (-8) (k 32)) v12
def iw:=L (m 8 (k 32)) aL
def w:=I 0x96c5195eb64a0
def C:=I 0x4b2640ce942c0
def D:=I 0xaf817477de620
def S:=I 0xdad19052d1d
def U:=I 0x4b628caf5b250
def a0:=I 34613959204296
def a2:=I 27213778234695
def a3:=I 663093113444648
def a5:=I 2155818785719
def a6:=I 50945314102176
def a8:=I 81641334704085
def a9:=I 665164881924336
def ab:=I 48186402041814
def ac:=I 0x5b095149467b02a
def ae:=I 0x9688cd7def51
def af:=I 0xed9b88d0191
def ag:=I 99781462454700
def ah:=I 0x968670872acfef10
def ai:=I 84908856836960
def aj:=I 0x7bc101ec6263
def ak:=I 866642538105600
def al:=I 0x521ad910d3d00
def am:=I 5304744907557184
def an:=I 5739901088254656
def ao:=I 0xfae4012739870000
def ap:=I 38643844461618
def aq:=I 0x97404db53d74
def ar:=I 0xfae401273987
def aw:=I 0x91e0840441be4
def ax:=I 56580973044664
def az:=I 0x69dfab29ca948
def aA:=I 0xd02463818613c
def aB:=I 40052614384460
def aC:=I 0xee4376fdfae8
def aH:=I 0x7721bb7efd74
def aI:=I 392960289863772
def aJ:=I 304056559309404
def aK:=I 55171435767067
def aN:=N 25413583254612
def aV:=I 5442755646939
def aW:=I 0xf71e07333e0
def aX:=I 33260487484900
def aY:=I 0x5e71923a5958
def aZ:=I 6467456357157
def b4:=I 65493381643962
def b5:=I 70981126247403
def bb:=I 288880846035200
def be:=I 0x9cdb4108a93
def bf:=I 45111300818775
def bg:=I 75185501364625
def bh:=I 0xb6236143787c
def bi:=I 0x1c73c48740e8a000
def bl:=I 96372804083628
def bm:=I 0x9525f64f0dcc
def bn:=I 697016849173176
def br:=I 0xafbb5b1c04fa
def bw:=I 0xbb728351166
def bx:=I 0x8a8f698df2cb
def bz:=I 0xa41d2c3e1d5c
def bA:=I 0xc9a796d5b050
def bB:=I 0xd84621c9c827
def bC:=I 514242810999396
def bD:=I 0x322d99d4a51b0000
def bH:=N 2155818785719
def bI:=I 0xc8b66752946c
def bJ:=I 0x322cd02d0e454fb0
def bN:=I 7957117361335776
def bV:=I 70986123975720
def bW:=I 98240072465943
def bX:=I 0x697069dd9c96
def bY:=I 514429378591944
def bZ:=I 9262585903428192
def d0:=I 0x5b0c0e7d9c82000
def d1:=I 0x111242b78d586000
def d8:=I 9958764705680
def d9:=I 18565421368934
def da:=I 44056052419564
def db:=I 47320750831602
def dc:=I 59025925286805
def dd:=I 60604643265716
def de:=I 0x6d486d8ee1e4
def df:=I 0x7ab228faf544
def dg:=I 0x88c2fa33c322
def dh:=I 0x89ab4e2ef4d7
def di:=I 0x9b8f355948c0
def dj:=I 0xe563e477b910
def dk:=I 387235934609313
def dl:=I 400429363393032
def dm:=I 418253014485592
def dn:=I 547964717527108
def dp:=I 878599435313696
def dq:=I 0x57b9cc51e7658
def dK:=N 23660375415801
def dL:=N 6353395813653
def dM:=I 23660375415801
def dN:=I 33726402575697
def dO:=I 50456281371037
def dP:=I 0x96f6327b4430
def dQ:=I 0xc6d4084c5ca4
def dR:=I 504271241005920
def dS:=I 642177225354532
def dT:=I 0xbb9c6839a3a98
def fc:=N 0x9b5488df95958
def fd:=N 0x97404db53d74
def fe:=I 32015494423137
def ff:=I 43009113260164
def fg:=I 54427556469390
def fh:=I 56320189699168
def fi:=I 73057892455408
def fj:=I 86018226520328
def fk:=I 86694280541541
def fl:=I 87977650027760
def fm:=I 90934148903464
def fo:=I 92218284405272
def fp:=I 0xe7ac26c00a20
def fq:=I 465637481065042
def fr:=I 516314579479084
def fs:=I 582169896468964
def ft:=I 586812886291916
def fU:=N 8031491606367892
def fV:=N 60604643265716
def fW:=N 38643844461618
def fX:=I 1244845588210
def fY:=I 2300093987421
def fZ:=I 9200375949684
def g0:=I 0xadfee9c5720
def g1:=I 0xdb995b0c201
def g2:=I 21558187857190
def g3:=I 22484268383798
def g4:=I 23054571101318
def g5:=I 25391677836225
def g6:=I 37130842737868
def g7:=I 37562923208040
def g8:=I 75960508600243
def g9:=I 85441125713520
def ga:=I 97617649671838
def gb:=I 0x7e2371d9a9f2
def gc:=I 0x87fb89cc81a0
def gd:=I 0x9e4425188574
def gf:=I 0xbfd285e72032
def gg:=I 0xe9ef762fbe64
def gh:=I 0xf6064c5a6d5e
def gi:=I 0xfefe54f80f14
def gj:=I 287788983994696
def gk:=I 300742005458500
def gl:=I 386438444616180
def gm:=I 400526143844600
def gn:=I 408206673520425
def go:=I 415090299941267
def gp:=I 527865900166560
def gq:=I 602127585642296
def gr:=I 605475376452444
def gs:=I 633125602077035
def gu:=I 646876101703794
def gv:=I 716185056731678
def gw:=I 827571536506005
def gx:=I 852698088521052
def gy:=I 908988071914284
def gz:=I 0x3b0251218d220
def gA:=I 0x449b9218adfe4
def gB:=I 0x57c0ba3bef310
def gC:=I 0xb89277a58d620
def gD:=I 0xc4f540bda92f8
def gE:=I 0xf394c8c71a840
def gF:=I 0xf6508b327b700
def gG:=I 0x3d2d3a983be040
def gH:=I 0x27d54656f478e000
def gI:=I 0x38e7890e81d14000
def gJ:=I 0x2f0ac0375ac950000
def hl:=N 0x96c5195eb64a0
def hm:=N 0x63e29be7bc440
def hn:=N 646876101703794
def ho:=N 392960289863772
def hp:=N 99781462454700
def hq:=I 0x41f9ffd77c2ff
def hr:=I 0x498a92882f0e4
def hs:=I 0x4f67c05f57ef6
def ht:=I 0xc8086868cefa0
def hu:=I 0xc8b66752946c0
def hv:=I 0xe172c26bbc840
def hw:=I 0xef5bbf8ac1c5c
def hx:=I 0x9688cd7def510000
def dr:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,af,ae,a8,aA,U,a6]
def ds:=W [5,az,w,D,a3,aq,D,al,w,ao,an,a2,ar,aj,aw,a3,ai]
def dU:=W [3,C,ax,am,w,ag,C,ak,ah,a9,a6,af,a8,U,aA,U,ae]
def fu:=W [5,az,w,D,aq,D,al,w,ao,an,a2,a3,ar,aj,aw,a3,ai]
def fv:=W [3,C,ax,am,w,ag,C,ak,ah,a9,af,U,ae,a8,aA,U,a6]
def fw:=W [3,C,ax,am,w,ag,C,ak,ah,a9,af,ae,a8,U,aA,U,a6]
def fx:=W [5,D,az,w,a3,aq,D,w,al,ao,an,a2,ai,aj,a3,aw,ar]
def fy:=W [3,C,ax,am,w,ag,C,ak,ah,a9,af,a6,a8,U,aA,U,ae]
def gK:=W [1,a0,aN,aC,aH,ap,a0,aB,ac,ab,bx,S,b4,b4,a5]
def gL:=W [5,D,az,w,a3,aq,D,w,al,ao,an,ai,a2,aj,a3,aw,ar]
def gM:=W [5,az,w,D,aq,D,al,w,ao,an,ai,a2,aj,a3,aw,a3,ar]
def gN:=W [5,az,w,D,a3,aq,D,al,w,ao,an,ai,a2,ar,aw,a3,aj]
def gO:=W [5,az,w,D,aq,D,al,w,ao,an,a2,ar,aj,a3,aw,a3,ai]
def gP:=W [5,D,az,w,a3,aq,D,w,al,ao,an,a2,ar,aj,a3,aw,ai]
def gQ:=W [5,az,w,D,a3,aq,D,al,w,ao,an,a2,aj,ar,aw,a3,ai]
def gR:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,a6,af,ae,aA,U,a8]
def gS:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,af,a8,ae,aA,U,a6]
def gT:=W [5,D,az,w,aq,D,w,al,ao,an,a2,a3,ai,aj,a3,aw,ar]
def gU:=W [5,az,w,D,aq,D,al,w,ao,an,a2,ai,aj,a3,aw,a3,ar]
def gV:=W [5,az,w,D,a3,aq,D,al,w,ao,an,a2,ai,ar,aw,a3,aj]
def gW:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,af,a6,ae,aA,U,a8]
def hy:=W [5,az,w,D,a3,aq,D,al,w,ao,an,ai,a2,aj,aw,a3,ar]
def hz:=W [5,az,w,D,a3,aq,D,al,w,ao,an,ai,a3,a2,aj,aw,ar]
def hA:=W [5,az,w,D,dk,aq,D,al,w,ao,an,ai,a3,a2,aj,aw,ar]
def hB:=W [5,D,az,w,aq,D,w,al,ao,an,ai,a3,a2,aj,a3,aw,ar]
def hC:=W [5,az,w,D,aq,D,al,w,ao,an,ai,a3,a2,aj,aw,a3,ar]
def hD:=W [5,az,w,D,dk,aq,D,al,w,ao,an,a2,a3,aj,aw,ar,ai]
def hE:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,a6,af,a8,aA,U,ae]
def hF:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,a6,U,af,a8,aA,ae]
def hG:=W [3,C,ax,am,U,ag,C,ak,ah,a9,a6,af,a8,w,aA,U,ae]
def hH:=W [3,C,ax,am,w,ag,C,ak,ah,a9,a6,U,af,a8,aA,U,ae]
def hI:=W [3,C,ax,am,U,ag,C,ak,ah,a9,af,ae,a8,w,aA,U,a6]
def hJ:=W [5,az,w,D,a3,aq,D,al,w,ao,an,a2,a3,ai,aj,aw,ar]
def hK:=W [5,az,w,D,dk,aq,D,al,w,ao,an,a2,a3,ai,aj,aw,ar]
def hL:=W [5,az,w,D,aq,D,al,w,ao,an,a2,a3,ai,aj,aw,a3,ar]
def hM:=W [3,C,ax,am,w,U,ag,C,ak,ah,a9,af,U,a6,a8,aA,ae]
def hN:=W [3,C,ax,am,w,ag,C,ak,ah,a9,af,U,a6,a8,aA,U,ae]
def hO:=W [3,C,ax,am,w,ag,C,ak,ah,a9,af,a6,a8,U,U,aA,ae]
@[reducible] def c0:List FQ.C:=[p [K,g,dw,d,h,l,f,aE,dF,b,x,aa,bK,o] [5,aJ,1389120789912,bh,aI,br,aJ,aI,aI,bi,bn,bg,be,bB],p [K,dw,i9,d,g,l,f,h,aE,b,x,aa,bK,o] [5,99629193255855,aI,bh,aJ,br,aJ,aI,aI,bi,bn,bg,be,bB],p [K,a1,b0,d,t,b1,l,aE,dF,b,ib,aa,aU,h3] [2,26504333250786,28693388995749,80105228768920,0xbce32474b2b0,736610190730312,50783355672450,64248536055752,bl,0xb6181cfb3904000,32124268027876,30074200545850,4311637571438,aJ],p [K,aE,b0,bt,dF,d,f,g,h,b,x,aa,aU,bL] [5,aI,dN,-0xafbb5b1c04fa,aI,bh,aJ,aJ,aI,bi,bn,bg,be,-431014948490529],p [K,ba,h,g,dF,b0,f,d,aE,b,x,aa,aU,b2] [5,64406407436030,aI,aJ,aI,dN,aJ,bh,aI,bi,bn,bg,be,-366608541054499],p [K,b0,h,g,bP,dF,f,d,aE,b,x,aa,aU,dx] [5,dN,aI,aJ,br,aI,aJ,bh,aI,bi,bn,bg,be,bB],p [K,g,i,h,aR,l,f,ic,d,b,r,f9,a4,t,o] [1,a0,aN,aC,b4,ap,a0,S,aB,ac,ab,dO,a5,aH,bx],p [K,g,i,h,aR,l,f,d,b,r,ad,fa,o,t,a7] [1,a0,aN,aC,b4,ap,a0,aB,ac,ab,a5,b4,bx,aH,S],p [K,g,i,h,l,f,d,b,r,ad,fa,o,t,aR,a7] [1,a0,aN,aC,ap,a0,aB,ac,ab,a5,b4,bx,aH,b4,S],p [K,g,i,h,t,l,f,d,b,r,ad,fa,o,aR,a7] [1,a0,aN,aC,aH,ap,a0,aB,ac,ab,a5,b4,bx,b4,S],p [K,g,i,h,t,l,f,d,b,r,o,B,f9,aR,O] gK,p [K,g,i,h,t,l,f,d,b,r,o,B,fa,aR,O] gK,p [K,g,i,h,t,l,f,d,b,r,o,B,hf,aR,O] gK,p [K,g,i,h,t,aR,ay,f,d,b,r,a1,B,dH,O] [1,a0,aN,aC,aH,b4,b5,a0,aB,ac,ab,ap,S,b4,a5],p [K,g,h,i,ay,f,t,d,b,r,a1,B,dH,aR,O] [1,a0,aC,aN,b5,a0,aH,aB,ac,ab,ap,S,b4,b4,a5],p [K,g,h,ay,f,t,d,b,r,a1,B,dH,aR,i,O] [1,a0,aC,b5,a0,aH,aB,ac,ab,ap,S,b4,b4,aN,a5],p [K,g,bU,h,t,f,d,b,r,i,dH,ba,bd,aR,b2] [1,a0,S,aC,aH,a0,aB,ac,ab,aN,dc,bw,a5,b4,bH],p [K,bU,f0,b1,dv,aM,b,r,ba,bd,i,fb,b2] [1,S,aB,gj,aY,fh,ac,ab,bw,a5,fZ,aZ,bH],p [K,bU,f1,aO,t,f,g,b,r,i,ba,bd,d,fb,b2] [1,S,aH,aC,aC,a0,a0,ac,ab,aN,bw,a5,di,aZ,bH],p [K,bG,g,aE,h,x,l,f,b,o,hh,b3,ii,dB] [5,ho,0x5e664df219e0,0xaf41d1397fe0,593223361786072,96227633406276,br,504319631231704,bi,bB,bh,bg,be,dN],p [K,h,g,dY,aE,fR,ay,ij,a1,aO,f,aa,dI,bG,dJ] [3,448869596961400,0x7ba915cff93c,464677899448784,bl,0xd34fa090d8e8,20197770574953,d1,bX,0x66073301f704,0x7ba915cff93c,bf,aZ,-96372804083628,-2998053427021],p [K,h,dY,b,a1,hi,ay,fR,bG,r,aa,dI,ik,dJ] [1,dl,dR,ac,ap,0xf01c355b4710,0xfd71b945869b,aB,aY,ab,S,a5,aY,dK],p [K,a1,fR,b,hh,ay,f,b1,il,dJ,bG,r,aa,dI,hi] [1,ap,0xcd1154bb4f6,ac,25960469403222,19060187440959,51920938806444,296587485780144,51920938806444,fY,-25960469403222,ab,S,a5,fh],p [K,fO,aO,bG,t,hj,ay,dJ,b,r,aa,dI,im,a1] [1,0x7c14049b2af8,0xf01c355b4710,aY,367845822537832,aJ,0xfd71b945869b,dK,ac,ab,S,a5,aY,ap],p [K,aE,bG,f,g,h,l,d,o,b,x,b3,bc,io] [5,aI,ho,aJ,aJ,aI,br,bh,bB,bi,bn,bg,be,dN],p [K,aE,bG,h,bt,bv,f,d,g,b,x,aa,bc,bL] [1,dd,fV,dd,fW,g3,db,aB,db,d0,g9,S,a5,-50228160284029],p [K,aE,ba,h,bv,bG,f,d,g,b,x,aa,bc,b2] [1,dd,bw,dd,g3,fV,db,aB,db,d0,g9,S,a5,-37346878796823],p [K,aE,bG,h,bv,bP,f,d,g,b,x,aa,bc,dx] [1,dd,fV,dd,g3,ap,db,aB,db,d0,g9,S,a5,0xa892f07914b],p [K,g,bU,h,t,ba,f,d,b,r,i,dH,bd,aR,b2] [1,a0,S,aC,aH,bw,a0,aB,ac,ab,aN,dc,a5,b4,bH],p [K,bU,f0,b1,fb,dv,aM,b,r,ba,bd,i,b2] [1,S,aB,gj,aZ,aY,fh,ac,ab,bw,a5,fZ,bH],p [K,bU,f1,aO,t,fb,f,g,b,r,i,ba,bd,d,b2] [1,S,aH,aC,aC,aZ,a0,a0,ac,ab,aN,bw,a5,di,bH]]
@[reducible] def c1:List FQ.C:=[p [j,g,i,h,F,l,f,y,d,b,x,ad,q,au,aF,o,B] gL,p [j,i,h,g,F,l,f,d,y,b,x,ad,q,V,o,aF,a7] hy,p [j,i,h,g,F,l,f,d,y,b,x,ad,aQ,q,V,o,a7] hz,p [j,i,h,g,aT,l,f,d,y,b,x,ad,F,q,V,o,b9] hA,p [j,g,i,h,l,f,y,d,b,x,ad,F,q,V,aQ,o,a7] hB,p [j,i,h,g,l,f,d,y,b,x,ad,q,V,aQ,o,F,B] gM,p [j,g,i,h,F,l,f,y,d,b,x,ad,q,V,aQ,o,B] gL,p [j,i,h,g,l,f,d,y,b,x,ad,F,q,V,o,aF,a7] hC,p [j,i,h,g,l,f,d,y,b,x,ad,F,q,V,o,aQ,a7] hC,p [j,g,i,h,aT,l,f,y,d,b,x,ad,F,q,V,b9,o] [5,D,az,w,dk,aq,D,w,al,ao,an,ai,a3,a2,aj,ar,aw],p [j,i,h,g,l,f,d,y,b,x,ad,q,V,aT,o,F,B] gM,p [j,g,i,h,F,l,f,y,d,b,x,ad,q,V,aT,o,B] gL,p [j,i,h,g,F,l,f,d,y,b,x,ad,q,B,o,aF,av] gN,p [j,i,h,g,F,l,f,d,y,b,x,ad,q,B,o,aQ,av] gN,p [j,i,h,g,F,l,f,d,y,b,x,ad,q,B,o,aT,av] gN,p [j,i,h,g,aM,F,ay,f,d,y,b,x,ad,q,a1,b9,av] [1,dP,bI,bC,fr,aK,fi,bC,bb,bI,bD,dQ,aW,aV,aX,aK,a2],p [j,g,i,h,F,ay,f,y,d,b,x,aM,ad,q,b9,a1,av] [1,bC,dP,bI,aK,fi,bC,bI,bb,bD,dQ,fr,aW,aV,aK,aX,a2],p [j,g,i,h,F,l,f,y,d,b,x,ad,q,B,aQ,o,av] [5,D,az,w,a3,aq,D,w,al,ao,an,ai,a2,ar,a3,aw,aj],p [j,i,h,g,l,f,d,y,b,x,q,F,a7,au,o,aF,O] fu,p [j,i,h,g,l,f,d,y,b,x,q,F,a7,au,o,aQ,O] fu,p [j,i,h,g,aT,l,f,d,y,b,x,q,F,au,o,b9,O] hD,p [j,g,i,h,l,f,y,d,b,x,q,F,a7,au,aF,o,O] [5,D,az,w,aq,D,w,al,ao,an,a2,a3,ar,aj,a3,aw,ai],p [j,i,h,g,l,f,d,y,b,x,q,B,au,aF,o,F,O] gO,p [j,g,i,h,F,l,f,y,d,b,x,q,B,au,aF,o,O] gP,p [j,i,h,g,l,f,d,y,b,x,q,F,a7,V,o,aF,O] fu,p [j,i,h,g,l,f,d,y,b,x,q,F,a7,V,o,aQ,O] fu,p [j,i,h,g,aT,l,f,d,y,b,x,q,F,V,o,b9,O] hD,p [j,i,h,g,l,f,d,y,b,x,q,B,V,aQ,o,F,O] gO,p [j,g,i,h,F,l,f,y,d,b,x,q,B,V,aQ,o,O] gP,p [j,i,h,g,l,f,d,y,b,x,q,B,V,aT,o,F,O] gO,p [j,g,i,h,F,l,f,y,d,b,x,q,B,V,aT,o,O] gP,p [j,i,h,g,F,l,f,d,y,b,x,q,av,B,o,aF,O] gQ]
@[reducible] def c2:List FQ.C:=[p [j,t,d4,d,dv,g,l,f,h,b,r,aa,bK,h1,aD,o] [1,0x85c0b86006d64,590348106260268,bb,881328134997788,0x859bf37f7e8c,aX,0x859bf37f7e8c,0xa74f6a72b4c90,bJ,bA,aK,aW,a2,aV,633006346443692],p [j,g,h2,d,t,h,l,f,d4,b,r,aa,bK,aS,aD,o] [3,C,gb,ak,w,am,ag,C,w,ah,a9,ae,a6,a8,af,aA],p [j,g,b0,h,t,l,f,d,d4,b,r,aa,aU,aS,aD,o] [3,C,0xcdd723328ee,am,w,ag,C,ak,w,ah,a9,ae,a6,a8,af,aA],p [j,a1,d,b0,dY,r,ay,h4,b,b1,aa,aU,aS,aD,h5] [1,aX,bb,0x687cd1cf288a,C,bA,bY,C,bJ,hu,aK,aW,a2,aV,443443254616224],p [j,a1,b0,b1,g,ay,f,d,b,r,aa,aU,aS,aD,dZ] [3,ag,0xcdd723328ee,am,C,dq,C,ak,ah,a9,ae,a6,a8,af,w],p [j,a1,b0,t,d,aO,dZ,ay,h6,b,r,aa,aU,aS,aD] [1,aX,0x687cd1cf288a,4853014579022208,0xd9222c55f1fc0,hu,443443254616224,bY,C,bJ,bA,aK,aW,a2,aV],p [j,g,d4,d,t,l,f,o,h,b,r,b3,bu,aS,aD,dy] [3,C,w,ak,w,ag,C,aA,am,ah,a9,ae,a6,a8,af,gb],p [j,a1,g,b1,ay,f,hP,b,r,b3,bu,aS,dz,aD,dy] [1,aX,55506435263040,0x7a686cee4b9c0,bY,344387281298240,787830535914464,bJ,bA,aK,aW,a2,bb,aV,94377040687654],p [j,d,a1,aO,t,g,ay,f,hQ,b,r,b3,bu,aS,aD,dy] [3,ht,ag,am,am,C,dq,C,w,ah,a9,ae,a6,a8,af,gb],p [j,d5,dz,aO,d,bQ,f,a1,t,b,r,aa,bu,aS,aD,fI] [1,gz,bV,gC,gD,bY,bV,aX,gE,bJ,bA,aK,aW,a2,aV,0xd229f36ab5b2],p [j,d5,dz,aO,d,bQ,f,r,a1,b,t,aa,fJ,aS,aD,h7] [1,gz,bV,gC,gD,bY,bV,bA,aX,bJ,gE,aK,aW,a2,aV,0xa3d452111a12],p [j,d5,dz,aO,d,bQ,f,b,a1,t,r,aa,aU,aS,aD,fK] [1,gz,bV,gC,gD,bY,bV,bJ,aX,gE,bA,aK,aW,a2,aV,0xa3d452111a12],p [j,f0,b1,i,ay,dv,aM,b,r,q,av,B,a1,O] [1,bb,0xb7240ba3e3780,459541220991528,bY,C,0x8c92dd7587a0,bJ,bA,aV,a2,aK,aX,aW],p [j,f1,aO,t,ay,f,g,b,r,q,av,B,i,d,a1,O] [3,w,am,am,dq,C,C,ah,a9,af,a8,ae,ax,ht,ag,a6],p [j,hY,b2,t,h,aO,a1,bv,b,r,aa,bc,bF,f5,aD] [3,gu,dT,0xc7c537cf78880,0xc71738e5b3160,g0,ag,0x64977f8a112f0,ah,a9,ae,a6,a8,439299717656848,af],p [K,g,i,h,bk,l,f,b8,d,b,r,f9,a4,t,aR,o] [1,a0,aN,aC,S,ap,a0,S,aB,ac,ab,dO,a5,aH,dO,bx],p [K,g,i,h,t,bk,l,f,d,b,r,f9,a4,b8,aR,o] [1,a0,aN,aC,aH,S,ap,a0,aB,ac,ab,dO,a5,S,dO,bx],p [K,i,h,g,l,f,d,aE,b,x,ad,fP,o,b7,a7] [5,df,aI,aJ,br,aJ,bh,aI,bi,bn,be,bW,bB,bW,bg],p [K,g,i,h,l,f,aE,d,b,x,ad,fP,o,b7,a7] [5,aJ,df,aI,br,aJ,aI,bh,bi,bn,be,bW,bB,bW,bg],p [K,g,i,h,b7,l,f,aE,d,b,x,ad,fP,o,a7] [5,aJ,df,aI,bW,br,aJ,aI,bh,bi,bn,be,bW,bB,bg],p [K,i,h,g,aM,l,f,d,aE,b,x,o,b7,b8,O] [3,da,bz,bm,fo,bX,bm,de,bz,d1,dj,fe,bf,bf,aZ],p [K,g,i,h,aM,l,f,aE,d,b,x,o,b7,b8,O] [3,bm,da,bz,fo,bX,bm,bz,de,d1,dj,fe,bf,bf,aZ],p [K,g,i,h,ie,l,f,aE,d,b,x,o,b7,b8,O] [5,aJ,df,aI,g4,br,aJ,aI,bh,bi,bn,bB,bW,bg,be],p [K,g,i,d,b8,hf,l,f,ig,b,r,o,bk,h,aR,O] [1,a0,aN,di,S,0x6974a279d057,ap,a0,aH,ac,ab,414322082442675,S,aC,0x6974a279d057,a5],p [K,i,h,g,aM,b7,l,f,d,aE,b,x,o,b8,O] [3,da,bz,bm,fo,bf,bX,bm,de,bz,d1,dj,fe,bf,aZ],p [K,g,i,h,b7,l,f,aE,d,b,x,aM,o,b8,O] [3,bm,da,bz,bf,bX,bm,bz,de,d1,dj,fo,fe,bf,aZ],p [K,g,i,h,t,bk,d,f,bt,b,r,aM,bd,b8,aR,b6] [1,a0,aN,fj,ff,S,aB,a0,fW,ac,ab,fl,a5,S,aZ,S],p [K,g,ba,h,t,bk,i,f,d,b,r,fQ,bd,b8,aR,b2] [1,a0,bw,aC,aH,dc,aN,a0,aB,ac,ab,43988825013880,a5,S,aZ,bH],p [K,g,bU,h,t,ba,f,d,b,r,i,fQ,bd,aR,bk,b2] [1,a0,S,aC,aH,bw,a0,aB,ac,ab,aN,dc,a5,aZ,dc,bH],p [K,g,i,h,t,bP,bk,f,d,b,r,aM,bd,b8,aR,a1] [1,a0,aN,fj,ff,S,S,a0,aB,ac,ab,fl,a5,S,aZ,23606744188693],p [K,g,i,h,t,bk,d,f,bt,b,r,bd,aM,b8,aR,b6] [1,a0,aN,fj,ff,S,aB,a0,fW,ac,ab,a5,fl,S,aZ,S],p [K,g,ba,h,t,bk,i,f,d,b,r,bd,fQ,b8,aR,b2] [1,a0,bw,aC,aH,dc,aN,a0,aB,ac,ab,a5,43988825013880,S,aZ,bH]]
@[reducible] def c3:List FQ.C:=[p [j,g,i,h,t,M,l,f,d,b,r,ad,q,au,o,aG,a7] hE,p [j,g,i,h,t,M,l,f,d,b,r,ad,aP,q,au,o,a7] hF,p [j,g,i,h,t,l,f,d,b,r,ad,q,au,aG,o,M,a7] dU,p [j,g,i,h,M,l,f,aG,d,b,r,ad,q,au,t,o,B] [3,C,ax,am,U,ag,C,U,ak,ah,a9,a6,af,a8,w,aA,ae],p [j,g,i,h,t,l,f,d,b,r,ad,q,au,aG,o,M,B] dU,p [j,g,i,h,t,M,l,f,d,b,r,ad,q,V,o,aG,a7] hE,p [j,g,i,h,t,M,l,f,d,b,r,ad,aP,q,V,o,a7] hF,p [j,g,i,h,t,l,f,d,b,r,ad,q,V,aP,o,M,a7] dU,p [j,g,i,h,M,l,f,d,b,r,ad,q,V,t,o,aP,B] hG,p [j,g,i,h,t,l,f,d,b,r,ad,q,V,aP,o,M,B] dU,p [j,g,i,h,t,l,f,d,b,r,ad,M,q,V,o,aG,a7] hH,p [j,g,i,h,t,l,f,d,b,r,ad,M,q,V,o,aP,a7] hH,p [j,g,i,h,t,l,f,d,b,r,ad,q,V,aP,M,o,a7] [3,C,ax,am,w,ag,C,ak,ah,a9,a6,af,a8,U,U,aA,ae],p [j,g,i,h,M,l,f,d,b,r,ad,q,V,t,o,bq,B] hG,p [j,g,i,h,t,l,f,d,b,r,ad,q,V,bq,o,M,B] dU,p [j,g,i,h,t,M,l,f,d,b,r,ad,q,B,o,aG,av] gR,p [j,g,i,h,t,M,l,f,d,b,r,ad,q,B,o,aP,av] gR,p [j,g,i,h,t,M,l,f,d,b,r,ad,q,B,o,bq,av] gR,p [j,g,i,h,t,l,f,d,b,r,ad,q,B,aP,M,o,av] [3,C,ax,am,w,ag,C,ak,ah,a9,a6,af,ae,U,U,aA,a8],p [j,g,i,h,t,l,f,d,b,r,q,M,a7,au,o,aG,O] fv,p [j,g,i,h,t,l,f,d,b,r,q,M,a7,au,o,aP,O] fv,p [j,g,i,h,t,l,f,d,b,r,q,a7,au,aG,o,M,O] fw,p [j,g,i,h,M,l,f,aG,d,b,r,q,B,au,t,o,O] [3,C,ax,am,U,ag,C,U,ak,ah,a9,af,ae,a8,w,aA,a6],p [j,g,i,h,t,l,f,d,b,r,q,B,au,aG,o,M,O] fw,p [j,g,i,h,t,l,f,d,b,r,q,M,a7,V,o,aG,O] fv,p [j,g,i,h,t,l,f,d,b,r,q,M,a7,V,o,aP,O] fv,p [j,g,i,h,t,bq,l,f,d,b,r,q,M,V,o,bj,O] [3,C,ax,am,w,hq,ag,C,ak,ah,a9,af,U,a8,aA,ae,a6],p [j,g,i,h,M,l,f,d,b,r,q,B,V,t,o,aP,O] hI,p [j,g,i,h,t,l,f,d,b,r,q,B,V,aP,o,M,O] fw,p [j,g,i,h,M,l,f,d,b,r,q,B,V,t,o,bq,O] hI,p [j,g,i,h,t,l,f,d,b,r,q,B,V,bq,o,M,O] fw,p [j,g,i,h,t,M,l,f,d,b,r,q,av,B,o,aG,O] gS]
@[reducible] def c4:List FQ.C:=[p [K,g,h2,d,t,h,l,f,d4,b,r,aa,bK,o] [1,a0,0xba91656e03a,aB,aH,aC,ap,a0,aH,ac,ab,S,a5,bx],p [K,g,ia,h,t,l,f,d,dw,b,r,aa,bK,o] [1,a0,aH,aC,aH,ap,a0,aB,52672529473152,ac,ab,S,a5,bx],p [K,g,b0,h,t,l,f,d,d4,b,r,aa,aU,o] [1,a0,dL,aC,aH,ap,a0,aB,aH,ac,ab,S,a5,bx],p [K,a1,d,b0,dY,r,ay,h4,b,b1,aa,aU,h5] [1,ap,aB,fY,aY,ab,b5,aY,ac,dl,S,a5,bl],p [K,a1,b0,b1,g,ay,f,d,b,r,aa,aU,dZ] [1,ap,dL,aC,a0,b5,a0,aB,ac,ab,S,a5,aH],p [K,a1,b0,t,d,aO,dZ,ay,h6,b,r,aa,aU] [1,ap,fY,dR,440481977777492,dl,bl,b5,aY,ac,ab,S,a5],p [K,g,aO,d,dA,bQ,f,a1,t,b,r,b3,bu,dy] [1,a0,aC,0xdc1dca2a1cab,60005637040521,b5,a0,ap,aC,ac,ab,S,a5,0xba91656e03a],p [K,d5,aO,d,dA,bQ,a1,t,b,r,aa,bu,fI] [1,aY,dl,go,g5,b5,ap,dR,ac,ab,S,a5,30127831772958],p [K,d5,aO,d,dA,bQ,r,a1,b,t,aa,fJ,h7] [1,aY,dl,go,g5,b5,ab,ap,ac,dR,S,a5,dM],p [K,d5,aO,d,dA,bQ,b,a1,t,r,aa,aU,fK] [1,aY,dl,go,g5,b5,ac,ap,dR,ab,S,a5,dM],p [K,g,i,h,t,ay,f,aO,b,r,a1,a7,ih,O] [1,a0,aN,di,aC,b5,a0,fm,ac,ab,ap,S,aH,a5],p [K,f0,b1,i,ay,dv,aM,b,r,a1,hg,O] [1,aB,gj,fZ,b5,aY,fh,ac,ab,ap,S,a5],p [K,f1,aO,t,ay,f,g,b,r,a1,hg,i,d,O] [1,aH,aC,aC,b5,a0,a0,ac,ab,ap,S,aN,di,a5],p [K,hj,fN,dJ,ay,f,b1,b,r,aa,dI,g,a1] [1,aH,fm,dL,b5,a0,aC,ac,ab,S,a5,a0,ap],p [K,aO,ip,iq,f,ay,g,a1,hk,b,r,aa,fS,fT] [1,0x7c0e62770b3c,56295994586276,0x7c0e62770b3c,80081033656028,b5,80081033656028,ap,0xa07bdc515688,ac,ab,S,a5,-17720164426586],p [K,fT,g,ir,ay,f,b1,a1,hk,b,r,aa,fS] [1,dL,a0,fm,b5,a0,aC,ap,aB,ac,ab,S,a5],p [K,it,g,t,h,ay,f,aO,a1,b,r,aa,fS,fT] [1,aH,a0,aC,di,b5,a0,fm,ap,ac,ab,S,a5,dL],p [K,t,h,d,ay,a1,bv,b,r,b3,fJ,f5,iu] [1,d8,d8,g7,g8,ap,ga,ac,ab,S,a5,fX,dK],p [K,t,h,d,ay,a1,bv,b,r,aa,iv,f5,fK] [1,d8,d8,g7,g8,ap,ga,ac,ab,S,a5,fX,dM],p [K,iw,d,h,t,ay,a1,bv,b,r,aa,aU,f5] [1,dM,g7,d8,d8,g8,ap,ga,ac,ab,S,a5,fX]]
@[reducible] def c5:List FQ.C:=[p [j,g,i,h,t,M,l,f,d,b,r,q,av,B,o,aP,O] gS,p [j,g,i,h,t,M,l,f,d,b,r,q,av,B,o,bq,O] gS,p [j,g,i,h,t,l,f,d,b,r,q,av,B,bq,M,o,O] [3,C,ax,am,w,ag,C,ak,ah,a9,af,a8,ae,U,U,aA,a6],p [j,g,i,h,t,M,l,f,d,b,r,q,B,au,o,aG,O] dr,p [j,g,i,h,t,M,l,f,d,b,r,q,B,au,o,aP,O] dr,p [j,g,i,h,t,M,l,f,d,b,r,q,B,au,o,bq,O] dr,p [j,g,i,h,t,M,l,f,d,b,r,q,B,V,o,aG,O] dr,p [j,g,i,h,t,M,l,f,d,b,r,q,B,V,o,aP,O] dr,p [j,g,i,h,t,M,l,f,d,b,r,q,B,V,o,bq,O] dr,p [j,g,i,h,t,M,ay,f,d,b,r,q,av,B,fL,a1,O] [3,C,ax,am,w,U,dq,C,ak,ah,a9,af,a8,ae,U,ag,a6],p [j,g,h,i,ay,f,t,d,b,r,q,av,B,fL,a1,M,O] [3,C,am,ax,dq,C,w,ak,ah,a9,af,a8,ae,U,ag,U,a6],p [j,g,h,ay,f,t,d,b,r,q,av,B,fL,M,a1,i,O] [3,C,am,dq,C,w,ak,ah,a9,af,a8,ae,U,U,ag,ax,a6],p [j,y,bM,h,bt,hV,f,d,g,b,x,aa,bc,bF,aD,bL] [5,w,hl,w,fd,fq,D,al,D,ao,an,ar,ai,aj,a2,fc],p [j,g,y,bt,bM,h,f,bL,d,b,x,b3,bc,bF,aD,hW] [5,D,w,fd,hl,w,D,fc,al,ao,an,ar,ai,aj,a2,fq],p [j,h8,aO,h9,bt,bM,b1,y,bL,fN,b,x,aa,bc,bF,aD] [3,gu,a9,gB,hp,hv,bZ,a9,dT,g0,hx,a9,ae,a6,a8,af],p [j,h8,t,bt,bM,d,bL,bv,b,r,aa,bc,bF,ha,aD,fO] [3,gu,dp,hp,dp,ak,dT,D,ah,a9,ae,a6,a8,dp,af,hm],p [j,y,ba,h,hX,bM,f,d,g,b,x,aa,bc,bF,aD,b2] [15,bN,aq,bN,hs,-7957117361335776,bZ,gF,bZ,gJ,gG,gw,fp,gn,a8,fU],p [j,b2,h9,b1,fH,bM,fN,aO,a1,b,r,b3,bc,bF,aD,hb] [3,dT,gB,9927750785352528,a9,hv,g0,a9,ag,ah,a9,ae,a6,a8,af,hn],p [j,fO,b2,t,bM,bv,d,a1,b,r,b3,bc,bF,ha,aD,hb] [3,hm,dT,dp,dp,D,ak,ag,ah,a9,ae,a6,a8,dp,af,hn],p [j,y,bM,h,bv,bP,f,d,g,b,x,aa,bc,bF,aD,dx] [3,846403502563088,-846403502563088,846403502563088,931274962130084,ag,hr,ak,hr,hx,0x44b787b4ffb50,ae,a6,a8,af,49737406895644],p [K,i,h,g,dG,l,f,d,aE,b,x,f8,a4,bj,b7,o] [5,df,aI,aJ,bg,br,aJ,bh,aI,bi,bn,g4,be,bg,g4,bB],p [K,g,i,h,M,l,f,bj,d,b,x,aE,a4,f8,t,b7,o] [10,dn,gc,gA,dg,gl,dn,dg,gm,gI,gx,gr,g2,dh,gk,dh,gv],p [K,g,i,h,M,l,f,bj,d,b,x,aE,a4,f8,b7,t,o] [10,dn,gc,gA,dg,gl,dn,dg,gm,gI,gx,gr,g2,dh,dh,gk,gv],p [K,g,i,h,M,b7,l,f,bj,d,b,x,aE,a4,f8,t,o] [10,dn,gc,gA,dg,dh,gl,dn,dg,gm,gI,gx,gr,g2,dh,gk,gv],p [K,i,h,g,dG,aE,f,d,a1,b,x,d7,b3,bj,b7,b6] [5,df,aI,aJ,65902790680158,aI,aJ,bh,br,bi,bn,be,9282710684467,65902790680158,32337281785785,431014948490529],p [K,a1,i,h,bk,dG,g,f,t,d,b,x,d7,aM,aE,bj,b6] [3,bX,da,0xeab309820318,19402369071471,bf,bm,bm,38804738142942,de,d1,dj,aZ,53413546262330,bz,bf,0xcd24774da4b3],p [K,a1,i,h,dG,g,f,t,d,b,x,d7,aM,bj,aE,bk,b6] [3,bX,da,0xeab309820318,bf,bm,bm,38804738142942,de,d1,dj,aZ,53413546262330,bf,bz,19402369071471,0xcd24774da4b3],p [K,a1,i,h,M,b7,g,f,t,d,b,x,b8,d7,bj,aE,b6] [7,gh,gd,gq,d9,0x7805d6ddfb68,dm,dm,g6,gi,gH,gy,fk,g1,d9,gp,gs],p [K,a1,i,h,M,b7,g,f,t,d,b,x,b8,d7,aE,bj,b6] [7,gh,gd,gq,d9,0x7805d6ddfb68,dm,dm,g6,gi,gH,gy,fk,g1,gp,d9,gs]]
@[reducible] def c6:List FQ.C:=[p [j,i,h,g,F,l,f,d,y,b,x,aF,a4,au,o,b9,q] [5,az,w,D,a3,aq,D,al,w,ao,an,dk,ai,aj,aw,ar,a2],p [j,i,h,g,F,l,f,d,y,b,x,q,aQ,a4,au,o,a7] hJ,p [j,i,h,g,aT,l,f,d,y,b,x,q,F,a4,au,o,b9] hK,p [j,g,i,h,l,f,y,d,b,x,q,F,a4,au,aF,o,a7] gT,p [j,i,h,g,l,f,d,y,b,x,q,a4,au,aF,o,F,B] gU,p [j,g,i,h,F,l,f,y,d,b,x,q,a4,au,aF,o,B] fx,p [j,i,h,g,F,l,f,d,y,b,x,q,a4,V,o,aF,a7] [5,az,w,D,a3,aq,D,al,w,ao,an,a2,ai,aj,aw,a3,ar],p [j,i,h,g,F,l,f,d,y,b,x,q,aQ,a4,V,o,a7] hJ,p [j,i,h,g,aT,l,f,d,y,b,x,q,F,a4,V,o,b9] hK,p [j,g,i,h,l,f,y,d,b,x,q,F,a4,V,aQ,o,a7] gT,p [j,i,h,g,l,f,d,y,b,x,q,a4,V,aQ,o,F,B] gU,p [j,g,i,h,F,l,f,y,d,b,x,q,a4,V,aQ,o,B] fx,p [j,i,h,g,l,f,d,y,b,x,q,F,a4,V,o,aF,a7] hL,p [j,i,h,g,l,f,d,y,b,x,q,F,a4,V,o,aQ,a7] hL,p [j,g,i,h,aT,l,f,y,d,b,x,q,F,a4,V,b9,o] [5,D,az,w,dk,aq,D,w,al,ao,an,a2,a3,ai,aj,ar,aw],p [j,g,i,h,l,f,y,d,b,x,q,F,a4,V,aF,o,a7] gT,p [j,i,h,g,l,f,d,y,b,x,q,a4,V,aT,o,F,B] gU,p [j,g,i,h,l,f,y,d,b,x,q,a4,V,aF,o,F,B] [5,D,az,w,aq,D,w,al,ao,an,a2,ai,aj,a3,aw,a3,ar],p [j,g,i,h,F,l,f,y,d,b,x,q,a4,V,aT,o,B] fx,p [j,g,i,h,F,l,f,y,d,b,x,q,a4,V,aF,o,B] fx,p [j,i,h,g,F,l,f,d,y,b,x,q,a4,B,o,aF,av] gV,p [j,i,h,g,F,l,f,d,y,b,x,q,a4,B,o,aQ,av] gV,p [j,i,h,g,F,l,f,d,y,b,x,q,a4,B,o,aT,av] gV,p [j,i,h,g,l,f,d,y,b,x,q,a4,B,aF,F,o,av] [5,az,w,D,aq,D,al,w,ao,an,a2,ai,ar,a3,a3,aw,aj],p [j,g,i,h,l,f,y,d,b,x,q,a4,B,aF,o,F,av] [5,D,az,w,aq,D,w,al,ao,an,a2,ai,ar,a3,aw,a3,aj],p [j,g,i,h,l,f,y,d,b,x,q,a4,B,aF,F,o,av] [5,D,az,w,aq,D,w,al,ao,an,a2,ai,ar,a3,a3,aw,aj],p [j,g,i,h,F,l,f,y,d,b,x,q,a4,B,aF,o,av] [5,D,az,w,a3,aq,D,w,al,ao,an,a2,ai,ar,a3,aw,aj],p [j,i,h,g,F,l,f,d,y,b,x,ad,q,au,o,aF,a7] hy,p [j,i,h,g,F,l,f,d,y,b,x,ad,aQ,q,au,o,a7] hz,p [j,i,h,g,aT,l,f,d,y,b,x,ad,F,q,au,o,b9] hA,p [j,g,i,h,l,f,y,d,b,x,ad,F,q,au,aF,o,a7] hB,p [j,i,h,g,l,f,d,y,b,x,ad,q,au,aF,o,F,B] gM]
@[reducible] def c7:List FQ.C:=[p [j,dw,bs,d,g,l,f,h,y,b,x,aa,bK,h1,aD,o] [5,74842019380687,w,al,D,aq,D,w,w,ao,an,ar,ai,aj,a2,aw],p [j,g,dw,d,h,l,f,y,bs,b,x,aa,bK,aS,aD,o] [5,D,gf,al,w,aq,D,w,w,ao,an,ar,ai,aj,a2,aw],p [j,a1,b0,d,t,b1,ay,y,bs,b,fH,aa,aU,aS,aD,h3] [1,aX,0x9ae6b784949e,bb,C,0xc04f6bb457be0,bV,0x866fb9e3cae0,bA,bD,73907209102704,aK,aW,a2,aV,gB],p [j,y,b0,bt,bs,d,f,g,h,b,x,aa,aU,aS,aD,bL] [5,w,fq,fd,w,al,D,D,w,ao,an,ar,ai,aj,a2,fc],p [j,ba,h,g,bs,b0,f,d,y,b,x,aa,aU,aS,aD,b2] [15,aq,bN,bZ,bN,hs,bZ,gF,bN,gJ,gG,gw,fp,gn,a8,fU],p [j,b0,h,g,bP,bs,f,d,y,b,x,aa,aU,aS,aD,dx] [5,fq,w,D,aq,w,D,al,w,ao,an,ar,ai,aj,a2,aw],p [j,bs,aO,a1,dz,g,f,b1,dA,dy,r,b,b3,bu,aS,aD,fH] [1,gg,gg,aX,0x7baf861a0cc0,345094060612108,481087859959500,0x4cb4702faed2c,410101735983780,26026751357024,bA,bJ,aK,aW,a2,aV,gg],p [j,bL,g,y,bt,h,f,d,bs,b,x,b3,bu,aS,aD,dB] [5,fc,D,w,fd,w,D,al,w,ao,an,ar,ai,aj,a2,gf],p [j,bs,ba,h,dB,g,f,y,d,b,x,b3,bu,aS,aD,b2] [15,bN,aq,bN,632732731662486,bZ,bZ,bN,gF,gJ,gG,gw,fp,gn,a8,fU],p [j,y,dB,d,bP,bs,f,g,h,b,x,b3,bu,aS,aD,dx] [5,w,gf,al,aq,w,D,D,w,ao,an,ar,ai,aj,a2,aw],p [j,g,i,h,t,M,l,f,d,b,r,aG,a4,au,o,bj,q] [3,C,ax,am,w,U,ag,C,ak,ah,a9,hq,a6,a8,aA,ae,af],p [j,g,i,h,t,M,l,f,d,b,r,q,aP,a4,au,o,a7] hM,p [j,g,i,h,t,l,f,d,b,r,q,a4,au,aG,o,M,a7] fy,p [j,g,i,h,M,l,f,aG,d,b,r,q,a4,au,t,o,B] [3,C,ax,am,U,ag,C,U,ak,ah,a9,af,a6,a8,w,aA,ae],p [j,g,i,h,t,l,f,d,b,r,q,a4,au,aG,o,M,B] fy,p [j,g,i,h,t,M,l,f,d,b,r,q,a4,V,o,aG,a7] [3,C,ax,am,w,U,ag,C,ak,ah,a9,af,a6,a8,aA,U,ae],p [j,g,i,h,t,M,l,f,d,b,r,q,aP,a4,V,o,a7] hM,p [j,g,i,h,t,l,f,d,b,r,q,a4,V,aP,o,M,a7] fy,p [j,g,i,h,M,l,f,d,b,r,q,a4,V,t,o,aP,B] [3,C,ax,am,U,ag,C,ak,ah,a9,af,a6,a8,w,aA,U,ae],p [j,g,i,h,t,l,f,d,b,r,q,a4,V,aP,o,M,B] fy,p [j,g,i,h,t,l,f,d,b,r,q,M,a4,V,o,aG,a7] hN,p [j,g,i,h,t,l,f,d,b,r,q,M,a4,V,o,aP,a7] hN,p [j,g,i,h,t,l,f,d,b,r,q,a4,V,aG,M,o,a7] hO,p [j,g,i,h,l,f,aG,d,b,r,q,a4,V,t,M,o,B] [3,C,ax,am,ag,C,U,ak,ah,a9,af,a6,a8,w,U,aA,ae],p [j,g,i,h,t,l,f,d,b,r,q,a4,V,aG,M,o,B] hO,p [j,g,i,h,t,M,l,f,d,b,r,q,a4,B,o,aG,av] gW,p [j,g,i,h,t,M,l,f,d,b,r,q,a4,B,o,aP,av] gW,p [j,g,i,h,t,M,l,f,d,b,r,q,a4,B,o,bq,av] gW,p [j,g,i,h,M,l,f,aG,d,b,r,q,a4,B,t,o,av] [3,C,ax,am,U,ag,C,U,ak,ah,a9,af,a6,ae,w,aA,a8],p [j,g,i,h,l,f,aG,d,b,r,q,a4,B,t,M,o,av] [3,C,ax,am,ag,C,U,ak,ah,a9,af,a6,ae,w,U,aA,a8],p [j,g,i,h,l,f,aG,d,b,r,q,a4,B,t,o,M,av] [3,C,ax,am,ag,C,U,ak,ah,a9,af,a6,ae,w,aA,U,a8],p [j,g,i,h,t,l,f,d,b,r,q,a4,B,aG,M,o,av] [3,C,ax,am,w,ag,C,ak,ah,a9,af,a6,ae,U,U,aA,a8]]
@[reducible] def c8:List FQ.C:=[p [j,i,h,g,F,l,f,d,y,b,x,q,av,B,o,aQ,O] gQ,p [j,i,h,g,F,l,f,d,y,b,x,q,av,B,o,aT,O] gQ,p [j,i,h,g,aM,F,ay,f,d,y,b,x,q,av,a1,b9,O] [1,dP,bI,bC,fr,aK,fi,bC,bb,bI,bD,dQ,aV,a2,aX,aK,aW],p [j,g,i,h,F,ay,f,y,d,b,x,aM,q,av,b9,a1,O] [1,bC,dP,bI,aK,fi,bC,bI,bb,bD,dQ,fr,aV,a2,aK,aX,aW],p [j,g,i,h,F,l,f,y,d,b,x,q,av,B,aT,o,O] [5,D,az,w,a3,aq,D,w,al,ao,an,a2,aj,ar,a3,aw,ai],p [j,i,h,g,F,l,f,d,y,b,x,q,B,au,o,aF,O] ds,p [j,i,h,g,F,l,f,d,y,b,x,q,B,au,o,aQ,O] ds,p [j,i,h,g,F,l,f,d,y,b,x,q,B,au,o,aT,O] ds,p [j,i,h,g,F,l,f,d,y,b,x,q,B,V,o,aF,O] ds,p [j,i,h,g,F,l,f,d,y,b,x,q,B,V,o,aQ,O] ds,p [j,i,h,g,F,l,f,d,y,b,x,q,B,V,o,aT,O] ds,p [K,a1,i,h,dD,dG,g,f,t,d,b,x,bj,d7,b7,aE,b9,b6] [7,gh,gd,gq,d9,fk,dm,dm,g6,gi,gH,gy,fk,g1,45272194500099,gp,d9,gs]]
@[reducible] def c9:List FQ.C:=[p [d6,hZ,f6,f7,l,b,x,i0,b3] [1,-94641501663204,aY,bl,ap,d0,bl,S,a5],p [d6,f6,l,f7,b,x,dE,i1,b0] [1,aY,ap,bl,d0,bl,S,a5,dK],p [d6,f7,l,f6,b,x,dE,i2,dB] [1,bl,ap,aY,d0,bl,S,a5,dK],p [d6,f7,l,f6,b,x,dE,i3,fI] [1,bl,ap,aY,d0,bl,S,a5,dM],p [d6,i4,i5,i6,hc,l,t,b,r,dE,hd,he] [1,29634576851456,0x796568a77b58,66738227232172,0x796568a77b58,ap,aY,ac,ab,S,a5,3241281843128],p [d6,r,i7,i8,l,t,b,hc,dE,hd,he] [1,ab,0xb6181cfb3904,aY,ap,aJ,ac,0xb6181cfb3904,S,a5,19925838651171]]
@[reducible] def c10:List FQ.C:=[p [j,i,h,g,f2,y,f,d,a1,b,x,bR,bS,b3,dC,F,bT,f3,b6] [5,az,w,D,0x7be63ae20a42,w,D,al,aq,ao,an,aj,ai,0x7efdc6452f45,0x7be63ae20a42,fp,a2,0xf78203d8c4c6,0x9b5488df95958],p [j,a1,i,h,dD,f2,g,f,t,d,b,x,bS,aM,dC,bR,y,bT,f3,b6] [1,aX,311124303645440,dS,a6,aK,ft,ft,0x5cab42b33740,bb,bD,871744652221260,aW,51573574812132,aK,a2,438395968945828,aV,fg,566143815708416],p [j,a1,i,h,f4,f2,g,f,t,d,b,x,bR,dC,aM,bS,y,bT,F,b6] [1,aX,301838323999536,dS,fg,aK,fs,fs,0x6300ce56b51c,bb,bD,829957743814692,a2,aK,67824039192464,aW,424466999476972,aV,a6,552214846239560],p [j,a1,i,h,f4,f2,g,f,t,d,b,x,bR,aM,bS,dD,y,bT,dC,b6] [1,aX,dP,dS,fg,aK,bC,bC,0xbfac1109ec5c,bb,bD,dQ,a2,305568838335952,aW,a6,bI,aV,aK,348433589830856],p [j,a1,i,h,hR,f3,g,f,t,d,b,x,fM,bS,bR,F,y,bT,dC,b6] [7,0xd3c06cca893c,0x87862899fd490,0xff865c1ccfbfc,0xfdfb8c8a5e8a,487936109158165,hw,hw,558513672994068,0x72f263178ef00,0x15f3f34d083bd0000,7030536912167196,0x6143a8462533,0x6c1d23266b20,0xad416917bcf1,356617198715232,0xc00778fa381d4,38099289528573,0xfdfb8c8a5e8a,0xf2dc4dad41458],p [j,a1,i,h,f3,g,f,t,d,b,x,bS,aM,fM,bR,y,bT,dD,b6] [1,aX,311124303645440,dS,0x63ae00ffffa9,ft,ft,0x5cab42b33740,bb,bD,871744652221260,aW,51573574812132,aK,a2,438395968945828,aV,a6,566143815708416],p [j,a1,i,h,F,g,f,t,d,b,x,bR,b9,aM,bS,y,bT,f4,b6] [1,aX,301838323999536,dS,0x60833b2e40bb,fs,fs,0x6300ce56b51c,bb,bD,829957743814692,a2,aK,67824039192464,aW,424466999476972,aV,fg,552214846239560]]
@[reducible] def c11:List FQ.C:=[p [j,g,i,h,t,f4,d,f,a1,b,r,hS,aM,hT,fM,M,hU,dD,b6] [3,C,ax,0x6d82b9c33476c,963265838031798,ae,ak,C,ag,ah,a9,a8,0x6003bc7d1c0ea,a6,ae,0x8b00e40cd2e0,af,0x948135820faa,383243540287764]]
@[reducible] def c12:List FQ.C:=[p [K,g,i,h,t,bP,bk,f,d,b,r,bd,aM,b8,aR,a1] [1,a0,aN,fj,ff,S,S,a0,aB,ac,ab,a5,fl,S,aZ,23606744188693]]
end _FC_DropPrice720
end
open _FC_DropPrice720 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12)
private theorem _K0:FQ.allOkB 18446744073709551616 14 c0=true:=by decide +kernel
private theorem _K1:FQ.allOkB 147573952589676412928 17 c1=true:=by decide +kernel
private theorem _K2:FQ.allOkB 73786976294838206464 15 c2=true:=by decide +kernel
private theorem _K3:FQ.allOkB 73786976294838206464 16 c3=true:=by decide +kernel
private theorem _K4:FQ.allOkB 4611686018427387904 13 c4=true:=by decide +kernel
private theorem _K5:FQ.allOkB 590295810358705651712 16 c5=true:=by decide +kernel
private theorem _K6:FQ.allOkB 147573952589676412928 17 c6=true:=by decide +kernel
private theorem _K7:FQ.allOkB 590295810358705651712 16 c7=true:=by decide +kernel
private theorem _K8:FQ.allOkB 147573952589676412928 17 c8=true:=by decide +kernel
private theorem _K9:FQ.allOkB 4611686018427387904 12 c9=true:=by decide +kernel
private theorem _K10:FQ.allOkB 295147905179352825856 19 c10=true:=by decide +kernel
private theorem _K11:FQ.allOkB 73786976294838206464 18 c11=true:=by decide +kernel
private theorem _K12:FQ.allOkB 4611686018427387904 15 c12=true:=by decide +kernel
private abbrev _P:=@FQ.S.P
private theorem _0{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c0 i).rs:=FQ.fB14 _K0 i
private theorem _1{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c1 i).rs:=FQ.fB17 _K1 i
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c2 i).rs:=FQ.fB15 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c3 i).rs:=FQ.fB16 _K3 i
private theorem _4{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c4 i).rs:=FQ.fB13 _K4 i
private theorem _5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c5 i).rs:=FQ.fB16 _K5 i
private theorem _6{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c6 i).rs:=FQ.fB17 _K6 i
private theorem _7{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c7 i).rs:=FQ.fB16 _K7 i
private theorem _8{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c8 i).rs:=FQ.fB17 _K8 i
private theorem _9{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c9 i).rs:=FQ.fB12 _K9 i
private theorem _10{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] (FQ.getC c10 i).rs:=FQ.fB19 _K10 i
private theorem _11{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (FQ.getC c11 i).rs:=FQ.fB18 _K11 i
private theorem _12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c12 i).rs:=FQ.fB15 _K12 i
end _FQCerts
open ProximityPrize.SubmissionBinaryLower.JCells73
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private def YS:FQ.R:=.le Wf9 Q5
private def Jd:FQ.R:=.lt Q5 Wf9
private def Ua:FQ.R:=.le WN Qr1
private def Jh:FQ.R:=.le WQg Q5
private def YT:FQ.R:=.le QI (.k 36)
private def JL:FQ.R:=.eq Q5 Qkb
private def YY:FQ.R:=.eq Q5 Qrg
private def YC:FQ.R:=.le QiB QD1
private def YI:FQ.R:=.le QiB QUQ
private def Yx:FQ.R:=.eq QiB W2v
private def Yy:FQ.R:=.eq QiB (.mul 1 QbD)
private def Yp:FQ.R:=.eq QiB Qrg
private def Yr:FQ.R:=.eq QiB Wf9
private def Ys:FQ.R:=.eq QiB Wlr
private def Yt:FQ.R:=.eq QiB ZgA
private def BB:FQ.R:=.le QiB Q0a
private def BC:FQ.R:=.eq QiB QD1
private def BD:FQ.R:=.le Qn QiB
private def BE:FQ.R:=.le Q5 QaX
private def BJ:FQ.R:=.le (.add (.k 36) Q1) QI
private def BN:FQ.R:=.le XgM Xg4
private def Ja:FQ.R:=.eq XiS Qkb
private def BU:FQ.R:=.le QW QFd
private def BV:FQ.R:=.le Qn (.sub (.add (.sub XK Q5) QW) QJ)
private def BW:FQ.R:=.eq (.mul 4 (.add Xj9 QI)) QbD
private def BX:FQ.R:=.le QJ (.k 36)
private def BY:FQ.R:=.le ZTv WxZ
private def BZ:FQ.R:=.le QjD (.mul 2 Qbv)
private def B0:FQ.R:=.le (.mul 4 (.add WHk QJ)) QUQ
private def B1:FQ.R:=.eq QJ (.sub ZwL QH)
private def Je:FQ.R:=.le QH (.k 68)
private def B2:FQ.R:=.le (.mul 4 Zfs) WQU
private def B3:FQ.R:=.le Qn (.add Xhd Q3)
private def B4:FQ.R:=.le (.add QJP QJ) Q1
private def B5:FQ.R:=.le (.mul 4 (.add QNF QW)) QUQ
private def B6:FQ.R:=.le Qn (.add WxZ QH)
private def B7:FQ.R:=.le (.add WbD Q5) Q1
private def B8:FQ.R:=.le WrV WQ4
private def B9:FQ.R:=.le (.mul 4 (.add ZWc QJ)) QUQ
private def Ub:FQ.R:=.le W17 Q3
private def Uc:FQ.R:=.eq QD5 Qrg
private def Ud:FQ.R:=.le QJ QaX
private def Ue:FQ.R:=.le (.add WbW QH) XjJ
private def Uf:FQ.R:=.eq (.mul 4 (.add WyI Q3)) Qrg
private def Jf:FQ.R:=.le QL1 WQ2
private def Jg:FQ.R:=.eq XiT Qrg
private def YX:FQ.R:=.le QbD QH
private def Ji:FQ.R:=.le WQc Q3
private def Jj:FQ.R:=.eq (.mul 4 (.add WrU QJ)) Wlr
private def Jk:FQ.R:=.eq QH (.sub XgP Q5)
private def Jl:FQ.R:=.le Qbv (.sub XT QH)
private def Jm:FQ.R:=.eq (.mul 4 (.add WrU QH)) Wlr
private def Jo:FQ.R:=.ge ZUV (.add (.mul 3 W3A) Q5)
private def Jp:FQ.R:=.le (.sub (.add (.add QUS Q1) QJ) Q3) Qn
private def Jq:FQ.R:=.le QW (.sub W2a Qfn)
private def Jr:FQ.R:=.le QNF Zx5
private def Js:FQ.R:=.le WQh QI
private def Jt:FQ.R:=.le (.add (.sub Qcr Qhn) Q3) WHc
private def Ju:FQ.R:=.le Q5 QxD
private def Jv:FQ.R:=.eq (.mul 4 ZTQ) QbD
private def Jw:FQ.R:=.le (.add WbW Q3) QUR
private def Jx:FQ.R:=.le WN Wrq
private def Jy:FQ.R:=.eq QH Qkb
private def Jz:FQ.R:=.eq (.mul 4 (.add WrU QJ)) (.mul 10 QbD)
private def JA:FQ.R:=.le QH (.k 61)
private def JB:FQ.R:=.le XgD QW
private def JC:FQ.R:=.le (.add WbW QJ) QFj
private def JD:FQ.R:=.le (.mul 32 WkP) Qqq
private def JE:FQ.R:=.le XKn WRW
private def JF:FQ.R:=.eq Zgp Qkb
private def JG:FQ.R:=.le QJ (.sub ZwT QoX)
private def JH:FQ.R:=.le W3A QPP
private def JI:FQ.R:=.eq QJ (.sub W2c QH)
private def JJ:FQ.R:=.le XgF Q3
private def JK:FQ.R:=.le (.add Qv8 Q5) Q1
private def JM:FQ.R:=.eq QI (.sub XIr Q5)
private def JN:FQ.R:=.ge (.mul 2 (.sub QgN V5)) (.add XK0 QJ)
private def JO:FQ.R:=.eq XLd W2v
private def JP:FQ.R:=.le QUC Q1
private def JQ:FQ.R:=.le (.add (.sub QoX Qhn) Q3) (.sub V5 QJ)
private def JR:FQ.R:=.eq (.mul 4 (.add Xkn QJ)) (.mul 1 QbD)
private def JS:FQ.R:=.eq QJ (.sub XIs QI)
private def JT:FQ.R:=.le Q9 QnK
private def YZ:FQ.R:=.eq WRh Qkb
private def JU:FQ.R:=.eq QD5 QbD
private def JV:FQ.R:=.le Q3 QkI
private def JW:FQ.R:=.le W2d WQA
private def JX:FQ.R:=.le (.mul 4 ZTQ) WQU
private def JY:FQ.R:=.eq QW (.sub ZTx QH)
private def JZ:FQ.R:=.le (.add (.sub QoX Qje) Q9) QUR
private def Y0:FQ.R:=.eq QI Qrg
private def J0:FQ.R:=.le (.mul 4 ZTQ) (.mul 32 QxD)
private def J1:FQ.R:=.le XgW QUR
private def J2:FQ.R:=.eq QW (.sub (.add Vp Q5) QH)
private def J3:FQ.R:=.le WN (.mul 2 QqQ)
private def J4:FQ.R:=.le (.add (.sub Qea QhR) Q9) (.sub Vc QJ)
private def J5:FQ.R:=.eq XLe Qrg
private def J6:FQ.R:=.le (.mul 2 W16) WD
private def J7:FQ.R:=.le Xhj Q3
private def Y1:FQ.R:=.le (.add (.sub QoX Qil) Q9) (.sub Vc QI)
private def Y2:FQ.R:=.eq (.mul 4 (.add Q0t QI)) Qrg
private def J8:FQ.R:=.le WD WQ2
private def J9:FQ.R:=.le (.add (.sub QoX QhR) QF) XMa
private def Ba:FQ.R:=.le (.sub (.add XgU QQ) QH) (.sub (.add Qnw Q5) XT)
private def Bb:FQ.R:=.le Zhf WQ2
private def Bc:FQ.R:=.eq (.mul 4 (.add Wb0 QI)) Qrg
private def Bd:FQ.R:=.le WN WQ2
private def Be:FQ.R:=.eq (.mul 4 Zft) Qrg
private def Bf:FQ.R:=.eq QF (.sub Zfe Q5)
private def Bg:FQ.R:=.eq Q3 (.sub Zfd QJ)
private def Bh:FQ.R:=.le (.add WbW Q9) XMb
private def Bi:FQ.R:=.eq (.mul 4 (.add (.sub QQ QJ) Q3)) Wlr
private def Bj:FQ.R:=.le WlF Zgb
private def Bk:FQ.R:=.eq WRh Wlr
private def Bl:FQ.R:=.le QSB QPP
private def Bm:FQ.R:=.eq QW (.sub WQs Q3)
private def Bo:FQ.R:=.eq QD5 (.mul 10 QbD)
private def Bp:FQ.R:=.le (.add WbW Q9) (.sub Vc QH)
private def Bq:FQ.R:=.le Wlg Zhi
private def Br:FQ.R:=.eq (.mul 4 (.add Zhl QH)) (.mul 10 QbD)
private def Bs:FQ.R:=.le Vdt (.add (.add (.sub (.sub (.add (.sub Vc Q5) Qil) Qcr) Q3) QJ) QF)
private def Bt:FQ.R:=.le (.mul 4 (.add (.sub QQ QH) Q5)) WQU
private def Bu:FQ.R:=.le WRT (.mul 2 QFd)
private def Yg:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2495732048 WN) (.mul 2495732048 QI)) (.mul (-6722017600) QJ)) (.mul 1800908220 QH)) (.mul 1560100580 WD)) (.mul (-3361008800) QF)) (.mul (-694823828) WO)) (.mul 157869042 QQ)) (.mul 134703474 Q8)) (.mul 105031525 Q4)) (.mul 68781715 QS)) (.mul 29457446 QP)) (.mul 22450579 QK)) Qn
private def Yd:FQ.R:=.le QUQ Q4
private def Yf:FQ.R:=.le QD1 QS
private def Yk:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2289481344 WN) (.mul 2289481344 QI)) (.mul (-6292660160) QJ)) (.mul 1451261700 QH)) (.mul 1695068380 WD)) (.mul (-3146330080) QF)) (.mul (-838219644) WO)) (.mul 56720072 QQ)) (.mul 6443684003840 Q8)) (.mul 98322815 Q4)) (.mul 30634288 QS)) (.mul 39368898 QP)) (.mul 11924382 QK)) Qn
private def YJ:FQ.R:=.le QSi QS
private def Bv:FQ.R:=.le ZUj QS
private def Bw:FQ.R:=.le Zxn QS
private def Bx:FQ.R:=.le (.add QW2 QLQ) QP
private def By:FQ.R:=.le (.add QSi QLP) QK
private def Yi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 256862656 WN) (.mul 256862656 QI)) (.mul (-610997440) QJ)) (.mul 164655944 QH)) (.mul 140842776 WD)) (.mul (-305498720) QF)) (.mul (-92206712) WO)) (.mul 12922858 QQ)) (.mul 625661378560 Q8)) (.mul 5533356 Q4)) (.mul 10827372 QS)) (.mul 2674198 QP)) (.mul 1639547 QK)) Qn
private def Bz:FQ.R:=.le (.add QD1 QLP) QK
private def Yb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2495732048 WN) (.mul 2495732048 QI)) (.mul (-6722017600) QJ)) (.mul 1800908220 QH)) (.mul 1560100580 WD)) (.mul (-3361008800) QF)) (.mul (-694823828) WO)) (.mul 157869042 QQ)) (.mul 2947171680 QF)) (.mul (-1228346944) Q8)) (.mul 134703474 Q4)) (.mul 105031525 QS)) (.mul 68781715 QP)) (.mul 29457446 QK)) (.mul 22450579 QT)) Qn
private def Ye:FQ.R:=.le (.sub Q8 QbD) QQ
private def Yq:FQ.R:=.le Qkb Q8
private def Yl:FQ.R:=.le WQU QT
private def Ya:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2289481344 WN) (.mul 2289481344 QI)) (.mul (-6292660160) QJ)) (.mul 1451261700 QH)) (.mul 1695068380 WD)) (.mul (-3146330080) QF)) (.mul (-838219644) WO)) (.mul 56720072 QQ)) (.mul 2527961344 QF)) (.mul 6443684003840 Q8)) (.mul (-952910768) Q4)) (.mul 98322815 QS)) (.mul 30634288 QP)) (.mul 39368898 QK)) (.mul 11924382 QT)) Qn
private def Yc:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 256862656 WN) (.mul 256862656 QI)) (.mul (-610997440) QJ)) (.mul 164655944 QH)) (.mul 140842776 WD)) (.mul (-305498720) QF)) (.mul (-92206712) WO)) (.mul 12922858 QQ)) (.mul 280886656 QF)) (.mul 625661378560 Q8)) (.mul (-81962416) Q4)) (.mul 5533356 QS)) (.mul 10827372 QP)) (.mul 2674198 QK)) (.mul 1639547 QT)) Qn
private def BA:FQ.R:=.le (.mul 2 WQg) Qaq
private def Y3:FQ.R:=.le XHX QW
private def YA:FQ.R:=.le (.add XL Q0) QIp
private def Y4:FQ.R:=.eq Q8 Qkb
private def Y5:FQ.R:=.le Wf9 Q8
private def Yh:FQ.R:=.le (.sub Qfu QGK) Q0
private def YK:FQ.R:=.le Q0 (.sub Qfu QbD)
private def Ym:FQ.R:=.eq Q9 (.sub (.add XL Q0) QW)
private def YD:FQ.R:=.ge Zya ZTy
private def YH:FQ.R:=.le Q0 (.sub Qft QbD)
private def BF:FQ.R:=.le Qaq (.mul 2 QFd)
private def BG:FQ.R:=.le XHW QH
private def BH:FQ.R:=.le ZU (.mul 32 QxD)
private def BI:FQ.R:=.le (.mul 32 WkP) ZU
private def Yj:FQ.R:=.le (.mul 4 (.sub (.sub (.add Q0 XL) Q9) QW)) Wk
private def YU:FQ.R:=.le (.mul 4 (.sub (.sub (.add Wk XL) Q9) QW)) Q0
private def Yu:FQ.R:=.le XH2 QK
private def Yv:FQ.R:=.le (.add QSi VC) QT
private def YB:FQ.R:=.le (.sub Qfu QGK) Wk
private def YE:FQ.R:=.le Qfu QS
private def YF:FQ.R:=.le Qfu Q0
private def Y6:FQ.R:=.le Wk (.sub Qfu QbD)
private def Y7:FQ.R:=.le Qfu Wk
private def YV:FQ.R:=.le (.add QSi Qao) QT
private def YL:FQ.R:=.le (.add Q0a Qzp) QK
private def BK:FQ.R:=.eq Q9 (.sub (.add XL Wk) QW)
private def BL:FQ.R:=.le (.sub Q0 XT) QJX
private def BM:FQ.R:=.ge Zya ZwU
private def YM:FQ.R:=.le XT Wk
private def Yo:FQ.R:=.le (.mul 4 (.sub (.sub (.add Wk Vj) Q9) QW)) Q0
private def YG:FQ.R:=.le (.add QD1 ZUm) QT
private def BO:FQ.R:=.le (.mul 4 (.sub (.sub (.add Q0 XL) Q9) QW)) WI
private def Y8:FQ.R:=.le (.mul 4 (.sub (.sub (.add Wk XL) Q9) QW)) WI
private def Yw:FQ.R:=.le (.sub WI QbD) QS
private def YN:FQ.R:=.le (.sub WI Qkb) QP
private def BP:FQ.R:=.le (.add QSi Qcd) QT
private def YO:FQ.R:=.le (.add QD1 Qao) QK
private def YP:FQ.R:=.le (.add Q0a QAk) QP
private def Y9:FQ.R:=.le (.add QD1 (.mul 0 Wk)) QT
private def YQ:FQ.R:=.le (.add QD1 (.mul 0 WI)) QT
private def YW:FQ.R:=.le (.add QD1 Qcd) QK
private def YR:FQ.R:=.le XH3 QP
private def BQ:FQ.R:=.le (.mul 4 (.sub (.sub Xg9 Q9) QW)) Xa
private def BR:FQ.R:=.le (.add QD1 QkU) QK
private def Jb:FQ.R:=.le (.add QD1 VC) QK
private def BS:FQ.R:=.le XjO Xa
private def Jc:FQ.R:=.le (.add QD1 (.mul 0 Xa)) QT
private def BT:FQ.R:=.le XH2 QP
private abbrev UV:List FQ.C:=[⟨[QY6,Wa4],[1,1]⟩,⟨[Vi,Zh],[1,1]⟩,⟨[Q6L,YS],[1,1]⟩,⟨[YS,Jd],[1,1]⟩,⟨[Jd,YS],[1,1]⟩]
private theorem UK:FQ.allOk 1 UV=true:=by decide +kernel
private abbrev UW:List FQ.C:=[⟨[Wkv,WP,Vi],[1,2,1]⟩,⟨[Ua,QbV,Jh],[1,1,1]⟩,⟨[Vi,QbV,Qgx],[1,1,1]⟩,⟨[VtJ,QbV,Vsa],[1,1,1]⟩,⟨[QLD,YT,JL],[1,1,-1]⟩,⟨[QLD,YT,YY],[1,1,-1]⟩,⟨[QLD,YT,YS],[1,1,1]⟩]
private theorem Uk:FQ.allOk 2 UW=true:=by decide +kernel
private abbrev U7:List FQ.C:=[⟨[QMT,QyT],[1,-1]⟩,⟨[QMT,Wqi],[1,1]⟩]
private theorem UT:FQ.allOk 3 U7=true:=by decide +kernel
private abbrev Ri:List FQ.C:=[⟨[Qfj,QyT],[1,-1]⟩,⟨[Qfj,Wqi],[1,1]⟩,⟨[QMT,Qfj],[-1,1]⟩,⟨[Qfj,QZE],[1,1]⟩,⟨[QUm,QZE],[1,1]⟩,⟨[Qfj,Wbc],[1,1]⟩,⟨[QUm,Wbc],[1,1]⟩,⟨[QyT,Wbc],[1,1]⟩,⟨[Qfj,QRY],[1,1]⟩,⟨[QUm,QRY],[1,1]⟩,⟨[QyT,QRY],[1,1]⟩]
private theorem Uh:FQ.allOk 3 Ri=true:=by decide +kernel
private abbrev Rt:List FQ.C:=[⟨[Yp,QRY],[1,1]⟩,⟨[Yr,QRY],[1,1]⟩]
private theorem UP:FQ.allOk 3 Rt=true:=by decide +kernel
private abbrev Rv:List FQ.C:=[⟨[Yx,QRY],[1,1]⟩,⟨[Yy,QRY],[1,1]⟩,⟨[Ys,QRY],[1,1]⟩,⟨[Yt,QRY],[1,1]⟩,⟨[W0i,YC],[-1,1]⟩]
private theorem Um:FQ.allOk 3 Rv=true:=by decide +kernel
private abbrev Rw:List FQ.C:=[⟨[XM,WP,Qc3,QBe],[2,1,3,1]⟩,⟨[W0i,BB],[-1,1]⟩,⟨[W0i,BC],[-1,1]⟩,⟨[BD,YI],[1,1]⟩,⟨[QMT,BE,QmO,BJ],[-1,12,4,4]⟩]
private theorem UN:FQ.allOk 3 Rw=true:=by decide +kernel
private abbrev Rx:List FQ.C:=[⟨[Ww4,BN,Qkr,Ja,Zu5,BU],[2,6,-6,1,12,10]⟩,⟨[Ww4,Qnf,Qkr,Zu5,VsD,Ja],[2,-1,-1,2,5,1]⟩,⟨[XFm,QRr,Vr5,Qj,Vo5,Vaf],[8,-4,4,4,8,1]⟩,⟨[QA3,BV,Qj,Wa1,WfH,Vl8],[-1,1,2,1,4,-2]⟩,⟨[Ww4,BW,BX,Qkr,BY,ZdU],[2,1,10,-6,6,12]⟩,⟨[Vub,BZ,QaO,Qmn,B0],[4,4,4,-4,1]⟩,⟨[YY,Qax,B1,Je,Vbr,B2],[-12,-6,-6,10,2,1]⟩]
private theorem Ut:FQ.allOk 5 Rx=true:=by decide +kernel
private abbrev Ry:List FQ.C:=[⟨[XF5,Qj,B3,B4,B5],[4,4,4,4,1]⟩,⟨[Qa,B6,B7,B8,B9],[4,4,4,4,1]⟩,⟨[Zh,Qk,XdZ,Zwa,Ub,Qj,Uc],[12,16,4,12,4,4,-1]⟩,⟨[Xe,Ud,Qk,Wz,QRA,Ue,Uf],[12,12,28,4,4,4,-1]⟩,⟨[QA3,QY,VsU,Jf,WaZ,We,Jg],[-6,-6,2,10,12,10,1]⟩,⟨[XF4,WjS,QbV,WaY,YX,Ji,Jj],[8,-4,8,4,8,4,1]⟩,⟨[XF4,QY,Jk,Jl,QbV,ZdU,Jm],[10,-6,-6,2,10,12,1]⟩,⟨[W9,QsL,Wz,VoA,Zum,Jo,Qj],[5,3,3,6,-4,1,3]⟩,⟨[VtB,ZvZ,ZH,Qc3,Qi,Qkr],[1,1,-3,2,1,1]⟩,⟨[Qmn,WPt,Xd7,XGy,ZH],[-5,1,1,1,1]⟩,⟨[Qq8,Jp,Qax,Jq,Vd],[1,1,-5,1,1]⟩,⟨[W9,QsL,Jr,Qw,Vmj,ZQy,Qj],[5,3,6,3,1,-4,3]⟩,⟨[QMT,Qb2,Js,Jt,Qi,Qw,Ju],[-1,12,4,4,4,16,12]⟩,⟨[Xe,Jv,ZeF,Jw,Qi,Qk,QJr],[12,-1,12,4,4,28,4]⟩,⟨[Jx,WjS,ZH,QbV,Jy,QLk,Jz],[10,-6,-6,10,-12,2,1]⟩,⟨[Xe,Qk,Qj,JA,JB,JC,JD],[12,28,4,12,4,4,1]⟩]
private theorem Ug:FQ.allOk 6 Ry=true:=by decide +kernel
private abbrev Rz:List FQ.C:=[⟨[Qa,Qq7,WOQ,Qj,JE,ZRe,Xn,JF],[14,2,2,2,2,6,4,1]⟩,⟨[Qmn,QbV,JG,W0U,JH,JI,QA6,Zum],[-5,3,1,1,3,-1,-1,-2]⟩,⟨[XF6,Xd4,ZH,Vme,Qkr,QbV,W0y,Vpd],[3,1,-1,-1,-5,3,-2,1]⟩,⟨[Qq7,Qa,JJ,Qj,Qb2,JK,Z4,VlY],[4,28,4,4,12,12,12,-1]⟩,⟨[VsJ,ZdK,Wz,JM,ZSE,ZQD,JN,Qi],[1,3,5,-1,9,-6,1,3]⟩]
private theorem UQ:FQ.allOk 7 Rz=true:=by decide +kernel
private abbrev UX:List FQ.C:=[⟨[WE7,WwF,Qw,Q2r,Qo,ZdF,Wz,JO,Zu5],[5,-1,2,6,14,2,1,1,2]⟩,⟨[Qa,VsB,JP,Qw,JQ,Qi,JR,JS,Qud],[14,5,6,1,2,2,1,-1,2]⟩,⟨[Qq7,QWf,Qa,Qo,Qj,QwE,JT,Xn,YZ],[2,-6,14,6,2,12,10,6,1]⟩,⟨[Qq7,Qj,Xn,QDL,Vam,QjP,Qa,VsF,YZ],[2,2,6,1,-1,2,14,5,1]⟩,⟨[Qq7,JU,Qo,Xn,Qj,JV,JW,Qa,Qud],[2,1,6,6,2,10,6,14,12]⟩,⟨[Qa,Xn,JX,Qi,Vuw,JY,QM,JZ,W0y],[14,6,1,6,10,-6,2,2,-12]⟩,⟨[Qa,Y0,J0,J1,J2,Qi,W0W,Je,QM],[6,-12,1,2,-6,14,6,10,2]⟩]
private theorem Uo:FQ.allOk 8 UX=true:=by decide +kernel
private abbrev UY:List FQ.C:=[⟨[J3,WjS,Q2r,Qo,Qw,J4,QM,QbV,YX,J5],[10,-6,6,14,6,2,2,10,12,1]⟩,⟨[Qa,Qnf,J6,Wz,J7,Y1,Zu5,VuD,QM,Y2],[14,-6,6,6,6,2,12,16,2,1]⟩,⟨[Qa,Qnf,We,QCl,WwY,QM,Y1,Zu5,J8,Y2],[14,-6,10,6,6,2,2,12,10,1]⟩,⟨[Qa,Qnf,J9,Qcu,Qo,Ba,Zu5,Bb,Bc],[5,-3,2,7,2,3,6,1,1]⟩,⟨[Bd,Vnb,Be,Va8,Qw,Qj,QpJ,Q6i,Bf,QbV],[10,2,1,6,2,14,6,12,-6,10]⟩,⟨[Xe,Qk,Xfe,Qw,Bg,Xo,QM,QjP,Bh,Bi],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[Qq7,QWf,Bj,WO2,Xn,Qj,QwE,Qcu,Qa,Bk],[2,-6,10,6,6,2,12,10,14,1]⟩,⟨[Xe,Qk,XdZ,Bl,Bm,Qc,Qj,Var,Qh,Bo],[6,14,2,10,-6,6,2,-12,10,1]⟩,⟨[Qq8,QnC,QM,Qi,Qk,Bp,Xdx,Bq,WPZ,Br],[6,-6,2,6,14,2,-12,6,16,1]⟩,⟨[QA3,Qw,Qi,Zv,Bs,QnY,Bt,Bu,Qj,Y0],[-6,8,4,8,2,8,1,10,4,-12]⟩]
private theorem Ui:FQ.allOk 9 UY=true:=by decide +kernel
private abbrev UZ:List FQ.C:=[⟨[Yg,Wr,Qu,Qz,Qc,Qi,Qg,Qe,Qd,Ql,Qv],[1,-1800908220,QeH,QzT,QzA,QzT,QCQ,QCN,QDu,QC8,QC0]⟩,⟨[Yg,Wr,Qu,Qz,Qc,Qi,Qe,Qd,Ql,Qce,Qoa],[1,-1800908220,QeH,QzT,QzA,QzT,QCN,QDu,QC8,QC0,QCQ]⟩,⟨[Yg,Qu,Qc,Qz,Qi,Qg,Yd,Yf,Qhs,WM,Wf],[1,QeH,QzA,QzT,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qoa,Qu,Qc,Qz,Qi,Yd,Yf,Qhs,Qce,Wf],[1,QCQ,QeH,QzA,QzT,QzT,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,QtA,Qce,QcY],[1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yg,Qi,Qc,Qu,Qz,Qg,Yd,Yf,Qpb,Qce,QkP],[1,QzT,QzA,QeH,QzT,QCQ,QCN,QDu,QC8,QC0,450227055]⟩,⟨[Yg,QgS,WY,Qc,Qr,WK,Wbu,Qg,Yd,Zf,QpN,WM,Qfk],[1,XvI,1630455296,QzA,3461107008,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619]⟩,⟨[Yg,QD,Qf,QC,Q53,Qc,Qk,Qj,Qb2,Qg,Yd,Zf,QpN,WM,Qho],[3,Qs8,Qon,Zh1,8452571104,Qrm,Qon,13343936992,Zh1,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355]⟩,⟨[Yg,Qa,Qh,QgS,Qc,Qr,QD,Qe0,Qg,Yd,Zf,QpN,WM,Qfk],[1,QeH,QeH,QzT,QzA,X7a,QzT,QeH,QCQ,QCN,QDu,QC8,QC0,85333619]⟩,⟨[Yg,QgS,Wbu,Qc,Qr,WK,Qg,Yd,Zf,QpN,WM,WY,Qfk],[1,XvI,QeH,QzA,3461107008,QzT,QCQ,QCN,QDu,QC8,QC0,1630455296,85333619]⟩,⟨[Yg,Qj,Qf,QC,Q53,Qc,Qk,Qb2,QD,Qg,Yd,Zf,QpN,WM,Qho],[3,13343936992,Qon,Zh1,8452571104,Qrm,Qon,Zh1,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-1208184355]⟩,⟨[Yg,Qa,QgS,Qc,Qe0,Qr,QD,Qg,Yd,Zf,QpN,WM,QC,Qfk],[1,XyO,QzT,QzA,QeH,4226285552,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,85333619]⟩,⟨[Yg,Qh,QgS,Qc,Zu3,Qr,Qg,Yd,Zf,QpN,WM,We,Qfk],[1,QeH,QzT,QzA,QeH,X7a,QCQ,QCN,QDu,QC8,QC0,QzT,85333619]⟩,⟨[Yg,QM,Qf,QC,Qa,Qc,Qk,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk],[1,QC3,1680504400,XvI,815227648,QzA,1680504400,QzT,-4226285552,QCQ,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,WY,QC,QlF,Qa,Qc,Qt,QY,Qg,Yd,Zf,QpN,WM,Qfk],[1,QeH,XvI,QzT,XvI,QzA,QzT,-3361008800,QCQ,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,Qoa,Qf,QgS,Qr,Qc,Qk,QD,Yd,Yf,QpN,Qce,Qh,Qho],[3,Qo5,QeH,Qlp,ZXf,Qrm,QeH,Qs8,Qo4,Qo3,Qn4,Qo6,XyO,-367932155]⟩]
private theorem Uy:FQ.allOk 14 UZ=true:=by decide +kernel
private abbrev U0:List FQ.C:=[⟨[Yg,Qoa,Qh,QgS,Qc,Zu3,Qr,Yd,Yf,QpN,Qce,We,Qfk],[1,QCQ,QeH,QzT,QzA,QeH,X7a,QCN,QDu,QC8,QC0,QzT,85333619]⟩,⟨[Yg,Qoa,WY,QC,Qa,Qc,Qt,WQ,QY,Yd,Yf,QpN,Qce,Qfk],[1,QCQ,QeH,XvI,QeH,QzA,QzT,QzT,-2495732048,QCN,QDu,QC8,QC0,301652807]⟩,⟨[Yg,QC,WQ,Qc,Qa,WY,WK,Qg,Yd,Yf,QpN,W0R,Qt,QrU],[3,Zh1,Qs8,Qrm,7487196144,XyO,QeH,Qo5,Qo4,Qo3,Qn4,Qo6,100098208,904958421]⟩,⟨[Yk,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Ql,Qv],[1,-1451261700,Q4v,QV9,Qhi,Zr0,QV9,QgW,Qhg,Qhh,Qhf]⟩,⟨[Yk,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Ql,Qdz],[1,-1451261700,Q4v,QV9,Qhi,Zr0,QV9,QgW,Qhg,Qhh,Qhf]⟩,⟨[Yk,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,QUg,Qv],[1,-1451261700,Q4v,QV9,Qhi,Zr0,QV9,QgW,Qhg,Qhh,Qhf]⟩,⟨[Yk,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,QUg,Qdz],[1,-1451261700,Q4v,QV9,Qhi,Zr0,QV9,QgW,Qhg,Qhh,Qhf]⟩,⟨[Yk,Qu,Qc,Qz,Qg,Qi,Yd,YJ,QgF,QaJ,Wf],[1,Q4v,Qhi,QV9,Zr0,QV9,QgW,Qhg,Qhh,Qhf,XkQ]⟩,⟨[Yk,Qu,Qc,Qz,Qg,Qi,Yd,YJ,QgF,Qdz,Wf],[1,Q4v,Qhi,QV9,Zr0,QV9,QgW,Qhg,Qhh,Qhf,XkQ]⟩,⟨[Yk,Qu,Qc,Qz,Qg,Qi,Yd,YJ,QUg,QaJ,Wf],[1,Q4v,Qhi,QV9,Zr0,QV9,QgW,Qhg,Qhh,Qhf,XkQ]⟩,⟨[Yk,Qu,Qc,Qz,Qg,Qi,Yd,YJ,QUg,Qdz,Wf],[1,Q4v,Qhi,QV9,Zr0,QV9,QgW,Qhg,Qhh,Qhf,XkQ]⟩,⟨[Yk,Qz,Qc,Qu,Qg,Qi,Yd,Bv,QET,WM,QcY],[1,QV9,Qhi,Q4v,Zr0,QV9,QgW,Qhg,Qhh,Qhf,XkQ]⟩,⟨[Yk,Qz,Qc,Qu,Qg,Qi,Yd,Bw,QET,WM,QkP],[1,QV9,Qhi,Q4v,Zr0,QV9,QgW,Qhg,Qhh,Qhf,362815425]⟩,⟨[Yk,Qf,WY,WQ,QC,Qc,Qk,Qa,Qg,Qs,Yd,QPs,XW,WM,Qfk],[1,Zsr,140532432,Z0L,3146330080,Qhi,Zsr,Z0L,Qiv,Qim,QgW,Qhg,Qhh,Qhf,331864231]⟩,⟨[Yk,Qf,WY,WQ,QC,Qc,Qk,Qa,Qg,Qs,Yd,QPs,XW,Qdz,Qfk],[1,Zsr,140532432,Z0L,3146330080,Qhi,Zsr,Z0L,Qiv,Qim,QgW,Qhg,Qhh,Qhf,331864231]⟩,⟨[Yk,Qf,WY,WQ,QC,Qc,Qk,Qa,Qg,Qs,Yd,QPs,QUg,WM,Qfk],[1,Zsr,140532432,Z0L,3146330080,Qhi,Zsr,Z0L,Qiv,Qim,QgW,Qhg,Qhh,Qhf,331864231]⟩]
private theorem Uz:FQ.allOk 14 U0=true:=by decide +kernel
private abbrev U1:List FQ.C:=[⟨[Yk,Qf,WY,WQ,QC,Qc,Qk,Qa,Qg,Qs,Yd,QPs,QUg,Qdz,Qfk],[1,Zsr,140532432,Z0L,3146330080,Qhi,Zsr,Z0L,Qiv,Qim,QgW,Qhg,Qhh,Qhf,331864231]⟩,⟨[Yk,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Yd,QPs,Bx,By,QrU],[1,1713697472,QV9,ZCq,Qhi,QV9,Q4v,Qiv,Qim,QgW,Qhg,Qhh,Qhf,292495333]⟩,⟨[Yi,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Ql,Qv],[1,-164655944,QgO,Q1L,QGX,XAD,Q1L,QAW,QAs,QAE,QAx]⟩,⟨[Yi,Wr,Qu,Qz,Qc,Qg,Qi,Qe,Qd,Ql,Qdz],[1,-164655944,QgO,Q1L,QGX,XAD,Q1L,QAW,QAs,QAE,QAx]⟩,⟨[Yi,Qu,Qc,Qz,Qg,Qi,Yd,Yf,Qhs,QaJ,Wf],[1,QgO,QGX,Q1L,XAD,Q1L,QAW,QAs,QAE,QAx,XN1]⟩,⟨[Yi,Qu,Qc,Qz,Qg,Qi,Yd,Yf,Qhs,Qdz,Wf],[1,QgO,QGX,Q1L,XAD,Q1L,QAW,QAs,QAE,QAx,XN1]⟩,⟨[Yi,Qz,Qc,Qu,Qg,Qi,Yd,Yf,QtA,QaJ,QcY],[1,Q1L,QGX,QgO,XAD,Q1L,QAW,QAs,QAE,QAx,XN1]⟩,⟨[Yi,Qz,Qc,Qu,Qg,Qi,Yd,Yf,Qpb,QaJ,QkP],[1,Q1L,QGX,QgO,XAD,Q1L,QAW,QAs,QAE,QAx,Zpg]⟩,⟨[Yi,Qf,WY,QgS,QC,Qc,Qk,Qa,Qg,Qs,Yd,Zf,QpN,QaJ,Qfk],[3,159590528,291816384,ZH0,Xaq,Qwp,159590528,Xaq,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,5189620]⟩,⟨[Yi,Qf,Qh,WQ,QC,Qc,Qk,Qa,Qg,Qs,Yd,Zf,QpN,Qfk,Qe2],[3,QgO,110954464,Qjt,QvK,Qwp,QgO,Qjt,Qx0,Qwu,Qs3,Qtd,Qtl,81564300,Qti]⟩,⟨[Yi,Qh,QgS,Qr,Qc,Qk,X7,Qf,WK,Yd,Yf,QpN,Qdz,Qho],[1,187453792,118044928,333361984,QGX,69408864,XAD,69408864,Q1L,QAW,QAs,QAE,QAx,-2323132]⟩,⟨[Yi,Wbu,QgS,Qr,Qc,Z1,Qg,Qs,Yd,Yf,QpN,Qdz,Qfk],[1,QgO,ZH0,Xaq,QGX,QgO,QKQ,QIP,QAW,QAs,QAE,QAx,15029084]⟩,⟨[Yi,QgS,Wbu,Qc,Qr,Qg,Qs,Yd,Yf,QpN,WY,Qdz,Qfk],[1,ZH0,QgO,QGX,97272128,QKQ,QIP,QAW,QAs,QAE,QgO,QAx,15029084]⟩,⟨[Yi,Qf,Zv,Q53,Qc,Qk,Qg,Qs,Qr,Yd,Yf,QpN,Qdz,Qho],[3,QgO,916496160,Qjt,Qwp,QgO,Qx0,Qwu,QvK,Qs3,Qtd,Qtl,Qti,-19128412]⟩,⟨[Yi,QgS,Qc,Qe0,Qr,Qg,Qs,Qa,Yd,Yf,QpN,QC,Qdz,Qfk],[1,Q1L,QGX,QgO,354134784,QKQ,QIP,513725312,QAW,QAs,QAE,QgO,QAx,15029084]⟩,⟨[Yi,WY,VU,Qc,QY,Qp,Qg,Qs,QM,Yd,Yf,QpN,Qdz,Qfk],[1,ZH0,ZH0,QGX,-48636064,Q1L,QKQ,QIP,Q1L,QAW,QAs,QAE,QAx,27188100]⟩]
private theorem UA:FQ.allOk 14 U1=true:=by decide +kernel
private abbrev U2:List FQ.C:=[⟨[Yi,Qs,ZRP,Qa,Qc,V6,QY,Qg,Yd,Yf,QpN,Qdz,Qho],[1,QIP,ZH0,QgO,QGX,QgO,Xaq,QKQ,QAW,QAs,QAE,QAx,-49186580]⟩,⟨[Yi,QC,WQ,Qh,Qc,Qa,WY,Qg,Qs,Yd,Yf,QpN,Bz,QrU],[1,97272128,Q1L,208226592,QGX,Q1L,QgO,QKQ,QIP,QAW,QAs,QAE,QAx,27188100]⟩]
private theorem UU:FQ.allOk 14 U2=true:=by decide +kernel
private abbrev U3:List FQ.C:=[⟨[Yg,Qh,QnF,Qc,Qk,Qf7,Qf,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,Zh1,ZXf,Qrm,QeH,Qlp,QeH,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yg,QnF,Qh,Qf,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,ZXf,Zh1,QeH,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yg,Qh,Qf,QnF,Qc,Qk,Qf7,QD,Qg,Yd,Zf,QpN,WM,Qr,Qfk],[3,Zh1,QeH,ZXf,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,ZXf,2177848997]⟩,⟨[Yb,Z1,QNm,Qh,Qa,Qf,Qc,Qk,Qp,Qe,Zf,XW,Q2m,WE2,Qt,Qoa],[1,1471728620,1206611228,X2S,3284791716,341334476,QzA,341334476,4491402944,QCQ,QCN,QDu,QC8,QC0,QzT,1184875512]⟩,⟨[Yb,Qf,Qfe,Qh,Qa,Qp,Qc,Qk,QNm,Qt,Qe,Zf,XW,Q2m,Vo,Qoa],[3,QeH,367932155,QBD,QeH,QA0,Qrm,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S]⟩,⟨[Yb,Qf,Wf,Qp,Qa,Qc,Qk,Qh,QNm,Qt,Qe,Zf,Ql,Qjp,Vo,Qoa],[3,QeH,-102815141,QA0,QeH,Qrm,QeH,QBD,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,Q9S]⟩,⟨[Yb,Qf,Wf,Qp,Qa,Qv6,Qh,Qk,Ye,Qt,Qe,Zf,XW,Qjp,Vo,Yq],[3,QeH,-102815141,QA0,QA0,Qlp,QBD,QeH,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1880128598]⟩,⟨[Yb,Qf,QNm,Qh,Qa,Qc,Qk,Qoa,Qp,Qt,Qe,Qd,XW,QCw,Vo,QpM],[3,QeH,Qlp,QBD,QeH,Qrm,QeH,Q9S,QA0,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155]⟩,⟨[Yb,Ye,Qf,Qr,QPe,Qk,XY,VmB,Qe,Qd,XW,QCw,Vo,We,QpM],[1,QzA,280127856,3946157696,ZAy,693964976,X2S,1559241728,QCQ,QCN,QDu,QC8,QC0,QzT,191616905]⟩,⟨[Yb,Qh,Ye,Qq,Qa,Qf,QPe,Qk,Q2B,Qt,Qe,Qd,XW,QCw,Vo,QpM],[3,3737243408,Qrm,QA0,QA0,QeH,X0r,QeH,Qlp,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,367932155]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qa,Qt,Qe,Zf,XW,QCw,Vo,QkP],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,6710863696,QzT,QCQ,QCN,QDu,QC8,QC0,435998818]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Ye,Qt,Qa,Qe,Zf,XW,WM,Vo,QNj],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzA,QzT,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480]⟩,⟨[Yb,ZJ,XY,Qq,Qh,Qv6,Qk,Qt,Ye,Qa,Qe,Zf,XW,Qjp,Vo,QbC],[1,1674927448,XV4,5035936248,5244572218,ZAy,XV4,QzT,QzA,6710863696,QCQ,QCN,QDu,QC8,QC0,347626480]⟩,⟨[Yb,Qq,XQ,Q6,Qr,QPe,WK,Xq,Qe,Quf,Ye,Qbk,Qk3,Qw,Yl],[1,227008094,347411914,640845214,6495009506,ZAy,411260564,227008094,QCQ,QDu,QzA,QCN,QC8,344835358,QC0]⟩,⟨[Yb,VZ,Qq,Qa,QPe,Qk,Qf,Qt,Qe,Quf,Ye,Qbk,Qk3,Qy,Qh,Yl],[3,Qlp,QA0,QA0,X0r,QeH,QeH,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QPY,3737243408,Qo6]⟩,⟨[Yb,XM,Vmy,Ye,QPe,Qp,QRA,QD,QBf,Qe,Zf,XW,Qce,Qcb,Qg6],[1,9217749648,QeH,QzA,ZAy,X7a,451439632,QzT,X2S,QCQ,QCN,QDu,QC8,QC0,173705957]⟩]
private theorem Uq:FQ.allOk 15 U3=true:=by decide +kernel
private abbrev U4:List FQ.C:=[⟨[Yb,Qq,Qj,WxD,Qk,QPe,Qf,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf,Qbg],[1,1925025472,1097351232,1925025472,1473585840,ZAy,1473585840,QzA,2338862592,QzT,QCQ,QCN,QDu,QC8,QC0,-194690503]⟩,⟨[Yb,Qbg,Qf,Qo8,QPe,Qk,Qr,Ye,Qan,QD,Qe,Zf,Ql,Qdz,Xf],[3,-102815141,QeH,3850050944,X0r,QeH,ZXf,Qrm,QBD,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6]⟩,⟨[Yb,QcV,Qf,Qa,Qp,QPe,Qk,Qq,Ye,Qt,Qe,Zf,Ql,Qdz,Xf,Qbg],[3,Qlp,QeH,QA0,3737243408,X0r,QeH,3850050944,Qrm,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,-102815141]⟩,⟨[Yb,Qa,Qh,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qov,Vo,QpO,QbC],[3,3925990928,3537046992,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648,1350681165]⟩,⟨[Yb,Qgn,Qh,Qa,Qq,QPe,Ye,QA,Qt,Qe,Zf,XW,Qjp,Vo,QpO],[3,1350681165,3537046992,3925990928,3925990928,XAK,Qrm,3411057904,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,815227648]⟩,⟨[Ya,Qa,QeE,Qh,Z1,Qf,Qc,Qk,Qp,Qg,Qs,Zf,We5,Qqf,Z7,Vf],[1,3870148444,1169981332,QkX,1350083556,313132596,Qhi,313132596,5040129776,Qiv,Qim,QgW,Qhg,Qhh,Qhf,1387051896]⟩,⟨[Ya,Qf,Qfe,Qh,Qa,Qp,Qc,Qk,QeE,Qg,Qs,Zf,We5,Qce,Z7,Vf],[1,Qdg,73138065,QkX,QkK,QkW,Qhi,Qdg,QkK,Qiv,Qim,QgW,Qhg,Qhh,Qhf,Qmw]⟩,⟨[Ya,Qf,Wf,Qp,Qa,Qc,Qk,Qh,QeE,Qg,Qs,Zf,Qpb,Qce,Z7,Vf],[1,Qdg,18764799,QkW,QkK,Qhi,Qdg,QkX,QkK,Qiv,Qim,QgW,Qhg,Qhh,Qhf,Qmw]⟩,⟨[Ya,Qf,QeE,Qh,Qa,Qc,Qk,Vf,Qp,Qg,Qs,Qd,WPy,Qce,Z7,QpM],[1,Qdg,QkK,QkX,QkK,Qhi,Qdg,Qmw,QkW,Qiv,Qim,QgW,Qhg,Qhh,Qhf,73138065]⟩,⟨[Ya,ZJ,XY,Qq,Qh,QdW,Qk,QfS,Qa,Qg,Qs,Zf,WPy,Qce,Z7,QkP],[1,2132113504,39341960,6135292320,6714319096,WN2,39341960,Qhi,8267405824,Qiv,Qim,QgW,Qhg,Qhh,Qhf,435047309]⟩,⟨[Ya,ZJ,XY,Qq,Qh,QdW,Qk,Qs,QfS,Qg,Qa,Zf,Qhs,Qce,Z7,QNj],[1,2132113504,39341960,6135292320,6714319096,WN2,39341960,Qim,Qhi,Qiv,8267405824,QgW,Qhg,Qhh,Qhf,343144445]⟩,⟨[Ya,ZJ,XY,Qq,Qh,QdW,Qk,Qg,QfS,Qa,Qs,Zf,Qpb,Qce,Z7,QbC],[1,2132113504,39341960,6135292320,6714319096,WN2,39341960,Qiv,Qhi,8267405824,Qim,QgW,Qhg,Qhh,Qhf,343144445]⟩,⟨[Ya,Q6,Qr,Qy,Qel,Z1,Ww,Qg,Qs,QlD,QfS,QnW,Qbk,QlE],[1,QkX,5815700160,838219644,WN2,Q4v,238480000,Qiv,Qim,Qhf,Qhi,Qhh,QgW,Qhg]⟩,⟨[Ya,VZ,Qq,Qa,Qel,Qk,Qf,Qg,Qs,QlD,QfS,QnW,Qbk,Qy,Qh,QlE],[1,QkK,QkW,QkW,WN2,Qdg,Qdg,Qiv,Qim,Qhf,Qhi,Qhh,QgW,QlT,2238377920,Qhg]⟩,⟨[Ya,Qxv,Qo,Qg6,Qel,Qk,Qr,Qg,Qs,Zf,QET,WM,Qf,Xf,QfS],[1,QkK,1001640448,18764799,WN2,Qdg,QkW,Qiv,Qim,QgW,Qhg,Qhh,Qdg,Qhf,Qhi]⟩,⟨[Ya,Qq,Qj,WxD,Qk,Qel,Qf,QfS,Qan,Qg,Qs,Zf,QUg,Qdz,Qcb,Qbg],[1,1502460672,265723200,1502460672,1263980672,WN2,1263980672,Qhi,2120829408,Qiv,Qim,QgW,Qhg,Qhh,Qhf,-106440257]⟩]
private theorem UB:FQ.allOk 15 U4=true:=by decide +kernel
private abbrev U5:List FQ.C:=[⟨[Ya,Qf,Qo8,Qel,Qk,Qr,QfS,Qan,Qg,Qs,Zf,QUg,Qdz,Qcb,Qbg],[1,Qdg,1001640448,WN2,Qdg,QkW,Qhi,QkX,Qiv,Qim,QgW,Qhg,Qhh,Qhf,18764799]⟩,⟨[Ya,QcV,Qf,Qa,Qp,Qel,Qk,Qq,QfS,Qg,Qs,Zf,QUg,Qdz,Qcb,Qbg],[1,QkK,Qdg,QkW,2238377920,WN2,Qdg,1001640448,Qhi,Qiv,Qim,QgW,Qhg,Qhh,Qhf,18764799]⟩,⟨[Ya,Qgn,Qh,Qp,Qa,Qel,QfS,QA,Qg,Qs,Zf,Qpb,Qce,Qgm,Z7],[3,Xl4,Xxx,5730530432,5730530432,ZMa,Whj,3286862512,Zls,Zjh,QFI,QTZ,QXs,Zsr,QYh]⟩,⟨[Ya,Qwy,Qf,Qr,Qlu,Qk,QfS,Qo,Qg,Qs,Qd,QgF,QaJ,Xf,Qww],[1,WN2,Qdg,QkW,QkK,Qdg,Qhi,1001640448,Qiv,Qim,QgW,Qhg,Qhh,Qhf,18764799]⟩,⟨[Ya,QRP,Qwy,Qa,Qp,Qh,QfS,QA,Qg,Qs,Zf,QgF,QaJ,Qgm,Xf],[3,Xl4,ZMa,5730530432,5730530432,Xxx,Whj,3286862512,Zls,Zjh,QFI,QTZ,QXs,Zsr,QYh]⟩,⟨[Yi,Qh,QnF,Qc,Qk,Qf7,Qf,Qg,Qs,Yd,Yf,QpN,Qr,Qdz,Qfk],[3,916496160,QvK,Qwp,QgO,Qjt,QgO,Qx0,Qwu,Qs3,Qtd,Qtl,QvK,Qti,182257012]⟩,⟨[Yi,QnF,Qh,Qf,Qc,Qk,Qf7,Qg,Qs,Yd,Yf,QpN,Qr,Qdz,Qfk],[3,QvK,916496160,QgO,Qwp,QgO,Qjt,Qx0,Qwu,Qs3,Qtd,Qtl,QvK,Qti,182257012]⟩,⟨[Yi,Qf,QC,QnF,Qc,Qk,Qf7,Qg,Qs,Qh,Yd,Yf,QpN,Qa,Qdz,Qfk],[3,QgO,QvK,QvK,Qwp,QgO,Qjt,Qx0,Qwu,110954464,Qs3,Qtd,Qtl,QvK,Qti,182257012]⟩,⟨[Yc,Qa,QeE,Qh,Z1,Qf,Qc,Qk,Qp,Qg,Qs,Zf,XW,Q2m,Xf,Vf],[1,261779696,108752400,24612064,76513648,60116336,QGX,60116336,370532096,QKQ,QIP,QAW,QAs,QAE,QAx,135542384]⟩,⟨[Yc,Qf,Wf,Qp,Qa,Qip,QdW,Qk,Qq,Qg,Qs,Zf,Ql,Qjp,Xf,QfS],[3,QgO,ZLh,683725714,QvK,195652174,WJH,QgO,121815982,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,Qwp]⟩,⟨[Yc,Qf,Wf,Qp,Qa,QdW,Qh,Qk,QfS,Qg,Qs,Zf,XW,Qjp,Xf,QPo],[3,QgO,ZLh,QvK,QvK,Qjt,QHF,QgO,Qwp,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,195652174]⟩,⟨[Yc,Qf,QeE,Qh,Qa,Qc,Qk,Vf,Qp,Qg,Qs,Qd,XW,QCw,Xf,QpM],[3,QgO,Qjt,QHF,Qjt,Qwp,QgO,WoR,QvK,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,19128412]⟩,⟨[Yc,QfS,Qf,Qr,Qel,Qk,VmB,Qg,Qs,Qd,XW,QCw,XY,Xf,QpM],[1,QGX,52804800,301329984,69039558,77416864,126052928,QKQ,QIP,QAW,QAs,QAE,24612064,QAx,10478148]⟩,⟨[Yc,Qh,QfS,Qq,Qa,Qf,Qel,Qk,Q2B,Qg,Qs,Qd,XW,QCw,Xf,QpM],[3,476607040,Qwp,QvK,QvK,QgO,WJH,QgO,Qjt,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,19128412]⟩,⟨[Yc,ZJ,XY,Qq,Qh,QdW,Qk,QfS,Qa,Qg,Qs,Zf,XW,QCw,Xf,QkP],[1,175248680,20403494,529383464,533592034,69039558,20403494,QGX,704632144,QKQ,QIP,QAW,QAs,QAE,QAx,38984833]⟩,⟨[Yc,ZJ,XY,Qq,Qh,QdW,Qk,Qs,QfS,Qg,Qa,Zf,XW,WM,Xf,QNj],[1,175248680,20403494,529383464,533592034,69039558,20403494,QIP,QGX,QKQ,704632144,QAW,QAs,QAE,QAx,30962239]⟩]
private theorem Ur:FQ.allOk 15 U5=true:=by decide +kernel
private abbrev U6:List FQ.C:=[⟨[Yc,ZJ,XY,Qq,Qh,QdW,Qk,Qg,QfS,Qa,Qs,Zf,XW,Qjp,Xf,QbC],[1,175248680,20403494,529383464,533592034,69039558,20403494,QKQ,QGX,704632144,QIP,QAW,QAs,QAE,QAx,30962239]⟩,⟨[Yc,Q6,Qr,Qy,Qel,Qk,Qf,Ww,Qg,Qs,Quf,QhB,Qbk,QfS,Qk3],[3,QHF,147672384,Q4p,WJH,QgO,QgO,X0F,Qx0,Qwu,Qtd,Qti,Qs3,Qwp,Qtl]⟩,⟨[Yc,VZ,Qq,Qa,Qel,Qk,Qf,Qg,Qs,Quf,QhB,Qbk,Qy,QfS,Qh,Qk3],[3,Qjt,QvK,QvK,WJH,QgO,QgO,Qx0,Qwu,Qtd,Qti,Qs3,Q4p,Qwp,476607040,Qtl]⟩,⟨[Yc,Qxv,Qo,Qg6,Qel,Qk,Qr,Qg,Qs,Zf,XW,Qce,Qf,QfS,QlD],[3,Qjt,X0F,ZLh,WJH,QgO,QvK,Qx0,Qwu,Qs3,Qtd,Qtl,QgO,Qwp,Qti]⟩,⟨[Yc,Qq,Qj,WxD,Qk,Qel,Qf,QfS,Qan,Qg,Qs,Zf,Ql,Qdz,Qcb,Qbg],[1,164467328,115243200,164467328,140443328,69039558,140443328,QGX,189079392,QKQ,QIP,QAW,QAs,QAE,QAx,-12059154]⟩,⟨[Yc,Qf,Qo8,Qel,Qk,Qr,QfS,Qan,Qg,Qs,Zf,Ql,Qdz,Qcb,Qbg],[3,QgO,X0F,WJH,QgO,QvK,Qwp,QHF,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,ZLh]⟩,⟨[Yc,QcV,Qf,Qa,Qp,Qel,Qk,Qq,QfS,Qg,Qs,Zf,Ql,Qdz,Qcb,Qbg],[3,Qjt,QgO,QvK,476607040,WJH,QgO,X0F,Qwp,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,ZLh]⟩,⟨[Yc,Qa,Qh,Qq,Qel,QfS,QA,Qg,Qs,Zf,XW,Qov,Qgm,Xf,QbC],[1,XYY,232838656,XYY,XWc,QGX,83340496,QKQ,QIP,QAW,QAs,QAE,34704432,QAx,Zpg]⟩,⟨[Yc,Qgn,Qh,Qa,Qq,Qel,QfS,QA,Qg,Qs,Zf,XW,Qjp,Qgm,Xf],[1,Zpg,232838656,XYY,XYY,XWc,QGX,83340496,QKQ,QIP,QAW,QAs,QAE,34704432,QAx]⟩,⟨[Yc,QfZ,Qf,Qh,Qg,Qk,Qr,QHK,Qbn,Qs,Qd,XW,QaL,Xf,QJj],[3,Qjt,QgO,QHF,Qx0,QgO,QvK,WJH,-38768574,Qwu,Qs3,Qtd,Qtl,Qti,ZLh]⟩,⟨[Yc,QfG,Qq,Qbn,Qk,QHK,Qg,Qa,Qp,Qs,Qd,XW,QaL,Qf,Xf,QJj],[3,Qjt,X0F,-38768574,QgO,WJH,Qx0,QvK,476607040,Qwu,Qs3,Qtd,Qtl,QgO,Qti,ZLh]⟩,⟨[Yc,Qwy,Qs,Qr,Qk,QNh,Qo,Qg,QfS,Zf,XW,QaL,Qf,Xf,BA],[3,WJH,Qwu,QvK,QgO,ZLh,X0F,Qx0,Qwp,Qs3,Qtd,Qtl,QgO,Qti,Qjt]⟩,⟨[Yc,Qk,Qwy,Qh,QNh,Qr,QfS,Qg,Qs,Zf,XW,QaL,Qf,Xf,Y3],[3,QgO,WJH,QHF,ZLh,QvK,Qwp,Qx0,Qwu,Qs3,Qtd,Qtl,QgO,Qti,Qjt]⟩,⟨[Yc,QRP,Qwy,Qa,Qh,Qq,QfS,QA,Qg,Qs,Zf,XW,QaL,Qgm,Xf],[1,Zpg,XWc,XYY,232838656,XYY,QGX,83340496,QKQ,QIP,QAW,QAs,QAE,34704432,QAx]⟩]
private theorem UM:FQ.allOk 15 U6=true:=by decide +kernel
private abbrev U8:List FQ.C:=[⟨[Yg,Qf,Qj1,QgS,Qr,Qc,Qk,Qa,QD,Qlc,Qg,Yd,Zf,QpN,WM,QqM,Qho],[5,QeH,XyO,16805044000,23627159808,QTP,QeH,XyO,4326383760,XyO,QO0,QOU,QQL,QNV,QNK,XyO,-2692996965]⟩,⟨[Yb,V9,YA,Qh,Qf,Qc,Qk,Qp,QV,Qi,Qe,Zf,XW,Q2m,WE2,Qoa],[5,235373459,Qlp,QQp,Qon,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,V9,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,XW,Q2m,Vo,Qoa],[5,Qon,235373459,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,Wf,Qh,Qp,Qc,Qk,QV,YA,Qi,Qe,Zf,Ql,Qjp,Vo,Qoa],[5,Qon,677235149,QQp,Qlp,QTP,Qon,Qlp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,YA,Qq,Ye,QpM,Qf,Qk,Qr,Qip,XY,QV,Qe,Qd,XW,QCw,Vo,QR],[2,ZAy,ZAy,315738084,138851897,1444833114,1876693778,4289931018,1466291478,431860664,576851168,269406948,210063050,137563430,58914892,44901158,493626734]⟩,⟨[Yb,Y4,Qf,QV,QpE,Qp,Qk,Qh,YA,Qi,Qe,Qd,XW,QCw,Vo,QcY],[5,-4830735098,Qon,Qlp,-789345210,Qlp,Qon,QQp,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,235373459]⟩,⟨[Yb,YA,QH7,Qp,QcY,Qf,Qk,QV,Qh,Qi,Qe,Qd,XW,QCw,Vo,Zup],[5,Qlp,263115070,Qlp,235373459,Qon,Qon,Qlp,QQp,QP3,QO0,QOU,QQL,QNV,QNK,-4567620028]⟩,⟨[Yb,QV,QcY,Qh,Qg2,YA,Qk,Qf,Qp,Qi,Qe,Qd,XW,QCw,Vo,Y5],[5,Qlp,235373459,QQp,QTP,Qlp,Qon,Qon,Qlp,QP3,QO0,QOU,QQL,QNV,QNK,QYm]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qnu,Wb,QGr,Xf,QsU,Qoa],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,2230686577,Qo3,Qn4,Qo6,Qo4,Q9S]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qoa,Qof,QGr,Qcb,QCx,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,2339436007,Qn4,Qo6,Qo3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,QGr,QcB,Qnu,Yh,QJA],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,Qn4,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,QGr,Qbk,Qnu,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qn4,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Ql,Qoa,Xf,Qnu,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Qo3,Q9S,Qo6,QC3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Qe2,Qof,Qoa,Qcb,QCx,QcB],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,2339436007,Q9S,Qo6,Qo3,Qo4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qe2,Qoa,QcB,Qof,Yh,QJA],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Qn4,Q9S,Qo4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qe2,Qoa,Qbk,Qof,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qn4,Q9S,Qo4,QC3,QC3,Qo6]⟩]
private theorem UC:FQ.allOk 16 U8=true:=by decide +kernel
private abbrev U9:List FQ.C:=[⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Xf,Qnu,Qk3],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QcB,Qcb,Qof,Qk3],[3,QeH,QPY,QA0,QeH,Qo3,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qt,Qe,Qoa,Yh,QJA,QCx,QsU,Qk3],[3,QeH,QPY,QA0,QeH,2024341432,Qrm,QeH,QBD,Qs8,Qo5,Q9S,QC3,Qo6,Qo3,Qo4,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qk3,Qog,Yh,Yl],[3,QeH,QPY,QA0,QeH,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qn4,QC3,QC3,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Xf,Qnu,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,Qoa,Qbk,Qcb,Qof,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Q9S,Qo4,Qo6,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qc,Qk,Qh,Qt,Qe,Quf,QJA,Qbk,Qoa,Qog,Qk3],[3,QeH,QPY,QA0,QeH,QC3,Qrm,QeH,QBD,Qs8,Qo5,Qo3,Qo6,Qo4,Q9S,QC3,Qn4]⟩,⟨[Yb,Qf,Qy,Qp,Yh,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yl],[3,QeH,QPY,QA0,QC3,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,Qo6]⟩,⟨[Yb,Qf,Qp,Qy,QPe,Qk,Qa,Qh,Qt,Qe,Quf,Ye,Qbk,Qk3,YK,Yh,Yl],[3,QeH,QA0,QPY,X0r,QeH,QeH,QBD,Qs8,Qo5,Qo3,Qrm,Qo4,Qn4,QC3,QC3,Qo6]⟩,⟨[Yb,Qp,XM,QD,Ye,QRA,QPe,QBf,Ym,Qe,Zf,XW,Qce,Qcb,Zo,Qg6],[1,X7a,9217749648,QzT,QzA,5442903728,6061941998,X2S,QeH,QCQ,QCN,QDu,QC8,QC0,QeH,ZWO]⟩,⟨[Yb,Qa,Qc,QV,QLA,ZB,Qk,Qr,We2,Qg6,Ym,Qe,Zf,XW,Qce,Qcb,Qh],[1,1192740496,QzA,XZj,37322304,325747888,651495776,5130600464,2132661856,245812353,-614173472,QCQ,QCN,QDu,QC8,QC0,125411536]⟩,⟨[Yb,Qxv,Qo,Ym,Qq,Qg6,QPe,Qk,Qr,QV,Qe,Zf,XW,Qce,Qcb,Qf,Ye],[1,1216478128,514215424,-288425584,XZj,13799217,493626734,928052544,2432956256,XZj,QCQ,QCN,QDu,QC8,QC0,928052544,QzA]⟩,⟨[Yb,QY,Qq,Ym,Qa,Qxv,QPe,Qg6,Qt,Qe,Zf,XW,Qce,Qcb,X4,Ye],[1,X2S,5442903728,QeH,7938635776,Qon,6061941998,ZWO,QzT,QCQ,QCN,QDu,QC8,QC0,QeH,QzA]⟩,⟨[Yb,QV,Ym,Qk,Qf,Qp,Qc,Qh,QJA,Qi,Qe,Qd,Wb,QaL,Qoa,QlV],[5,Qlp,-5091562304,Qon,Qon,Qlp,QTP,QQp,QNK,QP3,QO0,QOU,QQL,QNV,QYm,677235149]⟩,⟨[Yb,Qc,QV,QA,Qj,Qp,YD,QR,Qhu,Qh,Qe,Qd,XW,WM,Vo,Va],[1,QzA,XZj,QeH,4470596384,921260208,307086736,632834624,3472975712,3579726096,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩,⟨[Yb,Qan,QV,Qr,Qq,Ym,QPe,YD,Qa,Ye,Qe,Qd,XW,WM,Vo,Va],[1,XZj,XZj,5630951008,802641008,QeH,2349731822,928052544,514215424,QzA,QCQ,QCN,QDu,QC8,QC0,ZWO]⟩]
private theorem UD:FQ.allOk 16 U9=true:=by decide +kernel
private abbrev Ra:List FQ.C:=[⟨[Yb,QV,Qp,Qf0,Qhu,YD,Qc,Qoa,Qh,Qi,Qe,Qd,XW,WM,Vo,Va],[3,17570222544,Qs8,7487196144,25057418688,XvI,Qrm,9758994368,30425117392,50114837376,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩,⟨[Yb,QY,Qa,Ym,QPe,Qh,Ye,QA,Qt,Qe,Qd,XW,WM,Vo,X4,Va],[3,-5856740848,1630455296,1630455296,XAK,QBD,Qrm,Qon,Qs8,Qo5,Qo4,Qo3,Qn4,Qo6,1630455296,XNg]⟩,⟨[Yb,QV,Ym,Qp,QpE,QA,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y4],[3,XVA,-1971361144,XVA,-473607126,1354470298,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-731288582]⟩,⟨[Yb,QV,QH7,Qp,QA,Ym,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Zup],[3,XVA,QzA,XVA,1354470298,-1971361144,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,-573419540]⟩,⟨[Yb,QV,Ym,Qp,QA,Qg2,Qk,Qh,Qf,Qi,Qe,Zf,XW,QaL,Z7,Y5],[3,XVA,-1971361144,XVA,1354470298,Qrm,XYJ,QBD,XYJ,3318253176,Qo5,Qo4,Qo3,Qn4,Qo6,257681456]⟩,⟨[Ya,V9,Qyh,Qh,Qf,Qc,Qk,Qp,QV,Qg,Qi,Zf,We5,Qqf,Z7,Vf],[5,247469777,Qc5,Qkz,Qc6,QkL,Qc6,Qc5,Qc5,QkA,Qky,QkB,Qkn,Qko,Qkp,Qk6]⟩,⟨[Ya,Qf,V9,Qh,Qp,Qc,Qk,QV,Qyh,Qg,Qi,Zf,We5,Qce,Z7,Vf],[5,Qc6,444314267,Qkz,Qc5,QkL,Qc6,Qc5,Qc5,QkA,Qky,QkB,Qkn,Qko,Qkp,Qk6]⟩,⟨[Ya,Qf,Wf,Qh,Qp,Qc,Qk,QV,Qyh,Qg,Qi,Zf,Qpb,Qce,Z7,Vf],[5,Qc6,903828587,Qkz,Qc5,QkL,Qc6,Qc5,Qc5,QkA,Qky,QkB,Qkn,Qko,Qkp,Qk6]⟩,⟨[Ya,Qf,Qyh,Qh,Qp,Qc,Qk,QV,Vf,Qi,Qg,Qd,WPy,Qce,Z7,QcY],[5,Qc6,Qc5,Qkz,Qc5,QkL,Qc6,Qc5,Qk6,Qky,QkA,QkB,Qkn,Qko,Qkp,444314267]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Qnu,Qpd,WM,Z7,QsU,Vf],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,711681777,Qhg,Qhh,Qhf,QgW,Qmw]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qof,Qpd,WM,Xf,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhg,Qhh,Qhf,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,WM,Qnu,Xf,QcF,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,Qhh,QeY,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qnu,Qh,Qg,Qs,QlD,Vf,Qpd,WM,Qa,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QeY,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QkK,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,WM,Qnu,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qdz,Z7,Qnu,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qof,Qpd,Qdz,Xf,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhg,Qhh,Qhf,QgW]⟩]
private theorem UE:FQ.allOk 16 Ra=true:=by decide +kernel
private abbrev Rb:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qdz,Qof,Xf,QcF,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,Qhh,QeY,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,Qdz,Qa,Qof,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QkK,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,Qdz,Qof,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,Qpd,Qdz,Z7,Qnu,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhg,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,Qpd,Qdz,Xf,Qof,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhg,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qdz,Qnu,QcF,Xf,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,Qhh,QeY,QeY,Qhf,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,Qdz,Qa,Qog,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QkK,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,Qdz,Qog,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qbk,Z7,Qnu,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,QgW,Qhf,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qbk,Xf,Qof,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,QgW,Qhf,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qpd,Qbk,Xf,Qog,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhg,QgW,Qhf,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qnu,Qh,Qg,Qs,QlD,Vf,Qpd,Qbk,Qa,QnW],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QeY,QkX,Qiv,Qim,Qhf,Qmw,Qhg,QgW,QkK,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,Qnu,Qh,Qg,Qs,QlD,Vf,Qpd,Qbk,Qa,QcF,QnW],[1,Qdg,QlT,QkW,Qhi,Qdg,QeY,QkX,Qiv,Qim,Qhf,Qmw,Qhg,QgW,QkK,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qpd,Qbk,Qnu,QcF,QnW],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhg,QgW,QeY,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Vf,WM,Z7,Qnu,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Qof,Vf,WM,Xf,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,QeY,Qmw,Qhh,Qhf,QgW]⟩]
private theorem Uu:FQ.allOk 16 Rb=true:=by decide +kernel
private abbrev Rc:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QeR,Vf,WM,Qnu,Xf,QcF,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,Qhh,QeY,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qnu,Qh,Qg,Qs,QlD,QeR,Vf,WM,Qa,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QeY,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QkK,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,WM,Qnu,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qdz,Z7,Qnu,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Qof,Vf,Qdz,Xf,QcB],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,QeY,Qmw,Qhh,Qhf,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qdz,Qof,Xf,QcF,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,Qhh,QeY,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,Qdz,Qa,Qof,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QkK,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,Qdz,Qof,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QeR,QcF,Vf,Qdz,Z7,Qnu,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhg,QeY,Qmw,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QeR,QcF,Vf,Qdz,Xf,Qof,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhg,QeY,Qmw,Qhh,Qhf,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qdz,Qof,QcF,Xf,QcB],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,Qhh,QeY,QeY,Qhf,QgW]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,Qdz,Qa,Qog,Qbk],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QkK,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,Qdz,Qog,QcF,Qbk],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,Qhh,QeY,QeY,QgW]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qbk,Z7,Qnu,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,QgW,Qhf,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qbk,Xf,Qof,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,QgW,Qhf,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QeR,Vf,Qbk,Xf,Qog,QnW],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qhg,Qmw,QgW,Qhf,QeY,Qhh]⟩]
private theorem UF:FQ.allOk 16 Rc=true:=by decide +kernel
private abbrev Rd:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,QeR,Vf,Qbk,Qof,QcF,QnW],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qhg,Qmw,QgW,QeY,QeY,Qhh]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,QcB,WM,Z7,Qnu,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,QcB,WM,Xf,Qof,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qg,Qs,Vf,QcF,WM,Xf,QsU,QlE],[1,Qdg,QlT,QkW,QkK,711681777,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhh,Qhf,QgW,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,QcF,Qc,Qk,Qnu,Qh,Qg,Qs,QlD,Vf,Qbk,WM,Qa,QlE],[1,Qdg,QlT,QkW,QeY,Qhi,Qdg,QeY,QkX,Qiv,Qim,Qhf,Qmw,QgW,Qhh,QkK,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qbk,WM,Qnu,QcF,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,QgW,Qhh,QeY,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,QcB,Qdz,Z7,Qnu,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Vf,QcF,QcB,Qdz,Xf,Qof,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qg,Qs,Vf,QcF,Qdz,Xf,QsU,QlE],[1,Qdg,QlT,QkW,QkK,711681777,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QeY,Qhh,Qhf,QgW,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qbk,Qdz,Qof,QcF,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,QgW,Qhh,QeY,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,Qbk,Qdz,Qog,QcF,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,QgW,Qhh,QeY,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,QnW,Qbk,Z7,Qnu,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhh,QgW,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,QnW,Qbk,Xf,Qof,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhh,QgW,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,QnW,Qbk,Xf,Qog,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,Qhh,QgW,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,QlD,Vf,QnW,Qbk,Qog,QcF,QlE],[1,Qdg,QlT,QkW,QkK,Qhi,Qdg,QkX,Qiv,Qim,Qhf,Qmw,Qhh,QgW,QeY,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,WM,Z7,Qnu,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩]
private theorem Ul:FQ.allOk 16 Rd=true:=by decide +kernel
private abbrev Re:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,WM,Xf,Qof,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,WM,Xf,Qog,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,Qdz,Z7,Qnu,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,Qdz,Xf,Qof,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Vf,Qbk,Qdz,Xf,Qog,QlE],[1,Qdg,QlT,QkW,QkK,QeY,Qhi,Qdg,QkX,Qiv,Qim,Qmw,QgW,Qhh,Qhf,QeY,Qhg]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qel,Qk,Qh,Qg,Qs,QlD,QfS,QnW,Qbk,YH,QlE],[1,Qdg,QlT,QkW,QkK,QeY,WN2,Qdg,QkX,Qiv,Qim,Qhf,Qhi,Qhh,QgW,QeY,Qhg]⟩,⟨[Ya,Qf,Qp,Qy,Qel,Qk,Qa,Qh,Qg,Qs,QlD,QfS,QnW,Qbk,YH,QcF,QlE],[1,Qdg,QkW,QlT,WN2,Qdg,QkK,QkX,Qiv,Qim,Qhf,Qhi,Qhh,QgW,QeY,QeY,Qhg]⟩,⟨[Ya,Qf,Qp,Qel,Qk,Qa,Qh,Qg,Qs,QlD,QfS,QnW,Qbk,YH,QcF,Qy,QlE],[1,Qdg,QkW,WN2,Qdg,QkK,QkX,Qiv,Qim,Qhf,Qhi,Qhh,QgW,QeY,QeY,QlT,Qhg]⟩,⟨[Ya,Qaf,Qf,QV,Qp,Qi,Qc,Qk,Qg,Vf,ZB,Qd,XFq,Qce,Xf,QcY],[5,-4860027552,2343967744,1768183872,7951871232,1020307936,QkL,8527655104,QkA,Qk6,Qkz,QkB,Qkn,Qko,Qkp,903828587]⟩,⟨[Ya,Qp,Qf,XM,QV,QBf,Qel,X7,QfS,Qq,Qk,Zf,QET,WM,Qaf,Xf,Qg6],[9,18431703808,7725292768,20591677952,2570546208,Qky,2924623848,57993156034560,510480648,4730520352,7725292768,884905335,Xt5,354320082,-2570546208,107319438,597307559]⟩,⟨[Ya,Qp,XM,Qg,QfS,QRA,Qel,QBf,Qaf,Qs,Zf,QET,WM,Zo,Xf,Qg6],[1,6292660160,8582141504,Qiv,Qhi,4817442688,5475153384,QkX,Q4v,Qim,QgW,Qhg,Qhh,Q4v,Qhf,XkQ]⟩,⟨[Ya,Qa,Qc,Qg,QBf,ZB,Qk,Qr,We2,Qg6,Qaf,Qs,Zf,QET,WM,Xf,QRA],[1,383659808,Qhi,Qiv,141913352,476455384,952910768,4386838624,1336570576,209554911,-476455384,Qim,QgW,Qhg,Qhh,Qhf,238480000]⟩,⟨[Ya,QY,Qq,Qaf,Qa,Qxv,Qel,Qg6,Qg,Qs,Zf,QET,WM,X4,Xf,QfS],[1,1475217472,4817442688,Q4v,7106924032,Qc6,5475153384,XkQ,Qiv,Qim,QgW,Qhg,Qhh,Q4v,Qhf,Qhi]⟩,⟨[Ya,QV,Qaf,Qk,Qf,Qp,Qc,Qh,Vf,Qg,Qi,Qd,QgF,QaJ,Z7,QlV],[5,Qc5,-4860027552,Qc6,Qc6,Qc5,QkL,Qkz,Qk6,QkA,Qky,QkB,Qkn,Qko,Qkp,903828587]⟩,⟨[Ya,Qh,Qs,QeA,Qr,Qel,Qaf,QfS,QA,Qg,Qd,Qhs,QaL,Xf,Va],[3,Xxx,Zjh,ZCq,8595795648,ZMa,4297897824,Whj,2570546208,Zls,QFI,QTZ,QXs,QYh,-1088446275]⟩,⟨[Ya,QY,Qa,Qaf,Qel,Qh,QfS,QA,Qg,Qs,Qd,Qhs,QaL,X4,Xf,Va],[3,-2865265216,ZCq,ZCq,ZMa,WAj,Whj,Qc6,Zls,Zjh,QFI,QTZ,QXs,ZCq,QYh,-1088446275]⟩]
private theorem Up:FQ.allOk 16 Re=true:=by decide +kernel
private abbrev Rf:List FQ.C:=[⟨[Ya,Qs,QeA,Qr,Qel,Qaf,QfS,QA,Qg,Qh,Zf,QtA,Qce,Z7,QbC],[3,Zjh,ZCq,8595795648,ZMa,4297897824,Whj,2570546208,Zls,Xxx,QFI,QTZ,QXs,QYh,Xl4]⟩,⟨[Ya,QY,Qa,Qaf,Qel,Qh,QfS,QA,Qg,Qs,Zf,QtA,Qce,X4,Z7,QbC],[3,-2865265216,ZCq,ZCq,ZMa,WAj,Whj,Qc6,Zls,Zjh,QFI,QTZ,QXs,ZCq,QYh,Xl4]⟩,⟨[Ya,QV,Qaf,Qp,Qbn,QLr,Qk,Qh,Qf,Qg,Qi,Zf,QgF,QaJ,Xf,QHK],[5,Qc5,-4860027552,Qc5,-283600360,903828587,Qc6,Qkz,Qc6,QkA,Qky,QkB,Qkn,Qko,Qkp,-5239101624]⟩,⟨[Ya,Qf,QV,Qbn,Qaf,Qp,Qk,QHK,Qh,Qg,Qi,Qd,QgF,QaJ,Xf,QJj],[5,Qc6,Qc5,-283600360,-4860027552,Qc5,Qc6,-5239101624,Qkz,QkA,Qky,QkB,Qkn,Qko,Qkp,903828587]⟩,⟨[Ya,Qbn,Qp,QHK,QR,QeA,Qr,Qq,X7,Qaf,Zf,QgF,QaJ,QV,Xf,Qg1],[3,-170160216,Xxx,ZMa,Qim,2717905712,16735858640,862799504,WUr,6868444032,QFI,QTZ,QXs,QV9,QYh,Xl4]⟩,⟨[Ya,Qaf,QaV,Qbn,Qf0,Qr,QHK,Qa,QeA,Qg,Qs,Zf,QgF,QaJ,Xf,Qg1],[5,11013031584,4718618816,-283600360,434375136,31463300800,12402141384,868750272,3526218816,32216277897360,2142121840,QkB,Qkn,Qko,Qkp,1814077125]⟩,⟨[Ya,Qbn,Qaf,QHK,QR,QeA,Zh,Qr,Zt,Qg,Qs,Zf,QgF,QaJ,Xf,Qg1],[9,-510480648,20605332096,16661511912,3855819312,8153717136,2130220304,57496740944,862799504,57989300215248,3855819312,884905335,Xt5,354320082,107319438,3265338825]⟩,⟨[Ya,Qr,QHK,Qp,Qq,QeA,Qbn,Qaf,Qg,Qs,Zf,QgF,QaJ,QeS,Xf,Qg1],[3,13736888064,ZMa,Xxx,4718618816,4003178816,-170160216,9438990240,Zls,Zjh,QFI,QTZ,QXs,2570546208,QYh,Xl4]⟩,⟨[Ya,Qbn,Qaf,QHK,QeA,Qh,Qq,QeS,Qr,Qg,Qs,Zf,QgF,QaJ,Xf,Qg1],[3,-170160216,9438990240,ZMa,4003178816,Xxx,5141092416,2570546208,13736888064,Zls,Zjh,QFI,QTZ,QXs,QYh,Xl4]⟩,⟨[Ya,Qaf,Qp,Qbn,QHK,Vg,Qa,Qq,Qg,Qs,Zf,QgF,QaJ,X4,Xf,Qg1],[1,Q4v,1475217472,-56720072,5475153384,Qc6,8582141504,4817442688,Qiv,Qim,QgW,Qhg,Qhh,Q4v,Qhf,362815425]⟩,⟨[Ya,QV,QbI,Qp,QNh,Qaf,Qk,Qh,Qf,Qg,Qi,Zf,QgF,QaJ,Xf,Qwy],[15,14580082656,QkL,14580082656,2711485761,-14580082656,16307434272,9275531040,16307434272,96655260057600,30887516928,1474842225,459514320,590533470,178865730,-15433704512]⟩,⟨[Ya,QPl,QbI,Qp,Qaf,Qwy,Qq,Qa,Qg,Qs,Qd,QgF,QaJ,X4,Xf,Qww],[3,16307434272,Qhi,4425652416,6868444032,16482180224,14452328064,25746424512,Zls,Zjh,QFI,QTZ,QXs,6868444032,QYh,-1088446275]⟩,⟨[Ya,QV,Qaf,Qp,QA,Qg2,Qk,Qh,Qf,Qg,Qi,Zf,QgF,QaJ,Xf,ZR9],[3,1469890792,-1469890792,1469890792,1807657174,Whj,2176892550,WAj,2176892550,WUr,1839126168,QFI,QTZ,QXs,QYh,81049280]⟩,⟨[Yi,Qh,Q53,Qlc,Qc,Qr,Qa,Qg,Qs,Qj1,Yd,Yf,QpN,QqM,Qdz,Qho],[1,ZH0,QrQ,QgO,QGX,Xaq,QgO,QKQ,QIP,QgO,QAW,QAs,QAE,QgO,QAx,-113402244]⟩,⟨[Yc,V9,Qyh,Qh,Qf,Qc,Qk,Qp,QV,Qg,Qi,Zf,XW,Q2m,Xf,Vf],[5,35247788,Qjt,QXv,QrQ,QYI,QrQ,Qjt,Qjt,QYa,QT2,QX5,Q1P,QXw,QYS,Q9i]⟩,⟨[Yc,Qyh,Qq,QR,XY,Vf,Qk,Qr,Qf,Qc,Qs,Qg,Qd,XW,QCw,Xf,Qip],[1,42070168,42070168,42070168,3813344,2177920,98373160,175434632,94559816,QGX,QIP,QKQ,QAW,QAs,QAE,QAx,62868888]⟩]
private theorem UG:FQ.allOk 16 Rf=true:=by decide +kernel
private abbrev Rg:List FQ.C:=[⟨[Yc,QHK,Qf,QV,Qbn,Qp,Qk,Qh,Qyh,Qg,Qi,Qd,XW,QCw,Xf,QcY],[5,-460343906,QrQ,Qjt,-64614290,Qjt,QrQ,QXv,Qjt,QYa,QT2,QX5,Q1P,QXw,QYS,35247788]⟩,⟨[Yc,Qyh,QbI,Qp,QcY,Qf,Qk,QV,Qh,Qg,Qi,Qd,XW,QCw,Xf,Qwy],[15,1208312544,QYI,1208312544,105743364,1687084128,1687084128,1208312544,369180960,9384920678400,2895396672,83000340,162410580,40112970,24593205,-1316417428]⟩,⟨[Yc,QV,QcY,Qh,Qg2,Qyh,Qk,Qf,Qp,Qg,Qi,Qd,XW,QCw,Xf,ZR9],[5,Qjt,35247788,QXv,QYI,Qjt,QrQ,QrQ,Qjt,QYa,QT2,QX5,Q1P,QXw,QYS,Q9i]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Qnu,Wb,QGr,Vf,QsU,QhB],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,184785356,Qtd,Qtl,WoR,Qs3,Qti]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,QhB,Qof,QGr,Vf,QCx,QcB],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qti,168903308,Qtl,WoR,Qtd,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qg,Qs,QhB,QGr,Qnu,Vf,QcF,QcB],[3,QgO,Q4p,QvK,Qjt,Qtd,Qwp,QgO,QHF,Qx0,Qwu,Qti,Qtl,QIK,WoR,QIK,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Quf,QhB,QGr,Qnu,Vf,QcF,Qbk],[3,QgO,Q4p,QvK,Qjt,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qtl,QIK,WoR,QIK,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Qe2,Ql,QhB,Vf,Qnu,QcB],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qtl,Qtd,Qti,WoR,QIK,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Qe2,Qof,QhB,Vf,QCx,QcB],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qtl,168903308,Qti,WoR,Qtd,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qg,Qs,Qe2,QcF,QhB,Vf,QsU,QCx],[3,QgO,Q4p,QvK,Qjt,152303240,Qwp,QgO,QHF,Qx0,Qwu,Qtl,QIK,Qti,WoR,Qs3,Qtd]⟩,⟨[Yc,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Quf,Qe2,QhB,Qof,Vf,QcF,Qbk],[3,QgO,Q4p,QvK,Qjt,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qtl,Qti,QIK,WoR,QIK,Qs3]⟩,⟨[Yc,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qg,Qs,QhB,QcF,QcB,Vf,Qnu,Qk3],[3,QgO,Q4p,QvK,Qjt,Qtd,Qwp,QgO,QHF,Qx0,Qwu,Qti,QIK,Qs3,WoR,QIK,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,X3,Qc,Qk,Qh,Qg,Qs,QhB,QcF,QcB,Vf,Qof,Qk3],[3,QgO,Q4p,QvK,Qjt,Qtd,Qwp,QgO,QHF,Qx0,Qwu,Qti,QIK,Qs3,WoR,QIK,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,Qog,Qc,Qk,Qh,Qg,Qs,QhB,QcF,QCx,Vf,QsU,Qk3],[3,QgO,Q4p,QvK,Qjt,152303240,Qwp,QgO,QHF,Qx0,Qwu,Qti,QIK,Qtd,WoR,Qs3,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,Qc,Qk,Qh,Qg,Qs,Quf,QhB,Qbk,Qog,Vf,QcF,Qk3],[3,QgO,Q4p,QvK,Qjt,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qs3,QIK,WoR,QIK,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Quf,QhB,Qbk,Vf,Qnu,Qk3],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qs3,WoR,QIK,Qtl]⟩]
private theorem UH:FQ.allOk 16 Rg=true:=by decide +kernel
private abbrev Rh:List FQ.C:=[⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Quf,QhB,Qbk,Vf,Qof,Qk3],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qs3,WoR,QIK,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qc,Qk,Qh,Qg,Qs,Quf,QhB,Qbk,Vf,Qog,Qk3],[3,QgO,Q4p,QvK,Qjt,QIK,Qwp,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qs3,WoR,QIK,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qel,Qk,Qh,Qg,Qs,Quf,QhB,Qbk,YH,QfS,Qk3],[3,QgO,Q4p,QvK,Qjt,QIK,WJH,QgO,QHF,Qx0,Qwu,Qtd,Qti,Qs3,QIK,Qwp,Qtl]⟩,⟨[Yc,Qf,Qp,Qy,Qel,Qk,Qa,Qh,Qg,Qs,Quf,QhB,Qbk,YH,QfS,QcF,Qk3],[3,QgO,QvK,Q4p,WJH,QgO,Qjt,QHF,Qx0,Qwu,Qtd,Qti,Qs3,QIK,Qwp,QIK,Qtl]⟩,⟨[Yc,Qp,Qf,XM,QV,QBf,Qel,X7,QfS,Qq,Qk,Zf,XW,Qce,Qaf,Qg6,QlD],[9,1332548992,819224032,1930264448,145908192,QT2,329539638,5630952407040,116305722,743623648,819224032,49800204,97446348,24067782,-145908192,39136142,14755923]⟩,⟨[Yc,Qp,XM,Qg,QfS,QRA,Qel,QBf,Qaf,Qs,Zf,XW,Qce,Zo,Qg6,QlD],[1,Xaq,867860096,QKQ,QGX,537749312,582764870,24612064,QgO,QIP,QAW,QAs,QAE,QgO,XN1,QAx]⟩,⟨[Yc,Qa,QRA,Qg,QLA,ZB,Qk,Qr,We2,Qg6,Qaf,Qs,Zf,XW,Qce,Qc,QlD],[1,92937824,24024000,QKQ,16369144,40981208,81962416,447072608,174900240,23051678,-40981208,QIP,QAW,QAs,QAE,QGX,QAx]⟩,⟨[Yc,QY,Qq,Qaf,Qa,Qxv,Qel,Qg6,Qg,Qs,Zf,XW,Qce,X4,QfS,QlD],[1,73248128,537749312,QgO,794611968,QrQ,582764870,XN1,QKQ,QIP,QAW,QAs,QAE,QgO,QGX,QAx]⟩,⟨[Yc,QV,Qaf,Qk,Qf,Qp,Qc,Qh,QhB,Qg,Qi,Qd,Wb,QaL,Vf,QlV],[5,Qjt,-402770848,QrQ,QrQ,Qjt,QYI,QXv,QYS,QYa,QT2,QX5,Q1P,QXw,Q9i,75360758]⟩,⟨[Yc,QV,Qaf,Qp,Qbn,QLr,Qk,Qh,Qf,Qg,Qi,Zf,XW,QaL,Xf,QHK],[5,Qjt,-402770848,Qjt,-64614290,75360758,QrQ,QXv,QrQ,QYa,QT2,QX5,Q1P,QXw,QYS,-460343906]⟩,⟨[Yc,Qbn,Qo,QHK,QR,QeA,Qr,Qq,X7,Qaf,Zf,XW,QaL,QV,Xf,Qg1],[3,-38768574,134390400,623571858,QIP,281180688,1711402160,Qwu,XqV,770587968,Qs3,Qtd,Qtl,Q1L,Qti,123491958]⟩,⟨[Yc,Qaf,QaK,Qbn,QaV,Qr,QHK,QdA,Qg,Qs,Zf,XW,QaL,Xf,Qg1],[1,128431328,232250592,-12922858,409317984,482566112,325902214,128431328,QKQ,QIP,QAW,QAs,QAE,QAx,Zpg]⟩,⟨[Yc,Qaf,Qf0,Qbn,Vg,Qr,QHK,Qo,Qa,Qg,Qs,Zf,XW,QaL,Xf,Qg1],[1,128431328,128431328,-12922858,177067392,Xaq,325902214,24024000,QgO,QKQ,QIP,QAW,QAs,QAE,QAx,Zpg]⟩,⟨[Yc,Qbn,QHK,Qa,Qr,QeA,QR,Qaf,Zt,Qg,Qs,Zf,XW,QaL,Xf,Qg1],[3,-38768574,623571858,65275568,1902107152,281180688,Qwu,770587968,69114832,Qx0,Qwu,Qs3,Qtd,Qtl,Qti,123491958]⟩,⟨[Yc,Qr,QHK,Qo,Qq,QeA,Qbn,Qaf,Qg,Qs,Zf,XW,QaL,QeS,Xf,Qg1],[1,513725312,XWc,44796800,97272128,118044928,-12922858,ZH0,QKQ,QIP,QAW,QAs,QAE,Q1L,QAx,Zpg]⟩,⟨[Yc,Qbn,Qaf,QHK,QeA,Qa,Qq,QeS,Qr,Qg,Qs,Zf,XW,QaL,Xf,Qg1],[1,-12922858,ZH0,XWc,118044928,44796800,142068928,Q1L,468928512,QKQ,QIP,QAW,QAs,QAE,QAx,Zpg]⟩]
private theorem UI:FQ.allOk 16 Rh=true:=by decide +kernel
private abbrev Rj:List FQ.C:=[⟨[Yc,Qaf,Qp,Qbn,QHK,Vg,Qa,Qq,Qg,Qs,Zf,XW,QaL,X4,Xf,Qg1],[1,QgO,73248128,-12922858,582764870,QrQ,867860096,537749312,QKQ,QIP,QAW,QAs,QAE,QgO,QAx,Zpg]⟩,⟨[Yc,Qaf,QbI,Qr,BF,XM,BG,QR,QNh,Qg,Qs,Zf,XW,QaL,Qh,Xf],[6,-220041532,25845716,3665984640,148266680,1541175936,1761217468,220041532,193320451,3753822363168,145908192,33200136,64964232,16045188,295939064,9837282]⟩,⟨[Yc,QbI,QV,X4,Qp,Qwy,Qaf,Qk,Qf,QY,Qg,Qh,Zf,XW,QaL,Xf,BH],[15,QYI,243180320,-965132224,1208312544,-1316417428,-1208312544,1687084128,1687084128,QT2,9384920678400,369180960,83000340,162410580,40112970,24593205,226082274]⟩,⟨[Yc,Qh,Qwy,Qa,Y3,Qaf,QY,QfS,Qg,Qs,Zf,XW,QaL,X4,Xf,BI],[1,24612064,582764870,QgO,QrQ,QgO,Xaq,QGX,QKQ,QIP,QAW,QAs,QAE,QgO,QAx,Zpg]⟩,⟨[Yc,Qwy,QeA,Qr,QR,Qaf,Qq,Qk,Qww,QfS,Qg,Qs,Qd,Wb,QaL,Xf,Qf],[1,118263686,65728896,435490208,41116832,156069856,41116832,33597600,-24365186,QGX,QKQ,QIP,QAW,QAs,QAE,QAx,33597600]⟩,⟨[Yc,QY,Qwy,Qa,Qaf,QA,Qh,QfS,Qg,Qs,Qd,Wb,QaL,X4,Xf,Qww],[1,-138817728,XWc,69408864,69408864,187453792,24612064,QGX,QKQ,QIP,QAW,QAs,QAE,69408864,QAx,XN1]⟩,⟨[Yc,QV,Qaf,Qp,QA,Qg2,Qk,Qh,Qf,Qg,Qi,Zf,XW,QaL,Xf,QfS],[3,121085296,-121085296,121085296,150721516,35051918,246983916,QHF,246983916,XqV,217347696,Qs3,Qtd,Qtl,Qti,3716656]⟩]
private theorem UR:FQ.allOk 16 Rj=true:=by decide +kernel
private abbrev Rk:List FQ.C:=[⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,QjC,Wb,QGr,Xf,QR2,Qoa],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,747732951,QQL,QNV,QNK,QOU,QYm]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Qkk,QGr,Qcb,Q6D,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,928982001,QNV,QNK,QQL,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QGr,QCx,QsU,QJA],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNV,QQL,QOU,QNK]⟩,⟨[Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qoa,Yj,QGr,QcB,QjC,QJA],[5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QYm,QJ6,QNV,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,QGr,Q6D,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qn4,Qo3,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,QGr,Qbk,QjC,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QNV,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Ql,Qoa,Xf,QjC,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QQL,QYm,QNK,QJ6,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qkk,Qoa,Qcb,Q6D,QcB],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,928982001,QYm,QNK,QQL,QOU]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qe2,YU,Qoa,QCx,QsU,QJA],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QNV,QJ6,QYm,QQL,QOU,QNK]⟩,⟨[Yb,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qi,Qe,Qe2,Yj,Qoa,QcB,Qkk,QJA],[5,Qon,Wdl,Qlp,QQL,QTP,Qon,Qlp,QQp,QP3,QO0,QNV,QJ6,QYm,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qe2,Qoa,Q6D,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,Qn4,486476928,Qo3,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qe2,Qoa,Qbk,Qkk,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QNV,QYm,QOU,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Xf,QjC,Qk3],[5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Yj,QcB,Qcb,Qkk,Qk3],[5,Wdl,Qlp,Qon,QQL,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qi,Qe,Qoa,YU,QJA,QCx,QsU,Qk3],[5,Wdl,Qlp,Qon,403824376,QTP,Qon,QQp,Qlp,QP3,QO0,QYm,QJ6,QNK,QQL,QOU,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Ww,Yj,Qc,Qk,Qh,QV,Qi,Qe,Qoa,Q6D,Qk3,QR2,Yl],[3,979245356,Z29,Z56,1615297504,521439720,Qrm,Z56,QBD,Z29,3661446384,Qo5,486476928,Qo3,Qn4,Qo4,Qo6]⟩]
private theorem Uv:FQ.allOk 17 Rk=true:=by decide +kernel
private abbrev Rl:List FQ.C:=[⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Quf,Qoa,Qbk,Qk3,Qoz,Yl],[5,Qon,Wdl,Qlp,QJ6,QTP,Qon,Qlp,QQp,QP3,QO0,QQL,QYm,QOU,QNV,QJ6,QNK]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Xf,QjC,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,Qoa,Qbk,Qcb,Qkk,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QYm,QOU,QNK,QJ6,QNV]⟩,⟨[Yb,Qy,Qp,Qf,Yj,Qc,Qk,Qh,QV,Qi,Qe,Quf,QJA,Qbk,Qoa,Qoz,Qk3],[5,Wdl,Qlp,Qon,QJ6,QTP,Qon,QQp,Qlp,QP3,QO0,QQL,QNK,QOU,QYm,QJ6,QNV]⟩,⟨[Yb,Qf,Qy,Qp,Yj,Qc,Qk,QV,Qh,Qi,Qe,Ww,Qoa,Q6D,Qk3,QR2,Yl],[3,Z56,979245356,Z29,521439720,Qrm,Z56,Z29,QBD,3661446384,Qo5,1615297504,486476928,Qo3,Qn4,Qo4,Qo6]⟩,⟨[Yb,Qf,Qy,Qp,Qa,Yh,Qh,Qk,QpE,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Yq],[3,QeH,QPY,QA0,QeH,2280664138,QBD,QeH,-473607126,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,Qrm]⟩,⟨[Yb,Xq,YE,Qr,Yv,XQ,Qk,Q6,WK,Qe,YF,QpE,Qf,QCx,Yu,YB,Qq,Yq],[1,227008094,QCN,6249032878,QC0,338757920,17307988,817589890,411260564,QCQ,113682873,-157869042,17307988,QDu,QC8,Qn4,403752770,QzA]⟩,⟨[Yb,Qf,YE,Qp,Yv,Qy,Qk,Qa,Qh,Qt,Qe,YF,QpE,Y6,QCx,Yu,YB,Yq],[3,QeH,Qo4,QA0,Qo6,QPY,QeH,QeH,QBD,Qs8,Qo5,341048619,-473607126,2280664138,Qo3,Qn4,QC3,Qrm]⟩,⟨[Yb,YE,VZ,Qq,Qa,YF,Qy,Qk,Qf,Qt,Qe,Y7,QpE,YV,Q6D,YL,Qh,Yq],[3,Qo4,Qlp,QA0,QA0,265117014,QPY,QeH,QeH,Qs8,Qo5,341048619,-473607126,Qo6,Qo3,Qn4,3737243408,Qrm]⟩,⟨[Yb,Qf,QH7,Qp,Qa,Yh,Qy,Qk,Qh,Qt,Qe,Yu,Yv,QCx,YK,QsU,YB,Zup],[3,QeH,QzA,QA0,QeH,2280664138,QPY,QeH,QBD,Qs8,Qo5,Qn4,Qo6,Qo3,1624520944,Qo4,265117014,-315738084]⟩,⟨[Yb,Xq,YE,Qr,QH7,Yv,Qk,Q6,WK,Qe,YF,XQ,Qf,QCx,Yu,YB,Qq,Zup],[1,227008094,QCN,6249032878,52623014,QC0,17307988,817589890,411260564,QCQ,113682873,338757920,17307988,QDu,QC8,Qn4,403752770,-105246028]⟩,⟨[Yb,Qf,YE,Qp,QH7,Yv,Qk,Qa,Qh,Qt,Qe,YF,Qy,Y6,QCx,Yu,YB,Zup],[3,QeH,Qo4,QA0,QzA,Qo6,QeH,QeH,QBD,Qs8,Qo5,341048619,QPY,2280664138,Qo3,Qn4,QC3,-315738084]⟩,⟨[Yb,YE,VZ,Qq,Qa,YF,YV,Qk,Qf,Qt,Qe,Y7,Qy,QH7,Q6D,YL,Qh,Zup],[3,Qo4,Qlp,QA0,QA0,265117014,Qo6,QeH,QeH,Qs8,Qo5,341048619,QPY,QzA,Qo3,Qn4,3737243408,-315738084]⟩,⟨[Yb,Qf,Qy,Qp,Qg2,Yh,Qk,Qh,Qt,Qe,Yu,Yv,QCx,Ww,QsU,YB,Q6],[3,QeH,QPY,1842520416,Qrm,656143194,QeH,864856440,Qs8,Qo5,Qn4,Qo6,Qo3,2872386968,Qo4,265117014,376654920]⟩,⟨[Yb,Ye,QkO,BK,QPe,Qq,Qo,QL,Qr,BL,Qe,Qd,XW,WM,Vo,BM,Va],[3,Qrm,648957564,7487196144,XAK,ZBL,388943936,ZBL,17570222544,648957564,Qo5,Qo4,Qo3,Qn4,Qo6,2928370424,XNg]⟩,⟨[Yb,Ym,Qo,Qr,Qan,QPe,Ye,Qa,QwN,YM,Qe,Qd,XW,WM,Vo,Qf0,Va],[1,1247866024,451439632,X7a,2113142776,3566209950,QzA,QeH,432638376,432638376,QCQ,QCN,QDu,QC8,QC0,1247866024,ZWO]⟩]
private theorem UJ:FQ.allOk 17 Rl=true:=by decide +kernel
private abbrev Rm:List FQ.C:=[⟨[Yb,Ym,Ye,QR,QPe,Qh,Zt,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Qr,Va],[3,7487196144,Qrm,ZBL,XAK,260013628,648957564,2928370424,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,20815010364,XNg]⟩,⟨[Yb,Qa,QeS,Ym,Qq,QPe,YD,Ye,Qr,QwN,YM,Qe,Qd,XW,WM,Vo,Va],[3,388943936,Qs8,Zh1,5580604448,XAK,4226285552,Qrm,14585448352,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩,⟨[Yb,Qa,Ye,Qr,Ym,QPe,Qq,QeS,YD,QwN,YM,Qe,Qd,XW,WM,Vo,Va],[3,388943936,Qrm,14585448352,Zh1,XAK,5580604448,Qs8,4226285552,ZBL,ZBL,Qo5,Qo4,Qo3,Qn4,Qo6,XNg]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QjC,Qpd,WM,Z7,QR2,Vf],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,ZNT,Qkn,Qko,Qkp,QkB,Qk6]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qkk,Qpd,WM,Xf,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,Vf,Yo,Qpd,WM,Xf,QsU],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,Vf,Qd7,Qpd,WM,QjC,Xf,QcB],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qe9,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,Vf,Qpd,WM,QjC,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qpd,WM,QjC,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qpd,Qdz,Z7,QjC,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qkn,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qkk,Qpd,Qdz,Xf,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,Vf,Yo,Qpd,Qdz,Xf,QsU],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,Vf,Qd7,Qpd,Qdz,Qkk,Xf,QcB],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qe9,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,Vf,Qpd,Qdz,Qkk,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qpd,Qdz,Qkk,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,Qpd,Qdz,Z7,QjC,QcB],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,Qe9,QkB]⟩]
private theorem Uw:FQ.allOk 17 Rm=true:=by decide +kernel
private abbrev Rn:List FQ.C:=[⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,Qpd,Qdz,Xf,Qkk,QcB],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qog,Qc,Qk,QL,Qh,Qg,Qi,Vf,Yo,Qpd,Qdz,QsU,Xf],[5,Qc6,QlR,Qc5,ZNT,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qk6,Qe9,Qkn,Qko,QkB,Qkp]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,Vf,Qd7,Qpd,Qdz,QjC,Xf,QcB],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qk6,Qe9,Qkn,Qko,Qe9,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,Vf,Qpd,Qdz,Qoz,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qpd,Qdz,Qoz,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qkn,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qpd,Qbk,Z7,QjC,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qkn,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qpd,Qbk,Xf,Qkk,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qkn,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qpd,Qbk,Xf,Qoz,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qkn,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,Vf,Qpd,Qbk,QjC,Qd7,QnW],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qk6,Qkn,QkB,Qe9,Qe9,Qko]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qpd,Qbk,QjC,Qd7,QnW],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qkn,QkB,Qe9,Qe9,Qko]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qpd,Qbk,QjC,QnW],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qkn,QkB,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Vf,WM,Z7,QjC,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qk6,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Qkk,Vf,WM,Xf,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,QeR,Yo,Vf,WM,Xf,QsU],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,QeR,Qd7,Vf,WM,QjC,Xf,QcB],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qe9,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,QeR,Vf,WM,QjC,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,Qe9,QkB]⟩]
private theorem Ux:FQ.allOk 17 Rn=true:=by decide +kernel
private abbrev Ro:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,QeR,Vf,WM,QjC,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Vf,Qdz,Z7,QjC,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qk6,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Qkk,Vf,Qdz,Xf,QcB],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,QeR,Yo,Vf,Qdz,Xf,QsU],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qc,Qk,QV,Qh,Qg,Qi,QeR,Qd7,Vf,Qdz,Qkk,Xf,QcB],[5,Qc6,QlR,Qc5,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qe9,Qkp,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,QeR,Vf,Qdz,Qkk,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,QeR,Vf,Qdz,Qkk,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QeR,Qd7,Vf,Qdz,Z7,QjC,QcB],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QeR,Qd7,Vf,Qdz,Xf,Qkk,QcB],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qe9,Qk6,Qko,Qkp,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qog,Qc,Qk,QL,Qh,Qg,Qi,QeR,Yo,Vf,Qdz,QsU,Xf],[5,Qc6,QlR,Qc5,ZNT,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkn,Qe9,Qk6,Qko,QkB,Qkp]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,QeR,Vf,Qdz,Qoz,Qd7,Qbk],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,Qe9,QkB]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,QeR,Vf,Qdz,Qoz,Qbk],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qkn,Qk6,Qko,Qe9,QkB]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Vf,Qbk,Z7,QjC,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qk6,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Vf,Qbk,Xf,Qkk,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qk6,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QeR,Vf,Qbk,Xf,Qoz,QnW],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkn,Qk6,QkB,Qkp,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Ww,Qd7,Qel,Qk,Qh,QV,Qg,Qi,QlD,QeR,QfS,QR2,QnW],[3,XOV,W4v,WVy,2893571252,QFI,328824528,WVy,WAj,W4v,WUr,X9M,QYh,QTZ,Whj,QFI,QXs]⟩]
private theorem Us:FQ.allOk 17 Ro=true:=by decide +kernel
private abbrev Rp:List FQ.C:=[⟨[Ya,Qf,Qy,Qp,Qd7,Qel,Qk,QV,Qh,Qg,Qi,QlD,QeR,QfS,QR2,Ww,QnW],[3,WVy,XOV,W4v,QFI,328824528,WVy,W4v,WAj,WUr,X9M,QYh,QTZ,Whj,QFI,2893571252,QXs]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,QeR,Vf,Qbk,Qkk,QnW],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qkn,Qk6,QkB,Qe9,Qko]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,QcB,WM,Z7,QjC,QlE],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,QcB,WM,Xf,Qkk,QlE],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,Vf,Yo,WM,Xf,QsU,QlE],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qko,Qkp,QkB,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,QlD,Vf,Qbk,WM,QjC,Qd7,QlE],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qkp,Qk6,QkB,Qko,Qe9,Qe9,Qkn]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qbk,WM,QjC,QlE],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,QkB,Qko,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,QcB,Qdz,Z7,QjC,QlE],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qd7,QcB,Qdz,Xf,Qkk,QlE],[5,QlR,Qc5,Qc6,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,Vf,Yo,Qdz,Xf,QsU,QlE],[5,QlR,Qc5,Qc6,ZNT,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qe9,Qko,Qkp,QkB,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Ww,Qd7,Qel,Qk,Qh,QV,Qg,Qi,QlD,QfS,Qdz,QR2,QlE],[3,XOV,W4v,WVy,2893571252,QFI,328824528,WVy,WAj,W4v,WUr,X9M,QYh,Whj,QXs,QFI,QTZ]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qbk,Qdz,Qkk,QlE],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,QkB,Qko,Qe9,Qkn]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,Qbk,Qdz,Qoz,QlE],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,QkB,Qko,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,QnW,Qbk,Z7,QjC,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qko,QkB,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,QnW,Qbk,Xf,Qkk,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qko,QkB,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,QnW,Qbk,Xf,Qoz,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,Qko,QkB,Qkp,Qe9,Qkn]⟩]
private theorem Uj:FQ.allOk 17 Rp=true:=by decide +kernel
private abbrev Rq:List FQ.C:=[⟨[Ya,Qy,Qp,Qf,Ww,Qd7,Qel,Qk,Qh,QV,Qg,Qi,QlD,QfS,QnW,QR2,QlE],[3,XOV,W4v,WVy,2893571252,QFI,328824528,WVy,WAj,W4v,WUr,X9M,QYh,Whj,QXs,QFI,QTZ]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qel,Qk,QV,Qh,Qg,Qi,QlD,QfS,QnW,QR2,Ww,QlE],[3,WVy,XOV,W4v,QFI,328824528,WVy,W4v,WAj,WUr,X9M,QYh,Whj,QXs,QFI,2893571252,QTZ]⟩,⟨[Ya,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,QlD,Vf,QnW,Qbk,Qoz,QlE],[5,Qc6,QlR,Qc5,Qe9,QkL,Qc6,Qc5,Qkz,QkA,Qky,Qkp,Qk6,Qko,QkB,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,WM,Z7,QjC,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,WM,Xf,Qkk,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,WM,Xf,Qoz,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,Qdz,Z7,QjC,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,Qdz,Xf,Qkk,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Ya,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Vf,Qbk,Qdz,Xf,Qoz,QlE],[5,QlR,Qc5,Qc6,Qe9,QkL,Qc6,Qkz,Qc5,QkA,Qky,Qk6,QkB,Qko,Qkp,Qe9,Qkn]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QjC,Wb,QGr,Vf,QR2,QhB],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,73025932,Q1P,QXw,Q9i,QX5,QYS]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QhB,Qkk,QGr,Vf,Q6D,QcB],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,QYS,46555852,QXw,Q9i,Q1P,QX5]⟩,⟨[Yc,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,QhB,Yo,QGr,Vf,QsU,QCx],[5,Wif,Qjt,QrQ,18889072,QYI,QrQ,QXv,Qjt,QYa,QT2,QYS,QNI,QXw,Q9i,QX5,Q1P]⟩,⟨[Yc,Qf,Qy,Qp,X3,Qc,Qk,QV,Qh,Qg,Qi,QhB,Qd7,QGr,QjC,Vf,QcB],[5,QrQ,Wif,Qjt,Q1P,QYI,QrQ,Qjt,QXv,QYa,QT2,QYS,QNI,QXw,QNI,Q9i,QX5]⟩,⟨[Yc,Qy,Qp,Qf,Ww,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QhB,QGr,Vf,QR2,Q6D],[3,150643304,ZEW,Zn7,75556288,49082184,Qwp,Zn7,QHF,ZEW,XqV,443078016,Qti,Qtl,146770224,Qs3,Qtd]⟩,⟨[Yc,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,Quf,QhB,QGr,QjC,Vf,Qbk],[5,QrQ,Wif,Qjt,QNI,QYI,QrQ,Qjt,QXv,QYa,QT2,Q1P,QYS,QXw,QNI,Q9i,QX5]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Qe2,Ql,QhB,Vf,QjC,QcB],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,QXw,Q1P,QYS,Q9i,QNI,QX5]⟩]
private theorem Un:FQ.allOk 17 Rq=true:=by decide +kernel
private abbrev Rr:List FQ.C:=[⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Qe2,Qkk,QhB,Vf,Q6D,QcB],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,QXw,46555852,QYS,Q9i,Q1P,QX5]⟩,⟨[Yc,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,Qe2,Yo,QhB,Vf,QsU,QCx],[5,Wif,Qjt,QrQ,18889072,QYI,QrQ,QXv,Qjt,QYa,QT2,QXw,QNI,QYS,Q9i,QX5,Q1P]⟩,⟨[Yc,Qy,Qp,Qf,Ww,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Qe2,QhB,Vf,QR2,Q6D],[3,150643304,ZEW,Zn7,75556288,49082184,Qwp,Zn7,QHF,ZEW,XqV,443078016,Qtl,Qti,146770224,Qs3,Qtd]⟩,⟨[Yc,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,Quf,Qe2,QhB,Qkk,Vf,Qbk],[5,QrQ,Wif,Qjt,QNI,QYI,QrQ,Qjt,QXv,QYa,QT2,Q1P,QXw,QYS,QNI,Q9i,QX5]⟩,⟨[Yc,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qg,Qi,QhB,Qd7,QcB,Vf,QjC,Qk3],[5,Wif,Qjt,QrQ,Q1P,QYI,QrQ,QXv,Qjt,QYa,QT2,QYS,QNI,QX5,Q9i,QNI,QXw]⟩,⟨[Yc,Qy,Qp,Qf,X3,Qc,Qk,Qh,QV,Qg,Qi,QhB,Qd7,QcB,Vf,Qkk,Qk3],[5,Wif,Qjt,QrQ,Q1P,QYI,QrQ,QXv,Qjt,QYa,QT2,QYS,QNI,QX5,Q9i,QNI,QXw]⟩,⟨[Yc,Qy,Qp,Qf,Qog,Qc,Qk,Qh,QL,Qg,Qi,QhB,Yo,QCx,Vf,QsU,Qk3],[5,Wif,Qjt,QrQ,18889072,QYI,QrQ,QXv,Qjt,QYa,QT2,QYS,QNI,Q1P,Q9i,QX5,QXw]⟩,⟨[Yc,Qy,Qp,Qf,Ww,Qd7,Qc,Qk,Qh,QV,Qg,Qi,QhB,Q6D,Vf,QR2,Qk3],[3,150643304,ZEW,Zn7,75556288,49082184,Qwp,Zn7,QHF,ZEW,XqV,443078016,Qti,Qtd,146770224,Qs3,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,Quf,QhB,Qbk,Qoz,Vf,Qk3],[5,QrQ,Wif,Qjt,QNI,QYI,QrQ,Qjt,QXv,QYa,QT2,Q1P,QYS,QX5,QNI,Q9i,QXw]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Quf,QhB,Qbk,Vf,QjC,Qk3],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,Q1P,QYS,QX5,Q9i,QNI,QXw]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Quf,QhB,Qbk,Vf,Qkk,Qk3],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,Q1P,QYS,QX5,Q9i,QNI,QXw]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,Qc,Qk,Qh,QV,Qg,Qi,Quf,QhB,Qbk,Vf,Qoz,Qk3],[5,Wif,Qjt,QrQ,QNI,QYI,QrQ,QXv,Qjt,QYa,QT2,Q1P,QYS,QX5,Q9i,QNI,QXw]⟩,⟨[Yc,Qf,Qy,Qp,Qd7,Qc,Qk,QV,Qh,Qg,Qi,Ww,QhB,Q6D,QR2,Vf,Qk3],[3,Zn7,150643304,ZEW,49082184,Qwp,Zn7,ZEW,QHF,XqV,443078016,75556288,Qti,Qtd,Qs3,146770224,Qtl]⟩,⟨[Yc,Qf,Qy,Qp,Qa,QcF,Qh,Qk,QfS,Qg,Qs,Yu,Ww,QCx,QsU,YG,Qb1,QPo],[3,QgO,Q4p,292599864,146299932,49082184,QHF,QgO,Qwp,Qx0,Qwu,Qtl,256470916,Qtd,Qs3,Qti,24067782,85481190]⟩]
private theorem UL:FQ.allOk 17 Rr=true:=by decide +kernel
private abbrev Rs:List FQ.C:=[⟨[Yb,Qy,Qp,Qf,Yj,QV,Qk,Qh,Ye,Qi,Qe,Q2p,Wb,Q6D,YV,QR2,BO,Yq],[5,Wdl,Qlp,Qon,831028886,Qlp,Qon,QQp,QTP,QP3,QO0,QNV,262543104,81365471,QNK,QOU,441861690,4830735098]⟩,⟨[Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,YL,Ww,Yw,YN,BP,QL,Yq],[1,QzA,446151540,1228346944,Qn4,218714398,1123529880,1123529880,176744676,X2S,1759296024,QCQ,QC8,62346772,QCN,QDu,QC0,874857592,1032726634]⟩,⟨[Yb,Ye,Qy,Qp,Yh,Y8,Qf,Qk,Qa,Qh,Qi,Qe,QCx,Yv,Yw,Q2p,YN,QL,Yq],[7,1105083294,3372447868,8598428608,525086208,1624520944,7989402704,7989402704,1050172416,2896859840,13437314064,942924318,210778102,157154053,735220675,206202122,270693903,Q9S,7603167070]⟩,⟨[Ya,Qf,Qy,Qp,Qa,QcF,Qh,Qk,Qbn,Qg,Qs,YO,Ww,YP,QsU,Qxy,YG,Qb1,QPo],[1,Qdg,QlT,1075853900,537926950,QgW,QkX,Qdg,-56720072,Qiv,Qim,Qhh,1082082234,Qhg,QgW,QTZ,Qhf,78737796,179663204]⟩,⟨[Ya,Qf,QbI,Qp,Qa,QcF,Qy,Qk,Qh,Qg,Qs,YO,Ww,YP,QsU,Qxy,YG,Qb1,Qwy],[3,Q4v,Qhi,X0u,1613780850,QFI,225177588,Q4v,WAj,Zls,Zjh,QXs,3246246702,QTZ,QFI,Xt5,QYh,236213388,-482269540]⟩,⟨[Ya,Qf,Qy,Qp,Qa,Qg2,QcF,Qk,Qh,Qg,Qs,YO,Ww,YP,QsU,Qxy,YG,Qb1,ZR9],[1,Qdg,QlT,1075853900,537926950,Qhi,QgW,Qdg,QkX,Qiv,Qim,Qhh,1082082234,Qhg,QgW,QTZ,Qhf,78737796,122943132]⟩,⟨[Yc,Qy,Qp,Qf,Qd7,QV,Qk,Qh,QfS,Qg,Qi,Q2p,Wb,Q6D,QR2,Y9,QEX,QPo],[5,Wif,Qjt,QrQ,60579742,Qjt,QrQ,QXv,QYI,QYa,QT2,QXw,21223898,32912962,QX5,QYS,40112970,460343906]⟩,⟨[Yc,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,YL,Ww,YN,QL,YQ,Yw,QPo],[3,Qwp,150643304,292599864,24067782,49082184,Zn7,Zn7,48135564,QHF,XqV,443078016,Qtl,27420724,Qtd,ZEW,Qti,Qs3,281809926]⟩,⟨[Yc,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,QCx,Yw,Q2p,QL,YG,YN,QPo],[7,90460006,388062008,682733016,42447796,128235458,770326808,770326808,84895592,172284448,4379629649920,1198373048,42447796,38733492,18719386,512941832,11476829,33343808,712397942]⟩]
private theorem UO:FQ.allOk 18 Rs=true:=by decide +kernel
private abbrev Ru:List FQ.C:=[⟨[Ya,Qy,Qp,Qf,Qd7,QV,Qk,Qh,QfS,Qg,Qi,YW,Qd,YR,QR2,BQ,Y9,QEX,QPo],[5,QlR,Qc5,Qc6,361803588,Qc5,Qc6,Qkz,QkL,QkA,Qky,Qko,129810487,Qkn,361803588,459514320,Qkp,393688980,5239101624]⟩,⟨[Ya,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,VaU,Ww,Yw,BR,QL,YQ,ZSb,QPo],[3,Whj,1641662476,X0u,Xt5,QFI,2997723788,2997723788,551417184,WAj,WUr,3803635788,QTZ,767398148,QFI,QXs,2124727332,QYh,236213388,2663716944]⟩,⟨[Ya,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,Jb,Yw,Ww,YR,QL,YQ,ZSb,QPo],[3,Whj,1746983020,X0u,236213388,QFI,3050384060,3050384060,472426776,WAj,WUr,4277578236,QXs,QFI,583087196,QTZ,2282708148,QYh,Xt5,2821697760]⟩,⟨[Ya,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,Jb,Ww,YR,BS,QL,YQ,Yw,QPo],[3,Whj,XOV,X0u,236213388,QFI,WVy,WVy,1023843960,WAj,WUr,X9M,QXs,1869727292,QTZ,Xt5,W4v,QYh,QFI,1718863392]⟩,⟨[Ya,QfS,Qy,Qp,QcF,Qii,Qf,Qk,Qa,Qh,Qg,Qi,Yw,YR,YW,ZSb,QL,YG,QsU,QPo],[7,397040504,4853743308,7530977300,259620974,979803303,7506287604,7506287604,519241948,4328581152,45105788026880,13479539060,428638731,214440016,275582286,643320048,6492493404,83470674,259620974,7750135832]⟩,⟨[Ya,QfS,Qy,Qp,Qd7,Qf,Qk,Qa,Qh,Qg,Qi,YP,Ww,QR2,YO,QV,Jc,Qxy,QPo],[3,Whj,1641662476,X0u,531181833,2997723788,2997723788,551417184,WAj,WUr,3803635788,QTZ,767398148,QFI,QXs,2124727332,QYh,Xt5,2663716944]⟩,⟨[Ya,QfS,Qy,Qp,Qd7,Qf,Qk,Qa,Qh,Qg,Qi,YW,QR2,Ww,BT,QV,Jc,Qxy,QPo],[3,Whj,1746983020,X0u,570677037,3050384060,3050384060,472426776,WAj,WUr,4277578236,QXs,QFI,583087196,QTZ,2282708148,QYh,236213388,2821697760]⟩]
private theorem US:FQ.allOk 19 Ru=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem trialCases73aux:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.q.hL
  have f0:=h.cz
  have g1:=h.q.he.2
  have g2:=h.q.hX
  have g3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (Narrow73.zero0 mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;exact jnp14 Uy 0 V erz ezr e8 un f0 a1 a6 b9 l;exact jnp14 Uy 1 V erz ezr e8 un a1 a6 b9 c9 l
  ·rcases (Narrow73.zero1 mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;exact jnp14 Uy 2 erz e8 ezr un f0 e9 g2 a1 O V;exact jnp14 Uy 3 O erz e8 ezr un e9 g2 a1 Q V
  ·rcases (Narrow73.zero2 mix V (by decide)) with ⟨I,O⟩
   ·exact jnp14 Uy 4 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (Narrow73.zero3 mix V (by decide)) with ⟨I,O⟩
   ·exact jnp14 Uy 5 un e8 erz ezr f0 e9 g2 a1 O V
  ·rcases (Narrow73.zero4 mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with F|F;exact jnt6 Ug 0 F h.q.hv.1 kwz ez V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;rcases h.zeros60 with ⟨j,b4⟩|⟨j,b4⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩|⟨j,b4,c2,c8⟩;rcases splitGap53 h.modT (by decide) (0) with a2|a2;exact jnt2 Uk 0 a2 J j;rcases step53 k (0) with a3|a3;rcases step53 r (8) with a8|a8;exact jnp14 Uy 6 F kz e8 D uk a8 f0 e9 O a1 Q V;exact jnp14 Uy 7 J h.so ez a8 e8 h.b0 h.q.hv.1 a3 f0 e9 O a1 Q I;exact jnp14 Uy 8 g3 g1 F e8 D J a3 f0 e9 O a1 Q V;rcases splitGap53 (remAeps73 a) (by decide) (0) with a2|a2;exact jnp16 UC 0 h.so ay F D e8 h.b0 g3 J b4 f0 e9 O a1 Q a2 I;rcases step53 k (0) with a3|a3;rcases step53 r (8) with a8|a8;exact jnp14 Uy 9 F a8 e8 D uk f0 e9 O a1 Q kz V;exact jnp14 Uy 10 h.q.hv.1 h.so ez a8 e8 h.b0 a3 J f0 e9 O a1 Q I;exact jnp14 Uy 11 g3 F e8 a3 D J f0 e9 O a1 Q ez V;exact jnp15 Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact jnp15 Uq 1 b4 g1 h.so e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp15 Uq 0 g1 b4 e8 h.b0 c2 h.so J f0 e9 O a1 Q D V;exact jnp15 Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp15 Uq 2 g1 h.so b4 e8 h.b0 c2 J f0 e9 O a1 Q D V;exact jnp14 Uy 12 g1 F e8 b8 D f0 e9 O a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     rcases h.neg hz with F|⟨F,a4⟩;exact jnp14 Uy 13 F h.so ez g3 e8 h.b0 uv D f0 e9 O a1 Q V;exact jnp14 Uy 14 kz ez a4 g3 e8 uv D f0 e9 O a1 Q V
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with F|F;exact jnt6 Ug 1 h.q.hv.1 kwz ez F V;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;exact jnp14 Uy 15 O h.so F D e8 h.b0 J e9 g2 a1 Q g1 I;exact jnp14 Uz 0 O g1 F e8 b8 D e9 g2 a1 Q um V
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv D
     exact jnp14 Uz 1 O kz ez g3 e8 uv kwz D e9 g2 a1 Q V
   ·exact jnp14 Uz 2 ez kwz e8 g3 kz uk f0 e9 g2 a1 O uv I
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.q.he.2
  have f4:=h.q.hX
  have g0:=h.so
  have g1:=h.q.hv.2
  have g2:=h.q.hL
  have g3:=h.q.hi
  have g4:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases hf with D|D;exact jnp15 Uq 3 h.q.hK D f0 g3 g0 g4 e8 g1 e9 g2 f4 a1 O uv hg;exact jnp16 UC 1 V D f0 g0 g4 e8 g1 av un e9 g2 f4 a1 O hg;rcases hf with D|D;exact jnp15 Uq 4 g0 I f0 g3 g1 g4 e8 D uv e9 g2 f4 a1 Q hg;exact jnp16 UC 2 g0 V f0 g1 g4 e8 av D un e9 g2 f4 a1 Q hg;exact jnt3 Uh 0 V I;exact jnt3 Uh 1 V I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 2 V I;rcases h.far1 hg more V with D|D;rcases hf with F|F;exact jnp15 Uq 5 g0 V g1 g3 g4 e8 f0 F uv e9 g2 D a1 Q hg;exact jnp16 UC 3 g0 V f0 g1 g4 e8 av F un e9 g2 D a1 Q hg;exact jnp15 Uq 6 g0 V g1 g3 gr f0 e8 cm uv e9 g2 f4 a1 Q D;exact jnt3 UT 0 V I;exact jnt3 UT 1 V I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 3 I V;exact jnt3 Uh 4 O V;rcases hf with D|D;exact jnp15 Uq 7 g0 D f0 g3 g4 e8 hg g1 uv e9 O f4 a6 Q V;rcases step53 r (33) with F|F;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact jnp16 UC 4 D ie cm V g0 e8 J her ef av e9 O f4 a6 Q h.q.ha;exact jnt5 Ut 0 b1 D a5 I hg F;rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩;exact jnp15 Uq 8 cm g0 j J e8 ef F e9 O f4 a6 Q um V;rcases splitGap53 h.q.hp (by decide) (16) with a2|a2;exact jnt2 Uk 1 a2 f0 F;exact jnp15 Uq 9 f0 cm ie g3 g0 J e8 a2 uv e9 O f4 a6 Q V;exact jnp16 UC 5 J g0 av a5 g1 e8 f0 D un e9 O f4 a6 Q I;exact jnp16 UC 6 D a5 g1 I g0 e8 av f0 un e9 O f4 a6 Q J;exact jnp16 UC 7 av I f0 a5 D e8 g0 g1 un e9 O f4 a6 Q J;exact jnp15 Uq 10 hw ef ie f0 gr e8 cm g3 uv e9 g2 f4 a6 O I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 5 I V;exact jnt3 Uh 6 O V;exact jnt3 Uh 7 I V;exact jnp15 Uq 11 hw ef ie f0 gr e8 cm uv g3 e9 g2 f4 a6 O V;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 8 I V;exact jnt3 Uh 9 O V;exact jnt3 Uh 10 I V;exact jnp15 Uq 12 hw ef ie f0 gr e8 uv cm g3 e9 g2 f4 a1 O V
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.b0
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn2 B
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu2 with D|D;exact jnp17 Uv 0 hk g0 f0 D g1 f4 e8 av un e9 I hX S O lmu2 hg;exact jnp16 UC 8 f0 hk g0 g2 D g1 f4 e8 uv e9 I hX S O lmu2 hg;rcases nu2 with D|D;exact jnp17 Uv 1 hk g0 f0 D g1 f4 e8 av un e9 hg I S l xmu2 O;exact jnp16 UC 9 f0 hk g0 g2 D g1 f4 e8 uv e9 hg I S l xmu2 O;rcases nu2 with D|D;exact jnp17 Uv 2 hk g0 f0 I g1 f4 e8 av un e9 hg D S xmu2 lmu2 l;rcases nu with F|F;exact jnp17 Uv 3 f0 hk g0 Q g1 f4 av e8 un e9 hg F S O K l;exact jnp16 UC 10 f0 hk g0 g2 Q g1 f4 e8 uv e9 hg S O K F l;rcases nu2 with D|D;exact jnp17 Uv 4 hk g0 f0 rv D g1 f4 e8 av un e9 hg S xmu2 lmu2 Q;rcases nu with F|F;exact jnp17 Uv 5 f0 hk g0 F g1 f4 av e8 un e9 O hg S I K Q;exact jnp16 UC 11 f0 hk g0 g2 g1 f4 e8 uv e9 O hg S I K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu2 with D|D;exact jnp17 Uv 6 hk g0 f0 D g1 f4 e8 av un e9 o a0 hg O I S;exact jnp16 UC 12 f0 hk g0 g2 D g1 f4 e8 uv e9 o a0 hg O I S;rcases nu2 with D|D;exact jnp17 Uv 7 hk g0 f0 D g1 f4 e8 av un e9 o I hg l xmu2 S;exact jnp16 UC 13 f0 hk g0 g2 D g1 f4 e8 uv e9 o I hg l xmu2 S;rcases nu2 with D|D;exact jnp17 Uv 8 hk g0 f0 I g1 f4 e8 av un e9 o D hg xmu2 lmu2 l;rcases nu with F|F;exact jnp17 Uv 9 f0 hk g0 Q g1 f4 av e8 un e9 o F hg S K l;exact jnp16 UC 14 f0 hk g0 g2 Q g1 f4 e8 uv e9 o hg S K F l;rcases nu2 with D|D;exact jnp17 Uv 10 hk g0 f0 rv D g1 f4 e8 av un e9 o hg xmu2 lmu2 Q;rcases nu with F|F;exact jnp17 Uv 11 f0 hk g0 F g1 f4 av e8 un e9 O o hg I K Q;exact jnp16 UC 15 f0 hk g0 g2 g1 f4 e8 uv e9 O o hg I K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu2 with D|D;exact jnp17 Uv 12 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S O I o;exact jnp16 UD 0 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S O I o;rcases nu2 with D|D;exact jnp17 Uv 13 hk g0 f0 a0 g1 f4 e8 av un e9 hg D S l I o;exact jnp16 UD 1 f0 hk g0 g2 a0 g1 f4 e8 uv e9 hg D S l I o;rcases nu2 with D|D;exact jnp17 Uv 14 hk g0 f0 I g1 f4 e8 av un e9 hg D l xmu2 lmu2 o;exact jnp16 UD 2 f0 hk g0 g2 I g1 f4 e8 uv e9 hg D l xmu2 lmu2 o;rcases nu2 with D|D;exact jnp17 Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg xmu2 o lmu2 Q;rcases nu with F|F;exact jnp17 UJ 0 f0 hk g0 F g1 f4 av e8 un e9 O hg I o K Q;exact jnp16 UD 3 f0 hk g0 g2 g1 f4 e8 uv e9 O hg I o K F Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases nu2 with D|D;exact jnp17 UJ 1 hk g0 f0 D g1 f4 e8 av un e9 S hg K O I a0;exact jnp16 UD 4 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K O I a0
    ·rcases nu2 with D|D;exact jnp17 UJ 2 hk g0 f0 D g1 f4 e8 av un e9 S hg K l I a0;exact jnp16 UD 5 f0 hk g0 g2 D g1 f4 e8 uv e9 S hg K l I a0
    ·rcases nu2 with D|D;exact jnp17 UJ 3 hk g0 f0 D g1 f4 e8 av un e9 S l K hg I a0;exact jnp16 UD 6 f0 hk g0 g2 D g1 f4 e8 uv e9 S l K hg I a0
    ·rcases nu2 with D|D
     ·exact jnp17 Uv 15 hk g0 f0 rv D g1 f4 e8 av un e9 hg xmu2 a0 lmu2 Q
     ·rcases nu with F|F
      ·exact jnp17 UJ 4 f0 hk g0 F g1 f4 av e8 un e9 rv hg xmu a0 lmu Q
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·exact jnp15 Uq 13 ie h.q.hs re J B uk ur e9 S cm K a0 h.q.hr Q
       ·have vr:=hv J
        rcases nearDiv53 nuq2 with j|⟨j,b4⟩;exact jnp16 UD 7 f0 hk g0 D B f4 g2 e8 uv e9 S cm K a0 j Q;rcases nearDiv53 nuq with a2|⟨a2,c0⟩;exact jnp16 UD 8 f0 g0 hk B f4 g2 e8 uv e9 S cm K a0 a2 F Q;rcases splitGap53 h.q.hp (by decide) (0) with a3|a3;exact jnt2 Uk 2 vr e8 a3;exact jnp15 Uq 14 a3 ie g2 B f4 f0 uv e9 S cm K a0 hk e8 Q
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with I|I
   ·rcases nu with D|D;exact jnp18 UO 0 hk g0 f0 I av f4 e8 cm un e9 y hX xmu2 y2 lmu2 D B;exact jnp18 UO 1 cm hk g0 D I f0 f4 g2 e8 un e9 y rv lmu2 xmu2 y2 av B
   ·rcases nu with D|D
    ·exact jnp18 UO 2 cm hk g0 I D f0 f4 g2 e8 un e9 xmu2 y2 lmu y xmu av B
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·exact jnt1 UK 0 F B
     ·rcases nearDiv53 nuq2 with J|⟨J,a5⟩
      ·exact jnp17 UJ 5 f0 hk g0 g2 I e8 f4 a4 uv e9 y y2 xmu2 J lmu2 D B
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact jnp17 UJ 6 ur J j y2 h.q.hs f4 re uk e9 a5 a4 f0 xmu2 y D ie B
       ·have vr:=hv j
        rcases nearDiv53 nuq with a2|⟨a2,c0⟩;exact jnp17 UJ 7 f0 J g0 y2 hk f4 g2 e8 uv e9 a5 a4 a2 xmu2 y D B;rcases splitGap53 h.q.hp (by decide) (0) with a3|a3;exact jnt2 Uk 2 vr e8 a3;exact jnp17 UJ 8 J a3 ie g2 c0 hk f4 f0 uv e9 a5 a4 y2 xmu2 y e8 B
     ·rcases nearDiv53 nuq2 with J|⟨J,a5⟩
      ·exact jnp17 UJ 9 f0 a4 g0 g2 I hk f4 e8 uv e9 y y2 xmu2 J lmu2 D F
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact jnp17 UJ 10 ur J j a4 y2 f4 re uk e9 a5 h.q.hs f0 xmu2 y D ie F
       ·have vr:=hv j
        rcases nearDiv53 nuq with a2|⟨a2,c0⟩;exact jnp17 UJ 11 f0 J g0 a4 y2 f4 g2 e8 uv e9 a5 hk a2 xmu2 y D F;rcases splitGap53 h.q.hp (by decide) (0) with a3|a3;exact jnt2 Uk 2 vr e8 a3;exact jnp17 UJ 12 J a3 ie g2 c0 y2 f4 f0 uv e9 a5 hk a4 xmu2 y e8 F
     ·exact jnp17 UJ 13 f0 hk g0 a4 I f4 e8 uv e9 y y2 xmu2 rv lmu2 D re
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.cz
  have f0:=h.so
  have f4:=h.q.he.2
  have g0:=h.q.hv.2
  have g1:=h.q.hX
  have g2:=h.q.hv.1
  have g3:=h.q.hL
  have g4:=h.q.hi
  have g5:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extra:=mainY B
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq e8 g0 g2 f0 g5 K hg
   ·exact jnt8 Uo 1 g2 hw g0 g5 f0 e8 K high.eq hg
   ·rcases (Narrow73.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases step53 r (31) with F|F;exact jnt8 Uo 2 f0 high.eq g2 g5 e8 hg F g0 K;rcases h.uCases with J|⟨J,a5,b3,b1,b8⟩;rcases splitGap53 h.q.hp (by decide) (15) with j|j;exact jnt2 Uk 3 j f4 F;exact jnt7 UQ 0 g2 f0 ie e8 j hw g0 K;exact jnt8 Uo 3 f0 e8 g0 b3 high.eq hg g2 hw K;exact jnt5 Ut 1 s high.eq U hg hw K
   ·rcases (Narrow73.main3 extra K (by decide)) with ⟨I,O⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with D|D;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases splitGap53 h.q.hp (by decide) (13) with J|J;exact jnt9 Ui 0 J high.eq g0 g2 g5 f0 e8 f4 hg K;rcases step53 r (28) with j|j;exact jnt9 Ui 1 g2 high.eq J g5 ie f0 hg j e8 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;rcases step53 k (17) with a3|a3;rcases step53 i (0) with a8|a8;exact jnt6 Ug 2 a8 g2 f0 a3 j e8 K;rcases h.highCash64 high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩;rcases splitGap53 h.modT (by decide) (0) with c7|c7;exact jnt2 Uk 0 c7 a2 b5;rcases step53 k (16) with e0|e0;exact jnt6 Ug 3 g0 e0 g2 e8 j f0 K;exact jnp15 Uq 15 a8 e0 cm B g0 j a2 J e9 g3 g1 S O K;exact jnp16 UD 9 g0 a8 a2 cm j B J high.eq e9 g3 g1 S O b5 K;exact jnt9 Ui 2 g2 high.eq f4 c4 g0 e8 f0 hg D K;exact jnt9 Ui 3 g2 high.eq f0 f4 e8 d0 hg D K;exact jnp16 UD 10 g4 h.q.hc av D la e8 F a3 K high.eq e9 g3 g1 S O f4;exact jnt9 Ui 4 D f0 K g0 e8 g2 d1 hg high.eq f4;exact jnt6 Ug 4 high.eq a4 a9 D hg f4 K;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact jnp16 UD 11 D h.q.he.1 high.eq ie K B e8 F av e9 g3 g1 S O f0 cm;exact jnp16 UD 12 F ie high.eq g4 D B K uv e9 g3 g1 S O a4 cm
   ·rcases (Narrow73.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·exact jnp16 UD 13 av high.eq e8 f0 g0 h.q.hc f4 l un e9 S a0 o hg K
   ·rcases (Narrow73.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with D|D;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases splitGap53 h.q.hp (by decide) (10) with J|J;exact jnt9 Ui 5 g0 g2 J g5 high.eq f4 e8 hg f0 K;rcases step53 k (20) with j|j;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;exact jnp15 UB 0 ie g2 j e8 B f0 cm J a2 e9 g3 S a0 Q K;exact jnt9 Ui 6 f0 high.eq D d1 g0 e8 hg f4 g2 K;rcases h.uCases with a2|⟨a2,c0,d1,d8,d9⟩;rcases step53 r (22) with a3|a3;exact jnt5 Ut 2 hg high.eq j g5 a3 K;exact jnp15 UB 1 K f0 a3 B e8 F cm J a2 e9 g3 S a0 Q;exact jnt6 Ug 5 D high.eq f4 d1 hg j K;exact jnt6 Ug 6 D a4 high.eq a9 f4 hg K;exact jnp15 UB 2 D f0 g4 g0 B e8 ie cm uv e9 g3 S a0 Q K
   ·rcases (Narrow73.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.mains60 high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;rcases h.cash67 with J|⟨J,a5⟩;exact jnt1 UK 1 F J;rcases splitGap53 h.modT (by decide) (0) with j|j;exact jnp17 UJ 14 cm F high.eq B ie h.q.he.1 av D j e9 S g1 a0 Q lm K;rcases splitGap53 h.q.hp (by decide) (10) with a2|a2;exact jnp16 UD 14 h.q.hc av high.w2 g2 g0 lm g5 a2 f4 e9 S g1 a0 Q K;exact jnp16 UD 15 a2 av D ie high.eq B lm g4 cm e9 S g1 a0 Q K;rcases splitGap53 h.q.hp (by decide) (10) with J|J;exact jnp16 UE 0 av g0 a4 J lm h.q.hc hg f4 un e9 S g1 a0 Q K;exact jnp17 UJ 15 high.eq h.q.he.1 D J B cm g4 F ut e9 S g1 a0 Q a4 K;exact jnp17 Uw 0 high.eq cm g5 B f4 a4 lm F ut e9 S g1 a0 Q D K;exact jnp17 Uw 1 g4 a4 high.eq ie B lm cm D F ut e9 S g1 a0 Q K;exact jnp17 Uw 2 g4 cm D high.eq B ie a4 lm F ut e9 S g1 a0 Q K;exact jnp16 UE 1 D g4 high.eq B f4 cm high.w2 uv e9 S g1 a0 Q U K
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩;exact jnt3 Um 0 I K;exact jnt3 Um 1 I K;exact jnt3 Uh 10 I K;exact jnt3 UP 0 I K;exact jnt3 UP 1 I K;exact jnt3 Um 2 I K;exact jnt3 Um 3 I K;exact jnp15 UB 3 g4 f4 ie B cm high.w2 uv e9 g3 g1 y7 O high.w5 K
    ·rcases (Narrow73.main7 extra K (by decide)) with ⟨I,O⟩
     ·exact jnp15 UB 4 ge8 f4 g4 ie B cm high.w2 uv e9 g3 g1 S O high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact jnp16 UE 2 av high.eq g0 a7 high.w2 e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact jnp16 UE 3 av a7 g0 high.w2 high.eq e8 f4 f0 un e9 g3 g1 y y2 B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact jnp16 UE 4 av high.eq g0 high.w2 a7 e8 f4 f0 un e9 g3 g1 y y2 B
theorem trialCases73jpsie:JRules72 .e .psi 32 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.pay.pole.1
  have f0:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (Narrow73.zero0 mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;rcases (Narrow73.zero0 jetCost V (by decide)) with ⟨D,U,W,s⟩|⟨D,U,W,s,b6⟩;exact jnp14 Uz 3 V erz ezr e8 e9 un a1 b9 l s;exact jnp14 Uz 4 V erz ezr e8 e9 un a1 b9 l b6;rcases (Narrow73.zero0 jetCost V (by decide)) with ⟨D,U,W,s⟩|⟨D,U,W,s,b6⟩;exact jnp14 Uz 5 V erz ezr e8 e9 un a1 b9 c9 s;exact jnp14 Uz 6 V erz ezr e8 e9 un a1 b9 c9 b6
  ·rcases (Narrow73.zero1 mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;rcases (Narrow73.zero1 jetCost V (by decide)) with ⟨D,U⟩|⟨D,U,W⟩;exact jnp14 Uz 7 erz e8 ezr e9 un f0 a1 O U V;exact jnp14 Uz 8 erz e8 ezr e9 un f0 a1 O W V;rcases (Narrow73.zero1 jetCost V (by decide)) with ⟨D,U⟩|⟨D,U,W⟩;exact jnp14 Uz 9 erz e8 ezr e9 un f0 a1 Q U V;exact jnp14 Uz 10 erz e8 ezr e9 un f0 a1 Q W V
  ·rcases (Narrow73.zero2 mix V (by decide)) with ⟨I,O⟩
   ·rcases (Narrow73.zero2 jetCost V (by decide)) with ⟨D,U⟩
    ·exact jnp14 Uz 11 ezr e8 erz e9 un f0 a1 O U V
  ·rcases (Narrow73.zero3 mix V (by decide)) with ⟨I,O⟩
   ·rcases (Narrow73.zero3 jetCost V (by decide)) with ⟨D,U⟩
    ·exact jnp14 Uz 12 ezr e8 erz e9 un f0 a1 O U V
  ·rcases (Narrow73.zero4 mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩;exact jnp14 Uz 13 h.so kz kwz ez e8 h.b0 h.q.hi e9 ut f0 a1 Q W V;exact jnp14 Uz 14 h.so kz kwz ez e8 h.b0 h.q.hi e9 ut f0 a1 Q W V;exact jnt3 Um 4 I D;rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩;exact jnp14 Uz 15 h.so kz kwz ez e8 h.b0 h.q.hi e9 ut f0 a1 Q W V;exact jnp14 UA 0 h.so kz kwz ez e8 h.b0 h.q.hi e9 ut f0 a1 Q W V;exact jnt3 Um 4 I D;rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩;exact jnt3 Um 4 D I;exact jnt3 Um 4 D I;exact jnp14 UA 1 ez kwz h.q.he.2 e8 h.q.hi kz e9 ut f0 a1 O U I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have f0:=h.pay.pole.1
  have f4:=h.q.hL
  have g1:=h.q.hc
  have g2:=h.q.hv.2
  have g3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;rcases hf with D|D;exact jnp15 UB 5 g3 D e8 h.q.hK h.so g1 h.b0 g2 f0 ut f4 a1 O jetCost hg;exact jnp16 UE 5 V D e8 h.so g1 h.b0 g2 av f0 un f4 a1 O jetCost hg;rcases hf with D|D;exact jnp15 UB 6 h.so I e8 g3 g2 g1 h.b0 D f0 ut f4 a1 Q jetCost hg;exact jnp16 UE 6 h.so V e8 g2 g1 h.b0 av D f0 un f4 a1 Q jetCost hg;exact jnt3 Uh 0 V I;exact jnt3 Uh 1 V I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 2 V I;rcases hf with D|D;exact jnp15 UB 7 h.so V g2 g3 g1 h.b0 e8 D f0 ut f4 a1 Q jetCost hg;exact jnp16 UE 7 h.so V e8 g2 g1 h.b0 av D f0 un f4 a1 Q jetCost hg;exact jnt3 UT 0 V I;exact jnt3 UT 1 V I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 3 I V;exact jnt3 Uh 4 O V;rcases hf with D|D;exact jnp15 UB 8 h.so D e8 g3 g1 h.b0 hg g2 f0 ut O a6 Q jetCost V;exact jnp16 UE 8 h.so D e8 g2 g1 h.b0 av hg un f0 O a6 Q jetCost I;exact jnp15 UB 9 hw ef ie e8 gr h.b0 cm g3 f0 ut f4 a6 O jetCost I;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 5 I V;exact jnt3 Uh 6 O V;exact jnt3 Uh 7 I V;exact jnp15 UB 10 hw ef ie e8 gr h.b0 ut cm f0 g3 f4 a6 O jetCost V;rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩;exact jnt3 Uh 8 I V;exact jnt3 Uh 9 O V;exact jnt3 Uh 10 I V;exact jnp15 UB 11 hw ef ie e8 gr h.b0 f0 cm g3 ut f4 a1 O jetCost V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.he.2
  have e9:=h.pay.pole.1
  have f0:=h.so
  have f4:=h.b0
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn2 B
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 B
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uw 3 hk g0 f0 F g1 f4 e8 av e9 un D S O U lmu3 hg;exact jnp16 UE 9 f0 hk g0 g2 F g1 f4 e8 e9 ut D S O U lmu3 hg;rcases nu3 with F|F;exact jnp17 Uw 4 hk g0 f0 F g1 f4 e8 av e9 un hg D S O s U;exact jnp16 UE 10 f0 hk g0 g2 F g1 f4 e8 e9 ut hg D S O s U;rcases nu3 with F|F;exact jnp17 Uw 5 hk g0 f0 D g1 f4 e8 av e9 un hg F S O s lmu3;rcases nu2 with J|J;exact jnp17 Uw 6 f0 hk g0 g1 f4 av e8 e9 un hg J S O I s U;exact jnp16 UE 11 f0 hk g0 g2 g1 f4 e8 e9 ut hg S O I s J U;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Uw 7 hk g0 f0 g1 f4 e8 av e9 un W hg S O I J D;exact jnp16 UE 12 f0 hk g0 J g1 f4 I e8 e9 ut W hg S O g2 D;rcases nu2 with J|J;exact jnp17 Uw 8 f0 hk g0 J g1 f4 av e8 e9 un W hg S O I D;exact jnp16 UE 13 f0 hk g0 g2 g1 f4 e8 e9 ut W hg S O I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uw 9 hk g0 f0 F g1 f4 e8 av e9 un hg S l U D O;exact jnp16 UE 14 f0 hk g0 g2 F g1 f4 e8 e9 ut hg S l U D O;rcases nu3 with F|F;exact jnp17 Uw 10 hk g0 f0 F g1 f4 e8 av e9 un hg D S l s O;exact jnp16 UE 15 f0 hk g0 g2 F g1 f4 e8 e9 ut hg D S l s O;rcases nu3 with F|F;exact jnp17 Uw 11 hk g0 f0 D g1 f4 e8 av e9 un hg F S l s lmu3;rcases nu2 with J|J;exact jnp17 Uw 12 f0 hk g0 g1 f4 av e8 e9 un hg J S l I s O;exact jnp16 Uu 0 f0 hk g0 g2 g1 f4 e8 e9 ut hg S l I s J O;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Uw 13 hk g0 f0 g1 f4 e8 av e9 un W hg S l I J D;exact jnp16 Uu 1 f0 hk g0 J g1 f4 e8 e9 ut W hg S l g2 I D;rcases nu2 with J|J;exact jnp17 Uw 14 f0 hk g0 J g1 f4 av e8 e9 un W hg S l I D;exact jnp16 Uu 2 f0 hk g0 g2 g1 f4 e8 e9 ut W hg S l I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uw 15 hk g0 f0 g1 f4 e8 av e9 un hg F S l U D O;exact jnp16 Uu 3 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l U D O;rcases nu3 with F|F;exact jnp17 Ux 0 hk g0 f0 g1 f4 e8 av e9 un hg F S l s D O;exact jnp16 Uu 4 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l s D O;rcases nu3 with F|F;exact jnp17 Uw 11 hk g0 f0 D g1 f4 e8 av e9 un hg F S l s lmu3;rcases nu2 with J|J;exact jnp17 Ux 1 f0 hk g0 I g1 f4 av e8 e9 un hg J S l lmu2 s;rcases nu with j|j;exact jnp17 Ux 2 f0 hk g0 g1 f4 av e8 e9 un hg j S l K s O;exact jnp16 Uu 5 f0 hk g0 g2 g1 f4 e8 e9 ut hg S l K j s O;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Ux 3 hk g0 f0 g1 f4 e8 av e9 un W hg S l I J D;exact jnp16 Uu 6 f0 hk g0 J g1 f4 e8 e9 ut W hg S l g2 I D;rcases nu2 with J|J;exact jnp17 Ux 4 f0 hk g0 J g1 f4 av e8 e9 un W hg S l I D;exact jnp16 Uu 7 f0 hk g0 g2 g1 f4 e8 e9 ut W hg S l I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Ux 5 hk g0 f0 F g1 f4 e8 av e9 un hg S I U D Q;exact jnp16 Uu 8 f0 hk g0 g2 F g1 f4 e8 e9 ut hg S I U D Q;rcases nu3 with F|F;exact jnp17 Ux 6 hk g0 f0 F g1 f4 e8 av e9 un hg S I s D Q;exact jnp16 Uu 9 f0 hk g0 g2 F g1 f4 e8 e9 ut hg S I s D Q;rcases nu3 with F|F;exact jnp17 Ux 7 hk g0 f0 F g1 f4 e8 av e9 un hg S I s D Q;exact jnp16 Uu 10 f0 hk g0 g2 F g1 f4 e8 e9 ut hg S I s D Q;rcases nu3 with F|F;rcases nu2 with J|J;rcases nu with j|j;exact jnp17 Ux 8 hk g0 f0 g1 f4 e8 av e9 un W hg S I K j Q;exact jnp16 Uu 11 f0 hk g0 j g1 f4 K e8 e9 ut W hg S I g2 Q;rcases nu with j|j;exact jnp17 Ux 9 f0 hk g0 g1 f4 av e8 e9 un W hg S I K j Q;exact jnp16 Uu 12 f0 hk g0 g1 f4 K e8 e9 ut W hg S I g2 j Q;rcases nu2 with J|J;rcases nu with j|j;exact jnp17 Ux 9 f0 hk g0 g1 f4 av e8 e9 un W hg S I K j Q;exact jnp16 Uu 12 f0 hk g0 g1 f4 K e8 e9 ut W hg S I g2 j Q;rcases nu with j|j;exact jnp17 Ux 10 f0 hk g0 j g1 f4 av e8 e9 un W hg S I K Q;exact jnp16 Uu 13 f0 hk g0 g2 g1 f4 e8 e9 ut W hg S I K j Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Ux 11 hk g0 f0 F g1 f4 e8 av e9 un o hg O U D S;exact jnp16 Uu 14 f0 hk g0 g2 F g1 f4 e8 e9 ut o hg O U D S;rcases nu3 with F|F;exact jnp17 Ux 12 hk g0 f0 F g1 f4 e8 av e9 un o D hg O s S;exact jnp16 Uu 15 f0 hk g0 g2 F g1 f4 e8 e9 ut o D hg O s S;rcases nu3 with F|F;exact jnp17 Ux 13 hk g0 f0 D g1 f4 e8 av e9 un o F hg O s lmu3;rcases nu2 with J|J;exact jnp17 Ux 14 f0 hk g0 g1 f4 av e8 e9 un o J hg O I s S;exact jnp16 UF 0 f0 hk g0 g2 g1 f4 e8 e9 ut o hg O I s J S;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Ux 15 hk g0 f0 g1 f4 e8 av e9 un W o hg O I J D;exact jnp16 UF 1 f0 hk g0 J g1 f4 I e8 e9 ut W o hg O g2 D;rcases nu2 with J|J;exact jnp17 Us 0 f0 hk g0 J g1 f4 av e8 e9 un W o hg O I D;exact jnp16 UF 2 f0 hk g0 g2 g1 f4 e8 e9 ut W o hg O I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Us 1 hk g0 f0 F g1 f4 e8 av e9 un o hg l U D S;exact jnp16 UF 3 f0 hk g0 g2 F g1 f4 e8 e9 ut o hg l U D S;rcases nu3 with F|F;exact jnp17 Us 2 hk g0 f0 F g1 f4 e8 av e9 un o D hg l s S;exact jnp16 UF 4 f0 hk g0 g2 F g1 f4 e8 e9 ut o D hg l s S;rcases nu3 with F|F;exact jnp17 Us 3 hk g0 f0 D g1 f4 e8 av e9 un o F hg l s lmu3;rcases nu2 with J|J;exact jnp17 Us 4 f0 hk g0 g1 f4 av e8 e9 un o J hg l I s S;exact jnp16 UF 5 f0 hk g0 g2 g1 f4 e8 e9 ut o hg l I s J S;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Us 5 hk g0 f0 g1 f4 e8 av e9 un W o hg l I J D;exact jnp16 UF 6 f0 hk g0 J g1 f4 e8 e9 ut W o hg l g2 I D;rcases nu2 with J|J;exact jnp17 Us 6 f0 hk g0 J g1 f4 av e8 e9 un W o hg l I D;exact jnp16 UF 7 f0 hk g0 g2 g1 f4 e8 e9 ut W o hg l I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Us 7 hk g0 f0 g1 f4 e8 av e9 un o F hg l U D S;exact jnp16 UF 8 f0 hk g0 g2 g1 f4 e8 e9 ut o F hg l U D S;rcases nu3 with F|F;exact jnp17 Us 8 hk g0 f0 g1 f4 e8 av e9 un o F hg l s D S;exact jnp16 UF 9 f0 hk g0 g2 g1 f4 e8 e9 ut o F hg l s D S;rcases nu3 with F|F;exact jnp17 Us 3 hk g0 f0 D g1 f4 e8 av e9 un o F hg l s lmu3;rcases nu2 with J|J;exact jnp17 Us 9 f0 hk g0 I g1 f4 av e8 e9 un o J hg l lmu2 s;rcases nu with j|j;exact jnp17 Us 4 f0 hk g0 g1 f4 av e8 e9 un o j hg l K s S;exact jnp16 UF 10 f0 hk g0 g2 g1 f4 e8 e9 ut o hg l K j s S;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Us 10 hk g0 f0 g1 f4 e8 av e9 un W o hg l I J D;exact jnp16 UF 11 f0 hk g0 J g1 f4 e8 e9 ut W o hg l g2 I D;rcases nu2 with J|J;exact jnp17 Us 11 f0 hk g0 J g1 f4 av e8 e9 un W o hg l I D;exact jnp16 UF 12 f0 hk g0 g2 g1 f4 e8 e9 ut W o hg l I J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Us 12 hk g0 f0 F g1 f4 e8 av e9 un o hg I U D Q;exact jnp16 UF 13 f0 hk g0 g2 F g1 f4 e8 e9 ut o hg I U D Q;rcases nu3 with F|F;exact jnp17 Us 13 hk g0 f0 F g1 f4 e8 av e9 un o hg I s D Q;exact jnp16 UF 14 f0 hk g0 g2 F g1 f4 e8 e9 ut o hg I s D Q;rcases nu3 with F|F;exact jnp17 Us 14 hk g0 f0 F g1 f4 e8 av e9 un o hg I s D Q;exact jnp16 UF 15 f0 hk g0 g2 F g1 f4 e8 e9 ut o hg I s D Q;rcases nu3 with F|F;exact jnp17 Us 15 hk g0 f0 rv F B f4 e8 av e9 un W o cm lmu3 Q;rcases nu2 with J|J;exact jnp17 Uj 0 f0 hk g0 J B f4 av e8 e9 un W o cm lmu2 rv Q;rcases nu with j|j;exact jnp17 Uj 1 f0 hk g0 j g1 f4 av e8 e9 un W o hg I K Q;exact jnp16 Ul 0 f0 hk g0 g2 g1 f4 e8 e9 ut W o hg I K j Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uj 2 hk g0 f0 g1 f4 e8 av e9 un hg F S O U D o;exact jnp16 Ul 1 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S O U D o;rcases nu3 with F|F;exact jnp17 Uj 3 hk g0 f0 g1 f4 e8 av e9 un hg F S O s D o;exact jnp16 Ul 2 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S O s D o;rcases nu3 with F|F;exact jnp17 Uj 4 hk g0 f0 D g1 f4 e8 av e9 un hg F O s lmu3 o;exact jnp16 Ul 3 f0 hk g0 g2 D g1 f4 e8 e9 ut hg F O s lmu3 o;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Uj 5 hk g0 f0 g1 f4 e8 av e9 un W hg D O I J o;exact jnp16 Ul 4 f0 hk g0 J g1 f4 I e8 e9 ut W hg D O g2 o;rcases nu2 with J|J;exact jnp17 Uj 6 f0 hk g0 J g1 f4 av e8 e9 un W hg D O I o;exact jnp16 Ul 5 f0 hk g0 g2 g1 f4 e8 e9 ut W hg D O I J o;rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uj 7 hk g0 f0 g1 f4 e8 av e9 un hg F S l U D o;exact jnp16 Ul 6 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l U D o;rcases nu3 with F|F;exact jnp17 Uj 8 hk g0 f0 g1 f4 e8 av e9 un hg F S l s D o;exact jnp16 Ul 7 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l s D o;rcases nu3 with F|F;exact jnp17 Uj 9 hk g0 f0 D g1 f4 e8 av e9 un hg F l s lmu3 o;exact jnp16 Ul 8 f0 hk g0 g2 D g1 f4 e8 e9 ut hg F l s lmu3 o;rcases nu3 with F|F;exact jnp17 Uj 10 hk g0 f0 rv F B f4 e8 av e9 un W cm l lmu3 o;rcases nu2 with J|J;exact jnp17 Uj 11 f0 hk g0 J g1 f4 av e8 e9 un W hg D l I o;exact jnp16 Ul 9 f0 hk g0 g2 g1 f4 e8 e9 ut W hg D l I J o;rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uj 7 hk g0 f0 g1 f4 e8 av e9 un hg F S l U D o;exact jnp16 Ul 6 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l U D o;rcases nu3 with F|F;exact jnp17 Uj 8 hk g0 f0 g1 f4 e8 av e9 un hg F S l s D o;exact jnp16 Ul 7 f0 hk g0 g2 g1 f4 e8 e9 ut hg F S l s D o;rcases nu3 with F|F;exact jnp17 Uj 9 hk g0 f0 D g1 f4 e8 av e9 un hg F l s lmu3 o;exact jnp16 Ul 8 f0 hk g0 g2 D g1 f4 e8 e9 ut hg F l s lmu3 o;rcases nu3 with F|F;exact jnp17 Uj 10 hk g0 f0 rv F B f4 e8 av e9 un W cm l lmu3 o;rcases nu2 with J|J;exact jnp17 Uj 12 f0 hk g0 J g1 f4 av e8 e9 un W hg D l I o;exact jnp16 Ul 10 f0 hk g0 g2 g1 f4 e8 e9 ut W hg D l I J o;rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Uj 13 hk g0 f0 F g1 f4 e8 av e9 un hg Q I U D o;exact jnp16 Ul 11 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q I U D o;rcases nu3 with F|F;exact jnp17 Uj 14 hk g0 f0 F g1 f4 e8 av e9 un hg Q I s D o;exact jnp16 Ul 12 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q I s D o;rcases nu3 with F|F;exact jnp17 Uj 15 hk g0 f0 F g1 f4 e8 av e9 un hg Q I s D o;exact jnp16 Ul 13 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q I s D o;rcases nu3 with F|F;exact jnp17 Un 0 hk g0 f0 rv F B f4 e8 av e9 un W cm Q lmu3 o;rcases nu2 with J|J;exact jnp17 Un 1 f0 hk g0 J B f4 av e8 e9 un W cm Q lmu2 rv o;rcases nu with j|j;exact jnp17 Un 2 f0 hk g0 j g1 f4 av e8 e9 un W hg Q I K o;exact jnp16 Ul 14 f0 hk g0 g2 g1 f4 e8 e9 ut W hg Q I K j o
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Un 3 hk g0 f0 F g1 f4 e8 av e9 un hg K O U D a0;exact jnp16 Ul 15 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K O U D a0;rcases nu3 with F|F;exact jnp17 Un 4 hk g0 f0 F g1 f4 e8 av e9 un hg K O s D a0;exact jnp16 Up 0 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K O s D a0;rcases nu3 with F|F;exact jnp17 Un 5 hk g0 f0 F g1 f4 e8 av e9 un hg K O s D a0;exact jnp16 Up 1 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K O s D a0;rcases nu3 with F|F;rcases nu2 with J|J;exact jnp17 Uj 5 hk g0 f0 g1 f4 e8 av e9 un W hg K O I J a0;exact jnp16 Ul 4 f0 hk g0 J g1 f4 I e8 e9 ut W hg K O g2 a0;rcases nu2 with J|J;exact jnp17 Uj 6 f0 hk g0 J g1 f4 av e8 e9 un W hg K O I a0;exact jnp16 Ul 5 f0 hk g0 g2 g1 f4 e8 e9 ut W hg K O I J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Un 6 hk g0 f0 F g1 f4 e8 av e9 un hg K l U D a0;exact jnp16 Up 2 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l U D a0;rcases nu3 with F|F;exact jnp17 Un 7 hk g0 f0 F g1 f4 e8 av e9 un hg K l s D a0;exact jnp16 Up 3 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l s D a0;rcases nu3 with F|F;exact jnp17 Un 8 hk g0 f0 F g1 f4 e8 av e9 un hg K l s D a0;exact jnp16 Up 4 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l s D a0;rcases nu3 with F|F;exact jnp17 Uj 10 hk g0 f0 rv F B f4 e8 av e9 un W cm l lmu3 a0;rcases nu2 with J|J;exact jnp17 Uj 11 f0 hk g0 J g1 f4 av e8 e9 un W hg K l I a0;exact jnp16 Ul 9 f0 hk g0 g2 g1 f4 e8 e9 ut W hg K l I J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩;rcases nu3 with F|F;exact jnp17 Un 6 hk g0 f0 F g1 f4 e8 av e9 un hg K l U D a0;exact jnp16 Up 2 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l U D a0;rcases nu3 with F|F;exact jnp17 Un 7 hk g0 f0 F g1 f4 e8 av e9 un hg K l s D a0;exact jnp16 Up 3 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l s D a0;rcases nu3 with F|F;exact jnp17 Un 8 hk g0 f0 F g1 f4 e8 av e9 un hg K l s D a0;exact jnp16 Up 4 f0 hk g0 g2 F g1 f4 e8 e9 ut hg K l s D a0;rcases nu3 with F|F;exact jnp17 Uj 10 hk g0 f0 rv F B f4 e8 av e9 un W cm l lmu3 a0;rcases nu2 with J|J;exact jnp17 Uj 12 f0 hk g0 J g1 f4 av e8 e9 un W hg K l I a0;exact jnp16 Ul 10 f0 hk g0 g2 g1 f4 e8 e9 ut W hg K l I J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F;exact jnp17 Uj 13 hk g0 f0 F g1 f4 e8 av e9 un hg Q K U D a0;exact jnp16 Ul 11 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q K U D a0
     ·rcases nu3 with F|F;exact jnp17 Uj 14 hk g0 f0 F g1 f4 e8 av e9 un hg Q K s D a0;exact jnp16 Ul 12 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q K s D a0
     ·rcases nu3 with F|F;exact jnp17 Uj 15 hk g0 f0 F g1 f4 e8 av e9 un hg Q K s D a0;exact jnp16 Ul 13 f0 hk g0 g2 F g1 f4 e8 e9 ut hg Q K s D a0
     ·rcases nu3 with F|F
      ·exact jnp17 Un 0 hk g0 f0 rv F B f4 e8 av e9 un W cm Q lmu3 a0
      ·rcases nu2 with J|J
       ·exact jnp17 Un 1 f0 hk g0 J B f4 av e8 e9 un W cm Q lmu2 rv a0
       ·rcases nu with j|j
        ·exact jnp17 Un 1 f0 hk g0 j B f4 av e8 e9 un W cm Q lmu rv a0
        ·rcases nearDiv53 nuq3 with a2|⟨a2,c0⟩
         ·exact jnp16 Up 5 f0 hk g0 g2 F B f4 e8 e9 ut W cm Q K a2 a0
         ·rcases h.vCases with a3|⟨a3,c5,d2,d7,e3,e4⟩
          ·exact jnp15 UB 12 re a3 hk B h.q.hK rv e9 ut W cm Q K a0
          ·have vr:=hv a3
           rcases nearDiv53 nuq2 with a8|⟨a8,d3⟩;exact jnp16 Up 6 f0 g0 hk B f4 g2 e8 e9 ut W cm Q K a8 J a0;rcases nearDiv53 nuq with b5|⟨b5,c4⟩;exact jnp16 Up 7 f0 g0 B f4 g2 e8 e9 ut W cm Q K b5 j hk a0;rcases splitGap53 h.q.hp (by decide) (0) with c7|c7;exact jnt2 Uk 2 vr e8 c7;exact jnp15 UB 13 c7 ie g2 B f4 f0 e9 ut W cm Q K hk e8 a0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with I|I;rcases nu2 with D|D;rcases nu with F|F;exact jnp19 US 0 hk g0 f0 I av f4 e8 cm e9 un y2 hL y lmu3 F y3 D B;exact jnp19 US 1 cm hk g0 F I f0 f4 g2 e8 e9 un y rv lmu3 y2 av y3 D B;rcases nu with F|F;exact jnp19 US 2 cm hk g0 D I f0 f4 g2 e8 e9 un y2 lmu3 rv y av y3 F B;exact jnp19 US 3 cm hk g0 D I f0 f4 g2 e8 e9 un y2 rv y F av y3 lmu3 B;rcases nu2 with D|D;rcases nu with F|F;exact jnp19 US 4 cm hk g0 I D f0 f4 g2 e8 e9 un lmu2 y y2 F av y3 lmu3 B;exact jnp19 US 5 cm hk g0 D f0 f4 g2 e8 e9 un y rv lmu2 y2 av y3 F B;rcases nu with F|F;exact jnp19 US 6 cm hk g0 F f0 f4 g2 e8 e9 un y2 lmu rv y av y3 D B;rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;exact jnt1 UK 0 J B;exact jnp18 UO 3 f0 hk g0 g2 I e8 f4 a5 e9 ut y2 rv y lmu3 F y3 D B;exact jnp18 UO 4 f0 a5 g0 g2 I hk f4 e8 e9 ut y2 rv y lmu3 F y3 D J;exact jnp18 UO 5 f0 hk g0 g2 a5 I f4 e8 e9 ut y2 rv y lmu3 F y3 D J
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.pay.pole.1
  have e9:=h.q.hv.2
  have f0:=h.q.he.2
  have f4:=h.b0
  have g0:=h.q.hL
  have g1:=h.so
  have g2:=h.q.hv.1
  have g3:=h.q.ha
  have g4:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extraJ:=mainJ B
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY B
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq f4 e9 g2 g1 g3 K hg
   ·exact jnt8 Uo 1 g2 hw e9 g3 g1 f4 K high.eq hg
   ·rcases (Narrow73.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases (Narrow73.main2 extraJ K (by decide)) with ⟨D,U,W⟩
     ·exact jnp16 Up 8 high.eq g1 av e9 un h.q.hc f4 e8 hg la S a0 Q W K
   ·rcases (Narrow73.main3 extra K (by decide)) with ⟨I,O⟩
    ·rcases (Narrow73.main3 extraJ K (by decide)) with ⟨D,U⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with F|F;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;rcases splitGap53 h.q.hp (by decide) (13) with j|j;exact jnt9 Ui 0 j high.eq e9 g2 g3 g1 f4 f0 hg K;rcases step53 r (28) with a2|a2;exact jnt9 Ui 1 g2 high.eq j g3 ie g1 hg a2 f4 K;rcases step53 k (17) with a3|a3;rcases step53 i (0) with a8|a8;exact jnt6 Ug 2 a8 g2 g1 a3 a2 f4 K;rcases h.highCash64 high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩;exact jnp16 Up 9 e9 g1 a8 av j B b5 cm ie f4 g0 S O high.eq U K;exact jnp16 Up 10 e9 a8 e8 cm a2 B j high.eq ut g0 S O b5 U K;exact jnt9 Ui 2 g2 high.eq f0 c4 e9 f4 g1 hg F K;exact jnt9 Ui 3 g2 high.eq g1 f0 f4 d0 hg F K;exact jnp16 Up 11 g4 h.q.hc e8 j la f4 J a3 K high.eq ut g0 S O U a2;exact jnt6 Ug 4 high.eq a5 b1 F hg f0 K;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact jnp15 UB 14 F h.q.he.1 K B f4 J e8 ut g0 S O g1 U cm;exact jnp16 Up 12 J ie high.eq g4 F B K e8 ut g0 S O a5 U cm
   ·rcases (Narrow73.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·rcases (Narrow73.main4 extraJ K (by decide)) with ⟨D,U,W,s⟩
     ·exact jnp16 Up 13 av high.eq f4 g1 e9 h.q.hc f0 hg e8 un S o l s K
   ·rcases (Narrow73.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases (Narrow73.main5 extraJ K (by decide)) with ⟨D,U,W⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with F|F;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;rcases splitGap53 h.q.hp (by decide) (10) with j|j;exact jnt9 Ui 5 e9 g2 j g3 high.eq f0 f4 hg g1 K;rcases step53 k (20) with a2|a2;exact jnp15 UB 15 ie g2 a2 f4 B g1 cm j e8 ut g0 a0 Q W K;rcases step53 r (22) with a3|a3;exact jnt5 Ut 2 hg high.eq a2 g3 a3 K;exact jnp15 Ur 0 g1 a3 B f4 J cm j e8 ut g0 a0 Q W K;exact jnt6 Ug 6 F a5 high.eq b1 f0 hg K;exact jnp15 Ur 1 F g1 g4 e9 B f4 ie cm e8 ut g0 a0 Q W K
   ·rcases (Narrow73.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases (Narrow73.main6 extraJ K (by decide)) with ⟨D,U,W,_⟩
     ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact jnp16 Up 14 f0 ut lm F B high.eq cm high.w2 e8 S a0 Q W K;exact jnp16 Up 15 F g4 high.eq B f0 cm high.w2 e8 ut S a0 Q a4 W K
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩
     ·exact jnt3 Um 0 I K
     ·exact jnt3 Um 1 I K
     ·exact jnt3 Uh 10 I K
     ·exact jnt3 UP 0 I K
     ·exact jnt3 UP 1 I K
     ·exact jnt3 Um 2 I K
     ·exact jnt3 Um 3 I K
     ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨D,U⟩
      ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact jnp16 UG 0 ut lm F B high.eq cm high.w2 e8 f0 g0 y7 O U K;exact jnp16 UG 1 F g4 high.eq B f0 cm high.w2 e8 ut g0 y7 O a4 U K
    ·rcases (Narrow73.main7 extra K (by decide)) with ⟨I,O⟩
     ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨D,U⟩
      ·exact jnp15 Ur 2 ge8 f0 e9 g4 B cm high.w2 e8 ut g0 S O high.w5 U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 B with I|⟨I,O⟩|I;exact jnp16 UG 2 av high.eq e9 a7 I f4 f0 g1 e8 un g0 y y2 y3 B;exact jnp16 UG 3 g1 av a7 high.eq e9 f4 B f0 e8 un O y y2 y3 I;rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.mains60 high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;exact jnp16 UG 4 a7 e9 B g3 lm D ie F high.eq g0 y y2 av y3 I;rcases splitGap53 h.q.hp (by decide) (20) with J|J;exact jnt6 Ug 7 f0 e9 g3 J B lm g2;rcases step53 r (42) with j|j;exact jnt5 Ut 3 high.eq a4 g3 J j B;exact jnp16 UG 5 high.eq j a7 a4 D B g4 lm e8 ut g0 y y2 y3 I;rcases step53 i (0) with J|J;exact jnp16 UG 6 a7 high.eq B g3 lm J D a4 e8 ut g0 y y2 y3 I;exact jnt3 UN 0 J D f0 a4;exact jnp16 UG 7 D B e9 ie lm a7 high.eq e8 ut g0 y y2 a4 y3 I;exact jnp16 UG 8 a7 high.eq B lm f0 ie a4 D e8 ut g0 y y2 y3 I;rcases h.mains60 high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;exact jnt1 UK 1 F b6;rcases splitGap53 h.q.hp (by decide) (21) with J|J;exact jnt7 UQ 1 D f0 high.w2 e9 J high.eq U B;exact jnp16 UG 9 high.eq e9 a7 B J g4 ie e8 ut g0 y y2 U y3 I;exact jnt6 Ug 8 b2 high.w2 D f0 g4 U;exact jnt6 Ug 9 D a4 ie high.w2 U;exact jnt6 Ug 10 ie a4 D high.w2 U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 B with I|⟨I,O,Q⟩|I;exact jnp16 UG 10 av a7 e9 I high.eq f4 f0 g1 e8 un g0 y y2 y3 B;rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases splitGap53 h.q.hp (by decide) (31) with F|F;exact jnt6 Ug 11 f0 e9 F g3 lm B g2;exact jnp15 Ur 3 B g1 D F f4 cm h.q.he.1 e8 ut O y y2 y3 I;rcases splitGap53 h.q.hp (by decide) (32) with F|F;exact jnt7 UQ 2 F e9 U high.eq D f0 B high.w2;exact jnp16 UG 11 F a7 e9 high.eq B ie g4 e8 ut O y y2 U y3 I;exact jnp15 Ur 4 I B g4 e9 f0 cm high.w2 e8 ut g0 y y2 high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact jnp16 UG 12 av high.eq e9 high.w2 a7 f4 f0 g1 e8 un g0 y y2 y3 B
theorem trialCases73jpsid:JRules72 .d .psi 32 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z∨4*(k-r+w)≤ -3*32∨(4*(k-r+w)= -2*32∧4*32≤yJ)∨(4*(k-r+w)= -32∧2*32≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (Narrow73.zero0 mix V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩
   ·rcases (Narrow73.zero0 jetCost V (by decide)) with ⟨D,U,W,s⟩|⟨D,U,W,s,b6⟩
    ·linarith only[V,erz,ezr,h.q.hc,h.pay.pole.1,un,a1,b9,l,s]
    ·linarith only[V,erz,ezr,h.q.hc,h.pay.pole.1,un,a1,b9,l,b6]
   ·rcases (Narrow73.zero0 jetCost V (by decide)) with ⟨D,U,W,s⟩|⟨D,U,W,s,b6⟩
    ·linarith only[V,erz,ezr,h.q.hc,h.pay.pole.1,un,a1,b9,c9,s]
    ·linarith only[V,erz,ezr,h.q.hc,h.pay.pole.1,un,a1,b9,c9,b6]
  ·rcases (Narrow73.zero1 mix V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩
   ·rcases (Narrow73.zero1 jetCost V (by decide)) with ⟨D,U⟩|⟨D,U,W⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,a1,O,U,V]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,a1,O,W,V]
   ·rcases (Narrow73.zero1 jetCost V (by decide)) with ⟨D,U⟩|⟨D,U,W⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,a1,Q,U,V]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,a1,Q,W,V]
  ·rcases (Narrow73.zero2 mix V (by decide)) with ⟨I,O⟩
   ·rcases (Narrow73.zero2 jetCost V (by decide)) with ⟨D,U⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,a1,O,U,V]
  ·rcases (Narrow73.zero3 mix V (by decide)) with ⟨I,O⟩
   ·rcases (Narrow73.zero3 jetCost V (by decide)) with ⟨D,U⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,a1,O,U,V]
  ·rcases (Narrow73.zero4 mix V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩
    ·rcases cashZ with F|F|⟨F,a4⟩|⟨F,a4⟩|F
     ·rcases splitGap53 h.q.hp (by decide) (3) with J|J
      ·exact jnt6 Ug 0 J h.q.hv.1 kwz ez V
      ·linarith only[h.so,kz,J,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,a1,Q,W,V]
     ·exact jnt3 UN 1 I F
     ·exact jnt3 UN 2 I F
     ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,a1,Q,V,a4]
     ·exact jnt3 UN 3 F V
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,a1,Q,W,V]
    ·exact jnt3 Um 4 I D
   ·rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,a1,Q,W,V]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,a1,Q,W,V]
    ·exact jnt3 Um 4 I D
   ·rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨D,U,W⟩|⟨D,U,W⟩|⟨D,U⟩
    ·exact jnt3 Um 4 D I
    ·exact jnt3 Um 4 D I
    ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,a1,O,U,I]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.q.he.2;have g:=h.b0;have t:=h.so;have x:=h.q.hL;have p0:=h.q.hv.2;have p1:=h.q.hi;have p2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩
  ·rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases hf with D|D
    ·exact _P fun z=>_2 0 z p1 D f h.q.hK t p2 g p0 A ut x a1 O jetCost hg
    ·exact _P fun z=>_7 0 z V D f t p2 g p0 av A un x a1 O jetCost hg
   ·rcases hf with D|D
    ·exact _P fun z=>_2 1 z t I f p1 p0 p2 g D A ut x a1 Q jetCost hg
    ·exact _P fun z=>_7 1 z t V f p0 p2 g av D A un x a1 Q jetCost hg
   ·exact jnt3 Uh 0 V I
   ·exact jnt3 Uh 1 V I
  ·rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·exact jnt3 Uh 2 V I
   ·rcases hf with D|D
    ·exact _P fun z=>_2 2 z t V p0 p1 p2 g f D A ut x a1 Q jetCost hg
    ·rcases step53 r (36) with F|F
     ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
      ·rcases step53 r (34) with j|j
       ·exact jnt8 Uo 4 h.so V h.q.ha h.q.hv.2 h.b0 j D h.q.hv.1 hg
       ·rcases h.bucket hg with a2|⟨a2,c0⟩|⟨a2,c0⟩|⟨a2,c0⟩
        ·rcases step53 i (0) with a3|a3
         ·rcases step53 k (14) with a8|a8
          ·exact jnt6 Ug 12 V a3 j h.so h.b0 h.q.hv.1 a8
          ·exact _P fun z=>_7 2 z cm V f p1 J a2 av D A h.q.ha x a1 Q jetCost a8
         ·rcases step53 k (13) with a8|a8
          ·exact jnt6 Ug 13 h.q.hv.2 V a8 h.so h.b0 h.q.hv.1 j
          ·exact _P fun z=>_2 3 z cm f V a3 ut a2 a8 A J x a1 Q jetCost j
        ·exact jnt2 Uk 4 gr F a2
        ·exact jnt2 Uk 5 gr F a2
        ·exact jnt2 Uk 6 gr F a2
      ·exact jnt5 Ut 4 b1 V F a5 D hg
     ·rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact _P fun z=>_2 4 z cm V j t J g f A ut x a1 Q jetCost F
       ·rcases step53 k (16) with a2|a2
        ·exact jnt3 UN 4 V a2 c8 F
        ·exact _P fun z=>_2 5 z cm V p1 f ie F J a2 A ut x a1 Q jetCost
      ·exact _P fun z=>_7 3 z av V a5 D f g t p0 A un x a1 Q jetCost J
      ·exact _P fun z=>_7 4 z a5 p0 t D V g f av A un x a1 Q jetCost J
      ·exact _P fun z=>_7 5 z V p0 t a5 D g f av A un x a1 Q jetCost J
   ·exact jnt3 UT 0 V I
   ·exact jnt3 UT 1 V I
  ·rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·exact jnt3 Uh 3 I V
   ·exact jnt3 Uh 4 O V
   ·rcases hf with D|D
    ·exact _P fun z=>_2 6 z t D f p1 p2 g hg p0 A ut O a6 Q jetCost V
    ·rcases step53 r (33) with F|F
     ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
      ·exact _P fun z=>_7 6 z D ie cm ef t g J her V ut A O a6 Q jetCost h.q.ha
      ·exact jnt5 Ut 0 b1 D a5 I hg F
     ·rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
      ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
       ·exact _P fun z=>_2 7 z cm t j J g F A ut O a6 Q ef jetCost V
       ·rcases splitGap53 h.q.hp (by decide) (16) with a2|a2
        ·exact jnt2 Uk 1 a2 h.q.he.2 F
        ·exact _P fun z=>_2 8 z f cm ie p1 t J g a2 A ut O a6 Q jetCost V
      ·exact _P fun z=>_7 7 z J t av a5 p0 g f D A un O a6 Q jetCost I
      ·exact _P fun z=>_7 8 z D a5 p0 I t g av f A un O a6 Q jetCost J
      ·exact _P fun z=>_7 9 z av I f a5 D g t p0 A un O a6 Q jetCost J
   ·exact _P fun z=>_2 9 z hw ef ie f gr g cm p1 A ut x a6 O jetCost I
  ·rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·exact jnt3 Uh 5 I V
   ·exact jnt3 Uh 6 O V
   ·exact jnt3 Uh 7 I V
   ·exact _P fun z=>_2 10 z hw ef ie f gr g ut cm A p1 x a6 O jetCost V
  ·rcases costs53 mix hp with ⟨I,O⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·exact jnt3 Uh 8 I V
   ·exact jnt3 Uh 9 O V
   ·exact jnt3 Uh 10 I V
   ·exact _P fun z=>_2 11 z hw ef ie f gr g A cm p1 ut x a1 O jetCost V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.so;have g:=h.b0;have t:=h.q.he.2;have x:=h.q.hv.2;have p0:=h.q.hc;have p1:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn2 B
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 B
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 0 z hk x f F p0 g t av A un D S O hg lmu3 U
      ·exact _P fun z=>_7 10 z f hk x p1 F p0 g t A ut D S O hg lmu3 U
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 1 z hk x f F p0 g t av A un s D S O hg U
      ·exact _P fun z=>_7 11 z f hk x p1 F p0 g t A ut s D S O hg U
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 2 z hk x f D p0 g t av A un s F S O hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 3 z f hk x p0 g av t A un s J S O I hg U
       ·exact _P fun z=>_7 12 z f hk x p1 p0 g t A ut s S O I hg J U
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 4 z hk x f p0 g t av A un W S O I hg J D
       ·exact _P fun z=>_7 13 z f hk x J p0 g I t A ut W S O p1 hg D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 5 z f hk x J p0 g av t A un W S O I hg D
       ·exact _P fun z=>_7 14 z f hk x p1 p0 g t A ut W S O I hg J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 6 z hk x f F p0 g t av A un U S l hg D O
      ·exact _P fun z=>_7 15 z f hk x p1 F p0 g t A ut U S l hg D O
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 7 z hk x f F p0 g t av A un s D S l hg O
      ·exact _P fun z=>_7 16 z f hk x p1 F p0 g t A ut s D S l hg O
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 8 z hk x f D p0 g t av A un s F S l hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 9 z f hk x p0 g av t A un s J S l I hg O
       ·exact _P fun z=>_7 17 z f hk x p1 p0 g t A ut s S l I hg J O
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 10 z hk x f p0 g t av A un W S l I hg J D
       ·exact _P fun z=>_7 18 z f hk x J p0 g t A ut W S l p1 hg I D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 11 z f hk x J p0 g av t A un W S l I hg D
       ·exact _P fun z=>_7 19 z f hk x p1 p0 g t A ut W S l I hg J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 12 z hk x f p0 g t av A un U F S l hg D O
      ·exact _P fun z=>_7 20 z f hk x p1 p0 g t A ut U F S l hg D O
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 13 z hk x f p0 g t av A un s F S l hg D O
      ·exact _P fun z=>_7 21 z f hk x p1 p0 g t A ut s F S l hg D O
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 8 z hk x f D p0 g t av A un s F S l hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 14 z f hk x I p0 g av t A un s J S l lmu2 hg
       ·rcases nu with j|j
        ·exact _P fun z=>_6 15 z f hk x p0 g av t A un s j S l K hg O
        ·exact _P fun z=>_7 22 z f hk x p1 p0 g t A ut s S l K j hg O
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 16 z hk x f p0 g t av A un W S l I hg J D
       ·rcases nu with j|j
        ·exact _P fun z=>_6 17 z f hk x p0 g av t A un W S l K hg j D
        ·exact _P fun z=>_7 23 z f hk x p0 g K t A ut W S l p1 j hg D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 18 z f hk x J p0 g av t A un W S l I hg D
       ·rcases nu with j|j
        ·exact _P fun z=>_6 19 z f hk x j p0 g av t A un W S l K hg D
        ·exact _P fun z=>_7 24 z f hk x p1 p0 g t A ut W S l K j hg D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 20 z hk x f F p0 g t av A un U S I hg D Q
      ·exact _P fun z=>_7 25 z f hk x p1 F p0 g t A ut U S I hg D Q
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 21 z hk x f F p0 g t av A un s S I hg D Q
      ·exact _P fun z=>_7 26 z f hk x p1 F p0 g t A ut s S I hg D Q
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 22 z hk x f F p0 g t av A un s S I hg D Q
      ·exact _P fun z=>_7 27 z f hk x p1 F p0 g t A ut s S I hg D Q
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·rcases nu with j|j
        ·exact _P fun z=>_6 23 z hk x f p0 g t av A un W S I K j hg Q
        ·exact _P fun z=>_7 28 z f hk x j p0 g K t A ut W S I p1 hg Q
       ·rcases nu with j|j
        ·exact _P fun z=>_6 24 z f hk x p0 g av t A un W S I K hg j Q
        ·exact _P fun z=>_7 29 z f hk x p0 g K t A ut W S I p1 j hg Q
      ·rcases nu2 with J|J
       ·rcases nu with j|j
        ·exact _P fun z=>_6 25 z f hk x p0 g av t A un W S I K j hg Q
        ·exact _P fun z=>_7 30 z f hk x p0 g K t A ut W S I p1 hg j Q
       ·rcases nu with j|j
        ·exact _P fun z=>_6 26 z f hk x j p0 g av t A un W S I K hg Q
        ·exact _P fun z=>_7 31 z f hk x p1 p0 g t A ut W S I K j hg Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 27 z hk x f F p0 g t av A un o U O hg D S
      ·exact _P fun z=>_3 0 z f hk x p1 F p0 g t A ut o U O hg D S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 28 z hk x f F p0 g t av A un o D s O hg S
      ·exact _P fun z=>_3 1 z f hk x p1 F p0 g t A ut o D s O hg S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_6 29 z hk x f D p0 g t av A un o F s O hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 30 z f hk x p0 g av t A un o J s O I hg S
       ·exact _P fun z=>_3 2 z f hk x p1 p0 g t A ut o s O I hg J S
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_6 31 z hk x f p0 g t av A un o W O I hg J D
       ·exact _P fun z=>_3 3 z f hk x J p0 g I t A ut o W O p1 hg D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 0 z f hk x J p0 g av t A un o W O I hg D
       ·exact _P fun z=>_3 4 z f hk x p1 p0 g t A ut o W O I hg J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 1 z hk x f F p0 g t av A un o U l hg D S
      ·exact _P fun z=>_3 5 z f hk x p1 F p0 g t A ut o U l hg D S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 2 z hk x f F p0 g t av A un o D s l hg S
      ·exact _P fun z=>_3 6 z f hk x p1 F p0 g t A ut o D s l hg S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 3 z hk x f D p0 g t av A un o F s l hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 4 z f hk x p0 g av t A un o J s l I hg S
       ·exact _P fun z=>_3 7 z f hk x p1 p0 g t A ut o s l I hg J S
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 5 z hk x f p0 g t av A un o W l I hg J D
       ·exact _P fun z=>_3 8 z f hk x J p0 g t A ut o W l p1 hg I D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 6 z f hk x J p0 g av t A un o W l I hg D
       ·exact _P fun z=>_3 9 z f hk x p1 p0 g t A ut o W l I hg J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 7 z hk x f p0 g t av A un o F U l hg D S
      ·exact _P fun z=>_3 10 z f hk x p1 p0 g t A ut o F U l hg D S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 8 z hk x f p0 g t av A un o F s l hg D S
      ·exact _P fun z=>_3 11 z f hk x p1 p0 g t A ut o F s l hg D S
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 3 z hk x f D p0 g t av A un o F s l hg lmu3
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 9 z f hk x I p0 g av t A un o J s l lmu2 hg
       ·rcases nu with j|j
        ·exact _P fun z=>_1 4 z f hk x p0 g av t A un o j s l K hg S
        ·exact _P fun z=>_3 12 z f hk x p1 p0 g t A ut o s l K j hg S
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 10 z hk x f p0 g t av A un o W l I hg J D
       ·exact _P fun z=>_3 13 z f hk x J p0 g t A ut o W l p1 hg I D
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 11 z f hk x J p0 g av t A un o W l I hg D
       ·exact _P fun z=>_3 14 z f hk x p1 p0 g t A ut o W l I hg J D
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 12 z hk x f F p0 g t av A un o U I hg D Q
      ·exact _P fun z=>_3 15 z f hk x p1 F p0 g t A ut o U I hg D Q
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 13 z hk x f F p0 g t av A un o s I hg D Q
      ·exact _P fun z=>_3 16 z f hk x p1 F p0 g t A ut o s I hg D Q
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 14 z hk x f F p0 g t av A un o s I hg D Q
      ·exact _P fun z=>_3 17 z f hk x p1 F p0 g t A ut o s I hg D Q
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 15 z hk x f rv F B g t av A un o W cm lmu3 Q
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 16 z f hk x J B g av t A un rv o W lmu2 cm Q
       ·rcases nu with j|j
        ·exact _P fun z=>_1 17 z f hk x j p0 g av t A un o W I K hg Q
        ·exact _P fun z=>_3 18 z f hk x p1 p0 g t A ut o W I K j hg Q
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 18 z hk x f p0 g t av A un U F S O hg D o
      ·exact _P fun z=>_3 19 z f hk x p1 p0 g t A ut U F S O hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 19 z hk x f p0 g t av A un s F S O hg D o
      ·exact _P fun z=>_3 20 z f hk x p1 p0 g t A ut s F S O hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 20 z hk x f D p0 g t av A un s F O hg lmu3 o
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 21 z f hk x p0 g av t A un s J S O I hg o
       ·exact _P fun z=>_3 21 z f hk x p1 p0 g t A ut s S O I hg J o
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 22 z hk x f p0 g t av A un W D O I hg J o
       ·exact _P fun z=>_3 22 z f hk x J p0 g I t A ut W D O p1 hg o
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 23 z f hk x J p0 g av t A un W D O I hg o
       ·exact _P fun z=>_3 23 z f hk x p1 p0 g t A ut W D O I hg J o
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 24 z hk x f p0 g t av A un U F S l hg D o
      ·exact _P fun z=>_3 24 z f hk x p1 p0 g t A ut U F S l hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 25 z hk x f p0 g t av A un s F S l hg D o
      ·exact _P fun z=>_3 25 z f hk x p1 p0 g t A ut s F S l hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 26 z hk x f D p0 g t av A un s F l hg lmu3 o
      ·exact _P fun z=>_3 26 z f hk x p1 D p0 g t A ut s F l hg lmu3 o
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 27 z hk x f p0 g t av A un W D l I hg J o
       ·exact _P fun z=>_3 27 z f hk x J p0 g t A ut W D l p1 hg I o
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 28 z f hk x J p0 g av t A un W D l I hg o
       ·exact _P fun z=>_3 28 z f hk x p1 p0 g t A ut W D l I hg J o
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 24 z hk x f p0 g t av A un U F S l hg D o
      ·exact _P fun z=>_3 24 z f hk x p1 p0 g t A ut U F S l hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 25 z hk x f p0 g t av A un s F S l hg D o
      ·exact _P fun z=>_3 25 z f hk x p1 p0 g t A ut s F S l hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 26 z hk x f D p0 g t av A un s F l hg lmu3 o
      ·exact _P fun z=>_3 26 z f hk x p1 D p0 g t A ut s F l hg lmu3 o
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 29 z hk x f p0 g t av A un W D l I hg J o
       ·exact _P fun z=>_3 29 z f hk x J p0 g t A ut W D l p1 hg I o
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 30 z f hk x J p0 g av t A un W D l I hg o
       ·exact _P fun z=>_3 30 z f hk x p1 p0 g t A ut W D l I hg J o
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 31 z hk x f F p0 g t av A un U Q I hg D o
      ·exact _P fun z=>_3 31 z f hk x p1 F p0 g t A ut U Q I hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 0 z hk x f F p0 g t av A un s Q I hg D o
      ·exact _P fun z=>_5 0 z f hk x p1 F p0 g t A ut s Q I hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 1 z hk x f F p0 g t av A un s Q I hg D o
      ·exact _P fun z=>_5 1 z f hk x p1 F p0 g t A ut s Q I hg D o
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 2 z hk x f rv F B g t av A un W Q cm lmu3 o
      ·rcases nu2 with J|J
       ·exact _P fun z=>_8 3 z f hk x J B g av t A un rv W Q lmu2 cm o
       ·rcases nu with j|j
        ·exact _P fun z=>_8 4 z f hk x j p0 g av t A un W Q I K hg o
        ·exact _P fun z=>_5 2 z f hk x p1 p0 g t A ut W Q I K j hg o
   ·rcases eqn2 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 5 z hk x f F p0 g t av A un U K O hg D a0
      ·exact _P fun z=>_5 3 z f hk x p1 F p0 g t A ut U K O hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 6 z hk x f F p0 g t av A un s K O hg D a0
      ·exact _P fun z=>_5 4 z f hk x p1 F p0 g t A ut s K O hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 7 z hk x f F p0 g t av A un s K O hg D a0
      ·exact _P fun z=>_5 5 z f hk x p1 F p0 g t A ut s K O hg D a0
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 22 z hk x f p0 g t av A un W K O I hg J a0
       ·exact _P fun z=>_3 22 z f hk x J p0 g I t A ut W K O p1 hg a0
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 23 z f hk x J p0 g av t A un W K O I hg a0
       ·exact _P fun z=>_3 23 z f hk x p1 p0 g t A ut W K O I hg J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 8 z hk x f F p0 g t av A un U K l hg D a0
      ·exact _P fun z=>_5 6 z f hk x p1 F p0 g t A ut U K l hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 9 z hk x f F p0 g t av A un s K l hg D a0
      ·exact _P fun z=>_5 7 z f hk x p1 F p0 g t A ut s K l hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 10 z hk x f F p0 g t av A un s K l hg D a0
      ·exact _P fun z=>_5 8 z f hk x p1 F p0 g t A ut s K l hg D a0
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 27 z hk x f p0 g t av A un W K l I hg J a0
       ·exact _P fun z=>_3 27 z f hk x J p0 g t A ut W K l p1 hg I a0
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 28 z f hk x J p0 g av t A un W K l I hg a0
       ·exact _P fun z=>_3 28 z f hk x p1 p0 g t A ut W K l I hg J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 8 z hk x f F p0 g t av A un U K l hg D a0
      ·exact _P fun z=>_5 6 z f hk x p1 F p0 g t A ut U K l hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 9 z hk x f F p0 g t av A un s K l hg D a0
      ·exact _P fun z=>_5 7 z f hk x p1 F p0 g t A ut s K l hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 10 z hk x f F p0 g t av A un s K l hg D a0
      ·exact _P fun z=>_5 8 z f hk x p1 F p0 g t A ut s K l hg D a0
     ·rcases nu3 with F|F
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 29 z hk x f p0 g t av A un W K l I hg J a0
       ·exact _P fun z=>_3 29 z f hk x J p0 g t A ut W K l p1 hg I a0
      ·rcases nu2 with J|J
       ·exact _P fun z=>_1 30 z f hk x J p0 g av t A un W K l I hg a0
       ·exact _P fun z=>_3 30 z f hk x p1 p0 g t A ut W K l I hg J a0
    ·rcases eqn3 with ⟨D,U⟩|⟨D,U,W,s⟩|⟨D,U,W,s⟩|⟨D,U,W⟩
     ·rcases nu3 with F|F
      ·exact _P fun z=>_1 31 z hk x f F p0 g t av A un U Q K hg D a0
      ·exact _P fun z=>_3 31 z f hk x p1 F p0 g t A ut U Q K hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 0 z hk x f F p0 g t av A un s Q K hg D a0
      ·exact _P fun z=>_5 0 z f hk x p1 F p0 g t A ut s Q K hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 1 z hk x f F p0 g t av A un s Q K hg D a0
      ·exact _P fun z=>_5 1 z f hk x p1 F p0 g t A ut s Q K hg D a0
     ·rcases nu3 with F|F
      ·exact _P fun z=>_8 2 z hk x f rv F B g t av A un W Q cm lmu3 a0
      ·rcases nu2 with J|J
       ·exact _P fun z=>_8 3 z f hk x J B g av t A un rv W Q lmu2 cm a0
       ·rcases nu with j|j
        ·exact _P fun z=>_8 3 z f hk x j B g av t A un rv W Q lmu cm a0
        ·rcases nearDiv53 nuq3 with a2|⟨a2,c0⟩
         ·exact _P fun z=>_5 9 z f hk x p1 F B g t A ut W Q K a2 cm a0
         ·rcases h.vCases with a3|⟨a3,c5,d2,d7,e3,e4⟩
          ·exact _P fun z=>_2 12 z re a3 hk B h.q.hK rv A ut W Q K cm a0
          ·have vr:=hv a3
           rcases nearDiv53 nuq2 with a8|⟨a8,d3⟩
           ·exact _P fun z=>_5 10 z f x hk B g p1 t A ut W Q K a8 cm J a0
           ·rcases nearDiv53 nuq with b5|⟨b5,c4⟩
            ·exact _P fun z=>_5 11 z f x B g p1 t A ut W Q K b5 j cm hk a0
            ·rcases splitGap53 h.q.hp (by decide) (0) with c7|c7
             ·exact jnt2 Uk 2 vr h.q.he.2 c7
             ·exact _P fun z=>_2 13 z c7 ie p1 B g f A ut W Q K hk t cm a0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with I|I
   ·rcases nu2 with D|D
    ·rcases nu with F|F
     ·exact _P fun z=>_10 0 z hk x f I av g t cm A un y2 y hL lmu3 F y3 D B
     ·exact _P fun z=>_10 1 z cm hk x F I f g p1 t A un y rv lmu3 y2 av y3 D B
    ·rcases nu with F|F
     ·exact _P fun z=>_10 2 z cm hk x D I f g p1 t A un y2 lmu3 rv y av y3 F B
     ·exact _P fun z=>_10 3 z cm hk x D I f g p1 t A un y2 rv y F av y3 lmu3 B
   ·rcases nu2 with D|D
    ·rcases nu with F|F
     ·exact _P fun z=>_10 4 z cm hk x I D f g p1 t A un lmu2 y y2 F av y3 lmu3 B
     ·exact _P fun z=>_10 5 z cm hk x D f g p1 t A un y rv lmu2 y2 av y3 F B
    ·rcases nu with F|F
     ·exact _P fun z=>_10 6 z cm hk x F f g p1 t A un y2 lmu rv y av y3 D B
     ·exact _P fun z=>_11 0 z f hk x p1 I t g cm A ut y2 rv y lmu3 F y3 D B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=high.eq;have g:=h.q.he.2;have t:=h.q.hL;have x:=h.q.hv.2;have p0:=high.w2
  have e9:=h.q.hv.1
  have f4:=h.q.hv.2
  have g0:=h.q.ha
  have g1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extraJ:=mainJ B
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY B
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq h.b0 f4 e9 h.so g0 K hg
   ·exact jnt8 Uo 1 e9 hw f4 g0 h.so h.b0 K high.eq hg
   ·rcases (Narrow73.main2 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases (Narrow73.main2 extraJ K (by decide)) with ⟨D,U,W⟩
     ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases step53 r (31) with J|J;exact jnt8 Uo 2 h.so high.eq e9 g0 h.b0 hg J f4 K;rcases splitGap53 h.q.hp (by decide) (15) with j|j;exact jnt2 Uk 3 j g1 J;exact jnt7 UQ 0 e9 h.so ie h.b0 j hw f4 K;exact jnt5 Ut 1 a9 high.eq a4 hg hw K
   ·rcases (Narrow73.main3 extra K (by decide)) with ⟨I,O⟩
    ·rcases (Narrow73.main3 extraJ K (by decide)) with ⟨D,U⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with F|F
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with j|j
        ·exact jnt9 Ui 0 j high.eq f4 e9 g0 h.so h.b0 g1 hg K
        ·rcases step53 r (28) with a2|a2
         ·exact jnt9 Ui 1 e9 high.eq j g0 ie h.so hg a2 h.b0 K
         ·rcases step53 k (17) with a3|a3
          ·rcases step53 i (0) with a8|a8
           ·exact jnt6 Ug 2 a8 e9 h.so a3 a2 h.b0 K
           ·rcases h.highCash64 high with ⟨b5,c4⟩|b5|⟨b5,c4,d0,d6⟩|⟨b5,c4,d0,d6⟩
            ·linarith only[h.q.hv.2,h.so,a8,av,j,B,b5,cm,ie,h.b0,h.q.hL,S,O,high.eq,K,U]
            ·linarith only[h.q.hv.2,a8,h.pay.pole.1,cm,a2,B,j,high.eq,ut,h.q.hL,S,O,b5,K,U]
            ·exact jnt9 Ui 2 e9 high.eq g1 c4 f4 h.b0 h.so hg F K
            ·exact jnt9 Ui 3 e9 high.eq h.so g1 h.b0 d0 hg F K
          ·linarith only[h.q.hi,h.q.hc,h.pay.pole.1,h.q.he.2,la,h.b0,J,a3,K,high.eq,ut,h.q.hL,S,O,a2,U]
       ·exact jnt6 Ug 4 high.eq a5 b1 F hg g1 K
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·linarith only[F,h.q.he.1,K,B,h.b0,J,h.pay.pole.1,ut,h.q.hL,S,O,h.so,cm,U]
       ·linarith only[J,ie,high.eq,h.q.hi,F,B,K,h.pay.pole.1,ut,h.q.hL,S,O,a5,cm,U]
   ·rcases (Narrow73.main4 extra K (by decide)) with ⟨I,O,Q,l⟩
    ·rcases (Narrow73.main4 extraJ K (by decide)) with ⟨D,U,W,s⟩
     ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,s,h.pay.pole.1,un,S,o,l,hg,K]
   ·rcases (Narrow73.main5 extra K (by decide)) with ⟨I,O,Q⟩
    ·rcases (Narrow73.main5 extraJ K (by decide)) with ⟨D,U,W⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with F|F
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with j|j
        ·exact jnt9 Ui 5 f4 e9 j g0 high.eq g1 h.b0 hg h.so K
        ·rcases step53 k (20) with a2|a2
         ·linarith only[ie,h.q.hv.1,a2,h.b0,B,h.so,cm,j,h.pay.pole.1,ut,h.q.hL,a0,Q,W,K]
         ·rcases step53 r (22) with a3|a3
          ·exact jnt5 Ut 2 hg high.eq a2 g0 a3 K
          ·linarith only[h.so,a3,B,h.b0,J,cm,j,h.pay.pole.1,ut,h.q.hL,a0,Q,W,K]
       ·exact jnt6 Ug 6 F a5 high.eq b1 g1 hg K
      ·linarith only[F,h.so,h.q.hi,h.q.hv.2,B,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,a0,Q,W,K]
   ·rcases (Narrow73.main6 extra K (by decide)) with ⟨I,O,Q,_⟩
    ·rcases (Narrow73.main6 extraJ K (by decide)) with ⟨D,U,W,_⟩
     ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩
      ·rcases h.mains60 high with ⟨J,a5⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1,b8⟩|⟨J,a5,b3,b1,b8⟩
       ·linarith only[F,h.q.he.1,h.q.ha,lm,B,ie,high.eq,J,cm,S,a0,Q,av,W,K]
       ·rcases splitGap53 h.q.hp (by decide) (10) with j|j
        ·linarith only[av,h.q.hv.2,a5,j,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,S,a0,Q,W,K]
        ·linarith only[high.eq,h.q.he.1,F,j,B,cm,h.q.hi,h.pay.pole.1,ut,S,a0,Q,a5,W,K]
       ·linarith only[high.eq,cm,h.q.ha,B,h.q.he.2,a5,lm,h.pay.pole.1,ut,S,a0,Q,F,W,K]
       ·linarith only[h.q.hi,a5,high.eq,ie,B,lm,cm,F,h.pay.pole.1,ut,S,a0,Q,W,K]
       ·linarith only[h.q.hi,cm,F,high.eq,B,ie,a5,lm,h.pay.pole.1,ut,S,a0,Q,W,K]
      ·linarith only[F,h.q.hi,high.eq,B,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,S,a0,Q,a4,W,K]
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩
     ·exact jnt3 Um 0 I K
     ·exact jnt3 Um 1 I K
     ·exact jnt3 Uh 10 I K
     ·exact jnt3 UP 0 I K
     ·exact jnt3 UP 1 I K
     ·exact jnt3 Um 2 I K
     ·exact jnt3 Um 3 I K
     ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨D,U⟩
      ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩
       ·linarith only[h.q.hi,lm,high.eq,ie,B,F,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,O,U,K]
       ·linarith only[F,h.q.hi,high.eq,B,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,O,a4,U,K]
    ·rcases (Narrow73.main7 extra K (by decide)) with ⟨I,O⟩
     ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨D,U⟩
      ·linarith only[ge8,ie,h.q.hv.2,h.q.hi,B,cm,high.w2,h.pay.pole.1,ut,h.q.hL,S,O,high.w5,U]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 B with I|⟨I,O⟩|I
   ·exact _P fun z=>_5 12 z av f x a7 I h.b0 g h.so A un t y y2 y3 B
   ·exact _P fun z=>_5 13 z h.so av a7 f x h.b0 B g A un O y y2 y3 I
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·exact _P fun z=>_5 14 z I ie lm a7 f D av B h.q.he.1 A un t y y2 y3
    ·exact _P fun z=>_5 15 z I h.q.hi a7 f g B p0 A ut t y y2 U y3 D
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 B with I|⟨I,O,Q⟩|I
   ·exact _P fun z=>_5 16 z av a7 x I f h.b0 g h.so A un t y y2 y3 B
   ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
    ·exact _P fun z=>_5 17 z B lm D h.q.ha f h.q.he.1 ie cm A ut O y y2 y3 I
    ·exact _P fun z=>_5 18 z D B h.q.hi f p0 g cm A ut O y y2 U y3 I
   ·exact _P fun z=>_2 14 z I B h.q.hi x ie cm p0 A ut t y y2 high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>_5 19 z av f x p0 a7 h.b0 g h.so A un t y y2 y3 B
private theorem geFartrialCases73jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jpsiz:JRules72 .z .psi 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have f:=h.pay.pole.1;have g:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·exact _P fun z=>_9 0 z V erz ezr A f un a1 b9
  ·exact _P fun z=>_9 1 z erz A ezr f un g a1 V
  ·exact _P fun z=>_9 2 z ezr A erz f un g a1 V
  ·exact _P fun z=>_9 3 z ezr A erz f un g a1 V
  ·rcases splitGap53 h.q.hp (by decide) (3) with I|I
   ·exact jnt6 Ug 0 I h.q.hv.1 kwz ez V
   ·rcases h.neg hz with D|⟨D,U⟩
    ·exact _P fun z=>_9 4 z D kz I ez A h.q.hi f ut g a1 V
    ·exact _P fun z=>_9 5 z ut U D A h.q.hi f ez g a1 V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have f:=h.pay.pole.1;have g:=h.q.hL;have t:=h.so;have x:=h.b0;have p0:=h.q.hi;have p1:=h.q.hv.2;have p2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩
  ·rcases geFartrialCases73jpsiz more with I|I|I
   ·rcases hf with D|D
    ·exact _P fun z=>_4 0 z t I A p0 p1 p2 x D f ut g a1 hg
    ·exact _P fun z=>_0 0 z t V A p1 p2 x av D f un g a1 hg
   ·exact _P fun z=>_0 1 z V I A t p2 x p1 av f un g a1 hg
   ·exact _P fun z=>_4 1 z t I p1 p0 p2 x A V f ut g a1 hg
  ·rcases hf with I|I
   ·exact _P fun z=>_4 2 z t V p1 p0 p2 x A I f ut g a1 hg
   ·rcases step53 r (36) with D|D
    ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩
     ·rcases step53 r (34) with J|J
      ·exact jnt8 Uo 4 h.so V h.q.ha h.q.hv.2 h.b0 J I h.q.hv.1 hg
      ·rcases h.bucket hg with j|⟨j,b4⟩|⟨j,b4⟩|⟨j,b4⟩
       ·rcases step53 i (0) with a2|a2
        ·rcases step53 k (14) with a3|a3
         ·exact jnt6 Ug 12 V a2 J h.so h.b0 h.q.hv.1 a3
         ·exact _P fun z=>_0 2 z cm V A p0 F p2 av I f h.q.ha g a1 a3
        ·rcases step53 k (13) with a3|a3
         ·exact jnt6 Ug 13 h.q.hv.2 V a3 h.so h.b0 h.q.hv.1 J
         ·exact _P fun z=>_4 3 z cm A V a2 ut j a3 f F g a1 J
       ·exact jnt2 Uk 4 gr D j
       ·exact jnt2 Uk 5 gr D j
       ·exact jnt2 Uk 6 gr D j
     ·exact jnt5 Ut 4 a9 V D a4 I hg
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
      ·exact _P fun z=>_4 4 z cm V J t F x A f ut g a1 D
      ·rcases step53 k (16) with j|j
       ·exact jnt3 UN 4 V j b1 D
       ·exact _P fun z=>_4 5 z cm V p0 A ie D F j f ut g a1
     ·exact _P fun z=>_0 3 z av V a4 I A x t p1 f un g a1 F
     ·exact _P fun z=>_0 4 z a4 p1 t I V x A av f un g a1 F
     ·exact _P fun z=>_0 5 z V p1 t a4 I x A av f un g a1 F
  ·rcases id hp with I|⟨I,O⟩|I
   ·exact jnt3 Uh 4 I V
   ·exact _P fun z=>_4 6 z t ie A her gr x cm p0 f ut O a6 V
   ·exact _P fun z=>_4 7 z hw ie A her gr cm p0 f ut g a6 I
  ·exact _P fun z=>_4 8 z hw ie A her gr ut cm f p0 g a6 V
  ·exact _P fun z=>_4 9 z hw ie A her gr f cm p0 ut g a1 V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.so;have g:=h.b0;have t:=h.q.he.2;have x:=h.q.hv.2;have p0:=h.q.hi;have p1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn2 B
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 B
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl B
     clear * - hh
     omega
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases nu3 with I|I
    ·rcases nu2 with D|D
     ·rcases nu with F|F
      ·exact _P fun z=>_5 20 z hk x f I p1 g t av A un K S lmu3 F hg
      ·exact _P fun z=>_0 6 z f hk x F p1 g lmu t A ut K S p0 hg
     ·rcases nu with F|F
      ·exact _P fun z=>_5 21 z f hk x D p1 g lmu2 t A un av S K p0 F hg
      ·exact _P fun z=>_2 15 z f hk x D p1 g lmu2 t A ut K S p0 F hg
    ·rcases nu2 with D|D
     ·rcases nu with F|F
      ·exact _P fun z=>_5 22 z f hk x I p1 g lmu3 t A un av S K F p0 hg
      ·exact _P fun z=>_2 15 z f hk x I p1 g lmu3 t A ut K S p0 F hg
     ·rcases nu with F|F
      ·exact _P fun z=>_5 23 z f hk x I F p1 g lmu3 t A un av S K p0 hg
      ·exact _P fun z=>_2 16 z f hk x p0 I p1 g t A ut K S lmu3 F hg
   ·rcases nu3 with I|I
    ·rcases nu2 with D|D
     ·rcases nu with F|F
      ·exact _P fun z=>_2 17 z hk x f p1 g t av A un o K hg F S
      ·exact _P fun z=>_0 7 z f hk x F p1 g t A ut o K hg p0 S
     ·rcases nu with F|F
      ·exact _P fun z=>_2 18 z f hk x p1 g av t A un o K hg F S
      ·exact _P fun z=>_0 8 z f hk x p1 g t A ut o K hg p0 F S
    ·rcases nu2 with D|D
     ·rcases nu with F|F
      ·exact _P fun z=>_2 18 z f hk x p1 g av t A un o K hg F S
      ·exact _P fun z=>_0 8 z f hk x p1 g t A ut o K hg p0 F S
     ·rcases nu with F|F
      ·exact _P fun z=>_2 19 z f hk x F p1 g av t A un o K hg S
      ·exact _P fun z=>_0 9 z f hk x p0 p1 g t A ut o K hg F S
   ·rcases nu3 with I|I
    ·exact _P fun z=>_2 20 z hk x f rv p1 g t av A un hg I lmu3 o
    ·rcases nu2 with D|D
     ·exact _P fun z=>_2 21 z f hk x rv p1 g av t A un hg D lmu2 o
     ·rcases nu with F|F
      ·exact _P fun z=>_2 22 z f hk x K p1 g av t A un hg F lmu o
      ·rcases splitGap53 h.q.hp (by decide) (7) with J|J
       ·exact _P fun z=>_2 23 z f hk t lmu3 K p1 g J A ut hg I x F o
       ·exact _P fun z=>_4 10 z f hk x p0 B g ie A ut cm S J o
   ·rcases nu3 with I|I
    ·exact _P fun z=>_2 24 z hk x f rv I p1 g t av A un hg lmu3 a0
    ·rcases nu2 with D|D
     ·exact _P fun z=>_2 25 z f hk x D p1 g av t A un rv hg lmu2 a0
     ·rcases nu with F|F
      ·exact _P fun z=>_2 25 z f hk x F p1 g av t A un rv hg lmu a0
      ·rcases eqn2 with ⟨J,a5⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3⟩
       ·exact _P fun z=>_0 10 z f hk x p0 p1 g t A ut hg K J D a0
       ·exact _P fun z=>_0 11 z f hk x p0 p1 g t A ut hg K J D a0
       ·exact _P fun z=>_0 12 z f hk x p0 p1 g t A ut hg K J D a0
       ·rcases nearDiv53 nuq3 with j|⟨j,b4⟩
        ·exact _P fun z=>_0 13 z f hk x p0 I B g t A ut cm K j a0
        ·rcases h.vCases with a2|⟨a2,c0,d1,d8,d9,e5⟩
         ·rcases jlz with a3|⟨a3,c5⟩|a3
          ·exact jnt1 UK 2 a3 K
          ·exact jnt1 UK 3 K c5
          ·exact _P fun z=>_4 11 z re a2 hk B h.q.hK rv A ut cm a3 a0
         ·have vr:=hv a2
          rcases nearDiv53 nuq2 with a3|⟨a3,c5⟩
          ·exact _P fun z=>_0 14 z f x hk B g p0 t A ut cm K a3 D a0
          ·rcases nearDiv53 nuq with a8|⟨a8,d3⟩
           ·exact _P fun z=>_0 15 z f x B g p0 t A ut cm K a8 F hk a0
           ·rcases jlz with b5|⟨b5,c4⟩|b5
            ·exact jnt1 UK 2 b5 K
            ·exact jnt1 UK 4 c4 K
            ·rcases splitGap53 h.q.hp (by decide) (0) with c7|c7
             ·exact jnt2 Uk 2 vr h.q.he.2 c7
             ·exact _P fun z=>_4 12 z c7 ie p0 B g f A ut cm b5 hk t a0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with I|I
   ·rcases nu with D|D
    ·exact _P fun z=>_5 24 z hk x f I av g t cm A un y hL lmu3 D B
    ·exact _P fun z=>_5 25 z cm hk x D I f g p0 t A un y rv av lmu3 B
   ·rcases nu2 with D|D
    ·rcases nu with F|F
     ·exact _P fun z=>_8 11 z cm hk x I D f g p0 t A un lmu2 y F av lmu3 B
     ·exact _P fun z=>_5 26 z cm hk x D f g p0 t A un y rv lmu2 av F B
    ·rcases nu with F|F
     ·exact _P fun z=>_5 27 z cm hk x I F f g p0 t A un lmu y lmu3 av B
     ·rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩
      ·exact jnt1 UK 0 J B
      ·exact _P fun z=>_2 26 z f hk x p0 I t g a5 A ut rv y lmu3 F B
      ·rcases nearDiv53 nuq3 with j|⟨j,b4⟩
       ·exact _P fun z=>_2 27 z f a5 x p0 I hk g t A ut j y lmu3 F J
       ·rcases nearDiv53 nuq2 with a2|⟨a2,c0⟩
        ·exact _P fun z=>_2 28 z f j x p0 a5 g t A ut hk a2 y F D J
        ·rcases nearDiv53 nuq with a3|⟨a3,c5⟩
         ·exact _P fun z=>_0 16 z f j x p0 g t A ut hk a3 a5 y F J
         ·rcases h.vCases with a8|⟨a8,d3,e1,e2,e6,e7⟩
          ·exact _P fun z=>_0 17 z j re a8 h.q.hK rv A ut a5 y hk c5 J
          ·have vr:=hv a8
           rcases splitGap53 h.q.hp (by decide) (0) with b5|b5
           ·exact jnt2 Uk 2 vr h.q.he.2 b5
           ·exact _P fun z=>_0 18 z j b5 ie p0 g f A ut hk a5 y t c5 J
      ·exact _P fun z=>_2 29 z f hk x p0 a5 I g t A ut rv y lmu3 F cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.q.hL;have g:=h.q.hv.2;have t:=h.b0;have x:=h.so;have p0:=high.eq;have p1:=h.q.he.2;have p2:=high.w2;have p3:=h.q.hi
  have e9:=h.q.hv.1
  have g0:=h.q.he.2
  have g1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl B
     clear * - hh
     omega
   have extraJ:=mainJ B
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY B
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq h.b0 g1 e9 h.so h.q.ha K hg
   ·exact jnt8 Uo 1 e9 hw g1 h.q.ha h.so h.b0 K high.eq hg
   ·exact _P fun z=>_0 19 z p0 x av g un h.q.hc t A hg la S a0 K
   ·rcases splitGap53 h.q.hp (by decide) (14) with I|I
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with F|F
      ·exact jnt9 Ui 0 F high.eq g1 e9 h.q.ha h.so h.b0 g0 hg K
      ·rcases step53 r (28) with J|J
       ·exact jnt9 Ui 1 e9 high.eq F h.q.ha ie h.so hg J h.b0 K
       ·rcases step53 k (17) with j|j
        ·rcases step53 i (0) with a2|a2
         ·exact jnt6 Ug 2 a2 e9 h.so j J h.b0 K
         ·rcases h.highCash64 high with ⟨a3,c5⟩|a3|⟨a3,c5,d2,d7⟩|⟨a3,c5,d2,d7⟩
          ·exact _P fun z=>_0 20 z g x a2 av F B a3 cm ie t f S p0 K
          ·exact _P fun z=>_0 21 z g a2 A cm J B F p0 ut f S a3 K
          ·exact jnt9 Ui 2 e9 high.eq g0 c5 g1 h.b0 h.so hg I K
          ·exact jnt9 Ui 3 e9 high.eq h.so g0 h.b0 d2 hg I K
        ·exact _P fun z=>_0 22 z cm F A la B t D j K p0 ut f S J
     ·exact jnt6 Ug 4 high.eq U s I hg g0 K
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·exact _P fun z=>_4 13 z I h.q.he.1 K B t D A ut f S x cm
     ·exact _P fun z=>_0 23 z D ie p0 p3 I B K A ut f S U cm
   ·exact _P fun z=>_0 24 z av p0 t x g h.q.hc p1 hg A un S o K
   ·rcases splitGap53 h.q.hp (by decide) (11) with I|I
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with F|F
      ·exact jnt9 Ui 5 g1 e9 F h.q.ha high.eq g0 h.b0 hg h.so K
      ·rcases step53 k (20) with J|J
       ·exact _P fun z=>_4 14 z ie h.q.hv.1 J t B x cm F A ut f a0 K
       ·rcases step53 r (22) with j|j
        ·exact jnt5 Ut 2 hg high.eq J h.q.ha j K
        ·exact _P fun z=>_4 15 z K x j B t D cm F A ut f a0
     ·exact jnt6 Ug 6 I U high.eq s g0 hg K
    ·exact _P fun z=>_4 16 z I x p3 g B t ie cm A ut f a0 K
   ·exact _P fun z=>_4 17 z p3 g p1 B cm p2 A ut S a0 high.w5 K
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_4 18 z p3 g p1 B cm p2 A ut f y7 high.w5 K
    ·exact _P fun z=>_4 19 z ge8 p1 g p3 B cm p2 A ut f S high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>_0 25 z av p0 g a7 p2 t p1 x A un f y B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>_0 26 z av a7 g p2 p0 t p1 x A un f y B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact _P fun z=>_0 27 z av p0 g p2 a7 t p1 x A un f y B
theorem trialCases73jskipd:JRules72 .d .skip 32 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.q.hc
  have e9:=h.pay.pole.1
  have f0:=h.q.hL
  have f4:=h.q.hX
  have g2:=h.q.he.2
  have g3:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z∨4*(k-r+w)≤ -3*32∨(4*(k-r+w)= -2*32∧4*32≤yJ)∨(4*(k-r+w)= -32∧2*32≤yJ)∨0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·rcases (Narrow73.zero0 jetCost V (by decide)) with ⟨I,O,Q,l⟩|⟨I,O,Q,l,c9⟩;exact jnp14 UA 2 V erz ezr e8 e9 un a1 a6 b9 l;exact jnp14 UA 3 V erz ezr e8 e9 un a1 a6 b9 c9
  ·rcases (Narrow73.zero1 jetCost V (by decide)) with ⟨I,O⟩|⟨I,O,Q⟩;exact jnp14 UA 4 erz e8 ezr e9 un f0 f4 a1 O V;exact jnp14 UA 5 erz e8 ezr e9 un f0 f4 a1 Q V
  ·rcases (Narrow73.zero2 jetCost V (by decide)) with ⟨I,O⟩
   ·exact jnp14 UA 6 ezr e8 erz e9 un f0 f4 a1 O V
  ·rcases (Narrow73.zero3 jetCost V (by decide)) with ⟨I,O⟩
   ·exact jnp14 UA 7 ezr e8 erz e9 un f0 f4 a1 O V
  ·rcases (Narrow73.zero4 jetCost V (by decide)) with ⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩
   ·rcases cashZ with D|D|⟨D,U⟩|⟨D,U⟩|D;rcases splitGap53 h.q.hp (by decide) (3) with F|F;exact jnt6 Ug 0 F h.q.hv.1 kwz ez V;exact jnp14 UA 8 h.so kz F ez e8 h.b0 g3 e9 ut f0 O a1 Q V;exact jnt3 UN 1 I D;exact jnt3 UN 2 I D;exact jnp14 UA 9 h.so g2 kwz ez e8 h.b0 g3 e9 ut f0 O a1 V U;exact jnt3 UN 3 D V
   ·rcases splitGap53 h.q.hp (by decide) (3) with D|D
    ·exact jnt6 Ug 1 h.q.hv.1 kwz ez D V
    ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩
     ·rcases h.zeros60 with ⟨J,a5⟩|⟨J,a5⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩|⟨J,a5,b3,b1⟩;exact jnp14 UA 10 g2 D F e8 h.b0 J h.so uk f0 f4 a1 Q I;rcases splitGap53 (remAeps73 a) (by decide) (0) with j|j;rcases step53 r (8) with a2|a2;exact jnp14 UA 11 a2 D F e8 h.q.hK e9 ut f0 f4 a1 Q V;exact jnp16 UG 13 g2 a2 a5 e8 F g3 e9 ut ay f0 f4 a1 j Q I;rcases step53 k (0) with a2|a2;rcases step53 r (8) with a3|a3;exact jnp14 UA 12 D a3 e8 F e9 ut f0 f4 a1 kz Q V;rcases step53 e (0) with a8|a8;exact jnp14 UA 13 h.so a8 a3 e8 h.b0 e9 ut F f0 f4 a1 Q I;exact jnt7 UQ 3 h.so h.q.hv.1 a3 h.b0 a2 ez a8 I;exact jnp14 UA 14 D e8 a2 F e9 ut g3 f0 f4 a1 ez Q V;exact jnp15 Ur 5 g2 a5 e8 h.b0 b3 h.so e9 ut f0 f4 a1 F Q V;exact jnp15 Ur 6 a5 g2 h.so e8 h.b0 b3 e9 ut f0 f4 a1 F Q V;exact jnp15 Ur 5 g2 a5 e8 h.b0 b3 h.so e9 ut f0 f4 a1 F Q V;exact jnp15 Ur 7 h.so ez a5 e8 h.b0 b3 e9 ut g2 f0 f4 a1 g3 Q V;exact jnp15 Ur 7 h.so ez a5 e8 h.b0 b3 e9 ut g2 f0 f4 a1 g3 Q V
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv F
      rcases h.neg hz with J|⟨J,a5⟩;exact jnp14 UA 15 kz ve e8 F h.q.hv.2 e9 ut J f0 f4 a1 Q V;rcases splitGap53 h.q.hp (by decide) (4) with j|j;exact jnt5 Ut 5 a5 j ve F V;exact jnp14 UU 0 ut j g3 e8 J F e9 f0 f4 a1 Q I
   ·exact jnp14 UU 1 ez kwz g2 e8 g3 kz e9 ut f0 f4 a1 O I
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.pay.pole.1
  have f0:=h.q.hX
  have f4:=h.q.he.2
  have g1:=h.q.hi
  have g2:=h.q.hv.2
  have g3:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩;rcases hf with I|I;exact jnp15 Ur 8 g1 I f4 h.q.hK h.so h.q.hc e8 g2 e9 ut g3 f0 a1 jetCost hg;exact jnp16 UG 14 V I f4 h.so h.q.hc e8 g2 av e9 un g3 f0 a1 jetCost hg;rcases h.far1 hg more V with I|I;exact jnp15 Ur 9 h.so V g2 g1 her gr e8 ie e9 ut g3 I a1 jetCost cm;exact jnp15 Ur 10 h.so V g2 g1 gr f4 e8 cm e9 ut g3 f0 a1 jetCost I;rcases id hp with I|⟨I,O⟩|I;exact jnt3 Uh 4 I V;rcases hf with D|D;exact jnp15 Ur 11 h.so D f4 g1 h.q.hc e8 hg g2 e9 ut O f0 a6 jetCost V;rcases step53 r (33) with F|F;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact jnp16 UG 15 D ie h.q.ha ef hg e8 J h.so h.q.hc ut e9 O f0 a6 jetCost her;exact jnt5 Ut 0 b1 D a5 I hg F;rcases h.bucket hg with J|⟨J,a5⟩|⟨J,a5⟩|⟨J,a5⟩;rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩;exact jnp15 Ur 12 cm h.so j J e8 F e9 ut O f0 a6 ef jetCost V;rcases splitGap53 h.q.hp (by decide) (16) with a2|a2;exact jnt2 Uk 1 a2 f4 F;exact jnp15 Ur 13 f4 cm ie g1 h.so J e8 a2 e9 ut O f0 a6 jetCost V;exact jnp16 UH 0 J h.so av a5 g2 e8 f4 D e9 un O f0 a6 jetCost I;exact jnp16 UH 1 D a5 g2 I h.so e8 av f4 e9 un O f0 a6 jetCost J;exact jnp16 UH 2 av I f4 a5 D e8 h.so g2 e9 un O f0 a6 jetCost J;exact jnp15 Ur 14 hw ef ie f4 gr e8 cm g1 e9 ut g3 f0 a6 jetCost I;exact jnp15 Ur 15 hw ef ie f4 gr e8 ut cm e9 g1 g3 f0 a6 jetCost V;exact jnp15 UM 0 hw ef ie f4 gr e8 e9 cm g1 ut g3 f0 a1 jetCost V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.so
  have e9:=h.b0
  have f0:=h.q.he.2
  have f4:=h.pay.pole.1
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn3 B
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases eqn3 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu3 with D|D;exact jnp17 Un 9 hk g0 e8 D g1 e9 f0 av f4 un I hX S hg lmu3 O;exact jnp16 UH 3 e8 hk g0 g2 D g1 e9 f0 f4 ut I hX S hg lmu3 O;rcases nu3 with D|D;exact jnp17 Un 10 hk g0 e8 D g1 e9 f0 av f4 un l I S hg xmu3 O;exact jnp16 UH 4 e8 hk g0 g2 D g1 e9 f0 f4 ut l I S hg xmu3 O;rcases nu3 with D|D;exact jnp17 Un 11 hk g0 e8 I g1 e9 f0 av f4 un l D S hg lmu3 xmu3;rcases nu with F|F;exact jnp17 Un 12 e8 hk g0 Q g1 e9 av f0 f4 un l F S K hg O;exact jnp16 UH 5 e8 hk g0 g2 Q g1 e9 f0 f4 ut l S K hg F O;rcases nu3 with D|D;exact jnp17 Un 13 hk g0 e8 rv D g1 e9 f0 av f4 un Q S hg lmu3 xmu3;rcases nu with F|F;exact jnp17 Un 14 e8 hk g0 F g1 e9 av f0 f4 un O Q S K hg I;exact jnp16 UH 6 e8 hk g0 g2 g1 e9 f0 f4 ut O Q S K hg F I
   ·rcases eqn3 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu3 with D|D;exact jnp17 Un 15 hk g0 e8 D g1 e9 f0 av f4 un o a0 O hg I S;exact jnp16 UH 7 e8 hk g0 g2 D g1 e9 f0 f4 ut o a0 O hg I S;rcases nu3 with D|D;exact jnp17 UL 0 hk g0 e8 D g1 e9 f0 av f4 un o I l hg xmu3 S;exact jnp16 UH 8 e8 hk g0 g2 D g1 e9 f0 f4 ut o I l hg xmu3 S;rcases nu3 with D|D;exact jnp17 UL 1 hk g0 e8 I g1 e9 f0 av f4 un o D l hg lmu3 xmu3;exact jnp16 UH 9 e8 hk g0 g2 I g1 e9 f0 f4 ut o D l hg lmu3 xmu3;rcases nu3 with D|D;exact jnp17 UL 2 hk g0 e8 rv D g1 e9 f0 av f4 un o Q hg lmu3 xmu3;rcases nu with F|F;exact jnp17 UL 3 e8 hk g0 F g1 e9 av f0 f4 un O o Q K hg I;exact jnp16 UH 10 e8 hk g0 g2 g1 e9 f0 f4 ut O o Q K hg F I
   ·rcases eqn3 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩;rcases nu3 with D|D;exact jnp17 UL 4 hk g0 e8 a0 g1 e9 f0 av f4 un O D S hg I o;exact jnp16 UH 11 e8 hk g0 g2 a0 g1 e9 f0 f4 ut O D S hg I o;rcases nu3 with D|D;exact jnp17 UL 5 hk g0 e8 a0 g1 e9 f0 av f4 un l D S hg I o;exact jnp16 UH 12 e8 hk g0 g2 a0 g1 e9 f0 f4 ut l D S hg I o;rcases nu3 with D|D;exact jnp17 UL 6 hk g0 e8 I g1 e9 f0 av f4 un l D xmu3 hg lmu3 o;exact jnp16 UH 13 e8 hk g0 g2 I g1 e9 f0 f4 ut l D xmu3 hg lmu3 o;rcases nu3 with D|D;exact jnp17 UL 7 hk g0 e8 rv D g1 e9 f0 av f4 un Q xmu3 hg lmu3 o;rcases nu with F|F;exact jnp17 UL 8 e8 hk g0 F g1 e9 av f0 f4 un O Q I K hg o;exact jnp16 UH 14 e8 hk g0 g2 g1 e9 f0 f4 ut O Q I K hg F o
   ·rcases eqn3 with ⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩
    ·rcases nu3 with D|D;exact jnp17 UL 9 hk g0 e8 D g1 e9 f0 av f4 un S O K hg I a0;exact jnp16 UH 15 e8 hk g0 g2 D g1 e9 f0 f4 ut S O K hg I a0
    ·rcases nu3 with D|D;exact jnp17 UL 10 hk g0 e8 D g1 e9 f0 av f4 un S l K hg I a0;exact jnp16 UI 0 e8 hk g0 g2 D g1 e9 f0 f4 ut S l K hg I a0
    ·rcases nu3 with D|D;exact jnp17 UL 11 hk g0 e8 D g1 e9 f0 av f4 un S l K hg I a0;exact jnp16 UI 1 e8 hk g0 g2 D g1 e9 f0 f4 ut S l K hg I a0
    ·rcases nu3 with D|D
     ·exact jnp17 UL 7 hk g0 e8 rv D g1 e9 f0 av f4 un Q xmu3 hg lmu3 a0
     ·rcases nu with F|F
      ·exact jnp17 UL 12 e8 hk g0 F g1 e9 av f0 f4 un rv Q xmu lmu hg a0
      ·rcases nearDiv53 nuq3 with J|⟨J,a5⟩
       ·exact jnp16 UI 2 e8 hk g0 g2 D B e9 f0 f4 ut S Q K J cm a0
       ·rcases h.vCases with j|⟨j,b4,c2,c8,d4,d5⟩
        ·exact jnp15 UM 1 re j hk B e9 e8 rv f4 ut S Q K cm a0
        ·have vr:=hv j
         rcases nearDiv53 nuq with a2|⟨a2,c0⟩;exact jnp16 UI 3 e8 g0 hk B e9 g2 f0 f4 ut S Q K a2 cm F a0;rcases splitGap53 h.q.hp (by decide) (0) with a3|a3;exact jnt2 Uk 2 vr f0 a3;exact jnp15 UM 2 a3 ie g2 B e9 e8 f4 ut S Q K hk cm f0 a0
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with I|I;rcases nu with D|D;exact jnp18 UO 6 hk g0 e8 I av e9 f0 cm f4 un y hX xmu3 lmu3 y3 D B;exact jnp18 UO 7 cm hk g0 D I e8 e9 g2 f0 f4 un y rv xmu3 av y3 lmu3 B;rcases nu with D|D;exact jnp18 UO 8 cm hk g0 I D e8 e9 g2 f0 f4 un xmu3 lmu y av y3 xmu B;exact jnp17 UL 13 e8 hk g0 g2 I f0 e9 cm f4 ut y rv xmu3 lmu3 y3 D B
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e8:=h.b0
  have e9:=h.so
  have f0:=h.pay.pole.1
  have f4:=h.q.hL
  have g0:=h.q.he.2
  have g1:=h.q.hX
  have g2:=h.q.hv.2
  have g3:=h.q.hv.1
  have g4:=h.q.ha
  have g5:=h.q.hi
  have g6:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have extraJ:=mainJ B
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY B
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq e8 g2 g3 e9 g4 K hg
   ·exact jnt8 Uo 1 g3 hw g2 g4 e9 e8 K high.eq hg
   ·rcases (Narrow73.main2 extraJ K (by decide)) with ⟨I,O,Q⟩
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases step53 r (31) with F|F;exact jnt8 Uo 2 e9 high.eq g3 g4 e8 hg F g2 K;rcases splitGap53 h.q.hp (by decide) (15) with J|J;exact jnt2 Uk 3 J g0 F;exact jnt7 UQ 0 g3 e9 ie e8 J hw g2 K;exact jnt5 Ut 1 s high.eq U hg hw K
   ·rcases (Narrow73.main3 extraJ K (by decide)) with ⟨I,O⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with D|D;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases splitGap53 h.q.hp (by decide) (13) with J|J;exact jnt9 Ui 0 J high.eq g2 g3 g4 e9 e8 g0 hg K;rcases step53 r (28) with j|j;exact jnt9 Ui 1 g3 high.eq J g4 ie e9 hg j e8 K;rcases step53 k (17) with a2|a2;rcases step53 i (0) with a3|a3;exact jnt6 Ug 2 a3 g3 e9 a2 j e8 K;rcases h.highCash64 high with ⟨a8,d3⟩|a8|⟨a8,d3,e1,e2⟩|⟨a8,d3,e1,e2⟩;exact jnp16 UI 4 g2 e9 a3 av J B a8 cm ie e8 f4 g1 S high.eq K O;exact jnp16 UI 5 g2 a3 f0 cm j B J high.eq ut f4 g1 S a8 K O;exact jnt9 Ui 2 g3 high.eq g0 d3 g2 e8 e9 hg D K;exact jnt9 Ui 3 g3 high.eq e9 g0 e8 e1 hg D K;exact jnp16 UI 6 g5 j f0 D la e8 F a2 K high.eq ut f4 g1 S h.q.hc O;exact jnt6 Ug 4 high.eq a4 a9 D hg g0 K;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;exact jnp15 UM 3 D g6 K B e8 F f0 ut f4 g1 S e9 cm O;exact jnp16 UI 7 F ie high.eq g5 D B K f0 ut f4 g1 S a4 cm O
   ·rcases (Narrow73.main4 extraJ K (by decide)) with ⟨I,O,Q,l⟩
    ·exact jnp16 UI 8 av high.eq e8 e9 g2 h.q.hc g0 l f0 un S a0 o hg K
   ·rcases (Narrow73.main5 extraJ K (by decide)) with ⟨I,O,Q⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with D|D;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases splitGap53 h.q.hp (by decide) (10) with J|J;exact jnt9 Ui 5 g2 g3 J g4 high.eq g0 e8 hg e9 K;rcases step53 k (20) with j|j;exact jnp15 UM 4 ie g3 j e8 B e9 cm J f0 ut f4 S a0 Q K;rcases step53 r (22) with a2|a2;exact jnt5 Ut 2 hg high.eq j g4 a2 K;exact jnp15 UM 5 e9 a2 B e8 F cm J f0 ut f4 S a0 Q K;exact jnt6 Ug 6 D a4 high.eq a9 g0 hg K;exact jnp15 UM 6 D e9 g5 g2 B e8 ie cm f0 ut f4 S a0 Q K
   ·clear * - K extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q⟩|⟨I,O⟩|⟨I,O,Q,l⟩|⟨I,O,Q⟩|⟨I,O,Q,_⟩|⟨I,O⟩;exact jnt3 Um 0 I K;exact jnt3 Um 1 I K;exact jnt3 Uh 10 I K;exact jnt3 UP 0 I K;exact jnt3 UP 1 I K;exact jnt3 Um 2 I K;exact jnt3 Um 3 I K;exact jnp15 UM 7 g5 g0 ie B cm high.w2 f0 ut f4 g1 y7 high.w5 O K
    ·rcases (Narrow73.main7 extraJ K (by decide)) with ⟨I,O⟩
     ·exact jnp15 UM 8 ge8 g0 g5 ie B cm high.w2 f0 ut f4 g1 S high.w5 O
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 B with I|⟨I,O⟩|I;exact jnp16 UI 9 av high.eq g2 a7 I e8 g0 e9 f0 un f4 g1 y y3 B;rcases splitGap53 h.q.hp (by decide) (22) with D|D;rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩;rcases splitGap53 h.q.hp (by decide) (21) with J|J;exact jnt9 Ui 7 g2 g3 e9 J high.eq g4 e8 B g0 I;rcases step53 r (44) with j|j;exact jnt9 Ui 8 ie high.eq e8 g4 g3 e9 B J j I;exact jnp15 UM 9 j e9 g0 f0 e8 F B a7 ut O g1 y y3 I;exact jnt6 Ug 14 D high.eq a4 g0 B a9 I;exact jnp15 UM 10 D ie a7 e8 B f0 g5 g2 ut O g1 y e9 y3 I;rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;rcases h.mains60 high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;exact jnp16 UI 10 a7 g6 B g4 lm D ie F high.eq f4 g1 y av y3 I;rcases splitGap53 h.q.hp (by decide) (21) with J|J;rcases step53 r (42) with j|j;exact jnt7 UQ 4 a4 g2 g4 high.eq j B lm g3;exact jnp16 UI 11 high.eq J a7 j D B b2 f0 ut f4 g1 y y3 I;exact jnp16 UI 12 high.eq a4 a7 J D B g6 g5 f0 ut f4 g1 y y3 I;exact jnp16 UI 13 a7 B g5 D lm g4 high.eq a4 f0 ut f4 g1 y y3 I;exact jnp16 UI 14 D B g6 ie lm a7 high.eq f0 ut f4 g1 y a4 y3 I;exact jnp16 UI 15 a7 high.eq B lm g5 ie a4 D f0 ut f4 g1 y y3 I;rcases h.mains60 high with ⟨F,a4⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9⟩|⟨F,a4,b2,a9,b7⟩|⟨F,a4,b2,a9,b7⟩;exact jnt1 UK 1 F b6;rcases splitGap53 h.q.hp (by decide) (21) with J|J;exact jnt7 UQ 1 D g0 high.w2 g2 J high.eq U B;exact jnp16 UR 0 high.eq g2 a7 B J g5 ie f0 ut f4 g1 y U y3 I;exact jnt6 Ug 8 b2 high.w2 D g0 g5 U;exact jnt6 Ug 9 D a4 ie high.w2 U;exact jnt6 Ug 10 ie a4 D high.w2 U
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 B with I|⟨I,O,Q⟩|I;rcases step53 r (66) with D|D;exact jnt8 Uo 5 g3 g2 I g4 D high.eq e8 e9 B;rcases step53 r (68) with F|F;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;rcases step53 k (61) with j|j;rcases splitMultiple53 hb0 (by decide) (14) with a2|a2;exact jnt8 Uo 6 g4 B a2 e9 high.eq g3 g2 F e8;exact jnt6 Ug 15 g2 g3 e8 j D e9 a2;rcases splitGap53 h.q.hp (by decide) (33) with a2|a2;rcases step53 i (0) with a3|a3;exact jnt9 Ui 9 high.eq g3 e8 a3 la g0 I a2 g4 B;exact jnp16 UR 1 high.eq a7 J a2 a3 j g4 I f0 ut f4 g1 y g0 y3;exact jnp15 UM 11 B ut J e8 I g6 f0 cm f4 g1 y e9 y3 a2;exact jnt5 Ut 6 B a5 high.eq F b1 I;rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩;exact jnp15 UM 12 e8 B g0 I J cm f0 ut f4 g1 y e9 y3 F;rcases splitMultiple53 hb0 (by decide) (14) with j|j;exact jnp16 UR 2 a7 av a5 g2 B high.eq e8 e9 J f0 g0 f4 g1 y y3 j;exact jnp16 UR 3 g0 B g5 F high.eq J cm f0 ut f4 g1 y a5 y3 j;rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩;exact jnp16 UR 4 B lm D g4 high.eq ie e8 I cm f0 ut O Q y y3 e9;exact jnp16 UR 5 D B g5 high.eq high.w2 g0 cm f0 ut O Q y U y3 I;exact jnp15 UM 13 I B g5 g0 ie cm high.w2 f0 ut f4 g1 y high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact jnp16 UR 6 av high.eq g2 high.w2 a7 e8 g0 e9 f0 un f4 g1 y y3 cm
private theorem geFartrialCases73jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT)∧(k-r+w<0 → a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w)∨a+2*G≤k+2*w∨2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jskipz:JRules72 .z .skip 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have f:=h.pay.pole.1;have g:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨V,a1,a6,b9⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩|⟨V,a1⟩
  ·exact _P fun z=>_9 0 z V erz ezr A f un a1 b9
  ·exact _P fun z=>_9 1 z erz A ezr f un g a1 V
  ·exact _P fun z=>_9 2 z ezr A erz f un g a1 V
  ·exact _P fun z=>_9 3 z ezr A erz f un g a1 V
  ·rcases splitGap53 h.q.hp (by decide) (3) with I|I
   ·exact jnt6 Ug 0 I h.q.hv.1 kwz ez V
   ·rcases h.neg hz with D|⟨D,U⟩
    ·exact _P fun z=>_9 4 z D kz I ez A h.q.hi f ut g a1 V
    ·exact _P fun z=>_9 5 z ut U D A h.q.hi f ez g a1 V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have f:=h.pay.pole.1;have g:=h.q.hL;have t:=h.so;have x:=h.b0;have p0:=h.q.hi;have p1:=h.q.hv.2;have p2:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨V,a1⟩|⟨V,a1⟩|⟨V,a1,a6⟩|⟨V,a1,a6⟩|⟨V,a1⟩
  ·rcases geFartrialCases73jskipz more with I|I|I
   ·rcases hf with D|D
    ·exact _P fun z=>_4 0 z t I A p0 p1 p2 x D f ut g a1 hg
    ·exact _P fun z=>_0 0 z t V A p1 p2 x av D f un g a1 hg
   ·exact _P fun z=>_0 1 z V I A t p2 x p1 av f un g a1 hg
   ·exact _P fun z=>_4 1 z t I p1 p0 p2 x A V f ut g a1 hg
  ·rcases hf with I|I
   ·exact _P fun z=>_4 2 z t V p1 p0 p2 x A I f ut g a1 hg
   ·rcases step53 r (36) with D|D
    ·rcases h.vCases with F|⟨F,a4,b2,a9,b7,c6⟩
     ·rcases step53 r (34) with J|J
      ·exact jnt8 Uo 4 h.so V h.q.ha h.q.hv.2 h.b0 J I h.q.hv.1 hg
      ·rcases h.bucket hg with j|⟨j,b4⟩|⟨j,b4⟩|⟨j,b4⟩
       ·rcases step53 i (0) with a2|a2
        ·rcases step53 k (14) with a3|a3
         ·exact jnt6 Ug 12 V a2 J h.so h.b0 h.q.hv.1 a3
         ·exact _P fun z=>_0 2 z cm V A p0 F p2 av I f h.q.ha g a1 a3
        ·rcases step53 k (13) with a3|a3
         ·exact jnt6 Ug 13 h.q.hv.2 V a3 h.so h.b0 h.q.hv.1 J
         ·exact _P fun z=>_4 3 z cm A V a2 ut j a3 f F g a1 J
       ·exact jnt2 Uk 4 gr D j
       ·exact jnt2 Uk 5 gr D j
       ·exact jnt2 Uk 6 gr D j
     ·exact jnt5 Ut 4 a9 V D a4 I hg
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
      ·exact _P fun z=>_4 4 z cm V J t F x A f ut g a1 D
      ·rcases step53 k (16) with j|j
       ·exact jnt3 UN 4 V j b1 D
       ·exact _P fun z=>_4 5 z cm V p0 A ie D F j f ut g a1
     ·exact _P fun z=>_0 3 z av V a4 I A x t p1 f un g a1 F
     ·exact _P fun z=>_0 4 z a4 p1 t I V x A av f un g a1 F
     ·exact _P fun z=>_0 5 z V p1 t a4 I x A av f un g a1 F
  ·rcases id hp with I|⟨I,O⟩|I
   ·exact jnt3 Uh 4 I V
   ·exact _P fun z=>_4 6 z t ie A her gr x cm p0 f ut O a6 V
   ·exact _P fun z=>_4 7 z hw ie A her gr cm p0 f ut g a6 I
  ·exact _P fun z=>_4 8 z hw ie A her gr ut cm f p0 g a6 V
  ·exact _P fun z=>_4 9 z hw ie A her gr f cm p0 ut g a1 V
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.so;have g:=h.b0;have t:=h.q.he.2;have x:=h.q.hv.2;have p0:=h.q.hi;have p1:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with B|B
  ·specialize eqn3 B
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl B
     clear * - hh
     omega
   specialize eqn B
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩
   ·rcases nu3 with I|I
    ·rcases nu with D|D
     ·exact _P fun z=>_5 20 z hk x f I p1 g t av A un K S lmu3 D hg
     ·exact _P fun z=>_0 6 z f hk x D p1 g lmu t A ut K S p0 hg
    ·rcases nu with D|D
     ·exact _P fun z=>_5 23 z f hk x I D p1 g lmu3 t A un av S K p0 hg
     ·exact _P fun z=>_2 16 z f hk x p0 I p1 g t A ut K S lmu3 D hg
   ·rcases nu3 with I|I
    ·rcases nu with D|D
     ·exact _P fun z=>_2 17 z hk x f p1 g t av A un o K hg D S
     ·exact _P fun z=>_0 7 z f hk x D p1 g t A ut o K hg p0 S
    ·rcases nu with D|D
     ·exact _P fun z=>_2 19 z f hk x D p1 g av t A un o K hg S
     ·exact _P fun z=>_0 9 z f hk x p0 p1 g t A ut o K hg D S
   ·rcases nu3 with I|I
    ·exact _P fun z=>_2 20 z hk x f rv p1 g t av A un hg I lmu3 o
    ·rcases nu with D|D
     ·exact _P fun z=>_2 22 z f hk x K p1 g av t A un hg D lmu o
     ·rcases splitGap53 h.q.hp (by decide) (7) with F|F
      ·exact _P fun z=>_2 23 z f hk t lmu3 K p1 g F A ut hg I x D o
      ·exact _P fun z=>_4 10 z f hk x p0 B g ie A ut cm S F o
   ·rcases nu3 with I|I
    ·exact _P fun z=>_2 24 z hk x f rv I p1 g t av A un hg lmu3 a0
    ·rcases nu with D|D
     ·exact _P fun z=>_2 25 z f hk x D p1 g av t A un rv hg lmu a0
     ·rcases nearDiv53 nuq3 with F|⟨F,a4⟩
      ·exact _P fun z=>_0 13 z f hk x p0 I B g t A ut cm K F a0
      ·rcases h.vCases with J|⟨J,a5,b3,b1,b8,c3⟩
       ·rcases jlz with j|⟨j,b4⟩|j
        ·exact jnt1 UK 2 j K
        ·exact jnt1 UK 3 K b4
        ·exact _P fun z=>_4 11 z re J hk B h.q.hK rv A ut cm j a0
       ·have vr:=hv J
        rcases nearDiv53 nuq with j|⟨j,b4⟩
        ·exact _P fun z=>_0 14 z f x hk B g p0 t A ut cm K j D a0
        ·rcases jlz with a2|⟨a2,c0⟩|a2
         ·exact jnt1 UK 2 a2 K
         ·exact jnt1 UK 4 c0 K
         ·rcases splitGap53 h.q.hp (by decide) (0) with a3|a3
          ·exact jnt2 Uk 2 vr h.q.he.2 a3
          ·exact _P fun z=>_4 12 z a3 ie p0 B g f A ut cm a2 hk t a0
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with I|I
   ·rcases nu with D|D
    ·exact _P fun z=>_5 24 z hk x f I av g t cm A un y hL lmu3 D B
    ·exact _P fun z=>_5 25 z cm hk x D I f g p0 t A un y rv av lmu3 B
   ·rcases nu with D|D
    ·exact _P fun z=>_5 28 z cm hk x I D f g p0 t A un lmu y av lmu3 B
    ·rcases h.bucket hg with F|⟨F,a4⟩|⟨F,a4⟩|⟨F,a4⟩
     ·exact jnt1 UK 0 F B
     ·exact _P fun z=>_2 30 z f hk x p0 I t g a4 A ut y rv lmu3 D B
     ·rcases nearDiv53 nuq3 with J|⟨J,a5⟩
      ·exact _P fun z=>_2 31 z f a4 x p0 I hk g t A ut y J lmu3 D F
      ·rcases nearDiv53 nuq with j|⟨j,b4⟩
       ·exact _P fun z=>_0 28 z f J x p0 a4 g t A ut hk j y D F
       ·rcases h.vCases with a2|⟨a2,c0,d1,d8,d9,e5⟩
        ·exact _P fun z=>_0 29 z J re a2 b4 h.q.hK rv A ut a4 y hk F
        ·have vr:=hv a2
         rcases splitGap53 h.q.hp (by decide) (0) with a3|a3
         ·exact jnt2 Uk 2 vr h.q.he.2 a3
         ·exact _P fun z=>_0 30 z J a3 ie p0 b4 g f A ut hk a4 y t F
     ·exact _P fun z=>_12 0 z f hk x p0 a4 I g t A ut y rv lmu3 D cm
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.pay.pole.1;have f:=h.q.hL;have g:=h.b0;have t:=h.so;have x:=h.q.hv.2;have p0:=high.eq;have p1:=h.q.he.2;have p2:=high.w2
  have e9:=h.q.hv.1
  have g0:=h.q.he.2
  have g1:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with B|⟨B,a7⟩|⟨B,a7⟩|⟨B,a7⟩
  ·have jlz : L<0∨(2*32≤L∧L<4*32)∨6*32≤L:=by
     have hh:=jlog rfl B
     clear * - hh
     omega
   have extraJ:=mainJ B
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY B
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one B
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0⟩|⟨K,S⟩|⟨K,S,a0,o⟩|⟨K,S,a0⟩|⟨K,S,a0,_⟩|⟨K,S⟩
   ·exact jnt8 Uo 0 hw high.eq h.b0 g1 e9 h.so h.q.ha K hg
   ·exact jnt8 Uo 1 e9 hw g1 h.q.ha h.so h.b0 K high.eq hg
   ·exact _P fun z=>_0 19 z p0 t av x un h.q.hc g A hg la S a0 K
   ·rcases splitGap53 h.q.hp (by decide) (14) with I|I
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with F|F
      ·exact jnt9 Ui 0 F high.eq g1 e9 h.q.ha h.so h.b0 g0 hg K
      ·rcases step53 r (28) with J|J
       ·exact jnt9 Ui 1 e9 high.eq F h.q.ha ie h.so hg J h.b0 K
       ·rcases step53 k (17) with j|j
        ·rcases step53 i (0) with a2|a2
         ·exact jnt6 Ug 2 a2 e9 h.so j J h.b0 K
         ·rcases h.highCash64 high with ⟨a3,c5⟩|a3|⟨a3,c5,d2,d7⟩|⟨a3,c5,d2,d7⟩
          ·exact _P fun z=>_0 20 z x t a2 av F B a3 cm ie g f S p0 K
          ·exact _P fun z=>_0 21 z x a2 A cm J B F p0 ut f S a3 K
          ·exact jnt9 Ui 2 e9 high.eq g0 c5 g1 h.b0 h.so hg I K
          ·exact jnt9 Ui 3 e9 high.eq h.so g0 h.b0 d2 hg I K
        ·exact _P fun z=>_0 22 z cm F A la B g D j K p0 ut f S J
     ·exact jnt6 Ug 4 high.eq U s I hg g0 K
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·exact _P fun z=>_4 13 z I h.q.he.1 K B g D A ut f S t cm
     ·exact _P fun z=>_0 23 z D ie p0 h.q.hi I B K A ut f S U cm
   ·exact _P fun z=>_0 24 z av p0 g t x h.q.hc p1 hg A un S o K
   ·rcases splitGap53 h.q.hp (by decide) (11) with I|I
    ·rcases h.vCases with D|⟨D,U,W,s,b6,c1⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with F|F
      ·exact jnt9 Ui 5 g1 e9 F h.q.ha high.eq g0 h.b0 hg h.so K
      ·rcases step53 k (20) with J|J
       ·exact _P fun z=>_4 14 z ie h.q.hv.1 J g B t cm F A ut f a0 K
       ·rcases step53 r (22) with j|j
        ·exact jnt5 Ut 2 hg high.eq J h.q.ha j K
        ·exact _P fun z=>_4 15 z K t j B g D cm F A ut f a0
     ·exact jnt6 Ug 6 I U high.eq s g0 hg K
    ·exact _P fun z=>_4 16 z I t h.q.hi x B g ie cm A ut f a0 K
   ·clear * - K extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se B K with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_4 18 z h.q.hi x p1 B cm p2 A ut f y7 high.w5 K
    ·exact _P fun z=>_4 19 z ge8 p1 x h.q.hi B cm p2 A ut f S high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact _P fun z=>_0 25 z av p0 x a7 p2 g p1 t A un f y B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact _P fun z=>_0 26 z av a7 x p2 p0 g p1 t A un f y B
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   exact _P fun z=>_0 27 z av p0 x p2 a7 g p1 t A un f y B
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

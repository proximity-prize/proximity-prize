import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
private abbrev _P:=@ProximityPrize.SubmissionBinaryLower.FQ.S.P
section UnitLocalA64At256x65
namespace ProximityPrize.SubmissionBinaryLower
namespace _F589_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hX:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v15)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def hY:=m 4 (a (s v3 v4) v15)
def hZ:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v15)) v16) v6)) (m 15 v6)) (m 42 v0)
def i0:=a (a (a (a (a (a (m 1863886124 (s v0 v1)) (m 1748463145 v1)) (m (-2590243897) v2)) (m 494809442 v3)) (m 862049356 (s v4 v5))) (m (-1356851778) v6)) (m 15000000020 v7)
def i1:=m 5 (a (a (s (m 8 v3) (m 4 v14)) v15) v6)
def i2:=a (a (a (a (a (a (m 18615896 (s v0 v1)) (m 15706420 v1)) (m (-16428668) v2)) (m 4985999 v3)) (m 8589070 (s v4 v5))) (m (-13574469) v6)) (m 4640071 v7)
def i3:=m 4 (a (s v3 v4) v16)
def i4:=a (s (m 4 v2) (m 3 v0)) v1
def i5:=s (a (m 3 v6) v2) (m 2 v0)
def i6:=m 2 (k 256)
def i7:=s (a (a (s (m 2 v4) v15) z1) v6) v16
def i8:=s (a (a (s (m 2 v4) v16) z1) v6) v15
def i9:=s v3 v4
def ia:=s (s (s i1 (m 42 v0)) (k 16)) (m 15 v15)
def ib:=m 3 (k 256)
def ic:=s (m 8 v3) (m 4 v15)
def ie:=m (-6) (k 256)
def ig:=m 4 (a i9 v14)
def ih:=m 2 v10
def ii:=m 5 (k 256)
def ij:=n (k 256)
def ik:=s v4 v6
def il:=s (s (s (m 8 v3) (m 4 v14)) (k 34)) (m 31 v0)
def im:=m 4 (k 256)
def io:=a v4 v0
def ip:=m (-2) (k 256)
def iq:=m (-4) (k 256)
def ir:=s v2 v3
def it:=m 5 (a (a (s (m 8 v3) (m 4 v16)) v15) v6)
def iu:=m 5 (a (a (s (m 8 v2) (m 4 v6)) v7) v4)
def V:=T (a (a (a (a (a (a i2 (m 246974 v8)) (m 3601286 v9)) (m 2269730 v10)) (m 456859 v11)) (m 177168 v12)) (m 378288 v13)) z0
def b:=L z0 v7
def c:=L z0 v0
def d:=L v1 v0
def bh:=L i4 (s (m 2 v3) v14)
def o:=L z0 v10
def g:=L z0 v8
def e:=L z0 v9
def I:=L z0 v5
def bB:=L (a v6 v5) io
def be:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def bY:=L (a v6 (m 2 v2)) (a (s v4 v14) v0)
def em:=E (a i9 v14) z0
def f:=L z0 v11
def D:=L z0 v12
def bg:=L z0 v13
def y:=L (k 256) v10
def cG:=L ie v13
def l:=L ij v11
def M:=L ip v12
def N:=L z0 v2
def dY:=L z0 v4
def eB:=L (a (a il v15) v6) v8
def bc:=L (a v2 (m 3 v5)) v15
def b7:=L (a (a v6 v0) v2) z1
def fX:=L v14 io
def bK:=E ig (k 256)
def r:=L iq v13
def eG:=L (a (s i1 (m 18 v9)) (m 10 v5)) v8
def h:=L v6 z1
def bF:=L v14 (a (a (m 2 v4) v0) z1)
def i:=L (m 2 v5) v9
def g6:=L (s (m 5 (s (s ic (k 34)) (m 31 v0))) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def bG:=E hY (k 256)
def g7:=L v3 (s v14 (m 2 v15))
def cY:=L v6 v4
def cI:=L (a v6 (m 2 v2)) (a (s v4 v15) v0)
def ba:=L v9 z0
def g8:=L (s hX (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v8)
def g9:=L (s hX (m 20 (s (a v14 (k 3)) (m 4 v15)))) (m 2 v8)
def dn:=L z0 v14
def ga:=L (a v4 (m 2 v15)) (m 2 v14)
def gb:=L (s hX (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v8)
def bs:=L (a v0 v2) z1
def t:=L z0 v1
def gc:=L i4 (s (m 2 v3) v6)
def hI:=L (s (m 2 v6) (m 2 v0)) v7
def hJ:=L v6 io
def hK:=E (m 4 (a i9 v6)) (k 256)
def hL:=L (a (a (s (m 8 v3) (m 4 v6)) v7) v5) (s (a (k 34) (m 31 v0)) z1)
def fd:=L v0 z0
def eI:=L (k 2) v0
def gd:=L (s hX (m 10 (a (s (s (m 7 v14) (m 12 v15)) (m 4 v4)) (k 3)))) (m 2 v8)
def gf:=L v3 (k 71)
def cZ:=L (s ia (m 10 (a (s (s (m 7 v15) (m 12 v14)) (m 4 v4)) (k 3)))) (m 2 v8)
def dp:=L (s (a (s i1 (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v8 (k 34)) (m 31 v0)))
def cb:=L (a (k 71) z1) v3
def gg:=L v8 (k 974)
def q:=L v2 z0
def eJ:=L (a v0 v1) z1
def hM:=E (m 4 (a ir v6)) (k 256)
def hN:=L (s (s (s (s iu (m 42 v0)) (k 16)) (m 15 v7)) (m 10 (a (s (s (m 7 v7) (m 12 v6)) (m 4 v3)) (k 3)))) (m 2 v5)
def hO:=L (s (a (s iu (m 40 v3)) (m 10 v7)) (k 2)) (m 3 (a (a v5 (k 34)) (m 31 v0)))
def hP:=L v5 (k 974)
def fe:=E v1 z1
def hQ:=E v7 z1
def hR:=L (k 2) v3
def gh:=L v15 (k 2)
def gi:=L (a (k 2) z1) v15
def gj:=L v8 (k 975)
def ff:=L v4 z1
def gk:=L (a (k 974) z1) v8
def gl:=L (a z1 z1) v4
def hS:=L (a (k 2) z1) v0
def gm:=E v0 z1
def gn:=L (a (k 2) z1) v14
def go:=L (a (k 975) z1) v8
def gp:=L (s hX (m 20 (a (s (s (m 3 v14) (m 5 v15)) (m 2 v4)) z1))) (m 2 v8)
def b1:=L z0 v6
def e0:=L (s (m 5 il) (m 40 v4)) (m 3 (a (a v8 (m 8 v9)) (m 4 v5)))
def gq:=L i6 ig
def hT:=L (a io v1) z1
def hU:=L z0 (a (a v2 v5) v0)
def hV:=E (m 4 (a ir v5)) ij
def hW:=L i9 (m 2 (k 31))
def bb:=E ig ij
def j:=L ij v12
def cJ:=L (m 2 (a (k 31) z1)) ik
def A:=L v5 z0
def dq:=L (k 2) v9
def gr:=L v14 z0
def gs:=L v15 (a z1 (s v15 v16))
def gu:=L v3 (s v15 (m 2 v14))
def gv:=L (s v15 v16) (m 2 z0)
def eK:=L (a z0 z1) v14
def cK:=L (a (s v15 (m 2 v14)) z1) v3
def cL:=L (a v4 (m 2 v14)) (m 2 v15)
def gw:=L (s ia (m 20 (s (a v15 (k 3)) (m 4 v14)))) (m 2 v8)
def gx:=L (s ia (m 20 (a (s (s (m 3 v15) (m 5 v14)) (m 2 v4)) z1))) (m 2 v8)
def dr:=L v5 (a v3 v0)
def fj:=L z1 v5
def fk:=L (k 3) v15
def bJ:=E v2 z1
def fl:=L (k 4) (s (m 2 v3) v14)
def ej:=E v6 z0
def ek:=L v5 z1
def df:=L z0 (a (a v3 v14) v0)
def eX:=L v14 (n z1)
def eY:=L (m 2 v2) (a v3 v0)
def gy:=L v2 (a v3 v14)
def fm:=L ig ip
def fo:=L (a ie (m 0 ig)) v13
def x:=T (a (a (a (a (a (a (a (a i2 (m 50 v6)) (m 246974 v8)) (m 3601286 v9)) (m (-8033214) v10)) (m 2269730 v11)) (m 456859 v12)) (m 177168 v13)) (m 378288 v14)) z0
def w:=L ip v13
def eZ:=L (n v0) v3
def bd:=L (a v2 v5) z1
def bp:=L (s v10 (k 256)) v7
def fp:=L (a ie (m 0 hY)) v14
def el:=L (s ih v0) v4
def bq:=L z0 v15
def cr:=L i4 (s (m 2 v3) v16)
def fq:=L i3 z0
def fr:=L (a ie (m 0 i3)) v14
def en:=L (a ih v15) (a v16 v4)
def b9:=L i4 (s (m 2 v3) v15)
def fs:=L z0 hY
def B:=L ie v14
def ft:=L i3 (k 256)
def fu:=L v10 v4
def eo:=L (a (k 256) v6) v4
def f0:=E hY i6
def bZ:=L (a (a (s (s ic (k 34)) (m 31 v0)) v16) v6) v8
def bD:=L (a v2 (m 3 v5)) v16
def fv:=L v15 v4
def fw:=L ib hY
def dg:=E v3 (s v4 v16)
def dh:=L ij v13
def fx:=L v17 (k 256)
def bn:=L ip v14
def cT:=L (m 4 (s (s (a v15 ih) v16) v4)) v17
def br:=E v3 (s v4 v15)
def fy:=L v16 (k 256)
def cD:=L (s (m 4 v10) (m 2 io)) v16
def fz:=L v17 i6
def cE:=L i6 v12
def di:=L (m 0 (k 256)) v14
def fA:=L v16 i6
def fB:=L v17 ib
def ep:=L (k 256) v13
def er:=L (m 7 (k 256)) v14
def fC:=L v16 ib
def es:=L (m 2 v5) io
def J:=E v10 (k 256)
def et:=L im v12
def eu:=L ib v13
def ev:=L (m 15 (k 256)) v14
def fD:=L v15 z0
def cF:=L (m 3 v15) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fE:=L (a z0 z1) v15
def fF:=L v1 z1
def fG:=L (s v0 v1) (m 2 z0)
def fH:=L (m 2 (a z0 z1)) ik
def ew:=L (m 3 v16) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fI:=L (s v17 (k 256)) v12
def fJ:=L (s v17 i6) v13
def dR:=L i6 v10
def fK:=L (a iq (m 2 v17)) v14
def fL:=L (s v16 (k 256)) v12
def cU:=L (s v16 i6) v13
def cV:=L (a iq (m 2 v16)) v14
def gz:=L v16 (s (m 4 v10) (k 256))
def gA:=L i6 v0
def gB:=E v0 (k 256)
def dS:=L (m 2 v2) v4
def dT:=L (m 4 v10) v12
def dU:=L (m 4 v10) v16
def f1:=E v7 v10
def dV:=E v10 ib
def dW:=L ih (m 3 v7)
def f2:=L im v7
def ey:=L i4 (s (m 2 v3) v7)
def dX:=L (k 256) v5
def fM:=L (a v4 z1) v7
def ez:=E v7 (s (a (m 2 v5) v6) v4)
def gC:=E (m 4 (a i9 v7)) (m 0 (k 256))
def gD:=E (m 4 (a i9 v7)) (m 1 (k 256))
def ca:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v16) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def gE:=L (a v4 z1) v16
def bo:=E v16 (s (a ih v15) v4)
def gF:=E i3 i6
def gG:=E i3 ib
def gH:=E i3 im
def fN:=L ib v14
def fO:=E (m 4 (a i9 v7)) ii
def f3:=L v4 (k 179)
def gI:=L v4 (k 178)
def bA:=E hY ii
def gJ:=L (a z0 z1) v0
def gK:=L (a (k 178) z1) v4
def gL:=L v15 (k 333)
def gM:=L i4 (s (m 2 v3) v5)
def gN:=E (m 4 (a i9 v5)) ii
def gO:=L (a (k 333) z1) v5
def gP:=E v6 (s (a (m 2 v5) v7) v4)
def gQ:=E (m 4 (a i9 v6)) ii
def gR:=L (k 3) v7
def fP:=L (a (k 179) z1) v4
def gS:=L (a (k 179) z1) v0
def gT:=L (s v0 v1) (m 2 (k 89))
def W:=E v15 (s (a ih v16) v4)
def f4:=L v16 z1
def eA:=L (m 2 (a (k 89) z1)) ik
def f5:=L (k 2) v16
def f6:=L i7 i5
def fQ:=L (k 3) v16
def gU:=L (k 256) v2
def gV:=E v3 (s (a (m 2 v2) v4) v1)
def gW:=E (m 4 (a (s v0 v1) v3)) ii
def gX:=E v4 z1
def gY:=L (k 4) (s (m 2 v0) v3)
def gZ:=L v1 (k 180)
def eC:=E v16 z1
def h0:=L (a (k 180) z1) v4
def dj:=L (a (m 3 (s v16 v0)) v6) (m 2 (s (m 3 v4) ih))
def cW:=L v15 (s (a (m 2 v4) v0) (m 4 v2))
def bE:=E hY (m 6 (k 256))
def fR:=L (a (s (m 5 (a (a ic v16) v6)) (m 18 v9)) (m 10 v5)) v8
def eD:=L v3 z1
def f7:=L (k 256) v4
def fS:=L (a (m 3 (s v5 v0)) v3) (m 2 (s (m 3 v2) (m 2 v4)))
def h1:=L ir (m 2 (k 84))
def cX:=L (a (m 3 (s v15 v0)) v6) (m 2 (s (m 3 v4) ih))
def cH:=E i3 (m 6 (k 256))
def fT:=L i5 i8
def f8:=L (s (s (s (s (a it (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)) (m 20 i8)) (m 2 v8)
def fU:=L (m 2 (a (k 84) z1)) ik
def fV:=L v3 (k 213)
def fW:=L v1 z0
def eE:=L z0 (s (a (s (m 2 v4) v15) v6) v16)
def dZ:=L (s (s (s hZ (k 31)) (m 15 v16)) (m 20 i7)) (m 2 v8)
def h2:=L (a z0 z1) v1
def dk:=L (a (k 213) z1) v3
def eF:=L v8 (k 834)
def f9:=L (a (k 834) z1) v8
def h3:=L (a (m 3 (s v6 v0)) v4) (m 2 (s (m 3 v3) (m 2 v5)))
def h4:=E v7 (s (a (m 2 v5) v6) v3)
def h5:=E v5 (k 256)
def h6:=E (m 4 (a ir v7)) (m 6 (k 256))
def h7:=L (k 2) (s (a (m 3 v4) v1) (m 2 v0))
def h8:=L v2 (k 213)
def fY:=L (s (s (s hZ (k 31)) (m 15 v16)) (m 20 i5)) (m 2 v8)
def h9:=L v4 (s (a (m 2 v2) v0) (m 4 v1))
def ha:=L (s (a (a (s (m 2 v2) v4) z1) v3) v5) (s (a (m 3 v3) v1) (m 2 v0))
def hb:=E v5 z1
def b0:=L (a v0 v2) v6
def fa:=L i8 z0
def fb:=L (s (s (a it (m 35 v6)) (k 25)) (m 21 v0)) v8
def fZ:=L (m 7 (k 256)) hY
def g0:=L (m 8 (k 256)) hY
def dl:=L v16 (s (a (m 2 v4) v0) (m 4 v2))
def g1:=E v10 i6
def dm:=L iq v14
def g2:=L im v10
def U:=T (a (a (a (a (a (a i0 (m 24685990 v8)) (m 363746832 v9)) (m 15000010000 v10)) (m 43702798 v11)) (m 15834226 v12)) (m 38993704 v13)) z0
def hc:=L v15 io
def hd:=E v15 z1
def he:=L (k 2) v4
def g3:=E (m 4 (a (s v1 v2) v4)) ij
def g4:=L v0 (a v1 v4)
def hf:=L ir (m 2 (k 31))
def hg:=E v3 z0
def hh:=L ir (m 2 (k 32))
def hi:=L (m 2 (a (k 32) z1)) ik
def hj:=L (a v2 (m 3 v5)) v14
def hk:=L z0 (a (a v3 v15) v0)
def hl:=E hY ij
def hm:=L v15 (n z1)
def hn:=L (a (s (m 5 (a (a ic v14) v6)) (m 18 v9)) (m 10 v5)) v8
def z:=T (a (a (a (a (a (a (a (a i0 (m 2095469465 v6)) (m 24685990 v8)) (m 363746832 v9)) (m (-807211427) v10)) (m 15000010000 v11)) (m 43702798 v12)) (m 15834226 v13)) (m 38993704 v14)) z0
def ho:=L (m 4 (s (s (a v16 ih) v15) v4)) v17
def hp:=L (a v4 z1) v15
def hq:=E hY ib
def hr:=E hY im
def hs:=E i3 ii
def ht:=L ik (m 2 (k 89))
def hu:=E v6 (s (a (m 2 v4) v5) v2)
def hv:=L z0 (s (a (s (m 2 v2) v6) v3) v5)
def hw:=L v2 (k 170)
def hx:=L i5 i7
def fc:=L ik (m 2 (k 85))
def g5:=L (a (k 170) z1) v4
def hy:=E v5 (s (a (m 2 v4) v6) v2)
def hz:=L v5 (s (a (m 2 v2) v0) (m 4 v1))
def hA:=L ir (m 2 (k 85))
def hB:=E v6 z1
def eH:=L (m 2 (a (k 85) z1)) ik
def hC:=L v0 (a z1 (s v0 v1))
def hD:=L (s (s (s hZ (k 21)) (m 15 v16)) (m 20 i7)) (m 2 v8)
def hE:=L v8 (k 829)
def hF:=L (a (k 829) z1) v8
def hG:=L (s (s (s hZ (k 21)) (m 15 v16)) (m 20 i5)) (m 2 v8)
def hH:=L i8 i5
def b2:Int:=30000000040
def b3:Int:=30000020000
def b4:Int:=31668452
def b5:Int:=77987408
def b6:Int:=87405596
def b8:Int:=49371980
def bf:Int:=727493664
def bi:Int:=1513152
def bj:Int:=1827436
def bk:Int:=18560284
def bl:Int:=708672
def bm:Int:=9078920
def bt:Int:=30753209
def bu:Int:=230845958
def bv:Int:=24685990
def bw:Int:=987896
def bx:Int:=11637904
def bz:Int:=14405144
def bC:Int:=493948
def bH:Int:=494809442
def bI:Int:=862049356
def bL:Int:=116981112
def bM:Int:=131108394
def bN:Int:=1724098712
def bO:Int:=19943996
def bP:Int:=233962224
def bQ:Int:=262216788
def bR:Int:=34356280
def bS:Int:=45000000060
def bT:Int:=45000030000
def bU:Int:=47502678
def bV:Int:=90000060000
def bW:Int:=95005356
def bX:Int:=989618884
def cc:=-4985999
def cd:Int:=1481844
def ce:Int:=15000000020
def cf:Int:=15000010000
def cg:Int:=15834226
def ch:Int:=2126016
def ci:Int:=27236760
def cj:Int:=38993704
def ck:Int:=43702798
def cl:Int:=4539456
def cm:Int:=4939480
def cn:Int:=5482308
def co:Int:=55680852
def cp:Int:=74244272
def cq:Int:=90000000120
def cs:Int:=1063008
def ct:Int:=13618380
def cu:Int:=2269728
def cv:Int:=2741154
def cw:Int:=3543360
def cx:Int:=45394600
def cy:Int:=4640071
def cz:Int:=740667296
def cA:Int:=7565760
def cB:Int:=9137180
def cC:Int:=92801420
def cM:=-247404721
def cN:Int:=1091240496
def cO:Int:=115422979
def cP:Int:=1540478755
def cQ:Int:=17178140
def cR:Int:=346268937
def cS:Int:=9971998
def d0:Int:=123012836
def d1:Int:=1477235374
def d2:Int:=148115940
def d3:Int:=149585104
def d4:Int:=16054752
def d5:Int:=271488380
def d6:Int:=27840426
def d7:Int:=31596272
def d8:Int:=363746832
def d9:Int:=491799768
def da:Int:=4985999
def db:Int:=65714672
def dc:Int:=74057970
def dd:Int:=850343154
def de:Int:=85361392
def ds:=-9925479
def dt:=-9971998
def du:Int:=10803858
def dv:Int:=1134864
def dw:Int:=12192141
def dx:Int:=122928927
def dy:Int:=1232383004
def dz:Int:=134555692
def dA:Int:=1370577
def dB:Int:=177168
def dC:Int:=21607716
def dD:Int:=2269730
def dE:Int:=2963688
def dF:Int:=308095751
def dG:Int:=3601286
def dH:Int:=378288
def dI:Int:=4294535
def dJ:Int:=43215432
def dK:Int:=456859
def dL:Int:=509821338
def dM:Int:=5180487794
def dN:Int:=531504
def dO:Int:=6809190
def dP:Int:=740922
def dQ:Int:=7484858
def e1:=-1484428326
def e2:=-494264621
def e3:Int:=1356851778
def e4:Int:=2586148068
def e5:Int:=33529428
def e6:Int:=38496292
def e7:Int:=403667076
def e8:Int:=431024678
def e9:Int:=4539460
def ea:Int:=48768564
def eb:Int:=497650996
def ec:Int:=54297676
def ed:Int:=692537874
def ee:Int:=7202572
def ef:Int:=740583236
def eg:Int:=8318988
def eh:Int:=91416564
def ei:Int:=9280142
def eL:=-123012836
def eM:=-1232383004
def eN:Int:=103068840
def eO:Int:=117368032
def eP:Int:=1748463145
def eQ:Int:=215512339
def eR:Int:=2182480992
def eS:Int:=247404721
def eT:Int:=2491205966
def eU:Int:=297081010
def eV:Int:=409763090
def eW:Int:=6161915020
def fg:=-989618884
def fh:Int:=630000000840
def fi:Int:=630000420000
@[reducible] def c0:List FQ.C:=[p [fd,eI] [1,1],p [hS,gm] [1,1],p [eI,fd] [1,1],p [gA,gB] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fF,eI,fG] [1,1,1],p [fF,gS,gT] [1,1,1],p [hC,eI,fG] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gU,gV,gW,gX,gY,gZ] [12,-6,1,-6,2,10],p [eD,c,g3,g4,hf] [4,4,1,4,4],p [g3,g4,gm,hg,hh] [1,4,-4,4,4]]
@[reducible] def c3:List FQ.C:=[p [t,hT,hU,hV,hW] [4,4,4,1,4],p [N,bs,t,gM,gN,f3,gO] [14,6,2,2,1,4,6],p [eD,t,eJ,I,f7,fS,h1] [5,3,3,3,4,1,6],p [eD,c,h9,ha,fe,hb] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [t,eJ,I,f7,fS,hu,hv,hw] [3,3,5,6,1,-1,1,9],p [eD,eJ,f7,hy,hz,hA,fe,hB] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c5:List FQ.C:=[p [I,N,bs,t,gc,hI,hJ,hK,hL] [1,51,43,2,2,1,4,-1,1],p [dY,eJ,hM,hN,hO,hP,fe,hQ,hR] [10,135,-20,1,1,5,-135,65,80],p [N,bs,b1,t,ey,dX,fM,ez,gC] [14,6,1,2,2,2,5,-1,1],p [N,bs,b1,t,ey,dX,fM,ez,gD] [14,6,1,2,2,2,5,-1,1],p [N,b1,t,ey,dX,ez,fO,f3,fd] [8,6,2,2,12,-6,1,10,6],p [N,bs,b1,t,ey,dX,ez,fO,gI] [14,6,6,2,2,12,-6,1,10],p [N,bs,t,gc,dX,gP,gQ,f3,gR] [14,6,2,2,12,-6,1,10,6],p [ff,h3,h4,h5,h6,h7,fW,h8] [14,4,12,8,-3,6,6,12]]
@[reducible] def c6:List FQ.C:=[p [V,b,l,M,h,c,d,o,i,r,ba,cb,gk,q,gl] [1,cy,dK,dB,13574469,15706420,2909476,dD,dI,dH,693249,da,246974,16428668,8589070],p [U,b,l,M,h,c,d,o,i,r,ba,q,cb,gk,gl] [1,ce,ck,cg,e3,eP,cO,cf,e8,cj,67277846,2590243897,bH,bv,bI]]
@[reducible] def c7:List FQ.C:=[p [V,b,c,d,bh,o,g,e,I,bB,be,bY,em,f,D,bg] [1,cy,5359986,2909176,300,dD,246974,dG,3228935,5360735,3228635,4985099,-4985399,dK,dB,dH],p [V,b,c,d,bh,g,e,I,bB,be,bY,em,f,D,y,cG] [1,cy,5359986,2909176,300,246974,dG,3228935,5360735,3228635,4985099,-4985399,dK,dB,dD,dH],p [V,b,l,M,c,d,o,bF,e,i,b7,be,r,cb,gn,go] [2,ei,913718,354336,47118509,5818952,e9,5734871,4321900,2880672,21440540,5708398,756576,cS,5734871,bC],p [V,b,l,M,b1,N,d,e,i,e0,b7,be,bY,bK,y,cG] [12,co,cn,ch,83759788,212410228,34913712,5839212,13666716,bw,83752588,43795080,119105748,-24836957,ci,cl],p [V,b,l,M,b1,N,d,o,e,i,e0,b7,be,bY,gq,cG] [12,co,cn,ch,83759788,212410228,34913712,ci,5839212,13666716,bw,83752588,43795080,119105748,24836957,cl],p [V,b,l,h,c,d,bh,o,g,bb,j,r,cJ,q,A,dq] [12,co,cn,39880792,148589048,14969716,bO,ci,dE,cc,ch,cl,d0,eO,eN,dJ],p [V,b,l,b1,c,d,o,g,e,bb,j,r,cJ,q,A,gr] [4,bk,bj,2400,62825680,bx,bm,bw,bz,cc,bl,bi,54300276,db,bR,bO],p [V,b,l,h,N,t,bh,o,g,e,b7,bb,j,r,A,eK] [2,ei,913718,23655523,24936355,7756117,13575069,e9,bC,ee,3493415,dI,354336,756576,cQ,bt],p [V,b,l,c,d,o,g,e,bb,j,r,dn,bJ,fl,A,ej] [2,ei,913718,31412840,5818952,e9,bC,ee,dI,354336,756576,bt,32857336,13575069,cQ,27148938],p [V,b,l,c,d,o,g,ek,i,df,bb,j,r,cJ,eX,q] [4,bk,bj,62823280,bx,bm,bw,5545992,bz,2400,-4985399,bl,bi,54297876,bO,db],p [V,b,l,c,d,o,g,e,eY,bb,j,r,gy,bJ,A,ej] [2,ei,913718,21440842,5818952,e9,bC,ee,cS,dI,354336,756576,cQ,-4264800,cQ,27148938],p [V,b,l,M,h,c,d,bh,g,i,dr,b7,df,bb,y,cG] [6,d6,cv,cs,11670814,82564106,10257854,7199002,cd,dC,eg,69776000,58733422,12883605,ct,cu],p [V,b,l,M,h,c,d,bh,o,g,i,dr,b7,df,fm,fo] [6,d6,cv,cs,11670814,82564106,10257854,7199002,ct,cd,dC,eg,69776000,58733422,12883605,cu],p [U,b,c,d,bh,o,g,e,I,bB,be,bY,em,f,D,bg] [2,b2,2383840727,230838938,7020,b3,b8,bf,1600639053,123473699,1600632033,989597824,-989604844,b6,b4,b5],p [U,b,c,d,bh,g,e,I,bB,be,bY,em,f,D,y,cG] [2,b2,2383840727,230838938,7020,b8,bf,1600639053,123473699,1600632033,989597824,-989604844,b6,b4,b3,b5],p [U,b,l,M,h,c,d,o,bF,i,r,ba,q,cb,gn,go] [1,ce,ck,cg,e3,1317438467,cO,cf,e8,e8,cj,67277846,2590243897,bH,e8,bv],p [U,b,l,M,b1,N,bs,d,e,i,e0,be,bY,bK,y,cG] [6,cq,bQ,bW,42120,3833895676,3093053482,ed,325150860,672402612,b8,2209977336,5931175452,-1235933963,bV,bP],p [U,b,l,M,b1,N,bs,d,o,e,i,e0,be,bY,gq,cG] [6,cq,bQ,bW,42120,3833895676,3093053482,ed,bV,325150860,672402612,b8,2209977336,5931175452,1235933963,bP],p [U,b,l,h,c,t,bh,o,g,bb,j,r,cJ,q,A,dq] [6,cq,bQ,1979195648,8214460092,eU,bX,bV,d2,cM,bW,bP,eW,11582987846,5172296136,eR],p [U,b,l,b1,c,d,o,g,e,bb,j,r,cJ,q,A,gr] [2,b2,b6,14040,3496926290,bu,b3,b8,bf,cM,b4,b5,2713717596,dM,bN,bX],p [U,b,l,h,N,t,bh,o,g,e,b7,bb,j,r,A,eK] [1,ce,ck,1185449705,294875772,563006420,678429399,cf,bv,d8,171402073,eQ,cg,cj,bI,cP],p [U,b,l,c,d,o,g,e,bb,j,r,dn,bJ,fl,A,ej] [1,ce,ck,eP,cO,cf,bv,d8,eQ,cg,cj,cP,2590243897,678429399,bI,e3],p [U,b,l,c,d,o,g,i,df,bb,j,r,eX,ba,cJ,q] [2,b2,b6,3496912250,bu,b3,b8,bI,14040,-247401211,b4,b5,bX,dz,2713703556,dM],p [U,b,l,b1,c,d,o,g,e,bb,j,r,eX,bJ,A,hi] [2,b2,b6,14040,3496926290,bu,b3,b8,bf,cM,b4,b5,bX,dM,bN,2713717596],p [U,b,l,M,c,bs,d,g,i,bd,b7,eY,df,bb,y,cG] [1,ce,ck,cg,1857673668,109217543,cO,bv,d8,dz,e3,bH,bI,eQ,cf,cj],p [U,b,l,M,c,bs,d,o,g,i,bd,b7,eY,df,fm,fo] [1,ce,ck,cg,1857673668,109217543,cO,cf,bv,d8,dz,e3,bH,bI,eQ,cj]]
@[reducible] def c8:List FQ.C:=[p [V,b,l,M,N,dY,d,o,eB,bc,b7,be,bY,fX,bK,r,eG] [36,167042556,16446924,6378048,229404048,96362740,104741136,81710280,1688492,37701352,118824320,62038372,270116840,361795348,-120276695,13618368,ee],p [V,b,l,M,h,c,d,o,bF,e,i,g6,b7,be,bG,r,g7] [6,d6,cv,cs,4772346,12900634,17456856,ct,59552874,2919606,6833358,bC,54776928,21897540,-27306697,cu,59552874],p [V,b,l,M,c,N,dY,d,o,bF,cY,i,cI,bG,r,ba,g8] [4,bk,bj,bl,7317428,23568120,12351100,bx,bm,cm,2247260,cQ,49580876,ds,bi,2772996,bC],p [V,b,l,M,h,c,N,d,o,bF,e,I,be,cI,bG,r,g9] [4,bk,bj,bl,7406820,17196388,23127960,bx,bm,14818440,bz,bR,bR,10065036,ds,bi,bC],p [V,b,l,M,N,dn,d,o,e,cY,i,bB,cI,bG,r,ga,gb] [4,bk,bj,bl,3819800,4800,bx,bm,883318,9748272,13521826,7312628,34767236,ds,bi,7406820,bC],p [V,b,l,M,h,c,d,o,bF,e,I,b7,be,bG,r,gd,gf] [1,cy,dK,dB,2647696,4831014,2909476,dD,9878960,dG,3649590,4190008,6119330,-3087175,dH,123487,2423221],p [V,b,l,M,h,d,o,i,b7,bK,r,ba,cZ,dp,cb,gg,q] [54,250563834,24670386,9567072,113295943,157111704,122565420,231904890,538129218,dI,20427552,37435446,2576721,13742512,939191406,33044382,349018854],p [V,b,l,M,c,N,d,o,e,I,be,bK,r,cZ,dp,cb,gh] [545,2528838695,248988155,96556560,4958168510,5298745160,1585664420,1237002850,1962700870,9571326070,7126184610,-584292015,206166960,28539767,25840432,2555409355,1895574880],p [V,b,l,M,d,o,i,b7,bK,r,ba,dp,cb,gi,gj,q,ff] [98,454726958,44772182,17362464,285128648,222433540,420864430,1183893517,146404445,37072224,67938402,29280889,2245481242,439213335,63639215,426115947,915124480],p [V,b,l,M,h,c,d,o,bF,e,I,b7,be,cI,bG,r,gp] [4,bk,bj,bl,10776860,23705308,bx,bm,34576360,bz,14598360,16387880,24477320,186076,ds,bi,bC],p [V,b,l,h,c,d,bh,o,e,eB,bb,j,r,q,A,cK,cL] [4,bk,bj,53309980,11660336,1367620,10270284,bm,bz,bw,19251763,bl,bi,24633536,bR,84313648,42650772],p [V,b,l,h,c,d,bh,o,e,bb,j,r,q,A,cK,cL,gw] [4,bk,bj,51828136,25490880,3343412,8294492,bm,bz,19251763,bl,bi,32536704,bR,100119984,42650772,bC],p [V,b,l,h,c,d,bh,o,e,bb,j,r,q,A,cK,cL,cZ] [12,co,cn,155484408,66593680,5090756,29822956,ci,dJ,66399379,ch,cl,77852192,eN,325057352,103254916,cd],p [V,b,l,h,c,d,bh,o,e,bb,j,r,q,A,cK,cL,gx] [12,co,cn,155484408,56714720,151276,34762436,ci,dJ,67634249,ch,cl,58094272,eN,320117872,108194396,cd],p [V,b,l,h,d,o,g,dr,b7,bb,j,r,dn,q,fj,fk,eG] [18,83521278,8223462,120646890,52370568,40855140,844246,388402682,105687122,38650815,3189024,6809184,82577540,190028902,269812282,18006430,dG],p [x,j,w,h,c,eZ,d,f,g,e,I,bd,bp,y,fp,el] [1,dK,dB,13574419,2131351,da,2909476,dD,246974,dG,7839598,16428668,cy,13784997,dH,8589070],p [x,j,w,h,c,d,b9,f,g,e,I,bd,bp,y,fs,B,el] [12,cn,ch,162893028,25576212,14969716,bO,ci,dE,dJ,14299192,eO,co,205307956,da,cl,d0],p [x,w,h,c,d,b9,f,g,e,I,bd,bp,fu,eo,f0,D,B] [12,ch,80597908,148589048,14969716,bO,ci,dE,dJ,14299192,eO,co,40717716,82295120,cc,cn,cl],p [x,b,c,d,f,g,cY,i,es,bB,br,J,et,eu,ev,q,fD] [1,cy,14320572,2909476,dD,246974,12189221,dG,650,1385198,cc,8033214,dK,dB,dH,16428668,da],p [x,b,h,N,b9,f,g,cY,i,dr,br,cF,J,et,eu,ev,fE] [3,13920213,38616340,19631588,8728428,dO,dP,2106917,du,4159494,6658353,8500970,24099642,dA,dN,dv,40889691],p [x,b,h,c,d,b9,f,g,e,br,J,et,eu,ev,bJ,A,fH] [3,13920213,9970048,37147262,3742429,da,dO,dP,du,cc,24099642,dA,dN,dv,29342008,25767210,bt],p [x,b,j,h,bs,d,f,g,e,J,bA,bg,bn,gJ,gK,A,gL] [4,bk,bj,ec,db,bx,bm,bw,bz,32132856,cc,bl,bi,128540352,54300276,bR,bO],p [x,b,j,h,c,d,b9,f,g,J,bA,bg,bn,fP,q,A,dq] [12,co,cn,162893028,148589048,14969716,bO,ci,dE,96398568,cc,ch,cl,d0,eO,eN,dJ],p [U,b,l,M,bs,dY,d,o,eB,bc,b7,be,bY,fX,bK,r,eG] [6,cq,bQ,bW,400324506,1609613498,ed,bV,26866996,633111716,507970744,1030235774,5969792434,4596404810,-2008437595,bP,121248944],p [U,b,l,M,c,d,o,bF,e,I,bd,g6,b7,be,bG,r,g7] [3,bS,bM,bU,1419039925,cR,bT,2965587726,498776736,1922785077,2595187689,bv,2965566666,1104988668,-1359363913,bL,2965587726],p [U,b,l,M,b1,c,d,o,bF,e,i,be,cI,hc,bG,r,g8] [2,b2,b6,b4,246830191,729916126,bu,b3,246859900,602103420,125390244,736659112,2100444685,370333599,e2,b5,bv],p [U,b,l,M,c,d,o,bF,e,I,bd,b7,be,cI,bG,r,g9] [2,b2,b6,b4,1593911736,bu,b3,740579700,bf,2094315104,370216392,370275810,bN,495899084,e2,b5,bv],p [U,b,l,M,c,dn,d,o,e,i,bB,be,cI,bG,r,ga,gb] [4,60000000080,174811192,63336904,1459716674,56160,461691916,60000040000,1450952791,4034537,59418,1720034466,3460453328,-988529242,155974816,740551620,b8],p [U,b,l,M,h,d,o,bF,e,i,bB,b7,bG,r,gd,q,gf] [1,ce,ck,cg,307375646,cO,cf,987439600,240316882,123429950,615189456,372571701,-308574875,cj,12342995,2217672196,245770258],p [U,b,l,M,h,d,o,i,b7,bK,r,ba,cZ,q,dp,cb,gg] [135,2025000002700,5899877730,2137620510,50906927254,15582102165,2025001350000,58188331530,111794390571,1077561695,5264150040,9082509210,646537017,237888535524,3448197424,234898899090,8305057656],p [U,b,l,M,d,o,e,cY,I,bB,bK,r,cZ,q,dp,cb,gh] [545,8175000010900,23818024910,8629653170,62905523555,8175005450000,198242023440,119638869605,122868448275,592685347295,-58104099370,21251568680,2842136716,1411682923865,2589863706,254534765290,188522981690],p [U,b,l,M,d,o,i,b7,bK,r,ba,q,dp,cb,gi,gj,ff] [98,1470000001960,4282874204,1551754148,11311451942,1470000980000,42240418444,117444899629,15526574615,3821382992,6593228908,136399002277,3105314923,234810220696,46579723845,6896717749,101838058492]]
@[reducible] def c9:List FQ.C:=[p [U,b,l,M,c,d,o,e,e0,bK,r,cZ,bJ,hd,A,ej,he] [150,2250000003000,6555419700,2375133900,161897739514,17313446850,2250001500000,48663538608,245770258,-35840995285,5849055600,1482793863,388536584550,118623509040,132256646496,196113797385,322152328740],p [U,b,l,M,c,d,o,bF,e,I,bd,b7,be,cI,bG,r,gp] [2,b2,b6,b4,2087631536,bu,b3,1728019300,bf,2094315104,1357655992,1357715410,1230378912,2179284,e2,b5,bv],p [U,b,l,h,c,t,bh,o,e,eB,bb,j,r,q,A,cK,cL] [3,bS,bM,3996497364,996795306,420086395,766355332,bT,cN,dc,1447633882,bU,bL,4705310363,e4,6334716950,3204387460],p [U,b,l,h,c,t,bh,o,e,bb,j,r,q,A,cK,cL,gw] [3,bS,bM,3885410409,2181722826,271970455,618239392,bT,cN,1447633882,bU,bL,5297774123,e4,7519644470,3204387460,37028985],p [U,b,l,h,c,t,bh,o,e,bb,j,r,q,A,cK,cL,cZ] [2,b2,b6,2590273606,1207621984,263600270,494446228,b3,bf,1109090863,b4,b5,3202702882,bN,5424529480,1724825140,bv],p [U,b,l,h,c,t,bh,o,e,bb,j,r,q,A,cK,cL,gx] [3,bS,bM,3885410409,1441143126,518830355,865099292,bT,cN,1694493782,bU,bL,4310334523,e4,8013364270,2710667660,37028985],p [U,b,l,h,d,o,g,dr,b7,bb,j,r,dn,q,fj,fk,eG] [3,bS,bM,2517267135,cR,bT,13433498,6495555274,1250165839,646537017,bU,bL,1373658628,6520565852,4515651926,303122360,60624472],p [U,b,l,h,d,o,g,ek,hj,b7,hk,hl,j,r,hm,q,hn] [3,bS,bM,2517267135,cR,bT,13433498,1070536268,303122360,1250165839,6495555274,646537017,bU,bL,5121896646,6217443492,60624472],p [z,j,w,c,eZ,d,f,g,e,I,bd,bp,y,b0,fp,el] [1,ck,cg,1130222034,bH,cO,cf,bv,d8,989576854,1851626210,ce,15916887305,738617687,cj,bI],p [z,j,w,c,t,b9,f,g,e,I,bd,bp,y,b0,fs,B,el] [6,bQ,bW,6484251194,eU,bX,bV,d2,eR,1978985588,7151281724,cq,97480561598,4431706122,eS,bP,eW],p [z,w,c,t,b9,f,g,e,i,bd,bp,y,b0,eo,f0,D,B] [6,bW,18808081234,eU,bX,bV,d2,91016276,2091464716,989366704,cq,85156731558,10593621142,eW,cM,bQ,bP],p [z,b,c,dY,d,f,g,e,es,b0,br,cF,dS,J,et,eu,ev] [3,bS,4683740136,63045,cR,bT,dc,cN,1293074034,2215853061,e1,bH,1787820431,2421634281,bM,bU,bL],p [z,b,j,b1,c,t,b9,f,g,J,bA,bg,bn,eA,q,A,dq] [6,cq,bQ,10593621142,8214460092,eU,bX,bV,d2,4843268562,cM,bW,bP,eW,11582987846,5172296136,eR]]
@[reducible] def c10:List FQ.C:=[p [V,b,l,N,t,bh,o,g,e,gs,b7,j,r,cJ,A,gu,gv,eK] [3,13920213,dA,60075373,14872867,23601295,dO,dP,du,32244593,14956197,dN,dv,25767210,25767210,32244593,32244593,88090481],p [x,j,w,h,c,bq,t,cr,f,g,e,i,bc,bp,y,fq,fr,en] [20,cB,cw,d5,d3,eh,d4,cp,cx,cm,e5,e6,d7,cC,178162812,dw,cA,d0],p [x,j,w,h,c,bq,t,cr,f,g,e,i,bc,bp,y,ft,B,en] [20,cB,cw,d5,d3,eh,d4,cp,cx,cm,e5,e6,d7,cC,178162812,dw,cA,d0],p [x,j,w,h,c,d,f,e,bZ,I,bd,bD,bp,fu,eo,fv,fw,B] [4,bj,bl,36477656,32200904,bx,bm,bz,bw,33334184,64726776,bw,bk,13572572,16832124,31798748,6961791,bi],p [x,b,h,c,d,b9,f,g,e,I,bd,y,br,D,dh,fy,bn,cD] [6,d6,81446514,12788106,dQ,cS,ct,cd,dC,7149596,58684016,74813552,dt,cv,cs,bt,cu,bt],p [x,b,h,c,d,b9,f,g,e,I,bd,y,br,fA,cE,bg,di,cD] [6,d6,81446514,12788106,dQ,cS,ct,cd,dC,7149596,58684016,74813552,dt,bt,cv,cs,cu,bt],p [x,b,h,c,d,b9,f,g,e,I,bd,y,br,fC,cE,ep,er,cD] [6,d6,81446514,12788106,dQ,cS,ct,cd,dC,7149596,58684016,74813552,dt,bt,cv,cs,cu,bt],p [x,h,c,bs,d,b9,f,g,i,bd,bp,br,fL,cU,dR,cV,cD,gz] [6,81446514,63153134,50365028,dQ,cS,ct,cd,dC,eg,d6,dt,cv,cs,13015614,cu,bt,22409591],p [x,h,c,d,b9,f,g,e,i,bB,br,dS,cU,dR,cV,dT,dU,f1] [6,49282104,42130114,dQ,cS,ct,cd,11922711,9685005,32164410,dt,29342008,cs,13015614,cu,cv,5602464,-27840426],p [x,c,d,f,g,cY,i,es,bB,br,cU,cV,dT,dU,dV,dW,q,fD] [3,42961716,8728428,dO,dP,36567663,du,1950,4155594,-14957997,dN,dv,dA,2801232,-1867736,cy,49286004,14957997],p [x,h,N,b9,f,g,cY,i,dr,br,cF,cU,cV,dT,dU,dV,dW,fE] [3,38616340,19631588,8728428,dO,dP,2106917,du,4159494,6658353,8500970,dN,dv,dA,2801232,-1867736,cy,40889691],p [x,h,c,d,b9,f,g,e,br,cU,cV,dT,dU,dV,dW,bJ,A,fH] [3,9970048,37147262,3742429,da,dO,dP,du,cc,dN,dv,dA,2801232,-1867736,cy,29342008,25767210,bt],p [x,h,c,d,b9,f,g,e,i,bB,bp,br,dS,cU,cV,dT,dU,f2] [6,49282104,42130114,dQ,cS,ct,cd,11922711,9685005,32164410,14824812,dt,29342008,cs,cu,cv,5602464,13015614],p [x,b,w,h,N,t,f,g,e,i,bc,y,ca,gE,bo,gF,D,B] [4,bk,bl,35681780,16619104,25593888,bm,bw,9032292,5372852,7870192,20839320,18615896,9417604,-26486088,4321949,bj,bi],p [x,b,j,w,h,c,N,t,f,g,e,i,bc,y,ca,bo,gG,di] [20,cC,cB,cw,197244108,75340832,17172292,90299024,cx,cm,59287866,12737854,ea,de,cp,eL,dw,cA],p [x,b,h,c,N,t,f,g,e,i,bc,y,ca,bo,gH,D,dh,fN] [20,cC,197244108,75340832,17172292,90299024,cx,cm,59287866,12737854,ea,de,cp,eL,dw,cB,cw,cA],p [x,b,j,c,d,f,g,e,W,J,bA,bg,bn,fP,q,A,f4,eA] [4,bk,bj,62825680,bx,bm,bw,bz,bO,72020848,cc,bl,bi,19946596,db,bR,bO,ec],p [x,b,j,h,c,t,b9,f,g,e,y,W,bA,bg,bn,q,A,f5] [20,cC,cB,d5,d3,d4,cp,cx,cm,72025720,de,eL,dw,cw,cA,d7,171781400,d0],p [x,b,j,h,c,N,t,b9,f,e,bZ,y,W,bA,bg,bn,A,f6] [4,bk,bj,309214412,13027956,188620324,83933924,95571828,bm,bz,bw,221795984,-126964420,40824123,bl,bi,bR,127952316],p [x,b,j,h,c,t,b9,f,g,ek,y,W,bA,bg,bn,q,dq,fQ] [20,cC,cB,d5,d3,d4,cp,cx,cm,171781400,de,eL,dw,cw,cA,d7,72025720,d0],p [x,b,j,h,c,d,f,g,e,W,J,bA,bg,bn,bJ,eC,A,h0] [4,bk,bj,ec,62825680,bx,bm,bw,bz,bO,72020848,cc,bl,bi,db,bO,bR,cp],p [x,b,w,h,bs,d,f,bZ,bd,bD,dj,W,cW,J,bE,D,B,fR] [324,1503383004,57402432,2315491544,1392193696,942670224,735392520,15196428,148366248,662086984,1743308044,4907149316,780060376,5443827792,-1082490255,148022316,122565312,64823148],p [x,b,w,f,i,cX,bo,J,cH,D,B,ba,fT,f8,fU,q,fV,fW] [7,32480497,1240176,15888110,30061745,25378148,93714359,142148624,-25662546,3198013,2648016,4852743,8935825,864409,51771135,106064851,33171831,20366332],p [x,b,w,h,d,f,i,W,J,bE,D,B,ba,eE,dZ,fU,q,h2] [4,bk,bl,29820356,53717768,bm,cQ,22320698,76774252,ds,bj,bi,2772996,17381218,bC,41858538,db,42079864],p [x,b,w,h,bq,d,f,i,bo,J,cH,D,B,ba,f8,q,dk,eF] [84,389765964,14882112,1140251196,46612540,244395984,190657320,360740940,267515860,1209821696,-66878965,38376156,31776192,58232916,31412840,1380008112,1407821656,42079864],p [x,b,w,h,c,bq,d,f,i,y,bo,cH,D,B,ba,q,dk,f9] [4,bk,bl,ec,62825680,cQ,bx,bm,cQ,2223424,-17178140,dI,bj,bi,2772996,db,37122136,bw],p [x,b,w,h,c,d,f,e,W,cW,J,bE,D,B,dZ,bJ,eC,A] [4,bk,bl,ec,10745800,bx,bm,bz,8367852,31334064,48868560,ds,bj,bi,bC,-59621584,3428372,bR],p [x,b,w,h,c,d,f,i,W,J,bE,D,B,ba,fY,q,dk,eF] [8,37120568,1417344,177307912,122215732,23275808,18157840,bR,-17178140,29909432,12883605,3654872,3026304,5545992,1717814,165785624,160134972,1459836],p [x,b,w,h,N,d,f,i,b0,cX,bo,J,cH,D,B,ba,fa,fb] [12,co,ch,91139788,46315140,34913712,ci,51534420,243459156,123232916,311085228,225637360,-44594877,cn,cl,eg,73431960,dE],p [x,b,w,N,bs,d,f,i,b0,cX,bo,J,cH,D,B,ba,fa,fb] [12,co,ch,46315140,91139788,34913712,ci,51534420,152319368,123232916,311085228,225637360,-44594877,cn,cl,eg,73431960,dE],p [x,b,j,w,h,N,bs,d,f,bZ,i,bD,dj,W,cW,J,fZ,B] [4,bk,bj,bl,51984328,51325244,458612,bx,bm,bw,bz,1848664,1325452,3115588,28683160,33062224,6961791,bi],p [x,b,j,w,h,N,bs,d,f,bZ,i,bD,dj,W,cW,J,B,g0] [4,bk,bj,bl,51984328,51325244,458612,bx,bm,bw,bz,1848664,1325452,3115588,28683160,33062224,bi,6961791]]
@[reducible] def c11:List FQ.C:=[p [x,j,w,h,c,t,f,g,e,i,bc,cX,ca,bo,dl,g1,f1,dm] [14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,-48536532,13634539,-79196642,-64960994,5296032],p [x,j,w,h,c,t,f,g,e,i,bc,cX,ca,bo,dl,dV,dW,dm] [42,19188078,7441056,443198934,255478044,87213966,95328660,10372908,132232050,19021962,107565672,22220685,104705979,-145609596,40903617,-172628932,64960994,15888096],p [x,j,w,h,c,t,f,g,e,i,bc,cX,ca,bo,dl,g2,f2,dm] [14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,-48536532,13634539,14235648,64960994,5296032],p [U,b,l,eZ,bh,o,g,e,gs,b7,j,r,cJ,q,A,gu,gv,eK] [1,ce,ck,2012419609,cO,cf,bv,d8,1748456125,494802422,cg,cj,bI,1633749559,bI,1748456125,1748456125,3612335229],p [z,j,w,c,bq,t,cr,f,g,e,I,bc,bp,y,b0,fq,fr,en] [2,b6,b4,2983005734,d9,dL,cz,b3,b8,bf,eb,ef,b2,30850343194,d1,dx,b5,dy],p [z,j,w,c,bq,t,cr,f,g,e,I,bc,bp,y,b0,ft,B,en] [2,b6,b4,2983005734,d9,dL,cz,b3,b8,bf,eb,ef,b2,30850343194,d1,dx,b5,dy],p [z,j,w,c,d,f,e,bZ,I,bd,bD,bp,y,b0,eo,fv,fw,B] [2,b6,b4,5019613056,bu,b3,bf,b8,501914896,2077897668,b8,b2,28385577186,3053218146,1526610792,1582082644,346148681,b5],p [z,b,h,c,d,f,g,i,bd,y,b0,br,cF,D,dh,fy,bn,cD] [3,bS,3171973786,6067830446,cR,bT,dc,cN,e7,3740280739,5387826847,e1,bH,bM,bU,cP,bL,cP],p [z,b,h,c,d,f,g,i,bd,y,b0,br,cF,fA,cE,bg,di,cD] [3,bS,3171973786,6067830446,cR,bT,dc,cN,e7,3740280739,5387826847,e1,bH,cP,bM,bU,bL,cP],p [z,b,h,c,d,f,g,i,bd,y,b0,br,cF,fC,cE,ep,er,cD] [3,bS,3171973786,6067830446,cR,bT,dc,cN,e7,3740280739,5387826847,e1,bH,cP,bM,bU,bL,cP],p [z,b1,c,d,f,g,i,es,bp,b0,br,cF,dS,fL,cU,dR,cV,cD] [3,532313898,4417520142,cR,bT,dc,cN,201833538,bS,1683539163,e1,bH,2053977380,bM,bU,44228658963,bL,412573296],p [z,b,w,N,t,b9,f,g,e,I,bD,y,b0,hp,W,f0,D,B] [6,cq,bW,14898925107,4512469748,5205007622,bV,d2,eR,10393659501,5188651879,5534035196,4431706122,7457514335,-5188651879,1860289648,bQ,bP],p [z,b,j,w,b1,c,t,b9,f,g,e,I,bD,y,b0,W,hq,di] [2,b2,b6,b4,d9,eT,dL,cz,b3,b8,bf,1973050300,dy,dd,985435606,eM,dx,b5],p [z,b,b1,c,t,b9,f,g,e,I,bD,y,b0,W,hr,D,dh,fN] [2,b2,d9,eT,dL,cz,b3,b8,bf,1973050300,dy,dd,985435606,eM,dx,b6,b4,b5],p [z,b,j,bq,t,cr,f,g,e,I,bc,y,ca,bo,hs,bg,bn,ht] [16,240000000320,699244768,9900409612,10158722116,5811198424,240000160000,394975840,5819949312,3638788136,5810525944,24700779636,3097145678,-18808081234,2474934283,253347616,623899264,14915028670],p [z,b,j,b1,c,d,f,g,e,W,J,bA,bg,bn,eA,q,A,f4] [2,b2,b6,5180571854,3496926290,bu,b3,b8,bf,bX,3593660622,cM,b4,b5,3703336480,dM,bN,bX],p [z,b,j,b1,c,t,b9,f,g,e,y,W,bA,bg,bn,q,A,f5] [2,b2,b6,d1,1505770360,dL,cz,b3,b8,bf,dd,eM,dx,b4,b5,2217818610,bN,dy],p [z,b,j,h,c,N,t,b9,f,e,bZ,y,W,bA,bg,bn,A,f6] [2,b2,b6,11290942486,664530204,7544417958,4552574210,4783420168,b3,bf,b8,11104383026,-6359402940,2045561403,b4,b5,bN,6408774920],p [z,b,j,b1,c,t,b9,f,g,ek,y,W,bA,bg,bn,q,dq,fQ] [2,b2,b6,d1,1505770360,dL,cz,b3,b8,bN,dd,eM,dx,b4,b5,2217818610,bf,dy],p [z,b,j,c,d,f,g,e,b0,W,J,bA,bg,bn,eA,bJ,eC,A] [2,b2,b6,8677498144,bu,b3,b8,bf,5180571854,bX,3593660622,cM,b4,b5,3703336480,-84060,bX,bN],p [z,b,w,c,d,f,bZ,bd,bD,b0,dj,W,cW,J,bE,D,B,fR] [162,2430000003240,2565144612,183563241624,18698522598,2430001620000,725408892,6866674608,33349368728,224342565770,87592484144,246522100036,38765225552,273442514670,-54227815065,7079853276,6316980048,3273721488],p [z,b,w,d,f,i,W,J,bE,D,B,ba,hx,dZ,fc,g5,q,fV] [4,60000000080,63336904,461691916,60000040000,bN,2953834510,9136514728,-1353487305,174811192,155974816,269111384,2460114710,b8,7874700168,12795572702,7900860878,1459832252],p [z,b,w,h,bq,d,f,i,J,D,B,ba,f8,fc,q,eF,dk] [42,fh,665037492,2710509994,17484631450,4847765118,fi,18103036476,33902879934,1835517516,1637735568,2825669532,eP,33732452848,108790243674,2460114710,90720522364],p [z,b,w,bq,d,f,i,bo,J,cH,D,B,ba,fT,fc,g5,q,f9] [2,b2,b4,2507307406,bu,b3,bI,-758844261,96734332,cM,b6,b5,dz,eP,4974161664,3432108709,3432024649,b8],p [z,b,w,b1,c,d,f,i,W,J,bE,D,B,ba,dZ,eH,q,f4] [2,b2,b4,6168011454,2460114710,bu,b3,bI,1977058484,5568539822,e2,b6,b5,dz,bv,4690776080,dM,1730198584],p [z,b,w,d,f,i,b0,W,J,bE,D,B,ba,eE,eH,q,hD,hE] [62,930000001240,981722012,7156224698,930000620000,26723530036,32258752906,99067347402,248181803278,-41160848231,2709573476,2417609648,4171226452,65576045522,52040501834,128336368708,3349130188,5167728996],p [z,b,w,b1,c,d,f,i,W,J,bE,D,B,ba,eE,q,f5,hF] [6,cq,bW,728369642,10490778870,ed,bV,e4,-734479828,3374308906,-742214163,bQ,bP,e7,3703336480,15541463382,4437816308,d2],p [z,b,w,c,d,f,i,W,J,bE,D,B,ba,eE,eH,q,f6,hG] [6,cq,bW,12795572702,ed,bV,e4,3335877576,11515023714,-1482793863,bQ,bP,e7,5302912162,6286434612,18249077668,1226454886,dc],p [z,b,w,c,d,f,e,b0,W,J,bE,D,B,dZ,eH,bJ,eC,A] [2,b2,b4,8628126164,bu,b3,bf,6168011454,1977058484,5568539822,e2,b6,b5,bv,4690776080,-987523660,1730198584,bN],p [z,b,w,h,c,d,f,i,W,J,bE,D,B,ba,fY,q,dk,eF] [20,300000000400,316684520,2468633380,34107213544,2308459580,300000200000,8620493560,-4310246780,7523734980,3232685085,874055960,779874080,1345556920,e8,60425371500,40067916300,368329556],p [z,b,w,c,bq,d,f,i,y,bo,cH,D,B,ba,hH,q,dk,f9] [16,240000000320,253347616,39793293312,3941924100,1846767664,240000160000,6896394848,6786348360,-9850865596,3939951773,699244768,623899264,1076445536,5908941496,47352843848,23676758164,394975840],p [z,b,w,b1,c,d,f,i,b0,cX,bo,J,cH,D,B,ba,fa,fb] [2,b2,b4,1557284228,1474766896,bu,b3,bI,dM,2055278536,5182316596,3757941902,-741124521,b6,b5,dz,1230378912,b8]]
@[reducible] def c12:List FQ.C:=[p [z,b,j,w,b1,c,d,f,e,bZ,i,bD,dj,W,cW,J,fZ,B] [42,fh,1835517516,665037492,35373039460,5144575524,4847765118,fi,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,7269122301,1637735568],p [z,b,j,w,b1,c,d,f,e,bZ,i,bD,dj,W,cW,J,B,g0] [42,fh,1835517516,665037492,35373039460,5144575524,4847765118,fi,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,1637735568,7269122301],p [z,j,w,b1,c,t,f,g,e,i,bc,b0,ca,bo,dl,g1,f1,dm] [2,b6,b4,819610240,eT,758772926,b3,b8,480088943,eS,eV,1152434576,bH,-904572532,eV,-30194722250,-30000000040,b5],p [z,j,w,b1,c,t,f,g,e,i,bc,b0,ca,bo,dl,dV,dW,dm] [6,bQ,bW,2458830720,7473617898,2276318778,bV,d2,1440266829,742214163,1229289270,3457303728,1484428326,-2713717596,1229289270,-60584166710,b2,bP],p [z,j,w,b1,c,t,f,g,e,i,bc,b0,ca,bo,dl,g2,f2,dm] [2,b6,b4,819610240,eT,758772926,b3,b8,480088943,eS,eV,1152434576,bH,-904572532,eV,194722210,b2,b5]]
@[reducible] def c13:List FQ.C:=[p [x,b,h,c,bq,t,cr,f,g,e,i,bc,y,dg,D,dh,fx,bn,cT] [20,cC,d5,d3,eh,d4,cp,cx,cm,e5,e6,d7,de,ea,cB,cw,bt,cA,bt],p [x,b,h,c,bq,t,cr,f,g,e,i,bc,y,dg,fz,cE,bg,di,cT] [20,cC,d5,d3,eh,d4,cp,cx,cm,e5,e6,d7,de,ea,bt,cB,cw,cA,bt],p [x,b,h,c,bq,t,cr,f,g,e,i,bc,y,dg,fB,cE,ep,er,cT] [20,cC,d5,d3,eh,d4,cp,cx,cm,e5,e6,d7,de,ea,bt,cB,cw,cA,bt],p [x,h,c,N,bq,d,cr,f,g,e,bc,bB,bp,ew,fI,fJ,dR,fK,cT] [2,25188072,13341251,344218,6052366,832953,da,e9,bC,ee,5072458,1960766,ei,2046275,913718,354336,15463362,756576,2781206],p [z,b,c,bq,d,f,g,e,I,bc,y,b0,dg,ew,D,dh,fx,bn,cT] [2,b2,2752159776,d9,bu,b3,b8,bf,eb,ef,dd,d1,fg,cz,b6,b4,dF,b5,dF],p [z,b,c,bq,d,f,g,e,I,bc,y,b0,dg,ew,fz,cE,bg,di,cT] [2,b2,2752159776,d9,bu,b3,b8,bf,eb,ef,dd,d1,fg,cz,dF,b6,b4,b5,dF],p [z,b,c,bq,d,f,g,e,I,bc,y,b0,dg,ew,fB,cE,ep,er,cT] [2,b2,2752159776,d9,bu,b3,b8,bf,eb,ef,dd,d1,fg,cz,dF,b6,b4,b5,dF],p [z,b1,c,t,b9,f,g,e,I,bD,bp,b0,cF,dS,fI,fJ,dR,fK,ho] [1,311993658,1245602983,131981742,eS,cf,bv,d8,788243828,550097728,ce,426624029,100897669,110156290,ck,cg,15292984049,cj,137524432]]
end _F589_0
private theorem _k0:FQ.allOk 1 _F589_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F589_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 5 _F589_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 6 _F589_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 7 _F589_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 8 _F589_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 14 _F589_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 15 _F589_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F589_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 16 _F589_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 17 _F589_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F589_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 17 _F589_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _F589_0.c13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At256x65_0:Rules53 .a 256 ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX;have m3:=h.limit;have m4:=h.cz;have m5:=h.bi;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j1,o1⟩|⟨q3,q4,j1,o1,o8⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·exact FQ.g15 _k7 0 w6 w8 m5 m7 m4 t9 t6 un ue ezr erz q3 q4 j1 o1
  ·exact FQ.g15 _k7 1 w6 w8 m5 m7 t9 t6 un ue ezr erz q3 q4 j1 o1 o8
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
   ·exact FQ.g16 _k8 0 w6 w7 m1 w3 h.q.hr m5 m4 t8 av ez ezr erz hz.hw q3 q4 q8
   ·exact FQ.g16 _k8 1 w6 w7 m1 w1 w8 m5 m4 m3 t6 ut rb ez ezr q3 q4 q8
   ·exact FQ.g16 _k8 2 w6 w7 m1 w8 w3 h.q.hr m5 m4 m3 re ut erz q3 q4 q0 q9
   ·exact FQ.g16 _k8 3 w6 w7 m1 w1 w8 w3 m5 m4 m3 t6 un ezr erz q3 q4 q9
   ·exact FQ.g16 _k8 4 w6 w7 m1 w3 h.q.ha m5 m4 t6 re ut ue erz q3 q4 j2 q9
   ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
    ·exact _P fun z=>FQ.f8 _k5 0 w0 w3 h.q.hv.2 h.b0 m7 az hz.hw q3 q1
    ·exact _P fun z=>FQ.f1 _k0 0 q0 q1
    ·rcases step53 k (71) with q2|q2
     ·exact FQ.g16 _k8 5 w6 w7 m1 w1 w8 m5 m4 m3 t6 un ez ezr q3 q4 q9 q2
     ·rcases step53 p (974) with q6|q6
      ·rcases h.vCases with q7|⟨q7,j7,j9,y3,o9,t1⟩
       ·exact FQ.g16 _k8 6 w6 w7 m1 w1 m5 m4 ut ez q3 q4 q0 q9 q1 q2 q6 q7
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q7
        exact _P fun z=>FQ.f8 _k5 1 w0 h.q.hv.2 q3 q9 q1 q6 q7 j7 vr
      ·rcases step53 a (2) with q7|q7
       ·exact FQ.g16 _k8 7 w6 w7 m1 w8 w3 m5 m4 t6 un ezr q3 q4 q9 q1 q2 q7
       ·rcases step53 p (975) with j4|j4
        ·rcases h.vCases with j5|⟨j5,t0,t2,t3,t4,t5⟩
         ·rcases step53 r (1) with y6|y6
          ·exact FQ.g16 _k8 8 w6 w7 m1 m5 m4 ut ez q3 q4 q0 q1 q2 q7 j4 j5 y6
          ·exact FQ.g14 _k6 0 w6 w7 m1 w1 w8 m5 m4 ut q4 q0 q2 q6 j5 y6
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j5
          exact _P fun z=>FQ.f1 _k0 1 q7 t0
        ·exact FQ.g15 _k7 2 w6 w7 m1 w8 m5 m4 m3 t6 ut ez ezr q4 q2 q7 j4
   ·exact FQ.g16 _k8 9 w6 w7 m1 w1 w8 m5 m4 m3 t6 un ez ezr erz q3 q4 q9
  ·exact FQ.g15 _k7 3 w6 w7 m1 w0 w3 m5 t6 ut rb ez ezr erz q3 q4 j1
  ·exact FQ.g15 _k7 4 w6 w7 m1 w0 w3 m5 m4 t6 ut rb ez ezr erz q3 q4
  ·rcases splitGap53 h.q.hp (by decide) (31) with q0|q0
   ·exact _P fun z=>FQ.f6 _k3 0 w3 ez kwz q3 q0
   ·rcases h.neg hz with q1|⟨q1,j0⟩
    ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
     ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
      ·rcases h.zeros60 with ⟨q7,j7⟩|⟨q7,j7⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩
       ·exact FQ.g15 _k7 5 w6 w7 w1 w8 m5 m7 m4 t9 q3 q4 j1 q0 q2 q6 q7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 w (0) with j5|j5
         ·exact FQ.g15 _k7 6 w6 w7 w0 w8 m5 m4 t9 t6 q3 q4 j1 q0 q2 q6 j5
         ·exact FQ.g17 _k10 0 w6 w7 w3 h.b0 m7 m4 t9 t6 ay ez q4 j1 q0 q6 j7 j4 j5
        ·rcases step53 w (0) with j5|j5
         ·exact FQ.g15 _k7 6 w6 w7 w0 w8 m5 m4 t9 t6 q3 q4 j1 q0 q2 q6 j5
         ·exact FQ.g15 _k7 7 w6 w7 w1 w3 h.b0 m7 m4 t9 t6 ez q3 q4 j1 q6 j5
       ·exact FQ.g16 _k8 10 w6 w7 w1 w8 m5 m7 m4 t6 t8 q3 q4 j1 q2 q6 j7 j9
       ·exact FQ.g16 _k8 11 w6 w7 w1 w8 m5 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
       ·exact FQ.g16 _k8 10 w6 w7 w1 w8 m5 m7 m4 t6 t8 q3 q4 j1 q2 q6 j7 j9
       ·exact FQ.g16 _k8 12 w6 w7 w1 w8 m5 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
       ·exact FQ.g16 _k8 13 w6 w7 w1 w8 m5 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
      ·rcases h.fix with q7|⟨q7,j7,j9⟩
       ·exact _P fun z=>FQ.f1 _k0 2 y0 q7
       ·exact FQ.g16 _k8 14 w6 w7 w1 m5 m4 t9 uk ez q3 q4 j1 q1 q2 q6 j8 j9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k7 8 w6 w7 w8 m5 m4 t9 t6 q3 q4 j1 q1 q2 o2 y9 ve
    ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
     ·exact FQ.g15 _k7 9 w6 w7 w8 m5 m4 t9 um ut kwz q3 q4 j1 q0 q1 q2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k7 10 w6 w7 w8 m5 m4 t9 t6 kz q3 q4 j1 j0 q2 y9 ve
  ·exact FQ.g15 _k7 11 w6 w7 m1 w1 w8 m5 m7 t9 ut uk ez kwz q3 q4 j1
  ·exact FQ.g15 _k7 12 w6 w7 m1 w1 w8 m5 m7 m4 t9 ut uk ez kwz q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w1:=h.q.he.2;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k8 15 w7 m1 w1 w8 h.q.hK h.bi h.cz t9 t6 un uv cm hg q4 q0
   ·exact FQ.g17 _k10 1 w7 m1 w1 w8 h.q.ha h.b0 h.so h.cz t9 t6 ut av cm hg q3 q4 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k8 16 w7 m1 w1 w8 h.bi h.so h.cz t9 t6 un uv cm hg q3 j1 q0
   ·exact FQ.g17 _k10 2 w7 m1 w1 w8 h.q.ha h.b0 h.so h.cz t9 t6 ut av cm hg q4 j1 q0
  ·exact FQ.g16 _k8 17 m1 w1 w8 h.bi h.so h.cz t9 t6 un uv cm gr her q3 q4 j1
  ·exact FQ.g17 _k10 3 w7 m1 w1 w8 h.bi h.cz t6 h.pay.floor un uv av cm gr her hw q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w1:=h.q.he.2;have w6:=h.q.hc;have w8:=h.q.hi;have m4:=h.cz;have m5:=h.bi;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 0 w6 w1 w8 h.q.ha h.b0 m7 m4 t9 t6 ut av hg hk hL hX wax0 wax1 q0
    ·exact FQ.g17 _k10 4 w6 w1 w8 m5 m7 m4 t9 t6 un uv hg hk hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 1 w6 w1 w8 h.q.ha h.b0 m7 m4 t9 t6 ut av hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k10 5 w6 w1 w8 m5 m7 m4 t9 t6 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 2 w6 w1 w8 h.q.ha h.b0 m7 m4 t9 t6 ut av hg hk wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k10 6 w6 w1 w8 m5 m7 m4 t9 t6 un uv hg hk wax0 wax1 wax2 wax3 q0
   ·rcases h.vCases with q0|⟨q0,q8,j2,q9,o0,o5⟩
    ·rcases step53 w (0) with q1|q1
     ·exact FQ.g16 _k8 18 w6 w8 m5 m4 t9 re ut ur ue hk q5 wax0 wax1 wax2 q0 q1
     ·exact FQ.g16 _k8 19 w6 w1 h.q.hv.1 m7 m4 t9 re ut uk hk hs q5 wax0 wax1 wax2 q1
    ·have vr:=hv q0
     rcases splitGap53 h.q.hp (by decide) (0) with q1|q1
     ·exact _P fun z=>FQ.f2 _k1 0 w1 vr q1
     ·exact FQ.g16 _k8 20 w6 w1 w8 m5 m7 m4 t9 t6 hk q5 wax0 wax1 wax2 q0 o5 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k13 3 w1 w8 h.q.hv.1 h.q.ha m5 m7 m4 t9 t6 av ue cm hs lmu xmu q5 y q0
   ·rcases nearDiv53 nuq with q1|⟨q1,j0⟩
    ·exact FQ.g17 _k10 7 w1 w8 h.q.hv.2 m5 m7 m4 t9 ut uv cm hk lmu xmu q5 y q0 q1
    ·rcases h.bucket hg with q2|⟨q2,y2⟩|⟨q2,y2⟩|⟨q2,y2⟩
     ·exact _P fun z=>FQ.f1 _k0 3 q5 q2
     ·exact FQ.g17 _k10 8 w1 w8 m5 m7 m4 t9 t6 ut ue hk rv xmu q5 y q1 j0 y2
     ·rcases h.vCases with q6|⟨q6,y0,j8,y4,o4,o7⟩
      ·rcases step53 w (0) with q7|q7
       ·exact FQ.g17 _k10 9 w8 m5 m4 t9 re ut ur ue hk xmu y q1 j0 q2 y2 q6 q7
       ·exact FQ.g17 _k10 10 w1 h.q.hv.1 m7 m4 t9 re ut uk hk hs xmu y q1 j0 q2 y2 q7
      ·have vr:=hv q6
       rcases splitGap53 h.q.hp (by decide) (0) with q7|q7
       ·exact _P fun z=>FQ.f2 _k1 0 w1 vr q7
       ·exact FQ.g17 _k10 11 w1 w8 m5 m7 m4 t9 t6 hk xmu y q1 j0 q2 y2 q6 o7 q7
     ·exact FQ.g17 _k10 12 w1 w8 m5 m7 m4 t9 t6 ut ue cm hk rv xmu y q1 j0 y2
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m1:=h.q.hX;have m4:=h.cz;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 2 w3 w4 m0 m6 m7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 3 w3 w4 m0 m6 m7 hg hw high.eq wax0
   ·exact FQ.g17 _k10 13 w6 m1 w1 w3 m6 m4 t9 t6 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k10 14 w6 w7 m1 w1 w8 w3 m6 m4 t9 t6 ut av hg la high.eq wax0 wax1
   ·exact FQ.g17 _k10 15 w6 w1 w8 w3 m6 m4 t9 t6 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with q0|q0
    ·rcases step53 i (0) with q1|q1
     ·exact _P fun z=>FQ.f8 _k5 4 w3 m0 m6 m7 hg high.eq wax0 q0 q1
     ·rcases step53 r (178) with q2|q2
      ·exact _P fun z=>FQ.f8 _k5 5 w3 w4 m0 m6 m7 hg high.eq wax0 q2
      ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
       ·rcases step53 w (333) with q7|q7
        ·exact FQ.g16 _k8 21 w6 w7 w1 w4 m5 m4 t9 t6 q5 wax0 wax1 wax2 q1 q2 q6 q7
        ·exact _P fun z=>FQ.f6 _k3 1 w3 w4 m6 m7 wax0 q0 q7
       ·exact _P fun z=>FQ.f8 _k5 6 w3 w4 m6 m7 hg high.eq wax0 q0 j8
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases h.uCases with q2|⟨q2,y2,o3,o2,o6⟩
      ·rcases h.highCash64 high with ⟨q6,y0⟩|q6|⟨q6,y0,j8,y4⟩|⟨q6,y0,j8,y4⟩
       ·exact FQ.g16 _k8 22 w6 w7 w1 w8 m5 m7 m4 t9 q5 wax0 wax1 wax2 q0 q1 q2 q6
       ·rcases splitGap53 h.q.hp (by decide) (89) with q7|q7
        ·exact _P fun z=>FQ.f2 _k1 1 w1 q0 q7
        ·exact FQ.g17 _k10 16 w6 w7 w8 m5 m4 t9 t6 high.eq q5 wax0 wax1 wax2 q0 q1 q2 q6 q7
       ·exact FQ.g17 _k10 17 w6 w7 w1 w8 m6 m7 m4 t9 t6 hg high.eq wax0 wax1 wax2 q1 q2 y0
       ·exact FQ.g17 _k10 18 w6 w7 w1 w8 w3 m6 m7 m4 t6 t8 hg high.eq wax0 wax1 wax2 q2 j8
      ·exact FQ.g17 _k10 19 w6 w7 w1 w8 m6 m7 m4 t9 um hg high.eq wax0 wax1 wax2 q1 y2 o3
     ·rcases step53 r (180) with q2|q2
      ·exact _P fun z=>FQ.f5 _k2 0 hg high.eq wax0 j0 j3 q2
      ·exact FQ.g17 _k10 20 w6 w7 w1 w8 m5 m4 t9 t6 high.eq q5 wax0 wax1 wax2 q1 j0 y8 q2
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9,o0⟩|⟨q0,q8,j2,q9,o0⟩
    ·exact FQ.g17 _k10 21 w6 m1 w1 w4 m5 m4 t8 uv av lm high.eq high.w2 q5 wax0 wax1 wax2 q8
    ·rcases splitGap53 h.q.hp (by decide) (84) with q1|q1
     ·exact _P fun z=>FQ.f6 _k3 2 w1 w3 w4 m0 hg lm q1
     ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
      ·rcases step53 k (213) with q6|q6
       ·rcases step53 b (0) with q7|q7
        ·exact FQ.g17 _k10 22 w6 m1 m4 ut lm high.eq q5 wax0 wax1 wax2 q0 j2 q9 q1 q2 q6 q7
        ·exact FQ.g17 _k10 23 w6 m1 w1 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q8 q9 q1 q2 q7
       ·rcases step53 p (834) with q7|q7
        ·exact FQ.g17 _k10 24 w6 m1 w1 m0 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q9 q2 q6 q7
        ·exact FQ.g17 _k10 25 w6 m1 w1 w8 m0 m5 m4 ut hg high.eq wax0 wax1 wax2 q0 q2 q6 q7
      ·exact FQ.g17 _k10 26 w6 m1 w1 w8 m5 m4 t6 high.eq high.w2 q5 wax0 wax1 wax2 q9 q2 y2 y9
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases step53 k (213) with q2|q2
      ·exact _P fun z=>FQ.f8 _k5 7 w1 lm high.eq q5 wax0 q8 q1 q2
      ·rcases step53 p (834) with q6|q6
       ·exact FQ.g17 _k10 27 w6 m1 w1 w8 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q9 q1 q2 q6
       ·exact FQ.g17 _k10 25 w6 m1 w1 w8 m0 m5 m4 ut hg high.eq wax0 wax1 wax2 q0 q1 q2 q6
     ·exact _P fun z=>FQ.f6 _k3 3 w1 w8 high.w2 j2 q1 j0
    ·exact FQ.g17 _k10 28 w6 m1 w1 w3 m5 m4 ut ie lm high.eq q5 wax0 wax1 wax2 q0 q8 q9
    ·exact FQ.g17 _k10 29 w6 m1 w3 w4 m5 m4 ut ie lm high.eq q5 wax0 wax1 wax2 q0 q8 q9
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g17 _k10 30 w6 w7 m1 w1 w3 w4 m5 m4 t8 ut av lm high.eq high.w2 q5 wax0 wax1
    ·exact FQ.g17 _k10 31 w6 w7 m1 w1 w3 w4 m5 m4 t8 ut av lm high.eq high.w2 q5 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k11 0 w7 m1 w1 w8 m6 m4 t9 t6 ut av lm la high.eq high.w2 q5 y1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k11 1 w7 m1 w1 w8 m6 m4 t9 t6 ut av lm la high.eq high.w2 q5 y1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k11 2 w7 m1 w1 w8 m6 m4 t9 t6 ut av lm la high.eq high.w2 q5 y1 y
theorem cLocalA64At256x65_1:Rules53 .a 256 ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX;have m3:=h.limit;have m4:=h.cz;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨q3,q4,j1,o1⟩|⟨q3,q4,j1,o1,o8⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·exact FQ.g15 _k7 13 w6 w8 m5 m7 m4 t9 t6 un ue ezr erz q3 q4 j1 o1
  ·exact FQ.g15 _k7 14 w6 w8 m5 m7 t9 t6 un ue ezr erz q3 q4 j1 o1 o8
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
   ·exact FQ.g16 _k8 23 w6 w7 m1 w4 h.q.hr m5 m4 t8 av ez ezr erz hz.hw q3 q4 q8
   ·exact FQ.g16 _k8 24 w6 w7 m1 w8 m5 m4 m3 t6 un uv rb ez ezr q3 q4 q8
   ·exact FQ.g16 _k8 25 w6 w7 m1 w0 w8 m5 m4 m3 t6 ut ezr erz hz.hw q3 q4 q9
   ·exact FQ.g16 _k8 26 w6 w7 m1 w8 m5 m4 m3 t6 un uv ez ezr erz q3 q4 q9
   ·exact FQ.g16 _k8 27 w6 w7 m1 w8 h.q.ha m5 m4 t6 ut ue ezr erz q3 q4 j2 q9
   ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
    ·rcases h.noGPay with q2|⟨q2,y2⟩|q2
     ·exact _P fun z=>FQ.f8 _k5 0 w0 w3 w4 m6 m7 az hz.hw q3 q2
     ·exact _P fun z=>FQ.f1 _k0 0 q0 q2
     ·rcases step53 k (71) with q6|q6
      ·exact FQ.g16 _k8 28 w6 w7 m1 w1 m5 m4 m3 t6 ut ue ez q3 q4 q9 q1 q6
      ·rcases step53 p (974) with q7|q7
       ·exact FQ.g16 _k8 29 w6 w7 m1 w1 m5 m4 ut ez q3 q4 q0 q9 q1 q2 q6 q7
       ·rcases step53 a (2) with j4|j4
        ·exact FQ.g16 _k8 30 w6 w7 m1 m5 m4 t6 re un ue q3 q4 q9 q1 q2 q6 j4
        ·rcases step53 p (975) with j5|j5
         ·rcases step53 r (1) with y6|y6
          ·exact FQ.g16 _k8 31 w6 w7 m1 m5 m4 ut ez q3 q4 q0 q1 q2 q6 j4 j5 y6
          ·exact FQ.g14 _k6 1 w6 w7 m1 w1 w8 m5 m4 ut q4 q0 q1 q6 q7 y6
         ·exact FQ.g15 _k7 15 w6 w7 m1 w1 w8 m5 m4 m3 ut q4 q0 q1 q6 j4 j5
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
     exact FQ.g16 _k9 0 w6 w7 m1 w8 m5 m4 t6 rb q3 q4 q9 q1 j0 y8 ve vr
   ·exact FQ.g16 _k9 1 w6 w7 m1 w8 m5 m4 m3 t6 un uv ez ezr erz q3 q4 q9
  ·exact FQ.g15 _k7 16 w6 w7 m1 w0 w3 w4 m5 t6 ut rb ezr erz q3 q4 j1
  ·exact FQ.g15 _k7 17 w6 w7 m1 w0 w3 w4 m5 m4 t6 ut rb ezr erz q3 q4
  ·rcases h.neg hz with q0|⟨q0,q8⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
    ·exact _P fun z=>FQ.f6 _k3 0 w3 ez kwz q3 q1
    ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
     ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
      ·rcases h.zeros60 with ⟨q7,j7⟩|⟨q7,j7⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩|⟨q7,j7,j9,y3⟩
       ·exact FQ.g15 _k7 18 w6 w7 w1 w8 m6 m7 m4 t9 q3 q4 j1 q1 q2 q6 q7
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 w (0) with j5|j5
         ·exact FQ.g15 _k7 19 w6 w7 w0 w8 m5 m4 t9 t6 q3 q4 j1 q1 q2 q6 j5
         ·exact FQ.g17 _k11 3 w6 w7 h.q.hK m7 m4 t9 t6 ay ez q4 j1 q1 q2 q6 j7 j4 j5
        ·rcases step53 w (0) with j5|j5
         ·exact FQ.g15 _k7 19 w6 w7 w0 w8 m5 m4 t9 t6 q3 q4 j1 q1 q2 q6 j5
         ·exact FQ.g15 _k7 20 w6 w7 w1 w3 m6 m7 m4 t9 t6 ez q3 q4 j1 q6 j5
       ·exact FQ.g16 _k9 2 w6 w7 w1 w8 m6 m7 m4 t6 t8 q3 q4 j1 q2 q6 j7 j9
       ·exact FQ.g16 _k9 3 w6 w7 w1 w8 m6 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
       ·exact FQ.g16 _k9 2 w6 w7 w1 w8 m6 m7 m4 t6 t8 q3 q4 j1 q2 q6 j7 j9
       ·exact FQ.g16 _k9 4 w6 w7 w1 w8 m6 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
       ·exact FQ.g16 _k9 5 w6 w7 w1 w8 m6 m7 m4 t6 q3 q4 j1 q2 q6 j7 j9 y3
      ·rcases h.fix with q7|⟨q7,j7,j9⟩
       ·exact _P fun z=>FQ.f1 _k0 2 y0 q7
       ·exact FQ.g16 _k9 6 w6 w7 w1 m5 m4 t9 uk ez q3 q4 j1 q0 q2 q6 j8 j9
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      exact FQ.g15 _k7 21 w6 w7 w8 m5 m4 t9 t6 q3 q4 j1 q0 q2 o2 y9 ve
   ·rcases h.fix with q1|⟨q1,j0,j6⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q2|q2
     ·exact _P fun z=>FQ.f5 _k2 1 w1 w3 q3 q8 q2
     ·rcases h.vCases with q6|⟨q6,y0,j8,y4,o4,o7⟩
      ·exact FQ.g15 _k7 22 w6 w7 w8 m5 m4 t9 ut kwz q3 q4 j1 q0 q1 q2 q6
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
       rcases splitGap53 h.q.hp (by decide) (32) with q7|q7
       ·exact _P fun z=>FQ.f5 _k2 2 q3 q8 q6 ve q7
       ·exact FQ.g15 _k7 23 w6 w7 w0 w8 m5 m4 t9 t6 q3 q4 j1 q0 q6 o7 q7
    ·exact FQ.g16 _k9 7 w6 w7 w1 m5 m4 t9 um av ez kwz q3 q4 j1 q0 j0 j6
  ·exact FQ.g15 _k7 24 w6 w7 m1 w8 w4 m5 t9 ut uv ez kz kwz q3 q4 j1
  ·exact FQ.g15 _k7 25 w6 w7 m1 w8 w4 m5 m4 t9 ut uv ez kz kwz q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k9 8 w7 m1 w8 h.q.hK h.bi h.cz t9 t6 un uv cm hg ie q4 q0
   ·exact FQ.g17 _k11 4 w7 m1 w8 h.q.ha h.b0 h.so h.cz t9 t6 un av cm hg ie q3 q4 q0
  ·rcases hf with q0|q0
   ·exact FQ.g16 _k9 9 w7 m1 w8 h.b0 h.so h.cz t9 t6 un uv cm hg ie q3 j1 q0
   ·exact FQ.g17 _k11 5 w7 m1 w8 h.q.ha h.b0 h.so h.cz t9 t6 un av cm hg ie q4 j1 q0
  ·exact FQ.g16 _k9 10 m1 w8 h.b0 h.so h.cz t9 t6 ut uv cm hg ie her q3 q4 j1
  ·exact FQ.g17 _k11 6 w7 m1 w8 h.bi h.cz t6 h.pay.floor un uv av cm hg ie her hw q3 q4
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w6:=h.q.hc;have w8:=h.q.hi;have m4:=h.cz;have m5:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 4 w6 w8 h.q.ha m5 m4 t9 t6 un av hg ie hk hs hL hX wax0 wax1 q0
    ·exact FQ.g17 _k11 7 w6 h.q.he.2 w8 m5 m4 t9 ut uv hg ie hk hs hL hX wax0 wax1 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 5 w6 w8 h.q.ha m5 m4 t9 t6 un av hg ie hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k11 8 w6 h.q.he.2 w8 m5 m4 t9 ut uv hg ie hk hs wax0 wax1 wax2 wax3 q0
   ·rcases nu with q0|q0
    ·exact FQ.g18 _k13 6 w6 w8 h.q.ha m5 m4 t9 t6 un av hg ie hk hs wax0 wax1 wax2 wax3 q0
    ·exact FQ.g17 _k11 9 w6 h.q.he.2 w8 m5 m4 t9 ut uv hg ie hk hs wax0 wax1 wax2 wax3 q0
   ·exact FQ.g16 _k9 11 w6 w8 h.q.hr m5 m4 t9 t6 ur ie hk hs rv q5 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·exact FQ.g18 _k13 7 h.q.he.1 w8 h.b0 h.so m4 t9 t6 un av cm ie hs rv lmu xmu q5 y q0
   ·exact FQ.g17 _k11 10 h.q.he.1 w8 m5 m4 t9 ut ur cm ie hk hs rv lmu xmu q5 y q0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m1:=h.q.hX;have m4:=h.cz;have m5:=h.bi;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1⟩
  ·specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _P fun z=>FQ.f8 _k5 2 w3 w4 m0 m6 m7 hg hw high.eq wax0
   ·exact _P fun z=>FQ.f8 _k5 3 w3 w4 m0 m6 m7 hg hw high.eq wax0
   ·exact FQ.g17 _k11 11 w6 m1 w3 m6 m7 m4 t9 t6 un av hg ie hw high.eq wax0 wax1 wax2
   ·exact FQ.g17 _k11 12 w6 w7 m1 w0 w8 m6 m7 m4 t9 t6 un av hg ie high.eq wax0 wax1
   ·exact FQ.g17 _k11 13 w6 w0 w8 m6 m7 m4 t9 t6 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
    ·exact FQ.g17 _k11 14 w6 w7 m0 m6 m7 m4 t9 t6 un av hg la high.eq wax0 wax1 wax2 q0
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases h.uCases with q2|⟨q2,y2,o3,o2,o6⟩
      ·rcases h.highCash64 high with ⟨q6,y0⟩|q6|⟨q6,y0,j8,y4⟩|⟨q6,y0,j8,y4⟩
       ·exact FQ.g16 _k9 12 w6 w7 w0 w8 m6 m7 m4 t9 q5 wax0 wax1 wax2 q0 q1 q2 q6
       ·exact FQ.g17 _k11 15 w6 w7 w0 w8 m5 m4 t9 t6 high.eq q5 wax0 wax1 wax2 q0 q1 q2 q6
       ·exact FQ.g17 _k11 16 w6 w7 w0 w8 m6 m7 m4 t9 t6 hg high.eq wax0 wax1 wax2 q1 q2 y0
       ·exact FQ.g17 _k11 17 w6 w7 w1 w8 w3 m6 m7 m4 t6 t8 hg high.eq wax0 wax1 wax2 q2 j8
      ·exact FQ.g17 _k11 18 w6 w7 w0 w8 m6 m7 m4 t9 um hg high.eq wax0 wax1 wax2 q1 y2 o3
     ·exact FQ.g17 _k11 19 w6 w7 w8 m5 m4 t9 t6 ie high.eq q5 wax0 wax1 wax2 q0 q1 j0 y8
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9,o0⟩|⟨q0,q8,j2,q9,o0⟩
    ·exact FQ.g17 _k11 20 w6 m1 w8 m5 m4 t8 uv av ie lm high.eq high.w2 q5 wax0 wax1 wax2 q8
    ·rcases splitGap53 h.q.hp (by decide) (85) with q1|q1
     ·rcases step53 r (170) with q2|q2
      ·exact _P fun z=>FQ.f7 _k4 0 w3 w4 m0 hg lm high.eq q8 q2
      ·rcases h.vCases with q6|⟨q6,y0,j8,y4,o4,o7⟩
       ·rcases step53 p (834) with q7|q7
        ·rcases step53 k (213) with j4|j4
         ·exact FQ.g17 _k11 21 w6 m1 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 j2 q9 q1 q2 q6 j4
         ·exact FQ.g17 _k11 22 w6 m1 w1 m0 m5 m4 ut q5 wax1 wax2 q0 q9 q1 q6 q7 j4
        ·exact FQ.g17 _k11 23 w6 m1 m0 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 j2 q1 q2 q6 q7
       ·exact _P fun z=>FQ.f7 _k4 1 w1 w4 hg high.eq high.w2 q1 q6 y0
     ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
      ·rcases h.highCash64 high with ⟨q6,y0⟩|q6|⟨q6,y0,j8,y4⟩|⟨q6,y0,j8,y4⟩
       ·exact _P fun z=>FQ.f1 _k0 0 q0 q6
       ·exact FQ.g17 _k11 24 w6 m1 w0 w8 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q9 q1 q2 q6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q7|q7
        ·exact _P fun z=>FQ.f2 _k1 2 ay y0 q7
        ·rcases step53 p (829) with j4|j4
         ·exact FQ.g17 _k11 25 w6 m1 m5 m4 ut ie high.eq q5 wax0 wax1 wax2 q0 q8 q1 q2 y4 j4
         ·exact FQ.g17 _k11 26 w6 m1 w0 w8 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q8 q2 y0 j4
       ·exact FQ.g17 _k11 27 w6 m1 w8 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q8 q1 q2 j8 y4
      ·exact FQ.g17 _k11 28 w6 m1 w8 m5 m4 t6 ie high.eq q5 wax0 wax1 wax2 q9 q1 q2 y2 y9
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases step53 k (213) with q2|q2
      ·exact _P fun z=>FQ.f8 _k5 7 w1 lm high.eq q5 wax0 q8 q1 q2
      ·rcases step53 p (834) with q6|q6
       ·exact FQ.g17 _k11 29 w6 m1 w1 w8 m5 m4 ut high.eq q5 wax0 wax1 wax2 q0 q9 q1 q2 q6
       ·exact FQ.g17 _k11 30 w6 m1 w8 m0 m5 m4 ut hg high.eq wax0 wax1 wax2 q0 j2 q1 q2 q6
     ·exact _P fun z=>FQ.f6 _k3 3 w1 w8 high.w2 j2 q1 j0
    ·exact FQ.g17 _k11 31 w6 m1 w0 w8 m5 m4 ut ie lm high.eq q5 wax0 wax1 wax2 q0 q8 q9
    ·exact FQ.g17 _k11 31 w6 m1 w0 w8 m5 m4 ut ie lm high.eq q5 wax0 wax1 wax2 q0 q8 q9
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact FQ.g17 _k12 0 w6 w7 m1 w0 w8 m5 m4 t6 t8 ut av lm high.eq high.w2 q5 wax0 wax1
    ·exact FQ.g17 _k12 1 w6 w7 m1 w0 w8 m5 m4 t6 t8 ut av lm high.eq high.w2 q5 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 2 w7 m1 w0 w8 m6 m4 t9 t6 ut av ie la high.eq high.w2 q5 y1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 3 w7 m1 w0 w8 m6 m4 t9 t6 ut av ie la high.eq high.w2 q5 y1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact FQ.g17 _k12 4 w7 m1 w0 w8 m6 m4 t9 t6 ut av ie la high.eq high.w2 q5 y1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At256x65
section UnitLocalA64At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At512x65
section UnitLedger65_s6_3_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_3_01:MixRules62 .skip 16 ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have w9:=h.q.hr;have m1:=h.q.hX;have m2:=h.oddLimit;have m3:=h.limit;have m4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j1,o1⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[w6,w8,w3,h.b0,h.so,m4,t9,t6,un,ue,erz,q3,q4,j1,o1]
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
   ·linarith only[w6,w7,m1,w0,w3,w4,w9,m4,t9,un,av,erz,q3,q4,q8]
   ·linarith only[w6,w7,m1,w8,m4,m3,t6,h.pay.floor,un,rb,ez,ezr,q3,q4,q8]
   ·linarith only[w6,w7,m1,w0,w8,w3,m4,m3,t9,t6,ut,erz,q3,q4,q9]
   ·linarith only[w6,w7,m1,h.q.he.2,w8,w3,m4,m3,t6,un,ezr,erz,q3,q4,q9]
   ·linarith only[w6,w7,m1,w3,w4,m4,t9,t6,ut,erz,hz.hw,q3,q4,j2,q9]
   ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[w6,w7,m1,w0,w9,m4,t6,un,ue,ay,ezr,q3,q4,q9,q1,q2]
     ·rcases step53 k (4) with q6|q6
      ·rcases step53 r (0) with q7|q7
       ·linarith only[w6,w7,m1,m4,t9,t6,m2,re,un,ezr,hz.hw,q3,q4,q2,q7]
       ·rcases splitGap53 h.q.hp (by decide) (0) with j4|j4
        ·linarith only[w3,ez,erz,q3,q6,q7,j4]
        ·linarith only[w6,w7,m1,w0,w8,w3,m4,t9,t6,ut,erz,q3,q4,j4]
      ·linarith only[w6,w7,m1,m4,t9,t6,un,ez,ezr,erz,q3,q4,q9,q1,q6]
    ·linarith only[q0,q1]
    ·rcases step53 k (3) with q2|q2
     ·linarith only[w6,w7,m1,w0,w3,w9,m4,t9,t6,ut,erz,q3,q4,q2]
     ·linarith only[w6,w7,m1,w3,m4,t6,ut,ez,ezr,erz,q3,q4,q9,q1,q2]
   ·rcases h.noGPay with q1|⟨q1,j0⟩|q1
    ·rcases step53 k (4) with q2|q2
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q6|q6
      ·linarith only[w6,w7,m1,w9,m4,t6,un,ue,ay,ezr,erz,q3,q4,q9,q2,q6]
      ·rcases step53 r (0) with q7|q7
       ·linarith only[w6,w7,m1,m4,t9,t6,m2,re,un,ezr,hz.hw,q3,q4,q6,q7]
       ·linarith only[w6,w7,m1,w3,m4,m3,t9,t6,ut,erz,q3,q4,q9,q2,q7]
     ·linarith only[w6,w7,m1,m4,t9,t6,un,ez,ezr,erz,q3,q4,q9,q1,q2]
    ·linarith only[q0,q1]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[w6,w7,m1,w8,w9,m4,t6,un,ue,ay,ezr,erz,q3,q4,q9,q2]
     ·rcases step53 w (0) with q6|q6
      ·linarith only[w6,w7,m1,w3,m4,t6,m2,ut,ez,erz,q3,q4,q9,q1,q2,q6]
      ·linarith only[w6,w7,m1,w3,m4,m3,t9,t6,ut,erz,q3,q4,q9,q1,q6]
  ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
   ·rcases h.zeros60 with ⟨q1,j0⟩|⟨q1,j0⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩
    ·linarith only[w6,w7,m1,w0,w3,w4,w9,h.q.ha,m4,t9,av,erz,q3,q4,j0]
    ·linarith only[w6,w7,m1,w3,w4,m4,m3,t9,t6,ut,ez,q3,q4,q0,j0]
    ·linarith only[w6,w7,m1,w0,w3,m4,m3,t9,t6,ut,erz,q3,q4,q0,j3]
    ·linarith only[w6,w7,m1,w3,m4,m3,t6,un,ez,ezr,erz,q3,q4,q0,j3]
    ·linarith only[w6,w7,m1,w3,w4,m4,t6,ut,ez,erz,az,q3,q4,j6,j3]
    ·linarith only[w6,w7,m1,w4,m4,m3,t6,ut,ez,ezr,erz,q3,q4,q0,j3]
    ·linarith only[w6,w7,m1,m4,m3,t6,re,ut,ez,ezr,erz,q3,q4,q0,j3]
   ·linarith only[w6,w7,m1,w0,w3,w4,w9,h.q.ha,m4,t9,av,erz,q3,q4,q8]
   ·linarith only[w6,w7,m1,w0,w3,m4,t6,ut,av,ez,erz,az,q3,q4,q0]
  ·linarith only[w6,w7,m1,w0,w3,m4,h.pay.floor,ut,rb,ez,ezr,erz,az,q3,q4]
  ·linarith only[w6,w7,m1,h.q.he.2,w8,h.b0,h.so,m4,t9,t6,ut,ez,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w1:=h.q.he.2;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX;have m4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[w7,m1,w1,w8,h.q.hv.2,h.b0,h.so,m4,t9,t6,un,uk,cm,hg,q4,q0]
   ·linarith only[w7,m1,w1,w8,h.q.hv.1,h.q.ha,h.b0,h.so,m4,t9,t6,ut,cm,hg,q3,q4,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·rcases hf with q1|q1
    ·linarith only[w7,w1,w8,h.b0,h.so,m4,t9,t6,ut,cm,hg,ie,q3,q4,q0,q1]
    ·linarith only[w7,w1,w8,h.q.hv.1,h.q.ha,h.b0,h.so,m4,t9,t6,av,cm,hg,q3,q4,q0,q1]
   ·linarith only[w7,m1,w1,w8,h.q.hv.2,h.b0,h.so,m4,t9,t6,ut,cm,gr,q3,q4,q0]
  ·linarith only[w7,m1,w8,h.b0,h.so,m4,t9,t6,ut,uv,cm,ie,gr,her,q3,j1]
  ·linarith only[w7,m1,w1,w8,m4,t6,h.pay.floor,un,uv,av,cm,gr,her,hw,q3,j1]
  ·linarith only[w7,m1,w1,w8,m4,t6,h.pay.floor,ut,av,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w6:=h.q.hc;have w8:=h.q.hi;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w6,w1,w8,w3,h.q.ha,m6,m7,m4,t9,t6,ut,hg,hk,hL,hX,wax0,wax1,q0]
    ·linarith only[w6,w1,w8,h.q.hv.2,m6,m7,m4,t9,t6,ut,hg,hk,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w6,w1,w8,w3,h.q.ha,m6,m7,m4,t9,t6,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w6,w1,w8,h.q.hv.2,m6,m7,m4,t9,t6,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w6,w1,w8,w3,h.q.ha,m6,m7,m4,t9,t6,av,hg,hk,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w6,w1,w8,h.q.hv.2,m6,m7,m4,t9,t6,ut,hg,hk,wax0,wax1,wax2,wax3,q0]
   ·linarith only[w6,w8,m6,m7,m4,t9,t6,re,ut,ur,hk,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[w1,w8,w3,h.q.ha,m6,m7,m4,t9,t6,av,cm,hs,hL,hX,lmu,q5,y,q0]
   ·linarith only[w1,w8,m6,m7,m4,t9,t6,re,ut,cm,hs,rv,lmu,xmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m1:=h.q.hX;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1⟩
  ·have extra:=mainY q5
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[w3,w4,m0,m6,m7,hg,hw,high.eq,wax0]
   ·linarith only[w3,w4,m0,m6,m7,hg,hw,high.eq,wax0]
   ·linarith only[w6,m1,w3,m6,m7,m4,t9,t6,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (6) with q1|q1
     ·linarith only[w1,w3,w4,m0,m6,m7,hg,high.eq,wax0,q1]
     ·linarith only[w3,m0,m6,m7,hg,ie,high.eq,wax0,q0,q1]
    ·linarith only[w6,w7,m1,w1,w8,m6,m7,m4,t9,t6,ut,hg,la,high.eq,wax0,wax1,q0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·rcases step53 r (12) with q1|q1
     ·linarith only[w3,w4,m0,m6,m7,hg,high.eq,wax0,q1]
     ·rcases step53 w (19) with q2|q2
      ·linarith only[w6,w1,w8,m4,t9,t6,un,av,hg,high.eq,wax0,wax1,wax2,wax3,q0,q2]
      ·linarith only[w6,w1,w3,m6,m7,m4,t9,un,ut,q5,wax0,wax1,wax2,wax3,q1,q2]
    ·linarith only[w6,w1,w8,m6,m7,m4,t9,t6,ut,ie,q5,wax0,wax1,wax2,wax3,q0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·rcases step53 k (9) with q1|q1
     ·linarith only[w3,w4,m0,m6,m7,hg,high.eq,wax0,q1]
     ·rcases step53 i (0) with q2|q2
      ·linarith only[w1,w3,m0,m6,hg,la,high.eq,wax0,q0,q2]
      ·linarith only[w6,w7,w1,w4,m0,m4,t9,un,ut,hg,high.eq,wax0,wax1,wax2,q1,q2]
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases step53 k (10) with q2|q2
      ·linarith only[w6,w7,w3,m6,m7,m4,t9,un,ut,ie,q5,wax0,wax1,wax2,q0,q2]
      ·linarith only[w6,w7,w0,w8,m4,t9,t6,ut,q5,wax0,wax1,wax2,q0,q1,q2]
     ·linarith only[w6,w7,w8,m4,t9,t6,ie,high.eq,q5,wax0,wax1,wax2,q0,q1,j0,y8]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q8,j2,q9,o0,o5⟩
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3,y5⟩|⟨q1,j0,j6,j3,y5⟩
      ·linarith only[w6,w7,m1,m4,t9,t8,av,ie,lm,high.eq,high.w2,q5,wax0,y7,q0,j0]
      ·linarith only[w6,w7,m1,w1,w3,m4,t6,ut,high.eq,high.w2,q5,wax0,y7,j0,j6,j3]
      ·linarith only[w6,w7,m1,w1,m4,t6,ut,lm,high.eq,high.w5,q5,wax0,y7,q0,j0,j3]
      ·linarith only[w6,w7,m1,w0,w3,m4,t6,ut,ie,lm,high.eq,q5,wax0,y7,j0,j3]
      ·linarith only[w6,w7,m1,w0,w3,m4,t6,ut,ie,lm,high.eq,q5,wax0,y7,j0,j3]
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3,y5⟩|⟨q1,j0,j6,j3,y5⟩
      ·linarith only[o0,q1]
      ·linarith only[w6,w7,m1,w1,w8,m4,t6,high.eq,high.w2,q5,wax0,y7,q0,q8,o5,j3]
      ·linarith only[w1,w8,high.w2,q0,q8,j6]
      ·linarith only[ie,high.w2,q0,q8,j0]
      ·linarith only[ie,high.w2,q0,q8,j0]
    ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9,o0⟩|⟨q0,q8,j2,q9,o0⟩
     ·linarith only[w6,w7,m1,w1,m4,t8,uv,av,ie,lm,high.eq,high.w2,q5,wax1,ge8,q8]
     ·linarith only[w6,w7,m1,w1,w3,m4,t6,ut,high.eq,high.w2,q5,wax1,ge8,q8,j2,q9]
     ·linarith only[w6,w7,m1,w1,w4,m4,t6,un,uv,high.eq,high.w2,high.w5,q5,wax1,ge8,q9]
     ·linarith only[w6,w7,m1,w0,w3,m4,t6,ut,ie,lm,high.eq,q5,wax1,ge8,q8,q9]
     ·linarith only[w6,w7,m1,w0,w3,m4,t6,ut,ie,lm,high.eq,q5,wax1,ge8,q8,q9]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w7,m1,w1,w8,m6,m4,t9,t6,ut,av,lm,la,high.eq,high.w2,q5,y1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with q0|⟨q0,q8,j2,q9,o0,o5⟩
   ·rcases hb3 q5 with q1|⟨q1,j0,j6⟩|q1
    ·linarith only[w7,m1,w0,w3,m0,m6,m4,t9,t6,ut,ie,la,high.eq,q5,y1,y,q1]
    ·linarith only[w8,m0,m6,m4,t9,t6,ut,lm,la,high.w2,q5,y1,y,q0,q1,j0,j6]
    ·linarith only[w7,m1,w8,m0,m4,t9,t6,t8,ut,lm,high.eq,q5,y1,y,q0,q1]
   ·linarith only[w7,m1,w1,w8,m6,m7,m4,t9,t6,high.eq,high.w2,q5,y1,y,q0,q8,o5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w7,m1,w1,w8,m6,m4,t9,t6,ut,av,cm,lm,la,high.eq,high.w2,y1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLedger65_s6_3_01
section UnitLedger65_s6_5_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_5_01:MixRules62 .skip 16 ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w9:=h.q.hr;have m1:=h.q.hX;have m3:=h.limit;have m4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q4,j1,o1⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4⟩
  ·linarith only[w6,w0,h.q.hi,w9,h.b0,h.so,m4,t9,t6,un,yn,ezr,q3,q4,j1,o1]
  ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩|⟨q0,q8,j2,q9⟩
   ·linarith only[w6,w7,m1,w0,w3,w4,w9,m4,t9,av,yn,ezr,erz,q3,q4,q8]
   ·linarith only[w6,w7,m1,w0,w4,m4,m3,t6,t8,un,uv,ay,ezr,q3,q4,q8]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[w6,w7,m1,w0,w3,w4,w9,m4,ut,ay,erz,q3,q4,q0,q9,q1]
    ·linarith only[w6,w7,m1,w0,w3,w4,w9,m4,m3,ut,erz,q3,q4,q0,q9,q1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[w6,w7,m1,w0,w4,w9,m4,t6,un,ay,ezr,erz,q3,q4,q9,q1]
    ·linarith only[w6,w7,m1,w0,w4,w9,m4,m3,t6,un,ezr,erz,q3,q4,q9,q1]
   ·linarith only[w6,w7,m1,w0,w3,w4,w9,m4,ut,yn,erz,q3,q4,q0,j2,q9]
   ·rcases step53 w (0) with q1|q1
    ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
     ·linarith only[w6,w7,m1,w0,h.q.hi,w9,m4,m3,ut,yn,q3,q4,q0,q9,q1,q2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      linarith only[w6,w7,m1,w0,h.q.hi,m4,t6,yn,q3,q4,q9,q1,q2,y2,y9,vr]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q2|q2
     ·linarith only[w6,w7,m1,w0,m4,t6,un,ay,ezr,hz.hw,q3,q4,j2,q9,q1,q2]
     ·linarith only[w6,w7,m1,w0,w4,w9,m4,t9,ut,erz,q3,q4,q0,q1,q2]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with q1|q1
    ·linarith only[w6,w7,m1,w0,w4,w9,m4,t6,un,ay,ezr,erz,q3,q4,q9,q1]
    ·linarith only[w6,w7,m1,w0,w9,m4,t9,t6,h.oddLimit,un,ezr,erz,q3,q4,q1]
  ·linarith only[w6,w7,m1,w0,w9,m4,t9,t6,t8,un,av,yn,ezr,erz,q3,q4]
  ·linarith only[w6,w7,m1,w0,w3,w4,m4,t8,ut,yn,rb,ezr,erz,az,q3,q4]
  ·linarith only[w6,w7,m1,w0,w4,m4,t9,t6,ut,uv,yn,kz,kwz,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w4:=h.q.hv.2;have w7:=h.q.hL;have w8:=h.q.hi;have m1:=h.q.hX;have m4:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q4⟩|⟨q3,q4⟩|⟨q3,q4,j1⟩|⟨q3,q4,j1⟩|⟨q3,q4⟩
  ·rcases hf with q0|q0
   ·linarith only[w7,m1,w8,w4,h.q.hK,h.b0,h.so,m4,t9,t6,uv,yn,cm,hg,ie,q4,q0]
   ·linarith only[w7,m1,h.q.hv.1,w4,h.b0,h.so,m4,t9,t6,un,av,yn,cm,hg,ie,q3,q4,q0]
  ·rcases h.far1 hg more q3 with q0|q0
   ·linarith only[w7,w8,w4,h.b0,h.so,m4,t9,t6,uv,yn,cm,ie,gr,her,q3,q4,q0]
   ·linarith only[w7,m1,w8,w4,h.b0,h.so,m4,t9,t6,uv,yn,cm,ie,gr,q3,q4,q0]
  ·rcases hp with q0|⟨q0,q8⟩|q0
   ·linarith only[q3,q0]
   ·rcases hf with q1|q1
    ·linarith only[m1,w8,w4,h.b0,h.so,m4,t9,t6,uv,yn,cm,hg,ie,q3,j1,q8,q1]
    ·rcases h.vCases with q2|⟨q2,y2,o3,o2,o6,y9⟩
     ·linarith only[m1,h.q.he.1,h.q.ha,h.b0,m4,t9,ut,av,yn,cm,hg,ef,hw,q3,j1,q8,q1,q2]
     ·rcases step53 r (17) with q6|q6
      ·linarith only[hg,q0,q1,y2,o2,q6]
      ·linarith only[m1,w8,h.b0,h.so,m4,t9,t6,yn,cm,ie,q3,j1,q8,q1,q2,y2,y9,q6]
   ·linarith only[w7,m1,w8,w4,m4,t9,t6,uv,yn,cm,ie,gr,her,hw,j1,q0]
  ·linarith only[w7,m1,w8,w4,m4,t6,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,q3,j1]
  ·linarith only[w7,m1,w8,w4,m4,t6,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,q3,q4]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t9:=h.pay.pos;have w4:=h.q.hv.2;have w6:=h.q.hc;have w8:=h.q.hi;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with q5|q5
  ·specialize eqn q5
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with q0|q0
    ·linarith only[w6,w4,h.q.ha,m6,m7,m4,t9,t6,un,av,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
    ·linarith only[w6,w8,w4,m6,m7,m4,t9,t6,uv,yn,hg,ie,hs,hL,hX,wax0,wax1,q0]
   ·rcases nu with q0|q0
    ·linarith only[w6,w4,h.q.ha,m6,m7,m4,t9,t6,un,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w6,w8,w4,m6,m7,m4,t9,t6,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·rcases nu with q0|q0
    ·linarith only[w6,w4,h.q.ha,m6,m7,m4,t9,t6,un,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
    ·linarith only[w6,w8,w4,m6,m7,m4,t9,t6,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,q0]
   ·linarith only[w6,w8,m6,m7,m4,t9,t6,ut,ur,yn,ie,hs,rv,q5,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with q0|q0
   ·linarith only[w4,h.q.ha,m6,m7,m4,t9,t6,un,av,yn,cm,ie,hs,hL,hX,xmu,q5,y,q0]
   ·linarith only[w8,m6,m7,m4,t9,ut,uv,av,ur,ay,cm,ie,hs,rv,lmu,xmu,q5,y,q0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t6:=h.pay.pole.1;have t8:=h.pay.floor;have t9:=h.pay.pos;have w0:=h.q.he.1;have w1:=h.q.he.2;have w3:=h.q.hv.1;have w4:=h.q.hv.2;have w6:=h.q.hc;have w7:=h.q.hL;have w8:=h.q.hi;have m0:=h.q.ha;have m1:=h.q.hX;have m4:=h.cz;have m6:=h.b0;have m7:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with q5|⟨q5,y1⟩|⟨q5,y1⟩|⟨q5,y1⟩
  ·have extra:=mainY q5
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one q5
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[w3,w4,m0,m6,m7,hg,hw,high.eq,wax0]
   ·linarith only[w3,w4,m0,m6,m7,hg,hw,high.eq,wax0]
   ·rcases step53 r (15) with q0|q0
    ·linarith only[w3,w4,m0,m6,m7,hg,high.eq,wax0,q0]
    ·linarith only[w6,m1,w4,m6,m7,m4,t9,ut,av,yn,ie,hw,high.eq,q5,wax0,wax1,wax2,q0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with q0|q0
    ·linarith only[w1,w3,w4,m0,m6,m7,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases step53 k (8) with q2|q2
      ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
       ·linarith only[w6,w7,m1,w3,m6,m7,m4,t9,t6,ay,ie,high.eq,q5,wax0,wax1,q0,q2,q6]
       ·linarith only[w3,w4,m6,m7,hg,high.eq,wax0,q2,j8]
      ·rcases step53 r (14) with q6|q6
       ·linarith only[m0,hg,high.eq,wax0,q2,q6]
       ·rcases h.uCases with q7|⟨q7,j7,j9,y3,o9⟩
        ·rcases splitGap53 h.q.hp (by decide) (7) with j4|j4
         ·linarith only[w6,w7,m1,w8,m4,t9,t6,yn,q5,wax0,wax1,q1,q2,q6,q7,j4]
         ·linarith only[w6,w7,m1,w0,w8,m6,m7,m4,t9,t6,ay,high.eq,q5,wax0,wax1,q1,q7,j4]
        ·linarith only[w6,w7,m1,m6,m7,m4,t9,um,ay,hg,ie,high.eq,wax0,wax1,q1,q2,j7,j9]
     ·rcases splitGap53 h.q.hp (by decide) (7) with q2|q2
      ·linarith only[w1,hg,high.eq,wax0,j0,j3,q2]
      ·linarith only[w8,ie,hw,high.eq,q5,q1,j0,q2]
   ·rcases splitGap53 h.q.hp (by decide) (5) with q0|q0
    ·linarith only[w1,w3,w4,m0,m6,m7,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases step53 r (12) with q2|q2
      ·linarith only[w3,m0,m6,m7,hg,ie,high.eq,wax0,q0,q2]
      ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
       ·rcases splitGap53 h.q.hp (by decide) (6) with q7|q7
        ·rcases step53 w (19) with j4|j4
         ·linarith only[w6,w8,m4,t9,t6,yn,q5,wax0,wax1,wax2,wax3,q1,q2,q6,q7,j4]
         ·rcases step53 i (0) with j5|j5
          ·linarith only[w1,w3,m6,m7,wax0,q7,j4,j5]
          ·rcases step53 k (8) with y6|y6
           ·linarith only[w3,w4,m6,m7,wax0,q2,y6]
           ·linarith only[w6,m4,t9,t6,yn,q5,wax0,wax1,wax2,wax3,q1,q2,q6,q7,j5,y6]
        ·linarith only[w6,w0,w8,m6,m7,m4,t9,t6,ay,high.eq,q5,wax0,wax1,wax2,wax3,q1,q6,q7]
       ·linarith only[w6,w4,m6,m7,m4,t9,um,ay,hg,ie,high.eq,wax0,wax1,wax2,wax3,q1,y0,j8]
     ·rcases splitGap53 h.q.hp (by decide) (6) with q2|q2
      ·linarith only[w1,hg,high.eq,wax0,j0,j3,q2]
      ·linarith only[w6,w8,m4,t9,t6,yn,ie,high.eq,q5,wax0,wax1,wax2,wax3,q1,j0,y8,q2]
   ·rcases step53 r (10) with q0|q0
    ·linarith only[w3,w4,m0,m6,m7,hg,high.eq,wax0,q0]
    ·rcases h.vCases with q1|⟨q1,j0,j6,j3,y5,y8⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
      ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
       ·rcases step53 w (21) with q7|q7
        ·rcases step53 i (0) with j4|j4
         ·linarith only[w1,w3,m0,m6,hg,la,high.eq,wax0,q2,j4]
         ·linarith only[w6,w7,m4,t9,t6,yn,q5,wax0,wax1,wax2,q0,q1,q2,q6,q7,j4]
        ·linarith only[w1,w3,w4,m6,m7,wax0,q2,q7]
       ·linarith only[w1,w3,w4,m6,m7,hg,high.eq,wax0,q2,j8]
      ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
       ·rcases step53 k (10) with q7|q7
        ·linarith only[w6,w7,w3,m6,m7,m4,t9,t6,ay,ie,high.eq,q5,wax0,wax1,wax2,q2,q6,q7]
        ·linarith only[w6,w7,w0,w8,m4,t9,t6,yn,q5,wax0,wax1,wax2,q1,q2,q6,q7]
       ·linarith only[w6,w7,m6,m7,m4,t9,um,ay,hg,ie,high.eq,wax0,wax1,wax2,q1,q2,y0,j8]
     ·rcases step53 r (12) with q2|q2
      ·linarith only[hg,high.eq,wax0,j0,j3,q2]
      ·linarith only[w6,w7,w8,m4,t9,t6,yn,ie,high.eq,q5,wax0,wax1,wax2,q1,j0,y8,q2]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se q5 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with q0|⟨q0,q8,j2,q9,o0,o5⟩
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3,y5⟩|⟨q1,j0,j6,j3,y5⟩
      ·rcases splitGap53 h.modT (by decide) (3) with q2|q2
       ·rcases h.uCases with q6|⟨q6,y0,j8,y4,o4⟩
        ·rcases splitGap53 h.q.hp (by decide) (5) with q7|q7
         ·linarith only[w6,w7,m1,m4,yn,ie,lm,high.eq,high.w2,q5,wax0,y7,q0,j0,q2,q6,q7]
         ·linarith only[w6,w7,m1,w0,m4,ay,ie,lm,high.eq,q5,wax0,y7,q0,j0,q2,q6,q7]
        ·rcases step53 T (13) with q7|q7
         ·rcases step53 p (27) with j4|j4
          ·rcases step53 k (17) with j5|j5
           ·rcases step53 e (0) with y6|y6
            ·linarith only[w3,ie,lm,high.eq,q5,wax0,j5,y6]
            ·linarith only[w6,w7,m1,w4,m4,t9,um,ay,lm,high.eq,q5,wax0,y7,q0,j0,j8,y6]
           ·linarith only[w6,w7,m1,w0,w8,m4,ay,high.eq,q5,eq7,y7,q0,j0,q7,j4,j5]
          ·rcases step53 k (17) with j5|j5
           ·linarith only[w6,w7,m1,m4,um,ay,ie,lm,high.eq,q5,wax0,y7,q0,j0,j8,j4,j5]
           ·linarith only[w6,w7,m1,w0,w8,m4,um,ay,high.eq,q5,eq7,y7,q0,j0,j8,q7,j5]
         ·rcases step53 k (17) with j4|j4
          ·rcases step53 e (0) with j5|j5
           ·linarith only[w3,ie,lm,high.eq,q5,wax0,j4,j5]
           ·linarith only[w6,w7,m1,w4,m4,t9,um,ay,lm,high.eq,q5,wax0,y7,q0,j8,q7,j5]
          ·linarith only[w6,w7,m1,w0,w8,m4,um,ay,high.eq,q5,eq7,y7,q0,j0,q2,j8,j4]
       ·rcases splitGap53 h.q.hp (by decide) (5) with q6|q6
        ·rcases step53 r (10) with q7|q7
         ·linarith only[w3,w4,m0,hg,ie,lm,q7]
         ·linarith only[w6,w7,m1,w4,m4,t9,av,ay,lm,high.eq,q5,wax0,y7,q0,q2,q6,q7]
        ·rcases h.uCases with q7|⟨q7,j7,j9,y3,o9⟩
         ·linarith only[w6,w7,m1,w0,m4,t8,ay,ie,lm,high.eq,q5,wax0,y7,q0,q2,q6,q7]
         ·linarith only[w6,w7,m1,w0,m4,t8,um,ay,ie,lm,high.eq,q5,wax0,y7,q0,q2,j9]
      ·rcases splitGap53 h.q.hp (by decide) (5) with q2|q2
       ·rcases step53 r (10) with q6|q6
        ·linarith only[w3,w4,m0,hg,lm,high.eq,j0,q6]
        ·linarith only[w7,m1,m4,ut,yn,cm,high.eq,q5,wax0,y7,q0,q1,j0,j6,j3,q2,q6]
       ·linarith only[w6,w7,m1,w0,w8,m4,ut,ay,high.eq,q5,wax0,y7,q0,q1,j0,j3,q2]
      ·linarith only[w6,w7,m1,w1,m0,m4,ut,yn,lm,high.eq,q5,wax0,y7,q0,q1,j0,j3]
      ·linarith only[w6,w7,m1,w0,m4,ut,ay,ie,lm,high.eq,q5,wax0,y7,q0,q1,j0,j3]
      ·linarith only[w6,w7,m1,w0,m4,ut,ay,ie,lm,high.eq,q5,wax0,y7,q0,q1,j0,j3]
     ·rcases h.mains60 high with ⟨q1,j0⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3⟩|⟨q1,j0,j6,j3,y5⟩|⟨q1,j0,j6,j3,y5⟩
      ·linarith only[o0,q1]
      ·linarith only[w6,w7,m1,w8,m4,t6,yn,ie,high.eq,high.w2,q5,wax0,y7,q0,q8,o5,j3]
      ·linarith only[w1,w8,high.w2,q0,q8,j6]
      ·linarith only[ie,high.w2,q0,q8,j0]
      ·linarith only[ie,high.w2,q0,q8,j0]
    ·rcases h.vCases with q0|⟨q0,q8,j2,q9,o0,o5⟩
     ·linarith only[w6,w7,m1,w0,m4,t8,ut,av,yn,ie,lm,high.eq,high.w2,q5,wax1,ge8,q0]
     ·linarith only[w6,w7,m1,w8,m4,t6,t8,yn,ie,high.eq,high.w2,q5,wax1,ge8,q0,q8,o5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w7,m1,w0,w3,m6,m7,m4,t9,t6,ut,av,yn,ie,high.eq,high.w2,q5,y1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 q5 with q0|⟨q0,q8,j2⟩|q0
   ·linarith only[w7,m1,w3,w4,m6,m7,m4,t9,t6,un,av,yn,ie,high.eq,q5,y1,y,q0]
   ·linarith only[w0,w3,m6,m7,m4,t9,t6,av,yn,ie,high.eq,high.w2,q5,y1,y,q0,q8,j2]
   ·linarith only[w7,m1,w8,m4,t9,t6,un,uv,ay,ie,high.eq,high.w2,high.w5,q5,y1,y,q0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[w7,m1,w0,w3,m6,m7,m4,t9,t6,ut,av,yn,cm,ie,high.eq,high.w2,y1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLedger65_s6_5_01

import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F758_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def it:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iu:=m 4 (a (s v3 v4) v7)
def iv:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def iw:=a (a (a (a (a (a (a (m 358362232 (s v0 v1)) (m 250819430 v1)) (m (-349537901) v2)) (m 114112800 v3)) (m 172759064 (s v4 v5))) (m (-286855864) v6)) (m (-17355980) (s v7 v5))) (m 37665050 v8)
def ix:=m 2 (k 256)
def iy:=s (m 8 v3) (m 4 v7)
def iz:=a (a it (k 21)) (m 15 v16)
def iA:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def iB:=a (a it (k 31)) (m 15 v16)
def iC:=m 4 (a (s v4 v7) v5)
def iD:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iE:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iF:=m 3 (k 256)
def iG:=s (s (s (a (m 5 (a (a iy v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def iH:=m (-4) (k 256)
def iI:=m 4 v11
def iJ:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def iK:=m 4 (a (s v0 v1) v2)
def iL:=s (a (m 3 v6) v2) (m 2 v0)
def iM:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iN:=n (k 256)
def iO:=m 5 (k 256)
def iP:=m (-6) (k 256)
def iQ:=m (-2) (k 256)
def iR:=m 2 v11
def iS:=m (-3) (k 256)
def iT:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iU:=s iI (m 2 (a v4 v0))
def iV:=s (m 2 v3) v7
def iW:=a z0 z1
def g4:=L (k 2) v0
def dU:=L v0 z0
def h4:=L ix v0
def hy:=E v0 (k 256)
def gB:=L (k 2) v1
def hT:=L (s v1 (m 2 v0)) (m 4 z0)
def d7:=L v0 z1
def i5:=L (a (k 257) z1) v1
def i8:=L (s v1 v0) (m 2 (k 128))
def ee:=L (k 256) v0
def fz:=L (m 4 v0) v1
def gH:=L v1 (k 256)
def gJ:=L v1 ix
def gK:=L v1 iF
def gP:=L (s v1 v0) (m 2 z0)
def gS:=L (a (k 255) z1) v1
def gT:=L (s v1 v0) (m 2 (k 127))
def gY:=L (a (s v0 (m 2 v1)) z1) v2
def gZ:=L v2 (s v0 (m 2 v1))
def h2:=L ix iK
def h5:=L iK (k 256)
def gj:=E iK ix
def gl:=L iF iK
def hd:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gq:=L v1 z0
def hf:=L iW v2
def hl:=L v1 v2
def hq:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def fP:=L v3 z0
def hu:=L iW v1
def hz:=L (k 256) v1
def hD:=L v2 v3
def hE:=L (a (m 2 v1) v4) (a v2 v3)
def hF:=L (k 3) v4
def hG:=L (s v3 v0) (m 2 (k 128))
def hH:=E (m 4 (a (s v1 v2) v3)) ix
def hI:=L (a (m 2 v0) v4) (a v3 v2)
def gA:=E v4 z1
def hJ:=L (k 4) (s (m 2 v1) v3)
def hK:=L v2 (k 257)
def hL:=E v1 (s (a (m 2 v0) v2) v3)
def hM:=E (m 4 (a (s v4 v3) v1)) iO
def bY:=E v2 z1
def hN:=L (k 4) (s (m 2 v4) v1)
def hO:=L v3 (k 180)
def e:=L z0 v0
def hP:=L (a (a v1 v2) v0) z1
def hQ:=L z0 (a (a v3 v4) v2)
def hR:=L (m 4 (a (s v3 v5) v4)) iN
def hS:=L (s v5 v1) (m 2 (k 31))
def dn:=L (a v1 v0) z1
def j:=L z0 v2
def fS:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def hU:=E (m 4 (a (s v3 v5) v4)) iO
def hV:=L v5 (k 179)
def hW:=L (a (k 333) z1) v4
def bB:=L z0 v1
def f0:=L (a v2 v1) z1
def d6:=L z0 v3
def hX:=L (k 256) v4
def hY:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hZ:=L (s v5 v0) (m 2 (k 84))
def i0:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def i1:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def i2:=E v5 z1
def i3:=L (a v1 v0) v5
def gC:=L (a v6 z1) v4
def gD:=E (m 4 (a (s v3 v6) v4)) ix
def i4:=L (m 2 (a (k 127) z1)) (s v6 v5)
def fT:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fU:=L (s (m 2 v5) (m 2 v2)) v6
def fV:=L v5 (a v7 v2)
def i6:=E iC (k 256)
def fW:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def gE:=E iC ix
def i7:=L iF iC
def f1:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ed:=L (k 256) v6
def gF:=L (a v7 z1) v5
def f2:=E v5 (s (a (m 2 v6) v2) v7)
def i9:=E iC (m 0 (k 256))
def ia:=E iC (m 1 (k 256))
def ib:=L v7 (k 255)
def ic:=L (k 256) v5
def ie:=E v4 (s (a (m 2 v5) v7) v6)
def ig:=L (k 3) v7
def ih:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def ii:=E v5 (s (a (m 2 v6) v1) v7)
def gG:=E iC iO
def ij:=L v7 (k 179)
def ik:=L v7 (k 178)
def il:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def im:=E v5 (s (a (m 2 v1) v2) v0)
def io:=E v1 (k 256)
def ip:=E (m 4 (a (s v6 v0) v5)) (m 6 (k 256))
def iq:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def ef:=L v7 z0
def ir:=L v6 (k 213)
def o:=T (a (a (a (a (a (a (a iw (m 5835646 v9)) (m 14378479 v10)) (m 23005404 v11)) (m 11664559 v12)) (m 11847343 v13)) (m 1446332 v14)) (m 3834217 v15)) z0
def c:=L z0 v8
def b:=L v1 v0
def l:=L (a (s (m 4 v2) (m 3 v0)) v1) iV
def t:=L z0 v11
def h:=L z0 v9
def i:=L z0 v10
def bv:=L z0 v5
def cX:=L (a v6 v5) (a v4 v0)
def bb:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def A:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def g5:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def bw:=L z0 v13
def bM:=L z0 v14
def gI:=L z0 v15
def be:=L (k 256) v11
def bl:=L iP v15
def q:=L iN v12
def g6:=L (n v0) v3
def bG:=L (m 3 iu) v14
def fA:=E iu iN
def z:=L iN v13
def B:=L iH v15
def bs:=L v2 z0
def dV:=L (m 2 (a (k 31) z1)) (s v4 v6)
def bd:=L v5 z0
def g7:=L (m 4 iW) (s v10 (m 2 v5))
def d:=L v6 z1
def bm:=L (a (a v6 v0) v2) z1
def ct:=L iu iN
def dW:=L iW v7
def dX:=L v5 z1
def df:=L v5 (a v3 v0)
def gL:=L (a (k 10) z1) v10
def gM:=L (k 4) iV
def g8:=E v6 z0
def gN:=L z0 v7
def fB:=L (m 2 v2) (a v3 v0)
def gO:=L v2 (a v3 v7)
def w:=L iQ v13
def r:=L (m 2 v5) v10
def bt:=L (a v2 v5) z1
def g9:=L z0 (a (a v3 v7) v0)
def gQ:=L iu iQ
def gR:=L (a iP (m 0 iu)) v15
def x:=L (a v0 v2) z1
def b3:=L z0 v4
def dY:=L (a (a (s (s iy (k 34)) (m 31 v0)) v16) v6) v9
def cY:=L (s (m 2 v7) (m 2 v0)) v16
def cu:=L v7 (a v4 v0)
def U:=E iu (k 256)
def b4:=L iH v14
def cJ:=L (s (a (a (s (m 5 (a (a iy v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def co:=L (s (a (s (m 5 (a (a iy v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bq:=L v16 (a (a (m 2 v4) v0) z1)
def dZ:=L v3 (s v16 (m 2 v7))
def b1:=L v10 z0
def cv:=L (a v4 (m 2 v7)) (m 2 v16)
def eL:=L (s iv (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def cw:=L v16 z1
def bV:=L z0 v6
def fC:=L z0 (a iz iT)
def ga:=L z0 (a iz iM)
def gb:=L z0 (a iz iJ)
def gU:=L z0 (a (m 6 iz) iD)
def gV:=L z0 (a (m 12 iz) iE)
def dg:=L (s iv (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def fD:=L v6 z0
def gW:=L z0 (a iz (m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gX:=L v16 (m 2 v4)
def eM:=L (s iv (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cK:=L (s iv (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gc:=L z0 (a iB iT)
def cx:=L v6 v4
def gd:=L z0 (a iB iM)
def gf:=L z0 (a iB iJ)
def gg:=L z0 (a (m 6 iB) iD)
def gh:=L z0 (a (m 12 iB) iE)
def cL:=L (s iv (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bN:=E iu ix
def cZ:=L (m (-8) (k 256)) v14
def cM:=L iF iu
def d0:=L (m (-12) (k 256)) v14
def eN:=L (a (s v16 (m 2 v7)) z1) v3
def fE:=L z1 v5
def h0:=L (k 3) v16
def h1:=L v10 (k 10)
def g:=T (a (a (a (a (a (a (a (a (a iw (m 5000 v6)) (m 5835646 v9)) (m 14378479 v10)) (m (-152724508) v11)) (m 23005404 v12)) (m 11664559 v13)) (m 11847343 v14)) (m 1446332 v15)) (m 3834217 v16)) z0
def V:=L iQ v14
def bA:=L (s v11 (k 256)) v8
def eO:=L (a (m (-12) (k 256)) (m 3 iu)) v15
def dh:=L (s iR v0) v4
def h3:=L z0 iu
def W:=L iP v16
def bW:=L (m (-12) (k 256)) v15
def d1:=L ix v11
def dC:=E v8 v11
def cb:=E v11 iF
def cc:=L iR (m 3 v8)
def e0:=L (m 4 (k 256)) v11
def dD:=L (m 4 (k 256)) v8
def e1:=L ix iu
def cd:=L (s (m 3 iu) (m 15 (k 256))) v15
def h6:=L v6 (s (a (s (s (a iV (m 4 v0)) (m 4 v2)) v1) v4) v7)
def e2:=L (a (k 256) v6) v4
def bf:=E v11 (k 256)
def h7:=L v3 (k 128)
def h8:=L (a (k 128) z1) v3
def fF:=L (k 2) v10
def gi:=L (m 2 (a (k 128) z1)) (s v4 v6)
def bj:=E v3 (s v4 v7)
def di:=L (m 4 (k 256)) v13
def dj:=L iF v14
def ce:=L (m 9 (k 256)) v15
def d2:=L (m 15 (k 256)) v16
def eP:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def fG:=L iW v0
def gk:=L (m 2 iW) (s v4 v6)
def dk:=L (m 0 (k 256)) v15
def dl:=E iu iO
def cy:=L iQ v16
def h9:=L (a (k 178) z1) v4
def ha:=L v7 (k 333)
def gm:=L (a (k 179) z1) v4
def hb:=L v16 (a z1 (s v16 v17))
def hc:=L (s v16 v17) (m 2 z0)
def d3:=L (a (a (s (s iy (k 34)) (m 31 v0)) v17) v6) v9
def bg:=L (a v2 (m 3 v5)) v17
def gn:=L (a iP (m 0 iu)) v16
def go:=L iu z0
def cf:=L (a iR v17) (a v7 v4)
def bz:=L z0 v17
def fH:=E v11 ix
def e3:=E v17 z1
def fI:=L v11 v4
def fJ:=L v7 v4
def he:=L iO iu
def dE:=L (m 7 (k 256)) iu
def cp:=L (a v0 v2) v6
def e4:=L iN v14
def gp:=L v17 (k 256)
def fK:=L (m (-5) (k 256)) v15
def d4:=L iU v17
def gr:=L v17 ix
def dm:=L ix v13
def fL:=L ix v15
def eQ:=L (m 0 (k 256)) v16
def eR:=L (k 256) v14
def eS:=L v17 (s iI (k 256))
def e5:=L iF v16
def gs:=L (m 2 v5) (a v4 v0)
def gu:=L (k 3) v17
def eT:=L (s (a (a (s (m 5 (a (a iy v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def e6:=L (a v6 v1) (a (a (s (s (a iV (m 3 v0)) (m 4 v2)) v1) v17) v0)
def br:=E v7 (s (a iR v17) v4)
def hg:=E iu iF
def hh:=E iu (m 4 (k 256))
def eU:=L iS v15
def hi:=L v17 z1
def hj:=L (k 2) v17
def hk:=L iA iL
def hm:=L (a (k 180) z1) v4
def bX:=G (m 2 (s (m 3 v4) iR)) (a (m 3 (s v17 v0)) v6)
def cq:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e7:=E iu (m 6 (k 256))
def hn:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def fM:=L iL iA
def eV:=L (s iG (m 20 iA)) (m 2 v9)
def ho:=L (m 2 (a (k 84) z1)) (s v4 v6)
def fN:=L (s iG (m 20 iL)) (m 2 v9)
def hp:=L (a (k 213) z1) v3
def eW:=L iA z0
def eX:=L (s (s (a (m 5 (a (a iy v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e8:=L (m (-8) (k 256)) v15
def gv:=L (m 5 v7) (a (a (s (a iI (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def eY:=L (m 8 (k 256)) iu
def fO:=L iH v16
def cN:=L (m 4 (s (s (a v17 iR) v7) v4)) v18
def hr:=L v18 (k 256)
def hs:=L v18 ix
def gw:=L v18 iF
def fQ:=L v18 (s iI (k 256))
def eZ:=L (s v18 (k 256)) v13
def e9:=L (s v18 ix) v14
def ht:=L (s v17 (k 256)) v13
def cz:=L (s v17 ix) v14
def ea:=L (a iH (m 2 v17)) v16
def dF:=L (a iS (m 3 v18)) v15
def dG:=L iU v18
def gx:=L (m 2 v2) v4
def cO:=L iI v13
def cP:=L iI v17
def d5:=L (a iH (m 2 v18)) v16
def eb:=L (a iS (m 3 v17)) v15
def ec:=L iI v18
def fR:=L (a iS (m 3 v19)) v15
def gy:=L (m 4 (s (s (a v17 iR) v7) v4)) v19
def gz:=L (s v19 (k 256)) v13
def hv:=L iU v19
def hw:=L (s v19 ix) v14
def hx:=L (a iH (m 2 v19)) v16
def hA:=L iI v19
def hB:=L (k 3) v19
def hC:=L (s (a (a (s (m 5 (a (a iy v19) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def y:Int:=37665050
def D:Int:=11664559
def I:Int:=11847343
def J:Int:=1446332
def M:Int:=23005404
def N:Int:=3834217
def b0:Int:=14378479
def b2:Int:=107542802
def b5:Int:=11502651
def b6:Int:=34993677
def b7:Int:=35542029
def b8:Int:=43135437
def b9:Int:=4338996
def ba:Int:=69016212
def bc:Int:=597678032
def bh:Int:=17506938
def bi:Int:=5835646
def bk:Int:=2917823
def bn:Int:=131468780
def bo:Int:=155403084
def bp:Int:=112995150
def bu:Int:=29178230
def bx:Int:=191159626
def bC:=-57706430
def bD:Int:=188325250
def bE:Int:=418340644
def bF:Int:=71892395
def bH:Int:=115027020
def bI:Int:=1434254320
def bJ:Int:=19171085
def bK:Int:=58322795
def bL:Int:=7231660
def bO:Int:=119373366
def bP:Int:=23005302
def bQ:Int:=417415862
def bR:Int:=466209252
def bS:Int:=59236715
def bT:Int:=63323063
def bU:Int:=77701542
def bZ:Int:=150660200
def ca:Int:=322628406
def cg:Int:=15336868
def ch:Int:=34642903
def ci:Int:=430171208
def cj:Int:=46658236
def ck:Int:=47389372
def cl:Int:=5785328
def cm:Int:=860552592
def cn:Int:=92021616
def cr:Int:=291139872
def cs:Int:=87534690
def cA:=-79400840
def cB:Int:=138032424
def cC:Int:=149419508
def cD:Int:=225990300
def cE:Int:=298839016
def cF:Int:=38690164
def cG:Int:=69987354
def cH:Int:=71084058
def cI:Int:=8677992
def cQ:Int:=184678211
def cR:Int:=21694980
def cS:Int:=259005140
def cT:Int:=338672892
def cU:Int:=349537901
def cV:Int:=379938378
def cW:Int:=90732606
def d8:Int:=174968385
def d9:Int:=177710145
def da:Int:=215677185
def db:Int:=238913773
def dc:Int:=345081060
def dd:Int:=431733524
def de:Int:=57513255
def dp:Int:=116070492
def dq:Int:=23329118
def dr:Int:=23694686
def ds:Int:=2892664
def dt:Int:=35013876
def du:Int:=458173524
def dv:Int:=46010808
def dw:Int:=466333959
def dx:Int:=489520730
def dy:Int:=522738583
def dz:Int:=633230630
def dA:Int:=75330100
def dB:Int:=7668434
def dH:=-158801680
def dI:=-43388560
def dJ:Int:=116712920
def dK:Int:=142800205
def dL:Int:=216314604
def dM:Int:=262874560
def dN:Int:=262937560
def dO:Int:=382319252
def dP:Int:=51627971
def dQ:Int:=57706430
def dR:Int:=777015420
def dS:Int:=829162562
def dT:Int:=8964105
def eg:=-19850210
def eh:Int:=1159803466
def ei:Int:=11671292
def ej:Int:=1252247586
def ek:Int:=1255021932
def el:Int:=1290513624
def em:Int:=139974708
def en:Int:=142168116
def eo:Int:=152724508
def ep:Int:=17355984
def er:Int:=179201645
def es:Int:=1793034096
def et:Int:=1937419788
def eu:Int:=215085604
def ev:Int:=219003470
def ew:Int:=266117288
def ey:Int:=276064848
def ez:Int:=286850864
def eA:Int:=295914565
def eB:Int:=306538160
def eC:Int:=358120098
def eD:Int:=410249843
def eE:Int:=4302762960
def eF:Int:=43767345
def eG:Int:=46010604
def eH:Int:=53279279
def eI:Int:=620058774
def eJ:Int:=66529322
def eK:Int:=97046624
def f3:=-115412860
def f4:=-597678032
def f5:Int:=108157302
def f6:Int:=1344008276
def f7:Int:=134503026
def f8:Int:=139869053
def f9:Int:=1474365080
def fa:Int:=149272723
def fb:Int:=152308503
def fc:Int:=1735962492
def fd:Int:=189969189
def fe:Int:=220985563
def ff:Int:=233104626
def fg:Int:=250819430
def fh:Int:=286855864
def fi:Int:=414581281
def fj:Int:=451980600
def fk:Int:=506141379
def fl:Int:=506786937
def fm:Int:=512763007
def fo:Int:=564975750
def fp:Int:=646522558
def fq:Int:=657010410
def fr:Int:=744545100
def fs:Int:=777367724
def ft:Int:=815577971
def fu:Int:=821677113
def fv:Int:=827653183
def fw:Int:=850177690
def fx:Int:=875338671
def fy:Int:=932418504
def fX:=-1427391634
def fY:=-1671851072
def fZ:=-1793034096
def g0:=-275825800
def g1:=-287777940
def g2:=-330077335
def g3:=-577064300
@[reducible] def c0:List FQ.C:=[p [g4,dU] [1,1],p [dU,g4] [1,1],p [h4,hy] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dU,gB,hT] [2,1,1],p [d7,i5,i8] [1,1,1],p [ee,fz,gH] [4,1,1],p [ee,fz,gJ] [4,1,1],p [ee,fz,gK] [4,1,1],p [d7,gB,gP] [1,1,1],p [d7,gS,gT] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [gY,gZ] [1,1],p [h2,h5] [1,1],p [gj,gl] [1,1],p [gl,gj] [1,1],p [d7,hd,gq,hf] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [d7,hl,hq,fP,hu] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [d7,hz,hD,hE,hF,hG] [2,2,1,1,1,2],p [ee,hH,hI,gA,hJ,hK] [12,1,6,-6,2,10],p [ee,hL,hM,bY,hN,hO] [12,-6,1,-6,2,10]]
@[reducible] def c5:List FQ.C:=[p [e,hP,hQ,hR,hS] [4,4,4,1,4],p [e,dn,j,fS,hU,hV,hW] [14,6,2,2,1,4,6],p [d7,bB,f0,d6,hX,hY,hZ] [5,3,3,3,4,1,6],p [d7,bB,i0,i1,gA,i2] [2,1,1,1,-3,1]]
@[reducible] def c6:List FQ.C:=[p [e,dn,j,fS,i3,gC,gD,i4] [14,4,2,2,2,6,1,2]]
@[reducible] def c7:List FQ.C:=[p [e,bB,f0,d6,fT,fU,fV,i6,fW] [1,51,43,2,2,1,4,-1,1],p [e,bB,f0,d6,fT,fU,fV,gE,fW] [1,51,43,2,2,1,4,-1,1],p [e,bB,f0,d6,fT,fU,fV,i7,fW] [1,51,43,2,2,1,4,1,1],p [e,dn,j,d6,f1,ed,gF,f2,i9] [14,6,1,2,2,2,5,-1,1],p [e,dn,j,d6,f1,ed,gF,f2,ia] [14,6,1,2,2,2,5,-1,1],p [e,dn,j,d6,f1,ed,f2,gE,ib] [14,6,6,2,2,12,-6,1,10],p [e,dn,j,fS,ic,gC,ie,gD,ig] [14,6,2,2,2,5,-1,1,1],p [e,bB,j,ih,ed,ii,gG,ij,fP] [8,6,2,2,12,-6,1,10,6],p [e,dn,j,d6,f1,ed,f2,gG,ik] [14,6,6,2,2,12,-6,1,10],p [il,im,io,ip,iq,ef,fP,ir] [12,36,24,-9,4,4,28,36]]
@[reducible] def c8:List FQ.C:=[p [o,c,e,b,l,t,h,i,bv,cX,bb,A,g5,f,bw,bM,gI] [2,dA,14511473,215069604,16000,dv,ei,28756958,86632341,224205827,86616341,262889560,-228193600,dq,dr,ds,dB],p [o,c,e,b,l,h,i,bv,cX,bb,A,g5,f,bw,bM,be,bl] [2,dA,14511473,215069604,16000,ei,28756958,86632341,224205827,86616341,262889560,-228193600,dq,dr,ds,dv,dB],p [o,c,q,e,g6,b,t,h,bG,fA,z,B,bs,dV,bd,g7,ef] [1,y,D,250803430,16000,b2,M,bi,J,-32863196,I,N,cU,fh,126646126,b0,131452780],p [o,c,q,d,j,bB,l,t,h,bm,ct,bG,z,B,bd,g7,dW] [1,y,D,214910300,296151391,35893130,143435932,M,bi,71945564,38850770,J,I,N,126646126,b0,cE],p [o,c,q,e,g6,b,t,h,i,bG,fA,z,B,bs,dV,bd,ef] [1,y,D,250803430,16000,b2,M,bi,b0,J,-32863196,I,N,cU,fh,bo,131452780],p [o,c,q,d,j,bB,l,t,h,i,bm,ct,bG,z,B,bd,dW] [1,y,D,214910300,296151391,35893130,143435932,M,bi,b0,71945564,38850770,J,I,N,bo,cE],p [o,c,q,d,e,b,t,h,dX,df,bG,fA,z,B,bs,dV,gL] [1,y,D,131452780,119350650,b2,M,bi,23934304,bn,J,-1,I,N,cU,bo,b0],p [o,c,q,e,b,t,h,i,ct,bG,z,B,bY,gM,bd,g8,gN] [1,y,D,fg,b2,M,bi,b0,38850770,J,I,N,cU,143435932,bo,fh,cE],p [o,c,q,e,b,t,h,i,fB,ct,bG,z,B,bY,bd,g8,gO] [1,y,D,119350650,b2,M,bi,b0,bn,38850770,J,I,N,-68802743,bo,fh,bo],p [o,c,q,w,e,b,h,r,bt,df,bm,fB,g9,ct,bG,be,bl] [3,bp,b6,b7,752410290,ca,bh,b8,53036729,326901649,860567592,67504691,bR,116552310,b9,ba,b5],p [o,c,q,w,e,b,t,h,r,bt,df,bm,fB,g9,bG,gQ,gR] [3,bp,b6,b7,752410290,ca,ba,bh,b8,53036729,326901649,860567592,67504691,bR,b9,116552310,b5]]
@[reducible] def c9:List FQ.C:=[p [o,c,q,w,j,x,b3,b,t,dY,bb,A,cY,cu,U,b4,cJ,B] [4,bZ,cj,ck,ft,80595663,fe,ci,cn,dT,db,fv,80856500,fl,g0,cl,b0,cg],p [o,c,q,w,j,x,b3,b,dY,bb,A,cY,cu,U,b4,cJ,be,bl] [4,bZ,cj,ck,ft,80595663,fe,ci,dT,db,fv,80856500,fl,g0,cl,b0,cn,cg],p [o,c,q,w,j,x,b3,b,t,bb,A,cY,cu,U,b4,co,cJ,B] [4,bZ,cj,ck,fx,fb,fa,ci,cn,db,fu,dJ,fm,g1,cl,2988035,b0,cg],p [o,c,q,w,j,x,b3,b,bb,A,cY,cu,U,b4,co,cJ,be,bl] [4,bZ,cj,ck,fx,fb,fa,ci,db,fu,dJ,fm,g1,cl,2988035,b0,cn,cg],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,U,b4,co,dZ,B] [3,bp,b6,b7,73915531,19066761,ca,ba,fq,b8,dp,dw,cr,g2,b9,bi,fr,b5],p [o,c,q,w,d,e,b,bq,i,bv,bm,bb,U,b4,co,dZ,be,bl] [3,bp,b6,b7,73915531,19066761,ca,fq,b8,dp,dw,cr,g2,b9,bi,fr,ba,b5],p [o,c,q,w,j,b3,b,t,r,bm,A,U,b4,b1,cv,eL,B,cw] [4,bZ,cj,ck,491990618,675663857,ci,cn,310806168,54565930,1034501066,-230825720,cl,253292252,95825787,ei,cg,308364494],p [o,c,q,w,bV,j,x,b3,b,t,bq,r,A,U,b4,b1,B,fC] [1,y,D,I,165573446,eA,cW,cF,b2,M,bu,bU,eB,bC,J,bT,N,bk],p [o,c,q,w,j,x,b,t,bq,i,bv,bb,A,cu,U,b4,B,ga] [1,y,D,I,139837053,cW,b2,M,bu,b0,cF,eK,102274550,87550690,bC,J,N,bk],p [o,c,q,w,bV,j,x,b3,b,t,r,A,U,b4,b1,cv,B,gb] [1,y,D,I,78038756,er,cW,eH,b2,M,bU,ev,bC,J,bT,eF,N,bk],p [o,c,q,w,bV,j,x,b3,b,t,bq,r,A,U,b4,b1,B,gU] [6,cD,cG,cH,1380856,725071110,544395636,582279744,645256812,cB,dJ,bR,1138951440,-346238580,cI,cV,bP,bk],p [o,c,q,w,bV,j,x,b3,b,t,bq,r,A,U,b4,b1,B,gV] [12,fj,em,en,236187552,1916993900,1088791272,1164559488,el,ey,dJ,fy,2511328720,-692477160,ep,759876756,eG,bk],p [o,c,q,w,bV,j,x,b3,b,bq,r,A,U,b4,b1,eL,be,bl] [1,y,D,I,34271411,eA,cW,cF,b2,bu,bU,eB,bC,J,bT,bk,M,N],p [o,c,q,w,e,b3,b,t,i,bv,bb,A,U,b4,dg,B,fD,cw] [2,dA,dq,dr,110317088,457631667,eu,dv,28756958,95820354,203313261,146224640,f3,ds,bi,dB,194995597,175069380],p [o,c,q,w,bV,x,b,t,bq,r,bb,A,cu,U,b4,b1,B,fC] [2,dA,dq,dr,35232327,181465212,eu,dv,58356460,78022756,77380328,239781427,373294893,f3,ds,49265798,dB,bi],p [o,c,q,w,x,b3,b,t,bq,i,bv,bb,A,U,b4,B,fD,gW] [2,dA,dq,dr,64752292,f8,eu,dv,175069380,28756958,31068062,170937115,146224640,f3,ds,dB,81480593,bi],p [o,c,q,w,j,x,b3,b,t,r,A,U,b4,b1,dg,B,fD,gb] [2,dA,dq,dr,183333910,123108752,252449708,eu,dv,bo,379650480,f3,ds,126646126,bk,dB,33580983,bk],p [o,c,q,w,d,e,j,b,t,i,bv,bb,A,U,b4,dg,B,gX] [1,y,D,I,43751345,55158544,107492907,b2,M,b0,bo,bo,73112320,bC,J,bk,N,cs],p [o,c,q,w,d,j,b,bq,i,bv,bm,bb,A,U,b4,dg,be,bl] [1,y,D,I,11375199,f8,b2,cs,b0,bo,32376146,bo,73112320,bC,J,bk,M,N],p [o,c,q,w,j,x,b3,b,t,r,bm,A,U,b4,b1,cv,eM,B] [1,y,D,I,er,37469327,eH,b2,M,bU,53263279,ev,bC,J,bT,eF,bk,N],p [o,c,q,w,j,x,b3,b,r,bm,A,U,b4,b1,cv,eM,be,bl] [1,y,D,I,er,37469327,eH,b2,bU,53263279,ev,bC,J,bT,eF,bk,M,N],p [o,c,q,w,bV,j,b3,b,t,r,A,U,b4,b1,cK,B,gc,cw] [10,376650500,116645590,118473430,386175455,359074250,2201553760,1075428020,230054040,dR,2142065960,g3,14463320,dz,7694297,38342170,21483933,830383090],p [o,c,q,w,bV,j,b3,b,t,bq,r,bm,A,U,b4,b1,B,fC] [1,y,D,I,256306052,eA,cF,b2,M,bu,bU,cW,eB,bC,J,bT,N,bk],p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cK,B,gd,cw] [10,376650500,116645590,118473430,1728371895,1075428020,230054040,437879660,312034555,464980865,1282708640,g3,14463320,168249765,7694297,38342170,21483933,830383090],p [o,c,q,w,j,x,b3,b,t,bq,r,bm,A,U,b4,b1,B,ga] [1,y,D,I,120845185,81236672,eK,b2,M,bu,bU,9495934,189825240,bC,J,bT,N,bk],p [o,c,q,w,bV,j,x,b3,b,t,r,A,U,b4,b1,cK,B,gf] [11,414315550,128310149,130320773,376985521,1708614025,910523976,1067512864,1182970822,253059444,854716962,2321503480,-634770730,15909652,696553693,8753469,42176387,23342584],p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cK,B,gg,cw] [250,9416262500,2916139750,2961835750,42242520390,26885700500,5751351000,9765375185,6082149235,13343236265,30349001360,-14426607500,361583000,2487529485,213841358,958554250,85935732,20544737920],p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cK,B,gh,cw] [130,4896456500,1516392670,1540154590,22361414970,13980564260,2990702520,5370176585,4056449215,6044751245,16675212320,-7501835900,188023160,2187246945,121509794,498448210,21483933,10580140840],p [o,c,q,w,d,e,b,bq,i,bv,bm,bb,U,b4,co,cK,be,bl] [3,bp,b6,b7,61506446,242430291,ca,582555900,b8,dp,dw,cr,-168759230,b9,872012,7445451,ba,b5],p [o,c,q,w,bV,j,b3,b,t,r,A,U,b4,b1,cL,B,gc,cw] [15,fo,d8,d9,252255560,307782465,3610102520,1613142030,dc,1165523130,3059213000,-865596450,cR,949845945,15388594,de,28378751,1360989090],p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cL,B,gd,cw] [30,1129951500,349936770,355420290,5454416080,3226284060,690162120,1505996405,936103665,1394942595,3848125920,-1731192900,43389960,504749295,30777188,115026510,56757502,2721978180],p [o,c,q,w,bV,j,x,b3,b,t,r,A,U,b4,b1,cL,B,gf] [10,376650500,116645590,118473430,386481455,1792016450,907326060,970466240,1075428020,230054040,dR,2190034700,g3,14463320,dz,8753469,38342170,20424761]]
@[reducible] def c10:List FQ.C:=[p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cL,B,gg,cw] [190,7156359500,2216266210,2250995170,34071655990,20433132380,4371026760,8875806375,4793506505,9969786475,23236314120,-10964221700,274803080,2061595495,213841358,728501230,56757502,17239195140],p [o,c,q,w,b3,b,t,cx,r,bb,A,U,b4,b1,cL,B,gh,cw] [200,7533010000,2332911800,2369468600,36551965540,21508560400,4601080800,9850784360,6240691100,9299617300,25654172800,-11541286000,289266400,3364995300,243019588,766843400,28378751,18146521200],p [o,c,q,w,d,e,b,bq,i,bv,bm,bb,A,U,b4,cL,be,bl] [1,y,D,I,34531332,35200327,b2,204247610,b0,cF,125932933,eK,14755860,bC,J,bk,M,N],p [o,c,q,w,j,x,b3,b,t,dY,bb,A,cY,cu,bN,cZ,cJ,bl] [4,bZ,cj,ck,ft,80595663,fe,ci,cn,dT,db,fv,80856500,fl,g0,cl,b0,cg],p [o,c,q,w,j,x,b3,b,t,bb,A,cY,cu,bN,cZ,co,cJ,bl] [4,bZ,cj,ck,fx,fb,fa,ci,cn,db,fu,dJ,fm,g1,cl,2988035,b0,cg],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,bN,cZ,co,dZ,bl] [3,bp,b6,b7,73915531,19066761,ca,ba,fq,b8,dp,dw,cr,g2,b9,bi,fr,b5],p [o,c,q,w,bV,j,x,b3,b,t,bq,r,A,bN,cZ,b1,eL,bl] [1,y,D,I,34271411,eA,cW,cF,b2,M,bu,bU,eB,bC,J,bT,bk,N],p [o,c,q,w,d,j,b,t,bq,i,bv,bm,bb,A,bN,cZ,dg,bl] [1,y,D,I,11375199,f8,b2,M,cs,b0,bo,32376146,bo,73112320,bC,J,bk,N],p [o,c,q,w,j,x,b3,b,t,r,bm,A,bN,cZ,b1,cv,eM,bl] [1,y,D,I,er,37469327,eH,b2,M,bU,53263279,ev,bC,J,bT,eF,bk,N],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,bN,cZ,co,cK,bl] [3,bp,b6,b7,61506446,242430291,ca,ba,582555900,b8,dp,dw,cr,-168759230,b9,872012,7445451,b5],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,A,bN,cZ,cL,bl] [1,y,D,I,34531332,35200327,b2,M,204247610,b0,cF,125932933,eK,14755860,bC,J,bk,N],p [o,c,q,w,j,x,b3,b,t,dY,bb,A,cY,cu,cM,d0,cJ,bl] [4,bZ,cj,ck,ft,80595663,fe,ci,cn,dT,db,fv,80856500,fl,275825800,cl,b0,cg],p [o,c,q,w,j,x,b3,b,t,bb,A,cY,cu,cM,d0,co,cJ,bl] [4,bZ,cj,ck,fx,fb,fa,ci,cn,db,fu,dJ,fm,287777940,cl,2988035,b0,cg],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,cM,d0,co,dZ,bl] [3,bp,b6,b7,73915531,19066761,ca,ba,fq,b8,dp,dw,cr,330077335,b9,bi,fr,b5],p [o,c,q,w,bV,j,x,b3,b,t,bq,r,A,cM,d0,b1,eL,bl] [1,y,D,I,34271411,eA,cW,cF,b2,M,bu,bU,eB,dQ,J,bT,bk,N],p [o,c,q,w,d,j,b,t,bq,i,bv,bm,bb,A,cM,d0,dg,bl] [1,y,D,I,11375199,f8,b2,M,cs,b0,bo,32376146,bo,73112320,dQ,J,bk,N],p [o,c,q,w,j,x,b3,b,t,r,bm,A,cM,d0,b1,cv,eM,bl] [1,y,D,I,er,37469327,eH,b2,M,bU,53263279,ev,dQ,J,bT,eF,bk,N],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,cM,d0,co,cK,bl] [3,bp,b6,b7,61506446,242430291,ca,ba,582555900,b8,dp,dw,cr,168759230,b9,872012,7445451,b5],p [o,c,q,w,d,e,b,t,bq,i,bv,bm,bb,A,cM,d0,cL,bl] [1,y,D,I,34531332,35200327,b2,M,204247610,b0,cF,125932933,eK,14755860,dQ,J,bk,N],p [o,c,q,d,b,l,t,i,dY,bm,ct,bG,z,B,bs,bd,eN,cv] [6,cD,cG,1322964188,253935040,391321772,cB,86270874,dt,363157120,546532751,cI,cH,bP,168783198,fy,2472411172,1253712524],p [o,c,q,d,e,b,l,t,i,ct,bG,z,B,bs,bd,eN,cv,dg] [6,cD,cG,1633600494,127037144,323962792,321294020,cB,86270874,546532751,cI,cH,bP,812051326,fy,3032633188,1253712524,bh],p [o,c,q,d,e,b,l,t,i,ct,bG,z,B,bs,bd,eN,cv,cK] [1,y,D,272266749,1720704,44267722,63275080,M,b0,108109426,J,I,N,96437581,bo,554069248,160321704,bk],p [o,c,q,d,b,l,t,i,bm,ct,bG,z,B,bs,bd,eN,cv,cL] [6,cD,cG,1527211798,207249872,438006940,cB,86270874,106388696,663245671,cI,cH,bP,238810950,fy,3266059028,1020286684,bh],p [o,c,q,d,e,b,t,df,ct,bG,z,B,bs,dV,fE,h0,cJ,h1] [1,y,D,218987470,49322898,b2,M,481607540,29178229,J,I,N,cU,cF,384560916,bu,bi,dT],p [g,z,V,d,e,x,b,l,f,h,r,bt,bA,be,eO,dh,h3,W] [3,b6,b7,cm,ch,dK,bx,bn,ba,bh,b8,cV,bp,fw,b9,bc,32867198,b5],p [g,z,d,e,x,b,l,f,h,r,bt,bA,be,U,bW,dh,bM,W] [3,b6,cm,ch,dK,bx,bn,ba,bh,b8,cV,bp,fw,eg,b9,bc,b7,b5],p [g,z,V,d,e,x,b,l,f,h,r,bt,U,bW,dh,d1,dC,W] [3,b6,b7,cm,ch,dK,bx,bn,ba,bh,b8,cV,eg,b9,bc,fw,-112995150,b5],p [g,z,V,d,e,x,b,l,f,h,r,bt,U,bW,dh,cb,cc,W] [3,b6,b7,cm,ch,dK,bx,bn,ba,bh,b8,cV,eg,b9,bc,-812512640,y,b5],p [g,z,V,d,e,x,b,l,f,h,r,bt,U,bW,dh,e0,dD,W] [3,b6,b7,cm,ch,dK,bx,bn,ba,bh,b8,cV,eg,b9,bc,737182540,bp,b5],p [g,V,d,e,x,b,l,f,h,r,bt,bA,be,e1,cd,bw,W,dh] [3,b7,cm,ch,dK,bx,bn,ba,bh,b8,cV,bp,fw,32867198,b9,b6,b5,bc],p [g,c,V,j,bB,l,f,h,i,h6,e2,e1,cd,bw,W,bf,bd,h7] [1,y,I,104291003,5914424,95466672,M,bi,b0,17990554,268860310,32861946,J,D,N,eo,bo,226893452],p [g,c,V,d,e,b,f,h,i,e2,e1,cd,bw,W,bs,bf,bd,h8] [1,y,I,131447780,fg,b2,M,bi,b0,bo,1,J,D,N,cU,eo,bo,bn]]
@[reducible] def c11:List FQ.C:=[p [g,c,V,d,e,b,l,f,h,dX,e1,cd,bw,W,bs,bf,fF,gi] [3,bp,b7,dM,dx,bx,bn,ba,bh,bR,32867198,b9,b6,b5,dy,du,b8,bc],p [g,c,V,d,e,b,l,f,h,i,e1,cd,bw,W,bY,bd,bf,gi] [3,bp,b7,dM,dx,bx,bn,ba,bh,b8,32867198,b9,b6,b5,dy,bR,du,bc],p [g,c,e,b,l,f,h,i,cx,cX,bj,bf,di,dj,ce,d2,bs,ef] [1,y,95395346,107532302,10500,M,bi,b0,131447780,bo,-114091800,eo,D,I,J,N,349495901,131437280],p [g,c,d,j,b,l,f,h,i,eP,bf,di,dj,ce,d2,dW,bd,dU] [1,y,ez,224205827,50486402,57056400,M,bi,b0,86379532,eo,D,I,J,N,cE,bo,122431966],p [g,c,d,b,l,f,h,i,cx,bj,bf,di,dj,ce,d2,bs,bd,fG] [3,bp,dM,bx,bn,ba,bh,b8,bc,cA,du,b6,b7,b9,b5,dy,bR,dx],p [g,c,d,e,b,l,f,h,i,bj,bf,di,dj,ce,d2,bY,bd,gk] [3,bp,dM,dx,bx,bn,ba,bh,b8,cA,du,b6,b7,b9,b5,dy,bR,bc],p [g,c,z,d,x,b,f,h,i,bf,bM,dk,dl,cy,bd,fG,h9,ha] [1,y,D,ez,cU,b2,M,bi,b0,eo,I,J,-28528200,N,bo,600357331,286871864,bn],p [g,c,z,d,e,b,l,f,h,bf,dl,bM,dk,cy,bd,gm,bs,fF] [3,bp,b6,cm,dx,bx,bn,ba,bh,du,eg,b7,b9,b5,bR,bc,dy,b8]]
@[reducible] def c12:List FQ.C:=[p [o,c,q,j,bB,l,t,h,i,hb,bm,bG,z,B,dV,bd,dZ,hc,dW] [1,y,D,435001571,55728870,163271672,M,bi,b0,195074560,131452784,J,I,N,155403080,bo,195074560,195074560,553420796],p [g,z,V,d,e,x,b,f,h,i,d3,r,bg,df,bA,be,eO,dh,gn] [2,dq,dr,573701726,626970854,699075800,eu,dv,11671290,4822669,2,23934289,2,262937584,dA,391493404,ds,310806160,dB],p [g,z,V,d,e,j,b,l,f,h,i,bv,bg,bA,be,go,eO,cf,gn] [5,bK,bS,bI,bQ,523351103,bO,bE,bH,bu,bF,1016018676,bc,bD,eI,44834342,bL,bc,bJ],p [g,z,V,d,e,j,b,l,f,h,i,bv,bg,bA,be,go,eO,cf,W] [5,bK,bS,bI,bQ,523351103,bO,bE,bH,bu,bF,1016018676,bc,bD,eI,44834342,bL,bc,bJ],p [g,z,d,e,j,bz,b,l,f,h,i,bg,bA,be,U,bW,cf,bM,W] [5,bK,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,bD,eI,eJ,bL,bc,bS,bJ],p [g,z,V,d,e,j,bz,b,l,f,h,i,bg,U,bW,cf,d1,dC,W] [5,bK,bS,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,eJ,bL,bc,eI,-188325250,bJ],p [g,z,V,d,e,j,bz,b,l,f,h,i,bg,U,bW,cf,cb,cc,W] [15,d8,d9,eE,ej,554034633,1016018676,eC,ek,dc,cs,da,dR,199587966,cR,es,fY,bD,de],p [g,z,V,d,e,j,bz,b,l,f,h,i,bg,U,bW,cf,e0,dD,W] [5,bK,bS,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,eJ,bL,bc,dd,bD,bJ],p [g,V,d,e,j,bz,b,l,f,h,r,bg,cd,bN,bw,W,cf,fH,dC] [15,d9,eE,ej,eD,eh,eC,ek,dc,cs,da,dz,cR,f7,d8,de,es,-1860176322,-564975750],p [g,V,d,e,j,bz,b,l,f,h,r,bg,cd,bN,bw,W,cf,cb,cc] [15,d9,eE,ej,eD,eh,eC,ek,dc,cs,da,dz,cR,f7,d8,de,es,fY,bD],p [g,V,d,e,j,bz,b,l,f,h,r,bg,cd,bN,bw,W,cf,e0,dD] [15,d9,eE,ej,eD,eh,eC,ek,dc,cs,da,dz,cR,f7,d8,de,es,1295200572,fo],p [g,V,d,e,b,l,f,h,i,cd,bN,bw,W,cf,bY,e3,bd,fH,dC] [5,bS,bI,bQ,bO,bE,bH,bu,bF,bL,44834342,bK,bJ,bc,74326929,f4,dR,-620058774,-188325250],p [g,V,d,e,b,l,f,h,i,cd,bN,bw,W,cf,bY,e3,bd,cb,cc] [15,d9,eE,ej,eC,ek,dc,cs,da,cR,f7,d8,de,es,222980787,fZ,2331046260,fY,bD],p [g,V,d,e,b,l,f,h,i,cd,bN,bw,W,cf,bY,e3,bd,e0,dD] [5,bS,bI,bQ,bO,bE,bH,bu,bF,bL,44834342,bK,bJ,bc,74326929,f4,dR,dd,bD],p [g,z,V,d,e,x,b,f,d3,r,bt,bg,bA,fI,e2,fJ,cd,cM,W] [1,D,I,264014176,304477471,234563067,b2,M,bi,b0,109139188,bi,y,115059458,17001042,201496532,J,44538488,N],p [g,z,V,d,e,x,b,f,d3,r,bt,bg,bA,fI,e2,fJ,he,B,W] [1,D,I,264014176,304477471,234563067,b2,M,bi,b0,109139188,bi,y,115059458,17001042,201496532,40199492,J,N],p [g,z,V,d,e,x,b,f,d3,r,bt,bg,bA,fI,e2,fJ,dE,bW,W] [1,D,I,264014176,304477471,234563067,b2,M,bi,b0,109139188,bi,y,115059458,17001042,201496532,40199492,J,N],p [g,c,d,b,l,f,h,i,r,bt,be,cp,bj,bw,e4,gp,fK,d4,cy] [6,cD,et,dO,dN,cB,dt,ch,dP,dS,f9,dL,dH,cG,cH,bc,cI,bc,bP],p [g,c,d,b,l,f,h,i,r,bt,be,cp,bj,bw,e4,fK,d4,gp,cy] [6,cD,et,dO,dN,cB,dt,ch,dP,dS,f9,dL,dH,cG,cH,cI,bc,bc,bP],p [g,c,d,b,l,f,h,i,r,bt,be,cp,bj,gr,dm,bM,fL,d4,eQ] [6,cD,et,dO,dN,cB,dt,ch,dP,dS,f9,dL,dH,bc,cG,cH,cI,bc,bP],p [g,c,d,b,l,f,h,i,r,bt,be,cp,bj,dm,bM,fL,d4,gr,eQ] [6,cD,et,dO,dN,cB,dt,ch,dP,dS,f9,dL,dH,cG,cH,cI,bc,bc,bP],p [g,c,d,b,l,f,h,i,r,bt,cp,bj,bf,dm,eR,ce,d4,eS,e5] [6,cD,et,dO,dN,cB,dt,ch,dP,dS,dL,dH,916347048,cG,cH,cI,bc,bc,bP],p [g,c,d,x,b,l,f,h,dX,r,bj,bf,di,dj,ce,d4,d2,bs,eS] [3,bp,cm,f5,bx,bn,ba,bh,cV,b8,cA,du,b6,b7,b9,cE,b5,fi,cE],p [g,c,d,x,b,f,h,df,gs,bj,bf,di,dj,ce,d2,bs,fE,gu,eT] [4,bZ,1075511061,29181904,ci,cn,dT,1388583860,334042756,356993500,610898032,cj,ck,cl,cg,1368969700,1578841826,bF,b0],p [g,c,d,x,b,l,f,h,i,bj,bf,di,dj,ce,d4,d2,bY,bd,eS] [3,bp,cm,f5,bx,bn,ba,bh,b8,cA,du,b6,b7,b9,cE,b5,fi,bR,cE],p [g,c,z,V,d,e,j,bB,l,f,h,r,bg,be,e6,br,hg,bl,eQ] [15,fo,d8,d9,3142959494,450564218,eD,801683368,95218466,dc,cs,da,dz,1295200572,eh,fZ,199587966,cR,de],p [g,c,d,e,j,bB,l,f,h,r,bg,be,e6,br,hh,bw,e4,eU,e5] [15,fo,3142959494,450564218,eD,801683368,95218466,dc,cs,da,dz,1295200572,eh,fZ,199587966,d8,d9,cR,de],p [g,c,z,d,e,b,f,h,i,br,bf,dl,bM,dk,cy,bd,gm,bs,hi] [1,y,D,ez,fg,b2,M,bi,b0,bn,415662068,-28528200,I,J,N,bo,bE,cU,bn],p [g,c,z,d,e,b,l,f,h,i,be,br,dl,bM,dk,cy,bd,bs,hj] [5,bD,bK,bI,bQ,bO,bE,bH,bu,bF,dd,f4,eJ,bS,bL,bJ,dR,74326929,bc],p [g,c,z,d,j,x,bB,l,f,i,d3,be,br,dl,bM,dk,cy,bd,hk] [1,y,D,1534727742,974307397,18203680,375581668,483124470,M,b0,bi,1089316724,-621020616,201362743,I,J,N,bo,626856262],p [g,c,z,d,e,b,f,h,i,br,bf,dl,bM,dk,cy,bd,bY,e3,hm] [1,y,D,ez,fg,b2,M,bi,b0,bn,415662068,-28528200,I,J,N,bo,cU,bn,bE],p [g,c,z,d,e,b,l,f,h,dX,bt,be,br,dl,bM,dk,cy,fF,gu] [5,bD,bK,bI,bQ,bO,bE,bH,bu,702688491,74326929,dd,f4,eJ,bS,bL,bJ,bF,bc]]
@[reducible] def c13:List FQ.C:=[p [g,c,V,d,x,b,f,d3,bt,bg,bX,br,cq,bf,e7,bw,B,eT,W] [12,fj,en,1937906101,305554972,el,ey,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,-827477400,em,ep,b8,eG],p [g,c,V,b,f,r,bX,br,bf,e7,bw,B,b1,hn,fM,eV,W,ho,bs] [7,263655350,82931401,752799614,161037828,543910794,5204112,978565923,3005386954,-403945010,81651913,10124324,443261441,317564121,441141856,20424761,26839519,1438032345,2005623451],p [g,c,V,d,x,b,f,i,br,cq,bf,e7,bw,B,eV,W,bY,e3,bd] [1,y,I,ez,50080324,b2,M,b0,69830512,178351188,292385532,bC,D,J,bk,N,-413947175,40652282,bo],p [g,c,V,d,e,bz,f,r,br,bf,e7,bw,B,b1,fN,W,bs,gq,hp] [1,y,I,403563784,352526586,19345082,M,bU,-48523312,55677884,31058938,D,J,bT,bk,N,407894361,b2,355061472],p [g,c,V,d,j,b,f,r,cp,bX,br,bf,e7,bw,B,b1,eW,eX,W] [3,bp,b7,fs,fk,ca,ba,ff,1554755082,fp,fc,f6,-260653980,b6,b9,fd,cr,bh,b5],p [g,c,z,V,d,x,b,f,d3,bt,bg,bX,br,cq,bf,dE,e8,eT,W] [12,fj,em,en,1937906101,305554972,el,ey,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,827477400,ep,b8,eG],p [g,c,z,V,d,j,x,b,f,r,br,cq,bf,dE,e8,b1,fM,eV,W] [1,y,D,I,205546300,332642611,cW,b2,M,bU,69830512,137698906,292385532,dQ,J,bT,40652282,bk,N],p [g,c,z,V,d,b,f,r,cp,bX,br,cq,gv,bf,dE,e8,b1,fN,W] [4,bZ,cj,ck,1581150592,ci,cn,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,230825720,cl,253292252,ei,cg],p [g,c,z,V,d,j,b,f,r,cp,bX,br,bf,dE,e8,b1,eW,eX,W] [3,bp,b6,b7,fs,fk,ca,ba,ff,1554755082,fp,fc,f6,260653980,b9,fd,cr,bh,b5],p [g,c,z,V,j,x,b,f,r,cp,bX,br,bf,dE,e8,b1,eW,eX,W] [3,bp,b6,b7,fk,fs,ca,ba,ff,777387358,fp,fc,f6,260653980,b9,fd,cr,bh,b5],p [g,c,z,V,d,x,b,f,d3,bt,bg,bX,br,cq,bf,bW,eY,eT,W] [12,fj,em,en,1937906101,305554972,el,ey,26892315,514470189,306337483,1261734767,3721436318,767023042,4228627664,ep,827477400,b8,eG],p [g,c,z,V,d,j,x,b,f,r,br,cq,bf,bW,eY,b1,fM,eV,W] [1,y,D,I,205546300,332642611,cW,b2,M,bU,69830512,137698906,292385532,J,dQ,bT,40652282,bk,N],p [g,c,z,V,d,b,f,r,cp,bX,br,cq,gv,bf,bW,eY,b1,fN,W] [4,bZ,cj,ck,1581150592,ci,cn,310806168,362930424,71232770,96985390,317161755,162401099,1169542128,cl,230825720,253292252,ei,cg],p [g,c,z,V,d,j,b,f,r,cp,bX,br,bf,bW,eY,b1,eW,eX,W] [3,bp,b6,b7,fs,fk,ca,ba,ff,1554755082,fp,fc,f6,b9,260653980,fd,cr,bh,b5],p [g,z,V,d,e,bB,l,f,h,r,bg,bX,e6,br,cq,fH,dC,eU,fO] [24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,fX,474581554,-1273131472,-903961200,34711968,92021208],p [g,z,V,d,e,bB,l,f,h,r,bg,bX,e6,br,cq,cb,cc,eU,fO] [24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,fX,474581554,-971811072,301320400,34711968,92021208],p [g,z,V,d,e,bB,l,f,h,r,bg,bX,e6,br,cq,e0,dD,eU,fO] [24,279949416,284336232,5290422914,1834165794,87380375,70299577,552129696,140055504,345083496,1013169008,294943799,1299054023,fX,474581554,369170272,903961200,34711968,92021208]]
@[reducible] def c14:List FQ.C:=[p [g,c,d,e,j,bz,b,l,f,h,i,bg,be,bj,bw,e4,fK,cN,hr,cy] [5,bD,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,dd,ew,bK,bS,bL,cC,cC,bJ],p [g,c,d,e,j,bz,b,l,f,h,i,bg,be,bj,dm,bM,fL,cN,hs,eQ] [5,bD,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,dd,ew,bK,bS,bL,cC,cC,bJ],p [g,c,d,e,j,bz,b,l,f,h,i,bg,be,bj,dm,eR,ce,cN,gw,e5] [5,bD,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,dd,ew,bK,bS,bL,cC,cC,bJ],p [g,c,d,e,j,bz,b,l,f,h,i,bg,bj,bf,dm,eR,ce,cN,fQ,e5] [5,bD,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,ew,165944508,bK,bS,bL,cC,cC,bJ],p [g,c,d,e,j,bz,b,l,f,h,i,bg,be,bj,gw,dm,eR,ce,cN,e5] [5,bD,bI,bQ,cQ,cT,bO,bE,bH,bu,bF,cS,dd,ew,cC,bK,bS,bL,cC,bJ],p [g,c,d,e,bz,b,l,f,h,i,bv,bg,cX,be,bj,eZ,e9,ce,cN,d2] [3,bp,733112600,173985522,135594673,97112018,225516388,ba,bh,b8,100875193,146548151,127439992,106112124,108694376,b6,b7,b9,70535706,b5],p [g,d,x,b,l,f,h,i,r,bt,bA,bj,ht,cz,d1,ea,dF,d4,eS,dG] [6,1721105184,dL,dO,dN,cB,dt,ch,dP,dS,cD,dH,cG,cH,162107220,bP,cI,571644056,384562040,26033976],p [g,d,e,b,l,f,h,r,bt,cX,bj,gx,cz,d1,ea,dF,cO,cP,dG,dC] [3,527056623,129990785,bx,bn,ba,bh,b8,46442409,333495969,cA,238148087,b7,81053610,b5,b9,b6,58547331,13016988,-112995150],p [g,d,x,b,l,f,h,dX,r,bj,cz,ea,dF,cO,cP,dG,cb,cc,bs,fQ] [3,cm,f5,bx,bn,ba,bh,cV,b8,cA,b7,b5,b9,b6,58547331,cE,dI,y,fi,285822028],p [g,e,b,l,f,h,i,cx,cX,bj,cz,d5,eb,ec,cb,cc,bs,cO,cP,ef] [3,286186038,322596906,31500,ba,bh,b8,394343340,bR,-342275400,b7,b5,b9,bP,dI,y,1048487703,b6,48559017,394311840],p [g,d,j,b,l,f,h,i,eP,cz,d5,eb,ec,cb,cc,cO,cP,dW,bd,dU] [3,cm,672617481,151459206,171169200,ba,bh,b8,259138596,b7,b5,b9,bP,dI,y,b6,48559017,896517048,bR,367295898],p [g,d,b,l,f,h,i,cx,bj,cz,d5,eb,ec,cb,cc,bs,cO,cP,bd,fG] [3,dM,bx,bn,ba,bh,b8,bc,cA,b7,b5,b9,bP,dI,y,dy,b6,48559017,bR,dx],p [g,d,x,b,l,f,h,i,bj,cz,ea,dF,cO,cP,dG,cb,cc,bY,bd,fQ] [3,cm,f5,bx,bn,ba,bh,b8,cA,b7,b5,b9,b6,58547331,cE,dI,y,fi,bR,285822028],p [g,d,e,b,l,f,h,i,bj,cz,d5,eb,ec,cb,cc,bY,bd,cO,cP,gk] [3,dM,dx,bx,bn,ba,bh,b8,cA,b7,b5,b9,bP,dI,y,dy,bR,b6,48559017,bc],p [g,d,e,b,l,f,h,r,bt,cX,bA,bj,gx,cz,ea,dF,cO,cP,dG,dD] [3,527056623,129990785,bx,bn,ba,bh,b8,46442409,333495969,31941540,cA,238148087,b7,b5,b9,b6,58547331,13016988,81053610]]
@[reducible] def c15:List FQ.C:=[p [g,d,e,j,bz,b,l,f,h,i,bg,bA,eP,e4,eZ,e9,d1,d5,fR,cN,gy] [5,bI,284357218,cQ,cT,252432010,285282000,bH,bu,bF,cS,bD,133058644,28177152,bK,31059563,eI,bJ,bL,127724528,cR],p [g,d,e,j,bz,b,l,f,h,i,bg,bA,bj,eZ,e9,gz,d1,d5,fR,cN,hv] [7,2007956048,516757042,168382609,406516884,189664434,563135180,161037828,40849522,100649353,362607196,263655350,327480760,55670581,82931401,25981332,958249170,26839519,10124324,192281020,56354304],p [g,d,e,j,bz,b,l,f,h,i,bg,bA,eP,e9,gz,hw,d1,d5,fR,dG,gy] [7,2007956048,353016662,168382609,406516884,353404814,399394800,161037828,40849522,100649353,362607196,263655350,163740380,2675266,81651913,80256135,958249170,26839519,10124324,56354304,192281020],p [g,d,e,j,bz,b,l,f,h,i,bg,cX,bA,bj,eZ,e9,d1,hx,dF,hA,cN] [9,2459677560,678160422,194176535,577083148,239268102,728617116,207048636,52520814,129406311,425549180,121980216,338985450,430219032,104981031,106626087,1245793158,34507953,13016988,69015906,250658082],p [g,d,x,b,f,h,df,gs,bj,cz,d5,eb,ec,cb,cc,bs,cO,cP,fE,hB,hC] [12,3226533183,87545712,el,ey,26892315,4165751580,1002128268,1070980500,en,eG,ep,92021208,-173554240,bZ,4106909100,em,194236068,4736525478,da,b8]]
end _F758_0
private theorem _k0:FQ.allOk 1 _F758_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F758_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F758_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F758_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F758_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F758_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F758_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F758_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 16 _F758_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 17 _F758_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 17 _F758_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 17 _F758_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 18 _F758_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 18 _F758_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 19 _F758_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 20 _F758_0.c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
theorem cashG256x68p7a65db1022:MixRules62 .aux 256 ⟨358362232,250819430,-349537901,114112800,172759064,-286855864,-17355980,0,37665050,5000,5835646,14378479,-152724508,23005404,11664559,11847343,1446332⟩ 3834217:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w6:=h.q.he.1;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m1:=h.q.hL;have m2:=h.q.hi;have m3:=h.q.hr;have m5:=h.q.hX;have m7:=h.limit;have m8:=h.cz;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q1,q7,y4,o8⟩|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7⟩
  ·rcases compatibleZero67x0 (mix) q1 (by decide) with ⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9,o1⟩
   ·exact FQ.g16 _k8 0 m0 m2 m9 x1 m8 w4 w0 un ue ezr erz q1 q7 y4 o8 j9
   ·exact FQ.g16 _k8 1 m0 m2 m9 x1 w4 w0 un ue ezr erz q1 q7 y4 o8 j9 o1
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·exact False.elim (FQ.f8 _k7 0 w6 w8 w9 h.b0 x1 az hz.hw q1 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·exact FQ.g17 _k9 0 m0 m1 m5 w8 w9 m3 m9 m8 w3 ezr erz az hz.hw q1 q7 q8 q5
     ·exact FQ.g17 _k9 1 m0 m1 m5 w8 w9 m3 m9 w3 ezr erz az hz.hw q1 q7 q8 q5 j7
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩
    ·rcases h.cash67 with q3|⟨q3,q5⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q3)
     ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q2,j0⟩|⟨q2,j0,y0⟩
      ·exact FQ.g17 _k9 2 m0 m1 m5 w8 w9 m3 m9 m8 ezr erz az hz.hw q1 q7 q4 q5 j0
      ·exact FQ.g17 _k9 3 m0 m1 m5 w8 w9 m3 m9 ezr erz az hz.hw q1 q7 q4 q5 j0 y0
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·exact FQ.g17 _k9 4 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr q1 q7 q4 q8 q5
     ·exact FQ.g17 _k9 5 m0 m1 m5 w7 m2 m9 m7 w0 un ez ezr q1 q7 q4 q8 q5 j7
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·rcases h.zero67plus with q2|q2|q2|q2|⟨q2,j0⟩|q2|q2|q2
      ·exact False.elim (FQ.f1 _k0 1 q0 q2)
      ·exact False.elim (FQ.f3 _k2 0 q8 q2)
      ·exact FQ.g17 _k9 6 m0 m1 m5 w8 m3 m9 m8 ut ez erz q1 q7 q0 j2 j3 q5 q2
      ·exact FQ.g17 _k9 7 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q2
      ·exact FQ.g17 _k9 8 m0 m1 m5 w8 w9 m9 m8 m7 w0 un ezr erz hz.hw q1 q7 q5 j0
      ·exact FQ.g17 _k9 9 m0 m1 m5 w6 w8 w9 m3 m9 m8 ut erz q1 q7 q0 j2 q5 q2
      ·exact FQ.g17 _k9 10 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q2
      ·exact FQ.g17 _k9 11 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q2
     ·exact FQ.g17 _k9 12 m0 m1 m5 w6 w8 w9 m3 m9 m7 ut erz q1 q7 q0 j3 q5 j7
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·rcases h.zero66 with q2|q2|q2|q2
      ·exact False.elim (FQ.f1 _k0 1 q0 q2)
      ·exact False.elim (FQ.f3 _k2 0 q8 q2)
      ·rcases h.zero67plus with q6|q6|q6|q6|⟨q6,j8⟩|q6|q6|q6
       ·exact False.elim (FQ.f1 _k0 1 q0 q6)
       ·exact False.elim (FQ.f3 _k2 0 q8 q6)
       ·exact FQ.g17 _k9 13 m0 m1 m5 m2 m3 m9 m8 w0 un ezr erz q1 q7 j3 q5 q2 q6
       ·exact FQ.g17 _k9 14 m0 m1 m5 w6 w9 m9 m8 m7 ut ezr erz hz.hw q1 q7 q0 q5 q6
       ·exact FQ.g17 _k9 15 m0 m1 m5 w9 m3 m9 m8 m7 w0 un ezr erz q1 q7 q5 q2 q6
       ·exact FQ.g17 _k9 16 m0 m1 m5 w8 w9 m3 m9 m8 ut erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 10 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
       ·exact FQ.g17 _k9 11 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
      ·exact FQ.g17 _k9 17 m0 m1 m5 w7 m2 w8 m9 m8 w0 un ezr erz q1 q7 j3 q5 q2
     ·exact FQ.g17 _k9 18 m0 m1 m5 w7 w8 m9 m7 w0 un ez ezr erz q1 q7 j3 q5 j7
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·exact FQ.g17 _k9 19 m0 m1 m5 w8 w9 m3 m9 m8 ut ez erz q1 q7 q0 j2 j3 q5
     ·exact FQ.g17 _k9 20 m0 m1 m5 w8 w9 m3 m9 ut ez erz q1 q7 q0 j2 j3 q5 j7
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·rcases h.alignedZero73 q0 q8 with ⟨q2,alignedPay⟩|⟨⟨q2,j0⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k9 21 m0 m1 m5 w6 w8 m3 m9 m8 ut erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 22 m0 m1 m5 w6 w8 m3 m9 m8 m7 ut ez erz q1 q7 q0 q5 q6
      ·rcases alignedPay with q6|⟨q6,j8⟩
       ·exact FQ.g17 _k9 23 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 j0 q6
       ·exact FQ.g17 _k9 24 m0 m1 m5 w8 w9 m3 m9 m8 m7 ut ez erz q1 q7 q0 q5 j8
      ·exact FQ.g17 _k9 25 m0 m1 m5 w6 w8 w9 m3 m9 m8 ut erz q1 q7 q0 j3 q5 q2
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k9 26 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 10 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k9 27 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 11 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
     ·exact FQ.g17 _k9 28 m0 m1 m5 w7 m2 m9 m7 w0 un ez ezr q1 q7 q4 j3 q5 j7
    ·rcases compatibleZero67x1 (mix) q1 (by decide) with ⟨q3,q5⟩|⟨q3,q5,j7⟩
     ·rcases h.alignedZero73 q0 q8 with ⟨q2,alignedPay⟩|⟨⟨q2,j0⟩,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩|⟨q2,alignedPay⟩
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k9 29 m0 m1 m5 w6 w8 m3 m9 m8 ut erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 22 m0 m1 m5 w6 w8 m3 m9 m8 m7 ut ez erz q1 q7 q0 q5 q6
      ·rcases alignedPay with q6|⟨q6,j8⟩
       ·exact FQ.g17 _k9 30 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 j0 q6
       ·exact FQ.g17 _k9 24 m0 m1 m5 w8 w9 m3 m9 m8 m7 ut ez erz q1 q7 q0 q5 j8
      ·exact FQ.g17 _k9 31 m0 m1 m5 w6 w8 w9 m3 m9 m8 ut erz q1 q7 q0 j3 q5 q2
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k10 0 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 10 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
      ·rcases alignedPay with q6|q6
       ·exact FQ.g17 _k10 1 m0 m1 m5 m3 m9 m8 re ut ezr erz q1 q7 q0 j3 q5 q2 q6
       ·exact FQ.g17 _k9 11 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 q5 q6
     ·exact FQ.g17 _k10 2 m0 m1 m5 w7 m2 m9 m7 w0 un ez ezr erz q1 q7 j3 q5 j7
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·exact False.elim (FQ.f8 _k7 1 w6 w8 w9 h.b0 x1 az hz.hw q1 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 3 m0 m1 m5 w8 w9 m3 m9 m8 w3 ezr erz az hz.hw q1 q7 q8 q5
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩
    ·rcases h.cash67 with q3|⟨q3,q5⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q3)
     ·obtain ⟨q2,j0⟩:=compatibleZero67x2 (mix) q1 (by decide)
      exact FQ.g17 _k10 4 m0 m1 m5 w8 w9 m3 m9 m8 ezr erz az hz.hw q1 q7 q4 q5 j0
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 5 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr q1 q7 q4 q8 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 6 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 7 m0 m1 m5 w7 w8 m9 m8 m7 w0 un ez ezr erz q1 q7 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 8 m0 m1 m5 w8 w9 m3 m9 m8 ut ez erz q1 q7 q0 j2 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 9 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr q1 q7 q4 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x2 (mix) q1 (by decide)
     exact FQ.g17 _k10 10 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr erz q1 q7 j3 q5
  ·rcases h.noGPay with q4|⟨q4,q9⟩|q4
   ·exact False.elim (FQ.f8 _k7 2 w6 w8 w9 h.b0 x1 az hz.hw q1 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 11 m0 m1 m5 w8 w9 m3 m9 m8 w3 ezr erz az hz.hw q1 q7 q8 q5
   ·rcases h.zeros60 with ⟨q0,q8⟩|⟨q0,q8⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩|⟨q0,q8,j2,j3⟩
    ·rcases h.cash67 with q3|⟨q3,q5⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q3)
     ·obtain ⟨q2,j0⟩:=compatibleZero67x3 (mix) q1 (by decide)
      exact FQ.g17 _k10 12 m0 m1 m5 w8 w9 m3 m9 m8 ezr erz az hz.hw q1 q7 q4 q5 j0
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 13 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr q1 q7 q4 q8 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 14 m0 m1 m5 w6 w8 w9 m3 m9 m8 m7 ut erz q1 q7 q0 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 15 m0 m1 m5 w7 w8 m9 m8 m7 w0 un ez ezr erz q1 q7 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 16 m0 m1 m5 w8 w9 m3 m9 m8 ut ez erz q1 q7 q0 j2 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 17 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr q1 q7 q4 j3 q5
    ·obtain ⟨q3,q5⟩:=compatibleZero67x3 (mix) q1 (by decide)
     exact FQ.g17 _k10 18 m0 m1 m5 w7 m2 m9 m8 m7 w0 un ez ezr erz q1 q7 j3 q5
  ·rcases compatibleZero67x4 (mix) q1 (by decide) with ⟨q4,q9,j5⟩|⟨q4,q9,j5⟩|⟨q4,q9⟩
   ·rcases h.vCases with q0|⟨q0,q8,j2,j3,o9,t0⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q3|q3
     ·exact False.elim (FQ.f6 _k5 0 w8 ez kwz q1 q3)
     ·rcases h.uCases with q2|⟨q2,j0,y0,y1,o4⟩
      ·rcases h.zeros60 with ⟨q6,j8⟩|⟨q6,j8⟩|⟨q6,j8,y5,y9⟩|⟨q6,j8,y5,y9⟩|⟨q6,j8,y5,y9⟩|⟨q6,j8,y5,y9⟩|⟨q6,j8,y5,y9⟩
       ·rcases splitGap53 h.modT (by decide) (0) with j4|j4
        ·exact False.elim (FQ.f2 _k1 0 q2 q6 j4)
        ·rcases step53 w (0) with j6|j6
         ·exact FQ.g16 _k8 2 m0 m1 m2 h.q.hK m9 m8 w4 q7 q4 q9 j5 q0 q3 q2 j4 j6
         ·exact FQ.g16 _k8 3 m0 m1 w7 w8 h.b0 x1 m8 w4 ez q1 q7 q9 j5 q2 j4 j6
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with j4|j4
        ·rcases step53 w (0) with j6|j6
         ·exact FQ.g16 _k8 4 m0 m1 m2 h.q.hK m9 m8 w4 w0 q7 q4 q9 j5 q0 q3 q2 j6
         ·exact FQ.g18 _k12 0 m0 m1 w8 h.b0 x1 m8 w4 w0 ay ez q7 q9 j5 q3 q2 j8 j4 j6
        ·rcases step53 w (0) with j6|j6
         ·exact FQ.g16 _k8 4 m0 m1 m2 h.q.hK m9 m8 w4 w0 q7 q4 q9 j5 q0 q3 q2 j6
         ·exact FQ.g16 _k8 5 m0 m1 w7 w8 h.b0 x1 m8 w4 w0 ez q1 q7 q9 j5 q2 j6
       ·exact FQ.g17 _k10 19 m0 m1 w7 m9 x1 m8 w0 w3 ez q1 q7 q9 j5 q0 q2 j8 y5
       ·exact FQ.g17 _k10 20 m0 m1 w7 m2 m9 x1 m8 w0 q1 q7 q9 j5 q0 q2 j8 y5 y9
       ·exact FQ.g17 _k10 19 m0 m1 w7 m9 x1 m8 w0 w3 ez q1 q7 q9 j5 q0 q2 j8 y5
       ·exact FQ.g17 _k10 21 m0 m1 w7 m2 m9 x1 m8 w0 q1 q7 q9 j5 q0 q2 j8 y5 y9
       ·exact FQ.g17 _k10 22 m0 m1 w7 m9 x1 m8 w0 ez q1 q7 q9 j5 q0 q2 j8 y5 y9
      ·rcases h.fix with q6|⟨q6,j8,y5⟩
       ·exact False.elim (FQ.f1 _k0 0 j0 q6)
       ·rcases h.cash67 with j4|⟨j4,y3⟩
        ·exact False.elim (FQ.f1 _k0 0 j0 j4)
        ·rcases step53 T (10) with j6|j6
         ·exact FQ.g17 _k10 23 m0 m1 w7 m2 m9 m8 uk q1 q7 q9 j5 q0 q3 q2 y0 y3 j6
         ·exact FQ.g16 _k8 6 m0 m1 w7 m2 m9 m8 w4 um uk q7 q4 q9 j5 q0 q3 j6
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     rcases h.neg hz with q3|⟨q3,q5⟩
     ·exact FQ.g16 _k8 7 m0 m1 m2 m9 m8 w4 w0 q1 q7 q9 j5 q0 j3 t0 ve q3
     ·exact FQ.g16 _k8 8 m0 m1 m2 m9 m8 w4 w0 kz q1 q7 q9 j5 q0 t0 ve q5
   ·exact FQ.g16 _k8 9 m0 m1 m5 m2 m9 w4 ut uv uk ez kz kwz q1 q7 q9 j5
   ·exact FQ.g16 _k8 10 m0 m1 m5 m2 m9 m8 w4 ut uv uk ez kz kwz q7 q4 q9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m1:=h.q.hL;have m2:=h.q.hi;have m4:=h.q.ha;have m5:=h.q.hX;have m8:=h.cz;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q1,q7⟩|⟨q1,q7⟩|⟨q1,q7,y4⟩|⟨q1,q7,y4⟩|⟨q1,q7⟩
  ·rcases hf with q4|q4
   ·rcases compatibleFar67x0 (costs53 mix hp) q1 (by decide) with ⟨q0,q8⟩|⟨q0,q8,j2⟩
    ·exact FQ.g18 _k12 1 m1 m5 w7 m2 w9 m9 m8 w4 w0 w3 ut av uk cm hg q7 q4 q8
    ·exact FQ.g17 _k10 24 m1 m5 w7 m2 w9 m9 x1 m8 w4 ut uv cm hg q7 q4 q0 j2
   ·rcases compatibleFar67x0 (costs53 mix hp) q1 (by decide) with ⟨q0,q8⟩|⟨q0,q8,j2⟩
    ·exact FQ.g18 _k12 2 m1 m5 w7 m2 w8 m9 x1 m8 w4 w0 un av cm hg q1 q7 q4 q8
    ·exact FQ.g18 _k12 3 m1 m5 w7 m2 w8 m9 x1 m8 w4 w0 un av cm hg q1 q7 q4 j2
  ·rcases hf with q4|q4
   ·rcases h.far1 hg more q1 with q0|q0
    ·obtain ⟨q3,q5,j7⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
     exact FQ.g17 _k10 25 m1 w7 m2 w9 m9 x1 m8 w4 ut uv cm hg q1 q7 q4 q0 j7
    ·rcases h.bucket hg with q3|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q3)
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g17 _k10 26 m1 m5 w7 m2 w9 m9 x1 m8 w4 ut uv q1 q7 q4 q0 q5 y0
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g17 _k10 27 m1 m5 w7 m2 w9 m9 x1 m8 w4 ut uv q1 q7 q4 q3 q5 y0
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g17 _k10 28 m1 m5 w7 m2 w9 m9 x1 m8 w4 ut uv q1 q7 q4 q3 q5 y0
   ·rcases h.far1 hg more q1 with q0|q0
    ·obtain ⟨q3,q5,j7⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
     exact FQ.g18 _k12 4 m1 w7 m2 w8 m4 m9 x1 m8 w4 w0 av cm hg q1 q7 q4 q0 j7
    ·rcases h.bucket hg with q3|⟨q3,q5⟩|⟨q3,q5⟩|⟨q3,q5⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q3)
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g18 _k12 5 m1 m5 w7 m2 w8 m4 m9 x1 m8 w4 w0 av q1 q7 q4 q0 q5 y0
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g18 _k12 6 m1 m5 w7 m2 w8 m4 m9 x1 m8 w4 w0 av q1 q7 q4 q3 q5 y0
     ·obtain ⟨q2,j0,y0⟩:=compatibleFar67x1 (costs53 mix hp) q1 (by decide)
      exact FQ.g18 _k12 7 m1 m5 w7 m2 w8 m4 m9 x1 m8 w4 w0 av q1 q7 q4 q3 q5 y0
  ·rcases id hp with q4|⟨q4,q9⟩|q4
   ·exact False.elim (FQ.f3 _k2 1 q1 q4)
   ·rcases compatibleFar67x2 (costs53 mix hp) q1 (by decide) with ⟨q0,q8,j2⟩|⟨q0,q8⟩
    ·rcases hf with q3|q3
     ·exact FQ.g17 _k10 29 m5 w7 m2 w9 m9 x1 m8 w4 ut uv cm hg q1 y4 q9 j2 q3
     ·rcases h.vCases with q2|⟨q2,j0,y0,y1,o4,y8⟩
      ·rcases h.bucket hg with q6|⟨q6,j8⟩|⟨q6,j8⟩|⟨q6,j8⟩
       ·rcases h.uCases with j4|⟨j4,y3,t2,t5,t6⟩
        ·rcases step53 k (128) with j6|j6
         ·exact FQ.g17 _k10 30 h.q.hc m5 w8 h.b0 x1 m8 w4 w0 ef her q1 y4 q9 j2 q6 j4 j6
         ·exact FQ.g17 _k10 31 h.q.hc m5 w7 m2 m9 m8 w4 w0 her q1 y4 q9 j2 q2 q6 j4 j6
        ·rcases splitGap53 h.q.hp (by decide) (128) with j6|j6
         ·exact False.elim (FQ.f5 _k4 0 w7 hg hw q3 t2 j6)
         ·exact FQ.g17 _k11 0 h.q.hc m5 w7 m2 m9 x1 m8 w4 um q1 y4 q9 j2 q2 q6 y3 j6
       ·exact FQ.g18 _k12 8 m5 w7 m2 w8 m4 m9 x1 m8 w4 ut av y4 q4 q9 j2 q3 q6 j8
       ·exact FQ.g18 _k12 9 m5 w7 m2 w8 m4 m9 x1 m8 w4 ut av y4 q4 q9 j2 q3 q6 j8
       ·exact FQ.g18 _k12 10 m5 w7 m2 w8 m4 m9 x1 m8 w4 ut av y4 q4 q9 j2 q3 q6 j8
      ·rcases step53 r (257) with q6|q6
       ·exact False.elim (FQ.f5 _k4 1 hg q4 q3 j0 y1 q6)
       ·rcases h.bucket hg with j4|⟨j4,y3⟩|⟨j4,y3⟩|⟨j4,y3⟩
        ·rcases splitGap53 h.q.hp (by decide) (128) with j6|j6
         ·exact False.elim (FQ.f2 _k1 1 w7 q6 j6)
         ·exact FQ.g17 _k11 1 h.q.hc m5 w7 m2 m9 x1 m8 w4 w0 q1 y4 q9 j2 q2 y8 j4 j6
        ·exact FQ.g18 _k12 11 m5 w7 m2 m9 x1 m8 w4 w0 y4 q4 q9 j2 q3 q2 j0 y8 j4 y3
        ·exact FQ.g18 _k12 12 m5 w7 m2 m9 x1 m8 w4 w0 y4 q4 q9 j2 q3 q2 j0 y8 j4 y3
        ·exact FQ.g18 _k12 13 m5 w7 m2 m9 x1 m8 w4 w0 y4 q4 q9 j2 q3 q2 j0 y8 j4 y3
    ·exact False.elim (FQ.f3 _k2 2 q4 q0)
   ·rcases compatibleFar67x2 (costs53 mix hp) q1 (by decide) with ⟨q0,q8,j2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 3 q4 q0)
    ·exact FQ.g18 _k12 14 m1 m5 w7 m2 w9 m9 m8 w3 ut uv av cm gr her hw y4 q4 q8
  ·obtain ⟨q4,q9⟩:=compatibleFar67x3 (costs53 mix hp) q1 (by decide)
   exact FQ.g18 _k12 15 m1 m5 w7 m2 w9 m9 m8 w3 ut uv av cm gr her hw q1 y4 q9
  ·obtain ⟨q4,q9⟩:=compatibleFar67x4 (costs53 mix hp) q1 (by decide)
   exact FQ.g18 _k12 16 m1 m5 w7 m2 w9 m9 m8 w3 ut uv av cm gr her hw q1 q7 q9
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m2:=h.q.hi;have m4:=h.q.ha;have m8:=h.cz;have m9:=h.bi;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with j1|j1
  ·specialize eqn2 j1
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn j1
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with q4|q4
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q5⟩:=eqn2
      exact FQ.g19 _k14 0 m0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av hg hk hL hX wax1 q4 q3 q5
     ·obtain ⟨q3,q5⟩:=eqn2
      exact FQ.g18 _k12 17 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk hL hX wax0 wax1 q0 q5
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0⟩:=eqn2
       exact FQ.g18 _k12 18 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk hL hX wax1 q4 q2 j0
      ·obtain ⟨q2,j0⟩:=eqn2
       exact FQ.g18 _k12 18 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk hL hX wax1 q4 q2 j0
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg q8 q2)
      ·obtain ⟨q2,j0⟩:=eqn2
       exact False.elim (FQ.f2 _k1 2 hg q8 q2)
   ·rcases nu2 with q4|q4
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q5,j7,o2⟩:=eqn2
      exact FQ.g19 _k14 1 m0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av hg hk wax1 wax2 wax3 q4 q3 o2
     ·obtain ⟨q3,q5,j7,o2⟩:=eqn2
      exact FQ.g18 _k12 19 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk wax0 wax1 wax2 wax3 q0 o2
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact FQ.g18 _k12 20 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk wax1 wax2 wax3 q4 q2 y1
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact FQ.g18 _k12 20 m0 w7 m9 x1 m8 w4 w0 ut uv hg ie hk wax1 wax2 wax3 q4 q2 y1
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact False.elim (FQ.f2 _k1 3 hg q8 q2)
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact False.elim (FQ.f2 _k1 3 hg q8 q2)
   ·rcases nu2 with q4|q4
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q5,j7,o2⟩:=eqn2
      exact FQ.g19 _k14 2 m0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av hg hk wax1 wax2 wax3 q4 q3 o2
     ·rcases nearDiv53 nuq2 with q3|⟨q3,q5⟩
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact FQ.g19 _k14 3 m0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av hk j1 wax1 wax2 wax3 q4 q3 y1
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact False.elim (FQ.f2 _k1 4 hg q5 q2)
    ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact FQ.g19 _k14 4 m0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av hg hk wax0 wax1 wax2 wax3 q3 y1
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact FQ.g18 _k12 21 m0 w7 m9 x1 m8 w4 w0 ut uv ie hk j1 wax1 wax2 wax3 q4 q0 y1
     ·rcases nu with q3|q3
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact False.elim (FQ.f2 _k1 4 hg q8 q2)
      ·obtain ⟨q2,j0,y0,y1⟩:=eqn2
       exact False.elim (FQ.f2 _k1 4 hg q8 q2)
   ·rcases nu2 with q4|q4
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q5,j7⟩:=eqn2
      exact FQ.g19 _k14 5 m0 w7 m2 m4 m9 x1 m8 w4 w0 un av ue hg hk lmu2 xmu2 wax2 q4 j7
     ·obtain ⟨q3,q5,j7⟩:=eqn2
      exact FQ.g19 _k14 5 m0 w7 m2 m4 m9 x1 m8 w4 w0 un av ue hg hk lmu2 xmu2 wax2 q4 j7
    ·rcases nu with q0|q0
     ·obtain ⟨q3,q5,j7⟩:=eqn2
      exact FQ.g19 _k14 5 m0 w7 m2 m4 m9 x1 m8 w4 w0 un av ue hg hk lmu xmu wax2 q0 j7
     ·obtain ⟨q3,q5,j7⟩:=eqn2
      rcases h.vCases with q2|⟨q2,j0,y0,y1,o4,y8⟩
      ·rcases nearDiv53 nuq2 with q6|⟨q6,j8⟩
       ·exact FQ.g18 _k12 22 m0 w7 w9 m9 x1 m8 w4 um ut hk j1 wax0 wax1 wax2 q4 j7 q2 q6
       ·rcases nearDiv53 nuq with j4|⟨j4,y3⟩
        ·exact FQ.g18 _k12 22 m0 w7 w9 m9 x1 m8 w4 um ut hk j1 wax0 wax1 wax2 q0 j7 q2 j4
        ·rcases step53 w (0) with j6|j6
         ·exact FQ.g17 _k11 2 m0 m2 m9 x1 m8 w4 w0 re ue hk j1 wax0 wax1 wax2 j7 q2 j6
         ·rcases h.uCases with o0|⟨o0,o5,o6,t3,t4⟩
          ·rcases step53 i (0) with y6|y6
           ·exact FQ.g17 _k11 3 m0 w7 w8 m9 x1 m8 w4 w0 hs j1 wax0 wax1 wax2 j7 j6 o0 y6
           ·exact FQ.g17 _k11 4 m0 w7 m9 x1 m8 w4 w0 re hk j1 wax0 wax1 wax2 j7 q2 o0 y6
          ·rcases h.cash67 with y6|⟨y6,o7⟩
           ·exact False.elim (FQ.f1 _k0 0 o5 y6)
           ·exact FQ.g18 _k12 23 m0 w7 w9 m9 m8 w4 uk ur hk j1 wax0 wax1 wax2 j7 q2 o0 o6 o7
      ·have vr:=hv q2
       rcases nearDiv53 nuq2 with q6|⟨q6,j8⟩
       ·exact FQ.g18 _k12 24 m0 w7 w9 m9 x1 m8 w4 w0 hk j1 wax0 wax1 wax2 q4 j7 q2 y8 q6
       ·rcases nearDiv53 nuq with j4|⟨j4,y3⟩
        ·exact FQ.g18 _k12 24 m0 w7 w9 m9 x1 m8 w4 w0 hk j1 wax0 wax1 wax2 q0 j7 q2 y8 j4
        ·rcases splitGap53 h.q.hp (by decide) (0) with j6|j6
         ·exact False.elim (FQ.f2 _k1 5 w7 vr j6)
         ·exact FQ.g17 _k11 5 m0 w7 m2 m9 x1 m8 w4 w0 hk j1 wax0 wax1 wax2 j7 q2 y8 j6
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k15 0 w7 m2 w8 m4 m9 x1 m8 w4 w0 av cm hs hX lmu2 xmu2 j1 y2 y q4 q0
    ·exact FQ.g20 _k15 1 w7 m2 w8 m4 m9 x1 m8 w4 w0 av cm hk lmu2 xmu2 lmu j1 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q3|q3
     ·exact FQ.g20 _k15 2 w7 m2 w8 m4 m9 x1 m8 w4 w0 av cm hs xmu2 lmu xmu j1 y2 y q4 q3
     ·exact FQ.g19 _k14 6 w7 w9 m9 x1 m8 w4 w0 ut uv cm hk lmu2 xmu2 j1 y2 y q4 q0 q3
    ·rcases nu with q3|q3
     ·exact FQ.g20 _k15 3 w7 m2 w8 m4 m9 x1 m8 w4 w0 av ue cm hk lmu xmu j1 y2 y q8 q3
     ·rcases h.bucket hg with q2|⟨q2,j0⟩|⟨q2,j0⟩|⟨q2,j0⟩
      ·exact False.elim (FQ.f1 _k0 2 j1 q2)
      ·exact FQ.g19 _k14 7 w7 m2 m9 x1 m8 w4 ut uv ue hk rv xmu2 j1 y2 y q0 q8 q3 j0
      ·rcases h.vCases with q6|⟨q6,j8,y5,y9,t7,t1⟩
       ·rcases nearDiv53 nuq with j4|⟨j4,y3⟩
        ·exact FQ.g19 _k14 8 w7 w9 m9 x1 m8 w4 um ut hk xmu2 y2 y q0 q8 q3 q2 j0 q6 j4
        ·rcases step53 w (0) with j6|j6
         ·exact FQ.g19 _k14 9 m2 m9 x1 m8 w4 w0 re ue hk xmu y2 y q8 q2 j0 q6 j4 y3 j6
         ·rcases h.uCases with o0|⟨o0,o5,o6,t3,t4⟩
          ·rcases step53 i (0) with y6|y6
           ·exact FQ.g19 _k14 10 w7 w8 m9 x1 m8 w4 w0 hs xmu y2 y q8 q2 j0 j4 y3 j6 o0 y6
           ·exact FQ.g19 _k14 11 w7 m9 x1 m8 w4 w0 re hk xmu y2 y q8 q2 j0 q6 j4 y3 o0 y6
          ·rcases h.cash67 with y6|⟨y6,o7⟩
           ·exact False.elim (FQ.f1 _k0 0 o5 y6)
           ·exact FQ.g20 _k15 4 w7 w9 m9 m8 w4 uk ur hk xmu y2 y q8 q2 j0 q6 j4 y3 o0 o6 o7
       ·have vr:=hv q6
        rcases nearDiv53 nuq with j4|⟨j4,y3⟩
        ·exact FQ.g19 _k14 12 w7 w9 m9 x1 m8 w4 w0 hk xmu2 y2 y q0 q8 q3 q2 j0 q6 t1 j4
        ·rcases splitGap53 h.q.hp (by decide) (0) with j6|j6
         ·exact False.elim (FQ.f2 _k1 5 w7 vr j6)
         ·exact FQ.g19 _k14 13 w7 m2 m9 x1 m8 w4 w0 hk xmu y2 y q8 q2 j0 q6 t1 j4 y3 j6
      ·exact FQ.g19 _k14 14 w7 m2 m9 x1 m8 w4 ut uv ue cm hk rv xmu2 y2 y q0 q8 q3 j0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have w0:=h.pay.pole.1;have w3:=h.pay.floor;have w4:=h.pay.pos;have w7:=h.q.he.2;have w8:=h.q.hv.1;have w9:=h.q.hv.2;have m0:=h.q.hc;have m1:=h.q.hL;have m2:=h.q.hi;have m4:=h.q.ha;have m5:=h.q.hX;have m8:=h.cz;have m9:=h.bi;have x0:=h.b0;have x1:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j1|⟨j1,o3⟩|⟨j1,o3⟩|⟨j1,o3⟩
  ·have extra:=mainY j1
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one j1
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 _k7 3 w8 w9 m4 x0 x1 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 4 w8 w9 m4 x0 x1 hg hw high.eq wax0)
   ·obtain ⟨q4,q9,j5⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.uCases with q0|⟨q0,q8,j2,j3,o9⟩
    ·rcases step53 r (255) with q3|q3
     ·exact False.elim (FQ.f8 _k7 5 w8 w9 m4 x0 x1 hg high.eq wax0 q3)
     ·rcases splitGap53 h.q.hp (by decide) (127) with q2|q2
      ·exact False.elim (FQ.f2 _k1 6 w7 q3 q2)
      ·exact False.elim (FQ.f7 _k6 0 w8 w9 x0 x1 ie hw wax0 q2)
    ·exact False.elim (FQ.f8 _k7 6 w8 w9 x0 x1 hg hw high.eq wax0 j2)
   ·obtain ⟨q4,q9⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact FQ.g18 _k12 25 m0 m1 m5 w7 m2 w8 x0 x1 m8 w4 ut av hg la high.eq wax0 wax1 q9
   ·obtain ⟨q4,q9,j5,j9⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact FQ.g18 _k12 26 m0 w7 m2 w8 x0 x1 m8 w4 ut av hg la high.eq wax0 wax1 wax2 wax3 j9
   ·obtain ⟨q4,q9,j5⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with q0|⟨q0,q8,j2,j3,o9⟩
    ·rcases step53 r (179) with q3|q3
     ·rcases step53 i (0) with q2|q2
      ·exact False.elim (FQ.f8 _k7 7 w8 m4 x0 x1 hg high.eq wax0 q3 q2)
      ·rcases step53 r (178) with q6|q6
       ·exact False.elim (FQ.f8 _k7 8 w8 w9 m4 x0 x1 hg high.eq wax0 q6)
       ·rcases step53 w (333) with j4|j4
        ·exact FQ.g17 _k11 6 m0 m1 w7 w9 m9 m8 w4 w0 j1 wax1 wax2 q4 j5 q0 q2 q6 j4
        ·exact False.elim (FQ.f6 _k5 1 w8 w9 x0 x1 wax0 q3 j4)
     ·rcases h.vCases with q2|⟨q2,j0,y0,y1,o4,y8⟩
      ·rcases h.highCash64 high with ⟨q6,j8⟩|q6|⟨q6,j8,y5,y9⟩|⟨q6,j8,y5,y9⟩
       ·exact FQ.g17 _k11 7 m0 m1 w7 m2 m9 x1 m8 w4 j1 wax0 wax1 wax2 j5 q0 q3 q2 q6
       ·exact FQ.g18 _k12 27 m0 m1 w7 m2 m9 m8 w4 w0 high.eq j1 wax0 wax1 wax2 j5 q0 q3 q2 q6
       ·exact FQ.g18 _k12 28 m0 m1 w7 m2 m9 x1 m8 w4 w0 hg high.eq wax0 wax1 wax2 j5 q0 q2 j8
       ·exact FQ.g18 _k12 29 m0 m1 w7 w8 w9 x0 x1 m8 w0 w3 hg high.eq wax0 wax1 wax2 j5 q0 y5
      ·rcases step53 r (180) with q6|q6
       ·exact False.elim (FQ.f5 _k4 2 hg high.eq wax0 j0 y1 q6)
       ·exact FQ.g18 _k12 30 m0 m1 w7 m2 m9 m8 w4 w0 high.eq j1 wax0 wax1 wax2 j5 q0 q2 j0 q6
    ·exact FQ.g18 _k12 31 m0 m1 w7 m2 m9 x1 m8 w4 um uv hg high.eq wax0 wax1 wax2 j5 q8 j2
   ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9,o1⟩|⟨q4,q9,j5,j9,o1⟩
    ·rcases h.cash67 with q0|⟨q0,q8⟩
     ·exact False.elim (FQ.f1 _k0 0 q4 q0)
     ·obtain ⟨q3,q5,j7,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      exact FQ.g18 _k13 0 m0 m5 w7 w9 m9 m8 w3 uv av lm high.eq high.w2 j1 wax0 wax1 wax2 q8 j7
    ·obtain ⟨q0,q8,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (84) with q3|q3
     ·exact False.elim (FQ.f6 _k5 2 w7 w8 w9 m4 hg lm q3)
     ·rcases h.vCases with q2|⟨q2,j0,y0,y1,o4,y8⟩
      ·exact FQ.g18 _k13 1 m0 m5 m9 m8 ut lm high.eq j1 wax0 wax1 wax2 q4 q9 j5 j9 j2 q3 q2
      ·exact FQ.g18 _k13 2 m0 m5 w7 w9 m9 m8 w0 high.eq high.w2 j1 wax0 wax1 wax2 j9 j2 q2 j0 y8
    ·obtain ⟨q0,q8,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with q3|⟨q3,q5,j7,o2,t8,t9⟩
     ·rcases step53 b (0) with q2|q2
      ·rcases step53 i (0) with q6|q6
       ·rcases step53 k (213) with j4|j4
        ·exact False.elim (FQ.f8 _k7 9 lm high.eq j1 wax0 q9 q3 q6 j4)
        ·exact FQ.g18 _k13 3 m0 m5 w7 m2 m4 m8 ut high.eq j1 wax0 wax1 wax2 q4 j9 j2 q3 q2 j4
       ·exact False.elim (FQ.f3 _k2 4 w7 q9 q3 q6)
      ·exact False.elim (FQ.f4 _k3 0 w7 m9 q9 q3 q2)
     ·exact False.elim (FQ.f6 _k5 3 w7 m2 high.w2 j5 q3 q5)
    ·obtain ⟨q0,q8,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k13 4 m0 m5 w7 w8 m9 m8 ut ie lm high.eq j1 wax0 wax1 wax2 q4 q9 j9 j2
    ·obtain ⟨q0,q8,j2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact FQ.g18 _k13 4 m0 m5 w7 w8 m9 m8 ut ie lm high.eq j1 wax0 wax1 wax2 q4 q9 j9 j2
   ·rcases se j1 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9,o1⟩|⟨q4,q9,j5,j9,o1⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·obtain ⟨q3,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k13 5 m0 m1 m5 w7 w9 m9 m8 w3 uv av lm high.eq high.w2 j1 wax0 y7 q8 q5
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 6 m0 m1 m5 w7 w8 w9 m9 m8 ut high.eq high.w2 j1 wax0 y7 q4 j5 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 7 m0 m1 m5 w7 m9 m8 ut ie lm high.eq high.w2 high.w5 j1 wax0 y7 q4 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 8 m0 m1 m5 w7 w8 m9 m8 ut ie lm high.eq j1 wax0 y7 q4 q9 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 9 m0 m1 m5 w8 w9 m9 m8 ut ie lm high.eq j1 wax0 y7 q4 q9 j9 q8
    ·rcases h.mains60 high with ⟨q4,q9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9⟩|⟨q4,q9,j5,j9,o1⟩|⟨q4,q9,j5,j9,o1⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·obtain ⟨q3,q5⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact FQ.g18 _k13 10 m0 m1 m5 w7 w9 m9 m8 w3 uv av lm high.eq high.w2 j1 wax1 ge8 q8 q5
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 11 m0 m1 m5 w7 w8 w9 m9 m8 ut high.eq high.w2 j1 wax1 ge8 q4 j5 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 12 m0 m1 m5 w7 m9 m8 ut ie lm high.eq high.w2 high.w5 j1 wax1 ge8 q4 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 13 m0 m1 m5 w7 w8 m9 m8 ut ie lm high.eq j1 wax1 ge8 q4 q9 j9 q8
     ·obtain ⟨q0,q8⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact FQ.g18 _k13 13 m0 m1 m5 w7 w8 m9 m8 ut ie lm high.eq j1 wax1 ge8 q4 q9 j9 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k13 14 m1 m5 w7 m2 x0 x1 m8 w4 ut av lm la high.eq high.w2 j1 o3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k13 15 m1 m5 w7 m2 x0 x1 m8 w4 ut av lm la high.eq high.w2 j1 o3 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k13 16 m1 m5 w7 m2 x0 x1 m8 w4 ut av lm la high.eq high.w2 j1 o3 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

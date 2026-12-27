import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
noncomputable section
namespace _FC_StationaryG64Bound64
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
def hx:=s v3 v4
def wV:=a hx v7
def B:=m 4 wV
def bi:=s v0 v1
def bj:=s v4 v5
def g1:=s v7 v5
def wW:=a (a (a (a (a (a (a (m 1003615034 bi) (m 401807687 v1)) (m (-564456898) v2)) (m 206027533 v3)) (m 260852255 bj)) (m (-466879188) v6)) (m (-124362507) g1)) (m 7269733 v8)
def wX:=a (a (a (a (a (a (m 32402856 bi) (m 16200099 v1)) (m (-25212982) v2)) (m 7176745 v3)) (m 5430346 bj)) (m (-1874773) v6)) (m (-7284340) g1)
def aq:=s v4 v6
def df:=m 5000000000 v9
def Av:=a (a (a (a (a (a (a (m 313513874 bi) (m 156757107 v1)) (m (-245700146) v2)) (m 61425261 v3)) (m 61425411 bj)) (m (-48528507) v6)) (m (-11275821) g1)) (m 35991297 v8)
def Aw:=a (a (a (a (a (a (a (m 194682818 bi) (m 92332689 v1)) (m (-100466933) v2)) (m 50738830 v3)) (m 30443528 bj)) (m (-48709034) v6)) (m (-46679539) g1)) (m 12177321 v8)
def Ax:=a (a (m 31351801 bi) (m 15676026 v1)) (m (-24569925) v2)
def Ay:=a (a (m 32703153 bi) (m 1351701 v1)) (m (-29139949) v2)
def Az:=a (a (a (a (a (a (a (m 100000360 bi) (m 350 v1)) (m (-93793538) v2)) (m 42022439 v3)) (m 35557630 bj)) (m (-77579469) v6)) (m (-9697440) g1)) (m 20177992 v8)
def d3:=m 2 v4
def oa:=a (a (s d3 v7) z1) v6
def AA:=a (a (a (a (a (a (a (m 35266273 bi) (m 2633261 v1)) (m (-30632811) v2)) (m 6883357 v3)) (m 8433648 bj)) (m (-5457365) v6)) (m (-4396366) g1)) (m 270375 v8)
def gO:=m 2 v0
def rc:=m 3 v6
def iG:=s (a rc v2) gO
def fo:=m 2 wV
def dA:=s v2 v3
def fp:=a z0 z1
def dR:=m 2 (k 64)
def AB:=a (a (a (a (a Ay (m 7402007 v3)) (m 7168567 bj)) (m (-5893670) v6)) (m (-1424432) g1)) (m 4457824 v8)
def AC:=a (a (a (a (a Ay (m 6547841 v3)) (m 8022734 bj)) (m (-5139069) v6)) (m (-3999576) g1)) (m 225362 v8)
def AD:=a (a (a (a (a Ax (m 5369850 v3)) (m 6915713 bj)) (m (-4480624) v6)) (m (-3340829) g1)) (m 188332 v8)
def AE:=a (a (a (a (a Ax (m 5207325 v3)) (m 7078238 bj)) (m (-4487915) v6)) (m (-3465380) g1)) (m 266636 v8)
def iH:=m 4 v2
def gP:=m 2 v3
def rd:=s gP v7
def wY:=s (s (a rd (m 3 v0)) iH) v1
def fq:=m 2 v10
def jO:=m 16 (a (k 8) z1)
def wZ:=a v3 v7
def iI:=s wZ v6
def hy:=m 2 v2
def re:=a (a (s hy v4) z1) v3
def gQ:=m 3 (k 64)
def x0:=a hx v5
def iJ:=m 4 x0
def AF:=m 5 (a (a (s (m 8 v2) (m 4 v5)) v8) v4)
def dS:=m 2 v15
def hz:=m 2 (k 32)
def g2:=m 2 v7
def g3:=m 50 v6
def g4:=m 2 v14
def gR:=m 2 v6
def rf:=s (a (m 3 v4) v1) gO
def iK:=m 4 v10
def x1:=a (s (s v7 d3) v15) rc
def iL:=s v11 v12
def g5:=m 3 B
def x2:=a (s iH (m 3 v0)) v1
def rg:=m 16 (a (k 9) z1)
def jP:=a (k 2) z1
def jQ:=m 3 (k 32)
def jR:=m 4 (k 64)
def hA:=m 2 v16
def gS:=m 2 v5
def ob:=a (k 10) z1
def oc:=a (k 11) z1
def od:=a v4 v0
def iM:=m 3 v15
def x3:=n (k 46)
def x4:=m 2 (a x3 z1)
def rh:=m 150000500 v9
def jS:=n (k 32)
def ri:=m 3 v3
def x5:=s (a ri v1) gO
def x6:=a hx v6
def rj:=m 4 x6
def rk:=m 4 (a bi v3)
def x7:=a bi v2
def rl:=m 4 x7
def x8:=a dA v5
def rm:=m 4 x8
def rn:=m (-6) (k 32)
def ro:=m (-4) (k 32)
def x9:=m 2 (s (m 3 v4) fq)
def iN:=m 2 z0
def iO:=m 2 fp
def jT:=m 3 v14
def jU:=a z1 z1
def xa:=m 2 (a (k 21) z1)
def rp:=m (-12) v15
def rq:=m (-4) v15
def rr:=a (k 3) z1
def rs:=m 4 (k 32)
def rt:=m 64 (k 2)
def ru:=m 16 (k 8)
def rv:=m 16 (k 9)
def AG:=m 4 (s (s (a v14 fq) v7) v4)
def xb:=a (s d3 v7) v6
def AH:=s (a AF (m 15 v4)) (m 42 v0)
def xc:=s (a v3 v6) v5
def oe:=m 3 v16
def AI:=a (s (s v7 d3) v14) rc
def xd:=m (-12) (k 64)
def rw:=s v13 v14
def xe:=a v2 (m 3 v5)
def xf:=s iK (m 2 od)
def xg:=m (-3) (k 64)
def og:=m 0 B
def oh:=m 5 v0
def xh:=m 1961709 v8
def xi:=a (k 12) z1
def xj:=a (k 52) z1
def xk:=a (k 85) z1
def xl:=a (k 44) z1
def xm:=a (k 86) z1
def rx:=a v3 v0
def ry:=m 4 v15
def AJ:=a (m 3 (s v15 v0)) v6
def jV:=n z1
def xn:=m (-6) v14
def xo:=m (-4) v14
def xp:=m (-2) v15
def xq:=m 32 (k 2)
def xr:=m 2 (k 11)
def xs:=a (k 4) z1
def xt:=m 2 (k 22)
def xu:=m (-3) v15
def xv:=m 5 (k 32)
def xw:=m 7 (k 64)
def AK:=s (m 8 v3) (m 4 v7)
def xx:=s v14 v15
def rz:=m 3 v2
def rA:=m 2 z1
def AL:=m 2 (a (k 25) z1)
def AM:=m 2 (a (k 96) z1)
def xy:=s oa v11
def xz:=m 15 v15
def xA:=m 20 v10
def xB:=m 20 v11
def AN:=m 20000000500 v9
def xC:=n (k 64)
def rB:=n v13
def rC:=n v14
def AO:=s (s v4 v10) v6
def xD:=a v0 v2
def xE:=m 2 v13
def xF:=m 4 v14
def xG:=a gR v7
def xH:=a v6 v1
def xI:=m 4 v16
def xJ:=a g2 v8
def xK:=a v0 v1
def xL:=s v6 v7
def xM:=s v1 v2
def xN:=m 2 v11
def xO:=s gO v2
def xP:=m 9 v15
def b:=L v1 v0
def d:=L gS v9
def f:=L z0 v5
def g:=L z0 v8
def h:=L z0 v11
def i:=L v6 z1
def j:=L x2 rd
def l:=L z0 v0
def o:=L xD z1
def q:=L z0 v9
def r:=L z0 v2
def t:=L (a v2 v5) z1
def w:=E v7 (s (a fq v14) v4)
def x:=L v2 z0
def y:=L z0 v12
def C:=L (k 128) v15
def D:=E v3 (s v4 v7)
def F:=T (a (a (a (a (a (a wW g3) rh) (m (-139195225) v10)) (m 13512666 v11)) (m 228177 v12)) (m 9384453 v13)) z0
def K:=L z0 v10
def M:=L xD v6
def O:=L xe v14
def S:=L z0 v14
def U:=L z0 v1
def V:=L v7 (s (a d3 v0) iH)
def a0:=L z0 v6
def a1:=L (k 32) v10
def a2:=T (a (a (a (a (a (a (a AC g3) df) (m (-4204193) v10)) (m 21 v11)) (m 392457 v12)) (m 2639 v13)) (m 291833 v14)) z0
def a3:=E v2 z1
def a4:=L (k 128) v14
def a5:=L (k 64) v10
def a6:=L v5 z0
def a7:=L xH (a (a wY v14) v0)
def a8:=E v7 (s (a fq v11) v4)
def a9:=T (a (a (a (a (a (a AD g3) df) (m (-3594473) v10)) xB) (m 328055 v12)) (m 253589 v13)) z0
def aa:=T (a (a (a (a (a (a AA g3) df) (m (-4176762) v10)) xB) (m 348011 v12)) (m 309419 v13)) z0
def ab:=E v8 v10
def ac:=G x9 (a (m 3 (s v14 v0)) v6)
def ad:=L xC v12
def ae:=T (a (a (a (a (a (a AE g3) df) (m (-3502015) v10)) xB) (m 327461 v12)) (m 243580 v13)) z0
def af:=L v15 v10
def ag:=T (a (a (a (a (a wX (m 1178919 (s (a iL (m 2 v9)) gS))) xh) g3) df) (m 370 v10)) z0
def aj:=E v10 (k 64)
def al:=L (a v6 hy) (a (s v4 v7) v0)
def am:=L (n v15) v12
def an:=L (n v15) v11
def ao:=L z0 v4
def ap:=T (a (a (a Aw (m 37558602 v6)) df) (m 50 v10)) z0
def ar:=L (a (a v6 hy) gS) v4
def au:=E wV z0
def av:=L (a fq v14) (a v7 v4)
def aw:=E v10 (k 32)
def ax:=T (a (a (a (a (a (a Az (m 50917874 v6)) rh) (m (-33915932) v10)) (m 9697440 v11)) (m 2424360 v12)) (m 1616240 v13)) z0
def az:=T (a (a (a (a (a (a AB g3) df) (m (-6811545) v10)) (m 2139752 v11)) (m 365567 v12)) (m 356622 v13)) z0
def aB:=L z0 iL
def aC:=T (a (a (a (a (a (a Av g3) AN) (m (-58545712) v10)) (m 17275831 v11)) (m 3839066 v12)) (m 2879300 v13)) z0
def aF:=L (a (a v6 v0) v2) z1
def aG:=L (n v16) v12
def aH:=L xp v12
def aI:=L v6 v4
def aJ:=L (k 128) v16
def aK:=E v10 v15
def aL:=T (a (a (a (a Az rh) (m 9697440 v10)) (m 2424360 v11)) (m 1616240 v12)) z0
def aM:=L jS v12
def aN:=L v10 v4
def aO:=L (s v10 (k 64)) v8
def aP:=L xu v13
def aR:=L (m 5 v7) (a (a (s (a iK (m 4 v4)) gR) oh) (k 2))
def aS:=L (m (-2) v16) v13
def aT:=E v7 (s (a fq v15) v4)
def aW:=L (s v10 v15) v8
def aX:=L fq (m 3 v8)
def aY:=E B v15
def aZ:=L xg v13
def b2:=L (m 3 v7) (s (a d3 (m 3 v0)) iH)
def b3:=L jS v11
def b8:=L (k 2) v9
def b9:=L v3 z1
def ba:=L rp v13
def bb:=T (a (a (a (a AB df) (m 2139752 v10)) (m 365567 v11)) (m 356622 v12)) z0
def bc:=L v1 z0
def bd:=E v14 z1
def bf:=L (k 128) v13
def bk:=E v10 v14
def bl:=E v10 dS
def bm:=L xf v14
def bo:=L (s v10 v14) v8
def bp:=L z0 v13
def bq:=L v7 od
def br:=L v7 v4
def bs:=L (s v10 (k 32)) v8
def bw:=L v14 v10
def bx:=L hy rx
def bz:=L rn v13
def bP:=L (a jV z1) v3
def bQ:=L (s fq v0) v4
def bR:=L x2 (s gP v6)
def bS:=L xK z1
def bT:=L ro v12
def bU:=L AG v15
def d4:=L rB v11
def d5:=L rC v11
def d6:=L (m 32 jP) fo
def d7:=L z0 v15
def d8:=L (m (-3) v16) v14
def dg:=L v16 v10
def dh:=L iG (s oa v14)
def di:=L rn v12
def dj:=E B jS
def dk:=L (m (-4) (k 64)) v13
def dB:=L (m (-6) v15) v13
def dC:=L xf v15
def dD:=L v5 z1
def dE:=E v10 dR
def dF:=E v10 gQ
def dG:=L xe v15
def dT:=L z0 v7
def dU:=L z0 (a wZ v0)
def dV:=L AG v16
def dW:=L x2 (s gP v5)
def dX:=L xH (a (a wY v11) v0)
def dY:=E v4 (s (a gS v6) v2)
def dZ:=E v1 z1
def f0:=L (m (-2) v14) v12
def f1:=L (a fq v15) (a v7 v4)
def f2:=L (m (-12) v16) v14
def f3:=L (m 11 v15) B
def f4:=E B (m 6 (k 64))
def fr:=L (n v0) v3
def fs:=L rC v12
def ft:=L iK v12
def fu:=L (a v4 z1) v7
def fv:=L (k 2) iG
def fw:=L v11 (a z1 iL)
def fx:=L (a (k 53) z1) v3
def fy:=E B v16
def fz:=G x9 AJ
def fA:=L (m (-2) (k 32)) v13
def fB:=L (a ro g4) v13
def fC:=T (a (a (a (a Av AN) (m 17275831 v10)) (m 3839066 v11)) (m 2879300 v12)) z0
def fD:=L xd v13
def g6:=L (a v14 v6) v4
def g7:=L fp v6
def g8:=L iO aq
def g9:=L hy v4
def ga:=L (m 7 v15) B
def gb:=L rq v13
def gc:=G x9 (a (m 3 (s v11 v0)) v6)
def gd:=G (m 2 (s rz d3)) (a (m 3 (s v5 v0)) v3)
def gf:=L iG z1
def gg:=E v10 jQ
def gh:=E v10 hA
def gi:=L (s v10 v16) v8
def gj:=L xH (a (a wY v15) v0)
def gk:=L (m 9 v14) v13
def gl:=L (s oa v14) z0
def gm:=L xw B
def gn:=L (m 9 (k 64)) v13
def go:=L (m (-8) (k 64)) v13
def gT:=E v5 (s xG v4)
def gU:=E B iM
def gV:=E B (m 6 v15)
def gW:=E v6 (s xJ v4)
def gX:=L fo xq
def gY:=L xK v4
def gZ:=E v5 (s xG v3)
def h0:=L (k 2) x5
def h1:=L v4 (s (a hy v0) (m 4 v1))
def h2:=T (a (a (a (a (a AC df) (m 21 v10)) (m 392457 v11)) (m 2639 v12)) (m 291833 v13)) z0
def h3:=E B (k 64)
def h4:=T (a (a (a (a AA df) xA) (m 348011 v11)) (m 309419 v12)) z0
def hB:=L v3 jV
def hC:=L (m (-4) v13) v12
def hD:=L (s v16 v15) v12
def hE:=L xp v13
def hF:=L v7 z1
def hG:=L (a v4 z1) v5
def hH:=L (a v6 v5) od
def hI:=L iG xy
def hJ:=L xa aq
def hK:=E v10 v16
def hL:=L jO v15
def hM:=L (m (-8) v15) v13
def hN:=L hz v12
def hO:=L xC v11
def hP:=L (a (k 64) v6) v4
def hQ:=L dR v12
def iP:=E v6 z0
def iQ:=L (a (s v13 g2) z1) v3
def iR:=L (a v4 g2) xE
def iS:=E B rB
def iT:=L jU v7
def iU:=L (a xo dS) v13
def iV:=E v10 iM
def iW:=L v11 z1
def iX:=L (m 64 jP) fo
def iY:=E v5 z1
def iZ:=L (m (-12) v14) v13
def j0:=L v9 v7
def j1:=L xJ (a v6 v4)
def j2:=L v15 ru
def j3:=L (m 11 v16) B
def j4:=L fp v4
def j5:=E B xv
def jW:=L v3 (s v13 g2)
def jX:=L (k 2) v4
def jY:=L (m (-6) v13) v12
def jZ:=L (k 4) rd
def l0:=L B z0
def l1:=L (m 0 v15) v13
def l2:=L xF v12
def l3:=L v6 z0
def l4:=L dS v10
def l5:=L iM v13
def l6:=L (m 2 ob) aq
def l7:=L fo rt
def l8:=L v4 z1
def l9:=G (m 2 (s ri gR)) (a (m 3 (s v7 v0)) v4)
def la:=L (k 2) rf
def lb:=E rj v9
def lc:=L (k 128) v6
def ld:=L xP v14
def lf:=L (s (s g2 v4) (m 6 v0)) (m 4 v3)
def lg:=L (m 2 rr) aq
def lh:=L (m 0 (k 32)) v13
def li:=L (s v14 (k 32)) v12
def lj:=L ro v13
def lk:=L xF v11
def ll:=L jT v12
def lm:=L dR v10
def ln:=L jR v12
def lo:=E B (m 16 (k 64))
def oi:=L v13 v10
def oj:=L v5 rx
def ok:=L v7 jV
def ol:=E v0 z1
def om:=L xn v13
def on:=L iK v15
def oo:=E v10 jT
def op:=E B (m 5 v15)
def oq:=L xx v14
def os:=L (k 32) v7
def ot:=L iL v11
def ou:=L iO iL
def ov:=L rs v8
def ow:=L fo (m 64 z0)
def ox:=L (a (k 42) z1) v4
def oy:=E v6 (k 64)
def oz:=L (m 2 (a (k 22) z1)) aq
def oA:=E v2 (s (a gP v4) v1)
def oB:=E v4 z1
def oC:=L (k 4) xO
def oD:=E v11 z1
def oE:=L v16 ru
def oF:=L ry v12
def oG:=E v4 gR
def oH:=T (a (a (a (a AD df) xA) (m 328055 v11)) (m 253589 v12)) z0
def oI:=L rg v15
def oJ:=L rs v12
def oK:=L (m 15 (k 32)) v13
def oL:=L iK v14
def oM:=T (a (a (a (a wW rh) (m 13512666 v10)) (m 228177 v11)) (m 9384453 v12)) z0
def oN:=T (a (a (a (a AE df) xA) (m 327461 v11)) (m 243580 v12)) z0
def oO:=E B (m 5 (k 64))
def oP:=L (m 0 (k 64)) v13
def oQ:=L z0 (s xb v14)
def rD:=L (m 2 (a jV z1)) iI
def rE:=L jT B
def rF:=L v16 v15
def rG:=L v16 dS
def rH:=L v16 iM
def rI:=L (s v15 v14) v12
def rJ:=L (m 15 v14) v13
def rK:=L v1 z1
def rL:=L (k 2) v0
def rM:=L g4 v10
def rN:=L (k 128) v8
def rO:=L v8 v6
def rP:=L v3 z0
def rQ:=L fp v3
def rR:=L jP v3
def rS:=L (m 2 xi) aq
def rT:=L xD v5
def rU:=L xK v3
def rV:=L v2 z1
def rW:=L (k 4) (s gO v3)
def rX:=G (m 2 (s rz gS)) (a (m 3 (s v6 v0)) v3)
def rY:=E v5 (s xJ v3)
def rZ:=E v7 (k 64)
def s0:=L (a (k 53) z1) v2
def s1:=L dA (m 2 (k 21))
def s2:=L jR v8
def s3:=L (a v1 z1) v2
def s4:=L (m 2 x7) rt
def s5:=E v6 z1
def s6:=E B v14
def s7:=L xo v13
def s8:=E v10 oe
def s9:=L jO v9
def sa:=L (a v15 v6) v4
def sb:=L (n v16) v13
def sc:=L (m 4 (s (s (a v15 fq) v7) v4)) v17
def sd:=L xf v16
def se:=L fp v1
def sf:=E B oe
def sg:=L (m (-6) v16) v14
def sh:=E B (m 6 v16)
def si:=L (m (-4) v16) v14
def sj:=L z0 (s xb v15)
def sk:=L g5 v12
def sl:=L v15 rv
def sm:=L v15 (m 16 (k 10))
def sn:=L (m 16 ob) v15
def so:=L (s g5 (m 15 v14)) v13
def sp:=E B (k 32)
def sq:=L (a rn og) v13
def sr:=L (a (k 32) v6) v4
def ss:=E B hz
def st:=L (m 7 (k 32)) v13
def su:=L hz v10
def sv:=E B dR
def sw:=L gQ B
def sx:=L (a xd g5) v13
def sy:=L (s g5 (m 15 (k 64))) v13
def sz:=L (m (-5) (k 64)) v13
def sA:=L dR v13
def sB:=L (m 11 (k 64)) B
def xQ:=E v13 z1
def xR:=E B v13
def xS:=L z0 B
def xT:=L v15 v14
def xU:=L dS v12
def xV:=L v15 g4
def xW:=L (m 0 v14) v13
def xX:=L v15 jT
def xY:=L bi iN
def xZ:=E B dS
def y0:=E B ry
def y1:=L z0 xx
def y2:=L xI v10
def y3:=L xI v8
def y4:=T (a Aw df) z0
def y5:=L z1 v4
def y6:=L (m 2 x6) xq
def y7:=L xe v11
def y8:=E v6 (k 32)
def y9:=L (m 32 jP) (m 2 x8)
def ya:=L (a (k 21) z1) v3
def yb:=L v0 (a z1 bi)
def yc:=L (k 32) v6
def yd:=L z0 (s xb v11)
def ye:=L (s (a (a (s d3 v6) z1) v5) v8) (s (a (m 3 v5) v2) gO)
def yf:=L xy iG
def yg:=L (m 2 oc) aq
def yh:=L (s re v6) x5
def yi:=E v10 hz
def yj:=L v4 rx
def yk:=L (m 64 fp) (m 2 (a dA v4))
def yl:=L (m 64 fp) fo
def ym:=L rr v3
def yn:=L AL aq
def yo:=L (k 64) v5
def yp:=L v2 (k 53)
def yq:=L (k 64) v4
def yr:=E v5 (k 64)
def ys:=L v4 z0
def yt:=L (k 64) v3
def yu:=L aq xt
def yv:=L (m 2 (a (k 64) z1)) aq
def yw:=L rp v14
def yx:=E v15 z1
def yy:=L jO v16
def yz:=L (s v17 v16) v12
def yA:=L (s v16 dS) v13
def yB:=E v3 (s (a d3 v5) v1)
def yC:=L iG (s oa v15)
def yD:=L (m 7 v14) B
def yE:=E v5 g2
def yF:=L ry v10
def yG:=L ry v8
def yH:=L (a (k 8) z1) v4
def yI:=L fp v7
def yJ:=E B (m 6 (k 32))
def yK:=L rB v10
def yL:=L (m (-2) v13) v11
def yM:=L v14 rv
def yN:=L (s v16 v15) v11
def yO:=L (s v15 v14) v11
def yP:=L (s v15 g4) v12
def yQ:=L B (m 9 (k 64))
def yR:=E B (m 10 (k 64))
def AP:=L xn v12
def AQ:=E B g4
def AR:=L g4 v12
def AS:=L (m 8 v15) B
def AT:=L v3 (k 2)
def AU:=L bj (m 2 (k 10))
def AV:=L aq (m 2 (k 12))
def AW:=L v11 z0
def AX:=E v7 (k 32)
def AY:=L v3 (k 19)
def AZ:=L (a (k 19) z1) v3
def B0:=L (m 5 v5) (a (a (s (a (m 4 v6) (m 4 v3)) d3) oh) (k 2))
def B1:=L (k 2) v7
def B2:=L v2 (k 26)
def B3:=L xy z0
def B4:=L (a (k 26) z1) v3
def B5:=L (m 2 ob) bj
def B6:=L v6 (k 43)
def B7:=L (k 2) v11
def B8:=L (k 2) (s (a rz v1) gO)
def B9:=L (k 32) v4
def Ba:=L aq xr
def Bb:=L v6 (a z1 xL)
def Bc:=L (m 2 jU) iL
def Bd:=L aq iN
def Be:=L aq rA
def Bf:=L aq (m 2 (k 2))
def Bg:=L (k 64) v7
def Bh:=L (m 2 x0) rt
def Bi:=L aq (m 2 (k 21))
def Bj:=L v3 (k 53)
def Bk:=L (m 64 jP) (m 2 x8)
def Bl:=G (m 2 (s ri g2)) (a (m 3 (s v8 v0)) v4)
def Bm:=L fp v5
def Bn:=L (m 5 v4) (a (a (s (a (m 4 v5) iH) gP) oh) (k 2))
def Bo:=L dA xt
def Bp:=L gS v10
def Bq:=L (s (s (a AF (m 35 v4)) (k 25)) (m 21 v0)) v6
def Br:=L v6 (k 413)
def Bs:=E v2 (s (a gP v4) v0)
def Bt:=L (s re v5) x5
def Bu:=L (s re v5) z0
def Bv:=E v5 gQ
def Bw:=L dA dR
def Bx:=L (m (-8) v14) v13
def By:=L (m 2 xm) iI
def Bz:=L rg v9
def BA:=L hA v10
def BB:=L (s g5 xz) v14
def BC:=L (s oa v15) z0
def BD:=E B xE
def BE:=L (m (-8) v13) v12
def BF:=L (m 3 v13) B
def BG:=L (m (-12) v13) v12
def BH:=L B rB
def BI:=L (a (m (-12) v14) g5) v13
def BJ:=L (a rp g5) v13
def BK:=L g4 B
def BL:=L (m 5 v14) B
def BM:=L (m (-5) v15) v13
def BN:=L (m (-5) v14) v13
def BO:=L dS v13
def BP:=L g4 v13
def BQ:=L xP v13
def BR:=L (a xu oe) v13
def BS:=L (a (m (-3) v14) iM) v13
def BT:=L (m (-9) v15) v13
def BU:=L B xP
def BV:=E B (m 10 v15)
def BW:=E v6 (m 2 v8)
def BX:=L (m 11 v8) rm
def BY:=L jO v8
def BZ:=L B xz
def D0:=E B (m 16 v15)
def D1:=L v13 (a z1 rw)
def D2:=L rw iN
def D3:=L hz B
def D4:=L v4 (k 8)
def D5:=L jU v0
def D6:=L v7 z0
def D7:=L B (m (-2) (k 32))
def D8:=L (a rn og) v12
def D9:=L B (k 32)
def Da:=L jQ B
def Db:=L v15 (k 32)
def Dc:=L v14 (k 32)
def Dd:=L v15 hz
def De:=L v14 hz
def Df:=L v15 jQ
def Dg:=L v14 jQ
def Dh:=L (s v15 (k 32)) v12
def Di:=L (a ro dS) v13
def Dj:=L v14 (s iK (k 32))
def Dk:=E B jQ
def Dl:=E B rs
def Dm:=L jQ v13
def Dn:=E rj xv
def Do:=L v3 (k 20)
def Dp:=L (a (k 20) z1) v3
def Dq:=L iO xx
def Dr:=L (m 7 (k 32)) B
def Ds:=L (m 8 (k 32)) B
def Dt:=L rs v10
def Du:=E iJ v8
def Dv:=L xG (a v5 v4)
def Dw:=L v3 (k 57)
def Dx:=E B jT
def Dy:=L v14 ru
def Dz:=E B (m 5 v14)
def DA:=L dA (m 2 (k 95))
def DB:=L (m 2 (a (k 95) z1)) aq
def DC:=L (a (k 181) z1) v3
def DD:=L (m (-4) (k 64)) v12
def DE:=L (m (-8) (k 64)) v12
def DF:=L xd v12
def DG:=L B xC
def DH:=L dR B
def DI:=L (m 5 (k 64)) B
def DJ:=L v15 (k 64)
def DK:=L v14 (k 64)
def DL:=L v15 dR
def DM:=L v14 dR
def DN:=L v15 gQ
def DO:=L v14 gQ
def DP:=L (s v15 (k 64)) v12
def DQ:=L (a xg iM) v13
def DR:=L (s v14 (k 64)) v12
def DS:=L (a xg jT) v13
def DT:=L (k 64) v6
def DU:=L (m (-9) (k 64)) v13
def DV:=E B gQ
def DW:=L (m (-6) (k 64)) v13
def DX:=E B jR
def DY:=E rm (m 6 (k 64))
def DZ:=E B xw
def F0:=L (a (k 69) z1) v3
def F1:=L (m 8 (k 64)) B
def F2:=L B (m 15 (k 64))
def F3:=L (m 2 (a (k 63) z1)) aq
def F4:=L (m 17 (k 64)) B
def F5:=L jR v10
def Fq:=L xE B
def Fr:=L (a rx v1) z1
def Fs:=L z0 (a (a v2 v4) v0)
def Ft:=L (s (a v2 v4) v3) (m 2 jV)
def Fu:=E B rC
def Fv:=L xo v12
def Fw:=L v0 (a v1 v3)
def Fx:=L (s (a v1 v3) v2) iN
def Fy:=E v2 z0
def Fz:=L iO iI
def FA:=L B (m (-2) v13)
def FB:=L (a (m (-6) v13) og) v12
def FC:=L (a xn og) v13
def FD:=L (a (m (-6) v15) og) v13
def FE:=L B v15
def FF:=L (m (-2) v14) v13
def FG:=L (m 7 v15) v13
def FH:=L (m 7 v14) v13
def FI:=L (a rq hA) v13
def FJ:=L v15 (s iK v14)
def FK:=L (k 128) v1
def FL:=L (m 2 v1) v0
def FM:=E v0 v1
def FN:=L xF v8
def FO:=E iJ (m 0 v8)
def FP:=E iJ (m 1 v8)
def FQ:=L (m (-4) v16) v13
def FR:=L (k 32) fo
def FS:=L fo jS
def FT:=L aq (m 2 (k 10))
def FU:=L fo (m 32 z1)
def FV:=L (m 32 jU) fo
def FW:=L fp v11
def FX:=L v7 (k 38)
def FY:=L v8 z1
def FZ:=L (m 2 xi) bj
def G0:=L (a (k 38) z1) v6
def G1:=L (m 2 ob) hx
def G2:=L v2 (k 21)
def G3:=L (m 2 x0) xq
def G4:=L v4 (k 26)
def G5:=L (a (k 26) z1) v4
def G6:=L aq (m 2 (k 13))
def G7:=L (m 2 (a (k 13) z1)) aq
def G8:=L v0 z0
def G9:=L rf (s (a (a (s gP v5) z1) v4) v7)
def Ga:=L v3 (k 21)
def Gb:=L v7 (k 43)
def Gc:=L (a (k 43) z1) v7
def Gd:=L v8 (k 2)
def Ge:=L v11 (k 2)
def Gf:=L v11 (k 3)
def Gg:=L rr v0
def Gh:=L bi rA
def Gi:=L rr v5
def Gj:=L dA xr
def Gk:=E v5 (k 32)
def Gl:=L xL rA
def Gm:=L (m 2 oc) dA
def Gn:=L (m 2 oc) hx
def Go:=L v7 (k 45)
def Gp:=L (a (k 45) z1) v7
def Gq:=L v3 (k 27)
def Gr:=L (a (k 27) z1) v3
def Gs:=T (a (a (a wX (m 1178919 (s (a (s v10 v11) (m 2 v9)) gS))) xh) df) z0
def Gt:=L z0 (s v10 v11)
def Gu:=L jU v3
def Gv:=L (m 2 (a bi v3)) (m 64 z0)
def Gw:=L xM iN
def Gx:=L v2 (k 2)
def Gy:=L v2 (k 3)
def Gz:=L v2 (k 4)
def GA:=L xs v3
def GB:=L (m 2 jP) aq
def GC:=L v3 (k 5)
def GD:=L (a (k 5) z1) v3
def GE:=L aq (m 2 (k 25))
def GF:=L v3 (k 38)
def GG:=L (a (k 38) z1) v3
def GH:=L (m 2 x6) rt
def GI:=L AL bj
def GJ:=L (k 2) v8
def GK:=L v4 (k 52)
def GM:=L xj v4
def GN:=E v6 gQ
def GO:=L jR v6
def GP:=L z0 (s (a (s hy v4) v3) v6)
def GQ:=L v2 (k 42)
def GR:=L (s (s (s AH (k 31)) (m 15 v8)) (m 20 rf)) gR
def GS:=L v6 (k 189)
def GT:=L v8 z0
def GU:=L v7 (k 85)
def GV:=L xk v4
def GW:=L xa dA
def GX:=L iL rA
def GY:=L xa hx
def GZ:=L (s (s (s AH (k 21)) (m 15 v8)) (m 20 rf)) gR
def I0:=L v6 (k 156)
def I1:=L v8 (k 4)
def I2:=L xs v6
def I3:=L v7 (k 87)
def I4:=L (a (k 87) z1) v4
def I5:=L (s re v6) z0
def I6:=L xL iN
def I7:=L (s v5 v6) v5
def I8:=L iO (s v5 v6)
def I9:=T (a (a (a (a (a wX (m 1178919 (s (a (s v12 v13) fq) gS))) xh) g3) (m 5000000000 v10)) (m 370 v11)) z0
def Ia:=L v12 (a z1 (s v12 v13))
def Ib:=E v7 (s (a xN v12) v4)
def Ic:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) gR) oh) (k 2))
def Id:=E v11 (k 64)
def Ie:=L (s (s (a (m 5 (a (a AK v12) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def If:=L v9 (k 386)
def Ig:=L v3 (k 44)
def Ih:=L (m 5 v5) (a (a (s (a (m 4 v7) (m 4 v3)) d3) oh) (k 2))
def Ii:=L xl v3
def Ij:=L hx xt
def Ik:=L v7 (k 88)
def Il:=L (a (k 88) z1) v7
def Im:=L bj v4
def In:=L (s (a (a xO z1) v1) v4) z0
def Io:=L iO bj
def Ip:=L v2 (k 86)
def Iq:=L v4 (k 44)
def Ir:=L xm v7
def Is:=L xl v4
def It:=L (m 2 x7) (m 64 z1)
def Iu:=L v7 (k 76)
def Iv:=L (m 64 jU) fo
def Iw:=L (a (k 76) z1) v2
def Ix:=E v3 (k 64)
def Iy:=E v3 dR
def Iz:=E v3 gQ
def IA:=L jR v3
def IB:=L v3 (s v14 g2)
def IC:=L (a (s v14 g2) z1) v3
def ID:=L (a v4 g2) g4
def IE:=L B rC
def IF:=L g5 v13
def IG:=L (a rp g5) v14
def IH:=L (a (m (-12) v16) g5) v14
def II:=L (k 128) v9
def IJ:=L xc (m 2 (k 85))
def IK:=L (m 2 xk) iI
def IL:=E rk v6
def IM:=L (a d3 v5) (a v3 v1)
def IN:=L (s (a v0 v3) v2) (m 2 (k 86))
def IO:=L xc (m 2 (k 96))
def IP:=L AM iI
def IQ:=L v16 rv
def IR:=L xc (m 2 (k 107))
def IS:=L (m 2 (a (k 107) z1)) iI
def IT:=L v16 (m 16 (k 10))
def IU:=L (m 16 ob) v16
def IV:=L v3 (k 78)
def IW:=L (a (k 78) z1) v3
def IX:=L v16 (m 16 (k 11))
def IY:=L (m 16 oc) v16
def IZ:=L (k 128) v3
def J0:=L gP rl
def J1:=L rl v3
def J2:=L dS B
def J3:=L iM B
def J4:=L (m 5 v15) B
def J5:=L rq v14
def J6:=L v17 v16
def J7:=L (m (-5) v16) v14
def J8:=L (m (-5) v15) v14
def J9:=L v17 hA
def Ja:=L hA v12
def Jb:=L hA v14
def Jc:=L dS v14
def Jd:=L v17 oe
def Je:=L v16 v13
def Jf:=L (m 9 v16) v14
def Jg:=L (a (m (-3) v16) (m 3 v17)) v14
def Jh:=L (a xu oe) v14
def Ji:=E B hA
def Jj:=L (m (-9) v16) v14
def Jk:=L x1 (m 2 x3)
def Jl:=L x1 (m 2 (n (k 44)))
def Jm:=E rj (m 3 v9)
def Jn:=L x4 (a (s (s v6 d3) v8) (m 3 v5))
def Jo:=L (m 2 (a (n (k 44)) z1)) x1
def Jp:=E rk rc
def Jq:=L x4 (a (s (s v3 (m 2 v1)) v5) rz)
def Jr:=E B xI
def Js:=E B (m 5 v16)
def Jt:=L (m 0 v16) v14
def Ju:=L (m 7 v16) B
def Jv:=L (m (-8) v16) v14
def Jw:=L (m 8 v16) B
def Jx:=L B (m 9 v16)
def Jy:=E B (m 10 v16)
def Jz:=L (m 11 v6) rk
def JA:=L z0 (s (a (s (m 2 v1) v3) v2) v5)
def JB:=L (a (a v0 v5) hy) (m 4 (k 45))
def JC:=L (m 4 (a (k 45) z1)) (a (a v3 v15) gR)
def JD:=L (s (s v2 v4) v3) (m 2 (n (k 49)))
def JE:=L v6 rv
def JF:=L rg v16
def JG:=L (m 2 (a (n (k 49)) z1)) AO
def JH:=L B (m 15 v16)
def JI:=E B (m 16 v16)
def JJ:=L (m 17 v16) B
def JK:=L iI (m 2 (k 86))
def JL:=L aq (m 2 (k 79))
def JM:=L (m 2 (a (k 79) z1)) aq
def JN:=L v4 (k 177)
def JO:=L (a (k 177) z1) v4
def JP:=L AI (m 2 x3)
def JQ:=L x4 AI
def JR:=E B (m 6 v14)
def JS:=L (m 8 v14) B
def JT:=L (s (s v2 v5) v3) (m 2 (n (k 43)))
def JU:=L v7 ru
def JV:=L v5 (s (a gP v0) (m 4 v1))
def JW:=E v7 z1
def JX:=L (a (a v2 v7) d3) (m 4 (k 52))
def JY:=L (m 4 xj) (a (a v3 v14) gR)
def JZ:=L (m 2 (a (n (k 43)) z1)) AO
def K0:=L (m (-3) v14) v13
def K1:=L (m 17 v14) B
def K2:=L (a od v1) z1
def K3:=L z0 (a (a v2 v5) v0)
def K4:=E rm jS
def K5:=L hx (m 2 (k 3))
def K6:=L v13 z1
def K7:=L (a od v2) z1
def K8:=L v6 (s (a (s (s (a rd (m 4 v0)) iH) v1) v4) v7)
def K9:=L (s (s gS v3) (m 6 v0)) iH
def Ka:=L v4 v3
def Kb:=E v2 (s v3 v5)
def Kc:=L v2 jV
def Kd:=L hz v0
def Ke:=E v0 (k 32)
def Kf:=E iJ (m 0 (k 32))
def Kg:=E iJ (m 1 (k 32))
def Kh:=L v8 (a z1 (s v8 v9))
def Ki:=L (s v8 v9) iN
def Kj:=L bi v0
def Kk:=L iO bi
def Kl:=L v2 wZ
def Km:=E (m 4 (a xM v4)) jS
def Kn:=L v0 (a v1 v4)
def Ko:=L dA (m 2 (k 4))
def Kp:=E v3 z0
def Kq:=L (m 2 xs) aq
def Kr:=L v4 (k 22)
def Ks:=L (a (k 22) z1) v4
def Kt:=E rk xv
def Ku:=L xM xr
def Kv:=L (n v15) v10
def Kw:=L xp v11
def Kx:=L rw (a d3 gO)
def Ky:=L z0 rw
def Kz:=L rq v12
def KA:=L v4 (k 140)
def KB:=L (a (k 140) z1) v4
def KC:=L (a (k 57) z1) v3
def KD:=L bj (m 2 (k 78))
def KE:=L v4 (k 158)
def KF:=L (m 2 (a (k 78) z1)) bj
def KG:=L (a (k 158) z1) v4
def KH:=L bj (m 2 (k 87))
def KI:=L (m 2 (a (k 87) z1)) aq
def KJ:=L v4 (k 193)
def KK:=L (a (k 193) z1) v0
def KL:=L bi (m 2 (k 96))
def KM:=L AM aq
def KN:=L v15 (m 16 (k 11))
def KO:=L (m 16 oc) v15
def KP:=L v3 (k 86)
def KQ:=L xm v3
def KR:=L v15 (m 16 (k 12))
def KS:=L (m 16 xi) v15
def KT:=L dS v11
def KU:=L g4 v11
def KV:=L v15 v12
def KW:=L aq (m 2 (k 57))
def KX:=L (m 2 (a (k 57) z1)) aq
def KY:=L aq dR
def KZ:=L v4 (k 144)
def M0:=L (a (k 144) z1) v4
def M1:=L aq (m 2 (k 44))
def M2:=L (m 2 xl) aq
def M3:=L v4 (k 101)
def M4:=L (a (k 101) z1) v0
def M5:=L bi (m 2 (k 50))
def M6:=L (m 2 (a (k 50) z1)) aq
def M7:=L v2 (k 85)
def M8:=L xk v0
def M9:=L bi (m 2 (k 42))
def Ma:=L (m 2 (a (k 42) z1)) aq
def Mb:=L dA (m 2 (k 84))
def Mc:=L (m 2 (a (k 84) z1)) aq
def Md:=L jO v6
def Me:=L v2 (k 181)
def Mf:=T (a (a (a (a (a (a wW g3) (m 150000500 v10)) (m (-139195225) v11)) (m 13512666 v12)) (m 228177 v13)) (m 9384453 v14)) z0
def Mg:=G (m 2 (s (m 3 v4) xN)) AJ
def Mh:=E v7 (s (a xN v15) v4)
def Mi:=E v11 hA
def Mj:=E v8 v11
def Mk:=L (s (s (s (s (a (m 5 (a (a AK v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) xz) (m 20 iG)) (m 2 v9)
def Ml:=L v9 (k 192)
def Mm:=L v2 (k 170)
def Mn:=L (a (k 170) z1) v4
def Mo:=L jO v7
def Mp:=L rg v7
def Mq:=L v4 (k 426)
def Mr:=L (a (k 426) z1) v7
def Ms:=L (m 17 v15) B
def Mt:=L dR rl
def Mu:=L rl (k 64)
def Mv:=E iJ (m 0 (k 64))
def Mw:=E iJ (m 1 (k 64))
def Mx:=L v3 (k 69)
def My:=L xw rm
def Mz:=L v2 (k 69)
def MA:=E v4 gQ
def MB:=L dA (m 2 (k 63))
def MC:=E rj (k 64)
def MD:=L bj (m 2 (k 34))
def ME:=L (m 2 (a (k 34) z1)) aq
def MF:=L dA (m 2 (k 20))
def MG:=L z0 (s (a xO v1) v4)
def MH:=L (m 2 (a (k 20) z1)) bi
def MI:=L v0 (k 42)
def MJ:=L v14 z0
def MK:=L fp v14
def ML:=L (k 2) (s (a ri v2) gO)
def MM:=L v2 (k 52)
def MN:=L xj v3
def ah:=I 5000000000
def ai:=I 100000000000
def ak:=I 20000000000
def ay:=I 9697440
def aA:=I 60000000000
def aD:=I 15000000000
def aE:=I 30000000000
def aQ:=I 240
def aU:=I 120
def aV:=I 125405808
def b0:=I 400
def b1:=I 12177321
def b4:=I 2738124
def b5:=I 112613436
def b6:=I 162151992
def b7:=I 2959437136
def be:=I 10000000000
def bg:=I 16236011
def bh:=I 1800006000
def bn:=I 3000010000
def bt:=I 2424360
def bu:=I 4848720
def bv:=I 87236796
def bA:=I 10556
def bB:=I 1167332
def bC:=I 1237676
def bD:=I 1392044
def bE:=I 1521534
def bF:=I 1569828
def bG:=I 1968330
def bH:=I 11517200
def bI:=I 15356264
def bJ:=I 19394880
def bK:=I 29092320
def bL:=I 69103324
def bM:=I 143965188
def bN:=I 600002000
def bO:=I 80000002000
def bV:=I 2922960
def bW:=I 3929532
def bX:=I 7001192
def bY:=I 8826439
def bZ:=I 20177992
def d0:=I 130532048
def d1:=I 150000500
def d2:=I 564401991
def d9:=I 420
def da:=I 52780
def db:=I 1129992
def dc:=I 1178919
def dd:=I 5836660
def de:=I 173909916
def dl:=I 1069866
def dm:=I 1096701
def dn:=I 1616240
def dp:=I 1961709
def dq:=I 6419256
def dr:=I 7849140
def ds:=I 19435331
def dt:=I 34690820
def du:=I 51719879
def dv:=I 78045116
def dw:=I 85227917
def dx:=I 90467564
def dy:=I 102350129
def dz:=I 1657995116
def dH:=I 1081500
def dI:=I 4507240
def dJ:=I 4563540
def dK:=I 45118892
def dL:=I 94054650
def dM:=I 97418369
def dN:=I 187689060
def dO:=I 270253320
def dP:=I 627027068
def dQ:=I 7221688164
def f5:=I 901448
def f6:=I 1426488
def f7:=I 2357838
def f8:=I 2879300
def f9:=I 3199632
def fa:=I 3839066
def fb:=I 6188380
def fc:=I 6547841
def fd:=I 7176745
def fe:=I 13373472
def ff:=I 17275831
def fg:=I 26999968
def fh:=I 41992484
def fi:=I 129300449
def fj:=I 160108604
def fk:=I 450001500
def fl:=I 1321560160
def fm:=I 20000000500
def fE:=N 93566276
def fF:=N 12957873
def fG:=N 4553143
def fH:=I 912708
def fI:=I 1066544
def fJ:=I 1462268
def fK:=I 6960220
def fL:=I 8054775
def fM:=I 8559008
def fN:=I 15621975
def fO:=I 16200099
def fP:=I 17496779
def fQ:=I 17831296
def fR:=I 22616891
def fS:=I 23391569
def fT:=I 37537812
def fU:=I 54050664
def fV:=I 93566276
def fW:=I 145394660
def fX:=I 618082599
def fY:=I 818938488
def fZ:=I 1467179288
def g0:=I 3270225040
def gp:=I 507178
def gq:=I 656110
def gr:=I 6464960
def gs:=I 7168567
def gu:=I 7273080
def gv:=I 9783991
def gw:=I 16149128
def gx:=I 19511279
def gy:=I 25369415
def gz:=I 25859939
def gA:=I 29078932
def gB:=I 31351550
def gC:=I 38789760
def gD:=I 38870662
def gE:=I 40355984
def gF:=I 42697481
def gG:=I 62703100
def gH:=I 80711968
def gI:=I 83833072
def gJ:=I 100000010
def gK:=I 188109300
def gL:=I 981067512
def gM:=I 5002357838
def h5:=N 90467564
def h6:=I 376664
def h7:=I 974320
def h8:=I 1309844
def h9:=I 3713028
def ha:=I 4176132
def hb:=I 4871600
def hc:=I 5430346
def hd:=I 6883357
def he:=I 7571617
def hf:=I 8074564
def hg:=I 9656588
def hh:=I 10724652
def hi:=I 17421358
def hj:=I 25860190
def hk:=I 42110018
def hl:=I 42189668
def hm:=I 48528457
def hn:=I 78021096
def ho:=I 89757300
def hp:=I 100471968
def hq:=I 102780380
def hr:=I 290804328
def hs:=I 300001000
def ht:=I 526557072
def hu:=I 2407229388
def hv:=I 10004715676
def hw:=I 200239899284
def hR:=N 2959437136
def hS:=I 356622
def hT:=I 365567
def hU:=I 503844
def hV:=I 1007688
def hW:=I 1909375
def hX:=I 2139752
def hY:=I 2535890
def hZ:=I 3232480
def i0:=I 3244500
def i1:=I 3280550
def i2:=I 3923418
def i3:=I 4279464
def i4:=I 4386804
def i5:=I 4457824
def i6:=I 5332720
def i7:=I 5407500
def i8:=I 6549220
def i9:=I 7391935
def ia:=I 8046316
def ib:=I 13029422
def ic:=I 13597775
def ie:=I 16202757
def ig:=I 18776671
def ih:=I 24233694
def ii:=I 25677024
def ij:=I 31351452
def ik:=I 35305756
def il:=I 38858652
def im:=I 44805740
def io:=I 53493888
def ip:=I 72775292
def iq:=I 83466372
def ir:=I 96851268
def it:=I 106386912
def iu:=I 114765266
def iv:=I 132523073
def iw:=I 248280151
def ix:=I 274140810
def iy:=I 517201796
def iz:=I 3189079312
def iA:=I 8847067628
def iB:=I 19991925436
def iC:=I 19991953684
def iD:=I 50000000000
def iE:=I 100119721798
def iF:=I 199940540416
def j6:=N 6883357
def j7:=I 15834
def j8:=I 225362
def j9:=I 228177
def ja:=I 291833
def jb:=I 392457
def jc:=I 1351701
def jd:=I 1352172
def je:=I 1723435
def jf:=I 1750998
def jg:=I 1874723
def jh:=I 2139732
def ji:=I 2354742
def jj:=I 5406804
def jk:=I 9384453
def jl:=I 11150432
def jm:=I 13512666
def jn:=I 16092632
def jo:=I 21449304
def jp:=I 22206021
def jq:=I 25212982
def jr:=I 26883444
def js:=I 32324800
def jt:=I 32472022
def ju:=I 35991297
def jv:=I 36020224
def jw:=I 48487200
def jx:=I 61425261
def jy:=I 103439758
def jz:=I 109146300
def jA:=I 116369280
def jB:=I 116559796
def jC:=I 193948800
def jD:=I 200000020
def jE:=I 206879516
def jF:=I 330390040
def jG:=I 403559840
def jH:=I 517199792
def jI:=I 546273328
def jJ:=I 548281620
def jK:=I 1034392584
def jL:=I 5900128004
def jM:=I 9337582760
def jN:=I 10016236011
def lp:=N 87236796
def lq:=N 38870662
def lr:=N 22627559
def ls:=I 760767
def lu:=I 984165
def lv:=I 1883320
def lw:=I 6800686
def lx:=I 7225716
def ly:=I 7269733
def lz:=I 7284340
def lA:=I 10271590
def lB:=I 10547417
def lC:=I 11279723
def lD:=I 11770254
def lE:=I 12820636
def lF:=I 15879911
def lG:=I 19258158
def lH:=I 34585848
def lI:=I 36782864
def lJ:=I 48487701
def lK:=I 60533976
def lL:=I 61425411
def lM:=I 100466933
def lN:=I 145854376
def lO:=I 178600727
def lP:=I 229642176
def lQ:=I 229682428
def lR:=I 242135904
def lS:=I 327022504
def lT:=I 336224100
def lU:=I 414498779
def lV:=I 452707052
def lW:=I 857011764
def lX:=I 900003000
def lY:=I 1096563240
def lZ:=I 1227320992
def o0:=I 1487242136
def o1:=I 1644844860
def o2:=I 1962135024
def o3:=I 3134308240
def o4:=I 3134969772
def o5:=I 3221545036
def o6:=I 3289689720
def o7:=I 5482816200
def o8:=I 6378145624
def o9:=I 10004211832
def oR:=N 61425261
def oS:=N 45255118
def oT:=N 42022439
def oU:=N 6547841
def oV:=N 901448
def oW:=I 270375
def oX:=I 309419
def oY:=I 348011
def oZ:=I 456354
def q0:=I 564996
def q1:=I 684531
def q2:=I 713244
def q3:=I 811125
def q4:=I 928257
def q5:=I 1044033
def q6:=I 1451311
def q7:=I 1461480
def q8:=I 1853994
def q9:=I 1964766
def qa:=I 3501996
def qb:=I 4709484
def qc:=I 4715676
def qd:=I 5758600
def qe:=I 6084209
def qf:=I 7132440
def qg:=I 7311340
def qh:=I 8699012
def qi:=I 10004404
def qj:=I 14539466
def qk:=I 14546160
def ql:=I 15580024
def qm:=I 18768906
def qn:=I 21809199
def qo:=I 23397013
def qp:=I 24823561
def qq:=I 27025332
def qr:=I 28153359
def qs:=I 32405514
def qt:=I 33313348
def qu:=I 37191642
def qv:=I 38790285
def qw:=I 40537998
def qx:=I 42795040
def qy:=I 43354296
def qz:=I 48710336
def qA:=I 51719279
def qB:=I 51720380
def qC:=I 58184640
def qD:=I 61351203
def qE:=I 72239852
def qF:=I 82502956
def qG:=I 83977203
def qH:=I 89156480
def qI:=I 92332689
def qJ:=I 93588052
def qK:=I 101358508
def qL:=I 160142084
def qM:=I 167450295
def qN:=I 184964821
def qO:=I 194836688
def qP:=I 206027533
def qQ:=I 356084952
def qR:=I 369929642
def qS:=I 376217424
def qT:=I 400000040
def qU:=I 436089508
def qV:=I 496560302
def qW:=I 527701968
def qX:=I 545958992
def qY:=I 601807347
def qZ:=I 654045008
def r0:=I 739859284
def r1:=I 775601168
def r2:=I 817556260
def r3:=I 1475032001
def r4:=I 1482800408
def r5:=I 1607230748
def r6:=I 1637876976
def r7:=I 2178571924
def r8:=I 2643112520
def r9:=I 6773482776
def ra:=I 7545625608
def rb:=I 39983907368
def sC:=N 3280364432
def sD:=N 517201796
def sE:=N 206027533
def sF:=N 109004812
def sG:=N 101358508
def sH:=N 78045116
def sI:=N 8054775
def sJ:=N 5407500
def sK:=I 1140885
def sL:=I 1177371
def sM:=I 1307726
def sN:=I 1511532
def sO:=I 1577148
def sP:=I 1599816
def sQ:=I 2684925
def sR:=I 2704344
def sS:=I 3555623
def sT:=I 3766640
def sU:=I 3872645
def sV:=I 4279504
def sW:=I 5071780
def sX:=I 5135795
def sY:=I 5744135
def sZ:=I 6514711
def t0:=I 7073514
def t1:=I 8915648
def t2:=I 11104874
def t3:=I 12172672
def t4:=I 12312816
def t5:=I 12329216
def t6:=I 12457472
def t7:=I 12930095
def t8:=I 13930694
def t9:=I 14396500
def ta:=I 14451432
def tb:=I 16611854
def tc:=I 17680860
def td:=I 18257024
def te:=I 19195330
def tf:=I 20436846
def tg:=I 20650071
def th:=I 21094834
def ti:=I 21283911
def tj:=I 21530235
def tk:=I 21829260
def tl:=I 23574680
def tm:=I 24354642
def tn:=I 25228769
def tp:=I 26585099
def tq:=I 26927190
def tr:=I 28922170
def ts:=I 29139949
def tt:=I 30286468
def tu:=I 30443528
def tv:=I 33906435
def tw:=I 34214796
def tx:=I 36348665
def ty:=I 39656619
def tz:=I 41796594
def tA:=I 41916536
def tB:=I 46679539
def tC:=I 46922265
def tD:=I 47745972
def tE:=I 48709284
def tF:=I 52873094
def tG:=I 53698500
def tH:=I 53854380
def tI:=I 55787463
def tJ:=I 62704104
def tK:=I 66566308
def tL:=I 68929620
def tM:=I 69987116
def tN:=I 77717304
def tO:=I 77741324
def tP:=I 78432675
def tQ:=I 80745640
def tR:=I 83506939
def tS:=I 86049932
def tT:=I 86379155
def tU:=I 86619313
def tV:=I 89611480
def tW:=I 93792838
def tX:=I 97216542
def tY:=I 97264449
def tZ:=I 98279700
def w0:=I 103597312
def w1:=I 104072460
def w2:=I 104235376
def w3:=I 115264116
def w4:=I 122531244
def w5:=I 125860200
def w6:=I 129892694
def w7:=I 137070405
def w8:=I 139195225
def w9:=I 148765370
def wa:=I 153418480
def wb:=I 156075820
def wc:=I 163511252
def wd:=I 167013878
def we:=I 179956485
def wf:=I 194114028
def wg:=I 200598360
def wh:=I 259817000
def wi:=I 272979496
def wj:=I 294320160
def wk:=I 316476118
def wl:=I 340911668
def wm:=I 346477252
def wn:=I 366794822
def wo:=I 399999320
def wp:=I 409400516
def wq:=I 465478314
def wr:=I 466879138
def ws:=I 533231900
def wt:=I 627028428
def wu:=I 750002500
def wv:=I 797269828
def ww:=I 982800584
def wx:=I 1594539656
def wy:=I 1632612932
def wz:=I 1670342700
def wA:=I 2257827592
def wB:=I 2334395690
def wC:=I 3449377160
def wD:=I 3964680480
def wE:=I 5002105916
def wF:=I 5602549656
def wG:=I 9994255865
def wH:=I 19988511730
def wI:=I 20009431352
def wJ:=I 29989275348
def wK:=I 29995225067
def wL:=I 30012635496
def wM:=I 39983850872
def wN:=I 40016847328
def wO:=I 59975861052
def wP:=I 100000002500
def wQ:=I 119931070380
def wR:=I 199926538032
def wS:=I 200000254264
def wT:=I 200239443596
def yS:=N 145394660
def yT:=N 104235376
def yU:=N 66866020
def yV:=N 44247232
def yW:=N 43679914
def yX:=N 20550386
def yY:=N 15621975
def yZ:=I 103438360
def z2:=I 103438756
def z3:=I 103439756
def z4:=I 103440760
def z5:=I 106396972
def z6:=I 109004812
def z7:=I 114094554
def z8:=I 118730672
def z9:=I 121067952
def za:=I 124477514
def zb:=I 128288885
def zc:=I 128479512
def zd:=I 128585716
def ze:=I 133360247
def zf:=I 143696670
def zg:=I 147419550
def zh:=I 155322892
def zi:=I 159969570
def zj:=I 162671291
def zk:=I 176594231
def zl:=I 190663012
def zm:=I 195216303
def zn:=I 200595964
def zo:=I 216500384
def zp:=I 232738407
def zq:=I 245462996
def zr:=I 253103086
def zs:=I 261442250
def zt:=I 285670588
def zu:=I 297286264
def zv:=I 310316268
def zw:=I 310322280
def zx:=I 345516620
def zy:=I 357201454
def zz:=I 369330756
def zA:=I 401807687
def zB:=I 401867732
def zC:=I 411211215
def zD:=I 439852936
def zE:=I 530092292
def zF:=I 563067180
def zG:=I 564456898
def zH:=I 613868696
def zI:=I 620634348
def zJ:=I 667127987
def zK:=I 719825940
def zL:=I 736401012
def zM:=I 782207016
def zN:=I 783742443
def zO:=I 810759960
def zP:=I 822422430
def zQ:=I 1062132893
def zR:=I 1084995676
def zS:=I 1200000120
def zT:=I 1400637414
def zU:=I 1556466380
def zV:=I 1570728108
def zW:=I 1849259528
def zX:=I 2337323792
def zY:=I 2413478144
def zZ:=I 2911872600
def A0:=I 4008010000
def A1:=I 5602557456
def A2:=I 9000030000
def A3:=I 20008423664
def A4:=I 20041990082
def A5:=I 25000000000
def A6:=I 30048708033
def A7:=I 39977023460
def A8:=I 40000001000
def A9:=I 40098616780
def Aa:=I 40100467164
def Ab:=I 50007507841
def Ac:=I 59975776308
def Ad:=I 59978322852
def Ae:=I 59987008166
def Af:=I 60056284814
def Ag:=I 80044313982
def Ah:=I 119956645704
def Ai:=I 120000000000
def Aj:=I 120080032128
def Ak:=I 120112721524
def Al:=I 159799405640
def Am:=I 160200597568
def An:=I 180000000000
def Ao:=I 199946254328
def Ap:=I 199954716636
def Aq:=I 300000000000
def Ar:=I 400000010000
def gN:=W [1,1,1]
def wU:=W [14,6,1,2,2,2,5,-1,1]
def As:=W [1,dp,3728717,fO,ie,10029424814,gM,jq,dc,370,14461085,q8,3642170]
def At:=W [2,i2,7457434,3478028,qs,20058849628,hv,50425964,f7,740,tr,3707988,fd]
def Au:=W [2,2,2,-2,1]
def F6:=W [4,h8,16441544,tJ,gG,80,40083828268,ak,tZ,fI,12941516,1509916,dt,5207325,h7]
def F7:=W [1,dp,jg,7061765,14348763,q8,o9,gM,dc,370,hc,3468757,17797006]
def F8:=W [1,dp,jg,fO,ie,gM,dc,370,8899103,jq,q8,hU,2715173]
def F9:=W [6,1622250,32743890,78011839,175148001,tg,aU,59991323551,aE,15547243,68505704,hW,fS,2088066,1856514,fS]
def Fa:=W [20,jG,ws,lZ,jK,iy,r4,jH,jC,o7,bn,qQ,193950804,fi,jw,js,fi]
def Fb:=W [5,we,242642285,392682027,588232081,195551754,tT,200641850468,wP,223143862,223149852,153571144,qG,tI,te,t9,tI]
def Fc:=W [12,b6,3962367440,1650869956,359714752,5636277020,1585411144,3257649624,bh,431838200,bv,174622973,b5,791552952,b4,1640182216,1775372993]
def Fd:=W [4,fI,h8,31188190,28013284,2402,gG,80,40014446628,ak,14449030,dt,-5207325,h7]
def Fe:=W [6,z9,zi,wk,wq,qV,jy,qC,o1,lX,313706204,oS,fi,qk,ay,fi]
def Ff:=W [20,76781320,970569140,zV,2352928324,zM,zx,802567401872,Ar,892575448,892599408,zK,1334110516,qG,57586000,892599408]
def Fg:=W [1,ju,hm,tv,iv,ih,ff,A9,fm,w9,90220856,fF,qu,fa,f8,qu]
def Fh:=W [12,bv,b6,b4,r8,r7,8078699928,fl,wC,bh,o0,wz,gF,b5,b7,2641743999]
def Fi:=W [6,sP,tq,18619343,tP,fN,aU,60056360762,aE,78037910,57033026,je,gx,q9,q7,gx]
def Fj:=W [20,i6,ho,z7,zs,52073250,b0,hw,ai,hn,dv,tS,31759822,gx,i8,hb,gx]
def Fk:=W [20,i7,jz,fj,tK,jI,it,b0,wS,ai,fg,w0,75106684,fS,fK,fb,fS]
def Fl:=W [4,bD,21305680,10533044,d0,80,40106382116,ak,w4,dH,15625548,523580,dK,hd,bC]
def Fm:=W [5,-1,-1,2,2,-2]
def Fn:=W [20,28,12,12,4,4,24,-3,12,27,20]
def Fo:=W [10,14,6,6,2,2,12,1,6,11,10]
def Fp:=W [4,dH,bD,23289432,2292388,lH,gw,d0,80,wM,ak,dK,j6,bC]
private abbrev _L:=List FQ.C
@[reducible] def c0:_L:=[p [bb,g,l,b,K,q,au,h,y,jW,a3,xQ,a6,iP,jX] [1,i5,jc,ij,hX,ah,-16228446,hT,hS,bY,ts,bY,sY,5893670,qo],p [bb,g,a0,o,b,j,K,q,f,ar,au,h,y,iQ,iR] [3,fe,sO,ic,dw,bY,dq,aD,ti,lG,9048229,dm,dl,13601372,lw],p [bb,g,a0,o,ao,b,j,f,bf,ar,au,h,oi,jY,b8] [3,fe,sO,ic,lw,dw,bY,ti,60,lG,fG,dm,dq,dl,aD],p [bb,g,a0,r,o,j,q,f,bf,ar,au,h,oi,jY,hB] [1,i5,31201917,231808236,qD,ij,ah,68447039,20,37095587,-29927020,hT,hX,hS,dw],p [bb,g,ao,b,q,aI,d,bf,al,au,h,oi,jY,bP,x] [2,t1,2404332,62702904,wG,9083938,sY,40,2703402,145462,731134,sV,q2,14949476,tF],p [bb,g,d4,a0,o,ao,b,K,f,d,bf,ar,al,xR,hC] [4,fQ,fJ,19755742,29898952,14951874,aV,fM,39993072792,ak,233787,8024666,ik,-7402007,f6],p [bb,g,d4,a0,o,ao,b,f,d,bf,ar,al,xR,oi,jY] [4,fQ,fJ,19755742,29898952,14951874,aV,39993072792,ak,5939819,8024666,ik,-7402007,fM,f6],p [bb,g,d4,a0,o,b,K,f,d,bf,ar,al,bq,Fq,jY] [4,fQ,fJ,19755742,29898952,aV,fM,40022976540,ak,4782818,22976540,20353882,14951874,7402007,f6],p [bb,g,d4,a0,o,b,j,K,oj,bf,iS,hC,rD,x,b8] [12,io,i4,10534796,77367640,363888208,t5,ii,tL,1041,21505701,i3,81258836,222994884,aA],p [bb,g,d4,a0,r,o,j,K,q,d,bf,iS,hC,rD,hB] [4,fQ,fJ,124807668,630468248,245404812,aV,fM,wH,11488270,347,gs,f6,148382348,wl],p [bb,g,d4,l,b,j,K,q,d,bf,iS,hC,rD,x,bP] [4,fQ,fJ,4210524,124807668,598140,fM,wH,11488270,347,gs,f6,tl,114167236,33511336],p [bb,g,d4,l,b,K,q,bf,iS,hC,dT,a3,jZ,a6,iP] [4,fQ,fJ,jj,aV,fM,ak,347,gs,f6,52117688,jB,29141148,22976540,tl],p [bb,g,d4,a0,l,b,K,f,d,bf,iS,hC,rD,ok,x] [4,fQ,fJ,34707616,jj,aV,fM,A7,ak,347,gs,f6,58282296,ik,jB],p [bb,g,d4,a0,l,b,K,f,d,t,bf,iS,hC,ok,Fz] [4,fQ,fJ,34707616,jj,aV,fM,40093583256,ak,jB,347,gs,f6,ik,58282296],p [bb,g,d4,o,b,j,f,d,bf,aF,bx,dU,iS,oi,jY] [4,fQ,fJ,29300812,121942204,3463604,A7,ak,5706379,tl,24914944,26440144,gs,fM,f6],p [bb,g,d4,o,fr,b,K,f,d,bf,aF,bx,dU,FA,FB] [4,fQ,fJ,29300812,3463604,aV,fM,A7,ak,4315938,tl,31842152,22976540,gs,f6],p [I9,g,a0,l,b,K,Bp,Ia,Ib,Ic,x,Id,Ie,If,fx] [35,68659815,416594075,42826654,567096495,175073707060,8817270,41262165,84385370,68611870,882454370,443205270,8624641,8624641,596171715],p [h2,g,r,o,ao,b,j,K,f,ar,au,h,y,bp,b8] [3,676086,2643966,17039731,7199684,tR,lB,63,18764940,15417207,q6,sL,7917,875499,aD],p [h2,g,a0,r,o,j,K,q,f,ar,au,h,y,bp,hB] [1,j8,30235541,228366282,qD,ij,21,ah,66726062,35374610,-27351876,jb,2639,ja,tR],p [h2,g,ao,b,K,q,aI,d,al,au,h,y,bp,bP,x] [1,j8,235790,ij,21,4997988421,3787368,2011579,jc,2647875,jb,2639,ja,9195716,26436547],p [oH,g,d4,a0,l,ao,b,K,f,d,bf,ar,al,xR,hC] [2,h6,gq,15608677,t8,1201,gB,40,20007147366,be,103,7148567,hi,-2684925,gp],p [oH,g,d4,a0,l,b,K,f,d,bf,ar,al,bq,BD,BE] [2,h6,gq,15608677,t8,gB,40,20007149768,be,656316,7149768,17420157,1201,-2684925,gp],p [oH,g,d4,a0,l,b,K,f,d,bf,ar,al,bq,BF,BG] [2,h6,gq,15608677,t8,gB,40,20007149768,be,1312529,7149768,17420157,1201,sQ,gp],p [oH,g,d4,l,b,K,f,d,t,bf,aF,bx,dU,BH,sk] [4,753328,1312220,31484348,gG,80,39996372236,ak,10671772,2560425,17922496,34842716,14299536,sU,1014356],p [aL,g,r,b,j,K,q,d,aF,al,au,h,y,iQ,iR] [4,gH,167883179,374140101,gz,gC,jJ,qB,181018177,129299699,142231520,ay,gr,258601398,129300699],p [aL,g,r,b,j,q,d,aF,al,au,h,a1,di,iQ,iR] [4,gH,167883179,374140101,gz,jJ,qB,181018177,129299699,142231520,ay,gC,gr,258601398,129300699],p [aL,g,b3,l,b,K,q,d,aF,dj,bT,jW,K6,x,yH] [2,gE,bu,155159638,jD,bJ,ix,hj,155158938,-46871159,hZ,jy,jy,32428138,258599896],p [aL,g,b3,i,r,b,j,K,q,d,aF,dj,bT,iQ,iR] [12,lR,bK,517198796,115750440,993120604,jE,jA,o1,155161140,413754832,235973339,bJ,1034403592,iy],p [ax,aM,i,r,o,fr,b,j,h,f,d,bs,a1,sq,bQ] [1,bt,26661595,22575941,77579719,22627559,90302570,ay,ay,ix,d1,bZ,57377320,dn,35557630],p [ax,aM,i,r,o,b,j,h,f,d,bs,a1,xS,bz,bQ] [12,bK,319939140,632952236,930956628,993120604,jE,jA,o6,bh,lR,869548312,22627559,bJ,iy],p [ax,i,b,j,h,f,d,bs,M,K8,aN,sr,ss,y,bz] [12,342763976,1031704084,52545596,jA,o6,bh,lR,452338312,115750440,164855280,313763036,-41919299,bK,bJ],p [ax,aM,i,l,b,h,f,d,t,bs,aN,sr,br,Da,bz] [4,ay,58157380,1400,qT,gC,1471737392,bN,375174152,gH,54951760,48489000,jE,42022439,gr]]
@[reducible] def c1:_L:=[p [bb,g,l,b,q,a4,au,h,bw,AP,jW,a3,xQ,a6,iP,jX] [1,i5,jc,ij,ah,20,-16228446,hT,hX,hS,bY,ts,bY,sY,5893670,qo],p [bb,g,a0,o,b,j,q,f,a4,ar,au,h,bw,AP,iQ,iR] [3,fe,sO,ic,dw,bY,aD,ti,60,lG,9048229,dm,dq,dl,13601372,lw],p [bb,g,d5,i,b,j,K,q,d,a4,aF,Fu,Fv,x,iQ,iR] [12,io,i4,16332940,wl,ik,ii,59965535190,34464810,26059885,54391100,47564545,i3,154065264,208470752,w2],p [az,g,fs,i,o,fr,b,j,h,f,d,t,a4,bw,FC,bQ] [1,i5,hT,5893620,13218873,4553143,29927020,1424432,hX,10004479213,ah,10223348,5020290,7525589,hS,gs],p [az,g,fs,i,o,b,j,h,f,d,t,a4,bw,xS,om,bQ] [12,io,i4,70723440,158626476,wl,ik,ii,119980900268,aA,49829888,96668624,126732212,4553143,i3,w2],p [az,i,b,j,h,f,d,t,bo,a4,M,aN,g6,AQ,y,om] [12,49123816,wl,ik,ii,120085135644,aA,154065264,io,5926338,54391100,28244652,75990724,fG,i4,i3],p [az,fs,i,l,b,h,f,d,t,bo,a4,aN,g6,br,rE,om] [4,fJ,10012824,jj,aV,fM,40093583256,ak,jB,fQ,7915185,9414884,13561656,ik,7402007,f6],p [az,g,ao,b,h,f,d,oj,a4,M,b2,bk,l2,rJ,x,l3] [3,fe,18656837,94054356,dq,30004973616,aD,jp,159,22424214,1424432,20434635,dm,dl,59297905,40105074],p [az,g,b,j,h,aI,f,d,a4,D,bk,l2,rJ,x,hF,g7] [2,t1,qD,jc,sV,26437746,wH,be,106,-12100612,13623090,731134,q2,tF,ic,14650506],p [az,g,i,r,o,b,j,h,f,d,a4,D,bk,l2,rJ,iT] [1,i5,5893620,13220072,13218873,24066165,7285287,hX,wG,ah,53,gs,6811545,hT,hS,ib],p [az,g,o,b,j,h,q,a4,M,D,bk,l2,rJ,a3,a6,g8] [3,fe,5219791,dw,bY,dq,aD,159,8377984,fG,20434635,dm,dl,38516316,17232405,26058844],p [h2,g,l,b,K,q,au,h,y,bp,IB,a3,bd,a6,iP,jX] [1,j8,jc,ij,21,ah,-17095258,jb,2639,ja,lB,ts,lB,4023158,5139069,25117992],p [h2,g,a0,o,b,j,K,q,d,al,au,h,y,bp,IC,ID] [3,676086,12773241,26436547,92903755,1150601,63,14993965263,6034737,28190448,9097829,sL,7917,875499,26440150,13220075],p [h2,g,d5,f0,a0,r,o,ao,b,K,f,d,a4,al,s6,s7] [4,f5,bF,bA,21633392,4602404,lI,jn,aV,84,rb,ak,287573,hl,oU,bB],p [h2,g,d5,f0,a0,o,b,K,f,d,a4,ar,al,bq,AQ,Bx] [4,f5,bF,bA,19332190,lI,aV,84,40016092632,ak,2166086,jn,23795834,18393834,oU,bB],p [h2,g,d5,f0,a0,o,b,K,f,d,a4,ar,al,bq,rE,iZ] [4,f5,bF,bA,19332190,lI,aV,84,40016092632,ak,4044599,jn,23795834,18393834,fc,bB],p [h2,g,d5,f0,o,b,j,K,f,d,a4,aF,bx,dU,IE,IF] [2,450724,784914,5278,16159610,57529145,5173759,42,iC,be,1464899,10278138,5573557,13220075,2260369,583666],p [a9,g,fs,i,l,fr,b,j,h,f,d,t,a4,bw,BI,bQ] [1,188332,328055,4480574,3390463,7817396,15378014,297761,20,10019803997,ah,23378881,779694,4150817,253589,sU],p [a9,g,fs,i,l,b,j,h,f,d,t,a4,bw,s6,iZ,bQ] [3,q0,lu,13441722,10171389,38316646,8710679,60,30028142407,aD,38867059,17645922,28087243,327952,ls,ds],p [a9,i,l,b,j,h,f,d,t,bo,a4,aN,g6,BK,so,y] [3,4224814,29606720,38316646,8710679,60,30028142407,aD,38867059,q0,1149105,10218423,9216908,1954349,ls,lu],p [a9,fs,i,l,b,h,f,d,t,bo,a4,aN,g6,br,so,rE] [2,gq,8623662,31352052,gB,40,A4,be,49139850,h6,4316419,6812282,337486,hi,gp,4206459],p [a9,fs,i,l,b,h,f,d,t,bo,a4,aN,g6,br,BL,s7] [2,gq,8623662,31352052,gB,40,A4,be,49139850,h6,10700625,6812282,337486,hi,sQ,gp],p [a9,fs,i,l,b,h,f,d,t,bo,a4,aN,g6,br,yD,iZ] [2,gq,8623662,31352052,gB,40,A4,be,49139850,h6,12013051,6812282,337486,hi,sQ,gp],p [a9,g,l,ao,lf,b,h,f,d,hH,a4,b2,bk,l2,gk,x] [6,db,14908638,3932443,fL,dL,aU,60005434140,aE,jr,288,1311808,21566838,bG,bE,142172318],p [a9,g,l,b,j,h,q,a4,M,D,bk,l2,gk,a3,a6,g8] [3,q0,35600329,38316646,8710679,60,aD,144,5993609,1311808,10783419,lu,ls,32873450,hh,ds],p [a9,g,i,l,o,b,h,t,a4,V,aR,bk,JR,y,s7,b8] [6,db,tb,61421932,19629850,dL,aU,jo,132496,tp,sX,hk,sI,bG,bE,aE],p [a9,g,fs,i,l,o,b,h,t,a4,V,aR,bk,yD,Bx,b8] [6,db,bG,tb,61421932,19629850,dL,aU,jo,132805,tp,sX,hk,fL,bE,aE],p [a9,g,fs,i,l,b,h,f,d,t,a4,V,aR,bk,iZ,JS] [6,db,bG,tb,41792082,dL,aU,60019629850,aE,41079154,2101444,tp,sX,hk,bE,fL],p [a9,fs,i,l,b,h,f,d,t,bo,a4,V,aR,oo,K0,K1] [6,bG,tb,41792082,dL,aU,60019629850,aE,41079154,db,6328173,tp,sX,40980026,bE,fL],p [aL,g,r,b,K,q,d,D1,aF,al,au,h,y,jW,j4,D2] [2,gE,45151681,jD,bJ,ix,hj,gz,77579119,77579819,-109904817,bu,hZ,gz,103440258,gz],p [aL,g,r,b,q,d,D1,aF,al,au,h,a1,di,jW,j4,D2] [2,gE,45151681,jD,ix,hj,gz,77579119,77579819,-109904817,bu,bJ,hZ,gz,103440258,gz],p [ax,aM,i,r,o,S,b,j,h,f,d,bs,a1,l0,sq,av] [20,jw,ws,lZ,jK,iy,r4,jH,jC,o7,bn,jG,759644792,lJ,js,iy]]
@[reducible] def c2:_L:=[p [ag,g,b,q,d,aB,a8,x,iX,aj,hI,Bi,Bj,ox] [2,i2,qs,o9,hU,f7,fO,34225865,8915759,32399458,fO,28650752,3478028,41142863],p [ag,g,h,b,q,d,aB,a5,a8,x,hI,Bi,fx,ox] [2,i2,17831518,qs,o9,hU,f7,3263578,-1631419,34225865,fO,28650752,14353490,5479827],p [ag,g,l,b,q,d,fw,a8,x,iX,aj,yd,hI,hJ] [6,lD,91717078,tX,wL,sN,t0,46920012,148536134,tj,93837804,37104740,2741758,42869562],p [ag,g,i,l,h,b,q,d,aB,a5,a8,x,fx,GU] [1,dp,jg,fO,hc,ie,wE,251922,dc,10861062,-5430346,jq,fd,12714686],p [ag,g,l,b,q,d,fw,a8,x,iX,aj,fv,hJ,hI] [6,lD,91717078,tX,wL,sN,t0,46920012,148536134,tj,93837804,37104740,42869562,39846498],p [ag,g,l,b,q,d,fw,a8,x,iX,aj,fv,hJ,GX] [6,lD,197974406,tX,wL,sN,86766510,86766510,201664798,tj,173530800,50386906,162409056,79692996],p [ag,g,l,b,q,d,a5,x,fx,hJ,Bc,g7,I3] [1,dp,fO,ie,wE,251922,370,jq,fd,hc,dc,sS,lz],p [ag,g,l,b,q,d,fw,a8,aR,x,aj,fv,fx,oz] [15,29425635,174343906,243041355,75031588740,3778830,17683785,17683785,18316263,389656598,108627072,11461868,107651175,25873923],p [ag,g,b,q,d,fw,a8,aR,x,iX,aj,gf,g7,hJ] [10,19617090,162027570,50021059160,2519220,11789190,11789190,26564332,237540155,35883725,129832008,14589665,109753201,31602772],p [ag,g,a0,l,b,q,d,fw,a8,x,aj,fx,oz,Ik] [1,dp,4734542,fO,ie,wE,251922,dc,dc,jq,2357468,fd,6609265,6105421],p [ag,g,a0,l,b,q,d,fw,a8,aR,x,aj,fx,Il] [4,7846836,5719638,31754071,64811028,A3,hV,qc,qc,6609265,100851928,35866932,28706980,8624641],p [ag,g,b,q,d,M,gc,a8,x,aj,ou,fx,Iq,Ir] [1,dp,ie,wE,251922,5287965,7162688,21488064,19925017,14325006,dc,fd,16057718,14203724],p [ag,g,b,q,d,fw,a8,aR,x,aj,gf,fx,Is,yu] [5,9808545,81013785,25010529580,1259610,5894595,5894595,6105421,100828215,36209024,25236695,35883725,87171953,78547312],p [ag,l,h,b,j,f,d,aB,gc,dX,a8,x,dE,ab] [4,17840789,2054074,49042855,12938807,wN,wI,qc,qe,1414683,14783870,43437968,-2617412,-7846836],p [ag,l,h,b,j,f,d,aB,gc,dX,a8,x,dF,aX] [4,17840789,2054074,49042855,12938807,wN,wI,qc,qe,1414683,14783870,43437968,-1800,2615612],p [ag,l,b,j,f,d,aB,ot,aO,gc,dX,a8,x,s2] [4,17840789,49042855,12938807,wN,wI,6769750,2054074,5229424,qe,1414683,14783870,43437968,2617412],p [ag,i,l,b,q,aB,aO,a5,a8,a3,oD,a6,Iu,Iv] [2,3749446,32400198,qs,hv,f7,i2,54352522,-25214182,50425964,-25214182,hV,54136352,fd],p [ag,g,l,b,q,aB,M,a8,a3,oD,a6,iX,aj,hJ] [2,i2,82787104,qs,hv,f7,50386906,tr,39058,tr,hV,fd,57843600,54136352],p [ag,i,l,b,j,q,aB,a8,V,a3,oD,a6,dE,ab] [2,3749446,11962499,tn,fd,hv,f7,sM,qe,-2617852,sM,hV,-1308706,-3923418],p [ag,l,b,j,q,aB,M,a8,a3,oD,a6,dF,aX,yv] [2,32549889,tn,fd,hv,f7,14503181,i9,7215803,i9,hV,12167518,1307806,18252627],p [ag,i,l,b,j,q,aB,aO,a8,V,a3,oD,a6,s2] [2,3749446,11962499,tn,fd,hv,f7,2614712,sM,qe,-2617852,sM,hV,1308706],p [oH,g,a0,l,ao,b,K,f,d,ar,al,bx,h,y] [2,h6,4868977,t8,1201,gB,40,20007147366,be,7148567,6681658,10739700,gq,gp],p [aL,g,r,o,b,j,K,aI,aF,ar,au,h,y,b8] [3,lK,106518180,750,iw,du,bK,90510164,103437958,qv,lr,gu,bu,fk],p [aL,g,a0,r,j,K,q,f,aF,ar,au,h,y,hB] [1,bZ,248280401,757926572,gJ,ay,d1,225860210,199999670,w5,-90302570,bt,dn,iw],p [aL,g,l,b,K,q,aI,f,ar,au,h,y,bP,ys] [1,bZ,350,gJ,ay,d1,30682700,67933348,46896769,ay,bt,dn,du,qA],p [aL,g,o,b,j,K,q,d,au,h,y,bP,j4,l3] [3,lK,tW,zr,46896944,bK,zC,qv,-17804624,gu,bu,14468805,za,zp],p [aL,g,r,b,K,q,d,aF,al,au,h,y,j4,g7] [1,bZ,61365749,gJ,ay,w7,t7,51719529,du,oT,bt,dn,hj,gz],p [aL,g,r,o,b,j,aI,aF,ar,au,h,a1,di,b8] [3,lK,106518180,750,iw,du,90510164,103437958,qv,lr,gu,bK,bu,fk],p [aL,g,a0,r,j,q,f,aF,ar,au,h,a1,di,hB] [1,bZ,248280401,757926572,gJ,d1,225860210,199999670,w5,-90302570,bt,ay,dn,iw],p [aL,g,l,b,q,aI,f,ar,au,h,a1,di,bP,ys] [1,bZ,350,gJ,d1,30682700,67933348,46896769,ay,bt,ay,dn,du,qA],p [aL,g,o,b,j,q,d,au,h,a1,di,bP,j4,l3] [3,lK,tW,zr,46896944,zC,qv,-17804624,gu,bK,bu,14468805,za,zp],p [aL,g,r,b,q,d,aF,al,au,h,a1,di,j4,g7] [1,bZ,61365749,gJ,w7,t7,51719529,du,oT,bt,ay,dn,hj,gz]]
@[reducible] def c3:_L:=[p [ax,g,b,j,h,aI,f,d,D,aw,oJ,oK,hF,x,bP] [1,bZ,99999835,175,ay,26661595,ix,d1,8896035,33915932,bt,dn,801230,tW,50918124],p [ax,g,i,o,b,j,h,q,D,aw,oJ,oK,a3,a6,jX] [3,lK,79984785,103438708,iw,du,bK,fk,lr,101747796,gu,bu,-28937610,77580570,fi],p [ax,g,i,r,b,j,h,f,d,M,D,aw,oJ,oK,iT] [2,gE,208482628,277892638,122419951,77580069,bJ,jJ,hs,155159438,71115260,67831864,bu,hZ,fi],p [ax,g,aM,i,l,b,h,f,d,aw,j5,fA,l6,x,Dp] [1,bZ,bt,801405,350,gJ,ay,ix,d1,33915932,bt,dn,hj,93793538,du],p [aC,aM,i,l,fr,b,j,h,f,d,t,bs,a1,sq,bQ] [1,fa,hm,tv,38873619,145480946,11275821,ff,40150448272,fm,200596862,ju,100296407,f8,lL],p [aC,aM,i,l,b,j,h,f,d,t,bs,a1,xS,bz,bQ] [4,bI,194113828,135625740,zE,96934776,bL,160394467120,bO,595061480,bM,504848612,12957873,bH,297533136],p [aC,l,b,j,h,f,d,t,bs,M,aN,sr,ss,y,bz] [4,446360524,zE,96934776,bL,160381265472,bO,581859832,bM,13201648,90217660,207315476,fF,bI,bH],p [aC,aM,i,l,b,h,f,d,t,bs,aN,sr,br,Da,bz] [4,bI,83733128,wt,dP,bL,160782206224,bO,ww,bM,90217660,110380700,hr,jx,bH],p [aC,g,l,ao,lf,b,h,f,d,hH,D,aw,oJ,oK,x] [1,ju,35527568,13737980,12116847,156756767,ff,39998379867,fm,hm,fF,58545712,fa,f8,245700146],p [aC,g,l,b,j,h,q,M,D,aw,oJ,oK,a3,a6,g8] [1,ju,134144546,iv,ih,ff,fm,25854827,fF,58545712,fa,f8,122910543,50149590,74383284],p [aC,g,aM,l,b,j,h,f,d,t,M,aw,j5,fA,yg] [4,bM,bI,536578184,zE,96934776,bL,160291047812,bO,491642172,103419308,234182848,fF,bH,297533136],p [aC,g,aM,i,l,b,h,f,d,t,V,aR,aw,Dr,bz] [4,bM,bI,164045172,lT,dP,bL,159919675472,bO,120269832,215632688,15034328,wj,jx,bH],p [aC,g,aM,i,l,b,h,f,d,t,V,aR,aw,bz,Ds] [4,bM,bI,164045172,lT,dP,bL,159919675472,bO,120269832,215632688,15034328,wj,bH,jx],p [oM,g,yK,yL,l,r,b,f,d,bf,ar,al,bq,BD,BE] [4,gA,fU,fH,zt,1477205912,hu,1745962992,bN,55876490,qX,1321557760,2400,sE,fT],p [oM,g,yK,yL,l,r,b,f,d,bf,ar,al,bq,BF,BG] [4,gA,fU,fH,zt,1477205912,hu,1745962992,bN,111752775,qX,1321557760,2400,qP,fT],p [oM,g,yK,yL,i,l,b,j,f,d,bf,aF,dU,BH,sk] [12,bv,b6,b4,4115308120,706376924,jL,fl,o2,bh,277088217,o0,b7,444716457,b5],p [ae,ad,i,l,fr,b,j,h,f,d,t,aO,a5,sx,bQ] [1,327461,4487865,3390463,7045445,15133355,542420,20,10018787387,ah,22400245,266636,5075177,243580,4155278],p [ae,ad,i,l,b,j,h,f,d,t,aO,a5,h3,fD,bQ] [12,bW,tH,40685556,wa,dt,aQ,Ak,aA,wb,f9,117265684,je,bV,dv],p [ae,ad,i,l,b,j,h,f,d,t,aO,aN,h3,fD,lm] [12,bW,tH,z8,wa,dt,aQ,Ak,aA,wb,f9,dv,je,bV,39220568],p [ae,i,l,b,j,h,f,d,t,aO,aN,hP,DH,sy,y] [12,14633812,z8,wa,dt,aQ,Ak,aA,wb,f9,38824548,39220568,7045445,bV,bW],p [ae,ad,i,l,b,h,f,d,t,aO,aN,hP,br,sy,sw] [4,h8,16441544,tJ,gG,80,40083828268,ak,tZ,fI,12941516,1509916,dt,h7,8130285],p [ae,ad,i,l,b,h,f,d,t,aO,aN,hP,br,DI,dk] F6,p [ae,ad,i,l,b,h,f,d,t,aO,aN,hP,br,gm,fD] F6,p [ae,g,l,ao,lf,b,h,f,d,hH,b2,aj,ln,gn,x] [12,f9,30185472,8568761,fN,gK,aQ,120010500084,aA,tH,3446870,42024180,bW,bV,281051620],p [ae,g,l,b,j,h,q,M,D,aj,ln,gn,a3,a6,g8] [3,799908,35730352,38354620,8672705,60,aD,6047684,je,10506045,982383,730740,32971271,10838574,gx],p [ae,g,ad,a0,l,b,j,h,f,d,aj,oO,oP,oz,x] [12,f9,bW,24190736,z8,wa,dt,aQ,Ah,aA,42024180,je,bV,dv,wb],p [ae,g,ad,i,l,o,b,h,t,V,aR,aj,gm,go,b8] [12,f9,bW,33614992,121628696,37588844,gK,aQ,qy,53473990,10119694,qF,fN,bV,aA],p [ae,g,ad,i,l,b,h,f,d,t,V,aR,aj,fD,F1] [12,f9,bW,33614992,84039852,gK,aQ,120037588844,aA,80943140,53473990,10119694,qF,bV,fN],p [ae,ad,i,l,b,h,f,d,t,V,aR,dF,aX,aZ,F4] [12,bW,33614992,84039852,gK,aQ,120037588844,aA,80943140,53473990,10119694,80369868,fI,bV,fN],p [h4,g,l,b,K,q,au,h,y,jW,a3,xQ,a6,iP,jX] [1,oW,2633261,32633012,20,ah,-18163080,oY,oX,lC,30632811,lC,4037282,5457365,26596728],p [h4,g,a0,o,b,j,K,q,d,al,au,h,y,iQ,iR] [3,q3,15747783,25366289,97325939,573097,60,14993944077,6055923,32119878,5866009,q5,q4,25369886,12684943],p [aa,ad,i,o,fr,b,j,h,f,d,t,aO,a5,sx,bQ] [1,oY,5457315,12683744,9229709,31949674,683338,20,10011178433,ah,15215715,oW,5534853,oX,4720620]]
@[reducible] def c4:_L:=[p [bb,g,a0,o,ao,b,j,K,f,ar,au,h,y,b8] [3,fe,sO,ic,lw,dw,bY,dq,ti,lG,fG,dm,dl,aD],p [bb,g,a0,r,o,j,K,q,f,ar,au,h,y,hB] [1,i5,31201917,231808236,qD,ij,hX,ah,68447039,37095587,-29927020,hT,hS,dw],p [bb,g,ao,b,K,q,aI,d,al,au,h,y,bP,x] [2,t1,2404332,62702904,sV,wG,9083938,sY,2703402,145462,731134,q2,14949476,tF],p [ap,g,l,b,q,f,ot,M,a8,aw,hI,ou,d6,yd] [6,73063926,386618499,614100774,aE,97416066,w6,346075187,227308760,454617220,256726411,w6,152216490,100475043],p [ap,g,l,b,q,f,ot,M,a8,aw,hI,ou,d6,fv] [6,73063926,386618499,614100774,aE,97416066,w6,346075187,227308760,454617220,zy,w6,152216490,100475043],p [ap,g,l,b,q,f,ot,M,a8,aw,hI,ou,B3,B4] [2,tm,179611663,204700258,be,jt,9471678,132271339,41943700,83887300,68662527,9471678,17247149,101477660],p [ap,g,o,b,q,f,ot,a8,aR,aw,d6,x,Bc,Ba] [7,85241247,190922652,716450903,35000000000,113652077,zh,-155322892,qM,359155046,177585905,512345879,zh,256847566],p [ag,g,r,ao,b,j,aI,f,d,hH,aB,a5,rP] [1,dp,3924378,sS,8918417,lz,243304,10005843251,gM,1631419,dc,370,i9],p [ag,g,i,l,b,j,f,d,aB,a5,bq,x,rQ] [1,dp,jg,7061765,14348763,q8,o9,gM,dc,370,hc,17797006,3468757],p [ag,g,i,l,b,q,aB,a5,a3,y5,jZ,a6,b9] [1,dp,jg,fO,ie,gM,dc,370,jq,hc,lz,hU,i9],p [ag,g,i,l,b,q,aB,a5,a3,y5,a6,ok,Gu] [1,dp,jg,fO,ie,gM,dc,370,jq,hc,hU,lz,fd],p [ag,g,l,b,j,q,aB,a5,M,AT,a3,a6,g8] [1,dp,5187042,8918417,lz,gM,dc,370,sS,i9,-7480001,hU,hc],p [ag,g,i,l,b,f,d,t,aB,a5,rR,Bd,ow] As,p [ag,g,i,l,b,f,d,t,aB,a5,bq,Bd,yl] At,p [ag,g,i,l,b,j,f,d,aB,a5,bq,rR,x] F7,p [ag,g,i,l,b,q,aB,a5,rR,a3,jZ,a6,ow] F8,p [ag,g,i,l,b,f,d,t,aB,a5,ym,Be,ow] As,p [ag,g,i,l,b,f,d,t,aB,a5,bq,Be,yl] At,p [ag,g,i,l,b,j,f,d,aB,a5,bq,ym,x] F7,p [ag,g,i,l,b,q,aB,a5,ym,a3,jZ,a6,ow] F8,p [ag,g,i,l,b,f,d,t,aB,a5,GA,Bf,ow] As,p [ag,g,i,l,b,f,d,t,aB,a5,bq,Bf,yl] At,p [ag,g,l,b,j,f,d,aB,a5,M,bq,GB,GC] [5,9808545,25935210,52072086,28941699,50021059160,25011789190,5894595,1850,10298114,7480001,19671729,21999673],p [ag,g,i,l,b,j,f,d,t,aB,a5,bq,GD] [1,dp,jg,7061765,14348763,q8,10022008838,gM,17797006,dc,370,hc,3468757],p [ag,i,r,h,b,f,d,aB,aO,a5,dX,a8,l7,GE] [2,14413490,14374432,3478028,5316,A3,hv,f7,i2,43280412,fO,-19678127,9023354,26864143],p [ag,g,a0,l,b,j,y7,fw,a8,x,l7,yn,aj,b8] [6,lD,16659578,43400138,70316314,26900228,hV,t0,6065826,42669292,5369993,27907916,12129432,30014147028],p [ag,g,a0,l,r,b,j,f,d,aB,a5,yn,GF] [1,dp,sS,1631419,3924378,8918417,lz,o9,gM,dc,370,hc,i9],p [ag,g,l,b,f,d,aB,a8,x,l7,yn,aj,iW,GG] [4,7846836,64800396,64811028,wN,wI,qc,7457434,100851928,10839963,7498892,14913388,7457434,50386906],p [ag,g,i,l,b,j,q,d,a5,x,l7,ou,GM] [6,lD,11248338,39356254,68294372,tr,wL,sN,2220,35589212,i9,t0,17798206],p [ag,g,i,l,r,b,j,q,d,fw,a5,a8,l7,yf] [2,i2,62924238,34415574,34305472,3825806,28579708,o9,hU,f7,54459856,-27229558,21402963,29587396],p [ag,r,o,j,f,d,aB,M,dX,fu,a8,l7,dE,ab] [2,54211870,7462750,13273830,A3,hv,f7,5816396,9565842,30031004,-9565842,15662927,-23055842,-3923418],p [ag,g,a0,l,b,y7,aB,fw,gc,a8,x,iX,aj,b8] [6,lD,15819838,15996066,tX,hV,hU,6569670,27068176,86766510,150270204,tj,65258096,30014147028]]
@[reducible] def c5:_L:=[p [a2,g,o,b,j,h,q,C,M,D,aK,oF,l5,ld,a3,a6,g8] [3,676086,9839897,tR,lB,63,aD,147,7199834,q6,12612579,sL,7917,875499,28190448,12069474,fR],p [a9,g,am,i,l,fr,b,j,h,f,d,t,O,C,af,BJ,av] [1,188332,328055,4480574,7263108,72106,11505369,4170406,20,10012058707,ah,4015656,sU,779694,4150817,253589,sU],p [a9,g,am,i,l,b,j,h,f,d,O,C,af,aY,ba,av,JK] [1,188332,328055,7256192,6167282,10921403,4754372,20,10013082427,ah,5552437,3798459,7510401,340819,253589,5552437,2775618],p [a9,am,i,l,b,j,h,f,d,t,O,aW,aY,ba,av,By,j2] [24,7873320,20173948,209604632,292908604,83309996,480,240252388384,Ai,215564524,40873692,4519968,31275855,6086136,40873692,87359828,116702775],p [a9,g,am,i,l,b,j,h,f,d,O,af,aY,ba,av,hL,JL] [2,h6,gq,14512384,12334564,21842806,9508744,40,20026164854,be,t2,15020802,2069447,gp,t2,6209109,5551236],p [a9,am,i,l,b,j,h,f,d,t,O,aW,aY,ba,av,JM,sl] [12,3936660,10086974,104802316,146454302,41654998,aQ,120126194192,aA,107782262,tf,2259984,4717949,3043068,tf,43679914,47431409],p [a9,g,am,i,l,b,j,h,f,d,O,af,aY,ba,av,oI,JN] [2,h6,gq,8961148,12334564,21842806,9508744,40,20026164854,be,t2,15020802,2069447,gp,t2,6209109,5551236],p [a9,am,i,l,b,j,h,f,d,t,O,aW,aY,ba,av,JO,sm] [12,3936660,53766888,104802316,146454302,41654998,aQ,120126194192,aA,107782262,tf,2259984,4717949,3043068,tf,43679914,47431409],p [a9,g,am,i,l,b,j,h,f,d,t,O,af,aY,ba,av,sn] [10,lv,i1,im,ip,iu,fh,200,iE,iD,il,gD,tz,he,hY,gD,513747],p [a9,am,i,l,b,j,h,f,d,t,O,aW,C,aY,ba,av,l4] [10,i1,im,ip,iu,fh,200,iE,iD,il,gD,lv,44193661,he,hY,gD,43679914],p [a9,g,i,l,b,j,h,f,d,t,a4,bw,D,y,xT,BN,dC] [6,db,jr,20342778,76633292,hi,aU,Af,aE,77734118,29131485,56174486,2623616,bG,ds,bE,ds],p [a9,g,i,l,b,j,h,f,d,t,a4,bw,D,xV,AR,BP,dC] [6,db,jr,20342778,76633292,hi,aU,Af,aE,77734118,24283552,56174486,2623616,ds,bG,bE,ds],p [a9,g,i,l,b,j,h,f,d,t,a4,bw,D,rI,xX,gk,dC] [6,db,jr,20342778,76633292,hi,aU,Af,aE,77734118,15498959,56174486,2623616,bG,17467001,bE,ds],p [a9,i,l,b,j,h,f,d,t,bo,a4,b2,g9,rI,rM,BS,dC] [3,13441722,22417884,38972550,fL,60,30002337609,aD,13062261,q0,1863420,655904,12902399,lu,2847441,ls,3266466],p [a9,g,r,o,j,h,f,d,C,af,M,a7,fu,w,xZ,y,BT] [6,db,91844286,5432634,17052014,aU,59978550696,aE,2298210,55435798,11617874,38501318,75894604,-38501318,19721891,bG,bE],p [a9,g,am,l,b,j,h,f,d,t,M,w,aK,gU,dB,JP,j2] [9,1694988,2952495,106800987,114949938,26132037,180,90066446394,45000000000,98620350,17980827,-19435331,-6520405,983856,2282301,ds,13077464],p [a9,g,am,i,l,b,j,h,f,d,t,O,af,w,gU,dB,hL] [10,lv,i1,im,ip,iu,fh,200,iE,iD,il,gD,tz,lq,he,hY,585853],p [a9,g,am,i,l,b,h,f,d,O,C,af,a7,w,gU,dB,JQ] [18,3389976,5904990,102085224,82484844,82480326,360,180064326294,90000000000,42891402,29352433,139914778,99841812,-102307646,25756581,4564602,40425568],p [a9,g,i,l,b,j,h,f,d,t,O,C,af,w,y0,y,aP] [10,lv,im,ip,iu,fh,200,iE,iD,il,gD,3902456,tz,lq,he,i1,hY],p [a9,g,am,i,l,b,j,h,f,d,t,O,C,af,w,op,l1] [10,lv,i1,im,ip,iu,fh,200,iE,iD,il,gD,657959,tz,lq,he,hY],p [a9,g,l,S,b,h,q,d,C,ac,w,aK,gV,y,gb,dh,x] [18,3389976,87315088,38061158,282163950,360,89967826044,32173956,397488,57101524,145017818,126330054,-24164325,5904990,4564602,11774404,430484246],p [a9,g,i,l,b,h,q,C,w,V,aK,gV,y,gb,a3,bd,a6] [6,db,jr,52063672,dL,aU,aE,132496,lA,fh,hk,sI,bG,bE,yX,lA,jo],p [a9,g,i,l,S,b,h,q,d,C,ac,w,aK,gV,y,gb,x] [6,db,5887202,31067430,hh,dL,aU,wJ,hh,132496,20996242,52264074,hk,sI,bG,bE,zg],p [a9,g,l,b,h,q,d,C,M,ac,w,aK,gV,y,gb,gl,gf] [6,db,55463427,dL,aU,wJ,hh,132496,117136351,31720894,73713378,hk,sI,bG,bE,jo,30283199],p [a9,g,am,l,S,b,h,q,d,C,ac,w,aK,ga,hM,dh,x] [18,3389976,5904990,87315088,38061158,282163950,360,89967826044,32173956,398415,57101524,145017818,126330054,24164325,4564602,11774404,430484246],p [a9,g,am,i,l,b,h,q,C,w,V,aK,ga,hM,a3,bd,a6] [6,db,bG,jr,52063672,dL,aU,aE,132805,lA,fh,hk,fL,bE,yX,lA,jo],p [a9,g,am,i,l,S,b,h,q,d,C,ac,w,aK,ga,hM,x] [6,db,bG,5887202,31067430,hh,dL,aU,wJ,hh,132805,20996242,52264074,hk,fL,bE,zg],p [a9,g,am,l,b,h,q,d,C,M,ac,w,aK,ga,hM,gl,gf] [6,db,bG,55463427,dL,aU,wJ,hh,132805,117136351,31720894,73713378,hk,fL,bE,jo,30283199],p [a9,am,i,l,b,j,h,f,d,t,O,C,w,bl,ab,aP,BU] [10,i1,im,ip,iu,fh,200,iE,iD,il,gD,8327055,lq,yW,-1883320,hY,he],p [a9,i,l,b,j,h,f,d,t,O,C,w,bl,ab,aP,BV,y] [10,im,ip,iu,fh,200,iE,iD,il,gD,4035988,lq,yW,-1883320,hY,he,i1],p [a9,am,i,l,S,b,h,f,d,C,ac,w,bl,ab,aP,f3,x] [6,bG,5887202,31067430,hh,dL,aU,59978550696,aE,109541,20996242,52264074,40980026,-1129992,bE,fL,zg],p [a9,am,i,l,b,h,q,w,V,bl,ab,aP,a3,bd,a6,JY,sl] [3,lu,45660822,36771536,47027325,60,aD,-234055,10256542,9750313,-564996,ls,32683607,15875495,hh,16109550,22767092]]
@[reducible] def c6:_L:=[p [F,g,i,o,b,j,f,d,t,a4,bw,D,yO,yP,xT,BN,dC] [3,qn,zT,zm,r3,jF,zJ,fk,zk,550751925,zQ,gF,qw,q1,328707113,qr,qR],p [F,g,i,o,b,j,f,d,t,a4,bw,D,xV,KU,y,BP,dC] [3,qn,zT,zm,r3,jF,zJ,fk,zk,459656323,zQ,gF,qR,qw,q1,qr,qR],p [F,g,i,o,b,j,f,d,t,a4,bw,D,yO,yP,xX,gk,dC] [3,qn,zT,zm,r3,jF,zJ,fk,zk,287484725,zQ,gF,qw,q1,328707113,qr,qR],p [F,i,l,b,j,aI,f,d,bo,a4,D,g9,yO,yP,rM,BS,dC] [3,1098048609,293277769,r3,jF,302588805,490533756,fk,qn,65731560,gF,185905267,qw,q1,106953948,qr,125682606],p [F,g,aH,i,r,o,j,f,d,C,af,a7,fu,w,xZ,h,BT] [12,bv,b4,2649361276,14015823684,3715307324,1315311404,o2,bh,184702302,4236034060,2953188380,5887630492,-2953188380,1516167293,b6,b5],p [F,g,an,aH,i,r,S,b,f,d,C,af,a7,w,gU,dB,KW] [2,qj,qq,oZ,946449368,478316952,142835294,wo,lS,hs,376673805,810895512,zA,-544642981,97890077,qm,lU],p [F,g,an,aH,i,r,o,S,f,d,af,a7,w,gU,dB,hL,KY] [2,qj,qq,oZ,1746448008,1678314912,wo,542834614,lS,hs,2010893472,qY,-1144641961,197889907,qm,1276672275,1414497079],p [F,g,an,aH,i,r,S,b,f,d,af,a7,w,gU,dB,oI,KZ] [2,qj,qq,oZ,531950589,478316952,142835294,wo,lS,hs,810895512,zA,-544642981,97890077,qm,376673805,lU],p [F,g,an,aH,i,l,b,j,f,d,a7,w,aK,gU,dB,M0,sm] [2,qj,qq,oZ,747853009,239158476,735480978,96323182,lS,hs,185905267,-185905267,-93420084,38100458,qm,183397411,161432766],p [F,g,an,aH,i,r,U,b,j,f,d,af,a7,w,gU,dB,sn] [20,fW,dO,dJ,o8,fZ,dz,ra,lP,g0,bn,o4,b7,hR,d2,dN,36249039],p [F,g,i,l,r,b,j,f,d,C,af,a7,w,y0,h,am,aP] [20,fW,o8,dz,fZ,5887630492,lP,g0,bn,309731088,o4,b7,hR,d2,dO,dJ,dN],p [F,g,an,i,r,o,S,f,d,C,af,a7,w,op,y,l1,M1] [2,qj,qq,1746448008,1678314912,wo,542834614,lS,hs,994418605,2010893472,qY,-1144641961,197889907,oZ,qm,1414497079],p [F,g,an,i,r,U,b,f,d,af,a7,w,op,y,l1,hL,M3] [4,gA,fU,1206736472,385292728,zt,1371339816,qZ,bN,764779260,660780080,-660780080,124362507,fH,fT,88916061,114821088],p [F,g,an,i,r,U,b,j,f,d,af,a7,w,op,y,l1,oI] [20,fW,dO,o8,fZ,dz,ra,lP,g0,bn,o4,b7,hR,d2,dJ,dN,42706497],p [F,g,aH,i,l,b,t,O,C,ac,w,V,aK,gV,h,gb,b8] [60,436183980,13690620,23426791388,3577107768,36108440820,6065531724,707951052,155102830,4585956892,13049919624,r9,16107725180,-3090412995,zO,zF,A2],p [F,g,aH,i,r,S,b,q,d,C,w,V,aK,gV,h,gb,dh] [12,bv,b4,zX,zR,lW,dQ,gL,fY,31020566,r1,zU,o5,-618082599,b6,b5,wy],p [F,g,aH,i,l,S,b,q,d,ac,w,aK,gV,h,gb,x,Ma] [8,58157864,1825416,2646156195,40892467,530448709,4814458776,qZ,qX,1057856343,2643120320,2168377068,-412055066,108101328,75075624,4515655184,31020566],p [F,g,aH,o,b,q,d,C,M,ac,w,aK,gV,h,gb,gl,gf] [12,bv,b4,2518356528,dQ,gL,fY,31020566,2803546052,zY,A1,o5,-618082599,b6,b5,r6,1451580196],p [F,g,an,aH,i,l,b,t,O,C,ac,w,V,aK,ga,hM,b8] [60,436183980,zO,13690620,23426791388,3577107768,36108440820,6065531724,707951052,182487145,4585956892,13049919624,r9,16107725180,3090412995,zF,A2],p [F,g,an,aH,i,r,S,b,q,d,C,w,V,aK,ga,hM,dh] [12,bv,b6,b4,zX,zR,lW,dQ,gL,fY,36497429,r1,zU,o5,fX,b5,wy],p [F,g,an,aH,i,l,S,b,q,d,C,ac,w,aK,ga,hM,x] [12,bv,b6,b4,A0,38073276,fY,dQ,gL,fY,36497429,wx,wD,o5,fX,b5,r9],p [F,g,an,aH,o,b,q,d,C,M,ac,w,aK,ga,hM,gl,gf] [12,bv,b6,b4,2518356528,dQ,gL,fY,36497429,2803546052,zY,A1,o5,fX,b5,r6,1451580196],p [F,g,an,aH,i,l,b,f,d,C,ac,w,V,aR,aK,ba,AS] [12,bv,b6,b4,4826948488,lW,dQ,o2,bh,204126284,664613732,1993841196,1693370694,55493718,o5,b5,fX],p [F,an,aH,i,r,U,b,j,f,d,C,a7,w,bl,ab,aP,BU] [20,dO,dJ,o8,fZ,dz,ra,lP,g0,bn,638663365,b7,hR,sC,yS,dN,d2],p [F,aH,i,r,U,b,j,f,d,C,a7,w,bl,ab,aP,BV,h] [20,dJ,o8,fZ,dz,ra,lP,g0,bn,344514694,b7,hR,sC,yS,dN,d2,dO],p [F,an,aH,i,l,S,b,O,C,ac,w,bl,ab,aP,f3,x,b8] [12,b6,b4,A0,38073276,wi,dQ,qX,qp,wx,wD,o3,lp,b5,fX,6227523784,bh],p [F,an,aH,S,b,q,d,ac,w,bl,ab,aP,f3,x,dh,Mc,j2] [28,378354648,6388956,1999694116,16850605716,2289157528,1910856472,1035894772,5179455660,9909246008,-203552524,262764684,1442192731,11733327684,4071465460,3893790172,5133798587],p [F,an,aH,l,b,q,d,ac,w,bl,ab,aP,f3,x,dh,DB,sl] [28,378354648,6388956,1999694116,16850605716,2289157528,1910856472,1321565360,6607808600,11623269536,-203552524,262764684,1442192731,13161680624,r8,6464825464,8561845643],p [F,an,aH,i,r,S,b,q,d,w,V,bl,ab,aP,f3,dh,oI] [12,b6,b4,zX,zR,lW,dQ,gL,fY,r1,zU,o3,lp,b5,fX,wy,qp],p [F,an,aH,i,l,b,q,d,ac,w,bl,ab,aP,x,DC,j2,Mn] [1,jm,j9,425424969,277445180,qY,81755626,68244874,41454169,124362507,214833830,-7269733,jk,zG,qP,471790039,136489748],p [F,an,aH,i,l,b,q,d,ac,w,bl,ab,aP,f3,x,DB,sl] [12,b6,b4,r8,lW,dQ,gL,fY,fl,wD,4226226224,lp,b5,fX,r9,r6,2159012407],p [F,an,aH,i,b,q,d,ac,w,bl,ab,aP,f3,x,fv,Mr,sm] [4,fU,fH,1635442774,hu,lS,wi,622506384,1867519152,1772714736,-29078932,fT,qP,2387971794,130144202,qX,1447616125]]
@[reducible] def c7:_L:=[p [ae,g,i,l,b,j,h,f,d,t,O,a5,w,DX,y,aZ] [20,i6,ho,lN,lQ,gI,b0,hw,ai,hn,dv,tS,sH,lF,i8,hb],p [ae,g,ad,i,l,b,h,f,d,O,a5,a7,w,oO,oP,yu] [12,f9,bW,68296204,55141792,55138780,aQ,120043339884,aA,28898060,148742460,66485260,-95383320,17620655,bV,80927084],p [ae,g,ad,l,b,h,q,M,w,aj,oO,oP,oz,a3,bd,a6] [4,fI,h8,zd,gG,80,ak,65881612,dt,83389700,-5207325,h7,gI,32398088,dt,ta],p [ae,g,i,l,S,b,h,O,ac,w,aj,f4,y,dk,x,b8] [12,f9,11937844,62362704,lx,gK,aQ,ta,tA,w1,qF,yY,bW,bV,280387668,aA],p [ae,g,b,h,q,d,w,aj,f4,y,dk,x,oQ,dh,Bj,ox] [1,266636,15675775,20,4998193571,1806429,19026174,41554363,-8646742,327461,243580,16731912,11188161,7838013,29379643,22639032],p [ae,g,l,S,b,h,q,d,w,aj,f4,y,dk,x,dh,fx] [16,4266176,179010576,46854324,250812400,320,79971097136,28902864,-10951404,34129432,7623641,5239376,3897280,357215880,35902920,113811764],p [ae,g,i,l,S,b,h,q,d,a5,w,f4,y,dk,x,fx] [4,fI,17951460,tJ,lx,gG,80,19992774284,lx,443372,-7225716,5271809,h8,h7,tZ,tA],p [ae,g,a0,b,h,q,d,M,ac,w,aj,f4,y,dk,x,gl] [12,f9,50424860,gK,aQ,Ad,21677148,2668740,63593684,147426756,qF,yY,bW,bV,292170360,qy],p [ae,g,l,b,h,q,M,w,aj,f4,y,dk,a3,bd,a6,hJ] [4,fI,zd,gG,80,ak,65881612,dt,83389700,-5207325,h8,h7,32398088,dt,ta,gI],p [ae,g,ad,b,h,q,d,w,aj,gm,go,oQ,dh,x,Mx,ox] [1,266636,327461,15675775,20,4998193571,1806429,19026174,41554363,8646742,243580,11188161,7838013,16731912,29379643,22639032],p [ae,g,ad,l,S,b,h,q,d,w,aj,DZ,go,dh,x,F0] [16,4266176,5239376,179010576,46854324,250812400,320,79971097136,28902864,-10951404,34129432,7623641,3897280,35902920,357215880,113811764],p [ae,g,ad,l,b,h,q,M,w,aj,gm,go,a3,bd,a6,hJ] [4,fI,h8,zd,gG,80,ak,65881612,dt,83389700,5207325,h7,32398088,dt,ta,gI],p [ae,g,ad,i,l,S,b,h,q,d,a5,w,DZ,go,x,F0] [4,fI,h8,17951460,tJ,lx,gG,80,19992774284,lx,443372,-7225716,5271809,h7,tZ,tA],p [ae,g,ad,a0,b,h,q,d,M,ac,w,aj,gm,go,gl,x] [12,f9,bW,50424860,gK,aQ,Ad,21677148,2668740,63593684,147426756,qF,fN,bV,qy,292170360],p [ae,ad,i,l,b,j,h,f,d,t,O,w,dE,ab,aZ,yQ] [20,i8,ho,lN,lQ,gI,b0,hw,ai,hn,dv,sH,-91382652,-5332720,hb,lF],p [ae,i,l,b,j,h,f,d,t,O,w,dE,ab,aZ,yR,y] [20,ho,lN,lQ,gI,b0,hw,ai,hn,dv,sH,-91382652,-5332720,hb,lF,i8],p [ae,ad,i,l,S,b,h,f,d,ac,w,dE,ab,aZ,sB,x] [12,bW,11937844,62362704,21677148,gK,aQ,Ah,aA,tA,w1,79303324,-3199632,bV,fN,294839100],p [ae,ad,i,l,b,h,q,w,V,dE,ab,aZ,sB,a3,bd,a6] [12,bW,tH,104279240,gK,aQ,aA,20239388,gI,79303324,-3199632,bV,fN,-40493188,20239388,qy],p [ae,ad,i,l,b,j,h,f,d,t,O,w,dF,aX,aZ,F2] [60,19647660,269271900,437563128,689047284,251499216,1200,600719697852,Aq,234063288,234135348,-234135348,-268815236,i6,14614800,47639733],p [ae,l,S,b,j,h,f,d,w,V,dF,aX,aZ,y,x,F3] [6,55908025,1733876,tP,fN,aU,Ad,aE,-1733876,6904181,16477794,533272,q7,q9,57314926,tq],p [ae,l,b,h,q,M,w,dF,aX,aZ,lo,y,a3,bd,a6,yv] [12,385757148,gK,aQ,aA,197644836,w1,248036012,fI,bV,yY,bW,97194264,w1,qy,251499216],p [ae,ad,i,l,b,j,h,f,d,t,a7,w,V,F5,s2,aZ] [6,q9,16217584,46932295,67723069,4912369,aU,59999734858,aE,21412006,10709606,-10709606,lF,407122,sP,q7],p [aa,ad,i,o,S,b,j,h,f,d,O,aO,a5,l0,sx,av] [20,fK,jz,fj,tK,jI,it,b0,wS,ai,fg,i7,z6,211531,fb,fV],p [aa,ad,i,o,S,b,j,h,f,d,aO,h3,fD,av,ME,x] [6,2088066,5492687,37132100,11719161,169332239,26465833,aU,Ac,aE,1622250,2907881,1856514,11719161,27251203,40801434],p [aa,ad,i,o,b,j,h,q,aO,a5,h3,fD,av,a3,bd,a6] [20,fK,jz,fj,jI,it,b0,ai,i7,z6,ig,fb,fV,fg,fE,tQ],p [aa,g,i,o,b,j,h,f,d,t,a5,b2,y,DK,sz,bm] [6,1622250,32743890,78011839,175148001,tg,aU,59991323551,aE,15547243,68505704,hW,2088066,fS,1856514,fS],p [aa,g,i,o,b,j,h,f,d,t,a5,b2,DM,hQ,sA,bm] F9,p [aa,g,i,o,b,j,h,f,d,t,a5,b2,DO,hQ,gn,bm] F9,p [aa,i,o,b,j,h,aI,f,d,aO,D,g9,DR,lm,DS,bm] [3,12869119,22317271,tU,lC,60,3502826,29987888154,aD,q3,hW,12231135,q5,3596055,q4,3828804],p [aa,g,r,o,j,h,f,d,a5,M,a7,fu,w,sv,y,DU] [12,i0,1070296944,377037408,98233792,aQ,119951552616,aA,243241208,81193396,146681176,lV,-146681176,101807413,ha,h9],p [aa,g,ad,i,o,b,j,h,f,d,t,a5,a7,w,DV,DW] [20,i7,fK,ql,fj,lV,lE,b0,Ao,ai,fg,w0,fV,fE,ig,fb],p [aa,g,i,o,b,j,h,f,d,t,a5,a7,w,DX,y,aZ] [20,i7,ql,fj,lV,lE,b0,Ao,ai,fg,w0,fV,fE,ig,fK,fb]]
@[reducible] def c8:_L:=[p [az,g,i,o,S,b,j,h,f,d,O,C,af,D,hD,rF,hE,dV] [5,22289120,29468100,40035521,13982672,ze,qo,10698760,Ab,A5,12076172,7979032,18059963,gv,1827835,4686876,1783110,sZ],p [az,g,i,o,S,b,j,h,f,d,O,C,af,D,rG,xU,l1,dV] [5,22289120,29468100,40035521,13982672,ze,qo,10698760,Ab,A5,12076172,8686211,18059963,gv,sZ,1827835,1783110,sZ],p [az,g,i,o,S,b,j,h,f,d,O,C,af,D,hD,rH,FG,dV] [5,22289120,29468100,40035521,13982672,ze,qo,10698760,Ab,A5,12076172,14653270,18059963,gv,1827835,4686876,1783110,sZ],p [az,i,o,S,b,j,h,aI,f,d,O,aW,C,D,hD,l4,FI,dV] [1,4399412,7409421,106960,26970891,4380561,hX,1494208,10006880717,ah,4208284,i5,6303655,1359115,hT,6276767,hS,1078811],p [az,aG,i,o,b,h,f,d,O,y1,oq,aJ,a7,w,V,y2,y3,FQ] [6,2193402,13155699,46085827,zf,12838512,59967916647,aE,793819,443580,443580,120305726,jp,-23443420,gv,6017570,26746944,jh],p [a2,g,aG,aS,i,o,d7,fr,b,j,h,f,d,dG,aJ,dg,IH,f1] [1,j8,jb,2639,5139019,8698136,4152197,13201,26333134,5018318,21,9997082465,ah,368541,937552,4837283,ja,4520738],p [a2,aG,i,o,d7,b,j,h,f,d,aJ,fy,f2,f1,bp,x,gh,ab] [20,dr,hq,de,dx,ht,hp,d9,199919536840,ai,107331177,fP,dd,dx,da,bX,sG,-4507240],p [a2,aG,i,o,d7,b,j,h,f,d,aJ,fy,f2,f1,bp,x,s8,aX] [60,23547420,308341140,521729748,271402692,1579671216,301415904,1260,599758610520,Aq,612547335,52490337,17509980,271402692,158340,21003576,-299568284,dI],p [a2,aG,i,o,d7,b,j,h,f,d,aJ,fy,f2,f1,bp,x,y2,y3] [20,dr,hq,de,dx,ht,hp,d9,199919536840,ai,310048193,fP,dd,dx,da,bX,ir,dI],p [a2,aG,i,o,b,j,h,q,gi,fy,f2,f1,bp,oE,a3,yx,a6,By] [24,9418968,21977948,168148496,652140188,100294660,504,Ai,5408688,36199911,7003992,tD,63336,135075471,130031640,-47745972,96555792,qK],p [a2,aG,i,o,d7,b,j,h,f,d,gi,fy,f2,f1,bp,IP,IQ,x] [24,9418968,21977948,168148496,tD,652140188,100294660,504,239903444208,Ai,5408688,36199911,7003992,tD,63336,qK,135075471,130031640],p [a2,aG,i,o,b,j,h,q,gi,dg,fy,f2,f1,bp,yy,a3,yx,a6] [20,dr,hq,de,ht,hp,d9,ai,dI,qK,fP,dd,dx,da,1465429,bX,h5,80463160],p [a2,aG,i,o,b,j,h,f,d,dG,gi,dg,fy,f2,f1,bp,IS,IT] [6,ji,16923052,46608550,160749334,27359378,126,60032241948,aE,18793632,jd,13714278,7335693,jf,18793632,j7,13911062,18340305],p [a2,g,aG,i,r,o,d7,j,h,f,d,dg,fy,f2,f1,bp,IU,IV] [4,f5,bF,20556076,630468248,245404812,70749220,aV,84,rb,ak,124681668,-9664571,bB,70749220,bA,118768427,263278536],p [a2,aG,i,o,b,j,h,f,d,dG,gi,dg,fy,f2,f1,bp,IW,IX] [13,5101941,66807247,96348171,350608734,56960142,273,130111590740,65000000000,54630598,2929706,57536393,12416236,3793829,54630598,34307,20866593,8437438],p [a2,g,aG,i,o,d7,b,j,h,f,d,dG,dg,fy,f2,f1,bp,IY] [20,dI,dr,hq,de,iq,ht,hp,d9,iF,ai,bX,ir,fP,dd,dx,da,1465429],p [a2,aG,aS,i,o,d7,b,j,h,f,d,dG,gi,aJ,fy,f2,f1,BA] [20,dr,da,hq,de,iq,ht,hp,d9,iF,ai,bX,dI,102718377,fP,dd,dx,qK],p [a2,g,i,o,b,j,h,f,d,t,C,af,D,hD,yA,rF,J8,sd] [6,jd,30834114,79313244,wd,th,126,Ae,aE,11147114,33854691,65242406,2902622,ji,j7,20246315,jf,fR],p [a2,g,i,o,b,j,h,f,d,t,C,af,D,rG,xU,bp,Jc,sd] [6,jd,30834114,79313244,wd,th,126,Ae,aE,11147114,28220104,65242406,2902622,fR,ji,j7,jf,fR],p [a2,g,i,b,j,h,f,d,t,C,af,M,D,hD,yA,rH,ld,sd] [6,jd,110147358,wd,th,126,Ae,aE,11147114,17876033,65242406,79313244,2902622,ji,j7,20246315,jf,fR],p [a2,i,b,j,h,aI,f,d,aW,C,M,D,g9,hD,yA,l4,Jh,sd] [3,35370476,tR,lB,63,4709882,29987930526,aD,676086,2125506,24663301,q6,10283439,sL,7917,3310647,875499,3811785],p [a2,g,aS,r,o,j,h,f,d,aJ,dg,M,gj,fu,aT,Ji,y,Jj] [12,sR,31668,1042414104,373387344,93220544,252,119951722104,aA,5533326,232546564,79830212,141498440,qU,-141498440,97715969,qb,qa],p [a2,g,aG,aS,o,b,j,h,f,d,t,M,aT,hK,sf,sg,Jk,oE] [36,8113032,14128452,95004,118078764,1002083268,126569004,756,360193451688,An,338285376,86398008,h5,-29584180,4353933,10505988,dx,60832007],p [a2,g,aG,aS,i,o,b,j,h,f,d,dG,dg,gj,aT,sf,sg,yy] [20,dI,dr,da,19314008,de,443090700,17005596,d9,iF,ai,bX,ir,iq,h5,fP,dd,1386271],p [a2,g,aG,aS,o,b,j,h,f,d,M,aT,hK,sf,sg,x,Jl,oE] [36,8113032,14128452,95004,118078764,1002083268,126569004,756,359855166312,An,86398008,h5,-29584180,4353933,10505988,338285376,dx,60832007],p [a2,g,aG,aS,i,r,o,b,h,f,d,aJ,dg,gj,aT,sf,sg,Jo] [6,jd,ji,j7,6695166,6903606,55174296,124824210,126,wO,aE,2166652,33057142,31642251,-29141150,5999364,jf,2501101],p [a2,g,i,o,b,j,h,f,d,dG,aJ,dg,gj,aT,Jr,y,sb,d8] [20,dI,19314008,de,443090700,17005596,d9,iF,ai,bX,9301392,ir,iq,h5,fP,dr,da,dd],p [a2,g,aG,i,o,b,j,h,f,d,t,aJ,dg,gj,aT,Js,bp,Jt] [20,dI,dr,t4,de,qU,qi,d9,wR,ai,bX,1518233,ir,dx,h5,fP,da,dd],p [a2,g,aS,i,o,b,h,t,dG,aJ,fz,aT,V,hK,sh,y,si,b8] [36,8113032,95004,106027348,331732004,1128652272,756,142775004,686228,3436290,78977336,236245780,143461232,307933164,-58930569,14128452,10505988,An],p [a2,g,aS,i,r,o,b,h,q,d,aJ,aT,V,hK,sh,y,si,sj] [4,f5,bA,29255088,1991620,19384840,aV,84,iC,ia,381810,qh,24791644,tw,oU,bF,bB,qh],p [a2,g,aS,i,d7,b,h,q,d,aJ,fz,aT,hK,sh,y,si,fv,x] [4,f5,bA,71054518,ia,aV,84,iC,ia,381810,16745328,hl,tw,oU,bF,bB,22414590,138974386],p [a2,g,aS,o,b,h,q,d,aJ,M,fz,aT,hK,sh,y,si,BC,gf] [12,sR,31668,98328116,qS,252,wO,24138948,1145430,203759604,74374932,174846900,102644388,-19643523,qb,qa,48277896,47591668]]
@[reducible] def c9:_L:=[p [b9,B9,gd,h0,bc,Gi,Gj] [19,8,2,3,3,6,12],p [b9,yq,gd,bc,h0,s1,Bm] [19,8,2,3,3,12,6],p [b9,Bn,bc,yr,h0,Bo,I4] [19,2,5,8,5,8,10],p [U,Im,yt,Bs,In,Io,Ip] [1,1,4,-2,1,1,3],p [b9,l,h1,dZ,iY,Bt] [2,1,1,-3,1,1],p [rU,h1,dZ,iY,Bu] [1,1,-5,1,1],p [b9,l,h1,Bt,dZ,iY] [2,1,1,1,-3,1],p [U,K2,K3,K4,K5] [4,4,4,1,4],p [r,U,dW,K7,Bm,j4,rP] [7,1,1,3,1,3,2],p [U,K9,Ka,gY,Kb,dD,Kc] [6,1,6,6,-7,5,11],p [rV,B9,yB,Kt,Ku,iY,rW] [10,12,-6,1,10,-6,2],p [rU,h1,Bu,dZ,iY] [1,1,1,-5,1],p [b9,U,bS,f,gd,MA,MB] [5,3,3,3,1,-4,6],p [b9,U,bS,f,yq,gd,MF] [5,3,3,3,4,1,6]]
@[reducible] def c10:_L:=[p [az,g,am,i,o,S,b,j,h,f,d,O,C,af,l0,FD,av] [20,qH,qg,117872400,qL,55930688,533440988,qJ,qx,200030031364,ai,48304688,22133872,qE,gv,qf,w2],p [az,g,am,i,S,b,j,h,f,d,O,C,af,M,FE,dB,av] [20,qH,qg,278014484,55930688,533440988,qJ,qx,200030031364,ai,48304688,12349881,qE,qL,gv,qf,w2],p [az,g,i,o,b,j,h,f,d,t,a4,bw,D,y,xT,FF,dC] [3,fe,tc,ty,dw,bY,dq,wK,aD,t6,16513899,31683053,fG,dm,ib,dl,ib],p [az,g,i,o,b,j,h,f,d,t,a4,bw,D,xV,AR,xW,dC] [3,fe,tc,ty,dw,bY,dq,wK,aD,t6,7817611,31683053,fG,ib,dm,dl,ib],p [az,g,i,o,b,j,h,f,d,t,a4,bw,D,rI,xX,FH,dC] [3,fe,tc,ty,dw,bY,dq,wK,aD,t6,2277251,31683053,fG,dm,11932721,dl,ib],p [az,i,o,b,j,h,f,d,t,bo,a4,D,rI,rM,iU,dC,FJ] [3,tc,ty,dw,bY,dq,wK,aD,t6,fe,2812490,fG,dm,5884569,dl,ib,9792989],p [az,i,o,b,j,h,aI,f,d,a4,D,g9,rM,iU,ft,on,ab] [3,10880174,ic,dw,bY,dq,lw,29982767595,aD,7489674,fG,lG,5884569,dl,dm,jh,-13373472],p [az,ao,b,h,f,d,oj,bo,a4,M,b2,iU,dC,ft,oo,x,l3] [3,14377373,94054356,dq,30004973616,aD,jp,fe,771,26703678,1424432,dl,jh,dm,-5884569,55018441,44384538],p [az,b,j,h,aI,f,d,bo,a4,D,iU,ft,on,oo,x,hF,g7] [2,qD,jc,sV,26437746,wH,be,t1,514,-12100612,q2,731134,f6,-3923046,tF,ic,14650506],p [az,i,r,o,b,j,h,f,d,bo,a4,D,iU,ft,on,oo,iT] [1,5893620,13220072,13218873,24066165,7285287,hX,wG,ah,i5,257,gs,hS,hT,q2,-1961523,ib],p [az,o,b,j,h,q,bo,a4,M,D,iU,ft,on,oo,a3,a6,g8] [3,5219791,dw,bY,dq,aD,fe,771,8377984,fG,dl,dm,jh,-5884569,38516316,17232405,26058844],p [az,i,o,b,j,h,aI,f,d,bo,a4,D,g9,iU,ft,on,FN] [3,10880174,ic,dw,bY,dq,lw,29982767595,aD,7488903,11769909,fG,lG,dl,dm,jh,5884569],p [az,g,r,o,j,h,f,d,C,af,M,a7,fu,w,xZ,y,dB] [12,io,1001110656,361790832,79452728,ii,wQ,aA,5926338,215026156,77658908,148382348,429205612,-148382348,91711517,i4,i3],p [az,g,am,i,o,b,h,f,d,t,O,C,af,a7,w,gU,l1] [20,qH,qg,24284348,qL,zD,qx,Ap,ai,37657364,10647324,35576539,qE,qJ,yT,gv,qf],p [az,g,i,o,b,h,f,d,t,O,C,af,a7,w,y0,y,l5] [20,qH,24284348,qL,zD,qx,Ap,ai,37657364,10647324,54501208,qE,qJ,yT,gv,qg,qf],p [az,g,am,i,o,b,h,f,d,t,O,C,af,a7,w,op,hE] [20,qH,qg,24284348,qL,zD,qx,Ap,ai,37657364,10647324,1743677,qE,qJ,yT,gv,qf],p [az,g,i,r,o,b,h,f,d,C,ac,w,V,aK,gV,y,dB] [12,io,58394224,15735948,89696856,qS,ii,wQ,aA,1162370,t5,36987648,tL,z5,-22206021,i4,i3],p [az,g,am,i,r,o,b,h,f,d,C,ac,w,V,aK,ga,dB] [12,io,i4,58394224,15735948,89696856,qS,ii,wQ,aA,18981587,t5,36987648,tL,z5,jp,i3],p [az,g,am,i,r,o,b,h,f,d,C,ac,w,V,aK,dB,AS] [12,io,i4,58394224,15735948,89696856,qS,ii,wQ,aA,41187608,t5,36987648,tL,z5,i3,jp],p [az,am,i,o,b,h,f,d,O,C,ac,a7,w,V,bl,ab,gb] [6,2193402,13081769,46159757,zf,12838512,59969469177,aE,1311329,54776698,73930,jp,-23295560,9636131,-32764514,-26746944,jh],p [az,am,i,o,S,b,h,f,d,O,aW,C,a7,w,V,iV,gb] [6,2193402,13155699,46085827,443580,zf,12838512,59967916647,aE,793819,26746944,60794268,jp,-23443420,gv,-32764514,jh],p [a2,g,am,hE,i,o,fr,b,j,h,f,d,t,C,af,IG,bQ] [1,j8,jb,2639,5139019,13218874,9054677,30853872,497580,21,10009907597,ah,13930755,937552,4837283,ja,4520738],p [a2,g,am,hE,i,o,b,j,h,f,d,t,C,af,aY,yw,bQ] [12,sR,qb,31668,61668228,158626488,334027756,hl,252,119974016332,aA,22294228,82236729,130484812,q6,qa,dx],p [a2,g,am,o,b,j,h,f,d,M,aY,yw,bp,IK,j2,x,aK] [6,jd,ji,19679794,wd,th,126,wO,aE,14399668,12034101,jf,j7,45233782,60625977,56380896,25225158],p [a2,hE,i,o,b,j,h,f,d,t,aW,C,aN,sa,J2,BB,y] [12,31668,18946636,68158924,334027756,hl,252,120064483896,aA,112761792,sR,5533326,tD,42721592,9054677,qa,qb],p [a2,am,hE,i,l,b,h,f,d,t,aW,C,aN,sa,br,BB,J3] [4,bF,bA,20378768,jj,aV,84,Aa,ak,jB,f5,10324451,15915324,177308,hl,bB,10049837],p [a2,am,hE,i,l,b,h,f,d,t,aW,C,aN,sa,br,J4,J5] [4,bF,bA,20378768,jj,aV,84,Aa,ak,jB,f5,25754797,15915324,177308,hl,fc,bB],p [a2,am,hE,i,l,b,h,f,d,t,aW,C,aN,sa,br,ga,yw] [4,bF,bA,20378768,jj,aV,84,Aa,ak,jB,f5,29511823,15915324,177308,hl,fc,bB],p [a2,g,ao,b,h,f,d,oj,C,M,b2,aK,oF,l5,ld,x,l3] [1,j8,5356350,ij,21,10002524683,ah,fc,49,9195716,1333192,4204193,jb,2639,ja,14611465,14334735],p [a2,g,l,j,h,aI,f,d,C,b2,aK,oF,l5,ld,x,g7,bc] [6,jd,132934416,19643523,126,45233782,wO,aE,294,q6,25225158,ji,j7,jf,90460358,14399668,168465189],p [a2,g,b,h,aI,f,d,C,D,aK,oF,l5,ld,x,hF,g7,se] [1,j8,32703153,21,14570575,9995976842,ah,49,oU,4204193,jb,2639,ja,ts,lB,9431556,jc],p [a2,g,i,r,o,b,j,h,f,d,C,D,aK,oF,l5,ld,iT] [2,450724,10278038,26440150,26437748,48132329,14570575,42,iC,be,98,16045468,8408386,784914,5278,583666,fR]]
@[reducible] def c11:_L:=[p [U,gY,gZ,B0,G1,y8,hF,G2,y9] [5,5,1,1,3,6,1,6,3],p [r,o,U,dW,yc,gT,B1,G3,G4] [7,3,1,1,6,-3,3,1,5],p [U,gY,gZ,y8,B1,G9,y9,B2] [12,8,2,4,2,4,3,6],p [l,Bb,rU,dY,Gk,yh,Gl,Gm] [3,2,1,1,2,1,2,3],p [r,o,dT,U,dW,hG,gT,Bh,GN] [14,6,1,2,2,5,-1,2,-2],p [r,o,dT,U,dW,hG,gT,Bh,GO] [14,6,1,2,2,5,-1,2,2],p [l8,l9,gZ,bc,Bk,oy,la,yp] [7,2,6,3,3,4,3,6],p [U,Bb,rU,rX,dY,I5,I6] [3,1,3,1,2,2,1],p [U,gY,l9,gZ,Bk,oy,yp,ys] [6,6,2,6,3,4,6,4],p [b9,bS,dY,h1,yE,dZ,s5,JT,JU] [3,1,-1,1,1,-5,-1,3,2],p [r,o,dT,U,dW,yc,hG,gT,Kf] wU,p [r,o,dT,U,dW,yc,hG,gT,Kg] wU,p [b9,a0,rX,dY,h1,yE,h0,Mo,DA] [80,24,7,-3,3,-34,12,68,51],p [b9,l,a0,dY,yE,bc,yh,Mp,Mq] [2,2,1,-2,-4,1,1,8,3],p [r,o,dT,U,dW,DT,hG,gT,Mv] wU,p [r,o,dT,U,dW,DT,hG,gT,Mw] wU,p [l8,l9,gZ,oy,DY,bc,la,yp] [14,4,12,8,-3,6,6,12],p [l8,l9,gZ,oy,My,la,bc,Mz] [14,4,12,8,3,6,6,12],p [U,bS,gY,l9,gZ,oy,DY,MM] [12,8,4,4,12,8,-3,12]]
@[reducible] def c12:_L:=[p [a9,am,i,l,b,h,q,w,V,bl,ab,aP,f3,a3,bd,a6,oI] [6,bG,jr,52063672,dL,aU,aE,lA,fh,40980026,-1129992,bE,fL,yX,lA,jo,109541],p [a9,am,l,b,h,q,C,M,w,bl,ab,aP,f3,a3,bd,a6,JZ] [2,gq,64383388,gB,40,be,28031503,33031336,hi,-337486,-376664,gp,sQ,16108514,hi,7149768,fh],p [a9,am,i,l,b,j,h,f,d,t,O,aW,C,w,iV,aP,BZ] [10,i1,im,ip,iu,fh,200,iE,iD,il,gD,lv,4693947,lq,yW,hY,he],p [a9,i,l,b,j,h,f,d,aW,C,a7,w,V,iV,aP,D0,y] [16,71679576,131986330,230252406,20540778,320,159942801856,80000000000,3013312,644608,9608,-9608,77729314,54479040,4057424,-11204207,5248880],p [a9,am,i,l,b,j,h,f,d,t,O,C,w,V,yF,yG,aP] [3,lu,13441722,23346911,38972550,fL,60,30011687365,aD,5600302,5603905,691082,-5603905,he,424391,q0,ls],p [ax,g,i,r,o,S,b,j,h,f,d,a1,D,y,Db,fA,bU] [20,jG,ws,lZ,jK,iy,r4,jH,jC,o7,bn,qQ,193950804,jw,fi,js,fi],p [ax,g,i,r,o,S,b,j,h,f,d,a1,D,Dd,hN,lh,bU] Fa,p [ax,g,i,r,o,S,b,j,h,f,d,a1,D,Df,hN,st,bU] Fa,p [ax,i,r,S,b,j,h,aI,f,d,bs,M,D,Dh,su,Di,bU] [1,70838188,54900590,22627360,75217597,24782413,ay,5387883,ix,d1,bZ,49564476,7542387,bt,31516780,dn,5656840],p [ax,g,aM,i,r,o,j,h,f,d,oq,a1,w,j5,fA,Dq,Do] [2,gE,bu,53323190,1012412344,399999340,jD,bJ,jJ,hs,w5,183888536,-125860200,-13686235,hZ,w5,370700102],p [ax,g,aM,i,b,j,h,f,d,oq,w,aw,j5,fA,Dq,Dp,x] [8,161423936,bJ,213292760,799998680,1400,77579520,2193126480,1200004000,103441460,-103441460,64444536,45254895,12929920,103441460,517196292,750342704],p [aC,g,i,l,b,j,h,f,d,t,O,a1,D,y,Db,fA,bU] [5,we,242642285,392682027,588232081,195551754,tT,200641850468,wP,223143862,223149852,153571144,qG,te,tI,t9,tI],p [aC,g,i,l,b,j,h,f,d,t,O,a1,D,Dd,hN,lh,bU] Fb,p [aC,g,i,l,b,j,h,f,d,t,O,a1,D,Df,hN,st,bU] Fb,p [aC,i,l,b,j,h,f,d,t,O,bs,D,g9,Dh,su,Di,bU] [1,hm,82695943,119726185,37030582,ff,40103412868,fm,38389466,38390664,ju,12635903,10398844,fa,54226913,f8,9597666],p [aC,g,r,j,h,f,d,y1,oq,a1,M,a7,fu,w,ss,y,bz] [12,431895564,1530162972,238802132,207309972,479398216920,240000006000,9728838,9728838,959188204,238798052,821139536,1476543646,-830868374,345695051,46068792,34551600],p [oM,g,Kv,Kw,r,b,Kx,aI,f,d,hH,Ky,C,al,aY,Kz] [4,gA,fU,fH,385292728,hu,1200,260288404,939713196,bN,285668188,1200,205,fl,sE,fT],p [F,g,an,aH,i,l,r,S,b,j,f,d,C,af,l0,BJ,av] [20,fW,dO,dJ,jM,dz,fZ,b7,iA,iz,g0,bn,603320652,o4,1334811,dN,b7],p [F,an,i,r,S,b,j,f,d,aW,aY,ba,av,y,Dw,KB,j2] [8,108101328,3735033104,1913267808,qW,3207228028,r5,1308090016,1200004000,58157864,-21157181,75075624,qW,1825416,1650869956,1643744796,1046009499],p [F,an,i,l,S,b,f,d,aW,af,aY,ba,av,y,KC,j2,x] [4,fU,1867516552,r5,wi,hu,qZ,bN,gA,td,192607381,fT,wi,fH,wx,707933697,wA],p [F,an,i,l,b,j,q,aW,C,af,aY,ba,av,y,a3,bd,a6] [20,dO,jM,dz,iA,iz,bn,fW,48045741,3280364432,d2,dN,b7,dJ,-1467179288,hR,2729794960],p [F,g,an,i,l,b,j,q,aY,ba,av,y,hL,aK,a3,bd,a6] [20,fW,dO,jM,dz,iA,iz,bn,d2,dN,b7,dJ,48045741,-3134969772,-1467179288,hR,2729794960],p [F,an,i,l,r,S,b,j,f,d,aY,ba,av,y,hL,bl,ab] [20,dO,jM,dz,fZ,b7,iA,iz,g0,bn,d2,dN,b7,dJ,3473804833,sC,yS],p [F,an,i,l,r,S,b,j,f,d,aY,ba,av,y,hL,iV,aX] [60,zO,28012748280,4973985348,4401537864,8878311408,26541202884,9567237936,9810675120,A2,1693205973,zF,8878311408,13690620,19826323815,-9695698636,fW],p [F,an,i,l,r,S,b,j,f,d,aY,ba,av,y,hL,yF,yG] [20,dO,jM,dz,fZ,b7,iA,iz,g0,bn,d2,dN,b7,dJ,10034533697,o4,fW],p [F,an,i,l,S,b,j,f,d,O,aW,aY,ba,av,y,KI,sm] Fc,p [F,g,an,i,r,o,S,j,f,d,af,aY,ba,av,y,sn,KJ] [4,gA,fU,1867516552,10578317988,3207228028,jL,hu,qZ,bN,11243475108,997587161,fT,jL,fH,9741383539,iA],p [F,an,i,l,S,b,j,f,d,O,aW,aY,ba,av,y,KM,KN] Fc,p [F,g,an,i,r,S,b,j,f,d,af,aY,ba,av,y,KO,KP] [16,116315728,216202656,7470066208,3826535616,2699148732,6414456056,3214461496,2616180032,2400008000,3171173864,368621837,150151248,2699148732,3650832,784534395,dz],p [F,an,i,l,b,j,f,d,O,aW,af,aY,ba,av,y,KQ,KR] [12,b6,wF,2175228116,5898456100,1323232064,6403798584,bh,1480554520,bv,1378003136,412418135,b5,1480554520,b4,1475538808,635165019],p [F,g,an,i,l,r,S,b,j,f,d,af,aY,ba,av,y,KS] [20,fW,dO,jM,dz,fZ,b7,iA,iz,g0,bn,o4,d2,dN,b7,dJ,48045741],p [F,an,aH,i,l,r,S,b,j,f,d,aW,C,aY,ba,av,l4] [20,dO,dJ,jM,dz,fZ,b7,iA,iz,g0,bn,fW,3319283093,d2,dN,b7,3280364432]]
@[reducible] def c13:_L:=[p [aL,g,b3,r,o,ao,b,K,f,d,aF,al,sp,bT] [4,gH,ay,zq,z3,z4,qT,gC,lY,bN,yZ,jE,oT,gr],p [aL,g,b3,r,o,ao,b,f,d,aF,al,sp,a1,di] [4,gH,ay,zq,z3,z4,qT,lY,bN,yZ,jE,oT,gC,gr],p [aL,g,b3,r,o,ao,b,K,f,d,aF,al,D3,di] [4,gH,ay,zq,z3,z4,qT,gC,lY,bN,yZ,jE,42022439,gr],p [aL,g,b3,a0,r,j,K,f,d,aF,dj,bT,lg,hB] [2,gE,bu,496560802,1012412344,jD,bJ,jJ,hs,399999340,-45151285,hZ,251720400,qV],p [aL,g,b3,o,b,j,K,t,oj,aF,bx,bT,lg,b8] [1,bZ,bt,250,90302570,ay,ay,6482317,19377873,42021839,3249686,dn,35557630,d1],p [aL,g,b3,l,b,K,q,d,dj,bT,lg,bP,x,D4] [1,bZ,bt,350,gJ,ay,w7,t7,bt,dn,77579469,du,93793538,qA],p [aL,g,b3,o,b,K,q,bx,dj,bT,lg,a3,a6,iP] [1,bZ,bt,51719529,gJ,ay,d1,du,bt,dn,hj,-61365749,hj,qA],p [aL,g,b3,l,b,K,q,d,dj,bT,lg,bP,D4,x] [1,bZ,bt,350,gJ,ay,w7,t7,bt,dn,77579469,du,qA,93793538],p [aL,g,b3,l,b,K,q,d,aF,dj,bT,yH,D6,x] [4,gH,ay,310319276,qT,gC,jJ,qB,310317876,oT,gr,310320276,jE,64856276],p [aL,g,b3,o,b,j,K,q,d,dj,bT,bP,yH,l3] [3,lK,gu,tW,zr,46896944,bK,zC,qv,-4451156,bu,14468805,za,zp],p [aL,g,b3,l,b,K,q,d,aF,dj,bT,yI,g7,rQ] [2,gE,bu,187587776,jD,bJ,ix,hj,187587076,17778815,hZ,qB,32428138,155160138],p [aL,g,b3,r,o,b,f,d,aF,bx,dU,dj,a1,di] [2,gE,bu,174451878,500,jD,jJ,hs,155158938,jy,qB,17778815,bJ,hZ],p [aL,g,b3,r,o,b,j,K,f,d,aF,dU,D7,D8] [6,z9,qk,wk,1500,qV,jy,qC,o1,lX,465476814,258600898,53336445,ay],p [fC,g,a0,l,lf,b,j,K,f,d,ar,bx,h,y] [5,we,64483921,476658032,599,727405928,56377907,tT,200363509962,wP,307126456,194368095,te,t9],p [fC,g,a0,l,lf,b,j,f,d,ar,bx,h,a1,di] [5,we,64483921,476658032,599,727405928,56377907,200363509962,wP,307126456,194368095,te,tT,t9],p [fC,g,b3,a0,l,ao,b,K,f,d,ar,al,sp,bT] [4,bM,bI,zu,lT,2396,dP,bL,Am,bO,zn,hr,oR,bH],p [fC,g,b3,a0,l,ao,b,f,d,ar,al,sp,a1,di] [4,bM,bI,zu,lT,2396,dP,Am,bO,zn,hr,oR,bL,bH],p [fC,g,b3,a0,l,ao,b,K,f,d,ar,al,D3,di] [4,bM,bI,zu,lT,2396,dP,bL,Am,bO,zn,hr,jx,bH],p [fC,g,b3,a0,l,b,j,K,f,d,dU,bT,lg,x] [1,ju,fa,12896904,95331846,iv,ih,ff,39949851410,fm,12957873,f8,lL,w9],p [fC,g,b3,l,b,K,q,dj,bT,dT,a3,jZ,a6,iP] [4,bM,bI,wt,dP,bL,bO,lL,bH,446299704,ww,245701344,wg,wf],p [fC,g,b3,i,l,b,K,f,d,dj,bT,ok,Kl,x] [4,bM,bI,wf,wt,dP,bL,Al,bO,lL,bH,hr,491402688,491397896],p [fC,g,b3,a0,l,b,K,f,d,t,dj,bT,ok,Kq] [4,bM,bI,297288660,wt,dP,bL,160782206224,bO,ww,oR,bH,hr,491402688],p [fC,g,b3,l,b,f,d,t,aF,bx,dU,dj,a1,di] [4,bM,bI,329739768,dP,160006483540,bO,207077900,wf,hr,wg,lL,bL,bH],p [fC,g,b3,l,b,K,f,d,t,aF,bx,dU,D7,D8] [4,bM,bI,329739768,dP,bL,160006483540,bO,207077900,wf,hr,wg,lL,bH],p [oM,g,l,r,b,j,f,d,ar,al,au,K,h,y] [1,ly,71417947,369302678,601807047,300,436491348,d1,136490048,330389140,-206026933,jm,j9,jk],p [oN,g,a0,l,ao,b,K,f,d,ar,al,bx,h,y] [2,533272,5179445,14006642,1201,gB,40,20007223314,be,7224515,6930760,10414650,654922,487160],p [oN,g,hO,a0,l,ao,b,K,f,d,ar,al,h3,DD] Fd,p [oN,g,hO,a0,l,ao,b,K,f,d,ar,al,sv,DE] Fd,p [oN,g,hO,a0,l,ao,b,K,f,d,ar,al,sw,DF] [4,fI,h8,31188190,28013284,2402,gG,80,40014446628,ak,14449030,dt,5207325,h7],p [oN,g,hO,l,b,K,f,d,t,aF,bx,dU,DG,sk] [2,533272,654922,15756756,gB,40,19998247484,be,5473200,8975830,17345410,lx,2077639,487160],p [h4,g,r,o,ao,b,j,K,f,ar,au,h,y,b8] [3,q3,624312,14659663,7019474,tU,lC,60,20632344,16372095,hW,q5,q4,aD],p [h4,g,r,o,ao,j,K,q,d,aF,au,h,y,hB] [1,oW,162532000,57175398,36670294,32633012,20,4997981359,2018641,5457365,-28236646,oY,oX,tU]]
@[reducible] def c14:_L:=[p [ax,aM,i,r,S,b,j,h,f,d,bs,a1,M,D9,bz,av] [20,jw,1567624484,lZ,iy,r4,jH,jC,o7,bn,jG,759644792,jK,lJ,js,iy],p [ax,g,i,r,o,b,j,h,f,d,a1,D,y,Dc,fA,bm] [6,z9,zi,wk,wq,qV,jy,qC,o1,lX,313706204,oS,qk,fi,ay,fi],p [ax,g,i,r,o,b,j,h,f,d,a1,D,De,hN,lh,bm] Fe,p [ax,g,i,r,o,b,j,h,f,d,a1,D,Dg,hN,st,bm] Fe,p [ax,i,r,b,j,h,aI,f,d,M,D,li,su,fB,bm,ab] [3,122005124,62878650,iw,du,bK,95359409,zP,fk,137379748,lr,gu,26668260,bu,16970520,-60533976],p [ax,i,r,o,b,j,h,f,d,D,li,fB,bm,gg,aX,Dj] [6,zi,wk,wq,qV,jy,qC,o1,lX,oS,qk,ay,fi,-12980536,gE,95359409],p [ax,b,j,h,aI,f,d,D,fB,gg,aX,ft,oL,hF,x,bP] [3,299999505,525,bK,79984785,zP,fk,26688105,bu,-6490268,bZ,gu,ay,2403690,281378514,152754372],p [ax,i,o,b,j,h,q,D,fB,gg,aX,ft,oL,a3,a6,jX] [3,79984785,103438708,iw,du,bK,fk,lr,bu,-6490268,bZ,gu,ay,-28937610,77580570,fi],p [ax,i,r,b,j,h,f,d,M,D,fB,gg,aX,ft,oL,iT] [6,625447884,833677914,367259853,232740207,qC,o1,lX,wq,213345780,ay,-12980536,gE,qk,bJ,387901347],p [ax,r,o,b,j,h,aI,f,d,bs,M,D,li,fB,bm,ov] [3,62878650,122005124,iw,du,bK,95359409,zP,fk,33865716,15374624,lr,gu,bu,16970520,26668260],p [ax,g,r,o,j,h,f,d,a1,M,a7,fu,w,ss,y,bz] [4,gH,1017943088,403204260,64372840,gC,lY,bN,199963472,61167220,167813600,321866204,-167813600,74070781,ay,gr],p [ax,g,aM,i,r,o,S,b,h,f,d,a1,a7,w,Dk,lh] [20,jG,jw,16032108,lZ,jK,2004,965600616,jC,o7,bn,qQ,jH,sD,lJ,js],p [ax,g,i,r,o,S,b,h,f,d,a1,a7,w,Dl,y,Dm] [20,jG,16032108,lZ,jK,2004,965600616,jC,o7,bn,qQ,jH,sD,lJ,jw,js],p [ax,g,aM,i,o,b,j,h,q,a1,w,j5,fA,a3,bd,a6] [20,jG,jw,ws,jK,r4,jH,jC,bn,qQ,sD,lJ,js,-1227320992,sD,517203800],p [ax,g,i,r,o,b,h,f,d,ac,w,V,aw,yJ,y,bz] [12,lR,zo,zL,zI,zS,jA,o6,bh,z2,zv,zw,zH,-126067317,bK,bJ],p [ax,g,aM,i,r,o,b,h,f,d,ac,w,V,aw,Dr,bz] [12,lR,bK,zo,zL,zI,zS,jA,o6,bh,z2,zv,zw,zH,126067317,bJ],p [ax,g,aM,i,r,o,b,h,f,d,ac,w,V,aw,bz,Ds] [12,lR,bK,zo,zL,zI,zS,jA,o6,bh,z2,zv,zw,zH,bJ,126067317],p [ax,aM,i,r,S,b,h,f,d,M,ac,a7,w,yi,ab,lj] [4,ay,223014992,177581417,9697941,231910284,gC,lY,bN,216576057,16162567,84044878,oS,-100208744,-80711968,gr],p [ax,aM,i,r,S,b,h,f,d,M,ac,a7,w,gg,aX,lj] [12,bK,669044976,532744251,29093823,695730852,jA,o6,bh,649728171,lJ,252134634,-135765354,-219914264,gH,bJ],p [ax,aM,i,r,S,b,h,f,d,M,ac,a7,w,Dt,ov,lj] [4,ay,223014992,177581417,9697941,231910284,gC,lY,bN,216576057,16162567,84044878,oS,19496776,gH,gr],p [aC,aM,i,l,b,j,h,f,d,t,O,bs,a1,l0,sq,av] Ff,p [aC,aM,i,l,b,j,h,f,d,t,O,bs,a1,D9,bz,av] Ff,p [aC,g,i,l,b,j,h,f,d,t,a1,D,y,Dc,fA,bm] [1,ju,hm,tv,iv,ih,ff,A9,fm,w9,90220856,fF,fa,qu,f8,qu],p [aC,g,i,l,b,j,h,f,d,t,a1,D,De,hN,lh,bm] Fg,p [aC,g,i,l,b,j,h,f,d,t,a1,D,Dg,hN,st,bm] Fg,p [aC,i,l,b,j,h,f,d,t,D,g9,li,su,fB,bm,ab] [1,hm,89094387,iv,ih,ff,39988240876,fm,38389466,fF,55187952,fa,15836249,f8,9597666,-35991297],p [aC,i,l,b,j,h,f,d,t,D,li,fB,bm,gg,aX,Dj] [1,hm,tv,iv,ih,ff,A9,fm,w9,fF,fa,f8,qu,-3839150,11997099,27593976],p [aC,l,ao,lf,b,h,f,d,hH,D,fB,gg,aX,ft,oL,x] [1,35527568,13737980,12116847,156756767,ff,39998379867,fm,hm,fF,f8,-3839150,11997099,fa,qd,245700146],p [aC,l,b,j,h,q,M,D,fB,gg,aX,ft,oL,a3,a6,g8] [1,134144546,iv,ih,ff,fm,25854827,fF,f8,-3839150,11997099,fa,qd,122910543,50149590,74383284],p [aC,i,l,b,j,h,f,d,t,bs,D,g9,li,fB,bm,ov] [1,hm,89094387,iv,ih,ff,39988240876,fm,38389466,20155048,fF,55187952,fa,f8,9597666,15836249],p [aC,g,aM,i,l,b,h,f,d,t,O,a1,a7,w,Dk,lh] [20,zK,76781320,188362124,zV,1570721308,zx,801002987840,Ar,1674782464,110392392,614284576,zM,-892599408,qG,57586000],p [aC,g,i,l,b,h,f,d,t,O,a1,a7,w,Dl,y,Dm] [20,zK,188362124,zV,1570721308,zx,801002987840,Ar,1674782464,110392392,614284576,zM,-892599408,qG,76781320,57586000]]
@[reducible] def c15:_L:=[p [aC,g,aM,r,S,U,h,f,d,a1,M,a7,w,j5,fA,Kr] [12,431895564,46068792,1768965104,1247470352,238802132,207309972,479398216920,240000006000,3912275496,477600184,1059941668,-2307412020,345695051,34551600,2953087292],p [aC,g,aM,i,l,b,h,f,d,a1,a7,w,j5,fA,x,Ks] [4,bM,bI,48711664,lT,336222740,bL,Al,bO,56621480,145402164,-145402164,11275821,bH,401191928,55196196],p [aC,g,i,l,S,b,h,f,d,ac,w,aw,yJ,y,bz,x] [4,bM,63745992,235924920,100299180,dP,bL,Al,bO,130367836,hr,wj,oR,bI,bH,ww],p [aC,g,i,l,b,h,q,w,V,aw,yJ,y,bz,a3,bd,a6] [4,bM,194113828,366292756,dP,bL,bO,30068656,260735672,wj,oR,bI,bH,-60142104,30068656,wg],p [aC,aM,i,l,b,h,f,d,t,O,a7,w,V,yi,ab,lj] [2,7678132,35631653,zj,zl,34551662,Ag,A8,zb,5440759,jx,yU,27992401,-88623210,-71982594,qd],p [aC,aM,i,l,b,h,f,d,t,O,a7,w,V,gg,aX,lj] [2,7678132,35631653,zj,zl,34551662,Ag,A8,zb,5440759,jx,yU,27992401,-64629012,23994198,qd],p [aC,aM,i,l,b,h,f,d,t,O,a7,w,V,Dt,ov,lj] [2,7678132,35631653,zj,zl,34551662,Ag,A8,zb,5440759,jx,yU,27992401,16640616,71982594,qd],p [F,g,d5,f0,i,o,fr,b,j,f,d,t,a4,bw,BI,bQ] [1,ly,jm,j9,wr,65072101,295142827,590058276,11749071,615899765,d1,452388513,30699957,157282413,jk,148238819],p [F,g,d5,f0,i,o,b,j,f,d,t,a4,bw,s6,iZ,bQ] [12,bv,b6,b4,wF,780865212,jL,fl,2668511948,bh,706376924,2686844619,4248531572,gF,b5,b7],p [F,g,d5,i,l,b,j,f,d,s6,iZ,y,KG,yM,bk,x] [12,bv,b6,wF,r7,jL,fl,o2,bh,gF,b5,b4,b7,3226553405,wz,o0],p [F,f0,i,l,b,j,f,d,t,bo,a4,aN,g6,BK,so,h] [12,b4,4226218424,r7,jL,fl,wC,bh,o0,bv,184702302,1583105904,1376331232,295142827,b5,b6],p [F,d5,f0,i,l,b,f,d,t,bo,a4,aN,g6,br,so,rE] [4,fU,fH,zW,r5,hu,zZ,bN,wA,gA,326157739,qW,td,fl,fT,318640969],p [F,d5,f0,i,l,b,f,d,t,bo,a4,aN,g6,br,BL,s7] [4,fU,fH,zW,r5,hu,zZ,bN,wA,gA,813288429,qW,td,fl,qP,fT],p [F,d5,f0,i,l,b,f,d,t,bo,a4,aN,g6,br,yD,iZ] [4,fU,fH,zW,r5,hu,zZ,bN,wA,gA,925040999,qW,td,fl,qP,fT],p [F,g,l,ao,b,aI,f,d,a4,D,bk,lk,ll,gk,x,D6] [1,ly,zA,650,qY,wr,wc,d1,47,sE,w8,jm,j9,jk,zG,jF],p [F,g,i,r,j,f,d,a4,b2,bk,lk,ll,gk,yI,bc,rP] [6,43618398,2801274828,4642178884,1224673303,gL,lX,282,782556765,835171350,81075996,1369062,56306718,2826168556,2386170779,1213181408],p [F,g,i,l,f,d,a4,D,bk,lk,ll,gk,x,yI,bc,rQ] [1,ly,wr,1003615034,wc,d1,47,260852255,w8,jm,j9,jk,zG,136489748,qY,466879788],p [F,g,b,aI,f,d,a4,M,D,bk,lk,ll,gk,x,se,hF] [1,ly,1003615684,466879788,wc,d1,47,650,sE,w8,jm,j9,jk,564456248,401808337,jF],p [F,g,i,r,o,b,j,f,d,a4,D,bk,lk,ll,gk,iT] [1,ly,wr,434374779,65072101,368367453,233439894,wc,d1,47,260852255,w8,jm,j9,jk,qR],p [F,g,i,l,b,j,q,a4,D,bk,lk,ll,gk,a3,a6,g8] [3,qn,660778130,544642981,r3,jF,fk,141,gF,417585675,qw,q1,qr,371810534,409469244,r0],p [F,g,d5,f0,i,U,b,j,f,d,t,bk,Dx,om,KX,Dy] Fh,p [F,g,d5,f0,i,U,b,j,f,d,t,bk,Dx,om,yv,yM] Fh,p [F,g,d5,i,U,b,j,f,d,t,bk,Dz,y,xW,M2,Dy] [12,bv,b6,r8,r7,8078699928,fl,wC,bh,o0,wz,gF,b4,b5,b7,2045982097],p [F,g,d5,i,l,b,j,f,d,t,bk,Dz,y,xW,M6,yM] [12,bv,b6,r8,r7,jL,fl,wC,bh,o0,wz,gF,b4,b5,b7,2045982097],p [ae,ad,i,l,b,j,h,f,d,t,O,aO,a5,l0,sx,av] [20,i8,ho,lN,lQ,gI,b0,hw,ai,hn,dv,i6,91382652,1265111,hb,dv],p [ae,ad,i,l,b,j,h,f,d,t,O,aO,a5,h3,fD,av] [20,i8,ho,lN,lQ,gI,b0,hw,ai,hn,dv,i6,91382652,lF,hb,dv],p [ae,g,i,l,b,j,h,f,d,t,a5,b2,y,DK,sz,bm] [6,sP,tq,18619343,tP,fN,aU,60056360762,aE,78037910,57033026,je,q9,gx,q7,gx],p [ae,g,i,l,b,j,h,f,d,t,a5,b2,DM,hQ,sA,bm] Fi,p [ae,g,i,l,b,j,h,f,d,t,a5,b2,DO,hQ,gn,bm] Fi,p [ae,i,l,b,j,h,f,d,t,aO,b2,g9,DR,lm,DS,bm] [6,tq,44943489,tP,fN,aU,60003712470,aE,25389618,sP,je,26324146,q9,5984550,q7,6349206],p [ae,g,r,o,j,h,f,d,a5,M,a7,fu,w,sv,y,DU] [12,f9,182777196,10497072,33800236,aQ,Ah,aA,112284884,23300152,77154532,151637312,-77154532,39855409,bW,bV],p [ae,g,ad,i,l,b,j,h,f,d,t,O,a5,w,DV,DW] [20,i6,i8,ho,lN,lQ,gI,b0,hw,ai,hn,dv,tS,sH,lF,hb]]
@[reducible] def c16:_L:=[p [r,o,dT,U,dW,rN,rO,hG,gT,FO] [14,6,1,2,2,2,2,5,-1,1],p [r,o,dT,U,dW,rN,rO,hG,gT,FP] [14,6,1,2,2,1,2,5,-1,1],p [dD,r,o,g,U,bR,os,gW,AU,y6] [5,7,3,3,1,1,6,-3,5,1],p [r,U,bR,rT,gW,AX,FY,FZ,AY,G0] [7,1,1,3,3,6,3,3,2,4],p [dD,r,U,bR,os,gW,B5,ye,B6,Ga] [3,5,2,2,6,-3,3,3,4,4],p [dD,l,U,bR,os,gW,ye,B6,ya,y6] [8,5,1,1,8,-4,4,3,2,2],p [dD,l,r,U,bR,os,gW,ye,Gd,y6] [10,1,7,3,3,8,-4,5,1,3],p [r,U,bR,Bg,rT,gW,GH,GI,GJ,GK] [7,1,1,6,3,-3,1,3,3,8],p [l8,Bl,rY,bc,rZ,la,GR,s0,GS,GT] [164,10,60,78,80,18,3,aU,6,60],p [l8,rY,bc,rZ,la,s0,GY,GZ,I0,I1] [23,20,21,40,1,40,20,1,2,30],p [ao,U,gY,Bl,rY,rZ,Bq,s0,Br,Ig] [9,36,36,5,20,20,1,40,1,10],p [U,gY,rY,Ih,rZ,Bq,s0,Br,Ii,Ij] [36,36,5,3,22,1,40,1,3,10],p [l,gY,gZ,JV,BW,BX,dZ,JW,BY,JX] [16,24,4,8,8,3,-56,-8,17,12],p [dD,r,o,g,U,bR,os,gW,Dn,AU] [10,14,6,6,2,2,12,-6,1,10],p [r,o,dT,U,dW,rN,rO,Du,Dv,KA] [14,6,6,2,2,11,12,1,6,10],p [r,o,dT,U,dW,rO,Du,Dv,Dw,BY] [56,24,4,8,8,8,-1,4,20,9],p [l8,rN,l9,gZ,BW,BX,bc,la,Me] [14,17,4,12,8,3,6,6,12],p [dD,r,o,g,U,bR,Bg,MC,j1,MD] [10,14,6,6,2,2,12,1,6,10]]
@[reducible] def c17:_L:=[p [ap,g,a0,r,U,b,j,f,gc,a8,l6,aw,b8] [3,36531963,15259040,3032181,60851205,291793347,76108245,48708033,21310124,63930372,27400212,42620098,aD],p [ap,g,i,r,o,h,f,d,a1,dX,a8,gX,AV] [2,tm,74499926,228501530,20034880,9863520,20032472022,be,224427398,dy,-112213649,51611299,154549191],p [ap,g,r,j,f,d,a1,M,dX,fu,a8,AW,FU] [2,tm,348530300,40009590,20032472022,be,89883002,60044470,82345334,127286583,-44941451,37403883,71616094],p [ap,g,a0,l,b,f,d,y7,a8,aw,rS,AW,FV] [1,b1,qM,qI,dy,10317636810,ah,lM,dM,qO,lO,197885302,gy],p [ap,g,l,r,b,j,f,d,a1,dX,a8,FW,FX] [1,b1,41593859,1010727,65830282,14218983,jN,ah,60887106,jl,-30443528,19293096,51753652],p [ap,g,l,b,f,d,a8,aw,iW,gX,rS,AZ,x] [4,tE,zz,wp,40064944044,ak,54772886,109545572,54772886,65972635,44601728,334900590,zB],p [ap,g,l,b,q,f,M,dX,a8,aw,iW,rS,a3] [1,b1,107566494,51611299,ah,bg,65972635,gy,21310124,42620198,tB,51753652,-66983362],p [ap,g,i,l,b,f,d,a8,aw,iW,ya,x,gX] [4,tE,44601728,zz,wp,40064944044,ak,jt,64943844,jt,zy,zB,77123067],p [ap,g,a0,l,b,f,d,a8,l6,aw,iW,x,d6] [1,b1,qM,qI,dy,jN,ah,dM,lO,qO,dM,lM,gy],p [ap,g,i,l,b,q,f,a8,aw,iW,ya,a3,gX] [4,tE,44601728,zz,wp,ak,64944044,jt,64943844,jt,zy,zB,77123067],p [ap,g,l,b,q,f,M,a8,l6,aw,iW,a3,d6] [1,b1,259782984,dy,ah,bg,qM,dM,lO,qO,dM,-66983362,gy],p [ap,g,i,l,b,q,f,a1,a8,B7,Gb,x,d6] [1,b1,jl,qI,dy,ah,bg,162364766,-81182358,81182358,lO,lM,gy],p [ap,g,i,r,U,b,j,q,f,a1,a8,yf,gX] [1,b1,108571104,110608119,59860667,tY,64946347,ah,bg,97420722,-48710336,qz,39576932],p [ap,g,l,b,q,f,M,a8,aw,yd,hI,Gc,d6] [4,tE,192799319,wp,ak,64944044,209068009,324729432,649458664,131929709,192799723,259785388,101477660],p [ap,g,l,b,q,f,a8,l6,aw,fv,x,Ge,d6] [1,b1,203966219,dy,ah,bg,dM,lO,qO,55816765,156283698,dM,gy],p [ap,g,i,l,r,b,j,q,f,a1,a8,yf,gX] [1,b1,108571104,59860667,110608119,37403782,64946347,ah,bg,97420722,-48710336,qz,39576932],p [ap,g,l,b,q,f,a8,l6,aw,x,d6,Gf,g7] [1,b1,qI,dy,ah,bg,dM,lO,qO,lM,gy,dM,qM],p [ap,g,r,o,j,q,f,a1,M,fu,a8,B3,gX] [1,b1,421301152,37403883,dy,ah,bg,172228286,74963686,37403782,-86114118,86114118,76980714],p [ap,g,b,q,f,M,gc,a8,aw,B7,d6,x,Ba] [1,b1,dy,ah,bg,5085930,32472873,dM,64945196,250,gy,95381003,16236511],p [ap,r,U,b,j,f,d,gc,dX,a8,V,yi,ab] [3,27534725,50213917,270518771,65470957,A6,aD,22814008,10637288,57804736,6125636,-12178673,-36531963],p [ap,r,U,b,j,f,d,gc,dX,a8,V,gg,aX] [3,27534725,50213917,270518771,65470957,A6,aD,22814008,10637288,57804736,6125636,-1352,b1],p [ap,l,r,b,j,f,d,bs,gc,dX,a8,V,ov] [3,50213917,27534725,220304854,65470957,A6,aD,24353290,22814008,10637288,57804736,6125636,12178673],p [Gs,g,a0,l,ao,b,j,f,d,Gt,ar,al] [2,i2,7109946,10654773,1200,tn,fd,20015358778,hv,f7,3467557,i9]]
@[reducible] def c18:_L:=[p [U,bS,gY,B0,y8,y9,Gn,B2] [10,4,6,2,8,5,2,10],p [U,bS,a0,yo,rX,dY,GP,GQ] [3,3,5,6,1,-1,1,9],p [b9,rX,dY,bc,yr,h0,s1,GV] [13,2,6,3,4,3,6,6],p [l,dY,bc,yr,h0,yh,GW,i] [8,3,4,6,1,3,9,6],p [b9,yo,dY,Bn,bc,h0,Bo,I2] [29,12,-10,2,5,5,18,10],p [b9,U,bS,I7,yq,gd,I8,s1] [5,3,3,3,4,1,3,6],p [b9,bS,yo,dY,h1,dZ,s5,s1] [3,1,2,-1,1,-5,-1,3],p [b9,bS,dY,h1,dZ,s5,Bv,Bw] [3,1,-1,1,-5,-1,-2,3],p [rV,lc,aI,IL,IM,iY,rW,IN] [20,27,24,-3,12,-12,4,20],p [rV,lc,aI,yB,Jp,Jq,iY,rW] [30,7,16,-8,3,10,-18,6],p [r,f,lc,yB,oG,Jz,JA,JB] [16,16,17,4,8,3,8,12],p [b9,U,bS,f,gd,oG,JD,JE] [5,3,3,3,1,2,6,4],p [b9,f,lc,aI,gd,h0,bc,M7] [7,6,8,8,2,3,3,12],p [b9,U,bS,f,lc,gd,oG,Mb] [5,3,3,3,8,1,-4,6],p [b9,U,bS,f,gd,oG,Md,DA] [5,3,3,3,1,-4,8,6],p [b9,f,lc,gd,oG,bc,h0,Mm] [7,6,16,2,-8,3,3,12],p [b9,bS,dY,h1,Bv,dZ,s5,Bw] [3,1,-1,1,-2,-5,-1,3]]
@[reducible] def c19:_L:=[p [aa,g,ad,i,o,b,j,h,f,d,a5,a7,w,oO,oP,yu] [12,i0,ha,14748008,101465156,260824244,2292388,aQ,119951552616,aA,78358368,64239756,-64239756,12616001,h9,13499984],p [aa,g,i,o,b,h,O,ac,w,V,aj,f4,y,dk,x,b8] [12,i0,20368888,119906672,391596144,aQ,gw,dK,119207548,gw,108060672,-20650071,ha,h9,166941420,aA],p [aa,g,i,l,b,h,q,d,w,aj,f4,y,dk,x,MJ,ox] [4,dH,tk,10533044,d0,80,iB,hf,dK,106944832,j6,bD,bC,w4,dK,it],p [aa,g,i,b,h,q,d,w,aj,f4,y,dk,x,oQ,dh,MK] [4,dH,41491998,d0,80,iB,hf,hg,jv,j6,bD,bC,117264722,30195782,5266522,25805716],p [aa,g,i,l,S,h,q,d,ac,w,aj,f4,y,dk,x,bc] [4,dH,4098108,87871636,hf,80,iB,hf,17731152,dK,jv,j6,bD,bC,w4,d0],p [aa,g,b,h,q,d,a5,ac,w,f4,y,dk,x,gl,gf,MN] [28,7570500,913724336,560,139943478052,56521948,68660720,20238868,-52327292,72117359,9744308,8663732,851211356,113043896,6507352,481203432],p [aa,g,i,o,b,h,q,w,V,aj,f4,y,dk,a3,bd,a6] [4,dH,tk,24929260,d0,80,ak,hg,35462304,jv,j6,bD,bC,yV,hg,gw],p [aa,g,ad,i,o,b,h,t,ac,w,V,aR,aj,gm,go,b8] [4,dH,bD,t3,lH,d0,80,gw,6056710,18170130,17949067,1799939,jv,hd,bC,ak],p [aa,g,ad,i,o,b,h,q,d,w,V,aj,gm,go,oQ,dh] [4,dH,bD,27450140,17963144,d0,80,iB,hf,hg,25805716,jv,hd,bC,8311352,1345236],p [aa,g,ad,o,b,h,q,d,M,ac,w,aj,gm,go,gl,gf] [12,i0,ha,84628420,391596144,aQ,Ac,24223692,227318172,77417148,183804060,108060672,tg,h9,48447384,55647140],p [aa,ad,i,o,b,j,h,f,d,a7,w,dE,ab,aZ,x,yQ] [20,fK,ql,fj,lV,lE,b0,199919254360,ai,fV,fE,sF,sJ,fb,fg,ig],p [aa,i,o,b,j,h,f,d,a7,w,dE,ab,aZ,x,yR,y] [20,ql,fj,lV,lE,b0,199919254360,ai,fV,fE,sF,sJ,fb,fg,ig,fK],p [aa,ad,i,o,b,h,f,d,ac,w,V,dE,ab,aZ,x,sB] [4,bD,t3,lH,d0,80,wM,ak,hg,28969764,gw,34938724,-1081500,bC,23348884,hd],p [aa,ad,i,o,b,j,h,q,w,dE,ab,aZ,a3,bd,a6,yQ] [20,fK,jz,fj,jI,it,b0,ai,fE,sF,sJ,fb,fg,fE,tQ,ig],p [aa,i,o,b,j,h,q,w,dE,ab,aZ,a3,bd,a6,yR,y] [20,jz,fj,jI,it,b0,ai,fE,sF,sJ,fb,fg,fE,tQ,ig,fK],p [aa,ad,i,o,b,h,q,w,V,dE,ab,aZ,a3,bd,a6,sB] [4,bD,tk,24929260,d0,80,ak,hg,35462304,34938724,-1081500,bC,yV,hg,gw,hd],p [aa,ad,i,o,b,j,h,f,d,t,a7,w,dF,aX,aZ,F2] [20,fK,ql,fj,lV,lE,b0,Ao,ai,fg,fV,fE,-107202312,1802500,fb,ig],p [aa,i,o,b,j,h,O,a7,w,dF,aX,aZ,lo,y,x,b8] [60,127485712,480325812,1438866796,119207548,1200,tQ,199953188,-280698828,-321606936,i7,18565140,56330013,20880660,254264,Aq],p [aa,b,j,h,q,d,w,dF,aX,aZ,lo,y,x,oQ,dh,F3] [8,250944662,10119434,160,wM,gw,29939741,91851578,721000,2475352,-8706997,2784088,204171142,29526131,413610,72357431],p [aa,i,b,h,q,d,ac,a7,w,dF,aX,aZ,lo,y,x,fv] [12,159856076,294701376,aQ,Ac,24223692,lE,48447384,-9985476,-23295352,dH,h9,3573621,ha,225682968,51878772],p [aa,r,o,b,j,h,q,d,M,w,dF,aX,aZ,lo,y,gl] [4,331438600,72564236,53114900,77417148,80,iB,hf,71737016,fE,-171146504,360500,bC,31825217,bD,fV],p [aa,i,o,b,h,q,w,V,dF,aX,aZ,lo,y,a3,bd,a6] [4,tk,24929260,d0,80,ak,hg,35462304,35299224,360500,bC,j6,bD,yV,hg,gw],p [aa,ad,i,o,b,j,h,f,d,ac,a7,w,V,F5,s2,aZ] [42,14616462,101492710,328128078,1116508836,35023326,840,419830434156,210000000000,18187349,109527171,-54965124,95061999,7255640,11355750,12995598]]
@[reducible] def c20:_L:=[p [a2,g,aG,aS,i,o,b,h,f,d,aJ,fz,aT,V,aR,hK,Ju,Jv] [4,f5,bF,bA,11857064,lI,aV,84,rb,ak,690495,995810,2987430,19944233,3851601,tw,fc,bB],p [a2,g,aG,aS,i,o,b,h,f,d,aJ,fz,aT,V,aR,hK,f2,Jw] [4,f5,bF,bA,11857064,lI,aV,84,rb,ak,2569008,995810,2987430,19944233,3851601,tw,bB,fc],p [a2,aG,aS,i,o,b,j,h,f,d,t,aJ,gj,aT,gh,ab,d8,Jx] [20,dr,da,t4,de,qU,qi,d9,wR,ai,bX,19781325,dx,h5,sG,-4507240,dd,fP],p [a2,aS,i,o,b,j,h,f,d,t,aJ,gj,aT,gh,ab,d8,Jy,y] [20,da,t4,de,qU,qi,d9,wR,ai,bX,10133686,dx,h5,sG,-4507240,dd,fP,dr],p [a2,aG,aS,i,o,b,h,dG,aJ,fz,aT,V,gh,ab,d8,j3,x,b8] [12,qb,31668,19478560,126441224,qS,252,jn,919857,hl,110476372,jn,99940044,-2704344,qa,19643523,142775004,aA],p [a2,aG,aS,i,b,h,q,d,aT,gh,ab,d8,j3,x,sj,yC,JC,oE] [16,6279312,42224,282912680,501623232,336,79967814736,32185264,qi,83670104,-3605792,4669328,7597631,455425576,73565728,10813608,74374932,104138011],p [a2,aG,aS,i,d7,b,h,q,d,aT,gh,ab,d8,j3,x,sj,yC,JF] [4,bF,bA,45936526,24791644,aV,84,iC,ia,qh,qt,oV,bB,fc,113856394,30787254,2703402,306619],p [a2,aG,aS,b,h,q,d,fz,aT,gh,ab,d8,j3,x,sj,yC,yy,JG] [4,bF,bA,aV,84,iC,ia,1041932,22657732,21438492,oV,bB,fc,115419292,18391432,1140504,24056331,35624568],p [a2,aG,aS,i,d7,b,h,q,d,aJ,fz,aT,gh,ab,d8,j3,x,fv] [4,bF,bA,71054518,ia,aV,84,iC,ia,306619,16745328,hl,qt,oV,bB,fc,138974386,22414590],p [a2,aG,aS,o,b,h,q,d,aJ,M,fz,aT,gh,ab,d8,j3,x,BC] [4,bF,bA,48639928,aV,84,iC,ia,306619,20328200,24791644,58282300,qt,oV,bB,fc,47591668,jn],p [a2,aG,aS,i,o,b,h,q,aJ,aT,V,gh,ab,d8,j3,a3,yx,a6] [4,bF,bA,20556076,28083852,aV,84,ak,306619,qh,33490656,qt,oV,bB,fc,-45486680,qh,jn],p [a2,aG,aS,i,o,b,j,h,f,d,t,gi,aJ,gj,aT,s8,d8,JH] [20,dr,da,t4,de,qU,qi,d9,wR,ai,bX,dI,11651919,dx,h5,sG,dd,fP],p [a2,i,o,b,j,h,f,d,gi,aJ,gj,aT,V,s8,d8,JI,y,sb] [28,22838896,242073644,620326980,15406404,588,279887351576,140000000000,6310136,2879884,121053636,-121053636,bX,-130700004,8171324,22395133,10988796,73892],p [a2,aG,aS,i,o,b,h,f,d,gi,aJ,fz,aT,V,aR,s8,d8,JJ] [4,bF,bA,11857064,lI,aV,84,rb,ak,f5,5378869,995810,2987430,19944233,3851601,qt,bB,fc],p [a2,aG,aS,i,o,b,j,h,f,d,aJ,fz,gj,aT,V,y2,y3,d8] [42,16483194,110838,79048610,363110466,1064861268,23109606,882,419831027364,210000000000,14079940,22395133,114395055,-47209656,77687187,7423738,9465204,12256986],p [a9,g,i,l,b,j,h,f,d,t,O,C,af,b2,y,rF,BM,dV] [20,sT,tV,w3,wh,tG,b0,wT,ai,tN,tO,38798957,83593188,tt,6561100,ds,sW,ds],p [a9,g,i,l,b,j,h,f,d,t,O,C,af,b2,rG,xU,BO,dV] [20,sT,tV,w3,wh,tG,b0,wT,ai,tN,tO,67988286,83593188,tt,ds,6561100,sW,ds],p [a9,g,i,l,b,j,h,f,d,t,O,C,af,b2,hD,rH,BQ,dV] [20,sT,tV,w3,wh,tG,b0,wT,ai,tN,tO,84055415,83593188,tt,6561100,12874231,sW,ds],p [a9,i,l,b,j,h,f,d,t,O,aW,C,b2,y,hD,l4,BR,dV] [20,tV,w3,wh,tG,b0,wT,ai,tN,tO,sT,151517685,tt,2341109,4219991,87359828,sW,ds],p [F,g,i,l,r,S,b,j,f,d,C,af,D,am,yN,rF,BM,dV] [5,tx,wB,lU,wn,r0,2211766907,wv,r2,wu,363025412,zN,d2,sK,67563330,117401491,tC,qN],p [F,g,i,r,S,U,b,j,f,d,C,af,D,rG,KT,y,BO,dV] [5,tx,wB,wn,r0,lU,2626265686,wv,r2,wu,642783991,zN,d2,qN,67563330,sK,tC,qN],p [F,g,i,l,r,S,b,j,f,d,C,af,D,yN,rH,KV,BQ,dV] [5,tx,wB,lU,wn,r0,2211766907,wv,r2,wu,787415910,zN,d2,67563330,117401491,sK,tC,qN],p [F,i,r,S,U,b,j,f,d,aW,C,D,h,am,yN,l4,BR,dV] [5,wB,wn,r0,lU,2626265686,wv,r2,wu,tx,1417727845,d2,23365304,sK,44198026,820091108,tC,qN],p [Mf,aG,aS,i,l,b,K,Bp,Mg,Mh,Mi,Mj,d8,x,Mk,DC,oE,Ml] [10,135126660,2281770,5277922800,1682533816,6018073470,r2,682448740,755766060,1926073810,2148338300,-72697330,93844530,6327017720,34122437,3425172810,4717900390,68244874]]
@[reducible] def c21:_L:=[p [rK,rL,xY] gN,p [FK,FL,FM] gN,p [yb,rL,xY] gN,p [yb,Gg,Gh] gN,p [yb,D5,xY] gN,p [Kj,Kk,ol] gN,p [rK,KK,KL] gN,p [rK,M4,M5] gN,p [rK,M8,M9] gN]
@[reducible] def c22:_L:=[p [ap,g,r,ao,b,j,f,d,hH,a1,bq,rP] [1,b1,37543939,7116275,67847411,34502718,10027386443,ah,jl,50,12176821,18266606],p [ap,g,i,l,b,j,f,d,a1,bq,rQ,x] [1,b1,jl,29417139,86114118,bg,jN,ah,50,tu,18266808,35522889],p [ap,g,i,l,b,q,f,a1,a3,y5,jZ,AT] [1,b1,jl,qI,dy,ah,bg,50,lM,tu,tB,42620248],p [ap,g,i,l,b,j,q,f,a1,bq,a3,rR] [1,b1,jl,29417139,86114118,bg,ah,bg,50,tu,35522889,18266808],p [ap,i,r,o,b,f,d,bs,a1,V,FT,d6] [1,124804812,294292223,5085680,dy,jN,ah,b1,12177371,dM,113654380,gy],p [ap,g,i,r,o,b,j,q,f,a1,AY,G5] [1,b1,jl,87277612,1026389,55670590,tB,ah,bg,50,42620248,tu],p [ap,g,i,l,b,q,f,a1,gX,AZ,x,G6] [2,tm,54772886,184665378,204700258,be,jt,100,tB,194836738,200933866,jt],p [ap,g,a0,l,r,b,j,q,f,a1,gX,G7] [3,36531963,15259040,82161329,88272677,209632018,dM,aD,48708033,150,21310124,qz],p [ap,g,l,b,q,f,aR,aw,fv,x,d6,yg] [15,182659815,234360584,1535251935,75000000000,243540165,292255107,1169019678,zh,1662326887,380541225,48714942],p [ap,g,l,b,q,f,a1,M,d6,x,yg,Go] [1,b1,162364615,dy,ah,bg,50,70031926,gy,30435007,81182358,dM],p [ap,g,b,q,f,aR,aw,gf,x,B4,AV,Gp] [19,231369099,1944652451,95000000000,308484209,315584259,1262336086,88199898,1820671829,964037770,683910004,691010054],p [ap,g,b,q,f,M,aR,aw,d6,x,rS,Gq] [1,b1,dy,ah,bg,70032926,32473123,129892442,57843038,30434007,16237112,64947246],p [ap,g,a0,l,b,q,f,aR,aw,d6,x,Gr] [1,b1,21321590,11152634,dy,ah,bg,bg,64943994,17250258,lM,16238314]]
@[reducible] def c23:_L:=[p [F,an,aH,i,l,S,b,q,d,ac,w,bl,ab,aP,f3,x,sn] [12,b6,b4,A0,38073276,fY,dQ,gL,fY,wx,wD,o3,lp,b5,fX,r9,qp],p [F,an,aH,i,o,b,q,d,C,ac,w,bl,ab,aP,f3,x,gl] [12,b6,b4,1551194536,2418742188,dQ,gL,fY,qp,zY,A1,o3,lp,b5,fX,4354740588,r6],p [F,an,aH,i,l,b,q,C,w,V,bl,ab,aP,f3,a3,bd,a6] [12,b6,b4,wF,wy,dQ,bh,qp,r1,iz,o3,lp,b5,fX,-5982834472,r1,r6],p [F,an,aH,i,r,U,b,j,f,d,aW,C,a7,w,iV,aP,BZ] [20,dO,dJ,o8,fZ,dz,ra,lP,g0,bn,fW,387221191,b7,hR,sC,dN,d2],p [F,i,l,b,j,f,d,aW,C,ac,a7,w,iV,aP,D0,h,am] [12,3753528410,884758623,3862693635,27746859,o2,bh,bv,58581636,183397411,1665623835,-1115431602,-1381346944,b5,228602748,b6,b4],p [F,an,aH,i,l,b,f,d,aW,C,ac,w,V,aR,iV,aP,Ms] [12,b6,b4,4826948488,lW,dQ,o2,bh,bv,511774119,664613732,1993841196,1693370694,55493718,o3,b5,fX],p [F,an,aH,i,l,b,j,f,d,C,ac,a7,w,V,yF,yG,aP] [4,fU,fH,1352777358,294919541,1592368209,9248953,qZ,bN,47686868,111933081,402806113,-67006870,152401832,24965164,gA,fT],p [ae,g,i,l,b,j,h,f,d,t,O,a5,b2,y,DJ,sz,bU] [20,i6,ho,z7,zs,52073250,b0,hw,ai,hn,dv,tS,31759822,i8,gx,hb,gx],p [ae,g,i,l,b,j,h,f,d,t,O,a5,b2,DL,hQ,sA,bU] Fj,p [ae,g,i,l,b,j,h,f,d,t,O,a5,b2,DN,hQ,gn,bU] Fj,p [ae,i,l,b,j,h,f,d,t,O,aO,b2,y,DP,lm,DQ,bU] [20,ho,z7,zs,52073250,b0,hw,ai,hn,dv,i6,31759822,1652741,4896479,91382652,hb,gx],p [aa,g,i,o,S,b,j,h,f,d,O,a5,D,y,DJ,sz,bU] [20,i7,jz,fj,tK,jI,it,b0,wS,ai,fg,w0,75106684,fK,fS,fb,fS],p [aa,g,i,o,S,b,j,h,f,d,O,a5,D,DL,hQ,sA,bU] Fk,p [aa,g,i,o,S,b,j,h,f,d,O,a5,D,DN,hQ,gn,bU] Fk,p [aa,i,o,S,b,j,h,f,d,O,aO,D,y,DP,lm,DQ,bU] [20,jz,fj,tK,jI,it,b0,wS,ai,fg,i7,75106684,2133791,4826429,z6,fb,fS],p [aa,g,ad,i,b,h,q,d,y1,oq,ac,w,aj,gm,go,fv,x] [4,dH,bD,68088726,d0,80,iB,hf,hf,hf,17731152,dK,jv,hd,bC,21330206,143861450]]
@[reducible] def c24:_L:=[p [rL,ol] [1,1],p [G8,rL] [1,1],p [D5,ol] [1,1],p [Kd,Ke] [1,1]]
@[reducible] def c25:_L:=[p [aa,ad,i,o,b,j,h,f,d,t,aO,a5,h3,fD,bQ] [12,ha,65487780,152204928,wm,dK,aQ,119986465852,aA,34913236,i0,140255908,hW,h9,fV],p [aa,ad,i,o,b,j,h,f,d,t,aO,aN,h3,fD,lm] [12,ha,65487780,58638652,wm,dK,aQ,Aj,aA,zc,i0,fV,hW,h9,46689632],p [aa,i,o,b,j,h,f,d,t,aO,aN,hP,DH,sy,y] [12,18798148,58638652,wm,dK,aQ,Aj,aA,zc,i0,46876644,46689632,9229709,h9,ha],p [aa,ad,i,l,b,h,f,d,t,aO,aN,hP,br,sy,sw] [4,bD,21305680,10533044,d0,80,40106382116,ak,w4,dH,15625548,523580,dK,bC,10596385],p [aa,ad,i,l,b,h,f,d,t,aO,aN,hP,br,DI,dk] Fl,p [aa,ad,i,l,b,h,f,d,t,aO,aN,hP,br,gm,fD] Fl,p [aa,g,l,ao,h,f,d,hH,b2,aj,ln,gn,x,bP,bc] [3,q3,76237776,136267,60,30004260099,aD,16371945,4396366,12530286,q5,q4,74312969,tg,97899036],p [aa,g,b,h,aI,f,d,M,D,aj,ln,gn,x,hF,se] [1,oW,45125963,20,15317005,9995962718,ah,9859690,j6,4176762,oY,oX,20773121,lC,12492951],p [aa,g,i,r,o,b,j,h,f,d,D,aj,ln,gn,iT] [2,540750,10914630,25369886,25367488,49949019,15317005,40,iB,be,16867296,8353524,696022,618838,fS],p [aa,g,o,b,j,h,q,M,D,aj,ln,gn,a3,a6,g8] [3,q3,7640039,tU,lC,60,aD,7019624,hW,12530286,q5,q4,32119878,12111846,fS],p [aa,g,ad,o,b,j,h,f,d,t,M,aj,oO,oP,oz] [12,i0,ha,30560156,wm,dK,aQ,Aj,aA,zc,28078496,50121144,hW,h9,fV],p [aa,g,ad,i,o,b,h,f,d,t,V,aR,aj,fD,F1] [4,dH,bD,t3,lH,d0,80,39987886580,ak,4035708,20977422,4828294,jv,bC,hd],p [aa,ad,i,o,b,h,f,d,t,V,aR,dF,aX,aZ,F4] [4,bD,t3,lH,d0,80,39987886580,ak,4035708,20977422,4828294,35299224,360500,bC,hd]]
@[reducible] def c26:_L:=[p [U,Fr,Fs,Ft] [1,1,1,1],p [bS,yj,Gx,dZ,yk] Au,p [bS,yj,Gy,dZ,yk] Au,p [bS,yj,Gz,dZ,yk] Au,p [yt,s3,oA,oB,oC,It] [2,5,-1,-1,2,2],p [oA,oB,oC,s4,Iw,Ix] [2,2,1,1,5,4],p [s3,oA,oB,oC,s4,Iy] Fm,p [s3,oA,oB,oC,s4,Iz] Fm,p [s3,oA,oB,oC,s4,IA] [5,-1,-1,2,2,2],p [Km,Kn,Ko,ol,Kp] [1,4,4,-4,4],p [ao,yt,Bs,MG,MH,MI] [2,2,-1,1,1,4]]
@[reducible] def c27:_L:=[p [dD,r,o,g,U,bR,II,j0,lb,j1,IJ] [20,28,12,12,4,4,27,24,-3,12,20],p [dD,r,o,g,U,bR,j0,lb,j1,s9,IO] Fn,p [dD,r,o,g,U,bR,j0,lb,j1,Bz,IR] Fn,p [dD,r,o,g,U,bR,j0,gW,Jm,Jn,s9] [30,42,18,18,6,6,16,-8,3,10,7],p [r,U,bR,Kh,rT,gW,AX,Dn,B5,Ki,Do] [14,2,2,2,6,2,4,-1,6,2,8],p [dD,r,o,g,U,bR,j0,lb,j1,s9,KD] Fo,p [r,g,U,bR,j0,rT,lb,j1,s9,KE,KF] [14,6,2,2,12,6,1,6,11,16,6],p [dD,r,o,g,U,bR,j0,lb,j1,Bz,KH] Fo]
@[reducible] def c28:_L:=[p [Fw,Fx,ol,Fy] [1,1,-1,1],p [rV,rW,Gv,bP,Gw] [2,1,1,3,2],p [IZ,J0,J1] gN,p [b9,b,x,ML,se] [3,2,1,1,2]]
@[reducible] def c29:_L:=[p [l,B8,bc,x] [2,1,1,3],p [l,bc,B8,x] [2,1,1,3],p [Mt,Mu] [1,1]]
@[reducible] def c30:_L:=[p [h4,g,ao,b,K,q,aI,d,al,au,h,y,bP,x] [1,oW,1213178,32633012,20,4997981359,2824104,2018641,2633261,1763105,oY,oX,8646462,25366289],p [h4,g,hO,a0,r,o,ao,b,K,f,d,al,h3,DD] Fp,p [h4,g,hO,a0,r,o,ao,b,K,f,d,al,sv,DE] Fp,p [h4,g,hO,a0,r,o,ao,b,K,f,d,al,sw,DF] [4,dH,bD,23289432,2292388,lH,gw,d0,80,wM,ak,dK,hd,bC],p [h4,g,hO,o,b,j,K,f,d,aF,bx,dU,DG,sk] [2,540750,696022,14452758,60655645,4610379,40,iB,be,10914730,8728309,12684943,2360310,618838]]
@[reducible] def c31:_L:=[p [a2,g,i,o,d7,b,j,h,f,d,dG,aJ,dg,D,sb,yz,J6,J7,sc] [20,dI,hq,de,iq,ht,hp,d9,iF,ai,bX,44998297,ir,tM,da,dr,14767751,dd,fR],p [a2,g,i,o,d7,b,j,h,f,d,dG,aJ,dg,D,J9,Ja,bp,Jb,sc] [20,dI,hq,de,iq,ht,hp,d9,iF,ai,bX,78989086,ir,tM,fR,dr,da,dd,fR],p [a2,g,i,o,d7,b,j,h,f,d,dG,aJ,dg,D,yz,Jd,Je,Jf,sc] [20,dI,hq,de,iq,ht,hp,d9,iF,ai,bX,97281595,ir,tM,dr,14767751,da,dd,fR],p [a2,i,o,d7,b,j,h,f,d,dG,gi,aJ,D,y,sb,yz,BA,Jg,sc] [20,hq,de,iq,ht,hp,d9,iF,ai,bX,dI,175540105,tM,2742229,da,5106911,qK,dd,fR]]
@[reducible] def c32:_L:=[p [y4,g,r,U,b,j,f,d,al,bx,au] [1,b1,61897783,11150331,tY,bg,jN,ah,48709034,1302,-18265506],p [y4,g,a0,r,U,b,j,f,d,al,FR] [1,b1,1302,61897783,11150331,tY,bg,jN,ah,qz,9133404],p [y4,g,i,r,U,b,j,f,d,bx,FS] [1,b1,48709034,61897783,11150331,tY,bg,jN,ah,qz,15221764]]
end _FC_StationaryG64Bound64
end
open _FC_StationaryG64Bound64 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 c32)
private theorem _K0:FQ.allOk 14 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 15 c1=true:=by decide +kernel
private theorem _K2:FQ.allOk 13 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 14 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 13 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 16 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 16 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 15 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 17 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 6 c9=true:=by decide +kernel
private theorem _K10:FQ.allOk 16 c10=true:=by decide +kernel
private theorem _K11:FQ.allOk 8 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 16 c12=true:=by decide +kernel
private theorem _K13:FQ.allOk 13 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 15 c14=true:=by decide +kernel
private theorem _K15:FQ.allOk 15 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 9 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 12 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 7 c18=true:=by decide +kernel
private theorem _K19:FQ.allOk 15 c19=true:=by decide +kernel
private theorem _K20:FQ.allOk 17 c20=true:=by decide +kernel
private theorem _K21:FQ.allOk 2 c21=true:=by decide +kernel
private theorem _K22:FQ.allOk 11 c22=true:=by decide +kernel
private theorem _K23:FQ.allOk 16 c23=true:=by decide +kernel
private theorem _K24:FQ.allOk 1 c24=true:=by decide +kernel
private theorem _K25:FQ.allOk 14 c25=true:=by decide +kernel
private theorem _K26:FQ.allOk 5 c26=true:=by decide +kernel
private theorem _K27:FQ.allOk 10 c27=true:=by decide +kernel
private theorem _K28:FQ.allOk 4 c28=true:=by decide +kernel
private theorem _K29:FQ.allOk 3 c29=true:=by decide +kernel
private theorem _K30:FQ.allOk 13 c30=true:=by decide +kernel
private theorem _K31:FQ.allOk 18 c31=true:=by decide +kernel
private theorem _K32:FQ.allOkB 137438953472 10 c32=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private abbrev _P:=@FQ.S.P
private theorem _0{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c0 i).rs:=FQ.f14 _K0 i
private theorem _1{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c1 i).rs:=FQ.f15 _K1 i
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c2 i).rs:=FQ.f13 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c3 i).rs:=FQ.f14 _K3 i
private theorem _4{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c4 i).rs:=FQ.f13 _K4 i
private theorem _5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c5 i).rs:=FQ.f16 _K5 i
private theorem _6{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c6 i).rs:=FQ.f16 _K6 i
private theorem _7{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c7 i).rs:=FQ.f15 _K7 i
private theorem _8{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c8 i).rs:=FQ.f17 _K8 i
private theorem _9{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c9 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K9 i)
private theorem _10{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c10 i).rs:=FQ.f16 _K10 i
private theorem _11{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c11 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K11 i)
private theorem _12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c12 i).rs:=FQ.f16 _K12 i
private theorem _13{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c13 i).rs:=FQ.f13 _K13 i
private theorem _14{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c14 i).rs:=FQ.f15 _K14 i
private theorem _15{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c15 i).rs:=FQ.f15 _K15 i
private theorem _16{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c16 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K16 i)
private theorem _17{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c17 i).rs:=FQ.f12 _K17 i
private theorem _18{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c18 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K18 i)
private theorem _19{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c19 i).rs:=FQ.f15 _K19 i
private theorem _20{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (FQ.getC c20 i).rs:=FQ.f17 _K20 i
private theorem _21{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c21 i).rs:=_ae [x0,x1] _ (FQ.f2 _K21 i)
private theorem _22{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c22 i).rs:=FQ.f11 _K22 i
private theorem _23{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (FQ.getC c23 i).rs:=FQ.f16 _K23 i
private theorem _24{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c24 i).rs:=_ae [x0] _ (FQ.f1 _K24 i)
private theorem _25{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c25 i).rs:=FQ.f14 _K25 i
private theorem _26{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c26 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K26 i)
private theorem _27{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c27 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K27 i)
private theorem _28{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c28 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K28 i)
private theorem _29{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c29 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K29 i)
private theorem _30{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c30 i).rs:=FQ.f13 _K30 i
private theorem _31{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (FQ.getC c31 i).rs:=FQ.f18 _K31 i
private theorem _32{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c32 i).rs:=FQ.fB10 _K32 i
end _FQCerts
section UnitPointGOver51263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointGOver51263
section UnitStationaryA128Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stA128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .a P ⟨32703153,1351701,-29139949,7402007,7168567,-5893670,-1424432,0,4457824,50,0,5000000000,-6811545,2139752,365567,0,356622⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.pay.pole.1;have D:=h.so;have F:=h.cz;have J:=h.q.he.1;have K:=h.q.hv.2;have V:=h.q.hL;have W:=h.q.hr;have d:=h.q.hi;have f:=h.q.he.2;have j:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_4 0 z A J K W B D F un ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_4 1 z A J j K D F C un ezr z0x0 z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_4 2 z A W B F C re ut erz z0x0 z0x1 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_0 0 z A d B F C z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_0 1 z A J K B D F C un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A J K B D F C un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A J K B D F C un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A J K B D F C un ezr z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 1 z A J K B D F C un ezr z0x0 z0x1 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_0 2 z A J K W B D un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_0 3 z A J j K D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_0 4 z A W B C re ut hmin erz z0x0 z0x1 z0x3 z0x4 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_1 0 z A d B C hmin z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_1 1 z A J K B D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_1 1 z A J K B D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_1 1 z A J K B D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_1 1 z A J K B D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_1 1 z A J K B D C un hmin ezr z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
  ·exact _P fun z=>_0 5 z A V J K W B F un ut hmin ezr erz z0x0 z0x1
  ·exact _P fun z=>_0 6 z A V J K W B un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact _P fun z=>_0 7 z A V J K B F un ut hmin ezr erz hz.hw z0x0 z0x1
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·exact _26 0 j ez kwz d0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact _P fun z=>_0 8 z A V J K B D F uk hmin z0x0 z0x2 d0x0 d2x0 d3x0
      ·rcases step53 k (-1) with d4x0|d4x0
       ·exact _P fun z=>_0 9 z A V J j K D F C ut hmin z0x0 z0x2 d0x0 d4x0
       ·exact _P fun z=>_0 10 z A V d B D F C ut hmin z0x0 z0x2 d0x0 d2x0 d4x0
      ·exact _P fun z=>_1 2 z A V f B D F C ut hmin ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact _P fun z=>_1 2 z A V f B D F C ut hmin ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact _P fun z=>_1 2 z A V f B D F C ut hmin ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact _P fun z=>_1 2 z A V f B D F C ut hmin ez z0x0 z0x2 d2x0 d3x1 d3x2
      ·exact _P fun z=>_1 2 z A V f B D F C ut hmin ez z0x0 z0x2 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_0 11 z A V d B F C hmin z0x0 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases splitMultiple53 hwke (by decide) (0) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact _P fun z=>_0 12 z A V J d B F un ut hmin z0x0 z0x2 d0x0 d1x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact _28 0 d1x1 d2x0 d3x0 ve
     ·exact _P fun z=>_0 13 z A V J d B F un ut uv hmin z0x0 z0x2 d1x0 d2x0
  ·exact _P fun z=>_0 14 z A V K B D un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact _P fun z=>_0 15 z A V K h.q.hK B F un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_1 3 z h.q.hc B A h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact _P fun z=>_10 0 z h.q.hc B A h.q.hv.2 h.q.ha h.bi h.so h.cz un ut av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_1 4 z h.q.hc B A h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x0 z0x2 d0x0
   ·exact _P fun z=>_10 1 z h.q.hc B A h.q.ha h.bi h.so h.cz un ut av hmin hg ie z0x1 z0x2 d0x0
  ·exact _P fun z=>_1 5 z A h.bi h.so h.cz un ut uv cm hmin ie gr her z0x0 z0x1 z0x2
  ·exact _P fun z=>_1 6 z B A h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.cz;have C:=h.so;have D:=h.q.he.2;have F:=h.q.hv.2;have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_8 0 z J D F h.q.ha A C B un ut av hmin hg hk lmu wax0 wax1 d0x0
    ·exact _P fun z=>_10 2 z J D F A C B un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_8 1 z J D F h.q.ha A C B un ut av hmin hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_10 3 z J D F A C B un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_8 2 z J D F h.q.ha A C B un ut av hmin hg hk lmu wax0 wax3 d0x0
    ·exact _P fun z=>_10 4 z J D F A C B un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact _P fun z=>_1 7 z J h.q.hr A B un ut uk hmin ie hs g0x0 wax0 wax2 d0x0 d2x0
      ·exact _P fun z=>_1 8 z J A C B re un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0 d2x0
     ·exact _P fun z=>_1 9 z J D h.q.hv.1 F A C B un ut hmin hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 D vr d1x0
     ·exact _P fun z=>_1 10 z J F A C B h.pay.pole.1 hmin ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_8 3 z D F h.q.ha A C B re un ut av cm hmin hk lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact _P fun z=>_10 5 z D F A C B un ut uv cm hmin hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact _21 1 hmin g0x0 d2x0
     ·exact _P fun z=>_10 6 z D F A C B re un ut hmin hk rv g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (1) with d4x0|d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact _P fun z=>_10 7 z h.q.hr A B un ut uk cm hmin ie hs y d0x0 d1x0 d2x0 d3x0 d5x0
        ·exact _P fun z=>_10 8 z A C B re un ut cm hmin hk y d1x0 d1x1 d2x0 d3x0 d4x0 d5x0
       ·exact _P fun z=>_10 9 z D h.q.hv.1 F A C B un ut cm hmin hk y d1x0 d1x1 d2x0 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _21 0 D vr d4x0
       ·exact _P fun z=>_10 10 z F A C B h.pay.pole.1 cm hmin ie hk y d1x0 d1x1 d2x0 d3x0 d3x5 d4x0
     ·exact _P fun z=>_10 11 z D F A C B re un ut cm hmin hk rv y d1x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hv.2;have B:=high.eq;have C:=h.cz;have D:=h.q.he.2;have F:=h.bi;have J:=h.q.hc;have K:=h.q.hL;have V:=h.q.hv.1;have W:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _16 0 V A h.q.ha h.b0 h.so hmin hg hw B wax0
   ·exact _16 1 V A h.q.ha h.b0 h.so hmin hg hw B wax0
   ·exact _P fun z=>_10 12 z J V A h.so C un ut hmin hg ie la hw B wax0 wax1 wax2
   ·exact _P fun z=>_10 13 z J K D A F C un ut uv av hmin hg la B wax0 wax1
   ·exact _P fun z=>_10 14 z J D A F C un ut uv av hmin hg la B wax0 wax1 wax3
   ·exact _P fun z=>_10 15 z J K D A F C un ut uv av hmin hg la B wax0 wax2
   ·exact _P fun z=>_10 16 z J D V A F C un ut hmin lm B W g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact _P fun z=>_10 17 z J K D V A F C un ut hmin lm B W g0x0 wax0 wax1
    ·exact _P fun z=>_10 18 z J K D V A F C un ut hmin lm B W g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_10 19 z K D A F C un ut av hmin lm la B W g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_10 20 z K D A h.q.ha F C un ut av cm hmin la B W g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_8 4 z K D A F C un ut av yn ya hmin la B W g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryA128Bound64
section UnitStationaryE32Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE32gap0x64:EvenRules53 32 ⟨194682818,92332689,-100466933,50738830,30443528,-48709034,-46679539,0,12177321,37558602,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact _P fun z=>_32 0 z h.q.hc h.q.hv.1 h.b0 h.bi h.so un ut erz kz d0x0
  ·exact _P fun z=>_32 1 z h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut erz d0x0
  ·exact _P fun z=>_32 2 z h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with d0x0|d0x0
  ·exact _P fun z=>_22 0 z h.q.hc h.q.hv.1 h.q.hr h.bi h.so un ut ue hg hw d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact _P fun z=>_22 1 z h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw d0x0 d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·exact _P fun z=>_22 2 z h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d1x0 d1x2 d1x3 d2x0
    ·exact _P fun z=>_22 3 z h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg hw d1x0 d2x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.bi;have C:=h.q.hc;have D:=h.q.hi;have F:=h.pay.pole.1;have J:=h.q.hv.1;have K:=h.so;have V:=h.q.he.2;have W:=high.w5;have d:=h.q.hv.2;have f:=h.b0;have j:=h.q.he.1;have l:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact _16 2 V J d h.q.ha f K hg A d0x0 d1x0
   ·exact _P fun z=>_22 4 z V J d B un ut cm hg l d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact _P fun z=>_17 0 z C j J f B K un lm A d0x0 d1x0 d2x0
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact _P fun z=>_17 1 z C V J d h.q.ha un ut hg la A d4x0 d5x0
       ·rcases step53 a (0) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·exact _P fun z=>_17 2 z C J K un ut hg ie la hw A d6x0 d7x0
         ·exact _P fun z=>_17 3 z C j D B un ut av A d1x0 d5x0 d6x0 d7x0
        ·rcases step53 k (19) with d7x0|d7x0
         ·rcases step53 w (38) with d8x0|d8x0
          ·exact _P fun z=>_17 4 z C D J B K un ut hg la A d6x0 d8x0
          ·exact _16 3 J f K ie A d1x0 d2x0 d5x0 d7x0 d8x0
         ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
          ·exact _P fun z=>_17 5 z C D B un ut A d1x0 d2x0 d4x0 d5x0 d7x0 d8x0
          ·exact _P fun z=>_17 6 z C D B F un ie la A d1x0 d2x0 d5x0 d8x0
      ·exact _11 0 J ie A W d0x0 d1x0 d2x0 d3x0 d4x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_17 7 z C V D B un ut A d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact _P fun z=>_17 8 z C j D B un ut A d0x0 d1x0 d2x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_17 9 z C V D B F un A d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact _P fun z=>_17 10 z C D B F un ie A d0x0 d1x0 d2x0 d4x0 d5x0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·exact _21 2 ay d2x1 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·rcases step53 r (26) with d6x0|d6x0
        ·exact _11 1 J d f K hg A d2x1 d4x0 d6x0
        ·exact _P fun z=>_22 5 z C V J d B K F un hg d5x0 d6x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases splitGap53 h.q.hp (by decide) (13) with d7x0|d7x0
         ·exact _P fun z=>_22 6 z C V D B F un hg d4x0 d5x0 d6x0 d7x0
         ·exact _P fun z=>_22 7 z C j D J B K F un hg d4x0 d7x0
        ·exact _24 0 d2x1 d6x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact _24 1 d2x0 d5x0
       ·exact _P fun z=>_4 3 z C D B F un ya ie A d1x0 d2x2 d3x0 d4x0 d5x1
       ·exact _P fun z=>_4 4 z C D B F un ya ie A d1x0 d2x2 d3x0 d4x0 d5x1
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact _11 2 J ie A d1x0 d2x1 d2x2 d4x0 d6x0
        ·exact _P fun z=>_4 5 z C D B F un ya ie A d1x0 d2x2 d3x0 d5x1 d6x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact _11 2 J ie A d1x0 d2x1 d2x2 d4x0 d6x0
        ·exact _P fun z=>_4 5 z C D B F un ya ie A d1x0 d2x2 d3x0 d5x1 d6x0
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _24 1 d2x0 d3x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _21 2 ay d2x1 d4x0
      ·rcases step53 w (43) with d5x0|d5x0
       ·rcases step53 k (21) with d6x0|d6x0
        ·exact _16 4 V J f K hg A d0x0 d2x2 d5x0 d6x0
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _16 5 V D f K hg A d2x2 d5x0 d6x0 d8x0
          ·exact _P fun z=>_17 11 z C V D B F un hg A d2x1 d5x0 d7x0 d8x0
         ·exact _24 0 d2x1 d7x1
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_17 12 z C V J f B K F un hg A d2x2 d6x0
        ·exact _P fun z=>_17 13 z C D B F un ie A d1x0 d3x1 d3x2 d5x0 d6x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
        ·exact _21 2 ay d2x1 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _16 6 V D J f K hg A d2x2 d5x0 d7x0
         ·exact _P fun z=>_17 14 z C D B F un A d0x0 d1x0 d3x1 d4x0 d5x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_17 15 z C V D J B K F un hg A d2x2 d6x0
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (58) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact _29 0 D d3x1 d4x0 d9x0
           ·exact _P fun z=>_17 16 z C D B F un A d0x0 d1x0 d4x0 d6x0 d7x0 d9x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact _29 0 D d3x1 d4x0 d9x0
           ·exact _P fun z=>_17 16 z C D B F un A d0x0 d1x0 d4x0 d6x0 d7x0 d9x0
         ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d8x0|d8x0
          ·exact _21 3 ay d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·exact _9 0 V hg lm d3x1 d4x0 d7x0 d9x0
           ·exact _P fun z=>_22 8 z C D B F un W d1x0 d3x1 d4x0 d6x0 d9x0
      ·exact _24 0 d2x1 d4x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _21 2 ay d2x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_17 17 z C J d K F un hg ie hw A d3x1 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_17 18 z C B F un ie lm A d1x0 d2x1 d5x0 d6x0 d8x0
          ·exact _11 3 D ay ie A d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_4 6 z C d B F un ya A W d1x0 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact _18 0 J d ie W d1x0 d5x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·rcases step53 w (45) with d11x0|d11x0
             ·exact _P fun z=>_22 9 z C D B F un hg ie d5x0 d6x0 d8x0 d11x0
             ·exact _P fun z=>_22 10 z C B F un W d1x0 d3x2 d6x0 d9x0 d10x0 d11x0
            ·rcases step53 k (27) with d11x0|d11x0
             ·exact _P fun z=>_22 11 z C B F un ie W d1x0 d5x0 d6x0 d10x0 d11x0
             ·exact _P fun z=>_22 12 z C j D B F un W d1x0 d5x0 d6x0 d11x0
        ·exact _24 0 d2x1 d6x1
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _21 2 ay d2x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_17 17 z C J d K F un hg ie hw A d3x1 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_17 18 z C B F un ie lm A d1x0 d2x1 d5x0 d6x0 d8x0
          ·exact _11 3 D ay ie A d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact _P fun z=>_4 6 z C d B F un ya A W d1x0 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact _18 0 J d ie W d1x0 d5x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·rcases step53 w (45) with d11x0|d11x0
             ·exact _P fun z=>_22 9 z C D B F un hg ie d5x0 d6x0 d8x0 d11x0
             ·exact _P fun z=>_22 10 z C B F un W d1x0 d3x2 d6x0 d9x0 d10x0 d11x0
            ·rcases step53 k (27) with d11x0|d11x0
             ·exact _P fun z=>_22 11 z C B F un ie W d1x0 d5x0 d6x0 d10x0 d11x0
             ·exact _P fun z=>_22 12 z C j D B F un W d1x0 d5x0 d6x0 d11x0
        ·exact _24 0 d2x1 d6x1
   ·exact _P fun z=>_17 19 z J f B K un ut lm la A l d1x0 d1x1
   ·exact _P fun z=>_17 20 z J f B K un ut lm la A l d1x0 d1x1
   ·exact _P fun z=>_17 21 z D J B K un ut cm lm la A l d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE32Bound64
section UnitStationaryE64Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stE64high0x64:EvenRules53 64 ⟨32402856,16200099,-25212982,7176745,5430346,-1874773,-7284340,1178919,1961709,50,0,5000000000,370,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact _P fun z=>_17 22 z h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so un ut yn ezr erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.q.hi;have D:=h.q.he.2;have F:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_4 7 z A h.q.hv.1 h.q.hr B h.so re un ut ue yn hg d2x0
    ·exact _P fun z=>_4 8 z A D C B h.so un ut yn hg hw d1x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact _P fun z=>_4 9 z A D C B F yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact _P fun z=>_4 10 z A D C B F yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact _28 1 D d1x3 d2x0 d3x0 d4x0
      ·exact _P fun z=>_4 11 z A C B h.so F yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact _26 1 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_4 12 z A D C B un ut uv yn hg d0x0 d1x0 d2x0
    ·exact _P fun z=>_4 13 z A D C B un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact _P fun z=>_4 14 z A D C B h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_4 15 z A D C B F yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact _26 2 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_4 16 z A D C B un ut uv yn hg d2x0 d3x0 d4x0
      ·exact _P fun z=>_4 17 z A D C B un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact _P fun z=>_4 18 z A D C B h.so un ut yn hg hw d2x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>_4 19 z A D C B F yn hg d2x0 d5x0 d5x3 d5x5 d6x0
        ·exact _26 3 h.q.hv.2 hw d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>_4 20 z A D C B un ut uv yn hg d4x0 d5x0 d6x0
        ·exact _P fun z=>_4 21 z A D C B un ut uv yn hg hw d5x0 d6x0
       ·rcases step53 k (5) with d6x0|d6x0
        ·exact _P fun z=>_4 22 z A C B h.so un ut yn hg ie hw d5x0 d6x0
        ·exact _P fun z=>_4 23 z A D C B h.so un ut uv yn hg hw d6x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.bi;have C:=h.q.hc;have D:=h.q.hi;have F:=h.pay.pole.1;have J:=h.q.hv.1;have K:=h.q.he.2;have V:=h.q.he.1;have W:=high.w5;have d:=h.so;have f:=h.q.hv.2;have j:=h.q.ha;have l:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact _P fun z=>_4 24 z K J j B un ut yn cm hg la A d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact _P fun z=>_4 25 z C V D B d av ay A d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact _P fun z=>_4 26 z C V D J B d un ut yn hg d2x0 d5x0
       ·exact _P fun z=>_4 27 z C D B un ut yn A d0x0 d1x0 d2x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d5x0|d5x0
       ·exact _21 2 ay d4x1 d5x0
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact _16 7 J h.b0 d hg ie A d1x0 d2x0 d4x1 d6x0
        ·exact _P fun z=>_4 28 z C K D B d F ut hg d0x0 d1x0 d5x0 d6x0
      ·exact _P fun z=>_4 29 z C K D J B d F ut ay hg A d1x0 d4x2
     ·exact _P fun z=>_4 30 z J f d un ut yn ie la hw A d1x0 d3x0 d3x1
     ·exact _11 4 J f j h.b0 d hw A d1x0 d3x0
     ·exact _11 5 J f j h.b0 d hw A d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _P fun z=>_4 31 z C V D B av yn ay lm A d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·rcases step53 r (42) with d6x0|d6x0
        ·exact _18 1 J f j hg lm A d3x1 d6x0
        ·exact _P fun z=>_2 0 z C B F ut yn A d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
       ·rcases step53 r (42) with d6x0|d6x0
        ·exact _18 1 J f j hg lm A d3x1 d6x0
        ·exact _P fun z=>_2 1 z C j B F ut yn hg A d0x0 d3x2 d4x0 d5x0 d6x0
      ·exact _P fun z=>_2 2 z C D B F ut ay A d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases step53 k (53) with d4x0|d4x0
      ·exact _11 6 K lm A d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·rcases step53 p (189) with d6x0|d6x0
        ·rcases step53 a (0) with d7x0|d7x0
         ·exact _16 8 K lm A d0x0 d2x0 d3x1 d3x3 d4x0 d6x0 d7x0
         ·exact _9 1 K hg lm d0x0 d3x1 d5x0 d7x0
        ·rcases step53 w (85) with d7x0|d7x0
         ·exact _P fun z=>_2 3 z C K D j B F ut yn hg A d0x0 d4x0 d7x0
         ·exact _18 2 K lm A d0x0 d2x0 d3x1 d5x0 d7x0
       ·rcases h.highCash64 high.toHigh53 with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
        ·exact _24 1 d3x0 d6x0
        ·exact _18 3 D A d0x0 d2x0 d3x1 d3x2 d5x0 d6x0
        ·exact _P fun z=>_2 4 z C D B F ut ay A d0x0 d1x0 d2x0 d3x1 d5x0 d6x2
        ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d7x0|d7x0
         ·exact _P fun z=>_2 5 z C D B F ut ay A d0x0 d1x0 d2x0 d3x1 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact _29 1 D d0x0 d3x1 d9x0
           ·rcases step53 p (156) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·exact _16 9 K A d0x0 d2x0 d3x1 d4x0 d5x0 d6x3 d10x0 d11x0
             ·exact _18 4 K hg A W d0x0 d3x1 d8x0 d11x0
            ·rcases step53 w (87) with d11x0|d11x0
             ·exact _P fun z=>_2 6 z C D B F ut hg d0x0 d4x0 d5x0 d7x0 d9x0 d11x0
             ·exact _9 2 K W d0x0 d2x0 d3x1 d8x0 d11x0
          ·exact _P fun z=>_2 7 z C D B F ut ay A W d0x0 d2x0 d3x1 d4x0 d8x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _11 7 J ay ie lm A d3x1 d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact _11 8 J ie lm A d1x0 d2x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact _18 5 K J f ya hg lm d4x0 d8x0
          ·exact _P fun z=>_2 8 z C B F ut ay A W d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
        ·exact _P fun z=>_0 16 z C V D B F ut ay A W d0x0 d2x0 d3x3 d5x0 d6x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact _11 8 J ie lm A d1x0 d2x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact _18 5 K J f ya hg lm d4x0 d8x0
          ·exact _P fun z=>_2 8 z C B F ut ay A W d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
        ·rcases step53 p (413) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact _16 10 V J ie lm A d2x0 d3x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact _16 11 J ie A W d2x0 d3x3 d6x0 d7x0 d8x0 d9x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact _P fun z=>_2 9 z C V D B F ut ay A d0x0 d2x0 d6x0 d9x0 d10x0
            ·exact _P fun z=>_2 10 z C V D B F ut ay A W d0x0 d2x0 d6x0 d10x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·exact _9 3 V ya hg A d3x1 d4x0 d9x0
           ·exact _P fun z=>_2 11 z C B F ut ie lm A d0x0 d2x0 d4x0 d6x0 d8x0 d9x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact _P fun z=>_2 12 z C B F ut ay A W d0x0 d2x0 d3x2 d6x0 d8x0 d9x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact _P fun z=>_2 9 z C V D B F ut ay A d0x0 d2x0 d6x0 d9x0 d10x0
            ·exact _P fun z=>_2 10 z C V D B F ut ay A W d0x0 d2x0 d6x0 d10x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _11 7 J ay ie lm A d3x1 d4x0
      ·rcases step53 p (386) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact _11 8 J ie lm A d1x0 d2x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact _18 5 K J f ya hg lm d4x0 d8x0
          ·exact _P fun z=>_2 8 z C B F ut ay A W d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
        ·exact _P fun z=>_0 16 z C V D B F ut ay A W d0x0 d2x0 d3x3 d5x0 d6x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact _11 8 J ie lm A d1x0 d2x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (21) with d8x0|d8x0
          ·exact _18 5 K J f ya hg lm d4x0 d8x0
          ·exact _P fun z=>_2 8 z C B F ut ay A W d0x0 d1x0 d2x0 d3x2 d7x0 d8x0
        ·rcases step53 p (413) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact _16 10 V J ie lm A d2x0 d3x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact _16 11 J ie A W d2x0 d3x3 d6x0 d7x0 d8x0 d9x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact _P fun z=>_2 9 z C V D B F ut ay A d0x0 d2x0 d6x0 d9x0 d10x0
            ·exact _P fun z=>_2 10 z C V D B F ut ay A W d0x0 d2x0 d6x0 d10x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·rcases step53 w (86) with d9x0|d9x0
           ·exact _9 3 V ya hg A d3x1 d4x0 d9x0
           ·exact _P fun z=>_2 11 z C B F ut ie lm A d0x0 d2x0 d4x0 d6x0 d8x0 d9x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact _P fun z=>_2 12 z C B F ut ay A W d0x0 d2x0 d3x2 d6x0 d8x0 d9x0
           ·rcases step53 w (88) with d10x0|d10x0
            ·exact _P fun z=>_2 9 z C V D B F ut ay A d0x0 d2x0 d6x0 d9x0 d10x0
            ·exact _P fun z=>_2 10 z C V D B F ut ay A W d0x0 d2x0 d6x0 d10x0
    ·exact _P fun z=>_2 13 z D j B d un ut yn lm la A d0x0 d2x0 d2x1
    ·exact _P fun z=>_2 14 z D j B d un ut yn lm la A d0x0 d2x0 d2x1
    ·exact _P fun z=>_2 15 z D B d un ut yn ya cm lm la A d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 w (76) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (1) with d3x0|d3x0
     ·exact _26 4 hg hw A d0x1 d0x3 d3x0
     ·exact _P fun z=>_2 16 z K D B F yn cm hg A d0x0 d0x1 d0x5 d2x0 d3x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact _26 5 A d0x1 d0x3 d1x0 d2x0 d3x0
     ·exact _26 6 hw A d0x1 d0x3 d1x0 d3x0
     ·exact _26 7 hw A d0x1 d0x3 d1x0 d3x0
     ·exact _26 8 hw A d0x1 d0x3 d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact _24 1 d0x4 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact _18 6 K f hg A l d0x0 d0x1 d4x0
      ·exact _P fun z=>_2 17 z C D B F yn ie A d0x0 d0x1 d0x5 d1x0 d2x0 d4x0
     ·exact _9 4 K D l d0x0 d0x1 d3x2
     ·exact _9 5 ie l d0x0 d0x1 d3x1
     ·exact _9 5 ie l d0x0 d0x1 d3x1
    ·exact _P fun z=>_2 18 z K D B d F yn A l d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact _18 7 K f A l d0x0 d0x1 d2x0 d3x0
     ·exact _P fun z=>_2 19 z D B d F yn ie A d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact _P fun z=>_2 20 z K D B d F yn cm A l d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryE64Bound64
section UnitStationaryG128Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨32703153,1351701,-29139949,6547841,8022734,-5139069,-3999576,0,225362,50,0,5000000000,-4204193,21,392457,2639,291833⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.cz;have C:=h.bi;have D:=h.q.hv.2;have F:=h.q.he.1;have J:=h.so;have K:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_0 17 z A h.q.hv.1 D h.q.hr C J B un ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_0 18 z A F h.q.hv.1 D J B K un ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_0 19 z A h.q.hr C B K re ut erz z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_1 11 z A h.q.hi C B K z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_1 12 z A F D C J B K ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_1 12 z A F D C J B K ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_1 12 z A F D C J B K ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_1 12 z A F D C J B K ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact _P fun z=>_1 12 z A F D C J B K ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact _P fun z=>_1 13 z A h.q.hL h.q.hX F h.q.hv.1 D h.q.hr C B un ut hmin erz z0x0 z0x1
  ·exact _P fun z=>_1 14 z A h.q.hL h.q.hX F D C B un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_1 15 z A h.q.hL h.q.hX F D C B un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_1 16 z A h.q.hL h.q.hX D C J B un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hv.2;have C:=h.so;have D:=h.cz;have F:=h.q.hL;have J:=h.bi;have K:=h.q.ha;have V:=h.q.hX;have W:=h.q.hc;have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_10 21 z W F V A B h.q.hK J C D un ut uv hmin hg z0x1 d0x0
   ·exact _P fun z=>_8 5 z W F V A B K h.q.hK J C D un ut av hmin hg z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_10 22 z W F V A B J C D un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (85) with d2x0|d2x0
     ·exact _27 0 A d B K h.b0 C hmin hg z0x0 d0x0 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·exact _P fun z=>_10 23 z W F B J C D un ut ie z0x0 z0x1 d1x0 d2x0 d3x0 d4x0 d5x0
        ·exact _P fun z=>_8 6 z F A B K J C D un ut hmin z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d5x1
        ·exact _P fun z=>_8 7 z F A B K J C D un ut hmin z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d5x1
        ·exact _P fun z=>_8 8 z F A B K J C D un ut hmin z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d5x1
       ·rcases splitMultiple53 hwke (by decide) (86) with d5x0|d5x0
        ·exact _18 8 A hmin hg z0x0 d0x0 d4x1 d4x3 d5x0
        ·exact _P fun z=>_8 9 z F A B J C D h.pay.pole.1 cm z0x0 z0x1 d0x0 d1x0 d3x0 d4x0 d4x1 d4x5 d5x0
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·exact _27 1 A d B K h.b0 C hg z0x0 d0x0 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact _P fun z=>_8 10 z F A B K J C D un ut cm z0x0 z0x1 d0x0 d1x0 d4x0 d5x0 d6x0
         ·exact _P fun z=>_8 11 z F A B J C D h.pay.pole.1 cm hg z0x0 z0x1 d0x0 d1x0 d3x0 d6x0 d6x1 d6x5
        ·rcases splitMultiple53 hwke (by decide) (107) with d6x0|d6x0
         ·exact _27 2 A d B K h.b0 C hg z0x0 d0x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact _P fun z=>_8 12 z F A B J C D un ut av cm hg z0x0 z0x1 d0x0 d1x0 d6x0 d7x0
          ·rcases step53 k (78) with d8x0|d8x0
           ·exact _P fun z=>_8 13 z W F A d B K C D un ut hg z0x0 z0x1 d0x0 d1x0 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exact _P fun z=>_8 14 z F A B J C D un ut av cm hg z0x0 z0x1 d0x0 d1x0 d8x0 d9x0
            ·exact _P fun z=>_8 15 z W F A B K J C D un ut av hg z0x0 z0x1 d0x0 d1x0 d9x0
    ·exact _P fun z=>_8 16 z F V A B K J C D un ut av cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _28 2 hmin z0x0 d0x0
   ·exact _P fun z=>_10 24 z V A B J C D un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_10 25 z F V A h.q.hi J D un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact _P fun z=>_10 26 z F V A h.q.hi J D un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact _P fun z=>_10 27 z F V A h.q.hi J D un ut uv cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.cz;have B:=h.bi;have C:=h.q.hc;have D:=h.so;have F:=h.q.he.2;have J:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_31 0 z C F J h.q.ha B D A un ut av hmin hg hk hX lmu wax0 wax1 d0x0
    ·exact _P fun z=>_8 17 z C F J B D A un ut uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_31 1 z C F J h.q.ha B D A un ut av hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_8 18 z C F J B D A un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_31 2 z C F J h.q.ha B D A un ut av hmin hg hk lmu wax0 wax2 wax3 d0x0
    ·exact _P fun z=>_8 19 z C F B D A un ut uv hmin hg ie hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact _P fun z=>_10 28 z C h.q.hr B A un ut uk hmin ie hs g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact _P fun z=>_10 29 z C h.q.hi D A re un ut hmin hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact _P fun z=>_10 30 z C B A re un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact _P fun z=>_10 31 z C F h.q.hv.1 J B D A un ut hmin hk g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 F vr d1x0
     ·exact _P fun z=>_5 0 z C J B D A h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_31 3 z F J h.q.ha B D A un ut av cm hmin hk hL hX lmu g0x0 y d0x0
   ·exact _P fun z=>_8 20 z F B D A re un ut cm hmin ie hk rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.q.hv.2;have D:=h.bi;have F:=h.q.hX;have J:=h.q.he.2;have K:=h.q.hL;have V:=h.so;have W:=h.q.hc;have d:=h.pay.pole.1;have f:=high.w2;have j:=h.q.ha;have l:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _16 0 l C j h.b0 V hmin hg hw A wax0
   ·exact _16 1 l C j h.b0 V hmin hg hw A wax0
   ·exact _P fun z=>_8 21 z W F l C V B un ut hmin hg ie la hw A wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact _P fun z=>_8 22 z W K F C D V B un ut uv ie A g0x0 wax0 wax1 d0x0 d1x0
     ·exact _P fun z=>_8 23 z W K F J C D V B un ut av hg la A wax0 wax1 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgre (by decide) (-44) with d2x0|d2x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
       ·exact _P fun z=>_8 24 z W K F C D V B un ut ie A g0x0 wax0 wax1 d1x0 d2x0 d3x0
       ·exact _27 3 J l C j h.b0 V hg A wax0 d0x0 d3x0
      ·exact _P fun z=>_8 25 z W K F J l C D B un ut hmin hg la A wax0 wax1 d2x0
     ·exact _18 9 J hmin hg A wax0 d0x0 d1x1 d1x3
   ·exact _P fun z=>_8 26 z W J C D V B un ut av hmin hg la A wax0 wax1 wax2 wax3
   ·exact _P fun z=>_8 27 z W K J C D V B un ut uv hmin hg la A wax0 wax1 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact _P fun z=>_8 28 z W F J C D B uv av hmin lm A f g0x0 wax0 wax1 wax2 d0x0
    ·exact _P fun z=>_8 29 z W F J l C D B d ut hmin A f g0x0 wax0 wax1 wax2 d0x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_8 30 z W F J j D B d ut hmin lm A g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact _9 6 J h.q.hi f d0x2 d1x0 d1x1
    ·exact _P fun z=>_8 31 z W F C D B d ut hmin ie lm A g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact _P fun z=>_8 31 z W F C D B d ut hmin ie lm A g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact _P fun z=>_20 0 z W K F J C D B un ut hmin lm A f high.w5 g0x0 wax0 y7
    ·exact _P fun z=>_20 1 z W K F J C D B un ut hmin lm A f high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _P fun z=>_20 2 z K F J C D V B un ut uv hmin la A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_20 3 z F J C D V B un ut uv hmin la A g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact _P fun z=>_20 4 z K F J C D B av hmin lm A f g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases splitMultiple53 hkpe (by decide) (45) with d3x0|d3x0
      ·exact _18 10 h.q.he.1 j hmin A g0x0 d0x0 d2x1 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exact _P fun z=>_20 5 z K F J D B d ut A g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d3x0 d4x0
       ·rcases splitMultiple53 hrp (by decide) (-49) with d5x0|d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·exact _18 11 J l C j lm g0x0 d5x0 d6x0
         ·exact _P fun z=>_20 6 z K F J j D B d ut A g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d6x0
        ·exact _P fun z=>_20 7 z K F D B d ut lm A g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d4x0 d5x0
     ·exact _P fun z=>_20 8 z K F J j D B d ut hmin lm A g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact _P fun z=>_20 9 z K F C D B d ut hmin ie lm A g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact _P fun z=>_20 9 z K F C D B d ut hmin ie lm A g0x0 g0x1 y d0x0 d1x0 d2x1
    ·exact _P fun z=>_20 10 z K F J C D B d hmin A f g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_20 11 z K F J C D V B un ut uv cm hmin la A g0x0 y d0x0
   ·exact _P fun z=>_20 12 z J C D V B un ut cm hmin la A f g0x0 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_20 13 z K F J C D B un ut cm hmin lm A f high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_20 14 z K F J C D V B un ut hmin lm la A f g0x0 g0x1 y
theorem stG128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5369850,6915713,-4480624,-3340829,0,188332,50,0,5000000000,-3594473,20,328055,0,253589⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_2 21 z A C B h.q.hr h.bi h.cz un ut ezr erz kz z0x1 z0x3
  ·exact _P fun z=>_0 20 z A h.q.hL C B h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact _P fun z=>_0 21 z A h.q.hL C B h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_0 22 z A h.q.hL C B h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_0 23 z A h.q.hL B h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hi;have C:=h.bi;have D:=h.cz;have F:=h.q.hL;have J:=h.so;have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_1 17 z K F A B h.q.hK C J D un ut uv hmin hg z0x1 d0x0
   ·exact _P fun z=>_5 1 z K F A B h.q.hK C J D un ut uv av hmin hg z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_1 18 z K F A B C J D un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (86) with d2x0|d2x0
     ·exact _P fun z=>_5 2 z K F A B C J D un ut av hmin hg z0x0 z0x1 d0x0 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exact _P fun z=>_5 3 z F A B C J D un ut uv av cm z0x0 z0x1 d0x0 d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (79) with d4x0|d4x0
       ·exact _P fun z=>_5 4 z K F A B C J D un ut av hg z0x0 z0x1 d0x0 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exact _P fun z=>_5 5 z F A B C J D un ut uv av cm z0x0 z0x1 d0x0 d4x0 d5x0
        ·rcases step53 r (177) with d6x0|d6x0
         ·exact _P fun z=>_5 6 z K F A B C J D un ut av hg z0x0 z0x1 d0x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact _P fun z=>_5 7 z F A B C J D un ut uv av cm z0x0 z0x1 d0x0 d6x0 d7x0
          ·exact _P fun z=>_5 8 z K F A B C J D un ut uv av hg z0x0 z0x1 d0x0 d7x0
    ·exact _P fun z=>_5 9 z F A B C J D un ut uv av cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _28 2 hmin z0x0 d0x0
   ·exact _P fun z=>_1 19 z A B C J D un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_1 20 z F A B C D un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact _P fun z=>_1 21 z F A B C D un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact _P fun z=>_1 22 z F A B C D un ut uv cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=h.bi;have C:=h.cz;have D:=h.q.he.2;have F:=h.so;have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 15 z J D A B F C un ut uv av hmin hg hs hL wax0 wax1 d0x0
    ·exact _P fun z=>_5 10 z J D A B F C un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 16 z J D A B F C un ut uv av hmin hg hs wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_5 11 z J D A B F C un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 17 z J D A B F C un ut uv av hmin hg hs lmu wax0 wax3 d0x0
    ·exact _P fun z=>_5 12 z J D A B F C un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact _P fun z=>_1 23 z J A h.q.hr h.q.hs B C un ut ue hmin hs g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 D vr d1x0
     ·exact _P fun z=>_1 24 z J A B F C h.pay.pole.1 hmin ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_20 18 z D A B F C un ut uv av cm hmin hs hL lmu g0x0 y d0x0
   ·exact _P fun z=>_5 13 z D A B F C un ut uv cm hmin hs rv lmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=high.eq;have C:=h.cz;have D:=h.bi;have F:=h.q.he.2;have J:=h.q.hc;have K:=h.q.hL;have V:=high.w2;have W:=h.pay.pole.1;have d:=h.so;have f:=h.q.ha;have j:=h.q.hv.2;have l:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have:=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _16 0 h.q.hv.1 j f h.b0 d hmin hg hw B wax0
   ·exact _16 1 h.q.hv.1 j f h.b0 d hmin hg hw B wax0
   ·exact _P fun z=>_5 14 z J h.q.hv.1 j d C un ut hmin hg ie la hw B wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact _P fun z=>_5 15 z J K A D d C un ut uv ie B g0x0 wax0 wax1 d0x0 d1x0
     ·exact _P fun z=>_5 16 z J K F A D d C un ut uv av hg B wax0 wax1 d1x0
    ·exact _P fun z=>_5 17 z J K F A D C un ut av hmin hg la B wax0 wax1 d0x0
   ·exact _P fun z=>_5 18 z J F A D d C un ut uv av hmin hg B wax0 wax1 wax3
   ·exact _P fun z=>_5 19 z J K F A D d C un ut uv av hmin hg B wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact _P fun z=>_1 25 z J F A j D C uv hmin V l g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_5 20 z J A f D C W ut hmin lm B g0x0 wax0 wax1 wax2 d0x2 d1x0
     ·exact _P fun z=>_5 21 z J F A D C W hmin B V g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_5 22 z J F A f D C W ut hmin lm B g0x0 wax0 wax1 wax2 d1x0
     ·exact _9 6 F A V d0x2 d1x0 d1x1
    ·exact _P fun z=>_5 23 z J A D C W ut hmin ie lm B g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact _P fun z=>_5 23 z J A D C W ut hmin ie lm B g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_1 26 z J K F A j D C uv hmin V l g0x0 wax0 y7 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_5 24 z J K A f D C W ut hmin lm B g0x0 wax0 y7 d0x2 d1x0
      ·exact _P fun z=>_5 25 z J K F A D C W hmin B V g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_5 26 z J K F A f D C W ut hmin lm B g0x0 wax0 y7 d1x0
      ·exact _9 6 F A V d0x2 d1x0 d1x1
     ·exact _P fun z=>_5 27 z J K A D C W ut hmin ie lm B g0x0 wax0 y7 d0x1 d0x2
     ·exact _P fun z=>_5 27 z J K A D C W ut hmin ie lm B g0x0 wax0 y7 d0x1 d0x2
    ·exact _P fun z=>_1 27 z J K F A D C un ut uv hmin V l g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _P fun z=>_5 28 z K F A D d C un ut uv av hmin B g0x0 g0x1 y d0x0
   ·exact _P fun z=>_5 29 z F A D d C un ut uv av hmin B g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact _P fun z=>_5 30 z K F A f D C un ut hmin lm B g0x0 g0x1 y d0x0 d1x0
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact _24 1 d1x4 d2x0
     ·rcases splitMultiple53 hrp (by decide) (-43) with d3x0|d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exact _11 9 F j B V g0x0 d1x0 d1x1 d3x0 d4x0
       ·rcases splitMultiple53 hkpe (by decide) (52) with d5x0|d5x0
        ·exact _16 12 A ie B V g0x0 d0x0 d1x0 d1x1 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·exact _P fun z=>_5 31 z K F A D C W B V g0x0 g0x1 y d1x0 d1x1 d1x5 d5x0 d6x0
         ·exact _P fun z=>_12 0 z K F A D C W B V g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d6x0
      ·exact _P fun z=>_12 1 z K A D C W hmin ie B g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d3x0
     ·exact _9 4 F A V d1x0 d1x1 d2x2
     ·exact _9 5 ie V d1x0 d1x1 d2x1
     ·exact _9 5 ie V d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_12 2 z K F A D d C un ut uv av cm hmin B g0x0 y d0x0
   ·exact _P fun z=>_12 3 z F A D d C un ut cm hmin la B V g0x0 y d0x0 d0x1
   ·exact _P fun z=>_1 28 z K F A D C un ut uv cm hmin V l g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_12 4 z K F A D d C un ut uv av hmin B V g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryG128Bound64
section UnitStableA3263
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableA32_0_63:Rules53 .a 32 ⟨100000360,350,-93793538,42022439,35557630,-77579469,-9697440,0,20177992,50917874,0,150000500,-33915932,9697440,2424360,0,1616240⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.pay.pole.1;have D:=h.q.hv.1;have F:=h.cz;have J:=h.so;have K:=h.q.hL;have V:=h.q.hv.2;have W:=h.q.hi;have d:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_2 22 z A D V B J F re ez ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_2 23 z A h.q.he.1 D J F C un ez ezr z0x0 z0x1 z0x3 d1x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact _P fun z=>_2 24 z A W B F C re un ezr z0x0 z0x1 z0x3 d1x0 d2x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
      ·exact _P fun z=>_1 29 z A D B F C ut ay ez erz z0x0 z0x1 z0x3 d0x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact _P fun z=>_2 25 z A V B J F C ut z0x0 z0x1 z0x3 d1x0 d2x0 d4x0
       ·exact _P fun z=>_2 26 z A D B F C ut ez erz z0x0 z0x1 z0x3 d2x0 d4x0
   ·exact _P fun z=>_0 24 z A D B J F C ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 24 z A D B J F C ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 24 z A D B J F C ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 24 z A D B J F C ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_0 24 z A D B J F C ut ez erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_2 27 z A D V B J re ez ezr z0x0 z0x1 z0x3 z0x4 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_2 28 z A h.q.he.1 D J C un ez ezr z0x0 z0x1 z0x3 z0x4 d1x0
    ·rcases step53 r (0) with d2x0|d2x0
     ·exact _P fun z=>_2 29 z A W B C re un ezr z0x0 z0x1 z0x3 z0x4 d1x0 d2x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
      ·exact _P fun z=>_1 30 z A D B C ut ay ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact _P fun z=>_2 30 z A V B J C ut z0x0 z0x1 z0x3 z0x4 d1x0 d2x0 d4x0
       ·exact _P fun z=>_2 31 z A D B C ut ez erz z0x0 z0x1 z0x3 z0x4 d2x0 d4x0
   ·exact _P fun z=>_0 25 z A D B J C ut ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_0 25 z A D B J C ut ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_0 25 z A D B J C ut ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_0 25 z A D B J C ut ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
   ·exact _P fun z=>_0 25 z A D B J C ut ez erz z0x0 z0x1 z0x3 z0x4 d0x1 d0x2
  ·exact _P fun z=>_13 0 z A K D V h.q.hr B F un ut ez erz z0x0 z0x1
  ·exact _P fun z=>_13 1 z A K D V h.q.hr B un ut ez erz z0x0 z0x1 z0x2
  ·exact _P fun z=>_13 2 z A K D V h.q.hr B F un ut ez erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact _9 7 D ez kwz z0x0 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_13 3 z A K h.q.he.1 D J F un ut ez z0x0 z0x2 d0x0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact _P fun z=>_13 4 z A K V B J F uv uk ez kz z0x2 d0x0 d2x0
     ·rcases step53 a (1) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact _P fun z=>_13 5 z A K W B F C ut z0x0 z0x2 d0x0 d1x0 d4x0 d5x0
        ·exact _P fun z=>_0 26 z A K W B F C ut ez z0x0 z0x2 d2x1 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact _P fun z=>_13 6 z A K V B F C kz z0x0 z0x2 d0x0 d4x0 d4x5 ve
      ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
       ·exact _21 4 ay d3x0 d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact _P fun z=>_13 7 z A K W B F C ut z0x0 z0x2 d0x0 d1x0 d5x0 d6x0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact _24 2 d3x0 d6x1
        ·rcases step53 w (0) with d6x0|d6x0
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·exact _P fun z=>_13 8 z A K W B F C ut ez z0x0 z0x2 d5x0 d6x0 d7x0
          ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d7x0
           exact _24 2 d3x0 d7x1
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact _P fun z=>_13 9 z A K V B J F C ut z0x0 z0x2 d1x0 d5x0 d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·exact _9 8 D h.b0 J ez d6x0 d7x0 d8x0
           ·exact _P fun z=>_13 10 z A K W B F C ut ez z0x0 z0x2 d6x0 d7x0 d8x0
     ·exact _P fun z=>_0 27 z A K d D B J F C ut ez z0x0 z0x2 d2x1 d2x2
     ·exact _P fun z=>_0 27 z A K d D B J F C ut ez z0x0 z0x2 d2x1 d2x2
     ·exact _P fun z=>_0 27 z A K d D B J F C ut ez z0x0 z0x2 d2x1 d2x2
     ·exact _P fun z=>_0 27 z A K d D B J F C ut ez z0x0 z0x2 d2x1 d2x2
     ·exact _P fun z=>_0 27 z A K d D B J F C ut ez z0x0 z0x2 d2x1 d2x2
  ·exact _P fun z=>_13 11 z A K D V B un ut ez kz kwz z0x0 z0x1 z0x2
  ·exact _P fun z=>_13 12 z A K D V B J F un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hL;have C:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_0 28 z B A C h.q.hv.2 h.q.hK h.bi h.so h.cz un ut cm hg z0x1 d0x0
   ·exact _P fun z=>_1 31 z B A C h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_0 29 z B A C h.q.hv.2 h.bi h.so h.cz un ut cm hg z0x0 z0x2 d0x0
   ·exact _P fun z=>_14 0 z B A C h.q.ha h.bi h.so h.cz un ut cm hg ie z0x1 z0x2 d0x0
  ·exact _P fun z=>_0 30 z A h.bi h.so h.cz un ut cm ie ef gr her z0x0 z0x1 z0x2
  ·exact _P fun z=>_0 31 z B A h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.bi;have B:=h.so;have C:=h.cz;have D:=h.q.hv.1;have F:=h.q.he.2;have J:=h.q.hv.2;have K:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 5 z K F D J h.q.ha A B C un ut hg hk hL wax0 wax1 d0x0
    ·exact _P fun z=>_14 1 z K F D J A B C un ut hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 6 z K F D J h.q.ha A B C un ut hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 2 z K F D J A B C un ut hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 7 z K F D J h.q.ha A B C un ut hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 3 z K F D J A B C un ut hg hk wax0 wax1 wax3 d0x0
   ·rcases step53 w (1) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact _9 9 D h.q.hs re ie hk d0x0 d2x0
      ·exact _P fun z=>_3 0 z K A B C re un ut hk g0x0 wax0 wax2 d0x0 d1x0 d2x0
     ·have vr:=hv d1x0
      exact _P fun z=>_3 1 z K F J A B C h.pay.pole.1 hk g0x0 wax0 wax2 d1x0 d1x5 vr
    ·exact _P fun z=>_3 2 z K F D A B C un ut ie hk g0x0 wax0 wax2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_12 8 z F D h.q.ha A B C re un ut cm ie hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact _24 3 g0x0 d1x0
    ·exact _P fun z=>_14 4 z F D A B C re un ut ie hk lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_14 5 z F D J A B C un ut hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases step53 w (1) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 k (-1) with d5x0|d5x0
        ·exact _9 9 D h.q.hs re ie hk d3x0 d5x0
        ·exact _P fun z=>_14 6 z A B C re un ut hk y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0 d5x0
       ·have vr:=hv d4x0
        exact _P fun z=>_14 7 z F J A B C h.pay.pole.1 hk y d1x0 d1x1 d2x0 d2x1 d4x0 d4x5 vr
      ·exact _P fun z=>_14 8 z F D A B C un ut ie hk y d1x0 d1x1 d2x0 d2x1 d3x0
    ·exact _P fun z=>_14 9 z D J A B C re un ut cm ie hk lmu y d0x0 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.1;have C:=h.cz;have D:=h.q.he.2;have F:=h.q.hv.2;have J:=h.bi;have K:=h.q.hc;have V:=h.q.hL;have W:=h.q.ha;have d:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _11 10 B F W h.b0 d hg hw A wax0
   ·exact _11 11 B F W h.b0 d hg hw A wax0
   ·exact _P fun z=>_14 10 z K B F d C un ut hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_14 11 z K V D B F W J C un ut hg la A wax0 wax1
   ·exact _P fun z=>_14 12 z K D B F W J C un ut hg la A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
    ·exact _16 13 D B F W h.b0 d hg A wax0 d0x0
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (20) with d3x0|d3x0
       ·exact _27 4 B h.b0 d ay ie A g0x0 wax0 d0x0 d1x0 d3x0
       ·exact _P fun z=>_3 3 z K V D h.q.hi J C un ut g0x0 wax0 wax2 d0x0 d2x0 d3x0
      ·exact _P fun z=>_14 13 z K V D F J d C h.pay.pole.1 hg A wax0 wax2 d2x0 d2x1 d2x5
     ·rcases step53 k (20) with d2x0|d2x0
      ·exact _P fun z=>_12 9 z K V D B F d C un ut ya hg A wax0 wax2 d1x0 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact _P fun z=>_12 10 z K V D J d C un ut ya A g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact _21 5 ya d1x0 d3x1
   ·exact _P fun z=>_14 14 z K D B F J C un ut lm A high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_14 15 z K V D B F J C un ut lm A high.w2 g0x0 wax0 wax1
    ·exact _P fun z=>_14 16 z K V D B F J C un ut lm A high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_14 17 z V D B W J C un ut ie lm la A g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_14 18 z V D B W J C un ut ie lm la A g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_14 19 z V D B W J C un ut ie lm la A g0x0 g0x1 y
theorem stableA32_1_63:Rules53 .a 32 ⟨313513874,156757107,-245700146,61425261,61425411,-48528507,-11275821,0,35991297,50,0,20000000500,-58545712,17275831,3839066,0,2879300⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.bi;have D:=h.q.hL;have F:=h.cz;have J:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_13 13 z A J B h.q.hs C h.so F un ut ezr kz z0x1 z0x3
  ·exact _P fun z=>_13 14 z A J B h.q.hs C h.so un ut ezr kz z0x1 z0x3 z0x4
  ·exact _P fun z=>_13 15 z A D J B h.q.hr C F un ut ezr erz z0x0 z0x1
  ·exact _P fun z=>_13 16 z A D J B h.q.hr C un ut ezr erz z0x0 z0x1 z0x2
  ·exact _P fun z=>_13 17 z A D J B h.q.hr C F un ut ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact _9 7 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_13 18 z A D J B C h.so F un ut kwz z0x2 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_13 19 z A D B C F h.pay.pole.1 z0x0 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases splitGap53 h.q.hp (by decide) (4) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_13 20 z A D h.q.he.2 B C F un ut z0x0 z0x2 d0x0 d0x1 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _26 9 z0x0 d0x1 d1x0 d2x0 ve
    ·exact _P fun z=>_13 21 z A D J B C F un ut uv z0x0 z0x2 d0x0 d1x0
  ·exact _P fun z=>_13 22 z A D B C un ut uv ez kz kwz z0x0 z0x1 z0x2
  ·exact _P fun z=>_13 23 z A D B C F un ut uv ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=h.q.hL;have C:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 4 z B C A h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact _P fun z=>_14 20 z B C A h.bi h.so h.cz un ut uv av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 5 z B C A h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x0
   ·exact _P fun z=>_14 21 z B C A h.bi h.so h.cz un ut uv av cm hg z0x1 z0x2 d0x0
  ·exact _P fun z=>_3 6 z A h.bi h.so h.cz un ut uv cm ie gr her z0x0 z0x1 z0x2
  ·exact _P fun z=>_3 7 z B C A h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=h.bi;have C:=h.cz;have D:=h.q.he.2;have F:=h.so;have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 11 z J D A B F C un ut uv av hg hk hL wax0 wax1 d0x0
    ·exact _P fun z=>_14 22 z J D A B F C un ut uv hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 12 z J D A B F C un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 23 z J D A B F C un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_12 13 z J D A B F C un ut uv av hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_14 24 z J D A B F C un ut uv hg hk wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact _P fun z=>_3 8 z J A h.q.hr h.q.hs B C un ut ue hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 D vr d1x0
     ·exact _P fun z=>_3 9 z J A B F C h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_12 14 z D A B F C un ut uv av cm hk rv lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact _24 3 g0x0 d1x0
    ·exact _P fun z=>_14 25 z D A B F C un ut uv hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact _P fun z=>_14 26 z D A B F C un ut uv hk lmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact _P fun z=>_14 27 z A h.q.hr h.q.hs B C un ut ue hk y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact _21 0 D vr d4x0
       ·exact _P fun z=>_14 28 z A B F C h.pay.pole.1 ie hk y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
    ·exact _P fun z=>_14 29 z D A B F C un ut uv cm hk rv lmu y d0x0 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.q.he.2;have D:=h.q.hi;have F:=h.bi;have J:=h.q.hc;have K:=h.q.hL;have V:=high.w2;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _11 10 W h.q.hv.2 h.q.ha h.b0 h.so hg hw A wax0
   ·exact _11 11 W h.q.hv.2 h.q.ha h.b0 h.so hg hw A wax0
   ·exact _P fun z=>_12 15 z J W h.so B un ut yn ya hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_14 30 z J K C D F B un ut uv av hg la A wax0 wax1
   ·exact _P fun z=>_14 31 z J C D F B un ut uv av hg la A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (22) with d2x0|d2x0
      ·exact _P fun z=>_15 0 z J K W h.q.ha h.b0 B un ut hg ie la A wax0 wax2 d2x0
      ·exact _P fun z=>_15 1 z J K C D F B un ut hg la A wax0 wax2 d1x0 d2x0
     ·exact _9 10 C hg A wax0 d0x0 d1x1 d1x3
    ·exact _P fun z=>_3 10 z J K D F h.so B un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact _P fun z=>_15 2 z J C D h.q.ha F B un ut lm A g0x0 wax0 wax1 wax2 d0x0
    ·exact _P fun z=>_15 3 z J C D F B h.pay.pole.1 A V g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact _P fun z=>_3 11 z J K C D F B un ut uv V high.w5 g0x0 wax0 wax1
    ·exact _P fun z=>_3 12 z J K C D F B un ut uv V high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 4 z K C D F B un ut uv av la A V g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 5 z K C D F B un ut uv av la A V g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_15 6 z K C D F B un ut uv av la A V g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStableA3263
section UnitStableG12863
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableG128_0_63 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨1003615034,401807687,-564456898,206027533,260852255,-466879188,-124362507,0,7269733,50,0,150000500,-139195225,0,13512666,228177,9384453⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_13 24 z A h.q.hi B h.bi h.so un ut ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact _P fun z=>_12 16 z A h.q.hL h.q.hX B h.bi h.oddLimit re un ut ue yn hmin erz z0x0 z0x1
  ·exact _P fun z=>_3 13 z A h.q.hL h.q.hX h.q.hi B h.bi un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_3 14 z A h.q.hL h.q.hX h.q.hi B h.bi un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact _P fun z=>_3 15 z A h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut hmin ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.so;have C:=h.q.hL;have D:=h.bi;have F:=h.q.hi;have J:=h.q.ha;have K:=h.q.hv.1;have V:=h.q.hc;have W:=h.q.hX;have d:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_15 7 z V C W A d h.q.hK D B un ut uv hmin hg z0x1 d0x0
   ·exact _P fun z=>_12 17 z V C W A F K J D B un ut hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_15 8 z V C W A d D B un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases step53 k (57) with d2x0|d2x0
     ·rcases step53 r (140) with d3x0|d3x0
      ·exact _16 14 K d J h.b0 B hmin hg z0x0 d0x0 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exact _P fun z=>_12 18 z C A K J D B un ut cm z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact _16 15 K d J h.b0 B hg z0x0 d0x0 d2x0 d4x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact _P fun z=>_12 19 z C A F J D un ut cm hg z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact _P fun z=>_12 20 z C A F D B h.pay.pole.1 cm hmin hg z0x0 z0x1 d0x0 d1x0 d4x0 d4x1 d4x5
      ·rcases step53 r (158) with d4x0|d4x0
       ·rcases splitGap53 h.q.hp (by decide) (78) with d5x0|d5x0
        ·exact _27 5 A K d J h.b0 B hg z0x0 d0x0 d3x0 d5x0
        ·exact _27 6 K J h.b0 B hg ie z0x0 d0x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·exact _P fun z=>_15 9 z V C A F D B un ut z0x0 z0x1 d1x0 d4x0 d5x0 d6x0 d7x0
          ·exact _P fun z=>_12 21 z V C A F D B h.pay.pole.1 z0x0 z0x1 d0x0 d1x0 d3x0 d6x0 d7x0 d7x1 d7x5
         ·exact _P fun z=>_12 22 z C A F K J D B un ut z0x0 z0x1 d0x0 d1x0 d3x0 d6x0 d6x1
         ·exact _P fun z=>_12 23 z C A F K J D B un ut z0x0 z0x1 d0x0 d1x0 d3x0 d6x0 d6x1
         ·exact _P fun z=>_12 24 z C A F K J D B un ut z0x0 z0x1 d0x0 d1x0 d3x0 d6x0 d6x1
        ·rcases splitGap53 h.q.hp (by decide) (87) with d6x0|d6x0
         ·exact _27 7 A K d J h.b0 B hg z0x0 d0x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact _P fun z=>_12 25 z C A F J D B un ut av cm z0x0 z0x1 d0x0 d1x0 d6x0 d7x0
          ·rcases step53 r (193) with d8x0|d8x0
           ·exact _P fun z=>_12 26 z V C A K d J B un ut hg z0x0 z0x1 d0x0 d1x0 d7x0 d8x0
           ·rcases splitGap53 h.q.hp (by decide) (96) with d9x0|d9x0
            ·exact _21 6 A d8x0 d9x0
            ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
             ·exact _P fun z=>_12 27 z C A F J D B un ut av cm z0x0 z0x1 d0x0 d1x0 d9x0 d10x0
             ·rcases step53 k (86) with d11x0|d11x0
              ·exact _P fun z=>_12 28 z V C A K J D B un ut hg z0x0 z0x1 d0x0 d1x0 d10x0 d11x0
              ·rcases splitMultiple53 h.hd (by decide) (12) with d12x0|d12x0
               ·exact _P fun z=>_12 29 z C A F D B un ut av cm hg z0x0 z0x1 d0x0 d1x0 d11x0 d12x0
               ·exact _P fun z=>_12 30 z V C A F K J D B un ut hg z0x0 z0x1 d0x0 d1x0 d12x0
    ·exact _P fun z=>_12 31 z C W A F K J D B un ut cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _28 2 hmin z0x0 d0x0
   ·exact _P fun z=>_15 10 z W A F D B un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_15 11 z C W A F D un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact _P fun z=>_15 12 z C W A F D un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact _P fun z=>_15 13 z C W A F D un ut uv cm hmin gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hc;have C:=h.bi;have D:=h.so;have F:=h.q.hi;have J:=h.q.hv.1;have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 19 z B A F J h.q.ha C D un ut hmin hg hk hX lmu wax0 wax1 d0x0
    ·exact _P fun z=>_6 0 z B A K C D un ut uv hmin hg hk lmu xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 20 z B A J h.q.ha h.b0 C D un ut hmin hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact _P fun z=>_6 1 z B A K C D un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_20 21 z B A F J h.q.ha C D un ut hmin hg hk lmu wax0 wax2 wax3 d0x0
    ·exact _P fun z=>_6 2 z B A K C D un ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact _P fun z=>_15 14 z B F h.q.hr C re un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 k (0) with d3x0|d3x0
       ·exact _P fun z=>_15 15 z B A J D un ut hmin hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact _P fun z=>_15 16 z B A F un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·rcases step53 w (1) with d3x0|d3x0
       ·exact _P fun z=>_15 17 z B C re un ut hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact _P fun z=>_15 18 z B A J K C D un ut hmin hk g0x0 wax0 wax1 wax2 d3x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 A vr d1x0
     ·exact _P fun z=>_15 19 z B A F C D h.pay.pole.1 hmin hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_20 22 z A J h.q.ha h.b0 C D un ut cm hmin hk hL hX lmu g0x0 y d0x0
   ·exact _P fun z=>_6 3 z A F C D re un ut cm hmin hk rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=high.eq;have C:=h.bi;have D:=h.q.hX;have F:=h.q.hL;have J:=h.q.hc;have K:=h.q.hi;have V:=h.q.ha;have W:=h.q.hv.1;have d:=h.pay.pole.1;have f:=h.so;have j:=h.q.hv.2;have l:=high.w2;have o:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _16 0 W j V o f hmin hg hw B wax0
   ·exact _16 1 W j V o f hmin hg hw B wax0
   ·exact _P fun z=>_6 4 z J D A W j f un ut hmin hg la hw B wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·exact _P fun z=>_6 5 z J F D A W V C un ut hmin hg la B wax0 wax1 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact _P fun z=>_15 20 z J F D A o C f un ut uv g0x0 wax0 wax1 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
      ·exact _P fun z=>_6 6 z J F D A W j V un ut hg la B wax0 wax1 d1x0 d2x0
      ·rcases splitMultiple53 h.hd (by decide) (9) with d3x0|d3x0
       ·exact _P fun z=>_15 21 z J F D A o C f un ut uv g0x0 wax0 wax1 d2x0 d3x0
       ·rcases step53 r (144) with d4x0|d4x0
        ·exact _P fun z=>_6 7 z J F D A W V C un ut hg la B wax0 wax1 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (10) with d5x0|d5x0
         ·exact _P fun z=>_6 8 z J F D A K C f un ut la B g0x0 wax0 wax1 d4x0 d5x0
         ·exact _P fun z=>_6 9 z J F D A W o C f un ut hg la B wax0 wax1 d5x0
   ·exact _P fun z=>_6 10 z J A K W C f un ut hmin hg la B wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact _P fun z=>_6 11 z J F A W j V un ut hmin hg la B wax0 wax1 wax2 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact _P fun z=>_15 22 z J F A o C f un ut uv g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 r (101) with d2x0|d2x0
      ·exact _P fun z=>_6 12 z J F A W o C un ut hg la B wax0 wax1 wax2 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (50) with d3x0|d3x0
       ·exact _21 7 A d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact _P fun z=>_15 23 z J F A K C f un ut uv g0x0 wax0 wax1 wax2 d3x0 d4x0
        ·exact _P fun z=>_6 13 z J F A W o C f un ut hg la B wax0 wax1 wax2 d4x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact _P fun z=>_6 14 z J D A K C uv av hmin lm B l g0x0 wax0 wax1 wax2 d0x0
    ·exact _P fun z=>_6 15 z J D A W V C d ut hmin B l g0x0 wax0 wax1 wax2 d0x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact _18 12 A V hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact _21 8 A d2x0 d3x0
       ·exact _P fun z=>_6 16 z J D A K V C d ut lm B g0x0 wax0 wax1 wax2 d1x0 d3x0
     ·exact _9 6 A K l d0x2 d1x0 d1x1
    ·exact _P fun z=>_6 17 z J D j C d ut hmin ie lm B g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact _P fun z=>_6 17 z J D j C d ut hmin ie lm B g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_6 18 z J F D A K C uv av hmin lm B l g0x0 wax0 y7 d0x0
     ·exact _P fun z=>_6 19 z J F D A W V C d ut hmin B l g0x0 wax0 y7 d0x2
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_6 20 z J F D A K V C d ut hmin lm B g0x0 wax0 y7 d1x0
      ·exact _9 6 A K l d0x2 d1x0 d1x1
     ·exact _P fun z=>_6 21 z J F D j C d ut hmin ie lm B g0x0 wax0 y7 d0x1 d0x2
     ·exact _P fun z=>_6 21 z J F D j C d ut hmin ie lm B g0x0 wax0 y7 d0x1 d0x2
    ·exact _P fun z=>_6 22 z J F D A K C un ut hmin lm B l high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _P fun z=>_6 23 z F D A W o C f un ut hmin la B g0x0 g0x1 y d0x0
   ·exact _P fun z=>_6 24 z D A W o C f un ut hmin la B g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact _P fun z=>_6 25 z F D A K V C av hmin lm B g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (84) with d3x0|d3x0
      ·exact _18 13 A W j V hmin lm g0x0 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exact _P fun z=>_6 26 z F D V C d ut lm B g0x0 g0x1 y d0x0 d1x0 d2x2 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (95) with d5x0|d5x0
        ·exact _18 14 A W j V lm g0x0 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·exact _P fun z=>_6 27 z F D K C d ut lm B g0x0 g0x1 y d0x0 d1x0 d2x2 d5x0 d6x0
         ·exact _P fun z=>_6 28 z F D A W V C d ut B l g0x0 g0x1 y d0x0 d2x2 d6x0
     ·rcases step53 k (181) with d3x0|d3x0
      ·exact _16 16 A hmin lm B g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·rcases step53 p (192) with d5x0|d5x0
        ·exact _P fun z=>_20 23 z F D A K C d ut lm B g0x0 g0x1 y d1x0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (170) with d6x0|d6x0
         ·exact _18 15 A V hmin lm g0x0 d1x0 d2x1 d6x0
         ·exact _P fun z=>_6 29 z F D A K C d ut lm B g0x0 g0x1 y d1x0 d3x0 d4x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (95) with d5x0|d5x0
        ·exact _11 12 A V lm B l g0x0 d2x1 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·exact _P fun z=>_6 30 z F D A K C d ut lm B g0x0 g0x1 y d0x0 d1x0 d5x0 d6x0
         ·rcases step53 w (426) with d7x0|d7x0
          ·exact _11 13 A K V B g0x0 d1x0 d2x2 d6x0 d7x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
           ·exact _P fun z=>_6 31 z F D A C d ut lm B g0x0 g0x1 y d0x0 d1x0 d2x1 d7x0 d8x0
           ·exact _P fun z=>_23 0 z F D A K V C d ut lm B g0x0 g0x1 y d0x0 d1x0 d8x0
     ·exact _P fun z=>_23 1 z F D A j C d ut hmin lm B g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact _P fun z=>_23 1 z F D A j C d ut hmin lm B g0x0 g0x1 y d0x0 d1x0 d2x1
    ·exact _P fun z=>_23 2 z F D A K C d hmin B l g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_23 3 z F D A W o C f un ut cm hmin la B g0x0 y d0x0
   ·exact _P fun z=>_23 4 z A K C f un ut cm hmin lm la B g0x0 y d0x0 d0x1 d0x2
   ·exact _P fun z=>_23 5 z F D A K C un ut cm hmin lm B l high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_23 6 z F D A K C f un ut hmin lm la B l g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStableG12863
section UnitStationaryG64Bound64
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stG64high0x64:Rules53 .g 64 ⟨31351801,15676026,-24569925,5207325,7078238,-4487915,-3465380,0,266636,50,0,5000000000,-3502015,20,327461,0,243580⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hi;have C:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact _P fun z=>_13 25 z A C B h.q.hr h.bi h.cz un ut ezr erz kz z0x1 z0x3
  ·exact _P fun z=>_13 26 z A h.q.hL C B h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact _P fun z=>_13 27 z A h.q.hL C B h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact _P fun z=>_13 28 z A h.q.hL C B h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact _P fun z=>_13 29 z A h.q.hL B h.bi h.cz un ut uv ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.q.hi;have C:=h.bi;have D:=h.cz;have F:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 16 z F A B h.q.hK C h.so D un ut uv cm hg z0x1 d0x0
   ·exact _P fun z=>_15 24 z F A B C h.so D un ut uv av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact _P fun z=>_3 17 z F A B C h.so D un ut uv cm hg z0x0 z0x1 d1x0
    ·exact _P fun z=>_15 25 z F A B C h.so D un ut uv av cm hg z0x0 z0x1 d1x0
   ·exact _P fun z=>_3 18 z F A B C h.so D un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _29 2 z0x0 d0x0
   ·exact _P fun z=>_3 19 z A B C h.so D un ut uv cm gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_3 20 z F A B C D un ut uv cm gr her hw z0x2 d0x0
  ·exact _P fun z=>_3 21 z F A B C D un ut uv cm gr her hw z0x0 z0x2
  ·exact _P fun z=>_3 22 z F A B C D un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hi;have B:=h.bi;have C:=h.cz;have D:=h.q.he.2;have F:=h.so;have J:=h.q.hc
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 7 z J D A B F C un ut uv av hg hs hL wax0 wax1 d0x0
    ·exact _P fun z=>_15 26 z J D A B F C un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 8 z J D A B F C un ut uv av hg hs wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_15 27 z J D A B F C un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 9 z J D A B F C un ut uv av hg hs wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_15 28 z J D A B F C un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact _P fun z=>_3 23 z J A h.q.hr h.q.hs B C un ut ue hs g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 D vr d1x0
     ·exact _P fun z=>_3 24 z J A B F C h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_23 10 z D A B F C un ut uv av cm hs hL lmu g0x0 y d0x0
   ·exact _P fun z=>_15 29 z D A B F C un ut uv cm hs rv lmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hi;have F:=h.q.he.2;have J:=h.q.hc;have K:=h.q.hL;have V:=h.pay.pole.1;have W:=high.w2;have d:=h.q.ha;have f:=h.so;have j:=h.q.hv.2;have l:=h.q.hv.1;have o:=h.q.he.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _11 14 l j d h.b0 f hg hw A wax0
   ·exact _11 15 l j d h.b0 f hg hw A wax0
   ·exact _P fun z=>_15 30 z J l j f B un ut hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_15 31 z J K F D C f B un ut uv av hg A wax0 wax1
   ·exact _P fun z=>_7 0 z J F D C f B un ut uv av hg A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact _P fun z=>_7 1 z J K F D C B un ut av hg la A wax0 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact _P fun z=>_3 25 z J K o D C f B un ut g0x0 wax0 wax2 d0x0 d1x0
     ·exact _P fun z=>_7 2 z J K D C B V ie A g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact _P fun z=>_7 3 z J F D d C B av lm A g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·rcases step53 r (42) with d3x0|d3x0
       ·exact _18 1 l j d hg lm A d1x1 d3x0
       ·exact _P fun z=>_7 4 z J C B V ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d2x0 d3x0
      ·exact _P fun z=>_7 5 z J D d C B V ut A g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact _11 16 F lm A g0x0 wax0 d0x0 d1x1 d2x0
      ·exact _P fun z=>_7 6 z J F D d C B V ut hg A wax0 wax1 wax2 d0x0 d2x0
     ·exact _P fun z=>_7 7 z J o C B V ut ie lm A g0x0 wax0 wax1 wax2 d0x0 d1x1
     ·exact _P fun z=>_7 7 z J o C B V ut ie lm A g0x0 wax0 wax1 wax2 d0x0 d1x1
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact _24 1 d0x4 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
      ·exact _18 6 F j hg A W d0x0 d0x1 d2x0
      ·exact _P fun z=>_7 8 z J D C B V ie A g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d2x0
     ·exact _9 4 F D W d0x0 d0x1 d1x2
     ·exact _9 5 ie W d0x0 d0x1 d1x1
     ·exact _9 5 ie W d0x0 d0x1 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_3 26 z J K F D j C B uv W high.w5 g0x0 wax0 y7 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact _18 1 l j d hg lm A d0x1 d3x0
        ·exact _P fun z=>_7 9 z J K C B V ut A g0x0 wax0 y7 d0x1 d0x2 d1x0 d2x0 d3x0
       ·exact _P fun z=>_7 10 z J K D d C B V ut A g0x0 eq7 y7 d0x2 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact _18 6 F j hg A W d1x0 d1x1 d2x0
       ·exact _P fun z=>_7 11 z J K D C B V ie A g0x0 wax0 y7 d1x0 d1x1 d1x5 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact _11 17 F lm A g0x0 wax0 d0x1 d1x0 d2x0
       ·exact _P fun z=>_7 12 z J K F D d C B V ut hg A eq7 y7 d1x0 d2x0
      ·exact _9 6 F D W d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_7 13 z J K o C B V ut ie lm A g0x0 wax0 y7 d0x1 d1x0
      ·exact _9 11 ie W d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_7 13 z J K o C B V ut ie lm A g0x0 wax0 y7 d0x1 d1x0
      ·exact _9 11 ie W d0x1 d1x0 d1x1
    ·exact _P fun z=>_3 27 z J K F D C B un ut uv W high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _P fun z=>_7 14 z K F D C f B un ut uv av A g0x0 g0x1 y d0x0
   ·exact _P fun z=>_7 15 z F D C f B un ut uv av A g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact _P fun z=>_7 16 z K F D d C B un ut lm A g0x0 g0x1 y d0x0 d1x0
    ·exact _P fun z=>_7 17 z K F D C B V A W g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_7 18 z K F D C f B un ut uv av A g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact _9 12 F l j d lm g0x0 d2x0
     ·exact _P fun z=>_7 19 z D d C f B un ut A W g0x0 g0x1 y d0x1 d1x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact _18 16 F j A W g0x0 d1x0 d1x1 d2x0
     ·exact _P fun z=>_7 20 z D C B V ie A g0x0 g0x1 y d0x0 d0x1 d1x0 d1x1 d1x5 d2x0
   ·exact _P fun z=>_3 28 z K F D C B un ut uv W high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_7 21 z K F D C f B un ut uv la A W g0x0 g0x1 y
theorem stG64range0x64:Rules53 .g 64 ⟨35266273,2633261,-30632811,6883357,8433648,-5457365,-4396366,0,270375,50,0,5000000000,-4176762,20,348011,0,309419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.cz;have C:=h.bi;have D:=h.q.hv.2;have F:=h.so;have J:=h.pay.pole.1;have K:=h.q.he.1;have V:=h.q.hr;have W:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact _P fun z=>_13 30 z A W D V C F B un ezr z0x0 z0x1 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact _P fun z=>_13 31 z A W D V F B J ut ez z0x0 z0x1 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact _P fun z=>_30 0 z A V C B J re ut erz z0x0 z0x1 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact _P fun z=>_3 29 z A h.q.hi C B J z0x0 z0x1 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact _P fun z=>_3 30 z A K D C F B J ut erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 30 z A K D C F B J ut erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 30 z A K D C F B J ut erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 30 z A K D C F B J ut erz z0x0 z0x1 z0x3 d0x1 d0x2
   ·exact _P fun z=>_3 30 z A K D C F B J ut erz z0x0 z0x1 z0x3 d0x1 d0x2
  ·exact _P fun z=>_30 1 z A h.q.hL K W D V C B un ut erz z0x0 z0x1
  ·exact _P fun z=>_30 2 z A h.q.hL K W D V C B un ut erz z0x0 z0x1
  ·exact _P fun z=>_30 3 z A h.q.hL K W D V C B un ut erz z0x0 z0x1
  ·exact _P fun z=>_30 4 z A h.q.hL D C F B un ut ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.he.2;have B:=h.bi;have C:=h.cz;have D:=h.q.hL;have F:=h.q.hv.2;have J:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact _P fun z=>_3 31 z D A F h.q.hK B J C un ut uv cm hg z0x1 d0x0
   ·exact _P fun z=>_7 22 z D A F h.q.ha B J C un ut av cm hg z0x0 z0x1 d0x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·exact _P fun z=>_25 0 z D A F B J C un ut uv cm hg z0x0 z0x1 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (34) with d2x0|d2x0
     ·exact _16 17 A h.q.hv.1 F h.q.ha h.b0 J hg z0x0 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact _P fun z=>_7 23 z D A F h.q.ha B J C un ut cm z0x0 z0x1 d1x0 d2x0 d3x0
      ·exact _P fun z=>_7 24 z D A F B J C h.pay.pole.1 cm hg z0x0 z0x1 d1x0 d3x0 d3x1 d3x5
   ·exact _P fun z=>_25 1 z D A F B J C un ut uv cm gr z0x0 z0x1 d0x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact _29 2 z0x0 d0x0
   ·exact _P fun z=>_25 2 z A F B J C un ut uv cm gr her z0x0 z0x2 d0x1
   ·exact _P fun z=>_25 3 z D A h.q.hi B C un ut uv cm gr her hw z0x2 d0x0
  ·exact _P fun z=>_25 4 z D A h.q.hi B C un ut uv cm gr her hw z0x0 z0x2
  ·exact _P fun z=>_25 5 z D A h.q.hi B C un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.cz;have B:=h.bi;have C:=h.q.hc;have D:=h.q.he.2;have F:=h.q.hv.2;have J:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 11 z C D F h.q.ha B J A un ut av hg hk hL wax0 wax1 d0x0
    ·exact _P fun z=>_7 25 z C D F B J A un ut uv hg hs hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 12 z C D F h.q.ha B J A un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_7 26 z C D F B J A un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact _P fun z=>_23 13 z C D F h.q.ha B J A un ut av hg hk wax0 wax1 wax3 d0x0
    ·exact _P fun z=>_7 27 z C D F B J A un ut uv hg hs wax0 wax1 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 k (-1) with d2x0|d2x0
      ·exact _9 9 h.q.hv.1 h.q.hs re ie hk d1x0 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact _P fun z=>_25 6 z C h.q.hi h.q.hr A un ut ue hs g0x0 wax0 wax2 d0x0 d2x0 d3x0
       ·exact _P fun z=>_25 7 z C B A re un ut ie hk g0x0 wax0 wax2 d0x0 d1x0 d3x0
     ·exact _P fun z=>_25 8 z C D h.q.hv.1 F B J A un ut hk g0x0 wax0 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact _21 0 D vr d1x0
     ·exact _P fun z=>_25 9 z C F B J A h.pay.pole.1 ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact _P fun z=>_23 14 z D F h.q.ha B J A un ut av cm hk hL lmu g0x0 y d0x0
   ·exact _P fun z=>_7 28 z D F B J A re un ut cm hk rv lmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.cz;have C:=h.bi;have D:=h.q.hv.2;have F:=h.q.he.2;have J:=h.q.hc;have K:=h.pay.pole.1;have V:=h.so;have W:=h.q.hL;have d:=h.q.hv.1;have f:=high.w2;have j:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact _11 14 d D j h.b0 V hg hw A wax0
   ·exact _11 15 d D j h.b0 V hg hw A wax0
   ·exact _P fun z=>_7 29 z J d D V B un ut hg ie la hw A wax0 wax1 wax2
   ·exact _P fun z=>_7 30 z J W F D C V B un ut uv hg la A wax0 wax1
   ·exact _P fun z=>_7 31 z J F D C V B un ut uv hg la A wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact _P fun z=>_19 0 z J W F D C V B un ut hg la A wax0 wax2 d0x0
    ·exact _P fun z=>_25 10 z J W D C V B un ut uv ie g0x0 wax0 wax2 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact _P fun z=>_19 1 z J F D C B av lm A f g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
      ·exact _9 13 F d D j hg lm d2x0
      ·rcases step53 a (0) with d3x0|d3x0
       ·rcases step53 r (42) with d4x0|d4x0
        ·exact _26 10 j hg A d1x1 d2x0 d4x0
        ·exact _P fun z=>_19 2 z J F h.q.hi C B K ut A g0x0 wax0 wax1 wax2 d0x0 d3x0 d4x0
       ·exact _P fun z=>_19 3 z J F C B K ut A g0x0 wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·exact _P fun z=>_19 4 z J F h.q.hi j B K ut lm A g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·exact _28 3 F C d0x0 d1x1 d2x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _11 7 d ay ie lm A d1x1 d2x0
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact _11 18 d D ie lm A g0x0 wax0 d3x0
       ·exact _P fun z=>_19 5 z J C B K ut hg lm A wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d2x0|d2x0
      ·exact _11 7 d ay ie lm A d1x1 d2x0
      ·rcases step53 k (52) with d3x0|d3x0
       ·exact _11 18 d D ie lm A g0x0 wax0 d3x0
       ·exact _P fun z=>_19 5 z J C B K ut hg lm A wax0 wax1 wax2 d0x0 d1x1 d1x2 d3x0
    ·exact _P fun z=>_19 6 z J F D C B K A f g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact _P fun z=>_19 7 z J W F D C B uv lm A f high.w5 g0x0 wax0 y7 d0x0
     ·exact _P fun z=>_19 8 z J W F D C B K ut A f g0x0 wax0 y7 d0x1 d0x2
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact _P fun z=>_23 15 z J W F C B K ut yn ya lm A g0x0 wax0 y7 d0x1 d1x0
      ·exact _9 6 F h.q.hi f d0x2 d1x0 d1x1
     ·exact _P fun z=>_19 9 z J W D C B K ut ie lm A g0x0 wax0 y7 d0x1 d0x2
     ·exact _P fun z=>_19 9 z J W D C B K ut ie lm A g0x0 wax0 y7 d0x1 d0x2
    ·exact _P fun z=>_25 11 z J W F D C B un ut uv f high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_19 10 z W F D C V B un ut la A g0x0 g0x1 y d0x0 d1x0
    ·exact _P fun z=>_19 11 z F D C V B un ut la A g0x0 g0x1 y d0x0 d1x0 d1x1
    ·exact _P fun z=>_19 12 z W F D C B un ut lm A f g0x0 g0x1 y d0x0 d1x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact _P fun z=>_19 13 z W F D C V B K A g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
    ·exact _P fun z=>_19 14 z F D C V B K A g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact _P fun z=>_19 15 z W F D C B K A f g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact _P fun z=>_19 16 z W F D C V B un ut uv la A g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact _P fun z=>_19 17 z F D C V B av la A g0x0 g0x1 y d0x0 d0x1 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact _9 12 F d D j lm g0x0 d3x0
      ·exact _P fun z=>_19 18 z C V B K ut A g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1 d2x2 d3x0
     ·exact _P fun z=>_19 19 z F C B K ut lm la A g0x0 g0x1 y d0x0 d0x1 d1x0 d2x1
     ·exact _P fun z=>_19 20 z d D C V B K ut ie A g0x0 g0x1 y d0x0 d0x1 d2x1
     ·exact _P fun z=>_19 20 z d D C V B K ut ie A g0x0 g0x1 y d0x0 d0x1 d2x1
    ·exact _P fun z=>_19 21 z F D C B K A f g0x0 g0x1 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact _P fun z=>_25 12 z W F D C B un ut uv f high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact _P fun z=>_19 22 z W F D C V B un ut lm la A f g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitStationaryG64Bound64

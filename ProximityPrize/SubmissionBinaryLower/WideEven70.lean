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
namespace _FC_WideEven70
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
def bB:=s v3 v4
def aI:=m 2 (a bB v7)
def gz:=m 4 v7
def ic:=s (m 8 v3) gz
def gA:=m 5 (a (a ic v12) v6)
def dr:=m 2 v5
def aJ:=s v10 dr
def aw:=s v0 v1
def bM:=s v4 v5
def ie:=s v7 v5
def oy:=a (a (a (a (a (a (a (m 260000002000 aw) (m 260000002000 v1)) (m (-91291241363) v2)) (m (-36552151587) v3)) (m 82197782768 bM)) (m (-45645621181) v6)) (m (-36552157587) ie)) (m 27458693992 v8)
def oz:=a (a (a (a (a (a (a (m 205998627827 aw) (m 2000 v1)) (m (-218483678562) v2)) (m 55532860354 v3)) (m 111700722469 bM)) (m (-167233572823) v6)) (m (-102233572823) ie)) (m 37233572823 v8)
def oA:=a (a (a (a (a (a (a (m 190863703859 aw) (m 2000 v1)) (m (-259999999000) v2)) (m 62054614701 v3)) (m 119945395299 bM)) (m (-182000000000) v6)) (m (-111081689440) ie)) (m 40163378880 v8)
def dW:=m 4 v5
def fx:=m 8 v2
def oB:=m 5 (a (a (s fx dW) v8) v4)
def ig:=m 42 v0
def oC:=s (a oB (m 15 v4)) ig
def bN:=a (k 2) z1
def ah:=s v4 v6
def bO:=m 2 v0
def bb:=m 2 v4
def fy:=s (a (a (s bb v7) z1) v6) v12
def ai:=k 1024
def aM:=s v2 v3
def b3:=s v12 v13
def ds:=a (k 341) z1
def dX:=s (a (m 3 v6) v2) bO
def aQ:=a z0 z1
def d2:=a (k 342) z1
def oD:=s (a gA (m 15 v6)) ig
def bC:=m 2 v3
def dt:=a (k 344) z1
def du:=m 2 (k 341)
def gB:=a (a (s bb v6) z1) v5
def oE:=s (s (s (m 5 (a (a ic v11) v6)) ig) (k 16)) (m 15 v11)
def bP:=s v1 bO
def d3:=m 2 v6
def dY:=m 2 v2
def ih:=a (a (s dY v4) z1) v3
def dZ:=m 4 v2
def ii:=a (s dZ (m 3 v0)) v1
def gC:=m 2 (a (k 85) z1)
def fz:=m 31 v0
def ij:=s (s ic (k 34)) fz
def d4:=s v1 v2
def bQ:=m 2 v7
def bR:=m 5 v0
def f0:=m 1024 bN
def fA:=m 4 v6
def oF:=s (s (s fx fA) (k 34)) fz
def fB:=m 512 (k 2)
def d5:=m 2 v9
def f1:=m 3 v3
def ik:=s (a (m 3 v4) v1) bO
def fC:=a (k 5) z1
def gD:=m 2 (a aM v5)
def gE:=m 2 (a bB v6)
def dv:=m 4 v4
def gF:=a (k 170) z1
def fD:=m 2 (k 2)
def gG:=a (k 343) z1
def gH:=a (k 684) z1
def gI:=s bC v5
def oG:=m 20 (s (a (a gI z1) v4) v8)
def il:=m 260000002000 v6
def gJ:=m 3 (k 512)
def gK:=m 2 (k 171)
def gL:=m 2 (k 342)
def gM:=a (k 4) z1
def im:=s (a f1 v1) bO
def fE:=s v6 v7
def io:=m 2 (a z1 z1)
def oH:=s (s oD (k 31)) (m 15 v12)
def oI:=s (s oD (k 21)) (m 15 v12)
def ip:=m 2 (a aw v3)
def iq:=a (k 1365) z1
def oJ:=s (s oC (k 21)) (m 15 v8)
def oK:=s (s oC (k 31)) (m 15 v8)
def fF:=m 2 z0
def fG:=m 3 v2
def ir:=a (k 212) z1
def it:=a (k 172) z1
def iu:=a (k 171) z1
def iv:=a (k 688) z1
def iw:=a (k 685) z1
def ix:=m 1024 (k 2)
def iy:=a (k 852) z1
def gN:=a v0 v2
def gO:=m 2 v11
def gP:=a v0 v1
def gQ:=m 21 v0
def gR:=s v8 v9
def iz:=m 6000 v11
def iA:=m 2 (k 85)
def oL:=a (m 3 (s v7 v0)) v4
def oM:=s (a (m 3 v5) v2) bO
def iB:=a (k 7) z1
def gS:=m 4 v3
def gT:=m 2 ds
def gU:=k 1368
def oN:=m 2 (a (k 418) z1)
def oO:=m 4 (a (k 88) z1)
def oP:=m 5360416932 v10
def iC:=m 256 bN
def oQ:=m 5001218331 v10
def iD:=m 512 bN
def oR:=m 12889681123 v9
def oS:=m 5630828976 v10
def oT:=m 7489048749 v9
def oU:=m 8150626783 v9
def iE:=a v3 v0
def iF:=m 48 v0
def iG:=a d3 v7
def iH:=s v2 v4
def iI:=s v5 v6
def iJ:=s v8 bb
def b:=L z0 v8
def d:=E v7 (s (a gO v12) v4)
def f:=L z0 v2
def g:=L gN v6
def h:=L v1 v0
def i:=L z0 v9
def j:=L dr v10
def l:=L z0 v1
def o:=T (a (a (a (a oy il) oR) oS) iz) z0
def q:=L ii (s bC v7)
def r:=L z0 v10
def t:=L z0 v0
def w:=L (a (a ij v12) v6) v9
def x:=T (a (a (a (a oA il) oU) oQ) iz) z0
def y:=L (s (a (a (s gA (m 4 v10)) (m 10 v5)) iF) (k 28)) v9
def B:=L gN z1
def C:=L z0 v6
def D:=T (a (a (a (a oz il) oT) oP) iz) z0
def F:=G (m 2 (s (m 3 v4) gO)) (a (m 3 (s v12 v0)) v6)
def K:=L (m 5 v7) (a (a (s (a (m 4 v11) dv) d3) bR) (k 2))
def M:=L z1 v5
def O:=L z0 v5
def S:=E v11 ai
def U:=L gP z1
def V:=L v10 z0
def a0:=L (a v2 v5) z1
def a1:=L v2 z0
def a2:=E v11 (k 512)
def a3:=E (a bB v7) z0
def a4:=L v6 z1
def a5:=E v11 (k 256)
def a6:=L (a (a v6 v0) v2) z1
def a7:=L gP v4
def a8:=L aI fB
def aa:=L (m 4 aQ) aJ
def ab:=L z0 v12
def ac:=L v1 z0
def ad:=L ai v11
def af:=L (a v6 v1) (a (a (s (s (a (s bC v7) (m 3 v0)) dZ) v1) v12) v0)
def ag:=L f0 aI
def aj:=L v5 z0
def ak:=L (k 2) dX
def al:=L iD aI
def ao:=L aJ (m 4 z0)
def ap:=L v5 z1
def aq:=L iC aI
def ar:=L v7 (s (a bb v0) dZ)
def ax:=L b3 v12
def ay:=T (a (a oz oT) oP) z0
def az:=L aQ v6
def aA:=L v12 (a z1 b3)
def aB:=E v8 v11
def aC:=L gO (m 3 v8)
def aD:=T (a (a oA oU) oQ) z0
def aE:=L (a (k 853) z1) v3
def aG:=E v5 (s (a bQ v8) v3)
def aK:=L (k 512) v11
def aL:=L (a v2 (m 3 v5)) v12
def aN:=L gP v3
def aR:=L (a v6 dY) (a (s v4 v7) v0)
def aS:=G (m 2 (s fG bb)) (a (m 3 (s v5 v0)) v3)
def aT:=L v3 z1
def aW:=L aQ v4
def aX:=L v0 z0
def aY:=L (a (s v11 bQ) z1) v3
def aZ:=L (k 3) v12
def b0:=L z0 (s (a (s bb v7) v6) v12)
def b4:=L (s v11 (k 256)) v8
def b5:=L ir v3
def b6:=L (s (s (a gA (m 35 v6)) (k 25)) gQ) v9
def b7:=L (a (s gA (m 18 v10)) (m 10 v5)) v9
def b8:=L f0 gD
def bc:=L b3 (m 2 z1)
def bd:=L (m 5 v5) (a (a (s (a gz gS) bb) bR) (k 2))
def bi:=L z0 v4
def bj:=L v6 z0
def bk:=E v4 (s (a dr v6) v2)
def bl:=L (m 5 v5) (a (a (s (a fA gS) bb) bR) (k 2))
def bm:=L (a (a (s (s (s fx dW) (k 34)) fz) v8) v4) v6
def bn:=L ii (s bC v6)
def bo:=L aI ix
def bp:=E v7 ai
def bD:=L (a (a v6 dY) dr) v4
def bE:=L v4 z0
def bF:=L gC ah
def bG:=L fy z0
def bH:=L (s v11 (k 512)) v8
def bS:=L aQ v3
def bT:=L (k 256) v11
def bU:=L io b3
def bV:=L gH v4
def d6:=L v6 v4
def d7:=L (a (n z1) z1) v3
def d8:=L (a v4 bQ) gO
def d9:=L v3 z0
def da:=L v7 (a v4 v0)
def db:=L iC gD
def dc:=L oO aJ
def dd:=L (m 2 aQ) b3
def de:=E v3 (s (a bb v5) v1)
def df:=L (s v11 ai) v8
def dg:=L ai v4
def dw:=L (k 2) v10
def dx:=L aI (m 256 (k 2))
def dy:=G (m 2 (s fG dr)) (a (m 3 (s v6 v0)) v3)
def dz:=L gP v5
def dA:=L gC bB
def dB:=E v11 (m 2 (k 256))
def dC:=E v11 (m 3 (k 256))
def dD:=L (k 3) v5
def dE:=L (s oH (m 20 fy)) d5
def dF:=E v6 (s (a bQ v8) v4)
def dG:=L (s oH (m 20 dX)) d5
def dH:=L v2 z1
def dI:=E v11 (m 2 (k 512))
def dJ:=L ds v3
def dK:=E v11 (m 3 ai)
def dL:=L ah du
def dM:=L (m 4 d2) aJ
def dN:=L (m 2 d2) ah
def dO:=L ah gL
def f2:=L v5 iE
def f3:=L d2 v4
def f4:=E v6 (s (a d5 v10) v3)
def f5:=L (s (a (a (s (m 5 (a (a (s fx fA) v10) v5)) (m 4 v8)) (m 10 v4)) iF) (k 28)) v7
def f6:=E v7 (k 256)
def f7:=L (m 4 (k 256)) v8
def f8:=L v10 (k 2)
def f9:=L (s oI (m 20 dX)) d5
def fa:=L z0 v7
def fb:=L (m 2 (a (k 204) z1)) ah
def fc:=L (m 4 (k 512)) v8
def fd:=L gM v3
def fe:=L aM du
def ff:=L aJ (m 4 (k 342))
def fg:=L (s (s (a oB (m 35 v4)) (k 25)) gQ) v6
def fH:=L aJ (m 4 (k 88))
def fI:=G (m 2 (s f1 d3)) oL
def fJ:=L z0 v3
def fK:=L (k 256) v4
def fL:=L (m 5 v6) (a (a (s (a (m 4 v9) gS) dr) bR) (k 2))
def fM:=L ir v2
def fN:=L (m 5 v4) (a (a (s (a dW dZ) bC) bR) (k 2))
def fO:=L dX fy
def fP:=L (k 2) v12
def fQ:=L aQ v12
def fR:=E v11 gJ
def fS:=L (k 512) v4
def fT:=L gN v5
def fU:=L aI (m 1024 z0)
def fV:=E v11 (m 2 ai)
def fW:=L (m 4 ai) v8
def fX:=E v6 ai
def fY:=L gT ah
def gV:=L v3 (n z1)
def gW:=L (k 2) v0
def gX:=L (s oE (m 20 (a (s (s (m 3 v11) (m 5 v7)) bb) z1))) d5
def gY:=E v5 (s iG v3)
def gZ:=E v6 (k 256)
def h0:=L (a (a (s (s (s (m 8 v1) dW) (k 34)) fz) v9) v4) v6
def h1:=E v5 (s (a (m 2 v8) v9) v2)
def h2:=L (s (a (a (s (m 5 (a (a (s (m 8 v1) dW) v9) v4)) gz) (m 10 v3)) iF) (k 28)) v6
def h3:=L aM iA
def h4:=L iI v5
def h5:=L (a (a oF v10) v5) v7
def h6:=L iC (m 2 (a aM v6))
def h7:=E v9 (k 256)
def h8:=L (a (k 268) z1) v9
def h9:=L bN v10
def ha:=L (k 2) im
def hb:=L fy dX
def hc:=L (s oI (m 20 fy)) d5
def hd:=L ii gI
def he:=L ds v0
def hf:=L (m 2 gF) ah
def hg:=E v6 (k 512)
def hh:=L iD gD
def hi:=L (m 2 iu) ah
def hj:=L d2 v3
def hk:=L (s (m 5 ij) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) dW))
def hl:=L gE ix
def hm:=L v9 (k 1328)
def hn:=L v2 (k 684)
def iK:=L (a (a ij v11) v6) v9
def iL:=L (s bQ bO) v11
def iM:=L z0 (a (a v3 v7) v0)
def iN:=L v2 (k 212)
def iO:=G (m 2 (s fG (m 2 v8))) (a (m 3 (s v9 v0)) v4)
def iP:=E v5 (k 256)
def iQ:=L io iI
def iR:=L gC (s v3 v5)
def iS:=L v12 (k 4)
def iT:=L gM v12
def iU:=L (s gB v8) oM
def iV:=L gE (m 256 (k 2))
def iW:=L v0 (a z1 aw)
def iX:=L (k 2) v5
def iY:=L (s (s bQ v4) (m 6 v0)) gS
def iZ:=E v5 (s iG v4)
def j0:=L (m 2 (a bB v5)) fB
def j1:=L v12 z0
def j2:=L ip fB
def j3:=L fE v6
def j4:=L (k 512) v5
def j5:=E v2 (s (a bC v4) v1)
def j6:=L (m 2 (a aw v2)) fB
def j7:=L v4 (a z1 bM)
def j8:=L v2 (k 685)
def j9:=T (a (a oy oR) oS) z0
def ja:=L v4 iE
def jb:=L (m 1024 aQ) (m 2 (a aM v4))
def jc:=L v7 (k 2)
def jd:=L ah fF
def je:=L v7 z0
def jf:=E v6 (m 3 ai)
def jg:=L v2 (k 2049)
def jh:=L ai v7
def ji:=L bB du
def jj:=L ip ix
def jk:=E v5 ai
def jl:=L aJ (m 4 (k 344))
def jm:=E v8 ai
def jn:=L v2 (k 853)
def jo:=L gT aM
def jp:=L (m 4 dt) aJ
def jq:=L (a (k 1333) z1) v9
def jr:=L v12 z1
def js:=L (a (k 683) z1) v2
def jt:=L v6 (k 2)
def oV:=L v11 (a z1 (s v11 v12))
def oW:=L v3 (s v11 bQ)
def oX:=L (s v11 v12) fF
def oY:=L (m 2 aQ) aw
def oZ:=E v0 z1
def q0:=L (s oE (m 10 (a (s (s (m 7 v11) (m 12 v7)) dv) (k 3)))) d5
def q1:=L v11 (k 2)
def q2:=L bN v11
def q3:=L (n v0) v3
def q4:=L dY iE
def q5:=L ah iA
def q6:=L iJ (m 4 (k 88))
def q7:=L iJ (m 4 (k 87))
def q8:=L aJ (m 4 (k 87))
def q9:=L (m 4 (a (k 87) z1)) bP
def qa:=L (a (k 351) z1) v10
def qb:=L v6 (k 266)
def qc:=L v6 (k 268)
def qd:=L v5 (k 344)
def qe:=L (m 2 (a (k 86) z1)) ah
def qf:=L v7 (k 344)
def qg:=L dt v7
def qh:=L z1 v4
def qi:=L (a (k 353) z1) v10
def qj:=L (k 256) v7
def qk:=L (k 2) ik
def ql:=L v7 (a z1 (s v7 v8))
def qm:=L (s v7 v8) (m 2 z1)
def qn:=L (k 2) (s (a fG v1) bO)
def qo:=L aQ v0
def qp:=L v6 (a z1 fE)
def qq:=L (s ih v6) z0
def qr:=L fE fF
def qs:=L v4 (k 341)
def qt:=L ah (m 2 (k 204))
def qu:=L v3 (k 307)
def qv:=L (a (k 307) z1) v3
def qw:=L aJ (m 4 (k 173))
def qx:=L (m 4 (a (k 173) z1)) aJ
def qy:=L (m 2 (a (k 511) z1)) ah
def qz:=L v2 (k 342)
def qA:=L (k 512) v7
def qB:=L gE fB
def qC:=L ah gK
def qD:=L (m 2 iu) bB
def qE:=L v2 (k 341)
def qF:=L d2 v0
def qG:=L d4 (m 2 (k 172))
def qH:=L b3 fD
def qI:=L (m 2 bN) fE
def qJ:=L (k 512) v3
def qK:=L (k 3) v4
def qL:=L gG v3
def qM:=L b3 (m 2 (k 5))
def qN:=L (a (k 347) z1) v4
def qO:=L v7 (k 688)
def qP:=E v5 (k 512)
def qQ:=E v3 (k 512)
def qR:=L v0 (k 342)
def qS:=L iD (m 2 (a aw v2))
def qT:=L v7 (k 685)
def qU:=L iw v7
def qV:=L v0 z1
def qW:=L (a v4 z1) v5
def qX:=L aM (m 2 (k 170))
def qY:=E v2 (s (a bC v4) v0)
def qZ:=L (s (a (a (s bO v2) z1) v1) v4) z0
def r0:=L (s gB v8) z0
def r1:=L (a v6 v5) (a v4 v0)
def r2:=L (m 1024 aQ) aI
def r3:=L fC v3
def r4:=L ah (m 2 z1)
def r5:=L v4 z1
def r6:=L (a (k 683) z1) v0
def r7:=L aJ (m 4 (k 343))
def r8:=L v7 (k 1365)
def r9:=L iq v7
def ra:=G (m 2 (s f1 d5)) (a (m 3 (s v10 v0)) v5)
def rb:=L f0 (m 2 (a aM v6))
def rc:=E v9 ai
def rd:=G (m 2 (s f1 bQ)) (a (m 3 (s v8 v0)) v4)
def re:=L iy v1
def rf:=L iy v3
def rg:=L v7 (k 1366)
def rh:=L (a (k 1366) z1) v4
def ri:=L (a (a (s (s (s (m 8 v1) dv) (k 34)) fz) v7) v3) v5
def rj:=E v4 (s iG v2)
def rk:=L (m 5 v4) (a (a (s (a fA dZ) bC) bR) (k 2))
def rl:=L ah (m 2 (k 409))
def rm:=L (m 2 (a (k 409) z1)) ah
def rn:=L gT bB
def ro:=L v3 (k 853)
def rp:=L gH v3
def rq:=L (a (k 1328) z1) v9
def rr:=L (a (k 853) z1) v1
def rs:=L v7 (k 1369)
def rt:=L v6 (k 1333)
def ru:=L iw v4
def rv:=L v7 gU
def rw:=L (a gU z1) v7
def rx:=L aI (m 1024 (k 8))
def ry:=L (m 1024 (a (k 8) z1)) gD
def rz:=L (a (k 2049) z1) v3
def rA:=E v4 ai
def rB:=L d4 gL
def rC:=L oN ah
def rD:=L (m 5 v3) (a (a (s (a dv (m 4 v1)) dY) bR) (k 2))
def rE:=L v3 (k 683)
def rF:=L ai v8
def rG:=E v6 (s (a (m 2 v8) v9) v4)
def rH:=L (s gB v9) z0
def rI:=L (s (s (a (m 5 (a (a (s (m 8 v3) fA) v9) v5)) (m 35 v5)) (k 25)) gQ) v7
def rJ:=L (s oK oG) d3
def rK:=L (s oK (m 20 ik)) d3
def rU:=L aw v0
def rV:=L (k 256) aI
def rW:=L aI (n (k 256))
def rX:=L (k 2) v1
def rY:=L bP (m 4 z0)
def rZ:=E v8 (k 256)
def s0:=L iH iA
def s1:=L ir v1
def s2:=L (s v7 bC) (m 4 (k 89))
def s3:=L v6 (k 276)
def s4:=L (a (k 276) z1) v9
def s5:=L oO bP
def s6:=L v2 (k 170)
def s7:=L (m 4 (a (k 89) z1)) aJ
def s8:=L v7 (k 342)
def s9:=L gF v4
def sa:=L v7 (k 269)
def sb:=L v7 (k 279)
def sc:=L gC aM
def sd:=L v2 (k 172)
def se:=L (a (k 279) z1) v9
def sf:=L it v4
def sg:=L v1 (k 351)
def sh:=L v6 (k 273)
def si:=L (a (k 273) z1) v9
def sj:=L (a (k 351) z1) v0
def sk:=L dt v4
def sl:=L aM (m 2 (k 86))
def sm:=L v7 (k 270)
def sn:=L v6 (k 274)
def so:=L v9 (k 274)
def sp:=L v7 (k 275)
def sq:=L z1 v0
def sr:=L v1 (k 353)
def ss:=L (a (k 274) z1) v9
def st:=L v6 (k 341)
def su:=L v7 (k 341)
def sv:=L ds v4
def sw:=L ds v7
def sx:=L aw fF
def sy:=L v3 (k 171)
def sz:=L v2 (k 171)
def sA:=L (s gB v7) oM
def sB:=L ds v6
def sC:=L iu v3
def sD:=L v3 (k 220)
def sE:=L ah (m 2 (k 104))
def sF:=L (a (k 220) z1) v3
def sG:=L (m 2 (a (k 104) z1)) ah
def sH:=L (k 2) (s (a f1 v2) bO)
def sI:=L aQ v1
def sJ:=L v4 (s (a dY v0) (m 4 v1))
def sK:=L (s ih v5) im
def sL:=E v1 z1
def sM:=E v5 z1
def sN:=L (k 512) aI
def sO:=L aI (n (k 512))
def sP:=L aI (m 512 z0)
def sQ:=L (m 512 aQ) aI
def sR:=L (k 512) v6
def sS:=L v1 z1
def sT:=L aw (m 2 (k 170))
def sU:=E v4 gJ
def sV:=L aM (m 2 (k 511))
def sW:=L (k 3) v8
def sX:=L bM gK
def sY:=L aw gK
def sZ:=L aM (m 2 (k 172))
def t0:=L b3 (m 2 (k 3))
def t1:=L (m 2 it) bB
def t2:=L v2 (k 343)
def t3:=L gG v0
def t4:=L v1 (k 347)
def t5:=L (m 2 it) ah
def t6:=L aM (m 2 (k 173))
def t7:=L (m 2 gM) fE
def t8:=L v0 (k 347)
def t9:=L (m 2 (a (k 173) z1)) aw
def ta:=L (m 2 fC) b3
def tb:=L gN v4
def tc:=L iv v5
def td:=L v3 (k 344)
def te:=L iv v4
def tf:=L aM (m 2 (k 174))
def tg:=L v0 (k 349)
def th:=L (m 2 (a (k 174) z1)) aw
def ti:=L iv v2
def tj:=L dt v0
def tk:=L bM (m 2 (k 7))
def tl:=L b3 (m 2 (k 7))
def tm:=L (a (k 349) z1) v4
def tn:=L dt v3
def tp:=L (m 2 iB) b3
def tq:=L d4 gK
def tr:=L v1 (k 344)
def ts:=L d2 v1
def tt:=L dt v1
def tu:=L v10 (k 7)
def tv:=L iB v1
def tw:=L bP (m 4 z1)
def tx:=L v3 (k 342)
def ty:=L (a v4 z1) v7
def tz:=E v6 gJ
def tA:=L (m 4 (k 512)) v6
def tB:=L z0 b3
def tC:=L (s ih v6) im
def tD:=L (m 2 gF) aM
def tE:=L v8 (k 2)
def tF:=L v12 (k 2)
def tG:=L (m 2 gF) aw
def tH:=L bM fF
def tI:=L gR v8
def tJ:=E v7 gJ
def tK:=L (m 2 aQ) gR
def tL:=L v3 (k 1023)
def tM:=L dX z1
def tN:=L (a (k 1023) z1) v3
def tO:=L ai aI
def tP:=L aI (n ai)
def tQ:=L v2 (k 4)
def tR:=L v5 v3
def tS:=L bb v8
def tT:=L (s (m 5 oF) (m 40 v3)) (m 3 (a (a v7 (m 8 v8)) dv))
def tU:=L gM v2
def tV:=L v8 z0
def tW:=L bN v9
def tX:=L v3 v2
def tY:=L v4 (a v2 v0)
def tZ:=L v2 (k 5)
def w0:=L (a z1 z1) v4
def w1:=L bN v7
def w2:=L v0 (k 3)
def w3:=L io aw
def w4:=L v2 (k 6)
def w5:=L (a (k 6) z1) v3
def w6:=L ah fD
def w7:=L v0 (k 5)
def w8:=L (m 2 bN) aw
def w9:=L fC v4
def wa:=L (a v1 f1) v7
def wb:=G (m 2 (s fG d3)) oL
def wc:=L (s v5 bC) (m 4 z0)
def wd:=L (a (k 2049) z1) v4
def we:=L bM du
def wf:=L v2 (k 683)
def wg:=L d4 du
def wh:=L v6 (k 1307)
def wi:=L v5 (k 1365)
def wj:=L (s v3 v5) du
def wk:=L iq v6
def wl:=L iJ (m 4 (k 344))
def wm:=L v7 (k 1306)
def wn:=L iq v4
def wo:=L (a (k 1306) z1) v9
def wp:=L (m 4 gG) bP
def wq:=L v6 (k 1293)
def wr:=L v2 (k 852)
def ws:=L v6 (k 1294)
def wt:=L iy v2
def wu:=L iH du
def wv:=L v6 (k 1300)
def ww:=L v7 (k 1380)
def wx:=L (a (k 1380) z1) v1
def wy:=L bP (m 4 (k 345))
def wz:=L aQ v5
def wA:=L v2 (k 682)
def wB:=L (m 4 (a (k 345) z1)) aJ
def wC:=L (a (k 682) z1) v4
def wD:=L v5 (k 1307)
def wE:=L aQ v7
def wF:=L (a (k 1300) z1) v9
def wG:=L (m 4 dt) bP
def wH:=L (m 4 gG) aJ
def wI:=L (a (k 1307) z1) v9
def wJ:=E v4 (m 2 ai)
def wK:=E v4 (m 3 ai)
def wL:=L (m 4 ai) v4
def wM:=L v7 (k 1328)
def wN:=L v8 (k 1364)
def wO:=L v10 (k 1364)
def wP:=L (m 5 v5) (a (a (s (a (m 4 v8) dZ) bb) bR) (k 2))
def wQ:=L gH v2
def wR:=L iH gL
def wS:=L v1 (k 1369)
def wT:=L (m 4 d2) bP
def wU:=L (a (k 1369) z1) v1
def wV:=L bP (m 4 (k 342))
def wW:=L v9 (k 1298)
def wX:=L (a (k 1298) z1) v9
def wY:=L v6 (k 1290)
def wZ:=L v12 (k 5)
def x0:=L fC v0
def x1:=L aw fD
def x2:=L ai v5
def x3:=L fC v6
def x4:=L (a (k 1290) z1) v9
def x5:=L aJ (m 4 (k 341))
def x6:=L (m 4 ds) aJ
def x7:=L z0 (s (a (s (m 2 v1) v3) v2) v5)
def x8:=L gT d4
def x9:=L v0 (k 684)
def xa:=L f0 ip
def xb:=L gH v0
def xc:=L z0 (s (a gI v4) v8)
def xd:=L (s oJ oG) d3
def xe:=L bB gL
def xf:=L v6 (k 9)
def xg:=L z0 (s (a gI v4) v7)
def xh:=L ah (m 2 (k 418))
def xi:=L b3 (m 2 (k 139))
def xj:=L (s oJ (m 20 ik)) d3
def xk:=L v6 (k 1361)
def xl:=L (m 2 (a (k 139) z1)) iI
def xm:=L d4 (m 2 (k 418))
def xn:=L f0 (m 2 (a d4 v4))
def xo:=L oN aM
def xp:=L v5 (k 1363)
def xq:=L v7 (k 1490)
def xr:=L (a (k 1490) z1) v3
def xs:=L d4 (m 2 (k 419))
def xt:=L (a (k 1363) z1) v9
def xu:=L (m 2 (a (k 419) z1)) ah
def xv:=G (m 2 (s (m 3 v4) bQ)) (a (m 3 (s v8 v0)) v5)
def xw:=L (m 5 v6) (a (a (s (a gz dv) dr) bR) (k 2))
def xx:=L f0 gE
def xy:=L v8 (a z1 gR)
def xz:=L gR fD
def xA:=L (s (s (a (m 5 (a (a (s fx dv) v6) v3)) (m 35 v3)) (k 25)) gQ) v5
def xB:=L v4 gU
def xC:=L (a gU z1) v5
def xD:=L v8 (k 7)
def xE:=L iB v0
def xF:=L aw (m 2 (k 3))
def xG:=L v7 z1
def xH:=L (s (a (a (s (m 2 v1) v3) z1) v2) v5) z0
def xI:=L v0 (k 685)
def xJ:=L (m 2 d2) aw
def xK:=E v3 ai
def xL:=L iw v0
def xM:=L bM fD
def a9:=I 80326757760
def ae:=I 16301253566
def am:=I 7489048749
def an:=I 54917387984
def au:=I 25779362246
def av:=I 37233572823
def aF:=I 1138730803
def aH:=I 8863705859
def aO:=I 5001218331
def aP:=I 111700739469
def aU:=I 45645625181
def aV:=I 160653515520
def b1:=I 34383967229
def b2:=I 381727403718
def b9:=I 44934292494
def ba:=I 1242841554412
def be:=I 8150626783
def bf:=I 27601288801
def bg:=I 109656454761
def bq:=I 1253684218
def br:=I 9467149646
def bs:=I 17727411718
def bt:=I 74467145646
def bu:=I 81506267830
def bv:=I 148934305292
def bw:=I 164752163952
def bx:=I 186167865115
def bz:=I 247192998345
def bA:=I 446802855876
def bI:=I 5360416932
def bJ:=I 12889681123
def bK:=I 40163378880
def bL:=I 763454807436
def bW:=I 2000
def bX:=I 91291274362
def bY:=I 205998625827
def bZ:=I 399999554777
def d0:=I 1437105279999
def dh:=I 12000
def di:=I 22467146247
def dj:=I 28401448938
def dk:=I 32162501592
def dl:=I 68767934458
def dm:=I 166598581062
def dn:=I 401633788800
def dp:=I 0xf8fcccdd8c
def dq:=I 2190455237055
def dP:=I 626842109
def dQ:=I 3761052654
def dR:=I 4733574823
def dS:=I 66565297397
def dT:=I 109834775968
def dU:=I 128896811230
def dV:=I 1324347822242
def fh:=I 32602507132
def fi:=I 48903760698
def fj:=I 51558724492
def fk:=I 52607380456
def fl:=I 85204346814
def fm:=I 91291250362
def fo:=I 148299291531
def fp:=I 182582482726
def fq:=I 223401436938
def fr:=I 239346079257
def fs:=I 388079686021
def ft:=I 411997251654
def fu:=I 519999998000
def fv:=I 1908637018590
def fw:=I 2340397984882
def fZ:=I 1880526327
def g0:=I 3416192409
def g1:=I 11261657952
def g2:=I 14200724469
def g3:=I 26591117577
def g4:=I 27458693992
def g5:=I 36552151587
def g6:=I 37445243745
def g7:=I 40753133915
def g8:=I 77338086738
def g9:=I 103151901687
def ga:=I 136936875543
def gb:=I 137293469960
def gc:=I 157766433177
def gd:=I 164272606282
def gf:=I 186163844103
def gg:=I 190863701859
def gh:=I 274586939920
def gi:=I 304327218983
def gj:=I 364000000000
def gk:=I 364607388456
def gl:=I 407531339150
def gm:=I 424418531057
def gn:=I 438975890931
def go:=I 702582486726
def gp:=I 742766440177
def gq:=I 891700745469
def gr:=I 960652585074
def gs:=I 1271226401580
def gu:=I 2063038033740
def gv:=I 2648695632484
def gw:=I 2738737510860
def gx:=I 2740520322970
def gy:=I 6579388005660
def ho:=N 3295043279040
def hp:=N 0xffbab7f970
def hq:=N 223401436938
def hr:=N 74467221646
def hs:=N 37233576423
def ht:=I 2277461606
def hu:=I 7522105308
def hv:=I 10002436662
def hw:=I 11283157962
def hx:=I 14978097498
def hy:=I 15003654993
def hz:=I 18934299292
def hA:=I 34879968738
def hB:=I 37233573023
def hC:=I 56802897876
def hD:=I 64448405615
def hE:=I 72642561971
def hF:=I 80349264607
def hG:=I 81506261830
def hH:=I 82803866403
def hI:=I 95087463891
def hJ:=I 105214736912
def hK:=I 111700731669
def hL:=I 137535868916
def hM:=I 145285123942
def hN:=I 174552515631
def hO:=I 182000002000
def hP:=I 182760757935
def hQ:=I 186167874115
def hR:=I 204467153646
def hS:=I 212591230156
def hT:=I 237506271830
def hU:=I 250974076487
def hV:=I 266194480826
def hW:=I 319672817017
def hX:=I 332826486985
def hY:=I 334538751226
def hZ:=I 363038048446
def i0:=I 399454843436
def i1:=I 516001509669
def i2:=I 719672371794
def i3:=I 854467179646
def i4:=I 959018367051
def i5:=I 0xffbaa0c840
def i6:=I 0xffbab7f970
def i7:=I 1235991754962
def i8:=I 1575345658034
def i9:=I 1940398430105
def ia:=I 2196693999440
def ib:=I 0x9f6a5d76ce8
def ju:=N 273873763086
def jv:=I 5630828976
def jw:=I 5693654015
def jx:=I 6268421090
def jy:=I 7038536220
def jz:=I 8832137885
def jA:=I 14557359874
def jB:=I 20497154454
def jC:=I 37233562823
def jD:=I 37233565823
def jE:=I 37233575223
def jF:=I 38669043369
def jG:=I 43672079622
def jH:=I 44318529295
def jI:=I 48288871450
def jJ:=I 50012183310
def jK:=I 54897841593
def jL:=I 55202577602
def jM:=I 57409869395
def jN:=I 64733363345
def jO:=I 67401438741
def jP:=I 69759937476
def jQ:=I 74467152646
def jR:=I 74467221646
def jS:=I 75221200956
def jT:=I 80326833760
def jU:=I 102233572823
def jV:=I 111081689440
def jW:=I 111700718469
def jX:=I 118753135915
def jY:=I 130000005000
def jZ:=I 134802877482
def l0:=I 139580112813
def l1:=I 148934215292
def l2:=I 157766423177
def l3:=I 157842763705
def l4:=I 159546705462
def l5:=I 160108764179
def l6:=I 160653439520
def l7:=I 164693524779
def l8:=I 167233572823
def l9:=I 167233574823
def la:=I 171516338638
def lb:=I 173136304141
def lc:=I 173333334000
def ld:=I 177624700472
def lf:=I 218483674562
def lg:=I 221241470873
def lh:=I 254815618969
def li:=I 257618174316
def lj:=I 273873763086
def lk:=I 274052032297
def ll:=I 279160225626
def lm:=I 283420127526
def ln:=I 283572996706
def lo:=I 291613049019
def lp:=I 293422564188
def lq:=I 314364354222
def lr:=I 328969364283
def ls:=I 335102218407
def lu:=I 337417553274
def lv:=I 398944826847
def lw:=I 413606923057
def lx:=I 435211497130
def ly:=I 460229434304
def lz:=I 479035093333
def lA:=I 516415934702
def lB:=I 554879966738
def lC:=I 558503595345
def lD:=I 606878519282
def lE:=I 615581464943
def lF:=I 617995877481
def lG:=I 663724412619
def lH:=I 672400788066
def lI:=I 693694869960
def lJ:=I 718038237771
def lK:=I 750905380532
def lL:=I 782460175168
def lM:=I 876532769067
def lN:=I 892539876267
def lO:=I 957692434431
def lP:=I 1149674851216
def lQ:=I 1194160558618
def lR:=I 1199998664331
def lS:=I 1327448825238
def lT:=I 1340408567628
def lU:=I 1394227941063
def lV:=I 1411017853742
def lW:=I 1546761770760
def lX:=I 1617963634242
def lY:=I 1636825246920
def lZ:=I 1888053687952
def o0:=I 1906909426178
def o1:=I 2196781139557
def o2:=I 2352801230374
def o3:=I 2420182246495
def o4:=I 2577904256712
def o5:=I 2724048006730
def o6:=I 2787990421018
def o7:=I 2873077303293
def o8:=I 2881957755222
def o9:=I 3982346475714
def oa:=I 5036071964535
def ob:=I 5144467659646
def oc:=I 5253051397178
def od:=I 5786428835948
def oe:=I 5808437126388
def og:=I 6189114101220
def oh:=I 6467413363562
def oi:=I 7229823085828
def oj:=I 8216212532580
def ok:=I 8221560968910
def ol:=I 0x975962b6079
def om:=I 0x9ef4ee0472c
def on:=I 0xcace8c25a95
def oo:=I 19738164016980
def op:=I 21894355248130
def oq:=I 24076787830810
def os:=I 31630602684669
def ot:=I 63521022007150
def ou:=I 0x69e4b1b2d1d4
def bh:=W [1,1,1]
def d1:=W [2,1,1]
def ov:=W [4,4,-2,2,2,4,1]
def ow:=W [10,4,6,2,8,2,10,5]
def ox:=W [2,2,2,2,1]
def rL:=W [5,3,3,3,1,6,-4]
def rM:=W [4,aV,475012543660,8000,bL,0xf224d49060,hM,308297659602,fh,196889733780,616595295204,566840255052,fw,hM,394039620399]
def rN:=W [82,2,82,2,4,7,20,2,2,72]
def rO:=W [1136,256,880,80,160,14,1,800,16,300]
def rP:=W [2028,448,1600,120,300,26,1,1440,28,540]
def rQ:=W [6,4,2,2,6,3,4,6]
def rR:=W [5,5,6,5,-5,1,12,9,5]
def rS:=W [266,61,35,35,40,65,-20,25,1,1,15]
def rT:=W [812,15,52,812,145,319,580,1566,26,29,104,41]
private abbrev _L:=List FQ.C
@[reducible] def c0:_L:=[p [ay,b,f,h,q,i,r,j,a6,a3,aY,d8,d9] [2,bt,566434087814,244763676831,l9,hx,bq,br,334467145646,409569319053,372335748230,hQ,186167858115],p [ay,b,a4,h,i,r,j,a6,aR,a3,aY,d8,bS] [3,jW,jN,lF,di,fZ,g2,lf,218483680562,145019935783,hC,dj,lh],p [ay,b,f,h,i,r,j,a6,aR,a3,aY,d8,bS] [2,bt,jN,ft,hx,bq,br,167233570823,l9,75102169407,37868598584,hz,fo],p [ay,b,f,h,i,r,j,a6,aR,a3,aY,q0,bS] [20,744671456460,377519868539,4119972516540,130846675688,12536842180,94671496460,1847477976681,1449857731549,1162842703671,757371971680,br,1894813924911],p [ay,b,B,h,q,r,j,a6,a3,aY,d8,gX,q1] [6,fq,174981738337,1174778098129,61213656833,dQ,dj,891065705703,4111507846409,5220963544747,2542617661715,di,1436972015973],p [ay,b,f,h,q,i,r,j,a6,a3,aY,q2,d9] [4,148934291292,1132868175628,489527353662,334467149646,29956194996,2507368436,hz,668934291292,446802889876,hQ,hQ,186167842115],p [ay,b,f,h,q,i,r,j,a6,a3,aY,gX,bS] [87,3239320835601,6209263282524,0xda99ecec02b,2899715463098,279211492933,54535263483,411821009601,0xc62ccc006c2,0xf9c76862c0b,0xbda30e67e52,hQ,0x9a6b2d4efab],p [ay,b,C,f,h,q,r,iK,j,a6,aR,iL,rV] [1,av,530664132569,710092846600,200487677975,5510947852,dP,am,dR,474284579532,216124077111,am,52211677321],p [D,b,f,h,q,i,r,d6,j,f2,bT,g,da] [1,av,22582031146,178232199650,27766426177,am,626846109,37233575823,4733570823,8000,6000,jY,74467146646],p [D,b,h,O,g,K,aq,a5,dc,a1,b5,h8,qg] [6,fq,i7,hu,927664299770,185532862354,35963557301,742131413416,dk,383237771602,261270047522,b9,242335760230],p [D,b,h,a0,g,K,M,aq,a5,dc,b5,h8,qg] [6,fq,i7,383237771602,927664299770,185532862354,390759876910,35963557301,742131413416,dk,261270047522,b9,242335760230],p [aD,b,f,h,q,i,r,j,a6,a3,aY,d8,d9] [2,a9,572000010000,199727401718,hO,ae,aF,aH,gj,439618204316,399454827436,199727413718,199727397718],p [aD,b,a4,h,i,r,j,a6,aR,a3,aY,d8,bS] [2,a9,17333336000,b2,ae,aF,aH,173333330000,lc,84284868316,35454823436,bs,172939274282],p [aD,b,f,h,i,r,j,a6,aR,a3,aY,d8,bS] [2,a9,26000004000,b2,ae,aF,aH,181999998000,hO,75618200316,35454823436,bs,gd],p [aD,b,f,h,i,r,j,a6,aR,a3,aY,q0,bS] [40,1606535155200,14768846037,7634548074360,290570247884,22774616060,177274117180,3967957076783,3223405864627,2283506416053,1418192937440,bs,4056594535373],p [aD,b,B,h,q,r,j,a6,a3,aY,d8,gX,q1] [2,a9,78304013839,352115124199,29612279519,aF,aH,323246866085,1454152163925,1845061905609,888236302007,be,501954573215],p [aD,b,f,h,q,i,r,j,a6,a3,aY,q2,d9] [2,a9,572000010000,199727401718,hO,ae,aF,aH,gj,239890790598,99863706859,99863706859,99863690859],p [aD,b,f,h,q,i,r,j,a6,a3,aY,gX,bS] [174,6988427925120,0x94b0ea5f2ec,26763472394212,6446811729254,619299405370,99069579861,771142409733,29670725862820,36848691879466,27961837920520,399454827436,22768926555852],p [aD,b,C,f,h,q,r,iK,j,a6,aR,iL,sN] [2,a9,1149312523472,1501171511262,366852308304,14875095414,aF,ae,aH,0xf05cf06fee,464659857700,ae,112384533551],p [x,b,f,iY,h,q,i,r,d6,f2,aK,g,sP] [9,361470409920,278315630499,69727413718,1364410349321,353362967410,73355641047,45010964979,502863733859,79773352731,54000,1204863751859,253458705057],p [x,b,f,B,h,q,i,O,aK,g,aa,fb,qu] [1,bK,406490135640,24217979581,79782012419,jV,be,aF,6000,197945397299,aO,119945395299,l5],p [x,f,h,q,i,r,j,bH,aK,g,a8,fb,qu] [2,522364516308,207999984000,173727419718,ae,aF,aH,a9,80326769760,347454835436,24217979581,191454831436,174909650872],p [j9,b,f,B,iK,ap,hk,bD,aR,iL,da,tO] [2,an,580123550900,628866858906,24371655002,68134488382,469235748,14393795478,52525791882,24371655002,219344915018,70319183381],p [o,b,C,t,bi,iY,i,r,r1,ad,g,fU] [2,an,337417529274,611291224364,bW,bW,au,g1,fm,dh,fp,36552155587],p [o,b,f,d6,j,hk,ad,g,fd,V,bE,fU] [6,bw,lZ,lP,lo,au,36000,2435801136130,lW,lM,2422562834890,367450095221],p [o,b,f,d6,j,hk,ad,g,V,je,bE,r2] [6,bw,lZ,lP,lo,au,36000,2435801136130,lM,lW,875801064130,405930790159],p [o,b,f,B,j,hk,ad,g,V,w0,jc,r2] [6,bw,lZ,lP,lo,au,36000,1286126284914,lM,273873787086,lW,405930790159],p [o,b,C,t,l,q,i,ad,g,aa,aj,bo,rm] [2,an,337417549274,702582458726,4000,4000,au,dh,182582466726,g1,dl,36552155587,91291254362]]
@[reducible] def c1:_L:=[p [l,U,O,fK,aN,aS,s6] [3,2,3,4,1,1,6],p [aT,l,U,fN,iP,sk,sl] [2,5,5,1,4,5,4],p [aT,l,U,fK,aS,dD,h3] [5,3,3,4,1,3,6],p [aT,fK,aS,ha,ac,iX,h3] [19,8,2,3,3,6,12],p [aT,t,sJ,sK,sL,sM] [2,1,1,1,-3,1],p [aT,l,U,O,aS,sU,sV] [5,3,3,3,1,-4,6],p [l,U,fS,aN,aS,dD,qz] [3,2,4,1,1,3,6],p [fS,de,dD,a1,qF,qG,j2] [4,-2,2,4,2,4,1],p [f,l,hd,tb,bE,tc,td] [7,1,1,3,3,1,2],p [l,aN,fN,qP,d9,te,tf] [5,5,1,4,7,5,4],p [j7,j5,qQ,ti,tj,tk,j6] [2,2,4,4,2,2,1],p [dH,fS,de,dD,he,tq,j2] ov,p [dH,fS,de,dD,he,qG,j2] ov,p [aT,O,fS,aS,ha,ac,qX] [19,6,8,2,3,3,12],p [l,j7,qY,qZ,tG,qQ,tH] [4,2,1,1,3,2,2],p [dH,O,dg,de,wg,r6,jj] [4,2,4,-2,4,2,1],p [l,U,dg,aN,aS,wz,wA] [3,2,4,1,1,3,6],p [aT,l,U,dg,aS,fe,dD] [5,3,3,4,1,6,3],p [aT,l,U,O,aS,fe,wJ] rL,p [aT,l,U,O,aS,fe,wK] rL,p [aT,l,U,O,aS,fe,wL] [5,3,3,3,1,6,4],p [l,dg,aN,aS,jo,dD,hn] [3,4,3,1,2,3,8],p [de,x7,x8,rA,x9,xa] [1,1,1,2,2,1],p [dH,dg,de,iX,xb,rB,jj] ov,p [dg,de,xH,r6,rB,jj] [2,-1,1,2,1,1],p [l,j7,qY,qZ,xK,xL,xM] [1,2,1,1,2,3,2]]
@[reducible] def c2:_L:=[p [D,ab,h,q,i,r,j,g,af,d,ar,b0,dB,aB] [3,43336089946,ly,jz,di,fZ,g2,197729634762,jQ,jC,31131059700,155036805415,-37233610823,-111700718469],p [D,ab,h,q,i,r,j,g,af,d,ar,b0,dC,aC] [3,43336089946,ly,jz,di,fZ,g2,197729634762,jQ,jC,31131059700,155036805415,-38000,av],p [D,f,h,q,i,r,j,b4,g,af,d,ar,b0,f7] [3,216680449730,ly,jz,di,fZ,g2,74467107646,241065724708,jQ,jC,74467149646,111700715469,37233610823],p [D,a4,t,ab,r,j,b4,bT,d,dG,a1,ac,su,aq] [2,114029091606,397019158156,559138628116,bq,br,bt,1342525388858,-634029115606,am,586748332104,ft,1398904906900,205313835334],p [D,b,a4,f,l,q,r,w,j,bT,d,ak,hb,dx] [1,av,746432553006,341245564022,23125447885,229124073712,dP,am,dR,432248160222,-216124077111,133153926404,223613125860,171401448539],p [D,b,r,j,d,ak,a1,ac,sw,a5,fP,fO,hc,aq] [2,bt,bq,br,328970175650,282990066550,388238753026,ft,45594029984,657940339300,77638982488,331718670648,am,205313835334],p [D,b,a4,r,j,d,K,ak,a1,ac,a5,f9,aq,sD] [2,bt,0xf7414c2b96,bq,br,-74890487490,280627650668,503059547592,0xfdbd9c8e10,ft,972729615692,am,486999822612,563371974556],p [D,b,a4,r,j,d,K,ak,a1,ac,a5,f9,sE,sF] [10,372335728230,926763761722,jx,47335748230,-374452437450,429138608116,80298624900,3014040285420,2059986258270,967649497564,g6,973999645224,2053138353340],p [D,b,r,w,j,d,K,ak,a1,ac,a5,aq,sG,aX] [15,558503592345,9402631635,112335731235,71003622345,112335731235,720437908248,lQ,4471415737048,3089979387405,3106423005462,865839377595,637773690468,1606296674884],p [D,t,q,i,r,j,F,af,d,ak,a1,ac,dB,aB] [18,o0,l7,jZ,hw,fl,lC,ls,lT,i3,o6,o7,-223401664938,-670204310814],p [D,t,q,i,r,j,F,af,d,ak,a1,ac,dC,aC] [18,o0,l7,jZ,hw,fl,lC,ls,lT,i3,o6,o7,-228000,fq],p [D,t,q,i,r,j,b4,F,af,d,ak,a1,ac,f7] [18,o0,l7,jZ,hw,fl,446802645876,lC,ls,lT,i3,o6,o7,223401664938],p [D,f,B,l,q,r,j,b4,bT,g,d,bG,b6,dx] [1,2804509788128,502001231977,232818812857,438817438684,dP,dR,av,709131293013,765722479977,-335948857095,373394100840,am,261270033527],p [D,b,f,B,h,r,j,g,F,d,K,b6,aq,a5] [3,jW,1525351372617,368729818676,lF,fZ,g2,1812072589627,242547425152,839978006691,196270013532,di,532642215471,1494846348902],p [D,a4,f,l,q,r,j,b4,bT,g,d,bG,b6,dx] [1,502001231977,2804509788128,232818812857,438817438684,dP,dR,av,709131293013,1267723711954,-335948857095,373394100840,am,261270033527],p [aD,b,f,h,i,r,j,oV,a6,aR,a3,oW,aW,oX] [2,a9,26000004000,b2,ae,aF,aH,gd,181999998000,hO,-288381835684,gd,346272624282,gd],p [x,b,f,B,h,i,r,w,j,aL,aK,g,da,sQ] [8,321307031040,85096540720,1505641693284,1526909614872,47477602546,31146040789,bs,aH,bs,48000,641727427718,1597819373744,319128105676],p [x,f,B,h,w,O,bH,aK,g,d,ar,qs,al,y] [4,5931713476843,1522200478067,bL,bf,jA,aV,55438778608,gk,fk,gs,1340986339056,hY,aO],p [x,b,f,B,ab,q,i,O,aK,af,d,aa,a8,qt] [2,a9,728000034000,416000008000,104000012000,34272608282,ae,ht,555454831436,173727397718,-277727409718,hv,145945391299,329727401718],p [x,b,C,h,i,O,aL,g,af,d,aa,a2,fb,j1] [2,a9,493944948076,li,ae,445294402988,147672313794,124109225402,62054614701,l5,hv,320217516358,bZ,369835692674],p [x,b,h,q,i,O,aK,g,d,aa,a8,fb,fQ,qv] [4,aV,590121473436,lc,fh,4554923212,174121529436,346666660000,-87060752718,20004873324,179027088239,34666652000,87060752718,259605967282],p [x,f,B,h,q,i,O,g,F,af,d,aa,dI,aB] [12,313964781567,369308358709,1678690654845,132981608949,97807521396,13664769636,i8,bZ,fr,gr,60014619972,-160653667520,-481960546560],p [x,f,h,q,i,O,g,F,d,ar,aa,fR,aC,qy] [8,108949348312,1278691156068,248218458804,65205014264,9109846424,1136871958324,208544723341,625634170023,14800886693,40009746648,202884711322,107102343680,gi],p [x,a4,f,h,q,i,O,bH,g,F,af,d,aa,fc] [12,369308358709,313964781567,1678690654845,132981608949,97807521396,13664769636,321306879040,1944654016743,bZ,fr,gr,60014619972,160653667520],p [x,b,f,B,h,q,i,aK,g,d,M,aZ,y,a8] [20,803267577600,5123710118544,956011241613,1896606947516,1920667089664,138006444005,1597819493744,1685030498275,-798909686872,72786799370,923940145147,25006091655,799999109554],p [x,b,f,h,q,ap,g,d,b7,a2,ao,bj,hj,a8] [1,bK,175855370826,118221139888,hE,210777565555,145285121942,g7,be,hG,141710063763,26531986027,403493091293,hF],p [x,b,C,t,h,a0,d,b7,M,a2,ao,qL,qO,a8] [1,bK,jX,bW,gg,259999999000,g7,be,49222433445,hG,141710063763,548778215235,hE,hF],p [x,b,C,t,f,h,q,d,M,y,a2,ao,tn,a8] [1,bK,jX,245944963642,30570248884,118221139888,hE,g7,17439984369,be,hG,bf,403493091293,hF],p [x,b,h,a0,g,d,K,M,y,f3,a2,ao,az,al] [10,dn,fv,298093093780,2301906896220,gl,ba,472492937470,bu,lA,od,276012888010,1371307571754,i9],p [x,b,h,q,w,a0,g,d,M,y,a2,dJ,bj,a8] [4,aV,lI,jP,bf,5858906201,755101339895,fk,20416266075,aO,hJ,0xf740f2ffe0,390493951439,hV],p [x,b,q,w,a0,d,M,y,a2,dJ,qT,az,ac,a8] [12,481960546560,147873342493,hH,2528506618028,157822141368,2572178697650,hy,315644210736,3308652707326,61406469935,0xfeace1b178,2142491079815,798583442478],p [x,b,a4,h,w,a0,g,d,M,y,a2,dJ,qT,a8] [4,aV,hU,bL,bf,gm,lE,fk,gn,aO,hJ,1201466464104,jP,hV]]
@[reducible] def c3:_L:=[p [D,b,f,h,w,O,aA,g,F,d,aq,a5,y,bc,bF] [4,148934291292,473203809499,823994503308,24595778064,15735570736,354472798173,1347138523747,280656474833,1247840085396,316657171604,1373054247460,bI,354472798173,644018469482],p [D,b,f,h,w,O,aA,g,F,d,aq,a5,bc,dc,bF] [8,297868582584,1138042524317,1647989006616,59912389992,10029473744,lN,2885911952813,342875959687,1981080145320,461781001384,2590656403892,lN,42883335456,1740992169718],p [D,b,t,r,j,aA,d,ak,a1,ac,a5,f9,bF,bc,aq] [6,fq,3760809105056,dQ,dj,2519298836352,2294627373882,1284875815294,3045120811606,i7,4589254711764,di,4196714720700,2519298836352,615941506002],p [D,f,B,h,q,i,r,j,ax,g,F,d,dd,dB,aB] [6,bz,bv,dp,dm,b9,dQ,dj,aP,gp,bx,bA,aP,hr,hq],p [D,f,B,h,q,i,r,j,ax,g,F,d,dd,dC,aC] [6,bz,bv,dp,dm,b9,dQ,dj,aP,gp,bx,bA,aP,-76000,bt],p [D,a4,f,h,q,i,r,j,ax,b4,g,F,d,dd,f7] [6,bv,bz,dp,dm,b9,dQ,dj,aP,l1,gq,bx,bA,aP,jR],p [D,a4,f,h,q,i,r,j,ax,g,F,d,dd,dB,aB] [6,bv,bz,dp,dm,b9,dQ,dj,aP,gq,bx,bA,aP,hr,hq],p [D,a4,f,h,q,i,r,j,ax,g,F,d,dd,dC,aC] [6,bv,bz,dp,dm,b9,dQ,dj,aP,gq,bx,bA,aP,-76000,bt],p [x,b,f,h,w,O,aA,g,F,d,a2,hf,al,y,bc] [32,1285228124160,3269808119135,6107638459488,220810310408,116458878992,3504654845049,0xa8a7664e05f,2221718789197,0x9a1d52378a0,0xb2e873a920c,6451230190290,2676310009808,40009746648,3504654845049],p [x,b,f,B,h,w,O,ax,g,d,K,a2,al,bU,qx] [6,240980273280,1683179408308,2035410496542,1145182211154,fi,6832384818,150403640146,1207768905766,-101499879448,345432566534,1178730471240,381778886895,150403640146,30007309986],p [x,b,t,h,a0,aA,d,b7,M,f3,a2,bc,qC,f8,al] [2,a9,4000,b2,fu,ba,dV,ae,665285121942,o4,gv,ba,hT,lm,fs],p [x,b,a4,h,w,a0,aA,g,d,M,y,f3,a2,bc,al] [4,aV,hU,bL,bf,gm,gs,lE,1323833782036,gn,aO,2472692865684,2647667540072,gs,hY],p [x,b,C,t,h,a0,aA,d,M,y,a2,bc,dJ,ao,a8] [4,aV,475012543660,1564920350336,bL,0xf224d49060,hM,308297659602,1109759933476,fh,616595295204,hM,fw,110405155204,394039620399],p [x,b,C,t,h,a0,aA,d,M,y,a2,bc,hi,ao,al] [2,a9,o4,lL,b2,fu,ba,dV,lB,ae,gv,ba,fw,jL,fs],p [x,b,B,h,w,a0,aA,g,d,M,y,a2,bc,dJ,a8] [4,aV,hU,bL,bf,gm,hA,gk,87487349194,gn,aO,174974674388,hA,1236346432842,283634465195],p [x,b,C,h,w,a0,aA,g,d,M,y,a2,bc,hi,al] [4,aV,2221718789197,bL,bf,gm,gs,lE,1323833782036,gn,aO,2647667540072,gs,2472692865684,hY],p [x,b,f,h,q,i,ap,ax,aK,g,d,dw,bU,bj,a8] [10,dn,1661635759692,1198364390308,710272628282,bu,88637058590,i0,798909746872,1420545236564,-399454843436,jJ,i0,640545216564,bZ],p [x,b,C,t,h,a0,aA,d,M,y,a2,ao,hi,qH,al] [2,a9,o4,lL,b2,fu,ba,dV,lB,ae,gv,jL,fw,ba,fs],p [x,b,C,t,h,a0,aA,d,b7,M,a2,ao,hj,t0,a8] rM,p [x,b,C,t,h,a0,aA,d,b7,M,a2,ao,qL,qM,a8] rM,p [x,b,C,t,h,a0,aA,d,b7,M,a2,ao,qN,qM,al] [2,a9,hT,4000,b2,fu,ba,dV,ae,98444866890,gv,lm,fw,ba,fs],p [x,b,C,t,h,a0,ax,aK,b7,M,ao,qN,qO,ta,al] [2,a9,hT,4000,b2,fu,bu,dh,ae,98444866890,lm,0xec914f1bd0,dV,bu,fs],p [x,b,C,t,h,a0,aA,d,M,y,a2,ao,tl,tm,al] [2,a9,hT,lL,b2,fu,ba,dV,lB,ae,gv,jL,ba,fw,fs],p [x,b,f,q,i,ax,aK,g,d,M,y,bU,ao,az,a8] [50,2008168944000,29878737824004,9543185092950,107940241573,3495229705065,3994548734360,4705997402204,-1997274217180,656118735304,299591097577,3495229705065,948303473758,691958185681,1999997773885],p [x,b,f,B,h,q,i,ax,aK,g,d,M,bU,aa,a8] [10,dn,1661635759692,640545216564,1198364390308,710272628282,bu,i0,798909746872,780000020000,-399454843436,11387308030,i0,jJ,bZ],p [x,b,f,h,ax,g,K,M,y,f3,a2,bU,qC,al,qw] [10,dn,109438245370,fv,gl,2709438235370,dV,174399843690,bu,909648292496,5297391228968,gl,1126788768264,i9,276012888010],p [x,b,a4,f,h,w,ax,g,K,M,f3,a2,bU,al,qx] [10,dn,3290850948122,2636132548100,fv,bu,bu,5236132538100,541887651074,11387308030,304499638344,2167550544296,bu,636298144825,jJ],p [x,b,B,h,w,a0,aA,g,d,M,y,a2,dJ,qH,a8] [4,aV,hU,bL,bf,gm,hA,gk,87487349194,gn,aO,174974674388,1236346432842,hA,283634465195],p [x,b,a4,B,h,r,j,tB,ax,d,ar,b0,dE,al,a2] [10,dn,769489135556,1889305281544,fv,jw,jH,322694929366,322694929366,1634325565340,177673677114,1549489155556,g7,1125335751805,3268651070680],p [o,b,f,ax,g,d,K,y,S,aj,ag,ro,bU,ff] [4,dT,3836732799852,605169282794,4201897765304,-347375660334,1543343309784,fj,5478621894468,34418419932,3095978884199,4275817395066,605169282794,183711582064],p [o,b,f,w,aA,g,d,y,fY,S,aj,hm,aE,bc] [13,356963021896,5340742271808,347933475993,1793481389190,6527528409527,2232915836043,18300194172,3301487012027,4465831594086,410391185633,198667815566,3040297604193,1793481389190],p [o,b,C,t,aA,g,F,d,y,S,aj,aE,ff,bc] [6,bw,1501612833241,4690344935157,249753558147,547747448178,376543562815,1766074680282,g8,2025975073304,51627629898,2874210559998,275567373096,249753558147]]
@[reducible] def c4:_L:=[p [l,bm,a7,aG,bd,db,f6,fM,sh,bE] rN,p [l,U,bm,a7,aG,bd,db,f6,dA,qb] [210,182,5,28,5,11,20,54,1,5],p [l,U,bm,a7,aG,f6,dA,fM,qc,qd] [31,29,1,2,1,2,1,8,1,3],p [l,bm,a7,aG,bd,db,f6,fM,sn,bE] rN,p [l,U,bm,a7,aG,bd,dA,db,f6,qb] [210,182,5,28,5,11,1,20,54,5],p [l,U,bm,a7,aG,dA,f6,fM,qc,qd] [31,29,1,2,1,1,2,8,1,3],p [ap,t,f,l,bn,qj,dF,iU,st,iV] [4,1,2,1,1,4,-2,2,1,1],p [ap,f,B,l,bn,qj,dF,iU,sy,iV] [4,8,2,2,2,4,-2,2,2,1],p [ap,t,l,bn,ql,sA,sB,sC,qm,iV] [8,5,1,1,4,4,5,6,4,4],p [ap,f,B,l,bn,qA,dF,sW,sX,qB] [5,7,3,1,1,6,-3,3,5,1],p [ap,t,f,l,bn,qA,dF,iU,tE,qB] [10,1,7,3,3,8,-4,5,1,3],p [l,tR,tS,tT,dz,tU,tV,bj,jc,d9] [155,155,6,1,155,40,30,20,3,195],p [ap,f,B,b,l,bn,jh,dF,we,hl] [5,7,3,3,1,1,6,-3,5,1],p [l,U,b,bm,jh,a7,aG,b8,wh,wi] [31,30,9,1,16,1,-8,4,1,20],p [l,U,bm,a7,rd,aG,ji,b8,bp,wq] [126,118,3,8,11,36,6,12,28,3],p [l,U,bm,rd,aG,ji,bp,ws,wt] [34,34,1,1,4,2,4,1,8],p [l,ql,a7,fI,gY,rn,fX,b8,jn,qm] [3,1,3,1,4,2,4,2,4,1],p [l,U,bm,a7,aG,bd,rn,bp,b8,wY] [210,182,5,28,5,11,1,54,20,5],p [r5,l,U,aG,xc,bp,xd,xe,xf,b8] [20,42,42,25,15,50,1,5,2,20],p [bm,aG,bd,qk,ac,b8,bp,xj,aX,xk] [130,120,300,230,250,540,1440,1,5072,132],p [f,B,l,bn,jh,fT,dF,r0,rE,hl] [14,4,2,2,4,2,-2,2,2,1],p [f,B,b,l,bn,fT,xv,xw,rE,xx] [43,20,3,5,5,3,1,1,20,5],p [l,a7,aG,bd,fg,js,bp,a4,xC,xD] [158,158,76,19,3,120,228,3,111,61],p [l,U,a7,aG,bd,fg,rJ,bp,a4,b8] rO,p [l,U,a7,aG,bd,fg,rJ,bp,jt,b8] rO,p [l,U,a7,aG,bd,fg,rK,bp,a4,b8] rP,p [l,U,a7,aG,bd,fg,rK,bp,jt,b8] rP]
@[reducible] def c5:_L:=[p [x,b,f,l,q,g,d,M,y,a2,dJ,qU,tu,a8] [1,bK,793215704059,42751939927,233615641786,jX,g7,hE,be,hG,81546931663,160973079815,bf,hF],p [x,b,f,B,q,w,g,d,M,y,a2,tx,qU,a8] [4,aV,4156310313559,1777883691359,bL,bf,gk,fk,jA,aO,hJ,325443150768,lI,hV],p [x,b,B,h,q,w,a0,g,d,M,y,a2,hj,a8] [4,aV,390493951439,lI,jP,bf,5858906201,gk,fk,20416266075,aO,hJ,0xf740f2ffe0,hV],p [x,b,f,B,h,w,g,d,K,M,y,a2,hi,al] [4,aV,846807870523,829224574595,bL,bf,0xf63ce05e18,fk,254245280316,jA,aO,1122195858176,184485342840,hY],p [x,f,B,h,q,i,g,F,d,M,aZ,y,dI,aB] [12,lU,lw,lX,lH,hH,lV,bZ,gr,jG,lq,hy,-160653667520,-481960546560],p [x,f,B,h,q,i,g,F,d,M,aZ,y,fR,aC] [12,lU,lw,lX,lH,hH,lV,bZ,gr,jG,lq,hy,-152000,aV],p [x,f,B,h,q,i,bH,g,F,d,M,aZ,y,fc] [12,lU,lw,lX,lH,hH,321306879040,lV,bZ,gr,jG,lq,hy,160653667520],p [x,f,B,ab,q,i,r,j,bH,aK,af,d,a8,qt] [2,728000034000,416000008000,104000012000,34272608282,ae,aF,aH,a9,635781589196,173727397718,-277727409718,145945391299,329727401718],p [x,b,C,h,i,r,O,aL,g,af,d,fb,j1,a2] [2,a9,493944948076,li,ae,hv,425289529664,147672313794,124109225402,62054614701,l5,bZ,369835692674,320217516358],p [x,f,B,i,r,j,g,af,ty,d,a8,j1,dI,aB] [4,1250364418308,69727387718,fh,ht,bs,693727411718,b2,244045881013,-208591113577,li,173136290141,-577835766674,-160653515520],p [x,h,q,i,r,j,bH,aK,g,d,a8,fb,fQ,qv] [4,590121473436,lc,fh,ht,bs,aV,334775044956,346666660000,-87060752718,179027088239,34666652000,87060752718,259605967282],p [x,B,ab,h,i,r,j,g,af,d,ar,b0,dI,aB] [30,590816874400,224527923188,3864272614740,244518803490,17080962045,132955587885,1713838448012,930819220515,401633688800,443016941382,1556980832503,-401634168800,-1204901366400],p [x,ab,h,q,i,r,j,g,d,ar,b0,fR,aC,qy] [40,526038794994,6393455780340,1241092294020,326025071320,22774616060,177274117180,3072873763216,0xf2c72bb7c1,590689255176,1568762411699,0xec305b1202,535511718400,1521636094915],p [x,f,h,i,r,j,bH,g,af,d,ar,b0,fO,fc] [6,579018047828,772854522948,fi,g0,g3,l6,742163398880,gf,80326737760,133508972914,148327206983,118163374880,jT],p [x,b,t,r,j,d,ak,dG,a1,ac,hf,a2,tF,al] [2,a9,1268966313660,aF,aH,835310215262,451770079754,be,1134782613414,b2,1525335306582,1670620418524,916816483092,225067150361],p [x,b,a4,f,l,q,r,w,j,aK,d,ak,hb,a8] [2,a9,1763417740470,657784792286,114108802962,495836206680,aF,ae,aH,929319727400,-464659857700,324598925168,480961111266,368576577715],p [x,b,a4,r,w,j,d,K,ak,dG,a1,ac,a2,al] [44,1767188670720,0xc28a53360d4,25052077666,208223938306,195001528898,-543794262424,3034517621736,6689965433258,75201820073,19634001790718,8398002881796,0xa0ce4094530,3702133678106],p [x,t,q,i,r,j,F,af,d,ak,a1,ac,dI,aB] [36,o2,lv,lp,jB,l4,lR,lJ,o8,i8,oh,oa,-481961002560,-1445881639680],p [x,t,q,i,r,j,F,af,d,ak,a1,ac,fR,aC] [36,o2,lv,lp,jB,l4,lR,lJ,o8,i8,oh,oa,-456000,481960546560],p [x,t,q,i,r,j,bH,F,af,d,ak,a1,ac,fc] [36,o2,lv,lp,jB,l4,963920637120,lR,lJ,o8,i8,oh,oa,481961002560],p [x,b,f,B,l,q,r,j,aK,g,d,bG,b6,a8] [2,a9,6106498064864,1202376507526,570543902810,952271306528,aF,aH,1450959841512,1615036329226,-725479914756,806986182586,ae,564191620507],p [x,b,f,B,h,r,j,g,d,K,b6,hf,a2,al] [10,dn,5325839386490,883489599764,fv,jw,jH,7042349776726,gl,ba,bu,lA,od,i9],p [x,f,B,h,q,i,r,j,g,F,d,bG,dI,aB] [6,i1,gi,i4,gf,fi,g0,g3,0xef1f18e272,hW,i2,fr,-80326833760,-240980273280],p [x,h,q,i,r,j,g,F,d,bG,tM,fR,aC,tN] [4,718733531735,44721275701,fh,ht,bs,790543336709,186652560111,479781581196,80176099137,70571556487,105850554268,53551171840,158775907402],p [x,a4,f,h,q,i,r,j,bH,g,F,d,bG,fc] [6,gi,i1,i4,gf,fi,g0,g3,l6,1331346127257,hW,i2,fr,jT],p [x,b,a4,f,l,q,r,j,aK,g,d,bG,b6,a8] [2,a9,1202376507526,6106498064864,570543902810,952271306528,aF,aH,1450959841512,2817412836752,-725479914756,806986182586,ae,564191620507],p [x,b,a4,f,h,r,j,g,d,K,b6,hf,a2,al] [10,dn,883489599764,5325839386490,fv,jw,jH,7925839376490,gl,ba,bu,lA,od,i9],p [x,a4,f,h,q,i,r,j,g,F,d,bG,dI,aB] [6,gi,i1,i4,gf,fi,g0,g3,1331346127257,hW,i2,fr,-80326833760,-240980273280],p [x,f,B,h,q,i,r,j,bH,g,F,d,bG,fc] [6,i1,gi,i4,gf,fi,g0,g3,l6,0xef1f18e272,hW,i2,fr,jT],p [o,b,B,i,w,j,aL,ad,fd,V,jd,je,aW] [64,1757356415488,5140056960506,122357105146,go,406786275703,go,384000,3281322192240,46413221239,0xd1db63ffb86,5149668032472,19681920956294],p [o,b,B,w,j,aL,ad,fd,V,jd,je,tW,aW] [64,1757356415488,5140056960506,go,406786275703,go,384000,3281322192240,46413221239,0xd1db63ffb86,5149668032472,122357105146,19681920956294],p [o,b,B,i,w,j,aL,ad,da,fd,V,jd,aW] [6,bw,495290933882,24881572442,52456514296,58252104099,52456514296,36000,429139002706,200339204846,24467130243,1338582799210,1402630493112]]
@[reducible] def c6:_L:=[p [ay,b,f,h,i,r,j,oV,a6,aR,a3,oW,aW,oX] [2,bt,jN,ft,hx,bq,br,fo,167233570823,l9,-259365012239,fo,315532882354,fo],p [D,f,ab,h,q,i,O,b4,bT,g,af,d,aa,dx] [1,la,1200,103765047404,27766427977,am,bq,av,hK,130000004400,jE,hs,bI,hB],p [D,b,f,h,w,O,g,F,d,aq,a5,y,fH,q5] [137,5100999476751,3534827940656,28221811738299,133459802346,1956834490400,33467091903650,24057250788580,76767911549421,22188637668973,57306819122522,lN,2835782385384,7895318865860],p [D,b,h,w,O,g,F,d,a5,y,dc,b5,a1,s4] [609,22675245849207,0x721957396743,979791891592,1524675759008,83013664786276,23636162350276,73791234118035,53037815180966,380591035123,1742129771096,56881488493242,50042895457982,3200447761426],p [D,b,f,B,h,w,O,d,a5,q5,b5,s7,s8,s9] [1,av,13676830657,232160509219,bY,am,bq,am,14978091498,100255477926,115445250346,bI,124700719070,219445249144],p [D,b,h,w,O,d,K,aq,a5,y,fH,a1,b5,az] [13,484036446699,2677982135751,10785884244,189441393820,443644631709,764216318020,580555624137,3944154457498,86571749493,276601577856,2840287821306,3109972990000,3178040847050],p [D,b,f,h,w,g,F,d,aj,a5,bF,qa,b5,iS] [8,297868582584,445371022241,1647989006616,59912389992,2193240450737,111985458995,0xf638fe4458,75737197168,1667094401124,1279211168334,42883335456,923562002768,661649375575],p [D,b,f,h,w,g,d,K,aj,aq,a5,qa,iT,bj] [9,335102155407,2496996430813,1853987632443,jO,4463349537871,-145189791415,474780990980,fl,519503626557,1608744327090,48243752388,hS,2611488254577],p [D,b,h,O,d,K,a5,y,bF,fH,a1,b5,si,az] [55,2047846505265,0xa4df41ed385,409731201400,851946423525,1635737155168,8246841137722,170389284705,452537538648,386734207560,0xaedd550100e,9869878707670,241508396490,9678111877244],p [D,b,f,B,h,w,O,g,d,K,aq,a5,dc,qe] [5,186167864115,1269114000365,1167371834557,0xefd05fe4af,g6,jx,lQ,g6,240145969416,288613125865,0xf1171475b2,26802084660,hS],p [D,b,f,h,w,O,g,d,a5,bF,dc,b5,h8,qf] [29,0xfb6785c75b,2455026728,5973960148983,hR,36356842322,6338481705026,hR,408934133292,3443788105247,155452091028,3246190179434,12715260075,3578175072805],p [D,a4,f,h,q,i,O,g,F,af,d,aa,dB,aB] [6,jD,bz,lO,jK,b9,hu,gq,bx,aP,bA,dk,hr,hq],p [D,a4,f,h,q,i,O,g,F,af,d,aa,dC,aC] [6,jD,bz,lO,jK,b9,hu,gq,bx,aP,bA,dk,-76000,bt],p [D,f,B,h,q,i,O,b4,g,F,af,d,aa,f7] [6,bz,jD,lO,jK,b9,hu,l1,i3,bx,aP,bA,dk,jR],p [D,f,h,q,i,b4,bT,g,d,M,aZ,y,f8,dx] [1,377733062950,83716199207,122282426620,4624927578,av,hK,107087035032,hs,19174062064,51554182278,2864121171,6096067752,hB],p [D,b,C,h,a0,g,F,d,K,M,y,f8,aq,a5] [3,jW,395153153722,lF,24881718426,630569317260,242547425152,839978006691,196270013532,221151731958,di,73787334192,532642215471,1494846348902],p [D,f,h,q,i,g,F,d,M,aZ,y,f8,dB,aB] [78,on,om,ob,lx,ol,o3,oe,lK,o1,bv,ld,-968073881398,-2904218680194],p [D,f,h,q,i,g,F,d,M,aZ,y,f8,dC,aC] [78,on,om,ob,lx,ol,o3,oe,lK,o1,bv,ld,-988000,968072893398],p [D,f,h,q,i,b4,g,F,d,M,aZ,y,f8,f7] [78,on,om,ob,lx,1936144798796,ol,o3,oe,lK,o1,bv,ld,968073881398],p [D,f,B,h,q,i,ap,b4,bT,g,d,aZ,h9,dx] [1,la,jE,140998622627,65000003200,am,br,av,hK,92766429177,hs,37233576423,bI,hB],p [D,b,h,a0,d,K,M,y,aq,a5,fH,b5,so,az] [1,av,bY,218483678562,118339375575,227211601504,267073113010,23667875115,339403153986,1145525151166,89311083528,323441556982,16178826366,665529007760],p [D,b,f,h,w,g,d,K,M,y,bF,a5,b5,iS] [6,fq,58491022655,i7,36893667096,1369393094027,310149168127,122327889031,23603356104,8040625398,491041946817,1109609856378,949971514812,233052374041],p [D,b,f,h,w,ap,g,d,K,bF,a5,b5,qi,iS] [12,446802873876,724049262859,2471983509924,89868584988,113605795752,3345853405603,0xeef738ea85,111985458995,1918816752501,2500641601686,1385343004152,64325003184,936481333865],p [D,b,f,h,w,ap,g,d,K,aq,a5,qi,iT,bj] [9,335102155407,2496996430813,1853987632443,jO,fl,4463349537871,-145189791415,474780990980,519503626557,1608744327090,48243752388,hS,2611488254577],p [D,b,h,a0,d,K,M,y,bF,a5,fH,b5,ss,az] [55,2047846505265,0xa4df41ed385,0xaedd550100e,851946423525,1635737155168,0xb4d3b320986,170389284705,452537538648,8246841137722,386734207560,9869878707670,241508396490,9678111877244],p [D,b,f,B,h,w,g,d,K,M,aq,a5,dc,qe] [5,186167864115,1269114000365,1167371834557,0xefd05fe4af,g6,lQ,g6,240145969416,jx,288613125865,0xf1171475b2,26802084660,hS],p [D,b,f,h,w,g,d,M,bF,a5,dc,b5,h8,qf] [29,0xfb6785c75b,2455026728,5973960148983,hR,6338481705026,hR,36356842322,3443788105247,408934133292,155452091028,3246190179434,12715260075,3578175072805],p [D,f,B,h,q,i,ap,g,F,d,aZ,h9,dB,aB] [6,bz,bv,dp,dm,b9,hC,gp,bx,bA,aP,dk,hr,hq],p [D,f,B,h,q,i,ap,g,F,d,aZ,h9,dC,aC] [6,bz,bv,dp,dm,b9,hC,gp,bx,bA,aP,dk,-76000,bt],p [D,f,B,h,q,i,ap,b4,g,F,d,aZ,h9,f7] [6,bz,bv,dp,dm,b9,hC,l1,gp,bx,bA,aP,dk,jR],p [D,f,ab,h,q,i,r,j,b4,bT,g,af,d,dx] [1,la,1200,103765047404,27766427977,am,dP,dR,av,hK,130000004400,jE,hs,hB],p [D,b,f,B,h,r,j,d,ar,b0,fO,dE,aq,a5] [18,670204310814,3419176127076,3895298182366,3707975264886,hw,fl,2687167400946,835532932344,1898700584086,114452429450,jO,1847824518006,5374334693892]]
@[reducible] def c7:_L:=[p [o,b,C,f,ab,i,w,j,ad,g,fd,V,fU] [4,dT,528048775846,9849407159,aU,5913099311,aU,fm,24000,375014372611,547747526172,dl,164395565536],p [o,b,C,f,ab,w,j,ad,g,V,r3,r4,fU] [2,an,163501699636,96577742900,au,au,aU,dh,ll,b1,309352358952,11826198622,88110882079],p [o,b,f,ab,i,w,j,ad,g,da,V,r4,w1] [8,219669551936,713140836,g5,dS,g5,182582500724,48000,731043071740,1677926388543,hL,0xed913fcbbf,1239300521499],p [o,b,C,f,ab,i,w,j,ad,g,V,r3,fU] [4,dT,528048775846,9849407159,aU,5913099311,aU,fm,24000,375014372611,dl,547747526172,164395565536],p [o,b,f,ab,i,w,j,ad,g,da,V,w5,w6] [38,0xf2f14bf170,4960589504967,483447850413,6360032261,483447850413,867266878439,228000,8429656676761,3322773389958,653295377351,2478601042998,199257644774],p [o,b,C,t,ab,i,w,j,ad,g,da,V,w9] [8,219669551936,0xedbbc17623,1238587380663,g5,dS,g5,182582500724,48000,730329930904,438625867044,hL,218956395100],p [o,b,C,t,ab,i,w,aL,ad,da,fd,a1,y] [12,329504327904,2709189445371,1317758335335,10662664579,85309245645,52474440903,126274210964,72000,986373393216,656869185300,969220685392,16892486928],p [o,C,t,l,q,i,a0,aL,df,ad,d,dw,ao,bo] [10,2143543808190,2326126196914,bX,bX,dU,273873553096,lj,gh,822334526092,ju,375827585032,319519295272,lk],p [o,b,C,ap,a0,F,d,K,b7,y,ao,ag,S] [16,439339103872,8685824069952,261554613884,1460659861808,1560941533440,5713999090160,1332018976784,56590742713,149644155255,1527116726238,3832280746664,0x98f96602920],p [o,C,t,i,a0,aL,F,d,dw,b7,ao,fV,aB] [120,29011328295055,22978439271090,d0,8764493726505,dq,gx,gy,4179357773202,bg,5477474481780,hp,ho],p [o,C,t,i,a0,d,K,dw,b7,ao,dK,aC,wd] [120,28683250264827,25168894508145,d0,ib,548282273805,1206221146371,1988902536147,bg,3287019244725,3724752893734,i5,5587131620481],p [o,C,t,i,a0,aL,df,F,d,dw,b7,ao,fW] [120,29011328295055,22978439271090,d0,8764493726505,dq,ia,gx,gy,4179357773202,bg,5477474481780,i6],p [o,b,t,ab,O,aL,ad,d,y,dL,ag,r7,r8] [2,an,1757409391808,1626385653574,530538238212,fp,3360142662140,-1680071325070,au,557605572868,lz,91855791032,3226833071830],p [o,b,f,aL,g,F,d,y,dL,ag,S,r7,r9] [10,gh,0xeb4f3268fa,28682016610,1894876415318,3560641124786,0xa4674e8fa0a,dU,4453792573808,2395175466665,8352886268652,459278955160,3563916680098],p [o,b,F,d,y,dL,ag,S,aj,jl,wo,a1,fQ] [6,bw,1185599947680,2495999824800,41599996480,2679726214994,722343474839,249599822880,123103810414,132615012064,35738090258,547747448178,1268800000640],p [o,b,f,B,w,ad,dL,aj,rf,fQ,wB,wC,rg] [1,g4,jI,l0,bJ,6000,227244061942,b1,dS,bJ,jv,309441844710,88110882079],p [o,b,f,g,F,d,y,S,aj,rf,fQ,wF,qo] [6,bw,927514139291,1475261587469,146904085235,388237814802,8446243464,188859252664,189411316446,118536829038,94705658223,68891843274,2999969030036],p [o,b,ab,w,O,aL,ad,g,d,y,dL,ag,r8] [2,an,707827743254,22963947758,314382899474,125840001652,1593253461416,56742481074,-796626724708,2815414488,409007300762,111611929205,1241118979084],p [o,b,f,ab,l,i,ad,g,af,d,aa,aj,bo,rl] [2,an,lu,259999998000,260000010000,au,780000018000,16000,jY,-390000003000,g1,dl,166552156587,558708750638],p [o,b,f,B,w,d,K,S,aj,ag,bV,az,jp] [10,gh,1900753698030,2813666111660,dU,dU,ln,1392085549284,343839672290,hX,482235626056,2839586612832,56308289760],p [o,b,f,w,g,d,K,S,aj,hm,aE,bV,dM] [159,4365932344728,26868410366972,2262115441334,41383717743689,2262115441334,2519627876067,0xd47f7374268,5467050789411,212656142777,0xb2c5ae511f3,oc,895301807184],p [o,b,f,g,d,K,y,fY,S,aj,ag,rq,ro] [2,an,2064934715310,2247517198036,14077072440,580531419492,2815414488,643668524974,2350279810848,63137105482,1393660782483,22963947758,2747809288620],p [o,b,C,f,w,g,d,K,y,S,aj,aE,dN] [5,gb,881313901052,145968435290,jM,602424642105,92602550495,92113687884,jy,553659822526,l3,558059646025,135136712799],p [o,b,C,t,g,d,K,y,S,aj,aE,jq,dN] [5,gb,981354440826,1805967124140,456456206815,35192681100,57667766247,jy,301056397188,l3,98780690865,jM,215510529952],p [o,b,C,f,w,g,d,fY,S,aj,aE,dM,rg] [1,g4,182751413020,jI,bJ,l0,bJ,hI,25779356246,b1,dS,jv,jS],p [o,b,w,d,ar,K,y,S,aj,rq,aE,bV,dO] [68,1867191191456,539804366930,0xed1ed9a7c2,1551951103171,797774020483,95724092592,5227945333712,2146661586388,240969856842,5661852331204,0xfeb38e92bc4,0xfa2600fcbd4],p [o,b,C,f,w,g,d,K,S,aj,aE,dM,dN] [5,gb,387208658408,617550362030,hD,0xfa0fc7af8d,hD,jS,429781585054,171919836145,hX,28154144880,hN],p [o,b,C,t,l,q,i,a0,ad,d,aa,M,aZ,bo] [10,gh,2143543808190,2326126196914,bX,bX,dU,547747316182,547747586172,ju,56308289760,203907643892,lj,lk],p [o,b,f,w,ap,g,d,S,ag,bV,az,jp,wZ] [2,an,96577742900,au,dl,ll,309352358952,618704705904,dS,lD,175327898258,g1,ln],p [o,b,w,a0,d,K,S,M,ag,az,jp,x4,ru] [42,1153265147664,259999996000,3834232137246,259999996000,572000041600,2807999906400,2390105513628,272404800673,0x9770aa0e07e,236494816992,281366611166,1969116307202],p [o,b,t,a0,F,d,y,S,M,aZ,aE,ff,dO] [5,gb,2427484431773,456456206815,655346349249,1471728900235,hD,322072373474,413433181900,816552175587,2395175466665,229639477580,2049360281419],p [o,b,C,t,a0,d,y,S,M,aE,ff,dN,rv] [1,g4,425448974817,878704695904,91291241363,hD,bJ,128896805230,82686636380,lz,45927895516,146646188383,229897374432]]
@[reducible] def c8:_L:=[p [o,b,C,t,w,a0,d,K,y,S,M,aE,x5] [28,768843431776,8741373322636,5680581761745,186358555813,2556154758164,0xf69889f990,840164762868,hN,5478901151408,1942508707014,7449508827308,540546851196],p [o,b,C,f,w,ap,g,d,K,S,aE,rw,x6] [4,dT,65393404843,668592805255,fj,hL,0xf0b0c3c3d3,fj,hI,483467280548,266261189588,hN,22523315904],p [o,b,f,w,ap,g,d,K,y,S,aE,bV,dO] [5,gb,145968435290,jM,l3,602424642105,92602550495,92113687884,jy,553659822526,558059646025,881313901052,746177188253],p [o,b,C,f,w,ap,g,d,S,aE,dM,dN,rv] [1,g4,182751413020,jI,bJ,b1,l0,bJ,25779356246,dS,jv,hI,jS],p [o,b,C,f,w,ap,g,d,K,S,aE,dM,rw] [4,dT,65393404843,668592805255,fj,hL,0xf0b0c3c3d3,fj,hI,483467280548,266261189588,22523315904,hN],p [o,b,C,t,w,a0,d,K,S,M,dM,jq,dN] [40,i5,0xa63bb5017d4,o5,hP,3651649654520,hP,402073715457,1973816137698,2276290965360,225233159040,hX,1862377206827],p [o,C,t,i,aL,g,F,d,ar,y,aa,fV,aB] [120,25576039674964,31677237719709,d0,1302254385986,2547087769022,1852319471901,4802986303522,1776401702138,bg,237073658076,hp,ho],p [o,C,t,ab,i,aL,g,d,ar,aa,dK,aC,rx] [6,1172311868642,1582523153910,22523303904,g8,dl,113814416272,-91291238362,bX,33784973856,-292417288692,an,bg],p [o,C,t,i,aL,g,F,d,ar,y,dK,aC,rz] [3,605815556980,894168958038,34445921637,31568552741,116030960384,57667766247,162550354660,31568552741,4223121732,39512238348,g4,59268414519],p [o,C,t,i,aL,df,g,F,d,ar,y,aa,fW] [120,25576039674964,31677237719709,d0,1302254385986,ia,2547087769022,1852319471901,4802986303522,1776401702138,bg,237073658076,i6],p [o,a4,f,B,ab,j,df,d,ar,V,dE,dL,ag] [2,428798389864,2279426905080,509495160094,101438111238,aU,an,27458699992,488128556928,b1,bJ,857507151502,lg],p [o,b,f,ab,l,i,j,ad,g,af,d,V,bo,rl] [2,an,lu,259999998000,260000010000,au,aU,780000018000,16000,jY,-390000003000,b1,166552156587,558708750638],p [o,b,C,t,i,j,g,d,V,S,jr,bo,rm] [2,an,lu,go,au,aU,fp,dh,b1,dh,dh,g5,bX],p [o,b,C,t,j,g,d,V,dE,fY,S,jr,ag] [2,an,853004798194,161215879560,aU,fp,515587256920,b1,bJ,lD,0xf016ca35d0,386690445690,lg],p [o,b,C,t,l,q,i,j,ad,g,d,V,fP,bo] [10,gh,1595796492008,2873873513096,bX,bX,dU,228228125905,547747586172,547747316182,ju,171919836145,lj,lk],p [o,b,j,g,d,V,b0,S,fP,hc,dO,a1,ag] [4,dT,fm,42733206332,524064174963,dl,507110338877,0xf409510926,240839786374,au,307573978067,322431759120,442482941746],p [o,b,C,f,w,j,g,d,V,S,fP,rp,bo] [4,dT,350655796516,193155485800,fj,fm,558320451252,11826198622,dl,23652373244,39732525870,lD,170308664847],p [o,b,C,t,j,g,d,V,b0,S,hc,dN,ag] [2,an,79623906814,161215879560,aU,fp,322242034075,b1,193345222845,644484056150,bJ,26842850747,lg],p [o,b,a4,f,B,l,q,w,j,ad,d,V,hb,bo] [2,an,351053024748,1429532359074,562733222332,hZ,hZ,au,aU,753982436140,-376991212070,b1,402770574316,296472751049],p [o,b,t,j,d,V,b0,fO,fY,S,f9,a1,ag] [6,bw,460312969582,ga,966726102225,g9,842242058075,511174477840,80528552241,1933452168450,jF,809953837718,lG],p [o,C,t,f,i,j,d,ar,V,b0,dE,fV,aB] [120,25720742886170,23308300401428,2189565990880,lS,gw,0xffba9aade8,3286128738610,gu,1782812110,bg,hp,ho],p [o,C,t,ab,i,j,g,d,ar,V,dK,aC,rx] [6,1103543934184,1651291088368,91291238362,g8,ga,182582350730,-91291238362,bX,g9,-292417288692,an,bg],p [o,C,t,f,i,j,df,d,ar,V,b0,dE,fW] [120,25720742886170,23308300401428,2189565990880,lS,gw,ia,0xffba9aade8,3286128738610,gu,1782812110,bg,i6],p [o,a4,f,l,q,w,j,df,ad,d,V,ak,hb,bo] [2,1195152858246,585432525576,hZ,hZ,au,aU,an,808899824124,-376991212070,b1,281366611166,402770574316,296472751049],p [o,b,a4,j,F,d,V,ak,dG,a1,ag,S,jr] [12,329504327904,904192977223,273873751086,1380259386662,4640285276280,206303803374,587727154731,g8,3229983785847,lS,3759532933912,1272887983674],p [o,b,t,j,d,V,ak,a1,ag,S,fP,fO,hc] [18,494256491856,1166196102770,410810626629,2819649754434,309455705061,2499883323478,2322490110166,1991173237857,5639299400868,161057104482,1820635557846,116007130107],p [o,b,j,d,K,V,ak,a1,ag,S,f9,aX,xh] [6,bw,ga,-386690433690,541366614366,g9,30192136526,1351320452084,lG,1392085554084,jF,1163786873516,731521369308],p [o,b,w,j,d,V,a1,ag,S,aX,az,rC,xq] [2,an,au,aU,au,b1,fp,dS,51558712492,ll,777793646460,323305522576,ln],p [o,b,t,w,j,d,K,V,a1,S,az,xt,xu] [40,i5,o5,hP,912912503620,hP,402073715457,687679344580,3651649654520,1973816137698,0xa63bb5017d4,hX,1862377206827],p [o,t,ab,i,j,F,d,V,ak,dG,a1,fV,aB] [360,ou,lY,o9,oj,ok,oo,og,oq,lr,ot,-3295047838800,-9885129837120],p [o,t,ab,i,j,F,d,V,ak,dG,a1,dK,aC] [360,ou,lY,o9,oj,ok,oo,og,oq,lr,ot,-4559760,3295043279040],p [o,t,ab,i,j,df,F,d,V,ak,dG,a1,fW] [360,ou,lY,o9,oj,6590081998320,ok,oo,og,oq,lr,ot,3295047838800]]
@[reducible] def c9:_L:=[p [aT,l,U,dy,bk,iP,h3,f3] [2,3,3,1,3,2,3,3],p [aT,l,U,h4,fK,aS,iQ,h3] [5,3,3,3,4,1,3,6],p [l,h4,fK,aN,aS,iQ,sc,sd] [3,3,4,3,1,3,2,8],p [l,U,a7,bl,db,gZ,dA,iN] [10,4,6,2,5,8,2,10],p [l,U,a7,bl,dA,db,gZ,iN] [10,4,6,2,2,5,8,10],p [aT,dy,bk,ha,ac,sv,iP,a4] [7,2,12,3,3,12,16,6],p [l,U,bl,qk,gZ,dA,sz,db] [4,6,2,2,8,2,10,5],p [l,U,a7,bl,hg,qD,qE,hh] ow,p [l,U,a7,bl,hg,qD,qz,hh] ow,p [l,U,a7,bl,hg,t1,t2,hh] ow,p [l,U,a7,bl,hj,hg,qE,hh] [10,6,4,2,2,8,10,5],p [l,U,j4,aN,dy,bk,qq,qX] [6,4,2,2,2,3,3,3],p [l,U,aN,dy,bk,jk,wn,bj] [3,2,1,1,6,8,6,3],p [aT,l,U,dy,bk,fe,jk,rh] [2,3,3,1,3,3,2,3],p [l,h4,dg,aN,aS,jo,iQ,hn] [3,3,4,3,1,2,3,8],p [l,a7,bl,fX,b8,jn,rp,bE] [10,10,2,8,5,10,2,6],p [l,aN,dy,bk,jo,jk,rh,hn] [3,3,1,3,2,2,3,5],p [l,U,x2,aN,bk,fN,x3,j8] [5,3,6,2,-5,1,5,9],p [dH,h4,dg,de,rD,aX,xl,xm] [7,5,6,-5,1,5,5,9]]
@[reducible] def c10:_L:=[p [rU,oY,oZ] bh,p [rX,aX,rY] [1,2,1],p [t,s5,ac] d1,p [t,sg,q9] d1,p [sq,sr,q9] d1,p [iW,gW,sx] bh,p [sS,he,sT] bh,p [qF,ac,sY] bh,p [l,t8,t9] bh,p [l,tg,th] bh,p [qV,tv,tw] d1,p [l,qV,oY] bh,p [l,w2,w3] bh,p [l,w7,w8] bh,p [t,wp,ac] d1,p [aX,wx,wy] d1,p [t,wG,ac] d1,p [t,wS,wT] d1,p [aX,wU,wV] d1,p [iW,x0,x1] bh,p [iW,xE,xF] bh,p [l,xI,xJ] bh]
@[reducible] def c11:_L:=[p [l,U,a7,fI,gY,db,gZ,iN] rQ,p [l,qp,aN,dy,bk,qq,qr] [3,1,3,1,2,2,1],p [f,B,fa,l,hd,sR,iZ,qs,j0] [7,3,3,1,1,6,-3,5,1],p [l,j3,j4,aN,bk,fN,d9,sZ,qI] rR,p [l,j3,j4,aN,bk,fN,d9,t6,t7] rR,p [f,B,fa,l,hd,qW,iZ,j0,tz] [14,6,1,2,2,5,-1,2,-2],p [f,B,fa,l,hd,qW,iZ,j0,tA] [14,6,1,2,2,5,-1,2,2],p [t,qp,bk,ha,tC,ac,tD,qP,qr] [8,6,3,1,3,4,9,6,6],p [l,U,wa,a7,wb,iX,wc,jf,jg] [12,4,6,2,2,9,9,-8,12],p [r5,l,U,fa,fI,bl,ji,wf,b8] [4,16,16,6,2,2,10,10,5],p [l,U,a7,fI,gY,b8,fX,wr] rQ,p [ri,rj,rk,fe,fX,wD,re,wE,aX] [7,3,5,17,26,7,56,4,242],p [l,U,fa,a7,fI,bl,jf,jg,ry] [33,20,3,13,1,6,20,30,15],p [l,U,fa,gY,bl,xg,jf,jg,ry] [20,20,6,2,4,8,20,30,15],p [ri,rj,rk,xn,fX,aX,bS,xo,xp] [5,5,11,20,54,210,28,1,5],p [fJ,l,j3,aN,xA,js,qI,ap,xB] [19,21,5,21,1,40,5,1,20]]
@[reducible] def c12:_L:=[p [ay,b,B,h,i,a0,f2,a6,bD,a3,dw,ao] [1,av,8000,bY,am,41782948093,gc,l2,br,jU,109868682390,104508265458],p [ay,b,C,f,bi,q,i,O,a6,a3,aa,gV] [1,av,244763676831,0xece83513a0,215465775473,bY,am,bq,411997249654,-103765053004,bI,460229444304],p [ay,b,t,h,i,d6,O,bD,a3,aa,d7,bE] [1,av,bW,bY,am,57991733542,219737362780,109241839281,jU,bI,gc,l2],p [ay,b,h,q,i,O,a3,aa,d7,aW,bj,a1] [1,av,205998624827,1000,am,bq,102233571823,bI,157766430177,9467150646,l8,lf],p [ay,b,f,h,i,O,a6,aR,a3,aa,aW,az] [1,av,lh,bY,am,bq,157766431177,gc,-55532860354,bI,br,fo],p [ay,b,f,B,bi,q,i,r,O,bD,a3,gV] [1,av,1351975220046,411997249654,48232202650,bY,am,bI,324999996000,l8,-103765053004,460229444304],p [ay,b,t,h,i,r,d6,O,bD,a3,d7,bE] [1,av,bW,bY,am,bI,57991733542,209016528916,109241839281,jU,gc,l2],p [ay,b,h,q,i,r,j,a3,d7,aW,bj,a1] [1,av,205998624827,1000,am,dP,dR,102233571823,157766430177,9467150646,l8,lf],p [ay,b,f,h,i,r,j,a6,aR,a3,aW,az] [1,av,lh,bY,am,dP,dR,157766431177,gc,-55532860354,br,fo],p [ay,b,B,q3,h,i,r,f2,a6,q4,iM,rW] [2,bt,16000,245348469323,ft,hx,10720833864,hz,334467145646,51250097739,hz,111700722469],p [aD,b,B,h,i,a0,f2,a6,bD,a3,dw,ao] [2,a9,16000,b2,ae,138272570282,346272608282,346272588282,bs,222163378880,261138731803,251136295141],p [aD,b,f,B,bi,q,i,O,bD,a3,aa,gV] [1,bK,1249182210154,381727401718,17727407718,gg,be,365138730803,182000000000,-79782012419,aO,399454801436],p [aD,b,t,h,i,d6,O,bD,a3,aa,d7,bE] [1,bK,bW,gg,be,52000000500,261138729803,129999999500,jV,aO,lb,173136294141],p [aD,b,h,q,i,O,a3,aa,d7,aW,bj,a1] [1,bK,190863700859,1000,be,aF,111081688440,aO,173136301141,8863706859,182000000000,259999995000],p [aD,b,f,h,i,O,a6,aR,a3,aa,aW,az] [1,bK,259408911423,gg,be,aF,173136302141,lb,-62054614701,aO,aH,gd],p [aD,b,f,B,bi,q,i,r,j,a6,a3,gV] [2,a9,1770364420308,399454803436,399454815436,b2,ae,aF,aH,gj,-159564024838,798909602872],p [aD,b,t,h,i,r,d6,O,bD,a3,d7,bE] [1,bK,bW,gg,be,aO,52000000500,251136293141,129999999500,jV,lb,173136294141],p [aD,b,h,q,i,r,j,a3,d7,aW,bj,a1] [2,a9,381727401718,bW,ae,aF,aH,222163376880,346272602282,17727413718,gj,519999990000],p [aD,b,f,h,i,r,j,a6,aR,a3,aW,az] [2,a9,518817822846,b2,ae,aF,aH,346272604282,346272608282,-124109229402,bs,328545212564],p [aD,b,B,q3,h,q,i,r,f2,a6,iM,sO] [2,a9,16000,211545210064,342727408218,38999995500,ae,hv,bs,gj,56727407218,119945395299],p [j9,b,C,t,iY,i,r,O,r1,bD,a3] [2,an,10000,519999981001,bW,au,g1,91291243363,10999,91291241363,73104311174],p [j9,b,t,i,r,j,a0,a6,q4,iM,tP] [2,an,519999984000,au,11261640953,16999,91291216364,91291242362,dh,fm,82197782768]]
@[reducible] def c13:_L:=[p [gW,aX] [1,1],p [sj,aX] [1,1],p [aX,gW] [1,1],p [gW,oZ] [1,1]]
@[reducible] def c14:_L:=[p [h0,fJ,iO,h1,rZ,h2,s0,s1,s2,s3] [33,68,203,812,812,34,406,1624,136,67],p [f,B,l,bn,tI,fT,dF,r0,tJ,tK,tL] [21,8,3,3,1,1,-2,1,-4,1,6],p [h0,fJ,iO,h1,h2,wu,jm,re,wv,ww] [33,340,203,812,34,406,812,1624,67,136],p [bi,h0,fJ,iO,h1,h2,jm,rr,rs,rt,hn] [406,33,340,203,812,34,812,1624,136,67,406],p [h0,fJ,h1,wP,h2,jm,rr,rs,rt,wQ,wR] [165,1700,1015,609,170,4466,8120,680,335,812,2233],p [bi,l,xy,a7,aG,bd,fg,js,bp,jt,xz] [111,289,35,289,80,20,9,360,240,9,35],p [f,B,l,bn,rF,fT,rG,rH,rI,xG,hl] rS,p [f,B,l,bn,rF,fT,rG,rH,rI,jc,hl] rS]
@[reducible] def c15:_L:=[p [D,b,h,w,O,g,d,K,aq,a5,y,q8,se,sf] [1827,68025737547621,376359489385929,2001818244326,9963065269344,399169680732774,21183278751971,0x5ed0d7df31bc,0x7b33cb37344f,459370818290790,3836292101529,5551686671352,7844381718568,79180992836512],p [D,b,f,h,w,g,d,K,M,y,aq,a5,iT,q8] [169,6292473807087,0xf495122dcb8,34813767764763,395153153722,53731309945450,368755551817,0xf25589d6b74,1952864802560,870496084859,23683061011981,67349809762674,4378878026200,2576073877928],p [x,b,f,l,h,g,d,K,b7,y,a2,ao,t5,al] [140,5622873043200,22254825777464,22242532841824,48963451102084,58654825637464,5705438748100,0xfd333cfa2e8,87199921845,0xf5609c0f3f,81010003703272,5084979337970,oi,27165578021470],p [o,b,g,F,d,ar,y,dL,S,wH,aj,wI,r9] [320,8786782077440,0xfdd936d98d4,37246049022771,0x66f47baf2f11,2942215403451,292417212696,89857201325975,77416268252502,632196421536,0x979a347da10,3832280746664,98597413853484],p [o,b,f,w,g,d,K,y,S,aj,hm,wO,aE] [1421,39018804162632,313899842146954,27485140562986,443624696123777,53750397548876,42638361715551,oc,0xfce38bcfe764,0xb373fad04f5,0xd1ddf82805d,0xbd54ff852f8,378062572985881],p [o,b,B,w,d,K,y,S,aj,ag,bV,az,jl] [350,9610542897200,31951934477050,2610634695020,0xb049ab2d212,26651687427374,1900753698030,0x76fe86b80dbc,8232881134090,42060986212955,18398849870384,0x7fbb28469668,5632224650520],p [o,b,f,w,g,d,K,y,S,aj,hm,aE,ff] [1421,39018804162632,313899842146954,27485140562986,443624696123777,53750397548876,42638361715551,oc,0xfce38bcfe764,38353514638053,0xd1ddf82805d,378062572985881,0xbd54ff852f8],p [o,b,a0,d,K,y,S,M,ag,bV,az,jl,wW] [14,384421715888,1278077379082,2599999960000,5719999928800,519999992000,28079999551200,1836701821876,0x939dd8cd00b,1159038761334,0xf7fa86f988a,2001168362336,339544456278],p [o,b,w,a0,d,K,y,S,M,ag,bV,az,wX] [210,5766325738320,1250730226460,19171160686230,2728822832660,6003410483852,295618521240,29471286340728,0xb681b6caa3c,7077315414005,0x936e34928ae,59750063772354,1160484288130],p [o,b,w,a0,d,K,S,M,aE,dM,jq,bV,dO] [170,4667977978640,1117239222065,0xe1d6af12f9e,1117239222065,1913116891197,9886944988918,9674236602780,o5,957240925920,0xfa0fc7af8d,48822112471526,41383717743689],p [o,C,t,i,j,g,d,V,b0,dE,dK,aC,rz] [150,17635710218610,36585417102876,1166391720756,3423421888575,0xc744f4d4822,4659062938260,2578797542175,823760699790,383530223847,6572255577320,1372934699600,9858386215830]]
@[reducible] def c16:_L:=[p [dH,qn,ac,qo] [3,1,1,2],p [ts,qR,j8,qS] [2,2,2,1],p [qR,j8,tt,qS] [2,2,2,1],p [t,qn,ac,a1] [2,1,1,3]]
@[reducible] def c17:_L:=[p [o,b,t,ax,d,ar,K,y,S,aj,aE,ff,bU,dO] [28,768843431776,0xb1eda012004,5939470569980,-4134915212760,639038689541,2347511672907,360911071444,1120216098108,240928939524,0xc32f410654c,1285981074448,5939470569980,0xb5ebb8c4ece],p [o,b,t,j,aA,d,V,ak,a1,ag,S,f9,xi,rC] [6,bw,4069423732022,ga,2706833071830,2320142638140,g9,1293380903380,2614509218938,lG,4640285240280,jF,2706833071830,4140778159986],p [o,C,t,i,j,ax,g,F,d,V,b6,dd,fV,aB] [120,op,os,d0,gw,dq,ib,gx,gy,gu,bg,dq,hp,ho],p [o,C,t,i,j,ax,g,F,d,V,b6,dd,dK,aC] [120,op,os,d0,gw,dq,ib,gx,gy,gu,bg,dq,-1519920,i5],p [o,C,t,i,j,ax,df,g,F,d,V,b6,dd,fW] [120,op,os,d0,gw,dq,ia,ib,gx,gy,gu,bg,dq,i6]]
@[reducible] def c18:_L:=[p [qJ,j5,qK,t3,t4,j6] [4,-2,2,2,4,1],p [qJ,j5,qK,he,tr,j6] [4,-2,2,2,4,1],p [l,U,ja,tQ,jb] ox,p [l,tX,aN,tY,aW,a1] [1,1,1,1,1,2],p [l,U,ja,tZ,jb] ox,p [l,U,ja,w4,jb] ox,p [dH,rD,rA,aX,xr,xs] [2,1,4,5,5,4]]
@[reducible] def c19:_L:=[p [l,h5,bi,dz,f4,fL,h6,h7,f5,iR,q6,sa] rT,p [l,h5,bi,dz,f4,fL,h6,h7,f5,iR,q7,sb] rT,p [l,h5,dz,f4,fL,qh,f5,iR,h6,h7,q6,sm] [812,15,812,145,319,52,26,29,580,1566,104,41],p [l,h5,dz,f4,fL,qh,f5,h6,h7,fM,sp,q7] [2030,46,2030,406,812,144,72,1421,4060,406,118,288],p [l,bi,dz,ra,f4,f5,wj,rb,rc,wk,wl,wm] [54,10,54,98,319,5,69,100,246,19,20,5],p [l,bi,dz,ra,f4,fL,f5,rc,rb,wM,wN,jn] [146,40,146,46,158,40,4,292,139,4,16,118]]
@[reducible] def c20:_L:=[p [o,b,C,f,j,g,F,d,V,b6,S,dO,ag] [6,bw,980312957582,3769947167910,ga,4317694616088,1417864935530,4640285240280,g9,g8,3609110702440,499507116294,d0],p [o,b,a4,f,l,q,j,ad,g,d,V,bG,b6,bo] [2,an,897706106454,7432805459778,0xfc96b4d266,0xfc96b4d266,aU,1578922028012,3275947177168,-789461008006,b1,918357819236,au,605825098001],p [o,b,C,f,j,g,d,K,V,b6,S,ru,ag] [2,an,587797686994,1256649055970,aU,1439231538696,dU,283572987106,b1,au,1392085558884,117070615008,lz]]
@[reducible] def c21:_L:=[p [aT,h,sH,a1,sI] [3,2,1,1,2]]
@[reducible] def c22:_L:=[p [x,b,f,h,w,O,ax,g,d,K,a2,al,y,bU,qw] [1014,40725666184320,73453098529198,0xb005103be222,2158504068336,0xc284764ccb6,28132095846730,337093097515198,4557565669736,0x6675b3fe2a16,459737993196936,0x9389dd7c6367,6106231489626,28132095846730,19353690570870],p [x,b,f,l,h,ax,g,d,K,b7,y,a2,ao,tp,al] [252,0x93484d4a500,29936934079276,22684983709296,70782636577764,oi,95456933827276,3039966660752,32765571788348,156959859321,1896998089995,0x7cbae93eb7d0,9152962808346,oi,48898040438646]]
end _FC_WideEven70
end
open _FC_WideEven70 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22)
private theorem _K0:FQ.allOk 12 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 6 c1=true:=by decide +kernel
private theorem _K2:FQ.allOk 13 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 14 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 9 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 13 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 13 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 13 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 13 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 7 c9=true:=by decide +kernel
private theorem _K10:FQ.allOk 2 c10=true:=by decide +kernel
private theorem _K11:FQ.allOk 8 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 11 c12=true:=by decide +kernel
private theorem _K13:FQ.allOk 1 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 10 c14=true:=by decide +kernel
private theorem _K15:FQ.allOkB 2305843009213693952 13 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 3 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 14 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 5 c18=true:=by decide +kernel
private theorem _K19:FQ.allOk 11 c19=true:=by decide +kernel
private theorem _K20:FQ.allOk 13 c20=true:=by decide +kernel
private theorem _K21:FQ.allOk 4 c21=true:=by decide +kernel
private theorem _K22:FQ.allOkB 1152921504606846976 14 c22=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private abbrev _P:=@FQ.S.P
private theorem _0{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c0 i).rs:=FQ.f12 _K0 i
private theorem _1{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c1 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K1 i)
private theorem _2{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c2 i).rs:=FQ.f13 _K2 i
private theorem _3{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c3 i).rs:=FQ.f14 _K3 i
private theorem _4{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c4 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K4 i)
private theorem _5{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c5 i).rs:=FQ.f13 _K5 i
private theorem _6{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c6 i).rs:=FQ.f13 _K6 i
private theorem _7{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c7 i).rs:=FQ.f13 _K7 i
private theorem _8{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c8 i).rs:=FQ.f13 _K8 i
private theorem _9{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c9 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K9 i)
private theorem _10{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c10 i).rs:=_ae [x0,x1] _ (FQ.f2 _K10 i)
private theorem _11{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c11 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K11 i)
private theorem _12{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c12 i).rs:=FQ.f11 _K12 i
private theorem _13{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c13 i).rs:=_ae [x0] _ (FQ.f1 _K13 i)
private theorem _14{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c14 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K14 i)
private theorem _15{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c15 i).rs:=FQ.fB13 _K15 i
private theorem _16{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c16 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K16 i)
private theorem _17{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c17 i).rs:=FQ.f14 _K17 i
private theorem _18{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c18 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K18 i)
private theorem _19{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c19 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] _ (FQ.f11 _K19 i)
private theorem _20{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c20 i).rs:=FQ.f13 _K20 i
private theorem _21{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c21 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K21 i)
private theorem _22{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):FQ.ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c22 i).rs:=FQ.fB14 _K22 i
end _FQCerts
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
theorem payE256unit364:EvenRules53 256 ⟨205998627827,2000,-218483678562,55532860354,111700722469,-167233572823,-102233572823,0,37233572823,260000002000,7489048749,5360416932,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.pay.pos;have D:=h.pay.pole.1;have F:=h.q.hv.1;have J:=h.so;have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_12 0 z A K B C uv uk ez ezr d0x0 d1x0 d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact _P fun z=>_12 1 z A h.q.he.1 F h.q.hr J C un ez d0x0 d2x0 d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_12 2 z A h.q.hi B C re un ezr d0x0 d2x0 d3x0 d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_12 3 z A B J C un d0x0 d2x0 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         exact _13 0 d1x0 d6x4
       ·exact _P fun z=>_12 4 z A F B C un ez erz d0x0 d2x0 d4x0 d5x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact _P fun z=>_12 5 z A F K h.q.hr J C D un ezr d0x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·exact _P fun z=>_12 6 z A h.q.hi B C D re un ezr d0x0 d2x0 d3x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_6 0 z A F B C D ut ay ez erz d0x0 d1x1 d3x0 d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_12 7 z A B J C D ut d0x0 d2x0 d3x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         exact _10 0 ya d4x0 d6x1
       ·exact _P fun z=>_12 8 z A F B C D ut ez erz d0x0 d3x0 d5x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 0 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 1 z A h.q.he.2 B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 0 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 2 z A F B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 0 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 2 z A F B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 0 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 3 z A F B C D ut ez erz d0x0 d1x1 d1x3 d2x0
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact _P fun z=>_0 4 z A K B J D ut ez d0x0 d1x1 d1x2 d1x3 d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact _P fun z=>_0 5 z A F B J C D ut ez d0x0 d1x1 d2x0 d3x0
     ·exact _P fun z=>_0 6 z A F B J C D ut ez d0x0 d1x1 d1x3 d3x0
  ·exact _P fun z=>_0 7 z A h.q.he.1 F B J D h.pay.floor ut ez erz az d0x0
  ·exact _P fun z=>_12 9 z A K h.q.hK B C D uk ez kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact _P fun z=>_0 8 z h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.1;have C:=h.bi;have D:=high.w5;have F:=h.q.hc;have J:=h.so;have K:=h.q.hv.2;have V:=h.pay.floor;have W:=h.q.he.2;have d:=h.pay.pole.1;have f:=h.pay.pos;have g:=h.q.hi;have j:=h.q.ha;have l:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact _10 1 d0x0 d1x0 d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _P fun z=>_6 1 z B j C J f un cm hg ie la A d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact _13 0 d0x0 d5x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d8x0|d8x0
          ·exact _P fun z=>_6 2 z F B C V un ie lm A d3x0 d4x0 d5x1 d7x0 d8x0
          ·exact _P fun z=>_3 0 z F B C V un ay ie lm A d3x0 d4x0 d5x1 d6x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d8x0|d8x0
          ·rcases step53 k (212) with d9x0|d9x0
           ·exact _11 0 B K ie lm A d3x0 d4x0 d9x0
           ·rcases splitGap53 h.modT (by decide) (89) with d10x0|d10x0
            ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
             ·rcases step53 p (276) with d12x0|d12x0
              ·exact _14 0 V un lm A d4x0 d5x1 d8x0 d9x0 d10x0 d12x0
              ·exact _P fun z=>_6 3 z F C V un ie lm A d4x0 d5x1 d7x0 d9x0 d11x0 d12x0
             ·exact _10 2 un d7x0 d11x4
            ·rcases step53 w (342) with d11x0|d11x0
             ·rcases step53 r (170) with d12x0|d12x0
              ·exact _1 0 B K j hg ie lm d12x0
              ·exact _P fun z=>_6 4 z F B K C V un A d4x0 d8x0 d9x0 d10x0 d11x0 d12x0
             ·exact _9 0 W B K lm A d4x0 d8x0 d11x0
          ·exact _P fun z=>_3 1 z F B C V un ay ie lm A d3x0 d4x0 d6x0 d7x0 d8x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·exact _9 1 W B K ya hg lm d6x0 d7x0
         ·rcases splitGap53 h.modT (by decide) (88) with d8x0|d8x0
          ·rcases step53 p (269) with d9x0|d9x0
           ·exact _19 0 B V un ie A D d3x0 d4x0 d5x1 d7x0 d8x0 d9x0
           ·rcases step53 T (351) with d10x0|d10x0
            ·rcases splitGap53 h.modT (by decide) (87) with d11x0|d11x0
             ·rcases step53 p (279) with d12x0|d12x0
              ·exact _19 1 B V un ie A D d3x0 d4x0 d5x1 d7x0 d11x0 d12x0
              ·rcases step53 r (172) with d13x0|d13x0
               ·exact _9 2 B ya hg ie lm d6x0 d7x0 d13x0
               ·exact _P fun z=>_15 0 z F C V un ie A D d3x0 d4x0 d5x1 d11x0 d12x0 d13x0
             ·exact _10 3 un d10x0 d11x0
            ·rcases h.vCases with d11x0|⟨d11x0,d11x1,d11x2,d11x3,d11x4,d11x5⟩
             ·rcases step53 k (212) with d12x0|d12x0
              ·exact _9 3 B K ie D d3x0 d4x0 d7x0 d12x0
              ·rcases step53 p (273) with d13x0|d13x0
               ·rcases step53 e (0) with d14x0|d14x0
                ·exact _4 0 B V ie A D d3x0 d4x0 d12x0 d13x0 d14x0
                ·exact _P fun z=>_6 5 z F C V un A D d3x0 d4x0 d5x1 d8x0 d11x0 d12x0 d14x0
               ·rcases step53 a (4) with d14x0|d14x0
                ·exact _P fun z=>_6 6 z F B C V ie lm A d1x0 d4x0 d7x0 d10x0 d12x0 d14x0
                ·rcases step53 e (0) with d15x0|d15x0
                 ·exact _P fun z=>_6 7 z F B C V ie A D d1x0 d3x0 d4x0 d10x0 d14x0 d15x0
                 ·exact _P fun z=>_6 8 z F C un A D d4x0 d5x1 d7x0 d8x0 d11x0 d12x0 d13x0 d15x0
             ·exact _13 1 d10x0 d11x4
          ·rcases step53 p (266) with d9x0|d9x0
           ·exact _4 1 B K V ie A D d3x0 d4x0 d7x0 d9x0
           ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
            ·rcases step53 k (212) with d11x0|d11x0
             ·exact _9 3 B K ie D d3x0 d4x0 d7x0 d11x0
             ·rcases step53 p (268) with d12x0|d12x0
              ·rcases step53 w (344) with d13x0|d13x0
               ·exact _4 2 B K V ie A d4x0 d7x0 d11x0 d12x0 d13x0
               ·rcases splitGap53 h.q.hp (by decide) (86) with d14x0|d14x0
                ·exact _1 1 W B K D d4x0 d13x0 d14x0
                ·exact _P fun z=>_6 9 z F B K C V un ie A D d3x0 d4x0 d8x0 d14x0
              ·rcases step53 w (344) with d13x0|d13x0
               ·exact _P fun z=>_6 10 z F B C V un ie A d4x0 d7x0 d8x0 d11x0 d12x0 d13x0
               ·exact _P fun z=>_0 9 z F C un ie D d3x0 d4x0 d8x0 d10x0 d11x0 d12x0 d13x0
            ·exact _10 2 un d8x0 d10x4
      ·exact _P fun z=>_6 11 z W B C J f un ie lm la A d2x0 d4x0 d4x1
      ·exact _P fun z=>_6 12 z W B C J f un ie lm la A d2x0 d4x0 d4x1
      ·exact _P fun z=>_6 13 z B K C J f un cm ie lm la A d2x0 d4x1
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact _13 0 d0x0 d2x0
    ·rcases step53 T (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
      ·exact _1 2 W B K hg lm d1x2 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_6 14 z B C J f cm hg ie A d1x0 d1x2 d2x1 d3x0 d5x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·exact _P fun z=>_6 15 z F h.q.he.1 C uv ie lm A D d1x0 d2x1 d3x0 d5x0 d6x0
        ·exact _P fun z=>_6 16 z B C J f ie lm A d1x0 d1x2 d2x1 d3x0 d6x0 d6x1
        ·exact _P fun z=>_6 17 z B C J f ie lm A d1x0 d1x2 d2x1 d3x0 d6x0 d6x1
        ·exact _P fun z=>_6 18 z B C J f cm ie lm A d1x0 d1x2 d2x1 d3x0 d6x1
     ·rcases splitGap53 h.q.hp (by decide) (85) with d4x0|d4x0
      ·exact _1 2 W B K hg lm d1x2 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_6 19 z B K C J f um cm hg ie A d1x2 d3x0 d5x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (88) with d7x0|d7x0
         ·rcases step53 p (270) with d8x0|d8x0
          ·exact _19 2 B V ie A D d1x0 d2x1 d4x0 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 k (212) with d9x0|d9x0
           ·exact _9 4 B K ie D d4x0 d5x0 d6x0 d9x0
           ·rcases step53 p (274) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact _4 3 B V ie A D d5x0 d6x0 d9x0 d10x0 d11x0
             ·exact _P fun z=>_6 20 z F C uv A D d1x0 d2x1 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0
            ·rcases step53 T (353) with d11x0|d11x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·exact _P fun z=>_6 21 z F B C V ie A D d1x0 d2x1 d4x0 d6x0 d9x0 d12x0
              ·rcases step53 p (275) with d13x0|d13x0
               ·rcases splitGap53 h.modT (by decide) (87) with d14x0|d14x0
                ·exact _19 3 B V ie A D d1x0 d2x1 d5x0 d6x0 d9x0 d13x0 d14x0
                ·exact _10 4 d1x0 d11x0 d14x0
               ·rcases splitGap53 h.modT (by decide) (87) with d14x0|d14x0
                ·exact _P fun z=>_15 1 z F B C V ie A D d1x0 d2x1 d5x0 d6x0 d12x0 d14x0
                ·exact _10 4 d1x0 d11x0 d14x0
             ·rcases step53 a (4) with d12x0|d12x0
              ·exact _P fun z=>_6 22 z F B C V um ie A D d4x0 d6x0 d9x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact _P fun z=>_6 23 z F B C V um ie A D d5x0 d6x0 d11x0 d12x0 d13x0
               ·exact _P fun z=>_6 24 z F C uv A D d1x0 d2x1 d4x0 d6x0 d7x0 d9x0 d10x0 d13x0
         ·rcases step53 p (266) with d8x0|d8x0
          ·exact _4 4 B K V ie A D d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (212) with d9x0|d9x0
           ·exact _9 4 B K ie D d4x0 d5x0 d6x0 d9x0
           ·rcases step53 p (268) with d10x0|d10x0
            ·rcases step53 w (344) with d11x0|d11x0
             ·exact _4 5 B K V ie A d4x0 d6x0 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (86) with d12x0|d12x0
              ·exact _1 1 W B K D d6x0 d11x0 d12x0
              ·exact _P fun z=>_6 25 z F B K C V ie A D d1x0 d5x0 d6x0 d7x0 d12x0
            ·rcases step53 w (344) with d11x0|d11x0
             ·exact _P fun z=>_6 26 z F B C V ie A d1x0 d4x0 d6x0 d7x0 d9x0 d10x0 d11x0
             ·exact _P fun z=>_0 10 z F C uv ie D d1x0 d5x0 d6x0 d7x0 d9x0 d10x0 d11x0
        ·exact _P fun z=>_6 27 z B K C J f um ie lm A d1x2 d3x0 d6x0 d6x1
        ·exact _P fun z=>_6 28 z B K C J f um ie lm A d1x2 d3x0 d6x0 d6x1
        ·exact _P fun z=>_6 29 z B K C J f um cm ie lm A d1x2 d3x0 d6x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact _P fun z=>_6 30 z B j C J f d ut cm hg ie la A d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact _P fun z=>_6 31 z F B K C d ut A l d0x1 d0x2 d0x3 d1x0 d2x0
    ·exact _P fun z=>_2 0 z j C J f d ut ie la A l d0x1 d2x0 d2x1
    ·exact _P fun z=>_2 1 z j C J f d ut ie la A l d0x1 d2x0 d2x1
    ·exact _P fun z=>_2 2 z B C J f d ut cm ie la A l d0x1 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact _4 6 W g B h.b0 J hg A d0x2 d3x0 d4x0
      ·exact _P fun z=>_2 3 z W g j d ut cm hg A d0x3 d1x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact _13 2 d0x0 d5x0
       ·exact _9 5 W lm A d0x1 d1x0 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_2 4 z F W B h.b0 J d V ut hg A d0x1 d0x2 d6x0
        ·exact _P fun z=>_2 5 z F d ut A d0x1 d1x0 d2x0 d3x0 d4x0 d5x1 d5x2 d5x3 d6x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
        ·exact _10 5 ay d5x1 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·exact _1 3 W hg lm d0x1 d1x0 d5x1 d7x0
         ·rcases step53 k (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _4 7 W B K h.b0 J hg A d0x2 d8x0 d9x0
           ·exact _9 6 B K D d0x1 d4x0 d7x0 d8x0 d9x0
          ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _4 8 W g h.b0 J ay d0x2 d3x0 d8x0 d9x0 d10x0
            ·exact _P fun z=>_3 2 z F g d ut ay A d0x1 d1x0 d2x0 d4x0 d5x3 d7x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _P fun z=>_2 4 z F W B h.b0 J d V ut hg A d0x1 d0x2 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (104) with d11x0|d11x0
             ·rcases step53 k (220) with d12x0|d12x0
              ·exact _P fun z=>_2 6 z F W d ut A D d0x1 d1x0 d2x0 d4x0 d5x3 d10x0 d12x0
              ·exact _P fun z=>_2 7 z F W d ut A D d0x1 d1x0 d2x0 d4x0 d5x3 d11x0 d12x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·exact _P fun z=>_2 8 z F d V ut A D d0x1 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact _16 0 W d0x1 d1x0 d12x0
      ·exact _P fun z=>_2 9 z g J f d ut lm la A d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact _P fun z=>_2 10 z g J f d ut lm la A d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact _P fun z=>_2 11 z g J f d ut cm lm la A d0x1 d1x0 d2x0 d4x1
    ·exact _21 0 W C d0x1 d1x0 d2x0
   ·exact _1 4 W g l d0x2 d1x0 d1x1
  ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
   ·exact _11 1 B ay ie lm A d0x1 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _P fun z=>_2 12 z B K h.b0 J d ut cm hg ie A d0x1 d0x3 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact _P fun z=>_2 13 z F B K C d ut ie lm A D d0x3 d2x0 d3x0
     ·exact _P fun z=>_3 3 z B K C J f d ut ya ie lm A d1x0 d3x0 d3x1
     ·exact _P fun z=>_3 4 z B K C J f d ut ya ie lm A d1x0 d3x0 d3x1
     ·exact _P fun z=>_3 5 z W B C J f d ut ya cm ie lm A d1x0 d3x1
  ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
   ·exact _11 1 B ay ie lm A d0x1 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _P fun z=>_2 14 z W B h.b0 J d ut cm hg ie A d0x1 d0x3 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact _P fun z=>_2 13 z F B K C d ut ie lm A D d0x3 d2x0 d3x0
     ·exact _P fun z=>_3 6 z W B C J f d ut ya ie lm A d1x0 d3x0 d3x1
     ·exact _P fun z=>_3 7 z W B C J f d ut ya ie lm A d1x0 d3x0 d3x1
     ·exact _P fun z=>_3 5 z W B C J f d ut ya cm ie lm A d1x0 d3x1
theorem payE512unit406:EvenRules53 512 ⟨190863703859,2000,-259999999000,62054614701,119945395299,-182000000000,-111081689440,0,40163378880,260000002000,8150626783,5001218331,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.bi;have C:=h.pay.pos;have D:=h.pay.pole.1;have F:=h.q.hv.1;have J:=h.so;have K:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact _P fun z=>_12 10 z A K B C uv uk ez ezr d0x0 d1x0 d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact _P fun z=>_12 11 z A F K h.q.hr J C un ezr d0x0 d2x0 d3x0
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact _P fun z=>_12 12 z A h.q.hi B C re un ezr d0x0 d2x0 d3x0 d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_12 13 z A B J C un d0x0 d2x0 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         exact _13 0 d1x0 d6x4
       ·exact _P fun z=>_12 14 z A F B C un ez erz d0x0 d2x0 d4x0 d5x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact _P fun z=>_12 15 z A F K h.q.hr J C D ut ez d0x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·exact _P fun z=>_12 16 z A h.q.hi B C D re un ezr d0x0 d2x0 d3x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_2 15 z A F B C D ut ay ez erz d0x0 d1x1 d3x0 d4x0
      ·rcases step53 e (0) with d5x0|d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact _P fun z=>_12 17 z A B J C D ut d0x0 d2x0 d3x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
         exact _10 0 ya d4x0 d6x1
       ·exact _P fun z=>_12 18 z A F B C D ut ez erz d0x0 d3x0 d5x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 11 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 12 z A h.q.he.2 B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 11 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 13 z A F B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 11 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 12 z A h.q.he.2 B C D ut ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact _P fun z=>_0 11 z A F B J C D ut ez d0x0 d1x1 d1x2 d2x0
    ·exact _P fun z=>_0 14 z A F B C D ut ez erz d0x0 d1x1 d1x3 d2x0
   ·rcases step53 a (2) with d2x0|d2x0
    ·exact _P fun z=>_0 15 z A K B J D ut ez d0x0 d1x1 d1x2 d1x3 d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact _P fun z=>_0 16 z A F B J C D ut ez d0x0 d1x1 d2x0 d3x0
     ·exact _P fun z=>_0 17 z A F B J C D ut ez d0x0 d1x1 d1x3 d3x0
  ·exact _P fun z=>_0 18 z A h.q.he.1 F B J D h.pay.floor ut ez erz az d0x0
  ·exact _P fun z=>_12 19 z A K h.q.hK B J C D uk ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·exact _P fun z=>_0 19 z h.q.hc h.q.hv.1 h.q.hs h.bi h.so h.pay.pos h.pay.pole.1 re uk hg ie d0x0
  ·exact _P fun z=>_2 16 z h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.1;have C:=h.bi;have D:=h.q.hc;have F:=h.so;have J:=h.q.hv.2;have K:=h.pay.pos;have V:=h.pay.pole.1;have W:=h.q.he.2;have d:=high.w5;have f:=h.q.hi;have g:=h.pay.floor;have j:=h.q.he.1;have l:=h.b0;have o:=h.q.ha;have t:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact _10 1 d0x0 d1x0 d2x0
    ·rcases step53 r (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact _11 2 B J o l F hg A d3x0 d4x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact _13 0 d0x0 d5x0
       ·exact _P fun z=>_2 17 z B J C g un cm hg ie A t d3x0 d4x0 d5x1
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d5x0|d5x0
       ·exact _10 6 W d3x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (204) with d7x0|d7x0
         ·exact _P fun z=>_2 18 z D B J o F K un hg la A d2x0 d6x0 d7x0
         ·rcases step53 a (0) with d8x0|d8x0
          ·exact _P fun z=>_2 19 z D j C K un av ie la A d2x0 d4x0 d7x0 d8x0
          ·rcases step53 k (307) with d9x0|d9x0
           ·exact _P fun z=>_0 20 z D B J C F K un hg ie d2x0 d7x0 d9x0
           ·exact _P fun z=>_2 20 z D C F K un hg ie A d2x0 d6x0 d7x0 d8x0 d9x0
        ·rcases h.cash67 with d7x0|⟨d7x0,d7x1⟩
         ·exact _13 0 d0x0 d7x0
         ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d8x0|d8x0
          ·exact _P fun z=>_3 8 z D B C g un ay ie lm A d4x0 d5x0 d6x0 d7x1 d8x0
          ·rcases splitGap53 h.modT (by decide) (173) with d9x0|d9x0
           ·exact _P fun z=>_22 0 z D B C g un ya ie A d d4x0 d6x0 d7x1 d8x0 d9x0
           ·exact _P fun z=>_3 9 z D B J C g un ya ie A d d4x0 d6x0 d8x0 d9x0
      ·exact _P fun z=>_2 21 z B J C F K un ie lm la A d2x0 d4x0 d4x1
      ·rcases splitGap53 h.q.hp (by decide) (511) with d5x0|d5x0
       ·exact _1 5 W B J o lm d4x0 d5x0
       ·exact _P fun z=>_2 22 z B C F K un ie lm A t d2x0 d4x0 d4x1 d5x0
      ·exact _P fun z=>_2 23 z W B C F K un cm ie lm la A d2x0 d4x1
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact _13 0 d0x0 d2x0
    ·rcases step53 r (342) with d3x0|d3x0
     ·exact _1 6 B J hg ie lm d1x2 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
        ·rcases step53 T (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _4 9 W B J l F hg A d1x2 d6x0 d8x0
          ·exact _P fun z=>_3 10 z D f C uv ay A d0x1 d1x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _4 9 W B J l F hg A d1x2 d6x0 d8x0
          ·exact _P fun z=>_3 11 z D W C g uv ay ie A d1x0 d2x1 d3x0 d4x0 d5x0 d8x0
        ·rcases step53 k (341) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _P fun z=>_2 24 z D B J C F K hg ie A d1x0 d1x2 d2x1 d8x0
          ·exact _9 7 B J ie d d4x0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.modT (by decide) (0) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _P fun z=>_3 12 z D j f C uv ay A d1x0 d2x1 d4x0 d5x0 d7x0 d8x0 d9x0
           ·exact _P fun z=>_3 13 z D j f C uv ay A d1x0 d2x1 d4x0 d5x0 d6x0 d8x0 d9x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _P fun z=>_3 14 z D J C g uv ay ie A d1x0 d2x1 d4x0 d5x0 d7x0 d9x0
           ·exact _P fun z=>_3 15 z D j C g uv ay ie A d1x0 d2x1 d4x0 d5x0 d6x0 d9x0
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·exact _10 7 d3x0 d7x0 d8x0
          ·rcases step53 k (342) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _P fun z=>_3 16 z D B C F K um ya hg ie A d0x0 d5x0 d7x0 d10x0
            ·exact _9 8 B J ie d d4x0 d8x0 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (172) with d10x0|d10x0
            ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact _1 7 hg A d1x2 d7x0 d9x0 d10x0 d12x0
              ·exact _P fun z=>_3 17 z D j f C uv ay A d1x0 d2x1 d4x0 d6x0 d8x0 d11x0 d12x0
             ·exact _11 3 B ya hg ie A d d7x0 d10x0 d11x0
            ·rcases step53 k (343) with d11x0|d11x0
             ·rcases splitGap53 (remAeps73 a) (by decide) (3) with d12x0|d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact _P fun z=>_3 18 z D j f C uv ay A d0x1 d1x0 d4x0 d6x0 d9x0 d12x0 d13x0
               ·exact _9 9 B J ie d d4x0 d10x0 d11x0 d13x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact _P fun z=>_2 25 z D B C F um ie A d0x1 d4x0 d6x0 d7x0 d9x0 d13x0
               ·exact _9 9 B J ie d d4x0 d10x0 d11x0 d13x0
             ·rcases step53 r (347) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (173) with d13x0|d13x0
               ·rcases splitGap53 (remAeps73 a) (by decide) (4) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact _18 0 hg A d1x2 d11x0 d12x0 d15x0
                 ·exact _P fun z=>_15 2 z D B l C ie A d d0x1 d2x1 d4x0 d6x0 d10x0 d15x0
                ·exact _11 4 B ya hg ie A d d7x0 d13x0 d14x0
               ·exact _10 8 j d12x0 d13x0
              ·rcases step53 w (688) with d13x0|d13x0
               ·rcases splitGap53 (remAeps73 a) (by decide) (5) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact _P fun z=>_3 19 z D j f C uv ay A d0x1 d1x0 d4x0 d6x0 d11x0 d14x0 d15x0
                 ·exact _P fun z=>_3 20 z D j f C uv ay A d0x1 d1x0 d4x0 d6x0 d12x0 d14x0 d15x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact _P fun z=>_2 26 z D j f C uv A d0x1 d1x0 d4x0 d6x0 d11x0 d13x0 d15x0
                 ·exact _P fun z=>_3 21 z D j f C uv ya hg d0x1 d1x0 d6x0 d12x0 d13x0 d14x0 d15x0
               ·rcases step53 k (344) with d14x0|d14x0
                ·exact _1 8 B l F ie d7x0 d13x0 d14x0
                ·rcases splitGap53 (remAeps73 a) (by decide) (7) with d15x0|d15x0
                 ·rcases step53 r (349) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (174) with d17x0|d17x0
                   ·exact _1 9 B ie d d4x0 d7x0 d13x0 d17x0
                   ·exact _10 9 j d16x0 d17x0
                  ·rcases splitMultiple53 hb0 (by decide) (2) with d17x0|d17x0
                   ·exact _1 10 ay A d4x0 d13x0 d14x0 d15x0 d17x0
                   ·exact _P fun z=>_3 22 z D j f C uv ay A d1x0 d2x1 d4x0 d6x0 d15x0 d16x0 d17x0
                 ·rcases splitMultiple53 hb0 (by decide) (2) with d16x0|d16x0
                  ·exact _P fun z=>_2 27 z D j f B C F A d1x0 d2x1 d4x0 d6x0 d14x0 d16x0
                  ·exact _P fun z=>_22 1 z D B l C ya ie A d d0x1 d2x1 d4x0 d6x0 d15x0 d16x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _P fun z=>_3 23 z D B F K ya hg ie A d1x0 d2x1 d5x0 d6x0 d7x0 d8x0
          ·exact _P fun z=>_2 28 z D C uv ie A d d1x0 d2x1 d3x0 d4x0 d6x0 d7x0 d8x0
        ·rcases step53 k (341) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact _P fun z=>_3 24 z D B J C F K ya hg ie A d1x0 d5x0 d6x0 d8x0
          ·exact _9 10 B J ie d d3x0 d4x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _1 11 W hg A d1x2 d7x0 d8x0 d9x0
           ·rcases splitGap53 h.modT (by decide) (173) with d10x0|d10x0
            ·exact _P fun z=>_3 25 z D B C ya ie d d1x0 d2x1 d3x0 d4x0 d5x0 d8x0 d9x0 d10x0
            ·exact _P fun z=>_3 26 z D W B C g ya ie d d1x0 d3x0 d4x0 d5x0 d9x0 d10x0
          ·rcases step53 k (342) with d9x0|d9x0
           ·rcases step53 w (685) with d10x0|d10x0
            ·rcases step53 r (344) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact _18 1 hg A d1x2 d7x0 d11x0 d12x0
              ·exact _16 1 d3x0 d9x0 d10x0 d12x0
             ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (172) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact _1 12 W hg A d1x2 d7x0 d13x0 d14x0
                ·exact _16 2 d9x0 d10x0 d11x0 d14x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact _P fun z=>_3 27 z D J C g uv ay ie A d1x0 d2x1 d4x0 d7x0 d12x0 d14x0
                ·exact _16 2 d9x0 d10x0 d11x0 d14x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·rcases splitMultiple53 hb0 (by decide) (2) with d14x0|d14x0
                ·exact _P fun z=>_2 29 z D C F g uv ie A d1x0 d2x1 d4x0 d7x0 d13x0 d14x0
                ·exact _16 2 d9x0 d10x0 d11x0 d14x0
               ·rcases step53 b (0) with d14x0|d14x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact _P fun z=>_2 30 z D F g uv A d1x0 d2x1 d4x0 d7x0 d10x0 d13x0 d14x0 d15x0
                 ·exact _16 2 d9x0 d10x0 d11x0 d15x0
                ·rcases splitMultiple53 hb0 (by decide) (2) with d15x0|d15x0
                 ·exact _P fun z=>_2 31 z D W C g uv ie A d1x0 d2x1 d4x0 d7x0 d10x0 d15x0
                 ·exact _16 2 d9x0 d10x0 d11x0 d15x0
            ·rcases step53 T (7) with d11x0|d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact _P fun z=>_5 0 z D B l F ie A d1x0 d2x1 d4x0 d7x0 d10x0 d11x0 d12x0
              ·exact _9 8 B J ie d d4x0 d8x0 d9x0 d12x0
             ·rcases splitGap53 h.modT (by decide) (1) with d12x0|d12x0
              ·exact _10 10 um d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact _P fun z=>_5 1 z D B J F g ie A d1x0 d2x1 d4x0 d9x0 d10x0 d13x0
               ·exact _9 8 B J ie d d4x0 d8x0 d9x0 d13x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _P fun z=>_5 2 z D J C F g uv ie A d1x0 d2x1 d4x0 d9x0 d10x0
            ·exact _P fun z=>_5 3 z D B J C g ie A d d1x0 d2x1 d4x0 d8x0 d10x0
      ·exact _P fun z=>_5 4 z B J C F K ie lm A d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact _P fun z=>_5 5 z B J C F K ie lm A d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact _P fun z=>_5 6 z B J C F K cm ie lm A d1x0 d1x2 d2x1 d4x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (204) with d2x0|d2x0
    ·exact _P fun z=>_5 7 z B J o F K V ut cm hg la A d1x0 d2x0
    ·rcases step53 a (0) with d3x0|d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact _P fun z=>_5 8 z D j C K V un av ie la A d2x0 d3x0 d4x0
      ·exact _P fun z=>_5 9 z B J K V ut ie la hw A d1x0 d3x0 d4x0 d4x1
      ·exact _11 5 B J o l F hw A d1x0 d4x0
      ·exact _11 6 B J o l F hw A d1x0 d4x0
     ·rcases step53 k (307) with d4x0|d4x0
      ·exact _P fun z=>_0 21 z B C F K V ut cm hg ie d1x0 d2x0 d4x0
      ·exact _P fun z=>_5 10 z C F K V ut cm hg ie A d1x0 d2x0 d3x0 d4x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact _P fun z=>_3 28 z D W J C V ut yn ya A t d0x1 d0x3 d1x0 d2x0
    ·exact _P fun z=>_5 11 z J o C K V ut ie la A t d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (511) with d3x0|d3x0
     ·exact _1 5 W B J o lm d2x0 d3x0
     ·exact _P fun z=>_5 12 z o C F K V ut ie A t d0x1 d2x0 d2x1 d3x0
    ·exact _P fun z=>_5 13 z B C K V ut cm ie la A t d0x1 d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
     ·exact _1 13 W o hg lm d0x1 d1x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d6x0|d6x0
        ·exact _11 7 f ay A d0x1 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _4 10 W f B l F hg A d0x2 d5x0 d7x0
         ·exact _P fun z=>_5 14 z D f V ut A d0x1 d0x3 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_5 15 z D W B l F V g ut hg A d0x1 d0x2 d6x0
        ·exact _P fun z=>_5 16 z D W V g ut A d d0x1 d0x3 d1x0 d2x0 d4x0 d6x0
      ·exact _P fun z=>_5 17 z f F K V ut lm la A d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact _P fun z=>_5 18 z f F K V ut lm la A d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact _P fun z=>_5 19 z f F K V ut cm lm la A d0x1 d1x0 d2x0 d4x1
    ·exact _21 0 W C d0x1 d1x0 d2x0
   ·exact _1 4 W f t d0x2 d1x0 d1x1
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·exact _9 11 B J hg ie lm A d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·exact _1 14 j ay A d0x1 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact _P fun z=>_5 20 z D B J l F V ut hg ie A d0x1 d0x3 d4x0
      ·exact _P fun z=>_5 21 z D B J C V ut ie A d d0x3 d1x0 d2x0 d4x0
    ·exact _P fun z=>_5 22 z B J C F K V ut ie lm A d0x1 d2x0 d2x1
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·exact _11 1 B ay ie lm A d0x1 d3x0
     ·rcases step53 k (1023) with d4x0|d4x0
      ·exact _14 1 B J l F ya ie A d0x1 d2x0 d3x0 d4x0
      ·exact _P fun z=>_5 23 z C F K V ut ie lm A d0x1 d0x2 d2x0 d2x1 d4x0
    ·exact _P fun z=>_5 24 z W B C F K V ut cm ie lm A d0x1 d2x1
  ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
   ·exact _9 11 B J hg ie lm A d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·exact _1 14 j ay A d0x1 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact _P fun z=>_5 25 z D W B l F V ut hg ie A d0x1 d0x3 d4x0
      ·exact _P fun z=>_5 26 z D W B C V ut ie A d d0x3 d1x0 d2x0 d4x0
    ·exact _P fun z=>_5 27 z W B C F K V ut ie lm A d0x1 d2x0 d2x1
    ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d3x0|d3x0
     ·exact _11 1 B ay ie lm A d0x1 d3x0
     ·rcases step53 k (1023) with d4x0|d4x0
      ·exact _14 1 B J l F ya ie A d0x1 d2x0 d3x0 d4x0
      ·exact _P fun z=>_5 23 z C F K V ut ie lm A d0x1 d0x2 d2x0 d2x1 d4x0
    ·exact _P fun z=>_5 28 z B J C F K V ut cm ie lm A d0x1 d2x1
theorem payE1024unit433:EvenRules53 1024 ⟨260000002000,260000002000,-91291241363,-36552151587,82197782768,-45645621181,-36552157587,0,27458693992,260000002000,12889681123,5630828976,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact _P fun z=>_12 20 z h.q.hc h.q.he.1 h.q.hi h.q.hs h.pay.pos h.pay.pole.1 un ue ezr d0x0
  ·exact _P fun z=>_0 22 z h.q.hc h.q.hv.1 h.q.hv.2 h.pay.floor um rb ezr erz az hz.hw d0x0
  ·exact _P fun z=>_12 21 z h.q.hc h.q.hi h.pay.pos h.pay.pole.1 ut uv ez kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=h.q.hc;have B:=h.q.hv.1;have C:=h.pay.floor;have D:=h.q.he.1;have F:=h.pay.pos;have J:=h.q.hv.2;have K:=h.q.ha
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (4) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (0) with d1x0|d1x0
   ·exact _P fun z=>_0 23 z A D h.q.hi h.q.hr h.q.hs F h.pay.pole.1 ue hg ie d1x0
   ·exact _18 2 B J hw d0x0 d1x0
  ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
   ·rcases step53 r (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases step53 w (0) with d4x0|d4x0
      ·rcases step53 p (2) with d5x0|d5x0
       ·rcases step53 r (0) with d6x0|d6x0
        ·exact _4 11 B re ut rb ie d0x0 d1x0 d4x0 d5x0 d6x0
        ·exact _P fun z=>_5 29 z A J F C ut av hg d0x0 d1x0 d3x0 d4x0 d6x0
       ·rcases step53 r (0) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact _P fun z=>_0 24 z A B re ut rb hg ie d0x0 d1x0 d6x0 d7x0
         ·exact _P fun z=>_0 25 z A B re ut rb hg ie d1x0 d4x0 d6x0 d7x0
        ·exact _P fun z=>_5 30 z A J C ut av hg d0x0 d1x0 d3x0 d4x0 d5x0 d6x0
      ·rcases step53 r (0) with d5x0|d5x0
       ·exact _18 3 B re ie hw d4x0 d5x0
       ·exact _P fun z=>_5 31 z A J F C ut av hg hw d0x0 d1x0 d3x0 d5x0
     ·exact _10 11 D d2x0 d3x0
    ·rcases step53 k (5) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact _P fun z=>_7 0 z A D B K F C ut hg ie d0x0 d1x0 d4x0
      ·exact _18 4 B J hw d3x0 d4x0
     ·rcases step53 r (3) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·rcases step53 w (2) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (0) with d7x0|d7x0
         ·exact _P fun z=>_7 1 z A D B K C ut hg ie d1x0 d3x0 d5x0 d7x0
         ·exact _P fun z=>_0 26 z A B J ut rb hg ie d1x0 d2x0 d6x0 d7x0
        ·exact _P fun z=>_7 2 z A B K F C ut hg ie hw d1x0 d5x0 d6x0
       ·exact _10 12 D d4x0 d5x0
      ·rcases step53 k (6) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact _P fun z=>_7 3 z A D B K F C ut hg ie d1x0 d3x0 d6x0
        ·exact _18 5 B J hw d5x0 d6x0
       ·rcases step53 r (5) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (2) with d7x0|d7x0
         ·exact _P fun z=>_7 4 z A B K F C ut hg ie hw d1x0 d5x0 d7x0
         ·exact _10 13 D d6x0 d7x0
        ·exact _P fun z=>_7 5 z A D h.q.hi K F C ut hg ie hw d1x0 d6x0
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact _13 0 d1x0 d2x0
    ·exact _P fun z=>_7 6 z A D h.q.hi K F C av hg hw d0x0 d1x1 d2x1
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have A:=high.eq;have B:=h.q.hv.1;have C:=h.q.hc;have D:=high.w5;have F:=h.q.he.1;have J:=h.q.hi;have K:=h.q.hv.2;have V:=h.pay.floor;have W:=h.pay.pos;have d:=h.q.he.2;have f:=h.q.ha;have g:=h.b0;have j:=h.so;have l:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
   ·exact _13 0 d0x0 d1x0
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _P fun z=>_7 7 z F J g j W uv av cm hg A d0x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·exact _P fun z=>_7 8 z C F um uv lm A D d0x1 d1x1 d2x0 d3x0 d4x0
      ·exact _P fun z=>_7 9 z F J W uv av lm A d0x0 d0x1 d2x0 d4x0 d4x1
      ·rcases step53 r (2049) with d5x0|d5x0
       ·exact _11 8 B K av ie lm d0x0 d2x0 d4x0 d5x0
       ·exact _P fun z=>_7 10 z F J W uv A D d0x0 d0x1 d2x0 d4x0 d4x1 d5x0
      ·exact _P fun z=>_7 11 z F J W uv av cm lm A d0x0 d0x1 d2x0 d4x1
    ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
     ·rcases step53 k (683) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _4 12 d B K f g j hg A d3x0 d5x0
       ·exact _11 9 d B K f lm D d3x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _1 15 d f hg A d3x0 d4x0 d5x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitGap53 h.modT (by decide) (343) with d7x0|d7x0
         ·rcases step53 w (1365) with d8x0|d8x0
          ·exact _P fun z=>_7 12 z C J f un av hg A d1x1 d3x0 d5x0 d7x0 d8x0
          ·exact _P fun z=>_7 13 z C B av ie lm A d1x1 d3x0 d5x0 d6x0 d7x0 d8x0
         ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
          ·rcases step53 p (1307) with d9x0|d9x0
           ·rcases step53 w (1365) with d10x0|d10x0
            ·exact _4 13 B K f V hg ie A d5x0 d9x0 d10x0
            ·rcases splitGap53 h.modT (by decide) (344) with d11x0|d11x0
             ·rcases step53 p (1306) with d12x0|d12x0
              ·exact _19 4 B un ie lm A d1x1 d3x0 d5x0 d6x0 d10x0 d11x0 d12x0
              ·rcases h.vCases with d13x0|⟨d13x0,d13x1,d13x2,d13x3,d13x4,d13x5⟩
               ·rcases step53 a (0) with d14x0|d14x0
                ·exact _9 12 B K ie lm A d6x0 d10x0 d14x0
                ·exact _P fun z=>_7 14 z C lm A d1x1 d3x0 d5x0 d6x0 d8x0 d11x0 d12x0 d13x0 d14x0
               ·exact _10 14 un d7x0 d13x4
             ·rcases step53 p (1294) with d12x0|d12x0
              ·rcases step53 a (0) with d13x0|d13x0
               ·exact _9 12 B K ie lm A d6x0 d10x0 d13x0
               ·rcases step53 p (1293) with d14x0|d14x0
                ·exact _4 14 B K V ie lm A d3x0 d5x0 d6x0 d14x0
                ·rcases step53 k (852) with d15x0|d15x0
                 ·exact _11 10 B K ie lm A d5x0 d6x0 d15x0
                 ·exact _4 15 B K V lm A d3x0 d6x0 d12x0 d15x0
              ·rcases step53 k (852) with d13x0|d13x0
               ·exact _11 10 B K ie lm A d5x0 d6x0 d13x0
               ·rcases step53 a (0) with d14x0|d14x0
                ·exact _9 12 B K ie lm A d6x0 d10x0 d14x0
                ·rcases step53 p (1300) with d15x0|d15x0
                 ·rcases step53 T (1380) with d16x0|d16x0
                  ·exact _14 2 V un lm A d1x1 d3x0 d6x0 d13x0 d15x0 d16x0
                  ·rcases splitGap53 h.modT (by decide) (345) with d17x0|d17x0
                   ·exact _10 15 d8x0 d16x0 d17x0
                   ·rcases step53 r (682) with d18x0|d18x0
                    ·exact _1 16 B K hg ie lm d14x0 d18x0
                    ·rcases step53 w (1366) with d19x0|d19x0
                     ·exact _P fun z=>_7 15 z C B K V hg d3x0 d8x0 d13x0 d14x0 d17x0 d18x0 d19x0
                     ·exact _9 13 d B K lm A d3x0 d6x0 d19x0
                 ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·exact _11 11 V A D d3x0 d6x0 d9x0 d13x0 d14x0 d17x0
                   ·exact _P fun z=>_7 16 z C B ie lm A d1x1 d6x0 d8x0 d13x0 d14x0 d15x0 d17x0
                  ·exact _10 16 un d11x0 d16x4
           ·rcases step53 w (1365) with d10x0|d10x0
            ·exact _P fun z=>_7 17 z C f V un av hg ie A d1x1 d3x0 d5x0 d10x0
            ·exact _P fun z=>_15 3 z C ie lm A l d1x1 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
          ·exact _1 17 d B K hg lm d3x0 d8x2
        ·exact _1 18 d B K f lm d3x0 d6x0
        ·exact _1 19 d B K f lm d3x0 d6x0
        ·exact _1 20 d B K f lm d3x0 d6x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (409) with d7x0|d7x0
         ·exact _P fun z=>_7 18 z C B f g W hg ie la A d2x0 d5x0 d6x0 d7x0
         ·exact _P fun z=>_0 27 z C F J g j W hg ie d2x0 d5x0 d6x0 d7x0
        ·rcases step53 p (1328) with d7x0|d7x0
         ·rcases step53 T (1364) with d8x0|d8x0
          ·rcases step53 k (853) with d9x0|d9x0
           ·exact _19 5 B un ie lm A D d1x1 d4x0 d6x0 d7x0 d8x0 d9x0
           ·exact _P fun z=>_15 4 z C B V ie A D d1x1 d4x0 d5x0 d7x0 d8x0 d9x0
          ·rcases step53 k (853) with d9x0|d9x0
           ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d10x0|d10x0
            ·exact _4 16 B ay ie lm A d3x0 d4x0 d6x0 d9x0 d10x0
            ·rcases splitGap53 h.modT (by decide) (342) with d11x0|d11x0
             ·exact _P fun z=>_3 29 z C B ya ie A D d1x1 d4x0 d5x0 d6x0 d9x0 d10x0 d11x0
             ·rcases step53 r (684) with d12x0|d12x0
              ·exact _9 14 B ya hg ie lm d3x0 d10x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact _9 15 B ie D d4x0 d6x0 d9x0 d12x0 d13x0
               ·rcases splitGap53 h.modT (by decide) (344) with d14x0|d14x0
                ·exact _P fun z=>_15 5 z C K V A D d1x1 d4x0 d5x0 d6x0 d12x0 d13x0 d14x0
                ·exact _P fun z=>_7 19 z C B K V A D d4x0 d5x0 d6x0 d12x0 d13x0 d14x0
           ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d10x0|d10x0
            ·exact _P fun z=>_3 30 z C B V ay ie A d1x1 d3x0 d4x0 d5x0 d7x0 d9x0 d10x0
            ·rcases step53 r (684) with d11x0|d11x0
             ·exact _9 14 B ya hg ie lm d3x0 d10x0 d11x0
             ·rcases splitGap53 h.modT (by decide) (342) with d12x0|d12x0
              ·exact _P fun z=>_15 6 z C B V ie A D d1x1 d4x0 d5x0 d7x0 d9x0 d12x0
              ·exact _P fun z=>_7 20 z C B V ie A D d4x0 d5x0 d7x0 d9x0 d11x0 d12x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·exact _P fun z=>_7 21 z C B ie A D d1x1 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·rcases step53 T (1369) with d9x0|d9x0
           ·rcases step53 p (1333) with d10x0|d10x0
            ·rcases step53 r (684) with d11x0|d11x0
             ·exact _14 3 F V un lm A d1x1 d4x0 d8x0 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·exact _14 4 V un A D d1x1 d4x0 d8x0 d9x0 d10x0 d11x0 d12x0
              ·exact _P fun z=>_7 22 z C F B V ie A D d1x1 d4x0 d5x0 d8x0 d12x0
            ·rcases splitGap53 h.modT (by decide) (342) with d11x0|d11x0
             ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d12x0|d12x0
              ·exact _P fun z=>_3 31 z C F J ay ie lm A d1x1 d4x0 d5x0 d8x0 d11x0 d12x0
              ·rcases splitGap53 h.q.hp (by decide) (342) with d13x0|d13x0
               ·exact _P fun z=>_17 0 z C J ya A l D d1x1 d4x0 d5x0 d8x0 d11x0 d12x0 d13x0
               ·exact _P fun z=>_7 23 z C F J ie A D d1x1 d4x0 d5x0 d8x0 d10x0 d13x0
             ·exact _10 17 un d9x0 d11x0
           ·rcases splitGap53 h.modT (by decide) (342) with d10x0|d10x0
            ·exact _10 18 d5x0 d9x0 d10x0
            ·rcases step53 w (1366) with d11x0|d11x0
             ·exact _P fun z=>_7 24 z C F B V ie A d3x0 d4x0 d5x0 d8x0 d10x0 d11x0
             ·rcases step53 r (684) with d12x0|d12x0
              ·exact _9 16 B ie lm A d3x0 d4x0 d11x0 d12x0
              ·rcases splitGap53 h.q.hp (by decide) (342) with d13x0|d13x0
               ·exact _P fun z=>_7 25 z C V A l D d1x1 d4x0 d5x0 d7x0 d8x0 d12x0 d13x0
               ·exact _P fun z=>_7 26 z C F B V ie A D d4x0 d5x0 d8x0 d10x0 d13x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_7 27 z C F J g j W uv hg A d2x0 d5x0 d5x2 d6x0
        ·rcases step53 k (853) with d7x0|d7x0
         ·rcases splitGap53 (remAeps73 a) (by decide) (1) with d8x0|d8x0
          ·exact _4 16 B ay ie lm A d3x0 d4x0 d6x0 d7x0 d8x0
          ·rcases step53 r (684) with d9x0|d9x0
           ·exact _9 14 B ya hg ie lm d3x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact _9 15 B ie D d4x0 d6x0 d7x0 d9x0 d10x0
            ·rcases splitGap53 h.modT (by decide) (344) with d11x0|d11x0
             ·rcases step53 p (1298) with d12x0|d12x0
              ·exact _P fun z=>_15 7 z C uv A D d1x1 d4x0 d5x0 d6x0 d9x0 d10x0 d11x0 d12x0
              ·exact _P fun z=>_15 8 z C V uv A D d1x1 d4x0 d5x0 d6x0 d9x0 d10x0 d12x0
             ·rcases step53 p (1290) with d12x0|d12x0
              ·exact _4 17 B K V ie A D d3x0 d4x0 d6x0 d12x0
              ·rcases step53 a (5) with d13x0|d13x0
               ·exact _P fun z=>_7 28 z C B V um ie A d4x0 d6x0 d9x0 d10x0 d11x0 d13x0
               ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d14x0|d14x0
                ·exact _10 19 ay d13x0 d14x0
                ·rcases step53 r (685) with d15x0|d15x0
                 ·exact _9 17 B K hg ie A D d13x0 d15x0
                 ·exact _P fun z=>_7 29 z C V uv A D d4x0 d5x0 d6x0 d10x0 d11x0 d12x0 d15x0
         ·rcases splitGap53 h.modT (by decide) (342) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·exact _P fun z=>_7 30 z C J uv lm A d1x1 d4x0 d5x0 d5x2 d7x0 d8x0 d9x0
           ·rcases step53 w (1368) with d10x0|d10x0
            ·exact _P fun z=>_7 31 z C F J uv A d1x1 d4x0 d5x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.modT (by decide) (341) with d11x0|d11x0
             ·exact _P fun z=>_8 0 z C F J V uv A D d1x1 d4x0 d5x0 d7x0 d11x0
             ·exact _P fun z=>_8 1 z C F B V um ie A D d4x0 d7x0 d10x0 d11x0
          ·rcases step53 p (1333) with d9x0|d9x0
           ·rcases step53 r (684) with d10x0|d10x0
            ·exact _1 21 B hg ie lm d3x0 d5x2 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (342) with d11x0|d11x0
             ·exact _P fun z=>_8 2 z C B V um ie A D d1x1 d4x0 d7x0 d10x0 d11x0
             ·rcases step53 w (1368) with d12x0|d12x0
              ·exact _P fun z=>_8 3 z C F B V um ie A d4x0 d7x0 d8x0 d11x0 d12x0
              ·exact _P fun z=>_8 4 z C F B V um ie A D d4x0 d7x0 d8x0 d12x0
           ·rcases step53 r (684) with d10x0|d10x0
            ·exact _1 21 B hg ie lm d3x0 d5x2 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (342) with d11x0|d11x0
             ·exact _P fun z=>_15 9 z C V uv A D d4x0 d5x0 d7x0 d8x0 d9x0 d10x0 d11x0
             ·exact _P fun z=>_8 5 z C F J V uv A D d4x0 d5x0 d8x0 d9x0 d11x0
      ·exact _P fun z=>_8 6 z F J W av ie lm A l d1x1 d2x0 d4x0 d4x1
      ·rcases step53 k (2049) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (8) with d6x0|d6x0
        ·exact _P fun z=>_8 7 z F J f W av ie A l d2x0 d4x0 d4x1 d6x0
        ·exact _11 12 B K f ie lm D d4x0 d5x0 d6x0
       ·exact _P fun z=>_8 8 z F J W av ie lm A l d1x1 d4x0 d4x1 d5x0
      ·exact _P fun z=>_8 9 z F J W av cm ie lm A l d1x1 d2x0 d4x1
  ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _4 12 d B K f g j hg A d1x0 d2x0
    ·exact _P fun z=>_8 10 z d B K f ut cm A l d0x0 d0x3 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact _13 2 d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (409) with d5x0|d5x0
       ·exact _P fun z=>_8 11 z C B f g W ut hg ie la A d0x0 d4x0 d5x0
       ·exact _P fun z=>_8 12 z C F J W ut ie A d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact _P fun z=>_8 13 z C F J ut ie A d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
     ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d4x0|d4x0
      ·exact _10 5 ay d3x1 d4x0
      ·rcases step53 k (684) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact _P fun z=>_8 14 z C F J g j W ut hg ie A d0x0 d3x1 d6x0
        ·exact _1 22 A d0x1 d1x0 d2x0 d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·rcases step53 p (9) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _1 23 d hg A d3x1 d5x0 d6x0 d9x0
           ·exact _4 18 d B K A d0x1 d2x0 d3x3 d6x0 d8x0 d9x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact _1 23 d hg A d3x1 d5x0 d6x0 d9x0
           ·exact _P fun z=>_8 15 z C ut ie A d0x0 d0x1 d2x0 d3x1 d3x3 d6x0 d7x0 d9x0
         ·exact _13 3 d3x1 d7x1
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _P fun z=>_8 16 z C F B V ut ie A d0x0 d2x0 d3x1 d5x0 d7x0
         ·exact _P fun z=>_8 17 z C F J ut ie A d0x0 d0x1 d2x0 d3x3 d6x0 d7x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact _P fun z=>_8 18 z C d B K g j V ut hg A d0x0 d3x2 d5x0
       ·exact _P fun z=>_8 19 z C J ut A d0x0 d0x1 d0x2 d1x0 d2x0 d3x3 d4x0 d5x0
      ·exact _13 3 d3x1 d4x1
    ·exact _P fun z=>_8 20 z F J B W ut A l d0x0 d0x1 d0x3 d2x0 d2x1
    ·rcases step53 k (2049) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (8) with d4x0|d4x0
      ·exact _P fun z=>_8 21 z F J f W ut ie A l d0x0 d2x0 d2x1 d4x0
      ·exact _11 13 B K f A D d0x1 d2x0 d3x0 d4x0
     ·exact _P fun z=>_15 10 z F J W ut ie A d0x0 d0x1 d0x3 d2x0 d2x1 d3x0
    ·exact _P fun z=>_8 22 z F J B W ut cm A l d0x0 d0x1 d0x3 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact _P fun z=>_8 23 z d B g j V ut cm hg A d0x0 d0x1 d0x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact _13 2 d0x0 d4x0
      ·exact _P fun z=>_8 24 z C d ut lm A d0x0 d0x1 d0x3 d1x0 d2x0 d3x0 d4x0
      ·exact _P fun z=>_8 25 z C J ut A d0x0 d0x1 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (139) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (418) with d7x0|d7x0
         ·exact _P fun z=>_8 26 z C ut A D d0x0 d0x1 d1x0 d2x0 d3x0 d4x3 d5x0 d7x0
         ·exact _P fun z=>_17 1 z C J ut ay A d0x0 d0x1 d1x0 d2x0 d3x0 d4x3 d6x0 d7x0
        ·rcases step53 p (1361) with d7x0|d7x0
         ·exact _4 19 V A D d0x1 d1x0 d2x0 d3x0 d4x3 d5x0 d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact _16 3 J d0x1 d1x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (418) with d9x0|d9x0
           ·exact _9 18 d ya hg A D d5x0 d6x0 d9x0
           ·rcases step53 p (1363) with d10x0|d10x0
            ·exact _11 14 V A D d2x0 d3x0 d5x0 d8x0 d9x0 d10x0
            ·rcases step53 w (1490) with d11x0|d11x0
             ·exact _P fun z=>_8 27 z C V ut A d0x0 d1x0 d2x0 d3x0 d5x0 d8x0 d9x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (419) with d12x0|d12x0
              ·exact _18 6 d D d3x0 d5x0 d11x0 d12x0
              ·exact _P fun z=>_8 28 z C J V ut A D d0x0 d1x0 d3x0 d8x0 d10x0 d12x0
       ·exact _16 0 d d0x1 d1x0 d5x0
     ·exact _P fun z=>_8 29 z J f W ut lm A d0x0 d0x1 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_8 30 z J f W ut lm A d0x0 d0x1 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_8 31 z J f W ut cm lm A d0x0 d0x1 d0x3 d1x0 d3x1
   ·exact _1 4 d J l d0x2 d1x0 d1x1
  ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
   ·exact _11 1 B ay ie lm A d0x1 d1x0
   ·rcases step53 k (683) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _4 20 B K g j hg ie A d0x1 d2x0 d3x0
     ·exact _4 21 B K f g j ie lm D d2x0 d3x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 p (2) with d4x0|d4x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d5x0|d5x0
       ·exact _14 5 F B ay ie A D d0x3 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 p (1) with d6x0|d6x0
        ·rcases step53 w (1368) with d7x0|d7x0
         ·exact _11 15 F B ya ie d0x3 d2x0 d5x0 d6x0 d7x0
         ·rcases step53 a (7) with d8x0|d8x0
          ·exact _4 22 B ie A D d0x3 d2x0 d3x0 d6x0 d7x0 d8x0
          ·rcases splitGap53 (remAeps73 a) (by decide) (3) with d9x0|d9x0
           ·exact _10 20 ay d8x0 d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _14 6 B K g j hg ie A d0x1 d0x3 d6x0 d10x0
            ·exact _4 23 B K ie A D d0x3 d0x4 d3x0 d6x0 d10x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _14 7 B K g j hg ie A d0x1 d0x3 d4x0 d7x0
         ·exact _4 24 B K ie A D d0x3 d0x4 d3x0 d4x0 d7x0
      ·rcases step53 r (685) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _1 24 hg A d0x1 d2x0 d6x0 d7x0
         ·exact _P fun z=>_20 0 z C F B ut ie lm A d0x0 d0x3 d3x0 d6x0 d7x0
        ·exact _10 21 F d5x0 d6x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d6x0|d6x0
        ·exact _1 25 F ay A d0x1 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _P fun z=>_20 1 z C d B g j ut hg ie A d0x0 d0x1 d0x3 d7x0
         ·exact _P fun z=>_20 2 z C F B ut ie A D d0x0 d0x3 d3x0 d5x0 d7x0
     ·exact _P fun z=>_17 2 z F J W ut ya ie lm A d0x0 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_17 3 z F J W ut ya ie lm A d0x0 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_17 4 z F J W ut ya cm ie lm A d0x0 d0x3 d1x0 d3x1
  ·rcases splitGap53 (remAeps73 a) (by decide) (0) with d1x0|d1x0
   ·exact _11 1 B ay ie lm A d0x1 d1x0
   ·rcases step53 k (683) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact _4 20 B K g j hg ie A d0x1 d2x0 d3x0
     ·exact _4 21 B K f g j ie lm D d2x0 d3x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 p (2) with d4x0|d4x0
      ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d5x0|d5x0
       ·exact _14 5 F B ay ie A D d0x3 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 p (1) with d6x0|d6x0
        ·rcases step53 w (1368) with d7x0|d7x0
         ·exact _11 15 F B ya ie d0x3 d2x0 d5x0 d6x0 d7x0
         ·rcases step53 a (7) with d8x0|d8x0
          ·exact _4 22 B ie A D d0x3 d2x0 d3x0 d6x0 d7x0 d8x0
          ·rcases splitGap53 (remAeps73 a) (by decide) (3) with d9x0|d9x0
           ·exact _10 20 ay d8x0 d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact _14 6 B K g j hg ie A d0x1 d0x3 d6x0 d10x0
            ·exact _4 25 B K ie A D d0x3 d0x4 d3x0 d6x0 d10x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _14 7 B K g j hg ie A d0x1 d0x3 d4x0 d7x0
         ·exact _4 26 B K ie A D d0x3 d0x4 d3x0 d4x0 d7x0
      ·rcases step53 r (685) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _1 24 hg A d0x1 d2x0 d6x0 d7x0
         ·exact _P fun z=>_20 0 z C F B ut ie lm A d0x0 d0x3 d3x0 d6x0 d7x0
        ·exact _10 21 F d5x0 d6x0
       ·rcases splitGap53 (remAeps73 a) (by decide) (2) with d6x0|d6x0
        ·exact _1 25 F ay A d0x1 d3x0 d5x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact _P fun z=>_20 1 z C d B g j ut hg ie A d0x0 d0x1 d0x3 d7x0
         ·exact _P fun z=>_20 2 z C F B ut ie A D d0x0 d0x3 d3x0 d5x0 d7x0
     ·exact _P fun z=>_17 2 z F J W ut ya ie lm A d0x0 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_17 3 z F J W ut ya ie lm A d0x0 d0x3 d1x0 d3x0 d3x1
     ·exact _P fun z=>_17 4 z F J W ut ya cm ie lm A d0x0 d0x3 d1x0 d3x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

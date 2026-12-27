import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
section _FQCerts
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
noncomputable section
namespace _FC_BetaTapeOne70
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
private noncomputable def W(l:List Int):List Int:=l
def fZ:=m 8 v1
def bq:=s (a fZ (m 20 v8)) (m 8 v9)
def bO:=s (a fZ (m 20 v9)) (m 8 v10)
def bA:=s (a fZ (m 20 v7)) (m 8 v8)
def f0:=s (a fZ (m 20 v10)) (m 8 v11)
def an:=m 31942 v0
def gK:=m 1141360 v2
def gL:=m 0 v1
def qZ:=s (a (s (a (m 357330 bq) gK) gL) (m 232237 v7)) (m 1141301 v9)
def ob:=s (a (s (a (m 357330 bO) gK) gL) (m 232237 v8)) (m 1141301 v10)
def d3:=s (a (a v1 v7) v8) (m 2 v9)
def g0:=m 1987511 v2
def g1:=m 89927 v1
def r0:=s (s (s (a (m 262802 bq) g0) g1) (m 92988 v7)) (m 1897525 v9)
def dD:=m 972057 v3
def gM:=m 98022 v5
def oc:=m 1000744 v4
def jg:=s (a (a (a (a (s (a (s (a (m 357330 bA) gK) gL) (m 232237 v6)) (m 1141301 v8)) oc) (m 689489 v9)) an) gM) dD
def hR:=m 2 v11
def bB:=s (a (a v1 v9) v10) hR
def od:=m 1331770 v2
def oe:=m 38082 v1
def jh:=s (a (a (a (s (a (s (a (m 338289 bA) od) oe) (m 17048 v6)) (m 1411608 v8)) (m 1954081 v4)) an) gM) dD
def ji:=s (a (a (a (s (s (s (a (m 262802 bA) g0) g1) (m 92988 v6)) (m 1897525 v8)) (m 2371907 v4)) an) gM) dD
def hS:=m 2 v10
def bP:=s (a (a v1 v8) v9) hS
def r1:=s (a (s (a (m 338289 bq) od) oe) (m 17048 v7)) (m 1411608 v9)
def r:=n z1
def jj:=m 2 v12
def dg:=s (a (a v1 v10) v11) jj
def aw:=m 2 v4
def dh:=s (a (a v0 v2) v3) aw
def r2:=s (s (s (a (m 262802 bO) g0) g1) (m 92988 v8)) (m 1897525 v10)
def gN:=m 8 v0
def di:=s (a gN (m 20 v1)) (m 8 v2)
def og:=s (a (s (a (m 357330 f0) gK) gL) (m 232237 v9)) (m 1141301 v11)
def gO:=m 2 v6
def fv:=s (a (a v0 v4) v5) gO
def M:=m 2 v3
def f1:=m 98022 v7
def r3:=s (s (s (a (m 262802 f0) g0) g1) (m 92988 v9)) (m 1897525 v11)
def hT:=m 972057 v5
def oh:=m 2371907 v6
def oi:=s (a (a (a r3 oh) an) f1) hT
def g2:=s (a fZ (m 20 v11)) (m 8 v12)
def f2:=m 3 v2
def f3:=m 4 v0
def fw:=a (a (a f3 f2) (m 4 v3)) z1
def bC:=m 2 v5
def fx:=s (a (a v0 v3) v4) bC
def a9:=m 2 v1
def dj:=m 972057 v4
def aQ:=m 4 v1
def r4:=a (a (a qZ oc) (m 689489 v10)) an
def jk:=s (a r4 gM) dD
def gP:=s (a gN (m 20 v3)) (m 8 v4)
def gQ:=s (a gN (m 20 v2)) (m 8 v3)
def fy:=s (a gN (m 20 v4)) (m 8 v5)
def r5:=a (a (s (a (s (a (m 338289 bO) od) oe) (m 17048 v8)) (m 1411608 v10)) (m 1954081 v5)) an
def dE:=m 98022 v6
def g3:=s (a gN (m 20 v5)) (m 8 v6)
def d4:=m 4 v2
def dF:=m 3 v1
def gR:=a (a (a f3 dF) d4) z1
def gS:=a (a (a f3 (m 3 v3)) (m 4 v4)) z1
def r6:=s (a fZ (m 20 v12)) (m 8 v13)
def r7:=s (a (a (a (s (s (s (a (m 262802 r6) g0) g1) (m 92988 v11)) (m 1897525 v13)) (m 2371907 v8)) an) (m 98022 v9)) (m 972057 v7)
def oj:=m 689489 v11
def ok:=m 1000744 v5
def r8:=a (a (a ob ok) oj) an
def jl:=s (a (a (a (a qZ ok) (m 689489 v10)) an) dE) dj
def r9:=s (s (s (a (m 262802 g2) g0) g1) (m 92988 v10)) (m 1897525 v12)
def ol:=m 689489 v12
def om:=s (a (a (a (a og (m 1000744 v6)) ol) an) f1) hT
def b3:=k 3077416
def bf:=k 6401377
def gT:=s (a a9 (m 5 v9)) hS
def hU:=m 2 v8
def hV:=s (a (a v1 v6) v7) hU
def aN:=m 2 v2
def dk:=m 2 v0
def hW:=s (a (a v0 v6) v7) hU
def ra:=s (a v3 (m 4 v6)) v4
def hX:=a ra fv
def rb:=a (a r0 (m 2371907 v4)) an
def on:=s (a rb gM) dD
def jm:=m 4 v9
def oo:=s (a v6 jm) v7
def op:=s (a gN (m 20 v6)) (m 8 v7)
def jn:=a (a (a aQ (m 3 v8)) jm) z1
def jo:=m 2 v13
def jp:=s (a (a v1 v11) v12) jo
def oq:=m 4 v10
def jq:=a (s (a v7 oq) v8) bP
def os:=m 4 v5
def rc:=s (a v2 os) v3
def jr:=a rc fx
def js:=m 2 v7
def ot:=s (a (a v0 v5) v6) js
def jt:=a (s (a v1 (m 4 v4)) v2) dh
def ou:=s (a (a (a r1 (m 1954081 v5)) an) dE) dj
def ov:=m 2371907 v5
def ow:=s (a (a (a r0 ov) an) dE) dj
def ju:=s (a a9 (m 5 v8)) (m 2 v9)
def rd:=s (a (a (a (a ob (m 1000744 v6)) oj) an) f1) hT
def ox:=a (a (a aQ (m 3 v7)) (m 4 v8)) z1
def oy:=m 4 v11
def jv:=s (a v8 oy) v9
def jw:=m 98022 v8
def oz:=m 972057 v6
def re:=s (a (a (a r9 (m 2371907 v7)) an) jw) oz
def jx:=s (a dk (m 5 v1)) aN
def jy:=s (a dk (m 5 v3)) aw
def oA:=a (a jo (m 2 dg)) (k 2)
def oB:=a (a jj (m 2 bB)) (k 2)
def oC:=a (a hS (m 2 d3)) (k 2)
def f4:=n (k 4)
def hY:=s bq v1
def oD:=s (s hY (m 16 v9)) f2
def rf:=a (a r1 (m 1954081 v4)) an
def oE:=s (a a9 (m 5 v7)) hU
def rg:=a (a r2 ov) an
def gU:=k 4361081
def hZ:=m 243573 v6
def jz:=s (a bq d4) aQ
def g4:=n (k 2)
def oF:=s (s bq dF) (m 32 v9)
def jA:=s (a bO d4) aQ
def gV:=s f0 v1
def jB:=s (a r8 dE) dj
def rh:=s (a (a (a r2 oh) an) f1) hT
def i0:=s bA v1
def jC:=m 243573 v5
def ri:=a (a (a f3 (m 3 v4)) os) z1
def rj:=a (a (a aQ (m 3 v6)) (m 4 v7)) z1
def rk:=a (a oq (m 4 d3)) (k 4)
def rl:=a (a jm (m 4 hV)) (k 4)
def oG:=a (s bq aQ) d4
def oH:=a (s bA aQ) d4
def i1:=n (k 3)
def oI:=a (s bO aQ) d4
def i2:=s bO v1
def i3:=s v6 v1
def rm:=s (s (s (m 2 v9) v1) v2) v10
def i4:=a dF z1
def rn:=s (s (s js v1) v2) v8
def ro:=a (s (a v4 (m 4 v7)) v5) ot
def rp:=s (s gV (m 16 v11)) f2
def rq:=s (a v9 (m 4 v12)) v10
def rr:=s (s f0 dF) (m 32 v11)
def rs:=s (s i0 (m 16 v8)) f2
def rt:=s (s bA dF) (m 32 v8)
def ru:=s (s (s gO v1) v2) v7
def jD:=s z1 v9
def jE:=s z1 v0
def rv:=s (s (s hU v1) v2) v9
def jF:=a oo d3
def jG:=s v3 v0
def rw:=s (a a9 (m 5 v10)) hR
def jH:=s v5 v1
def rx:=s (a dk (m 5 v4)) bC
def ry:=s (a dk (m 5 v2)) M
def rz:=s (a v2 (m 4 v4)) v3
def oJ:=s v5 v10
def oK:=a v10 d3
def oL:=s z1 v4
def oM:=s v4 v8
def oN:=s z1 v8
def oO:=s v5 v9
def rA:=s (a rf gM) dD
def rB:=s (a r5 dE) dj
def rC:=a (s v4 v1) M
def oP:=s z1 v1
def oQ:=s v4 v9
def rD:=a (s v2 v0) a9
def oR:=s gP v0
def oS:=s gQ v0
def rE:=s (a bA d4) aQ
def rF:=s (a v3 os) v4
def rG:=a (s op f3) aQ
def rH:=a (s f0 aQ) d4
def rI:=s (a rg dE) dj
def rJ:=s (a f0 d4) aQ
def b:=L z0 v0
def d:=L z0 v5
def f:=L z0 v6
def i:=L z0 v4
def j:=L z0 v2
def o:=L z0 v7
def q:=L z0 (s v1 v3)
def t:=L z0 (s z1 v3)
def w:=L z0 oL
def x:=L z0 (a v2 z1)
def B:=L z0 v1
def D:=L z1 v3
def F:=L z0 (s z1 v7)
def K:=L z0 v3
def O:=L z0 (s z1 v5)
def S:=L z0 (s z1 v6)
def U:=L z0 (n v8)
def V:=L z0 v8
def a1:=L z0 (s v1 v4)
def a2:=L z0 (n rn)
def aa:=L z0 (s v7 z1)
def ab:=L z0 oN
def ag:=L z0 (s v9 z1)
def aj:=L z0 (s v8 z1)
def ak:=L z0 (n rC)
def al:=L z0 (s v1 z1)
def ao:=L z0 (s v6 z1)
def ap:=L z1 v7
def aq:=L z0 (s (s (s aN v0) v1) v3)
def ar:=L z0 (n v7)
def av:=L z0 (n rv)
def ax:=T v1 z1
def ay:=L z0 ru
def az:=L z0 (n ru)
def aC:=L z0 (s v3 z1)
def aD:=L z0 jD
def aE:=L z0 (n v10)
def aF:=L (k 2) v3
def aG:=L z0 v9
def aI:=T v3 z0
def aJ:=L z0 (s v9 M)
def aK:=T v3 z1
def aL:=L z0 rn
def aO:=L z0 (a v11 z1)
def aR:=L z1 v2
def aS:=L z1 v4
def aT:=L z0 (a v10 z1)
def aW:=L z0 (s v0 z1)
def aX:=L z0 (a oM z1)
def aY:=L z0 bq
def aZ:=L z0 (a oO (k 2))
def b4:=L z0 (n v9)
def b5:=L z1 v6
def b6:=L z0 (a v1 z1)
def b7:=L z1 v8
def b8:=L (k 3) v3
def b9:=L z0 rv
def ba:=L z0 (s v7 M)
def bb:=L z0 (a oQ (k 2))
def bg:=L z0 (s v2 z1)
def bh:=L r ju
def bi:=L z0 (s r (a jh b3))
def bj:=T v4 z1
def bk:=L z0 (s (s (s M v0) v1) v4)
def bl:=L z0 (s r (a rI z0))
def br:=T v2 z1
def bs:=L z0 (n v6)
def bt:=L z0 (a oJ (k 2))
def bu:=L (k 2) v4
def bv:=L z0 (s (a (a hR bP) (k 2)) v7)
def bD:=L z0 rC
def bE:=L z1 v1
def bF:=T v1 z0
def bG:=L z1 v5
def bH:=L z0 (s r (a om b3))
def bQ:=L z0 (s v8 M)
def bR:=L z0 (s r (a rA b3))
def bS:=L z0 (a oQ z1)
def bT:=L z0 (s (s v2 v1) z1)
def bU:=L z0 (s r (a jh z0))
def bV:=L z0 (s v4 z1)
def bW:=L z0 (a v12 z1)
def d5:=L z0 (a oO z1)
def d6:=L z1 v0
def d7:=L z0 oG
def d8:=T v7 z1
def d9:=L z0 (a oM (k 2))
def da:=T v4 (k 2)
def db:=L z0 (n rm)
def dc:=L z0 (s r (a (s (a (a (a (a (s (a (s (a (m 357330 g2) gK) gL) (m 232237 v10)) (m 1141301 v12)) (m 1000744 v7)) (m 689489 v13)) an) jw) oz) b3))
def dl:=T v6 z1
def dm:=L z0 (s v10 z1)
def dn:=L z0 (s v5 z1)
def dp:=T v1 r
def dq:=L z0 (n v1)
def dr:=L z0 (s (n gR) z1)
def ds:=L z0 (n v11)
def dt:=L z0 (s z1 v10)
def du:=L z0 (s (a dg v9) M)
def dv:=L z0 bO
def dw:=L z0 (s r (a ow z0))
def dx:=L z0 (s r (a jB b3))
def dy:=L z0 (s r (a jl z0))
def dG:=L (k 2) v8
def dH:=L z0 (a jz f4)
def dI:=L z0 bA
def dJ:=L z0 (a (s v6 v11) (k 2))
def dK:=L z0 (s v1 v5)
def dL:=L z0 (s (a v11 bP) M)
def dM:=L z0 (a v9 z1)
def dN:=L z0 (s bP M)
def dO:=L r (s (a a9 (m 5 v11)) jj)
def dP:=L z0 (s r (a (s (s (a r4 dE) dD) jC) z0))
def dQ:=L z0 (s r (a (s (s (a (a (a (a ob oc) oj) an) dE) dD) jC) z0))
def dR:=L z0 (s r (a jB z0))
def f5:=L r gT
def f6:=T v1 (k 2)
def f7:=L z0 (s z1 v2)
def f8:=L z0 (n v5)
def f9:=L (k 3) v1
def fa:=L z0 (s (s jE v1) (m 6 v2))
def fb:=L z0 v10
def fc:=T v2 (k 2)
def fd:=L z0 (s r (a jk b3))
def fe:=L z0 (s r (a (s (s (a (a (a (a og ok) ol) an) f1) dj) hZ) z0))
def fz:=L z0 (n v0)
def fA:=L z0 (a oG (k 16))
def fB:=L z0 (n rD)
def fC:=L (k 2) v7
def fD:=L z0 gP
def fE:=L z0 oH
def fF:=L z0 (s v10 aw)
def fG:=L z0 (s (n jr) z1)
def fH:=T v2 z0
def fI:=L z0 (a bq (k 8))
def fJ:=L z0 (s jz (m 4 v7))
def fK:=L z0 (n (a jH aw))
def fL:=L z0 (s (a v3 v9) aw)
def fM:=L z0 (s r (a rd z0))
def g5:=L z0 (a hY (k 13))
def g6:=L z0 oM
def g7:=L r rx
def g8:=L r oE
def g9:=L z0 rD
def ga:=L z0 (a bA (k 8))
def gb:=L z0 (s r (a (s (s (a rf dE) dD) jC) z0))
def gc:=T v3 (k 2)
def gd:=L z0 (s bA (k 16))
def gf:=T v0 z1
def gg:=L z0 (n (s v1 dk))
def gh:=L z0 (s (a bB v8) M)
def gi:=L z0 (s v6 aN)
def gj:=L r rw
def gk:=L z0 (s v9 aw)
def gl:=L r v3
def gm:=L z0 (s r (a on z0))
def gn:=L z0 (s r (a jl bf))
def go:=L z0 (s r (a jg b3))
def gp:=L z0 (a jA f4)
def gW:=L z0 i0
def gX:=L z0 (a oN M)
def gY:=L z0 (a bq (k 12))
def gZ:=L r jy
def h0:=L z0 (s r (a ou b3))
def h1:=L z0 (a oG (k 12))
def h2:=L (k 5) v1
def h3:=L z1 ju
def h4:=L z0 (s r (a ou z0))
def h5:=L z0 (s r (a rA z0))
def h6:=L z1 v9
def h7:=L z0 (s (s (s aw v0) v1) v5)
def h8:=L z0 (s v3 aw)
def h9:=T v5 z1
def ha:=L z0 (a oI (k 16))
def hb:=L z0 (s v8 aw)
def hc:=L z0 (s r (a rI b3))
def hd:=L z0 (s r (a ow b3))
def he:=L z0 (a jG a9)
def hf:=L z0 (a (s v7 v12) (k 2))
def hg:=L z0 (s v10 M)
def hh:=L z0 (s jA (m 4 v8))
def hi:=L z0 rm
def hj:=L z0 (n (a jH M))
def hk:=L z0 (s M bP)
def hl:=L z0 (s oK M)
def hm:=L z0 (a oK z1)
def hn:=L z0 (a (s z1 dh) a9)
def ho:=L z0 (a rH (k 12))
def hp:=L z0 (a v13 z1)
def hq:=L z0 (a (a (s g2 aQ) d4) (k 12))
def hr:=L z0 (n (a i3 bC))
def hs:=L z0 (a (s v4 v10) (k 2))
def ht:=L z0 (s r (a (s (s (a r8 f1) dj) hZ) z0))
def i5:=L z0 (s r (a jh bf))
def i6:=L z0 (s r (a ou bf))
def i7:=L z0 (a jz (k 12))
def i8:=L z0 (s v1 dk)
def i9:=L (k 2) v1
def ia:=L z0 di
def ib:=L z0 (n (s v1 z1))
def ic:=L z0 (n (s v0 z1))
def ie:=L z0 gQ
def ig:=L z0 (a hY (m 3 v7))
def ih:=L z0 hV
def ii:=L z0 (s (s (s (a bq (m 3 v7)) v1) (m 16 v9)) f2)
def ij:=L z0 (n v4)
def ik:=L z0 (s r (a ow bf))
def il:=L z0 (s v3 a9)
def im:=L z0 (s r (a ji bf))
def io:=L z0 (s (n v2) z1)
def ip:=L z0 (s v5 aN)
def iq:=L z0 (n (a jG aN))
def ir:=L z0 (s v4 a9)
def it:=L (k 3) v7
def iu:=L z0 (s v12 bC)
def iv:=L z1 v11
def iw:=L z0 (s r (a (s (s (a rb dE) dD) jC) z0))
def ix:=L z0 (a (s v5 v11) (k 2))
def iy:=L z0 (s v11 z1)
def iz:=L z0 fy
def iA:=L z0 (s v11 aw)
def iB:=L (k 3) v9
def iC:=L z0 (a i2 (m 3 v8))
def iD:=T bP (k 3)
def iE:=L z0 (n (s v5 aN))
def iF:=L z0 (s d3 M)
def iG:=T v8 (k 3)
def iH:=L z0 (s r (a jB bf))
def iI:=L z0 (s (a (a hS d3) (k 2)) v6)
def iJ:=L z0 (s (n rz) z1)
def iK:=L z0 (s a9 dh)
def iL:=L z0 (s a9 fx)
def iM:=L z0 (s r (s jg gU))
def iN:=L z0 (s r (a jg z0))
def jI:=L z0 (a oH (k 16))
def jJ:=L z0 d3
def jK:=L z0 (s r (a rB b3))
def jL:=L z0 bP
def jM:=L z0 oP
def jN:=L z0 (s v9 (k 3))
def jO:=L z0 oO
def jP:=T v3 (k 4)
def jQ:=T v7 z0
def jR:=L r jx
def jS:=L z0 (a oH (k 12))
def jT:=T v4 z0
def jU:=L z0 (a oD (k 3))
def jV:=L z0 (a oF (k 5))
def jW:=L z1 gT
def jX:=L z0 (s r (s jh gU))
def jY:=L z0 (s di (k 16))
def jZ:=L z0 (a i0 (m 3 v6))
def l0:=L z0 oI
def l1:=L z0 (a bO (k 12))
def l2:=L z0 (a jA (k 16))
def l3:=L z0 (s (s (s bC v0) v1) v6)
def l4:=T v8 (k 2)
def l5:=L (k 2) v10
def l6:=L z0 (n (s (s (s hS v1) v2) v11))
def l7:=L (k 5) jF
def l8:=L z0 (s (n jt) z1)
def l9:=L z0 (s r (a oi b3))
def la:=L z0 (s r (a ji b3))
def lb:=L (k 2) v9
def lc:=L z1 v10
def ld:=L z0 (s r (a (s (s (a (a (a r3 ov) an) f1) dj) hZ) z0))
def lf:=L z0 f0
def lg:=L z0 (a rJ f4)
def lh:=L z0 (s r (a ji z0))
def li:=L z0 (s r (a oi z0))
def lj:=L (k 3) v2
def lk:=T v5 (k 3)
def ll:=T v1 (k 3)
def lm:=L (k 2) v2
def ln:=L z0 (s (s (s (a bO (m 3 v8)) v1) (m 16 v10)) f2)
def lo:=L z0 (s (s (a bO (m 5 v8)) dF) (m 32 v10))
def lp:=T v3 (k 3)
def lq:=T v10 z1
def lr:=L z0 (s r (a rd bf))
def ls:=L z0 (s r (a jg bf))
def lu:=L z0 (s M d3)
def lv:=L z0 (s (a v12 bB) M)
def lw:=T v9 z1
def lx:=L z0 (a (s z1 d3) M)
def ly:=L z0 (s (a (a jj bB) (k 2)) v8)
def lz:=L z0 (s r (a jl b3))
def lA:=L z0 (a jH aw)
def lB:=L z0 (s v11 M)
def lC:=L z0 (a gV z0)
def lD:=L z0 (s r (s jk gU))
def oT:=L z0 (a oL a9)
def oU:=L z0 (a rt (k 20))
def oV:=L z0 (s v8 (k 3))
def oW:=L z0 (a oJ z1)
def oX:=L z0 ju
def oY:=L z0 hY
def oZ:=L z0 gT
def q0:=L z0 (a oI (k 12))
def q1:=L z0 oQ
def q2:=L (k 4) v3
def q3:=T jx z1
def q4:=L z0 (a i2 z0)
def q5:=L z0 (a oS dF)
def q6:=L z1 oE
def q7:=T v0 (k 3)
def q8:=L z0 (s aN v1)
def q9:=L z0 (s M v2)
def qa:=L z0 (n (s v8 aw))
def qb:=L (k 2) v0
def qc:=L z0 (s r (a oi bf))
def qd:=L z0 (s aw v3)
def qe:=L z0 (s v13 gO)
def qf:=L z0 (s (n oo) z1)
def qg:=L z0 (a (s z1 (a bB v8)) M)
def qh:=L (k 3) v8
def qi:=L z0 (s bB M)
def qj:=L z0 v11
def qk:=L z0 (a i2 (k 11))
def ql:=L z0 (s r (a on b3))
def qm:=L r ry
def qn:=L z0 (s r (a re b3))
def qo:=T v11 z1
def qp:=L z0 (n (s v3 aN))
def qq:=L z0 (a jH M)
def qr:=L z0 (a hY z0)
def qs:=L z0 (n (s fx a9))
def qt:=L z0 (a (s z1 (a fx v2)) a9)
def qu:=T v1 f4
def qv:=L (k 3) v5
def qw:=L z0 (a (s v6 v10) (k 2))
def qx:=L (k 3) v4
def qy:=L z0 (s r (a jk bf))
def qz:=L z0 dh
def qA:=L z0 (s (s jE v3) (m 6 v4))
def qB:=L (k 7) gS
def qC:=L z0 (a (a v11 bP) z1)
def qD:=L z0 oK
def qE:=L z0 (a (s rk ox) z1)
def qF:=L z0 (s oB (a jv bB))
def qG:=L z0 (s v12 z1)
def qH:=L (k 4) v4
def qI:=L z0 (s (s v1 v0) z1)
def qJ:=T v7 (k 2)
def qK:=L (k 3) v10
def qL:=L (k 8) jF
def qM:=L z0 (s bq (k 16))
def qN:=L z0 (s r (a om z0))
def qO:=L (k 3) jq
def rK:=T dh r
def rL:=L r d3
def rM:=L z0 (a rs (k 13))
def rN:=L z0 (a i0 (k 13))
def rO:=L z0 (a bA (k 12))
def rP:=L z0 (a rs (k 11))
def rQ:=L z0 (a rt (k 15))
def rR:=T v1 (k 4)
def rS:=L z0 (s (k 6) v0)
def rT:=T v0 (k 5)
def rU:=L z0 (a i0 (k 11))
def rV:=L z0 (s v2 (k 5))
def rW:=L z0 (a oR (k 11))
def rX:=L (k 4) v1
def rY:=T jy z0
def rZ:=L z0 oE
def s0:=L z0 (a (s di v0) z0)
def s1:=L z0 (s r (a (s (s (a r5 f1) dj) hZ) z0))
def s2:=T (s (a (a v0 v1) v2) M) z0
def s3:=L z0 (a (s z1 v2) a9)
def s4:=L z0 (s rE (m 4 v6))
def s5:=L z0 (s (s (a bq (m 5 v7)) dF) (m 32 v9))
def s6:=L z0 (s (n v7) (k 2))
def s7:=L z0 (s r (a rh bf))
def s8:=L z0 (a jD M)
def s9:=L z0 (a oD (k 13))
def sa:=L z0 (a oF (k 20))
def sb:=L z0 (s (s aN ot) v4)
def sc:=L z0 (s v12 gO)
def sd:=L z0 (s z1 v11)
def se:=L z0 (s (a jp v10) M)
def sf:=T hX (k 5)
def sg:=L z0 (a i2 (k 13))
def sh:=L z0 (s r (a on bf))
def si:=L z0 (s (s oP v8) (m 6 v9))
def sj:=L z0 (s (s oP v10) (m 6 v11))
def sk:=L (k 5) (a jv bB)
def sl:=T v6 (k 3)
def sm:=T v0 (k 2)
def sn:=L z0 (n (s bB M))
def so:=T v1 (k 5)
def sp:=L z0 (n (s v7 M))
def sq:=L z0 (s (n v0) z1)
def sr:=T v2 (k 3)
def ss:=L z0 (a jA (k 12))
def st:=T v8 z0
def su:=T v5 (k 2)
def sv:=L z0 (a (s (a g2 d4) aQ) (k 12))
def sw:=L (k 2) v5
def sx:=L z0 (a oD (k 11))
def sy:=L z0 (a oF (k 15))
def sz:=L z0 (n v12)
def sA:=T v8 z1
def sB:=L z0 (s gQ (k 16))
def sC:=L z0 (a oR f2)
def sD:=T fw (k 4)
def sE:=L z1 jq
def sF:=L z0 (n (s v10 M))
def sG:=T fw (k 5)
def sH:=L z0 (n (s dh a9))
def sI:=L z0 (a (s g3 v0) (m 3 v4))
def sJ:=L (k 4) v8
def sK:=L z0 oJ
def sL:=T v2 r
def sM:=L (k 3) v0
def sN:=L z0 (s r (a r7 z0))
def sO:=L z0 (a (s v7 v1) aw)
def sP:=L z0 (s jp M)
def sQ:=L z0 (s v10 bC)
def sR:=L (k 3) v6
def sS:=L z1 rw
def sT:=L (k 6) d3
def sU:=L z1 jF
def sV:=L z0 (s v5 (k 5))
def sW:=L z0 (s (s jE v4) (m 6 v5))
def sX:=L (k 11) gS
def sY:=L (k 15) jr
def sZ:=L z0 (a fx v2)
def t0:=T v0 f4
def t1:=T v3 g4
def t2:=L (k 5) v3
def t3:=L z0 (s r (a re z0))
def t4:=L z0 (s v1 v6)
def t5:=L z0 (s M bB)
def t6:=L z0 bB
def t7:=T v3 r
def t8:=L z0 (s (n (s (a v0 d4) v1)) z1)
def t9:=L z0 (s (n (s (a v1 (m 4 v3)) v2)) z1)
def ta:=L r (s (a dk (m 5 v5)) gO)
def tb:=L z0 (a bO (k 7))
def tc:=L z0 (s (n hX) z1)
def td:=L z0 (a oN aw)
def te:=L z0 (s v9 bC)
def tf:=L z0 (a (s z1 (a dg v9)) M)
def tg:=L z0 (a (s z1 (a v3 v9)) aw)
def th:=L z0 (a (s (a (a (m 4 v12) (m 4 bB)) (k 4)) i4) z1)
def ti:=L z0 (s oA rq)
def tj:=L z0 (a oL aN)
def tk:=L (k 3) d3
def tl:=L z0 (a i3 bC)
def tm:=L z0 (n (a (s v4 v0) M))
def tn:=L r (s (a dk (m 5 v7)) hU)
def tp:=L z0 (s (a bP v7) M)
def tq:=L z0 (a v9 hV)
def tr:=L z0 (a (s rl i4) z1)
def ts:=L z0 (a (s rl rj) z1)
def tt:=L z0 (s oC oo)
def tu:=L z0 (s oC jF)
def tv:=L z0 (s oC v6)
def tw:=L z0 (a (s (a fy aQ) f3) f4)
def tx:=L z0 (a (s (a g3 aQ) f3) f4)
def ty:=L z0 (s (n ra) z1)
def tz:=L z0 (a (s (a (a oy (m 4 bP)) (k 4)) i4) z1)
def tA:=T v9 (k 3)
def tB:=L z0 (a (s (s bO dF) (m 32 v10)) (k 5))
def tC:=L z0 (a oR z0)
def tD:=L z0 (a (s (s i2 (m 16 v10)) f2) (k 3))
def tE:=L z0 (s fy (k 16))
def tF:=L z0 g3
def tG:=L z0 (a (s z1 fv) aN)
def tH:=L z0 jv
def tV:=L z0 (a gP (k 12))
def tW:=L z0 (a jz (k 16))
def tX:=T v9 (k 2)
def tY:=L z0 (a di (k 7))
def tZ:=T jx r
def w0:=T dh z0
def w1:=L z0 (s v0 (k 3))
def w2:=L z0 (s v10 (k 3))
def w3:=L z0 (s di i1)
def w4:=T jx z0
def w5:=L z0 (s (n (k 5)) di)
def w6:=L z0 (s r v0)
def w7:=L z0 (s v0 (k 8))
def w8:=T v1 g4
def w9:=L r v8
def wa:=L g4 v7
def wb:=L z0 (a bA (k 7))
def wc:=L z0 (s v2 (k 3))
def wd:=L z0 (s v3 (k 3))
def we:=L z0 (s di z1)
def wf:=T ry z1
def wg:=L z0 (s (s (a bA (m 5 v6)) dF) (m 32 v8))
def wh:=L z0 (s fy z1)
def wi:=T fx z0
def wj:=L r hV
def wk:=L z0 (a (s z1 v5) aN)
def wl:=L z0 (s v6 (k 3))
def wm:=L z0 (a (s g3 f3) aQ)
def wn:=L z0 (n v3)
def wo:=L z0 (s bq z1)
def wp:=L z0 (s r (a rB z0))
def wq:=L z0 oS
def wr:=L z0 (a di (k 12))
def ws:=L z0 (a gQ (k 12))
def wt:=L z0 (s (n rF) z1)
def wu:=L z0 (a fy (k 12))
def wv:=L z0 (a jE a9)
def ww:=L z0 (a (s z1 (a fv v3)) a9)
def wx:=L z0 (a fv v3)
def wy:=L z0 (a op (k 12))
def wz:=L z0 (a rG (k 16))
def wA:=L z0 (s (s aN hW) v5)
def wB:=L z0 (s (k 3) v1)
def wC:=L z0 (s v1 (k 5))
def wD:=L z0 (a f0 (k 12))
def wE:=L z0 (a rH (k 16))
def wF:=L z0 (s (s M bB) v8)
def wG:=T v4 g4
def wH:=L g4 v4
def wI:=L z0 (s r (a (s (a (a (a (s (s (s (a (m 262802 (s (a fZ (m 20 v13)) (m 8 v14))) g0) g1) (m 92988 v12)) (m 1897525 v14)) (m 2371907 v9)) an) (m 98022 v10)) (m 972057 v8)) bf))
def wJ:=L z0 (s v14 js)
def wK:=L z0 (s z1 v12)
def wL:=L z0 (s (a (s (a (a v1 v12) v13) (m 2 v14)) v11) M)
def wM:=L z0 (n (s (s (s hR v1) v2) v12))
def wN:=L z0 (n (s (s v1 bC) v8))
def wO:=L z0 (s r (a r7 bf))
def wP:=L z0 (a (s v8 v13) (k 2))
def wQ:=L z0 (s (s v1 bC) v7)
def wR:=L z0 (a g3 (k 12))
def wS:=L (k 5) jt
def wT:=L z0 (a gV (k 13))
def wU:=L z0 (s (s a9 fv) v3)
def wV:=L (k 5) hX
def wW:=T gT z0
def wX:=L z0 jy
def wY:=T v3 i1
def wZ:=L (k 5) v2
def x0:=T v4 (k 5)
def x1:=T gT z1
def x2:=L i1 v9
def x3:=L z0 (a gP (k 8))
def x4:=T fw (k 6)
def x5:=L (k 6) ri
def x6:=L (k 6) gR
def x7:=L z0 (a f0 (k 8))
def x8:=L z0 (s (s a9 ot) v4)
def x9:=L (k 6) (a (a (a f3 (m 3 v5)) (m 4 v6)) z1)
def xa:=L z0 (s (k 7) v8)
def xb:=L z0 (s v1 (k 9))
def xc:=T v2 (k 4)
def xd:=L (k 4) v7
def xe:=L z0 (a rE (k 12))
def xf:=L z0 (a fy (k 7))
def xg:=L z0 (n (a (s v4 v0) aN))
def xh:=L z0 (n (s v5 M))
def xi:=L z0 (a bq (k 7))
def xj:=L z0 (n (s v12 bC))
def xk:=L z0 (n (a i3 M))
def xl:=L z0 (s r (a (s (s (a (a (a r9 oh) an) jw) hT) (m 243573 v7)) z0))
def xm:=L z0 (a (s g2 v1) z0)
def xn:=L z0 (s r (a (s (s (a rg f1) dj) hZ) z0))
def xo:=T gT (k 2)
def xp:=L (k 2) ju
def xq:=L z0 (s (k 3) v11)
def xr:=L z0 (s v11 (k 5))
def xs:=L z0 (a rp (k 3))
def xt:=L z0 (s r (s ji gU))
def xu:=T rj (k 2)
def xv:=L (k 2) gS
def xw:=T jr z1
def xx:=L z0 (a (s z1 v3) a9)
def xy:=T jn (k 4)
def xz:=L (k 2) gR
def xA:=T gR (k 4)
def xB:=L (k 4) jn
def xC:=L (k 5) fw
def xD:=T v4 (k 3)
def xE:=L (k 4) v2
def xF:=T v5 (k 4)
def xG:=T gQ (k 2)
def xH:=L z0 (n v2)
def xI:=T di (k 2)
def xJ:=L r v1
def xK:=T bO (k 2)
def xL:=L (k 2) di
def xM:=T jn (k 13)
def xN:=L (k 13) ox
def xO:=L (k 13) gS
def xP:=L z0 (s rJ jm)
def xQ:=L (k 3) dh
def xR:=L z0 (a gV (m 3 v9))
def xS:=L z0 (s dh a9)
def xT:=T dh (k 6)
def xU:=T v6 (k 5)
def xV:=L (k 5) v6
def xW:=L (k 5) gS
def xX:=L z0 (s v2 dk)
def xY:=L z0 (a (s v1 v2) (k 2))
def xZ:=L z0 (a (s z1 v7) M)
def y0:=L z0 (s hW aN)
def y1:=L r v2
def y2:=L z1 rx
def y3:=T fw (k 11)
def y4:=L (k 11) ri
def y5:=T hX (k 15)
def y6:=L z0 (s v0 (k 5))
def y7:=L (k 11) gR
def y8:=L (k 15) jt
def y9:=L z0 (s (s a9 fx) v2)
def ya:=L z0 (s (k 7) v7)
def yb:=L z0 rG
def yc:=T v8 (k 4)
def yd:=L z0 (s (s M bP) v7)
def ye:=L (k 15) jq
def yf:=T v3 f4
def yg:=L z0 (s v0 a9)
def yh:=L g4 v1
def yi:=L z0 (n (s v9 aw))
def yj:=L f4 v3
def yk:=L z0 g2
def yl:=L z0 (a i3 M)
def ym:=L z0 (s r (a rh z0))
def yn:=L z0 (a (s z1 bP) M)
def yo:=L z0 (a jD aw)
def yp:=L z0 (s r (a (s (a (a (a (a og (m 1000744 v7)) ol) an) jw) oz) bf))
def yq:=L z0 (s v11 bC)
def yr:=L z0 (a (a v9 hV) z1)
def ys:=L z0 (s r (a om bf))
def yt:=T v12 z1
def yu:=T v1 (k 6)
def yv:=L (k 6) v1
def yw:=L z0 (s v0 v2)
def yx:=T rF z0
def yy:=L z0 (s v3 dk)
def yz:=L z0 (s v5 a9)
def yA:=T fw (k 7)
def yB:=L (k 7) fw
def yC:=L (k 7) gR
def yD:=L z0 (s (n rc) z1)
def yE:=L z0 (a jG aN)
def yF:=L z0 (s a9 fv)
def yG:=L z0 (s v6 v11)
def yH:=L z0 (s dg aw)
def yI:=L z0 (s (a v13 dg) aw)
def yJ:=L z0 (s (s M dg) v9)
def yK:=L r v4
def yL:=L z0 (s r (a (s (a (a (a (a (s (a (s (a (m 357330 r6) gK) gL) (m 232237 v11)) (m 1141301 v13)) (m 1000744 v8)) (m 689489 v14)) an) (m 98022 v9)) (m 972057 v7)) b3))
def yM:=L z0 (a (s v7 v1) bC)
def yN:=L z0 (s (a v14 jp) aw)
def yO:=L z0 (s aw jp)
def yP:=L r (s (a a9 (m 5 v12)) jo)
def yQ:=L z0 (a (s z1 bB) M)
def yR:=L z0 (s (n gS) z1)
def yS:=T v11 (k 2)
def yT:=L (k 2) v11
def yU:=L z0 (n (a i3 aw))
def yV:=L z0 (s dg M)
def yW:=L z0 (a jD bC)
def yX:=L z0 (s (a v13 dg) M)
def yY:=L z0 v12
def yZ:=L z0 (s (n v1) z1)
def z2:=L z0 (n (a jG a9))
def z3:=L z0 (s v4 aN)
def z4:=L z0 (s (n ro) z1)
def z5:=L r (s (a dk (m 5 v6)) js)
def z6:=L z0 (s oB v8)
def z7:=L z0 (s (a v3 v8) aw)
def z8:=L z0 (s g2 v1)
def z9:=L z0 (s (n (a (a (a aQ (m 3 v10)) oy) z1)) z1)
def za:=L z0 (s (a hW v5) a9)
def zb:=L z0 (s (a v1 v5) aN)
def zc:=L z0 (s (n (a (s (a v5 (m 4 v8)) v6) hW)) z1)
def zd:=L z0 (a (s (a (a (m 4 v13) (m 4 dg)) (k 4)) i4) z1)
def ze:=L z0 (s oA (a rq dg))
def zf:=L z0 (s oA v9)
def zg:=L z0 (s (a (a jo dg) (k 2)) v9)
def zh:=L z0 (a (s z1 (a hW v5)) aN)
def zi:=L z0 (a rp (k 11))
def zj:=T v7 (k 3)
def zk:=L z0 (s g3 i1)
def zl:=L z0 (a (s z1 fv) a9)
def zm:=L z0 (s gP i1)
def zn:=L g4 v10
def zo:=L z0 (a rr (k 15))
def zp:=T v4 (k 4)
def zq:=L z0 gV
def zr:=L z0 (a gV (k 11))
def zs:=L z0 (a di (k 8))
def zt:=L z0 (a gQ (k 8))
def zu:=L z0 (a fy (k 8))
def zv:=L z0 (s aN fv)
def zw:=L z0 (s (a (a gO fx) (k 2)) v2)
def zx:=T v10 (k 3)
def zy:=L z0 (a (s rk i4) z1)
def zz:=L z0 (s oB jv)
def zA:=L z0 (s (a (a hR (m 2 bP)) (k 2)) v7)
def zB:=L z0 (a oS z0)
def zC:=L z0 (a (s fy v0) z0)
def zD:=T jy z1
def zE:=L z0 (a rr (k 5))
def zF:=L z0 (s r (s jl gU))
def zG:=L z0 (s g3 (k 16))
def zH:=T hX (k 8)
def zI:=L (k 8) jr
def zJ:=L z0 (s r (s jB gU))
def zK:=L (k 8) jq
def zL:=L (k 8) jt
def zM:=L z0 (s (n fw) z1)
def zN:=L z0 (a (a v5 dh) z1)
def zO:=T v11 (k 3)
def zP:=T v12 (k 3)
def zQ:=L z0 (n (s v9 M))
def zR:=L z0 (s r (a jk z0))
def zS:=L z0 (s (s (a gP (m 5 v2)) (m 3 v0)) (m 32 v4))
def zT:=T rz z0
def zU:=L z0 (a (s op v0) (m 3 v5))
def zV:=T ro (k 3)
def zW:=L z0 (s (s (s (a bA (m 3 v6)) v1) (m 16 v8)) f2)
def zX:=T ox (k 2)
def zY:=L (k 2) (a (a (a aQ (m 3 v9)) oq) z1)
def zZ:=L (k 2) jn
def g:=I 31942
def h:=I 98022
def l:=I 972057
def y:=I 689489
def C:=I 1000744
def a0:=I 2371907
def a3:=I 1141360
def a4:=I 1331770
def a5:=I 1954081
def a6:=I 63884
def a7:=I 196044
def a8:=I 1944114
def ac:=I 127768
def ad:=I 243573
def ae:=I 392088
def af:=I 10293259
def ah:=I 357330
def ai:=I 1987511
def am:=I 17048
def au:=I 3888228
def aA:=I 255536
def aB:=I 784176
def aH:=I 262802
def aM:=I 232237
def aP:=I 92988
def aU:=I 338289
def aV:=I 7146600
def b0:=I 1897525
def b1:=I 7776456
def b2:=I 19252508
def bc:=I 3975022
def bd:=I 7950044
def bm:=I 638840
def bn:=I 1411608
def bo:=I 1960440
def bp:=I 3999941
def bw:=I 474382
def bx:=I 2282720
def bz:=I 6457111
def bI:=I 511072
def bJ:=I 665885
def bK:=I 1568352
def bL:=I 5256040
def bM:=I 5515912
def bN:=I 13789780
def bX:=I 34096
def bY:=I 542473
def bZ:=I 1141301
def d0:=I 2757956
def d1:=I 15552912
def d2:=I 19441140
def dd:=I 762372
def de:=I 1378978
def df:=I 4287960
def dz:=I 300207
def dA:=I 5260017
def dB:=I 9130880
def dC:=I 16011904
def dS:=I 1022144
def dT:=I 2080499
def dU:=I 2163839
def dV:=I 2663540
def dW:=I 3136704
def dX:=I 3908162
def dY:=I 6401377
def dZ:=I 9487628
def ff:=I 95826
def fg:=I 99933
def fh:=I 294066
def fi:=I 671850
def fj:=I 1084946
def fk:=I 1353156
def fl:=I 2916171
def fm:=I 3447445
def fo:=I 4002976
def fp:=I 5231062
def fq:=I 6512139
def fr:=I 8005952
def fs:=I 22063648
def ft:=I 27579560
def fu:=I 32023808
def fN:=I 371952
def fO:=I 1010139
def fP:=I 1429320
def fQ:=I 1628034
def fR:=I 4565440
def fS:=I 5706800
def fT:=I 6765780
def fU:=I 6914363
def fV:=I 7816324
def fW:=I 8575920
def fX:=I 9145040
def fY:=I 15632648
def gq:=I 12489
def gr:=I 42772
def gs:=I 614727
def gu:=I 814017
def gv:=I 909123
def gw:=I 936303
def gx:=I 961281
def gy:=I 1620219
def gz:=I 2077438
def gA:=I 2587376
def gB:=I 4575979
def gC:=I 4871460
def gD:=I 5254929
def gE:=I 5429320
def gF:=I 6894890
def gG:=I 9413640
def gH:=I 10849460
def gI:=I 22827200
def gJ:=I 26274645
def hu:=I 10776
def hv:=I 38082
def hw:=I 136384
def hx:=I 239459
def hy:=I 285340
def hz:=I 643262
def hA:=I 745223
def hB:=I 948764
def hC:=I 1040432
def hD:=I 1314722
def hE:=I 1654346
def hF:=I 2001488
def hG:=I 2555360
def hH:=I 2626403
def hI:=I 2823216
def hJ:=I 2858640
def hK:=I 3243551
def hL:=I 4743814
def hM:=I 4743820
def hN:=I 7841760
def hO:=I 13603711
def hP:=I 15900088
def hQ:=I 18975256
def iO:=I 172875
def iP:=I 319420
def iQ:=I 714660
def iR:=I 947079
def iS:=I 980220
def iT:=I 1369852
def iU:=I 1696173
def iV:=I 2044288
def iW:=I 2169892
def iX:=I 2213350
def iY:=I 3256068
def iZ:=I 3658016
def j0:=I 3672322
def j1:=I 6203119
def j2:=I 6273408
def j3:=I 6468440
def j4:=I 7775984
def j5:=I 9720570
def j6:=I 10512080
def j7:=I 10520034
def j8:=I 11294003
def j9:=I 14293200
def ja:=I 16441368
def jb:=I 20014880
def jc:=I 24576064
def jd:=I 31105824
def lE:=I 1133420
def lF:=I 1336460
def lG:=I 1372308
def lH:=I 1717339
def lI:=I 1886583
def lJ:=I 1922562
def lK:=I 1948584
def lL:=I 2068467
def lM:=I 2341909
def lN:=I 2346637
def lO:=I 2853400
def lP:=I 3002232
def lQ:=I 3424080
def lR:=I 3598872
def lS:=I 4001016
def lT:=I 4826423
def lU:=I 4922101
def lV:=I 5174752
def lW:=I 5327080
def lX:=I 6804399
def lY:=I 7115721
def lZ:=I 8884046
def o0:=I 11031824
def o1:=I 13024278
def o2:=I 13608798
def o3:=I 18975840
def o4:=I 22826020
def o5:=I 23850132
def o6:=I 32882736
def o7:=I 47176784
def o8:=I 64047616
def o9:=I 77764560
def oa:=I 91519580
def qP:=I 102340624
def qQ:=I 183039160
def qR:=I 204681248
def be:=W [1,1,2]
def je:=W [1,1,1,1,2]
def jf:=W [1,8,8,20]
def qS:=W [1,1,2,1,1]
def qT:=W [1,8,15,5,12]
def qU:=W [1,1,1,2]
def qV:=W [1,128,20,12]
def qW:=W [1,1,1,1,1,2,2]
def qX:=W [8,1,15,12,16,5]
def qY:=W [4,ae,9487864,gq,dZ,fN,ai,au,ac,18975728,o3]
def tI:=W [8,1,8,8,16,16,20]
def tJ:=W [32,1,20,12,64,20]
def tK:=W [1,h,lN,a5,lS,am,aU,fi,dz,g]
def tL:=W [1,h,a4,a5,gG,am,aU,4728,976785,g]
def tM:=W [1,h,fp,a0,2105477,bL,6487102,l,hK,fq,g,j6,12974204]
def tN:=W [2,a7,j3,334115,j0,235840,bX,bJ,a8,a6,12936880]
def tO:=W [1,h,iX,C,gB,aM,ah,ad,ah,y,gs,g,iQ]
def tP:=W [1,h,bw,gw,a0,aP,aH,hu,gx,g,hB]
def tQ:=W [1,h,a0,b0,dT,gz,bc,l,ai,g,bd,7258544]
def tR:=W [1,h,2307307,2775917,a0,aP,aH,799182,iO,g,4614614]
def tS:=W [1,h,fq,ai,a0,aP,aH,273578,698479,g,o1]
def tT:=W [8,2,1,2,2,16,1,4]
def tU:=W [8,7,4,1,7,16,20,14]
private abbrev _L:=List FQ.C
@[reducible] def c0:_L:=[p [fz,aW] [1,1],p [aW,fz] [1,1],p [w1,fz] [1,1],p [w6,b] [1,1],p [fz,d6] [1,1],p [sq,b] [1,1],p [y6,fz] [1,1],p [b,t0] [1,1],p [sq,d6] [1,1],p [fz,qb] [1,1]]
@[reducible] def c1:_L:=[p [i8,jM,d6] be,p [gg,al,gf] be,p [i8,dq,d6] be,p [wv,b,bF] be,p [i8,wB,qb] be,p [gg,wC,q7] be,p [gg,sm,f9] [1,2,1],p [gg,bE,gf] be,p [gg,h2,q7] be,p [gg,xb,rT] be,p [gg,f9,sm] be,p [yg,t0,yh] be,p [i8,yZ,d6] be]
@[reducible] def c2:_L:=[p [B,q5,b,s2,aK] [17,1,13,20,32],p [s3,ie,wd,gf,ax] [20,1,8,8,40],p [B,K,aq,d6,br] je,p [dq,q5,d6,wf] [3,1,1,4],p [ie,B,b,s2,aK] [1,20,12,20,32],p [il,wq,bE,br,q7] [8,1,16,20,7],p [b6,aC,io,aq,b] qS,p [ws,aC,al,dr,b] qT,p [b6,K,aq,b,fH] je,p [il,f9,qm,gf,sr] [2,4,1,2,5],p [il,qm,gf,h2,xc] [2,1,2,4,5],p [b6,aC,aq,d6,br] je,p [il,sB,ic,bE,fc] [8,1,8,16,20],p [il,j,sD,B,d6] [4,3,1,8,4],p [jM,q5,K,xG,sL] [24,8,8,7,20],p [B,K,io,aq,b] qS,p [aC,al,dr,b,qm] [8,15,5,12,4],p [yy,f7,t9,B,d6] [4,1,1,1,8],p [f7,aC,i8,t9,d6] [1,4,1,1,2],p [aC,qI,io,aq,b] [1,1,2,1,2],p [zt,aC,al,dr,b] qT,p [B,aC,io,aq,b] qS,p [ie,aC,al,dr,b] qT,p [B,aC,aq,b,br] je,p [B,K,aW,aq,br] je,p [ie,aC,al,aW,dr] [1,8,15,12,5],p [aC,al,zB,aW,dr] [8,15,1,13,5],p [B,aC,aW,io,aq] [1,1,1,2,1],p [sB,aC,al,aW,dr] [1,8,15,12,5],p [ie,B,dr,b,aF] [1,15,5,12,8]]
@[reducible] def c3:_L:=[p [tY,tZ] [1,4],p [w3,w4] [1,4],p [w5,jR] [1,4],p [w7,g9,f7,rR] qU,p [rS,j,jR,w8] [2,2,1,5],p [j,jR,rT,dp] [2,1,2,5],p [ia,bg,fz,ax] jf,p [s0,aW,q3] [1,1,4],p [jY,bg,ic,ax] jf,p [jY,wc,ic,f6] jf,p [ia,gf,aR,ax] jf,p [we,q3] [1,4],p [wr,bg,fa,b] qV,p [dr,x6] [1,1],p [jY,ic,j,ax] jf,p [dq,xz,gf,br] [3,1,4,4],p [B,b,xA,aR] [3,4,1,4],p [xH,xI,xJ,sM] [8,1,20,8],p [xL,q3] [1,4],p [xX,xY,qb,f6] [1,1,2,1],p [dr,y7] [1,1],p [bg,fa,b,jR] [32,5,3,1],p [jM,bg,t8,b] [1,4,1,1],p [dr,yC] [1,1],p [jM,bg,t8,d6] [1,4,1,1],p [rS,fB,f9,aR] [1,1,2,1],p [zs,bg,fa,b] qV,p [ia,bg,fa,b] qV,p [ia,bg,aW,fa] [1,128,12,20],p [bg,s0,aW,fa] [128,1,13,20],p [jY,bg,aW,fa] [1,128,12,20],p [bg,aW,fa,i9] [6,1,1,1]]
@[reducible] def c4:_L:=[p [b6,dn,aC,aq,g7,br,bj] [2,2,2,2,1,4,5],p [b6,K,aq,d,br,jT,g7] [2,2,2,2,4,5,1],p [b6,dn,aC,aq,br,bj,g7] [2,2,2,2,4,5,1],p [K,wh,g9,f7,bj,wi,ax] [4,1,4,4,16,4,8],p [ip,b6,w,wt,bk,b,aR] [8,1,1,2,1,1,16],p [b6,wu,dn,aC,fG,aq,b] [10,1,48,10,20,10,22],p [b6,d,iq,K,h7,aR,bj] qW,p [b6,d,iq,K,h7,wZ,x0] qW,p [ip,xf,he,t,ax,aR,bj] tI,p [B,iz,aq,b,d,xv,xw] [30,1,30,42,128,10,60],p [iE,K,qs,xO,bF,fc] [8,1,4,1,8,16],p [iE,K,qs,dp,fc,xW] [8,1,4,8,16,1],p [iE,K,qs,y2,sM,fc,bF] [8,5,5,1,3,16,10],p [sV,qt,sW,sX,sY,qu] [12,3,4,1,3,6],p [qt,sZ,qu] be,p [sV,y9,sW,sX,sY,qu] [12,3,4,1,3,6],p [b6,w,yw,bk,d,aR,yx] [1,1,1,1,8,1,2],p [yz,fG,b,j,g7,bE] [12,5,3,5,1,24],p [qt,sZ,bF] be,p [t,iL,yD,j,qB,dp] [1,4,2,2,1,8],p [t,iL,fG,j,qB,dp] [1,2,2,2,1,4],p [iE,aC,iL,qB,dp,fc] [8,1,4,1,8,16],p [ip,he,t,lj,g7,ax,da] [2,2,2,4,1,4,5],p [dn,aC,fB,j,yR,g7,bE] [8,15,12,12,5,4,24],p [tj,he,t,d,g7,ll,sL] [5,2,2,2,1,4,10],p [zu,dn,aC,qI,fG,aq,b] [1,48,10,10,20,10,32],p [B,dn,aC,tw,fG,aq,b] [6,48,10,1,20,10,26],p [dn,aC,tw,aW,fG,aq,aR] [48,4,1,20,20,4,12],p [ip,zC,he,t,bj,ax,aR] [8,1,7,7,20,14,16],p [B,dn,iq,K,h7,aR,da] qW,p [B,tE,dn,aC,aW,fG,aq] [10,1,48,10,22,20,10],p [tE,ic,s3,zI,ax,da] [1,12,4,4,8,24]]
@[reducible] def c5:_L:=[p [oT,tV,bg,b,ax,rK] tJ,p [oT,bg,b,gZ,ax,w0] [8,5,3,1,16,5],p [rW,fB,j,rX,rY] [1,1,1,2,4],p [oT,fD,j,b,ax,rK] tJ,p [l8,wS] [1,1],p [g9,f7,i,gZ,aI,ax] [2,2,2,1,5,4],p [g9,f7,i,wX,wY,so] [2,2,2,1,5,4],p [ir,x3,bg,b,bE,x4] qX,p [B,bV,qp,bk,b,br] [1,1,2,1,1,4],p [B,i,aW,qp,bk,br] [1,1,1,2,1,4],p [B,bV,aW,qp,bk,br] [1,1,1,2,1,4],p [xx,j,sC,i,sD,bF] [52,9,4,32,7,104],p [ir,j,sC,b,bE,sG] [8,12,1,13,16,5],p [j,sH,xC,xD,dp] [1,4,1,8,8],p [sH,f6,xQ] [1,2,1],p [xS,f9,xT] [1,2,1],p [ir,fD,j,b,bE,sG] qX,p [ir,fD,j,b,f9,y3] qX,p [l8,y8] [1,1],p [b6,t,bV,iJ,aq,b] [1,1,8,2,1,1],p [hn,qz,bF] be,p [iK,qz,bF] be,p [g9,f7,i,gZ,ax,aI] [2,2,2,1,4,5],p [bV,l8,b,B,gZ] [12,5,3,5,1],p [ir,bg,b,yA,gZ,bE] [8,15,12,5,4,16],p [iK,qA,yB,dp] [3,1,1,6],p [iK,qz,dp] be,p [bV,fB,j,qA,gZ,bE] [32,3,3,5,1,6],p [zm,g9,f7,i,rR,t1] [1,8,8,8,16,20],p [rW,fB,j,rY,rX] [1,1,1,4,2],p [t,qI,bV,iJ,aq,b] [1,1,8,2,1,2],p [fD,j,ij,hn,b,bF] [1,20,32,20,12,40]]
@[reducible] def c6:_L:=[p [i5,d,x,i,aX,ao,gW,t,q,b] [1,h,a4,bY,bn,am,aU,fi,dz,g],p [i5,d,x,i,aj,ao,rM,t,q,b] tK,p [i5,d,x,i,aj,ao,oU,K,q,b] tL,p [i5,d,x,i,f,U,rN,t,q,b] [1,h,a4,a5,am,bn,aU,fi,dz,g],p [i5,d,x,rO,aX,ao,jI,q,b,dG] [4,ae,1286524,343017,fV,68192,fO,au,ac,iW],p [bi,d,x,i,aj,ao,rP,t,q,b] tK,p [bi,d,x,i,aj,ao,rQ,K,q,b] tL,p [bi,d,x,aX,oV,ao,gW,t,q,b] [1,h,a4,a5,bY,am,aU,fi,dz,g],p [bi,d,x,g6,aj,ao,rP,t,q,b] [1,h,lN,a5,5955097,am,aU,fi,dz,g],p [bi,d,x,g6,aj,ao,rQ,K,q,b] [1,h,a4,a5,11367721,am,aU,4728,976785,g],p [bi,d,x,i,aX,ao,gW,t,b,jQ] [7,686154,9322390,6198967,7479600,119336,2668230,lX,223594,6004140],p [bi,d,i,aX,ao,jS,t,b,g8,jQ] [2,a7,j0,235840,bX,bJ,a8,a6,lF,j3],p [bi,d,aX,oV,ao,jS,t,b,i9,g8] [2,a7,dX,fj,bX,bJ,a8,a6,gA,gr],p [bi,d,x,i,f,U,q,B,b,o] [1,h,a4,a5,am,4117920,l,iU,g,fT],p [bi,d,i,aX,ao,jS,t,b,jQ,g8] [2,a7,j0,235840,bX,bJ,a8,a6,j3,lF],p [bi,d,x,i,f,U,t,b,wa,h2] [1,h,a4,a5,am,4117920,l,g,fT,2668230],p [bi,d,x,i,aX,f,gW,t,b,h2] [1,h,a4,bY,bn,am,aU,l,g,dz],p [bi,d,i,aX,f,jS,t,b,g8,h2] [2,a7,fj,hI,bX,bJ,a8,a6,gr,gA],p [bi,d,i,aX,f,rU,wb,rV,t,b] [1,h,bY,bn,am,hv,dz,a4,l,g],p [bi,d,x,i,f,rU,U,t,b,rZ] [1,h,a4,a5,am,hv,bn,l,g,1200828],p [bi,d,ga,i,aX,f,bT,q,B,b] [1,h,aU,bY,bn,am,a4,l,321631,g],p [jX,d,j,gd,i,f,U,ib,t,b] [1,h,a4,aU,a5,am,bn,hv,l,g],p [jX,d,j,aX,ab,ao,al,q,b,ap] [1,h,a4,a5,dU,am,iU,l,g,fT],p [jX,d,j,gd,aX,ao,t,q,b,fC] [8,aB,10654160,dU,fY,hw,3741328,4035128,aA,gH],p [jX,d,j,gd,g6,aj,ao,t,b,ap] [4,ae,lW,1334115,fV,2017564,68192,au,ac,380820],p [bU,d,j,aX,ab,f,q,B,b,ap] [1,h,a4,a5,dU,am,l,iU,g,fT],p [bU,d,j,dI,i,U,jZ,q,b,ax] [3,fh,3995310,997819,5862243,4234824,am,fl,ff,3013369],p [bU,d,j,dI,i,bs,q,b,ax,ih] [4,ae,lW,1176705,fV,3460828,au,ac,6157968,3529020],p [bU,d,j,i,S,U,jZ,t,b,q6] [1,h,a4,a5,97198,bn,hv,l,g,1200828],p [bU,d,i,aX,f,s4,t,b,q6,i9] [2,a7,fj,hI,2697636,bJ,a8,a6,gr,gA],p [bU,d,j,i,bs,aj,wg,K,q,b] [1,h,a4,a5,1674397,gG,aU,4728,976785,g],p [bU,d,j,aX,bs,q,B,b,ap,wj] [2,a7,dV,dX,2129743,a8,1228507,a6,11367721,dU]]
@[reducible] def c7:_L:=[p [qc,o,x,wD,dJ,ag,wE,wF,qd,dK,b9,b,wG] [32,dW,44797088,2997275,75901024,11255844,5886771,9487640,18975280,jd,hM,dS,37950560],p [qc,o,x,dJ,aD,gh,h8,O,dK,av,b,l5,wH] [2,a7,3161005,hL,2628027,fQ,iY,361187,1582927,gu,a6,lZ,6512136],p [qc,o,f,ag,wT,qg,sj,qd,O,av,b,sk,jT] [52,5097144,123339164,306120779,20924248,414306727,351872024,828613454,50546964,103350572,1660984,621007871,1657226908],p [l9,o,f,aG,ds,sn,hb,O,av,b,gc,gj,aS] [3,fh,lY,4145693,22312079,10387190,11925066,fl,5962533,ff,20774380,fp,o5],p [l9,o,x,f,b4,qi,qa,O,b9,qj,b,aF,da] tM,p [l9,o,x7,f,ag,qg,sj,qd,dK,av,b,sk,jT] [12,1176264,j1,28462884,114625541,139591529,108690164,279183058,11664684,o5,383304,187291793,558366116],p [l9,o,x,dJ,aD,gh,h8,O,av,b,i,lc,i9] [2,a7,3161005,hL,2628027,fQ,iY,a8,gu,a6,6512136,lZ,1582927],p [ld,o,lf,d,ix,aD,dq,bs,bQ,a1,av,b,D] [1,h,aH,bw,b0,dT,3049495,ad,bc,l,ai,g,bd],p [ld,o,ix,xq,aD,S,bQ,w,a1,av,b,D,lc] [1,h,a0,fQ,dT,ad,bc,iR,24978,ai,g,bd,bL],p [ld,o,ix,xr,aD,lg,S,bQ,w,a1,av,b,D] [1,h,a0,bw,1029291,aH,ad,1872606,iR,24978,gw,g,3745212],p [ld,o,j,d,aD,iy,xs,S,bQ,w,av,b,D] [1,h,2603042,a0,265863,2307307,aH,ad,345750,l,iO,g,691500],p [li,o,iA,j,f,qi,dK,b9,B,b,sA,aS,gl] [1,h,fq,7336539,a0,bL,l,5349028,lE,g,10698056,o1,j6],p [li,o,iA,dJ,b4,xP,bQ,O,av,b,fc,bu,D] [1,h,bw,a0,3061,aH,lJ,l,gx,g,24978,hB,3845124],p [li,o,j,f,aD,qi,qa,O,b9,qj,b,aF,da] tM,p [li,o,f,ds,xR,sn,hb,O,av,b,lp,bu,sS] [14,lG,33206698,93067854,4145693,41564065,55650308,o2,27825154,447188,83128130,111300616,6446953],p [lr,o,fF,f,ab,l2,yn,dL,jL,O,B,b,aS] [1,h,1162379,C,1207563,hy,y,y,1439800,l,277480,g,2324758],p [lr,o,yo,l1,f,dm,aj,l2,dL,hk,O,b,jT] [1,h,lO,214660,C,59,aM,hy,y,y,l,g,fS],p [iH,f,hg,x,d,ab,ha,w,bv,aL,b,D,qo] [1,h,6481739,3047120,C,2149963,119110,l,4764400,2382200,g,12963478,8839311],p [iH,f,l1,bt,aj,ha,hk,w,bv,aL,b,lw,t7] [16,bK,6125655,dC,28002508,gD,27044672,d1,bM,d0,bI,91737320,54089344],p [lr,o,gk,f,qw,ab,ha,dN,dK,b,i,iv,gl] [1,h,694577,773969,226775,512986,hy,hA,l,g,1389154,y,1490446],p [iH,f,bt,aj,sg,ha,hk,w,bv,aL,b,lw,t7] [16,bK,dC,36170048,8167540,gD,35212212,d1,bM,d0,bI,124407480,70424424],p [lr,o,fF,x,f,ab,ha,dN,O,b,aS,iv,gl] [2,a7,3434678,138740,hF,3108826,535995,3573300,a8,a6,6869356,de,aV],p [iH,f,x,l1,d,dN,dL,w,a1,aL,b,K,d8] [32,dW,51917956,af,fu,dd,fs,29407000,1698824,15394436,dS,45652040,30788872],p [iH,f,d,ab,dm,l2,dN,dL,w,a2,b,K,ap] [1,h,C,1540539,1606347,271466,1027791,y,l,55496,g,3434560,110992],p [dx,f,d,ab,bD,aO,w,jL,a2,b,aK,aG,ap] [2,a7,hF,5818187,565381,de,2509495,bp,bx,a6,1130762,af,fR],p [dx,f,bt,ab,tb,bD,w,qC,a2,b,aK,h6,ap] [8,aB,fr,12788896,gy,4739424,12515880,bM,dB,aA,9478848,b2,18261760],p [dx,f,hg,x,bt,aj,bv,a1,aL,b,b8,f5,d8] [10,iS,4110342,23202637,10007440,10663962,fm,j5,11789037,iP,8220684,hO,20130629],p [dx,f,bt,ab,bD,w,bv,a2,b,f5,aK,lb,ap] [2,a7,hF,2507735,1874345,3818459,y,bx,a6,2309708,3748690,2055171,gD],p [dx,f,d,bt,ab,q0,ba,bv,a2,b,f5,D,bj] [80,hN,o6,o7,46381132,13482067,qP,ft,37380532,hG,54901420,qR,o9],p [dx,f,d,bt,aj,q0,tb,ak,bv,aL,b,D,aS] [80,hN,o6,o7,4789180,gJ,932777,qP,ft,bN,hG,qR,jc],p [dx,f,d,V,aE,ba,aO,w,a2,b,iD,f5,D] [3,fh,lP,2979431,12554783,6848160,lL,fl,lQ,ff,fS,gE,13696320],p [dx,f,x,d,ab,aO,tp,w,aL,fb,b,b8,zj] [1,h,gE,C,hH,y,aV,l,df,af,g,j9,15722520]]
@[reducible] def c8:_L:=[p [ym,o,fF,j,qw,U,l0,hj,O,b,qx,D] [1,h,bw,gw,a0,aP,aH,gx,hu,g,hB,lJ],p [gn,f,x,d,ag,aa,s9,hl,lu,w,a1,b] [1,h,iX,C,gB,aM,ah,y,y,gs,ah,g],p [gn,f,x,d,ag,aa,sa,hl,lu,a1,B,b] [1,h,a3,C,af,aM,ah,y,y,l,fg,g],p [gn,f,bQ,gY,d,aZ,F,fA,hm,a1,b,K] [4,ae,2443904,27867,2872940,1130036,1829008,a3,d0,au,ac,4887808],p [qy,d,x,gY,bb,aa,fA,iI,q,ay,b,b7] [16,bK,11491760,2237427,dC,957836,2381989,bM,d1,d0,bI,ja],p [gn,f,x,gY,d,o,b4,lx,aT,a1,b,aI] [4,ae,fR,1753339,fo,7409328,14933812,6480380,d0,au,ac,12960760],p [gn,f,aZ,aa,g5,fA,aT,lu,w,b,aI,st] [6,588132,6004464,10116323,2718083,1712040,4136934,8722901,5832342,191652,17445802,36999959],p [qy,d,x,bb,aa,fA,iI,q,ay,B,b,b7] [4,ae,635513,fo,hx,1154854,de,au,y,2237427,ac,4110342],p [gn,f,x,d,aZ,F,g5,hl,b,K,bj,yu] [20,bo,gI,b2,dd,fX,bz,bN,bm,ft,d2,1816757],p [gn,f,x,d,aZ,g5,lx,hl,b,K,bj,yv] [20,bo,gI,4620444,15394436,fU,fX,bN,bm,9289480,d2,4127519],p [qy,d,x,i,b4,ar,g5,aT,t,az,b,b5] [1,h,784030,C,bZ,125093,ah,y,l,ah,g,iQ],p [fd,d,i,b4,ar,aT,q,az,B,b,f,V] [1,h,C,bp,gv,y,l,a3,hA,g,bx,aV],p [fd,d,x,i,F,ag,aT,jJ,q,ay,b,dl] [1,h,dY,C,hE,af,y,aV,l,dA,g,j7],p [fd,d,x,bb,F,hm,q,ay,b,bh,b7,dl] [2,a7,3128970,hF,68254,de,a8,846250,a6,gy,4813127,1692500],p [lz,f,d,aZ,F,h1,ak,w,qD,b,bh,D] [5,490110,4813127,190593,2286260,1426700,3638333,1221952,fm,159710,750311,7276666],p [lz,f,d,ag,aa,h1,ak,i,qE,b,bh,D] [4,ae,fo,950708,hx,a3,fR,677212,y,ac,1151840,dB],p [lz,f,bQ,x,d,ar,aT,w,aG,b,tk,gl] [1,h,df,a3,C,hH,y,l,lH,g,hJ,fW],p [lz,f,x,d,o,sy,ak,aT,i,aG,b,b8] [1,h,a3,C,aM,ah,1071990,y,fg,af,g,2143980],p [fd,d,x,i,F,ag,sx,aT,t,az,b,sR] [1,h,1856020,C,125093,gB,ah,y,l,ah,g,iQ],p [fd,d,fI,i,F,bT,ag,K,tt,q,ay,b] [20,bo,bz,jb,12592485,gJ,26817188,2007082,gF,21448222,fm,bm],p [fd,d,fI,i,F,bT,ag,tu,q,ay,B,b] [40,3920880,hO,40029760,11395190,52549290,31570728,bN,38882280,gF,12288032,1277680],p [fd,d,fI,i,bb,F,bT,tv,q,ay,B,b] [20,bo,bz,b2,dd,5697595,gJ,gF,d2,fm,2007082,bm],p [fd,d,fI,i,F,bT,iI,q,ay,B,b,lq] [32,dW,af,fu,3981426,47936530,o4,jd,11413010,14548104,dS,23588392],p [fd,d,fI,bb,aa,bT,iI,q,ay,B,b,b7] [4,ae,1154854,fo,hx,gD,de,au,y,2872940,ac,4110342],p [dP,f,j,bb,F,dH,f8,q,hm,B,b,b7] [8,aB,2650004,fr,iZ,gy,lK,b1,bM,3095876,aA,b2],p [dP,f,j,i,ag,aa,jU,dq,f8,aT,q,b] [1,h,iX,C,gB,aM,ah,gs,ad,y,l,g],p [dP,f,j,i,ag,aa,jV,f8,aT,q,B,b] [1,h,a3,C,af,aM,ah,ad,y,l,fg,g],p [dP,f,aY,i,bb,F,dH,al,O,t,qD,b] [20,bo,750311,b2,dd,fX,fS,14553332,gC,d2,bN,bm],p [dP,f,j,bb,F,dH,al,O,zy,q,b,b7] [8,aB,2650004,fr,iZ,gy,7232810,lK,de,b1,aA,b2],p [dP,f,aY,i,ag,aa,dH,O,K,qE,q,b] [4,ae,287960,fo,950708,hx,a3,974292,677212,y,fR,ac],p [dP,f,j,i,aa,al,O,aT,t,b,b7,tA] [1,h,a3,C,aM,hJ,ad,y,l,g,aV,bp],p [dP,f,j,i,ag,aa,jU,O,aT,t,q,b] [1,h,iX,C,gB,aM,ah,ad,y,gs,ah,g]]
@[reducible] def c9:_L:=[p [i6,f,gX,gY,d,d5,aa,fA,w,b,aI] tN,p [i6,f,bQ,x,d,d5,F,a1,b,rL,K] [1,h,5069607,a4,1228507,725574,1679125,l,g,iU,10139214],p [i6,f,aJ,gY,d5,aa,tW,a1,B,b,D] [2,a7,fj,10693,dX,bX,bJ,a8,hz,a6,iW],p [i6,f,bQ,x,d5,aa,a1,B,b,K,tX] [1,h,fT,a4,a5,am,l,iU,g,13531560,dU],p [bR,d,x,i,F,ag,q,ay,b,jJ,dl] [1,h,dY,a5,1679125,gG,l,5069607,g,fT,10139214],p [h0,f,d,d5,aa,i7,ak,i,b,bh,D] [2,a7,fj,hI,bX,bJ,gA,hz,a6,gr,lV],p [bR,d,x,bS,jN,aa,q,ay,b,bh,dl] [1,h,lM,a5,bY,1027187,l,fO,g,fk,2020278],p [h0,f,d5,jN,aa,h1,ak,i,b,bh,D] [2,a7,dX,fj,bX,bJ,gA,hz,a6,gr,lV],p [h0,f,aJ,x,jO,aa,i7,a1,b,bh,D] [4,ae,iW,1286524,fV,68192,fO,au,ac,1372068,4339784],p [h0,f,x,d,o,b4,bD,w,b,jP,oX] [1,h,a4,a5,am,bn,hv,fO,g,76164,fk],p [bR,d,x,i,bS,aa,q,ay,b,oX,dl] [1,h,lM,bY,bn,1027187,l,fO,g,fk,2020278],p [bR,d,x,bS,F,oY,t,az,b,b5,V] [8,aB,4455193,fY,6062583,dU,b1,6198967,aA,12397934,gH],p [bR,d,x,bS,aa,q,ay,b,bh,dl,b7] [2,a7,lR,dX,969428,a8,935332,a6,dU,1870664,2712365],p [bR,d,bS,aD,F,q,az,b,bh,b5,V] [2,a7,dX,lR,2629444,a8,dV,a6,364403,lW,11709545],p [bR,d,bS,jN,F,t,az,b,f6,bh,b5] [1,h,a5,bY,hD,l,a4,g,iT,fk,dV],p [bR,d,q1,F,h1,t,az,b,bh,b5,V] [8,aB,fY,7208260,827379,b1,7344644,aA,5345840,14689288,gH],p [bR,d,x,bS,aa,q,ay,b,dl,b7,bh] [2,a7,lR,dX,969428,a8,935332,a6,1870664,2712365,dU],p [bR,d,i,b4,ar,t,az,b,b5,bh,w9] [1,h,a5,2781460,hD,l,a4,g,dV,668230,3424630],p [bR,d,bS,aD,F,q,az,b,b5,V,bh] [2,a7,dX,lR,2629444,a8,dV,a6,lW,11709545,364403],p [bR,d,bS,jN,F,t,az,b,b5,f6,bh] [1,h,a5,bY,hD,l,a4,g,dV,iT,fk],p [bR,d,q1,F,h1,t,az,b,b5,V,bh] [8,aB,fY,7208260,827379,b1,7344644,aA,14689288,gH,5345840],p [h0,f,x,d,d5,o,oY,ak,w,b,q2] [1,h,a4,bY,bn,am,aU,dz,fi,g,600414],p [h0,f,d,d5,o,h1,ak,i,b,q2,oX] [2,a7,fj,hI,bX,bJ,gA,hz,a6,lV,gr],p [gb,f,j,aY,i,o,b4,dq,f8,q,b] [1,h,a4,aU,a5,am,bn,fO,ad,l,g],p [gb,f,j,bS,aa,dH,f8,q,B,b,b7] [8,aB,1998804,fY,hw,dU,lK,b1,4914028,aA,gH],p [gb,f,j,i,ag,aa,jU,dq,f8,q,b] [1,h,lN,a5,lS,am,aU,fi,ad,l,g],p [gb,f,j,i,ag,aa,jV,f8,q,B,b] [1,h,a4,a5,gG,am,aU,ad,l,4728,g],p [gb,f,i,bS,aa,dH,al,O,q,b,h3] [2,a7,fj,hI,bX,bJ,hz,487146,a8,a6,gr],p [gb,f,j,i,ag,aa,jU,O,t,q,b] [1,h,lN,a5,lS,am,aU,ad,fi,dz,g],p [gb,f,j,i,ag,aa,jV,O,K,q,b] [1,h,a4,a5,gG,am,aU,ad,4728,976785,g],p [h5,d,i,bS,ar,t,az,b,b5,h3,f6] [1,h,bY,bn,hD,l,a4,g,dV,fk,iT],p [h5,d,j,i,ar,ii,t,az,b,b5,h3] [2,a7,3092606,dX,595544,176451,a8,100287,a6,200574,2000508]]
@[reducible] def c10:_L:=[p [dx,f,d,aE,U,bD,aO,a2,b,f5,it,jP,bj] [1,h,C,bZ,gv,a3,y,a3,g,fP,bx,bx,2113417],p [dx,f,d,aE,U,bD,aO,w,a2,b,lp,f5,it] [1,h,C,bZ,gv,a3,y,2113417,a3,g,bx,fP,bx],p [dx,f,d,ab,dm,ss,aO,tp,w,a2,b,f5,b8] [4,ae,fo,3351152,236,784685,d0,lO,au,1426700,ac,2007860,fS],p [dQ,f,hs,ab,f8,q,a2,B,b,iv,h6,zx,ap] [1,h,C,gv,ad,l,a3,hA,g,y,aV,2999197,bx],p [ht,o,j,dv,d,aE,U,dq,bs,dL,a1,b,K] [20,bo,gI,bz,jb,dd,fX,27715008,gC,bN,d2,bm,ft],p [ht,o,j,d,ab,dm,dq,bs,dN,dL,a1,b,K] [1,h,a3,C,fU,af,dA,ad,bz,y,l,g,j9],p [ht,o,hg,dv,d,ab,gp,S,w,tz,b,D,lw] [32,dW,38613272,6179631,fu,14632064,dB,7794336,jd,bM,dS,77226544,99582668],p [dQ,f,i,hs,ab,gp,al,O,t,zA,aL,b,ap] [20,bo,b2,dd,6143796,bz,20555820,gC,d2,gF,3001244,bm,892402],p [dQ,f,hs,aj,gp,al,O,t,bv,aL,b,qJ,qK] [40,3920880,40029760,4260144,hO,54901420,9742920,38882280,bN,8760444,1277680,3731108,ja],p [dQ,f,dv,i,dm,aj,gp,O,t,bv,aL,b,lw] [16,bK,2745071,dC,11032768,957836,gD,3897168,d1,bM,d0,bI,51170312],p [dQ,f,dv,hs,ab,gp,al,O,bv,q,b,h6,fC] [2,a7,6747,hF,225015,570680,746981,487146,y,a8,a6,2055171,y],p [dQ,f,j,i,dm,aj,tB,O,aO,q,a2,b,ap] [1,h,1041427,C,af,132304,ah,ad,y,l,fg,g,199866],p [dQ,f,i,aE,U,al,O,aO,q,a2,b,ap,aG] [1,h,C,bp,gv,hA,ad,y,l,a3,g,bx,aV],p [dQ,f,i,hs,ab,gp,al,O,t,tz,aL,b,qJ] [20,bo,b2,dd,6143796,bz,30898155,gC,d2,fm,3001244,bm,6002488],p [dQ,f,hs,aj,gp,al,O,t,bv,aL,b,h6,qK] [16,bK,dC,957836,gD,21960568,3897168,d1,bM,d0,bI,3731108,5084104],p [ht,o,j,d,dm,aj,tD,S,ak,aO,w,b,D] tO,p [ht,o,j,d,dm,aj,tB,S,ak,aO,i,b,D] [1,h,a3,C,af,aM,ah,ad,1071990,y,fg,g,2143980],p [dQ,f,j,i,aE,U,q4,O,aO,t,a2,b,it] [1,h,784030,C,bZ,125093,ah,ad,y,l,ah,g,iQ],p [ht,o,j,d,dm,aj,tD,S,ak,aO,w,b,aF] tO,p [zJ,f,d,ab,ib,dL,hk,aE,w,a2,b,zK,lb] [1,h,C,gv,565440,y,y,8565381,l,a3,g,bx,4863880],p [fM,o,f,U,lA,dN,O,qC,b,l5,gl,aR,bj] [1,h,C,fU,df,bz,dA,y,g,af,12914222,a3,fW],p [fM,o,dv,qw,V,fK,hh,d,hk,qC,b,aI,aS] [32,dW,2163123,fu,41143964,34836836,dB,3731012,b2,fs,dS,38505016,69673672],p [dR,f,j,d,U,w,hk,bv,aL,b,aI,l5,qo] [1,h,gE,C,hH,l,fP,fW,df,g,hJ,af,16462351],p [dR,f,hg,j,bt,U,bv,a1,aL,b,aF,zO,d8] [1,h,j8,dY,C,hE,aV,l,dA,g,22588006,hO,3373434],p [fM,o,j,f,U,lA,dN,O,b,l5,bj,iv,gl] [1,h,a3,C,fU,df,aV,dA,g,af,fW,y,j9],p [dR,f,hg,dv,bt,V,hh,w,bv,aL,b,b8,tA] [16,bK,27044672,2745071,dC,21977552,gD,d1,bM,d0,bI,54089344,51170312],p [dR,f,dv,d,bt,V,ak,hh,i,bv,aL,b,D] [80,hN,932777,o6,o7,109887760,qP,gJ,jc,ft,bN,hG,qR],p [fM,o,gk,j,f,U,iC,dL,dK,b,K,i,lq] [7,686154,21257897,7989520,7005208,6792046,1197094,lT,lX,223594,9652846,42515794,8769989],p [fM,o,j,f,U,lA,dN,dL,O,b,K,bj,lc] [1,h,a3,C,fU,df,bz,y,dA,g,j9,fW,af],p [dR,f,j,d,V,aE,ak,aO,aL,b,D,qO,qJ] [1,h,dY,C,5492254,18293141,l,y,dA,g,a8,aV,17666634],p [dR,f,d,V,aE,iC,ak,hh,aO,a2,b,D,fC] [7,686154,7005208,5449166,7989107,hA,lX,1756087,lT,965172,223594,o2,1930344],p [dR,f,d,ak,ln,aO,w,a2,fb,b,iD,D,fC] [14,lG,14010416,4546750,8055723,9652846,9062048,40146209,15214058,447188,61062060,9093500,80292418]]
@[reducible] def c11:_L:=[p [qn,V,xj,hf,dt,xk,gk,S,db,b,D,aS,qj,su] [1,h,fQ,a0,dT,24978,bc,iR,ai,g,49956,bd,bL,iY],p [qn,V,iu,hf,dt,sv,du,h8,S,db,b,sw,i,qo] [2,a7,4743932,hL,260910,987511,49956,99912,a8,24978,a6,9487864,199824,9288096],p [qn,V,iu,o,dt,du,h8,S,db,b,bG,i,iv,f6] [1,h,3950103,a0,6055521,bc,bd,l,ai,g,7900206,hP,1281018,3950044],p [xl,V,f,sz,aE,xm,F,qq,gk,O,db,b,aS,gc] [1,h,a0,b0,dT,aH,ad,1814636,bc,2786693,ai,g,bd,3629272],p [t3,V,iu,j,hf,aE,yi,du,t4,hi,b,qv,yj,bj] [1,h,lZ,j1,a0,lE,13687256,bL,l,4215608,g,17768092,j6,27374512],p [t3,V,iu,yk,hf,aE,yl,gk,S,db,b,qv,aK,aS] [1,h,bw,aH,a0,dT,gz,bc,3049495,ai,g,hB,4154876,bd],p [yp,V,yq,fF,x,o,aD,lv,t5,S,t6,b,bG,i] [1,h,lH,df,a3,C,hH,y,y,l,hJ,g,3434678,fW],p [ys,o,iA,x,f,aD,t5,ly,dK,b9,b,aI,aS,yt] [1,h,af,dY,C,hE,3373434,j7,l,dA,g,6746868,20586518,20350579],p [bH,o,iA,x,yG,ag,qq,O,ly,b9,b,bu,gj,aK] [20,bo,8220684,gJ,jb,1197295,y,20130629,gF,fm,bm,ja,27207422,de],p [bH,o,f,aG,ds,fK,yQ,bW,av,b,gj,aS,b7,aK] [3,fh,lP,7839716,20331239,fl,10567085,lL,lQ,ff,dY,5832342,6848160,21134170],p [bH,o,f,ag,ho,hj,td,bW,d,b9,b,D,bj,yS] [1,h,C,520197,ah,1717280,575920,y,hA,287960,g,3434560,1151840,bZ],p [bH,o,x,f,aD,hj,td,bW,t6,b9,b,D,bj,yT] [1,h,dY,C,hE,l,j7,y,aV,dA,g,a8,21040068,af],p [bH,o,f,dJ,aD,ho,hj,hb,th,av,b,gj,D,aS] [160,15683520,154020064,6098976,94978428,40199873,155529120,43636216,ft,21818108,5110720,45828060,311058240,87272432],p [bH,o,f,aD,iy,ho,hj,hb,qF,b9,b,gj,D,aS] [80,hN,80059520,35078412,63141456,23202637,o9,jc,ft,1501748,hG,16019140,155529120,49152128],p [bH,o,f,dJ,aD,ho,hj,hb,z6,b9,b,gj,D,aS] [10,iS,9626254,381186,3350568,3158888,j5,1003541,fm,1221952,iP,278670,d2,2007082],p [bH,o,x,f,aD,iy,bW,gh,z7,O,b9,b,bu,iG] [1,h,gE,C,hH,af,y,aV,j9,l,df,g,28586400,30015720],p [bH,o,x,f,aG,zi,fK,bW,qg,d,b9,b,lp,qx] [16,bK,94901327,dC,140995162,af,110964797,o0,oa,95411885,45759790,bI,qQ,221929594],p [bH,o,f,ds,b4,fK,lv,av,b,qx,aF,qh,bG,zn] [1,h,C,2620963,1598612,1027791,y,a3,g,2055582,de,bx,55734,bz],p [bH,o,f,aD,iy,zo,lA,bW,gh,O,av,b,b8,zp] [1,h,C,3191843,af,243194,1781410,y,bx,2753467,a3,g,fR,3562820],p [bH,o,x,dJ,aG,zq,fK,bW,gh,O,av,b,b8,qH] [32,dW,35117950,fu,3214874,j8,8201749,fs,2811140,22904075,1405570,dS,5622280,16403498],p [bH,o,f,dJ,aD,ho,zr,fK,bW,gh,av,b,b8,qH] [61,5979342,6868775,54176609,311123,16199275,5115269,59295477,42058829,9651720,4825860,1948462,19303440,118590954],p [bH,o,f,dJ,aG,ho,fK,bW,gh,av,b,gj,b8,qH] [64,j2,1839744,62207872,4704988,17415245,62211648,44127296,6772120,3386060,iV,20461076,13544240,124423296],p [fe,o,lB,lf,ix,aD,dq,bs,a1,ly,av,b,b7,aF] [40,3920880,ja,hO,40029760,50154700,92810548,9742920,38882280,bN,45654400,1277680,105098580,o6],p [fe,o,lB,d,aD,lg,al,S,w,zz,b9,b,b7,D] [20,bo,26817188,jb,13038686,bz,20555820,gC,d2,gF,3001244,bm,892402,53634376],p [fe,o,lB,lf,d,aD,lg,al,S,qF,a1,b9,b,D] [80,hN,63141456,932777,80059520,22790380,gJ,jc,19485840,ft,o9,bN,hG,126282912],p [fe,o,d,ix,aD,lC,S,bD,w,th,av,b,aK,dG] [20,bo,b2,dd,31972240,bz,gC,14301622,33742762,fm,gI,bm,28603244,45654400],p [fe,o,lB,d,aD,lg,lC,al,S,qF,a1,b9,b,D] [80,hN,63141456,80059520,22790380,gJ,932777,25508841,19485840,ft,o9,bN,hG,126282912],p [fe,o,j,d,aG,ds,S,ak,bW,b9,b,D,l4,sS] [1,h,2113417,C,1204294,bZ,ad,l,y,l,g,a8,a8,fP],p [fe,o,d,ds,b4,lC,S,bD,bW,w,av,b,dG,gc] [1,h,C,bZ,gv,ah,ad,784030,y,1756087,a3,g,bx,1568060],p [fe,o,j,d,aG,ds,lC,S,ak,bW,b9,b,iG,aF] [1,h,1756087,C,846964,bZ,ah,ad,l,y,gs,g,1229454,a8],p [fe,o,j,d,iy,ag,zE,S,ak,bW,av,b,dG,aF] [1,h,1041427,C,af,132304,ah,ad,l,y,fg,g,199866,a8],p [qN,o,iA,dJ,b4,qq,O,ly,av,b,bu,aK,zP,b7] [1,h,j8,C,8055723,gE,dY,aV,a3,g,22588006,10858640,hO,9429320]]
@[reducible] def c12:_L:=[p [dw,f,j,d,ar,fJ,iF,w,aG,b,aF] [16,bK,18825972,37950512,7739224,hK,19225620,d1,400592,bI,38451240],p [gm,d,j,i,F,t,ay,aG,b,xU,sT] [1,h,fp,a0,2105477,l,hK,fq,g,6487102,bL],p [gm,d,i,bb,F,fJ,t,az,b,xV,sT] [10,iS,5143468,18575602,130522,2615531,j5,9412986,iP,18825972,249780],p [gm,d,j,i,F,b4,q,az,b,sU,V] [3,fh,lU,lY,1319396,16161551,fl,hC,ff,2080864,13687256],p [dw,f,gX,aY,d,ar,d7,w,a1,b,aI] [8,aB,37950500,24919,hQ,743904,bc,j4,472,aA,75901000],p [dw,f,j,d,aZ,ar,d7,ak,w,b,aF] [1,h,gw,bw,b0,aP,aH,gx,hu,g,lJ],p [dw,f,bQ,j,aZ,ar,a1,B,b,su,D] [1,h,bL,ai,bp,aP,l,hC,g,fQ,j6],p [dw,f,aJ,aY,aZ,ar,d7,w,b,t2,yc] qY,p [dw,f,aJ,j,aZ,ar,d7,a1,b,t2,sJ] [1,h,452830,iR,a0,aP,260108,l,g,905660,53880],p [dw,f,aJ,j,jO,ar,d7,w,a1,b,aF] tP,p [ls,d,x,i,aj,ao,rM,dM,t,q,b] [1,h,iX,C,gB,aM,ah,y,gs,ah,g],p [ls,d,x,i,aj,ao,oU,dM,q,B,b] [1,h,a3,C,af,aM,ah,y,l,fg,g],p [ls,d,i,d9,S,jI,K,yr,q,b,o] [1,h,662501,338243,457252,hy,55734,y,1027791,g,750311],p [ls,d,x,i,aj,ao,oU,dM,K,q,b] [1,h,a3,C,af,aM,ah,y,fg,1071990,g],p [go,d,i,f,U,rV,dM,t,b,g8] [1,h,C,aM,bZ,a3,y,l,g,fP],p [go,d,x,i,f,U,dM,t,b,rZ] [1,h,a3,C,aM,bZ,y,l,g,fP],p [go,d,ga,i,S,bT,aj,dM,t,ih,b] [3,fh,786650,lP,5010089,lQ,5706977,lL,fl,fS,ff],p [go,d,ga,i,d9,S,bT,t,tq,q,b] [20,bo,bz,b2,dd,fX,gI,4887808,bN,14553332,bm],p [go,d,ga,i,d9,S,bT,tr,q,B,b] [20,bo,bz,b2,dd,fX,gI,fm,d2,5454527,bm],p [go,d,ga,i,aj,ao,bT,K,ts,q,b] [4,ae,fP,fo,950708,hx,fR,677212,y,fR,ac],p [go,d,ga,i,ao,bT,t,q,b,h6,d8] [8,aB,bp,fr,1857896,dB,j4,472,aA,bM,o4],p [iM,d,j,gd,i,f,ib,dM,t,b,d8] [8,aB,dB,bp,fr,1857896,9130408,bM,b1,aA,o4],p [iM,d,j,i,f,U,al,dM,q,b,ap] [1,h,a3,C,aM,bp,lI,y,l,g,aV],p [iM,d,j,gd,d9,S,tq,t,q,b,fC] [8,aB,dB,gy,fr,iZ,bM,3385000,4391456,aA,b2],p [iM,d,j,gd,d9,S,al,tr,q,b,fC] [8,aB,dB,gy,fr,iZ,751934,de,b1,aA,b2],p [iM,d,j,gd,d9,aj,ao,ts,q,b,fC] [8,aB,dB,lI,fr,2130912,478918,de,b1,aA,d2],p [iN,d,dI,i,f,s4,t,b,dG,iB,d8] [1,h,214660,C,1373597,hy,l,g,59,y,lO],p [iN,d,j,i,f,t,B,b,iB,iG,ap] [1,h,a3,C,aM,l,hJ,g,y,bp,aV],p [iN,d,j,d9,f,q,B,b,iB,ap,iG] [1,h,a3,C,aM,l,lI,g,y,aV,2999197],p [iN,d,j,i,U,dM,t,b,b5,q6] [1,h,a3,C,bZ,y,l,g,aM,fP],p [iN,d,j,i,bs,jZ,zW,dM,t,b,h2] [16,bK,21685663,dC,13436048,gB,bZ,o0,d1,bI,5717280]]
@[reducible] def c13:_L:=[p [jK,f,d,ab,dm,bD,w,a2,b,jL,aK,ap] [1,h,a5,8080502,gG,gE,dY,a4,g,fT,10858640,dV],p [jK,f,oW,w2,ab,bD,w,a2,b,f5,aK,ap] [1,h,a5,bY,hD,iT,lM,a4,g,fk,2739704,dV],p [jK,f,d,oW,ab,bD,w,a2,b,aK,oZ,ap] [1,h,bY,bn,hD,iT,lM,a4,g,2739704,fk,dV],p [jK,f,x,d,oW,q0,ak,a2,b,D,oZ,ap] [4,ae,1150140,iW,5646432,1027187,au,68192,ac,b1,1303876,hw],p [s1,o,j,d,V,aE,S,bD,w,b,jW,gc] [1,h,a4,a5,am,bn,ad,hv,fO,g,fk,76164],p [s1,o,j,d,V,aE,q4,S,ak,w,b,aF] [1,h,a4,a5,am,bn,aU,ad,dz,fi,g,600414],p [wp,f,aJ,d,U,l0,w,a2,b,K,jL,ap] [1,h,1816820,a5,1928682,180625,l,609270,g,3633640,lF,1218540],p [s7,o,fF,s8,l1,f,ab,l2,O,b,aS,aI] [4,ae,236,o3,gq,dZ,fN,ai,au,ac,472,37951680],p [s7,o,fF,s8,f,ab,sg,ha,O,b,aS,aI] [28,2744616,101564,133080660,66413396,2603664,99912,13912577,27217596,894376,203128,266161320],p [hc,f,d,aE,U,qk,ba,w,a2,b,aF,wW] tQ,p [hc,f,d,aE,U,qk,ba,w,a2,b,b8,x1] tQ,p [hc,f,x,d,aE,U,sp,w,aL,b,jW,jP] [1,h,gz,a0,b0,3061,179854,l,89927,g,1051208,359708],p [hc,f,x,d,aE,U,qk,ba,w,a2,b,q2] [1,h,1814636,a0,b0,265863,aH,345750,l,iO,g,691500],p [hc,f,d,aE,U,ba,w,a2,b,aF,oZ,x2] [1,h,a0,3974963,dT,bc,l,ai,g,bd,gq,5193595],p [hc,f,bt,ab,ss,ba,w,a2,b,lb,f5,D] [1,h,a0,1278971,200382,2371966,l,1185983,g,1185955,gq,4743932],p [xn,o,j,d,aE,U,q4,S,ak,b,aF,xo] [1,h,ai,a0,b0,aP,1061984,ad,l,g,a8,3196728],p [bl,f,aJ,d,V,aE,a1,a2,b,sE,xy,K] [4,ae,24812476,dZ,6444307,47799940,au,bd,ac,hP,lU,49624952],p [bl,f,sF,j,d,V,a1,aL,b,xB,d8,aK] [1,h,bp,j1,a0,180590,l,4215608,g,1314010,8431216,7999882],p [bl,f,sF,j,bt,a1,aL,B,b,iB,jP,d8] [1,h,fQ,dT,a0,l,aP,lE,g,bL,iY,185976],p [bl,f,hg,j,dv,sK,iC,a1,aL,b,d8,aF] [1,h,bw,2807246,20553,a0,242249,l,819735,g,1639470,hB],p [bl,f,dv,d,ab,aE,ba,w,a2,b,D,ll] [1,h,aH,a0,dT,b0,bc,l,ai,g,bd,gz],p [bl,f,d,bt,U,iC,ba,w,a2,b,D,xK] [1,h,bw,b0,8312813,gz,bc,l,ai,g,bd,1814636],p [bl,f,d,V,aE,ba,w,a2,b,D,jW,iD] [3,fh,lY,4145693,22312079,11925066,fl,5962533,ff,o5,fp,10387190],p [bl,f,d,V,hh,ba,w,a2,b,fc,xM,D] [8,aB,hQ,5668087,bp,76101296,b1,38050648,aA,38150324,9487625,152202592],p [bl,f,j,d,U,ln,ba,w,a2,b,D,iD] [16,bK,18575602,37950512,7639076,fq,65521982,d1,32760991,bI,131043964,46146140],p [bl,f,d,U,lo,ba,w,a2,fb,b,D,iD] [15,1470330,35578605,31582155,fp,59625330,14580855,29812665,97682085,479130,119250660,25780640],p [bl,f,j,d,ab,iC,ln,ba,w,a2,b,b8] [16,bK,34726751,37950512,16868304,2307307,b0,5532000,d1,2766000,bI,11064000],p [bl,f,j,d,ab,lo,ba,w,a2,fb,b,b8] [1,h,1289032,a0,2105477,aH,1396958,l,698479,fq,g,2793916],p [bl,f,aJ,j,d,U,a1,a2,b,sE,K,lq] [3,fh,13687256,lU,lY,1319396,fl,hC,ff,2080864,27374512,16161551],p [bl,f,d,bt,U,ba,w,a2,b,D,jW,ll] [1,h,bw,b0,dT,bc,l,ai,g,bd,1051208,gz],p [bl,f,dv,d,bt,U,l0,ij,ba,a2,b,D] [4,ae,gq,1897528,7590100,4167120,1038719,au,7590336,3795168,ac,15180672],p [bl,f,j,sK,l0,w,yd,a1,a2,b,ye,yf] [44,4312968,40890042,104363908,11512073,1805734,4603622,40964774,512150,1405448,5627922,9207244]]
@[reducible] def c14:_L:=[p [h5,d,j,i,ar,s5,t,az,b,b5,h3] [4,ae,4950055,fV,1191088,176451,au,377025,ac,754050,4706820],p [h5,d,j,i,ar,ag,ii,t,az,b,b5] [1,h,2046430,a5,1298026,lS,aU,l,dz,g,600414],p [h4,f,gX,aY,d,d5,o,d7,w,b,aI] tN,p [h4,f,j,d,ar,ij,bD,b,h6,rL,aK] [1,h,a4,a5,6748732,5069607,4097550,g,gG,fT,8195100],p [h4,f,aY,d,d5,o,d7,ak,i,b,D] [2,a7,10693,fj,hI,bX,bJ,gA,hz,a6,lV],p [h5,d,aY,bS,ar,d7,t,az,b,b5,b7] [8,aB,lF,fY,7208260,827379,b1,7344644,aA,14689288,gH],p [h4,f,aJ,j,aY,jO,o,d7,a1,b,D] [4,ae,iW,1286524,343017,fV,68192,fO,au,ac,4339784],p [h4,f,bQ,j,d5,o,d7,a1,B,b,D] [8,aB,gH,1998804,fY,hw,dU,b1,4914028,aA,21698920],p [h5,d,j,i,o,wo,q,ay,b,jJ,dl] [4,ae,11485048,fV,2697140,1176705,au,6157968,ac,3529020,12315936],p [ik,f,aJ,x,d,F,s9,w,a1,b,D] tR,p [ik,f,aJ,x,d,F,sa,w,a1,b,D] tS,p [ik,f,bQ,x,aZ,F,oY,w,b,K,f9] [4,ae,hM,bd,dZ,fN,gu,au,ac,9487640,2351837],p [ik,f,aJ,gY,aZ,F,fA,w,b,b8,l4] qY,p [sh,d,x,i,F,ag,qf,t,ay,b,l7] [1,h,fp,a0,8592579,32460547,11743142,l,hK,g,bL],p [ql,d,x,i,b4,ar,q,az,b,f,V] [1,h,iR,a0,bp,lE,l,hC,g,2080864,bL],p [ql,d,x,i,F,ag,t,qf,ay,b,l7] [1,h,fp,a0,8592579,32460547,l,11743142,hK,g,bL],p [hd,f,aJ,fI,aZ,F,i7,w,b,b8,l4] qY,p [hd,f,aJ,fI,aZ,F,bT,a1,B,b,b8] [1,h,bw,aH,a0,aP,ai,l,925527,g,hB],p [hd,f,aJ,x,jO,F,i7,w,a1,b,aF] tP,p [hd,f,aJ,d,F,i7,xi,w,b,st,D] [4,ae,236,dZ,fN,ai,gq,au,ac,o3,472],p [hd,f,aJ,x,d,F,sx,w,a1,b,D] tR,p [hd,f,aJ,x,d,F,sy,w,a1,b,D] tS,p [iw,f,j,aY,i,b4,ar,dq,f8,q,b] [1,h,ai,aH,a0,b0,aP,1061984,ad,l,g],p [iw,f,j,i,b4,ar,qr,O,t,b,xp] [1,h,ai,a0,b0,aP,89927,ad,l,g,691500],p [iw,f,aY,i,F,dH,O,t,q,b,sA] [8,aB,24919,hQ,743904,bc,lK,j4,472,aA,37950500],p [iw,f,j,q1,F,dH,al,O,q,b,b7] [4,ae,4693976,dZ,fN,gu,905660,974292,au,ac,hM],p [iw,f,j,i,F,ag,jV,O,t,q,b] [1,h,ai,a0,aP,fq,aH,ad,273578,698479,g],p [gm,d,j,aY,bb,ig,q,ay,b,sJ,dl] [4,ae,9805838,319403,dZ,494614,au,1855794,ac,hM,3711588],p [dw,f,gX,d,o,fJ,w,b,fc,xN,aI] [8,aB,38050648,hQ,15180749,bp,b1,aA,99676,25037,76101296],p [dw,f,j,d,aZ,o,ak,fJ,w,b,aF] [1,h,gw,bw,b0,958220,gx,aH,hu,g,lJ],p [gm,d,i,bb,ar,t,ay,b,lm,h3,sl] [1,h,bw,b0,3061,l,89927,g,gz,1051208,179854],p [gm,d,i,bb,ar,fJ,t,az,b,h3,sR] [4,ae,1897528,7590100,12244,1038719,au,3795168,ac,49956,7590336]]
@[reducible] def c15:_L:=[p [bU,d,dI,i,aX,f,fE,s6,t,b] [2,a7,334115,j0,235840,bX,bJ,j3,a8,a6],p [bU,d,dI,aX,oV,f,fE,t,b,d8] [2,a7,334115,dX,j0,bX,bJ,a8,a6,j3],p [bU,d,j,dI,i,U,fE,q,b,ih] [20,bo,6228044,1646893,39081620,27686624,5101839,d2,bm,340960],p [bU,d,j,i,bs,aj,fE,t,b,ih] [8,aB,2459060,fY,13014356,9748320,2048775,b1,aA,13150740],p [bU,d,j,i,bs,wn,fE,q,b,ih] [4,ae,620260,fV,3460828,1451148,1176705,2437080,ac,3529020],p [im,d,x,d9,S,gW,t,q,b,ap] [4,ae,bd,dZ,fN,gu,1536391,2351837,ac,hM],p [qa,b6,ao,wA,q9,l3,b,aI,ap,da] [4,1,3,2,4,1,3,8,2,8],p [im,d,x,rO,g6,S,jI,q,b,ap] [4,ae,5599636,226415,dZ,fN,587602,au,ac,hM],p [im,d,x,i,U,bs,rN,t,q,b] [1,h,ai,a0,b0,aP,aH,799182,iO,g],p [im,d,x,i,d9,S,gW,t,b,f9] [1,h,ai,bw,b0,aP,aH,l,g,iO],p [im,d,x,g6,S,jI,t,q,b,qh] [1,h,gw,a0,aP,aH,hu,gx,g,bw],p [la,d,x,d9,xa,S,q,B,b,it] [1,h,ai,a0,fQ,aP,l,hC,g,bL],p [la,d,x,d9,S,q,b,g8,ax,xd] [1,h,ai,a0,aP,l,g,gu,587602,1185955],p [la,d,x,g6,S,xe,q,b,g8,it] [2,a7,2799818,hL,185976,293801,a8,a6,452830,2371910],p [la,d,ga,i,d9,S,bT,q,b,d8] [8,aB,3027943,11199272,j4,743904,hP,b1,aA,18510540],p [xt,d,j,i,U,bs,al,q,b,ap] [1,h,ai,a0,bp,aP,hC,l,g,bL],p [lh,d,j,dI,i,f,q,B,b,xu] [8,aB,hP,bp,hQ,27718971,b1,14274428,aA,9487625],p [lh,d,dI,i,S,fE,t,q,b,jQ] [8,aB,24919,hQ,743904,bc,j4,472,aA,37950500],p [hb,xZ,B,y0,l3,y1,h9,aS,aK] [2,1,1,1,1,2,2,4,2],p [lh,d,dI,i,bs,fE,s6,t,b,b7] [4,ae,gq,dZ,fN,ai,o3,au,ac,236],p [lh,d,j,bs,fE,t,q,b,bu,iG] [1,h,gw,aP,aH,hu,gx,g,a0,b0],p [S,aj,tm,za,zb,i,zc,tn,D,lm] [5,44,6,5,10,6,15,2,12,20],p [b6,f,U,tm,zh,i,l3,tn,sr,b8] [5,15,16,11,10,11,5,2,20,22]]
@[reducible] def c16:_L:=[p [wk,wl,i,wm,bk,br,aK] [20,8,4,1,4,40,8],p [ww,wx,q8,fH] [1,1,2,4],p [gi,b6,wR,bV,bk,b,aR,sf] [48,10,1,10,10,22,96,20],p [bV,wU,q8,wV,fH,sl] [1,1,2,1,4,4],p [gi,b6,w,bk,b,aR,x5,sf] tT,p [b6,ao,xg,xh,i,l3,aR,aK] [1,1,1,2,1,1,2,4],p [gi,B,i,sI,bk,lj,lk,aK] tU,p [gi,B,i,sI,bk,xE,xF,aK] tU,p [gi,B,ij,bk,b,lj,y4,y5] tT,p [bV,yE,t,yF,dp,ta,br,h9] [1,1,1,1,2,1,2,4],p [ao,fB,j,tc,ta,bE,D] [12,3,3,5,1,6,5],p [i,bs,zk,iq,zl,lj,f6,D] [20,32,1,12,20,24,40,12],p [B,ao,tx,zv,ty,bk,b,fH] [16,128,1,20,40,20,36,40],p [iL,zw,dl,bF,aR] [1,1,2,2,1],p [gi,bV,tx,bk,aR,gc,h9] [8,4,1,4,16,8,20],p [gi,B,zG,bV,aW,bk,aR,zH] [48,10,1,10,22,10,96,20],p [B,tF,i,tG,ty,bk,b,fH] [4,1,16,20,8,4,16,40],p [B,tF,i,tG,tc,bk,b,fH] [4,1,16,12,8,4,16,24]]
@[reducible] def c17:_L:=[p [dP,f,i,bb,F,dH,qr,al,O,t,qD,b] [20,bo,b2,dd,fX,fS,750311,15303643,gC,d2,bN,bm],p [dP,f,i,ag,aa,dH,qr,al,O,qE,q,b] [4,ae,fo,950708,hx,a3,287960,965172,974292,y,au,ac],p [zF,f,aJ,j,d,F,ib,aT,jJ,w,b,D] [1,h,af,a3,C,fU,df,y,aV,l,g,20586518],p [lD,d,j,i,F,aT,qf,t,az,b,qL,dG] [10,iS,9696261,10007440,22829352,gF,23434383,j5,lH,iP,26869061,44596939],p [lD,d,j,qM,bb,F,tt,q,ay,b,qL,dG] [14,lG,16135801,1550397,14010416,11071190,lT,o2,156761,447188,4512901,54878713],p [lD,d,j,qM,bb,F,tu,q,ay,b,qL,dG] [56,5489232,67301160,9649033,56041664,22221112,19305692,54435192,3385000,1788752,12535692,175387556],p [lD,d,j,qM,bb,F,ib,tv,q,ay,b,dG] [8,aB,10509858,gy,fr,2279038,2006022,d0,b1,de,aA,b2],p [dy,f,j,d,ar,iF,w,hm,b,lb,gl,f6] [1,h,a3,C,fU,bz,l,y,g,af,12914222,df],p [dy,f,aZ,o,fJ,w,lu,hm,b,aI,br,i9] [32,dW,fu,49796456,j8,jd,b2,fs,dS,38505016,8652492,43489328],p [dy,f,aJ,j,aY,aZ,fJ,w,hm,a1,b,aF] [20,bo,b2,13682160,4170851,jb,2286260,18569968,bN,871172,bm,38505016],p [dy,f,zQ,j,aZ,o,a1,B,b,qK,dG,lp] [1,h,2999197,a3,C,aM,l,lI,g,y,aV,5998394],p [zR,d,j,aY,bb,o,fJ,iI,q,ay,b,qh] [16,bK,11491760,2237427,dC,10485792,2381989,bM,d1,d0,bI,ja],p [dy,f,j,d,o,ii,lx,aT,a1,B,b,aI] [16,bK,49141537,dC,64355595,af,oa,o0,d1,49652095,bI,qQ],p [dy,f,j,d,F,bD,aT,w,aG,b,tk,gc] [1,h,a3,C,fU,df,y,dA,af,g,aV,fW],p [dy,f,j,d,b4,ig,ak,aT,w,b,d8,aF] [1,h,a3,C,bZ,ah,ah,y,gs,g,839753,iQ],p [dy,f,j,d,o,ii,lx,aT,w,b,f9,aK] [16,bK,49141537,dC,64355595,af,oa,o0,d1,bI,65205007,qQ],p [dy,f,j,d,ar,ig,iF,hl,w,b,D,so] [32,dW,36523520,fu,46274213,af,dd,fs,jd,dS,45652040,3402353],p [dy,f,gX,aY,d,o,d7,aT,w,aG,b,aI] [1,h,lO,214660,C,aM,hy,y,l,59,g,fS],p [dy,f,aY,d,d7,hl,a1,B,aG,b,K,zX] [60,5881320,4079941,60044640,17120400,41369340,58323420,7284672,12344948,1916520,82738680,fX]]
@[reducible] def c18:_L:=[p [wO,aG,sc,x,wP,sd,se,h8,F,l6,b,f,i,bG,wQ] [2,a7,lZ,3161005,hL,2628027,fQ,iY,361187,gu,a6,17768092,6512136,3165854,1582927],p [sN,aG,sc,V,ds,sO,sP,sQ,F,l6,b,da,f,K,bG] [2,a7,fq,hL,8160939,3949985,bp,bd,5894099,bc,a6,7899970,o1,7999882,hP],p [sN,aG,qe,V,ds,sO,sP,sQ,F,l6,b,bG,da,K,b5] [1,h,fq,a0,7336539,fp,bL,bc,j1,ai,g,bd,10462124,j6,o1],p [dc,V,iu,x,o,dt,yH,yI,yJ,t4,hi,b,yK,bG,aI] [1,h,af,dY,C,hE,16977145,y,j7,l,dA,g,35333268,20586518,21040068],p [dc,V,x,o,yU,yV,yW,yX,hi,yY,b,dO,aS,h9,D] [1,h,3919858,C,l,2321246,5556996,y,2778498,3675875,g,827173,a8,11113992,6021470],p [dc,V,o,fb,sz,te,hp,tf,tg,S,db,b,dO,bG,da] [3,fh,lP,2979431,12554783,23968560,lL,fS,11413600,fl,lQ,ff,gE,47937120,gI],p [dc,V,o,dt,hq,te,tf,tg,S,ti,db,b,dO,bG,da] [64,j2,o8,37069044,8417849,261718064,53634376,107268752,62211648,fs,39375644,iV,59706500,523436128,214537504],p [dc,V,hf,dt,z8,tl,hp,du,fL,S,db,b,bu,lk,iB] [32,dW,fu,31903076,j8,26916201,fs,2811140,5622280,58022025,36523520,dS,11244560,53832402,64613620],p [dc,V,o,qG,dm,hr,hp,du,fL,z9,db,b,dO,bG,bu] [12,1176264,12008928,21473484,18509059,11664684,8273868,dB,18261760,12849805,13696320,383304,25605508,23329368,36523520],p [dc,V,o,dt,qG,hq,hr,du,fL,zd,db,b,dO,bG,bu] [576,56460672,576428544,372467692,47861632,147992259,559904832,43636216,87272432,99286416,65454324,18398592,143162908,1119809664,174544864],p [dc,V,o,dt,hq,hr,hp,du,fL,ti,hi,b,dO,bG,bu] [1024,100374528,1024761856,245041332,296516333,995386368,399012832,39628856,79257712,153511952,17312692,32708608,208227796,1990772736,158515424],p [dc,V,o,dt,qG,hq,hr,du,fL,ze,hi,b,dO,bG,bu] [144,14115168,144107136,71742764,133315472,42686349,139976208,12288032,jc,49643208,6389556,4599648,22690436,279952416,49152128],p [dc,V,o,dt,hq,hr,hp,du,fL,zf,hi,b,dO,bG,bu] [448,43913856,448333312,157576692,142318673,435481536,1867168,12540376,25080752,153511952,57945412,14310016,7147812,870963072,50161504],p [dc,V,o,dt,hq,tl,du,fL,S,zg,db,b,dO,bu,lk] [64,j2,o8,55139636,12174069,3045712,23588392,o7,65257360,fs,24350764,iV,33649796,94353568,6091424],p [dc,V,hf,fb,sv,hr,hp,du,fL,S,db,b,dO,bu,qv] [64,j2,o8,807468,16153405,52806832,44127296,5622280,11244560,9404816,8433420,iV,25738404,22489120,105613664]]
@[reducible] def c19:_L:=[p [B,t,bV,iJ,aq,b] [1,1,8,2,1,1],p [tC,g9,f7,i,ax,aI] [1,7,7,8,14,20],p [tC,fB,j,bE,zD] [1,1,1,2,4],p [B,t,bV,aW,iJ,aq] [1,1,8,1,2,1],p [l8,zL] [1,1],p [fD,j,hn,ij,b,bF] [1,20,20,32,12,40],p [fD,j,hn,qA,b,bF] [1,16,16,4,12,32],p [fD,j,hn,zM,b,bF] [1,16,4,4,12,8],p [fD,j,iK,b,bF,da] [1,20,20,12,40,32],p [B,t,iJ,aq,b,bu] [1,1,2,1,1,8],p [j,zS,hn,b,bF] [15,1,20,15,40],p [B,t,aq,b,i,zT] [1,1,1,1,8,2]]
@[reducible] def c20:_L:=[p [i6,f,gX,d,ag,aa,g5,fA,w,b,aI] [14,lG,51961380,27357134,1022040,238672,2672920,4661195,o2,447188,103922760],p [h4,f,bQ,j,aY,d5,ig,a1,b,ax,D] [24,2352528,32548380,31962480,6355133,46897944,hw,23329368,766608,11087600,65096760],p [sh,d,i,F,ag,g5,si,t,az,b,l7] [13,1274286,30834791,27046487,414306727,fp,87968006,12636741,25837643,415246,51675286],p [ik,f,aJ,aZ,F,g5,fA,w,b,b8,l4] [28,2744616,66514960,66413396,2603664,99912,13912577,27217596,894376,133029920,133080660],p [ql,d,fI,i,F,ag,si,q,az,b,l7] [12,1176264,j1,28462884,24965988,558366116,108690164,11664684,o5,383304,47700264],p [dw,f,j,d,ar,ig,ii,iF,w,b,aF] [208,20388576,470809763,493356656,230351952,32760991,19135825,55320000,202187856,6643936,110640000],p [dw,f,j,d,ar,s5,iF,w,aG,b,aF] [15,1470330,29812665,35578605,31582155,hK,13969580,14580855,97682085,479130,27939160],p [gm,d,aY,i,F,b4,q,az,b,sU,ax] [10,iS,640509,23719070,20804990,114375778,j5,19875110,iP,39750220,54345082]]
@[reducible] def c21:_L:=[p [dR,f,j,d,ab,ak,lo,aO,a2,fb,b,D,fC] [1,h,1041427,C,hE,l,ah,y,fg,af,g,a8,199866],p [fM,o,dv,f,V,fK,hh,dN,aO,O,b,K,aS] [32,dW,1162379,fu,21129084,22827908,dB,o4,fs,8277916,dS,45652040,45655816],p [dR,f,j,d,U,ak,ln,aO,a2,b,D,qO,ll] [64,j2,82166673,o8,85776045,62211648,18293141,44127296,45759790,iV,124423296,oa,144590045],p [dR,f,j,d,U,ak,lo,aO,a2,fb,b,D,qO] [25,2450550,27534670,25018600,39359990,24301425,8833317,17237225,999330,249336835,798550,48602850,1998660],p [fM,o,gk,j,f,U,dL,dK,b,K,i,zZ,lq] [2,a7,j7,bx,hF,2710145,de,a8,a6,d0,21040068,598547,5241926],p [fM,o,gk,j,f,U,dN,aO,O,b,K,i,lc] [1,h,df,a3,C,hH,hJ,y,l,g,5717280,fW,lH]]
@[reducible] def c22:_L:=[p [wy,dn,wz,sb,q9,h7,aI,dl] [1,12,1,8,16,4,32,32],p [sp,dn,x8,q8,i,gc,x9,fH] [8,1,4,8,4,16,1,16],p [B,ya,d,yb,sb,q9,h7,b,t1] [6,32,30,1,20,40,10,26,80],p [aa,z2,z3,K,z4,z5,bE,aR] [12,3,5,3,5,1,6,10],p [B,d,zU,iq,K,h7,o,aR,zV] [10,7,1,23,23,10,48,46,20]]
@[reducible] def c23:_L:=[p [B,iz,K,fG,aq,b,sw] [10,1,10,20,10,22,48],p [iK,zN,lk,dp] qU,p [iE,iz,K,iL,b,fc,dp] [32,1,20,20,12,64,40],p [ip,iz,he,t,ax,lm,da] tI,p [tj,iz,he,t,d,ax,fH] [20,1,8,8,8,16,40]]
@[reducible] def c24:_L:=[p [wI,fb,wJ,qe,aG,wK,wL,h8,ab,wM,b,ap,f,i,h9,wN] [1,h,3950103,1281018,a0,6055521,bc,bd,lU,ai,g,7900206,2562036,hP,7900088,3950044],p [yL,aG,qe,V,sd,yM,yN,se,F,yO,l6,b,yP,h9,b5,K] [1,h,2511051,C,3191843,2510992,y,bx,3483049,y,a3,g,972776,5021984,5022102,fR]]
@[reducible] def c25:_L:=[p [ia,fa,b,lm] [1,20,12,128],p [fB,fz,j,bE] qU]
@[reducible] def c26:_L:=[p [qN,o,fF,j,lf,f,ds,lv,dK,av,b,K,i,tH] [4,ae,18430024,2736432,369921,fo,22156548,d0,au,1829008,ac,bM,36860048,iZ],p [qN,o,fF,j,f,ds,lv,dK,av,b,K,i,zY,tH] [7,686154,42240409,2569230,7005208,61709061,lT,lX,5420290,223594,9652846,84480818,739842,10840580]]
@[reducible] def c27:_L:=[p [bU,d,j,dI,g6,jZ,q,b,ax,ap] [24,2352528,31962480,6355133,46897944,hw,23329368,766608,11087600,32548380]]
end _FC_BetaTapeOne70
end
open _FC_BetaTapeOne70 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27)
private theorem _K0:FQ.allOk 1 c0=true:=by decide +kernel
private theorem _K1:FQ.allOk 2 c1=true:=by decide +kernel
private theorem _K2:FQ.allOk 4 c2=true:=by decide +kernel
private theorem _K3:FQ.allOk 3 c3=true:=by decide +kernel
private theorem _K4:FQ.allOk 6 c4=true:=by decide +kernel
private theorem _K5:FQ.allOk 5 c5=true:=by decide +kernel
private theorem _K6:FQ.allOk 9 c6=true:=by decide +kernel
private theorem _K7:FQ.allOk 12 c7=true:=by decide +kernel
private theorem _K8:FQ.allOk 11 c8=true:=by decide +kernel
private theorem _K9:FQ.allOk 10 c9=true:=by decide +kernel
private theorem _K10:FQ.allOk 12 c10=true:=by decide +kernel
private theorem _K11:FQ.allOk 13 c11=true:=by decide +kernel
private theorem _K12:FQ.allOk 10 c12=true:=by decide +kernel
private theorem _K13:FQ.allOk 11 c13=true:=by decide +kernel
private theorem _K14:FQ.allOk 10 c14=true:=by decide +kernel
private theorem _K15:FQ.allOk 9 c15=true:=by decide +kernel
private theorem _K16:FQ.allOk 7 c16=true:=by decide +kernel
private theorem _K17:FQ.allOk 11 c17=true:=by decide +kernel
private theorem _K18:FQ.allOk 14 c18=true:=by decide +kernel
private theorem _K19:FQ.allOk 5 c19=true:=by decide +kernel
private theorem _K20:FQ.allOkB 34359738368 10 c20=true:=by decide +kernel
private theorem _K21:FQ.allOk 12 c21=true:=by decide +kernel
private theorem _K22:FQ.allOk 8 c22=true:=by decide +kernel
private theorem _K23:FQ.allOk 6 c23=true:=by decide +kernel
private theorem _K24:FQ.allOk 15 c24=true:=by decide +kernel
private theorem _K25:FQ.allOk 3 c25=true:=by decide +kernel
private theorem _K26:FQ.allOk 13 c26=true:=by decide +kernel
private theorem _K27:FQ.allOkB 4294967296 9 c27=true:=by decide +kernel
@[reducible] private noncomputable def _AE(P:Prop)(env:List Int)(rs:List FQ.R):Prop:=@List.rec FQ.R (fun _=>Prop) P (fun r _ ih=>FQ.rden env r→ih) rs
private theorem _ae{P:Prop}(env:List Int):∀rs:List FQ.R,FQ.ApplyRows env rs→_AE P env rs|[],h=>False.elim h|_::rs,h=>fun hr=>_ae env rs (h hr)
private theorem _0{P:Prop}{x0:Int}(i:Nat):_AE P [x0] (FQ.getC c0 i).rs:=_ae [x0] _ (FQ.f1 _K0 i)
private theorem _1{P:Prop}{x0 x1:Int}(i:Nat):_AE P [x0,x1] (FQ.getC c1 i).rs:=_ae [x0,x1] _ (FQ.f2 _K1 i)
private theorem _2{P:Prop}{x0 x1 x2 x3:Int}(i:Nat):_AE P [x0,x1,x2,x3] (FQ.getC c2 i).rs:=_ae [x0,x1,x2,x3] _ (FQ.f4 _K2 i)
private theorem _3{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c3 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K3 i)
private theorem _4{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c4 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K4 i)
private theorem _5{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c5 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K5 i)
private theorem _6{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c6 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K6 i)
private theorem _7{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c7 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] _ (FQ.f12 _K7 i)
private theorem _8{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c8 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] _ (FQ.f11 _K8 i)
private theorem _9{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c9 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K9 i)
private theorem _10{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c10 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] _ (FQ.f12 _K10 i)
private theorem _11{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c11 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] _ (FQ.f13 _K11 i)
private theorem _12{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c12 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K12 i)
private theorem _13{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c13 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] _ (FQ.f11 _K13 i)
private theorem _14{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c14 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.f10 _K14 i)
private theorem _15{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c15 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.f9 _K15 i)
private theorem _16{P:Prop}{x0 x1 x2 x3 x4 x5 x6:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6] (FQ.getC c16 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6] _ (FQ.f7 _K16 i)
private theorem _17{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (FQ.getC c17 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] _ (FQ.f11 _K17 i)
private theorem _18{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (FQ.getC c18 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] _ (FQ.f14 _K18 i)
private theorem _19{P:Prop}{x0 x1 x2 x3 x4:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4] (FQ.getC c19 i).rs:=_ae [x0,x1,x2,x3,x4] _ (FQ.f5 _K19 i)
private theorem _20{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (FQ.getC c20 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] _ (FQ.fB10 _K20 i)
private theorem _21{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (FQ.getC c21 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] _ (FQ.f12 _K21 i)
private theorem _22{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7] (FQ.getC c22 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7] _ (FQ.f8 _K22 i)
private theorem _23{P:Prop}{x0 x1 x2 x3 x4 x5:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5] (FQ.getC c23 i).rs:=_ae [x0,x1,x2,x3,x4,x5] _ (FQ.f6 _K23 i)
private theorem _24{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (FQ.getC c24 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] _ (FQ.f15 _K24 i)
private theorem _25{P:Prop}{x0 x1 x2:Int}(i:Nat):_AE P [x0,x1,x2] (FQ.getC c25 i).rs:=_ae [x0,x1,x2] _ (FQ.f3 _K25 i)
private theorem _26{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (FQ.getC c26 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] _ (FQ.f13 _K26 i)
private theorem _27{P:Prop}{x0 x1 x2 x3 x4 x5 x6 x7 x8:Int}(i:Nat):_AE P [x0,x1,x2,x3,x4,x5,x6,x7,x8] (FQ.getC c27 i).rs:=_ae [x0,x1,x2,x3,x4,x5,x6,x7,x8] _ (FQ.fB9 _K27 i)
end _FQCerts
section ProofsBetaTapeOne70
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowOne68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0 ≤ 338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2)∧0 ≤ 1-(τ)+2*(τ/2):=by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f21 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f22 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-a∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377):=by clear * - bad64;omega
 rcases f21 with f21|f21;rcases f19 with f19|f19;exact _0 0 f19.1 f21;rcases lt_or_ge (τ/2) (1) with hh3|hh3;rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh4|hh4;exact _5 0 f11.2 f14 f19.2 f7 hh3 hh4;rcases f22 with f22|f22|f22;exact _0 1 f21 f22;exact _6 0 bad f10 f13 f15 f16 f19.2 f22 f4.2 f5 f9;rcases lt_or_ge (ρ/2) (0) with hh6|hh6;exact _9 0 bad f10 f12.2 f14 f15 f16 f19.2 f22 f4.2 f9 hh6;exact _9 1 bad f10 f12.1 f13 f15 f16 f18.2 f5 f9 hh4 hh6;rcases f20 with f20|f20|f20|f20;exact _0 0 f20 f21;exact _9 2 bad f10 f11.1 f14 f16 f19.2 f20 f5 f7 f9 hh3;exact _6 1 bad f10 f13 f15 f19.1 f19.2 f20 f4.2 f5 f9;exact _6 2 bad f10 f13 f15 f19.1 f19.2 f20 f4.1 f5 f9;rcases f19 with f19|f19;exact _6 3 bad f10 f13 f15 f18.1 f19.1 f21 f4.2 f5 f9;rcases f22 with f22|f22|f22;exact _0 1 f19.1 f22;exact _6 0 bad f10 f13 f15 f16 f19.2 f22 f4.2 f5 f9;rcases lt_or_ge (ρ/2) (0) with hh4|hh4;exact _20 0 bad f10 f12.2 f15 f19.1 f19.2 f21 f22 f4.2 f9 hh4;rcases lt_or_ge (τ) (2) with ht0|ht0;exact _9 3 bad f10 f12.1 f13 f16 f19.2 f5 f7 f9 hh4 ht0;exact _6 4 bad f10 f13 f14 f16 f19.2 f22 f5 f9 ht0
private theorem rowOne68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0 ≤ 338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2)∧0 ≤ 1-(τ)+2*(τ/2):=by omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ∨0 ≤ τ-3∨0 ≤ (excess65 1 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f21 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f22 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-a∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7∨0 ≤ H-a-1∧0 ≤ τ-1:=by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3)∨0 ≤ (-5)-(8*a+20*ρ-8*τ)∨0 ≤ τ-(1)∨0 ≤ (-1)-τ∨0 ≤ a-(8)∨0 ≤ (6)-a∨0 ≤ H-5:=by clear * - first;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416):=by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
  ·exact _3 0 f25 hh2
  ·rcases f21 with f21|f21
   ·rcases f19 with f19|f19;exact _0 0 f19.1 f21;rcases lt_or_ge (τ/2) (1) with hh5|hh5;rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh6|hh6;exact _5 1 f11.2 f19.2 f7 hh2 hh5 hh6;rcases f20 with f20|f20|f20|f20;exact _0 0 f20 f21;rcases lt_or_ge (a/2) (1) with hh8|hh8;rcases lt_or_ge t (1) with hh9|hh9;exact _9 4 bad f10 f13 f15 f18.2 f21 f5 f6.1 f9 hh6 hh9;exact _13 0 bad f10 f15 f18.2 f21 f3.1 f4.2 f6.2 f9 hh6 hh8 hh9;exact _9 5 bad f10 f15 f16 f19.2 f20 f3.2 f4.1 f9 hh2 hh8;exact _6 5 bad f10 f13 f15 f19.1 f19.2 f20 f4.2 f5 f9;exact _6 6 bad f10 f13 f15 f19.1 f19.2 f20 f4.1 f5 f9;rcases f17 with f17|f17|f17;exact _1 0 f11.1 f17 hh5;rcases f22 with f22|f22|f22;exact _0 2 f17 f22;exact _6 7 bad f10 f13 f16 f17 f19.2 f22 f4.2 f5 f9;rcases lt_or_ge (a/2) (1) with hh8|hh8;rcases lt_or_ge t (1) with hh9|hh9;exact _9 6 bad f10 f13 f16 f17 f19.2 f5 f6.1 f9 hh2 hh9;exact _13 1 bad f10 f16 f17 f18.2 f3.1 f4.2 f6.2 f9 hh2 hh8 hh9;exact _9 7 bad f10 f16 f17 f19.2 f22 f3.2 f4.1 f9 hh2 hh8;rcases f20 with f20|f20|f20|f20;exact _0 0 f20 f21;exact _9 8 bad f10 f11.1 f13 f17 f19.2 f20 f5 f9 hh2 hh5;exact _6 8 bad f10 f13 f17 f19.1 f19.2 f20 f4.2 f5 f9;exact _6 9 bad f10 f13 f17 f19.1 f19.2 f20 f4.1 f5 f9
   ·rcases lt_or_ge (a/2) (4) with hh4|hh4
    ·rcases f26 with f26|f26|f26|f26|f26|f26|f26;rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh6|hh6;exact _3 1 f26 hh6;rcases f19 with f19|f19;exact _9 9 bad f10 f13 f15 f18.1 f19.1 f3.1 f4.2 f9 hh4 hh6;rcases lt_or_ge t (1) with hh8|hh8;exact _9 10 bad f10 f13 f15 f16 f19.2 f5 f6.1 f9 hh6 hh8;rcases f22 with f22|f22|f22;exact _0 1 f19.1 f22;rcases lt_or_ge (ρ) (0) with ht0|ht0;exact _6 10 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0;exact _9 11 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh8 ht0;rcases lt_or_ge (a/2) (1) with hh10|hh10;exact _13 2 bad f10 f15 f16 f18.2 f3.1 f4.2 f6.2 f9 hh10 hh6 hh8;exact _13 3 bad f10 f13 f15 f16 f22 f3.2 f6.2 f9 hh10 hh6 hh8;exact _3 2 f26 hh2;rcases f19 with f19|f19;exact _0 0 f19.1 f26;rcases lt_or_ge t (1) with hh7|hh7;rcases lt_or_ge ρ (1) with hh8|hh8;exact _4 0 f13 f19.1 f19.2 f6.1 hh2 hh7 hh8;exact _9 12 bad f10 f13 f16 f19.2 f5 f6.1 f9 hh2 hh7 hh8;rcases f22 with f22|f22|f22;exact _0 0 f22 f26;rcases lt_or_ge (ρ) (0) with ht0|ht0;exact _6 10 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0;exact _9 11 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh7 ht0;rcases lt_or_ge ρ (0) with hh9|hh9;exact _6 11 bad f10 f15 f16 f19.2 f22 f4.2 f9 hh2 hh9;rcases f17 with f17|f17|f17;exact _9 13 bad f10 f16 f17 f18.2 f5 f6.2 f9 hh2 hh7 hh9;rcases lt_or_ge a (2) with hh11|hh11;exact _9 14 bad f10 f16 f17 f18.2 f4.2 f6.2 f9 hh11 hh2 hh7;exact _6 12 bad f10 f16 f17 f19.2 f22 f4.2 f9 hh11 hh2;exact _9 15 bad f10 f17 f18.2 f22 f4.2 f6.2 f9 hh2 hh7 hh9;exact _0 3 f26 f8;exact _3 3 f26 f3.1 f4.2 hh4;rcases lt_or_ge ρ (-2) with hh6|hh6;exact _3 4 f26 f8 hh2 hh6;rcases lt_or_ge a (5) with hh8|hh8;rcases lt_or_ge ρ (-1) with hh9|hh9;exact _3 5 f8 hh2 hh8 hh9;rcases lt_or_ge t (1) with hh10|hh10;rcases lt_or_ge ρ (0) with hh11|hh11;exact _4 1 f13 f18.1 f6.1 f8 hh10 hh11 hh2;rcases f19 with f19|f19;exact _6 13 bad f10 f13 f15 f18.1 f19.1 f5 f7 f9 hh11;rcases lt_or_ge ρ (1) with hh13|hh13;exact _4 2 f13 f19.1 f19.2 f6.1 hh10 hh13 hh2;exact _9 16 bad f10 f13 f16 f19.2 f5 f6.1 f9 hh10 hh13 hh2;rcases f19 with f19|f19;exact _9 17 bad f10 f15 f19.1 f19.2 f4.2 f6.2 f9 hh10 hh2 hh9;rcases f22 with f22|f22|f22;exact _0 1 f19.1 f22;rcases lt_or_ge (ρ) (0) with ht0|ht0;exact _6 10 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0;exact _9 11 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh10 ht0;rcases lt_or_ge ρ (0) with hh13|hh13;exact _6 14 bad f10 f15 f16 f19.2 f22 f4.2 f9 hh13 hh2;rcases f17 with f17|f17|f17;exact _9 18 bad f10 f16 f17 f18.2 f5 f6.2 f9 hh10 hh13 hh2;rcases lt_or_ge a (2) with hh15|hh15;exact _9 19 bad f10 f16 f17 f18.2 f4.2 f6.2 f9 hh10 hh15 hh2;exact _6 12 bad f10 f16 f17 f19.2 f22 f4.2 f9 hh15 hh2;exact _9 20 bad f10 f17 f18.2 f22 f4.2 f6.2 f9 hh10 hh13 hh2;rcases f22 with f22|f22|f22;exact _6 15 bad f10 f13 f15 f18.1 f22 f4.2 f9 hh6 hh8;exact _6 16 bad f10 f13 f15 f16 f18.1 f22 f4.2 f9 hh8;exact _6 17 bad f10 f15 f16 f18.1 f22 f4.2 f9 hh2 hh8;exact _6 18 bad f10 f15 f16 f18.1 f21 f25 f26 f4.2 f9
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh5|hh5;exact _5 2 f21 f3.2 f4.1 hh4 hh5;rcases f22 with f22|f22|f22;exact _6 19 bad f10 f13 f15 f18.1 f21 f22 f4.2 f9 hh5;exact _9 21 bad f10 f13 f15 f16 f18.1 f22 f3.2 f4.2 f9 hh4;exact _9 22 bad f10 f15 f16 f18.1 f22 f3.2 f4.1 f9 hh4 hh5
 ·exact _6 20 bad f10 f14 f15 f16 f18.1 f25.1 f5 f7 f9
private theorem rowOne68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0 ≤ 338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear * - pol;omega
 have f25 : 0 ≤ -a∧0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0)∨0 ≤ a-1∧0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1∧0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19;exact _9 23 bad f10 f13 f14 f15 f18.1 f19.1 f25.1 f25.2 f5 f9;rcases f20 with f20|f20|f20|f20;exact _0 1 f19.1 f20;rcases lt_or_ge ρ (1) with hh4|hh4;exact _3 6 f14 f19.1 f25.1 hh4;exact _9 24 bad f10 f13 f16 f19.2 f20 f25.2 f5 f7 f9 hh4;exact _9 25 bad f10 f13 f15 f19.1 f19.2 f20 f25.1 f25.2 f5 f9;exact _9 26 bad f10 f13 f15 f19.1 f19.2 f20 f25.2 f5 f7 f9
 ·rcases f23 with f23|f23
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh3|hh3;exact _3 7 f23 f25.1 hh3;rcases f19 with f19|f19;rcases lt_or_ge (a/2) (2) with hh6|hh6;exact _13 4 bad f10 f13 f15 f18.1 f19.1 f26 f3.1 f4.2 f9 hh3 hh6;exact _13 5 bad f10 f13 f15 f18.1 f19.1 f23 f26 f3.2 f4.2 f9 hh6;rcases f20 with f20|f20|f20|f20;exact _0 1 f19.1 f20;exact _9 27 bad f10 f15 f16 f19.2 f20 f25.1 f25.2.2 f5 f9 hh3;exact _9 28 bad f10 f13 f15 f19.1 f19.2 f20 f26 f4.2 f5 f9;exact _9 29 bad f10 f13 f15 f19.1 f19.2 f20 f26 f4.1 f5 f9
  ·clear * - dv ha hy f0 f2 f3 f4 f5 f7 f9 f10 f13 f14 f15 f16 f18 f19 f20 f26 bad f25 f23;unfold excess65 at *;omega
private theorem rowOne68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0 ≤ 338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ∨0 ≤ τ-3∨0 ≤ (excess65 1 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1∧0 ≤ -(a-1):=by clear * - sim;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081):=by clear * - bad64;omega
 rcases f19 with f19|f19;exact _6 21 bad f10 f13 f14 f15 f18.1 f19.1 f21.2 f4.2 f9;rcases lt_or_ge ρ (1) with hh1|hh1;exact _3 8 f14 f19.1 f21.2 hh1;rcases f17 with f17|f17|f17;exact _6 22 bad f10 f13 f16 f17 f19.2 f21.1 f5 f9 hh1;rcases lt_or_ge ρ (2) with hh3|hh3;exact _3 9 f14 f17 f21.2 hh3;exact _6 23 bad f10 f13 f14 f16 f19.2 f4.2 f5 f9 hh3;exact _6 24 bad f10 f13 f14 f17 f19.1 f19.2 f4.2 f9 hh1
private theorem rowOne68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0 ≤ 338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2)∧0 ≤ 1-(τ)+2*(τ/2):=by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ∨0 ≤ τ-3∨0 ≤ (excess65 1 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y∧0 ≤ 1-y:=by clear * - yl yh;omega
 have f19 : 0 ≤ -τ∨0 ≤ -y:=by clear * - yu;omega
 have f20 : 0 ≤ τ-1∨0 ≤ -(a%2)∨0 ≤ (8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f23 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-1∨0 ≤ -(a%2)∨0 ≤ -ρ-2∧0 ≤ 3*a-8*τ:=by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1∨0 ≤ τ-1∨0 ≤ -a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(338289*((8*a+20*ρ-8*τ))+1331770*(H)-38082*(a)+17048*(y)-1411608*(τ)+1954081*((excess65 1 τ))+31942*(i)+98022*(m)-972057*((a%2))+0):=by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases lt_or_ge a (1) with hh2|hh2;rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4;rcases lt_or_ge τ (1) with hh5|hh5;exact _2 0 f18.1 f21 f7 hh4 hh5;rcases lt_or_ge ρ (1) with hh6|hh6;exact _3 10 f14 hh2 hh5 hh6;rcases f17 with f17|f17|f17;exact _6 25 bad f10 f13 f16 f17 f18.1 f5 f7 f9 hh6;rcases lt_or_ge (ρ/2) (1) with hh9|hh9;exact _2 1 f12.2 f14 f17 hh2 hh9;exact _20 1 bad f10 f12.1 f13 f14 f16 f21 f5 f9 hh2 hh9;exact _27 0 bad f10 f13 f14 f17 f21 f5 f9 hh2 hh6;rcases f19 with f19|f19;exact _6 26 bad f10 f13 f14 f15 f19 f21 f5 f9 hh2;exact _6 27 bad f10 f13 f14 f15 f19 f5 f9 hh2 hh4;rcases lt_or_ge t (1) with hh3|hh3;exact _2 2 f13 f18.1 f6.1 hh2 hh3;rcases f29 with f29|f29|f29;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh5|hh5;exact _3 11 f29 hh5;rcases f19 with f19|f19;exact _6 28 bad f10 f13 f15 f18.2 f19 f21 f4.2 f9 hh5;rcases f30 with f30|f30|f30;rcases lt_or_ge a (2) with hh8|hh8;exact _9 30 bad f10 f15 f16 f19 f4.2 f6.2 f9 hh3 hh5 hh8;exact _6 29 bad f10 f15 f16 f18.1 f30 f4.2 f9 hh5 hh8;exact _9 31 bad f10 f13 f15 f19 f30 f4.2 f6.2 f9 hh3 hh5;exact _14 0 bad f10 f13 f15 f19 f30 f4.2 f6.2 f9 hh3 hh5;rcases f19 with f19|f19;exact _0 0 f19 f29;rcases f30 with f30|f30|f30;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7;exact _2 3 f19 f21 hh2 hh7;rcases lt_or_ge a (2) with hh8|hh8;exact _9 30 bad f10 f15 f16 f19 f4.2 f6.2 f9 hh3 hh7 hh8;exact _6 29 bad f10 f15 f16 f18.1 f30 f4.2 f9 hh7 hh8;exact _14 1 bad f10 f13 f15 f19 f29 f30 f4.2 f6.2 f9 hh3;exact _6 30 bad f10 f13 f15 f19 f29 f30 f4.1 f5 f9;exact _0 4 f29 hh2
 ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2;exact _14 2 bad f10 f12.2 f14 f15 f16 f18.1 f21 f4.2 f9 hh2;rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh3|hh3;rcases lt_or_ge τ (1) with hh4|hh4;exact _2 4 f14 f18.1 f7 hh3 hh4;rcases lt_or_ge (ρ/2) (1) with hh5|hh5;rcases f19 with f19|f19;exact _0 4 f19 hh4;rcases lt_or_ge (τ/2) (1) with hh7|hh7;rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh8|hh8;exact _5 3 f11.2 f14 f18.1 f7 hh7 hh8;rcases lt_or_ge (a/2) (1) with hh9|hh9;rcases f23 with f23|f23|f23|f23;exact _0 4 f23 hh4;rcases lt_or_ge ρ (1) with hh11|hh11;exact _4 3 f18.1 f23 f3.1 f4.2 hh11 hh3 hh9;exact _6 31 bad f10 f13 f16 f19 f5 f7 f9 hh11 hh8;exact _14 3 bad f10 f13 f15 f19 f23 f3.1 f9 hh4 hh8 hh9;exact _15 0 bad f10 f14 f15 f16 f18.1 f21 f23.1 f4.2 f9;exact _14 4 bad f10 f14 f15 f16 f18.1 f21 f3.2 f4.1 f9 hh9;rcases f17 with f17|f17|f17;exact _1 0 f11.1 f17 hh7;rcases lt_or_ge t (1) with hh9|hh9;exact _16 0 f12.2 f17 f18.1 f21 f6.1 hh5 hh9;rcases lt_or_ge (ρ) (1) with split73x0|split73x0;exact _15 1 bad f10 f14 f16 f17 f18.1 f21 f4.2 f9 split73x0;exact _14 5 bad f10 f14 f16 f19 f21 f4.2 f6.2 f9 hh9 split73x0;exact _14 6 bad f10 f11.1 f13 f14 f17 f18.1 f21 f5 f9 hh7;exact _14 7 bad f10 f12.1 f13 f16 f18.1 f21 f5 f7 f9 hh5;rcases f19 with f19|f19;exact _15 2 bad f10 f13 f14 f15 f19 f21 f5 f9 hh3;rcases f20 with f20|f20|f20;exact _15 3 bad f10 f13 f15 f19 f20 f21 f4.2 f9 hh3;exact _15 4 bad f10 f13 f15 f19 f20 f21 f5 f9 hh3;rcases lt_or_ge t (1) with hh6|hh6;exact _14 8 bad f10 f13 f15 f18.1 f20 f5 f6.1 f9 hh3 hh6;exact _13 6 bad f10 f12.1 f15 f19 f21 f4.2 f6.2 f9 hh2 hh3 hh6
theorem certOne68 {j:ℕ} (lev:True) :
 CheckTape68 ⟨338289,1331770,-38082,17048,-1411608,1954081,0⟩ corrected65 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowOne68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowOne68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowOne68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaTapeOne70
section ProofsBetaTapeLater70
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowLater68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0 ≤ 262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ∨0 ≤ τ-5∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-a∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f27 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f28 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)∧0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f29 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f32 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f33 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f34 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)+t∨0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f37 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ ((a+y+ρ-2*τ+t)/2)∨0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+6401377):=by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·exact _0 0 f20.1 f22
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact _1 1 f11.2 f22 hh2
   ·rcases lt_or_ge (ρ/2) (0) with hh3|hh3
    ·rcases f21 with f21|f21|f21|f21;exact _0 0 f21 f22;exact _13 7 bad f10 f11.1 f12.2 f14 f15 f19.2 f21 f4.2 f9 hh2 hh3;exact _14 9 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh2;exact _14 10 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh2
    ·rcases f23 with f23|f23|f23
     ·exact _1 2 f11.1 f23 hh2
     ·rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge (a) (3) with split73x0|split73x0;exact _2 5 f11.1 f23 hh2 ht0 split73x0;exact _14 11 bad f10 f12.1 f13 f16 f19.2 f23 f4.2 f9 hh3 split73x0;exact _15 5 bad f10 f13 f16 f19.2 f23 f4.2 f5 f9 ht0
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh5|hh5
      ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37;exact _1 2 f11.1 f37 hh2;exact _2 6 f13 f20.2 f37 f6.1 f7;exact _3 12 f14 f22 f37 f7;exact _2 7 f14 f20.1 f20.2 f37 f7;exact _4 4 f11.1 f13 f19.2 f37 f6.1 f7 hh2;exact _4 5 f13 f14 f20.1 f20.2 f37 f6.1 f7;exact _1 3 f29.2 f37 hh5;rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36;exact _1 2 f11.1 f36 hh2;exact _2 6 f13 f20.2 f36 f6.1 f7;exact _3 12 f14 f22 f36 f7;exact _2 7 f14 f20.1 f20.2 f36 f7;exact _4 4 f11.1 f13 f19.2 f36 f6.1 f7 hh2;exact _4 5 f13 f14 f20.1 f20.2 f36 f6.1 f7;exact _16 1 f27.2 f36 f37 hh5;rcases lt_or_ge ρ (1) with hh8|hh8;exact _22 0 f14 f20.2 f23 f36 f37 f6.1 hh5 hh8;rcases f17 with f17|f17|f17;rcases lt_or_ge (τ/2) (2) with split73x0|split73x0;exact _15 6 f11.2 f13 f20.2 f36 f37 f6.1 f7 hh5 hh8 split73x0;exact _1 4 f11.1 f17 split73x0;rcases lt_or_ge (τ/2) (3) with hh10|hh10;exact _1 5 f11.2 f17 hh10;rcases lt_or_ge ρ (2) with hh11|hh11;exact _14 12 bad f10 f11.1 f14 f16 f19.2 f23 f4.2 f9 hh10 hh11;rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh12|hh12;exact _7 0 bad f10 f13 f14 f16 f20.2 f23 f36 f37 f5 f6.1 f9 hh12;exact _7 1 bad f10 f13 f16 f19.2 f27.1 f29.1 f4.2 f5 f6.2 f9 hh11 hh12;exact _15 7 bad f10 f13 f14 f17 f19.2 f23 f5 f9 hh8
      ·have parity71 : 0 ≤ a - 2*(a / 2) - a % 2∧0 ≤ -(a - 2*(a / 2) - a % 2):=by omega
       rcases lt_or_ge (a/2) (1) with ht0|ht0;exact _24 0 bad f10 f11.1 f12.1 f15 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh2 hh3 hh5 ht0 parity71.2;exact _18 0 bad f10 f12.1 f13 f16 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh3 hh5 ht0 parity71.1
 ·rcases f20 with f20|f20
  ·exact _15 8 bad f10 f13 f15 f20.1 f20.2 f22 f4.2 f5 f9
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact _1 1 f11.2 f20.1 hh2
   ·rcases f23 with f23|f23|f23
    ·exact _1 2 f11.1 f23 hh2
    ·rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge (a) (3) with split73x0|split73x0;exact _2 5 f11.1 f23 hh2 ht0 split73x0;exact _15 9 bad f10 f13 f15 f16 f19.2 f23 f4.2 f9 split73x0;exact _15 5 bad f10 f13 f16 f19.2 f23 f4.2 f5 f9 ht0
    ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh4|hh4
     ·exact _16 2 f11.1 f13 f14 f20.2 f6.1 f7 hh2 hh4
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·exact _13 8 bad f10 f11.1 f12.2 f15 f19.2 f22 f23 f4.2 f9 hh2 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh6|hh6
       ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
        ·exact _1 2 f11.1 f37 hh2
        ·exact _2 6 f13 f20.2 f37 f6.1 f7
        ·exact _20 2 bad f10 f15 f19.2 f20.1 f22 f37 f4.2 f6.2 f9 hh4
        ·exact _2 7 f14 f20.1 f20.2 f37 f7
        ·exact _14 13 bad f10 f13 f15 f19.2 f20.1 f37 f4.2 f6.1 f9 hh4
        ·exact _5 4 f37 hh4
        ·exact _1 3 f29.2 f37 hh6
        ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
         ·exact _0 1 f20.1 f36
         ·exact _2 6 f13 f20.2 f36 f6.1 f7
         ·exact _7 2 bad f10 f15 f20.2 f22 f27.2 f36 f37 f4.2 f6.2 f9 hh4 hh6
         ·exact _2 7 f14 f20.1 f20.2 f36 f7
         ·clear * - bad f0 f1 f10 f13 f15 f19 f27 f28 f33 f34 f36 f37 f4 f6 f9 hh4 hh6;omega
         ·exact _5 4 f36 hh4
         ·exact _16 1 f27.2 f36 f37 hh6
         ·rcases lt_or_ge τ (3) with hh9|hh9;exact _16 3 f20.2 f36 f37 hh4 hh6 hh9;rcases lt_or_ge (τ/2) (2) with hh10|hh10;exact _1 6 f11.2 hh10 hh9;rcases f17 with f17|f17|f17;exact _1 4 f11.1 f17 hh10;rcases lt_or_ge (τ/2) (3) with hh12|hh12;exact _1 5 f11.2 f17 hh12;rcases lt_or_ge ρ (2) with hh13|hh13;exact _20 3 bad f10 f11.1 f16 f19.2 f22 f23 f4.2 f9 hh12 hh13;rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh14|hh14;exact _7 0 bad f10 f13 f14 f16 f20.2 f23 f36 f37 f5 f6.1 f9 hh14;exact _7 1 bad f10 f13 f16 f19.2 f27.1 f29.1 f4.2 f5 f6.2 f9 hh13 hh14;exact _15 10 bad f10 f13 f17 f19.2 f23 f4.2 f5 f9 hh9
       ·have parity71 : 0 ≤ a - 2*(a / 2) - a % 2∧0 ≤ -(a - 2*(a / 2) - a % 2):=by omega
        rcases lt_or_ge (a/2) (1) with ht0|ht0;exact _24 0 bad f10 f11.1 f12.1 f15 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh2 hh5 hh6 ht0 parity71.2;exact _18 0 bad f10 f12.1 f13 f16 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh5 hh6 ht0 parity71.1
private theorem rowLater68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0 ≤ 262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ∨0 ≤ τ-5∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ∨0 ≤ τ-9∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f22 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+11:=by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7∨0 ≤ H-a-1∧0 ≤ τ-1:=by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2)∧0 ≤ -(t-2*(t/2)):=by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)∧0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)+t∨0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f43 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ ((a+y+ρ-2*τ+t)/2)∨0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+3077416):=by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh1|hh1
 ·exact _2 8 f13 f19.1 f6.1 f7 hh1
 ·rcases f20 with f20|f20
  ·rcases f26 with f26|f26;rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh5|hh5;exact _3 0 f26 hh5;rcases lt_or_ge ρ (0) with hh6|hh6;rcases lt_or_ge (a/2) (1) with hh7|hh7;exact _5 5 f3.1 f4.2 f8 hh5 hh6 hh7;rcases lt_or_ge t (1) with hh8|hh8;exact _4 6 f13 f19.1 f3.2 f4.1 f6.1 hh7 hh8;rcases lt_or_ge (t/2) (1) with hh9|hh9;exact _1 7 f32.2 hh8 hh9;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh10|hh10;exact _7 3 bad f10 f15 f19.1 f20.1 f31.2 f32.1 f4.2 f6.2 f9 hh10 hh5 hh9;rcases lt_or_ge (t/2) (2) with hh11|hh11;exact _7 4 bad f10 f13 f15 f20.2 f31.1 f32.2 f4.2 f6.1 f8 f9 hh10 hh11;rcases f22 with f22|f22;exact _0 0 f20.1 f22;rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh13|hh13;exact _13 9 bad f10 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh11 hh13;rcases lt_or_ge ρ (-3) with hh14|hh14;rcases lt_or_ge (a/2) (5) with hh15|hh15;exact _5 6 f3.1 f4.2 f8 hh13 hh14 hh15;rcases lt_or_ge t (5) with hh16|hh16;exact _4 7 f13 f19.1 f3.2 f4.1 f6.1 hh15 hh16;rcases lt_or_ge (t/2) (3) with hh17|hh17;exact _1 8 f32.2 hh16 hh17;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh19|hh19;exact _13 10 bad f10 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh17 hh19;rcases lt_or_ge (t/2) (4) with hh20|hh20;exact _13 11 bad f10 f13 f15 f20.1 f20.2 f32.2 f4.2 f6.1 f9 hh19 hh20;exact _13 12 bad f10 f13 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh20;exact _13 13 bad f10 f15 f20.1 f20.2 f32.1 f4.2 f6.2 f9 hh11 hh13 hh14;exact _14 14 bad f10 f13 f15 f20.1 f20.2 f5 f6.2 f9 hh1 hh6;exact _0 0 f20.1 f26.2
  ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
   ·exact _1 1 f11.2 f20.1 hh4
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (6) with hh5|hh5
    ·exact _5 7 f11.1 f14 f20.2 f7 hh4 hh5
    ·rcases f21 with f21|f21|f21|f21
     ·exact _1 2 f11.1 f21 hh4
     ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh7|hh7
      ·exact _16 4 f11.1 f13 f19.2 f6.1 f7 hh4 hh5 hh7
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
       ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
        ·exact _1 2 f11.1 f43 hh4
        ·exact _0 5 f43 hh1
        ·exact _20 4 bad f10 f14 f15 f19.2 f20.1 f43 f5 f6.2 f9 hh7
        ·exact _3 13 f43 hh5
        ·exact _14 15 bad f10 f13 f15 f19.2 f20.1 f4.2 f43 f6.1 f9 hh7
        ·exact _5 4 f43 hh7
        ·exact _1 3 f35.2 f43 hh8
        ·rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42
         ·exact _0 1 f20.1 f42
         ·exact _0 5 f42 hh1
         ·exact _7 5 bad f10 f14 f15 f20.2 f33.2 f42 f43 f5 f6.2 f9 hh7 hh8
         ·exact _3 13 f42 hh5
         ·clear * - bad f0 f1 f10 f13 f15 f19 f33 f34 f39 f4 f40 f42 f43 f6 f9 hh7 hh8;omega
         ·exact _5 4 f42 hh7
         ·exact _16 1 f33.2 f42 f43 hh8
         ·rcases lt_or_ge (τ/2) (2) with hh11|hh11;exact _22 1 f11.2 f20.2 f42 f43 hh1 hh11 hh5 hh8;rcases f17 with f17|f17|f17;exact _1 4 f11.1 f17 hh11;rcases lt_or_ge (τ/2) (3) with hh13|hh13;exact _1 5 f11.2 f17 hh13;rcases lt_or_ge ρ (2) with hh15|hh15;exact _14 16 bad f10 f11.1 f14 f16 f19.2 f21 f4.2 f9 hh13 hh15;rcases f26 with f26|f26;rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh18|hh18;exact _3 0 f26 hh18;rcases lt_or_ge a (1) with hh19|hh19;rcases lt_or_ge ρ (3) with hh20|hh20;exact _2 9 f11.1 hh13 hh18 hh19 hh20;rcases f18 with f18|f18|f18;exact _15 11 bad f10 f13 f16 f18 f19.2 f5 f7 f9 hh20;rcases lt_or_ge (τ/2) (5) with hh22|hh22;exact _1 9 f11.2 f18 hh22;rcases lt_or_ge (ρ) (4) with ht0|ht0;exact _2 10 f11.1 hh18 hh19 hh22 ht0;exact _15 12 bad f10 f13 f16 f19.2 f5 f9 hh18 hh19 ht0;exact _15 13 bad f10 f13 f18 f19.2 f21 f5 f9 hh18 hh20;rcases lt_or_ge t (1) with hh20|hh20;exact _2 11 f13 f20.2 f6.1 hh19 hh20;rcases lt_or_ge (t/2) (1) with hh21|hh21;exact _1 7 f32.2 hh20 hh21;exact _13 14 bad f10 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh15 hh18 hh21;exact _14 17 bad f10 f11.1 f14 f16 f19.2 f26.1 f5 f7 f9 hh13;exact _14 18 bad f10 f11.1 f13 f17 f19.2 f21 f4.2 f5 f9 hh11
       ·rcases lt_or_ge ρ (1) with hh9|hh9;rcases f26 with f26|f26;rcases lt_or_ge (a/2) (1) with hh11|hh11;exact _4 8 f11.1 f26 f3.1 f4.2 hh11 hh4 hh9;rcases lt_or_ge (t/2) (1) with hh12|hh12;exact _16 5 f13 f20.2 f3.2 f32.2 f4.1 f6.1 hh11 hh12;rcases lt_or_ge ρ (0) with hh13|hh13;exact _14 19 bad f10 f11.1 f15 f19.2 f21 f26 f4.2 f9 hh13 hh4;rcases lt_or_ge (τ/2) (2) with hh14|hh14;exact _11 0 bad f10 f11.2 f16 f19.2 f3.2 f32.1 f4.2 f6.2 f9 hh11 hh12 hh13 hh14;exact _11 1 bad f10 f11.1 f16 f19.2 f21 f33.1 f35.1 f4.2 f6.2 f9 hh14 hh8 hh9;exact _15 14 bad f10 f14 f15 f16 f19.2 f26.1 f5 f9 hh9;rcases lt_or_ge (a) (2) with split73x0|split73x0;exact _11 2 bad f10 f11.1 f15 f19.2 f33.1 f35.1 f4.2 f6.2 f9 hh4 hh8 hh9 split73x0;exact _7 6 bad f10 f13 f16 f19.2 f33.1 f35.1 f4.2 f6.2 f9 hh8 hh9 split73x0
     ·exact _14 20 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh4
     ·exact _14 21 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh4
private theorem rowLater68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0 ≤ 262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ∨0 ≤ τ-5∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26 : 0 ≤ -a∧0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0)∨0 ≤ a-1∧0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1∧0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2)∧0 ≤ -(t-2*(t/2)):=by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f26 with f26|f26;rcases f20 with f20|f20;exact _14 22 bad f10 f13 f14 f15 f20.1 f20.2 f26.1 f26.2 f5 f9;rcases lt_or_ge (t/2) (1) with hh4|hh4;exact _5 8 f13 f20.2 f36.2 f6.1 f7 hh4;exact _7 7 bad f10 f14 f15 f16 f19.2 f26.1 f26.2 f36.1 f5 f6.2 f9 hh4;rcases lt_or_ge (t/2) (1) with hh1|hh1;exact _5 9 f13 f19.1 f26.1 f36.2 f6.1 hh1;rcases f20 with f20|f20;rcases f22 with f22|f22;exact _0 0 f20.1 f22;rcases lt_or_ge (a/2) (2) with hh4|hh4;exact _11 3 bad f10 f15 f20.1 f20.2 f22 f27 f3.1 f36.1 f4.2 f6.2 f9 hh1 hh4;rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh5|hh5;exact _13 15 bad f10 f13 f15 f20.1 f20.2 f22 f27 f3.2 f9 hh4 hh5;exact _14 23 bad f10 f13 f15 f20.1 f20.2 f22 f27 f4.2 f9 hh5;rcases f21 with f21|f21|f21|f21;exact _0 1 f20.1 f21;rcases lt_or_ge ρ (1) with hh4|hh4;exact _14 24 bad f10 f14 f15 f19.2 f21 f27 f4.2 f5 f9 hh4;rcases f17 with f17|f17|f17;exact _7 8 bad f10 f16 f17 f19.2 f27 f36.1 f4.2 f5 f6.2 f9 hh1 hh4;exact _7 9 bad f10 f16 f17 f19.2 f21 f27 f36.1 f4.2 f5 f6.2 f9 hh1;exact _14 25 bad f10 f13 f17 f19.2 f21 f26.1 f26.2.2 f5 f9 hh4;exact _7 10 bad f10 f13 f15 f19.2 f20.1 f21 f27 f36.1 f4.2 f6.2 f9 hh1;exact _14 26 bad f10 f13 f15 f19.2 f20.1 f21 f27 f4.2 f5 f9
private theorem rowLater68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0 ≤ 262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1∧0 ≤ -(a-1):=by clear * - sim;omega
 have f25 : 0 ≤ t-2*(t/2)∧0 ≤ -(t-2*(t/2)):=by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))-4361081):=by clear * - bad64;omega
 rcases lt_or_ge ρ (1) with hh0|hh0
 ·exact _3 14 f14 f22.2 f8 hh0
 ·rcases f20 with f20|f20
  ·exact _15 15 bad f10 f13 f15 f20.1 f20.2 f22.1 f5 f9 hh0
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact _1 1 f11.2 f20.1 hh2
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·exact _5 10 f13 f20.2 f22.1 f25.2 f6.1 hh3
    ·rcases lt_or_ge ρ (2) with hh4|hh4
     ·exact _2 12 f11.1 f14 f22.2 hh2 hh4
     ·clear * - bad sim te tt0 hy d mh ht mn hn hh4 dv hh3 f20;unfold excess65 at *;omega
private theorem rowLater68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0 ≤ 262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ∨0 ≤ τ-5∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ∨0 ≤ τ-9∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - yl yh;omega
 have f20 : 0 ≤ -τ∨0 ≤ -y:=by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f24 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-1∨0 ≤ -(a%2)∨0 ≤ -ρ-2∧0 ≤ 3*a-8*τ:=by clear * - pos d;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)∧0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear * - ze;omega
 have f34 : 0 ≤ t-2*(t/2)∧0 ≤ -(t-2*(t/2)):=by clear * - te;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)∧0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f37 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)∧0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)+t∨0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ ((a+y+ρ-2*τ+t)/2)∨0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(262802*((8*a+20*ρ-8*τ))+1987511*(H)-89927*(a)-92988*(y)-1897525*(τ)+2371907*((excess65 2 τ))+31942*(i)+98022*(m)-972057*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh0|hh0
 ·exact _15 16 bad f10 f13 f14 f15 f19.1 f5 f7 f9 hh0
 ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (1) with hh1|hh1
  ·exact _4 9 f13 f14 f6.1 f7 f8 hh0 hh1
  ·rcases f22 with f22|f22
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (4) with hh3|hh3
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4;exact _5 11 f12.2 f19.1 f22 f8 hh3 hh4;rcases f20 with f20|f20;exact _13 16 bad f10 f12.1 f15 f19.1 f20 f5 f6.2 f9 hh1 hh3 hh4;rcases lt_or_ge a (1) with hh7|hh7;rcases lt_or_ge ρ (1) with hh9|hh9;exact _3 15 f20 hh0 hh7 hh9;exact _3 16 f19.1 f7 hh3 hh9;exact _2 13 f12.1 f19.1 hh3 hh4 hh7
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5;exact _13 17 bad f10 f11.2 f13 f15 f19.1 f5 f6.1 f9 hh3 hh4 hh5;rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh6|hh6;exact _5 12 f11.1 f19.1 f22 f7 hh5 hh6;rcases lt_or_ge τ (3) with hh7|hh7;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8;exact _5 13 f19.1 f33.2 hh6 hh7 hh8;exact _7 11 bad f10 f11.1 f13 f15 f33.1 f5 f6.1 f7 f9 hh4 hh5 hh8;rcases lt_or_ge (τ/2) (2) with hh8|hh8;exact _1 10 f11.2 hh7 hh8;rcases f17 with f17|f17|f17;exact _1 4 f11.1 f17 hh8;rcases lt_or_ge (τ/2) (3) with hh10|hh10;exact _1 5 f11.2 f17 hh10;rcases lt_or_ge ρ (3) with hh12|hh12;exact _16 6 f11.1 f13 f19.1 f22 f6.1 hh10 hh12 hh4;rcases lt_or_ge (τ/2) (4) with hh13|hh13;exact _13 18 bad f10 f11.2 f13 f16 f5 f6.1 f7 f9 hh12 hh13 hh4;rcases lt_or_ge ρ (4) with hh14|hh14;exact _16 7 f11.1 f13 f19.1 f22 f6.1 hh13 hh14 hh4;exact _14 27 bad f10 f13 f14 f16 f22 f5 f6.1 f9 hh14 hh4;exact _13 19 bad f10 f11.1 f13 f14 f17 f22 f5 f6.1 f9 hh4 hh8
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5;exact _1 7 f34.2 hh4 hh5;rcases lt_or_ge (8*a+20*ρ-8*τ) (2) with hh6|hh6;rcases lt_or_ge ρ (-1) with hh7|hh7;exact _2 14 f19.2 f22 f8 hh6 hh7;rcases f20 with f20|f20;rcases lt_or_ge a (3) with hh9|hh9;exact _13 20 bad f10 f14 f15 f19.2 f20 f34.1 f4.2 f6.2 f9 hh5 hh9;exact _3 17 f20 hh6 hh7 hh9;exact _13 21 bad f10 f15 f16 f20 f22 f34.1 f4.2 f6.2 f9 hh5 hh6;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7;exact _3 18 hh6 hh7;rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh8|hh8;rcases f20 with f20|f20;exact _13 22 bad f10 f15 f19.1 f20 f34.1 f4.2 f6.2 f9 hh5 hh7 hh8;rcases f31 with f31|f31|f31;rcases lt_or_ge H (2) with hh11|hh11;rcases lt_or_ge (a/2) (2) with hh12|hh12;rcases lt_or_ge (4*a+3*y+4*ρ+1) (13) with hh13|hh13;exact _13 23 bad f10 f15 f19.1 f31 f34.1 f4.2 f6.2 f9 hh11 hh13 hh5;rcases lt_or_ge (ρ/2) (0) with hh14|hh14;exact _14 28 bad f10 f12.2 f15 f19.1 f31 f4.2 f9 hh11 hh13 hh14;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh15|hh15;rcases lt_or_ge (τ/2) (2) with hh16|hh16;exact _4 10 f11.2 f19.1 f33.2 hh13 hh15 hh16;exact _7 12 bad f10 f11.1 f16 f20 f31 f34.1 f4.2 f6.2 f9 hh11 hh16 hh5;exact _18 1 bad f10 f12.1 f15 f20 f3.1 f33.1 f34.1 f4.2 f6.2 f9 hh12 hh14 hh15 hh5;exact _14 29 bad f10 f13 f15 f16 f19.1 f3.2 f31 f4.2 f9 hh12;rcases lt_or_ge (t) (3) with split73x0|split73x0;exact _14 30 bad f10 f15 f16 f20 f4.2 f6.1 f9 hh11 hh7 split73x0;exact _14 31 bad f10 f15 f16 f20 f31 f4.2 f6.2 f9 hh7 split73x0;exact _13 24 bad f10 f13 f15 f20 f31 f34.1 f4.2 f6.2 f9 hh5 hh8;exact _13 25 bad f10 f15 f20 f31 f34.1 f4.2 f6.2 f8 f9 hh5 hh8;rcases lt_or_ge (a+y+ρ-2*τ) (6) with hh9|hh9;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (3) with hh10|hh10;rcases f20 with f20|f20;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12;exact _5 14 f33.2 hh12 hh8;rcases lt_or_ge (t/2) (2) with hh13|hh13;exact _7 13 bad f10 f13 f15 f19.2 f33.1 f34.2 f4.2 f6.1 f8 f9 hh12 hh13;exact _7 14 bad f10 f15 f20 f22 f33.2 f34.1 f4.2 f6.2 f9 hh10 hh13 hh7;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12;exact _5 14 f33.2 hh12 hh8;rcases f31 with f31|f31|f31;exact _12 0 bad f10 f13 f15 f20 f31 f33.1 f4.2 f8 f9 hh12;exact _20 5 bad f10 f13 f15 f20 f22 f31 f33.1 f4.2 f9 hh12;exact _20 6 bad f10 f13 f15 f20 f31 f33.1 f4.2 f8 f9 hh12;exact _5 15 f33.1 hh10 hh9;rcases lt_or_ge t (5) with hh10|hh10;exact _12 1 bad f10 f13 f15 f19.2 f4.2 f6.1 f8 f9 hh10 hh9;rcases lt_or_ge (t/2) (3) with hh11|hh11;exact _1 8 f34.2 hh10 hh11;rcases f31 with f31|f31|f31;exact _12 2 bad f10 f15 f16 f19.2 f31 f4.2 f6.2 f9 hh10 hh9;exact _13 26 bad f10 f13 f15 f19.2 f22 f31 f34.1 f4.2 f6.2 f9 hh11;exact _13 27 bad f10 f13 f15 f19.2 f31 f34.1 f4.2 f6.2 f8 f9 hh11
   ·rcases f20 with f20|f20
    ·rcases lt_or_ge (a) (1) with ht0|ht0;exact _20 7 bad f10 f14 f15 f19.2 f20 f5 f6.2 f9 hh1 ht0;rcases lt_or_ge (ρ) (0) with ht0|ht0;exact _15 17 bad f10 f14 f15 f19.2 f22 f4.2 f5 f9 ht0;exact _12 3 bad f10 f13 f15 f19.2 f20 f5 f6.2 f9 hh1 ht0
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·exact _12 4 bad f10 f12.2 f14 f15 f20 f22 f4.2 f5 f9 hh4
     ·rcases lt_or_ge τ (1) with hh5|hh5
      ·exact _13 28 bad f10 f12.1 f13 f15 f20 f5 f6.2 f9 hh1 hh4 hh5
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·exact _1 7 f11.2 hh5 hh6
       ·rcases lt_or_ge (excess65 2 τ) (2) with hh7|hh7
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh8|hh8;exact _5 16 f11.1 f14 f19.1 f7 hh6 hh8;rcases lt_or_ge (ρ/2) (1) with hh9|hh9;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10;rcases lt_or_ge (τ/2) (2) with hh11|hh11;exact _4 11 f11.2 f19.1 f33.2 hh10 hh11 hh8;exact _3 19 f11.1 f16 hh11 hh7;rcases lt_or_ge t (1) with hh11|hh11;exact _15 18 f11.1 f12.2 f13 f33.1 f6.1 hh10 hh11 hh6 hh9;rcases lt_or_ge (t/2) (1) with hh12|hh12;exact _1 7 f34.2 hh11 hh12;rcases f24 with f24|f24|f24|f24;exact _0 4 f24 hh5;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh14|hh14;exact _3 11 f24 hh14;rcases lt_or_ge a (3) with hh15|hh15;exact _13 29 bad f10 f15 f16 f20 f34.1 f4.2 f6.2 f9 hh12 hh14 hh15;rcases lt_or_ge (a/2) (2) with hh16|hh16;rcases lt_or_ge (τ/2) (2) with hh17|hh17;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh18|hh18;exact _4 12 f11.2 f19.1 f33.2 hh14 hh15 hh17 hh18;exact _18 2 bad f10 f11.1 f15 f20 f3.1 f33.1 f34.1 f4.2 f6.2 f9 hh12 hh16 hh18 hh6;exact _3 19 f11.1 f16 hh17 hh7;exact _12 5 bad f10 f13 f15 f16 f20 f22 f3.2 f4.2 f9 hh16;exact _13 30 bad f10 f14 f15 f16 f20 f22 f24 f34.1 f6.2 f9 hh12;exact _15 19 bad f10 f14 f15 f20 f22 f24.1 f4.2 f9 hh5;exact _12 6 bad f10 f12.1 f13 f16 f20 f5 f7 f9 hh7 hh9
        ·rcases lt_or_ge τ (3) with hh8|hh8
         ·exact _15 20 bad f10 f13 f20 f22 f4.2 f5 f9 hh7 hh8
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·exact _1 10 f11.2 hh8 hh9
          ·rcases f17 with f17|f17|f17
           ·exact _1 4 f11.1 f17 hh9
           ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
            ·exact _1 5 f11.2 f17 hh11
            ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (11) with hh12|hh12
             ·exact _5 17 f11.1 f14 f19.1 f7 hh11 hh12
             ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (15) with hh13|hh13
              ·exact _16 8 f11.1 f13 f20 f6.1 f7 hh11 hh12 hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (-4) with hh14|hh14
               ·rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44
                ·exact _0 6 f17 f44
                ·exact _2 15 f13 f19.1 f44 f6.1 f7
                ·exact _4 13 f17 f35.2 f44 hh12 hh13 hh14
                ·exact _3 20 f44 hh12
                ·clear * - bad f0 f1 f10 f13 f35 f4 f41 f42 f44 f5 f6 f9 hh13 hh14 hh7;omega
                ·exact _5 18 f44 hh13
                ·exact _4 14 f35.2 f44 hh14
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh16|hh16
                 ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45
                  ·exact _0 6 f17 f45
                  ·exact _2 15 f13 f19.1 f45 f6.1 f7
                  ·exact _4 15 f17 f44 f45 hh12 hh13 hh14
                  ·exact _3 20 f45 hh12
                  ·clear * - bad f0 f1 f10 f13 f4 f41 f42 f44 f45 f5 f6 f9 hh13 hh14 hh7;omega
                  ·exact _5 18 f45 hh13
                  ·exact _0 7 f45 hh14
                  ·rcases f18 with f18|f18|f18;exact _22 2 f13 f18 f19.1 f22 f44 f45 f6.1 f7 hh16;rcases lt_or_ge (τ/2) (5) with hh19|hh19;exact _1 9 f11.2 f18 hh19;rcases lt_or_ge (ρ) (4) with ht0|ht0;exact _12 7 bad f10 f11.1 f14 f16 f20 f22 f4.2 f9 hh19 ht0;exact _12 8 bad f10 f11.1 f13 f16 f20 f22 f5 f9 hh19 ht0;exact _13 31 bad f10 f13 f18 f22 f4.2 f44 f5 f6.2 f9 hh13 hh14
                 ·exact _1 11 f37.1 hh14 hh16
               ·rcases lt_or_ge (a/2) (1) with hh15|hh15;rcases lt_or_ge (t/2) (1) with hh16|hh16;exact _11 4 bad f10 f11.1 f13 f16 f20 f34.2 f35.1 f5 f6.1 f9 hh11 hh14 hh16;exact _11 5 bad f10 f11.1 f14 f16 f20 f3.1 f34.1 f4.2 f6.2 f9 hh11 hh15 hh16;exact _8 0 bad f10 f11.1 f13 f16 f20 f22 f3.2 f4.2 f9 hh11 hh15
           ·exact _12 9 bad f10 f11.1 f13 f17 f20 f22 f4.2 f5 f9 hh9
theorem certLater68 {j:ℕ} (lev:2≤j) :
 CheckTape68 ⟨262802,1987511,-89927,-92988,-1897525,2371907,0⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowLater68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowLater68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowLater68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaTapeLater70
section ProofsBetaTapeFirst70
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowFirst68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0 ≤ 357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+6401377:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear * - hp;omega
 have f22 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+13:=by clear * - pol;omega
 have f23 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-a∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear * - pol;omega
 have f25 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f27 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f28 : 0 ≤ φ+1:=by clear * - floor0;omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f37 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f40 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ φ+(a+y+ρ-2*τ)+1∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+6401377):=by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·exact _0 0 f20.1 f22
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact _1 1 f11.2 f22 hh2
   ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
    ·exact _0 1 f22 f37
    ·exact _2 6 f13 f20.2 f37 f6.1 f7
    ·exact _3 12 f14 f22 f37 f7
    ·exact _2 7 f14 f20.1 f20.2 f37 f7
    ·exact _4 4 f11.1 f13 f19.2 f37 f6.1 f7 hh2
    ·exact _4 5 f13 f14 f20.1 f20.2 f37 f6.1 f7
    ·rcases f21 with f21|f21|f21|f21;exact _0 0 f21 f22;exact _7 15 bad f10 f11.1 f15 f19.2 f21 f25.2 f27 f37 f4.2 f7 f9 hh2;exact _12 10 bad f10 f13 f15 f20.1 f20.2 f21 f28 f4.2 f5 f9;exact _12 11 bad f10 f13 f15 f20.1 f20.2 f21 f28 f5 f7 f9
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·rcases f21 with f21|f21|f21|f21;exact _1 2 f11.1 f21 hh2;exact _7 16 bad f10 f12.2 f14 f15 f20.1 f20.2 f21 f27 f37 f4.2 f9 hh4;exact _8 1 bad f10 f13 f15 f20.1 f20.2 f21 f27 f37 f4.2 f5 f9;exact _8 2 bad f10 f13 f15 f20.1 f20.2 f21 f27 f37 f5 f7 f9
     ·rcases f23 with f23|f23|f23
      ·exact _1 2 f11.1 f23 hh2
      ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f19 f21 f25 f27 f28 f34 f35 f36 f40 bad f22 f20 hh2 f37 hh4 f23;unfold excess65 at *;omega
      ·rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40;exact _0 1 f22 f40;exact _2 6 f13 f20.2 f40 f6.1 f7;exact _3 12 f14 f22 f40 f7;exact _2 7 f14 f20.1 f20.2 f40 f7;exact _4 4 f11.1 f13 f19.2 f40 f6.1 f7 hh2;exact _4 5 f13 f14 f20.1 f20.2 f40 f6.1 f7;exact _11 6 bad f10 f11.1 f12.1 f13 f15 f19.2 f27 f37 f4.2 f40 f9 hh2 hh4;exact _8 3 bad f10 f12.1 f14 f15 f16 f19.2 f23 f40 f5 f9 hh4;rcases lt_or_ge φ (1) with hh7|hh7;exact _7 17 bad f10 f11.1 f13 f15 f19.2 f23 f4.2 f40 f6.1 f9 hh2 hh7;rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge ((a+y + ρ - 2*τ)/2) (-1) with ht1|ht1;exact _7 18 bad f10 f14 f16 f20.2 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1;rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge ((a+y + ρ - 2*τ)/2) (-1) with ht1|ht1;exact _7 18 bad f10 f14 f16 f20.2 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1;exact _7 19 bad f10 f12.1 f15 f16 f19.2 f23 f25.1 f5 f9 hh4 hh7 ht1;exact _8 4 bad f10 f13 f14 f16 f20.2 f23 f40 f5 f6.1 f9 ht0;exact _8 4 bad f10 f13 f14 f16 f20.2 f23 f40 f5 f6.1 f9 ht0
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh1|hh1
  ·rcases f20 with f20|f20
   ·exact _8 5 bad f10 f13 f14 f15 f19.1 f20.1 f25.2 f28 f5 f9 hh1
   ·rcases f23 with f23|f23|f23
    ·exact _0 1 f20.1 f23
    ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f19 f21 f25 f27 f28 f34 f35 f36 f37 f40 bad f22 hh1 f20 f23;unfold excess65 at *;omega
    ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37;exact _0 1 f20.1 f37;exact _2 6 f13 f20.2 f37 f6.1 f7;exact _3 12 f14 f20.1 f37 f7;exact _2 7 f14 f20.1 f20.2 f37 f7;exact _5 19 f13 f19.2 f20.1 f37 f6.1 f7;exact _4 5 f13 f14 f20.1 f20.2 f37 f6.1 f7;exact _5 20 f25.2 f37 hh1;rcases lt_or_ge (τ/2) (1) with hh5|hh5;exact _1 1 f11.2 f20.1 hh5;rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40;exact _0 1 f20.1 f40;exact _2 6 f13 f20.2 f40 f6.1 f7;exact _3 12 f14 f20.1 f40 f7;exact _2 7 f14 f20.1 f20.2 f40 f7;exact _4 4 f11.1 f13 f19.2 f40 f6.1 f7 hh5;exact _4 5 f13 f14 f20.1 f20.2 f40 f6.1 f7;exact _5 21 f37 f40 hh1;rcases lt_or_ge (ρ) (0) with split73x0|split73x0;exact _8 6 bad f10 f16 f20.2 f22 f23 f28 f37 f4.2 f9 hh1 split73x0;exact _12 12 bad f10 f15 f16 f19.2 f23 f4.1 f40 f5 f9 split73x0;rcases lt_or_ge φ (1) with hh8|hh8;exact _11 7 bad f10 f11.1 f13 f15 f19.2 f37 f40 f5 f6.1 f9 hh1 hh5 hh8;rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge ((a+y + ρ - 2*τ)/2) (-1) with ht1|ht1;exact _7 20 bad f10 f16 f20.2 f22 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1;exact _7 21 bad f10 f11.1 f13 f15 f19.2 f23 f25.1 f4.2 f9 hh5 hh8 ht1;rcases lt_or_ge (ρ) (1) with ht0|ht0;rcases lt_or_ge ((a+y + ρ - 2*τ)/2) (-1) with ht1|ht1;exact _7 20 bad f10 f16 f20.2 f22 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1;exact _7 21 bad f10 f11.1 f13 f15 f19.2 f23 f25.1 f4.2 f9 hh5 hh8 ht1;exact _8 7 bad f10 f13 f16 f20.2 f23 f40 f5 f6.1 f7 f9 ht0
  ·rcases lt_or_ge (a%2) (1) with hh2|hh2;rcases lt_or_ge (a) (6) with split73x0|split73x0;exact _8 8 bad f10 f13 f15 f16 f19.2 f22 f27 f9 hh1 hh2 split73x0;exact _8 9 bad f10 f13 f15 f16 f22 f25.2 f27 f9 hh1 hh2 split73x0;rcases lt_or_ge (t+4*τ-y) (0) with hh3|hh3;exact _4 16 f13 f19.2 f5 f6.1 f8 hh2 hh3;rcases lt_or_ge t (1) with hh4|hh4;exact _7 22 bad f10 f13 f14 f15 f25.1 f27 f4.2 f5 f6.1 f9 hh1 hh4;rcases f20 with f20|f20;exact _8 10 bad f10 f13 f15 f20.1 f20.2 f22 f28 f4.2 f6.2 f9 hh4;rcases f21 with f21|f21|f21|f21;exact _0 1 f20.1 f21;exact _7 23 bad f10 f15 f19.2 f20.1 f21 f25.1 f27 f4.2 f6.2 f9 hh1 hh4;exact _12 10 bad f10 f13 f15 f20.1 f20.2 f21 f28 f4.2 f5 f9;exact _12 13 bad f10 f13 f15 f20.1 f20.2 f21 f28 f4.1 f5 f9
private theorem rowFirst68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0 ≤ 357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+3077416:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H+1:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ∨0 ≤ τ-5∨0 ≤ (excess65 2 τ)-τ:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear * - hp;omega
 have f23 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)-a∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7∨0 ≤ H-a-1∧0 ≤ τ-1:=by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3)∨0 ≤ (-5)-(8*a+20*ρ-8*τ)∨0 ≤ τ-(1)∨0 ≤ (-1)-τ∨0 ≤ a-(8)∨0 ≤ (6)-a∨0 ≤ H-5:=by clear * - first;omega
 have f31 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f32 : 0 ≤ (t)-2*(t/2)∧0 ≤ 1-(t)+2*(t/2):=by omega
 have f33 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f34 : 0 ≤ φ+1:=by clear * - floor0;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)∧0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)∧0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f38 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)∧0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1)∧0 ≤ -((3*a+1)-(3*a+1)):=by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f43 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f44 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)+t∨0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ φ+(a+y+ρ-2*τ)∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f46 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ φ+(a+y+ρ-2*τ)+1∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+3077416):=by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·exact _2 8 f13 f19.1 f6.1 f7 hh0
 ·rcases f26 with f26|f26
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
   ·exact _3 0 f26 hh2
   ·rcases lt_or_ge (a/2) (1) with hh3|hh3
    ·rcases lt_or_ge ρ (0) with hh4|hh4;exact _5 22 f3.1 f4.2 f8 hh2 hh3 hh4;rcases f20 with f20|f20;exact _8 11 bad f10 f15 f20.1 f20.2 f34 f5 f6.2 f7 f9 hh0 hh4;rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43;exact _0 1 f20.1 f43;exact _0 5 f43 hh0;exact _3 21 f20.1 f43 f7 hh2;exact _2 16 f20.1 f20.2 f43 f7 hh2;exact _3 22 f19.2 f20.1 f43 hh0;exact _5 23 f20.1 f43 f7 hh0 hh2;rcases lt_or_ge t (1) with hh7|hh7;exact _8 12 bad f10 f13 f15 f19.2 f20.1 f34 f43 f5 f6.1 f9 hh7;exact _7 24 bad f10 f15 f19.2 f3.1 f34 f4.2 f43 f6.2 f9 hh3 hh4 hh7;rcases lt_or_ge (τ/2) (1) with hh7|hh7;exact _1 1 f11.2 f20.1 hh7;rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh9|hh9;rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44;exact _0 1 f20.1 f44;exact _0 5 f44 hh0;exact _3 21 f20.1 f44 f7 hh2;exact _2 16 f20.1 f20.2 f44 f7 hh2;exact _2 17 f11.1 f19.2 f44 hh0 hh7;exact _4 17 f11.1 f44 f7 hh0 hh2 hh7;exact _4 18 f35.2 f44 hh9;rcases lt_or_ge (4*a+3*y+4*ρ+1) (7) with hh12|hh12;exact _5 24 f11.1 f20.2 f7 hh12 hh2 hh7;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13;rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46;exact _0 1 f20.1 f46;exact _0 5 f46 hh0;exact _5 25 f43 f46 hh12 hh13;exact _3 23 f46 hh12;exact _4 19 f19.2 f43 f46 hh0 hh12 hh13;exact _4 20 f19.2 f43 f46 hh0 hh12 hh13;exact _5 26 f43 f46 hh13;rcases lt_or_ge (ρ) (1) with ht0|ht0;exact _16 9 f20.2 f3.1 f4.2 f43 hh13 hh2 hh3 ht0;rcases lt_or_ge (t) (1) with split73x0|split73x0;exact _8 13 bad f10 f13 f16 f19.2 f46 f5 f6.1 f9 hh2 ht0 split73x0;exact _7 25 bad f10 f16 f19.2 f26 f3.1 f4.2 f46 f6.2 f9 hh3 ht0 split73x0;rcases lt_or_ge (τ/2) (2) with hh15|hh15;exact _4 21 f11.2 f20.2 f43 hh12 hh13 hh15;rcases f17 with f17|f17|f17;exact _1 4 f11.1 f17 hh15;rcases lt_or_ge (τ/2) (3) with hh17|hh17;exact _1 5 f11.2 f17 hh17;rcases lt_or_ge (ρ) (2) with ht0|ht0;exact _4 22 f11.1 f3.1 f4.2 hh17 hh2 hh3 ht0;rcases lt_or_ge (t) (1) with split73x0|split73x0;exact _7 26 bad f10 f11.1 f13 f16 f20.2 f46 f5 f6.1 f9 hh17 hh2 split73x0;exact _7 27 bad f10 f16 f19.2 f3.1 f4.2 f46 f6.2 f9 hh2 hh3 ht0 split73x0;exact _11 8 bad f10 f11.1 f13 f17 f20.2 f3.1 f4.2 f46 f6.1 f9 hh15 hh2 hh3;exact _18 3 bad f10 f11.1 f13 f15 f19.2 f31.1 f33 f44 f5 f6.1 f9 hh13 hh7 hh9;exact _24 1 bad f10 f11.1 f15 f19.2 f3.1 f33 f35.1 f4.2 f43 f6.2 f9 hh2 hh3 hh7 hh9
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·exact _4 6 f13 f19.1 f3.2 f4.1 f6.1 hh3 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9
       ·rcases f20 with f20|f20
        ·exact _11 9 bad f10 f15 f19.1 f20.1 f3.2 f31.2 f34 f6.2 f9 hh2 hh3 hh5 hh9
        ·rcases f23 with f23|f23|f23
         ·exact _0 1 f20.1 f23
         ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f43 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh9 f20 f23;unfold excess65 at *;omega
         ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
          ·exact _0 1 f20.1 f43
          ·exact _0 8 f43 hh5
          ·exact _5 27 f20.1 f3.2 f4.1 f43 hh2 hh3
          ·exact _4 23 f20.1 f20.2 f3.2 f4.1 f43 hh2 hh3
          ·exact _3 24 f19.2 f20.1 f43 hh5
          ·exact _16 10 f20.1 f3.2 f4.1 f43 hh2 hh3 hh5
          ·rcases lt_or_ge (τ) (2) with split73x0|split73x0;exact _11 10 bad f10 f15 f20.2 f23 f3.2 f32.2 f34 f4.1 f6.1 f9 hh3 hh4 split73x0;exact _11 11 bad f10 f13 f15 f19.2 f3.2 f32.2 f34 f43 f6.1 f9 hh3 hh4 split73x0
          ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh9 f20 f23 f43;unfold excess65 at *;omega
       ·exact _18 4 bad f10 f13 f15 f3.2 f31.1 f32.2 f33 f6.1 f8 f9 hh2 hh3 hh4 hh9
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (3) with hh5|hh5
      ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (2) with hh6|hh6
       ·rcases f20 with f20|f20
        ·exact _18 5 bad f10 f15 f19.1 f20.1 f32.1 f34 f35.2 f38.2 f4.2 f6.2 f9 hh2 hh4 hh6
        ·rcases f23 with f23|f23|f23
         ·exact _0 1 f20.1 f23
         ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f19 f21 f24 f27 f31 f32 f33 f34 f35 f36 f38 f39 f40 f41 f42 f43 f44 f45 f46 bad hh0 f26 hh2 hh3 hh4 hh5 hh6 f20 f23;unfold excess65 at *;omega
         ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45;exact _0 1 f20.1 f45;exact _1 12 f32.1 f45 hh4;exact _5 27 f20.1 f3.2 f4.1 f45 hh2 hh3;exact _4 23 f20.1 f20.2 f3.2 f4.1 f45 hh2 hh3;exact _2 18 f19.2 f20.1 f32.1 f45 hh4;exact _22 3 f20.1 f3.2 f32.1 f4.1 f45 hh2 hh3 hh4;exact _8 14 bad f10 f15 f16 f19.2 f23 f3.2 f4.2 f45 f9 hh2 hh3;exact _11 12 bad f10 f15 f16 f19.2 f23 f3.2 f32.1 f45 f6.2 f9 hh2 hh3 hh4;exact _8 15 bad f10 f15 f20.1 f20.2 f23 f3.2 f4.1 f45 f9 hh2 hh3;exact _18 6 bad f10 f15 f19.2 f23 f32.1 f35.2 f38.2 f4.2 f45 f6.2 f9 hh2 hh4 hh6;exact _11 13 bad f10 f15 f19.2 f20.1 f23 f3.2 f32.1 f45 f6.1 f9 hh2 hh3 hh4;exact _11 14 bad f10 f15 f16 f19.2 f23 f3.2 f32.1 f45 f6.1 f9 hh2 hh3 hh4;rcases lt_or_ge (a%2) (1) with split73x0|split73x0;exact _7 28 bad f10 f15 f16 f19.2 f23 f32.1 f45 f6.2 f9 hh2 hh4 split73x0;exact _7 29 bad f10 f15 f16 f20.2 f23 f26 f3.2 f45 f6.1 f9 hh3 split73x0
       ·rcases lt_or_ge (a/2) (3) with hh7|hh7;rcases lt_or_ge (ρ/2) (-1) with hh8|hh8;exact _4 24 f12.2 f3.1 f4.2 f8 hh2 hh7 hh8;rcases f20 with f20|f20;rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10;exact _7 30 bad f10 f15 f19.1 f20.1 f32.1 f34 f4.2 f6.2 f9 hh10 hh2 hh4;exact _8 16 bad f10 f12.1 f13 f15 f20.2 f34 f4.2 f8 f9 hh10 hh8;rcases f23 with f23|f23|f23;exact _0 1 f20.1 f23;rcases lt_or_ge (t) (3) with split73x0|split73x0;exact _11 15 bad f10 f13 f15 f19.2 f20.1 f34 f35.1 f38.1 f4.2 f6.1 f9 hh6 split73x0;exact _18 7 bad f10 f16 f19.2 f23 f3.1 f34 f35.1 f38.1 f4.2 f6.2 f9 hh6 hh7 split73x0;rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45;exact _0 1 f20.1 f45;exact _1 12 f32.1 f45 hh4;exact _5 27 f20.1 f3.2 f4.1 f45 hh2 hh3;exact _18 8 bad f10 f15 f20.1 f20.2 f3.2 f34 f35.1 f38.1 f45 f6.2 f9 hh2 hh3 hh6;exact _2 18 f19.2 f20.1 f32.1 f45 hh4;exact _15 21 f19.2 f20.1 f3.2 f35.1 f38.1 f4.1 f45 hh2 hh3 hh6;exact _8 14 bad f10 f15 f16 f19.2 f23 f3.2 f4.2 f45 f9 hh2 hh3;exact _18 9 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.1 f38.1 f45 f6.2 f9 hh2 hh3 hh6;exact _8 15 bad f10 f15 f20.1 f20.2 f23 f3.2 f4.1 f45 f9 hh2 hh3;exact _18 10 bad f10 f15 f19.2 f23 f3.2 f34 f35.1 f38.1 f45 f6.1 f9 hh2 hh3 hh6;exact _18 11 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.1 f38.1 f45 f6.1 f9 hh2 hh3 hh6;exact _18 12 bad f10 f15 f19.2 f23 f3.2 f34 f35.1 f38.1 f45 f6.1 f9 hh2 hh3 hh6;exact _18 13 bad f10 f15 f19.2 f23 f3.1 f35.1 f38.1 f4.2 f45 f6.2 f9 hh2 hh6 hh7;rcases f21 with f21|f21|f21|f21;exact _15 22 f13 f19.1 f21 f3.2 f35.2 f4.1 f6.1 hh2 hh5 hh7;exact _18 14 bad f10 f16 f19.1 f21 f3.2 f34 f35.1 f38.1 f4.2 f6.2 f9 hh2 hh6 hh7;exact _11 16 bad f10 f13 f15 f19.1 f21 f3.2 f34 f35.2 f4.1 f6.1 f9 hh5 hh7;exact _8 17 bad f10 f13 f15 f19.1 f21 f3.2 f34 f4.1 f8 f9 hh7
      ·rcases lt_or_ge t (3) with hh6|hh6;exact _7 31 bad f10 f13 f15 f19.2 f34 f35.1 f4.2 f6.1 f8 f9 hh5 hh6;rcases lt_or_ge (a/2) (4) with hh7|hh7;rcases f20 with f20|f20;rcases lt_or_ge (a%2) (1) with hh9|hh9;exact _10 0 bad f10 f15 f20.1 f20.2 f3.1 f34 f6.2 f9 hh2 hh6 hh7 hh9;rcases lt_or_ge (a/2) (3) with hh11|hh11;exact _10 1 bad f10 f15 f20.1 f20.2 f3.1 f34 f4.2 f6.2 f9 hh11 hh2 hh6;rcases f27 with f27|f27|f27|f27|f27|f27|f27;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh13|hh13;exact _16 11 f19.1 f20.1 f27 f3.2 f31.2 hh11 hh13 hh9;rcases lt_or_ge (ρ) (-2) with ht0|ht0;exact _5 28 f27 f3.1 f4.2 f8 hh7 ht0;exact _11 17 bad f10 f15 f20.1 f20.2 f3.2 f33 f6.2 f9 hh11 hh13 hh6 hh9 ht0;exact _3 2 f27 hh2;exact _0 0 f20.1 f27;exact _0 3 f27 f8;exact _3 3 f27 f3.1 f4.2 hh7;exact _3 25 f27 f3.2 hh11 hh9;exact _12 14 bad f10 f15 f19.1 f20.1 f27 f34 f4.2 f9 hh2;rcases f21 with f21|f21|f21|f21;exact _0 1 f20.1 f21;exact _10 2 bad f10 f15 f19.2 f20.1 f21 f34 f35.1 f4.2 f6.2 f9 hh2 hh5;exact _8 18 bad f10 f13 f15 f19.2 f20.1 f21 f34 f4.2 f6.2 f9 hh6;exact _11 18 bad f10 f15 f19.2 f20.1 f21 f3.1 f34 f35.1 f4.2 f6.2 f9 hh5 hh7;rcases f24 with f24|f24;rcases f23 with f23|f23|f23;rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh10|hh10;exact _5 29 f24 f3.2 f4.1 hh10 hh7;exact _12 15 bad f10 f13 f15 f19.1 f23 f34 f4.2 f9 hh10;exact _11 19 bad f10 f13 f16 f19.1 f23 f3.2 f34 f35.1 f4.2 f6.2 f9 hh5 hh7;exact _11 20 bad f10 f15 f16 f19.2 f23 f24 f3.2 f34 f35.1 f6.2 f9 hh5 hh7;exact _11 21 bad f10 f15 f16 f19.1 f24 f3.2 f34 f35.1 f6.2 f9 hh2 hh5 hh7
  ·rcases f20 with f20|f20;exact _0 0 f20.1 f26.2;rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43;exact _0 1 f26.2 f43;exact _2 19 f20.2 f26.1 f43 f6.1 f7;exact _3 26 f14 f26.2 f43 f7;exact _2 20 f14 f20.1 f20.2 f43 f7;exact _5 30 f19.2 f26.1 f26.2 f43 f6.1 f7;exact _4 25 f14 f20.1 f20.2 f26.1 f43 f6.1 f7;exact _12 16 bad f10 f14 f15 f19.2 f26.1 f26.2 f34 f4.2 f43 f9;rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45;exact _0 1 f26.2 f45;exact _2 19 f20.2 f26.1 f45 f6.1 f7;exact _3 26 f14 f26.2 f45 f7;exact _2 20 f14 f20.1 f20.2 f45 f7;exact _5 30 f19.2 f26.1 f26.2 f45 f6.1 f7;exact _4 25 f14 f20.1 f20.2 f26.1 f45 f6.1 f7;exact _12 17 bad f10 f14 f15 f16 f19.2 f26.1 f4.2 f45 f5 f9;exact _12 18 bad f10 f14 f15 f16 f19.2 f26.1 f45 f5 f7 f9;exact _12 19 bad f10 f14 f15 f20.1 f20.2 f26.1 f4.1 f45 f5 f9;exact _8 19 bad f10 f14 f15 f19.2 f26.1 f26.2 f4.1 f45 f5 f6.1 f9;exact _8 20 bad f10 f14 f15 f19.2 f26.1 f26.2 f45 f5 f6.1 f7 f9;exact _8 21 bad f10 f14 f15 f16 f19.2 f26.1 f45 f5 f6.1 f7 f9;rcases lt_or_ge φ (1) with hh5|hh5;exact _8 22 bad f10 f14 f15 f19.2 f26.1 f45 f5 f6.1 f7 f9 hh5;rcases lt_or_ge (ρ) (1) with split73x0|split73x0;exact _12 20 bad f10 f14 f15 f20.2 f26.1 f4.2 f5 f9 hh5 split73x0;exact _8 23 bad f10 f14 f16 f20.2 f26.1 f45 f5 f6.1 f7 f9 split73x0
private theorem rowFirst68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0 ≤ 357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ∨0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4)∨0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3∨0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear * - hp;omega
 have f22 : 0 ≤ τ-1∨0 ≤ (8*a+20*ρ-8*τ)-a+0:=by clear * - pol;omega
 have f26 : 0 ≤ -a∧0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0)∨0 ≤ a-1∧0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1∧0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0):=by split_ifs <;> omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f37 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f38 : 0 ≤ φ+1:=by clear * - floor0;omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1)∧0 ≤ -((3*a+1)-(3*a+1)):=by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f47 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f49 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ φ+(a+y+ρ-2*τ)∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f50 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ φ+(a+y+ρ-2*τ)+1∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-243573*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0):=by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3;rcases f20 with f20|f20;exact _5 31 f14 f19.1 f20.1 f35.2 f7 hh3;rcases f21 with f21|f21|f21|f21;exact _0 1 f20.1 f21;rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47;exact _0 1 f20.1 f47;exact _2 21 f13 f20.2 f47 f6.1 f7;exact _3 27 f14 f20.1 f47 f7;exact _2 22 f14 f20.1 f20.2 f47 f7;exact _19 0 f13 f19.2 f20.1 f47 f6.1 f7;exact _4 26 f13 f20.1 f20.2 f21 f47 f6.1 f7;exact _5 20 f35.2 f47 hh3;rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50;exact _0 1 f20.1 f50;exact _2 21 f13 f20.2 f50 f6.1 f7;exact _3 27 f14 f20.1 f50 f7;exact _2 22 f14 f20.1 f20.2 f50 f7;exact _16 12 f13 f20.1 f21 f47 f50 f6.1 f7 hh3;exact _4 26 f13 f20.1 f20.2 f21 f50 f6.1 f7;exact _5 21 f47 f50 hh3;rcases lt_or_ge (ρ) (1) with split73x0|split73x0;exact _3 6 f14 f20.1 f26.1 split73x0;exact _8 24 bad f10 f13 f16 f19.2 f21 f26.2 f5 f50 f7 f9 split73x0;rcases lt_or_ge t (1) with hh9|hh9;exact _2 23 f13 f20.2 f6.1 f7 hh9;rcases lt_or_ge φ (1) with hh10|hh10;exact _16 13 f47 f50 hh10 hh3 hh9;rcases lt_or_ge ρ (1) with hh11|hh11;exact _3 6 f14 f20.1 f26.1 hh11;rcases lt_or_ge τ (3) with hh12|hh12;exact _10 3 bad f10 f16 f19.2 f26.2 f5 f6.2 f7 f9 hh10 hh11 hh12 hh9;rcases lt_or_ge (τ/2) (2) with split73x0|split73x0;exact _1 10 f11.2 hh12 split73x0;exact _11 22 bad f10 f11.1 f14 f16 f19.2 f26.1 f26.2 f5 f50 f6.2 f9 hh9 split73x0;exact _8 25 bad f10 f13 f15 f20.1 f20.2 f21 f26.1 f26.2 f38 f5 f9;exact _8 26 bad f10 f13 f15 f20.1 f20.2 f21 f26.2 f38 f5 f7 f9;rcases f20 with f20|f20;exact _10 4 bad f10 f13 f14 f15 f20.1 f20.2 f26.1 f26.2 f37 f5 f9 hh3;exact _10 5 bad f10 f13 f15 f19.2 f20.1 f26.1 f26.2 f35.1 f37 f5 f9 hh3
 ·rcases lt_or_ge t (1) with hh2|hh2
  ·exact _2 24 f13 f19.1 f26.1 f6.1 hh2
  ·rcases f22 with f22|f22
   ·rcases f20 with f20|f20;exact _0 0 f20.1 f22;rcases f21 with f21|f21|f21|f21;exact _0 0 f21 f22;rcases lt_or_ge (τ/2) (1) with hh6|hh6;exact _1 1 f11.2 f22 hh6;rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49;exact _1 2 f11.1 f49 hh6;exact _0 8 f49 hh2;exact _3 28 f14 f22 f26.1 f49;exact _2 25 f14 f20.1 f20.2 f26.1 f49;exact _3 24 f19.2 f22 f49 hh2;exact _4 27 f20.1 f20.2 f21 f26.1 f49 f6.1 hh2;exact _8 27 bad f10 f14 f15 f16 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f9;rcases lt_or_ge (ρ) (1) with ht0|ht0;exact _10 6 bad f10 f11.1 f14 f15 f19.2 f21 f27 f4.2 f49 f9 hh6 ht0;exact _8 28 bad f10 f13 f16 f19.2 f21 f26.1 f26.2.2 f49 f5 f9 ht0;exact _8 29 bad f10 f14 f15 f20.1 f20.2 f21 f27 f4.1 f49 f5 f9;exact _11 23 bad f10 f11.1 f15 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh2 hh6;exact _11 24 bad f10 f11.1 f14 f15 f19.2 f21 f26.1 f26.2.2 f49 f5 f6.1 f9 hh6;exact _10 7 bad f10 f15 f16 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh2;rcases lt_or_ge t (2) with hh9|hh9;rcases lt_or_ge (ρ) (1) with ht0|ht0;exact _16 14 f11.1 f20.2 f21 f6.1 hh6 hh9 ht0;rcases lt_or_ge (τ) (3) with split73x0|split73x0;exact _8 30 bad f10 f13 f15 f20.2 f26.1 f26.2.2 f38 f4.2 f9 ht0 split73x0;exact _10 8 bad f10 f16 f20.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh9 split73x0;rcases lt_or_ge ρ (1) with hh10|hh10;exact _10 9 bad f10 f14 f15 f20.1 f20.2 f21 f27 f4.2 f49 f6.1 f9 hh10;exact _10 10 bad f10 f14 f16 f19.2 f21 f26.1 f26.2.2 f49 f5 f9 hh10 hh9;exact _8 31 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f4.2 f5 f9;exact _10 11 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f5 f6.2 f9 hh2
   ·rcases lt_or_ge (a/2) (1) with hh4|hh4
    ·rcases lt_or_ge ρ (0) with hh5|hh5;exact _19 1 f22 f3.1 f4.2 f8 hh4 hh5;rcases f20 with f20|f20;exact _10 12 bad f10 f15 f20.1 f20.2 f26.1 f26.2.2 f38 f5 f6.2 f9 hh2 hh5;rcases lt_or_ge (τ/2) (1) with hh7|hh7;exact _1 1 f11.2 f20.1 hh7;rcases f21 with f21|f21|f21|f21;exact _1 2 f11.1 f21 hh7;rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49;exact _0 1 f20.1 f49;exact _0 8 f49 hh2;exact _3 29 f20.1 f22 f26.1 f49;exact _2 26 f20.1 f20.2 f22 f26.1 f49;exact _3 24 f19.2 f20.1 f49 hh2;exact _4 27 f20.1 f20.2 f21 f26.1 f49 f6.1 hh2;exact _17 0 bad f10 f15 f16 f19.2 f21 f22 f26.1 f26.2.2 f4.2 f49 f9;rcases lt_or_ge (t) (2) with split73x0|split73x0;exact _10 13 bad f10 f15 f16 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 split73x0;exact _11 25 bad f10 f15 f16 f19.2 f22 f27 f3.1 f4.2 f49 f6.2 f9 hh4 split73x0;exact _17 1 bad f10 f15 f20.1 f20.2 f21 f22 f26.1 f26.2.2 f49 f5 f9;exact _11 23 bad f10 f11.1 f15 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh2 hh7;exact _11 26 bad f10 f11.1 f15 f19.2 f21 f22 f26.1 f26.2.2 f49 f5 f6.1 f9 hh7;exact _10 7 bad f10 f15 f16 f19.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh2;rcases lt_or_ge ρ (1) with hh11|hh11;exact _4 28 f11.1 f22 f3.1 f4.2 hh11 hh4 hh7;rcases lt_or_ge (τ) (3) with split73x0|split73x0;exact _8 30 bad f10 f13 f15 f20.2 f26.1 f26.2.2 f38 f4.2 f9 hh11 split73x0;exact _10 14 bad f10 f16 f20.2 f21 f26.1 f26.2.2 f4.2 f49 f6.1 f9 hh11 split73x0;exact _8 31 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f4.2 f5 f9;exact _10 11 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f5 f6.2 f9 hh2
    ·rcases lt_or_ge t (2) with hh5|hh5
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh6|hh6;exact _19 2 f22 f3.2 f4.1 hh4 hh6;rcases f20 with f20|f20;exact _11 27 bad f10 f13 f15 f19.1 f20.1 f27 f3.2 f38 f6.1 f9 hh4 hh5 hh6;exact _4 29 f13 f20.2 f3.2 f4.1 f6.1 hh4 hh5
     ·rcases lt_or_ge (a/2) (2) with hh7|hh7
      ·rcases f20 with f20|f20
       ·exact _11 28 bad f10 f15 f20.1 f20.2 f22 f27 f3.1 f38 f4.2 f6.2 f9 hh5 hh7
       ·rcases f21 with f21|f21|f21|f21
        ·exact _0 1 f20.1 f21
        ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14 f15 f16 f19 f27 f35 f37 f38 f43 f44 f45 f46 f47 f49 f50 bad f26 hh2 f22 hh4 hh5 hh7 f20 f21;unfold excess65 at *;omega
        ·exact _10 15 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f4.2 f9 hh4
        ·exact _10 16 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f4.1 f9 hh4
      ·rcases f20 with f20|f20
       ·rcases lt_or_ge t (3) with hh10|hh10;exact _11 29 bad f10 f13 f15 f19.1 f20.1 f22 f27 f3.2 f38 f6.1 f9 hh10 hh7;exact _10 17 bad f10 f13 f15 f20.1 f20.2 f22 f27 f38 f4.2 f6.2 f9 hh10
       ·rcases f21 with f21|f21|f21|f21
        ·exact _0 1 f20.1 f21
        ·clear * - dv ha tt0 hy f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f13 f14 f15 f16 f19 f27 f35 f37 f38 f43 f44 f45 f46 f47 f49 f50 bad f26 hh2 f22 hh4 hh5 hh7 f20 f21;unfold excess65 at *;omega
        ·exact _10 18 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f4.2 f9 hh7
        ·exact _11 30 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f6.2 f9 hh5 hh7
private theorem rowFirst68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0 ≤ 357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-4361081:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16:=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ∧0 ≤ -y∨0 ≤ τ-1∧0 ≤ y-1:=by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1∧0 ≤ -(a-1):=by clear * - sim;omega
 have f25 : 0 ≤ (t)-2*(t/2)∧0 ≤ 1-(t)+2*(t/2):=by omega
 have f26 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f27 : 0 ≤ φ+1:=by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1)∧0 ≤ -((3*a+1)-(3*a+1)):=by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f38 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ φ+(a+y+ρ-2*τ)∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1∨0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y)∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ))∨0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))-4361081):=by clear * - bad64;omega
 rcases f20 with f20|f20
 ·rcases lt_or_ge (ρ) (1) with ht0|ht0;exact _12 21 bad f10 f13 f14 f15 f19.1 f22.2 f27 f4.2 f9 ht0;exact _12 22 bad f10 f13 f15 f19.1 f20.1 f22.1 f27 f5 f9 ht0
 ·rcases lt_or_ge (τ/2) (1) with hh1|hh1
  ·exact _1 1 f11.2 f20.1 hh1
  ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
   ·exact _1 2 f11.1 f36 hh1
   ·exact _2 27 f13 f20.2 f22.1 f36 f6.1
   ·exact _3 30 f14 f20.1 f22.1 f36
   ·exact _2 28 f14 f20.1 f20.2 f22.1 f36
   ·exact _19 3 f13 f19.2 f20.1 f22.1 f36 f6.1
   ·exact _4 30 f13 f14 f20.1 f20.2 f22.1 f36 f6.1
   ·exact _17 2 bad f10 f11.1 f13 f15 f19.2 f22.2 f27 f36 f4.2 f9 hh1
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (8) with hh3|hh3
    ·exact _16 15 f11.1 f13 f14 f20.2 f22.1 f6.1 hh1 hh3
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge ρ (2) with hh5|hh5
      ·exact _4 31 f14 f22.2 f25.2 hh3 hh4 hh5
      ·rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38
       ·exact _10 19 bad f10 f15 f19.2 f22.2 f26 f36 f38 f4.2 f6.2 f9 hh3 hh5
       ·exact _2 27 f13 f20.2 f22.1 f38 f6.1
       ·exact _3 31 f20.1 f22.1 f38 hh5
       ·exact _2 28 f14 f20.1 f20.2 f22.1 f38
       ·exact _17 3 bad f10 f13 f15 f19.2 f27 f38 f4.2 f6.2 f9 hh3 hh5
       ·exact _19 4 f38 hh3
       ·exact _12 23 bad f10 f13 f14 f16 f19.2 f38 f4.2 f5 f9 hh5
       ·exact _12 24 bad f10 f13 f14 f16 f19.2 f22.1 f38 f5 f9 hh5
       ·exact _12 25 bad f10 f13 f14 f16 f20.1 f20.2 f38 f5 f9 hh5
       ·exact _17 4 bad f10 f13 f14 f16 f19.2 f38 f5 f6.1 f9 hh3 hh5
       ·exact _17 5 bad f10 f13 f14 f16 f19.2 f38 f5 f6.1 f9 hh3 hh5
       ·exact _17 6 bad f10 f13 f14 f16 f19.2 f22.2 f38 f5 f6.1 f9 hh5
       ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f9 f10 f11 f13 f14 f15 f16 f19 f22 f25 f26 f27 f32 f33 f34 f35 bad f20 hh1 f36 hh3 hh4 hh5 f38;unfold excess65 at *;omega
     ·clear * - dv ha tt0 hy f0 f1 f4 f5 f6 f9 f10 f11 f13 f14 f15 f16 f19 f22 f25 f26 f27 f32 f33 f34 f35 f38 bad f20 hh1 f36 hh3 hh4;unfold excess65 at *;omega
private theorem rowFirst68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0 ≤ 357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ∧0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ∧0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)∧0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2)∧0 ≤ -((a%2)-a+2*(a/2)):=by omega
 have f4 : 0 ≤ (a%2)∧0 ≤ 1-(a%2):=by omega
 have f5 : 0 ≤ a-(a%2):=by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y∧0 ≤ -(2*t-a-H-y):=by clear * - tt0;omega
 have f7 : 0 ≤ a:=by clear * - ha;omega
 have f8 : 0 ≤ τ:=by clear * - ht;omega
 have f9 : 0 ≤ i:=by clear * - hn;omega
 have f10 : 0 ≤ m:=by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2)∧0 ≤ -(τ-2*(τ/2)):=by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2)∧0 ≤ 1-(ρ)+2*(ρ/2):=by omega
 have f13 : 0 ≤ H:=by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ):=by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ):=by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2:=by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y∧0 ≤ 1-y:=by clear * - yl yh;omega
 have f20 : 0 ≤ -τ∨0 ≤ -y:=by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y∨0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H:=by clear * - pol;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1∨0 ≤ τ-1∨0 ≤ -a:=by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y∨0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H∨0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear * - ext0;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2)∧0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2):=by omega
 have f35 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2):=by clear * - floor0;omega
 have f36 : 0 ≤ φ+1:=by clear * - floor0;omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)∧0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y)∧0 ≤ -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))∧0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f45 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f48 : 0 ≤ -τ∨0 ≤ -t-1∨0 ≤ 1-a-ρ-6*τ∨0 ≤ -(4*a+3*y+4*ρ+1)-1∨0 ≤ -(t+4*τ-y)-1∨0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1∨0 ≤ (a+y+ρ-2*τ)∨0 ≤ φ+(a+y+ρ-2*τ)+1∨0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t:=by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(357330*((8*a+20*ρ-8*τ))+1141360*(H)-0*(a)+232237*(y)-1141301*(τ)+1000744*((excess65 2 τ))+689489*(φ)+31942*(i)+98022*(m)-972057*((a%2))+0):=by clear * - bad64;omega
 rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh0|hh0
 ·rcases f31 with f31|f31|f31;rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45;exact _19 5 f14 f19.1 f33.2 f45 f7 hh0;exact _2 15 f13 f19.1 f45 f6.1 f7;exact _19 6 f14 f19.1 f33.2 f45 f7 hh0;exact _19 7 f14 f19.1 f33.2 f45 f7 hh0;exact _16 16 f13 f14 f19.1 f33.2 f45 f6.1 f7 hh0;exact _16 17 f13 f14 f19.1 f33.2 f45 f6.1 f7 hh0;exact _5 20 f33.2 f45 hh0;rcases lt_or_ge τ (2) with hh3|hh3;exact _19 8 f14 f19.1 f45 f7 hh0 hh3;rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48;exact _0 9 f48 hh3;exact _2 15 f13 f19.1 f48 f6.1 f7;exact _25 0 f14 f48 f7 hh3;exact _2 29 f14 f19.1 f48 f7 hh3;exact _19 9 f13 f19.2 f48 f6.1 f7 hh3;exact _23 0 f13 f14 f19.1 f48 f6.1 f7 hh3;exact _5 21 f45 f48 hh0;rcases lt_or_ge φ (3) with hh5|hh5;rcases f20 with f20|f20;exact _0 9 f20 hh3;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh7|hh7;exact _23 1 f45 f48 hh5 hh7;rcases lt_or_ge H (1) with hh8|hh8;rcases lt_or_ge (a) (2) with ht0|ht0;exact _17 7 bad f10 f13 f15 f20 f33.1 f4.2 f48 f9 hh3 hh7 ht0;exact _17 8 bad f10 f16 f19.1 f31 f4.2 f45 f48 f9 hh0 hh8 ht0;rcases lt_or_ge (a/2) (1) with hh9|hh9;exact _10 20 bad f10 f15 f20 f3.1 f33.1 f4.2 f48 f9 hh3 hh7 hh8 hh9;exact _10 21 bad f10 f14 f16 f19.1 f3.2 f31 f4.1 f45 f48 f9 hh0 hh9;rcases lt_or_ge (τ) (3) with ht0|ht0;rcases lt_or_ge (ρ) (1) with split73x0|split73x0;exact _12 26 bad f10 f14 f15 f19.1 f31 f4.2 f9 hh3 hh5 split73x0;exact _12 27 bad f10 f13 f15 f19.1 f4.2 f7 f9 hh5 ht0 split73x0;rcases lt_or_ge (τ/2) (2) with split73x0|split73x0;exact _1 10 f11.2 ht0 split73x0;exact _17 9 bad f10 f11.1 f13 f14 f16 f31 f4.2 f48 f5 f9 split73x0;rcases lt_or_ge (a/2) (1) with hh5|hh5;rcases lt_or_ge φ (3) with hh6|hh6;rcases f20 with f20|f20;exact _0 9 f20 hh3;rcases lt_or_ge φ (1) with hh8|hh8;exact _10 22 bad f10 f13 f15 f20 f4.2 f45 f48 f6.1 f9 hh0 hh3 hh8;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9;rcases lt_or_ge (τ/2) (2) with hh10|hh10;exact _23 2 f11.2 f14 f19.1 f45 f7 hh10 hh9;rcases lt_or_ge (t) (1) with split73x0|split73x0;exact _10 23 bad f10 f11.1 f13 f16 f20 f48 f5 f6.1 f9 hh10 hh6 split73x0;exact _11 31 bad f10 f11.1 f16 f20 f3.1 f4.2 f48 f6.2 f9 hh10 hh5 hh6 split73x0;exact _10 24 bad f10 f13 f15 f20 f3.1 f33.1 f4.2 f9 hh3 hh5 hh8 hh9;rcases lt_or_ge (ρ) (1) with ht0|ht0;exact _12 26 bad f10 f14 f15 f19.1 f31 f4.2 f9 hh3 hh6 ht0;rcases lt_or_ge (τ) (3) with ht1|ht1;exact _12 28 bad f10 f13 f16 f19.1 f5 f7 f9 hh6 ht0 ht1;rcases lt_or_ge (τ/2) (2) with ht2|ht2;exact _1 10 f11.2 ht1 ht2;rcases lt_or_ge (ρ) (2) with ht3|ht3;exact _23 3 f11.1 f14 f3.1 f4.2 hh5 ht2 ht3;rcases lt_or_ge (τ/2) (3) with ht4|ht4;exact _17 10 bad f10 f11.2 f13 f16 f19.1 f5 f7 f9 hh6 ht3 ht4;rcases lt_or_ge (ρ) (3) with split73x0|split73x0;exact _10 25 bad f10 f11.1 f14 f16 f19.1 f31 f4.2 f48 f6.1 f9 ht4 split73x0;exact _17 11 bad f10 f13 f14 f16 f19.1 f31 f48 f5 f6.1 f9 split73x0;exact _10 26 bad f10 f14 f15 f16 f19.1 f3.2 f31 f4.1 f48 f6.1 f9 hh5;exact _17 12 bad f10 f13 f15 f19.1 f31 f33.2 f36 f5 f7 f9 hh0;exact _19 10 f19.1 f31 f33.2 f7 hh0
 ·rcases f22 with f22|f22;rcases lt_or_ge (a/2) (1) with hh3|hh3;rcases lt_or_ge (ρ/2) (0) with hh4|hh4;exact _23 4 f12.2 f14 f3.1 f4.2 f8 hh3 hh4;rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5;exact _19 11 f13 f19.2 f6.1 f7 f8 hh5;rcases f20 with f20|f20;exact _26 0 bad f10 f12.1 f13 f14 f15 f20 f35 f5 f6.2 f9 hh0 hh4 hh5;rcases lt_or_ge (τ) (1) with ht0|ht0;exact _10 27 bad f10 f12.1 f13 f15 f20 f22 f35 f5 f9 hh0 hh4 ht0;exact _10 28 bad f10 f13 f15 f20 f3.1 f33.1 f35 f4.2 f9 hh0 hh3 ht0;rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (3) with hh4|hh4;exact _22 4 f13 f19.1 f22 f3.2 f4.1 f6.1 f8 hh3 hh4;rcases f20 with f20|f20;rcases f30 with f30|f30|f30;rcases lt_or_ge t (2) with hh7|hh7;exact _10 29 bad f10 f13 f15 f19.1 f20 f3.2 f36 f6.1 f9 hh3 hh4 hh7;rcases lt_or_ge (a/2) (2) with hh8|hh8;rcases f31 with f31|f31|f31;exact _10 30 bad f10 f15 f19.1 f20 f22 f3.2 f31 f36 f6.2 f9 hh3 hh7;rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10;exact _10 31 bad f10 f15 f3.2 f31 f36 f4.2 f6.2 f8 f9 hh10 hh3 hh7;exact _17 13 bad f10 f13 f15 f19.2 f3.1 f36 f4.2 f8 f9 hh10 hh8;exact _21 0 bad f10 f13 f15 f19.2 f3.2 f31 f36 f6.2 f8 f9 hh3 hh7;rcases lt_or_ge y (1) with hh10|hh10;exact _17 14 bad f10 f13 f15 f20 f22 f3.2 f36 f4.2 f9 hh10 hh8;rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11;exact _3 11 f30 hh11;exact _12 29 bad f10 f13 f15 f20 f36 f4.2 f9 hh10 hh11;exact _0 0 f20 f30;exact _25 1 f3.2 f30 f4.1 hh3;rcases f31 with f31|f31|f31;exact _21 1 bad f10 f14 f15 f19.1 f3.2 f31 f33.1 f36 f4.2 f9 hh0 hh3;rcases lt_or_ge a (3) with hh8|hh8;exact _21 2 bad f10 f13 f15 f20 f3.2 f31 f36 f6.2 f9 hh3 hh4 hh8;rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9;exact _17 15 bad f10 f13 f15 f19.1 f31 f33.2 f36 f4.2 f9 hh8 hh9;rcases lt_or_ge (a) (5) with ht0|ht0;exact _17 16 bad f10 f13 f15 f20 f22 f33.1 f35 f4.2 f9 hh9 ht0;exact _12 30 bad f10 f13 f15 f20 f22 f31 f36 f4.2 f9 ht0;exact _21 3 bad f10 f13 f15 f20 f3.2 f31 f36 f6.2 f8 f9 hh3 hh4;rcases lt_or_ge (ρ/2) (0) with hh3|hh3;exact _17 17 bad f10 f12.2 f14 f15 f19.1 f22 f36 f4.2 f8 f9 hh3;rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh4|hh4;exact _17 18 bad f10 f14 f15 f22 f35 f5 f7 f8 f9 hh0 hh4;rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5;exact _19 11 f13 f19.2 f6.1 f7 f8 hh5;rcases f20 with f20|f20;exact _26 1 bad f10 f12.1 f13 f15 f20 f35 f5 f6.2 f9 hh0 hh3 hh4 hh5;rcases lt_or_ge (τ) (1) with ht0|ht0;exact _21 4 bad f10 f12.1 f13 f15 f20 f35 f5 f9 hh0 hh3 hh4 ht0;exact _21 5 bad f10 f12.1 f13 f15 f20 f33.1 f36 f4.2 f9 hh0 hh3 ht0
theorem certFirst68 {j:ℕ} (lev:j=0) :
 CheckTape68 ⟨357330,1141360,-0,232237,-1141301,1000744,689489⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowFirst68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowFirst68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=rowFirst68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end ProofsBetaTapeFirst70

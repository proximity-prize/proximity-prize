import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section ProofsLocalPay71PriceProofG25663x141hh0u0r1
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F639_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iL:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iM:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def iN:=m 4 (a (s v3 v4) v7)
def iO:=a (a (a (a (a (a (a (m 16263749163 (s v0 v1)) (m 3000 v1)) (m (-29999997000) v2)) (m 3402571963 v3)) (m 11597428437 (s v4 v5))) (m (-15000000000) v6)) (m (-2660040290) (s v7 v5))) (m 30000000000 v8)
def iP:=s (m 8 v3) (m 4 v7)
def iQ:=a (a iL (k 21)) (m 15 v14)
def iR:=m 3 (k 256)
def iS:=m 2 (k 256)
def iT:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def iU:=a (a iL (k 31)) (m 15 v14)
def iV:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iW:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iX:=m 4 (a (s v4 v7) v5)
def iY:=s (a (m 3 v6) v2) (m 2 v0)
def iZ:=s (s (s (a (m 5 (a (a iP v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def j0:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def j1:=m 4 (a (s v0 v1) v2)
def j2:=s v10 (m 2 v5)
def j3:=m (-2) (k 256)
def j4:=m 6 (k 256)
def j5:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def j6:=m (-6) (k 256)
def j7:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def j8:=s (m 2 v4) v5
def j9:=m 2 v11
def ja:=s v4 v6
def jb:=m 2 (a (k 85) z1)
def fQ:=L (k 2) v0
def eG:=L v0 z0
def h5:=L iS v0
def hG:=E v0 (k 256)
def dZ:=L (k 256) v0
def f6:=L (m 4 v0) v1
def ic:=L v1 (k 256)
def ij:=L v1 iS
def it:=L v1 iR
def iC:=L (k 2) v1
def gy:=L (s v1 (m 2 v0)) (m 4 z0)
def D:=L z0 v0
def gP:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def gU:=L v1 z0
def gX:=L (a (s v0 (m 2 v1)) z1) v2
def gZ:=L v2 (s v0 (m 2 v1))
def h0:=L iS j1
def h2:=L j1 (k 256)
def g7:=E j1 iS
def g8:=L iR j1
def h6:=E v1 (s (a (m 2 v0) v2) v3)
def h8:=E (m 4 (a (s v4 v3) v1)) iR
def ha:=L (k 3) v2
def hc:=L (a (k 141) z1) v4
def he:=L v3 (k 232)
def gi:=L (k 256) v1
def ho:=E v2 (s (a (m 2 v1) v0) v3)
def hs:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hx:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hC:=L v3 (k 170)
def cn:=L v0 z1
def hP:=E v2 (s (a (m 2 v1) v3) v4)
def hQ:=E (m 4 (a (s v5 v4) v2)) iR
def hR:=E v3 z1
def hS:=L (k 4) (s (m 2 v5) v2)
def hT:=L (s v4 v0) (m 2 (k 115))
def dY:=L (a v1 v0) z1
def i:=L z0 v2
def f5:=L (k 256) v3
def hU:=L (a v1 v0) v4
def hV:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def hW:=L v5 (k 170)
def bn:=L z0 v1
def co:=L (a v2 v1) z1
def hX:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hY:=L (s v4 v0) (m 2 (k 85))
def hZ:=L (k 3) v5
def cp:=L z0 v3
def i0:=L (k 256) v4
def i1:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def i2:=L (s v5 v0) (m 2 (k 84))
def i3:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def i4:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def i5:=E v4 z1
def i6:=E v5 z1
def i7:=L (s v1 v2) v1
def i8:=L (a v4 v0) v5
def i9:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def ia:=L jb (s v6 v5)
def ib:=L (m 2 (a z1 z1)) (s v1 v2)
def ie:=L v6 (k 172)
def e0:=L (a (s (m 4 v1) (m 3 v2)) v3) j8
def f7:=L (s (m 2 v5) (m 2 v2)) v6
def f8:=L v5 (a v7 v2)
def ig:=E iX (k 256)
def f9:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def ih:=E iX iS
def ii:=L iR iX
def gr:=L (a (s (m 4 v0) (m 3 v1)) v3) j8
def dj:=L (k 256) v6
def gs:=L (a v7 z1) v5
def gu:=E v5 (s (a (m 2 v6) v2) v7)
def ik:=E iX (m 0 (k 256))
def il:=E iX (m 1 (k 256))
def im:=L (a v1 v0) v2
def io:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def ip:=E v6 (s (a (m 2 v4) v5) v3)
def gv:=E v4 (k 256)
def iq:=E (m 4 (a (s v7 v3) v6)) j4
def ir:=L v7 (k 212)
def W:=L z0 v4
def iu:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def iv:=L (k 256) v7
def iw:=E v6 (s (a (m 2 v7) v3) v8)
def ix:=E (m 4 (a (s v5 v8) v6)) iR
def iy:=L (s v8 v0) (m 2 (k 114))
def iz:=L (a (s (m 4 v0) (m 3 v3)) v2) j8
def iA:=L (a v3 v0) v7
def iB:=E v5 (s (a (m 2 v6) v1) v8)
def fa:=E (m 4 (a (s v4 v8) v5)) iR
def iD:=L v8 (k 230)
def iE:=L (m 2 (a (k 114) z1)) (s v8 v7)
def iF:=L (a (s (m 4 v1) (m 3 v3)) v2) j8
def gw:=E v5 (s (a (m 2 v6) v7) v8)
def gx:=L (s v8 v0) (m 2 (k 115))
def iG:=L (s (a (a (s (m 2 v8) v5) z1) v0) v7) (s (a (m 3 v0) v1) (m 2 v3))
def iH:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def iI:=L (k 256) v5
def iJ:=L (a v2 v0) v6
def iK:=E v4 (s (a (m 2 v5) v7) v8)
def gz:=E (m 4 (a (s v3 v8) v4)) iR
def fR:=L (k 3) v7
def eH:=L v3 (k 141)
def gA:=L v6 z0
def gB:=L v1 (a z1 (s v1 v2))
def gC:=L (a v3 v0) v4
def gD:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gE:=E v7 (s (a (m 2 v6) v1) v5)
def gF:=E v6 (k 256)
def gG:=E (m 4 (a (s v8 v5) v7)) j4
def gH:=L jb (s v5 v4)
def fS:=L v8 (k 213)
def gI:=L (s v1 v2) (m 2 z1)
def gJ:=E v3 (s (a (m 2 v4) v5) v6)
def gK:=E (m 4 (a (s v7 v6) v3)) j4
def gL:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gM:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gN:=L (s v6 v0) (m 2 (k 85))
def gO:=L v8 (k 798)
def fT:=L (a v2 v0) v3
def fU:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def fV:=E v7 (s (a (m 2 v5) v6) v4)
def fW:=E v5 (k 256)
def fX:=E (m 4 (a (s v8 v4) v7)) j4
def fY:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def gQ:=L (s v4 v3) (m 2 (k 85))
def cO:=L (a (k 170) z1) v4
def gR:=L v9 (k 355)
def gS:=L v10 (k 271)
def gT:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def gV:=L v10 (k 304)
def gW:=L v9 (k 340)
def d:=T (a (a (a (a (a iO (m 361891765 v9)) (m 533094600 v10)) (m 30000000010 v11)) (m 616778990 v12)) (m 638343778 v13)) z0
def c:=L z0 v8
def b:=L v1 v0
def N:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def f:=L z0 v11
def x:=L z0 v9
def A:=L (a (a v6 v0) v2) z1
def b2:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def J:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bE:=E (a (s v3 v4) v7) z0
def e:=L z0 v12
def b3:=L z0 v13
def fZ:=L (k 2) v10
def gY:=L j2 (m 4 z0)
def I:=L z0 v6
def cP:=L (m 4 (a z0 z1)) j2
def g0:=L v3 (n z1)
def bo:=L v6 v4
def bd:=L z0 v5
def g1:=L v4 z0
def g2:=L (a (n z1) z1) v3
def g3:=L (a z0 z1) v4
def b9:=L v2 z0
def t:=L (m 2 v5) v10
def M:=L v10 z0
def l:=L z0 v10
def bY:=L v6 z1
def b5:=L (k 256) v11
def bI:=L (m 0 (k 256)) v13
def g:=L (n (k 256)) v12
def bp:=L (a v2 v5) z1
def eI:=L v5 (a v3 v0)
def eJ:=L (m 2 v2) (a v3 v0)
def dK:=L z0 (a (a v3 v7) v0)
def g4:=L iN (n (k 256))
def h1:=L j3 v13
def bq:=L v5 z1
def g5:=L iN j3
def g6:=L (a j6 (m 1 iN)) v13
def j:=L (a v0 v2) z1
def bG:=E v2 z1
def b6:=L v5 z0
def bP:=E v6 z0
def d8:=L v3 (s v14 (m 2 v7))
def bZ:=E v14 z1
def ca:=L (k 2) v4
def dL:=L (a (s v14 (m 2 v7)) z1) v3
def cb:=L (a v4 (m 2 v7)) (m 2 v14)
def bh:=L (s iM (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bJ:=L (s iM (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cv:=L (s (m 2 v7) (m 2 v0)) v14
def bK:=L v7 (a v4 v0)
def y:=E iN (k 256)
def cm:=L (s (a (a (s (m 5 (a (a iP v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def b0:=L (m (-3) (k 256)) v13
def h3:=L j2 (m 4 (k 130))
def dM:=L (a (a (s (s iP (k 34)) (m 31 v0)) v14) v6) v9
def h4:=L (m 4 (a (k 130) z1)) j2
def bk:=L (s (a (s (m 5 (a (a iP v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def ba:=L v14 (a (a (m 2 v4) v0) z1)
def dN:=L (s iM (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bQ:=L v14 z1
def eK:=L z0 (a iQ j7)
def g9:=L z0 (a iQ j5)
def d9:=L z0 (a iQ j0)
def ga:=L z0 (a (m 6 iQ) iV)
def gb:=L z0 (a (m 12 iQ) iW)
def da:=L (s iM (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def dO:=L (s iM (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def eL:=L z0 (a iU j7)
def eM:=L z0 (a iU j5)
def eN:=L z0 (a iU j0)
def eO:=L z0 (a (m 6 iU) iV)
def eP:=L z0 (a (m 12 iU) iW)
def h7:=L z0 (a iQ (m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))))
def gc:=L (a v2 (m 3 v5)) v14
def bL:=E iN iS
def bi:=L j6 v13
def bR:=L iR iN
def h:=T (a (a (a (a (a (a (a iO (m 30000000120 v6)) (m 361891765 v9)) (m 533094600 v10)) (m (-6297178429) v11)) (m 30000000010 v12)) (m 616778990 v13)) (m 638343778 v14)) z0
def V:=L (n (k 256)) v13
def h9:=L (n v0) v3
def bS:=L (s v11 (k 256)) v8
def z:=L (a v0 v2) v6
def db:=L (s j9 v0) v4
def gd:=L (a j6 (m 1 iN)) v14
def bf:=L j6 v14
def dP:=L iS v11
def eQ:=E v8 v11
def eR:=E v11 iR
def eS:=L j9 (m 3 v8)
def eT:=L (m 4 (k 256)) v11
def eU:=L (m 4 (k 256)) v8
def hb:=L v11 v4
def dQ:=L (a (k 256) v6) v4
def eV:=L (a v6 v5) (a v4 v0)
def bT:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def b1:=E v11 (k 256)
def hd:=L (m 4 (k 256)) v13
def gf:=L j4 v14
def bU:=E iN iR
def bH:=L (m (-4) (k 256)) v14
def dc:=L (m 2 (a (k 115) z1)) ja
def gg:=L (a (k 141) z1) v3
def cQ:=E iN (m 5 (k 256))
def bV:=L (m 0 (k 256)) v14
def gh:=L (m 2 (a (k 89) z1)) ja
def bl:=L z0 v15
def bg:=L (a v2 (m 3 v5)) v15
def hf:=L iN z0
def dd:=L (a j9 v15) (a v7 v4)
def bA:=L (a (a (s (s iP (k 34)) (m 31 v0)) v15) v6) v9
def eW:=L v7 v4
def hg:=L (m 5 (k 256)) iN
def de:=L (m 7 (k 256)) iN
def eX:=E v3 (s v4 v7)
def dR:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def hh:=L v15 (k 256)
def dS:=L iS v13
def hi:=L v15 iS
def hj:=L v15 (s (m 4 v11) (k 256))
def hk:=L (m 2 v5) (a v4 v0)
def hl:=L (s v15 (k 256)) v13
def hm:=L (a j3 (m 2 v15)) v14
def gj:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def hn:=L (a v4 z1) v7
def U:=E v7 (s (a j9 v15) v4)
def gk:=L (a (k 230) z1) v4
def dT:=L ja (m 2 (k 115))
def gl:=L v15 z1
def gm:=L (k 2) v15
def gn:=L (a z0 z1) v6
def br:=L (s (a (a (s (m 5 (a (a iP v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hp:=L v10 (k 2)
def hq:=L (a (k 232) z1) v4
def go:=E v15 z1
def hr:=E iN (m 4 (k 256))
def dU:=L j3 v14
def ht:=L ja (m 2 (k 89))
def hu:=L iT iY
def gp:=L (k 3) v15
def bW:=G (m 2 (s (m 3 v4) j9)) (a (m 3 (s v15 v0)) v6)
def bs:=E iN j4
def bt:=L (m (-3) (k 256)) v14
def df:=L ja (m 2 (k 85))
def hv:=L j2 (m 4 (k 87))
def hw:=L v10 (k 355)
def eY:=L (a (k 212) z1) v3
def hy:=L (a (k 283) z1) v9
def dg:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dh:=L jb ja
def eZ:=L v3 (k 213)
def hz:=L v9 (k 304)
def f0:=L (a (k 213) z1) v3
def hA:=L (a (k 304) z1) v9
def hB:=L (a (k 172) z1) v4
def dV:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def f1:=L iY iT
def hD:=L (a (k 798) z1) v9
def dW:=L (s iZ (m 20 iT)) (m 2 v9)
def bX:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def hE:=L (k 2) iY
def f2:=L (s iZ (m 20 iY)) (m 2 v9)
def f3:=L iT z0
def f4:=L (s (s (a (m 5 (a (a iP v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dX:=L (m 8 (k 256)) iN
def hF:=E v11 iS
def di:=L (m 4 (s (s (a v15 j9) v7) v4)) v16
def hH:=L v16 (k 256)
def hI:=L v16 iS
def hJ:=L v16 iR
def gq:=L (s v16 (k 256)) v13
def hK:=L (a j3 (m 2 v16)) v14
def hL:=L v15 (a z1 (s v15 v16))
def hM:=L (s v15 v16) (m 2 z0)
def hN:=L (s v15 v16) v15
def hO:=L (m 2 (a z0 z1)) (s v15 v16)
def o:Int:=120000000040
def q:Int:=2467115960
def r:Int:=2553375112
def w:Int:=120000000000
def B:Int:=65054984652
def b4:Int:=723783530
def b7:Int:=17874776294
def b8:Int:=1447567060
def bb:Int:=15742397894
def bc:Int:=2132378400
def be:=-10640407263
def bj:Int:=361891765
def bm:Int:=35749552588
def bu:Int:=21713505900
def bv:Int:=360000000000
def bw:Int:=360000000120
def bx:Int:=7401347880
def bz:Int:=7660125336
def bB:Int:=195164953956
def bC:Int:=533094600
def bD:Int:=76362851172
def bF:Int:=7237835300
def bM:Int:=1599283800
def bN:Int:=60000000000
def bO:Int:=914472460
def cc:Int:=10856752950
def cd:Int:=1233557980
def ce:Int:=1276687556
def cf:Int:=24250449012
def cg:Int:=30000000000
def ch:Int:=30000000010
def ci:Int:=60000000020
def cj:Int:=616778990
def ck:Int:=638343778
def cl:Int:=75337096473
def cq:Int:=1066189200
def cr:Int:=178747762940
def cs:Int:=45963954912
def ct:Int:=48290772996
def cu:Int:=639169539
def cw:Int:=10640407263
def cx:Int:=1626374616300
def cy:Int:=1800000000600
def cz:Int:=21273881988
def cA:Int:=2171350590
def cB:Int:=3000000000000
def cC:Int:=3000000001000
def cD:Int:=31985676000
def cE:Int:=37006739400
def cF:Int:=38300626680
def cG:Int:=39901342659
def cH:Int:=4342701180
def cI:Int:=49312165041
def cJ:Int:=60000000480
def cK:Int:=61677899000
def cL:Int:=63834377800
def cM:Int:=67677460812
def cN:Int:=6798211388
def cR:Int:=0xec93f21356
def cS:Int:=104744126044
def cT:Int:=13300447553
def cU:Int:=1417517293245
def cV:Int:=215749557388
def cW:Int:=252751351836
def cX:Int:=289753357484
def cY:Int:=30418606588
def cZ:Int:=3196093798
def d0:Int:=3579945460
def d1:Int:=5479129449
def d2:Int:=56124432932
def d3:Int:=56971501648
def d4:Int:=610246649716
def d5:Int:=723073417944
def d6:Int:=8083483004
def d7:Int:=8937388147
def dk:Int:=10417129038
def dl:Int:=1598046899
def dm:Int:=16263746163
def dn:Int:=180000000000
def dp:Int:=1800000000000
def dq:Int:=180000000060
def dr:Int:=1850336970
def ds:Int:=1915031334
def dt:Int:=25112365491
def du:Int:=27666055504
def dv:Int:=31484795788
def dw:Int:=32527492326
def dx:Int:=3700673940
def dy:Int:=3830062668
def dz:Int:=394497320328
def dA:Int:=43833035592
def dB:Int:=47227193682
def dC:Int:=53624328882
def dD:Int:=6062612253
def dE:Int:=63821645964
def dF:Int:=77242114196
def dG:Int:=7871198947
def dH:Int:=90000000000
def dI:Int:=90000000030
def dJ:Int:=9774778412
def e1:=-250029712585
def e2:=-3402571963
def e3:Int:=10039723311
def e4:Int:=10417127438
def e5:Int:=107248657764
def e6:Int:=107874778694
def e7:Int:=11296378462
def e8:Int:=1175223047
def e9:Int:=12125224506
def ea:Int:=121911645291
def eb:Int:=14475670600
def ec:Int:=15955411491
def ed:Int:=15992838000
def ee:Int:=19150313340
def ef:Int:=22965033451
def eg:Int:=240000000000
def eh:Int:=240000000080
def ei:Int:=241024472648
def ej:Int:=27235129684
def ek:Int:=29124920363
def el:Int:=3198567600
def em:Int:=328088358309
def en:Int:=34472966184
def eo:Int:=3818740284
def ep:Int:=40893761645
def er:Int:=41621253732
def es:Int:=436873805445
def et:Int:=4794140697
def eu:Int:=48791238489
def ev:Int:=4934231920
def ew:Int:=5098658541
def ey:Int:=51038579445
def ez:Int:=5106750224
def eA:Int:=53309460000
def eB:Int:=65945723734
def eC:Int:=89373881470
def eD:Int:=900000000000
def eE:Int:=900000000300
def eF:Int:=954685071
def fb:=-106404072630
def fc:=-16146182287
def fd:=-19359839640
def fe:=-35345278489
def ff:Int:=1128050082290
def fg:Int:=119999988000
def fh:Int:=1200000000000
def fi:Int:=1200000000400
def fj:Int:=1276432919280
def fk:Int:=127942704000
def fl:Int:=130109969304
def fm:Int:=130654029436
def fo:Int:=146414401288
def fp:Int:=148026957600
def fq:Int:=153202506720
def fr:Int:=170439928644
def fs:Int:=170914504944
def ft:Int:=205581967458
def fu:Int:=2112308136955
def fv:Int:=2144144479560
def fw:Int:=2211163934916
def fx:Int:=2539976316185
def fy:Int:=2564035844240
def fz:Int:=2757837294720
def fA:Int:=284178663596
def fB:Int:=357495525880
def fC:Int:=3903299079120
def fD:Int:=393559947350
def fE:Int:=397135063800
def fF:Int:=407892683280
def fG:Int:=446869407350
def fH:Int:=454432324465
def fI:Int:=530439892644
def fJ:Int:=531847049700
def fK:Int:=600000000000
def fL:Int:=650549846520
def fM:Int:=7200000000000
def fN:Int:=7200000002400
def fO:Int:=855855220440
def fP:Int:=893738814700
@[reducible] def c0:List FQ.C:=[p [fQ,eG] [1,1],p [eG,fQ] [1,1],p [h5,hG] [1,1]]
@[reducible] def c1:List FQ.C:=[p [dZ,f6,ic] [4,1,1],p [dZ,f6,ij] [4,1,1],p [dZ,f6,it] [4,1,1],p [eG,iC,gy] [2,1,1],p [D,gP,gU] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gX,gZ] [1,1],p [h0,h2] [1,1],p [g7,g8] [1,1],p [g8,g7] [1,1]]
@[reducible] def c3:List FQ.C:=[p [dZ,h6,h8,ha,hc,he] [8,-4,1,4,4,8],p [D,gi,ho,hs,hx,hC] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [cn,gi,hP,hQ,hR,hS,hT] [10,12,-6,1,-6,2,10],p [D,dY,i,f5,hU,hV,hW] [3,2,3,4,1,1,6],p [cn,bn,co,f5,hX,hY,hZ] [5,3,3,4,1,6,3],p [cn,bn,co,cp,i0,i1,i2] [5,3,3,3,4,1,6],p [cn,bn,i3,i4,i5,i6] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [D,i7,f5,i8,i9,ia,ib,ie] [3,3,4,3,1,2,3,8]]
@[reducible] def c6:List FQ.C:=[p [D,bn,co,cp,e0,f7,f8,ig,f9] [1,51,43,2,2,1,4,-1,1],p [D,bn,co,cp,e0,f7,f8,ih,f9] [1,51,43,2,2,1,4,-1,1],p [D,bn,co,cp,e0,f7,f8,ii,f9] [1,51,43,2,2,1,4,1,1],p [D,dY,i,cp,gr,dj,gs,gu,ik] [14,6,1,2,2,2,5,-1,1],p [D,dY,i,cp,gr,dj,gs,gu,il] [14,6,1,2,2,2,5,-1,1],p [D,dY,im,io,ip,gv,iq,ir] [12,8,4,4,12,8,-3,12]]
@[reducible] def c7:List FQ.C:=[p [cn,bn,co,cp,W,iu,iv,iw,ix,iy] [10,14,6,6,2,2,12,-6,1,10],p [D,bn,i,iz,dj,iA,iB,fa,iD,iE] [14,6,2,2,12,6,-6,1,16,6],p [cn,bn,i,iF,dj,gw,fa,gx,iG] [7,5,2,2,6,-3,1,1,3],p [D,bn,iH,iI,iJ,iK,gz,fR,eH,gA] [56,8,8,8,24,-4,-1,4,20,24],p [cn,bn,co,cp,e0,dj,gw,fa,fR,gx] [10,14,6,2,2,12,-6,1,6,10],p [D,gB,gC,gD,gE,gF,gG,gH,fS,gI] [3,1,3,1,4,4,-1,2,4,1],p [cn,bn,co,gJ,gv,gK,gL,gM,gN,gO] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [D,bn,fT,fU,fV,fW,fX,fY,gQ,cO,gR,gS] [21,30,21,55,180,140,-30,3,49,19,12,3],p [D,bn,fT,fU,fV,gT,fW,fX,fY,gV,gW,fS] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c9:List FQ.C:=[p [d,c,i,b,N,f,x,A,b2,J,bE,e,b3,fZ,gY] [6,dn,24250459012,85457257672,12125219306,dq,cA,24250436212,65749548188,15600,3835006834,dx,dy,42135951347,38937383747],p [d,c,I,i,W,N,f,x,A,b2,e,bE,b3,cP,g0] [2,bN,42926177599,150907351850,42531069673,dw,ci,b4,65054978652,dG,cd,-27207411746,ce,cq,85457252472],p [d,c,D,b,f,x,bo,bd,b2,bE,e,b3,cP,g1,g2] [1,cg,3000,dm,ch,bj,1500,22128798053,14999998500,2660040290,cj,ck,bC,6062611853,dD],p [d,c,b,N,f,x,A,b2,J,bE,e,b3,cP,g3,b9] [8,eg,127988327345,2121641959,eh,2895134120,46379232065,dv,42135972147,-22977291786,ev,ez,4264756800,42135951347,37892640229],p [d,c,I,i,W,N,f,x,t,A,e,bE,b3,M,g0] [2,bN,35054978652,135164953956,50402268620,dw,ci,b4,d7,65054978652,cd,-27207411746,ce,dG,85457252472],p [d,c,D,b,f,x,l,bo,bd,b2,bE,e,b3,g1,g2] [1,cg,3000,dm,ch,bj,bC,1500,21062608853,14999998500,2660040290,cj,ck,6062611853,dD],p [d,c,bY,b,f,x,t,A,J,bE,e,b3,M,g3,b9] [2,bN,5749556988,dw,ci,b4,d7,12125218506,e9,-6805143926,cd,ce,dG,b7,23624326482],p [d,c,i,b,N,x,l,bd,A,b2,J,bE,e,b5,bI] [3,dH,12125229506,42728628836,6062609653,1085675295,bM,38937383747,12125218106,32874774094,7800,1917503417,dr,dI,ds],p [d,c,g,D,b,f,x,t,bp,eI,A,eJ,dK,g4,h1] [12,bv,bx,31200,bB,bw,cH,6397135200,74468681552,19985705812,dn,52765641224,e5,34792285311,bz],p [d,c,g,D,b,x,t,bp,eI,A,eJ,dK,g4,b5,bI] [12,bv,bx,31200,bB,cH,6397135200,74468681552,19985705812,dn,52765641224,e5,34792285311,bw,bz],p [d,c,g,bY,b,f,x,bq,t,eI,A,dK,g5,g6,b9] [4,w,q,10400,B,o,b8,7234346776,bc,cf,59999989600,bm,9044053325,r,59999998400],p [d,c,g,j,b,f,x,l,eJ,dK,g5,g6,bG,b6,bP] [4,w,q,59999989600,B,o,b8,bc,cf,bm,9044053325,r,11499100376,bm,bN]]
@[reducible] def c10:List FQ.C:=[p [d,c,D,b,f,x,l,bE,e,b3,d8,bG,bZ,b6,bP,ca] [1,cg,3000,dm,ch,bj,bC,-9465184216,cj,ck,dD,29999997000,dD,d7,15000000000,21062612653],p [d,c,b,N,f,x,l,bd,A,b2,J,bE,e,b3,dL,cb] [5,150000000000,75256124562,6062606253,150000000050,1809458825,2665473000,32561694229,24250440012,38624317482,12125242506,19362811703,3083894950,3191718890,24250459012,12125229506],p [d,c,j,b,f,x,l,bd,A,b2,J,bE,e,b3,dL,cb] [2,bN,6062606253,dw,ci,b4,cq,5749550188,dD,11812163241,e9,5320082180,cd,ce,12125226106,6062613053],p [d,c,j,b,N,f,t,A,J,bE,e,b3,M,dL,cb,bh] [2,bN,8016848503,28097947810,4429544516,ci,d7,22116114917,6074426258,46662586726,cd,ce,dG,59084312220,15066485510,bj],p [d,c,j,b,N,f,x,t,A,bE,e,b3,M,dL,cb,bJ] [2,bN,1566025202,24980892884,7546599442,ci,22811942,d7,28247571030,55625948490,cd,ce,dG,61357325292,18411659856,350485794],p [d,c,g,i,j,b,f,bo,b2,J,cv,bK,y,cm,b0,h3] [4,w,q,13187480824,41621241732,B,o,6979051154,14294830834,31488282712,bF,65140519300,-17878242563,b8,r,3657889840],p [d,c,g,j,b,f,dM,bo,A,b2,J,cv,bK,y,b0,h4] [4,w,q,61807491930,B,o,b8,17112020574,24688328662,bb,1009685810,b8,37716433802,-6297706083,r,bc],p [d,c,g,j,b,dM,bo,A,b2,J,cv,bK,y,cm,b5,bI] [4,w,q,51945241830,B,bO,13380358374,18024646162,15209303294,9805746710,d0,50244156902,-10562462883,bC,o,r],p [d,c,g,j,b,f,bo,A,b2,J,cv,bK,y,bk,cm,b0] [12,bv,bx,146691000890,bB,bw,18193736082,85166002126,45627909882,18443570610,bu,161706140226,fe,bO,bM,bz],p [d,c,g,j,b,bo,A,b2,J,cv,bK,y,bk,cm,b5,bI] [12,bv,bx,146691000890,bB,18193736082,85166002126,45627909882,18443570610,bu,161706140226,fe,bO,bM,bw,bz],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,y,bk,d8,b0] [3,dH,dr,e3,ep,eu,dI,en,bM,ew,ej,ec,fc,bj,cG,ds],p [d,c,g,i,j,b,ba,l,bd,A,b2,y,bk,d8,b5,bI] [3,dH,dr,e3,ep,eu,en,bM,ew,ej,ec,fc,bj,cG,dI,ds],p [d,c,g,I,i,j,W,b,f,t,J,y,M,dN,b0,bQ] [4,w,q,e7,70004278896,69125015872,cz,B,o,b7,cM,be,bb,b4,r,bF],p [d,c,g,I,i,j,W,b,f,ba,t,J,y,M,b0,eK] [4,w,q,43866637312,dF,bD,cN,B,o,bF,b7,cM,be,bb,r,b4],p [d,c,g,i,j,b,f,ba,l,bd,b2,J,bK,y,b0,g9] [4,w,q,32935851372,bD,B,o,bF,bc,cN,cz,17012612112,21713507500,be,r,b4],p [d,c,g,I,i,j,W,b,f,t,J,y,M,cb,b0,d9] [4,w,q,22153131412,ct,bD,dk,B,o,b7,cs,be,bb,cc,r,b4]]
@[reducible] def c11:List FQ.C:=[p [d,c,g,I,i,j,W,b,f,ba,t,J,y,M,b0,ga] [12,bv,bx,8556711836,101445307188,229088553516,dE,bB,bw,eb,dC,116178358836,-31921221789,dB,bz,bj],p [d,c,g,I,i,j,W,b,f,ba,t,J,y,M,b0,gb] [24,720000000000,14802695760,46064764872,260793296776,458177107032,127643291928,390329907912,720000000240,eb,e5,261308058872,-63842443578,94454387364,15320250672,bj],p [d,c,g,I,i,j,W,b,ba,t,J,y,M,dN,b5,bI] [4,w,q,e7,dF,bD,cN,B,bF,b7,cM,be,bb,b4,o,r],p [d,c,g,i,j,W,b,f,l,bd,b2,J,y,da,b0,bQ] [4,w,q,32935851372,40173674672,32570260450,B,o,bc,57463055288,46606303938,dJ,be,b4,r,bu],p [d,c,g,I,i,W,b,f,ba,t,A,J,y,M,b0,eK] [4,w,q,120229488484,dF,cN,B,o,bF,b7,bD,cM,be,bb,r,b4],p [d,c,g,I,i,j,W,b,f,ba,t,J,y,M,b0,g9] [4,w,q,439625512,33815102396,bD,cz,B,o,bF,b7,38726119612,be,bb,r,b4],p [d,c,g,i,j,W,b,f,t,A,J,y,M,da,b0,d9] [4,w,q,26577267096,67755182559,28511717288,B,o,b7,1369833313,38726119612,be,bb,bj,r,bj],p [d,c,g,I,i,W,b,f,ba,t,A,J,y,M,b0,gb] [24,720000000000,14802695760,504241871904,260793296776,127643291928,390329907912,720000000240,eb,e5,458177107032,261308058872,-63842443578,94454387364,15320250672,bj],p [d,c,g,i,j,b,ba,l,bd,A,b2,J,y,da,b5,bI] [4,w,q,32935854572,51030429222,B,bu,bc,bm,10856751350,bm,dJ,be,b4,o,r],p [d,c,g,i,j,W,b,f,t,A,J,y,M,cb,dO,b0] [4,w,q,ct,eB,dk,B,o,b7,e4,cs,be,bb,cc,b4,r],p [d,c,g,i,j,W,b,t,A,J,y,M,cb,dO,b5,bI] [4,w,q,ct,eB,dk,B,b7,e4,cs,be,bb,cc,b4,o,r],p [d,c,g,W,b,f,bo,t,A,y,M,bh,b9,b0,eL,bQ] [40,fh,24671159600,863273337635,fL,fi,251831626405,cr,240067086640,fb,157423978940,5639788401,991893731340,25533751120,dl,467163541070],p [d,c,g,I,i,j,W,b,f,t,J,y,M,bh,b0,d9] [44,1320000000000,27138275560,124260163082,466057985256,818277856992,234012701868,715604831172,1320000000440,196622539234,483889998132,-117044479893,173166376834,cA,28087126232,5790268240],p [d,c,g,W,b,f,bo,t,A,y,M,bh,b9,b0,eM,bQ] [80,2400000000000,49342319200,1670615033805,1301099693040,2400000000800,399790204375,fB,607977925200,-212808145260,314847957880,9681529903,1792021834800,51067502240,et,822463799210],p [d,c,g,I,i,j,W,b,f,t,J,y,M,bh,b0,eN] [44,1320000000000,27138275560,124260163082,466057985256,818277856992,234012701868,715604831172,1320000000440,196622539234,483889998132,-117044479893,173166376834,cA,28087126232,5790268240],p [d,c,g,W,b,f,bo,t,A,y,M,bh,b9,b0,eO,bQ] [160,4800000000000,98684638400,3341230067610,2602199386080,4800000001600,735658532790,714991051760,1247916788380,-425616290520,629695915760,19363059806,3552082731620,102135004480,dl,1612966660440]]
@[reducible] def c12:List FQ.C:=[p [d,c,g,W,b,f,bo,t,A,y,M,bh,b9,b0,eP,bQ] [1040,31200000000000,641450149600,21694024735980,0xf622a9af330,31200000010400,5125360546420,4647441836440,7903713027600,-2766505888380,4093023452440,fm,23296283852400,663877529120,et,0x9ae45154aa8],p [d,c,g,j,W,b,ba,t,A,y,bk,M,bh,b9,b5,bI] [100,cB,cK,fH,fJ,cx,cR,fG,cU,e1,cZ,fD,cT,ff,cC,cL],p [d,c,g,j,b,f,l,y,bh,bG,bZ,b6,bP,ca,b0,eL] [40,fh,24671159600,240067086640,fL,fi,21323784000,fb,5639788401,991893731340,467163541070,fB,491898713045,1115104964040,25533751120,dl],p [d,c,g,j,b,f,l,y,bh,bG,bZ,b6,bP,ca,b0,eM] [80,2400000000000,49342319200,607977925200,1301099693040,2400000000800,42647568000,-212808145260,9681529903,1792021834800,822463799210,714991051760,0xeaa3a95027,2070405238180,51067502240,et],p [d,c,g,j,b,f,l,y,bh,bG,bZ,b6,bP,ca,b0,eN] [40,fh,24671159600,303988962600,fL,fi,21323784000,fb,5639788401,896010917400,403241665110,fB,491898713045,0xed4e5fcbd4,25533751120,dl],p [d,c,g,j,b,f,l,y,bh,bG,bZ,b6,bP,ca,b0,eO] [160,4800000000000,98684638400,1247916788380,2602199386080,4800000001600,85295136000,-425616290520,19363059806,3552082731620,1612966660440,1429982103520,1983575321170,4076888600400,102135004480,dl],p [d,c,g,j,b,f,l,y,bh,bG,bZ,b6,bP,ca,b0,eP] [1040,31200000000000,641450149600,7903713027600,0xf622a9af330,31200000010400,554418384000,-2766505888380,fm,23296283852400,0x9ae45154aa8,9294883672880,0xbd9914d5884,26819385282400,663877529120,et],p [d,c,g,j,b,l,y,bk,bh,bG,bZ,b6,bP,ca,b5,bI] [100,cB,cK,fO,cx,eA,e1,cZ,cT,fv,cR,fP,cU,fy,cC,cL],p [d,c,g,I,W,b,f,l,bd,A,b2,y,bJ,b0,eL,bQ] [100,cB,cK,511591801145,1745287839960,cx,cC,eA,1416801861620,712963484620,1155270338160,-266010181575,16919365203,cL,e8,1196107794680],p [d,c,g,I,b,f,ba,t,A,b2,J,bK,y,M,b0,eK] [4,w,q,81608431386,B,o,bF,11076564906,bD,cN,22258192326,45419268486,be,8944186506,r,b4],p [d,c,g,i,j,W,b,f,ba,l,bd,b2,J,y,b0,h7] [4,w,q,18460180772,61887180572,7237836900,B,o,bu,bc,21273878788,28511715688,dJ,be,r,b4],p [d,c,g,I,i,W,b,f,t,A,J,y,M,bJ,b0,d9] [4,w,q,88744904929,ct,cz,B,o,b7,bD,cs,be,bb,217135059,r,506648471],p [d,c,g,I,i,W,b,f,ba,t,A,J,y,M,b0,ga] [12,bv,bx,237645265352,101445307188,dE,bB,bw,eb,dC,229088553516,116178358836,-31921221789,dB,bz,bj],p [d,c,g,j,W,b,f,l,bd,A,b2,y,bJ,b0,eM,bQ] [60,dp,cE,311655972875,0xeee37ac06a,975824769780,cy,cD,807773087280,144327471025,672008188050,-159606108945,9681529903,cF,e8,689459323680],p [d,c,g,I,i,j,W,b,f,t,J,y,M,bJ,b0,d9] [4,w,q,12382053757,ct,bD,cz,B,o,b7,cs,be,bb,217135059,r,506648471],p [d,c,g,I,i,j,W,b,f,t,J,y,M,bJ,b0,eN] [4,w,q,12382053757,ct,bD,cz,B,o,b7,cs,be,bb,217135059,r,506648471]]
@[reducible] def c13:List FQ.C:=[p [d,c,g,j,W,b,f,l,bd,A,b2,y,bJ,b0,eO,bQ] [360,0x9d29229e000,222040436400,1905192528660,6120855443370,5854948618680,0x9d29229ee10,191914056000,4823134062740,854212595680,4020296897830,-957636653670,58089179418,229803760080,e8,4113251481140],p [d,c,g,j,W,b,f,l,bd,A,b2,y,bJ,b0,eP,bQ] [800,24000000000000,493423192000,4163247791980,0xc712e64b030,0xbd55bd9a760,24000000008000,426475680000,0x9cba85f5280,1916531460020,8960109174000,-2128081452600,fm,510675022400,e8,9192790982400],p [d,c,g,i,j,b,ba,l,bd,A,b2,y,bk,bJ,b5,bI] [240,fM,fp,5151011700,fx,fC,fz,fk,fF,fu,fj,-626672205310,2350446094,cG,fN,fq],p [d,c,g,j,b,f,dM,bo,gc,A,b2,J,bK,bL,cm,bi] [4,w,q,48365296370,B,o,bO,11590385644,d0,21604591622,9839385104,13385692170,53824102362,-10562462883,bC,r],p [d,c,g,j,b,f,bo,gc,A,b2,J,bK,bL,bk,cm,bi] [12,bv,bx,124977494990,bB,bw,7336983132,bu,106879508026,13057651032,40157076510,183419646126,fe,bO,bM,bz],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,bL,bk,d8,bi] [3,dH,dr,e3,ep,eu,dI,en,bM,ew,ej,ec,fc,bj,cG,ds],p [d,c,g,I,i,j,W,b,f,ba,t,J,bL,M,dN,bi] [4,w,q,e7,dF,bD,cN,B,o,bF,b7,cM,be,bb,b4,r],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,J,bL,da,bi] [4,w,q,32935854572,51030429222,B,o,bu,bc,bm,10856751350,bm,dJ,be,b4,r],p [d,c,g,i,j,W,b,f,t,A,J,bL,M,cb,dO,bi] [4,w,q,ct,eB,dk,B,o,b7,e4,cs,be,bb,cc,b4,r],p [d,c,g,j,W,b,f,ba,t,A,bL,bk,M,bh,b9,bi] [100,cB,cK,fH,fJ,cx,cC,cR,fG,cU,e1,cZ,fD,cT,ff,cL],p [d,c,g,j,b,f,l,bL,bk,bh,bG,bZ,b6,bP,ca,bi] [100,cB,cK,fO,cx,cC,eA,e1,cZ,cT,fv,cR,fP,cU,fy,cL],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,bL,bk,bJ,bi] [240,fM,fp,5151011700,fx,fC,fN,fz,fk,fF,fu,fj,-626672205310,2350446094,cG,fq],p [d,c,g,i,j,b,f,dM,bo,b2,J,cv,bK,bR,cm,bi] [4,w,q,36049292324,69969887992,B,o,bO,13380358374,15209303294,27830392872,d0,32219510740,10562462883,bC,r],p [d,c,g,i,j,b,f,bo,b2,J,cv,bK,bR,bk,cm,bi] [12,bv,bx,170332004252,231857003016,bB,bw,18193736082,45627909882,103609572736,bu,76540138100,35345278489,bO,bM,bz],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,bR,bk,d8,bi] [3,dH,dr,e3,ep,eu,dI,en,bM,ew,ej,ec,16146182287,bj,cG,ds],p [d,c,g,I,i,j,W,b,f,ba,t,J,bR,M,dN,bi] [4,w,q,e7,dF,bD,cN,B,o,bF,b7,cM,cw,bb,b4,r]]
@[reducible] def c14:List FQ.C:=[p [d,c,g,i,j,b,f,ba,l,bd,A,b2,J,bR,da,bi] [4,w,q,32935854572,51030429222,B,o,bu,bc,bm,10856751350,bm,dJ,cw,b4,r],p [d,c,g,i,j,W,b,f,t,A,J,bR,M,cb,dO,bi] [4,w,q,ct,eB,dk,B,o,b7,e4,cs,cw,bb,cc,b4,r],p [d,c,g,j,W,b,f,ba,t,A,bR,bk,M,bh,b9,bi] [100,cB,cK,fH,fJ,cx,cC,cR,fG,cU,250029712585,cZ,fD,cT,ff,cL],p [d,c,g,j,b,f,l,bR,bk,bh,bG,bZ,b6,bP,ca,bi] [100,cB,cK,fO,cx,cC,eA,250029712585,cZ,cT,fv,cR,fP,cU,fy,cL],p [d,c,g,i,j,b,f,ba,l,bd,A,b2,bR,bk,bJ,bi] [240,fM,fp,5151011700,fx,fC,fN,fz,fk,fF,fu,fj,626672205310,2350446094,cG,fq],p [h,V,bY,D,h9,b,N,e,x,l,bp,bS,b5,z,db,gd] [1,cj,5635948021,5635950741,5742616719,16157080985,106665178,ch,bj,bC,d7,cg,41790928221,20635948141,9044053325,ck],p [h,V,D,b,N,e,x,bq,t,bp,bS,b5,z,y,db,bf] [4,q,10880,d3,d6,o,b8,eo,bc,du,w,182477357468,cJ,cu,dA,r],p [h,V,D,b,N,e,x,bq,t,bp,z,y,db,dP,eQ,bf] [4,q,10880,d3,d6,o,b8,eo,bc,du,cJ,cu,dA,182477357468,-120000000000,r],p [h,V,D,b,N,e,x,bq,t,bp,z,y,db,eR,eS,bf] [4,q,10880,d3,d6,o,b8,eo,bc,du,cJ,cu,dA,-142477357468,40000000000,r],p [h,V,D,b,N,e,x,bq,t,bp,z,y,db,eT,eU,bf] [4,q,10880,d3,d6,o,b8,eo,bc,du,cJ,cu,dA,62477357468,w,r],p [h,D,b,N,e,x,bq,t,bS,b5,z,hb,dQ,bL,b3,bf] [4,71499101976,d3,d6,o,b8,dv,bc,w,110978266372,87666055984,16166980088,du,cu,q,r],p [h,c,I,D,b,N,e,x,l,bd,eV,z,bT,b1,hd,gf] [2,bN,8083490044,13193863653,ek,3402571963,ci,b4,cq,4041741502,21916517796,43833027992,cu,12594356858,cd,ce],p [h,c,V,i,bn,N,e,x,l,z,b1,bU,bH,b6,dc,eH] [4,w,q,377760939368,15347290208,80402274860,o,b8,bc,176151827928,25188713716,-17440528425,r,bm,116151827448,216956375568],p [h,c,V,I,D,b,e,x,l,b1,bU,bH,b9,b6,dc,gg] [2,bN,cd,47874776534,6000,dw,ci,b4,cq,12594356858,1330020145,ce,59999994000,b7,b7,e9],p [h,c,V,I,D,b,N,e,x,z,b1,cQ,bV,gh,b6,cP] [4,w,q,16166980088,71499101976,d3,d6,o,b8,87666055984,25188713716,cu,r,dA,dv,bc]]
@[reducible] def c15:List FQ.C:=[p [h,V,I,D,bl,b,N,e,x,l,bg,bS,b5,z,hf,dd,gd] [60,cE,cX,cS,cV,d5,cW,cy,bu,cD,cr,dp,fw,d4,37036469793,dz,cF],p [h,V,I,D,bl,b,N,e,x,l,bg,bS,b5,z,y,dd,bf] [60,cE,cX,cS,cV,d5,cW,cy,bu,cD,cr,dp,fw,d4,cl,dz,cF],p [h,V,I,D,bl,b,N,e,x,l,bg,z,y,dd,dP,eQ,bf] [60,cE,cX,cS,cV,d5,cW,cy,bu,cD,cr,d4,cl,dz,fw,-1800000000000,cF],p [h,V,I,D,bl,b,N,e,x,l,bg,z,y,dd,eR,eS,bf] [60,cE,cX,cS,cV,d5,cW,cy,bu,cD,cr,d4,cl,dz,-1611163934916,fK,cF],p [h,V,I,D,bl,b,N,e,x,l,bg,z,y,dd,eT,eU,bf] [60,cE,cX,cS,cV,d5,cW,cy,bu,cD,cr,d4,cl,dz,411163934916,dp,cF],p [h,V,D,b,e,l,bA,t,bp,bg,bS,b5,z,dQ,eW,bR,bf] [4,q,46532285028,B,o,1737222,b8,2130641178,27145569052,b8,w,94811286284,91406851888,29959284348,er,6297706083,r],p [h,V,D,b,e,l,bA,t,bp,bg,bS,b5,z,dQ,eW,hg,bf] [4,q,46532285028,B,o,1737222,b8,2130641178,27145569052,b8,w,94811286284,91406851888,29959284348,er,6297706083,r],p [h,V,D,b,e,l,bA,t,bp,bg,bS,b5,z,dQ,eW,de,bf] [4,q,46532285028,B,o,1737222,b8,2130641178,27145569052,b8,w,94811286284,91406851888,29959284348,er,6297706083,r],p [h,c,b,N,e,x,bq,t,bp,b5,z,eX,bT,b3,dR,hh,bH] [1,cg,14242878132,2020868031,ch,bj,eF,bC,6916513876,15619339367,15000000120,639164099,2720,cj,d1,d1,ck],p [h,c,b,N,e,x,bq,t,bp,b5,z,eX,bT,dS,dR,hi,bV] [1,cg,14242878132,2020868031,ch,bj,eF,bC,6916513876,15619339367,15000000120,639164099,2720,cj,d1,d1,ck],p [h,c,b,N,e,x,bq,t,bp,z,eX,bT,b1,dS,dR,hj,bV] [1,cg,14242878132,2020868031,ch,bj,eF,bC,6916513876,15000000120,639164099,2720,6297178429,cj,d1,d1,ck],p [h,D,b,N,e,x,t,bp,hk,eV,bS,z,bT,hl,dP,hm,dR] [2,12748802442,ek,3402571963,ci,b4,cq,445061211,eF,13387966541,bN,43387966781,cu,cd,62553375510,ce,3786933092],p [h,c,i,bl,N,e,x,l,bg,b5,z,gj,hn,U,bL,b3,bf] [12,bv,426079535380,10292318036,54945040308,bw,cH,6397135200,bm,156737513748,250109958264,70109956824,186261816912,-116151827448,52319782677,bx,bz],p [h,c,V,D,b,e,x,l,U,b1,bU,bH,gk,b9,b6,dT,gl] [4,w,q,12000,B,o,b8,bc,cf,73689611740,e2,r,144250451092,fg,bm,cJ,cf],p [h,c,V,bY,i,j,N,e,x,l,b5,U,bU,bH,b6,dT,gm] [4,w,q,181024472168,270329907912,130109957304,B,o,b8,bc,316640296172,-170914504944,ek,r,bm,ei,fs],p [h,c,V,i,b,N,e,bq,U,b1,bU,bH,eH,gn,br,hp,dc] [4,w,q,18966473760,30313369212,34741615440,o,cz,bF,39664384316,-596987095,r,358209008,123253333208,b8,3657889840,56015497428]]
@[reducible] def c16:List FQ.C:=[p [h,c,V,j,b,N,e,x,bq,U,b1,bU,bH,b9,gn,br,dc] [4,w,q,10125215208,47198100648,17856884004,o,bO,cY,2665473000,30519659716,194924039,r,38447236776,110940964072,bC,48275490592],p [h,c,V,I,D,b,e,x,bq,U,b1,bU,bH,b9,gg,br,hq] [1,cg,cj,15666368370,6397138200,dm,ch,228618115,7604651647,666368250,7629914929,1164786260,ck,29999997000,13392663003,133273650,7604651647],p [h,c,V,D,b,e,l,bA,z,U,b1,bU,bH,bG,go,b6,dc] [4,w,q,129774792492,B,o,bc,b8,174649359352,er,108431221180,-6297706083,r,-54649371352,40173686672,bm,113201791812],p [h,c,I,D,bl,b,N,e,x,l,bg,b5,z,U,hr,b3,dU] [60,dp,cX,cS,cV,d5,cW,cy,bu,cD,cr,411163934916,d4,-394497320328,cl,cE,cF],p [h,c,V,i,bl,b,e,x,l,bg,b5,z,gj,U,cQ,bV,ht] [6,dn,dx,54250470932,17874781734,25457245432,dq,cA,el,b7,105841277028,72125213546,36062615773,-71812173801,12927449942,dy,53937402947],p [h,c,V,I,D,b,e,x,l,z,U,b1,cQ,bV,gh,b6,gl] [4,w,q,24250463092,w,B,o,b8,bc,fg,cf,73689611740,e2,r,84250450612,bm,cf],p [h,c,V,I,D,b,N,e,x,l,b5,z,U,cQ,bV,b6,gm] [20,fK,12335579800,37001864848,94497296328,ei,84250450612,600000000200,bF,10661892000,137054644972,262998137552,-131499106776,dt,12766875560,cr,131499106776],p [h,c,V,bY,i,j,bn,N,e,l,bA,b5,U,cQ,bV,b6,hu] [4,w,q,216026316612,184786433236,19993268880,40827538956,105882523608,o,bc,b8,249390036316,-137289375016,46643555721,r,bm,138736942076],p [h,c,V,I,b,N,e,x,bq,bp,b5,z,U,cQ,bV,fZ,gp] [20,fK,12335579800,131499161176,ei,84250450612,600000000200,bF,84250466612,94497296328,137054644972,168500841224,-131499106776,dt,12766875560,10661892000,131499106776],p [h,c,j,b,e,bW,U,b1,bs,b3,br,bt,df,hv,cO,b9,b6] [12,bv,103150219296,bB,bw,103866637312,333313417836,326726427572,-53634727689,bx,cH,bz,305580144652,10973669520,369401790616,256849744704,85768985004],p [h,c,b,e,bA,U,b1,bs,b3,br,bt,df,cO,b9,b6,hw,eY] [316,9480000000000,5139343787508,9480000003160,69483230880,293856065180,2577620513924,430535231795,194902160840,44874566860,201716633848,5033856103100,7270358627192,9479999052000,2375468985852,11040373840,5148202188928],p [h,c,j,b,e,bA,U,b1,bs,b3,br,bt,df,cO,b9,b6,eY] [4,w,2760093460,B,o,bO,d0,32348604636,5344999385,q,bC,r,63579945940,92169607608,117239894540,cY,63629849072],p [h,c,b,e,bW,U,b1,bs,b3,br,bt,df,hy,cO,b9,b6,eY] [1,cg,dm,ch,2132379400,7063506450,11894673729,-434498290,cj,133273650,ck,17798747770,228618115,25403399417,29999997000,7604651647,6995524803],p [h,c,i,b,e,bA,z,U,dg,b1,bs,b3,br,bt,dh,b6,eZ] [8,eg,212567781660,fl,eh,1828944920,452567757660,7159890920,89409514148,422335265864,-101071893915,ev,cq,ez,146588837484,60837213176,319787872596],p [h,c,b,e,bA,z,U,b1,bs,b3,br,bt,dh,b9,b6,hz,f0] [128,3840000000000,2081759508864,3840000001280,118672632868,2860017929308,203967768868,1213974376648,238097115931,78947710720,17059027200,81708003584,736050145080,979981686692,973395410816,89409514148,3019659825932],p [h,c,i,b,e,z,U,dg,b1,bs,b3,br,bt,dh,b6,hA,eZ] [8,eg,302186082740,fl,eh,542186058740,5330946000,118672632868,535729850904,-139022501005,ev,cq,ez,179509846044,60837213176,1828944920,486221860316]]
@[reducible] def c17:List FQ.C:=[p [h,c,I,b,e,bA,z,U,b1,bs,b3,br,bt,dh,b9,b6,f0] [4,w,89409514148,B,o,bO,2760093460,d0,32348604636,5344999385,q,bC,r,28589661668,117239894540,cY,63629849072],p [h,c,b,e,bA,bq,z,U,dg,b1,bs,b3,br,bt,b9,eZ,hB] [4,w,B,o,bO,cY,104126514260,d0,20273284160,113441741276,-19996605815,q,bC,r,15873473740,37736571728,48862945828],p [h,c,I,b,e,bA,bq,z,U,b1,bs,b3,br,bt,b9,gp,f0] [8,eg,121639704960,fl,eh,1828944920,60837213176,5520186920,-21429770748,7517885936,17837414187,ev,cq,ez,234479789080,28589661668,155849359812],p [h,c,b,e,t,U,b1,bs,b3,M,dV,f1,bt,cO,b9,df,hD] [4,w,B,o,b7,e9,49439162728,e2,q,bb,12125218506,6000,r,95749571068,119999982000,47874793974,b8],p [h,c,D,b,e,t,z,U,b1,bs,b3,M,dV,dW,bt,b9,dh] [4,w,50874986208,B,o,b7,81273882468,30219812756,85628339228,be,q,bb,22981977456,b4,r,38726105532,44255859444],p [h,c,j,b,e,l,z,U,bX,b1,bs,b3,dW,bt,bG,go,b6] [4,w,8132826384,B,o,bc,cJ,15467859608,37733930604,d2,be,q,b4,r,-99068561280,8230024308,bm],p [h,c,bY,bl,b,e,t,bW,U,b1,bs,b3,M,hE,f2,bt,b9] [4,w,62489475417,3399105694,B,o,b7,26104800602,cM,d2,be,q,bb,39880978433,b4,r,174356637033],p [h,c,I,i,b,e,t,z,bW,U,b1,bs,b3,M,f3,f4,bt] [12,bv,33504203248,fr,bB,bw,dC,fI,fo,fE,fA,-53634727689,bx,dB,dE,cH,bz],p [h,c,V,I,D,b,e,bA,bg,z,bW,U,bX,b1,de,br,bf] [12,bv,bx,26344361712,265835916,bB,bw,2743417380,cY,229854270100,65458793992,176697611768,24931771828,167126188716,31687388649,bM,bz],p [h,c,V,i,b,e,t,z,U,bX,b1,de,M,dV,f1,dW,bf] [4,w,q,82316918892,B,o,b7,76168455324,15467859608,29503906296,d2,cw,bb,97197924,8132826384,b4,r],p [h,c,V,bY,b,e,t,z,bW,U,bX,dg,b1,de,M,f2,bf] [4,w,q,22608496984,B,o,b7,bD,7245713970,14499306610,14528201857,7729990469,d2,cw,bb,b4,r],p [h,c,V,I,i,b,e,t,z,bW,U,b1,de,M,f3,f4,bf] [12,bv,bx,33504203248,fr,bB,bw,dC,fI,fo,fE,fA,53634727689,dB,dE,cH,bz],p [h,c,V,I,D,b,e,bA,bg,z,bW,U,bX,b1,dX,br,bf] [12,bv,bx,26344361712,265835916,bB,bw,2743417380,cY,229854270100,65458793992,176697611768,24931771828,167126188716,31687388649,bM,bz],p [h,c,V,i,b,e,t,z,U,bX,b1,dX,M,dV,f1,dW,bf] [4,w,q,82316918892,B,o,b7,76168455324,15467859608,29503906296,d2,cw,bb,97197924,8132826384,b4,r],p [h,c,V,bY,b,e,t,z,bW,U,bX,dg,b1,dX,M,f2,bf] [4,w,q,22608496984,B,o,b7,bD,7245713970,14499306610,14528201857,7729990469,d2,cw,bb,b4,r],p [h,c,V,I,i,b,e,t,z,bW,U,b1,dX,M,f3,f4,bf] [12,bv,bx,33504203248,fr,bB,bw,dC,fI,fo,fE,fA,53634727689,dB,dE,cH,bz]]
@[reducible] def c18:List FQ.C:=[p [h,V,I,i,bl,b,N,e,x,l,bg,z,U,bX,hF,eQ,dU] [6,dx,44472221451,24682899083,1485063346,87374761089,10207715889,dq,cA,el,b7,45527779269,fd,dt,-180936608706,-180000000000,dy],p [h,V,I,i,bl,b,N,e,x,l,bg,z,U,bX,eR,eS,dU] [6,dx,44472221451,24682899083,1485063346,87374761089,10207715889,dq,cA,el,b7,45527779269,fd,dt,-120936608706,bN,dy],p [h,V,I,i,bl,b,N,e,x,l,bg,z,U,bX,eT,eU,dU] [6,dx,44472221451,24682899083,1485063346,87374761089,10207715889,dq,cA,el,b7,45527779269,fd,dt,936608706,dn,dy]]
@[reducible] def c19:List FQ.C:=[p [h,c,I,i,bl,b,N,e,x,l,bg,b5,z,bT,b3,di,hH,bH] [30,eD,ea,ef,e6,es,ey,eE,cc,ed,eC,ft,em,cl,18503369700,cI,cI,ee],p [h,c,I,i,bl,b,N,e,x,l,bg,b5,z,bT,dS,di,hI,bV] [30,eD,ea,ef,e6,es,ey,eE,cc,ed,eC,ft,em,cl,18503369700,cI,cI,ee],p [h,c,I,i,bl,b,N,e,x,l,bg,b5,z,bT,dS,di,hJ,bV] [30,eD,ea,ef,e6,es,ey,eE,cc,ed,eC,ft,em,cl,18503369700,cI,cI,ee],p [h,c,I,D,bl,b,N,e,x,l,bg,eV,z,bT,gq,b1,di,gf] [18,540000000000,70494649730,76593446263,31862152186,262124283267,30623147667,540000000180,6514051770,9595702800,12545935094,123235181364,322740533794,20555221611,11102021820,24533037162,11102021820,11490188004],p [h,I,i,bl,b,N,e,x,l,bg,bS,z,bT,b3,gq,dP,hK,di] [30,ea,ef,e6,es,ey,eE,cc,ed,eC,eD,em,cl,7491831339,11011538361,1105581967458,ee,cI],p [h,c,V,D,b,e,x,hL,U,b1,bU,bH,gk,b9,b6,dT,cP,hM] [4,w,q,12000,B,o,b8,cf,cf,73689611740,e2,r,144250451092,fg,dv,cJ,bc,cf],p [h,c,V,bY,i,j,N,e,x,hN,b5,U,bU,bH,b6,dT,cP,hO] [4,w,q,181024472168,270329907912,130109957304,B,o,b8,fs,316640296172,-170914504944,ek,r,dv,ei,bc,fs]]
end _F639_0
private theorem _k0:FQ.allOk 1 _F639_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F639_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F639_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F639_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F639_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F639_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F639_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F639_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F639_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 14 _F639_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 15 _F639_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F639_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 15 _F639_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 15 _F639_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 15 _F639_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 16 _F639_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 16 _F639_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 16 _F639_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 16 _F639_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 17 _F639_0.c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x141hh0u0r1:MixRules62 .psi 256 ⟨16263749163,3000,-29999997000,3402571963,11597428437,-15000000000,-2660040290,0,30000000000,30000000120,361891765,533094600,-6297178429,30000000010,616778990,0,0⟩ 638343778:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have k1:=h.limit;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,t3,w1⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases splitGap53 h.modT (by decide) (0) with q6|q6
     ·exact FQ.g14 _k9 0 u4 u2 k3 k5 k2 x9 ez ezr erz q3 q9 y8 q0 q6
     ·rcases step53 r (0) with q5|q5
      ·rcases step53 k (-1) with q1|q1
       ·exact FQ.g14 _k9 1 u4 u0 u2 u7 k5 k2 x9 ez ezr q9 q4 y8 q6 q1
       ·exact FQ.g14 _k9 2 u4 u6 k3 k2 x9 re un ezr q3 q9 y8 q6 q5 q1
      ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
       ·exact FQ.g14 _k9 3 u4 k3 k5 k2 x9 ez ezr erz q3 q9 y8 q6 q5 q1
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact False.elim (FQ.f1 _k0 0 q0 w3)
    ·rcases step53 r (0) with q6|q6
     ·rcases step53 k (-1) with q5|q5
      ·exact FQ.g14 _k9 4 u4 u0 u2 u7 k5 k2 x9 ut ez q9 q4 y8 q0 q5
      ·exact FQ.g14 _k9 5 u4 u6 k3 k2 x9 x6 re un ezr q3 q9 y8 q6 q5
     ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
      ·exact FQ.g14 _k9 6 u4 h.q.he.2 k3 k2 x9 ut ez erz q3 q9 y8 q0 q6 q5
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q5
       exact FQ.g15 _k10 0 u4 u6 k3 k2 x9 x6 q3 q9 y8 q7 q5 y4 t6 ve vr
    ·exact FQ.g15 _k10 1 u4 k3 k5 k2 x9 x6 un ez ezr erz q3 q9 y8 q7 y5
    ·exact FQ.g15 _k10 2 u4 u3 k3 k2 x9 x6 un ez ezr erz q3 q9 y8 q7 y5
    ·exact FQ.g15 _k10 1 u4 k3 k5 k2 x9 x6 un ez ezr erz q3 q9 y8 q7 y5
    ·exact FQ.g15 _k10 3 u4 u3 k3 k5 k2 ut ez erz q3 q9 y8 q0 q7 y5 q8
    ·exact FQ.g15 _k10 4 u4 u3 k3 k5 k2 x9 ut ez q3 q9 y8 q0 q7 y5 q8
   ·exact FQ.g14 _k9 7 u4 u2 k3 k5 x9 x6 un ez ezr erz q3 q9 y8 t0
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k6 0 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q5|q5
      ·exact FQ.g15 _k10 5 u4 u5 u2 u3 k3 k2 re ezr erz az hz.hw q3 q7 q2 q5
      ·exact FQ.g15 _k10 6 u4 u5 u3 k3 k2 x8 re ez ezr erz az hz.hw q3 q2 q5
     ·exact FQ.g15 _k10 7 u4 u5 u3 k3 x8 re ez ezr erz az hz.hw q3 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·exact FQ.g15 _k10 8 u4 u5 u3 k3 k2 re ez ezr erz az hz.hw q3 q4 q2 y4
      ·exact FQ.g15 _k10 9 u4 u5 u3 k3 re ez ezr erz az hz.hw q3 q4 q2 y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g15 _k10 10 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
     ·exact FQ.g15 _k10 11 u4 u5 u2 u3 k3 k1 x6 un ez ezr q3 q4 q7 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·exact FQ.g15 _k10 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5
      ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
      ·exact FQ.g15 _k10 14 u4 u5 u2 u3 k3 k2 k1 x6 un ezr erz hz.hw q3 q2 y4
      ·exact FQ.g15 _k10 15 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 y5 q2 q5
      ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
      ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
     ·exact FQ.g15 _k11 2 u4 u5 u0 u2 u3 u7 k3 k1 ut erz q3 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·exact FQ.g15 _k11 3 u4 u5 u2 u3 u7 k3 k2 x6 un ezr erz q3 q8 q2 q5
      ·exact FQ.g15 _k11 4 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q5
      ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y4
      ·exact FQ.g15 _k11 6 u4 u5 u2 u3 u7 k3 k2 ut ez erz q3 q0 q8 q2 q5
      ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
      ·exact FQ.g15 _k11 7 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q5
     ·exact FQ.g15 _k11 8 u4 u5 u2 u3 k3 k1 x6 un ez ezr erz q3 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g15 _k11 9 u4 u5 u2 u3 u7 k3 k2 ut ez erz q3 q0 y5 q8 q2
     ·exact FQ.g15 _k11 10 u4 u5 u2 u3 u7 k3 ut ez erz q3 q0 y5 q8 q2 y6
    ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k0 1 q0 y3)
        ·exact False.elim (FQ.f3 _k2 0 q7 y3)
        ·exact FQ.g15 _k11 11 u4 u5 u7 k3 k2 re ut ez q3 q0 q8 q6 y4 q1 y3
        ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 o8
        ·exact FQ.g15 _k11 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 y4 y3
        ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k0 1 q0 y3)
        ·exact False.elim (FQ.f3 _k2 0 q7 y3)
        ·exact FQ.g15 _k11 13 u4 u5 u7 k3 k2 re ut ez q3 q0 q8 q6 y4 o2 y3
        ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 o8
        ·exact FQ.g15 _k11 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 y4 y3
        ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
       ·exact FQ.g15 _k11 14 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 y4 q1
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k0 1 q0 y3)
        ·exact False.elim (FQ.f3 _k2 0 q7 y3)
        ·exact FQ.g15 _k11 15 u4 u5 u7 k3 k2 re ut ez q3 q0 q8 q6 y4 q1 y3
        ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 o8
        ·exact FQ.g15 _k11 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 y4 y3
        ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k0 1 q0 y3)
        ·exact False.elim (FQ.f3 _k2 0 q7 y3)
        ·exact FQ.g15 _k12 0 u4 u5 u7 k3 k2 re ut ez q3 q0 q8 q6 y4 q1 y3
        ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 o8
        ·exact FQ.g15 _k11 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 y4 y3
        ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
        ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 y4 y3
      ·exact FQ.g15 _k12 1 u4 u5 u3 u7 k3 k1 ut ez q3 q4 q0 q8 q6 y4 o0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k12 2 u4 u5 u3 k3 k2 x6 q3 q8 q6 q2 t5 ve vr y4 q1
       ·exact FQ.g15 _k12 3 u4 u5 u3 k3 k2 x6 q3 q8 q6 q2 t5 ve vr y4 o2
       ·exact FQ.g15 _k12 4 u4 u5 u3 k3 k2 x6 q3 q8 q6 q2 t5 ve vr y4 q1
       ·exact FQ.g15 _k12 5 u4 u5 u3 k3 k2 x6 q3 q8 q6 q2 t5 ve vr y4 q1
       ·exact FQ.g15 _k12 6 u4 u5 u3 k3 k2 x6 q3 q8 q6 q2 t5 ve vr y4 q1
      ·exact FQ.g15 _k12 7 u4 u5 u3 k3 x6 q3 q4 q8 q6 q2 t5 ve vr y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k0 1 q0 q5)
      ·exact False.elim (FQ.f3 _k2 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k12 8 u4 u5 u0 u7 k3 k2 x6 un ez ezr q3 q8 q2 q5 q1
       ·exact FQ.g15 _k12 9 u4 u5 u0 k3 k2 k1 ut ez ezr erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k12 10 u4 u5 u2 u3 u7 k3 k2 k1 x6 un ezr erz q3 q2 q1
       ·exact FQ.g15 _k12 11 u4 u5 u0 u2 u7 k3 k2 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k12 12 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 7 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k12 13 u4 u5 u3 u7 k3 k2 x6 un ez ezr q3 q8 q2 y4 q1
       ·exact FQ.g15 _k10 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g15 _k12 14 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g15 _k12 15 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k13 0 u4 u5 u3 u7 k3 k2 x6 un ez ezr q3 q8 q2 q5 q1
       ·exact FQ.g15 _k11 4 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g15 _k12 14 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k0 1 q0 q1)
       ·exact False.elim (FQ.f3 _k2 0 q7 q1)
       ·exact FQ.g15 _k13 1 u4 u5 u3 u7 k3 k2 x6 un ez ezr q3 q8 q2 q5 q1
       ·exact FQ.g15 _k11 4 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 5 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g15 _k12 14 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k11 0 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k11 1 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g15 _k13 2 u4 u5 u2 u3 k3 k1 x6 un ez ezr q3 q4 q8 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k6 1 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 3 u4 u5 u3 k3 k2 x8 re av ez ezr erz hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k13 4 u4 u5 u3 k3 k2 re av ez ezr erz hz.hw q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 5 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 6 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 7 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr erz q3 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 8 u4 u5 u2 u3 u7 k3 k2 ut ez erz q3 q0 y5 q8 q2
    ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k13 9 u4 u5 u3 u7 k3 k2 k1 ut ez q3 q4 q0 q8 q6 y4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k13 10 u4 u5 u3 k3 k2 x6 q3 q4 q8 q6 q2 t5 ve vr y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 11 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k6 2 u0 u2 u3 h.b0 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 12 u4 u5 u2 u3 k3 k2 x8 re ezr erz az hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k0 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k13 13 u4 u5 u2 u3 k3 k2 re ezr erz az hz.hw q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 14 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k13 15 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k14 0 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr erz q3 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k14 1 u4 u5 u2 u3 u7 k3 k2 ut ez erz q3 q0 y5 q8 q2
    ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k14 2 u4 u5 u3 u7 k3 k2 k1 ut ez q3 q4 q0 q8 q6 y4
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q6
      rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k14 3 u4 u5 u3 k3 k2 x6 q3 q4 q8 q6 q2 t5 ve vr y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k14 4 u4 u5 u2 u3 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9⟩|⟨q4,y1,y9⟩|⟨q4,y1⟩
   ·exact FQ.g14 _k9 8 u4 u5 u6 k3 k2 x9 ut uv uk ez kz kwz q3 y9
   ·exact FQ.g14 _k9 9 u4 u5 u6 k3 x9 ut uv uk ez kz kwz q3 y1 y9
   ·rcases h.vCases with q0|⟨q0,q7,y5,q8,m3,m9⟩
    ·exact FQ.g14 _k9 10 u4 u5 h.q.he.2 k3 k2 x9 um ut uk ez kwz q4 y1 q0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q0
     exact FQ.g14 _k9 11 u4 u5 u3 k3 k2 x9 x6 kz kwz q4 y1 q0 m9 ve
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,t3⟩|⟨q3,q9,t3⟩|⟨q3,q9⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g15 _k14 5 u5 h.q.he.2 u6 h.q.hK k3 k5 k2 x9 x6 uv cm hg ie q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k15 0 u5 u0 u6 u8 k3 k5 k2 x9 x6 av cm hg ie q3 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g15 _k14 6 u5 u6 k3 k5 k2 x9 um ut uv cm hg ie q3 q4 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k14 7 u5 u6 k3 k5 k2 x9 um ut uv ie q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k14 8 u5 u6 k3 k5 k2 x9 um ut uv ie q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k14 9 u5 u6 k3 k5 k2 x9 um ut uv ie q3 q4 q6 q2 o0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g16 _k15 1 u5 u0 u6 u8 k3 k5 k2 x9 x6 av cm hg ie q3 q4 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k0 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k15 2 u5 u0 u6 u8 k3 k5 k2 x9 x6 av ie q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k15 3 u5 u0 u6 u8 k3 k5 k2 x9 x6 av ie q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k15 4 u5 u0 u6 u8 k3 k5 k2 x9 x6 av ie q3 q4 q6 q2 o0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f3 _k2 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g15 _k14 10 u6 k3 k5 k2 x9 um ut cm hg ie gr her q4 y1 y5
    ·exact False.elim (FQ.f3 _k2 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 3 q4 q0)
    ·exact FQ.g16 _k15 5 u5 u6 k3 k2 x6 x8 ut uv av cm hg ie her hw q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g16 _k15 6 u5 u6 k3 k2 x6 x8 ut uv av cm hg ie her hw q3 y1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g16 _k15 7 u5 u6 k3 k2 x6 x8 ut uv av cm hg ie her hw q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u4:=h.q.hc;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     exact FQ.g17 _k19 0 u4 u0 u2 u8 k3 k5 k2 x9 x6 av hg ie hs hL q4 q6 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact FQ.g16 _k15 8 u4 k3 k5 k2 x9 um ut uv hg ie hk hs hL q4 q5 y4
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g17 _k19 1 u4 u0 u2 u8 k3 k5 k2 x9 x6 av hg ie hs wax1 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g16 _k15 9 u4 k3 k5 k2 x9 um ut uv hg ie hk hs wax1 q4 q5 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g17 _k19 2 u4 u0 u2 u8 k3 k5 k2 x9 x6 av hg ie hs wax1 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g16 _k15 10 u4 k3 k5 k2 x9 um ut uv ie hk hs y0 wax1 q4 q0 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g17 _k19 3 u4 u0 h.q.hi u8 k3 k5 k2 x9 x6 av ue ie hs lmu y0 q4 y6
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g15 _k14 11 u4 u0 h.q.hi k3 k5 k2 x9 x6 un ue ie hs y0 wax0 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·exact FQ.g17 _k19 4 u0 u2 u8 k3 k5 k2 x9 x6 av cm ie hs hL lmu2 y0 y2 q4
   ·exact FQ.g16 _k15 11 h.q.hi k3 k5 k2 x9 ut uv ur ue cm ie hs lmu2 y0 y2 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k6 3 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·exact FQ.g16 _k15 12 u4 u2 u8 k5 k2 x9 x6 av hg ie la hw high.eq wax0 wax1 y9
   ·rcases fee73 with ⟨q4,y1⟩
    ·rcases step53 r (230) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (114) with q6|q6
      ·exact False.elim (FQ.f9 _k7 0 u1 u2 u3 u8 k4 k5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k7 1 u2 u8 k4 k5 hg ie high.eq wax0 q0 q6)
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·rcases h.uCases with q5|⟨q5,y4,o0,o7,t8⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with q1|q1
        ·rcases h.highCash64 high with ⟨y3,o8⟩|y3|⟨y3,o8,t4,t7⟩|⟨y3,o8,t4,t7⟩
         ·rcases splitGap53 h.modT (by decide) (0) with o1|o1
          ·exact False.elim (FQ.f2 _k1 3 q5 y3 o1)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o3|o3
           ·exact FQ.g17 _k19 5 u4 u5 u6 k3 k2 x9 ay high.eq y0 wax0 y1 q0 q6 q5 q1 o1 o3
           ·exact FQ.g17 _k19 6 u4 u5 u1 u2 u3 k5 k2 x9 ya hg high.eq wax0 y1 q5 q1 o1 o3
         ·exact FQ.g16 _k15 13 u4 u5 u6 k3 k2 x9 x6 high.eq y0 wax0 y1 q0 q6 q5 q1 y3
         ·exact FQ.g16 _k15 14 u4 u5 u1 u2 u3 k5 k2 x9 x6 hg high.eq wax0 y1 q5 q1 o8
         ·exact False.elim (FQ.f9 _k7 2 u1 u2 k4 k5 hg high.eq wax0 q1 t4)
        ·rcases step53 k (141) with y3|y3
         ·exact FQ.g15 _k14 12 u4 u5 u2 k4 k5 k2 x9 x6 ie y0 wax0 y1 q5 q1 y3
         ·exact FQ.g15 _k14 13 u4 u5 u0 u6 k3 k2 x9 x6 y0 wax0 y1 q6 q5 q1 y3
       ·rcases step53 k (141) with q1|q1
        ·rcases step53 e (0) with y3|y3
         ·exact False.elim (FQ.f9 _k7 3 u2 k4 k5 hg ie high.eq wax0 o0 q1 y3)
         ·rcases h.cash67 with o1|⟨o1,w4⟩
          ·exact False.elim (FQ.f1 _k0 0 y4 o1)
          ·rcases step53 T (2) with o3|o3
           ·rcases splitGap53 h.q.hp (by decide) (115) with o4|o4
            ·exact False.elim (FQ.f9 _k7 4 u1 u2 u3 k4 k5 hg high.eq wax0 o0 o4)
            ·exact FQ.g16 _k15 15 u4 u5 u2 k3 k5 k2 um high.eq y0 wax0 y1 q1 y3 w4 o3 o4
           ·rcases splitGap53 h.q.hp (by decide) (115) with o4|o4
            ·exact False.elim (FQ.f9 _k7 4 u1 u2 u3 k4 k5 hg high.eq wax0 o0 o4)
            ·exact FQ.g16 _k16 0 u4 u5 u3 k3 k5 k2 x9 um high.eq y0 wax0 y1 q6 y3 w4 o4
        ·rcases h.fix with y3|⟨y3,o8,t4⟩
         ·exact False.elim (FQ.f1 _k0 0 y4 y3)
         ·rcases h.cash67 with o1|⟨o1,w4⟩
          ·exact False.elim (FQ.f1 _k0 0 y4 o1)
          ·rcases step53 r (232) with o3|o3
           ·exact False.elim (FQ.f5 _k3 0 hg high.eq wax0 o0 q1 o3)
           ·exact FQ.g16 _k16 1 u4 u5 u0 u6 k3 k2 x9 um high.eq y0 wax0 y1 q6 q1 w4 o3
      ·rcases splitGap53 h.q.hp (by decide) (115) with q5|q5
       ·exact False.elim (FQ.f6 _k4 0 u1 hg high.eq wax0 q2 t1 q5)
       ·exact FQ.g16 _k16 2 u4 u5 u6 k3 k2 x6 x8 ie high.eq y0 wax0 y1 q6 q2 t5 q5
   ·rcases fee73 with ⟨q4,y1,y9,y8⟩
    ·exact FQ.g16 _k16 3 u4 u0 u6 u8 k3 k5 k2 x9 x6 av hg ie high.eq wax0 wax1 y8
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·exact FQ.g16 _k16 4 u4 u5 u2 u8 k3 k2 x9 x6 av hg ie la high.eq wax0 y9 q0
     ·rcases h.uCases with q6|⟨q6,q2,y6,t1,t9⟩
      ·rcases h.highCash64 high with ⟨q5,y4⟩|q5|⟨q5,y4,o0,o7⟩|⟨q5,y4,o0,o7⟩
       ·rcases splitGap53 h.modT (by decide) (0) with q1|q1
        ·exact False.elim (FQ.f2 _k1 3 q6 q5 q1)
        ·exact FQ.g15 _k14 14 u4 u5 u0 u6 k3 k5 k2 x9 ie y0 wax0 y9 q0 q6 q1
       ·exact FQ.g16 _k16 5 u4 u5 u0 u6 k3 k2 x9 x6 ie high.eq y0 wax0 y9 q0 q6 q5
       ·exact FQ.g16 _k16 6 u4 u5 u0 u6 k3 k5 k2 x9 x6 hg ie high.eq wax0 y9 q6 y4
       ·exact FQ.g16 _k16 7 u4 u5 u1 u2 u3 k4 k5 k2 x6 x8 hg high.eq wax0 y9 q6 o0
      ·exact FQ.g16 _k16 8 u4 u5 u0 k3 k5 k2 x9 um uv hg ie high.eq wax0 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k0 0 q4 q0)
     ·rcases fee73 with ⟨q6,q2,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with q5|q5
       ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
        ·rcases step53 r (170) with y3|y3
         ·exact False.elim (FQ.f6 _k4 1 u2 u3 u8 hg ie lm y3)
         ·rcases h.vCases with o1|⟨o1,w4,w6,m6,m4,x0⟩
          ·rcases h.uCases with o3|⟨o3,w9,w7,m5,m0⟩
           ·exact FQ.g16 _k16 9 u4 u3 k3 k2 lm high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o1 o3
           ·exact False.elim (FQ.f6 _k4 2 u1 u2 u3 hg lm q5 w7)
          ·exact False.elim (FQ.f1 _k0 0 q4 m4)
        ·rcases step53 p (283) with y3|y3
         ·rcases step53 r (170) with o1|o1
          ·exact False.elim (FQ.f6 _k4 1 u2 u3 u8 hg ie lm o1)
          ·rcases h.vCases with o3|⟨o3,w9,w7,m5,m0,x1⟩
           ·rcases h.uCases with o4|⟨o4,x2,m7,x3,x4⟩
            ·rcases step53 T (355) with o6|o6
             ·rcases step53 p (271) with o9|o9
              ·exact False.elim (FQ.f11 _k8 0 u2 un ie lm high.eq y0 wax0 q7 q5 o1 o6 o9)
              ·rcases step53 k (212) with t2|t2
               ·exact False.elim (FQ.f8 _k6 5 u2 u3 ie lm high.eq y0 wax0 t2)
               ·exact FQ.g16 _k16 10 u4 k3 k2 x8 high.eq y0 wax0 wax1 q7 y6 q5 o1 o3 o4 o6 t2
             ·rcases step53 k (212) with o9|o9
              ·exact False.elim (FQ.f8 _k6 5 u2 u3 ie lm high.eq y0 wax0 o9)
              ·exact FQ.g16 _k16 11 u4 u3 k3 k2 x8 high.eq y0 wax0 wax1 q7 y6 q5 o1 o3 o4 o9
            ·exact False.elim (FQ.f6 _k4 2 u1 u2 u3 hg lm q5 m7)
           ·exact False.elim (FQ.f2 _k1 4 un q1 m0)
         ·rcases step53 r (170) with o1|o1
          ·exact False.elim (FQ.f6 _k4 1 u2 u3 u8 hg ie lm o1)
          ·rcases h.vCases with o3|⟨o3,w9,w7,m5,m0,x1⟩
           ·rcases h.uCases with o4|⟨o4,x2,m7,x3,x4⟩
            ·rcases step53 k (212) with o6|o6
             ·exact False.elim (FQ.f8 _k6 5 u2 u3 ie lm high.eq y0 wax0 o6)
             ·exact FQ.g16 _k16 12 u4 k3 k2 lm high.eq y0 wax0 wax1 q7 y6 q5 y3 o1 o3 o4 o6
            ·exact False.elim (FQ.f6 _k4 2 u1 u2 u3 hg lm q5 m7)
           ·exact False.elim (FQ.f2 _k1 4 un q1 m0)
       ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
        ·rcases h.uCases with y3|⟨y3,o8,t4,t7,m1⟩
         ·rcases step53 p (304) with o1|o1
          ·rcases step53 T (340) with o3|o3
           ·rcases step53 k (213) with o4|o4
            ·exact False.elim (FQ.f11 _k8 1 u2 un ie lm high.eq high.w5 y0 wax0 q7 o1 o3 o4)
            ·linarith only[u4,k3,k2,x8,ie,high.eq,y0,wax0,wax1,q7,y6,q1,y3,o1,o3,o4]
           ·rcases step53 k (213) with o4|o4
            ·exact FQ.g16 _k16 13 u4 u2 k3 k2 x8 ie high.eq high.w5 y0 wax0 wax1 q7 y6 q5 y3 o4
            ·exact FQ.g16 _k16 14 u4 k3 k2 x8 ie high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o1 o4
          ·rcases step53 k (213) with o3|o3
           ·exact FQ.g16 _k16 15 u4 u2 k3 k2 ie high.eq high.w5 y0 wax0 wax1 q7 y6 q5 y3 o1 o3
           ·exact FQ.g16 _k17 0 u4 u0 k3 k2 x8 ie high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3
         ·rcases step53 k (213) with o1|o1
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with o3|o3
           ·exact False.elim (FQ.f9 _k7 5 u2 ay ie lm high.eq y0 wax0 q5 o1 o3)
           ·rcases step53 r (172) with o4|o4
            ·exact False.elim (FQ.f7 _k5 0 u2 ya hg ie lm q5 o3 o4)
            ·exact FQ.g16 _k17 1 u4 k3 k2 x8 um ie high.eq high.w5 y0 wax0 wax1 q7 y6 q1 o1 o4
          ·exact FQ.g16 _k17 2 u4 u0 k3 k2 x8 um ie high.eq y0 wax0 wax1 q7 y6 q1 t4 o1
        ·exact False.elim (FQ.f1 _k0 0 q4 w3)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k4 3 u1 u2 u3 u8 hg lm q6)
      ·rcases step53 r (170) with q5|q5
       ·exact False.elim (FQ.f5 _k3 1 u8 hg high.eq y1 q6 q5)
       ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
        ·rcases splitGap53 h.q.hp (by decide) (85) with y3|y3
         ·rcases step53 p (798) with o1|o1
          ·exact False.elim (FQ.f9 _k7 6 u1 u2 u3 high.eq y0 wax0 y1 y8 y3 o1)
          ·exact FQ.g16 _k17 3 u4 k3 k2 ut high.eq y0 wax0 wax1 q4 y1 y9 y5 q5 q1 y3 o1
         ·exact FQ.g16 _k17 4 u4 u6 k3 k2 ut ie high.eq y0 wax0 wax1 q4 y1 y8 y5 q1 y3
        ·exact FQ.g16 _k17 5 u4 u3 k3 k2 x6 ie high.eq high.w2 y0 wax0 wax1 y8 y5 q1 o2 w0
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·exact FQ.g16 _k17 6 u4 u1 u8 k3 k2 ut lm high.eq y0 wax0 wax1 q4 y1 y8 y5 q6
      ·exact False.elim (FQ.f6 _k4 4 u1 u6 high.w2 y9 q6 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k17 7 u4 u0 u2 k3 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k17 7 u4 u0 u2 k3 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g16 _k17 8 u4 u5 u0 u6 k3 k2 x8 av ie lm high.eq high.w2 y0 wax0 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 9 u4 u5 u2 k3 k2 ut ie high.eq high.w2 y0 wax0 q4 y1 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 10 u4 u5 u1 k3 k2 ut ie lm high.eq high.w2 high.w5 y0 wax0 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 11 u4 u5 u0 u2 k3 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 11 u4 u5 u0 u2 k3 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
    ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g16 _k17 12 u4 u5 u0 u6 k3 k2 x8 av ie lm high.eq high.w2 y0 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 13 u4 u5 u2 k3 k2 ut ie high.eq high.w2 y0 ge8 q4 y1 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 14 u4 u5 u1 k3 k2 ut ie lm high.eq high.w2 high.w5 y0 ge8 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 15 u4 u5 u0 u2 k3 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k17 15 u4 u5 u0 u2 k3 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k18 0 u5 u0 u2 u8 k3 k5 k2 x9 x6 av ie high.eq high.w2 y0 o5 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k18 1 u5 u0 u2 u8 k3 k5 k2 x9 x6 av ie high.eq high.w2 y0 o5 y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k18 2 u5 u0 u2 u8 k3 k5 k2 x9 x6 av ie high.eq high.w2 y0 o5 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x141hh0u0r1
section ProofsLocalPay71PriceProofG25663x225
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F639_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iB:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iC:=m 4 (a (s v3 v4) v7)
def iD:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def iE:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v17) v6)) (m 15 v6)) (m 42 v0)
def iF:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m 30000003000 v2)) (m 4697176312 v3)) (m 30000008000 (s v4 v5))) (m (-25302831688) v6)) (m 4697168312 (s v7 v5))) (m 7901960887 v8)
def iG:=m 2 (k 256)
def iH:=a (a iB (k 21)) (m 15 v16)
def iI:=a (a iB (k 31)) (m 15 v16)
def iJ:=s (m 8 v3) (m 4 v7)
def iK:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def iL:=m 4 (a (s v4 v7) v5)
def iM:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iN:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iO:=m 3 (k 256)
def iP:=s v10 (m 2 v5)
def iQ:=s (a (m 3 v6) v2) (m 2 v0)
def iR:=m (-4) (k 256)
def iS:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def iT:=m 4 (a (s v0 v1) v2)
def iU:=m 4 v11
def iV:=s (s iJ (k 34)) (m 31 v0)
def iW:=m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))
def iX:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iY:=m 6 (k 256)
def iZ:=m (-6) (k 256)
def j0:=m (-2) (k 256)
def j1:=m 2 v11
def j2:=m (-3) (k 256)
def j3:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def j4:=s iU (m 2 (a v4 v0))
def j5:=n (k 256)
def fR:=L (k 2) v0
def cW:=L v0 z0
def gL:=L iG v0
def hu:=E v0 (k 256)
def fa:=L (k 256) v0
def fb:=L (m 4 v0) v1
def i0:=L v1 (k 256)
def i7:=L v1 iG
def ic:=L v1 iO
def iq:=L (a (k 341) z1) v1
def gi:=L (s v1 (m 2 v0)) (m 4 (k 85))
def z:=L z0 v0
def gu:=L v1 (k 355)
def gw:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def gx:=L (a (s v0 (m 2 v1)) z1) v2
def gA:=L v2 (s v0 (m 2 v1))
def gF:=L iG iT
def gI:=L iT (k 256)
def fX:=E iT iG
def fY:=L iO iT
def dh:=L v0 z1
def gO:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def gR:=L v1 z0
def gV:=L (a z0 z1) v2
def gY:=L (k 256) v1
def h4:=E v2 (s (a (m 2 v1) v0) v3)
def h7:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hf:=L (m 2 (a (k 84) z1)) (s v3 v4)
def hm:=L v3 (k 170)
def hp:=L (a (a v1 v2) v0) z1
def hv:=L z0 (a (a v3 v4) v2)
def hz:=L (m 4 (a (s v3 v5) v4)) j5
def hC:=L (s v5 v1) (m 2 (k 31))
def V:=L z0 v1
def dr:=L (a v2 v1) z1
def cu:=L z0 v3
def gf:=L (k 256) v4
def hD:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hE:=L (s v5 v0) (m 2 (k 84))
def hF:=L (k 256) v2
def hG:=L (a v3 v0) v4
def hH:=G (m 2 (s (m 3 v5) (m 2 v2))) (a (m 3 (s v1 v3)) v4)
def hI:=L (m 2 (a (k 84) z1)) (s v5 v4)
def hJ:=L v5 (k 170)
def hK:=L (k 256) v3
def hL:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hM:=L (k 3) v5
def hN:=L (s v4 v0) (m 2 (k 85))
def hO:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hP:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hQ:=E v4 z1
def hR:=E v5 z1
def hS:=L (a v2 v0) v3
def hT:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v1 v2)) v3)
def hU:=E v6 (s (a (m 2 v5) v1) v4)
def hV:=L (a (k 341) z1) v6
def hW:=L v3 z0
def hX:=L (s v4 v3) (m 2 (k 85))
def hY:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def hZ:=L (m 5 v5) (a (a (s (a (m 4 v2) (m 4 v1)) (m 2 v0)) (m 5 v4)) (k 2))
def i1:=E v2 (k 256)
def i2:=E (m 4 (a (s v6 v1) v5)) iY
def i3:=L (k 3) v3
def i4:=L v4 z0
def i5:=L v6 (k 213)
def fc:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fd:=L (s (m 2 v5) (m 2 v2)) v6
def fe:=L v5 (a v7 v2)
def i6:=E iL (k 256)
def ff:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def i8:=E iL iG
def i9:=L iO iL
def eb:=L (a v1 v0) z1
def b:=L z0 v2
def fg:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fh:=L (k 256) v6
def gg:=L (a v7 z1) v5
def fi:=E v5 (s (a (m 2 v6) v2) v7)
def ia:=E iL (m 0 (k 256))
def ib:=E iL (m 1 (k 256))
def ie:=E iL (m 5 (k 256))
def ig:=L v4 (k 165)
def ih:=L (a v1 v0) v2
def ii:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def ij:=E v6 (s (a (m 2 v4) v5) v3)
def ik:=E v4 (k 256)
def il:=E (m 4 (a (s v7 v3) v6)) iY
def im:=L v7 (k 212)
def io:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def ip:=E v1 (s (a (m 2 v6) v3) v7)
def ir:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def it:=E v6 (k 256)
def iu:=E (m 4 (a (s v0 v7) v1)) iY
def iv:=L (a (k 170) z1) v7
def iw:=L (a z0 z1) v4
def ix:=L v5 (k 286)
def gh:=L v2 z0
def iy:=L (a v0 v3) (a (a (s (s (a (s (m 2 v5) v6) (m 3 v7)) (m 4 v1)) v3) v2) v7)
def iz:=E v6 (s (a (m 2 v4) v2) v8)
def iA:=E (m 4 (a (s v5 v8) v6)) (m 5 (k 256))
def gj:=L (s v8 v0) (m 2 (k 89))
def gk:=L v7 z0
def gl:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v5) v6
def gm:=L (a v3 v0) v5
def gn:=E v2 (s (a (m 2 v7) v4) v8)
def go:=L (m 5 v2) (a (a (s (a (m 4 v7) (m 4 v8)) (m 2 v5)) (m 5 v3)) (k 2))
def gp:=E v7 (k 256)
def gq:=E (m 4 (a (s v1 v8) v2)) iY
def gr:=L (a (k 170) z1) v8
def gs:=L v6 (k 279)
def bI:=L v5 z0
def g:=T (a (a (a (a (a (a (a iF (m 1734858916 v9)) (m 2555585897 v10)) (m 4569934949 v11)) (m 1979813909 v12)) (m 1709652289 v13)) (m 254636856 v14)) (m 761655808 v15)) z0
def c:=L z0 v8
def w:=L z0 v4
def r:=L z0 v11
def A:=L z0 v9
def bu:=L z0 v10
def cX:=L v5 (a v3 v0)
def cF:=L (m 2 v5) (a v4 v0)
def eM:=L (a v6 v5) (a v4 v0)
def bP:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def cY:=L z0 (a (a v3 v7) v0)
def f:=L z0 v12
def bb:=L z0 v13
def cd:=L z0 v14
def gv:=L z0 v15
def bd:=L (k 256) v11
def bf:=L iZ v15
def j:=L j5 v12
def fS:=L (n v0) v3
def d:=L (m 2 v5) v10
def dJ:=L iC j5
def de:=L (m 3 iC) v14
def b8:=L j5 v13
def q:=L iR v15
def l:=L v10 z0
def eN:=L (m 2 (a (k 31) z1)) (s v4 v6)
def fT:=L (k 2) v10
def o:=L j0 v13
def ce:=L v6 z1
def br:=L v5 z1
def bk:=L (a (a v6 v0) v2) z1
def gy:=L iC j0
def gz:=L (a iZ (m 0 iC)) v15
def h:=L z0 v6
def dK:=L z0 v16
def U:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def df:=L (s (m 2 v7) (m 2 v0)) v16
def t:=E iC (k 256)
def x:=L iR v14
def bW:=L (s (a (a (s (m 5 (a (a iJ v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gB:=L iP (m 4 (k 130))
def gC:=L v3 (k 63)
def cZ:=L (a (a iV v16) v6) v9
def cG:=L (a v2 (m 3 v5)) v16
def gD:=L (a (k 63) z1) v3
def e:=L (a v0 v2) z1
def gE:=L (m 4 (a (k 130) z1)) iP
def bo:=L (s (a (s (m 5 (a (a iJ v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bc:=L v16 (a (a (m 2 v4) v0) z1)
def dL:=L v3 (s v16 (m 2 v7))
def dM:=L (s iD (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bJ:=L v16 z1
def co:=L z0 (a iH j3)
def gG:=L z0 (a iH iW)
def fU:=L z0 (a iH iX)
def dg:=L (a v4 (m 2 v7)) (m 2 v16)
def dN:=L z0 (a iH iS)
def fV:=L z0 (a (m 6 iH) iM)
def gH:=L z0 (a (m 12 iH) iN)
def dO:=L v6 v4
def bT:=L (s iD (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def eO:=L z0 (a iI j3)
def eP:=L z0 (a iI iW)
def eQ:=L z0 (a iI iX)
def eR:=L z0 (a iI iS)
def dP:=L z0 (a (m 6 iI) iM)
def fW:=L v7 (a v4 v0)
def dQ:=L z0 (a (m 12 iI) iN)
def dR:=L (s iD (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cf:=L (s iD (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bX:=L (s iD (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cg:=E iC iG
def cp:=L (m (-8) (k 256)) v14
def ch:=L iO iC
def cq:=L (m (-12) (k 256)) v14
def gJ:=L z1 v5
def gK:=L (k 3) v16
def i:=T (a (a (a (a (a (a (a (a (a iF (m 30000005000 v6)) (m 1734858916 v9)) (m 2555585897 v10)) (m (-26764775334) v11)) (m 4569934949 v12)) (m 1979813909 v13)) (m 1709652289 v14)) (m 254636856 v15)) (m 761655808 v16)) z0
def bj:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bD:=L (s v11 (k 256)) v8
def ba:=L (a v0 v2) v6
def bK:=L (m (-12) (k 256)) v15
def d0:=L (s j1 v0) v4
def B:=L iZ v16
def y:=L j0 v14
def cr:=L iG v11
def dS:=E v8 v11
def dT:=E v11 iO
def dU:=L j1 (m 3 v8)
def eS:=L (m 4 (k 256)) v11
def dV:=L (m 4 (k 256)) v8
def fZ:=L iG iC
def eT:=L (s (m 3 iC) (m 15 (k 256))) v15
def d1:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bQ:=E v3 (s v4 v7)
def b9:=E v11 (k 256)
def gM:=L (m 4 (k 256)) v13
def gN:=L iO v14
def dW:=L (m 9 (k 256)) v15
def g0:=L (m 15 (k 256)) v16
def eU:=E iC (m 5 (k 256))
def eV:=L (m 0 (k 256)) v15
def di:=L j0 v16
def gP:=L (m 2 (a (k 89) z1)) (s v4 v6)
def bv:=L (a (a iV v17) v6) v9
def be:=L (a v2 (m 3 v5)) v17
def gQ:=L (a (s (m 5 iV) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def g1:=L (a (m (-12) (k 256)) (m 3 iC)) v15
def g2:=L (a iZ (m 0 iC)) v16
def bp:=L z0 v17
def gS:=L iC z0
def d2:=L (a j1 v17) (a v7 v4)
def gT:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dX:=L v11 v4
def eW:=L (a (k 256) v6) v4
def eX:=L v7 v4
def gU:=L (m 5 (k 256)) iC
def dj:=L (m 7 (k 256)) iC
def dY:=L j5 v14
def g3:=L (m (-5) (k 256)) v15
def dk:=L j4 v17
def gW:=L v17 (k 256)
def dZ:=L iG v13
def g4:=L iG v15
def gX:=L v17 iG
def eY:=L (m 0 (k 256)) v16
def g5:=L (k 256) v14
def g6:=L v17 (s iU (k 256))
def eZ:=L iO v16
def e0:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def gZ:=L (a v4 z1) v7
def W:=E v7 (s (a j1 v17) v4)
def h0:=L (m (-9) (k 256)) v15
def h1:=E iC iO
def h2:=E iC (m 4 (k 256))
def e1:=L j2 v15
def h3:=L (a (k 165) z1) v3
def dl:=L (a z0 z1) v0
def e2:=L (k 3) v17
def bl:=E iC iY
def bY:=L (s (a (a (s (m 5 (a (a iJ v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def f0:=L iP (m 4 (k 87))
def h5:=L v7 (k 341)
def bm:=G (m 2 (s (m 3 v4) j1)) (a (m 3 (s v17 v0)) v6)
def g7:=L (m 2 (a (k 85) z1)) (s v4 v6)
def g8:=L (a (k 341) z1) v7
def g9:=L v6 z0
def h6:=L (m 4 (a (k 85) z1)) iP
def cH:=L (a z0 z1) v6
def h8:=L (a (k 213) z1) v3
def h9:=L v9 (k 279)
def ga:=L iP (m 4 (k 88))
def cs:=L (a (k 170) z1) v4
def ha:=L (a (k 355) z1) v10
def hb:=L (a (k 212) z1) v3
def e3:=L (m 4 (a (k 87) z1)) iP
def hc:=L (a (k 286) z1) v9
def hd:=L (a (k 279) z1) v9
def he:=L (m 4 (a (k 88) z1)) iP
def dm:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def e4:=L (s (s (s iE (k 31)) (m 15 v17)) (m 20 iK)) (m 2 v9)
def hg:=L v9 (k 798)
def hh:=L (a (k 798) z1) v9
def f1:=L (s (s (s iE (k 31)) (m 15 v17)) (m 20 iQ)) (m 2 v9)
def hi:=L v17 z1
def e5:=L (k 2) iQ
def hj:=L (k 2) v17
def hk:=L iQ iK
def hl:=L (s (s (s iE (k 21)) (m 15 v17)) (m 20 iK)) (m 2 v9)
def f2:=L (m 5 v7) (a (a (s (a iU (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def hn:=L (s (s (s iE (k 21)) (m 15 v17)) (m 20 iQ)) (m 2 v9)
def f3:=L iK z0
def f4:=L (s (s (a (m 5 (a (a iJ v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cI:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def e6:=L (m (-8) (k 256)) v15
def e7:=L (m 8 (k 256)) iC
def ho:=E v11 iG
def f5:=L iR v16
def e8:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ct:=L (m 4 (s (s (a v17 j1) v7) v4)) v18
def hq:=L v18 (k 256)
def hr:=L v18 iG
def hs:=L v18 iO
def dn:=L (s v18 (k 256)) v13
def dp:=L (s v18 iG) v14
def ht:=L (s v17 (k 256)) v13
def e9:=L (s v17 iG) v14
def f6:=L (a iR (m 2 v17)) v16
def dq:=L (a j2 (m 3 v18)) v15
def ea:=L j4 v18
def f7:=L iU v13
def gb:=L iU v17
def f8:=L (a iR (m 2 v18)) v16
def hw:=L (a j2 (m 3 v17)) v15
def gc:=L (a j2 (m 3 v19)) v15
def hx:=L (m 4 (s (s (a v17 j1) v7) v4)) v19
def hy:=L (s v19 iG) v14
def f9:=L j4 v19
def gd:=L (a iR (m 2 v19)) v16
def hA:=L v19 (s iU (k 256))
def hB:=L iU v19
def D:Int:=13709804847
def I:Int:=2284967424
def J:Int:=5128956867
def M:Int:=5939441727
def N:Int:=763910568
def b0:Int:=7901960887
def b1:Int:=1709652289
def b2:Int:=1979813909
def b3:Int:=23705882661
def b4:Int:=254636856
def b5:Int:=4569934949
def b6:Int:=761655808
def b7:Int:=7666757691
def bg:Int:=5204576748
def bh:Int:=1734858916
def bi:Int:=8000
def bn:Int:=14793002259
def bq:Int:=17348588156
def bs:Int:=52045764468
def bt:Int:=14091519936
def bw:Int:=1273184280
def bx:Int:=22849674745
def bz:Int:=2555585897
def bA:Int:=3808279040
def bB:Int:=39509804435
def bC:Int:=9899069545
def bE:Int:=8548261445
def bF:Int:=3819552840
def bG:Int:=44379006777
def bH:Int:=88758013554
def bL:Int:=11424837120
def bM:Int:=25644784335
def bN:Int:=29697208635
def bO:Int:=68549024235
def bR:Int:=118529413305
def bS:Int:=4383849767
def bU:=-9848588658
def bV:Int:=104091536936
def bZ:Int:=34697176312
def ca:Int:=34697192312
def cb:Int:=73965011295
def cc:Int:=86742940780
def ci:=-49242943290
def cj:Int:=104091592936
def ck:Int:=17348587152
def cl:Int:=2602288374
def cm:Int:=26022891740
def cn:Int:=32000
def cv:=-14091512936
def cw:Int:=173485881560
def cx:Int:=20515827468
def cy:Int:=2291731704
def cz:Int:=23757766908
def cA:Int:=3055642272
def cB:Int:=54839219388
def cC:Int:=8674294580
def cD:Int:=9139869696
def cE:Int:=94823530644
def cJ:Int:=1018547424
def cK:Int:=12777929485
def cL:Int:=149688702658
def cM:Int:=18279739796
def cN:Int:=221895033885
def cO:Int:=260228822340
def cP:Int:=3046623232
def cQ:Int:=31607843548
def cR:Int:=433714729
def cS:Int:=52045768468
def cT:Int:=6838609156
def cU:Int:=7919255636
def cV:Int:=867429458
def d3:=-29545765974
def d4:Int:=23485866560
def d5:Int:=26022883740
def d6:Int:=32454925976
def d7:Int:=35228822340
def d8:Int:=38333788455
def d9:Int:=45908438064
def da:Int:=52045761456
def db:Int:=5204577948
def dc:Int:=78068652702
def dd:Int:=90000009000
def ds:=-3522878234
def dt:Int:=0xf21c05e640
def du:Int:=114500712456
def dv:Int:=13011441870
def dw:Int:=15386870601
def dx:Int:=17818325181
def dy:Int:=20818314992
def dz:Int:=223077591606
def dA:Int:=29586004518
def dB:Int:=338098791778
def dC:Int:=41129414541
def dD:Int:=4337145282
def dE:Int:=49310007530
def dF:Int:=54781529406
def dG:Int:=6854902272
def dH:Int:=7045764468
def dI:Int:=71117647983
def ec:Int:=104091528936
def ed:Int:=104091558960
def ee:Int:=104091576936
def ef:Int:=113869001637
def eg:Int:=11477125766
def eh:Int:=13011440364
def ei:Int:=13151549301
def ej:Int:=133137020331
def ek:Int:=137725314192
def el:Int:=156137293404
def em:Int:=162274624860
def en:Int:=162274629880
def eo:Int:=20605650376
def ep:Int:=2285470794225
def er:Int:=22954251532
def es:Int:=239410554408
def et:Int:=26116286686
def eu:Int:=27423982146
def ev:Int:=289143086
def ew:Int:=29545765974
def ey:Int:=402730166643
def ez:Int:=433714529
def eA:Int:=479655576418
def eB:Int:=5057207342
def eC:Int:=54847940196
def eD:Int:=60720066044
def eE:Int:=668188579188
def eF:Int:=67234200484
def eG:Int:=70457599680
def eH:Int:=76667552814
def eI:Int:=78068675220
def eJ:Int:=82176344924
def eK:Int:=9394344624
def eL:Int:=96159138646
def fj:=-134597603516
def fk:=-18522883238
def fl:=-23705882661
def fm:=-44091520936
def fo:=-4644011910
def fp:=-46894361134
def fq:Int:=0xf25b650880
def fr:Int:=113232846278
def fs:Int:=121440130112
def ft:Int:=127888747870
def fu:Int:=130114388580
def fv:Int:=130114466700
def fw:Int:=134811591332
def fx:Int:=138788729248
def fy:Int:=147930022590
def fz:Int:=151594630531
def fA:Int:=156137296320
def fB:Int:=166546459920
def fC:Int:=193028304872
def fD:Int:=205941383024
def fE:Int:=2237968361640
def fF:Int:=244697249312
def fG:Int:=260228807280
def fH:Int:=260228843328
def fI:Int:=260228857320
def fJ:Int:=260228925400
def fK:Int:=263418682760
def fL:Int:=327496705840
def fM:Int:=338297596620
def fN:Int:=466201333600
def fO:Int:=486823919760
def fP:Int:=510048545304
def fQ:Int:=780686602080
@[reducible] def c0:List FQ.C:=[p [fR,cW] [1,1],p [cW,fR] [1,1],p [gL,hu] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fa,fb,i0] [4,1,1],p [fa,fb,i7] [4,1,1],p [fa,fb,ic] [4,1,1],p [cW,iq,gi] [2,1,1],p [z,gu,gw] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gx,gA] [1,1],p [gF,gI] [1,1],p [fX,fY] [1,1],p [fY,fX] [1,1],p [dh,gO,gR,gV] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [z,gY,h4,h7,hf,hm] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [z,hp,hv,hz,hC] [4,4,4,1,4],p [dh,V,dr,cu,gf,hD,hE] [5,3,3,3,4,1,6],p [z,V,hF,hG,hH,hI,hJ] [3,3,4,3,1,2,8],p [dh,V,dr,hK,hL,hM,hN] [5,3,3,4,1,3,6],p [dh,V,hO,hP,hQ,hR] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [z,V,hS,hT,hU,hV,hW,hX] [3,1,3,1,2,2,6,4],p [z,hY,hZ,i1,i2,i3,i4,i5] [26,2,12,40,-15,6,66,60]]
@[reducible] def c6:List FQ.C:=[p [z,V,dr,cu,fc,fd,fe,i6,ff] [1,51,43,2,2,1,4,-1,1],p [z,V,dr,cu,fc,fd,fe,i8,ff] [1,51,43,2,2,1,4,-1,1],p [z,V,dr,cu,fc,fd,fe,i9,ff] [1,51,43,2,2,1,4,1,1],p [z,eb,b,cu,fg,fh,gg,fi,ia] [14,6,1,2,2,2,5,-1,1],p [z,eb,b,cu,fg,fh,gg,fi,ib] [14,6,1,2,2,2,5,-1,1],p [z,eb,b,cu,fg,fh,fi,ie,ig] [56,24,4,8,8,8,-4,-1,20],p [z,eb,ih,ii,ij,ik,il,im] [12,8,4,4,12,8,-3,12],p [io,ip,ir,it,iu,iv,iw,ix,gh] [5,5,11,54,-10,1,27,5,210]]
@[reducible] def c7:List FQ.C:=[p [dh,V,b,cu,gf,iy,iz,iA,gj,gk] [8,8,4,4,12,2,-6,1,10,8],p [z,gl,gm,gn,go,gp,gq,gr,gs,bI] [210,5,210,5,11,54,-10,1,5,183]]
@[reducible] def c8:List FQ.C:=[p [g,c,b,w,r,A,bu,cX,cF,eM,bP,cY,f,bb,cd,gv] [3,b3,108788702248,4697197312,D,bg,b7,24000,9394331624,66514148440,9394346624,14091504936,M,J,N,I],p [g,c,b,w,A,bu,cX,cF,eM,bP,cY,f,bb,cd,bd,bf] [3,b3,108788702248,4697197312,bg,b7,24000,9394331624,66514148440,9394346624,14091504936,M,J,N,D,I],p [g,c,j,z,b,fS,r,A,d,cY,dJ,de,b8,q,l,eN] [1,b0,b2,eo,30000003000,bi,b5,bh,bq,eK,410383510,b4,b1,b6,bn,25302831688],p [g,c,j,z,b,fS,r,A,cY,dJ,de,b8,q,fT,bI,eN] [1,b0,b2,eo,30000003000,bi,b5,bh,eK,410383510,b4,b1,b6,bz,bZ,25302831688],p [g,c,j,o,ce,b,A,br,d,cX,bk,cY,dJ,de,bd,bf] [1,b0,b2,b1,eo,34697184312,bh,29585996518,bz,bi,4697181312,bZ,6736091432,b4,b5,b6],p [g,c,j,o,ce,b,r,A,br,d,cX,bk,cY,de,gy,gz] [1,b0,b2,b1,eo,34697184312,b5,bh,29585996518,bz,bi,4697181312,bZ,b4,6736091432,b6]]
@[reducible] def c9:List FQ.C:=[p [g,c,j,o,h,b,dK,r,bP,U,df,t,x,bW,q,gB,gC] [2,15803921774,3959627818,3419304578,193289383704,513092921840,4290443809,9139869898,et,200430171234,13058145351,-41636610480,509273712,3469717832,1523311616,8767699534,18363376016],p [g,c,j,o,h,b,dK,r,cZ,cG,eM,bP,U,x,bW,q,gD] [4,cQ,cU,cT,35950484500,256132718401,7208439813,cM,bS,9953339439,56910348519,13231239721,49858443760,cJ,bz,cP,156082939264],p [g,c,j,o,h,b,e,w,dK,r,cZ,bP,U,t,x,q,gE] [1,b0,b2,b1,12043344479,145821575890,44598938388,12964738389,bh,b5,bh,bn,dy,fo,b4,b6,bz],p [g,c,j,o,h,b,e,w,dK,cZ,bP,U,t,x,bW,bd,bf] [4,cQ,cU,cT,178508258663,744288215071,99172590745,13525165101,17161779252,bS,56616423139,fD,-39020734816,cJ,bz,cM,cP],p [g,c,j,o,h,b,e,r,cG,bP,U,df,t,x,bo,bW,q] [12,cE,cz,cx,eA,ep,ey,cB,eH,eC,eE,eu,fj,cA,bS,b7,cD],p [g,c,j,o,h,b,e,cG,bP,U,df,t,x,bo,bW,bd,bf] [12,cE,cz,cx,eA,ep,ey,eH,eC,eE,eu,fj,cA,bS,b7,cB,cD],p [g,c,j,o,b,e,w,r,bc,d,bk,t,x,bo,l,dL,q] [3,b3,M,J,es,eJ,da,D,eI,bs,eF,fp,N,bh,bG,ed,I],p [g,c,j,o,b,e,w,bc,d,bk,t,x,bo,l,dL,bd,bf] [3,b3,M,J,es,eJ,da,eI,bs,eF,fp,N,bh,bG,ed,D,I],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,dM,q,bJ] [1,b0,b2,b1,31080091082,140523596196,23780631396,ck,b5,bq,52045775480,bU,b4,bn,cV,b6,cC],p [g,c,j,o,h,b,e,r,bc,cZ,d,U,t,x,l,q,co] [9,dI,dx,dw,631029708060,1342780996904,292094339808,dC,78068645196,1004,el,468411961248,-88637294910,cy,ej,dG,7806864620],p [g,c,j,o,h,b,e,w,r,bc,d,t,x,l,q,gG,fU] [1,b0,b2,b1,720052052,53780630396,23780627396,26022885732,b5,17348593160,bq,bU,b4,bn,b6,433714929,ez],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,dg,q,dN] [1,b0,b2,b1,44091532952,du,d6,dD,b5,bq,cm,bU,b4,bn,dv,b6,cV],p [g,c,j,o,h,b,e,w,r,bc,d,U,t,x,l,q,fV] [3,b3,M,J,62880242216,291456369888,97364777928,da,D,17348589160,bs,52045791480,d3,N,bG,I,cR],p [g,c,j,o,h,b,e,w,r,bc,d,U,t,x,l,q,gH] [6,47411765322,11878883454,10257913734,160457662752,652307096416,194729555856,104091522912,27419609694,17348589160,ec,138788761280,-59091531948,1527821136,bH,4569934848,cR],p [g,c,j,o,h,b,e,bc,d,U,t,x,bo,l,dM,bd,bf] [15,bR,bN,bM,fN,fE,fO,fu,cO,fQ,-147728824850,bF,1004,cN,eh,bO,bL],p [g,c,j,o,b,w,r,dO,d,U,t,x,l,bT,q,eO,bJ] [10,79019608870,19798139090,17096522890,335107549140,607097935235,45699349490,42000564205,cw,44845126880,-98485886580,2546368560,fy,5945157849,7616558080,2729136731,205646102780]]
@[reducible] def c10:List FQ.C:=[p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,bT,q,co] [5,bB,bC,bE,350572052085,745989413720,em,bx,43371477920,cc,fI,ci,bw,cb,251,bA,4337147039],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,bT,q,dN] [1,b0,b2,b1,15900075567,88477828716,23780631396,26022881732,b5,bq,17348597160,bU,b4,bn,cR,b6,cR],p [g,c,j,o,b,w,r,d,bk,t,x,l,bT,q,eP,eQ,bJ] [25,197549022175,49495347725,42741307225,910800930900,1518001801300,114248373725,433714703900,160800855900,-246214716450,6365921400,369825056475,7152086288,19041395200,3690786937,10842863225,433714829000],p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,q,eP,co] [5,bB,bC,bE,350572058360,745989413720,em,bx,43371477920,cc,fI,ci,bw,cb,bA,251,4337147039],p [g,c,j,o,h,b,e,w,r,bc,d,U,t,x,l,q,fU] [1,b0,b2,b1,18068649212,97152123296,d6,ck,b5,cC,bq,17348597160,bU,b4,bn,b6,cV],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,bT,q,eR] [1,b0,b2,b1,15900075567,88477828716,23780631396,26022881732,b5,bq,17348597160,bU,b4,bn,cR,b6,cR],p [g,c,j,o,b,w,r,dO,d,bk,t,x,l,bT,q,dP,bJ] [6,47411765322,11878883454,10257913734,227266513996,342175710690,27419609694,4796140462,ec,47266495996,-59091531948,1527821136,bH,2602289574,4569934848,ez,95417268380],p [g,c,j,o,h,b,e,r,bc,d,fW,t,x,l,bT,q,co] [5,bB,bC,bE,90343194765,225531699080,em,bx,43371477920,cc,fI,ci,bw,cb,251,bA,4337147039],p [g,c,j,o,b,w,r,dO,d,bk,t,x,l,bT,q,dQ,bJ] [14,110627452418,27717394726,23935132046,510048521304,776724265160,63979089286,56008162408,242880234184,90048479304,-137880241212,3564915984,207102031626,6939438064,10663181312,ez,225531723080],p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,q,dQ,co] [30,237058826610,59394417270,51289568670,2103432350160,4475936582720,973647779280,137098048470,260228817320,520457644680,1561373164000,-295457659740,7639105680,443790067770,22849674240,251,26022880728],p [g,c,j,o,b,e,w,bc,d,bk,t,x,bo,l,bT,bd,bf] [9,dI,dx,dw,fP,47020213432,fH,fv,el,fC,-79963007342,cy,1734858116,ej,db,dC,dG],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,dg,dR,q] [1,b0,b2,b1,eB,du,d6,dD,b5,bq,cm,bU,b4,bn,dv,cV,b6],p [g,c,j,o,h,b,e,w,d,U,t,x,l,dg,dR,bd,bf] [1,b0,b2,b1,eB,du,d6,dD,bq,cm,bU,b4,bn,dv,cV,b5,b6],p [g,c,j,o,h,b,w,r,d,U,t,x,l,cf,q,eO,bJ] [20,158039217740,39596278180,34193045780,421337288755,0xef19796284,1298196998880,91398698980,346971763120,327496567720,-196971773160,5092737120,295860045180,5945157849,15233116160,11403431311,589646941030],p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,cf,q,co] [5,bB,bC,bE,350572000630,745989338420,em,bx,43371508040,cc,260228817160,ci,bw,cb,502,bA,4337146788],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,cf,q,dN] [11,86921569757,21777952999,18806175179,341881001902,1181439185796,330981301996,190834458672,50269284439,190834469716,fJ,-108334475238,2801005416,162723024849,cl,8378213888,6939435664]]
@[reducible] def c11:List FQ.C:=[p [g,c,j,o,h,b,e,w,r,d,t,x,l,q,eP,eQ,bJ] [1,b0,b2,b1,720052052,36432037236,6432034236,60720072052,b5,bq,bU,b4,bn,b6,433714929,ez,17348593160],p [g,c,j,o,h,b,e,w,r,bc,d,fW,t,x,l,q,fV] [3,b3,M,J,10834450736,187364786928,97364777928,da,D,17348589160,bs,52045791480,d3,N,bG,I,cR],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,cf,q,eR] [11,86921569757,21777952999,18806175179,341881001902,1181439185796,330981301996,190834458672,50269284439,190834469716,fJ,-108334475238,2801005416,162723024849,cl,8378213888,6939435664],p [g,c,j,o,b,e,w,r,d,bk,t,x,l,cf,q,dP,bJ] [12,cE,cz,cx,463207326572,72813555586,728640896624,cB,208183057872,30393734986,-118183063896,cA,177516027108,2602289574,cD,1301143987,fJ],p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,q,dP,co] [15,bR,bN,bM,0xf4df2b1db0,2237968271280,486823889640,bO,130114413680,cO,780686571960,-147728829870,bF,cN,bL,251,eh],p [g,c,j,o,b,e,w,r,d,bk,t,x,l,cf,q,dQ,bJ] [2,15803921774,3959627818,3419304578,72864074472,4962619336,128112682704,9139869898,bZ,7901449136,-19697177316,509273712,dA,533802928,1523311616,100087999,46707754200],p [g,c,j,o,b,e,w,bc,d,bk,t,x,bo,l,cf,bd,bf] [15,bR,bN,bM,fq,fK,fG,fM,cO,fL,-121705950130,bF,5204575948,cN,db,bO,bL],p [g,c,j,o,h,b,w,r,d,U,t,x,l,bX,q,eO,bJ] [5,bB,bC,bE,63222787425,227005353060,364183635380,bx,cc,62056949100,ci,bw,cb,1981719283,bA,2355428007,en],p [g,c,j,o,h,b,e,r,bc,d,U,t,x,l,bX,q,co] [5,bB,bC,bE,350572010670,745989363520,en,bx,43371503020,cc,260228827200,ci,bw,cb,502,bA,4337146788],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,bX,q,dN] [5,bB,bC,bE,161906176345,572503562280,en,86742935760,bx,cc,130114458700,ci,bw,cb,1301144187,bA,3036003103],p [g,c,j,o,b,w,r,dO,d,bk,t,x,l,bX,q,eQ,bJ] [1,b0,b2,b1,36432037236,69317874770,b5,76495862,bq,6432034236,bU,b4,bn,289143286,b6,578286172,cm],p [g,c,j,o,h,b,e,w,r,d,U,t,x,l,bX,q,eR] [5,bB,bC,bE,161906176345,572503562280,en,86742935760,bx,cc,130114458700,ci,bw,cb,1301144187,bA,3036003103],p [g,c,j,o,b,e,w,r,d,bk,t,x,l,bX,q,dP,bJ] [3,b3,M,J,115078973428,11336235854,196617388456,D,bs,13742728574,d3,N,bG,867429858,I,ev,72285813500],p [g,c,j,o,b,e,w,r,d,bk,t,x,l,bX,q,dQ,bJ] [10,79019608870,19798139090,17096522890,364320372360,2126472240,693943706320,45699349490,cw,62193870120,-98485886580,2546368560,fy,3469719032,7616558080,433714629,260228917400],p [g,c,j,o,b,e,w,bc,d,bk,t,x,bo,l,bX,bd,bf] [1,b0,b2,b1,71129221556,19440676443,ck,cm,bq,21688542113,-8402873228,b4,ev,bn,433714829,b5,b6],p [g,c,j,o,h,b,e,w,r,cZ,cG,bP,U,cg,cp,bW,bf] [4,cQ,cU,cT,152765589785,709964656567,99172590745,39267833979,cM,bS,17161779252,30873754261,fD,-39020734816,cJ,bz,cP]]
@[reducible] def c12:List FQ.C:=[p [g,c,j,o,h,b,e,r,cG,bP,U,df,cg,cp,bo,bW,bf] [12,cE,cz,cx,eA,ep,ey,cB,eH,eC,eE,eu,fj,cA,bS,b7,cD],p [g,c,j,o,b,e,w,r,bc,d,bk,cg,cp,bo,l,dL,bf] [3,b3,M,J,es,eJ,da,D,eI,bs,eF,fp,N,bh,bG,ed,I],p [g,c,j,o,h,b,e,r,bc,d,U,cg,cp,bo,l,dM,bf] [15,bR,bN,bM,fN,fE,fO,bO,fu,cO,fQ,-147728824850,bF,1004,cN,eh,bL],p [g,c,j,o,b,e,w,r,bc,d,bk,cg,cp,bo,l,bT,bf] [9,dI,dx,dw,fP,47020213432,fH,dC,fv,el,fC,-79963007342,cy,1734858116,ej,db,dG],p [g,c,j,o,h,b,e,w,r,d,U,cg,cp,l,dg,dR,bf] [1,b0,b2,b1,eB,du,d6,dD,b5,bq,cm,bU,b4,bn,dv,cV,b6],p [g,c,j,o,b,e,w,r,bc,d,bk,cg,cp,bo,l,cf,bf] [15,bR,bN,bM,fq,fK,fG,bO,fM,cO,fL,-121705950130,bF,5204575948,cN,db,bL],p [g,c,j,o,b,e,w,r,bc,d,bk,cg,cp,bo,l,bX,bf] [1,b0,b2,b1,71129221556,19440676443,ck,b5,cm,bq,21688542113,-8402873228,b4,ev,bn,433714829,b6],p [g,c,j,o,h,b,e,w,r,cZ,cG,bP,U,ch,cq,bW,bf] [4,cQ,cU,cT,152765589785,709964656567,99172590745,39267833979,cM,bS,17161779252,30873754261,fD,39020734816,cJ,bz,cP],p [g,c,j,o,h,b,e,r,cG,bP,U,df,ch,cq,bo,bW,bf] [12,cE,cz,cx,eA,ep,ey,cB,eH,eC,eE,eu,134597603516,cA,bS,b7,cD],p [g,c,j,o,b,e,w,r,bc,d,bk,ch,cq,bo,l,dL,bf] [3,b3,M,J,es,eJ,da,D,eI,bs,eF,46894361134,N,bh,bG,ed,I],p [g,c,j,o,h,b,e,r,bc,d,U,ch,cq,bo,l,dM,bf] [15,bR,bN,bM,fN,fE,fO,bO,fu,cO,fQ,147728824850,bF,1004,cN,eh,bL],p [g,c,j,o,b,e,w,r,bc,d,bk,ch,cq,bo,l,bT,bf] [9,dI,dx,dw,fP,47020213432,fH,dC,fv,el,fC,79963007342,cy,1734858116,ej,db,dG],p [g,c,j,o,h,b,e,w,r,d,U,ch,cq,l,dg,dR,bf] [1,b0,b2,b1,eB,du,d6,dD,b5,bq,cm,9848588658,b4,bn,dv,cV,b6],p [g,c,j,o,b,e,w,r,bc,d,bk,ch,cq,bo,l,cf,bf] [15,bR,bN,bM,fq,fK,fG,bO,fM,cO,fL,121705950130,bF,5204575948,cN,db,bL],p [g,c,j,o,b,e,w,r,bc,d,bk,ch,cq,bo,l,bX,bf] [1,b0,b2,b1,71129221556,19440676443,ck,b5,cm,bq,21688542113,8402873228,b4,ev,bn,433714829,b6],p [g,c,j,ce,z,b,r,A,cX,dJ,de,b8,q,bW,gJ,gK,eN] [4,cQ,cU,756409959,89332949236,120000012000,cM,bS,153335185820,5025118901,cJ,cT,cP,bz,40102339542,cK,87676987308]]
@[reducible] def c13:List FQ.C:=[p [i,b8,b,e,V,bj,f,A,br,d,bD,bd,ba,t,bK,d0,cd,B] [3,M,cj,cn,bi,bi,D,bg,bH,b7,b3,fz,bt,ds,N,bV,J,I],p [i,b8,y,b,e,V,bj,f,A,br,d,ba,t,bK,d0,cr,dS,B] [3,M,J,cj,cn,bi,bi,D,bg,bH,b7,bt,ds,N,bV,fz,fl,I],p [i,b8,y,b,e,V,bj,f,A,br,d,ba,t,bK,d0,dT,dU,B] [3,M,J,cj,cn,bi,bi,D,bg,bH,b7,bt,ds,N,bV,-143692669644,b0,I],p [i,b8,y,b,e,V,bj,f,A,br,d,ba,t,bK,d0,eS,dV,B] [3,M,J,cj,cn,bi,bi,D,bg,bH,b7,bt,ds,N,bV,ft,b3,I],p [i,y,b,e,V,bj,f,A,br,d,bD,bd,ba,fZ,eT,bb,B,d0] [3,J,cj,cn,bi,bi,D,bg,bH,b7,b3,fz,bt,5814609938,N,M,I,bV],p [i,c,h,z,b,w,d1,f,A,bu,cF,bQ,b9,gM,gN,dW,g0] [3,b3,bt,37954220532,dd,cS,4000,D,bg,b7,bs,cv,80294326002,M,J,N,I],p [i,c,b8,h,z,b,V,bj,f,A,bu,b9,eU,cd,eV,di,gP,bI] [3,b3,M,118183056872,89999985000,90000041000,bi,bi,D,bg,b7,80294326002,ds,J,N,I,bV,ec]]
@[reducible] def c14:List FQ.C:=[p [i,b8,y,b,e,f,bv,br,d,be,cX,bD,bd,ba,gQ,g1,d0,g2] [1,b2,b1,107650056227,70093193273,b5,1429843321,8138346703,115461137,1429843321,23258439752,b0,26892167809,6127016633,101671865,b4,22877491128,b6],p [i,b8,y,h,z,b,bp,V,bj,f,A,d,be,bD,bd,gS,g1,d2,g2] [5,bC,bE,d4,d9,dB,dF,ca,ca,bx,cC,cK,dE,bB,ef,7657572926,bw,bV,bA],p [i,b8,h,z,b,bp,V,bj,f,A,d,be,bD,bd,t,bK,d2,cd,B] [5,bC,d4,d9,dB,dF,ca,ca,bx,cC,cK,dE,bB,ef,eg,bw,bV,bE,bA],p [i,b8,y,h,z,b,bp,V,bj,f,A,d,be,t,bK,d2,cr,dS,B] [5,bC,bE,d4,d9,dB,dF,ca,ca,bx,cC,cK,dE,eg,bw,bV,ef,-39509804435,bA],p [i,b8,y,h,z,b,bp,V,bj,f,A,d,be,t,bK,d2,dT,dU,B] [15,bN,bM,eG,ek,0xec28c67026,164344588218,ee,ee,bO,d5,d8,fy,34431377298,bF,312274610808,-302097200476,bB,bL],p [i,b8,y,h,z,b,bp,V,bj,f,A,d,be,t,bK,d2,eS,dV,B] [5,bC,bE,d4,d9,dB,dF,ca,ca,bx,cC,cK,dE,eg,bw,bV,74359197202,bB,bA],p [i,y,h,z,b,V,f,A,d,be,bD,bd,gT,dX,fZ,eT,bb,B,d2] [4,cT,28650702754,80551973976,198896056048,9862009506,cM,6939435664,10222343588,39448006024,cQ,73199456966,9862009506,69754702706,2821813831,cJ,cU,cP,39448006024],p [i,b8,y,b,e,f,bv,br,d,be,bD,ba,dX,eW,eX,eT,ch,B] [1,b2,b1,55515485312,8453664967,b5,bh,24381427770,bz,bh,b0,15326958429,18862814447,8894926201,dy,b4,5407922478,b6],p [i,b8,y,b,e,f,bv,br,d,be,bD,ba,dX,eW,eX,gU,q,B] [1,b2,b1,55515485312,8453664967,b5,bh,24381427770,bz,bh,b0,15326958429,18862814447,8894926201,dy,4644011910,b4,b6],p [i,b8,y,b,e,f,bv,br,d,be,bD,ba,dX,eW,eX,dj,bK,B] [1,b2,b1,55515485312,8453664967,b5,bh,24381427770,bz,bh,b0,15326958429,18862814447,8894926201,dy,4644011910,b4,b6],p [i,c,b,e,V,bj,f,A,br,d,bd,ba,bQ,bb,dY,g3,dk,gW,di] [3,b3,cj,cn,bi,bi,D,bg,bH,b7,ft,bt,cv,M,J,N,cS,cS,I],p [i,c,b,e,V,bj,f,A,br,d,bd,ba,bQ,dZ,cd,g4,dk,gX,eY] [3,b3,cj,cn,bi,bi,D,bg,bH,b7,ft,bt,cv,M,J,N,cS,cS,I],p [i,c,b,e,V,bj,f,A,br,d,ba,bQ,b9,dZ,g5,dW,dk,g6,eZ] [3,b3,cj,cn,bi,bi,D,bg,bH,b7,bt,cv,80294326002,M,J,N,cS,cS,I],p [i,c,y,b,V,f,A,bu,be,bd,ba,e0,gZ,W,cg,bb,h0,B] [3,b3,J,312274586808,69394352624,D,bg,b7,bZ,58494379246,48788696248,bZ,34697152312,-69394352624,13825705922,M,N,I],p [i,c,b8,y,h,z,b,bp,V,f,A,bu,be,bd,e0,W,h1,bf,eY] [15,bR,bN,bM,174549176616,33633737256,dt,34697152312,208183153872,bO,d5,d8,cw,dz,ee,-312274610808,34431377298,bF,bL],p [i,c,h,z,b,bp,V,f,A,bu,be,bd,e0,W,h2,bb,dY,e1,eZ] [15,bR,174549176616,33633737256,dt,34697152312,208183153872,bO,d5,d8,cw,dz,ee,-312274610808,34431377298,bN,bM,bF,bL]]
@[reducible] def c15:List FQ.C:=[p [i,c,b8,b,bp,f,A,d,be,bd,ba,W,cd,eV,eU,di,h3,dl] [1,b0,b2,44559177818,7486586650,b5,bh,bz,9862001506,7932400978,4697173312,-17348588156,b1,b4,3162854961,b6,17348596156,bZ],p [i,c,b8,h,z,b,V,bj,f,A,br,bd,W,eU,cd,eV,di,fT,e2] [5,bB,bC,d4,d9,288788784248,ca,ca,bx,cC,cw,74359197202,-104091536936,eg,bE,bw,bA,cK,bV],p [i,c,y,h,z,b,bp,f,be,bd,W,bl,bb,q,bY,B,f0,h5] [3,b3,J,40114403676,339819692904,116116295686,312181219910,D,et,544254919710,-312274622856,-55568649714,M,N,bg,I,ei,624549251736],p [i,c,y,h,b,f,bv,ba,bm,W,b9,bl,bb,q,bY,B,bI,g7] [12,cE,cx,363994027025,606032470479,cB,ei,246032434479,188779603772,617824149072,801707187064,-117062204448,cz,cA,b7,cD,339698538834,313395440232],p [i,c,y,b,f,bv,ba,bm,W,b9,bl,bb,q,B,g8,bI,g9,h6] [1,b0,b1,104091540952,b5,bh,74091537952,16770304852,52045773472,63775102870,fo,b2,b4,b6,31227458480,dA,50889200872,bz],p [i,c,y,b,f,bv,bm,W,b9,bl,bb,q,bY,B,f0,g8,bI,cH] [43,339784318141,73515048427,1290000129000,196507202807,507395436,1610221564060,5201629777376,5113258637874,-792424815746,85131998087,10949384808,74091537952,32751199744,186475958237,750048411024,1124015118370,2183165101672],p [i,c,y,h,z,b,f,bv,br,W,b9,bl,bb,q,bY,B,e2,h8] [4,cQ,cT,35950472500,106768792279,120000012000,cM,bS,fr,-35070794120,36917513096,21232309470,cU,cJ,bz,cP,52232573372,241012177144],p [i,c,y,b,f,br,ba,bm,W,b9,bl,bb,q,bY,B,f0,e2,dl] [1,b0,b1,78068651544,b5,et,48068648544,34697180652,104091542960,eL,fk,b2,b4,bh,b6,bS,8674293576,57250337556],p [i,c,y,b,f,bv,bm,W,b9,bl,bb,q,bY,B,bI,h9,cH,ga] [203,1604098060061,347059414667,6090000609000,927696794647,28559857908,0xbbe92b47674,42261162372016,38303042168370,-7281908489170,401902223527,51691281768,698640707552,154616129024,4608677502050,375024205512,0xfd08ec02088,2275778893117],p [i,c,y,b,f,bv,W,b9,bl,bb,q,bY,B,bI,cs,cH,ha,hb] [79,624254910073,135062530831,2370000237000,361024860971,113273230968,232176347948,2578769947282,81363186799,156405298811,20116311624,23780623396,60170808832,2503270694688,2276724232752,603253039596,106768792279,2553940459428],p [i,c,y,b,f,bv,ba,bm,W,b9,bl,bb,q,B,e3,bI,cs,g9] [3,b3,J,218592247416,D,bg,128592238416,19083456076,62454944976,128870391650,-13932035730,M,N,I,b7,bH,93682375440,90212685656],p [i,c,y,b,f,bm,W,b9,bl,bb,q,bY,B,bI,cs,cH,ga,dl] [1,b0,b1,30000003000,b5,31805749460,104091542960,107724863414,fk,b2,b4,bh,b6,et,ck,45177217352,bS,17855982588],p [i,c,y,b,f,bv,bm,W,b9,bl,bb,q,B,e3,bI,cs,cH,cW] [3,b3,J,dd,D,bg,19083456076,62454944976,128870391650,-13932035730,M,N,I,b7,bH,93682375440,38379552760,128592238416],p [i,c,y,b,f,bm,W,b9,bl,bb,q,B,e3,bI,cs,cH,hc,dl] [3,b3,J,dd,D,bi,24000,80294342002,-3522882234,M,N,I,b7,bH,ec,14091527936,bg,89999985000],p [i,c,y,b,f,bv,bm,W,b9,bl,bb,q,B,bI,cs,hd,cH,he] [63,497823535881,107708094207,1890000189000,287905901787,44999992500,165000140500,540000414000,2106181112042,-163980511914,124728276267,16042121928,47984315904,1863918284634,2095922122656,64296119208,505922051656,161001911511],p [i,c,y,b,f,bv,br,ba,bm,W,b9,bl,bb,q,B,e3,e2,g7] [1,b0,b1,73297793695,b5,bh,dA,43297790695,6505722433,dy,42378515586,fo,b2,b4,b6,bz,433711223,30360036034]]
@[reducible] def c16:List FQ.C:=[p [i,c,y,ce,b,e,f,d,W,b9,bl,bb,q,l,dm,e4,B,hg] [5,bB,bE,496971858120,1457281573104,1307281558104,bx,cc,867429527800,1868682932270,-352843273510,bC,bw,cb,520457724680,34697180312,bA,eD],p [i,c,y,b,f,d,bm,W,b9,bl,bb,q,l,dm,e4,B,cs,cW] [5,bB,bE,150000015000,bx,cc,16628545116,133371519924,334052736054,ci,bC,bw,cb,40114411676,4337147290,bA,126857347436,82045806528],p [i,c,y,b,f,d,ba,W,b9,bl,bb,q,l,dm,B,cs,hh,dl] [1,b0,b1,34697172312,b5,bq,4697169312,4000,26764783334,-1174294078,b2,b4,bn,4000,b6,34697180312,bh,34697172312],p [i,c,y,ce,b,f,d,bm,W,b9,bl,bb,q,l,f1,B,hi,cW] [3,b3,J,29279945968,37954241520,D,bs,60720069056,156137326440,cL,d3,M,N,bG,cl,I,3012,97364774916],p [i,c,y,ce,b,f,d,W,b9,bl,bb,q,l,e5,B,hj,hk,hl] [3,b3,J,84247004758,80351957646,D,bs,34697188328,cL,d3,M,N,bG,79042421986,I,eD,69394370632,cl],p [i,c,y,ce,f,d,bm,W,f2,b9,bl,bb,q,l,e5,B,gh,hn] [3,b3,J,175327109848,D,bs,60720060020,fA,6024,cL,d3,M,N,bG,48682388964,I,10728147444,cl],p [i,c,y,b,e,f,d,ba,bm,W,b9,bl,bb,q,l,f3,f4,B] [1,b0,b1,fB,1734865588,b5,bq,fw,43371474228,fs,eL,fk,b2,b4,bn,ck,bh,b6],p [i,c,b8,y,b,e,f,bv,be,ba,bm,W,cI,b9,dj,e6,bY,B] [12,cE,cz,cx,1180217153739,53866559951,cB,ei,fr,305398720806,197547303306,530894401396,86929747676,592776893576,117062204448,cA,b7,cD],p [i,c,b8,y,b,e,f,d,ba,W,cI,b9,dj,e6,l,dm,e4,B] [3,b3,M,J,412896441928,74598953404,D,bs,5417215348,34697188328,eD,cL,ew,N,bG,8674304588,cl,I],p [i,c,b8,y,ce,f,d,ba,bm,W,f2,b9,dj,e6,l,e5,f1,B] [3,b3,M,J,171751060700,D,bs,7152098296,60720060020,fA,6024,cL,ew,N,bG,45106339816,cl,I],p [i,c,b8,y,b,e,f,d,ba,bm,W,b9,dj,e6,l,f3,f4,B] [1,b0,b2,b1,fB,1734865588,b5,bq,fw,43371474228,fs,eL,18522883238,b4,bn,ck,bh,b6],p [i,c,b8,y,b,e,f,bv,be,ba,bm,W,cI,b9,bK,e7,bY,B] [12,cE,cz,cx,1180217153739,53866559951,cB,ei,fr,305398720806,197547303306,530894401396,86929747676,592776893576,cA,117062204448,b7,cD],p [i,c,b8,y,b,e,f,d,ba,W,cI,b9,bK,e7,l,dm,e4,B] [3,b3,M,J,412896441928,74598953404,D,bs,5417215348,34697188328,eD,cL,N,ew,bG,8674304588,cl,I],p [i,c,b8,y,ce,f,d,ba,bm,W,f2,b9,bK,e7,l,e5,f1,B] [3,b3,M,J,171751060700,D,bs,7152098296,60720060020,fA,6024,cL,N,ew,bG,45106339816,cl,I],p [i,c,b8,y,b,e,f,d,ba,bm,W,b9,bK,e7,l,f3,f4,B] [1,b0,b2,b1,fB,1734865588,b5,bq,fw,43371474228,fs,eL,b4,18522883238,bn,ck,bh,b6],p [i,b8,y,h,z,b,bp,V,bj,f,A,bu,be,W,cI,ho,dS,e1,f5] [3,M,J,bt,45908464064,fF,eK,dH,dH,D,bg,b7,bZ,fm,er,-31594598531,fl,N,I]]
@[reducible] def c17:List FQ.C:=[p [i,b8,y,h,z,b,bp,V,bj,f,A,bu,be,W,cI,dT,dU,e1,f5] [3,M,J,bt,45908464064,fF,eK,dH,dH,D,bg,b7,bZ,fm,er,-23692637644,b0,N,I],p [i,b8,y,h,z,b,bp,V,f,A,bu,be,e0,W,cI,eS,dV,e1,f5] [3,M,J,21137284404,38862699596,fF,2348580156,14091528936,D,bg,b7,bZ,dH,fm,er,7888715870,b3,N,I]]
@[reducible] def c18:List FQ.C:=[p [i,c,h,z,b,bp,V,bj,f,A,bu,be,bd,e8,bb,dY,g3,ct,hq,di] [15,bR,eG,ek,dt,fx,d7,d7,bO,d5,d8,cw,dz,68862754596,bN,bM,bF,dc,dc,bL],p [i,c,h,z,b,bp,V,bj,f,A,bu,be,bd,e8,dZ,cd,g4,ct,hr,eY] [15,bR,eG,ek,dt,fx,d7,d7,bO,d5,d8,cw,dz,68862754596,bN,bM,bF,dc,dc,bL],p [i,c,h,z,b,bp,V,bj,f,A,bu,be,bd,e8,dZ,g5,dW,ct,hs,eZ] [15,bR,eG,ek,dt,fx,d7,d7,bO,d5,d8,cw,dz,68862754596,bN,bM,bF,dc,dc,bL],p [i,c,h,z,b,bp,d1,f,A,d,be,cF,bd,bQ,dn,dp,dW,ct,g0] [9,dI,42274559808,68409342132,312911487394,89909322734,22136809188,dC,15613730244,23000273073,42911460394,68769829740,24758588250,46272649944,dx,dw,cy,33205195782,dG],p [i,b,e,V,bj,f,A,br,d,bD,ba,bQ,ht,e9,cr,f6,dq,dk,g6,ea] [3,cj,cn,bi,bi,D,bg,bH,b7,b3,bt,cv,M,J,15131817243,I,N,49754036764,34115703322,cy],p [i,h,z,b,w,d1,f,A,bu,cF,bQ,e9,cr,f6,dq,f7,gb,ea,dS] [3,bt,33370757124,dd,47462305060,4000,D,bg,b7,bs,cv,J,15131817243,I,N,M,9698891715,cy,fl],p [i,h,z,b,w,d1,f,A,bu,cF,bQ,e9,f6,dq,f7,gb,ea,dT,dU] [3,bt,33370757124,dd,47462305060,4000,D,bg,b7,bs,cv,J,I,N,M,9698891715,cy,-7229856356,b0],p [i,h,z,b,w,d1,f,A,bu,cF,bD,bQ,e9,f8,hw,ea,f7,dk,dV] [3,bt,13972973694,dd,28064521630,4000,D,bg,b7,bs,8574065418,cv,J,I,N,4569934848,M,7420688571,15131817243]]
@[reducible] def c19:List FQ.C:=[p [i,h,z,b,bp,V,bj,f,A,d,be,bD,e8,dY,dn,dp,cr,f8,gc,ct,hx] [5,d4,d9,dB,dF,11742940780,11742940780,bx,cC,cK,dE,bB,er,3860557676,bC,4687703769,ef,bA,bw,22203331394,bF],p [i,h,z,b,bp,V,bj,f,A,d,be,bD,bQ,dn,dp,hy,cr,f8,gc,ct,f9] [7,32880213184,58094921008,460984523926,67428802746,45487623096,45487623096,31989544643,12144012412,17889101279,69034010542,55313726209,58095012008,13858697363,9593824647,2373741376,171770386855,5331590656,1782457992,34115703322,7721115352],p [i,h,z,b,bp,V,bj,f,A,d,be,bD,bQ,dn,dp,cr,gd,dq,f9,hA,ct] [3,bt,21535462192,190840073774,23854516674,17813515064,17813515064,D,bg,b7,dA,b3,21535501192,M,J,68572338435,I,N,7512000808,2942065960,13360130298],p [i,h,z,b,bp,d1,f,A,d,be,bD,bQ,dn,dp,cr,gd,dq,f9,hB,ct] [3,bt,30442219724,119586013518,23854516674,8906757532,D,bg,b7,dA,b3,21535501192,M,J,68572338435,I,N,3058622042,1511312806,13360130298]]
end _F639_1
private theorem _k20:FQ.allOk 1 _F639_1.c0=true:=by decide +kernel
private theorem _k21:FQ.allOk 2 _F639_1.c1=true:=by decide +kernel
private theorem _k22:FQ.allOk 3 _F639_1.c2=true:=by decide +kernel
private theorem _k23:FQ.allOk 5 _F639_1.c3=true:=by decide +kernel
private theorem _k24:FQ.allOk 6 _F639_1.c4=true:=by decide +kernel
private theorem _k25:FQ.allOk 7 _F639_1.c5=true:=by decide +kernel
private theorem _k26:FQ.allOk 8 _F639_1.c6=true:=by decide +kernel
private theorem _k27:FQ.allOk 9 _F639_1.c7=true:=by decide +kernel
private theorem _k28:FQ.allOk 16 _F639_1.c8=true:=by decide +kernel
private theorem _k29:FQ.allOk 17 _F639_1.c9=true:=by decide +kernel
private theorem _k30:FQ.allOk 17 _F639_1.c10=true:=by decide +kernel
private theorem _k31:FQ.allOk 17 _F639_1.c11=true:=by decide +kernel
private theorem _k32:FQ.allOk 17 _F639_1.c12=true:=by decide +kernel
private theorem _k33:FQ.allOk 17 _F639_1.c13=true:=by decide +kernel
private theorem _k34:FQ.allOk 18 _F639_1.c14=true:=by decide +kernel
private theorem _k35:FQ.allOk 18 _F639_1.c15=true:=by decide +kernel
private theorem _k36:FQ.allOk 18 _F639_1.c16=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F639_1.c17=true:=by decide +kernel
private theorem _k38:FQ.allOk 19 _F639_1.c18=true:=by decide +kernel
private theorem _k39:FQ.allOk 20 _F639_1.c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x225:MixRules62 .aux 256 ⟨30000003000,30000003000,30000003000,4697176312,30000008000,-25302831688,4697168312,0,7901960887,30000005000,1734858916,2555585897,-26764775334,4569934949,1979813909,1709652289,254636856⟩ 761655808:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u7:=h.q.hr;have u9:=h.q.hX;have k1:=h.limit;have k2:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,t3,w1⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩
   ·exact FQ.g16 _k28 0 u4 u2 u7 k2 x9 h.pay.pole.1 uk ur ue ezr kwz q9 t3 w1 y8
   ·exact FQ.g16 _k28 1 u4 u2 u7 x9 h.pay.pole.1 uk ur ue ezr kwz q9 t3 w1 y8 t0
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k26 0 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k20 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases splitGap53 h.modT (by decide) (130) with q5|q5
      ·rcases step53 k (63) with q1|q1
       ·exact FQ.g17 _k29 0 u4 u5 u9 u0 u2 h.q.ha k2 ezr erz az q3 q9 q7 q2 q5 q1
       ·exact FQ.g17 _k29 1 u4 u5 u9 u0 u2 h.q.ha k2 x8 av ue ezr erz q9 q7 q2 q1
      ·exact FQ.g17 _k29 2 u4 u5 u9 u0 u2 u3 u7 h.q.ha k2 x8 ezr erz q3 q9 q2 q5
     ·exact FQ.g17 _k29 3 u4 u5 u9 u0 u2 u3 u7 h.q.ha x8 ezr erz q3 q9 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·exact FQ.g17 _k29 4 u4 u5 u9 u0 u2 u3 k2 av ezr erz az q3 q9 q4 q2 y4
      ·exact FQ.g17 _k29 5 u4 u5 u9 u0 u2 u3 av ezr erz az q3 q9 q4 q2 y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g17 _k29 6 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q7 q2
     ·exact FQ.g17 _k29 7 u4 u5 u9 u2 u3 u7 k1 ut ez q3 q9 q4 q0 q7 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k20 1 q0 q5)
      ·exact False.elim (FQ.f3 _k22 0 q7 q5)
      ·exact FQ.g17 _k29 8 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q5
      ·exact FQ.g17 _k29 9 u4 u5 u9 u0 u2 u3 k2 k1 x8 ut erz q3 q9 q0 q2 q5
      ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q5 y4
      ·exact FQ.g17 _k29 11 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 y5 q2 q5
      ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q5
      ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q5
     ·exact FQ.g17 _k29 14 u4 u5 u9 u0 u2 u3 k1 ut erz q3 q9 q4 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k20 1 q0 q5)
      ·exact False.elim (FQ.f3 _k22 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k29 15 u4 u5 u9 u2 u7 k2 re ut erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 0 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k30 1 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k30 2 u4 u5 u9 u2 u7 k2 ut ez q3 q9 q0 q8 q2 q5 y4 q1
       ·exact FQ.g17 _k30 3 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k30 4 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 o2
       ·exact FQ.g17 _k30 1 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·exact FQ.g17 _k30 5 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k30 6 u4 u5 u9 u2 u7 k2 re ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 7 u4 u5 u9 u0 u2 u3 k2 k1 ut hz.hw q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k30 4 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 o2
       ·exact FQ.g17 _k30 1 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k30 8 u4 u5 u9 u2 u7 k2 re ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 9 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k30 4 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 o2
       ·exact FQ.g17 _k30 1 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
     ·exact FQ.g17 _k30 10 u4 u5 u9 u2 u3 u7 k1 ut ez q3 q9 q4 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g17 _k30 11 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 y5 q8 q2
     ·exact FQ.g17 _k30 12 u4 u5 u9 u0 u2 u3 u7 ut erz q3 q9 q0 y5 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k20 1 q0 q5)
      ·exact False.elim (FQ.f3 _k22 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k30 13 u4 u5 u9 u0 u2 u7 k2 ut erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 14 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k30 15 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 0 u4 u5 u9 u0 u2 u3 u7 k2 ut q3 q9 q0 q2 q5 y4 q1
       ·exact FQ.g17 _k30 3 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k30 15 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k31 1 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut hz.hw q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·exact FQ.g17 _k31 2 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 3 u4 u5 u9 u2 u3 u7 k2 ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k31 4 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k30 15 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k31 1 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut hz.hw q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 5 u4 u5 u9 u2 u3 u7 k2 ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 9 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k30 15 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
     ·exact FQ.g17 _k31 6 u4 u5 u9 u2 u3 u7 k1 ut ez q3 q9 q4 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k20 1 q0 q5)
      ·exact False.elim (FQ.f3 _k22 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 7 u4 u5 u9 u0 u2 u7 k2 ut erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k31 8 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k31 9 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 10 u4 u5 u9 u2 u7 k2 re ut ez q3 q9 q0 q8 q2 y4 q1
       ·exact FQ.g17 _k30 3 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k31 9 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·exact FQ.g17 _k31 11 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 12 u4 u5 u9 u2 u3 u7 k2 ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k31 4 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k31 9 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k20 1 q0 q1)
       ·exact False.elim (FQ.f3 _k22 0 q7 q1)
       ·exact FQ.g17 _k31 13 u4 u5 u9 u2 u3 u7 k2 ut ez q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k30 9 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q0 q2 q5 q1
       ·exact FQ.g17 _k29 10 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut q3 q9 q0 q2 q1 o2
       ·exact FQ.g17 _k31 9 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k29 12 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k29 13 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
     ·exact FQ.g17 _k31 14 u4 u5 u9 u2 u3 u7 k1 ut ez q3 q9 q4 q0 q8 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k26 1 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k20 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k31 15 u4 u5 u9 u0 u2 u3 u7 k2 x8 av ezr erz q3 q9 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g17 _k32 0 u4 u5 u9 u0 u2 u3 k2 av ezr erz az q3 q9 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 1 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 2 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 3 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 4 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 5 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 6 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k26 2 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k20 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 7 u4 u5 u9 u0 u2 u3 u7 k2 x8 av ezr erz q3 q9 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g17 _k32 8 u4 u5 u9 u0 u2 u3 k2 av ezr erz az q3 q9 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 9 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 10 u4 u5 u9 u0 u2 u3 k2 k1 ut erz q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 11 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 12 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 13 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k32 14 u4 u5 u9 u2 u3 u7 k2 k1 ut ez q3 q9 q4 q0 q8 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9⟩|⟨q4,y1,y9⟩|⟨q4,y1⟩
   ·rcases h.fix with q0|⟨q0,q7,y5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with q6|q6
     ·exact False.elim (FQ.f6 _k24 0 u2 ez kwz q3 q6)
     ·exact FQ.g16 _k28 2 u4 u5 h.q.hi u2 h.q.hK k2 x9 ut kwz q3 q9 y1 y9 q0 q6
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 0 q0 q6)
     ·rcases h.uCases with q5|⟨q5,y4,o0,o7,t8⟩
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·exact False.elim (FQ.f6 _k24 0 u2 ez kwz q3 q1)
       ·exact FQ.g16 _k28 3 u4 u5 h.q.hi u2 h.q.hK k2 x9 kwz q3 q9 y1 y9 q0 q5 q1
      ·rcases splitGap53 h.q.hp (by decide) (31) with q1|q1
       ·exact False.elim (FQ.f6 _k24 0 u2 ez kwz q3 q1)
       ·exact FQ.g17 _k32 15 u4 u5 h.q.he.2 h.q.hi u2 k2 x9 uk q3 q9 y1 y9 q2 q5 o0 q1
   ·exact FQ.g16 _k28 4 u4 u5 u9 h.q.he.2 u2 x9 um ut uk ez kwz q3 q9 y1 y9
   ·exact FQ.g16 _k28 5 u4 u5 u9 h.q.he.2 u2 k2 x9 um ut uk ez kwz q9 q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,t3⟩|⟨q3,q9,t3⟩|⟨q3,q9⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k34 0 u5 u9 u2 u3 k2 x8 um ut av uk cm hg ie lf q9 q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k34 1 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hg q3 q9 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g17 _k33 0 u5 u2 u3 k4 k5 k2 x9 um ut cm hg ie q3 q9 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k33 1 u5 u9 u2 u3 k4 k5 k2 x9 um ut ie q3 q9 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k33 2 u5 u9 u2 u3 k4 k5 k2 x9 um ut ie q3 q9 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k33 3 u5 u9 u2 u3 k4 k5 k2 x9 um ut ie q3 q9 q4 q6 q2 o0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g18 _k34 2 u5 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hg q3 q9 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k20 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k34 3 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q9 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k34 4 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q9 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k34 5 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q9 q4 q6 q2 o0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f3 _k22 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·rcases hf with q6|q6
     ·exact FQ.g17 _k33 4 u9 u2 u3 k4 k5 k2 x9 um ut cm hg ie q3 t3 y1 y5 q6
     ·exact FQ.g18 _k34 6 u9 u0 u6 u2 k4 k2 x9 ut av cm hg ef gr q3 t3 y1 y5 q6
    ·exact False.elim (FQ.f3 _k22 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k22 3 q4 q0)
    ·exact FQ.g18 _k34 7 u5 u9 u2 u3 k2 x8 um ut av cm ie gr her hw t3 q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g18 _k34 8 u5 u9 u2 u3 k2 x8 um ut av cm ie gr her hw q3 t3 y1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g18 _k34 9 u5 u9 u2 u3 k2 x8 um ut av cm ie gr her hw q3 q9 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi;have u7:=h.q.hr;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=u7;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     exact FQ.g19 _k38 0 u4 u0 u6 u2 u8 k4 k5 k2 x9 x6 av hg hs hL hX wax1 q4 q6 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact FQ.g18 _k34 10 u4 u2 u3 k4 k5 k2 x9 um ut hg ie hk hL hX wax1 q4 q5 y4
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k21 0 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g19 _k38 1 u4 u0 u6 u2 u8 k4 k5 k2 x9 x6 av hg hs wax1 wax2 wax3 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g18 _k34 11 u4 u2 u3 k4 k5 k2 x9 um ut hg ie hk wax1 wax2 wax3 q4 q5 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k21 1 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g19 _k38 2 u4 u0 u6 u2 u8 k4 k5 k2 x9 x6 av hg hs wax1 wax2 wax3 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g18 _k34 12 u4 u2 u3 k4 k5 k2 x9 um ut ie hk y0 wax1 wax2 wax3 q4 q0 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k21 2 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g19 _k38 3 u4 u0 u6 u2 u8 h.q.hs k2 x9 ut av ur hg hk lmu xmu wax2 q4 y6
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g17 _k33 5 u4 u0 u6 u2 u7 h.q.hs k2 x9 x6 ur hk y0 wax0 wax1 wax2 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k39 0 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hs hX lmu2 xmu2 y0 y2 y q4 q0
    ·exact FQ.g20 _k39 1 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hk lmu2 xmu2 xmu y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·exact FQ.g20 _k39 2 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hk lmu xmu y0 y2 y q4 q0 q6
     ·exact FQ.g19 _k38 4 u2 u3 k4 k5 k2 x9 um ut cm ie hk lmu2 xmu2 y0 y2 y q4 q0 q6
    ·rcases nu with q6|q6
     ·exact FQ.g20 _k39 3 u0 u6 u2 u8 h.q.hs k2 x9 ut av cm hk lmu xmu y0 y2 y q4 q7 q6
     ·rcases h.bucket hg with q5|⟨q5,y4⟩|⟨q5,y4⟩|⟨q5,y4⟩
      ·exact False.elim (FQ.f1 _k20 2 y0 q5)
      ·exact FQ.g19 _k38 5 u0 u6 u2 u7 h.q.hs k2 x9 x6 ur hk xmu2 y0 y2 y q0 q7 q6 y4
      ·exact FQ.g19 _k38 6 u0 u6 u2 u7 h.q.hs k2 x9 x6 ur hk xmu2 y2 y q0 q7 q6 q5 y4
      ·exact FQ.g19 _k38 7 u0 u6 u2 u7 h.q.hs k2 x9 x6 ur cm hk xmu y2 y q4 q0 q6 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k26 3 u2 u3 u8 k4 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k26 4 u2 u3 u8 k4 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·exact FQ.g18 _k34 13 u4 u9 u2 k4 k2 x9 x6 av hg ie la hw high.eq wax0 wax1 wax2 y9
   ·rcases fee73 with ⟨q4,y1⟩
    ·exact FQ.g18 _k34 14 u4 u5 u9 u0 u6 u2 u8 k4 k2 x9 x6 av hg la high.eq wax0 wax1 y1
   ·rcases fee73 with ⟨q4,y1,y9,y8⟩
    ·exact FQ.g18 _k34 15 u4 u0 u6 u2 u8 k4 k2 x9 x6 av hg la high.eq wax0 wax1 wax2 wax3 y8
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with q0|q0
     ·rcases step53 k (165) with q6|q6
      ·exact False.elim (FQ.f8 _k26 5 u2 u3 u8 k4 h.so hg high.eq wax0 q6)
      ·rcases step53 i (0) with q5|q5
       ·exact False.elim (FQ.f9 _k27 0 u1 u2 u8 k4 hg la high.eq wax0 q0 q5)
       ·exact FQ.g18 _k35 0 u4 u5 u2 u8 k2 x9 ut av hg ie high.eq wax1 wax2 q4 y9 q6 q5
     ·rcases h.uCases with q6|⟨q6,q2,y6,t1,t9⟩
      ·exact FQ.g17 _k33 6 u4 u5 u0 u6 u2 k4 h.so k2 x9 x6 y0 wax0 wax1 wax2 y9 q0 q6
      ·exact FQ.g18 _k35 1 u4 u5 u0 u6 u2 k4 h.so k2 x9 um hg high.eq wax0 wax1 wax2 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k20 0 q4 q0)
     ·rcases fee73 with ⟨q6,q2,y6,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (84) with q5|q5
       ·exact False.elim (FQ.f6 _k24 1 u1 u2 u3 u8 hg lm q5)
       ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
        ·rcases step53 w (341) with y3|y3
         ·exact FQ.g18 _k35 2 u4 u9 u0 u6 u2 u8 k2 av hg high.eq wax0 wax1 wax2 q7 y6 q1 y3
         ·rcases h.uCases with o1|⟨o1,w4,w6,m6,m4⟩
          ·rcases step53 e (0) with o3|o3
           ·rcases step53 T (341) with o4|o4
            ·rcases splitGap53 h.q.hp (by decide) (85) with o6|o6
             ·exact False.elim (FQ.f7 _k25 0 u2 u8 ie lm high.eq y3 o3 o6)
             ·exact FQ.g18 _k35 3 u4 u9 u0 u2 k2 x8 ie lm high.eq y0 wax0 wax1 wax2 q7 y6 o1 o6
            ·rcases splitGap53 h.modT (by decide) (85) with o6|o6
             ·exact False.elim (FQ.f2 _k21 3 o1 o4 o6)
             ·exact FQ.g18 _k35 4 u4 u9 u2 k2 x8 ie lm high.eq y0 wax0 wax1 wax2 y6 y3 o1 o3 o6
           ·exact FQ.g18 _k35 5 u4 u9 u2 k2 x8 lm high.eq y0 wax0 wax1 wax2 q7 y6 q1 y3 o1 o3
          ·rcases step53 i (0) with o3|o3
           ·rcases step53 k (213) with o4|o4
            ·exact False.elim (FQ.f7 _k25 1 u0 lm high.w5 y0 wax0 w6 o3 o4)
            ·exact FQ.g18 _k35 6 u4 u9 u0 u6 u2 k2 x8 um high.eq y0 wax0 wax1 wax2 q7 y6 w6 o4
           ·exact FQ.g18 _k35 7 u4 u9 u2 k2 um ie lm high.eq y0 wax0 wax1 wax2 q7 y6 q1 w6 o3
        ·rcases h.uCases with y3|⟨y3,o8,t4,t7,m1⟩
         ·rcases step53 r (170) with o1|o1
          ·exact False.elim (FQ.f6 _k24 2 u2 u8 hg ie lm q5 o1)
          ·rcases step53 p (279) with o3|o3
           ·rcases step53 e (0) with o4|o4
            ·exact False.elim (FQ.f9 _k27 1 u2 x8 ie high.eq high.w5 y0 wax0 o1 o3 o4)
            ·rcases step53 T (355) with o6|o6
             ·rcases splitGap53 h.modT (by decide) (88) with o9|o9
              ·exact FQ.g18 _k35 8 u4 u9 u2 k2 x8 lm high.eq y0 wax0 wax1 wax2 q7 y6 y3 o3 o4 o9
              ·exact False.elim (FQ.f2 _k21 4 un o6 o9)
             ·rcases step53 k (212) with o9|o9
              ·exact False.elim (FQ.f8 _k26 6 u2 u3 ie lm high.eq y0 wax0 o9)
              ·exact FQ.g18 _k35 9 u4 u9 u2 k2 x8 high.eq y0 wax0 wax1 wax2 q7 y6 y3 o1 o4 o6 o9
           ·rcases step53 e (0) with o4|o4
            ·exact FQ.g18 _k35 10 u4 u9 u2 k2 x8 ie lm high.eq y0 wax0 wax1 wax2 y6 q1 y3 o1 o4
            ·rcases splitGap53 h.modT (by decide) (88) with o6|o6
             ·rcases step53 p (286) with o9|o9
              ·rcases step53 i (0) with t2|t2
               ·exact False.elim (FQ.f8 _k26 7 x8 high.eq high.w5 y0 wax0 o1 o4 o9 t2)
               ·exact FQ.g18 _k35 11 u4 u9 u2 k2 lm high.eq y0 wax0 wax1 wax2 q7 y6 y3 o1 o4 o6 t2
              ·rcases step53 i (0) with t2|t2
               ·exact FQ.g18 _k35 12 u4 u9 u2 k2 x8 lm high.eq y0 wax0 wax1 wax2 y6 q1 y3 o1 o4 t2
               ·exact FQ.g18 _k35 13 u4 u9 u2 k2 lm high.eq y0 wax0 wax1 wax2 y6 q1 y3 o1 o4 o9 t2
             ·exact FQ.g18 _k35 14 u4 u9 u2 k2 x8 lm high.eq y0 wax0 wax1 wax2 y6 y3 o1 o3 o4 o6
         ·rcases splitGap53 h.q.hp (by decide) (85) with o1|o1
          ·exact False.elim (FQ.f6 _k24 3 u1 u2 u3 hg lm t4 o1)
          ·exact FQ.g18 _k35 15 u4 u9 u2 k2 x8 um ie lm high.eq y0 wax0 wax1 wax2 y6 q1 t4 o1
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with q6|q6
      ·exact False.elim (FQ.f6 _k24 1 u1 u2 u3 u8 hg lm q6)
      ·rcases step53 r (170) with q5|q5
       ·exact False.elim (FQ.f5 _k23 0 u8 hg high.eq y1 q6 q5)
       ·rcases step53 p (798) with q1|q1
        ·exact FQ.g18 _k36 0 u4 u9 u1 u2 u3 k2 ut high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5 q1
        ·rcases step53 i (0) with y3|y3
         ·exact FQ.g18 _k36 1 u4 u9 u2 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5 q5 y3
         ·exact FQ.g18 _k36 2 u4 u9 u2 k2 ut ie high.eq y0 wax0 wax1 wax2 q4 y1 y5 q5 q1 y3
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·rcases h.highCash64 high with ⟨q5,y4⟩|q5|⟨q5,y4,o0,o7⟩|⟨q5,y4,o0,o7⟩
       ·exact False.elim (FQ.f1 _k20 1 q4 q5)
       ·rcases step53 i (0) with q1|q1
        ·exact FQ.g18 _k36 3 u4 u9 u1 u2 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 y8 y5 q5 q1
        ·exact False.elim (FQ.f3 _k22 4 u1 y1 q6 q1)
       ·exact FQ.g18 _k36 4 u4 u9 u1 u2 k2 ut high.eq y0 wax0 wax1 wax2 q4 y1 y5 y4 o0 o7
       ·exact FQ.g18 _k36 5 u4 u9 u1 k2 ut lm high.eq high.w5 y0 wax0 wax1 wax2 q4 y1 y5 q6 o7
      ·exact False.elim (FQ.f6 _k24 4 u1 u6 high.w2 y9 q6 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k36 6 u4 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k36 6 u4 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k20 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g18 _k36 7 u4 u5 u9 u2 u3 k2 x8 av ie lm high.eq high.w2 y0 wax0 y7 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 8 u4 u5 u9 u2 u3 k2 ut ie high.eq high.w2 y0 wax0 y7 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 9 u4 u5 u9 u1 k2 ut ie lm high.eq high.w5 y0 wax0 y7 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 10 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 y7 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 10 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 y7 q4 y1 y8 q7
    ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k20 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g18 _k36 11 u4 u5 u9 u2 u3 k2 x8 av ie lm high.eq high.w2 y0 wax1 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 12 u4 u5 u9 u2 u3 k2 ut ie high.eq high.w2 y0 wax1 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 13 u4 u5 u9 u1 k2 ut ie lm high.eq high.w5 y0 wax1 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 14 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax1 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k36 14 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax1 ge8 q4 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k36 15 u5 u9 u0 u6 u2 u8 k4 h.so k2 x9 x6 av high.eq high.w2 y0 o5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 0 u5 u9 u0 u6 u2 u8 k4 h.so k2 x9 x6 av high.eq high.w2 y0 o5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k37 1 u5 u9 u0 u6 u2 u8 k4 k2 x9 x6 av la high.eq high.w2 y0 o5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x225
section ProofsLocalPay72PriceProofG25663x259
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F639_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iy:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iz:=m 4 (a (s v3 v4) v7)
def iA:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def iB:=a (a (a (a (a (a (a (m 27170998771 (s v0 v1)) (m 30000003000 v1)) (m (-29999997000) v2)) (m 2875954654 v3)) (m 27124061346 (s v4 v5))) (m (-30000000000) v6)) (m (-3277350602) (s v7 v5))) (m 1186085496 v8)
def iC:=s (a (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 15 v6)) (m 42 v0)
def iD:=m 2 (k 512)
def iE:=a (a iy (k 21)) (m 15 v15)
def iF:=a (a iy (k 31)) (m 15 v15)
def iG:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iH:=m 4 (a (s v4 v7) v5)
def iI:=s (m 8 v3) (m 4 v7)
def iJ:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iK:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iL:=m 3 (k 512)
def iM:=s (a (m 3 v6) v2) (m 2 v0)
def iN:=m (-2) (k 512)
def iO:=s v10 (m 2 v5)
def iP:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iQ:=m 4 (a (s v0 v1) v2)
def iR:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def iS:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iT:=m 5 (k 512)
def iU:=m (-6) (k 512)
def iV:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iW:=m 2 v11
def g8:=L (k 2) v0
def de:=L v0 z0
def gS:=L iD v0
def hH:=E v0 (k 512)
def f5:=L (k 512) v0
def f7:=L (m 4 v0) v1
def i2:=L v1 (k 512)
def i7:=L v1 iD
def ie:=L v1 iL
def z:=L z0 v0
def gA:=L v1 (k 355)
def gB:=L (m 4 (a (k 88) z1)) (s v1 (m 2 v0))
def gC:=L (m 4 (a (k 87) z1)) (s v1 (m 2 v0))
def gb:=L v1 z0
def gH:=L (a (s v0 (m 2 v1)) z1) v2
def gI:=L v2 (s v0 (m 2 v1))
def gJ:=L iD iQ
def gK:=L iQ (k 512)
def gd:=E iQ iD
def gg:=L iL iQ
def cZ:=L v0 z1
def h0:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def h8:=L (a z0 z1) v2
def hb:=E v1 (s (a (m 2 v2) v0) v3)
def hh:=E v2 iD
def hk:=L z0 (s (a (s (m 2 v3) v1) v4) v0)
def hq:=L (m 2 (a (k 340) z1)) (s v3 v4)
def hA:=L v3 (k 682)
def hF:=L (k 512) v1
def hG:=E v2 (s (a (m 2 v1) v3) v4)
def hI:=E (m 4 (a (s v5 v4) v2)) iT
def hJ:=E v3 z1
def hK:=L (k 4) (s (m 2 v5) v2)
def hL:=L (s v4 v0) (m 2 (k 179))
def b:=L z0 v1
def hM:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hN:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hO:=E v4 z1
def hP:=E v5 z1
def d1:=L (a v2 v1) z1
def cA:=L z0 v3
def hQ:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gu:=E v5 iD
def hR:=L (s v4 v0) (m 2 (k 340))
def hS:=L (a v2 v0) v3
def hT:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v1 v2)) v3)
def hU:=L (m 2 (a (k 340) z1)) (s v4 v3)
def hV:=L v4 (k 682)
def hW:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v2)) v0)
def f6:=E v4 iD
def hX:=L (k 3) v5
def hY:=L (s v3 v0) (m 2 (k 341))
def f8:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def f9:=L (s (m 2 v5) (m 2 v2)) v6
def fa:=L v5 (a v7 v2)
def hZ:=E iH (k 512)
def fb:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def i0:=E iH iD
def i1:=L iL iH
def e6:=L (a v1 v0) z1
def e:=L z0 v2
def fc:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def e7:=L (k 512) v6
def gv:=L (a v7 z1) v5
def fd:=E v5 (s (a (m 2 v6) v2) v7)
def i3:=E iH (m 0 (k 512))
def i4:=E iH (m 1 (k 512))
def i5:=E iH iL
def i6:=L v7 (k 460)
def gw:=L (a v1 v0) v2
def gx:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def gy:=E v6 (s (a (m 2 v4) v5) v3)
def gz:=L (m 11 (k 512)) (m 4 (a (s v7 v3) v6))
def bp:=L v2 z0
def i8:=L v7 (k 725)
def i9:=L v7 (k 724)
def D:=L z0 v4
def ia:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def ib:=L (k 512) v7
def ic:=E v6 (s (a (m 2 v7) v3) v8)
def ig:=E (m 4 (a (s v5 v8) v6)) iT
def ih:=L (s v8 v0) (m 2 (k 178))
def ii:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def ij:=L (a v3 v0) v7
def ik:=E v5 (s (a (m 2 v6) v1) v8)
def il:=E (m 4 (a (s v4 v8) v5)) iT
def im:=L v8 (k 358)
def io:=L (m 2 (a (k 178) z1)) (s v8 v7)
def ip:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v5) v6
def iq:=L (a v3 v0) v5
def ir:=E v2 (s (a (m 2 v7) v4) v8)
def it:=L (m 5 v2) (a (a (s (a (m 4 v7) (m 4 v8)) (m 2 v5)) (m 5 v3)) (k 2))
def iu:=E v7 iD
def iv:=L (m 11 (k 512)) (m 4 (a (s v1 v8) v2))
def iw:=L (a (k 682) z1) v8
def ix:=L v6 (k 279)
def cp:=L v5 z0
def f:=T (a (a (a (a (a (a iB (m 1192335637 v9)) (m 1774882019 v10)) (m 100 v11)) (m 1592261319 v12)) (m 1249553792 v13)) (m 819337984 v14)) z0
def c:=L z0 v8
def o:=L z0 v11
def M:=L z0 v9
def b8:=L z0 v10
def bx:=L v6 v4
def I:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def w:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def df:=L z0 (a (a v3 v7) v0)
def g9:=E (a (s v3 v4) v7) z0
def i:=L z0 v12
def bm:=L z0 v13
def cx:=L z0 v14
def b9:=L (k 512) v11
def bS:=L (m 0 (k 512)) v14
def g:=L (n (k 512)) v12
def bz:=L v6 z1
def d:=L (m 2 v5) v10
def bt:=L (a v2 v5) z1
def eQ:=L v5 (a v3 v0)
def J:=L (a (a v6 v0) v2) z1
def ga:=L iz (n (k 512))
def A:=L (n (k 512)) v13
def x:=L iN v14
def h:=L iN v13
def bJ:=L v5 z1
def gD:=L iz iN
def gE:=L (a iU (m 1 iz)) v14
def q:=L z0 v6
def cX:=L (a (a (s (s iI (k 34)) (m 31 v0)) v15) v6) v9
def cj:=L (a v2 (m 3 v5)) v15
def r:=E iz (k 512)
def cy:=L (s (a (a (s (m 5 (a (a iI v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def y:=L (m (-3) (k 512)) v14
def gF:=L iO (m 4 (k 258))
def l:=L (a v0 v2) z1
def gG:=L (m 4 (a (k 258) z1)) iO
def dQ:=L (s (m 2 v7) (m 2 v0)) v15
def bi:=L (s (a (s (m 5 (a (a iI v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def N:=L v15 (a (a (m 2 v4) v0) z1)
def dR:=L v3 (s v15 (m 2 v7))
def t:=L v10 z0
def cY:=L (a v4 (m 2 v7)) (m 2 v15)
def dS:=L (s iA (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bA:=L v15 z1
def bT:=L z0 (a iE iV)
def br:=L z0 v5
def eR:=L z0 (a iE iR)
def dg:=L z0 (a iE iS)
def cG:=L z0 (a iE iP)
def eS:=L z0 (a (m 6 iE) iJ)
def eT:=L z0 (a (m 12 iE) iK)
def bK:=L (s iA (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def eU:=L z0 (a iF iV)
def ck:=L v7 (a v4 v0)
def gc:=L z0 (a iF iR)
def eV:=L z0 (a iF iS)
def eW:=L z0 (a iF iP)
def dh:=L z0 (a (m 6 iF) iJ)
def di:=L z0 (a (m 12 iF) iK)
def dT:=L (s iA (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bN:=L (s iA (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def bO:=L (s iA (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bU:=E iz iD
def bs:=L iU v14
def cl:=L iL iz
def j:=T (a (a (a (a (a (a (a (a iB (m 30000005000 v6)) (m 1192335637 v9)) (m 1774882019 v10)) (m (-15033728553) v11)) (m 100 v12)) (m 1592261319 v13)) (m 1249553792 v14)) (m 819337984 v15)) z0
def b5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bV:=L (s v11 (k 512)) v8
def b3:=L (a v0 v2) v6
def dj:=L (s iW v0) v4
def bh:=L iU v15
def dU:=L iD v11
def bj:=E v8 v11
def dk:=E v11 iL
def dl:=L iW (m 3 v8)
def eX:=L (m 4 (k 512)) v11
def eY:=L (m 4 (k 512)) v8
def dV:=L v11 v4
def dW:=L (a (k 512) v6) v4
def gL:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def eZ:=L (m 2 v5) (a v4 v0)
def cm:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def f0:=L (m 2 v2) v4
def bg:=E v11 (k 512)
def gM:=L (m 4 (k 512)) v13
def gN:=L iL v14
def gf:=L (m 6 (k 512)) v15
def f1:=E iz iT
def cH:=L (m 0 (k 512)) v15
def gO:=L (a (k 358) z1) v4
def gP:=L (n v0) v3
def bn:=L (a (a (s (s iI (k 34)) (m 31 v0)) v16) v6) v9
def b4:=L (a v2 (m 3 v5)) v16
def gh:=L (a iU (m 1 iz)) v15
def bk:=L z0 v16
def gQ:=L iz z0
def dm:=L (a iW v16) (a v7 v4)
def f2:=L v7 v4
def gR:=L iT iz
def dn:=L (m 7 (k 512)) iz
def dp:=L (n (k 512)) v14
def dX:=L (s (m 4 v11) (m 2 (a v4 v0))) v16
def gT:=L v16 (k 512)
def dY:=L (m (-4) (k 512)) v15
def dZ:=L iD v13
def gU:=L v16 iD
def gi:=L (k 512) v14
def gV:=L v16 (s (m 4 v11) (k 512))
def gW:=E v3 (s v4 v7)
def gX:=L (s v16 (k 512)) v13
def gY:=L (s v16 iD) v14
def gZ:=L (a iN (m 2 v16)) v15
def h1:=L (a v4 z1) v7
def B:=E v7 (s (a iW v16) v4)
def h2:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def gj:=E iz iL
def h3:=L (s v4 v6) (m 2 (k 230))
def h4:=L (a (k 460) z1) v4
def h5:=L (m 2 (a (k 230) z1)) (s v4 v6)
def h6:=E iz (m 4 (k 512))
def bb:=L iN v15
def h7:=L (k 2) v10
def e0:=L (k 3) v16
def gk:=E v2 z1
def gl:=E v16 z1
def h9:=L (m 2 (a (k 179) z1)) (s v4 v6)
def ba:=G (m 2 (s (m 3 v4) iW)) (a (m 3 (s v16 v0)) v6)
def cn:=E iz (m 6 (k 512))
def bW:=L (s (a (a (s (m 5 (a (a iI v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def co:=L (m (-3) (k 512)) v15
def gm:=L v6 z0
def ha:=L iO (m 4 (k 174))
def dq:=L (a z0 z1) v6
def bB:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def hc:=L (m 4 (a (k 174) z1)) iO
def cI:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def cz:=L (s (s (s iC (k 31)) (m 15 v16)) (m 20 iG)) (m 2 v9)
def hd:=L v9 (k 1653)
def f3:=L iM iG
def he:=L (a (k 1653) z1) v9
def hf:=L v3 (k 426)
def hg:=L (a (k 426) z1) v3
def e1:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def f4:=L (k 2) iM
def e2:=L (s (s (s iC (k 31)) (m 15 v16)) (m 20 iM)) (m 2 v9)
def e3:=L iG z0
def e4:=L (s (s (a (m 5 (a (a iI v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def e5:=L (m 8 (k 512)) iz
def bo:=E v11 iD
def hi:=L iz (m 9 (k 512))
def hj:=E iz (m 10 (k 512))
def bw:=L (m 11 (k 512)) iz
def gn:=L iO (m 4 (k 87))
def d0:=L (a (k 682) z1) v4
def hl:=L (s v4 v6) (m 2 (k 341))
def go:=L (m 2 (a (k 341) z1)) (s v4 v6)
def hm:=L (a (k 725) z1) v3
def hn:=L (a (k 355) z1) v10
def ho:=L (a (k 724) z1) v3
def gp:=L (m 4 (a (k 87) z1)) iO
def hp:=L (a (k 279) z1) v9
def gq:=L (a z0 z1) v0
def hr:=L v9 (k 798)
def hs:=L (a (k 798) z1) v9
def ht:=L v16 z1
def hu:=L (k 2) v16
def hv:=L (s (s (s iC (k 21)) (m 15 v16)) (m 20 iG)) (m 2 v9)
def hw:=L (s (s (s iC (k 21)) (m 15 v16)) (m 20 iM)) (m 2 v9)
def hx:=L iz (m 15 (k 512))
def hy:=E iz (m 16 (k 512))
def hz:=L (m 17 (k 512)) iz
def dr:=L (m 4 (s (s (a v16 iW) v7) v4)) v17
def hB:=L v17 (k 512)
def hC:=L v17 iD
def hD:=L v17 iL
def gr:=L (s v17 (k 512)) v13
def gs:=L (s v17 iD) v14
def hE:=L (a iN (m 2 v17)) v15
def U:Int:=1638675968
def V:Int:=200
def W:Int:=2499107584
def b0:Int:=3184522638
def b1:Int:=1192335637
def b2:Int:=2384671274
def b6:Int:=2372170992
def b7:Int:=5658008458
def bc:Int:=1000
def bd:Int:=12495537920
def be:Int:=15922613190
def bf:Int:=8193379840
def bl:Int:=3549764038
def bq:Int:=11860854960
def bu:Int:=20296946706
def bv:Int:=23846710744
def bC:Int:=1200
def bD:Int:=14994645504
def bE:Int:=17748820190
def bF:Int:=19107135828
def bG:Int:=28290042290
def bH:Int:=28963434621
def bI:Int:=9832055808
def bL:Int:=11923356370
def bM:Int:=33948050748
def bP:=-66806668485
def bQ:Int:=14233025952
def bR:Int:=1774882019
def bX:Int:=100596684802
def bY:Int:=3277351936
def bZ:Int:=47693421488
def ca:Int:=4916027904
def cb:Int:=4998215168
def cc:Int:=50000
def cd:Int:=54790060174
def ce:Int:=6369045276
def cf:Int:=72306642512
def cg:Int:=7497322752
def ch:Int:=87730385956
def ci:Int:=9553567914
def cq:Int:=10000
def cr:Int:=11316016916
def cs:Int:=16974025374
def ct:Int:=5324646057
def cu:Int:=56883089068
def cv:Int:=613124425
def cw:Int:=67656489020
def cB:=-13361333697
def cC:Int:=2994460529
def cD:Int:=4744341984
def cE:Int:=7116512976
def cF:Int:=71540126244
def cJ:Int:=101484733530
def cK:Int:=1186085496
def cL:Int:=119233553720
def cM:Int:=1249553792
def cN:Int:=13361333697
def cO:Int:=1592261319
def cP:Int:=19423359372
def cQ:Int:=24580139520
def cR:Int:=37486613760
def cS:Int:=4102203504
def cT:Int:=47767839570
def cU:Int:=819337984
def cV:Int:=84870126870
def cW:Int:=9760211962
def d2:=-2372170992
def d3:Int:=12948906248
def d4:Int:=1437977327
def d5:Int:=155386874976
def d6:Int:=304454200590
def d7:Int:=357700661160
def d8:Int:=3577006911
def d9:Int:=40593893412
def da:Int:=47693425480
def db:Int:=60890840118
def dc:Int:=71540132232
def dd:Int:=7154013822
def ds:=-133613336970
def dt:=-155386874976
def du:Int:=16386759680
def dv:Int:=169740253740
def dw:Int:=17885031561
def dx:Int:=17885034555
def dy:Int:=20000013328
def dz:Int:=23721709920
def dA:Int:=24991075840
def dB:Int:=31845226380
def dC:Int:=35582564880
def dD:Int:=40922665800
def dE:Int:=43865192978
def dF:Int:=48076679622
def dG:Int:=49160279040
def dH:Int:=51795624992
def dI:Int:=56580084580
def dJ:Int:=5961674193
def dK:Int:=5961678185
def dL:Int:=71165129760
def dM:Int:=74973227520
def dN:Int:=79966144078
def dO:Int:=8983381587
def dP:Int:=95535679140
def e8:=-11860854960
def e9:Int:=106441957336
def ea:Int:=1109054432619
def eb:Int:=11821484668
def ec:Int:=144230038866
def ed:Int:=167039668512
def ee:Int:=180000107976
def ef:Int:=18293701602
def eg:Int:=191156948078
def eh:Int:=21334907780
def ei:Int:=219063884190
def ej:Int:=238467107440
def ek:Int:=254581567210
def el:Int:=269835891441
def em:Int:=27395030087
def en:Int:=28441544534
def eo:Int:=31923365706
def ep:Int:=33828244510
def er:Int:=33830942022
def es:Int:=36587379252
def et:Int:=37851136641
def eu:Int:=380679159870
def ev:Int:=4096689920
def ew:Int:=4266981556
def ey:Int:=53246436618
def ez:Int:=536398655028
def eA:Int:=537700787100
def eB:Int:=548857657202
def eC:Int:=5930427480
def eD:Int:=5961642193
def eE:Int:=6153305256
def eF:Int:=6207319875
def eG:Int:=6762951390
def eH:Int:=67695312770
def eI:Int:=70067483762
def eJ:Int:=7189886635
def eK:Int:=77638022786
def eL:Int:=7961306595
def eM:Int:=8874410095
def eN:Int:=9538685096
def eO:Int:=96536517386
def eP:Int:=9760227962
def fe:=-146974670667
def ff:=-160336004364
def fg:=-26722667394
def fh:=-6207319875
def fi:=-73160671715
def fj:=-80168002182
def fk:=-91818929822
def fl:Int:=0xf4eb2218da
def fm:Int:=106492861260
def fo:Int:=106747694640
def fp:Int:=112459841280
def fq:Int:=1210587182160
def fr:Int:=121781680236
def fs:Int:=1257701171100
def ft:Int:=1263450043110
def fu:Int:=128680481060
def fv:Int:=141450211450
def fw:Int:=143303518710
def fx:Int:=1442300388660
def fy:Int:=159739381710
def fz:Int:=160436464422
def fA:Int:=172297319382
def fB:Int:=178850285670
def fC:Int:=1800000900120
def fD:Int:=1914893543370
def fE:Int:=1973102433540
def fF:Int:=202969467060
def fG:Int:=216919939512
def fH:Int:=219063894170
def fI:Int:=232914068358
def fJ:Int:=238467087480
def fK:Int:=2490881178150
def fL:Int:=254610380610
def fM:Int:=262876673004
def fN:Int:=333969243477
def fO:Int:=400976153206
def fP:Int:=418661358700
def fQ:Int:=438127788340
def fR:Int:=446170498064
def fS:Int:=447126338885
def fT:Int:=462016056190
def fU:Int:=473047175920
def fV:Int:=480766796220
def fW:Int:=493073406732
def fX:Int:=525753346008
def fY:Int:=529226729984
def fZ:Int:=596167718700
def g0:Int:=651919325915
def g1:Int:=657191742390
def g2:Int:=715401262440
def g3:Int:=771628865150
def g4:Int:=779470963220
def g5:Int:=799661440780
def g6:Int:=927865151365
def g7:Int:=933822606810
@[reducible] def c0:List FQ.C:=[p [g8,de] [1,1],p [de,g8] [1,1],p [gS,hH] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f5,f7,i2] [4,1,1],p [f5,f7,i7] [4,1,1],p [f5,f7,ie] [4,1,1],p [z,gA,gB] [2,1,1],p [z,gC,gb] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gH,gI] [1,1],p [gJ,gK] [1,1],p [gd,gg] [1,1],p [gg,gd] [1,1],p [cZ,h0,gb,h8] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [z,hb,hh,hk,hq,hA] [2,-1,-2,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [cZ,hF,hG,hI,hJ,hK,hL] [10,12,-6,1,-6,2,10],p [cZ,b,hM,hN,hO,hP] [2,1,1,1,-3,1],p [cZ,b,d1,cA,hQ,gu,hR] [5,3,3,3,1,-4,6],p [z,b,hS,hT,gu,hU,hV] [3,3,3,1,-4,2,8],p [cZ,b,d1,hW,f6,hX,hY] [5,3,3,1,-4,3,6]]
@[reducible] def c5:List FQ.C:=[p [z,b,d1,cA,f8,f9,fa,hZ,fb] [1,51,43,2,2,1,4,-1,1],p [z,b,d1,cA,f8,f9,fa,i0,fb] [1,51,43,2,2,1,4,-1,1],p [z,b,d1,cA,f8,f9,fa,i1,fb] [1,51,43,2,2,1,4,1,1],p [z,e6,e,cA,fc,e7,gv,fd,i3] [14,6,1,2,2,2,5,-1,1],p [z,e6,e,cA,fc,e7,gv,fd,i4] [14,6,1,2,2,2,5,-1,1],p [z,e6,e,cA,fc,e7,fd,i5,i6] [14,6,6,2,2,12,-6,1,10],p [z,gw,gx,gy,f6,gz,bp,i8] [12,12,4,12,8,3,8,12],p [z,e6,gw,gx,gy,f6,gz,i9] [12,8,4,4,12,8,3,12]]
@[reducible] def c6:List FQ.C:=[p [cZ,b,d1,cA,D,ia,ib,ic,ig,ih] [10,14,6,6,2,2,12,-6,1,10],p [z,b,e,ii,e7,ij,ik,il,im,io] [14,6,2,2,12,6,-6,1,16,6],p [z,ip,iq,ir,it,iu,iv,iw,ix,cp] [210,5,210,5,11,54,10,1,5,183]]
@[reducible] def c7:List FQ.C:=[p [f,c,z,e,b,o,M,b8,bx,I,w,df,g9,i,bm,cx] [1,cK,21017677515,6153324256,2829004229,100,b1,bR,11923339372,11923355372,eE,16000,-2875938654,cO,cM,cU],p [f,c,z,e,b,M,b8,bx,I,w,df,g9,i,bm,b9,bS] [1,cK,21017677515,6153324256,2829004229,b1,bR,11923339372,11923355372,eE,16000,-2875938654,cO,cM,100,cU],p [f,c,g,bz,z,b,o,M,d,bt,eQ,J,df,ga,A,x] [2,b6,b0,28287288900,26054676642,b7,V,b2,bl,28287282900,12306610512,31712711100,bZ,13562030673,W,U],p [f,c,g,h,bz,z,b,M,d,bt,eQ,J,df,ga,b9,bS] [2,b6,b0,W,28287288900,26054676642,b7,b2,bl,28287282900,12306610512,31712711100,bZ,13562030673,V,U],p [f,c,g,h,bz,z,b,o,M,bJ,d,eQ,J,df,gD,gE] [2,b6,b0,W,6000,54341959542,b7,V,b2,28287282900,bl,12306610512,59999994000,bZ,11923354705,U]]
@[reducible] def c8:List FQ.C:=[p [f,c,g,h,q,e,D,b,o,cX,cj,I,w,r,cy,y,gF] [62,73537300752,98720201778,77472335104,2723592081779,6991237629056,119929394739,175398262198,6200,13419331742,315946720502,94779789381,4172865571896,-676470738141,60505477752,50798955008,131979225830],p [f,c,g,h,q,e,l,D,b,o,cX,cj,I,w,r,y,gG] [2,b6,b0,W,27276869,118175366216,60505477752,21434796597,b7,V,b2,b2,16719939795,dD,fh,U,bl],p [f,c,g,h,q,e,l,D,b,cX,cj,I,w,r,cy,b9,bS] [4,cD,ce,cb,79924244593,fN,65989612915,26895655023,cr,cC,11868870624,21015705457,ed,-26613695902,bR,400,bY],p [f,c,g,h,q,e,l,b,o,cj,I,w,dQ,r,bi,cy,y] [12,bQ,bF,bD,ek,ea,el,bM,bC,ey,es,ez,ef,fk,cC,ct,bI],p [f,c,g,h,q,e,l,b,cj,I,w,dQ,r,bi,cy,b9,bS] [12,bQ,bF,bD,ek,ea,el,bM,ey,es,ez,ef,fk,cC,ct,bC,bI],p [f,c,g,h,e,l,b,o,N,b8,d,J,I,r,bi,dR,y] [6,cE,ci,cg,166058745210,e9,cs,600,ec,10649286126,5988,eO,cF,fi,b2,ee,ca],p [f,c,g,h,e,l,b,N,b8,d,J,I,r,bi,dR,b9,bS] [6,cE,ci,cg,166058745210,e9,cs,ec,10649286126,5988,eO,cF,fi,b2,ee,600,ca],p [f,c,g,h,e,D,b,o,d,J,w,r,t,cY,dS,y,bA] [8,9488683968,12738090552,9996430336,92757756466,280480383135,22632033832,800,95386842976,4161991094,211991296166,-53445334788,81187786824,61697849381,4769342548,6554703872,171089124242],p [f,c,g,h,q,e,b,o,N,cX,d,J,w,r,t,y,bT] [18,21349538928,28660703742,22491968256,1145486712888,1148936086102,50922076122,1800,107310195354,1996,214620396696,394315021482,754620702660,-120251997285,182672520354,14748083712,10731019735],p [f,c,g,h,e,l,D,b,o,N,b8,br,I,r,y,eR,dg] [20,dz,dB,dA,141959849880,257361172080,176934394840,dI,2000,300000179960,35497640380,7664402920,242299308900,ds,du,9038330813,2885025557],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,cY,y,cG] [2,b6,b0,W,47693461472,dN,43812778834,dJ,b7,V,bv,dF,cB,bu,dx,U,b1],p [f,c,g,h,q,e,l,D,b,o,N,d,w,r,t,y,eS] [12,bQ,bF,bD,95387066912,336716588028,fM,143080252488,bM,bC,da,143080264464,fG,fj,fr,bI,b1],p [f,c,g,h,q,e,l,D,b,o,N,d,w,r,t,y,eT] [24,28466051904,38214271656,29989291008,286160984784,864206877976,fX,286160504976,67896101496,2400,da,286160528928,fY,ff,243563360472,19664111616,b1],p [f,c,g,h,q,e,l,b,N,d,w,r,bi,t,dS,b9,bS] [30,dC,cT,cR,fS,fD,g1,cV,fB,d7,fs,-200419995475,1996,d6,dw,3000,cQ],p [f,c,g,h,D,b,o,bx,d,I,w,r,t,bK,y,eU,bA] [10,bq,be,bd,357173195290,bG,bc,11539103340,49818083970,69415469750,100339519020,bP,32069263780,3986177808,bf,1975500377,139340338010],p [f,c,g,h,q,e,b,o,N,d,J,w,r,t,bK,y,bT] [10,bq,be,bd,636381474725,638297767950,bG,bc,59616791830,cL,ei,419233703740,bP,cJ,499,bf,5961677686]]
@[reducible] def c9:List FQ.C:=[p [f,c,g,h,q,D,b,o,N,d,J,I,ck,r,t,y,dg] [2,b6,b0,W,27676455527,15753101165,b7,V,bL,15753103161,43812778834,8093607583,36153323252,cB,12203339123,U,b1],p [f,c,g,h,q,D,b,o,d,J,I,ck,r,t,bK,y,cG] [4,cD,ce,cb,37467876499,43429558700,cr,400,19582849952,63778844928,28110571536,72306646504,fg,12483321876,b1,bY,b1],p [f,c,g,h,q,D,b,o,N,d,J,I,ck,r,t,y,eS] [12,bQ,bF,bD,189905445902,94518606990,bM,bC,da,94518618966,fM,48561645498,fG,fj,73220034738,bI,b1],p [f,c,g,h,q,D,b,o,N,d,J,I,ck,r,t,y,eT] [24,28466051904,38214271656,29989291008,379810891804,189037213980,67896101496,2400,da,189037237932,fX,97123290996,fY,ff,146440069476,19664111616,b1],p [f,c,g,h,D,b,o,b8,br,I,w,r,bK,y,gc,eV,bA] [10,bq,be,bd,348957294860,bG,bc,bE,18893854680,fu,21319503940,bP,1154013222,bf,2832164586,1975500377,139340338010],p [f,c,g,h,q,b,o,N,d,J,w,ck,r,t,bK,y,bT] [10,bq,be,bd,317232590750,bG,bc,59616791830,cL,ei,100084819765,319148883975,bP,cJ,499,bf,5961677686],p [f,c,g,h,q,e,l,D,b,o,N,d,w,r,t,y,dg] [2,b6,b0,W,11923392362,56119431338,43812778834,23846708748,b7,V,bL,bv,36153323252,cB,bu,U,b1],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bK,y,cG] [4,cD,ce,cb,17885106539,88392149936,63778844928,71540130236,cr,400,bZ,72306646504,fg,d9,b1,bY,b1],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bK,y,eW] [4,cD,ce,cb,17885106539,88392149936,63778844928,71540130236,cr,400,bZ,72306646504,fg,d9,b1,bY,b1],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bK,y,dh,bA] [130,154191114480,206993971470,162441992960,3527093825765,367770549770,13000,230734662470,890820984795,403660141000,1751866268860,198133536140,-868486690305,53795811881,106513937920,3951000754,1771914386590],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bK,y,di,bA] [140,166051969440,222916584660,174937530880,3795369504090,396060592060,14000,248483482660,0xeb650c2366,264513965520,1801526734840,298473055160,-935293358790,59757490066,114707317760,1975500377,1871744717060],p [f,c,g,h,q,b,o,N,d,J,w,ck,r,t,y,di,bT] [60,dL,dP,dM,1903395579430,dv,6000,357700651180,715401322320,1314383365020,600508858710,1914893403650,-400840010910,608908401180,dG,499,35770063122],p [f,c,g,h,e,l,b,N,b8,br,J,I,r,bi,bK,b9,bS] [90,fo,fw,fp,fK,g3,fL,ft,fy,fC,fU,fE,-572409760795,5770051114,45000026994,9000,73740418560],p [f,c,g,h,e,l,D,b,o,d,J,w,r,t,cY,dT,y] [2,b6,b0,W,dN,et,dJ,b7,V,bv,eD,dF,cB,bu,dx,b1,U],p [f,c,g,h,e,l,D,b,d,J,w,r,t,cY,dT,b9,bS] [2,b6,b0,W,dN,et,dJ,b7,bv,eD,dF,cB,bu,dx,b1,V,U],p [f,c,g,h,q,D,b,o,d,I,w,r,t,bN,y,eU,bA] [10,bq,be,bd,98080786380,428504965750,bG,bc,109610751090,9622802630,180063075180,bP,91861930900,1993088904,bf,3968589281,199133005130]]
@[reducible] def c10:List FQ.C:=[p [f,c,g,h,q,e,b,o,N,d,J,w,r,t,bN,y,bT] [10,bq,be,bd,636381372430,638297618250,bG,bc,59616851710,cL,ei,419233623900,bP,cJ,998,bf,5961677187],p [f,c,g,h,q,D,b,o,N,d,J,I,r,t,y,eR,dg] [20,dz,dB,dA,186381247140,247914319780,dI,2000,300000179960,67147723480,257361172080,171319383960,ds,31650083100,du,9038330813,2885025557],p [f,c,g,h,q,D,b,o,d,J,I,ck,r,t,bN,y,cG] [22,26093880912,35029749018,27490183424,387904505387,155399078260,62238093038,2200,155399100216,fR,106914717968,fW,fe,116351695798,d8,18025435648,eN],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bN,y,eV,bA] [10,bq,be,bd,367842180890,bG,bc,bE,20976892050,18893854680,fu,21319503940,bP,1993088904,bf,3968589281,199133005130],p [f,c,g,h,q,b,o,N,d,J,w,ck,r,t,y,gc,bT] [10,bq,be,bd,317232603225,bG,bc,59616791830,cL,ei,100084819765,319148883975,bP,cJ,bf,499,5961677686],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bN,y,cG] [22,26093880912,35029749018,27490183424,327892696087,772317377528,fR,262313796228,62238093038,2200,262313818184,fW,fe,223266413766,d8,18025435648,eN],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bN,y,eW] [22,26093880912,35029749018,27490183424,327892696087,772317377528,fR,262313796228,62238093038,2200,262313818184,fW,fe,223266413766,d8,18025435648,eN],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bN,y,dh,bA] [250,296521374000,398065329750,312388448000,9017468004605,707251057250,25000,443720504750,306149890795,1107320651960,3534499168980,215500456020,-1670166712125,53795811881,204834496000,15874357124,4938639235440],p [f,c,g,h,q,b,o,N,d,J,w,ck,r,t,y,dh,bT] [30,dC,cT,cR,951697789715,cV,3000,178850335570,d7,657191682510,300254429355,957446681865,-200420005455,d6,cQ,499,dw],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bN,y,di,bA] [130,154191114480,206993971470,162441992960,4762105405165,367770549770,13000,230734662470,213170757435,245620110840,1672846253780,277153551220,-868486690305,29878745033,106513937920,3968589281,2549043173880],p [f,c,g,h,e,l,D,b,o,N,d,w,r,t,y,eR,dg] [40,47443419840,63690452760,49982151680,526219008660,757021653060,596168098580,113160169160,4000,357701051020,476934214880,484598617800,-267226673940,405938934120,32773519360,5961696181,17885016559],p [f,c,g,h,e,l,b,N,b8,d,J,I,r,bi,bN,b9,bS] [50,59304274800,79613065950,62477689600,g7,fT,fv,fl,88744051050,49900,g4,fZ,-284672069335,9872254618,15000008998,5000,40966899200],p [f,c,g,h,q,D,b,o,d,I,w,r,t,bO,y,eU,bA] [10,bq,be,bd,61540823140,461723114150,bG,bc,89679862050,29553691670,153488556460,bP,71931041860,2657451872,bf,3304226313,fH],p [f,c,g,h,q,e,l,b,o,N,d,w,r,t,bO,y,bT] [10,bq,be,bd,417317508200,638297668150,fH,bG,bc,59616841730,cL,419233643860,bP,cJ,998,bf,5961677187],p [f,c,g,h,q,e,D,b,o,d,J,w,r,t,bO,y,cG] [20,dz,dB,dA,754097092065,g5,fJ,dI,2000,ej,fQ,fV,ds,fF,d8,du,8346349459],p [f,c,g,h,q,e,D,b,o,N,d,J,w,r,t,y,eS] [12,bQ,bF,bD,358263739916,336716588028,143080252488,bM,bC,da,143080264464,fM,fG,fj,fr,bI,b1]]
@[reducible] def c11:List FQ.C:=[p [f,c,g,h,q,e,D,b,o,N,d,J,w,r,t,y,eT] [24,28466051904,38214271656,29989291008,811914330792,864206877976,286160504976,67896101496,2400,da,286160528928,fX,fY,ff,243563360472,19664111616,b1],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bO,y,eV,bA] [10,bq,be,bd,391094884770,bG,bc,bE,37585966250,18893854680,fu,21319503940,bP,2657451872,bf,3304226313,fH],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bO,y,cG] [20,dz,dB,dA,315969303725,g5,fQ,fJ,dI,2000,ej,fV,ds,fF,d8,du,8346349459],p [f,c,g,h,q,e,l,D,b,o,d,w,r,t,bO,y,eW] [20,dz,dB,dA,315969303725,g5,fQ,fJ,dI,2000,ej,fV,ds,fF,d8,du,8346349459],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bO,y,dh,bA] [190,225356244240,302529650610,237415220480,7348197152805,537510803510,19000,337227583610,598485437795,755490396480,2643182718920,206816996080,-1269326701215,53795811881,155674216960,9912678939,4162213989230],p [f,c,g,h,q,e,b,o,N,d,J,w,r,t,y,dh,bT] [30,dC,cT,cR,1909144471580,1914893363730,cV,3000,178850335570,d7,657191682510,1257701111220,-200420005455,d6,cQ,499,dw],p [f,c,g,h,D,b,o,b8,bx,br,I,w,r,bO,y,di,bA] [400,474434198400,636904527600,499821516800,0xe49bdcfda04,1131601691600,40000,709952807600,1437354123740,755754187200,5147219242400,852780157600,-2672266739400,119514980132,327735193600,9912678939,8762555766800],p [f,c,g,h,q,e,b,o,N,d,J,w,r,t,y,di,bT] [60,dL,dP,dM,3818288983080,3829786807300,dv,6000,357700651180,715401322320,1314383365020,2515402262360,-400840010910,608908401180,dG,499,35770063122],p [f,c,g,h,e,l,b,N,b8,d,J,I,r,bi,bO,b9,bS] [60,dL,dP,dM,fq,g0,dv,fx,fm,59880,g6,g2,-356606492200,8846703742,22500013497,6000,dG],p [f,c,g,h,q,e,l,D,b,o,cX,cj,I,w,bU,cy,bs] [4,cD,ce,cb,79924244593,fN,65989612915,26895655023,cr,400,cC,11868870624,21015705457,ed,-26613695902,bR,bY],p [f,c,g,h,q,e,l,b,o,cj,I,w,dQ,bU,bi,cy,bs] [12,bQ,bF,bD,ek,ea,el,bM,bC,ey,es,ez,ef,fk,cC,ct,bI],p [f,c,g,h,e,l,b,o,N,bx,d,J,bU,bi,t,dR,bs] [6,cE,ci,cg,22978492722,e9,cs,600,ec,cF,dc,eO,fi,b2,db,ee,ca],p [f,c,g,h,q,e,l,b,o,N,d,w,bU,bi,t,dS,bs] [30,dC,cT,cR,fS,fD,g1,cV,3000,fB,d7,fs,-200419995475,1996,d6,dw,cQ],p [f,c,g,h,e,l,b,o,N,b8,br,J,I,bU,bi,bK,bs] [90,fo,fw,fp,fK,g3,fL,9000,ft,fy,fC,fU,fE,-572409760795,5770051114,45000026994,73740418560],p [f,c,g,h,e,l,D,b,o,d,J,w,bU,t,cY,dT,bs] [2,b6,b0,W,dN,et,dJ,b7,V,bv,eD,dF,cB,bu,dx,b1,U],p [f,c,g,h,e,l,b,o,N,b8,d,J,I,bU,bi,bN,bs] [50,59304274800,79613065950,62477689600,g7,fT,fv,5000,fl,88744051050,49900,g4,fZ,-284672069335,9872254618,15000008998,40966899200]]
@[reducible] def c12:List FQ.C:=[p [f,c,g,h,e,l,b,o,N,b8,d,J,I,bU,bi,bO,bs] [60,dL,dP,dM,fq,g0,dv,6000,fx,fm,59880,g6,g2,-356606492200,8846703742,22500013497,dG],p [f,c,g,h,q,e,l,D,b,o,cX,cj,I,w,cl,cy,bs] [4,cD,ce,cb,79924244593,fN,65989612915,26895655023,cr,400,cC,11868870624,21015705457,ed,26613695902,bR,bY],p [f,c,g,h,q,e,l,b,o,cj,I,w,dQ,cl,bi,cy,bs] [12,bQ,bF,bD,ek,ea,el,bM,bC,ey,es,ez,ef,91818929822,cC,ct,bI],p [f,c,g,h,e,l,b,o,N,bx,d,J,cl,bi,t,dR,bs] [6,cE,ci,cg,22978492722,e9,cs,600,ec,cF,dc,eO,73160671715,b2,db,ee,ca],p [f,c,g,h,q,e,l,b,o,N,d,w,cl,bi,t,dS,bs] [30,dC,cT,cR,fS,fD,g1,cV,3000,fB,d7,fs,200419995475,1996,d6,dw,cQ],p [f,c,g,h,e,l,b,o,N,b8,br,J,I,cl,bi,bK,bs] [90,fo,fw,fp,fK,g3,fL,9000,ft,fy,fC,fU,fE,572409760795,5770051114,45000026994,73740418560],p [f,c,g,h,e,l,D,b,o,d,J,w,cl,t,cY,dT,bs] [2,b6,b0,W,dN,et,dJ,b7,V,bv,eD,dF,cN,bu,dx,b1,U],p [f,c,g,h,e,l,b,o,N,b8,d,J,I,cl,bi,bN,bs] [50,59304274800,79613065950,62477689600,g7,fT,fv,5000,fl,88744051050,49900,g4,fZ,284672069335,9872254618,15000008998,40966899200],p [f,c,g,h,e,l,b,o,N,b8,d,J,I,cl,bi,bO,bs] [60,dL,dP,dM,fq,g0,dv,6000,fx,fm,59880,g6,g2,356606492200,8846703742,22500013497,dG],p [j,A,l,b,b5,i,M,bJ,d,bt,bV,b9,b3,r,dj,cx,bh] [2,b0,eP,cW,cS,V,b2,eG,bl,er,b6,75895963870,cq,cv,dH,W,U],p [j,A,x,l,b,b5,i,M,bJ,d,bt,b3,r,dj,dU,bj,bh] [2,b0,W,eP,cW,cS,V,b2,eG,bl,er,cq,cv,dH,75895963870,d2,U],p [j,A,x,l,b,b5,i,M,bJ,d,bt,b3,r,dj,dk,dl,bh] [2,b0,W,eP,cW,cS,V,b2,eG,bl,er,cq,cv,dH,-75105240206,790723664,U],p [j,A,x,l,b,b5,i,M,bJ,d,bt,b3,r,dj,eX,eY,bh] [2,b0,W,eP,cW,cS,V,b2,eG,bl,er,cq,cv,dH,73523792878,b6,U],p [j,x,z,b,b5,i,M,d,bt,bV,b9,b3,dV,dW,bU,bm,bh] [2,W,45032673602,cW,cS,V,b2,bl,d9,b6,21103062306,2997286572,48798348420,2997276572,cv,b0,U],p [j,c,q,z,gL,b,i,M,b8,d,eZ,cm,f0,bg,gM,gN,gf] [2,b6,cq,19225238665,d4,b7,V,b2,2513201659,1036562379,22810148365,1226248850,27547499300,30067457106,b0,W,U],p [j,c,A,q,z,b,b5,i,M,b8,bg,f1,cx,cH,gO,bp,cp] [2,b6,b0,cq,42035387030,cW,cS,V,b2,bl,30067457106,cv,W,U,dH,43591179984,bZ]]
@[reducible] def c13:List FQ.C:=[p [j,A,x,z,l,gP,b,i,M,b8,bn,bt,b4,bV,b9,b3,dj,gh] [2,b0,W,6648513375,12306563179,12306618516,b7,V,2384670607,bl,667,47693419487,667,b6,67691551526,10667,47693418820,U],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,bV,b9,gQ,dm,gh] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,bq,fA,20770054781,d5,bf],p [j,A,q,z,e,bk,b,b5,i,M,d,b4,bV,b9,r,dm,cx,bh] [10,be,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,bq,fA,bH,d5,bd,bf],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,r,dm,dU,bj,bh] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,bH,d5,fA,e8,bf],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,r,dm,dk,dl,bh] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,bH,d5,-168343701062,3953618320,bf],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,r,dm,eX,eY,bh] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,bH,d5,fz,bq,bf],p [j,A,x,l,b,i,bn,br,d,bt,b4,bV,b3,dV,dW,f2,cl,bh] [2,b0,W,6738680400,b7,V,b2,4592631184,bl,38032510774,b2,b6,12844131552,27695286114,10459450278,dD,eF,U],p [j,A,x,l,b,i,bn,br,d,bt,b4,bV,b3,dV,dW,f2,gR,bh] [2,b0,W,6738680400,b7,V,b2,4592631184,bl,38032510774,b2,b6,12844131552,27695286114,10459450278,dD,eF,U],p [j,A,x,l,b,i,bn,br,d,bt,b4,bV,b3,dV,dW,f2,dn,bh] [2,b0,W,6738680400,b7,V,b2,4592631184,bl,38032510774,b2,b6,12844131552,27695286114,10459450278,dD,eF,U],p [j,c,l,b,b5,i,M,bJ,d,bt,b9,b3,cm,bm,dp,dX,gT,dY] [1,cK,4880113981,ew,d4,100,b1,3381475695,bR,16915471011,36761896439,5000,cv,cO,cM,d3,d3,cU],p [j,c,l,b,b5,i,M,bJ,d,bt,b9,b3,cm,dZ,cx,dX,gU,cH] [1,cK,4880113981,ew,d4,100,b1,3381475695,bR,16915471011,36761896439,5000,cv,cO,cM,d3,d3,cU],p [j,c,l,b,b5,i,M,bJ,d,bt,b3,cm,bg,dZ,gi,dX,gV,cH] [1,cK,4880113981,ew,d4,100,b1,3381475695,bR,16915471011,5000,cv,15033728553,cO,cM,d3,d3,cU],p [j,z,b,b5,i,M,d,bt,eZ,bV,b3,gW,f0,gX,gY,dU,gZ,dX] [2,7925921519,cW,cS,V,b2,bl,8218871022,16187511195,b6,cq,2452497700,17686149481,b0,W,8148642518,U,8960982158],p [j,c,x,e,bk,b,b5,i,M,d,b4,b9,b3,h1,B,bU,bm,bh] [2,b6,W,25987323860,19372414197,23772010972,18114002514,V,b2,bl,13531297804,35739966896,cq,9131685029,-32903712001,7619023930,b0,U],p [j,c,A,x,z,e,b,i,M,d,b4,b9,h2,B,gj,dY,h3,h4] [1,cK,cO,cM,1333090455,2603560218,15747958387,100,b1,bR,6765648902,11416523409,6459477079,-13225125981,2510749876,cU,6459482079,10315417940],p [j,c,A,x,q,z,b,b5,i,M,d,b4,b3,B,bg,gj,dY,h5] [6,cE,ci,cg,51675960632,121566723002,42811933690,25837908316,600,dd,10649292114,d9,36054455324,-40593893412,9014584494,8605022177,ca,ch]]
@[reducible] def c14:List FQ.C:=[p [j,c,q,z,e,bk,b,b5,i,M,d,b4,b9,B,h6,bm,dp,bb] [10,bq,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,fz,dt,bH,be,bd,bf],p [j,c,A,q,z,b,b5,i,M,bJ,b9,B,f1,cx,cH,bp,h7,e0] [10,bq,be,cc,cd,bX,cf,bc,bL,ej,fz,dt,bH,bd,bf,10773399952,bE,d5],p [j,c,A,z,b,i,b8,bn,b3,B,bg,f1,cx,cH,gk,gl,cp,h9] [2,b6,b0,102801937314,b7,V,bl,b2,122384749266,dD,111912788706,fh,W,U,-62384755266,38537994526,bZ,120000067992],p [j,c,x,z,bk,b,i,bn,b4,b3,ba,B,bg,cn,bm,bW,co,gm] [12,bQ,bD,12526061749,29835629806,bM,bC,dO,eK,282361941214,190995348752,501119005536,fP,-79841087706,bF,ct,bI,55759920590],p [j,c,x,bk,b,i,bn,b4,ba,B,bg,cn,bm,bW,co,ha,dq,bp] [78,92514668688,97465195776,44022771814,220662329862,7800,13419333738,474665383724,1841105054588,5415960571704,4640131752190,-878748242709,124196382882,79582845948,63908362752,179890586310,2252439008066,1865334382276],p [j,c,x,e,l,b,i,bn,b4,b3,ba,B,bB,bg,cn,bm,co,hc] [2,b6,W,88629341414,57198153342,b7,V,b2,13531297804,14453950940,12069269666,25061182468,15861483332,31912743378,fh,b0,U,bl],p [j,c,x,bz,e,l,b,i,d,B,bg,cn,bm,t,cI,cz,co,hd] [10,bq,bd,838467377440,1689852565538,1989852535538,bG,bc,cL,1376934694880,2904206675290,-545657154075,be,cJ,838467427440,53846726744,bf,95770097118],p [j,c,x,z,bk,b,i,d,b3,B,bg,cn,bm,t,cI,cz,co,gm] [2,b6,W,64263894788,eo,b7,V,bv,59999994000,dy,eI,cB,b0,bu,40000022664,b1,U,100000006664],p [j,c,x,e,bk,b,i,d,bB,bg,cn,bm,t,f3,co,he,dq,hf] [2,b6,W,110827963790,6648576054,b7,V,bv,41044845434,30067457106,-10284680071,b0,bu,6648576054,U,b2,13297162108,35386810976],p [j,c,x,l,b,i,d,b4,B,bB,bg,cn,bm,t,cz,co,dq,hg] [36,42699077856,44983936512,132611947472,101844152244,3600,264331846536,109939297904,104681116756,209362161656,750576461420,-49014664185,57321407484,200436093852,21462041466,29496167424,180000,765957369444],p [j,c,x,bz,b,i,d,ba,B,e1,bg,cn,bm,t,f4,e2,co,bp] [2,b6,W,81489214033,b7,V,bv,31923361714,83846728772,3992,eI,cB,b0,bu,21906389417,b1,U,105753096157],p [j,c,x,e,l,b,i,d,b3,ba,B,bg,cn,bm,t,e3,e4,co] [6,cE,cg,eu,eb,cs,600,dc,eB,eg,eA,fO,-75854070201,ci,db,cF,dd,ca],p [j,c,A,x,e,l,b,i,bn,b4,b3,ba,B,bB,bg,dn,bW,bh] [12,bQ,bF,bD,196323346893,43233858841,bM,bC,dO,eK,196766390818,161159718946,441447745924,59671259612,fP,79841087706,ct,bI],p [j,c,A,x,bz,e,l,b,i,d,B,bB,bg,dn,t,cI,cz,bh] [2,b6,b0,W,8076646958,95352933742,27659464918,b7,V,bv,dy,eo,eI,cN,bu,8076656958,b1,U],p [j,c,A,x,bz,l,b,i,d,ba,B,bB,e1,bg,dn,t,e2,bh] [4,cD,ce,cb,31540091564,87625557668,cr,400,bZ,23812795522,47591673826,20016963953,20016971937,140134967524,26722667394,d9,b2,bY],p [j,c,A,x,e,l,b,i,d,b3,ba,B,bg,dn,t,e3,e4,bh] [6,cE,ci,cg,eu,eb,cs,600,dc,eB,eg,eA,fO,75854070201,db,cF,dd,ca]]
@[reducible] def c15:List FQ.C:=[p [j,c,A,x,e,l,b,i,bn,b4,b3,ba,B,bB,bg,e5,bW,bh] [12,bQ,bF,bD,196323346893,43233858841,bM,bC,dO,eK,196766390818,161159718946,441447745924,59671259612,fP,79841087706,ct,bI],p [j,c,A,x,bz,e,l,b,i,d,B,bB,bg,e5,t,cI,cz,bh] [2,b6,b0,W,8076646958,95352933742,27659464918,b7,V,bv,dy,eo,eI,cN,bu,8076656958,b1,U],p [j,c,A,x,bz,l,b,i,d,ba,B,bB,e1,bg,e5,t,e2,bh] [4,cD,ce,cb,31540091564,87625557668,cr,400,bZ,23812795522,47591673826,20016963953,20016971937,140134967524,26722667394,d9,b2,bY],p [j,c,A,x,e,l,b,i,d,b3,ba,B,bg,e5,t,e3,e4,bh] [6,cE,ci,cg,eu,eb,cs,600,dc,eB,eg,eA,fO,75854070201,db,cF,dd,ca],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,B,bo,bj,bb,hi] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,dt,-172297319382,e8,bf,bH],p [j,x,q,z,e,bk,b,b5,i,M,d,b4,B,bo,bj,bb,hj,bm] [10,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,dt,-172297319382,e8,bf,bH,be],p [j,A,x,b,i,bn,ba,B,bo,bj,bb,bw,bW,gn,d0,bp,cp,hl] [30,cT,cR,cV,3000,10861152048,558020756206,1809468005976,1802282278838,-35582564880,cQ,292381134621,24908917062,46389207678,1138016491168,899999910000,559090567056,693426643564],p [j,A,x,z,e,b,i,bn,b3,ba,B,bo,bj,bb,bw,bW,cp,go] [4,ce,cb,81120849357,15241603648,cr,400,cC,135241591648,51723599296,ed,182575512068,-4744341984,bY,26613695902,bR,eK,71649101728],p [j,A,x,q,z,b,i,bn,bJ,ba,B,bo,bj,bb,bW,bp,e0,hm] [12,bF,bD,120147237016,49528471359,bM,bC,dO,fI,84540565144,181754654712,191518765532,-14233025952,bI,ct,359999964000,107473652592,319364350824],p [j,A,x,b,i,bn,bJ,ba,B,bo,bj,bb,bw,bW,gn,bp,e0,dq] [78,124196382882,97465195776,220662329862,7800,13419333738,1423996151172,1841105054588,5415960571704,4547617083502,-92514668688,63908362752,878748242709,79582845948,179890586310,2339999766000,518688155538,2252439008066],p [j,A,x,b,i,bn,ba,B,bo,bj,bb,bW,bp,cp,d0,dq,hn,ho] [201,320044525119,251160312192,568629850029,20100,189722172570,658991115239,2416381970622,4980175734745,-238403184696,164686934784,49937290467,6029999397000,4293815954874,3914371609734,0xffbdc946b8,157002123951,4093335884694],p [j,A,x,q,b,i,bn,ba,B,bo,bj,bb,bw,gp,bp,cp,d0,de] [6,ci,cg,45692038348,cs,600,dd,38537994526,122767997400,174469875038,-7116512976,ca,18621959625,10649292114,179999982000,fr,128772236820,174362419434],p [j,A,x,b,i,b3,ba,B,bo,bj,bb,bw,bW,bp,cp,d0,hp,gq] [12,bF,bD,bM,bC,148855022354,122231732069,393318426492,463881641392,-14233025952,bI,61874324532,ct,211144941646,fI,fI,dO,363794822135],p [j,A,x,b,i,bn,bJ,b3,ba,B,bo,bj,bb,bw,gp,bp,e0,go] [8,12738090552,9996430336,22632033832,800,eN,162375573648,232534153779,51400968657,163690663200,232558596228,-9488683968,6554703872,24829279500,14199056152,7465822221,50927867,171594460026],p [j,A,x,e,l,b,i,d,B,bo,bj,bb,bw,t,cI,f3,cz,hr] [30,cT,cR,7584959828934,7646492361494,cV,3000,d7,4130804084640,8677037460990,-35582564880,cQ,1636971462225,d6,1676934904880,838467377440,161540180232,287310291354],p [j,A,x,b,i,d,ba,B,bo,bj,bb,bw,t,cI,cz,d0,bp,de] [10,be,bd,bG,bc,cL,48076659622,251923470338,450016732758,e8,bf,66806668485,cJ,48076709622,dK,167310253362,299999970000,122910474926]]
@[reducible] def c16:List FQ.C:=[p [j,A,x,bz,b,i,d,B,bo,bj,bb,bw,t,cI,d0,bp,hs,gq] [2,b0,W,6153295256,b7,V,bv,eE,40001896626,d2,U,d4,bu,eE,53846726744,59999994000,b2,54341997542],p [j,A,x,l,b,i,b8,b3,B,bB,bo,bj,bb,bw,cz,gk,gl,cp] [2,b0,W,35736111876,b7,V,bl,cq,dy,40000022664,eH,d2,U,cN,b1,-135736218532,8076656958,bZ],p [j,A,x,bz,b,i,d,ba,B,bo,bj,bb,bw,t,e2,bp,ht,de] [2,b0,W,15770047778,b7,V,bv,31923367702,83846748732,eH,d2,U,cN,bu,b1,83846706740,1996,43812776838],p [j,A,x,bz,b,i,d,B,bo,bj,bb,bw,t,f4,bp,hu,f3,hv] [2,b0,W,33604161482,b7,V,bv,dy,eH,d2,U,cN,bu,37868072270,57868043606,eo,40000022664,b1],p [j,A,x,bz,b,i,d,ba,B,e1,bo,bj,bb,bw,t,f4,bp,hw] [2,b0,W,81489214033,b7,V,bv,31923361714,83846728772,3992,eH,d2,U,cN,bu,21906389417,105753096157,b1],p [j,A,x,e,l,b,i,d,b3,ba,B,bo,bj,bb,bw,t,e3,e4] [6,ci,cg,eu,eb,cs,600,dc,eB,eg,eA,393859640230,-7116512976,ca,75854070201,db,cF,dd],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,B,dk,dl,bb,hx] [10,be,bd,cc,cd,cu,ch,bX,cf,bc,bL,bE,cw,dt,-168343701062,3953618320,bf,bH],p [j,q,z,e,b,b5,i,M,d,b4,B,bB,dk,dl,bb,hy,bm,dp] [4,20000,57008178452,92937544392,13919558134,2603541218,400,4769342548,7099528076,27062595608,-27062595608,dE,2846828340,1581447328,bY,-1574184045,ce,cb],p [j,A,x,e,l,b,i,bn,d,b4,b3,ba,B,bB,dk,dl,bb,hz] [2,b0,W,88629341414,57198153342,b7,V,b2,bl,13531297804,14453950940,12069269666,25061182468,15861483332,30331296050,790723664,U,eF],p [j,A,x,q,z,e,bk,b,b5,i,M,d,b4,B,bB,eX,eY,bb] [1,cO,cM,5000,13202588583,21135474038,1049456030,ew,d4,100,b1,bR,6765648902,-7815104932,9654478207,596481311,cK,cU]]
@[reducible] def c17:List FQ.C:=[p [j,c,q,z,e,bk,b,b5,i,M,d,b4,b9,cm,bm,dp,dr,hB,dY] [5,eC,25000,em,en,dE,eh,eJ,500,dK,eM,ep,80218232211,bH,eL,6247768960,cP,cP,ev],p [j,c,q,z,e,bk,b,b5,i,M,d,b4,b9,cm,dZ,cx,dr,hC,cH] [5,eC,25000,em,en,dE,eh,eJ,500,dK,eM,ep,80218232211,bH,eL,6247768960,cP,cP,ev],p [j,c,q,z,e,bk,b,b5,i,M,d,b4,b9,cm,dZ,gi,dr,hD,cH] [5,eC,25000,em,en,dE,eh,eJ,500,dK,eM,ep,80218232211,bH,eL,6247768960,cP,cP,ev],p [j,c,q,z,bk,b,b5,i,M,d,b4,eZ,b9,cm,f0,gr,gs,dr,gf] [12,bQ,60000,52664963289,97312827546,51203778672,17255727924,bC,14308027644,21298584228,39094297782,63140233563,92409508020,52826534876,20288307509,bF,bD,34101781332,bI],p [j,q,z,e,bk,b,b5,i,M,d,b4,bV,cm,dp,gr,gs,dU,hE,dr] [5,25000,em,en,dE,eh,eJ,500,dK,eM,ep,eC,bH,2979096023,eL,3268672937,86148659691,ev,cP]]
end _F639_2
private theorem _k40:FQ.allOk 1 _F639_2.c0=true:=by decide +kernel
private theorem _k41:FQ.allOk 2 _F639_2.c1=true:=by decide +kernel
private theorem _k42:FQ.allOk 3 _F639_2.c2=true:=by decide +kernel
private theorem _k43:FQ.allOk 5 _F639_2.c3=true:=by decide +kernel
private theorem _k44:FQ.allOk 6 _F639_2.c4=true:=by decide +kernel
private theorem _k45:FQ.allOk 8 _F639_2.c5=true:=by decide +kernel
private theorem _k46:FQ.allOk 9 _F639_2.c6=true:=by decide +kernel
private theorem _k47:FQ.allOk 15 _F639_2.c7=true:=by decide +kernel
private theorem _k48:FQ.allOk 16 _F639_2.c8=true:=by decide +kernel
private theorem _k49:FQ.allOk 16 _F639_2.c9=true:=by decide +kernel
private theorem _k50:FQ.allOk 16 _F639_2.c10=true:=by decide +kernel
private theorem _k51:FQ.allOk 16 _F639_2.c11=true:=by decide +kernel
private theorem _k52:FQ.allOk 16 _F639_2.c12=true:=by decide +kernel
private theorem _k53:FQ.allOk 17 _F639_2.c13=true:=by decide +kernel
private theorem _k54:FQ.allOk 17 _F639_2.c14=true:=by decide +kernel
private theorem _k55:FQ.allOk 17 _F639_2.c15=true:=by decide +kernel
private theorem _k56:FQ.allOk 17 _F639_2.c16=true:=by decide +kernel
private theorem _k57:FQ.allOk 18 _F639_2.c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x259:MixRules62 .psi 512 ⟨27170998771,30000003000,-29999997000,2875954654,27124061346,-30000000000,-3277350602,0,1186085496,30000005000,1192335637,1774882019,-15033728553,100,1592261319,1249553792,0⟩ 819337984:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have k1:=h.limit;have k2:=h.cz;have k4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,t3,w1⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩
   ·exact FQ.g15 _k47 0 u4 u6 u2 k4 k2 x9 x6 re ezr erz kwz q3 q9 t3 y8
   ·exact FQ.g15 _k47 1 u4 u6 u2 k4 x9 x6 re ezr erz kwz q3 q9 t3 y8 t0
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k45 0 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases splitGap53 h.modT (by decide) (258) with q5|q5
      ·exact FQ.g16 _k48 0 u4 u5 u9 u0 u2 u7 k4 k2 x8 av ezr erz q3 q7 q2 q5
      ·exact FQ.g16 _k48 1 u4 u5 u9 u0 u2 u3 u7 k4 k2 x8 av ezr erz q3 q2 q5
     ·exact FQ.g16 _k48 2 u4 u5 u9 u0 u2 u3 u7 k4 x8 av ezr erz q3 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·exact FQ.g16 _k48 3 u4 u5 u9 u0 u2 u3 k4 k2 av ezr erz az q3 q4 q2 y4
      ·exact FQ.g16 _k48 4 u4 u5 u9 u0 u2 u3 k4 av ezr erz az q3 q4 q2 y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g16 _k48 5 u4 u5 u9 u2 u3 k4 k2 k1 x6 ut ez ezr q3 q4 q7 q2
     ·exact FQ.g16 _k48 6 u4 u5 u9 u2 u3 k4 k1 x6 ut ez ezr q3 q4 q7 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·exact FQ.g16 _k48 7 u4 u5 u9 u2 u7 k4 k2 ut ez erz q3 q0 y5 q8 q2 q5
      ·exact FQ.g16 _k48 8 u4 u5 u9 u0 u2 k4 k2 k1 x8 ut ez erz q3 q0 q2 q5
      ·exact FQ.g16 _k48 9 u4 u5 u9 u2 u3 u7 k4 k2 k1 x6 un ezr q3 q2 q5 y4
      ·exact FQ.g16 _k48 10 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 y5 q2 q5
      ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q5
      ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q5
     ·exact FQ.g16 _k48 13 u4 u5 u9 u0 u2 u3 k4 k1 ut erz q3 q4 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k48 14 u4 u5 u9 u7 k4 k2 re ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g16 _k48 15 u4 u5 u9 u0 u2 k4 k2 k1 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k49 0 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr hz.hw q3 q0 q2 o2
       ·exact FQ.g16 _k49 1 u4 u5 u9 u0 u7 k4 k2 ut ez ezr hz.hw q3 q0 q8 q2 q1
       ·exact FQ.g16 _k49 2 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr hz.hw q3 q0 q2 q1
       ·exact FQ.g16 _k49 3 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr hz.hw q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k49 4 u4 u5 u9 u7 k4 k2 x6 un ezr erz q3 q8 q2 q5 y4 q1
       ·exact FQ.g16 _k49 5 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q8 q2 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k49 7 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g16 _k49 8 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k49 9 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k49 5 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q8 q2 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k49 7 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k49 10 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k49 11 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k49 7 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g16 _k49 12 u4 u5 u9 u2 u3 k4 k1 x6 un ez ezr q3 q4 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g16 _k49 13 u4 u5 u9 u2 u3 u7 k4 k2 ut ez erz q3 q0 y5 q8 q2
     ·exact FQ.g16 _k49 14 u4 u5 u9 u2 u3 u7 k4 ut ez erz q3 q0 y5 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k49 15 u4 u5 u9 u0 u7 k4 k2 ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g16 _k50 0 u4 u5 u9 u0 u2 k4 k2 k1 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k50 1 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr q3 q0 q2 q1 o2
       ·exact FQ.g16 _k50 2 u4 u5 u9 u0 u7 k4 k2 ut ez ezr hz.hw q3 q0 q8 q2 q1
       ·exact FQ.g16 _k49 2 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr hz.hw q3 q0 q2 q1
       ·exact FQ.g16 _k49 3 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr hz.hw q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k50 3 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 y4 q1
       ·exact FQ.g16 _k50 4 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k50 5 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g16 _k50 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k50 7 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k50 8 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k50 5 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k50 9 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k49 11 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q2 q5 q1
       ·exact FQ.g16 _k50 10 u4 u5 u9 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1 o2
       ·exact FQ.g16 _k50 5 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g16 _k50 11 u4 u5 u9 u2 u3 k4 k1 x6 ut ez ezr q3 q4 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·exact False.elim (FQ.f3 _k42 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k50 12 u4 u5 u9 u0 u7 k4 k2 ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g16 _k50 13 u4 u5 u9 u0 u2 u3 k4 k2 k1 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k50 1 u4 u5 u9 u0 u7 k4 k2 k1 ut ez ezr q3 q0 q2 q1 o2
       ·exact FQ.g16 _k50 14 u4 u5 u9 u0 u2 u7 k4 k2 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k50 15 u4 u5 u9 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g16 _k51 0 u4 u5 u9 u0 u2 u7 k4 k2 k1 ut ez erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k51 1 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 y4 q1
       ·exact FQ.g16 _k50 4 u4 u5 u9 u0 k4 k2 k1 ut ez erz hz.hw q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k51 2 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g16 _k51 3 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k51 4 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k51 5 u4 u5 u9 u0 u2 k4 k2 k1 ut ez erz q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k51 2 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k40 1 q0 q1)
       ·exact False.elim (FQ.f3 _k42 0 q7 q1)
       ·exact FQ.g16 _k51 6 u4 u5 u9 u7 k4 k2 x6 re un ezr erz q3 q8 q2 q5 q1
       ·exact FQ.g16 _k51 7 u4 u5 u9 u0 u2 k4 k2 k1 ut ez erz q3 q0 q2 q5 q1
       ·exact FQ.g16 _k49 6 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 o2
       ·exact FQ.g16 _k51 2 u4 u5 u9 u0 u2 u3 u7 k4 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g16 _k48 11 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g16 _k48 12 u4 u5 u9 u0 u2 u3 u7 k4 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g16 _k51 8 u4 u5 u9 u2 u3 k4 k1 x6 ut ez ezr q3 q4 q8 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k45 1 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 9 u4 u5 u9 u0 u2 u3 u7 k4 k2 x8 av ezr erz q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g16 _k51 10 u4 u5 u9 u0 u2 u3 k4 k2 av ezr erz az q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 11 u4 u5 u9 u2 u3 k4 k2 k1 re ut ez q3 q4 q0 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 12 u4 u5 u9 u0 u2 u3 k4 k2 k1 ut erz q3 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 13 u4 u5 u9 u2 u3 k4 k2 k1 x6 un ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 14 u4 u5 u9 u2 u3 u7 k4 k2 ut ez erz q3 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k51 15 u4 u5 u9 u2 u3 k4 k2 k1 x6 ut ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 0 u4 u5 u9 u2 u3 k4 k2 k1 x6 ut ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k45 2 u0 u2 u3 k4 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k40 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 1 u4 u5 u9 u0 u2 u3 u7 k4 k2 x8 av ezr erz q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g16 _k52 2 u4 u5 u9 u0 u2 u3 k4 k2 av ezr erz az q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 3 u4 u5 u9 u2 u3 k4 k2 k1 re ut ez q3 q4 q0 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 4 u4 u5 u9 u0 u2 u3 k4 k2 k1 ut erz q3 q4 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 5 u4 u5 u9 u2 u3 k4 k2 k1 x6 un ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 6 u4 u5 u9 u2 u3 u7 k4 k2 ut ez erz q3 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 7 u4 u5 u9 u2 u3 k4 k2 k1 x6 ut ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g16 _k52 8 u4 u5 u9 u2 u3 k4 k2 k1 x6 ut ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9⟩|⟨q4,y1,y9⟩|⟨q4,y1⟩
   ·exact FQ.g15 _k47 2 u4 u5 h.q.he.2 u6 k4 k2 x9 ut uv uk ez kwz q3 y1 y9
   ·exact FQ.g15 _k47 3 u4 u5 u9 h.q.he.2 u6 k4 x9 ut uv uk ez kwz q3 y1 y9
   ·exact FQ.g15 _k47 4 u4 u5 u9 h.q.he.2 u6 k4 k2 x9 um ut uk ez kwz q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,t3⟩|⟨q3,q9,t3⟩|⟨q3,q9⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k53 0 u5 u9 u6 u3 h.q.hK k4 k2 x9 h.pay.pole.1 x8 uv av cm hg ie q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g17 _k53 1 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hg q3 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g16 _k52 9 u5 u3 k4 k5 k2 x9 um ut uv cm hg ie q3 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k52 10 u5 u9 u3 k4 k5 k2 x9 um ut uv ie q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k52 11 u5 u9 u3 k4 k5 k2 x9 um ut uv ie q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k52 12 u5 u9 u3 k4 k5 k2 x9 um ut uv ie q3 q4 q6 q2 o0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g17 _k53 2 u5 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hg q3 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k53 3 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k53 4 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k53 5 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av q3 q4 q6 q2 o0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f3 _k42 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g16 _k52 13 u9 u6 k4 k5 k2 x9 ut uv cm hg ie gr her q4 y1 y5
    ·exact False.elim (FQ.f3 _k42 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k42 3 q4 q0)
    ·exact FQ.g17 _k53 6 u5 u9 u3 k4 k2 x8 un ut uv av cm ie gr her hw q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g17 _k53 7 u5 u9 u3 k4 k2 x8 un ut uv av cm ie gr her hw q3 y1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g17 _k53 8 u5 u9 u3 k4 k2 x8 un ut uv av cm ie gr her hw q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x9:=h.pay.pos;have u0:=h.q.he.1;have u2:=h.q.hv.1;have u4:=h.q.hc;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     exact FQ.g18 _k57 0 u4 u0 u6 u2 u8 k4 k5 k2 x9 ut av hg hs hL hX q4 q6 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact FQ.g17 _k53 9 u4 h.q.hv.2 k4 k5 k2 x9 um ut uv hg ie hs hL hX q4 q5 y4
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k41 0 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g18 _k57 1 u4 u0 u6 u2 u8 k4 k5 k2 x9 ut av hg hs wax1 wax2 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g17 _k53 10 u4 h.q.hv.2 k4 k5 k2 x9 um ut uv hg ie hs wax1 wax2 q4 q5 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k41 1 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g18 _k57 2 u4 u0 u6 u2 u8 k4 k5 k2 x9 ut av hg hs wax1 wax2 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g17 _k53 11 u4 h.q.hv.2 k4 k5 k2 x9 um ut uv ie hs y0 wax1 wax2 q4 q0 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k41 2 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g18 _k57 3 u4 u0 u6 u8 k4 k5 k2 x9 ut av ur hg hs rv lmu xmu q4 y6
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g16 _k52 14 u4 u0 u6 h.q.hs k4 k2 x9 h.pay.pole.1 ut ur hs rv y0 wax0 wax1 y6
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·exact FQ.g18 _k57 4 u0 u6 u2 u8 k4 k5 k2 x9 ut av cm hs hX lmu2 xmu2 y0 y2 q4
   ·exact FQ.g17 _k53 12 u6 k4 k5 k2 x9 ut uv ur cm ie hk rv lmu2 xmu2 y0 y2 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k45 3 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k45 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·exact FQ.g17 _k53 13 u4 u9 u2 u8 k4 k5 k2 x9 ut av hg ie hw high.eq wax0 wax1 y9
   ·rcases fee73 with ⟨q4,y1⟩
    ·rcases splitGap53 h.q.hp (by decide) (230) with q0|q0
     ·rcases step53 r (460) with q6|q6
      ·exact False.elim (FQ.f8 _k45 5 u2 u3 u8 k4 k5 hg high.eq wax0 q6)
      ·exact FQ.g17 _k53 14 u4 u5 u9 u6 u2 k4 k2 x9 ut av hg la high.eq wax0 y1 q0 q6
     ·exact FQ.g17 _k53 15 u4 u5 u9 u0 u6 k4 k5 k2 x9 ut av ie high.eq y0 wax0 y1 q0
   ·rcases fee73 with ⟨q4,y1,y9,y8⟩
    ·exact FQ.g17 _k54 0 u4 u0 u6 u2 u8 k4 k5 k2 x9 ut av hg high.eq wax0 wax1 wax2 y8
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exact False.elim (FQ.f9 _k46 0 u1 u2 u3 u8 k4 k5 hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k46 1 u2 u8 k4 k5 hg ie high.eq wax0 q0 q6)
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·rcases h.uCases with q5|⟨q5,y4,o0,o7,t8⟩
       ·exact FQ.g16 _k52 15 u4 u5 u0 u6 k4 k5 k2 x9 x6 y0 wax0 wax1 y9 q0 q6 q5
       ·exact FQ.g17 _k54 1 u4 u5 u0 u6 k4 k5 k2 x9 um hg high.eq wax0 wax1 y9 q6 y4 o0
      ·rcases splitGap53 h.q.hp (by decide) (179) with q5|q5
       ·exact False.elim (FQ.f6 _k44 0 u1 hg high.eq wax0 q2 t1 q5)
       ·exact FQ.g17 _k54 2 u4 u5 u6 k4 k2 x6 x8 ie high.eq y0 wax0 wax1 y9 q6 q2 t5 q5
   ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k40 0 q4 q0)
     ·rcases fee73 with ⟨q6,q2,y6,_⟩
      ·rcases splitGap53 h.modT (by decide) (174) with q5|q5
       ·rcases step53 e (0) with q1|q1
        ·exact FQ.g17 _k54 3 u4 u9 u6 u8 k4 k2 x8 av ie lm high.eq y0 wax0 wax1 q7 y6 q1
        ·rcases h.vCases with y3|⟨y3,o8,t4,t7,m1,x5⟩
         ·exact FQ.g17 _k54 4 u4 u9 u8 k4 k2 x8 av lm high.eq y0 wax0 wax1 q7 y6 q5 q1 y3
         ·exact False.elim (FQ.f1 _k40 0 q4 m1)
       ·exact FQ.g17 _k54 5 u4 u9 u2 u3 k4 k2 x8 av ie lm high.eq high.w2 y0 wax0 wax1 y6 q5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases step53 p (1653) with q6|q6
      ·exact FQ.g17 _k54 6 u4 u9 u1 u2 u3 k4 k2 ut high.eq y0 wax0 wax1 q4 y1 y8 y5 q6
      ·rcases step53 e (0) with q5|q5
       ·exact FQ.g17 _k54 7 u4 u9 u6 u8 k4 k2 ut ie high.eq y0 wax0 wax1 q4 y1 y8 y5 q5
       ·rcases step53 k (426) with q1|q1
        ·exact FQ.g17 _k54 8 u4 u9 u2 u8 k4 k2 ut high.w2 y0 wax0 wax1 q4 y9 y5 q6 q5 q1
        ·exact FQ.g17 _k54 9 u4 u9 u3 k4 k2 ut av high.eq high.w2 y0 wax0 wax1 q4 y8 y5 q5 q1
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·exact FQ.g17 _k54 10 u4 u9 u1 k4 k2 ut lm high.eq high.w5 y0 wax0 wax1 q4 y1 y8 y5 q6
      ·exact False.elim (FQ.f6 _k44 1 u1 u6 high.w2 y9 q6 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g17 _k54 11 u4 u9 u2 u3 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g17 _k54 11 u4 u9 u2 u3 k4 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k40 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g17 _k54 12 u4 u5 u9 u2 u3 k4 k2 x8 av ie lm high.eq high.w2 y0 wax0 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 13 u4 u5 u9 u1 u2 u3 k4 k2 ut high.eq high.w2 y0 wax0 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 14 u4 u5 u9 u1 u3 k4 k2 ut lm high.eq high.w2 high.w5 y0 wax0 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 15 u4 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k54 15 u4 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
    ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k40 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g17 _k55 0 u4 u5 u9 u2 u3 k4 k2 x8 av ie lm high.eq high.w2 y0 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 1 u4 u5 u9 u1 u2 u3 k4 k2 ut high.eq high.w2 y0 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 2 u4 u5 u9 u1 u3 k4 k2 ut lm high.eq high.w2 high.w5 y0 ge8 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 3 u4 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g17 _k55 3 u4 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,y1⟩|q4
   ·exact FQ.g17 _k55 4 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av high.eq y0 o5 y2 q4
   ·exact FQ.g17 _k55 5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av high.eq y0 o5 y2 q4 y1
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8,m3⟩|⟨q0,q7,y5,q8,m3⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k40 0 q0 q6)
     ·rcases splitGap53 h.q.hp (by decide) (340) with q5|q5
      ·exact False.elim (FQ.f6 _k44 2 u1 u2 u3 u8 lm y0 q5)
      ·rcases splitGap53 h.modT (by decide) (87) with q1|q1
       ·rcases step53 r (682) with y3|y3
        ·exact False.elim (FQ.f6 _k44 3 u2 u8 ie lm y0 q5 y3)
        ·rcases h.vCases with o1|⟨o1,w4,w6,m6,m4,x0⟩
         ·rcases h.uCases with o3|⟨o3,w9,w7,m5,m0⟩
          ·rcases splitGap53 h.q.hp (by decide) (341) with o4|o4
           ·exact FQ.g17 _k55 6 u5 u9 k4 k2 x8 lm high.eq y0 o5 y2 q4 q2 q1 y3 o1 o3 o4
           ·exact FQ.g17 _k55 7 u5 u9 u6 u2 k4 k2 x8 ie lm high.eq y0 o5 y2 q4 q2 o3 o4
          ·rcases step53 e (0) with o4|o4
           ·rcases step53 k (725) with o6|o6
            ·exact False.elim (FQ.f8 _k45 6 u2 ie lm high.eq y0 q4 o4 o6)
            ·exact FQ.g17 _k55 8 u5 u9 u0 u6 k4 k2 x8 um lm high.eq y0 o5 y2 q2 o1 w7 o6
           ·exact FQ.g17 _k55 9 u5 u9 k4 k2 x8 um lm high.eq y0 o5 y2 q4 q2 q1 o1 w7 o4
         ·exact False.elim (FQ.f1 _k40 0 q0 m4)
       ·rcases h.vCases with y3|⟨y3,o8,t4,t7,m1,x5⟩
        ·rcases h.uCases with o1|⟨o1,w4,w6,m6,m4⟩
         ·rcases step53 r (682) with o3|o3
          ·exact False.elim (FQ.f6 _k44 3 u2 u8 ie lm y0 q5 o3)
          ·rcases step53 p (279) with o4|o4
           ·rcases step53 e (0) with o6|o6
            ·exact False.elim (FQ.f9 _k46 2 u2 x8 ie high.eq high.w5 y0 q4 o3 o4 o6)
            ·rcases step53 T (355) with o9|o9
             ·rcases splitGap53 h.modT (by decide) (88) with t2|t2
              ·linarith only[u5,u9,k4,k2,x8,lm,high.eq,y0,o5,y2,q4,q2,y3,o1,o4,o6,t2]
              ·exact False.elim (FQ.f2 _k41 3 un o9 t2)
             ·rcases step53 k (724) with t2|t2
              ·exact False.elim (FQ.f8 _k45 7 u2 u3 ie lm high.eq y0 q4 t2)
              ·exact FQ.g17 _k55 10 u5 u9 k4 k2 x8 lm high.eq y0 o5 y2 q2 y3 o1 o3 o6 o9 t2
           ·rcases step53 i (0) with o6|o6
            ·exact FQ.g17 _k55 11 u5 u9 u0 k4 k2 x8 lm high.eq y0 o5 y2 q4 q1 y3 o1 o3 o6
            ·exact FQ.g17 _k55 12 u5 u9 k4 k2 ie lm high.eq y0 o5 y2 q4 q2 y3 o1 o3 o4 o6
         ·rcases splitGap53 h.q.hp (by decide) (341) with o3|o3
          ·exact False.elim (FQ.f6 _k44 4 u1 u2 u3 lm y0 w6 o3)
          ·exact FQ.g17 _k55 13 u5 u9 k4 k2 x8 um ie lm high.eq y0 o5 y2 q4 q1 y3 w6 o3
        ·exact False.elim (FQ.f2 _k41 4 un q1 m1)
    ·rcases splitGap53 h.q.hp (by decide) (340) with q6|q6
     ·exact False.elim (FQ.f6 _k44 2 u1 u2 u3 u8 lm y0 q6)
     ·rcases step53 r (682) with q5|q5
      ·exact False.elim (FQ.f5 _k43 0 u8 high.eq y0 q7 q6 q5)
      ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
       ·rcases step53 p (798) with y3|y3
        ·exact FQ.g17 _k55 14 u5 u9 u2 u3 k4 k2 ut high.eq y0 o5 y2 q4 q0 q7 y5 q8 y3
        ·rcases step53 i (0) with o1|o1
         ·exact FQ.g17 _k55 15 u5 u9 k4 k2 ut lm high.eq y0 o5 y2 q4 q0 q7 q8 q5 q1 o1
         ·exact FQ.g17 _k56 0 u5 u9 u1 k4 k2 ut high.eq y0 o5 y2 q4 q0 q7 q5 q1 y3 o1
       ·exact FQ.g17 _k56 1 u5 u9 u3 k4 k2 x6 ie high.eq high.w2 y0 o5 y2 q4 q8 q1 o2 w0
    ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
     ·rcases h.highCash64 high with ⟨q5,y4⟩|q5|⟨q5,y4,o0,o7⟩|⟨q5,y4,o0,o7⟩
      ·exact False.elim (FQ.f1 _k40 1 q0 q5)
      ·rcases step53 i (0) with q1|q1
       ·exact FQ.g17 _k56 2 u5 u9 u1 k4 k2 ut lm high.eq y0 o5 y2 q4 q0 q8 q6 q5 q1
       ·exact False.elim (FQ.f3 _k42 4 u1 q7 q6 q1)
      ·exact FQ.g17 _k56 3 u5 u9 u1 k4 k2 ut high.eq y0 o5 y2 q4 q0 q7 q6 y4 o0 o7
      ·exact FQ.g17 _k56 4 u5 u9 u1 k4 k2 ut lm high.eq high.w5 y0 o5 y2 q4 q0 q7 q6 o7
     ·exact False.elim (FQ.f6 _k44 1 u1 u6 high.w2 y5 q6 q2)
    ·exact FQ.g17 _k56 5 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 o5 y2 q4 q0 q7 q8
    ·exact FQ.g17 _k56 5 u5 u9 u2 u3 k4 k2 ut ie lm high.eq y0 o5 y2 q4 q0 q7 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,y1,y9⟩|q4
   ·exact FQ.g17 _k56 6 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av high.eq y0 o5 y2 q4
   ·exact FQ.g17 _k56 7 u0 u6 u2 k4 k5 k2 x9 ut av high.eq high.w2 y0 o5 y2 q4 y1 y9
   ·exact FQ.g17 _k56 8 u5 u9 u2 u3 k4 k2 x8 ut av ie lm high.eq high.w2 y0 o5 y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k56 9 u5 u9 u0 u6 u2 u8 k4 k5 k2 x9 ut av high.eq high.w2 y0 o5 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x259
section ProofsLocalPay71PriceProofG25663x302
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F639_3
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jn:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jo:=m 4 (a (s v3 v4) v7)
def jp:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def jq:=a (a (a (a (a (a (a (m 30000003000 (s v0 v1)) (m 30000003000 v1)) (m (-29766848874) v2)) (m 9071073438 v3)) (m 18263654589 (s v4 v5))) (m (-27334712027) v6)) (m (-385746893) (s v7 v5))) (m 3728324814 v8)
def jr:=m 2 (k 512)
def js:=s (m 8 v3) (m 4 v7)
def jt:=a (a jn (k 21)) (m 15 v16)
def ju:=a (a jn (k 31)) (m 15 v16)
def jv:=m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jw:=m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jx:=m 3 (k 512)
def jy:=m (-4) (k 512)
def jz:=m 4 (a (s v4 v7) v5)
def jA:=s (s (s (a (m 5 (a (a js v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def jB:=m 4 v11
def jC:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def jD:=m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 (s z1 v6))) v6) z1)
def jE:=m 4 (a (s v0 v1) v2)
def jF:=s (a (m 3 v6) v2) (m 2 v0)
def jG:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jH:=n (k 512)
def jI:=m 5 (k 512)
def jJ:=m (-6) (k 512)
def jK:=m (-2) (k 512)
def jL:=m 2 v11
def jM:=m (-3) (k 512)
def jN:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jO:=s jB (m 2 (a v4 v0))
def fV:=L (k 2) v0
def ho:=L v0 z0
def ii:=L jr v0
def iT:=E v0 (k 512)
def j1:=L v1 z0
def j5:=L (s v0 (m 2 v1)) (m 4 z0)
def dO:=L v0 z1
def jj:=L (a (k 10) z1) v1
def jk:=L (s v1 (m 2 v0)) (m 4 (k 2))
def gr:=L (k 512) v0
def fW:=L (m 4 v0) v1
def hS:=L v1 (k 512)
def hY:=L v1 jr
def hZ:=L v1 jx
def i1:=L (k 2) v1
def i3:=L (s v1 v0) (m 2 z0)
def i6:=L (a (s v0 (m 2 v1)) z1) v2
def i7:=L v2 (s v0 (m 2 v1))
def i9:=L jr jE
def ib:=L jE (k 512)
def hv:=E jE jr
def hx:=L jx jE
def r:=L z0 v0
def ix:=L (a (a v1 v2) v0) z1
def iD:=L z0 (a (a v3 v4) v2)
def iI:=L (m 4 (a (s v3 v5) v4)) jH
def iK:=L (s v5 v1) (m 2 (k 63))
def iN:=L (k 512) v1
def iR:=E v2 (s (a (m 2 v1) v3) v4)
def iS:=E (m 4 (a (s v5 v4) v2)) jI
def iU:=E v3 z1
def iV:=L (k 4) (s (m 2 v5) v2)
def iW:=L (s v4 v0) (m 2 (k 179))
def z:=L z0 v1
def iX:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def iY:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iZ:=E v4 z1
def j0:=E v5 z1
def eK:=L (a v2 v1) z1
def dk:=L z0 v3
def gm:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gn:=L (s (m 2 v5) (m 2 v2)) v6
def go:=L v5 (a v7 v2)
def j2:=E jz (k 512)
def gp:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def j3:=E jz jr
def j4:=L jx jz
def hH:=L (a v1 v0) z1
def c:=L z0 v2
def hI:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def gq:=L (k 512) v6
def hJ:=L (a v7 z1) v5
def hK:=E v5 (s (a (m 2 v6) v2) v7)
def j6:=E jz (m 0 (k 512))
def j7:=E jz (m 1 (k 512))
def N:=L z0 v4
def j8:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def j9:=L (k 512) v7
def ja:=E v6 (s (a (m 2 v7) v3) v8)
def jb:=E (m 4 (a (s v5 v8) v6)) jI
def jc:=L (s v8 v0) (m 2 (k 178))
def jd:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def je:=L (a v3 v0) v7
def jf:=E v5 (s (a (m 2 v6) v1) v8)
def jg:=E (m 4 (a (s v4 v8) v5)) jI
def jh:=L v8 (k 358)
def ji:=L (m 2 (a (k 178) z1)) (s v8 v7)
def d:=T (a (a (a (a (a (a (a jq (m 818312003 v9)) (m 1624133669 v10)) (m 30000000100 v11)) (m 1293133774 v12)) (m 1683118477 v13)) (m 32145581 v14)) (m 373305664 v15)) z0
def b:=L z0 v8
def hL:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def g:=L z0 v11
def t:=L z0 v9
def h:=L z0 v10
def U:=L z0 v5
def cB:=L (a v6 v5) (a v4 v0)
def B:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def y:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def hM:=E (a (s v3 v4) v7) z0
def j:=L z0 v12
def bF:=L z0 v13
def cq:=L z0 v14
def jl:=L z0 v15
def be:=L (k 512) v11
def bb:=L jJ v15
def e:=L jH v12
def hN:=L (n v0) v3
def i:=L (m 2 v5) v10
def cf:=L jo jH
def bv:=L (m 3 jo) v14
def I:=L jH v13
def q:=L jy v15
def D:=L v10 z0
def dl:=L (m 2 (a (k 63) z1)) (s v4 v6)
def hO:=L z0 v7
def bp:=L v2 z0
def jm:=L v4 (k 128)
def V:=L z0 v6
def dP:=E jo jH
def gs:=L v7 z0
def f:=L v6 z1
def J:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def W:=L (a (a v6 v0) v2) z1
def fX:=L (a z0 z1) v7
def ct:=E v2 z1
def hP:=L (k 4) (s (m 2 v3) v7)
def bQ:=L v5 z0
def hp:=E v6 z0
def fY:=L z0 (a (a v3 v7) v0)
def hQ:=L v7 (n z1)
def hR:=L (m 2 v2) (a v3 v0)
def hT:=L v2 (a v3 v7)
def hU:=L (m 4 (a z0 z1)) (s v10 (m 2 v5))
def da:=L v5 z1
def db:=L v5 (a v3 v0)
def hV:=L (m 4 (a (k 2) z1)) (s v10 (m 2 v5))
def l:=L jK v13
def bf:=L (a v2 v5) z1
def hW:=L jo jK
def hX:=L (a jJ (m 0 jo)) v15
def x:=L (a v0 v2) z1
def dA:=L (a (a (s (s js (k 34)) (m 31 v0)) v16) v6) v9
def cu:=L (s (m 2 v7) (m 2 v0)) v16
def w:=E jo (k 512)
def A:=L jy v14
def cl:=L (s (a (a (s (m 5 (a (a js v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bB:=L (s (a (s (m 5 (a (a js v16) v6)) (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def b7:=L v16 (a (a (m 2 v4) v0) z1)
def dB:=L v3 (s v16 (m 2 v7))
def cU:=L v7 (a v4 v0)
def cc:=L (a v4 (m 2 v7)) (m 2 v16)
def es:=L (s jp (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bC:=L v16 z1
def fZ:=L z0 (a jt jN)
def i0:=L z0 (a jt (m 20 (s (a (a v16 (m 3 (s z1 v6))) v6) (m 4 v7))))
def cV:=L z0 (a jt jD)
def g0:=L z0 (a (m 6 jt) jv)
def et:=L z0 (a (m 12 jt) jw)
def bY:=L (s jp (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def g1:=L z0 (a ju jN)
def eu:=L v6 z0
def g2:=L z0 (a ju jG)
def g3:=L z0 (a ju jD)
def g4:=L z0 (a (m 6 ju) jv)
def g5:=L z0 (a (m 12 ju) jw)
def g6:=L z0 (a jt jG)
def i2:=L v16 (m 2 v4)
def ev:=L (s jp (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def bZ:=L (s jp (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def ew:=L v6 v4
def bR:=L (s jp (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cm:=E jo jr
def cv:=L (m (-8) (k 512)) v14
def cn:=L jx jo
def cw:=L (m (-12) (k 512)) v14
def ey:=L (a (s v16 (m 2 v7)) z1) v3
def g7:=L z1 v5
def i4:=L (k 3) v16
def i5:=L v10 (k 10)
def o:=T (a (a (a (a (a (a (a (a (a jq (m 5000 v6)) (m 818312003 v9)) (m 1624133669 v10)) (m (-16110779707) v11)) (m 30000000100 v12)) (m 1293133774 v13)) (m 1683118477 v14)) (m 32145581 v15)) (m 373305664 v16)) z0
def bD:=L (s v11 (k 512)) v8
def cd:=L (a v0 v2) v6
def bE:=L (m (-12) (k 512)) v15
def dC:=L (s jL v0) v4
def b8:=L jJ v16
def b1:=L jK v14
def cx:=L jr v11
def ez:=E v8 v11
def co:=E v11 jx
def cp:=L jL (m 3 v8)
def g8:=L (m 4 (k 512)) v11
def eA:=L (m 4 (k 512)) v8
def eB:=L v11 v4
def eC:=L (a (k 512) v6) v4
def i8:=L jr jo
def hq:=L (s (m 3 jo) (m 15 (k 512))) v15
def bg:=E v3 (s v4 v7)
def ba:=E v11 (k 512)
def dD:=L jr v13
def g9:=L (k 512) v14
def ce:=L (m 9 (k 512)) v15
def eD:=L jx v16
def ia:=L (m 2 (a (k 127) z1)) (s v4 v6)
def dE:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def dc:=L (m 4 (k 512)) v13
def dd:=L jx v14
def cW:=L (m 15 (k 512)) v16
def hr:=L (m 2 v5) (a v4 v0)
def ga:=L (k 2) v10
def hs:=L (m 2 (a z0 z1)) (s v4 v6)
def gb:=E jo jI
def gc:=L (m 0 (k 512)) v15
def dF:=L jK v16
def ic:=L (a (k 358) z1) v4
def ie:=L v16 (a z1 (s v16 v17))
def ig:=L (s v16 v17) (m 2 z0)
def ih:=L (a (k 128) z1) v4
def cy:=L (a (a (s (s js (k 34)) (m 31 v0)) v17) v6) v9
def bc:=L (a v2 (m 3 v5)) v17
def ht:=L (a (m (-12) (k 512)) (m 3 jo)) v15
def hu:=L (a jJ (m 0 jo)) v16
def ij:=L jo z0
def dG:=L (a jL v17) (a v7 v4)
def bx:=L z0 v17
def gd:=L v7 v4
def ik:=L jI jo
def de:=L (m 7 (k 512)) jo
def eE:=L jH v14
def hw:=L (m (-5) (k 512)) v15
def df:=L jO v17
def il:=L v17 (k 512)
def hy:=L jr v15
def im:=L v17 jr
def gf:=L (m 0 (k 512)) v16
def eF:=L v17 (s jB (k 512))
def io:=L (s v4 v6) (m 2 (k 127))
def dg:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def ip:=L (a v4 z1) v7
def bd:=E v7 (s (a jL v17) v4)
def iq:=L (m (-9) (k 512)) v15
def ir:=E jo jx
def it:=E jo (m 4 (k 512))
def eG:=L jM v15
def hz:=E v17 z1
def iu:=L (m 2 (a (k 179) z1)) (s v4 v6)
def iv:=L (k 3) v17
def bz:=G (m 2 (s (m 3 v4) jL)) (a (m 3 (s v17 v0)) v6)
def ca:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cX:=E jo (m 6 (k 512))
def gg:=L (s (a (a (s (m 5 (a (a js v17) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def iw:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def dH:=L (s jA (m 20 jC)) (m 2 v9)
def iy:=L v9 (k 1653)
def eH:=L jF jC
def iz:=L (a (k 1653) z1) v9
def iA:=L v3 (k 426)
def iB:=L (a (k 426) z1) v3
def iC:=L (k 2) jF
def gh:=L (s jA (m 20 jF)) (m 2 v9)
def dI:=L jC z0
def dJ:=L (s (s (a (m 5 (a (a js v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dK:=L (m (-8) (k 512)) v15
def hA:=L (m 5 v7) (a (a (s (a jB (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def dL:=L (m 8 (k 512)) jo
def iE:=E v11 jr
def gi:=L jy v16
def cY:=L (m 4 (s (s (a v17 jL) v7) v4)) v18
def iF:=L v18 (k 512)
def iG:=L v18 jr
def iH:=L v18 jx
def eI:=L (s v18 (k 512)) v13
def dM:=L (s v18 jr) v14
def hB:=L (s v17 v18) (a (m 2 v4) (m 2 v0))
def hC:=L z0 (s v17 v18)
def iJ:=L (s v17 (k 512)) v13
def cz:=L (s v17 jr) v14
def dN:=L (a jy (m 2 v17)) v16
def dh:=L (a jM (m 3 v18)) v15
def di:=L jO v18
def hD:=L (m 2 v2) v4
def cA:=L jB v13
def cZ:=L jB v17
def hE:=L v18 (s jB (k 512))
def dj:=L (a jy (m 2 v18)) v16
def gj:=L (a jM (m 3 v17)) v15
def gk:=L jB v18
def eJ:=L (a jM (m 3 v19)) v15
def hF:=L (m 4 (s (s (a v17 jL) v7) v4)) v19
def gl:=L (s v19 jr) v14
def iL:=L jO v19
def iM:=L (s v19 (k 512)) v13
def iO:=L (a jy (m 2 v19)) v16
def hG:=L jB v19
def iP:=L (a jy (m 2 v20)) v16
def iQ:=L jB v20
def M:Int:=818312003
def b0:Int:=746611328
def b2:Int:=7456649628
def b3:Int:=2586267548
def b4:Int:=3366236954
def b5:Int:=60000000200
def b6:Int:=64291162
def b9:Int:=9456820331
def bh:Int:=120000000400
def bi:Int:=128582324
def bj:Int:=14913299256
def bk:Int:=1493222656
def bl:Int:=5172535096
def bm:Int:=6732473908
def bn:Int:=17877907696
def bo:Int:=2454936009
def bq:=-12718656749
def br:Int:=63090543419
def bs:Int:=18913640662
def bt:Int:=14629640358
def bu:Int:=35755815392
def bw:Int:=1624133669
def bA:Int:=2239833984
def bG:Int:=10098710862
def bH:Int:=1636624006
def bI:Int:=180000000600
def bJ:Int:=192873486
def bK:Int:=4909872018
def bL:Int:=7758802644
def bM:Int:=17832098878
def bN:Int:=3248267338
def bO:Int:=3273248012
def bP:Int:=8183120030
def bS:Int:=1119916992
def bT:Int:=22369948884
def bU:Int:=3879401322
def bV:Int:=5049355431
def bW:Int:=90000000300
def bX:Int:=96436743
def cb:Int:=37283248140
def cg:Int:=12931337740
def ch:Int:=16831184770
def ci:Int:=300000001000
def cj:Int:=321455810
def ck:Int:=3733056640
def cr:Int:=24549360090
def cs:Int:=53633723088
def cC:=-16599159304
def cD:Int:=1293133774
def cE:Int:=135525108204
def cF:Int:=15517605288
def cG:Int:=1683118477
def cH:Int:=20197421724
def cI:Int:=220749290148
def cJ:Int:=27635147047
def cK:Int:=30000000100
def cL:Int:=3023335272
def cM:Int:=32145581
def cN:Int:=360000001200
def cO:Int:=373305664
def cP:Int:=385746972
def cQ:Int:=43888921074
def cR:Int:=441498580296
def cS:Int:=44739897768
def cT:Int:=4479667968
def d0:Int:=100024539772
def d1:Int:=11184974442
def d2:Int:=116337451992
def d3:Int:=164008242162
def d4:Int:=2921990824
def d5:Int:=29259280716
def d6:Int:=32732480120
def d7:Int:=3728324814
def d8:Int:=37827281324
def d9:Int:=4872401007
def dm:Int:=11199169920
def dn:Int:=189271630257
def dp:Int:=38794013220
def dq:Int:=48724010070
def dr:Int:=50493554310
def ds:Int:=6496534676
def dt:Int:=68012360842
def du:Int:=71511630784
def dv:Int:=73583096716
def dw:Int:=77469181173
def dx:Int:=87777842148
def dy:Int:=900000003000
def dz:Int:=964367430
def dQ:=-127186567490
def dR:=-2074894913
def dS:=-63593283745
def dT:=-8299579652
def dU:Int:=107267446176
def dV:Int:=109338848108
def dW:Int:=12274680045
def dX:Int:=126181086838
def dY:Int:=12718656749
def dZ:Int:=127966153136
def e0:Int:=14617203021
def e1:Int:=147707111656
def e2:Int:=16366240060
def e3:Int:=17877907617
def e4:Int:=178779076960
def e5:Int:=18140011632
def e6:Int:=187627536102
def e7:Int:=190492542198
def e8:Int:=19489604028
def e9:Int:=199764183554
def ea:Int:=2547400602
def eb:Int:=25862675480
def ec:Int:=324840169742
def ed:Int:=33662369540
def ee:Int:=35279880722
def ef:Int:=409501969062
def eg:Int:=43463000752
def eh:Int:=45224402634
def ei:Int:=51473265298
def ej:Int:=58168725996
def ek:Int:=600000002000
def el:Int:=61629548007
def em:Int:=642911620
def en:Int:=7114895287
def eo:Int:=74566496280
def ep:Int:=7466113280
def er:Int:=9744802014
def eL:=-152623880988
def eM:Int:=10717235591
def eN:Int:=11144003617
def eO:Int:=111849744420
def eP:Int:=1460995412
def eQ:Int:=1465858818
def eR:Int:=16241336690
def eS:Int:=1640082421620
def eT:Int:=1649114343
def eU:Int:=168770771332
def eV:Int:=178320988780
def eW:Int:=1800000006000
def eX:Int:=1810726601
def eY:Int:=1928734860
def eZ:Int:=193895753320
def f0:Int:=195312852272
def f1:Int:=213985186536
def f2:Int:=21421704845
def f3:Int:=215481905107
def f4:Int:=223699488840
def f5:Int:=22398339840
def f6:Int:=228674819851
def f7:Int:=232674903984
def f8:Int:=237752219556
def f9:Int:=24336918361
def fa:Int:=260778004512
def fb:Int:=2665274973
def fc:Int:=27334707027
def fd:Int:=2885437659
def fe:Int:=289310229
def ff:Int:=29766848874
def fg:Int:=3061674406
def fh:Int:=309876724692
def fi:Int:=31035210576
def fj:Int:=337541542664
def fk:Int:=338732754312
def fl:Int:=357558153920
def fm:Int:=378543260514
def fo:Int:=38553128734
def fp:Int:=399528367108
def fq:Int:=40394843448
def fr:Int:=40819830471
def fs:Int:=42341594289
def ft:Int:=434630007520
def fu:Int:=4535536719
def fv:Int:=475504439112
def fw:Int:=488823528904
def fx:Int:=49098720180
def fy:Int:=50012269886
def fz:Int:=54669456054
def fA:Int:=549704781
def fB:Int:=5728184021
def fC:Int:=62705330337
def fD:Int:=63591189831
def fE:Int:=64636749754
def fF:Int:=64690599393
def fG:Int:=6546496024
def fH:Int:=7114863287
def fI:Int:=720000002400
def fJ:Int:=771493944
def fK:Int:=77588026440
def fL:Int:=77956882754
def fM:Int:=80662751124
def fN:Int:=820041210810
def fO:Int:=8228790101
def fP:Int:=89479795536
def fQ:Int:=8959335936
def fR:Int:=97448020140
def fS:Int:=9769782688
def fT:Int:=9862435333
def fU:Int:=9877181356
def gu:=-116866685403
def gv:=-126181086838
def gw:=-137414881607
def gx:=-139905224239
def gy:=-1651971457
def gz:=-28610638814
def gA:=-30809457938
def gB:=-76311940494
def gC:Int:=0xfb75043e10
def gD:Int:=100987108620
def gE:Int:=106992593268
def gF:Int:=1118497444200
def gG:Int:=111991699200
def gH:Int:=115679948121
def gI:Int:=119067395496
def gJ:Int:=1212933808834
def gK:Int:=1222724694385
def gL:Int:=125234345730
def gM:Int:=128681234360
def gN:Int:=1315781110740
def gO:Int:=134219693304
def gP:Int:=142550167643
def gQ:Int:=147166193432
def gR:Int:=1640523942245
def gS:Int:=171603727568
def gT:Int:=182648253386
def gU:Int:=211679284332
def gV:Int:=213285328652
def gW:Int:=2326749039840
def gX:Int:=238262476210
def gY:Int:=2554417049100
def gZ:Int:=2908436299800
def h0:Int:=307506657090
def h1:Int:=310352105760
def h2:Int:=3113182062600
def h3:Int:=362800232640
def h4:Int:=387940132200
def h5:Int:=389792080560
def h6:Int:=403948434480
def h7:Int:=422518644095
def h8:Int:=444244599326
def h9:Int:=453500290800
def ha:Int:=453543648182
def hb:Int:=473602764685
def hc:Int:=487240100700
def hd:Int:=504935543100
def he:Int:=5215560090240
def hf:Int:=547526259636
def hg:Int:=5744758301070
def hh:Int:=630000002100
def hi:Int:=660000002200
def hj:Int:=7200000024000
def hk:Int:=840035532980
def hl:Int:=850391006008
def hm:Int:=894797955360
def hn:Int:=9000000030000
@[reducible] def c0:List FQ.C:=[p [fV,ho] [1,1],p [ho,fV] [1,1],p [ii,iT] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fV,j1,j5] [1,2,1],p [dO,jj,jk] [2,1,1],p [gr,fW,hS] [4,1,1],p [gr,fW,hY] [4,1,1],p [gr,fW,hZ] [4,1,1],p [dO,i1,i3] [1,1,1]]
@[reducible] def c2:List FQ.C:=[p [i6,i7] [1,1],p [i9,ib] [1,1],p [hv,hx] [1,1],p [hx,hv] [1,1]]
@[reducible] def c3:List FQ.C:=[p [r,ix,iD,iI,iK] [4,4,4,1,4],p [dO,iN,iR,iS,iU,iV,iW] [10,12,-6,1,-6,2,10],p [dO,z,iX,iY,iZ,j0] [2,1,1,1,-3,1]]
@[reducible] def c4:List FQ.C:=[p [r,z,eK,dk,gm,gn,go,j2,gp] [1,51,43,2,2,1,4,-1,1],p [r,z,eK,dk,gm,gn,go,j3,gp] [1,51,43,2,2,1,4,-1,1],p [r,z,eK,dk,gm,gn,go,j4,gp] [1,51,43,2,2,1,4,1,1],p [r,hH,c,dk,hI,gq,hJ,hK,j6] [14,6,1,2,2,2,5,-1,1],p [r,hH,c,dk,hI,gq,hJ,hK,j7] [14,6,1,2,2,2,5,-1,1]]
@[reducible] def c5:List FQ.C:=[p [dO,z,eK,dk,N,j8,j9,ja,jb,jc] [10,14,6,6,2,2,12,-6,1,10],p [r,z,c,jd,gq,je,jf,jg,jh,ji] [14,6,2,2,12,6,-6,1,16,6]]
@[reducible] def c6:List FQ.C:=[p [d,b,r,hL,g,t,h,U,cB,B,y,hM,j,bF,cq,jl] [1,d7,8091895079,3200,cK,M,bw,5426626506,12451287590,5426623306,9456801131,-9071060638,cD,cG,cM,cO],p [d,b,r,hL,t,h,U,cB,B,y,hM,j,bF,cq,be,bb] [1,d7,8091895079,3200,M,bw,5426626506,12451287590,5426623306,9456801131,-9071060638,cD,cG,cM,cK,cO],p [d,b,e,hN,g,t,i,cf,bv,I,q,D,dl,hO,bp,jm] [2,b2,b3,60000006000,b5,bH,bn,10271591295,b6,b4,b0,bt,54669424054,41086365338,59533697748,59999974000],p [d,b,e,V,r,g,t,i,bv,dP,I,q,D,dl,bp,gs] [2,b2,b3,32000,60000006000,b5,bH,bn,b6,-4728410205,b4,b0,bt,fz,59533697748,bs],p [d,b,e,f,c,z,J,g,t,i,W,cf,bv,I,q,D,fX] [4,bj,bl,65330491946,143618784882,fz,fz,bh,bO,bu,44008356162,e3,bi,bm,bk,d5,dX],p [d,b,e,r,g,t,h,cf,bv,I,q,hO,ct,hP,bQ,hp] [4,bj,bl,120000012000,bh,bO,ds,e3,bi,bm,bk,dX,gI,fz,du,dV],p [d,b,e,r,g,t,i,fY,bv,dP,I,q,D,dl,hQ,bp] [2,b2,b3,59999974000,b5,bH,bn,32000,b6,-4728402205,b4,b0,bt,54669424054,bs,59533697748],p [d,b,e,r,g,t,h,hR,cf,bv,I,q,hT,ct,bQ,hp] [4,bj,bl,82172730676,bh,bO,ds,d8,e3,bi,bm,bk,du,-28098797936,du,dV],p [d,b,e,f,r,z,J,g,t,bv,dP,I,q,bp,bQ,dl,hU] [3,d1,bU,18913592662,el,b9,b9,bW,bo,bX,-2364205142,bV,bS,ei,cQ,br,d9],p [d,b,e,f,r,g,t,da,db,bv,dP,I,q,bp,dl,hV] [4,bj,bl,37827217324,82172730676,bh,bO,20691280108,d8,bi,-79,bm,bk,gI,du,ds],p [d,b,e,l,r,t,da,i,bf,db,W,fY,cf,bv,be,bb] [4,bj,bl,bm,119999948000,bO,10962732720,ds,9728547388,d8,dV,du,e3,bi,bh,bk],p [d,b,e,l,r,g,t,da,i,bf,db,W,fY,bv,hW,hX] [4,bj,bl,bm,119999948000,bh,bO,10962732720,ds,9728547388,d8,dV,du,bi,e3,bk]]
@[reducible] def c7:List FQ.C:=[p [d,b,e,l,V,c,x,N,g,dA,B,y,cu,w,A,cl,q] [4,bj,bl,bm,fD,f3,fO,f9,bh,eT,cJ,cE,fS,gz,bi,bw,bk],p [d,b,e,l,V,c,x,N,dA,B,y,cu,w,A,cl,be,bb] [4,bj,bl,bm,fD,f3,fO,f9,eT,cJ,cE,fS,gz,bi,bw,bh,bk],p [d,b,e,l,V,c,x,N,g,B,y,cu,w,A,bB,cl,q] [4,bj,bl,bm,fF,f6,f2,eN,bh,cJ,cE,e2,gA,bi,fA,bw,bk],p [d,b,e,l,V,c,x,N,B,y,cu,w,A,bB,cl,be,bb] [4,bj,bl,bm,fF,f6,f2,eN,cJ,cE,e2,gA,bi,fA,bw,bh,bk],p [d,b,e,l,c,x,g,b7,h,U,W,B,w,A,bB,dB,q] [12,cS,cF,cH,fM,fU,cN,fa,e8,e5,f0,d2,gw,cP,bO,fh,cT],p [d,b,e,l,c,x,b7,h,U,W,B,w,A,bB,dB,be,bb] [12,cS,cF,cH,fM,fU,fa,e8,e5,f0,d2,gw,cP,bO,fh,cN,cT],p [d,b,e,l,c,g,h,U,B,y,cU,w,A,cc,es,q,bC] [2,b2,b3,b4,25255790270,b5,bN,31970271816,33863043604,16714820435,41648561559,bq,b6,4824489424,M,b0,bM],p [d,b,e,l,V,c,N,g,b7,i,W,y,w,A,D,q,fZ] [2,b2,b3,b4,72090635816,fL,cL,b5,bP,bn,bM,dt,bq,b6,bt,b0,M],p [d,b,e,l,V,N,g,b7,h,U,W,B,y,w,A,q,i0] [2,b2,b3,b4,379714319,9269296529,b5,cr,bN,17217222334,eQ,26486518863,ea,bq,b6,b0,M],p [d,b,e,l,V,c,x,N,g,i,y,w,A,D,cc,q,cV] [2,b2,b3,b4,29709176848,eh,bM,en,b5,bn,eg,bq,b6,bt,dW,b0,M],p [d,b,e,l,V,c,N,g,b7,i,W,y,w,A,D,q,g0] [12,cS,cF,cH,154317733876,173148975444,d2,cN,d6,dU,gE,gU,gB,cP,dx,cT,M],p [d,b,e,l,V,c,N,g,b7,i,W,y,w,A,D,q,et] [24,fP,fi,fq,374100427992,477227871368,f7,fI,d6,214534892352,f1,fw,eL,fJ,175555684296,fQ,M],p [d,b,e,l,V,c,N,b7,i,W,y,w,A,D,es,be,bb] [2,b2,b3,b4,35266595681,fL,cL,bP,bn,bM,dt,bq,b6,bt,M,b5,b0],p [d,b,e,l,V,N,g,i,y,cU,w,A,D,bY,q,bC,g1] [10,cb,cg,ch,54643995420,193437665140,ci,89389538480,177688620960,65883394770,dS,cj,73148201790,1206122356,ck,65038047270,fd],p [d,b,e,l,N,g,i,B,y,w,A,D,bY,q,eu,bC,g2] [10,cb,cg,ch,230466683320,ci,68709803480,20679735000,128154509370,dS,cj,52468466790,1206122356,ck,31919134350,65038047270,fd],p [d,b,e,l,N,g,i,B,y,w,A,D,bY,q,eu,bC,g3] [20,eo,eb,ed,403224613460,ek,137419606960,41359470000,256309018740,dQ,em,104936933580,5297682371,ep,78265456995,72367341360,fd]]
@[reducible] def c8:List FQ.C:=[p [d,b,e,l,N,g,i,B,y,w,A,D,bY,q,eu,bC,g4] [10,cb,cg,ch,217149278740,ci,59831533760,29558004720,119276239650,dS,cj,43590197070,1428079099,ck,28589783205,60598912410,443913486],p [d,b,e,l,N,g,i,B,y,w,A,D,bY,q,eu,bC,g5] [140,521965473960,181038728360,235636586780,3111116060120,4200000014000,961937248720,289516290000,1794163131180,-890305972430,4500381340,734558535060,22656588302,52262792960,475722257490,795115155420,fd],p [d,b,e,l,V,x,N,g,b7,i,y,cU,w,A,D,q,fZ] [2,b2,b3,b4,15280095561,bM,cL,b5,bP,bn,29033919465,38978441377,bq,b6,bt,b0,M],p [d,b,e,l,V,c,x,N,g,b7,i,y,w,A,D,q,g6] [2,b2,b3,b4,5159816758,28858162574,bM,19389575332,b5,bP,bn,ee,bq,b6,bt,b0,M],p [d,b,e,l,V,c,x,N,g,i,y,w,A,D,bY,q,cV] [4,bj,bl,bm,6228073501,41350085088,19297957696,55145390724,bh,bu,70559761444,-25437313498,bi,d5,M,bk,M],p [d,b,e,l,V,c,x,N,g,b7,i,y,w,A,D,q,g0] [12,cS,cF,cH,47325140608,173148975444,gE,d2,cN,d6,dU,gU,gB,cP,dx,cT,M],p [d,b,e,l,V,c,x,N,g,b7,i,y,w,A,D,q,et] [24,fP,fi,fq,160115241456,477227871368,f1,f7,fI,d6,214534892352,fw,eL,fJ,175555684296,fQ,M],p [d,b,e,l,f,r,c,g,h,U,B,y,w,A,bY,q,i2] [2,b2,b3,b4,12274648045,23083501272,17072734240,b5,bN,bu,bu,ea,bq,b6,M,b0,cr],p [d,b,e,l,f,c,b7,h,U,W,B,y,w,A,bY,be,bb] [2,b2,b3,b4,10808789227,18538593058,cr,bN,bu,eQ,bu,ea,bq,b6,M,b5,b0],p [d,b,e,l,c,x,N,g,i,W,y,w,A,D,cc,ev,q] [2,b2,b3,b4,eh,eM,en,b5,bn,fH,eg,bq,b6,bt,dW,M,b0],p [d,b,e,l,c,x,N,i,W,y,w,A,D,cc,ev,be,bb] [2,b2,b3,b4,eh,eM,en,bn,fH,eg,bq,b6,bt,dW,M,b5,b0],p [d,b,e,l,V,N,g,h,U,B,cU,w,A,bZ,q,g1,bC] [10,cb,cg,ch,87812360210,9718432400,ci,eR,188659388520,183719232740,267694462850,dS,cj,603061178,ck,3488498837,83129882610],p [d,b,e,l,V,c,g,b7,i,W,B,y,w,A,D,q,fZ] [2,b2,b3,b4,75113971088,84003553298,b5,bP,14854572424,bM,cL,dt,bq,b6,11606305086,b0,M],p [d,b,e,l,V,c,g,b7,h,U,W,B,y,w,A,q,g6] [2,b2,b3,b4,42381490968,67637313238,b5,bP,bN,cL,bM,19389575332,ee,bq,b6,b0,M],p [d,b,e,l,V,c,g,h,U,W,B,y,w,A,bZ,q,cV] [22,82023145908,28448943028,37028606494,576668521053,hl,hi,35730940718,33256687992,gS,gV,ha,gx,707202782,bo,8212724608,fG],p [d,b,e,l,V,c,g,b7,h,U,W,B,y,w,A,q,et] [24,fP,fi,fq,606775331976,942577679336,fI,d6,38979208056,36280023264,f1,f7,fw,eL,fJ,fQ,M]]
@[reducible] def c9:List FQ.C:=[p [d,b,e,l,c,N,g,h,U,B,cU,w,A,bZ,q,g2,bC] [10,cb,cg,ch,33685209800,97530792610,ci,eR,152574621580,165676849270,128154509370,dS,cj,603061178,ck,3488498837,83129882610],p [d,b,e,l,V,c,x,g,b7,h,U,B,y,w,A,q,g6] [2,b2,b3,b4,24549392090,67637313238,bM,b5,bP,bN,cL,19389575332,ee,bq,b6,b0,M],p [d,b,e,l,V,c,x,g,h,U,B,y,w,A,bZ,q,cV] [22,82023145908,28448943028,37028606494,405064793485,hl,gS,hi,35730940718,33256687992,gV,ha,gx,707202782,bo,8212724608,fG],p [d,b,e,l,V,c,x,g,b7,h,U,B,y,w,A,q,g0] [12,cS,cF,cH,163662592600,405823879428,gE,cN,d6,e8,e5,d2,gU,gB,cP,cT,M],p [d,b,e,l,V,c,x,g,b7,h,U,B,y,w,A,q,et] [24,fP,fi,fq,392790145440,942577679336,f1,fI,d6,38979208056,36280023264,f7,fw,eL,fJ,fQ,M],p [d,b,e,l,V,c,x,g,h,U,B,y,w,A,bZ,q,g3] [22,82023145908,28448943028,37028606494,405064793485,hl,gS,hi,35730940718,33256687992,gV,ha,gx,707202782,bo,8212724608,fG],p [d,b,e,l,N,g,ew,i,B,y,w,A,D,bZ,q,g4,bC] [250,932081203500,323283443500,420779619250,5485150101835,7500000025000,229197686465,1438665180040,796073281960,2924782827290,-1589832093625,8036395250,0xf06da63f66,18565028287,93326416000,13953995348,2043362076880],p [d,b,e,l,N,g,ew,i,B,y,w,A,D,bZ,q,g5,bC] [130,484682225820,168107390620,218805402010,2916466431555,3900000013000,166626381145,893227445240,268836555000,1666008621810,-826712688685,4178925530,682090068270,11328294151,48529736320,3488498837,0xf37ebec978],p [d,b,e,l,f,r,b7,h,U,W,B,w,A,bB,bZ,be,bb] [300,gF,h4,hd,gR,h0,hg,hc,h9,h2,gZ,-1756873114760,9643674300,30185079518,dw,hn,gG],p [d,b,e,l,V,N,g,h,U,B,cU,w,A,bR,q,g1,bC] [30,eO,dp,dr,230268715840,83430803220,dy,dq,553916942000,545127086440,778960941430,-190779851235,dz,2412244712,dm,fT,267481483170],p [d,b,e,l,V,c,g,h,U,W,B,y,w,A,bR,q,cV] [20,eo,eb,ed,558836390175,hk,ek,32482673380,30233352720,eV,eZ,ft,dQ,em,bo,ep,fB],p [d,b,e,l,c,N,g,h,U,B,cU,w,A,bR,q,g2,bC] [30,eO,dp,dr,131208688300,313699519060,dy,dq,487876923640,512107077260,384463528110,-190779851235,dz,2412244712,dm,fT,267481483170],p [d,b,e,l,V,c,x,g,h,U,B,y,w,A,bR,q,cV] [20,eo,eb,ed,380515401395,hk,eV,ek,32482673380,30233352720,eZ,ft,dQ,em,bo,ep,fB],p [d,b,e,l,V,c,x,g,h,U,B,y,w,A,bR,q,g3] [20,eo,eb,ed,380515401395,hk,eV,ek,32482673380,30233352720,eZ,ft,dQ,em,bo,ep,fB],p [d,b,e,l,c,N,g,i,B,y,w,A,D,bR,q,g4,bC] [190,708381714660,245695417060,319792510630,600864868130,4339512337635,5700000019000,807805125395,890596105725,2237686971370,-1208272391155,6107660390,499219728285,18565028287,70928076160,fT,1694049393410],p [d,b,e,l,c,N,g,i,B,y,w,A,D,bR,q,g5,bC] [400,1491329925600,517253509600,673247390800,1617950039560,9374590197820,0xae9f7bd5c40,1939417119420,1636164419780,5126180374800,-2543731349800,12858232400,1289763651820,45313176604,149322265600,fT,3566419775600]]
@[reducible] def c10:List FQ.C:=[p [d,b,e,l,V,c,x,N,g,i,y,w,A,D,bR,q,cV] [20,eo,eb,ed,186619648075,452244026340,eV,eZ,ek,e4,ft,dQ,em,146296403580,bo,ep,fB],p [d,b,e,l,f,c,b7,h,U,W,B,w,A,bB,bR,be,bb] [240,hm,h1,h6,gK,63871399020,he,h5,h3,gY,gW,-1457144612590,7714939440,13818839458,dw,hj,89593359360],p [d,b,e,l,V,c,x,N,g,dA,B,y,cu,cm,cv,cl,bb] [4,bj,bl,bm,fD,f3,fO,f9,bh,eT,cJ,cE,fS,gz,bi,bw,bk],p [d,b,e,l,V,c,x,N,g,B,y,cu,cm,cv,bB,cl,bb] [4,bj,bl,bm,fF,f6,f2,eN,bh,cJ,cE,e2,gA,bi,fA,bw,bk],p [d,b,e,l,c,x,g,b7,h,U,W,B,cm,cv,bB,dB,bb] [12,cS,cF,cH,fM,fU,cN,fa,e8,e5,f0,d2,gw,cP,bO,fh,cT],p [d,b,e,l,V,c,N,g,b7,i,W,y,cm,cv,D,es,bb] [2,b2,b3,b4,35266595681,fL,cL,b5,bP,bn,bM,dt,bq,b6,bt,M,b0],p [d,b,e,l,f,c,g,b7,h,U,W,B,y,cm,cv,bY,bb] [2,b2,b3,b4,10808789227,18538593058,b5,cr,bN,bu,eQ,bu,ea,bq,b6,M,b0],p [d,b,e,l,c,x,N,g,i,W,y,cm,cv,D,cc,ev,bb] [2,b2,b3,b4,eh,eM,en,b5,bn,fH,eg,bq,b6,bt,dW,M,b0],p [d,b,e,l,f,r,g,b7,h,U,W,B,cm,cv,bB,bZ,bb] [300,gF,h4,hd,gR,h0,hn,hg,hc,h9,h2,gZ,-1756873114760,9643674300,30185079518,dw,gG],p [d,b,e,l,f,c,g,b7,h,U,W,B,cm,cv,bB,bR,bb] [240,hm,h1,h6,gK,63871399020,hj,he,h5,h3,gY,gW,-1457144612590,7714939440,13818839458,dw,89593359360],p [d,b,e,l,V,c,x,N,g,dA,B,y,cu,cn,cw,cl,bb] [4,bj,bl,bm,fD,f3,fO,f9,bh,eT,cJ,cE,fS,28610638814,bi,bw,bk],p [d,b,e,l,V,c,x,N,g,B,y,cu,cn,cw,bB,cl,bb] [4,bj,bl,bm,fF,f6,f2,eN,bh,cJ,cE,e2,30809457938,bi,fA,bw,bk],p [d,b,e,l,c,x,g,b7,h,U,W,B,cn,cw,bB,dB,bb] [12,cS,cF,cH,fM,fU,cN,fa,e8,e5,f0,d2,137414881607,cP,bO,fh,cT],p [d,b,e,l,V,c,N,g,b7,i,W,y,cn,cw,D,es,bb] [2,b2,b3,b4,35266595681,fL,cL,b5,bP,bn,bM,dt,dY,b6,bt,M,b0],p [d,b,e,l,f,c,g,b7,h,U,W,B,y,cn,cw,bY,bb] [2,b2,b3,b4,10808789227,18538593058,b5,cr,bN,bu,eQ,bu,ea,dY,b6,M,b0],p [d,b,e,l,c,x,N,g,i,W,y,cn,cw,D,cc,ev,bb] [2,b2,b3,b4,eh,eM,en,b5,bn,fH,eg,dY,b6,bt,dW,M,b0]]
@[reducible] def c11:List FQ.C:=[p [d,b,e,l,f,r,g,b7,h,U,W,B,cn,cw,bB,bZ,bb] [300,gF,h4,hd,gR,h0,hn,hg,hc,h9,h2,gZ,1756873114760,9643674300,30185079518,dw,gG],p [d,b,e,l,f,c,g,b7,h,U,W,B,cn,cw,bB,bR,bb] [240,hm,h1,h6,gK,63871399020,hj,he,h5,h3,gY,gW,1457144612590,7714939440,13818839458,dw,89593359360],p [d,b,e,f,c,z,J,g,dA,i,W,cf,bv,I,q,D,ey,cc] [4,bj,bl,50761914268,34680302940,24611003152,24611003152,bh,bO,bu,55303685828,40271942095,bi,bm,bk,d5,175879027812,89576137912],p [d,b,e,f,z,J,g,i,W,cf,bv,I,q,D,bp,ey,cc,bY] [4,bj,bl,98224010442,18064507128,18064507128,bh,bu,2931717636,40271942095,bi,bm,bk,d5,43877649348,228250996004,89576137912,bH],p [d,b,e,f,z,J,g,i,W,cf,bv,I,q,D,bp,ey,cc,bZ] [6,bT,bL,122786655573,ee,ee,bI,cs,28946936544,74728373195,bJ,bG,bA,cQ,8534633812,383292094156,93448606718,bo],p [d,b,e,r,c,z,J,g,i,W,cf,bv,I,q,D,ey,cc,bR] [12,cS,cF,196474590966,293969003762,86926001504,86926001504,cN,dU,303467184234,153548306405,cP,cH,cT,dx,750217948252,203263453496,bK],p [d,b,e,f,r,g,db,cf,bv,I,q,bp,cl,g7,i4,dl,i5] [4,bj,bl,86925937504,42893754532,bh,234222162044,16366239981,bi,bm,bk,gI,bO,195443011380,e2,6046670544,6596457372],p [o,I,f,z,J,j,t,h,i,bf,bD,be,cd,w,bE,dC,cq,b8] [3,bU,83465116493,b9,b9,bW,bo,fg,eX,fy,d1,89033722159,eP,dR,bX,br,bV,bS],p [o,I,b1,f,x,z,J,j,t,h,i,bf,w,bE,dC,cx,ez,b8] [3,bU,bV,82004121081,eP,b9,b9,bW,bo,fg,eX,fy,dR,bX,br,89033722159,-11184974442,bS],p [o,I,b1,f,x,z,J,j,t,h,i,bf,w,bE,dC,co,cp,b8] [3,bU,bV,82004121081,eP,b9,b9,bW,bo,fg,eX,fy,dR,bX,br,-85305397345,d7,bS],p [o,I,b1,f,z,J,j,t,h,i,bf,cd,w,bE,dC,g8,eA,b8] [3,bU,bV,83465116493,b9,b9,bW,bo,fg,eX,fy,eP,dR,bX,br,77848747717,d1,bS],p [o,b1,f,r,x,z,J,j,t,i,bf,bD,eB,eC,i8,hq,bF,b8] [3,bV,56060942341,69213892231,7584344224,b9,b9,bW,bo,d9,cQ,d1,37147364679,25943178740,2364205142,bX,bU,bS],p [o,b,f,r,z,J,j,t,h,i,bf,bg,ba,dD,g9,ce,eD,ia] [3,d1,18913577662,el,b9,b9,bW,bo,3792172112,1080228895,ei,dT,48332339121,bU,bV,bX,bS,br],p [o,b,f,c,z,J,j,t,h,ew,dE,ba,dc,dd,ce,cW,fX,bQ] [1,d7,19999981000,10233155126,fu,fu,cK,M,bw,7334726027,5464464281,16110779707,cD,cG,cM,cO,20543182669,bn],p [o,b,f,r,j,t,db,hr,bg,ba,dc,dd,ce,cW,bp,g7,ga] [1,d7,fc,fb,cK,M,b9,bn,385746893,16110779707,cD,cG,cM,cO,ff,27334728027,bw],p [o,b,f,r,z,J,j,t,h,bg,ba,dc,dd,ce,cW,ct,bQ,hs] [3,d1,18913577662,el,b9,b9,bW,bo,d9,dT,48332339121,bU,bV,bX,bS,ei,cs,br]]
@[reducible] def c12:List FQ.C:=[p [o,b,I,f,r,z,J,j,t,h,ba,gb,cq,gc,dF,ic,bQ,bp] [3,d1,bU,82004121081,el,b9,b9,bW,bo,d9,48332339121,dR,bV,bX,bS,br,cs,ei]]
@[reducible] def c13:List FQ.C:=[p [d,b,e,r,g,t,i,ie,W,bv,dP,I,q,D,bp,dB,ig,ih] [4,bj,bl,229338860108,bh,bO,bu,d8,dV,bi,-18913640741,bm,bk,d5,9728547388,d8,d8,gQ],p [o,I,b1,f,r,x,hN,j,t,cy,i,bf,bc,bD,be,ht,dC,hu] [4,bl,bm,109338828029,71209931033,60548834222,37827282272,bh,3273247933,79,ds,58518561195,79,bj,93493441364,bi,71511630468,bk],p [o,I,b1,f,r,c,z,J,j,t,h,U,bc,bD,be,ij,ht,dG,hu] [10,cg,ch,273347070270,79250739852,122844984962,dv,dv,ci,bP,eR,e9,dX,cb,128537624746,13149497333,cj,dX,ck],p [o,I,f,r,c,bx,z,J,j,t,h,bc,bD,be,w,bE,dG,cq,b8] [30,dp,fN,f8,eU,e9,cI,cI,dy,cr,dq,e4,eO,385612874238,fs,dz,fm,dr,dm],p [o,I,b1,f,r,c,bx,z,J,j,t,h,bc,w,bE,dG,cx,ez,b8] [30,dp,dr,fN,f8,eU,e9,cI,cI,dy,cr,dq,e4,fs,dz,fm,385612874238,-111849744420,dm],p [o,I,b1,f,r,c,bx,z,J,j,t,h,bc,w,bE,dG,co,cp,b8] [30,dp,dr,fN,f8,eU,e9,cI,cI,dy,cr,dq,e4,fs,dz,fm,-348329626098,cb,dm],p [o,I,b1,f,r,c,bx,z,J,j,t,h,bc,w,bE,dG,g8,eA,b8] [30,dp,dr,fN,f8,eU,e9,cI,cI,dy,cr,dq,e4,fs,dz,fm,273763129818,eO,dm],p [o,I,b1,f,r,x,j,cy,i,bf,bc,bD,eB,eC,gd,hq,cn,b8] [2,b3,b4,48588380466,42812326858,33547665044,b5,bH,bN,24349408698,bH,b2,24764909786,4444409582,fo,b6,8001658217,b0],p [o,I,b1,f,r,x,j,cy,i,bf,bc,bD,eB,eC,gd,ik,q,b8] [2,b3,b4,48588380466,42812326858,33547665044,b5,bH,bN,24349408698,bH,b2,24764909786,4444409582,fo,7808784731,b6,b0],p [o,I,b1,f,r,x,j,cy,i,bf,bc,bD,eB,eC,gd,de,bE,b8] [2,b3,b4,48588380466,42812326858,33547665044,b5,bH,bN,24349408698,bH,b2,24764909786,4444409582,fo,7808784731,b6,b0],p [o,b,f,x,z,J,j,t,h,i,bf,be,bg,bF,eE,hw,df,il,dF] [6,bT,d3,d4,bs,bs,bI,bK,6123348812,3621453202,d0,155697495434,cC,bL,bG,bJ,br,br,bA],p [o,b,f,x,z,J,j,t,h,i,bf,be,bg,dD,cq,hy,df,im,gf] [6,bT,d3,d4,bs,bs,bI,bK,6123348812,3621453202,d0,155697495434,cC,bL,bG,bJ,br,br,bA],p [o,b,f,x,z,J,j,t,i,bf,bg,ba,dD,g9,ce,df,eF,eD,io] [6,bT,176254939786,15168688448,bs,bs,bI,bK,er,dx,cC,96664678242,bL,bG,bJ,69213892231,69213892231,bA,12246697624],p [o,b,f,x,z,J,j,t,da,i,bg,ba,dc,dd,ce,df,cW,bp,eF] [6,bT,d3,d4,bs,bs,bI,bK,dx,er,cC,96664678242,bL,bG,bJ,br,bA,d0,br],p [o,b,f,x,z,J,j,t,h,bg,ba,dc,dd,ce,df,cW,ct,bQ,eF] [6,bT,d3,d4,bs,bs,bI,bK,er,cC,96664678242,bL,bG,bJ,br,bA,d0,dU,br],p [o,b,b1,f,c,z,j,t,h,i,bc,be,dg,ip,bd,cm,bF,iq,b8] [2,b2,b4,39669412554,10844215198,30000003000,b5,bH,937220061,2311047277,10377906946,18534257478,15000001500,708455392,-25377908446,2964464031,b3,b6,b0]]
@[reducible] def c14:List FQ.C:=[p [o,b,I,b1,f,r,c,z,j,t,h,i,bc,be,dg,bd,ir,bb,gf] [10,cb,cg,ch,199763973554,5667643136,49261888246,gQ,ci,bP,5748783393,10492553297,52597990122,91254376606,dv,gv,14113864763,cj,ck],p [o,b,f,r,c,z,j,t,h,i,bc,be,dg,bd,it,bF,eE,eG,eD] [10,cb,199763973554,5667643136,49261888246,gQ,ci,bP,5748783393,10492553297,52597990122,91254376606,dv,gv,14113864763,cg,ch,cj,ck],p [o,b,I,r,j,h,cy,cd,bd,ba,gb,cq,gc,dF,bQ,ct,hz,iu] [2,b2,b3,62547448602,b5,bN,bH,53282786788,fo,109327816882,-7808784731,b4,b6,b0,bu,6250910960,36916504728,106315576836],p [o,b,I,f,r,z,J,j,t,da,bf,be,bd,gb,cq,gc,dF,ga,iv] [10,cb,cg,273347070270,79250739852,dv,dv,ci,bP,175442975084,3336101876,91254376606,gv,14113864763,ch,cj,ck,eR,dX],p [o,b,b1,f,x,j,cy,bf,bc,bz,bd,ca,ba,cX,bF,q,gg,b8] [36,gO,60592265172,hb,gM,gC,14842029087,69782143917,gP,h7,gJ,gT,gN,-257495749326,46552815864,1157240916,e0,13439003904],p [o,b,b1,f,c,x,j,i,bd,ba,cX,bF,q,D,iw,dH,b8,iy] [10,cb,ch,998820707770,1301262181626,1598930670366,ci,89389538480,1177599994730,2516307786530,-474804040825,cg,cj,73148201790,725473637500,45212635723,ck,82242151416],p [o,b,b1,bx,j,i,bz,bd,ba,cX,bF,q,D,eH,b8,iz,bp,iA] [32,119306394048,53859791264,494062995460,960000003200,286046523136,42644735568,49904155892,444774320136,-113398299991,41380280768,1028658592,234074245728,416032944648,11945781248,26185984096,536506219320,163318849948],p [o,b,b1,f,bx,j,i,bd,ba,cX,bF,q,D,eH,dH,b8,bp,iB] [16,59653197024,26929895632,232308097440,128820105076,480000001600,143023261568,39168462660,336109400632,-33880029967,20690140384,514329296,117037122864,102523607496,fG,5972890624,373745974488,271476896100],p [o,b,b1,f,x,j,h,bd,ca,ba,cX,bF,q,dH,b8,ct,hz,bQ] [2,b2,b4,54669414054,9807623738,b5,bN,16207595170,35438525612,fE,bq,b3,b6,M,b0,-92028028438,8024475140,bu],p [o,b,b1,f,bx,j,i,bz,bd,ba,cX,bF,q,D,iC,gh,b8,bp] [2,b2,b4,90515161109,1511667636,b5,bn,25902382836,dt,fE,bq,b3,b6,bt,9671883257,M,b0,85571821065],p [o,b,b1,c,x,j,i,cd,bz,bd,ba,cX,bF,q,D,dI,dJ,b8] [6,bT,bG,e6,dZ,bI,cs,gX,e1,ef,ec,-62705330337,bL,bJ,cQ,ej,bK,bA],p [o,b,I,b1,f,x,j,cy,bf,bc,bz,bd,ca,ba,de,dK,gg,b8] [36,gO,46552815864,60592265172,hb,gM,gC,14842029087,69782143917,gP,h7,gJ,gT,gN,257495749326,1157240916,e0,13439003904],p [o,b,I,b1,f,c,x,j,i,bd,ca,ba,de,dK,D,eH,dH,b8] [2,b2,b3,b4,38620463774,75979078158,bM,b5,bn,16207595170,27414050472,fE,dY,b6,bt,8024475140,M,b0],p [o,b,I,b1,f,j,i,cd,bz,bd,ca,hA,ba,de,dK,D,gh,b8] [4,bj,bl,bm,161686555704,bh,bu,35664197756,2806932558,-7945442386,29033919465,22987248921,129273499508,25437313498,bi,d5,bH,bk],p [o,b,I,b1,c,x,j,i,cd,bz,bd,ba,de,dK,D,dI,dJ,b8] [6,bT,bL,bG,e6,dZ,bI,cs,gX,e1,ef,ec,fC,bJ,cQ,ej,bK,bA],p [o,b,I,b1,f,c,j,i,cd,bz,bd,ba,de,dK,D,dI,dJ,b8] [6,bT,bL,bG,dZ,e6,bI,cs,366228629346,e1,ef,ec,fC,bJ,cQ,ej,bK,bA]]
@[reducible] def c15:List FQ.C:=[p [o,b,I,b1,f,x,j,cy,bf,bc,bz,bd,ca,ba,bE,dL,gg,b8] [36,gO,46552815864,60592265172,hb,gM,gC,14842029087,69782143917,gP,h7,gJ,gT,gN,1157240916,257495749326,e0,13439003904],p [o,b,I,b1,f,c,x,j,i,bd,ca,ba,bE,dL,D,eH,dH,b8] [2,b2,b3,b4,38620463774,75979078158,bM,b5,bn,16207595170,27414050472,fE,b6,dY,bt,8024475140,M,b0],p [o,b,I,b1,f,j,i,cd,bz,bd,ca,hA,ba,bE,dL,D,gh,b8] [4,bj,bl,bm,161686555704,bh,bu,35664197756,2806932558,-7945442386,29033919465,22987248921,129273499508,bi,25437313498,d5,bH,bk],p [o,b,I,b1,c,x,j,i,cd,bz,bd,ba,bE,dL,D,dI,dJ,b8] [6,bT,bL,bG,e6,dZ,bI,cs,gX,e1,ef,ec,bJ,fC,cQ,ej,bK,bA],p [o,b,I,b1,f,c,j,i,cd,bz,bd,ba,bE,dL,D,dI,dJ,b8] [6,bT,bL,bG,dZ,e6,bI,cs,366228629346,e1,ef,ec,bJ,fC,cQ,ej,bK,bA],p [o,I,b1,f,r,z,j,t,h,U,bc,bz,dg,bd,ca,iE,ez,eG,gi] [21,27155809254,35345488017,h8,gH,e7,hh,17184552063,34106807049,266975574,gL,34537977142,95246271099,gu,29721099057,-111853726621,-78294821094,675057201,7839418944],p [o,I,b1,f,r,z,j,t,h,U,bc,bz,dg,bd,ca,co,cp,eG,gi] [21,27155809254,35345488017,h8,gH,e7,hh,17184552063,34106807049,266975574,gL,34537977142,95246271099,gu,29721099057,-85755452923,26098273698,675057201,7839418944],p [o,I,b1,f,r,z,j,t,h,U,bc,bz,dg,bd,ca,g8,eA,eG,gi] [21,27155809254,35345488017,h8,gH,e7,hh,17184552063,34106807049,266975574,gL,34537977142,95246271099,gu,29721099057,33558905527,78294821094,675057201,7839418944]]
@[reducible] def c16:List FQ.C:=[p [o,b,f,r,c,bx,z,J,j,t,h,bc,be,bg,bF,eE,hw,cY,iF,dF] [60,f4,eS,fv,fj,fp,cR,cR,eW,fx,fR,fl,hf,fk,fK,gD,eY,dn,dn,f5],p [o,b,f,r,c,bx,z,J,j,t,h,bc,be,bg,dD,cq,hy,cY,iG,gf] [60,f4,eS,fv,fj,fp,cR,cR,eW,fx,fR,fl,hf,fk,fK,gD,eY,dn,dn,f5],p [o,b,f,r,c,bx,z,J,j,t,h,bc,be,bg,dD,g9,ce,cY,iH,eD] [60,f4,eS,fv,fj,fp,cR,cR,eW,fx,fR,fl,hf,fk,fK,gD,eY,dn,dn,f5],p [o,b,f,r,c,bx,z,J,j,t,h,bc,cB,be,dE,eI,dM,ce,cY,cW] [9,33554923326,235315868046,67047067788,38508536843,57076856347,fr,fr,270000000900,7364808027,e0,50068224689,10696495197,69293144709,23265657534,11638203966,15148066293,fe,26786270259,3359750976],p [o,b,r,j,t,h,hB,U,cB,hC,bg,ba,dc,dd,ce,cW,bp,gs] [1,d7,fb,cK,M,bw,10500,9456799331,fc,10500,-9071073438,16110779707,cD,cG,cM,cO,ff,b9],p [o,f,x,z,J,j,t,h,i,bf,bD,bg,iJ,cz,cx,dN,dh,df,eF,di] [6,d3,d4,bs,bs,bI,bK,6123348812,3621453202,d0,bT,cC,bL,bG,17368478370,bA,bJ,62511922961,40174741487,578620458],p [o,f,r,z,J,j,t,i,bf,cB,bg,hD,cz,cx,dN,dh,cA,cZ,di,ez] [3,42857620515,21904426983,b9,b9,bW,bo,d9,4742420508,39146500566,dT,23365422395,bV,8684239185,bS,bX,bU,7289189415,fe,-11184974442],p [o,f,x,z,J,j,t,da,i,bg,cz,dN,dh,cA,cZ,di,co,cp,bp,hE] [6,d3,d4,bs,bs,bI,bK,dx,er,cC,bG,bA,bJ,bL,14578378830,br,-9911828742,b2,d0,62511922961],p [o,f,c,z,J,j,t,h,ew,dE,cz,dj,gj,gk,co,cp,cA,cZ,fX,bQ] [1,19999981000,10233155126,fu,fu,cK,M,bw,7334726027,5464464281,cG,cO,cM,b0,gy,1242774938,cD,1779555220,20543182669,bn],p [o,f,r,j,t,db,hr,bg,cz,dj,gj,gk,co,cp,bp,cA,cZ,g7,ga] [1,fc,fb,cK,M,b9,bn,385746893,cG,cO,cM,b0,gy,1242774938,ff,cD,1779555220,27334728027,bw],p [o,f,x,z,J,j,t,h,bg,cz,dN,dh,cA,cZ,di,co,cp,ct,bQ,hE] [6,d3,d4,bs,bs,bI,bK,er,cC,bG,bA,bJ,bL,14578378830,br,-9911828742,b2,d0,dU,62511922961],p [o,f,r,z,J,j,t,h,bg,cz,dj,gj,gk,co,cp,ct,bQ,cA,cZ,hs] [3,18913577662,el,b9,b9,bW,bo,d9,dT,bV,bS,bX,bA,-4955914371,d7,ei,cs,bU,5338665660,br],p [o,f,r,z,J,j,t,i,bf,cB,bD,bg,hD,cz,dN,dh,cA,cZ,di,eA] [3,42857620515,21904426983,b9,b9,bW,bo,d9,4742420508,39146500566,2500735257,dT,23365422395,bV,bS,bX,bU,7289189415,fe,8684239185]]
@[reducible] def c17:List FQ.C:=[p [o,f,r,c,bx,z,J,j,t,h,bc,bD,bg,eE,eI,dM,cx,dj,eJ,cY,hF] [60,eS,fv,fj,fp,cR,cR,eW,fx,fR,fl,f4,fk,39886389063,fK,61100719557,771225748476,f5,eY,183485425677,5786204580],p [o,f,r,c,bx,z,J,j,t,h,bc,bD,bg,eI,dM,gl,cx,dj,eJ,cY,iL] [42,1148057695134,300943996128,172460857364,231806190100,293094450582,293094450582,1260000004200,34369104126,68213614098,250290707744,156589642188,205203816768,54311618508,34854930177,35836045857,603676246434,15678837888,1350114402,120524224461,39886389063],p [o,f,r,c,bx,z,J,j,t,h,bc,bD,dE,dM,iM,gl,cx,dj,eJ,di,hF] [42,1148057695134,300943996128,172460857364,231806190100,e7,e7,1260000004200,34369104126,68213614098,250290707744,156589642188,102601908384,8528713287,54311618508,62162262747,603676246434,15678837888,1350114402,39886389063,120524224461],p [o,f,r,c,bx,z,J,j,t,h,bc,cB,bD,dE,eI,dM,cx,iO,dh,hG,cY] [9,241102072626,69361549620,45066235367,58619844235,fr,fr,270000000900,7364808027,e0,51996959549,4910290617,33554923326,24422898450,11638203966,15148066293,136669521339,3359750976,fe,6719501952,27654200946]]
@[reducible] def c18:List FQ.C:=[p [o,r,j,t,h,hB,U,cB,hC,bg,gl,iP,eJ,iQ,co,cp,bp,cA,hG,gs] [1,fb,cK,M,bw,10500,9456799331,fc,10500,-9071073438,cG,cO,cM,b0,gy,1242774938,ff,cD,1779555220,b9]]
end _F639_3
private theorem _k58:FQ.allOk 1 _F639_3.c0=true:=by decide +kernel
private theorem _k59:FQ.allOk 2 _F639_3.c1=true:=by decide +kernel
private theorem _k60:FQ.allOk 3 _F639_3.c2=true:=by decide +kernel
private theorem _k61:FQ.allOk 6 _F639_3.c3=true:=by decide +kernel
private theorem _k62:FQ.allOk 8 _F639_3.c4=true:=by decide +kernel
private theorem _k63:FQ.allOk 9 _F639_3.c5=true:=by decide +kernel
private theorem _k64:FQ.allOk 16 _F639_3.c6=true:=by decide +kernel
private theorem _k65:FQ.allOk 17 _F639_3.c7=true:=by decide +kernel
private theorem _k66:FQ.allOk 17 _F639_3.c8=true:=by decide +kernel
private theorem _k67:FQ.allOk 17 _F639_3.c9=true:=by decide +kernel
private theorem _k68:FQ.allOk 17 _F639_3.c10=true:=by decide +kernel
private theorem _k69:FQ.allOk 17 _F639_3.c11=true:=by decide +kernel
private theorem _k70:FQ.allOk 17 _F639_3.c12=true:=by decide +kernel
private theorem _k71:FQ.allOk 18 _F639_3.c13=true:=by decide +kernel
private theorem _k72:FQ.allOk 18 _F639_3.c14=true:=by decide +kernel
private theorem _k73:FQ.allOk 18 _F639_3.c15=true:=by decide +kernel
private theorem _k74:FQ.allOk 19 _F639_3.c16=true:=by decide +kernel
private theorem _k75:FQ.allOk 20 _F639_3.c17=true:=by decide +kernel
private theorem _k76:FQ.allOk 21 _F639_3.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x302:MixRules62 .aux 512 ⟨30000003000,30000003000,-29766848874,9071073438,18263654589,-27334712027,-385746893,0,3728324814,5000,818312003,1624133669,-16110779707,30000000100,1293133774,1683118477,32145581⟩ 373305664:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have u9:=h.q.hX;have k1:=h.limit;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,t3,w1⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩
   ·exact FQ.g16 _k64 0 u4 u6 h.q.hs k2 x9 x6 un ue ezr erz q3 q9 t3 w1 y8
   ·exact FQ.g16 _k64 1 u4 u6 h.q.hs x9 x6 un ue ezr erz q3 q9 t3 w1 y8 t0
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k62 0 u0 u2 u3 k4 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g17 _k65 0 u4 u5 u9 u0 u2 u3 u7 k2 x8 ezr erz az q3 q9 q7 q2
     ·exact FQ.g17 _k65 1 u4 u5 u9 u0 u2 u3 u7 x8 ezr erz az q3 q9 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·exact FQ.g17 _k65 2 u4 u5 u9 u0 u2 u3 u7 k2 ezr erz az q3 q9 q4 q2 y4
      ·exact FQ.g17 _k65 3 u4 u5 u9 u0 u2 u3 u7 ezr erz az q3 q9 q4 q2 y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g17 _k65 4 u4 u5 u9 u2 u3 k2 k1 x6 un ez ezr q3 q9 q4 q7 q2
     ·exact FQ.g17 _k65 5 u4 u5 u9 u2 u3 k1 x6 un ez ezr q3 q9 q4 q7 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·exact FQ.g17 _k65 6 u4 u5 u9 u2 k2 x6 un ezr erz hz.hw q3 q9 y5 q8 q2 q5
      ·exact FQ.g17 _k65 7 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q5
      ·exact FQ.g17 _k65 8 u4 u5 u9 u0 u7 k2 k1 x6 un ez ezr erz q3 q9 q2 q5
      ·exact FQ.g17 _k65 9 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 y5 q2 q5
      ·exact FQ.g17 _k65 10 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q5
      ·exact FQ.g17 _k65 11 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q5
     ·exact FQ.g17 _k65 12 u4 u5 u9 u0 u2 u7 k1 ut ez erz q3 q9 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·rcases h.zero67 with y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k58 1 q0 y3)
        ·exact False.elim (FQ.f3 _k60 0 q7 y3)
        ·exact FQ.g17 _k65 13 u4 u5 u9 u0 u7 k2 ut erz hz.hw q3 q9 q0 q8 q2 q1 y3
        ·exact FQ.g17 _k65 14 u4 u5 u9 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1 o8
        ·exact FQ.g17 _k65 15 u4 u5 u9 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1 y3
        ·exact FQ.g17 _k66 0 u4 u5 u9 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1 y3
        ·exact FQ.g17 _k66 1 u4 u5 u9 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1 y3
       ·exact FQ.g17 _k66 2 u4 u5 u9 u0 u3 u7 k2 k1 ut erz hz.hw q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 3 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 o2
       ·exact FQ.g17 _k66 4 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k66 5 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 6 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·exact FQ.g17 _k66 7 u4 u5 u9 u1 u6 u2 k2 x6 un ezr erz q3 q9 q8 q2 q5
     ·exact FQ.g17 _k66 8 u4 u5 u9 u1 u2 k1 x6 un ez ezr erz q3 q9 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g17 _k66 9 u4 u5 u9 u2 u3 u7 k2 ut ez erz q3 q9 q0 y5 q8 q2
     ·exact FQ.g17 _k66 10 u4 u5 u9 u2 u3 u7 ut ez erz q3 q9 q0 y5 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k66 11 u4 u5 u9 u0 u7 k2 x6 un ezr hz.hw q3 q9 q8 q2 q5 q1
       ·exact FQ.g17 _k66 12 u4 u5 u9 u0 u2 k2 k1 ut ez ezr erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 13 u4 u5 u9 u0 u2 k2 k1 x6 un ez ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k66 14 u4 u5 u9 u0 u2 k2 x6 un ez ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k65 10 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 15 u4 u5 u9 u0 u2 k2 k1 x6 un ez ezr erz q3 q9 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 0 u4 u5 u9 u2 u7 k2 x6 un ezr hz.hw q3 q9 q8 q2 y4 q1
       ·exact FQ.g17 _k66 12 u4 u5 u9 u0 u2 k2 k1 ut ez ezr erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 2 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k67 3 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
       ·exact FQ.g17 _k67 4 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
      ·exact FQ.g17 _k67 5 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 6 u4 u5 u9 u7 k2 re ut ezr erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k65 7 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 2 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k67 3 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
       ·exact FQ.g17 _k67 4 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 7 u4 u5 u9 u7 k2 re ut ezr erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k66 12 u4 u5 u9 u0 u2 k2 k1 ut ez ezr erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 2 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k67 3 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
       ·exact FQ.g17 _k67 4 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
     ·exact FQ.g17 _k67 8 u4 u5 u9 u1 u6 k1 x6 un ez ezr q3 q9 q4 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k58 1 q0 q5)
      ·exact False.elim (FQ.f3 _k60 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 9 u4 u5 u9 u0 u7 k2 x6 un ezr hz.hw q3 q9 q8 q2 q5 q1
       ·exact FQ.g17 _k66 12 u4 u5 u9 u0 u2 k2 k1 ut ez ezr erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 13 u4 u5 u9 u0 u2 k2 k1 x6 un ez ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 10 u4 u5 u9 u0 u2 k2 x6 un ez ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k65 10 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k65 11 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 11 u4 u5 u9 u2 u7 k2 x6 un ezr hz.hw q3 q9 q8 q2 y4 q1
       ·exact FQ.g17 _k66 12 u4 u5 u9 u0 u2 k2 k1 ut ez ezr erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 12 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k67 3 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
       ·exact FQ.g17 _k67 4 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
      ·exact FQ.g17 _k67 13 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 14 u4 u5 u9 u2 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k65 7 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k67 12 u4 u5 u9 u0 u2 u3 k2 x6 un ezr erz q3 q9 q8 q2 q1
       ·exact FQ.g17 _k67 3 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 q1
       ·exact FQ.g17 _k66 6 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k58 1 q0 q1)
       ·exact False.elim (FQ.f3 _k60 0 q7 q1)
       ·exact FQ.g17 _k67 15 u4 u5 u9 u2 u7 k2 ut ezr erz q3 q9 q0 q8 q2 q5 q1
       ·exact FQ.g17 _k65 7 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k67 1 u4 u5 u9 u0 u2 u3 k2 k1 x6 un ezr erz q3 q9 q2 o2
       ·exact FQ.g17 _k68 0 u4 u5 u9 u0 u2 u3 u7 k2 ut erz q3 q9 q0 q8 q2 q1
       ·exact FQ.g17 _k66 5 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
       ·exact FQ.g17 _k66 6 u4 u5 u9 u0 u2 u3 u7 k2 k1 ut erz q3 q9 q0 q2 q1
     ·exact FQ.g17 _k68 1 u4 u5 u9 u1 u2 k1 x6 un ez ezr q3 q9 q4 q8 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k62 1 u0 u2 u3 k4 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 2 u4 u5 u9 u0 u2 u3 u7 k2 x8 ezr erz az q3 q9 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g17 _k68 3 u4 u5 u9 u0 u2 u3 u7 k2 ezr erz az q3 q9 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 4 u4 u5 u9 u2 u3 k2 k1 x6 un ez ezr q3 q9 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 5 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 6 u4 u5 u9 u1 u2 k2 k1 x6 un ez ezr erz q3 q9 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 7 u4 u5 u9 u2 u3 u7 k2 ut ez erz q3 q9 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 8 u4 u5 u9 u1 u6 k2 k1 x6 un ez ezr q3 q9 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 9 u4 u5 u9 u1 u2 k2 k1 x6 un ez ezr q3 q9 q4 q8 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k62 2 u0 u2 u3 k4 k5 az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k58 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 10 u4 u5 u9 u0 u2 u3 u7 k2 x8 ezr erz az q3 q9 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g17 _k68 11 u4 u5 u9 u0 u2 u3 u7 k2 ezr erz az q3 q9 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 12 u4 u5 u9 u2 u3 k2 k1 x6 un ez ezr q3 q9 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 13 u4 u5 u9 u0 u2 u7 k2 k1 ut ez erz q3 q9 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 14 u4 u5 u9 u1 u2 k2 k1 x6 un ez ezr erz q3 q9 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k68 15 u4 u5 u9 u2 u3 u7 k2 ut ez erz q3 q9 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k69 0 u4 u5 u9 u1 u6 k2 k1 x6 un ez ezr q3 q9 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g17 _k69 1 u4 u5 u9 u1 u2 k2 k1 x6 un ez ezr q3 q9 q4 q8 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,auxSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9⟩|⟨q4,y1,y9⟩|⟨q4,y1⟩
   ·rcases h.fix with q0|⟨q0,q7,y5⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with q6|q6
     ·exact False.elim (FQ.f6 _k61 0 u2 ez kwz q3 q6)
     ·rcases h.neg hz with q5|⟨q5,y4⟩
      ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
       ·rcases h.zeros60 with ⟨y3,o8⟩|⟨y3,o8⟩|⟨y3,o8,t4,t7⟩|⟨y3,o8,t4,t7⟩|⟨y3,o8,t4,t7⟩|⟨y3,o8,t4,t7⟩|⟨y3,o8,t4,t7⟩
        ·exact False.elim (FQ.f1 _k58 1 q0 y3)
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o1|o1
         ·rcases step53 r (128) with o3|o3
          ·exact FQ.g16 _k64 2 u4 u5 h.q.hK k2 x9 ut q3 q9 y1 y9 q0 q6 q5 q1 o3
          ·exact FQ.g18 _k71 0 u4 u5 u6 k2 x9 ut ay ez q9 q4 y1 y9 q0 q1 o8 o1 o3
         ·rcases step53 w (0) with o3|o3
          ·exact FQ.g16 _k64 3 u4 u5 u0 u6 k2 x9 ut q9 q4 y1 y9 q0 q6 q1 o3
          ·exact FQ.g16 _k64 4 u4 u5 u1 u2 k4 k5 k2 x9 ut ez q3 q9 y1 y9 q0 o3
        ·exact FQ.g17 _k69 2 u4 u5 u1 u2 k4 k5 k2 x8 ut ez q3 q9 y1 y9 q0 o8 t4
        ·exact FQ.g17 _k69 3 u4 u5 u1 k4 k5 k2 ut ez q3 q9 y1 y9 q0 q1 o8 t4 t7
        ·exact FQ.g17 _k69 2 u4 u5 u1 u2 k4 k5 k2 x8 ut ez q3 q9 y1 y9 q0 o8 t4
        ·exact FQ.g17 _k69 4 u4 u5 u1 k4 k5 k2 ut ez q3 q9 y1 y9 q0 q1 o8 t4 t7
        ·exact FQ.g17 _k69 5 u4 u5 u6 u2 k4 k5 k2 ut ez q3 q9 y1 y9 q0 o8 t4 t7
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact FQ.g16 _k64 5 u4 u5 u6 k2 x9 x6 q3 q9 y1 y9 q5 q1 w8 w0 ve
      ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
       ·exact FQ.g16 _k64 6 u4 u5 u6 k2 x9 ut kwz q9 q4 y1 y9 q0 q6 q5 q1
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q1
        exact FQ.g16 _k64 7 u4 u5 u6 k2 x9 x6 kz q3 q9 y1 y9 y4 q1 w0 ve
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 0 q0 q6)
     ·rcases h.uCases with q5|⟨q5,y4,o0,o7,t8⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
       ·exact False.elim (FQ.f6 _k61 0 u2 ez kwz q3 q1)
       ·rcases splitGap53 h.modT (by decide) (0) with y3|y3
        ·exact False.elim (FQ.f2 _k59 0 q0 q5 y3)
        ·exact FQ.g16 _k64 8 u4 u5 u1 u6 k4 k5 k2 x9 q9 q4 y1 y9 q7 q5 q1 y3
      ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
       ·exact False.elim (FQ.f6 _k61 0 u2 ez kwz q3 q1)
       ·rcases step53 T (10) with y3|y3
        ·exact FQ.g17 _k69 6 u4 u5 u1 u6 k2 uk q3 q9 y1 y9 q7 q2 q5 o0 q1 y3
        ·rcases splitGap53 h.modT (by decide) (2) with o1|o1
         ·exact False.elim (FQ.f2 _k59 1 um y3 o1)
         ·exact FQ.g16 _k64 9 u4 u5 u1 u6 k2 x9 um uk q9 q4 y1 y9 q7 q1 o1
   ·exact FQ.g16 _k64 10 u4 u5 u9 u6 x9 um ut uv uk ez kwz q3 q9 y1 y9
   ·exact FQ.g16 _k64 11 u4 u5 u9 u6 k2 x9 um ut uv uk ez kwz q9 q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,t3⟩|⟨q3,q9,t3⟩|⟨q3,q9⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k71 1 u5 u9 u1 u6 u3 h.q.hK k2 x9 x8 ut uv av cm hg q9 q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g18 _k71 2 u5 u9 u1 u6 u2 k4 k5 k2 x9 x6 un av cm hg q3 q9 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g17 _k69 7 u5 u1 k4 k5 k2 x9 x6 ut uv cm hg ie q3 q9 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k69 8 u5 u9 u1 u3 k4 k5 k2 x9 x6 ut uv q3 q9 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k69 9 u5 u9 u1 u3 k4 k5 k2 x9 x6 ut uv q3 q9 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g17 _k69 10 u5 u9 u1 k4 k5 k2 x9 x6 ut uv ie q3 q9 q4 q6 q2 o0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g18 _k71 3 u5 u1 u6 u2 h.q.ha k4 k5 k2 x9 x6 av cm hg q3 q9 q4 q0 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k58 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k71 4 u5 u9 u1 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q9 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k71 5 u5 u9 u1 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q9 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g18 _k71 6 u5 u9 u1 u6 u2 h.q.ha k4 k5 k2 x9 x6 av q3 q9 q4 q6 q2 o0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f3 _k60 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g17 _k69 11 u9 u1 u6 u3 k4 k5 k2 x9 ut uv cm gr her q3 t3 y1 y5
    ·exact False.elim (FQ.f3 _k60 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k60 3 q4 q0)
    ·exact FQ.g18 _k71 7 u5 u9 u1 u6 u3 k2 x8 ut uv av cm gr her hw t3 q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g18 _k71 8 u5 u9 u1 u6 u3 k2 x8 ut uv av cm gr her hw q3 t3 y1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g18 _k71 9 u5 u9 u1 u6 u3 k2 x8 ut uv av cm gr her hw q3 q9 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     exact FQ.g19 _k74 0 u4 u1 u6 u2 u8 k4 k5 k2 x9 x6 av hg hk hL hX wax1 q4 q6 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact FQ.g18 _k71 10 u4 u1 u3 k4 k5 k2 x9 x6 ut uv hg hk hL hX wax1 q4 q5 y4
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k59 2 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g19 _k74 1 u4 u1 u6 u2 u8 k4 k5 k2 x9 x6 av hg hk wax1 wax2 wax3 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g18 _k71 11 u4 u1 u3 k4 k5 k2 x9 x6 ut uv hg hk wax1 wax2 wax3 q4 q5 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k59 3 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g19 _k74 2 u4 u1 u6 u2 u8 k4 k5 k2 x9 x6 av hg hk wax1 wax2 wax3 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (127) with q1|q1
      ·exact FQ.g18 _k71 12 u4 u1 u3 k4 k5 k2 x9 ut uv hk y0 wax1 wax2 wax3 q4 q0 o7 q1
      ·exact FQ.g17 _k69 12 u4 u1 u6 k4 k5 k2 x9 x6 ut uv hk y0 wax1 wax2 wax3 o7 q1
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k59 4 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g19 _k74 3 u4 u1 u6 u2 u8 k4 k5 k2 x9 x6 av ue hg hs lmu xmu wax2 q4 y6
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
     ·rcases nearDiv53 nuq with q1|⟨q1,o2⟩
      ·exact FQ.g18 _k71 13 u4 u1 u3 k4 k5 k2 x9 um ut hk y0 wax0 wax1 wax2 q4 y6 q5 q1
      ·have y3:=q1
       have o8:=o2
       rcases step53 w (0) with o1|o1
       ·exact FQ.g19 _k74 4 u4 u6 k2 x9 x6 h.oddLimit un ue yn hk y0 wax0 wax1 wax2 y6 q5 o1
       ·rcases h.uCases with o3|⟨o3,w9,w7,m5,m0⟩
        ·exact FQ.g17 _k69 13 u4 u1 u2 k4 k5 k2 x9 x6 re hs y0 wax0 wax1 wax2 y6 o1 o3
        ·exact FQ.g17 _k69 14 u4 u1 u6 k2 x9 uk ur hk y0 wax0 wax1 wax2 y6 q5 o3 w9
     ·have vr:=hv q5
      rcases nearDiv53 nuq with q1|⟨q1,o2⟩
      ·exact FQ.g18 _k71 14 u4 u1 u3 k4 k5 k2 x9 x6 hk y0 wax0 wax1 wax2 q4 y6 q5 t6 q1
      ·have y3:=q1
       have o8:=o2
       rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
       ·exact False.elim (FQ.f2 _k59 5 u1 vr o1)
       ·exact FQ.g17 _k69 15 u4 u1 u6 k4 k5 k2 x9 x6 hk y0 wax0 wax1 wax2 y6 q5 t6 o1
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g20 _k75 0 u1 u6 u2 u8 k4 k5 k2 x9 x6 av cm hk hX lmu2 xmu2 y0 y2 y q4 q0
    ·exact FQ.g20 _k75 1 u1 u6 u2 u8 k4 k5 k2 x9 x6 av cm hk lmu2 xmu2 xmu y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q6|q6
     ·exact FQ.g20 _k75 2 u1 u6 u2 u8 k4 k5 k2 x9 x6 av cm hs xmu2 lmu xmu y0 y2 y q4 q6
     ·exact FQ.g19 _k74 5 u1 u3 k4 k5 k2 x9 x6 ut uv cm hk lmu2 xmu2 y0 y2 y q4 q0 q6
    ·rcases nu with q6|q6
     ·exact FQ.g20 _k75 3 u1 u6 u2 u8 k4 k5 k2 x9 x6 av ue cm hs lmu xmu y0 y2 y q7 q6
     ·rcases h.bucket hg with q5|⟨q5,y4⟩|⟨q5,y4⟩|⟨q5,y4⟩
      ·exact False.elim (FQ.f1 _k58 2 y0 q5)
      ·exact FQ.g19 _k74 6 u1 u6 k4 k5 k2 x9 ut uv ue hk rv xmu2 y0 y2 y q0 q7 q6 y4
      ·rcases h.vCases with q1|⟨q1,o2,m2,w8,w3,w0⟩
       ·rcases nearDiv53 nuq with y3|⟨y3,o8⟩
        ·exact FQ.g19 _k74 7 u1 u3 k4 k5 k2 x9 um ut hk xmu2 y2 y q0 q7 q6 q5 y4 q1 y3
        ·rcases step53 w (0) with o1|o1
         ·exact FQ.g21 _k76 0 u6 k2 x9 x6 h.oddLimit un ue yn hk xmu y2 y q7 q5 y4 q1 y3 o8 o1
         ·rcases h.uCases with o3|⟨o3,w9,w7,m5,m0⟩
          ·exact FQ.g19 _k74 8 u1 u2 k4 k5 k2 x9 x6 re hs xmu y2 y q7 q5 y4 y3 o8 o1 o3
          ·exact FQ.g19 _k74 9 u1 u6 k2 x9 uk ur hk xmu y2 y q7 q5 y4 q1 y3 o8 o3 w9
       ·have vr:=hv q1
        rcases nearDiv53 nuq with y3|⟨y3,o8⟩
        ·exact FQ.g19 _k74 10 u1 u3 k4 k5 k2 x9 x6 hk xmu2 y2 y q0 q7 q6 q5 y4 q1 w0 y3
        ·rcases splitGap53 h.q.hp (by decide) (0) with o1|o1
         ·exact False.elim (FQ.f2 _k59 5 u1 vr o1)
         ·exact FQ.g19 _k74 11 u1 u6 k4 k5 k2 x9 x6 hk xmu y2 y q7 q5 y4 q1 w0 y3 o8 o1
      ·exact FQ.g19 _k74 12 u1 u6 k4 k5 k2 x9 ut uv ue cm hk rv xmu2 y2 y q0 q7 q6 y4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have u9:=h.q.hX;have k2:=h.cz;have k4:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,auxSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k62 3 u2 u3 u8 k4 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k62 4 u2 u3 u8 k4 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·exact FQ.g18 _k71 15 u4 u9 u1 u2 k4 k2 x9 x6 ut av hg la hw high.eq wax0 wax1 wax2 y9
   ·rcases fee73 with ⟨q4,y1⟩
    ·exact FQ.g18 _k72 0 u4 u5 u9 u1 u6 u2 k4 k2 x9 x6 ut av hg la high.eq wax0 wax1 y1
   ·rcases fee73 with ⟨q4,y1,y9,y8⟩
    ·exact FQ.g18 _k72 1 u4 u1 u6 u2 k4 k2 x9 x6 ut av hg la high.eq wax0 wax1 wax2 wax3 y8
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·rcases step53 r (358) with q0|q0
     ·rcases splitGap53 h.q.hp (by decide) (178) with q6|q6
      ·exact False.elim (FQ.f9 _k63 0 u1 u2 u3 u8 k4 h.so hg high.eq wax0 q6)
      ·exact False.elim (FQ.f9 _k63 1 u2 u8 k4 h.so hg ie high.eq wax0 q0 q6)
     ·rcases h.uCases with q6|⟨q6,q2,y6,t1,t9⟩
      ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
       ·exact FQ.g17 _k70 0 u4 u5 u1 u6 k4 h.so k2 x9 x6 y0 wax0 wax1 wax2 y9 q0 q6 q5
       ·rcases splitGap53 h.q.hp (by decide) (179) with q1|q1
        ·exact False.elim (FQ.f6 _k61 1 u1 hg high.eq wax0 y4 o7 q1)
        ·exact FQ.g18 _k72 2 u4 u5 u6 k2 x6 x8 ie high.eq y0 wax0 wax1 wax2 y9 q6 q5 y4 q1
      ·exact FQ.g18 _k72 3 u4 u5 u1 u6 k4 h.so k2 x9 um uv hg high.eq wax0 wax1 wax2 y9 q2 y6
   ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k58 0 q4 q0)
     ·rcases fee73 with ⟨q6,q2,y6,_⟩
      ·exact FQ.g18 _k72 4 u4 u9 u1 u3 k2 x8 uv av lm high.eq high.w2 y0 wax0 wax1 wax2 q7 y6
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases step53 p (1653) with q6|q6
      ·exact FQ.g18 _k72 5 u4 u9 u1 u2 u3 k2 ut high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5 q6
      ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
       ·rcases step53 k (426) with q1|q1
        ·exact FQ.g18 _k72 6 u4 u9 u8 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 y9 y5 q6 q5 q1
        ·exact FQ.g18 _k72 7 u4 u9 u1 u8 k2 ut high.eq y0 wax0 wax1 wax2 q4 y9 y8 y5 q5 q1
       ·exact FQ.g18 _k72 8 u4 u9 u1 u3 k2 x6 high.eq high.w2 y0 wax0 wax1 wax2 y8 y5 q5 y4 t6
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·exact FQ.g18 _k72 9 u4 u9 u1 u8 k2 ut lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5 q6
      ·exact False.elim (FQ.f6 _k61 2 u1 u6 high.w2 y9 q6 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k72 10 u4 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g18 _k72 10 u4 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 wax1 wax2 q4 y1 y8 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k58 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g18 _k72 11 u4 u5 u9 u1 u3 k2 x8 uv av lm high.eq high.w2 y0 wax0 y7 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k72 12 u4 u5 u9 u1 u2 u3 k2 ut high.eq high.w2 y0 wax0 y7 q4 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k72 13 u4 u5 u9 u1 k2 ut ie lm high.eq high.w2 high.w5 y0 wax0 y7 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k72 14 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax0 y7 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k72 15 u4 u5 u9 u1 u2 k2 ut ie lm high.eq y0 wax0 y7 q4 y1 y8 q7
    ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k58 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g18 _k73 0 u4 u5 u9 u1 u3 k2 x8 uv av lm high.eq high.w2 y0 wax1 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k73 1 u4 u5 u9 u1 u2 u3 k2 ut high.eq high.w2 y0 wax1 ge8 q4 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k73 2 u4 u5 u9 u1 k2 ut ie lm high.eq high.w2 high.w5 y0 wax1 ge8 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k73 3 u4 u5 u9 u2 u3 k2 ut ie lm high.eq y0 wax1 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g18 _k73 4 u4 u5 u9 u1 u2 k2 ut ie lm high.eq y0 wax1 ge8 q4 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k73 5 u5 u9 u1 u6 k4 k2 x9 x6 un av lm la high.eq high.w2 y0 o5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k73 6 u5 u9 u1 u6 k4 k2 x9 x6 un av lm la high.eq high.w2 y0 o5 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact FQ.g18 _k73 7 u5 u9 u1 u6 k4 k2 x9 x6 un av lm la high.eq high.w2 y0 o5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x302
section ProofsLocalPay71PriceProofG25663x181
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F639_4
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ia:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6))) (m 15 (s z1 v6))) (m 42 v0)
def ib:=m 4 (a (s v3 v4) v7)
def ic:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v14) v6)) (m 42 v0)) (k 16)) (m 15 v14)
def ie:=a (a (a (a (a (a (a (m 28550210993 (s v0 v1)) (m 25272818561 v1)) (m (-29999997000) v2)) (m 5188437758 v3)) (m 19191057578 (s v4 v5))) (m (-24379479336) v6)) (m (-4150579741) (s v7 v5))) (m 519705433 v8)
def ig:=s (m 8 v3) (m 4 v7)
def ih:=a (a ia (k 21)) (m 15 v14)
def ii:=a (a ia (k 31)) (m 15 v14)
def ij:=m 2 (k 1024)
def ik:=m 20 (a (a (s (a (a (s (n v14) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def il:=m 20 (a (s (a (a (s (m (-4) v14) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def im:=m 6 (k 1024)
def io:=m 4 (a (s v4 v7) v5)
def ip:=s (s (s (a (m 5 (a (a ig v15) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v15)
def iq:=m 3 (k 1024)
def ir:=s (a (a (s (m 2 v4) v7) z1) v6) v15
def it:=m 20 (a (s (a (s (m 3 v4) (m 2 v14)) (m 2 (s z1 v6))) v6) z1)
def iu:=m 4 (a (s v0 v1) v2)
def iv:=m (-2) (k 1024)
def iw:=s (a (m 3 v6) v2) (m 2 v0)
def ix:=m 20 (s (a (a v14 (m 3 (s z1 v6))) v6) (m 4 v7))
def iy:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iz:=m (-6) (k 1024)
def iA:=s v10 (m 2 v5)
def iB:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iC:=m 4 (k 1024)
def iD:=a z0 z1
def iE:=m 2 v11
def fU:=L (k 2) v0
def eT:=L v0 z0
def gJ:=L ij v0
def hh:=E v0 (k 1024)
def fc:=L (k 1024) v0
def ff:=L (m 4 v0) v1
def hB:=L v1 (k 1024)
def hK:=L v1 ij
def hU:=L v1 iq
def cT:=L v0 z1
def gn:=L (k 2) v1
def go:=L (s v1 v0) (m 2 z0)
def l:=L z0 v0
def gu:=L v1 (k 1379)
def gy:=L (m 4 (a (k 344) z1)) (s v1 (m 2 v0))
def gz:=L (a (s v0 (m 2 v1)) z1) v2
def gB:=L v2 (s v0 (m 2 v1))
def gD:=L ij iu
def gE:=L iu (k 1024)
def fZ:=E iu ij
def g0:=L iq iu
def gN:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def bM:=L v1 z0
def gU:=L iD v2
def g8:=L v1 v2
def h2:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def dV:=L v3 z0
def cj:=L iD v1
def be:=L z0 v1
def dj:=L (a v2 v1) z1
def cy:=L z0 v3
def hi:=L (k 1024) v4
def hj:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hk:=L (s v5 v0) (m 2 (k 340))
def hl:=L (k 1024) v3
def hm:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hn:=L (k 3) v5
def ho:=L (s v4 v0) (m 2 (k 341))
def hp:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hq:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hr:=E v4 z1
def hs:=E v5 z1
def ht:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def hu:=E v5 (s (a (m 2 v2) v3) v1)
def hv:=E v2 (k 1024)
def hw:=E (m 4 (a (s v6 v1) v5)) im
def gd:=L v6 (k 853)
def hx:=L v4 z0
def fd:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def fe:=L (s (m 2 v5) (m 2 v2)) v6
def fg:=L v5 (a v7 v2)
def hy:=E io (k 1024)
def fh:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def hz:=E io ij
def hA:=L iq io
def fi:=L (a v1 v0) z1
def h:=L z0 v2
def gf:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def gg:=L (k 1024) v6
def gh:=L (a v7 z1) v5
def gi:=E v5 (s (a (m 2 v6) v2) v7)
def hC:=E io (m 0 (k 1024))
def hD:=E io (m 1 (k 1024))
def gj:=L (a (a (s (s (s (m 8 v1) (m 4 v2)) (k 34)) (m 31 v3)) v4) v0) v5
def hE:=G (m 2 (s (m 3 v6) (m 2 v7))) (a (m 3 (s v4 v3)) v0)
def hF:=E v2 (s (a (m 2 v7) v4) v6)
def hG:=L (m 5 v2) (a (a (s (a (m 4 v7) (m 4 v6)) (m 2 v0)) (m 5 v3)) (k 2))
def hH:=E v7 (k 1024)
def hI:=E (m 4 (a (s v1 v6) v2)) im
def hJ:=L v5 (k 1310)
def hL:=L (a v1 v0) v2
def hM:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def hN:=E v6 (s (a (m 2 v4) v5) v3)
def hO:=E v4 (k 1024)
def hP:=E (m 4 (a (s v7 v3) v6)) im
def hQ:=L v7 (k 852)
def hR:=E v2 (s (a (m 2 v6) v4) v7)
def hS:=L (m 5 v2) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v0)) (m 5 v3)) (k 2))
def gk:=E v6 (k 1024)
def hT:=E (m 4 (a (s v1 v7) v2)) im
def hV:=L (a (k 852) z1) v1
def hW:=L v5 (k 1307)
def hX:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def hY:=E v5 (s (a (m 2 v1) v2) v0)
def hZ:=E v1 (k 1024)
def i0:=E (m 4 (a (s v6 v0) v5)) im
def i1:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gl:=L v7 z0
def i2:=L (a v2 v0) v4
def i3:=E v5 (s (a (m 2 v6) v7) v8)
def i4:=E (m 4 (a (s v9 v8) v5)) im
def i5:=L (s (a (a (s (m 5 (a (a (s (m 8 v9) (m 4 v5)) v7) v4)) (m 4 v10)) (m 10 v3)) (m 48 v2)) (k 28)) v11
def i6:=L (m 2 (a (k 340) z1)) (s v8 v4)
def i7:=L (s v10 (m 2 v3)) (m 4 (k 344))
def i8:=L v11 (k 1307)
def i9:=L v7 z1
def i:=T (a (a (a (a (a ie (m 575060042 v9)) (m 858679538 v10)) (m 100 v11)) (m 1033473666 v12)) (m 1037644935 v13)) z0
def c:=L z0 v8
def gm:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def o:=L z0 v11
def N:=L z0 v9
def V:=L z0 v10
def bl:=L z0 v5
def d8:=L (a v6 v5) (a v4 v0)
def J:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def r:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fV:=E (a (s v3 v4) v7) z0
def f:=L z0 v12
def b6:=L z0 v13
def b9:=L (k 1024) v11
def bO:=L (m 0 (k 1024)) v13
def j:=L (n (k 1024)) v12
def d:=L (m 2 v5) v10
def bo:=L (a v2 v5) z1
def cO:=L v5 (a v3 v0)
def b1:=L (a (a v6 v0) v2) z1
def eU:=L (m 2 v2) (a v3 v0)
def eV:=L z0 (a (a v3 v7) v0)
def fW:=L ib (n (k 1024))
def gp:=L iv v13
def gq:=L ib iv
def gr:=L (a iz (m 1 ib)) v13
def ba:=L z0 v6
def z:=L z0 v4
def d9:=L (a (a (s (s ig (k 34)) (m 31 v0)) v14) v6) v9
def gs:=L (a v2 (m 3 v5)) v14
def fX:=L (m 2 v5) (a v4 v0)
def t:=E ib (k 1024)
def bX:=L (s (a (a (s (m 5 (a (a ig v14) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def I:=L (m (-3) (k 1024)) v13
def ce:=L (s (m 2 v7) (m 2 v0)) v14
def bD:=L v7 (a v4 v0)
def gv:=L iA (m 4 (k 514))
def gw:=L z0 v14
def gx:=L (m 4 (a (k 514) z1)) iA
def bE:=L (s (a (s (m 5 (a (a ig v14) v6)) (m 40 v4)) (m 10 v14)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def e:=L v6 z1
def b2:=L v14 (a (a (m 2 v4) v0) z1)
def dG:=L v3 (s v14 (m 2 v7))
def q:=L v10 z0
def cP:=L (a v4 (m 2 v7)) (m 2 v14)
def dH:=L (s ic (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bG:=L v14 z1
def dI:=L z0 (a ih iB)
def dJ:=L z0 (a ih ix)
def cu:=L z0 (a ih iy)
def M:=L (a v0 v2) z1
def cv:=L z0 (a ih it)
def eW:=L z0 (a (m 6 ih) ik)
def eX:=L z0 (a (m 12 ih) il)
def bP:=L (s ic (m 20 (s (a v14 (k 3)) (m 4 v7)))) (m 2 v9)
def eY:=L z0 (a ii iB)
def cf:=L v6 z0
def eZ:=L z0 (a ii iy)
def f0:=L z0 (a ii it)
def f1:=L z0 (a (m 6 ii) ik)
def f2:=L z0 (a (m 12 ii) il)
def gA:=L v14 (m 2 v4)
def dK:=L (s ic (m 20 (a (s (m 3 v4) (m 2 v14)) (k 3)))) (m 2 v9)
def bQ:=L (s ic (m 10 (a (s (s (m 7 v14) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cg:=L v6 v4
def gC:=L z0 (a ii ix)
def bR:=L (s ic (m 20 (a (s (s (m 3 v14) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def bS:=E ib ij
def bv:=L iz v13
def bY:=L iq ib
def g:=T (a (a (a (a (a (a (a ie (m 5000 v6)) (m 575060042 v9)) (m 858679538 v10)) (m (-10359758275) v11)) (m 100 v12)) (m 1033473666 v13)) (m 1037644935 v14)) z0
def dL:=L v7 v4
def W:=L (n (k 1024)) v13
def bT:=L (s v11 (k 1024)) v8
def da:=L (s iE v0) v4
def fY:=L (a iz (m 1 ib)) v14
def b5:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bg:=L iz v14
def dM:=L ij v11
def bH:=E v8 v11
def db:=E v11 iq
def dc:=L iE (m 3 v8)
def f3:=L iC v11
def f4:=L iC v8
def dN:=L v11 v4
def dO:=L (a (k 1024) v6) v4
def f5:=E v3 (s v4 v7)
def b0:=E v11 (k 1024)
def dd:=L iC v13
def cQ:=L im v14
def bd:=L v2 z0
def bI:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gF:=L iD v7
def bp:=L v5 z0
def gG:=L z1 v5
def f6:=L (k 2) v10
def dP:=E v2 z1
def gH:=L (m 2 iD) (s v4 v6)
def bw:=L z0 v15
def b7:=L (a v2 (m 3 v5)) v15
def gI:=L ib z0
def de:=L (a iE v15) (a v7 v4)
def bJ:=L (a (a (s (s ig (k 34)) (m 31 v0)) v15) v6) v9
def gK:=L (m 5 (k 1024)) ib
def cR:=L (m 7 (k 1024)) ib
def bK:=L (a v0 v2) v6
def df:=L (s (m 4 v11) (m 2 (a v4 v0))) v15
def gL:=L v15 (k 1024)
def dg:=L (m (-4) (k 1024)) v14
def dQ:=L ij v13
def gM:=L v15 ij
def cS:=L (m 0 (k 1024)) v14
def g1:=L v15 (s (m 4 v11) (k 1024))
def g2:=L (m 2 v2) v4
def gO:=L (s v15 (k 1024)) v13
def gP:=L (a iv (m 2 v15)) v14
def bZ:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v15) v0)
def gQ:=L (a v4 z1) v7
def D:=E v7 (s (a iE v15) v4)
def f7:=E ib iq
def gR:=L (s v4 v6) (m 2 (k 460))
def gS:=L (m 2 (a (k 460) z1)) (s v4 v6)
def f8:=L v5 z1
def g3:=L (k 3) v15
def gT:=E ib iC
def bB:=L iv v14
def g4:=E ib (m 5 (k 1024))
def bb:=G (m 2 (s (m 3 v4) iE)) (a (m 3 (s v15 v0)) v6)
def bh:=E ib im
def bx:=L (s (a (a (s (m 5 (a (a ig v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bi:=L (m (-3) (k 1024)) v14
def bN:=L (m 2 (a (k 340) z1)) (s v4 v6)
def f9:=L iA (m 4 (k 344))
def dR:=L iD v0
def gV:=L (a z1 z1) v15
def gW:=L v9 (k 1310)
def dh:=L (a (k 852) z1) v3
def bL:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def g5:=L iA (m 4 (k 342))
def g6:=L v3 (k 853)
def dS:=L (a (k 853) z1) v3
def g7:=L (a (k 1310) z1) v9
def gX:=L (a (k 1379) z1) v10
def g9:=L (a (k 1307) z1) v9
def fa:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def gY:=L (m 2 (a (k 341) z1)) (s v4 v6)
def ch:=L iw ir
def ca:=L (s ip (m 20 ir)) (m 2 v9)
def gZ:=L v15 z0
def fb:=L z0 (s (a (s (m 2 v4) v7) v6) v15)
def h0:=L v9 (k 3358)
def ga:=L iD v15
def h1:=L (a (k 3358) z1) v9
def gb:=E v15 z1
def dT:=L (s ip (m 20 iw)) (m 2 v9)
def cw:=L ir z0
def cx:=L (s (s (a (m 5 (a (a ig v15) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dU:=L (m 8 (k 1024)) ib
def bU:=E v11 ij
def h3:=L ib (m 9 (k 1024))
def h4:=E ib (m 10 (k 1024))
def ci:=L (m 11 (k 1024)) ib
def h5:=L v9 (k 1653)
def h6:=L (a (k 1653) z1) v9
def h7:=L v3 (k 1450)
def h8:=L (a (k 1450) z1) v3
def h9:=L (k 2) iw
def ha:=L ib (m 15 (k 1024))
def hb:=E ib (m 16 (k 1024))
def hc:=L (m 17 (k 1024)) ib
def di:=L (m 4 (s (s (a v15 iE) v7) v4)) v16
def hd:=L v16 (k 1024)
def he:=L v16 ij
def hf:=L v16 iq
def gc:=L (s v16 (k 1024)) v13
def hg:=L (a iv (m 2 v16)) v14
def w:Int:=200
def x:Int:=2066947332
def y:Int:=2075289870
def A:Int:=1039410866
def B:Int:=6554784864
def U:Int:=575060042
def b3:Int:=13323118761
def b4:Int:=15040477837
def b8:=-8344819299
def bc:Int:=100
def bf:Int:=858679538
def bj:Int:=1033473666
def bk:Int:=1150120084
def bm:Int:=1037644935
def bn:Int:=519705433
def bq:Int:=1725180126
def br:Int:=6225869610
def bs:Int:=6200841996
def bt:Int:=1717359076
def bu:Int:=9536720900
def bz:Int:=30080955674
def bA:Int:=3118232598
def bC:Int:=5750600420
def bF:Int:=19664354592
def bV:Int:=18579754834
def bW:Int:=287530021
def cb:Int:=2576038614
def cc:Int:=3100420998
def cd:Int:=3112934805
def ck:Int:=12401683992
def cl:Int:=12451739220
def cm:Int:=24379474336
def cn:Int:=3450360252
def co:Int:=39328709184
def cp:Int:=39969356283
def cq:Int:=429339769
def cr:Int:=45121433511
def cs:Int:=5152077228
def ct:Int:=9076741835
def cz:Int:=106264994872
def cA:Int:=111478529004
def cB:Int:=11501200840
def cC:Int:=12893778992
def cD:Int:=16338135303
def cE:Int:=28610162700
def cF:Int:=2883121260
def cG:Int:=32701039928
def cH:Int:=37177374644
def cI:Int:=39698049762
def cJ:Int:=4157643464
def cK:Int:=4224854907
def cL:Int:=4600480336
def cM:Int:=6236465196
def cN:Int:=7078553994
def cU:=-10892090202
def cV:Int:=103150231936
def cW:Int:=146276846016
def cX:Int:=2074741844
def cY:Int:=2300240168
def cZ:Int:=2594218879
def d0:Int:=53181637518
def d1:Int:=5964917641
def d2:Int:=683173553
def d3:Int:=73138423008
def d4:Int:=74457307246
def d5:Int:=8267789328
def d6:Int:=8301159480
def d7:Int:=90242867022
def dk:Int:=10304154456
def dl:Int:=10359758275
def dm:Int:=10398930405
def dn:Int:=106584950088
def dp:Int:=131362315018
def dq:Int:=14095419719
def dr:Int:=1559116299
def ds:Int:=17635792769
def dt:Int:=20231107701
def du:Int:=24957309876
def dv:Int:=25034457897
def dw:Int:=30179235838
def dx:Int:=32676270606
def dy:Int:=3277392432
def dz:Int:=35929836258
def dA:Int:=4099041318
def dB:Int:=42471323964
def dC:Int:=44398801096
def dD:Int:=518786954
def dE:Int:=6224225532
def dF:Int:=8625900630
def dW:=-14095419719
def dX:=-25034457897
def dY:=-91793012289
def dZ:Int:=10044271169
def e0:Int:=10334736660
def e1:Int:=10376449350
def e2:Int:=10815375552
def e3:Int:=11424422129
def e4:Int:=11433519526
def e5:Int:=11929835282
def e6:Int:=12906017457
def e7:Int:=137042905992
def e8:Int:=14515585664
def e9:Int:=14623376533
def ea:Int:=146554306371
def eb:Int:=15565313274
def ec:Int:=164386599
def ed:Int:=165445256207
def ee:Int:=17251801260
def ef:Int:=17350081424
def eg:Int:=18153483670
def eh:Int:=204377303174
def ei:Int:=20777653435
def ej:Int:=215579017548
def ek:Int:=22230602024
def el:Int:=22472909141
def em:Int:=22736420652
def en:Int:=22828188570
def eo:Int:=240260105
def ep:Int:=24879917457
def er:Int:=24896902128
def es:Int:=250082620068
def et:Int:=259393477
def eu:Int:=26219139456
def ev:Int:=2867479160
def ew:Int:=3113005833
def ey:Int:=32531116196
def ez:Int:=32773924320
def eA:Int:=34601882684
def eB:Int:=35271585538
def eC:Int:=4133894664
def eD:Int:=417101304
def eE:Int:=45815578434
def eF:Int:=48691994708
def eG:Int:=5197054330
def eH:Int:=55739264502
def eI:Int:=5685975842
def eJ:Int:=66615593805
def eK:Int:=7176834158
def eL:Int:=720780315
def eM:Int:=72102633504
def eN:Int:=75202389185
def eO:Int:=77362673952
def eP:Int:=8625868630
def eQ:Int:=87652128640
def eR:Int:=92701033928
def eS:Int:=9536752900
def fj:=-101088369971
def fk:=-1039410866
def fl:=-208620482475
def fm:=-41724096495
def fo:=-50068915794
def fp:=-519705433
def fq:=-8329177199
def fr:=-9290217619
def fs:Int:=103347366600
def ft:Int:=103764493500
def fu:Int:=106981997080
def fv:Int:=1142024216600
def fw:Int:=119999988000
def fx:Int:=120323822696
def fy:Int:=124729303920
def fz:Int:=1466720611380
def fA:Int:=1588089629510
def fB:Int:=163869621600
def fC:Int:=179649181290
def fD:Int:=179999982000
def fE:Int:=204077816708
def fF:Int:=206083089120
def fG:Int:=2229570580080
def fH:Int:=236358937735
def fI:Int:=239999976000
def fJ:Int:=248033679840
def fK:Int:=249034784400
def fL:Int:=2740858119840
def fM:Int:=327739243200
def fN:Int:=353927699700
def fO:Int:=4311580350960
def fP:Int:=546421232225
def fQ:Int:=715334679770
def fR:Int:=786574183680
def fS:Int:=849426479280
def fT:Int:=928987741700
@[reducible] def c0:List FQ.C:=[p [fU,eT] [1,1],p [eT,fU] [1,1],p [gJ,hh] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fc,ff,hB] [4,1,1],p [fc,ff,hK] [4,1,1],p [fc,ff,hU] [4,1,1],p [cT,gn,go] [1,1,1],p [l,gu,gy] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gz,gB] [1,1],p [gD,gE] [1,1],p [fZ,g0] [1,1],p [g0,fZ] [1,1],p [cT,gN,bM,gU] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [cT,g8,h2,dV,cj] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [cT,be,dj,cy,hi,hj,hk] [5,3,3,3,4,1,6],p [cT,be,dj,hl,hm,hn,ho] [5,3,3,4,1,3,6],p [cT,be,hp,hq,hr,hs] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [l,ht,hu,hv,hw,gd,hx] [4,4,12,8,-3,12,12]]
@[reducible] def c6:List FQ.C:=[p [l,be,dj,cy,fd,fe,fg,hy,fh] [1,51,43,2,2,1,4,-1,1],p [l,be,dj,cy,fd,fe,fg,hz,fh] [1,51,43,2,2,1,4,-1,1],p [l,be,dj,cy,fd,fe,fg,hA,fh] [1,51,43,2,2,1,4,1,1],p [l,fi,h,cy,gf,gg,gh,gi,hC] [14,6,1,2,2,2,5,-1,1],p [l,fi,h,cy,gf,gg,gh,gi,hD] [14,6,1,2,2,2,5,-1,1],p [l,gj,hE,hF,hG,hH,hI,hJ,dV] [16,3,1,6,6,32,-6,3,126],p [l,fi,hL,hM,hN,hO,hP,hQ] [12,8,4,4,12,8,-3,12],p [l,gj,hR,hS,gk,hT,hV,hW,dV] [20,4,4,8,40,-7,4,4,164],p [hX,hY,hZ,i0,i1,gl,dV,gd] [12,36,24,-9,4,4,28,36]]
@[reducible] def c7:List FQ.C:=[p [l,g8,cy,i2,i3,gk,i4,i5,i6,i7,cj,i8,i9] [105,153,2,105,60,120,-10,1,bc,4,153,1,55]]
@[reducible] def c8:List FQ.C:=[p [i,c,l,gm,b,o,N,V,bl,d8,J,r,fV,f,b6] [1,bn,6554320226,3200,dy,bc,U,bf,5661003401,9379480836,5661000201,9338998299,-5188424958,bj,bm],p [i,c,l,gm,b,N,V,bl,d8,J,r,fV,f,b9,bO] [1,bn,6554320226,3200,dy,U,bf,5661003401,9379480836,5661000201,9338998299,-5188424958,bj,bc,bm],p [i,c,j,l,b,o,N,d,bo,cO,b1,eU,eV,fW,gp] [2,A,x,50545605122,B,w,bk,bt,9059146792,17587090730,48758958672,1090944268,bz,9595528789,y],p [i,c,j,l,b,N,d,bo,cO,b1,eU,eV,fW,b9,bO] [2,A,x,50545605122,B,bk,bt,9059146792,17587090730,48758958672,1090944268,bz,9595528789,w,y],p [i,c,j,l,b,o,N,d,bo,cO,b1,eU,eV,gq,gr] [2,A,x,50545605122,B,w,bk,bt,9059146792,17587090730,48758958672,1090944268,bz,7520238919,y]]
@[reducible] def c9:List FQ.C:=[p [i,c,j,ba,h,z,o,d9,gs,fX,J,r,t,bX,I,bM] [2,A,x,13512109443,61674663070,10018478782,w,eL,ev,2276756215,6315804037,53087784918,fq,cq,y,B],p [i,c,j,h,z,b,o,J,r,ce,bD,t,bX,I,gv,cj] [2,A,x,26016722504,6406756157,24620945980,w,12172998677,30835359575,bC,45348679623,dW,bk,y,cF,18066161116],p [i,c,j,h,z,gw,b,o,d9,b1,J,r,bD,t,I,gx] [2,A,x,17630121688,12157356577,bk,B,w,bk,17587561488,b3,16698158339,15781317667,-4894459047,y,bt],p [i,c,j,h,z,b,d9,b1,J,r,ce,bD,t,bX,b9,bO] [2,A,x,27504936375,11452218362,B,eL,4278028649,cC,28719671871,ev,18633154727,fq,cq,w,y],p [i,c,j,h,z,b,o,b1,J,r,ce,bD,t,bE,bX,I] [2,A,x,ei,eI,B,w,dZ,cC,el,bC,ep,fr,eo,cq,y],p [i,c,j,h,z,b,b1,J,r,ce,bD,t,bE,bX,b9,bO] [2,A,x,ei,eI,B,dZ,cC,el,bC,ep,fr,eo,cq,w,y],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,t,bE,dG,I] [12,cM,ck,ey,e2,co,1200,ej,dk,dB,e7,cA,fj,cY,es,cl],p [i,c,j,e,l,b,b2,V,bl,b1,J,t,bE,dG,b9,bO] [12,cM,ck,ey,e2,co,ej,dk,dB,e7,cA,fj,cY,es,1200,cl],p [i,c,j,ba,h,z,b,o,d,r,t,q,cP,dH,I,bG] [2,A,x,3511858576,27289839236,24258935554,B,w,b4,49395517038,b8,b3,1893060240,U,y,bu],p [i,c,j,ba,h,z,b,o,b2,d,b1,r,t,q,I,dI] [2,A,x,42712401846,dC,cN,B,w,bC,b4,bu,d0,b8,b3,y,U],p [i,c,j,h,z,b,o,b2,V,bl,J,r,t,I,dJ,cu] [2,A,x,3014320824,7715112360,B,w,15287321320,bt,10721771074,20401363374,11105794038,b8,y,476836045,98223997],p [i,c,j,ba,h,M,z,b,o,d,r,t,q,cP,I,cv] [2,A,x,15923879686,21396399416,bu,9953854204,B,w,b4,dz,b8,b3,dF,y,U],p [i,c,j,ba,h,M,z,b,o,b2,d,r,t,q,I,eW] [6,bA,bs,1766835698,29685595728,cE,eH,bF,600,cB,cr,90537707514,dX,cp,br,bW],p [i,c,j,ba,h,M,z,b,o,b2,d,r,t,q,I,eX] [12,cM,ck,26536073076,105375994816,57220325400,cA,co,1200,cB,d7,fE,fo,79938712566,cl,bW],p [i,c,j,ba,h,M,z,b,b2,d,r,t,q,dH,b9,bO] [2,A,x,7297979056,dC,bu,cN,B,bC,b4,d0,b8,b3,U,w,y],p [i,c,j,ba,z,b,o,d,r,bD,t,q,bP,I,eY,bG] [2,A,x,10538725188,26151995794,B,w,b4,34804067300,10805329258,b8,b3,94653012,y,480407030,7643660660]]
@[reducible] def c10:List FQ.C:=[p [i,c,j,ba,M,z,b,o,b2,d,r,bD,t,q,I,dI] [2,A,x,10976280398,bu,cN,B,w,bC,b4,30982236970,22199400548,b8,b3,y,U],p [i,c,j,z,b,o,b2,V,bl,J,r,t,I,cf,dJ,cu] [2,A,x,9222272772,B,w,15287321320,bt,7707450250,18894202962,11105794038,b8,y,1507160412,476836045,98223997],p [i,c,j,h,M,z,b,o,d,r,t,q,bP,I,cf,cv] [2,A,x,4144598156,3786120480,24330355254,B,w,b4,dw,b8,b3,bW,y,2765571679,bW],p [i,c,j,z,b,o,d,J,r,t,q,bP,I,cf,eZ,bG] [2,A,x,32153254752,B,w,11433596195,3606881642,26393115358,b8,9716237119,94653012,y,3873485712,480407030,7643660660],p [i,c,j,ba,h,M,z,b,o,b2,d,r,t,q,I,dI] [2,A,x,33175680946,dC,bu,cN,B,w,bC,b4,d0,b8,b3,y,U],p [i,c,j,M,z,b,o,b2,d,r,t,q,I,cf,dJ,cu] [50,25985271650,51673683300,188942029620,513969863730,fB,5000,193241003380,376011945925,655528910190,fl,333077969025,51882246750,132150025110,2473799644,11902701406],p [i,c,j,h,M,z,b,o,d,r,t,q,bP,I,cf,f0] [2,A,x,4144598156,3786120480,24330355254,B,w,b4,dw,b8,b3,bW,y,2765571679,bW],p [i,c,j,z,b,o,d,J,r,t,q,bP,I,cf,f1,bG] [26,13512341258,26870315316,389167889976,85212203232,2600,129420469335,66105742546,323894218454,-108482650887,107094801347,1710896186,26978768310,43149208806,960814060,89759447980],p [i,c,j,z,b,o,d,J,r,t,q,bP,I,cf,f2,bG] [14,7275876062,14468631324,215464642664,45883494048,1400,80035173365,25248171494,184751807506,-58413735093,68013659833,1142978114,14527029090,29516435134,240203515,43897484020],p [i,c,j,h,M,z,b,o,b2,d,r,t,q,I,cf,cu] [2,A,x,9895198576,bu,bV,B,w,bC,b4,dw,b8,b3,y,1327921574,U],p [i,c,j,e,l,h,b,o,V,bl,J,r,t,bP,I,gA] [2,A,x,eP,19216281200,e8,B,w,bt,bz,bz,eK,b8,U,y,ee],p [i,c,j,e,l,h,b,b2,V,bl,J,r,t,bP,b9,bO] [2,A,x,eP,1964479940,e8,B,ee,bt,bz,bz,eK,b8,U,w,y],p [i,c,j,h,z,b,o,d,b1,J,r,t,q,cP,dK,I] [2,A,x,ek,eS,B,w,e9,bu,eD,dz,b8,e6,dF,U,y],p [i,c,j,h,z,b,d,b1,J,r,t,q,cP,dK,b9,bO] [2,A,x,ek,eS,B,e9,bu,eD,dz,b8,e6,dF,U,w,y],p [i,c,j,ba,h,z,b,o,d,r,t,q,bQ,I,eY,bG] [2,A,x,25366807456,24450248876,26151995794,B,w,b4,47502456798,b8,b3,47326506,y,527733536,9063455840],p [i,c,j,ba,h,z,b,o,b2,d,b1,r,t,q,I,cu] [2,A,x,8208799326,9895198576,bV,B,w,bC,b4,bu,dw,b8,b3,y,U]]
@[reducible] def c11:List FQ.C:=[p [i,c,j,ba,h,z,b,o,d,b1,r,t,q,bQ,I,cv] [22,e4,em,167929898256,183604989796,eh,eM,2200,ed,eQ,377976397578,dY,ea,bq,en,cL],p [i,c,j,ba,h,z,b,o,b2,d,b1,r,t,q,I,eW] [6,bA,bs,30376998398,29685595728,eH,bF,600,cB,cr,cE,90537707514,dX,cp,br,bW],p [i,c,j,ba,h,b,o,b2,V,bl,b1,J,r,t,I,eX] [12,cM,ck,195234927480,328333052824,co,1200,cB,dk,dB,57220325400,cA,fE,fo,cl,bW],p [i,c,j,z,b,o,cg,d,J,r,t,q,I,gC,eZ,bG] [2,A,x,30646094340,B,w,1507160412,11433596195,3606881642,26393115358,b8,9716237119,y,94653012,480407030,7643660660],p [i,c,j,ba,z,b,o,b2,d,b1,r,t,q,I,dJ,cu] [50,25985271650,51673683300,56792004510,513969863730,fB,5000,193241003380,376011945925,188942029620,655528910190,fl,333077969025,51882246750,2473799644,11902701406],p [i,c,j,ba,h,z,b,o,b2,d,b1,r,t,q,I,eX] [12,cM,ck,83756398476,105375994816,cA,co,1200,cB,d7,57220325400,fE,fo,79938712566,cl,bW],p [i,c,j,h,M,z,b,o,d,r,bD,t,q,bQ,I,f0] [22,e4,em,23049450564,eQ,eh,eM,2200,ed,297698627962,80277769616,dY,ea,bq,en,cL],p [i,c,j,z,b,o,cg,d,J,r,t,q,bQ,I,f1,bG] [50,25985271650,51673683300,736488536130,fB,5000,38232732070,243621221995,132390723930,617609201070,fl,200687245095,1710896186,51882246750,2110934144,221309060640],p [i,c,j,h,M,z,b,o,d,r,bD,t,q,bQ,I,cv] [22,e4,em,23049450564,eQ,eh,eM,2200,ed,297698627962,80277769616,dY,ea,bq,en,cL],p [i,c,j,h,M,z,b,o,b2,d,r,bD,t,q,I,eW] [6,bA,bs,26151924332,cE,eH,bF,600,cB,cr,88770871816,1766835698,dX,cp,br,bW],p [i,c,j,z,b,o,cg,d,J,r,t,q,bQ,I,f2,bG] [26,13512341258,26870315316,392684335850,85212203232,2600,27058196766,148636750535,46889461346,343110499654,-108482650887,126311082547,1142978114,26978768310,527733536,112547590560],p [i,c,j,ba,h,b,o,b2,d,b1,J,r,t,q,I,dI] [2,A,x,49790955840,58555909084,B,w,bC,7961923843,bu,cN,d0,b8,6244564767,y,U],p [i,c,j,ba,h,M,z,b,o,d,r,t,q,bQ,I,cv] [22,e4,em,80277769616,183604989796,eQ,eh,eM,2200,ed,377976397578,dY,ea,bq,en,cL],p [i,c,j,e,l,b,b2,V,bl,b1,J,t,bE,bQ,b9,bO] [bc,51970543300,fs,fH,fQ,fM,fA,85867953800,fN,fv,fT,-390865019080,5275189174,20840218339,10000,ft],p [i,c,j,ba,h,z,b,o,d,r,t,q,bR,I,eY,bG] [2,A,x,24025889786,23503718756,27414035954,B,w,b4,46871436718,b8,b3,63102008,y,511958034,bu],p [i,c,j,ba,h,z,b,o,d,b1,r,t,q,bR,I,cv] [10,eG,e0,88486450095,fu,92898774170,ez,1000,eN,47683604500,fC,fm,eJ,862590063,e1,2012710147]]
@[reducible] def c12:List FQ.C:=[p [i,c,j,z,b,o,cg,d,J,r,t,q,bR,I,eZ,bG] [2,A,x,30961604380,B,w,3084710612,11433596195,3606881642,26393115358,b8,9716237119,63102008,y,511958034,bu],p [i,c,j,h,M,z,b,o,b2,d,b1,r,t,q,I,cu] [2,A,x,9895198576,8208799326,bV,B,w,bC,b4,1327921574,dw,b8,b3,y,U],p [i,c,j,ba,h,M,z,b,o,d,r,t,q,bR,I,cv] [10,eG,e0,40802845595,fu,47683604500,92898774170,ez,1000,eN,fC,fm,eJ,862590063,e1,2012710147],p [i,c,j,ba,h,M,z,b,o,d,r,t,q,bR,I,f0] [10,eG,e0,40802845595,fu,47683604500,92898774170,ez,1000,eN,fC,fm,eJ,862590063,e1,2012710147],p [i,c,j,z,b,o,cg,d,J,r,t,q,bR,I,f1,bG] [38,19748806454,39271999308,575471532370,124540912416,3800,40690970438,186520845665,99248233238,470751709762,-158551566681,153891023221,1710896186,39430507530,1535874102,181197697100],p [i,c,j,z,b,o,cg,d,J,r,t,q,bR,I,f2,bG] [40,20788217320,41338946640,624351667940,131095697280,4000,56574631900,228671923900,72137632840,527862307160,-166896385980,194324742380,2285956228,41505797400,767937051,190734418000],p [i,c,j,e,l,b,b2,V,bl,b1,J,t,bE,bR,b9,bO] [240,fy,fJ,fP,fz,fR,fO,fF,fS,fL,fG,-979756482470,4324366682,62520655017,24000,fK],p [i,c,j,h,z,b,o,d9,b1,J,r,ce,bD,bS,bX,bv] [2,A,x,27504936375,11452218362,B,w,eL,4278028649,cC,28719671871,ev,18633154727,fq,cq,y],p [i,c,j,h,z,b,o,b1,J,r,ce,bD,bS,bE,bX,bv] [2,A,x,ei,eI,B,w,dZ,cC,el,bC,ep,fr,eo,cq,y],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bS,bE,dG,bv] [12,cM,ck,ey,e2,co,1200,ej,dk,dB,e7,cA,fj,cY,es,cl],p [i,c,j,ba,h,M,z,b,o,b2,d,r,bS,q,dH,bv] [2,A,x,7297979056,dC,bu,cN,B,w,bC,b4,d0,b8,b3,U,y],p [i,c,j,e,l,h,b,o,b2,V,bl,J,r,bS,bP,bv] [2,A,x,eP,1964479940,e8,B,w,ee,bt,bz,bz,eK,b8,U,y],p [i,c,j,h,z,b,o,d,b1,J,r,bS,q,cP,dK,bv] [2,A,x,ek,eS,B,w,e9,bu,eD,dz,b8,e6,dF,U,y],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bS,bE,bQ,bv] [bc,51970543300,fs,fH,fQ,fM,10000,fA,85867953800,fN,fv,fT,-390865019080,5275189174,20840218339,ft],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bS,bE,bR,bv] [240,fy,fJ,fP,fz,fR,24000,fO,fF,fS,fL,fG,-979756482470,4324366682,62520655017,fK],p [i,c,j,h,z,b,o,d9,b1,J,r,ce,bD,bY,bX,bv] [2,A,x,27504936375,11452218362,B,w,eL,4278028649,cC,28719671871,ev,18633154727,8329177199,cq,y]]
@[reducible] def c13:List FQ.C:=[p [i,c,j,h,z,b,o,b1,J,r,ce,bD,bY,bE,bX,bv] [2,A,x,ei,eI,B,w,dZ,cC,el,bC,ep,9290217619,eo,cq,y],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bY,bE,dG,bv] [12,cM,ck,ey,e2,co,1200,ej,dk,dB,e7,cA,101088369971,cY,es,cl],p [i,c,j,ba,h,M,z,b,o,b2,d,r,bY,q,dH,bv] [2,A,x,7297979056,dC,bu,cN,B,w,bC,b4,d0,8344819299,b3,U,y],p [i,c,j,e,l,h,b,o,b2,V,bl,J,r,bY,bP,bv] [2,A,x,eP,1964479940,e8,B,w,ee,bt,bz,bz,eK,8344819299,U,y],p [i,c,j,h,z,b,o,d,b1,J,r,bY,q,cP,dK,bv] [2,A,x,ek,eS,B,w,e9,bu,eD,dz,8344819299,e6,dF,U,y],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bY,bE,bQ,bv] [bc,51970543300,fs,fH,fQ,fM,10000,fA,85867953800,fN,fv,fT,390865019080,5275189174,20840218339,ft],p [i,c,j,e,l,b,o,b2,V,bl,b1,J,bY,bE,bR,bv] [240,fy,fJ,fP,fz,fR,24000,fO,fF,fS,fL,fG,979756482470,4324366682,62520655017,fK],p [g,dL,W,e,l,M,b,f,N,d,bo,cO,bT,b9,da,fY] [1,1,bj,cm,26909218963,26015895737,dy,bc,U,bf,3984101263,9339017498,bn,20240902832,b4,bm],p [g,W,e,l,M,b,b5,f,N,d,bo,bT,b9,t,da,bg] [1,bj,cm,5118178132,cK,ec,ew,bc,U,bf,b3,bn,26466914498,et,eg,bm],p [g,W,e,l,M,b,b5,f,N,d,bo,t,da,dM,bH,bg] [1,bj,cm,5118178132,cK,ec,ew,bc,U,bf,b3,et,eg,26466914498,fp,bm],p [g,W,e,l,M,b,b5,f,N,d,bo,t,da,db,dc,bg] [3,cc,d3,15354534396,12674564721,493159797,9339017499,300,bq,cb,cp,778180431,54460451010,-78881038061,bn,cd],p [g,W,e,l,M,b,b5,f,N,d,bo,t,da,f3,f4,bg] [1,bj,cm,5118178132,cK,ec,ew,bc,U,bf,b3,et,eg,25947209065,bn,bm],p [g,e,l,M,b,b5,f,N,d,bo,bT,dN,dO,bS,b6,bg] [1,16066043508,23271661802,cK,ec,ew,bc,U,bf,b3,bn,9840052842,8313430828,et,bj,bm],p [g,c,l,b,f,N,V,cg,cO,d8,f5,b0,dd,cQ,bd,gl] [1,bn,10232340724,dy,bc,U,bf,9339017499,21000,15040456837,-5188416758,dl,bj,bm,29999997000,9338996499],p [g,c,e,h,b5,f,N,V,cg,f5,bI,b0,dd,cQ,gF,bp] [3,dr,57100358986,24200852972,9832177296,300,bq,cb,16038064022,dA,18718033697,31079274825,cc,cd,57633580482,cr],p [g,c,e,l,b,f,N,cO,fX,f5,b0,dd,cQ,bd,gG,f6] [1,bn,cm,893323225,dy,bc,U,9339017499,b4,4150579741,dl,bj,bm,29999997000,24379495336,bf]]
@[reducible] def c14:List FQ.C:=[p [g,c,e,l,b,b5,f,N,V,bI,b0,dd,cQ,dP,bp,gH] [1,bn,6225990666,18528019941,d2,cZ,bc,U,bf,dD,dl,bj,bm,17547973668,b4,eg]]
@[reducible] def c15:List FQ.C:=[p [g,W,e,l,h,bw,be,b5,f,N,V,b7,bT,b9,gI,de,fY] [3,cc,d3,du,d1,ds,dm,dt,300,bq,cb,b4,dr,35832382686,3111290727,dx,cd],p [g,W,e,l,h,bw,be,b5,f,N,V,b7,bT,b9,t,de,bg] [3,cc,d3,du,d1,ds,dm,dt,300,bq,cb,b4,dr,35832382686,dE,dx,cd],p [g,W,e,l,h,bw,be,b5,f,N,V,b7,t,de,dM,bH,bg] [3,cc,d3,du,d1,ds,dm,dt,300,bq,cb,b4,dE,dx,35832382686,-1559116299,cd],p [g,W,e,l,h,bw,be,b5,f,N,V,b7,t,de,db,dc,bg] [3,cc,d3,du,d1,ds,dm,dt,300,bq,cb,b4,dE,dx,-35312677253,bn,cd],p [g,W,e,l,h,bw,be,b5,f,N,V,b7,t,de,f3,f4,bg] [3,cc,d3,du,d1,ds,dm,dt,300,bq,cb,b4,dE,dx,34273266387,dr,cd],p [g,W,e,l,M,b,f,bJ,d,bo,b7,bT,dN,dO,dL,bY,bg] [2,x,41808458934,50545911164,35653996646,B,w,bk,bt,23195877270,bk,A,19680105684,5800369654,32479476006,4894459047,y],p [g,W,e,l,M,b,f,bJ,d,bo,b7,bT,dN,dO,dL,gK,bg] [2,x,41808458934,50545911164,35653996646,B,w,bk,bt,23195877270,bk,A,19680105684,5800369654,32479476006,4894459047,y],p [g,W,e,l,M,b,f,bJ,d,bo,b7,bT,dN,dO,dL,cR,bg] [2,x,41808458934,50545911164,35653996646,B,w,bk,bt,23195877270,bk,A,19680105684,5800369654,32479476006,4894459047,y],p [g,c,e,l,b,b5,f,N,d,bo,b9,bK,bI,b6,df,gL,dg] [1,bn,28604329243,4599391178,d2,cZ,bc,U,bf,b3,25947209065,cK,dD,bj,ct,ct,bm],p [g,c,e,l,b,b5,f,N,d,bo,b9,bK,bI,dQ,df,gM,cS] [1,bn,28604329243,4599391178,d2,cZ,bc,U,bf,b3,25947209065,cK,dD,bj,ct,ct,bm],p [g,c,e,l,b,b5,f,N,d,bo,bK,bI,b0,dQ,df,g1,cS] [1,bn,28604329243,4599391178,d2,cZ,bc,U,bf,b3,cK,dD,dl,bj,ct,ct,bm],p [g,c,e,l,b,b5,f,N,V,bI,b0,dd,df,cQ,dP,bp,g1] [1,bn,cm,374536271,d2,cZ,bc,U,bf,dD,dl,bj,ct,bm,17547973668,b4,ct],p [g,e,l,b,b5,f,N,d,bo,d8,bT,bI,g2,gO,dM,gP,df] [3,53491364719,17284420318,2049520659,7782656637,300,bq,cb,20322297994,19647058289,dr,1556360862,16160811505,cc,7785003906,cd,9326290608],p [g,c,e,h,be,b5,f,N,d,b7,b9,bZ,gQ,D,bS,b6,bg] [7,3637938031,123630913370,24855391401,75025683281,3916616341,700,4025420294,6010756766,31087277109,83707060257,47025406982,9340263385,-78112684091,16391245585,7234315662,7263514545],p [g,c,W,e,bw,be,f,N,V,b7,b9,bZ,D,f7,dg,bp,gR] [8,cJ,d5,153689379952,27890415924,87981704516,800,cL,6869436304,11598288056,110300185732,57100421986,-96589125966,18173335477,d6,85528958528,15754007250],p [g,c,W,e,l,be,b5,f,N,V,bl,b7,b9,D,f7,dg,gS] [7,3637938031,7234315662,131321803002,81834433454,16397267475,39339014499,700,4025420294,6010756766,52648418153,52643921004,32769534083,-52643921004,10589741173,7263514545,39334517350]]
@[reducible] def c16:List FQ.C:=[p [g,c,W,e,l,be,b5,f,N,f8,bo,b9,D,f7,dg,f6,g3] [1,bn,bj,cm,8319103292,3466310135,6743702567,bc,U,12015291105,3025186732,e3,cU,cX,bm,bf,10892090202],p [g,c,e,l,h,be,b5,f,N,d,b7,b9,bZ,D,gT,b6,bB] [1,bn,17928423721,1868052677,1415852855,9917360750,292651952,bc,U,bf,4441039587,e3,6451050615,cU,cX,bj,bm],p [g,c,W,e,l,bw,be,f,N,V,b7,b9,bZ,D,g4,cS,bp] [1,bn,bj,17635771769,1575400725,1123200903,10210012702,bc,U,bf,3025186732,e3,6743702567,cU,cX,bm,d1],p [g,c,W,e,l,be,b5,f,N,f8,bo,b9,D,g4,cS,f6,g3] [1,bn,bj,cm,8319103292,3466310135,6743702567,bc,U,12015291105,3025186732,e3,cU,cX,bm,bf,10892090202],p [g,c,f,bK,bb,D,b0,bh,b6,bx,bi,bd,bN,bp,f9,bM,dR] [6,bA,600,8648859364,81934639618,263055720114,260531431406,-42286259157,bs,cn,br,171351122636,eH,73037992062,8649363780,bF,99763498564],p [g,c,e,b,f,bb,D,b0,bh,b6,bx,bi,bd,bp,f9,cj,gV] [2,A,12600175907,21081668983,w,30408172345,87685240038,d4,dW,x,bk,y,59999994000,24345997354,cF,14526884119,9289877417],p [g,c,e,b,f,D,b0,bh,b6,bx,bi,bd,bp,f9,gW,cj,dh] [40,20788217320,674369416700,4029780184424,4000,300809556740,0xec8ee1cc80,267112964965,41338946640,60161911348,41505797400,1199999880000,412600927744,206300463872,37159509668,3898684487144,3682465824100],p [g,c,f,bb,D,bL,b0,bh,b6,bx,bi,bd,bN,bp,bM,g5,g6] [2,A,w,34183694859,108301684997,9755101441,100588107108,-21688306319,x,bk,y,20979588236,8824653393,24345997354,B,cF,30371546400],p [g,c,e,l,f,D,b0,bh,b6,bx,bi,bd,bN,bp,bM,g5,dS] [4,2078821732,48857186836,224612372036,400,cB,64441434780,12776480371,eC,cY,4150579740,fw,37159509668,eF,13109569728,5766242520,163869279236],p [g,c,e,f,bb,D,b0,bh,b6,bx,bi,bd,bN,bp,g7,bM,dR] [6,bA,20182353236,600,42291722293,133315263414,159622187306,-20662849707,bs,1288019307,br,fD,eO,eO,2162340945,bF,106251025815],p [g,c,e,l,bw,f,bJ,D,b0,bh,b6,bx,bi,bd,bp,bM,dS] [8,cJ,183565878048,221458164532,eF,800,cF,-37222078068,8433910064,29076595639,d5,bt,d6,fI,cV,eu,249573217740],p [g,c,e,b,f,bb,D,b0,bh,b6,bx,bi,bd,bN,bp,g7,cj] [6,bA,20182353236,106251025815,600,42291722293,133315263414,159622187306,-20662849707,bs,1288019307,br,fD,eO,eO,2162340945,86586671223],p [g,c,e,f,bJ,D,b0,bh,b6,bx,bi,bd,bN,bp,dh,bM,dR] [4,2078821732,43090944316,400,1441560630,5734958320,52908949740,8451798481,eC,bf,4150579740,fw,eF,51575115968,100440611516,13109569728,110729082266],p [g,c,e,b,f,bJ,D,b0,bh,b6,bx,bi,bd,bN,bp,dh,cj] [4,2078821732,43090944316,110729082266,400,1441560630,5734958320,52908949740,8451798481,eC,bf,4150579740,fw,eF,51575115968,100440611516,97619512538],p [g,c,e,f,bJ,bb,D,b0,bh,b6,bi,bd,bN,bp,gX,bM,eT] [6,bA,28154983324,600,cn,31329355922,97438428018,131717981998,-14683377141,bs,br,fD,83342146518,d7,cs,bF,29647969620],p [g,c,e,f,D,b0,bh,b6,bx,bi,bd,bN,bp,dh,g9,bM,dR] [8,cJ,83298767372,800,8586795380,100051656960,14741256017,d5,bt,d6,fI,cV,cV,169166889172,cF,eu,310834923592]]
@[reducible] def c17:List FQ.C:=[p [g,c,e,b,f,D,b0,bh,b6,bx,bi,bd,bN,bp,dh,g9,cj] [8,cJ,83298767372,310834923592,800,8586795380,100051656960,14741256017,d5,bt,d6,fI,cV,cV,169166889172,cF,284615784136],p [g,c,b,f,bJ,f8,bK,bb,D,fa,b0,bh,b6,bx,bi,bd,gY] [8,cJ,eu,800,cF,cV,5642197956,35880809039,119112343757,18647759183,252170554290,-33316708796,d5,bt,d6,234357778044,116031748599],p [g,c,b,f,d,bb,D,b0,bh,b6,q,ch,ca,bi,bN,bd,gZ] [14,7275876062,45883494048,1400,105283344859,56967841998,284838915990,486843079838,-58413735093,14468631324,93261831327,6924140756,4025420294,14527029090,270496517194,413075817244,66757046300],p [g,c,e,h,M,b,f,d,D,b0,bh,b6,q,fb,ca,bi,h0] [10,eG,881789428450,1102910717656,1402910687656,ez,1000,eN,0xf05394e0b4,2167986416390,-407170826125,e0,eJ,637994685090,39419973173,e1,73089345926],p [g,c,b,f,d,D,b0,bh,b6,q,fb,ch,bi,bd,ga,h1,g6] [16,8315286928,52438278912,1600,fx,-12085794652,141584543096,-34495246395,16535578656,dn,14293507600,202182548488,16602318960,277817403512,228561850740,9200960672,54965981452],p [g,c,e,b,f,d,D,b0,bh,b6,q,ch,ca,bi,bd,ga,dS] [16,8315286928,178926666512,52438278912,1600,fx,24472014740,214700161880,-15908800079,16535578656,dn,105572461432,cL,16602318960,374427490568,127105250052,203399017252],p [g,c,e,M,b,f,V,D,bL,b0,bh,b6,ca,bi,dP,gb,bp] [6,bA,cW,11260081276,bF,600,cs,eA,90439427350,dp,dX,bs,bq,br,-193017808676,ef,d7],p [g,c,e,l,bw,f,d,D,b0,bh,b6,q,dT,bi,bd,bM,dS] [8,cJ,287045401408,223801207608,14157107988,800,60161911348,-37159509668,8559046864,29092237739,d5,53292475044,cY,d6,286004779360,eu,249886059740],p [g,c,e,h,b,f,d,bK,bb,D,b0,bh,b6,q,cw,cx,bi] [2,A,cH,cG,B,w,b4,eR,cI,cz,d4,dW,x,b3,bV,bk,y],p [g,c,h,M,b,f,d,bK,bb,D,b0,bh,b6,q,cw,cx,bi] [2,A,cG,cH,B,w,b4,55523659284,cI,cz,d4,dW,x,b3,bV,bk,y],p [g,c,W,e,M,b,f,bJ,bo,b7,bb,D,bL,b0,cR,bx,bg] [18,9354697794,18602525988,270818197507,77277048290,58993063776,1800,6487022835,38341713189,64582102889,142205028101,387840293854,89949770408,393336124254,74962594791,3864057921,18677608830],p [g,c,W,e,h,M,b,f,d,D,bL,b0,cR,q,ch,ca,bg] [6,bA,bs,111576683168,158317645828,cE,bF,600,cr,eA,73089345926,dp,dv,cp,ef,bq,br],p [g,c,W,e,M,b,f,d,bb,D,bL,fa,b0,cR,q,dT,bg] [6,bA,bs,163430367112,cE,bF,600,cr,1378296998,-13116910266,46473355455,25237693473,dp,dv,cp,bq,br],p [g,c,W,e,h,b,f,d,bK,bb,D,b0,cR,q,cw,cx,bg] [2,A,x,cH,cG,B,w,b4,eR,cI,cz,d4,dq,b3,bV,bk,y],p [g,c,W,h,M,b,f,d,bK,bb,D,b0,cR,q,cw,cx,bg] [2,A,x,cG,cH,B,w,b4,55523659284,cI,cz,d4,dq,b3,bV,bk,y],p [g,c,W,e,M,b,f,bJ,bo,b7,bb,D,bL,b0,dU,bx,bg] [18,9354697794,18602525988,270818197507,77277048290,58993063776,1800,6487022835,38341713189,64582102889,142205028101,387840293854,89949770408,393336124254,74962594791,3864057921,18677608830]]
@[reducible] def c18:List FQ.C:=[p [g,c,W,e,h,M,b,f,d,D,bL,b0,dU,q,ch,ca,bg] [6,bA,bs,111576683168,158317645828,cE,bF,600,cr,eA,73089345926,dp,dv,cp,ef,bq,br],p [g,c,W,e,M,b,f,d,bb,D,bL,fa,b0,dU,q,dT,bg] [6,bA,bs,163430367112,cE,bF,600,cr,1378296998,-13116910266,46473355455,25237693473,dp,dv,cp,bq,br],p [g,c,W,e,h,b,f,d,bK,bb,D,b0,dU,q,cw,cx,bg] [2,A,x,cH,cG,B,w,b4,eR,cI,cz,d4,dq,b3,bV,bk,y],p [g,W,e,l,h,be,b5,f,N,d,b7,bZ,D,bU,bH,bB,h3] [1,bj,17928423721,1868052677,1415852855,9917360750,292651952,bc,U,bf,4441039587,6451050615,cU,-11944127562,fp,bm,cX],p [g,e,l,h,be,b5,f,N,d,b7,bZ,D,bU,bH,bB,h4,b6] [1,17928423721,1868052677,1415852855,9917360750,292651952,bc,U,bf,4441039587,6451050615,cU,-11944127562,fp,bm,cX,bj],p [g,W,e,M,b,f,bJ,b7,bb,D,bL,bU,bH,bB,ci,bx,bd] [6,bs,86012542148,30019206451,bF,600,2162340945,25787557984,51661866388,137800478660,21462876094,127993808820,-3118232598,br,24987531597,1288019307,38341713189],p [g,W,h,M,b,f,d,D,bU,bH,bB,ci,q,fb,ch,ca,h5] [30,31004209980,5954100438318,5972310919868,98321772960,3000,225607167555,3096583250460,6488368086180,-15591162990,31129348050,1221512478375,199846781415,0xf053981504,881789428450,118259919519,219268037778],p [g,W,e,bw,b,f,d,bb,bU,bH,bB,ci,q,ch,h6,bd,h7] [2,x,350261378,26875530932,B,w,b4,1068474914,15406206028,fk,y,3842236677,b3,23670106190,bk,36329887810,4992071192],p [g,W,e,bw,b,f,d,D,bU,bH,bB,ci,q,ch,ca,bd,h8] [16,16535578656,178926666512,127105250052,52438278912,1600,fx,24472014740,206384874952,-8315286928,16602318960,15908800079,dn,105572461432,cL,374427490568,203399017252],p [g,W,e,M,b,f,V,D,bL,bU,bH,bB,ci,ca,dP,gb,bp] [6,bs,cW,11260081276,bF,600,cs,eA,90439427350,128244082420,-3118232598,br,dv,bq,-193017808676,ef,d7],p [g,W,e,bw,b,f,d,bb,D,bU,bH,bB,ci,q,h9,dT,bd] [12,ck,423309053315,21235661982,co,1200,d7,124943029870,319089825108,256488164840,-6236465196,cl,50068915794,79938712566,39227993691,cn,468235162731],p [g,W,e,h,b,f,d,bK,bb,D,bU,bH,bB,ci,q,cw,cx] [2,x,cH,cG,B,w,b4,eR,cI,cz,73417896380,fk,y,dq,b3,bV,bk],p [g,W,h,M,b,f,d,bK,bb,D,bU,bH,bB,ci,q,cw,cx] [2,x,cG,cH,B,w,b4,55523659284,cI,cz,73417896380,fk,y,dq,b3,bV,bk],p [g,W,e,l,h,be,b5,f,N,d,b7,bZ,D,db,dc,bB,ha] [3,cc,53785271163,5604158031,4247558565,29752082250,877955856,300,bq,cb,b3,19353151845,-32676270606,-35312677253,bn,cd,dE],p [g,e,l,be,b5,f,N,d,b7,bb,bZ,D,db,dc,bB,hb,b6] [24,427450463594,53328381378,225273982305,2776088283,2400,13801441008,20608308912,dn,7079264275,150577656195,-235924813458,-259847772344,cJ,24903478440,45546245691,24803367984],p [g,W,e,h,M,b,f,V,bJ,b7,bb,D,bL,db,dc,bB,hc] [6,bs,109196889674,22195194240,79393279886,bF,600,cs,cn,bz,33629596090,74258192848,23180235170,74077729254,A,br,14683377141]]
@[reducible] def c19:List FQ.C:=[p [g,W,e,l,be,b5,f,N,d,b7,bb,bZ,D,bL,f3,f4,bB] [24,24803367984,488178791182,235513364142,43088999541,2776088283,2400,13801441008,20608308912,dn,37443428069,59485164813,-53739830694,91092491382,8619175064,12472930392,24903478440]]
@[reducible] def c20:List FQ.C:=[p [g,c,e,l,h,bw,b,b5,f,N,V,b7,b9,bI,b6,di,hd,dg] [6,bA,cW,eE,e5,eB,dA,eb,600,cn,cs,bz,68546532774,er,bs,cD,cD,br],p [g,c,e,l,h,bw,b,b5,f,N,V,b7,b9,bI,dQ,di,he,cS] [6,bA,cW,eE,e5,eB,dA,eb,600,cn,cs,bz,68546532774,er,bs,cD,cD,br],p [g,c,e,l,h,bw,b,b5,f,N,V,b7,b9,bI,dQ,di,hf,cS] [6,bA,cW,eE,e5,eB,dA,eb,600,cn,cs,bz,68546532774,er,bs,cD,cD,br],p [g,c,e,l,b,b5,f,N,V,bl,b7,d8,bI,g2,gc,b0,di,cQ] [1,bn,17066924832,7081575773,d2,cZ,bc,U,bf,4673755659,eC,7312549504,1896751842,3951109726,bj,2091968947,bj,bm],p [g,e,l,h,bw,b,b5,f,N,V,b7,bT,bI,b6,gc,dM,hg,di] [6,cW,eE,e5,eB,dA,eb,600,cn,cs,bz,bA,er,2314445913,3886396083,71664765372,br,cD]]
end _F639_4
private theorem _k77:FQ.allOk 1 _F639_4.c0=true:=by decide +kernel
private theorem _k78:FQ.allOk 2 _F639_4.c1=true:=by decide +kernel
private theorem _k79:FQ.allOk 3 _F639_4.c2=true:=by decide +kernel
private theorem _k80:FQ.allOk 4 _F639_4.c3=true:=by decide +kernel
private theorem _k81:FQ.allOk 6 _F639_4.c4=true:=by decide +kernel
private theorem _k82:FQ.allOk 7 _F639_4.c5=true:=by decide +kernel
private theorem _k83:FQ.allOk 8 _F639_4.c6=true:=by decide +kernel
private theorem _k84:FQ.allOk 12 _F639_4.c7=true:=by decide +kernel
private theorem _k85:FQ.allOk 14 _F639_4.c8=true:=by decide +kernel
private theorem _k86:FQ.allOk 15 _F639_4.c9=true:=by decide +kernel
private theorem _k87:FQ.allOk 15 _F639_4.c10=true:=by decide +kernel
private theorem _k88:FQ.allOk 15 _F639_4.c11=true:=by decide +kernel
private theorem _k89:FQ.allOk 15 _F639_4.c12=true:=by decide +kernel
private theorem _k90:FQ.allOk 15 _F639_4.c13=true:=by decide +kernel
private theorem _k91:FQ.allOk 15 _F639_4.c14=true:=by decide +kernel
private theorem _k92:FQ.allOk 16 _F639_4.c15=true:=by decide +kernel
private theorem _k93:FQ.allOk 16 _F639_4.c16=true:=by decide +kernel
private theorem _k94:FQ.allOk 16 _F639_4.c17=true:=by decide +kernel
private theorem _k95:FQ.allOk 16 _F639_4.c18=true:=by decide +kernel
private theorem _k96:FQ.allOk 16 _F639_4.c19=true:=by decide +kernel
private theorem _k97:FQ.allOk 17 _F639_4.c20=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofG25663x181:MixRules62 .psi 1024 ⟨28550210993,25272818561,-29999997000,5188437758,19191057578,-24379479336,-4150579741,0,519705433,5000,575060042,858679538,-10359758275,100,1033473666,0,0⟩ 1037644935:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u0:=h.q.he.1;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u7:=h.q.hr;have k1:=h.limit;have k2:=h.cz;have k3:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q9,t3,w1⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
  ·have fee73:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩
   ·exact FQ.g14 _k85 0 u4 u6 h.q.hs k3 k2 x9 x6 un ue ezr erz q3 q9 y8
   ·exact FQ.g14 _k85 1 u4 u6 h.q.hs k3 x9 x6 un ue ezr erz q3 q9 y8 t0
  ·have fee73:=pickZero73_1 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k83 0 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases splitGap53 h.modT (by decide) (514) with q5|q5
      ·rcases step53 b (0) with q1|q1
       ·exact FQ.g15 _k86 0 u4 u5 u0 u2 u7 k2 x8 av ur ezr erz q3 q7 q2 q1
       ·exact FQ.g15 _k86 1 u4 u5 u2 u7 k3 k2 ezr erz az hz.hw q3 q7 q2 q5 q1
      ·exact FQ.g15 _k86 2 u4 u5 u2 u7 h.q.ha k3 k2 x8 ez ezr erz hz.hw q3 q2 q5
     ·exact FQ.g15 _k86 3 u4 u5 u2 u7 k3 x8 ez ezr erz az hz.hw q3 q7 q2 y6
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩|⟨q5,y4,o0⟩
      ·exact FQ.g15 _k86 4 u4 u5 u2 u7 k3 k2 ez ezr erz az hz.hw q3 q4 q2 y4
      ·exact FQ.g15 _k86 5 u4 u5 u2 u7 k3 ez ezr erz az hz.hw q3 q4 q2 y4 o0
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g15 _k86 6 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
     ·exact FQ.g15 _k86 7 u4 u5 u1 u6 k3 k1 x6 un ez ezr q3 q4 q7 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67plus with q5|q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·exact FQ.g15 _k86 8 u4 u5 u0 u2 u7 k3 k2 ut erz q3 q0 y5 q8 q2 q5
      ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q5
      ·exact FQ.g15 _k86 10 u4 u5 u2 u7 k3 k2 k1 x6 un ezr erz q3 q2 q5 y4
      ·exact FQ.g15 _k86 11 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 y5 q2 q5
      ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
      ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5
     ·exact FQ.g15 _k86 14 u4 u5 u0 u2 u3 u7 k3 k1 ut erz q3 q0 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero66 with q5|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·rcases h.zero67 with q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k77 1 q0 y3)
        ·exact False.elim (FQ.f3 _k79 0 q7 y3)
        ·exact FQ.g15 _k86 15 u4 u5 u0 u7 k3 k2 ut erz hz.hw q3 q0 q8 q2 q1 y3
        ·exact FQ.g15 _k87 0 u4 u5 u0 u3 u7 k3 k2 k1 ut erz hz.hw q3 q0 q2 y3
        ·exact FQ.g15 _k87 1 u4 u5 u7 k3 k2 k1 x6 un ezr erz q3 q2 q5 y3 o8
        ·exact FQ.g15 _k87 2 u4 u5 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5 y3
        ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k77 1 q0 y3)
        ·exact False.elim (FQ.f3 _k79 0 q7 y3)
        ·exact FQ.g15 _k87 3 u4 u5 u7 k3 k2 ut ezr erz q3 q0 q8 q2 q5 o2 y3
        ·exact FQ.g15 _k87 4 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k87 5 u4 u5 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5 y3 o8
        ·exact FQ.g15 _k87 2 u4 u5 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5 y3
        ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
       ·exact FQ.g15 _k87 6 u4 u5 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5 q1
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k77 1 q0 y3)
        ·exact False.elim (FQ.f3 _k79 0 q7 y3)
        ·exact FQ.g15 _k87 7 u4 u5 u7 k3 k2 ut ezr erz q3 q0 q8 q2 q5 q1 y3
        ·exact FQ.g15 _k87 4 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k87 5 u4 u5 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5 y3 o8
        ·exact FQ.g15 _k87 2 u4 u5 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5 y3
        ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
       ·rcases h.zero67plus with y3|y3|y3|y3|⟨y3,o8⟩|y3|y3|y3
        ·exact False.elim (FQ.f1 _k77 1 q0 y3)
        ·exact False.elim (FQ.f3 _k79 0 q7 y3)
        ·exact FQ.g15 _k87 8 u4 u5 u7 k3 k2 ut ezr erz q3 q0 q8 q2 q5 q1 y3
        ·exact FQ.g15 _k87 4 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k87 9 u4 u5 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q5 o8
        ·exact FQ.g15 _k87 2 u4 u5 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5 y3
        ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
        ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 y3
      ·exact FQ.g15 _k87 10 u4 u5 u1 u6 u2 k3 k2 x6 un ezr erz q3 q8 q2 q5
     ·exact FQ.g15 _k87 11 u4 u5 u1 u6 u2 k3 k1 x6 un ezr erz q3 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·exact FQ.g15 _k87 12 u4 u5 u2 u7 k3 k2 ut ez ezr erz q3 q0 y5 q8 q2
     ·exact FQ.g15 _k87 13 u4 u5 u2 u7 k3 ut ez ezr erz q3 q0 y5 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k87 14 u4 u5 u0 u2 u7 k3 k2 ut erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k87 15 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 o2
       ·exact FQ.g15 _k88 0 u4 u5 u0 u2 u7 k3 k2 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 1 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 2 u4 u5 u0 u2 k3 k2 k1 x6 un ez ezr erz q3 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k88 3 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q2 q5 y4 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 4 u4 u5 u0 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1 o2
       ·exact FQ.g15 _k88 0 u4 u5 u0 u2 u7 k3 k2 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 1 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 5 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
      ·exact FQ.g15 _k88 6 u4 u5 u2 u3 u7 k3 k2 ut erz hz.hw q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k88 7 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 4 u4 u5 u0 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1 o2
       ·exact FQ.g15 _k88 8 u4 u5 u2 u3 u7 k3 k2 ut erz hz.hw q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 9 u4 u5 u2 u3 u7 k3 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k88 10 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k88 11 u4 u5 u0 u2 k3 k2 k1 ut ez ezr erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 4 u4 u5 u0 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1 o2
       ·exact FQ.g15 _k88 12 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g15 _k88 13 u4 u5 u1 u6 k3 k1 x6 un ez ezr q3 q4 q8 q2 y6
    ·rcases fee73 with ⟨q6,q2⟩|⟨q6,q2,y6⟩
     ·rcases h.zero67 with q5|q5|q5|⟨q5,y4⟩|q5|q5|q5
      ·exact False.elim (FQ.f1 _k77 1 q0 q5)
      ·exact False.elim (FQ.f3 _k79 0 q7 q5)
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k88 14 u4 u5 u0 u2 u7 k3 k2 ut erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k87 15 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 o2
       ·exact FQ.g15 _k88 15 u4 u5 u0 u2 u7 k3 k2 ut ez erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 1 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k88 2 u4 u5 u0 u2 k3 k2 k1 x6 un ez ezr erz q3 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k89 0 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q8 q2 y4 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k89 1 u4 u5 u2 u3 u7 k3 k2 k1 ut ez erz q3 q0 q2 o2
       ·exact FQ.g15 _k89 2 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 9 u4 u5 u2 u3 u7 k3 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
      ·exact FQ.g15 _k89 3 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q5
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k89 4 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k86 9 u4 u5 u0 u2 u7 k3 k2 k1 ut ez erz q3 q0 q2 q1
       ·exact FQ.g15 _k89 1 u4 u5 u2 u3 u7 k3 k2 k1 ut ez erz q3 q0 q2 o2
       ·exact FQ.g15 _k89 2 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k88 9 u4 u5 u2 u3 u7 k3 k2 k1 ut erz hz.hw q3 q0 q2 q1
       ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
      ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,o2⟩|q1|q1|q1
       ·exact False.elim (FQ.f1 _k77 1 q0 q1)
       ·exact False.elim (FQ.f3 _k79 0 q7 q1)
       ·exact FQ.g15 _k89 5 u4 u5 u7 k3 k2 re ut ezr erz q3 q0 q8 q2 q5 q1
       ·exact FQ.g15 _k88 11 u4 u5 u0 u2 k3 k2 k1 ut ez ezr erz q3 q0 q2 q1
       ·exact FQ.g15 _k89 1 u4 u5 u2 u3 u7 k3 k2 k1 ut ez erz q3 q0 q2 o2
       ·exact FQ.g15 _k89 2 u4 u5 u0 u2 u3 u7 k3 k2 ut erz q3 q0 q8 q2 q1
       ·exact FQ.g15 _k86 12 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
       ·exact FQ.g15 _k86 13 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q2 q1
     ·exact FQ.g15 _k89 6 u4 u5 u1 u6 k3 k1 x6 un ez ezr q3 q4 q8 q2 y6
  ·have fee73:=pickZero73_2 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k83 1 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 7 u4 u5 u2 u7 k3 k2 x8 ez ezr erz az hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k89 8 u4 u5 u2 u7 k3 k2 ez ezr erz az hz.hw q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 9 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 10 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 11 u4 u5 u1 u6 u2 k3 k2 k1 x6 un ezr erz q3 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 12 u4 u5 u2 u7 k3 k2 ut ez ezr erz q3 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 13 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 14 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_3 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f8 _k83 2 u0 u2 u3 h.b0 h.so az hz.hw q3 q4)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k77 0 q4 q0)
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k89 15 u4 u5 u2 u7 k3 k2 x8 ez ezr erz az hz.hw q3 q7 q2
   ·rcases h.zeros60 with ⟨q0,q7⟩|⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases fee73 with ⟨q5,y4⟩
      ·exact FQ.g15 _k90 0 u4 u5 u2 u7 k3 k2 ez ezr erz az hz.hw q3 q4 q2 y4
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 1 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q7 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 2 u4 u5 u0 u2 u3 u7 k3 k2 k1 ut erz q3 q0 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 3 u4 u5 u1 u6 u2 k3 k2 k1 x6 un ezr erz q3 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 4 u4 u5 u2 u7 k3 k2 ut ez ezr erz q3 q0 y5 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 5 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
    ·rcases fee73 with ⟨q6,q2⟩
     ·exact FQ.g15 _k90 6 u4 u5 u1 u6 k3 k2 k1 x6 un ez ezr q3 q4 q8 q2
  ·have fee73:=pickZero73_4 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨q4,y1,y9⟩|⟨q4,y1,y9⟩|⟨q4,y1⟩
   ·exact FQ.g14 _k85 2 u4 u5 u6 k3 k2 x9 ut uv uk ez kz kwz q3 y9
   ·exact FQ.g14 _k85 3 u4 u5 u6 k3 x9 ut uv uk ez kz kwz q3 y1 y9
   ·exact FQ.g14 _k85 4 u4 u5 u6 k3 k2 x9 ut uv uk ez kz kwz q4 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,t3⟩|⟨q3,q9,t3⟩|⟨q3,q9⟩
  ·have fee73:=LocalBands73.low mix q3
   rcases hf with q4|q4
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g15 _k90 7 hw u5 u1 u6 u3 k3 k2 x9 ut uv uk cm hg q4 q7
   ·rcases fee73 with ⟨q0,q7⟩
    ·exact FQ.g16 _k92 0 u5 u1 u6 u2 u8 h.b0 k5 k2 x9 x6 av cm hg q3 q4 q7
  ·have fee73:=LocalBands73.one mix q3 (by decide)
   rcases hf with q4|q4
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g15 _k90 8 u5 u1 u6 u3 k3 k5 k2 x9 ut uv cm hg q3 q4 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k90 9 u5 u1 u6 u3 k3 k5 k2 x9 ut uv q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k90 10 u5 u1 u6 u3 k3 k5 k2 x9 ut uv q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g15 _k90 11 u5 u1 u6 u3 k3 k5 k2 x9 ut uv q3 q4 q6 q2 o0
   ·rcases h.far1 hg more q3 with q0|q0
    ·rcases fee73 with ⟨q6,q2,y6⟩
     ·exact FQ.g16 _k92 1 u5 u1 u6 u2 u8 h.b0 k5 k2 x9 x6 av cm hg q3 q4 y6
    ·rcases h.bucket hg with q6|⟨q6,q2⟩|⟨q6,q2⟩|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 2 q0 q6)
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k92 2 u5 u1 u6 u2 u8 h.b0 k5 k2 x9 x6 av q3 q4 q0 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k92 3 u5 u1 u6 u2 u8 h.b0 k5 k2 x9 x6 av q3 q4 q6 q2 o0
     ·rcases fee73 with ⟨q5,y4,o0⟩
      ·exact FQ.g16 _k92 4 u5 u1 u6 u2 u8 h.b0 k5 k2 x9 x6 av q3 q4 q6 q2 o0
  ·have fee73:=LocalBands73.middle mix q3 (by decide) hp
   rcases id hp with q4|⟨q4,y1⟩|q4
   ·exact False.elim (FQ.f3 _k79 1 q3 q4)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact FQ.g15 _k90 12 u1 u6 u3 k3 k5 k2 x9 ut uv cm gr her q4 y1 y5
    ·exact False.elim (FQ.f3 _k79 2 q4 q0)
   ·rcases fee73 with ⟨q0,q7,y5⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k79 3 q4 q0)
    ·exact FQ.g16 _k92 5 u5 u1 u6 u3 k3 k2 x8 ut uv av cm gr her hw q4 q7
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g16 _k92 6 u5 u1 u6 u3 k3 k2 x8 ut uv av cm gr her hw q3 y1
  ·have fee73:=LocalBands73.high mix q3 (by decide) (by decide)
   rcases fee73 with ⟨q4,y1⟩
   ·exact FQ.g16 _k92 7 u5 u1 u6 u3 k3 k2 x8 ut uv av cm gr her hw q3 y1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u4:=h.q.hc;have u6:=h.q.hi;have k2:=h.cz;have k3:=h.bi;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2⟩:=mixCell
     exact FQ.g17 _k97 0 u4 u1 u6 u2 h.q.ha k3 k5 k2 x9 x6 av hg hs hL q4 q6 q2
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact FQ.g16 _k92 8 u4 u1 u6 k3 k5 k2 x9 ut uv hg ie hs hL q4 q5 y4
     ·have q6:=q4
      obtain ⟨q5,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k78 0 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g17 _k97 1 u4 u1 u6 u2 h.q.ha k3 k5 k2 x9 x6 av hg hs wax1 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g16 _k92 9 u4 u1 u6 k3 k5 k2 x9 ut uv hg ie hs wax1 q4 q5 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k78 1 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6,t1⟩:=mixCell
     exact FQ.g17 _k97 2 u4 u1 u6 u2 h.q.ha k3 k5 k2 x9 x6 av hg hs wax1 q4 q6 t1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact FQ.g16 _k92 10 u4 u1 u6 k3 k5 k2 x9 ut uv ie hs y0 wax1 q4 q0 o7
     ·have q6:=q4
      obtain ⟨q5,y4,o0,o7⟩:=mixCell
      exact False.elim (FQ.f2 _k78 2 hg q7 q5)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     exact FQ.g17 _k97 3 u4 u1 u6 k3 k5 k2 x9 x6 un av ue hs rv lmu y0 q4 y6
    ·have q0:=q4
     obtain ⟨q6,q2,y6⟩:=mixCell
     rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
     ·rcases step53 w (0) with q1|q1
      ·exact FQ.g15 _k90 13 u4 u6 k3 k2 x9 x6 re uk ue hk y0 wax0 y6 q5 q1
      ·rcases h.uCases with y3|⟨y3,o8,t4,t7,m1⟩
       ·exact FQ.g15 _k90 14 u4 u1 u2 k5 k2 x9 x6 re hk hs y0 wax0 y6 q1 y3
       ·exact FQ.g15 _k90 15 u4 u1 u6 k3 k2 x9 uk ur hk y0 wax0 y6 q5 y3 o8
     ·have vr:=hv q5
      rcases nearDiv53 nuq with q1|⟨q1,o2⟩
      ·exact FQ.g16 _k92 11 u4 u1 u6 k3 k5 k2 x9 x6 hs y0 wax0 q4 y6 q5 t6 q1
      ·rcases splitGap53 h.q.hp (by decide) (0) with y3|y3
       ·exact False.elim (FQ.f2 _k78 3 u1 vr y3)
       ·exact FQ.g15 _k91 0 u4 u1 u6 k3 k5 k2 x9 x6 hs y0 wax0 y6 q5 t6 y3
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·exact FQ.g17 _k97 4 u1 u6 u2 h.q.ha k3 k5 k2 x9 x6 av cm hs hL lmu2 y0 y2 q4
   ·exact FQ.g16 _k92 12 u1 u6 k3 k5 k2 x9 ut uv ue cm hs rv lmu2 y0 y2 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x6:=h.pay.pole.1;have x8:=h.pay.floor;have x9:=h.pay.pos;have u1:=h.q.he.2;have u2:=h.q.hv.1;have u3:=h.q.hv.2;have u4:=h.q.hc;have u5:=h.q.hL;have u6:=h.q.hi;have u8:=h.q.ha;have k2:=h.cz;have k3:=h.bi;have k4:=h.b0;have k5:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have both73:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 _k83 3 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k83 4 u2 u3 u8 k4 k5 hg hw high.eq wax0)
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·exact FQ.g16 _k92 13 u4 u1 u2 k4 k5 k2 x9 ut av hg la hw high.eq wax0 wax1 y9
   ·rcases fee73 with ⟨q4,y1⟩
    ·rcases h.uCases with q0|⟨q0,q7,y5,q8,m3⟩
     ·rcases splitGap53 h.q.hp (by decide) (460) with q6|q6
      ·exact FQ.g16 _k92 14 u4 u5 u1 u8 k4 k2 x9 x6 av hg la high.eq wax0 y1 q0 q6
      ·exact FQ.g16 _k92 15 u4 u5 u1 u6 k4 k5 k2 x9 x6 un av hg high.eq wax0 y1 q6
     ·exact FQ.g16 _k93 0 u4 u5 u1 u6 k4 k5 k2 x9 um uv hg high.eq wax0 y1 q7 y5
   ·rcases fee73 with ⟨q4,y1,y9,y8⟩
    ·exact FQ.g16 _k93 1 u4 u1 u6 u2 k4 k5 k2 x9 ut av hg la high.eq wax0 wax1 y8
   ·rcases fee73 with ⟨q4,y1,y9⟩
    ·rcases h.uCases with q0|⟨q0,q7,y5,q8,m3⟩
     ·exact FQ.g16 _k93 2 u4 u5 u1 u6 u8 k4 k2 x9 x6 av hg la high.eq wax0 y9 q0
     ·exact FQ.g16 _k93 3 u4 u5 u1 u6 k4 k5 k2 x9 um uv hg high.eq wax0 y9 q7 y5
   ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
    ·rcases h.cash67 with q0|⟨q0,q7⟩
     ·exact False.elim (FQ.f1 _k77 0 q4 q0)
     ·rcases fee73 with ⟨q6,q2,y6,_⟩
      ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with q1|q1
        ·exact False.elim (FQ.f6 _k81 0 u1 u2 u3 u8 hg lm q1)
        ·rcases h.uCases with y3|⟨y3,o8,t4,t7,m1⟩
         ·rcases step53 T (1379) with o1|o1
          ·rcases splitGap53 h.modT (by decide) (344) with o3|o3
           ·rcases step53 p (1310) with o4|o4
            ·rcases step53 b (0) with o6|o6
             ·rcases step53 i (0) with o9|o9
              ·exact False.elim (FQ.f8 _k83 5 h.q.he.1 x8 lm high.eq high.w5 y0 wax0 o4 o9)
              ·exact FQ.g16 _k93 4 u4 k2 ie lm high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3 o6 o9
             ·rcases step53 p (1307) with o9|o9
              ·rcases step53 a (1) with t2|t2
               ·exact False.elim (FQ.f12 _k84 0 u2 k3 un ie high.eq y0 wax0 q7 q1 o3 o6 o9 t2)
               ·exact FQ.g16 _k93 5 u4 u1 k3 k2 lm high.eq y0 wax0 wax1 q7 y6 q5 y3 o3 o6 t2
              ·rcases step53 k (852) with t2|t2
               ·exact False.elim (FQ.f8 _k83 6 u2 u3 ie lm high.eq y0 wax0 t2)
               ·exact FQ.g16 _k93 6 u4 u1 k3 k2 high.eq y0 wax0 wax1 q7 y6 q5 y3 o3 o4 o6 t2
            ·rcases step53 b (0) with o6|o6
             ·rcases splitGap53 h.modT (by decide) (342) with o9|o9
              ·rcases step53 k (853) with t2|t2
               ·exact FQ.g16 _k93 7 u4 k2 lm high.eq high.w2 y0 wax0 wax1 q7 y6 q5 q1 y3 o6 o9 t2
               ·exact FQ.g16 _k93 8 u4 u1 u6 k2 high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o6 o9 t2
              ·rcases step53 k (853) with t2|t2
               ·rcases step53 i (0) with m8|m8
                ·exact False.elim (FQ.f7 _k82 0 h.q.he.1 lm high.eq y0 wax0 t2 m8)
                ·exact FQ.g16 _k93 9 u4 u1 k2 lm high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o4 o6 m8
               ·exact FQ.g16 _k93 10 u4 u1 u6 u8 k2 x8 high.eq y0 wax0 wax1 q7 y6 q5 y3 o6 t2
             ·exact FQ.g16 _k93 11 u4 u1 k3 k2 lm high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o4 o6
           ·exact False.elim (FQ.f2 _k78 4 un o1 o3)
          ·rcases step53 k (852) with o3|o3
           ·exact False.elim (FQ.f8 _k83 6 u2 u3 ie lm high.eq y0 wax0 o3)
           ·rcases step53 p (1307) with o4|o4
            ·rcases step53 b (0) with o6|o6
             ·rcases step53 i (0) with o9|o9
              ·exact False.elim (FQ.f8 _k83 7 h.q.he.1 x8 high.eq high.w5 y0 wax0 o3 o4 o9)
              ·exact FQ.g16 _k93 12 u4 u1 k2 x8 high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3 o6 o9
             ·exact FQ.g16 _k93 13 u4 u1 k3 k2 x8 high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3 o6
            ·rcases step53 b (0) with o6|o6
             ·rcases step53 i (0) with o9|o9
              ·exact FQ.g16 _k93 14 u4 u1 k2 x8 lm high.eq y0 wax0 wax1 y6 q5 q1 y3 o1 o6 o9
              ·exact FQ.g16 _k93 15 u4 u1 k2 high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3 o4 o6 o9
             ·exact FQ.g16 _k94 0 u4 u1 k3 k2 high.eq y0 wax0 wax1 q7 y6 q5 q1 y3 o3 o4 o6
         ·rcases splitGap53 h.q.hp (by decide) (341) with o1|o1
          ·exact False.elim (FQ.f6 _k81 1 u1 u2 u3 hg lm t4 o1)
          ·exact FQ.g16 _k94 1 u4 k3 k2 x8 um ie lm high.eq high.w5 y0 wax0 wax1 q7 y6 q5 o1
       ·exact False.elim (FQ.f1 _k77 0 q4 t8)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (340) with q6|q6
      ·exact False.elim (FQ.f6 _k81 0 u1 u2 u3 u8 hg lm q6)
      ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
       ·rcases step53 a (0) with q1|q1
        ·exact FQ.g16 _k94 2 u4 k3 k2 ut lm high.eq y0 wax0 wax1 q4 y9 y8 y5 q6 q5 q1
        ·rcases step53 p (3358) with y3|y3
         ·exact FQ.g16 _k94 3 u4 u1 u2 u3 k3 k2 ut high.eq y0 wax0 wax1 q4 y1 y8 y5 y3
         ·rcases step53 k (853) with o1|o1
          ·exact FQ.g16 _k94 4 u4 k3 k2 ut high.eq y0 wax0 wax1 q4 y1 y9 y5 q5 q1 y3 o1
          ·exact FQ.g16 _k94 5 u4 u1 k3 k2 ut high.eq y0 wax0 wax1 q4 y9 y8 y5 q5 q1 o1
       ·exact FQ.g16 _k94 6 u4 u1 u3 k3 k2 x6 high.eq high.w2 y0 wax0 wax1 y8 y5 q5 y4 t6
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
      ·rcases step53 b (0) with q5|q5
       ·rcases step53 i (0) with q1|q1
        ·rcases step53 k (853) with y3|y3
         ·exact False.elim (FQ.f8 _k83 8 lm high.eq y0 wax0 y1 q6 q1 y3)
         ·exact FQ.g16 _k94 7 u4 u1 u6 u8 k2 ut high.eq y0 wax0 wax1 q4 y8 y5 q6 q5 y3
        ·exact False.elim (FQ.f3 _k79 4 u1 y1 q6 q1)
       ·exact False.elim (FQ.f4 _k80 0 u1 k3 y1 q6 q5)
      ·exact False.elim (FQ.f6 _k81 2 u1 u6 high.w2 y9 q6 q2)
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k94 8 u4 u1 u2 k3 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
    ·rcases fee73 with ⟨q0,q7,y5,_⟩
     ·exact FQ.g16 _k94 9 u4 u2 u3 k3 k2 ut ie lm high.eq y0 wax0 wax1 q4 y1 y8 y5
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k77 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g16 _k94 10 u4 u5 u1 u3 k3 k2 x8 uv av lm high.eq high.w2 y0 wax0 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k94 11 u4 u5 u1 u2 u3 k3 k2 ut high.eq high.w2 y0 wax0 q4 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k94 12 u4 u5 u1 u3 k3 k2 ut lm high.eq high.w2 high.w5 y0 wax0 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k94 13 u4 u5 u1 u2 k3 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k94 14 u4 u5 u2 u3 k3 k2 ut ie lm high.eq y0 wax0 q4 y1 y8 q7
    ·rcases h.mains60 high with ⟨q4,y1⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8⟩|⟨q4,y1,y9,y8,t0⟩|⟨q4,y1,y9,y8,t0⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k77 0 q4 q0)
      ·rcases fee73 with ⟨q6,q2⟩
       ·exact FQ.g16 _k94 15 u4 u5 u1 u3 k3 k2 x8 uv av lm high.eq high.w2 y0 ge8 q7 q2
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k95 0 u4 u5 u1 u2 u3 k3 k2 ut high.eq high.w2 y0 ge8 q4 y9 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k95 1 u4 u5 u1 u3 k3 k2 ut lm high.eq high.w2 high.w5 y0 ge8 q4 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k95 2 u4 u5 u1 u2 k3 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
     ·rcases fee73 with ⟨q0,q7⟩
      ·exact FQ.g16 _k95 2 u4 u5 u1 u2 k3 k2 ut ie lm high.eq y0 ge8 q4 y1 y8 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,y1⟩|q4
   ·exact FQ.g16 _k95 3 u5 u1 u6 u2 k4 k5 k2 x9 ut av la high.eq y0 o5 y2 q4
   ·exact FQ.g16 _k95 4 u1 u6 u2 k4 k5 k2 x9 ut av la high.eq y0 o5 y2 q4 y1
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8⟩|⟨q0,q7,y5,q8,m3⟩|⟨q0,q7,y5,q8,m3⟩
    ·rcases h.cash67 with q6|⟨q6,q2⟩
     ·exact False.elim (FQ.f1 _k77 0 q0 q6)
     ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
      ·exact FQ.g16 _k95 5 u5 u1 u3 k3 k2 x8 av lm high.eq high.w2 y0 o5 y2 q4 q2 q5
      ·exact False.elim (FQ.f1 _k77 0 q0 t8)
    ·rcases step53 p (1653) with q6|q6
     ·exact FQ.g16 _k95 6 u5 u2 u3 k3 k2 ut high.eq y0 o5 y2 q4 q0 q7 y5 q8 q6
     ·rcases h.vCases with q5|⟨q5,y4,o0,o7,t8,t6⟩
      ·rcases step53 k (1450) with q1|q1
       ·exact FQ.g16 _k95 7 u5 u1 u8 k3 k2 ut lm y0 o5 y2 q4 q0 y5 q6 q5 q1
       ·exact FQ.g16 _k95 8 u5 u1 u8 k3 k2 ut high.eq y0 o5 y2 q4 q0 y5 q8 q5 q1
      ·exact FQ.g16 _k95 9 u5 u1 u3 k3 k2 x6 high.eq high.w2 y0 o5 y2 q4 q8 q5 y4 t6
    ·rcases h.vCases with q6|⟨q6,q2,y6,t1,t9,t5⟩
     ·exact FQ.g16 _k95 10 u5 u1 u8 k3 k2 ut lm high.eq y0 o5 y2 q4 q0 q7 q8 q6
     ·exact False.elim (FQ.f6 _k81 2 u1 u6 high.w2 y5 q6 q2)
    ·exact FQ.g16 _k95 11 u5 u1 u2 k3 k2 ut ie lm high.eq y0 o5 y2 q4 q0 q7 q8
    ·exact FQ.g16 _k95 12 u5 u2 u3 k3 k2 ut ie lm high.eq y0 o5 y2 q4 q0 q7 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,y1,y9⟩|q4
   ·exact FQ.g16 _k95 13 u5 u1 u6 u2 k4 k5 k2 x9 ut av la high.eq y0 o5 y2 q4
   ·exact FQ.g16 _k95 14 u1 u6 k4 k5 k2 x9 ut av lm la high.eq y0 o5 y2 q4 y1
   ·exact FQ.g16 _k95 15 u5 u1 u2 u3 k3 k2 x6 x8 av lm high.eq high.w2 y0 o5 y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g16 _k96 0 u5 u1 u6 k4 k5 k2 x9 ut av lm la high.eq high.w2 y0 o5 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofG25663x181

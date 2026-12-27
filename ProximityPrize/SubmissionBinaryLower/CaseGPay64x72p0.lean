import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F116_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def iu:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def iv:=m 4 (a (s v3 v4) v7)
def iw:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def ix:=s (m 8 v3) (m 4 v7)
def iy:=a (a (a (a (a (a (a (m 31311438699 (s v0 v1)) (m 14875553996 v1)) (m (-39999997000) v2)) (m 4179413535 v3)) (m 27221225125 (s v4 v5))) (m (-17837169011) v6)) (m (-5058393936) (s v7 v5))) (m 1591852005 v8)
def iz:=m 4 (a (s v0 v1) v2)
def iA:=m 2 (k 64)
def iB:=a (a iu (k 21)) (m 15 v15)
def iC:=a (a iu (k 31)) (m 15 v15)
def iD:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def iE:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def iF:=m 5 (a (a ix v16) v6)
def iG:=s (s ix (k 34)) (m 31 v0)
def iH:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def iI:=m (-2) (k 64)
def iJ:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def iK:=m 3 (k 64)
def iL:=m 5 (k 64)
def iM:=m 4 (a (s v4 v7) v5)
def iN:=s (m 4 v11) (m 2 (a v4 v0))
def iO:=s (s (s (a iF (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def iP:=s (a (m 3 v6) v2) (m 2 v0)
def iQ:=m 6 (k 64)
def iR:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def iS:=s v10 (m 2 v5)
def iT:=m 2 v11
def iU:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def iV:=m (-6) (k 64)
def iW:=m (-3) (k 64)
def iX:=m 2 (a (k 21) z1)
def fz:=L v0 z0
def fA:=L (k 2) v0
def gE:=L iA v0
def he:=E v0 (k 64)
def f7:=L (k 64) v0
def f8:=L (m 4 v0) v1
def hR:=L v1 (k 64)
def hX:=L v1 iA
def i7:=L v1 iK
def V:=L z0 v0
def gb:=L v1 (k 99)
def gi:=L (m 4 (a (k 24) z1)) (s v1 (m 2 v0))
def gq:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def gr:=L v1 z0
def gu:=L (a (s v0 (m 2 v1)) z1) v2
def gy:=L v2 (s v0 (m 2 v1))
def cu:=L iz z0
def cP:=E iz iA
def cQ:=L iK iz
def eU:=E iz (k 64)
def fJ:=L iA iz
def dN:=L iz (k 64)
def eY:=L iL iz
def eZ:=L (m 7 (k 64)) iz
def fP:=L (k 64) v1
def gR:=E v2 (s (a (m 2 v1) v0) v3)
def gV:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def h1:=L (m 2 (a (k 20) z1)) (s v3 v4)
def h6:=L v3 (k 42)
def cV:=L v0 z1
def hf:=E v2 (s (a (m 2 v1) v3) v4)
def hm:=E (m 4 (a (s v5 v4) v2)) iL
def hs:=L (s v4 v0) (m 2 (k 22))
def hw:=E v3 z1
def hx:=L (k 4) (s (m 2 v5) v2)
def dk:=L (a v1 v0) z1
def g:=L z0 v2
def f6:=L (k 64) v3
def hy:=L (a v1 v0) v4
def hz:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def hA:=L v5 (k 42)
def bG:=L z0 v1
def dl:=L (a v2 v1) z1
def hB:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def hC:=L (s v4 v0) (m 2 (k 21))
def hD:=L (k 3) v5
def cX:=L z0 v3
def hE:=L (k 64) v4
def hF:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def hG:=L (s v5 v0) (m 2 (k 20))
def hH:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def hI:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def hJ:=E v4 z1
def hK:=E v5 z1
def hL:=L (s v1 v2) v1
def hM:=L (a v4 v0) v5
def hN:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def hO:=L iX (s v6 v5)
def hP:=L (m 2 (a z1 z1)) (s v1 v2)
def hQ:=L v6 (k 44)
def g6:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def hS:=L (s (m 2 v5) (m 2 v2)) v6
def hT:=L v5 (a v7 v2)
def hU:=L iK iM
def hV:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def f9:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def e3:=L (k 64) v6
def g7:=L (a v7 z1) v5
def fa:=E v5 (s (a (m 2 v6) v2) v7)
def hW:=E iM (m 0 (k 64))
def hY:=E iM (m 1 (k 64))
def hZ:=E iM iL
def i0:=L v7 (k 44)
def i1:=L (a v1 v0) v2
def i2:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def i3:=E v6 (s (a (m 2 v4) v5) v3)
def g8:=E v4 (k 64)
def i4:=E (m 4 (a (s v7 v3) v6)) iQ
def i5:=L v7 (k 52)
def i6:=E v5 (s (a (m 2 v6) v7) v8)
def i8:=E (m 4 (a (s v4 v8) v5)) iL
def i9:=L (s v8 v0) (m 2 (k 22))
def g9:=L (k 3) v7
def ia:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def ib:=L (k 64) v5
def ic:=L (a v2 v0) v6
def ie:=E v4 (s (a (m 2 v5) v7) v8)
def ig:=E (m 4 (a (s v3 v8) v4)) iL
def ih:=L (m 2 (a (k 22) z1)) (s v8 v6)
def ii:=L v8 (k 46)
def ij:=L v1 (a z1 (s v1 v2))
def ik:=L (a v3 v0) v4
def il:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def im:=E v7 (s (a (m 2 v6) v1) v5)
def io:=E v6 (k 64)
def ip:=E (m 4 (a (s v8 v5) v7)) iQ
def iq:=L iX (s v5 v4)
def ga:=L v8 (k 53)
def ir:=L (s v1 v2) (m 2 z1)
def it:=E v3 (s (a (m 2 v4) v5) v6)
def gc:=E (m 4 (a (s v7 v6) v3)) iQ
def gd:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gf:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gg:=L (s v6 v0) (m 2 (k 21))
def gh:=L v8 (k 158)
def eH:=L (a v2 v0) v3
def eI:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def eJ:=E v7 (s (a (m 2 v5) v6) v4)
def eK:=E v5 (k 64)
def eL:=E (m 4 (a (s v8 v4) v7)) iQ
def eM:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def fB:=L (s v4 v3) (m 2 (k 21))
def cN:=L (a (k 42) z1) v4
def gj:=L v9 (k 99)
def gk:=L v10 (k 15)
def gl:=L v10 (k 27)
def gm:=L (s v9 (m 2 v1)) (m 4 (k 24))
def gn:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def go:=L v10 (k 48)
def gp:=L v9 (k 84)
def j:=T (a (a (a (a (a (a iy (m 1108141554 v9)) (m 1548139129 v10)) (m 10 v11)) (m 1388165671 v12)) (m 719632042 v13)) (m 375222774 v14)) z0
def c:=L z0 v8
def d:=L z0 v6
def q:=L z0 v4
def b:=L v1 v0
def B:=L z0 v11
def y:=L z0 v9
def b9:=L z0 v5
def i:=L (m 2 v5) v10
def b4:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def b5:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def da:=L z0 (a (a v3 v7) v0)
def e:=L z0 v12
def b6:=L z0 v13
def gs:=L z0 v14
def b1:=L (k 64) v11
def bC:=L (m 0 (k 64)) v14
def l:=L (n (k 64)) v12
def bk:=L (a v2 v5) z1
def db:=L v5 (a v3 v0)
def b7:=L (a (a v6 v0) v2) z1
def eN:=L (m 2 v2) (a v3 v0)
def fC:=L iv (n (k 64))
def eO:=L (m 3 iv) v13
def gv:=L iI v14
def gw:=L iv iI
def gx:=L (a iV (m 1 iv)) v14
def D:=L (a v0 v2) z1
def dc:=L (s (m 2 v7) (m 2 v0)) v15
def r:=E iv (k 64)
def M:=L (m (-4) (k 64)) v13
def J:=L iW v14
def o:=L v10 z0
def fD:=L (a (a ix v15) v6) (s (a (k 34) (m 31 v0)) z1)
def ba:=L v15 (a (a (m 2 v4) v0) z1)
def cO:=L (s (a (s (m 5 (a (a ix v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def eP:=L v3 (s v15 (m 2 v7))
def eQ:=L (s iw (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bD:=L v15 z1
def fE:=L z0 (a iB iU)
def eR:=L z0 (a iB iR)
def dD:=L (a v4 (m 2 v7)) (m 2 v15)
def gz:=L z0 (a iB iJ)
def fF:=L z0 (a (m 6 iB) iD)
def fG:=L z0 (a (m 12 iB) iE)
def I:=L z0 v10
def cv:=L (s iw (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dE:=L z0 (a iC iU)
def dF:=L z0 (a iC iR)
def dG:=L z0 (a iC iJ)
def dH:=L z0 (a (m 6 iC) iD)
def dI:=L z0 (a (m 12 iC) iE)
def eS:=L (s iw (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cw:=L (s iw (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def gA:=L v7 (a v4 v0)
def dd:=L v7 (n z1)
def dJ:=L z0 v15
def cx:=L (s iw (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def dK:=L (s (a (a (s (m 5 (a (a ix v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def gB:=L iS (m 4 (k 34))
def dL:=L (a (a iG v15) v6) v9
def fH:=L (a v2 (m 3 v5)) v15
def gC:=L (m 4 (a (k 34) z1)) iS
def dM:=L (s (m 5 iG) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cl:=E iv iA
def cy:=L (m (-8) (k 64)) v13
def bx:=L iV v14
def eT:=L iK iv
def fI:=L (m (-12) (k 64)) v13
def f:=T (a (a (a (a (a (a (a (a iy (m 40000000120 v6)) (m 1108141554 v9)) (m 1548139129 v10)) (m (-14280687504) v11)) (m 10 v12)) (m 1388165671 v13)) (m 719632042 v14)) (m 375222774 v15)) z0
def z:=L (n (k 64)) v13
def ci:=L (n v0) v3
def h:=L (a v0 v2) v6
def cR:=L (a (s (m 5 iG) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bz:=L (a (m (-12) (k 64)) (m 3 iv)) v14
def bo:=L (s iT v0) v4
def bK:=L (a iV (m 1 iv)) v15
def b2:=E v11 (k 64)
def eV:=L iv (m 64 (n (k 49)))
def gD:=L v7 (n (k 646))
def eW:=L (m 64 (a (n (k 49)) z1)) iv
def W:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bp:=L v5 z1
def bh:=L (s v11 (k 64)) v8
def gF:=L z0 iv
def bd:=L iV v15
def bE:=L (m (-12) (k 64)) v14
def cm:=L iA v11
def cj:=E v8 v11
def cS:=E v11 iK
def cT:=L iT (m 3 v8)
def eX:=L (m 4 (k 64)) v11
def dO:=L (m 4 (k 64)) v8
def dP:=L v11 v4
def dQ:=L (a (k 64) v6) v4
def gG:=L iA iv
def fK:=L (s (m 3 iv) (m 15 (k 64))) v14
def dR:=L (m 2 v5) (a v4 v0)
def bF:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def gH:=L (m 2 v2) v4
def gI:=L (m 4 (k 64)) v13
def dS:=L (m 9 (k 64)) v14
def fL:=L iQ v15
def de:=E iv iK
def cz:=L (m (-4) (k 64)) v15
def fM:=L (a (k 57) z1) v4
def bA:=L v5 z0
def gJ:=L v3 (k 35)
def bL:=L v2 z0
def gK:=L (a (k 35) z1) v3
def f0:=E iv iL
def cA:=L (m 0 (k 64)) v15
def gL:=L (m 2 (a (k 22) z1)) (s v4 v6)
def fN:=L z1 v5
def fO:=L (k 2) v10
def gM:=L (a (k 46) z1) v4
def b0:=L z0 v16
def bb:=L (a (a iG v16) v6) v9
def gN:=L v9 (k 2509)
def cB:=E v11 iA
def fQ:=L (a (k 2509) z1) v9
def gO:=L (a (n (k 646)) z1) v7
def f1:=E v2 z1
def f2:=E v16 z1
def b3:=L (a v2 (m 3 v5)) v16
def gP:=L (a (s iF (m 18 v10)) (m 10 v5)) v9
def fR:=L iv z0
def cU:=L (a iT v16) (a v7 v4)
def f3:=L v7 v4
def gQ:=L iL iv
def bj:=L (m (-4) (k 64)) v14
def df:=L (m 7 (k 64)) iv
def fS:=L (m (-5) (k 64)) v14
def dg:=L iN v16
def gS:=L v16 (k 64)
def dT:=L iA v13
def fT:=L iA v14
def gT:=L v16 iA
def fU:=L v16 (s (m 4 v11) (k 64))
def gU:=L (a v4 z1) v7
def U:=E v7 (s (a iT v16) v4)
def gW:=L (m (-9) (k 64)) v14
def gX:=L v4 (k 57)
def fV:=L (k 3) v16
def gY:=E iv (m 4 (k 64))
def bS:=L iI v15
def gZ:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def h0:=L (s v4 v6) (m 2 (k 22))
def fW:=L (a (k 44) z1) v4
def bn:=G (m 2 (s (m 3 v4) iT)) (a (m 3 (s v16 v0)) v6)
def bl:=E iv iQ
def bm:=L iW v15
def bB:=L (s (a (a (s iF (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cC:=L (s v4 v6) (m 2 (k 21))
def h2:=L iS (m 4 (k 23))
def h3:=L (a (k 99) z1) v10
def f4:=L (a (k 52) z1) v3
def h4:=L (m 4 (a (k 23) z1)) iS
def h5:=L v7 (k 85)
def fX:=L (a (k 85) z1) v7
def h7:=L v10 (k 96)
def h8:=L (a (k 27) z1) v9
def h9:=L (a (k 96) z1) v10
def cD:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def fY:=L v9 (k 48)
def ha:=L v10 (k 84)
def dh:=L (a (k 53) z1) v3
def di:=L iX (s v4 v6)
def dU:=L v3 (k 53)
def hb:=L (a (k 48) z1) v9
def f5:=L iP iH
def hc:=L (a (k 158) z1) v9
def cW:=L (s iO (m 20 iH)) (m 2 v9)
def fZ:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def bM:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def dV:=L v6 z1
def hd:=L (k 2) iP
def dW:=L (s iO (m 20 iP)) (m 2 v9)
def dX:=L iH z0
def dY:=L (s (s (a iF (m 35 v6)) (k 25)) (m 21 v0)) v9
def dZ:=L (m (-8) (k 64)) v14
def e0:=L (m 8 (k 64)) iv
def hg:=L iv (m 9 (k 64))
def hh:=E iv (m 10 (k 64))
def e1:=L (m 11 (k 64)) iv
def hi:=L iv (m 15 (k 64))
def hj:=L (m 17 (k 64)) iv
def cn:=L (m 4 (s (s (a v16 iT) v7) v4)) v17
def hk:=L v17 (k 64)
def hl:=L v17 iA
def hn:=L v17 iK
def dj:=L (s v17 (k 64)) v13
def ho:=E v3 (s v4 v7)
def hp:=L (s v16 (k 64)) v13
def g0:=L (a iI (m 2 v16)) v15
def e2:=L (a iW (m 3 v17)) v14
def g1:=L iN v17
def hq:=L (a v6 v5) (a v4 v0)
def hr:=L (m 4 v11) v13
def g2:=L (a iI (m 2 v17)) v15
def g3:=L (a iW (m 3 v18)) v14
def ht:=L (m 4 (s (s (a v16 iT) v7) v4)) v18
def g4:=L iN v18
def g5:=L (a iI (m 2 v18)) v15
def hu:=L v18 (s (m 4 v11) (k 64))
def hv:=L (m 4 v11) v18
def t:Int:=1500891096
def w:Int:=2878528168
def x:Int:=5552662684
def A:Int:=6367408020
def N:Int:=65743538812
def b8:Int:=44325662378
def bc:Int:=2216283108
def be:=-26342244615
def bf:Int:=4432566216
def bg:Int:=6192556516
def bi:Int:=38133105862
def bq:Int:=137021397676
def br:Int:=1439264084
def bs:Int:=16657988052
def bt:Int:=2776331342
def bu:Int:=4502673288
def bv:Int:=750445548
def bw:Int:=8635584504
def bH:Int:=197230616436
def bI:Int:=3183704010
def bJ:Int:=6648849324
def bN:Int:=132976987134
def bO:Int:=1548139129
def bP:Int:=181139473761
def bQ:Int:=1979124779
def bR:Int:=22162831080
def bT:Int:=114399317586
def bU:Int:=19102224060
def bV:Int:=443256623780
def bW:Int:=66488493240
def bX:Int:=1246980399156
def bY:Int:=22513366440
def bZ:Int:=32871769406
def ca:Int:=43177922520
def cb:Int:=465458988676
def cc:Int:=487661353572
def cd:Int:=498491728608
def ce:Int:=76691685452
def cf:Int:=82789467384
def cg:Int:=83289940260
def ch:Int:=92888347740
def ck:Int:=88651324756
def co:Int:=12317076628
def cp:Int:=22162831189
def cq:Int:=31837040100
def cr:Int:=33244246620
def cs:Int:=44325662596
def ct:Int:=53426462184
def cE:Int:=100968401384
def cF:Int:=1108141554
def cG:Int:=13297698648
def cH:Int:=169928216364
def cI:Int:=22550985780
def cJ:Int:=2884427087
def cK:Int:=4179413535
def cL:Int:=81276892044
def cM:Int:=88651324436
def cY:Int:=113589451557
def cZ:Int:=14392640840
def d0:Int:=1732146522
def d1:Int:=22080357052
def d2:Int:=25242100346
def d3:Int:=27763313420
def d4:Int:=3096278258
def d5:Int:=422573357584
def d6:Int:=62801277102
def d7:Int:=7504455480
def d8:Int:=79026733845
def d9:Int:=908715612456
def dm:Int:=111053253680
def dn:Int:=127348160400
def dp:Int:=1314870776240
def dq:Int:=1388165671
def dr:Int:=1591852005
def ds:Int:=19066552931
def dt:Int:=221628311890
def du:Int:=28692355871
def dv:Int:=30017821920
def dw:Int:=375222774
def dx:Int:=4317792252
def dy:Int:=54185854672
def dz:Int:=57570563360
def dA:Int:=719632042
def dB:Int:=8328994026
def dC:Int:=95511120300
def e4:=-908715612456
def e5:Int:=0xf289b79860
def e6:Int:=0xf5e487d63c
def e7:Int:=103439723124
def e8:Int:=10625122732
def e9:Int:=11081415976
def ea:Int:=11256683220
def eb:Int:=1208926114524
def ec:Int:=125602553768
def ed:Int:=132976987788
def ee:Int:=139575193764
def ef:Int:=16435884703
def eg:Int:=183900855924
def eh:Int:=18577669548
def ei:Int:=20336546637
def ej:Int:=21588961260
def ek:Int:=219485316487
def el:Int:=222534207453
def em:Int:=2251336644
def en:Int:=232729494338
def eo:Int:=25429658999
def ep:Int:=272552180244
def er:Int:=31400638551
def es:Int:=328717694060
def et:Int:=369393696956
def eu:Int:=430385338065
def ev:Int:=442350725817
def ew:Int:=46444173870
def ey:Int:=47755560150
def ez:Int:=50755341996
def eA:Int:=62691203025
def eB:Int:=728926150524
def eC:Int:=738761036
def eD:Int:=85996159192
def eE:Int:=90142024476
def eF:Int:=91306489448
def eG:Int:=9551112030
def fb:=-19102224060
def fc:=-25177636403
def fd:=-302905204152
def fe:=-526844892300
def ff:=-95511120300
def fg:Int:=109660955860
def fh:Int:=110731681488
def fi:Int:=113249608548
def fj:Int:=120057048189
def fk:Int:=123851130320
def fl:Int:=133821903279
def fm:Int:=138816567100
def fo:Int:=145515227085
def fp:Int:=145831579020
def fq:Int:=151181460772
def fr:Int:=159185200500
def fs:Int:=1643588470300
def ft:Int:=206915519454
def fu:Int:=218973145672
def fv:Int:=265953973308
def fw:Int:=288156338292
def fx:Int:=480294987336
def fy:Int:=777178654864
@[reducible] def c0:List FQ.C:=[p [fz,fA] [1,1],p [fA,fz] [1,1],p [gE,he] [1,1]]
@[reducible] def c1:List FQ.C:=[p [f7,f8,hR] [4,1,1],p [f7,f8,hX] [4,1,1],p [f7,f8,i7] [4,1,1],p [V,gb,gi] [2,1,1],p [V,gq,gr] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gu,gy] [1,1],p [cu,cP] [1,-1],p [cu,cQ] [1,1],p [eU,cu] [-1,1],p [eU,cP] [1,-1],p [eU,cQ] [1,1],p [fJ,dN] [1,1],p [fJ,cu] [1,1],p [cP,cQ] [1,1],p [cQ,cu] [1,1],p [cQ,dN] [1,1],p [cQ,cP] [1,1],p [eY,cu] [1,1],p [eY,dN] [1,1],p [eY,cP] [1,1],p [eZ,cu] [1,1],p [eZ,dN] [1,1],p [eZ,cP] [1,1]]
@[reducible] def c3:List FQ.C:=[p [V,fP,gR,gV,h1,h6] [2,2,-1,1,1,4]]
@[reducible] def c4:List FQ.C:=[p [cV,fP,hf,hm,hs,hw,hx] [10,12,-6,1,10,-6,2],p [V,dk,g,f6,hy,hz,hA] [3,2,3,4,1,1,6],p [cV,bG,dl,f6,hB,hC,hD] [5,3,3,4,1,6,3],p [cV,bG,dl,cX,hE,hF,hG] [5,3,3,3,4,1,6],p [cV,bG,hH,hI,hJ,hK] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [V,hL,f6,hM,hN,hO,hP,hQ] [3,3,4,3,1,2,3,8]]
@[reducible] def c6:List FQ.C:=[p [V,bG,dl,cX,g6,hS,hT,hU,hV] [1,51,43,2,2,1,4,1,1],p [V,dk,g,cX,f9,e3,g7,fa,hW] [14,6,1,2,2,2,5,-1,1],p [V,dk,g,cX,f9,e3,g7,fa,hY] [14,6,1,2,2,2,5,-1,1],p [V,dk,g,cX,f9,e3,fa,hZ,i0] [14,6,6,2,2,12,-6,1,10],p [V,dk,i1,i2,i3,g8,i4,i5] [12,8,4,4,12,8,-3,12]]
@[reducible] def c7:List FQ.C:=[p [cV,bG,dl,cX,g6,e3,i6,i8,i9,g9] [10,14,6,2,2,12,-6,1,10,6],p [V,bG,ia,ib,ic,ie,ig,ih,g9,ii] [14,2,2,12,6,-6,1,6,6,16],p [V,ij,ik,il,im,io,ip,iq,ga,ir] [3,1,3,1,4,4,-1,2,4,1],p [cV,bG,dl,it,g8,gc,gd,gf,gg,gh] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [V,bG,eH,eI,eJ,eK,eL,eM,fB,cN,gj,gk] [21,30,21,55,180,140,-30,3,49,19,12,3],p [V,bG,eH,eI,eJ,eK,eL,eM,fB,gl,cN,gm] [21,6,21,55,180,140,-30,3,49,3,19,12],p [V,bG,eH,eI,eJ,gn,eK,eL,eM,go,gp,ga] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c9:List FQ.C:=[p [j,c,d,V,q,b,B,y,b9,i,b4,b5,da,e,b6,gs] [1,dr,2162829489,1458332990,7221226625,ef,10,cF,2457829127,bO,10762191029,9237807471,cK,dq,dA,dw],p [j,c,d,V,q,b,y,b9,i,b4,b5,da,e,b6,b1,bC] [1,dr,2162829489,1458332990,7221226625,ef,cF,2457829127,bO,10762191029,9237807471,cK,dq,dA,10,dw],p [j,c,l,V,b,B,y,i,bk,db,b7,eN,da,fC,eO,gv] [4,A,x,5248337388,N,40,bf,bg,55760425212,20505786512,71348676044,16445443372,ck,18585640621,w,t],p [j,c,l,V,b,y,i,bk,db,b7,eN,da,fC,eO,b1,bC] [4,A,x,5248337388,N,bf,bg,55760425212,20505786512,71348676044,16445443372,ck,18585640621,w,40,t],p [j,c,l,V,b,B,y,i,bk,db,b7,eN,da,eO,gw,gx] [4,A,x,5248337388,N,40,bf,bg,55760425212,20505786512,71348676044,16445443372,ck,w,17084749525,t]]
@[reducible] def c10:List FQ.C:=[p [j,c,l,d,g,D,b,B,y,i,b5,dc,r,M,J,o,fD] [4,A,x,453184839998,2683868215482,1883452496154,N,40,bf,b8,480207853664,b8,-92830738291,w,t,bi,b8],p [j,c,l,g,D,q,b,B,ba,i,b7,r,M,J,o,cO,eP] [2,bI,bt,10673535918,58692997076,22162831298,bZ,20,51719861562,cp,31980532842,fc,br,bv,ds,eC,d6],p [j,c,l,d,g,D,q,b,B,i,b5,r,M,J,o,eQ,bD] [4,A,x,fg,250389349164,114858566596,cs,N,40,b8,cH,be,w,t,bi,bc,bR],p [j,c,l,d,g,q,b,B,ba,i,b7,b5,r,M,J,o,fE] [4,A,x,346415093396,ep,436,N,40,bR,b8,bq,cH,be,w,t,bi,bc],p [j,c,l,d,g,D,q,b,B,ba,i,b5,r,M,J,o,eR] [4,A,x,76416709240,ee,bq,cs,N,40,bR,b8,cL,be,w,t,bi,bc],p [j,c,l,d,g,D,q,b,B,i,b5,r,M,J,o,dD,gz] [4,A,x,142905202480,eg,bq,e9,N,40,b8,e7,be,w,t,bi,cr,bc],p [j,c,l,d,g,D,q,b,B,ba,i,b5,r,M,J,o,fF] [4,A,x,83804319600,ee,bq,cs,N,40,14775220720,b8,cL,be,w,t,bi,369380518],p [j,c,l,d,g,D,q,b,B,ba,i,b5,r,M,J,o,fG] [4,A,x,98579540320,169125635204,bq,cs,N,40,7387610360,b8,96052112764,be,w,t,bi,184690259],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cv,dE,bD] [80,dn,dm,794997697855,2965586202650,dp,800,fk,865956257980,597889168280,1319491376550,fe,dz,dv,42482054091,1843608069,1292897703420],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cv,dF,bD] [40,63674080200,55526626840,411325909445,1473575060980,657435388120,400,61925565160,377669886920,335816745520,632091567240,-263422446150,28785281680,15008910960,20319223011,1843608069,628012771020],p [j,c,l,d,g,q,b,B,ba,i,b7,b5,r,M,J,o,eR] [4,A,x,213438106916,ee,cs,N,40,bR,b8,bq,cL,be,w,t,bi,bc],p [j,c,l,d,g,q,b,B,i,b7,b5,r,M,J,o,cv,dG] [4,A,x,185734568066,117412362684,66488493676,N,40,b8,114858566596,cL,be,w,t,bi,cF,cF],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cv,dH,bD] [80,dn,dm,841087899580,2928714041270,dp,800,fk,743049053380,683924211500,1258037774250,fe,dz,dv,40638446022,614536023,1243734821580],p [j,c,l,d,g,q,b,B,ba,i,b7,b5,r,M,J,o,fF] [4,A,x,220825717276,ee,cs,N,40,14775220720,b8,bq,cL,be,w,t,bi,369380518],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cv,dI,bD] [560,891437122800,777372775760,5740126651540,20556306530960,9204095433680,5600,866957912240,5287378416880,4701434437280,8849281941360,-3687914246100,402993943520,210124753440,fw,1843608069,8718434471520],p [j,c,l,d,g,q,b,B,ba,i,b7,b5,r,M,J,o,fG] [4,A,x,235600937996,169125635204,cs,N,40,7387610360,b8,bq,96052112764,be,w,t,bi,184690259],p [j,c,l,d,g,D,q,b,B,i,b5,r,M,J,o,dD,eS] [4,A,x,43172462620,eg,bq,e9,N,40,b8,e7,be,w,t,bi,cr,bc],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cw,dE,bD] [40,63674080200,55526626840,645310831125,1836810218750,657435388120,400,61925565160,857798669900,15730890200,872155958730,-263422446150,28785281680,15008910960,14160684697,8002146383,1212876239590],p [j,c,l,d,g,D,q,b,B,ba,i,b5,r,M,J,o,fE] [4,A,x,209393695720,ep,bq,436,N,40,bR,b8,cH,be,w,t,bi,bc],p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cw,dF,bD] [80,dn,dm,658998903125,671633491040,3353534582180,dp,800,fk,755339773840,1264183134480,fe,dz,dv,20319223011,24006439149,1865602232370],p [j,c,l,d,D,q,b,B,ba,i,b5,gA,r,M,J,o,eR] [4,A,x,6629112358,bq,cs,N,40,bR,b8,11489295162,69787596882,be,w,t,bi,bc],p [j,c,l,d,g,q,b,B,i,b7,b5,r,M,J,o,cw,dG] [44,70041488220,61079289524,2647017395656,1823443935444,487582288556,723178926932,440,487582286158,1440746881196,0xf971582e44,-289764690765,31663809848,16509802056,419464164482,bJ,17730264864],p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cw,dH,bD] [160,254696320800,222106507360,1398019270080,1503309909740,6467004772870,2629741552480,1600,247702260640,1350636620020,2448344805130,-0xf554ce2918,115141126720,60035643840,40638446022,8002146383,3571161537080],p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cw,dI,bD] [1040,1655526085200,1443692297840,8927082327860,8731235383520,43115820785360,0xf8bd945a5f0,10400,1610064694160,9819417059920,0xef26d6d35d0,-6848983599900,748417323680,390231684960,fw,24006439149,24012764629320],p [j,c,l,d,V,q,b,B,ba,I,b9,b4,r,M,J,dd,dE] [4,A,x,141628304436,32906818688,67765391720,N,40,bR,bg,115674325404,102162825080,be,w,t,cH,bc],p [j,c,l,d,D,q,b,B,ba,I,b9,b4,r,M,J,dd,dF] [4,A,x,47267558380,55744505632,73474813456,N,40,bR,bg,15604157612,52127741184,be,w,t,cL,bc],p [j,c,l,d,D,q,dJ,b,B,I,b9,b4,r,M,J,dd,dG] [4,A,x,102674636080,33581674552,18067735756,bW,N,40,bg,37766988692,63209156724,be,w,t,cH,bc],p [j,c,l,d,D,q,b,B,ba,I,b9,b4,r,M,J,dd,dH] [4,A,x,54655168740,55744505632,73474813456,N,40,14775220720,bg,15604157612,52127741184,be,w,t,cL,369380518],p [j,c,l,d,D,q,b,B,ba,I,b9,b4,r,M,J,dd,dI] [4,A,x,62042779100,40969284912,80862423816,N,40,7387610360,bg,30379378332,59515351544,be,w,t,96052112764,184690259],p [j,c,l,d,q,b,B,I,b9,b7,b4,r,M,J,cx,dE,bD] [100,fr,fm,1365465095615,5087649511270,fs,1000,154813912900,1719676133840,322540919440,1967979626370,-658556115375,71963204200,37522277400,42482054091,12925023609,3102994022460],p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cx,dF,bD] [20,cq,d3,122418011175,167908372760,939979760600,es,200,30962782580,188834943460,316045783620,-131711223075,cZ,d7,6773074337,4308341203,517198615620],p [j,c,l,d,g,q,b,B,i,b7,b5,r,M,J,o,cx,dG] [20,cq,d3,1250033890990,919504279620,221628312980,es,200,dt,685106988380,517198615620,-131711223075,cZ,d7,190665529310,3324424662,7756990878]]
@[reducible] def c11:List FQ.C:=[p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cx,dH,bD] [120,191022240600,166579880520,777591479080,0xfea0a80b0c,5510628327510,1972306164360,1200,185776695480,0xf3bcb206dc,1853191289690,-790267338450,86355845040,45026732880,40638446022,4308341203,3017024869660],p [j,c,l,d,D,q,b,B,I,b9,b4,r,M,J,cx,dI,bD] [800,1273481604000,1110532536800,4982887271060,6716334910400,37599190424000,0xbf56c0e30e0,8000,1238511303200,7553397738400,0xb7f67dddaa0,-5268448923000,575705633600,300178219200,fw,12925023609,20687944624800],p [j,c,l,d,g,D,dJ,b,B,b4,b5,dc,r,M,J,dK,gB] [4,A,x,253719358316,476450227052,30639808492,5312561475,N,40,33700539646,269204663634,16850269605,-48505075695,w,t,bf,11537708348],p [j,c,l,d,g,D,q,b,B,dL,fH,b4,b5,r,M,J,gC] [4,A,x,54710171186,255734501432,168049361188,39436803354,N,40,bf,bf,31484256538,eE,-13044545967,w,t,bg],p [j,c,l,d,g,D,b,y,i,b5,dc,r,M,b1,bC,o,fD] [4,A,x,453184839998,2683868215482,1883452496154,N,bf,b8,480207853664,b8,-92830738291,w,40,t,bi,b8],p [j,c,l,g,D,q,b,ba,i,b7,r,M,b1,bC,o,cO,eP] [2,bI,bt,10673535918,58692997076,22162831298,bZ,51719861562,cp,31980532842,fc,br,20,bv,ds,eC,d6],p [j,c,l,d,g,D,q,b,ba,i,b5,r,M,b1,bC,o,eQ] [4,A,x,fg,ep,bq,436,N,bR,b8,cH,be,w,40,t,bi,bc],p [j,c,l,d,q,b,ba,i,b7,b4,r,M,b1,bC,o,cO,cv] [20,cq,d3,341669500025,274995992570,es,307861025280,65658401140,488060118500,155969910750,-129662769665,cZ,200,d7,34695618560,409690682,10466879517],p [j,c,l,d,g,D,q,b,i,b5,r,M,b1,bC,o,dD,eS] [4,A,x,43172462620,eg,bq,e9,N,b8,e7,be,w,40,t,bi,cr,bc],p [j,c,l,d,q,b,ba,i,b7,b4,r,M,b1,bC,o,cO,cw] [100,fr,fm,2249136275170,903970384585,fs,2271986692590,903970379135,3591657339370,204171180315,-578534651545,71963204200,1000,37522277400,749156466235,16004292766,er],p [j,c,l,d,q,b,ba,i,b7,b4,r,M,b1,bC,o,cO,cx] [80,dn,dm,1872577176755,785977584770,dp,2068794462480,785977580410,2998928425700,100535667150,-483761480270,dz,800,dv,662126450090,8616682406,er],p [j,c,l,d,g,D,q,dJ,b,dL,b4,b5,r,M,b1,bC,dK] [4,A,x,140314116089,362132398991,fj,9565867095,e8,N,cJ,36584966733,164452702668,-25429658999,w,40,t,bO],p [j,c,l,g,D,q,b,B,ba,i,dM,b7,cl,cy,o,bx,eP] [2,bI,bt,67558135690,111883791668,218,bZ,20,d6,26595397405,eC,35674338022,fc,br,41229384011,bv,d6],p [j,c,l,d,g,D,q,b,B,ba,i,b5,cl,cy,o,bx,eQ] [4,A,x,fg,ep,bq,436,N,40,bR,b8,cH,be,w,bi,t,bc],p [j,c,l,g,D,q,b,B,ba,I,b9,dM,b4,cl,cy,bx,cv] [20,cq,d3,328424326284,519606301014,114266200225,es,200,314006385510,21130206212,160645053306,409690682,304408982635,-129662769665,cZ,d7,10466879517],p [j,c,l,d,g,D,q,b,B,i,b5,cl,cy,o,bx,dD,eS] [4,A,x,43172462620,eg,bq,e9,N,40,b8,e7,be,w,bi,t,cr,bc],p [j,c,l,g,D,q,b,B,ba,i,dM,b7,cl,cy,o,bx,cw] [100,fr,fm,823988182352,3197274174007,628012781920,fs,1000,2512051084080,1204167316046,16004292766,1626713708345,-578534651545,71963204200,1433456429530,37522277400,er],p [j,c,l,g,D,q,b,B,ba,i,dM,b7,cl,cy,o,bx,cx] [80,dn,dm,462413210962,2392442642837,628012779740,dp,800,2198044698570,938213341996,8616682406,1269970328125,-483761480270,dz,0xedc2088cec,dv,er],p [j,c,l,d,g,D,q,dJ,b,B,dL,b4,b5,cl,cy,dK,bx] [4,A,x,140314116089,362132398991,fj,9565867095,e8,N,40,cJ,36584966733,164452702668,-25429658999,w,bO,t],p [j,c,l,d,g,q,b,B,dL,b7,b4,b5,dc,eT,fI,dK,bx] [4,A,x,239120918814,319631908063,30816112559,N,40,cJ,fj,36584966733,143202457204,e8,eo,w,bO,t],p [j,c,l,d,g,b,B,i,fH,b7,b4,b5,dc,eT,fI,cO,bx] [4,A,x,265151379872,307100125664,N,40,bg,12385113468,203509890916,19555435660,106047118980,9777717612,18954634255,w,1477522072,t],p [f,c,z,g,D,ci,b,e,i,h,cR,bz,bo,bK,o,b2,eV] [2,bI,bt,67558135908,103232467690,d6,bZ,20,26595397405,44325662218,eC,br,218,bv,41229384011,28561374572,1154764348],p [f,c,z,g,D,b,e,i,b1,h,cR,bz,bo,bK,o,gD,eW] [4,A,x,135116271816,206464935380,N,40,53190794810,194082359264,cM,1477522072,w,125602554640,t,82458768022,125602554204,29091109855],p [f,z,V,b,W,e,y,bp,i,bk,bh,b1,h,bz,bo,gF,bd] [4,x,cI,ct,co,40,bf,dy,bg,d1,A,fq,cM,w,cE,6656459725,t],p [f,z,V,b,W,e,y,bp,i,bk,bh,b1,h,r,bE,bd,bo] [4,x,cI,ct,co,40,bf,dy,bg,d1,A,fq,cM,bQ,w,t,cE],p [f,z,V,b,W,e,y,bp,i,bk,h,r,bE,cm,bo,cj,bd] [4,x,cI,ct,co,40,bf,dy,bg,d1,cM,bQ,w,fq,cE,-6367408020,t],p [f,z,V,b,W,e,y,bp,i,bk,h,r,bE,bo,cS,cT,bd] [4,x,cI,ct,co,40,bf,dy,bg,d1,cM,bQ,w,cE,-149058991432,2122469340,t],p [f,z,V,b,W,e,y,bp,i,bk,h,r,bE,bo,eX,dO,bd] [4,x,cI,ct,co,40,bf,dy,bg,d1,cM,bQ,w,cE,144814052752,A,t],p [f,V,b,W,e,y,bp,i,bh,b1,h,dP,dQ,gG,fK,b6,bd] [4,145599744216,ct,co,40,bf,76266211724,bg,A,28132702336,fh,78888044332,d1,6656459725,w,x,t],p [f,c,d,q,b,W,e,y,I,dR,h,bF,gH,b2,gI,dS,fL] [2,bI,37617737614,3992411433,du,cK,20,bc,d4,cp,6707924604,bQ,24328958070,28561375008,bt,br,bv],p [f,c,z,g,bG,W,e,y,I,h,b2,de,bx,cz,fM,bA,gJ] [3,4775556015,4164497013,160385581559,4166615699,53474269808,30,3324424662,4644417387,66488493327,42842062512,-9574772000,2158896126,1125668322,119962763375,66488493567,132709387011],p [f,c,z,d,V,b,e,y,I,b2,de,bx,cz,fM,bA,bL,gK] [1,dr,dq,22162831109,14875553996,ef,10,cF,bO,14280687504,1264598484,dA,dw,cp,cp,39999997000,9237807471]]
@[reducible] def c12:List FQ.C:=[p [f,c,z,d,V,b,W,e,y,I,h,b2,f0,bC,cA,gL,bA] [4,A,x,78888044332,145599744216,ct,co,40,bf,bg,fh,57122750016,bQ,w,t,cE,ck],p [f,c,z,d,V,b,W,e,y,bk,b2,f0,bC,cA,fN,fO,gM] [4,A,x,cM,34868062728,ct,co,40,bf,fh,57122750016,bQ,w,t,22080356732,bg,cE]]
@[reducible] def c13:List FQ.C:=[p [f,z,g,D,b0,ci,b,e,bb,i,bh,h,bz,bo,bK,o,gN,eV] [8,11105325368,0xf38ca92a59,1157097449842,31636826879,453544382316,131487077624,80,31636826879,ck,12734816040,208939475751,5757056336,ez,3001782192,76266211724,22771694447,21480663551],p [f,z,g,D,b0,ci,b,e,bb,i,bh,b1,h,bz,bo,bK,o,eW] [2,bt,39485216540,72943265214,bc,45071012238,bZ,20,bc,cp,bI,45543388894,46541945326,br,35460529946,bv,ds,322757724],p [f,z,g,D,b0,ci,b,e,bb,i,h,cR,bz,bo,bK,o,cB,cj] [2,bt,45617613296,79559798556,d0,48944104926,bZ,20,d0,23131104361,46057808740,161378862,br,27714344570,bv,23907918791,-30051018142,-3183704010],p [f,z,g,D,b0,ci,b,e,bb,i,h,cR,bz,bo,bK,o,cS,cT] [2,bt,45617613296,79559798556,d0,48944104926,bZ,20,d0,23131104361,46057808740,161378862,br,27714344570,bv,23907918791,-28989783472,1061234670],p [f,z,g,D,b0,ci,b,e,bb,i,h,cR,bz,bo,bK,o,eX,dO] [2,bt,45617613296,79559798556,d0,48944104926,bZ,20,d0,23131104361,46057808740,161378862,br,27714344570,bv,23907918791,26867314132,bI],p [f,z,b0,ci,b,e,bb,i,bh,h,bz,bo,bK,o,fQ,gO,bL,eV] [152,211001181992,cI,3988953464636,2498254474856,1520,cI,1684375170364,241961504760,3391301314348,109384070384,964351497924,57033861648,1449058022756,145886530428,2314194899684,2688698229652,408132607469],p [f,z,b0,ci,b,e,bb,i,bh,b1,h,bz,bo,bK,o,fQ,bL,eW] [38,52750295498,5637746445,418689641238,624563618714,380,5637746445,421093792591,60490376190,1157097449842,847825328587,27346017596,819636599402,14258465412,362264505689,36471632607,672174557413,42604029363],p [f,z,D,b,e,bb,b9,db,bh,b1,h,cR,bz,bo,bK,o,f1,f2] [1,dq,39779899278,ef,10,866073261,1340948102,24472052463,dr,15025509071,23028904370,80689431,dA,13857172285,dw,388407215,-22808806648,-866073261],p [f,z,g,D,ci,b,e,y,bb,b3,db,bh,b1,h,bz,bo,bK,gP] [18,24986982078,251544712477,526910963539,125601476686,295845924654,180,3287737000,15110671843,22851367488,314895467648,28653336090,386651943918,421782327450,12953376756,307525491450,6754009932,bO],p [f,z,d,g,b0,b,W,e,y,I,b3,bh,b1,h,fR,bz,cU,bK] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,dC,e6,cf,29092339761,ca,d9,bY],p [f,z,d,g,b0,b,W,e,y,I,b3,bh,b1,h,fR,bz,cU,bd] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,dC,e6,cf,51605706201,ca,d9,bY],p [f,z,d,g,b0,b,W,e,y,I,b3,bh,b1,h,r,bE,bd,cU] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,dC,e6,cf,bP,ca,bY,d9],p [f,z,d,g,b0,b,W,e,y,I,b3,h,r,bE,cm,cU,cj,bd] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,bP,ca,e6,d9,ff,bY],p [f,z,d,g,b0,b,W,e,y,I,b3,h,r,bE,cU,cS,cT,bd] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,bP,ca,d9,-0xee7ae52858,cq,bY],p [f,z,d,g,b0,b,W,e,y,I,b3,h,r,bE,cU,eX,dO,bd] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,bP,ca,d9,960589974672,dC,bY],p [f,z,V,b,e,bb,bp,i,bk,b3,bh,h,dP,dQ,f3,fK,eT,bd] [4,x,35342271836,N,40,bf,20650699840,bg,42317813236,bf,A,fi,ez,20165717896,eE,w,21680130471,t],p [f,z,V,b,e,bb,bp,i,bk,b3,bh,h,dP,dQ,f3,gQ,bj,bd] [4,x,35342271836,N,40,bf,20650699840,bg,42317813236,bf,A,fi,ez,20165717896,eE,13044545967,w,t],p [f,z,V,b,e,bb,bp,i,bk,b3,bh,h,dP,dQ,f3,df,bE,bd] [4,x,35342271836,N,40,bf,20650699840,bg,42317813236,bf,A,fi,ez,20165717896,eE,13044545967,w,t],p [f,c,d,b,W,e,y,bp,i,bk,b1,h,bF,b6,fS,dg,gS,cz] [2,bI,9296368111,du,cK,20,bc,17796559225,d4,ei,72407026376,35029294107,bQ,bt,br,d2,d2,bv],p [f,c,d,b,W,e,y,bp,i,bk,b1,h,bF,dT,fT,dg,gT,cA] [2,bI,9296368111,du,cK,20,bc,17796559225,d4,ei,72407026376,35029294107,bQ,bt,br,d2,d2,bv],p [f,c,d,b,W,e,y,bp,i,bk,h,bF,b2,dT,dS,dg,fU,cA] [2,bI,9296368111,du,cK,20,bc,17796559225,d4,ei,35029294107,bQ,28561375008,bt,br,d2,d2,bv],p [f,c,g,b0,bG,W,e,y,I,b3,b1,h,gU,U,cl,b6,gW,bd] [12,bU,730193650992,151274201994,16666462796,213897079232,120,cG,eh,ck,308482803452,fv,290912021294,-239925526750,94410299011,bs,bw,bu],p [f,c,z,g,b0,bG,W,e,y,I,b3,b1,h,U,de,bx,cz,gX] [12,bU,bs,730193650992,442186223288,16666462796,213897079232,120,cG,eh,ck,890306846040,fv,-530837548044,94410299011,bw,bu,581824042588],p [f,c,z,V,b,W,e,y,I,b1,h,U,de,bx,cz,bA,f1,f2] [20,cq,d3,415660133052,166163909536,162553784524,200,bR,30962782580,320196658224,443256622180,fd,60379824587,cZ,d7,bV,-293471820276,fd],p [f,c,z,d,b,W,e,y,bp,bk,b1,h,U,de,bx,cz,fO,fV] [20,cq,d3,415660133052,166163909536,162553784524,200,bR,321068311004,122188312776,320196658224,27596489128,fd,60379824587,cZ,d7,30962782580,302905204152],p [f,c,d,g,b0,b,W,e,y,I,b3,b1,h,U,gY,b6,J,bS] [60,dC,bX,ce,cb,cd,cc,600,bW,ch,bV,960589974672,cf,e4,bP,cg,ca,bY],p [f,c,z,b0,b,e,y,I,b1,gZ,U,f0,bC,cA,h0,fW,bL,bA] [4,A,x,22550986100,6241322828,40,bf,bg,47481438168,29751107992,-52302094092,10696140461,w,t,118402432428,132200676992,40995556032,ck],p [f,c,D,b,e,b3,bn,U,b2,bl,b6,bj,bm,bB,cC,h2,cN,bL] [36,57306672180,278496034584,591691849308,360,202203237876,909628194584,2726146825596,2327885623000,-436545681255,49973964156,25906753512,13508019864,39893095944,1906955594228,103839375132,1901480081840,959300619540],p [f,c,b,e,bb,U,b2,bl,b6,bj,bm,bB,cC,cN,bL,bA,h3,f4] [158,251512616790,2596869783074,1580,136132697176,330901038956,2918150703544,447982339689,219330176018,113701862636,59285198292,38953668356,3832628354178,6672553604128,6319999526000,3112190644302,88791308958,5099485008934],p [f,c,g,b,e,bb,b9,b3,b1,U,bl,b6,bj,bm,bB,cC,h4,h5] [316,503025233580,0x9eacdb4c7ac,5193739566148,3160,272265394352,64763015625600,23544077226124,41251853045160,-22882275148212,-1653777825089,438660352036,227403725272,118570396584,77907336712,7665256708356,177582617916,33743047243992],p [f,c,b,e,bn,U,b2,bl,b6,bj,bm,bB,cC,fX,bL,bA,f4,h7] [6,eG,98615308218,60,136132697176,441642338148,424438012616,22631859073,dB,dx,em,bJ,302353930450,368842424344,239999982000,66488493894,381557890462,17306562522],p [f,c,b,e,bn,U,b2,bl,b6,bj,bm,cC,h8,fX,bL,bA,f4,h9] [6,eG,98615308218,60,29751107992,89253323976,145186341008,59200530355,dB,dx,em,162728094646,bJ,295705081780,239999982000,bN,261878602630,9288834774]]
@[reducible] def c14:List FQ.C:=[p [f,c,b,e,bb,h,U,cD,b2,bl,b6,bj,bm,bB,bA,fY,ha,dh] [2030,3231459570150,33364845947090,20300,8035834033974,81199993910000,25238108277214,5485669240758,0x5c3b0ce4da74,0xd505250eadb,2817976312130,1460853045260,761702231220,3440454848648,0x9a0beb31eb6,9226761528002,0x9a8738096a2,0xf49a4f62bc2e],p [f,c,g,b,e,bb,h,U,cD,b2,bl,b6,bj,bm,bB,di,bA,dU] [32,50939264160,2586298478948,525948310496,320,23075416696,3866298382948,85000981856,844292723756,4004154858864,-951148016815,44421301472,23028225344,12007128768,12385113032,1383501358092,585359467728,2990842979292],p [f,c,g,b,e,bb,h,U,b2,bl,b6,bj,bm,bB,di,bA,fY,dh] [512,815028226560,10432199124,8415172967936,5120,1213499390892,20490430663124,2204308433452,0xaa8da09f458,2300705748897,710740823552,368451605504,192114060288,198161808512,6938752701864,9365751483648,844292723756,28977150193124],p [f,c,g,b,e,h,U,cD,b2,bl,b6,bj,bm,bB,di,bA,hb,dU] [32,50939264160,3716993897052,525948310496,320,4996993801052,61925565160,1213499390892,5434830694016,-1429962913257,44421301472,23028225344,12007128768,12385113032,1798858858620,585359467728,23075416696,5090705898628],p [f,c,d,V,b,e,bb,h,U,b2,bl,b6,bj,bm,bB,di,bA,dh] [4,A,6677538460,204395642479,N,40,cJ,159999988000,e8,78372995480,13027235985,x,w,t,bO,67401079292,73169933466,153827579936],p [f,c,g,b,e,bb,bp,h,U,cD,b2,bl,b6,bj,bm,bB,dU,fW] [16,25469632080,140231441064,262974155248,160,11537708348,292679733864,780231393064,42500490928,191562802196,0xfb65b596b0,-187344558805,22210650736,11514112672,6003564384,bg,342503691236,461167119364],p [f,c,d,V,b,e,bb,bk,U,b2,bl,b6,bj,bm,bB,fN,fV,dh] [8,12734816040,198552894336,88791308958,131487077624,80,5768854174,319999976000,-46150833828,21943832376,42904741793,11105325368,5757056336,3001782192,d4,173660109068,67401079292,375056239164],p [f,c,b,e,i,U,b2,bl,b6,bj,bm,o,f5,cN,bL,cC,hc,dU] [2,bI,bZ,20,cp,14875553996,58312483000,-4908580030,bt,br,bv,ds,14875553996,133277986584,65124440004,74076770210,bc,11275493050],p [f,c,D,b0,b,e,i,b2,b6,bj,bl,bm,o,cW,cN,bL,cC,dh] [2,bI,16790837276,11081415540,bZ,20,cp,28561375008,bt,br,2529196968,bv,ds,cF,44325662436,63209156724,44325662218,d6],p [f,c,V,b,e,i,h,U,b2,bl,b6,bj,bm,o,fZ,cW,bL,di] [4,A,99395312480,N,40,b8,132976987032,73882692642,204888135300,be,x,w,t,bi,51719861562,bc,27023000968,96045524158],p [f,c,D,b,e,I,h,U,bM,b2,bl,b6,bj,bm,cW,f1,f2,bA] [12,bU,eD,bH,120,eh,fv,ec,251205108844,d5,-79026733845,bs,bw,bu,bJ,-876770603876,59114060528,265953974268],p [f,c,dV,b0,b,e,i,bn,U,b2,bl,b6,bj,bm,o,hd,dW,bL] [12,bU,424505242513,654,bH,120,bN,192091047662,509784649092,d5,-79026733845,bs,bw,bu,bT,205532096841,bJ,818509047321],p [f,c,d,g,b,e,i,h,bn,U,b2,bl,b6,bj,bm,o,dX,dY] [12,bU,eF,eB,bH,120,bN,eb,et,e5,fy,-145515227085,bs,bw,bu,bT,ed,cG],p [f,c,z,d,g,b,e,bb,b3,h,bn,U,bM,b2,df,dZ,bB,bd] [4,A,x,18653355259,72696387693,N,40,cJ,24389977822,fl,53198811370,fp,18621123648,135990662576,eo,w,bO,t],p [f,c,z,g,b0,b,e,i,h,U,bM,b2,df,dZ,o,f5,cW,bd] [12,bU,bs,704778285492,26882098664,bH,120,bN,437946291692,ec,165208949652,d5,d8,bw,bT,eD,bJ,bu],p [f,c,z,dV,b,e,i,h,bn,U,bM,cD,b2,df,dZ,o,dW,bd] [12,bU,bs,fu,bH,120,bN,411064193028,91134670898,ft,50478189363,50478188055,d5,d8,bw,bT,bJ,bu],p [f,c,z,d,g,b,e,i,h,bn,U,b2,df,dZ,o,dX,dY,bd] [12,bU,bs,eF,eB,bH,120,bN,eb,et,e5,fy,fo,bw,bT,ed,cG,bu],p [f,c,z,d,g,b,e,bb,b3,h,bn,U,bM,b2,bE,e0,bB,bd] [4,A,x,18653355259,72696387693,N,40,cJ,24389977822,fl,53198811370,fp,18621123648,135990662576,w,eo,bO,t],p [f,c,z,g,b0,b,e,i,h,U,bM,b2,bE,e0,o,f5,cW,bd] [12,bU,bs,704778285492,26882098664,bH,120,bN,437946291692,ec,165208949652,d5,bw,d8,bT,eD,bJ,bu],p [f,c,z,D,b,e,i,h,bn,U,bM,cD,b2,bE,e0,o,dW,bd] [12,bU,bs,fu,bH,120,bN,192091047356,91134670898,ft,50478189363,50478188055,d5,bw,d8,bT,bJ,bu],p [f,c,z,d,g,b,e,i,h,bn,U,b2,bE,e0,o,dX,dY,bd] [12,bU,bs,eF,eB,bH,120,bN,eb,et,e5,fy,bw,fo,bT,ed,cG,bu],p [f,z,d,g,b0,b,W,e,y,I,b3,h,U,cB,cj,J,bS,hg] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,e4,-0xf5e487d63c,ff,ca,bY,bP],p [f,d,g,b0,b,W,e,y,I,b3,h,U,cB,cj,J,bS,hh,b6] [60,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,e4,-0xf5e487d63c,ff,ca,bY,bP,cg],p [f,z,d,g,b,e,bb,b3,h,bn,U,bM,cB,cj,J,bS,e1,bB] [4,x,18653355259,72696387693,N,40,cJ,24389977822,fl,53198811370,fp,18621123648,129623254556,-6367408020,w,t,eo,bO],p [f,z,dV,g,b,e,i,h,U,bM,cB,cj,J,bS,e1,o,fZ,cW] [12,bs,eD,581200301236,bH,120,bN,292836071972,ec,192091048316,403471133524,fb,bw,bu,d8,bT,59114060528,bJ],p [f,z,D,b,e,i,h,bn,U,bM,cD,cB,cj,J,bS,e1,o,dW] [12,bs,fu,bH,120,bN,192091047356,91134670898,ft,50478189363,50478188055,403471133524,fb,bw,bu,d8,bT,bJ],p [f,z,d,g,b,e,i,h,bn,U,cB,cj,J,bS,e1,o,dX,dY] [12,bs,eF,eB,bH,120,bN,eb,et,e5,758076430804,fb,bw,bu,fo,bT,ed,cG],p [f,z,d,g,b0,b,W,e,y,I,b3,h,U,cS,cT,J,bS,hi] [60,cg,bX,ce,cb,cd,cc,600,bW,ch,bV,cf,e4,-0xee7ae52858,cq,ca,bY,bP],p [f,d,b0,b,W,e,y,I,b3,h,bn,U,bM,cS,cT,J,bS,b6] [42,957418033831,79895197353,602539473291,87767684235,420,46541945268,65021843418,310279636646,65621795714,92200922967,-113572065098,238256926175,-40730803036,22285928070,30224545764,15759356508,58302958182],p [f,z,dV,g,b0,b,e,I,bb,b3,h,bn,U,cS,cT,J,bS,hj] [12,bs,205675447024,219181034158,31027963730,bH,120,eh,cG,ck,610529673402,125602554422,270426073428,197075363176,A,bw,bu,39133637901],p [f,z,d,b0,b,W,e,y,I,b3,bh,h,bn,U,bM,dO,J,bS] [42,58302958182,957418033831,79895197353,602539473291,87767684235,420,46541945268,65021843418,310279636646,3841053104,65621795714,92200922967,-113572065098,238256926175,63016731106,30224545764,15759356508]]
@[reducible] def c15:List FQ.C:=[p [f,c,d,g,b0,b,W,e,y,I,b3,b1,h,bF,b6,fS,cn,hk,cz] [30,ey,ev,ek,en,eu,eA,300,cr,ew,dt,fx,el,bP,41644970130,ej,cY,cY,ea],p [f,c,d,g,b0,b,W,e,y,I,b3,b1,h,bF,dT,fT,cn,hl,cA] [30,ey,ev,ek,en,eu,eA,300,cr,ew,dt,fx,el,bP,41644970130,ej,cY,cY,ea],p [f,c,d,g,b0,b,W,e,y,I,b3,b1,h,bF,dT,dS,cn,hn,cA] [30,ey,ev,ek,en,eu,eA,300,cr,ew,dt,fx,el,bP,41644970130,ej,cY,cY,ea],p [f,c,d,V,b0,b,W,e,y,I,b9,dR,h,bF,dj,b2,dS,cn,fL] [6,eG,11300765894,38798989175,33315976104,86077067613,12538240605,60,bJ,9288834774,58874963338,95925975236,121676220760,17042699705,dB,19052172816,dx,dB,em],p [f,d,b,W,e,y,bp,i,bk,bh,h,ho,hp,cm,g0,e2,dg,fU,g1] [1,5637746445,13356615546,3079269157,10,cF,7908717223,bO,11157835708,dr,16525084664,bQ,dq,4501193881,dw,dA,10462154047,8323542828,2158896126],p [f,d,V,b,W,e,y,b9,i,hq,bh,h,bF,cm,g0,e2,dg,hr,g1] [2,27806655470,ei,du,cK,20,bc,713728134,d4,38846833996,bI,55365840744,bQ,9002387762,bv,br,t,bt,dx]]
@[reducible] def c16:List FQ.C:=[p [f,d,g,b0,b,W,e,y,I,b3,bh,h,bF,b6,dj,cm,g2,g3,cn,ht] [30,ev,ek,en,eu,eA,300,cr,ew,dt,ey,el,bP,15335768793,26309201337,528050547486,ea,ej,48822567777,64766883780],p [f,d,V,b0,b,W,e,y,I,b3,dR,bh,h,bF,dj,cm,g2,g3,cn,g4] [18,158919257816,27401393695,101005820242,258231202839,37614721815,180,19946547972,27866504322,52974187526,120004199412,28653336090,240011702146,69138792267,24986982078,235001497626,6754009932,12953376756,38495001942,38860130268],p [f,d,g,b0,b,W,e,y,I,b3,bh,h,bF,dj,cm,g5,e2,g4,hu,cn] [6,84642093085,40069011219,40803820750,86077067613,12538240605,60,bJ,9288834774,b8,eG,48334893569,34313868713,dB,112136646414,em,dx,4785065098,282391810,21282370782],p [f,d,g,b0,b,W,e,y,I,b3,dR,bh,h,bF,dj,cm,g5,e2,hv,cn] [18,253926279255,101066773265,141551722642,258231202839,37614721815,180,19946547972,27866504322,113836726742,28710390588,28653336090,145004680707,102941606139,24986982078,336409939242,6754009932,12953376756,13508019864,63847112346]]
end _F116_0
private theorem _k0:FQ.allOk 1 _F116_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F116_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F116_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 5 _F116_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 6 _F116_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 7 _F116_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 8 _F116_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 9 _F116_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 11 _F116_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 15 _F116_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 16 _F116_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 16 _F116_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F116_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 17 _F116_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 17 _F116_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 18 _F116_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 19 _F116_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x154r14:MixRules62 .psi 64 ⟨31311438699,14875553996,-39999997000,4179413535,27221225125,-17837169011,-5058393936,0,1591852005,40000000120,1108141554,1548139129,-14280687504,10,1388165671,0,719632042⟩ 375222774:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.pay.pole.1;have m6:=h.pay.floor;have m7:=h.pay.pos;have m8:=h.q.he.1;have x0:=h.q.hv.1;have x1:=h.q.hv.2;have x2:=h.q.hc;have x3:=h.q.hL;have x4:=h.q.hi;have x5:=h.q.hr;have x9:=h.limit;have u0:=h.cz;have u1:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q6,o1,o8⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j2,j9⟩|⟨q1,q5,j2,j9,o2⟩
   ·exact FQ.g15 _k9 0 x2 m8 x4 x5 u1 u0 m7 un ut ezr erz kwz q6 o8 j9
   ·exact FQ.g15 _k9 1 x2 m8 x4 x5 u1 m7 un ut ezr erz kwz q6 o8 j9 o2
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5⟩|⟨q1,q5,j2⟩
   ·rcases h.fix with q0|⟨q0,q7,j7⟩
    ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
     ·exact FQ.g16 _k10 0 x2 x3 m8 x0 x1 u1 u0 m7 ut erz az q2 q6 q5 q0 q4
     ·exact False.elim (FQ.f1 _k0 0 q0 q4)
     ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q3)
      ·exact FQ.g16 _k10 1 x2 x3 x0 x1 x5 u1 u0 x9 ut ez q2 q6 q5 q0 q4 j3
      ·rcases h.zero67plus with q9|q9|q9|q9|⟨q9,y6⟩|q9|q9|q9
       ·exact False.elim (FQ.f1 _k0 0 q0 q9)
       ·exact False.elim (FQ.f3 _k2 0 j3 q9)
       ·exact FQ.g16 _k10 2 x2 x3 m8 x0 x1 x5 u1 u0 ut erz q2 q6 q5 q0 j5 q9
       ·exact FQ.g16 _k10 3 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q9
       ·exact FQ.g16 _k10 4 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 y6
       ·exact FQ.g16 _k10 5 x2 x3 m8 x0 x1 x5 u1 u0 ut erz q2 q6 q5 q0 j6 q9
       ·exact FQ.g16 _k10 6 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 q9
       ·exact FQ.g16 _k10 7 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 q9
      ·rcases h.alignedZero73 q3 j3 with ⟨q9,alignedPay⟩|⟨⟨q9,y6⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k10 8 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 3 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q8
       ·rcases alignedPay with q8|⟨q8,y4⟩
        ·exact FQ.g16 _k10 9 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 y6 q8
        ·exact FQ.g16 _k10 10 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 y4
       ·exact FQ.g16 _k10 11 x2 x3 m8 x0 x5 u1 u0 ut ez erz q2 q6 q5 q0 j5 q9
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k10 12 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 13 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q8
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k10 14 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 15 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q8
      ·exact FQ.g16 _k10 16 x2 x3 m8 x0 x1 x5 u1 u0 ut erz q2 q6 q5 q0 j6 j5
      ·rcases h.neg hz with q9|⟨q9,y6⟩
       ·rcases h.alignedZero73 q3 j3 with ⟨q8,alignedPay⟩|⟨⟨q8,y4⟩,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩|⟨q8,alignedPay⟩
        ·rcases alignedPay with j4|j4
         ·exact FQ.g16 _k10 17 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 q8 j4
         ·exact FQ.g16 _k10 18 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 j4
        ·rcases alignedPay with j4|⟨j4,o9⟩
         ·exact FQ.g16 _k10 19 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 y4 j4
         ·exact FQ.g16 _k10 20 x2 x3 m8 x1 x5 u1 u0 x9 ut erz hz.hw q2 q6 q5 q0 o9
        ·exact FQ.g16 _k10 21 x2 x3 m8 x0 x5 u1 u0 ut ez erz q2 q6 q5 q0 j5 q8
        ·rcases alignedPay with j4|j4
         ·exact FQ.g16 _k10 22 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 q8 j4
         ·exact FQ.g16 _k10 6 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 j4
        ·rcases alignedPay with j4|j4
         ·exact FQ.g16 _k10 23 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 q8 j4
         ·exact FQ.g16 _k10 7 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 j4
       ·rcases h.zero67 with q8|q8|q8|⟨q8,y4⟩|q8|q8|q8
        ·exact False.elim (FQ.f1 _k0 0 q0 q8)
        ·exact False.elim (FQ.f3 _k2 0 j3 q8)
        ·exact FQ.g16 _k10 24 x2 x3 m8 x4 x5 u1 u0 x9 m4 un ezr q2 q6 q5 q9 q8
        ·exact FQ.g16 _k10 25 x2 x3 m8 x1 x5 u1 u0 x9 m4 un ezr q2 q6 q5 q9 y4
        ·exact FQ.g16 _k10 26 x2 x3 m8 x1 x5 h.q.ha u1 u0 m4 un ezr q2 q6 q5 q9 q8
        ·exact FQ.g16 _k10 27 x2 x3 m8 x1 x5 u1 u0 x9 m4 un ezr q2 q6 q5 q9 q8
        ·exact FQ.g16 _k10 28 x2 x3 m8 x1 x5 u1 u0 x9 m4 un ezr q2 q6 q5 q9 q8
      ·rcases h.alignedZero73 q3 j3 with ⟨q9,alignedPay⟩|⟨⟨q9,y6⟩,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩|⟨q9,alignedPay⟩
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k10 29 x2 x3 m8 x5 u1 u0 m4 un ez ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 18 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q5 q0 q8
       ·rcases alignedPay with q8|⟨q8,y4⟩
        ·exact FQ.g16 _k10 30 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 y6 q8
        ·exact FQ.g16 _k10 10 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 y4
       ·exact FQ.g16 _k10 31 x2 x3 m8 x0 x5 u1 u0 ut ez erz q2 q6 q5 q0 j5 q9
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k11 0 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 13 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q8
       ·rcases alignedPay with q8|q8
        ·exact FQ.g16 _k11 1 x2 x3 m8 x1 x5 u1 u0 m4 un ezr q2 q6 q5 j5 q9 q8
        ·exact FQ.g16 _k10 15 x2 x3 m8 x0 x5 u1 u0 x9 ut ez erz q2 q6 q5 q0 q8
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q4)
     ·rcases splitGap53 h.modT (by decide) (34) with q3|q3
      ·exact FQ.g16 _k11 2 x2 x3 m8 x0 x1 h.q.ha u1 u0 ezr erz az q2 q6 q5 j1 q3
      ·exact FQ.g16 _k11 3 x2 x3 m8 x0 x1 x5 u1 u0 m6 av ezr erz q2 q6 q5 q3
   ·rcases h.fix with q0|⟨q0,q7,j7⟩
    ·rcases h.noGPay with q4|⟨q4,j1⟩|q4
     ·exact FQ.g16 _k11 4 x2 x3 m8 x0 x1 u1 m7 ut erz az q2 q6 q5 j2 q0 q4
     ·exact False.elim (FQ.f1 _k0 0 q0 q4)
     ·rcases h.zeros60 with ⟨q3,j3⟩|⟨q3,j3⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩|⟨q3,j3,j6,j5⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q3)
      ·exact FQ.g16 _k11 5 x2 x3 x0 x1 x5 u1 x9 ut ez q2 q6 q5 j2 q0 q4 j3
      ·exact FQ.g16 _k11 6 x2 x3 m8 x0 x1 x5 u1 x9 ut erz q2 q6 q5 j2 q0 j5
      ·exact FQ.g16 _k11 7 x2 x3 m8 x5 u1 x9 ut ez ezr q2 q6 q5 j2 q0 q4 j5
      ·exact FQ.g16 _k11 8 x2 x3 m8 x0 x1 x5 u1 ut erz q2 q6 q5 j2 q0 j6 j5
      ·exact FQ.g16 _k11 9 x2 x3 m8 x5 u1 x9 ut ez ezr q2 q6 q5 j2 q0 q4 j5
      ·exact FQ.g16 _k11 10 x2 x3 m8 x5 u1 x9 ut ez ezr q2 q6 q5 j2 q0 q4 j5
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q4)
     ·exact FQ.g16 _k11 11 x2 x3 m8 x0 x1 x5 h.q.ha u1 m6 ezr erz q2 q6 q5 j2 j1
  ·rcases h.fix with q1|⟨q1,q5,j2⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q7⟩
    ·rcases h.zeros60 with ⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1,y0,y3⟩|⟨q4,j1,y0,y3⟩|⟨q4,j1,y0,y3⟩|⟨q4,j1,y0,y3⟩|⟨q4,j1,y0,y3⟩
     ·exact False.elim (FQ.f1 _k0 0 q1 q4)
     ·exact FQ.g16 _k11 12 x2 x3 x0 x1 x5 u1 u0 x9 ut rb ez q2 q6 q1 q7 j1
     ·exact FQ.g16 _k11 13 x2 x3 m8 x0 x1 x5 u1 u0 x9 ut erz q2 q6 q1 q7 y3
     ·exact FQ.g16 _k11 14 x2 x3 x0 x1 x5 u1 u0 x9 m4 un rb ezr q2 q6 q7 y3
     ·exact FQ.g16 _k11 15 x2 x3 m8 x0 x1 x5 u1 u0 ut erz q2 q6 q1 q7 y0 y3
     ·exact FQ.g16 _k11 16 x2 x3 x0 x1 x5 u1 u0 x9 ut rb ez q2 q6 q1 q7 y3
     ·exact FQ.g16 _k11 17 x2 x3 x0 x1 x5 u1 u0 x9 ut rb ez q2 q6 q1 q7 y3
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 1 q1 q0)
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,j1⟩
     ·exact FQ.g16 _k11 18 x2 x3 m8 x0 x1 x5 h.q.ha u1 u0 m6 ezr erz q2 q6 q7 j1
  ·rcases h.noGPay with q1|⟨q1,q5⟩|q1
   ·exact False.elim (FQ.f8 _k6 0 m8 x0 x1 h.b0 h.so az hz.hw q2 q1)
   ·rcases h.cash67 with q0|⟨q0,q7⟩
    ·exact False.elim (FQ.f1 _k0 1 q1 q0)
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q4,j1⟩
     ·exact FQ.g16 _k11 19 x2 x3 m8 x0 x5 u1 u0 m6 ez ezr erz az q2 q6 q7 j1
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q7⟩
    ·exact FQ.g16 _k11 20 x2 x3 m8 x0 u1 u0 ut av ez ezr erz az q2 q6 q1 q7
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,q5,j2⟩|⟨q1,q5,j2⟩|⟨q1,q5⟩
   ·exact FQ.g15 _k9 2 x2 x3 x4 u1 u0 m7 ut uv uk ez kz kwz q2 q6 j2
   ·exact FQ.g15 _k9 3 x2 x3 x4 u1 m7 ut uv uk ez kz kwz q2 q6 q5 j2
   ·exact FQ.g15 _k9 4 x2 x3 x4 u1 u0 m7 ut uv uk ez kz kwz q6 q1 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.pay.pole.1;have m6:=h.pay.floor;have m7:=h.pay.pos;have m8:=h.q.he.1;have x0:=h.q.hv.1;have x1:=h.q.hv.2;have x3:=h.q.hL;have x4:=h.q.hi;have x6:=h.q.ha;have u0:=h.cz;have u1:=h.bi;have u3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,o1⟩|⟨q2,q6,o1⟩|⟨q2,q6⟩
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j7⟩|⟨q0,q7,j7⟩|⟨q0,q7⟩
    ·rcases h.fix with q4|⟨q4,j1,y0⟩
     ·rcases step53 p (2509) with q3|q3
      ·rcases splitMultiple53 hb0 (by decide) (-49) with q9|q9
       ·exact FQ.g17 _k13 0 x3 x0 x1 x6 h.q.hK u1 u0 m6 ut cm ie q6 q1 q7 q4 q3 q9
       ·exact FQ.g17 _k13 1 x3 x0 x1 x6 h.q.hK u1 u0 m6 ut cm hg ie q6 q1 q7 q4 q9
      ·rcases step53 w (-646) with q9|q9
       ·rcases h.bucket hg with q8|⟨q8,y4⟩|⟨q8,y4⟩|⟨q8,y4⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
         ·exact FQ.g16 _k11 21 h.q.hc x3 x0 x1 h.q.hK u1 u0 ut ie lf q6 q1 q7 q4 q8 j4
         ·exact FQ.g16 _k11 22 h.q.hc x3 x0 x1 u1 u0 ut hg ie lf q6 q1 q7 q4 q9 j4
        ·exact FQ.g17 _k13 2 x3 x0 x1 x6 h.q.hK u1 u0 m6 ut ie lf q6 q1 q7 q4 q8 y4
        ·exact FQ.g17 _k13 3 x3 x0 x1 x6 h.q.hK u1 u0 m6 ut ie lf q6 q1 q7 q4 q8 y4
        ·exact FQ.g17 _k13 4 x3 x0 x1 x6 h.q.hK u1 u0 m6 ut ie lf q6 q1 q7 q4 q8 y4
       ·rcases h.vCases with q8|⟨q8,y4,w6,w7,w8,w9⟩
        ·rcases splitMultiple53 hb0 (by decide) (-49) with j4|j4
         ·exact FQ.g17 _k13 5 x3 x6 h.q.hK u1 u0 m6 ut cm ie q6 q1 q7 q4 q3 q9 q8 j4
         ·exact FQ.g17 _k13 6 x3 x6 h.q.hK u1 u0 m6 ut cm hg ie q6 q1 q7 q4 q3 q8 j4
        ·exact FQ.g17 _k13 7 x3 x1 u1 u0 m6 un uk cm hg ie lf q6 q1 q7 q4 q8 y4
     ·exact FQ.g17 _k13 8 x3 x0 x1 h.q.hK u1 u0 m7 m6 av uk cm hg ie q6 q1 q7 y0
    ·exact FQ.g16 _k11 23 x3 x4 u1 u3 u0 m7 um ut uv cm hg ie q6 q1 q0 j7
    ·exact False.elim (FQ.f3 _k2 1 q2 q0)
    ·exact False.elim (FQ.f3 _k2 2 q2 q0)
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j7⟩|⟨q0,q7,j7⟩|⟨q0,q7⟩
    ·exact FQ.g17 _k13 9 x3 m8 x0 x6 u1 u3 u0 m7 m4 av cm hg ie q2 q6 q1 q7
    ·exact FQ.g17 _k13 10 x3 m8 x0 x6 u1 u3 u0 m7 m4 av cm hg ie q2 q6 q1 j7
    ·exact False.elim (FQ.f3 _k2 1 q2 q0)
    ·exact False.elim (FQ.f3 _k2 2 q2 q0)
  ·rcases h.far1 hg more q2 with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j7⟩|⟨q0,q7,j7⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 3 q2 q0)
    ·rcases hf with q4|q4
     ·exact FQ.g16 _k11 24 x3 x4 u1 u3 u0 m7 um ut uv cm hg ie q2 q6 j7 q4
     ·exact FQ.g17 _k13 11 x3 m8 x0 x6 u1 u3 u0 m7 m4 av cm hg ie q2 q6 j7 q4
    ·exact False.elim (FQ.f3 _k2 4 q2 q0)
    ·exact False.elim (FQ.f3 _k2 5 q2 q0)
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 2 q1 q4)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g16 _k11 25 x3 x4 u1 u3 u0 m7 um ut uv ie q2 q6 q1 q0 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g16 _k11 26 x3 x4 u1 u3 u0 m7 um ut uv ie q2 q6 q0 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g16 _k11 27 x3 x4 u1 u3 u0 m7 um ut uv ie q2 q6 q0 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
    ·rcases h.bucket hg with q4|⟨q4,j1⟩|⟨q4,j1⟩|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 2 q1 q4)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g17 _k13 12 x3 m8 x0 x6 u1 u3 u0 m7 m4 av ie q2 q6 q1 q0 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g17 _k13 13 x3 m8 x0 x6 u1 u3 u0 m7 m4 av ie q2 q6 q0 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
     ·rcases costs53 mix hp with ⟨q3,j3⟩|⟨q3,j3,j6⟩|⟨q3,j3,j6⟩|⟨q3,j3⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q3)
      ·exact FQ.g17 _k13 14 x3 m8 x0 x6 u1 u3 u0 m7 m4 av ie q2 q6 q0 q4 j1 j6
      ·exact False.elim (FQ.f3 _k2 4 q2 q3)
      ·exact False.elim (FQ.f3 _k2 5 q2 q3)
  ·rcases id hp with q1|⟨q1,q5⟩|q1
   ·exact False.elim (FQ.f3 _k2 6 q2 q1)
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j7⟩|⟨q0,q7,j7⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 7 q2 q0)
    ·exact False.elim (FQ.f3 _k2 6 q2 q7)
    ·exact FQ.g16 _k11 28 x4 u1 u3 u0 m7 um ut cm hg ie gr her q2 o1 q5 j7
    ·exact False.elim (FQ.f3 _k2 8 q1 q0)
   ·rcases costs53 mix hp with ⟨q0,q7⟩|⟨q0,q7,j7⟩|⟨q0,q7,j7⟩|⟨q0,q7⟩
    ·exact False.elim (FQ.f3 _k2 9 q1 q0)
    ·exact False.elim (FQ.f3 _k2 10 q1 q7)
    ·exact False.elim (FQ.f3 _k2 11 q1 q0)
    ·exact FQ.g17 _k13 15 x3 x4 u1 u0 m6 um ut uv av cm ie gr her hw o1 q1 q7
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,j2⟩|⟨q1,q5,j2⟩|⟨q1,q5⟩
   ·exact False.elim (FQ.f3 _k2 12 q2 q1)
   ·exact False.elim (FQ.f3 _k2 13 q2 q5)
   ·exact False.elim (FQ.f3 _k2 14 q2 q1)
   ·exact FQ.g17 _k13 16 x3 x4 u1 u0 m6 um ut uv av cm ie gr her hw q2 o1 q5
  ·rcases costs53 mix hp with ⟨q1,q5⟩|⟨q1,q5,j2⟩|⟨q1,q5,j2⟩|⟨q1,q5⟩
   ·exact False.elim (FQ.f3 _k2 15 q2 q1)
   ·exact False.elim (FQ.f3 _k2 16 q2 q5)
   ·exact False.elim (FQ.f3 _k2 17 q2 q1)
   ·exact FQ.g17 _k13 17 x3 x4 u1 u0 m6 um ut uv av cm ie gr her hw q2 q6 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.pay.pole.1;have m7:=h.pay.pos;have m8:=h.q.he.1;have x0:=h.q.hv.1;have x2:=h.q.hc;have x6:=h.q.ha;have u0:=h.cz;have u1:=h.bi;have u3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with j0|j0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) j0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j1⟩:=mixCell
     exact FQ.g18 _k15 0 x2 m8 x0 x6 u1 u3 u0 m7 m4 av hg ie hs hL wax1 q1 q4 j1
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      exact FQ.g17 _k13 18 x2 m8 u1 u3 u0 m7 um ut uv hg ie hs hL wax1 q1 q3 j3
     ·have q4:=q1
      obtain ⟨q3,j3⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q7 q3)
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j1,y0,y3⟩:=mixCell
     exact FQ.g18 _k15 1 x2 m8 x0 x6 u1 u3 u0 m7 m4 av hg ie hs wax1 wax3 q1 q4 y3
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j6,j5⟩:=mixCell
      exact FQ.g17 _k13 19 x2 m8 u1 u3 u0 m7 um ut uv hg ie hs wax1 wax3 q1 q3 j5
     ·have q4:=q1
      obtain ⟨q3,j3,j6,j5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q7 q3)
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j1,y0,y3⟩:=mixCell
     exact FQ.g18 _k15 2 x2 m8 x0 x6 u1 u3 u0 m7 m4 av hg ie hs wax1 wax3 q1 q4 y3
    ·rcases nearDiv53 nuq with q0|⟨q0,q7⟩
     ·have q4:=q1
      obtain ⟨q3,j3,j6,j5⟩:=mixCell
      exact FQ.g17 _k13 20 x2 m8 u1 u3 u0 m7 um ut uv ie hs j0 wax1 wax3 q1 q0 j5
     ·have q4:=q1
      obtain ⟨q3,j3,j6,j5⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q7 q3)
   ·rcases nu with q1|q1
    ·have q0:=q1
     obtain ⟨q4,j1,y0⟩:=mixCell
     exact FQ.g18 _k15 3 x2 m8 h.q.hi x6 u1 u3 u0 m7 m4 un ur ie hs lmu j0 wax2 q1 y0
    ·have q0:=q1
     obtain ⟨q4,j1,y0⟩:=mixCell
     exact FQ.g16 _k11 29 x2 m8 h.q.hr u1 u3 u0 m7 m4 ur ie hs rv j0 wax0 wax2 y0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q1|q1
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k16 0 m8 x0 x6 u1 u3 u0 m7 m4 av cm ie hs hL lmu2 j0 y2 y q1 q0
    ·exact FQ.g19 _k16 1 m8 h.q.hi x6 u1 u3 u0 m7 m4 av ur cm ie hs lmu2 j0 y2 y q1 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q7⟩
    ·rcases nu with q4|q4
     ·exact FQ.g19 _k16 2 m8 x0 x6 u1 u3 u0 m7 m4 av cm ie hs lmu j0 y2 y q1 q0 q4
     ·exact FQ.g18 _k15 4 m8 u1 u3 u0 m7 um ut uv cm ie hk lmu2 j0 y2 y q1 q0 q4
    ·rcases nu with q4|q4
     ·exact FQ.g19 _k16 3 m8 x0 x6 u1 u3 u0 m7 m4 av ur cm ie hs lmu j0 y2 y q7 q4
     ·exact FQ.g18 _k15 5 m8 h.q.hi u1 u3 u0 m7 un ut ue cm ie hs j0 y2 y q1 q0 q4
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m4:=h.pay.pole.1;have m6:=h.pay.floor;have m7:=h.pay.pos;have m8:=h.q.he.1;have m9:=h.q.he.2;have x0:=h.q.hv.1;have x1:=h.q.hv.2;have x2:=h.q.hc;have x3:=h.q.hL;have x4:=h.q.hi;have x6:=h.q.ha;have u0:=h.cz;have u1:=h.bi;have u2:=h.b0;have u3:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with j0|⟨j0,y5⟩|⟨j0,y5⟩|⟨j0,y5⟩
  ·have oneAll:=mainBands73 (by decide) (one j0) (mainY j0) (mainY j0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k6 1 x0 x1 x6 u2 u3 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k6 2 x0 x1 x6 u2 u3 hg hw high.eq wax0)
   ·obtain ⟨q1,q5,j2⟩:=mixCell
    exact FQ.g17 _k13 21 x2 x0 x6 u2 u3 u0 m7 m4 av hg ie hw high.eq wax0 wax1 wax2 j2
   ·obtain ⟨q1,q5⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·exact FQ.g17 _k13 22 x2 x3 x0 x6 u2 u3 u0 m7 m4 av hg ie high.eq wax0 wax1 q5 q0
    ·rcases h.uCases with q4|⟨q4,j1,y0,y3,t0⟩
     ·rcases h.vCases with q3|⟨q3,j3,j6,j5,t3,t4⟩
      ·rcases step53 k (35) with q9|q9
       ·exact FQ.g16 _k11 30 x2 x3 x0 u2 u3 u0 m7 m4 ie j0 wax0 wax1 q5 q0 q4 q9
       ·exact FQ.g16 _k11 31 x2 x3 m8 x4 u1 u0 m7 m4 j0 wax0 wax1 q5 q0 q4 q3 q9
      ·exact FQ.g17 _k13 23 x2 x3 x4 u1 u3 u0 m7 m4 hg ie high.eq wax0 wax1 q5 q4 q3 j3
     ·exact FQ.g17 _k13 24 x2 x3 m8 u1 u3 u0 m7 um uv hg ie high.eq wax0 wax1 q5 j1 y0
   ·obtain ⟨q1,q5,j2,j9⟩:=mixCell
    exact FQ.g17 _k13 25 x2 m8 x0 x6 u1 u3 u0 m7 m4 av hg ie high.eq wax0 wax1 wax3 j9
   ·obtain ⟨q1,q5,j2⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q4|q4
     ·exact False.elim (FQ.f8 _k6 3 x0 x1 x6 u2 u3 hg high.eq wax0 q4)
     ·rcases h.vCases with q3|⟨q3,j3,j6,j5,t3,t4⟩
      ·rcases h.uCases with q9|⟨q9,y6,o3,t1,t2⟩
       ·exact FQ.g17 _k13 26 x2 x3 x6 u1 u0 m7 m4 hg la high.eq wax0 wax2 j2 q0 q4 q3 q9
       ·exact False.elim (FQ.f9 _k7 0 m9 x0 x1 u2 u3 hg high.eq wax0 q0 o3)
      ·exact False.elim (FQ.f6 _k4 0 m9 hg high.eq wax0 q0 j3 j5)
    ·rcases h.uCases with q4|⟨q4,j1,y0,y3,t0⟩
     ·exact FQ.g16 _k12 0 x2 x3 m8 x4 u1 u3 u0 m7 m4 ie j0 wax0 wax2 j2 q0 q4
     ·rcases step53 r (46) with q3|q3
      ·exact False.elim (FQ.f9 _k7 1 x0 u2 u3 hg ie high.eq wax0 q0 y0 q3)
      ·exact FQ.g16 _k12 1 x2 x3 m8 x4 u1 u3 u0 m7 uv j0 wax0 wax2 j2 q4 j1 q3
   ·obtain ⟨q1,q5,j2,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j7,y1⟩|⟨q0,q7,j7,y1⟩|⟨q0,q7,j7,y1,o4⟩|⟨q0,q7,j7,y1,o4⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q4)
     ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·rcases splitGap53 h.modT (by decide) (23) with q9|q9
       ·rcases step53 r (42) with q8|q8
        ·exact False.elim (FQ.f6 _k4 1 x0 x1 x6 hg ie lm q8)
        ·rcases h.vCases with j4|⟨j4,o9,m0,m1,t5,m2⟩
         ·exact FQ.g17 _k13 27 x2 x1 u1 u0 av lm high.eq j0 wax0 wax1 wax2 j2 j1 q3 q9 q8 j4
         ·exact False.elim (FQ.f1 _k0 1 q0 t5)
       ·rcases step53 p (27) with q8|q8
        ·rcases step53 r (42) with j4|j4
         ·exact False.elim (FQ.f6 _k4 1 x0 x1 x6 hg ie lm j4)
         ·rcases h.vCases with j8|⟨j8,t6,t7,t8,o5,t9⟩
          ·rcases h.uCases with o0|⟨o0,w0,o6,w1,w3⟩
           ·rcases step53 T (99) with y9|y9
            ·rcases step53 p (15) with y8|y8
             ·exact False.elim (FQ.f11 _k8 0 x0 un ie lm high.eq j0 wax0 j1 q3 j4 y9 y8)
             ·rcases splitGap53 h.modT (by decide) (24) with o7|o7
              ·exact False.elim (FQ.f11 _k8 1 x0 un ie lm high.eq j0 wax0 j1 q3 q8 j4 o7)
              ·exact False.elim (FQ.f2 _k1 3 un y9 o7)
            ·rcases step53 k (52) with y8|y8
             ·exact False.elim (FQ.f8 _k6 4 x0 x1 ie lm high.eq j0 wax0 y8)
             ·exact FQ.g17 _k13 28 x2 u1 u0 m6 high.eq j0 wax0 wax1 wax2 j2 j1 q3 j4 j8 o0 y9 y8
           ·exact False.elim (FQ.f6 _k4 2 m9 x0 x1 hg lm q3 o6)
          ·exact False.elim (FQ.f2 _k1 4 un q9 o5)
        ·rcases step53 w (85) with j4|j4
         ·exact FQ.g17 _k13 29 x2 x0 u1 u0 m6 un av hg high.eq wax0 wax1 wax2 j2 j1 q3 q9 j4
         ·rcases h.vCases with j8|⟨j8,t6,t7,t8,o5,t9⟩
          ·rcases h.uCases with o0|⟨o0,w0,o6,w1,w3⟩
           ·rcases step53 k (52) with y9|y9
            ·exact False.elim (FQ.f8 _k6 4 x0 x1 ie lm high.eq j0 wax0 y9)
            ·rcases step53 T (96) with y8|y8
             ·exact FQ.g17 _k13 30 x2 u1 u0 lm high.eq j0 wax0 wax1 wax2 j2 j1 q3 j4 j8 o0 y9 y8
             ·exact FQ.g17 _k13 31 x2 u1 u0 lm high.eq j0 wax0 wax1 wax2 j2 q3 q8 j4 j8 o0 y9 y8
           ·exact False.elim (FQ.f6 _k4 2 m9 x0 x1 hg lm q3 o6)
          ·exact False.elim (FQ.f2 _k1 4 un q9 o5)
      ·rcases h.uCases with q9|⟨q9,y6,o3,t1,t2⟩
       ·rcases step53 p (48) with q8|q8
        ·rcases step53 T (84) with j4|j4
         ·rcases step53 k (53) with j8|j8
          ·exact False.elim (FQ.f11 _k8 2 x0 un ie lm high.eq high.w5 j0 wax0 j1 q8 j4 j8)
          ·exact FQ.g17 _k14 0 x2 u1 u0 m6 ie high.eq high.w5 j0 wax0 wax1 wax2 j2 j1 q9 q8 j4 j8
         ·rcases step53 k (53) with j8|j8
          ·exact FQ.g17 _k14 1 x2 x0 u1 u0 m6 ie high.eq high.w5 j0 wax0 wax1 wax2 j2 j1 q3 q9 j8
          ·exact FQ.g17 _k14 2 x2 x0 u1 u0 m6 ie high.eq j0 wax0 wax1 wax2 j2 j1 q3 q9 q8 j8
        ·rcases step53 k (53) with j4|j4
         ·exact FQ.g17 _k14 3 x2 x0 u1 u0 ie high.eq high.w5 j0 wax0 wax1 wax2 j2 j1 q3 q9 q8 j4
         ·exact FQ.g17 _k14 4 x2 m8 x4 u1 u0 m6 ie high.eq j0 wax0 wax1 wax2 j2 j1 q3 q9 j4
       ·rcases step53 k (53) with q8|q8
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with j4|j4
         ·exact False.elim (FQ.f9 _k7 2 x0 ay ie lm high.eq j0 wax0 q3 q8 j4)
         ·rcases step53 r (44) with j8|j8
          ·exact False.elim (FQ.f7 _k5 0 x0 ya hg ie lm q3 j4 j8)
          ·exact FQ.g17 _k14 5 x2 x0 u1 u0 m6 um ie high.eq high.w5 j0 wax0 wax1 wax2 j2 j1 q8 j8
        ·exact FQ.g17 _k14 6 x2 m8 x4 u1 u0 m6 uv high.eq j0 wax0 wax1 wax2 j2 j1 q9 o3 q8
    ·rcases splitGap53 h.q.hp (by decide) (20) with q4|q4
     ·exact False.elim (FQ.f6 _k4 3 m9 x0 x1 x6 hg lm q4)
     ·rcases step53 r (42) with q3|q3
      ·exact False.elim (FQ.f5 _k3 0 x6 hg high.eq q7 q4 q3)
      ·rcases h.vCases with q9|⟨q9,y6,o3,t1,t2,w4⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with q8|q8
        ·rcases step53 p (158) with j4|j4
         ·exact False.elim (FQ.f9 _k7 3 m9 x0 x1 high.eq j0 wax0 q7 y1 q8 j4)
         ·rcases step53 k (53) with j8|j8
          ·exact FQ.g17 _k14 7 x2 u1 u0 ut high.eq j0 wax0 wax1 wax2 j2 q0 j7 q3 q9 q8 j4 j8
          ·exact FQ.g17 _k14 8 x2 x1 x6 u1 u0 ut j0 wax1 wax2 q1 j2 q0 y1 q3 q9 q8 j8
        ·exact FQ.g17 _k14 9 x2 x4 u1 u0 ut ie high.eq j0 wax0 wax1 wax2 j2 q0 q7 y1 q9 q8
       ·exact FQ.g17 _k14 10 x2 x1 u1 u0 m4 ie high.eq high.w2 j0 wax0 wax1 wax2 j2 y1 q9 y6 w4
    ·rcases h.vCases with q4|⟨q4,j1,y0,y3,t0,m3⟩
     ·exact FQ.g17 _k14 11 x2 m9 x6 u1 u0 ut lm high.eq j0 wax0 wax1 wax2 j2 q0 q7 y1 q4
     ·exact False.elim (FQ.f6 _k4 4 m9 x4 high.w2 j7 q4 j1)
    ·exact FQ.g17 _k14 12 x2 m8 x0 u1 u0 ut ie lm high.eq j0 wax0 wax1 wax2 j2 q0 q7 y1
    ·exact FQ.g17 _k14 12 x2 m8 x0 u1 u0 ut ie lm high.eq j0 wax0 wax1 wax2 j2 q0 q7 y1
   ·rcases se j0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j9⟩|⟨q1,q5,j2,j9⟩|⟨q1,q5,j2,j9,o2⟩|⟨q1,q5,j2,j9,o2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 1 q1 q0)
      ·obtain ⟨q4,j1⟩:=mixCell
       exact FQ.g17 _k14 13 x2 x3 m8 x0 u1 u0 m6 av ie lm high.eq high.w2 j0 wax0 y7 q7 j1
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 14 x2 x3 x0 x6 u1 u0 ut ie high.eq high.w2 j0 wax0 y7 q1 j2 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 15 x2 x3 m9 u1 u0 ut ie lm high.eq high.w2 high.w5 j0 wax0 y7 q1 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 16 x2 x3 m8 x0 u1 u0 ut ie lm high.eq j0 wax0 y7 q1 q5 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 16 x2 x3 m8 x0 u1 u0 ut ie lm high.eq j0 wax0 y7 q1 q5 j9 q7
    ·rcases h.mains60 high with ⟨q1,q5⟩|⟨q1,q5,j2,j9⟩|⟨q1,q5,j2,j9⟩|⟨q1,q5,j2,j9,o2⟩|⟨q1,q5,j2,j9,o2⟩
     ·rcases h.cash67 with q0|⟨q0,q7⟩
      ·exact False.elim (FQ.f1 _k0 1 q1 q0)
      ·obtain ⟨q4,j1⟩:=mixCell
       exact FQ.g17 _k14 17 x2 x3 m8 x0 u1 u0 m6 av ie lm high.eq high.w2 j0 wax1 ge8 q7 j1
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 18 x2 x3 x0 x6 u1 u0 ut ie high.eq high.w2 j0 wax1 ge8 q1 j2 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 19 x2 x3 x1 u1 u0 ut ie lm high.eq high.w2 high.w5 j0 wax1 ge8 q1 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 20 x2 x3 m8 x0 u1 u0 ut ie lm high.eq j0 wax1 ge8 q1 q5 j9 q7
     ·obtain ⟨q0,q7⟩:=mixCell
      exact FQ.g17 _k14 20 x2 x3 m8 x0 u1 u0 ut ie lm high.eq j0 wax1 ge8 q1 q5 j9 q7
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 j0 with q1|⟨q1,q5⟩|q1
   ·exact FQ.g17 _k14 21 x3 m8 x0 x6 u1 u3 u0 m7 m4 av ie high.eq j0 y5 y y2 q1
   ·exact FQ.g17 _k14 22 m8 x0 x6 u1 u3 u0 m7 m4 av ie high.eq j0 y5 y y2 q1 q5
   ·rcases h.mains60 high with ⟨q0,q7⟩|⟨q0,q7,j7,y1⟩|⟨q0,q7,j7,y1⟩|⟨q0,q7,j7,y1,o4⟩|⟨q0,q7,j7,y1,o4⟩
    ·rcases h.cash67 with q4|⟨q4,j1⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q4)
     ·exact FQ.g17 _k14 23 x3 m8 x0 u1 u0 m6 av ie lm high.eq high.w2 j0 y5 y y2 q1 j1
    ·exact FQ.g17 _k14 24 x3 m9 x0 u1 u0 ut ie high.eq high.w2 j0 y5 y y2 q1 q0 q7 y1
    ·exact FQ.g17 _k14 25 x3 x1 u1 u0 ut ie lm high.eq high.w2 high.w5 j0 y5 y y2 q1 q0 y1
    ·exact FQ.g17 _k14 26 x3 m8 x0 u1 u0 ut ie lm high.eq j0 y5 y y2 q1 q0 q7 y1
    ·exact FQ.g17 _k14 26 x3 m8 x0 u1 u0 ut ie lm high.eq j0 y5 y y2 q1 q0 q7 y1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 j0 with q1|⟨q1,q5,j2⟩|q1
   ·exact FQ.g17 _k14 27 x3 m8 x0 x6 u1 u3 u0 m7 m4 av ie high.eq j0 y5 y y2 q1
   ·exact FQ.g17 _k14 28 m8 x6 u1 u3 u0 m7 m4 av ie lm high.eq high.w2 j0 y5 y y2 q5
   ·exact FQ.g17 _k14 29 x3 m9 x0 x6 u1 u0 m4 m6 av ie lm high.eq j0 y5 y y2 q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k14 30 x3 m8 x6 u1 u3 u0 m7 m4 av cm ie lm high.eq high.w2 y5 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end

import ProximityPrize.SubmissionBinaryLower.WidePrice73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F420_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jR:=a (a (a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6))) (m 15 (s z1 v6))) (m 42 v0)) (k 31)) (m 15 v16)
def jS:=m 4 (a (s v3 v4) v7)
def jT:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v16) v6)) (m 42 v0)) (k 16)) (m 15 v16)
def jU:=m 4 (a (s v0 v1) v2)
def jV:=a (a (a (a (a (a (a (m 118583215751424 (s v0 v1)) (m 118583215751424 v1)) (m (-179518456319232) v2)) (m 31634859647800 v3)) (m 71770716032200 (s v4 v5))) (m (-103405575680000) v6)) (m (-18960130144712) (s v7 v5))) (m 2481229291594 v8)
def jW:=m (-2) (k 256)
def jX:=s (m 8 v3) (m 4 v7)
def jY:=m 2 (k 256)
def jZ:=s (a (a (s (m 2 v4) v7) z1) v6) v17
def l0:=m (-3) (k 256)
def l1:=s (s (s (a (m 5 (a (a (s (m 8 v0) (m 4 v1)) v2) v3)) (m 15 v3)) (m 42 v4)) (k 31)) (m 15 v2)
def l2:=m 2 v12
def l3:=s (m 4 v12) (m 2 (a v4 v0))
def l4:=s (a (m 3 v6) v2) (m 2 v0)
def l5:=s (s (s (a (m 5 (a (a jX v17) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v17)
def l6:=m 3 (k 256)
def l7:=m 4 (s (s (a v17 l2) v7) v4)
def l8:=m 4 (s (s (a v18 l2) v7) v4)
def l9:=s v4 v6
def la:=m 5 (k 256)
def lb:=m 4 (k 256)
def lc:=m 6 (k 256)
def ld:=m (-6) (k 256)
def lf:=m 5 (a (a jX v16) v6)
def lg:=m 4 (a (s v3 v5) v4)
def lh:=n (k 256)
def li:=s z1 v6
def h9:=L (k 2) v0
def hJ:=L v0 z0
def ih:=L v1 z0
def iU:=L (s v0 (m 2 v1)) (m 4 z0)
def ja:=L (a (s v0 (m 2 v1)) z1) v2
def jg:=L v2 (s v0 (m 2 v1))
def jn:=L v0 (s v1 (m 2 v2))
def jr:=L (a (s v1 (m 2 v2)) z1) v0
def hH:=E jU lh
def jH:=L jU l0
def hK:=L jU jW
def hU:=L z0 jU
def i3:=L jU lh
def dH:=L jU z0
def dY:=E jU jY
def el:=L l6 jU
def fM:=E jU (k 256)
def em:=L jU (k 256)
def hg:=L jY jU
def fO:=L la jU
def fP:=L (m 7 (k 256)) jU
def ij:=L jU jY
def hj:=E jU l6
def iq:=L lb jU
def ir:=E v0 z1
def iu:=L v0 (a v1 v2)
def iC:=E v3 z0
def iH:=L (s v4 v3) (m 2 (k 64))
def iL:=L (m 4 (a (s v1 v4) v2)) jW
def g3:=L z0 (a (a v0 v1) v2)
def iV:=L (s v3 v4) (m 2 (k 63))
def ba:=L z0 v5
def j3:=L (a (a v4 v2) v5) z1
def j4:=L (m 4 (a (s v0 v3) v1)) jW
def hy:=L z0 v3
def j5:=L (s v4 v5) (m 2 (k 63))
def j6:=L (a (a v5 v2) v3) z1
def j7:=L (m 4 (a (s v0 v4) v1)) jW
def j8:=L (a (a v3 v2) v4) z1
def j9:=L (s v5 v3) (m 2 (k 63))
def bf:=L z0 v4
def jb:=L (m 4 (a (s v0 v5) v1)) jW
def c:=L z0 v0
def jc:=L (s (a (a (s (m 2 v1) v2) z1) v3) v4) (s (a (m 3 v3) v5) (m 2 v0))
def jd:=L v2 (s (a (m 2 v1) v0) (m 4 v5))
def g8:=L v3 z1
def hz:=E v5 z1
def hA:=E v4 z1
def je:=L v0 (s (a (m 2 v1) v2) (m 4 v3))
def jf:=L (s (a (a (s (m 2 v1) v0) z1) v4) v5) (s (a (m 3 v4) v3) (m 2 v2))
def bn:=L z0 v2
def hB:=L v4 z1
def jh:=E v3 z1
def eG:=L (a v1 v0) z1
def ji:=L z0 (s (a (s (m 2 v2) v3) v4) v5)
def jj:=L v2 (k 170)
def jk:=G (m 2 (s (m 3 v2) (m 2 v6))) (a (m 3 (s v5 v1)) v4)
def jl:=L (k 256) v6
def jm:=E v3 (s (a (m 2 v6) v5) v2)
def hC:=E v0 (s (a (m 2 v1) v2) v3)
def e7:=E v2 z1
def jo:=L v0 (s (a (m 2 v3) v5) (m 4 v4))
def hD:=L (k 256) v1
def hE:=L (a v5 v4) z1
def jp:=L (s v3 v6) (m 2 (k 85))
def bo:=L v6 z1
def g9:=L (a (s (m 4 v0) (m 3 v1)) v2) (s (m 2 v3) v4)
def ga:=L v4 (a v5 v1)
def A:=L z0 v6
def jq:=L (s (m 2 v4) (m 2 v1)) v7
def js:=L (a (a (s (m 8 v3) (m 4 v4)) v7) v6) (s (a (k 34) (m 31 v1)) z1)
def jt:=E lg (k 256)
def hF:=L (s (m 2 v4) (m 2 v1)) v6
def hG:=L (a (a (s (m 8 v3) (m 4 v4)) v6) v7) (s (a (k 34) (m 31 v1)) z1)
def gb:=L z0 v7
def ju:=E lg jY
def jv:=L l6 lg
def jw:=L (a v0 z1) v1
def jx:=E v1 (s (a (m 2 v2) v3) v0)
def jy:=L (a v5 v6) z1
def jz:=L (a (s (m 4 v6) (m 3 v5)) v4) (s (m 2 v7) v1)
def jA:=E (m 4 (a (s v7 v0) v1)) (m 0 (k 256))
def jB:=L (k 256) v2
def D:=L z0 v1
def jC:=L (a v2 v0) z1
def jD:=E (m 4 (a (s v3 v4) v5)) (m 1 (k 256))
def jE:=L (a v4 z1) v5
def jF:=L (a (s (m 4 v0) (m 3 v2)) v6) (s (m 2 v3) v5)
def jG:=E v5 (s (a (m 2 v7) v1) v4)
def hI:=L (k 256) v7
def jI:=L (a (s (m 4 v4) (m 3 v5)) v6) (s (m 2 v7) v0)
def jJ:=L v7 (k 165)
def jK:=E (m 4 (a (s v7 v3) v0)) la
def jL:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def e8:=L v5 z0
def jM:=E v1 (k 256)
def jN:=L (k 2) (s (a (m 3 v4) v5) (m 2 v3))
def jO:=L v6 (k 213)
def jP:=E v7 (s (a (m 2 v1) v2) v0)
def jQ:=E (m 4 (a (s v6 v0) v7)) lc
def hL:=L (a v0 v1) (a (a (s (s (a (s (m 2 v2) v3) (m 3 v4)) (m 4 v5)) v1) v6) v4)
def hM:=L v4 z0
def hN:=L v0 z1
def hO:=E v3 (s (a (m 2 v7) v6) v8)
def hP:=L (s v8 v0) (m 2 (k 89))
def hQ:=E (m 4 (a (s v2 v8) v3)) la
def hR:=L (s l1 (m 20 (s (a (a (s (m 2 v5) v1) z1) v3) v2))) (m 2 v6)
def hS:=E v1 (s (a (m 2 v7) v2) v5)
def hT:=L (a v4 v8) z1
def d:=L z0 v8
def ha:=E v7 (k 256)
def hV:=L z0 (s (a (s (m 2 v5) v1) v3) v2)
def hW:=L v6 (k 798)
def hX:=L (s v5 v3) (m 2 (k 85))
def hY:=E (m 4 (a (s v0 v5) v1)) lc
def hZ:=L (s l1 (m 20 (s (a (m 3 v3) v5) (m 2 v4)))) (m 2 v6)
def i0:=L (a (k 213) z1) v0
def i1:=E v1 (s (a (m 2 v7) v2) v8)
def bd:=L v2 z0
def i2:=L (s (a (a (s (m 2 v8) v1) z1) v3) v2) (s (a (m 3 v3) v5) (m 2 v4))
def i4:=E (m 4 (a (s v0 v8) v1)) lc
def i5:=L v6 (k 834)
def q:=T (a (a (a (a (a (a jV (m 1888561832192 (a v9 (m 25 v10)))) (m (-5700258203520) v11)) (m 1658929512561 v12)) (m 4041199346005 v13)) (m 245398450376 v14)) (m 4003837185050 v15)) z0
def fK:=E (a (s v3 v4) v7) z0
def bJ:=L v6 v4
def M:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def bD:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def t:=L z0 v9
def cs:=L (s v11 (m 2 v5)) (m 4 z0)
def I:=L z0 v12
def e:=L z0 v13
def bB:=L z0 v14
def hb:=L z0 v15
def b:=L z0 v10
def w:=L (s v11 (k 2)) v10
def dl:=L (m 4 (a z0 z1)) (s v11 (m 2 v5))
def bz:=L (m 0 (k 256)) v15
def B:=L (k 256) v12
def bj:=L (a (a v6 v0) v2) z1
def dm:=L z0 (a (a v3 v7) v0)
def dn:=L (m 2 v2) (a v3 v0)
def cR:=L v5 (a v3 v0)
def r:=L lh v13
def bE:=L (m 3 jS) v14
def hc:=L jW v15
def N:=L (a v2 v5) z1
def ek:=L jS lh
def x:=L (m 2 v5) v11
def fL:=L (n v0) v3
def f:=L v11 z0
def bU:=L (a ld (m 1 jS)) v15
def i6:=L jS (m 256 (n (k 3)))
def hd:=L v4 (k 128)
def dZ:=L (m 2 (a (k 63) z1)) l9
def i7:=L v3 z0
def J:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def he:=L (a (k 128) z1) v4
def hf:=L (m 256 (a (n (k 3)) z1)) jS
def i8:=L (a z0 z1) v3
def dI:=L jS jW
def i9:=L (m 2 (a (k 64) z1)) l9
def ia:=L jS l0
def cg:=L (m (-4) (k 256)) v15
def ib:=E jS jW
def cI:=L (a (s lf (m 18 v11)) (m 10 v5)) v9
def cj:=L v7 (a v4 v0)
def ct:=L (m 2 v5) (a v4 v0)
def ck:=L (k 2) v11
def cS:=L (s (a (a (s lf (m 4 v11)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def cu:=L (a v2 (m 3 v5)) v16
def b9:=L (m (-4) (k 256)) v14
def b8:=L l0 v15
def b4:=E jS (k 256)
def bV:=L (s (a (s lf (m 40 v4)) (m 10 v16)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def bm:=L v16 (a (a (m 2 v4) v0) z1)
def cJ:=L v3 (s v16 (m 2 v7))
def bQ:=L (k 2) v4
def bh:=L (a v0 v2) z1
def bR:=E v16 z1
def en:=L (s jT (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def eo:=L z0 (a jR (m 20 (s (a (m 3 li) v2) (m 2 v0))))
def fN:=L z0 (a jR (m 20 (s (a (a (m 2 li) v4) z1) (m 2 v7))))
def cB:=L (s jT (m 20 (s (a v16 (k 3)) (m 4 v7)))) (m 2 v9)
def ep:=L z0 (a jR (m 20 (a (s (a (s (m 3 v4) (m 2 v16)) (m 2 li)) v6) z1)))
def er:=L z0 (a (m 6 jR) (m 20 (a (a (s (a (a (s (n v16) (m 12 v7)) (m 8 v4)) (m 10 li)) (m 3 v6)) v0) (k 8))))
def es:=L z0 (a (m 12 jR) (m 20 (a (s (a (a (s (m (-4) v16) (m 20 v7)) (m 16 v4)) (m 19 li)) (m 7 v6)) (k 16))))
def e0:=L v16 (m 2 v4)
def ic:=L z0 (a jR (m 20 (s (a (a v16 (m 3 li)) v6) (m 4 v7))))
def cK:=L (a v4 (m 2 v7)) (m 2 v16)
def et:=L (s jT (m 20 (a (s (m 3 v4) (m 2 v16)) (k 3)))) (m 2 v9)
def cL:=L (s jT (m 10 (a (s (s (m 7 v16) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def cM:=L (s jT (m 20 (a (s (s (m 3 v16) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cl:=L (m (-8) (k 256)) v14
def bw:=L ld v15
def bW:=E jS jY
def cm:=L (m (-12) (k 256)) v14
def cb:=L l6 jS
def ie:=L (a (a (s (s jX (k 34)) (m 31 v0)) v16) v6) v9
def eu:=L (a (s v16 (m 2 v7)) z1) v3
def ig:=L (k 3) v16
def ii:=L z1 (a v3 v0)
def fQ:=L v5 z1
def o:=T (a (a (a (a (a (a (a (a jV (m 128923466526720 v6)) (m 1888561832192 (a v9 (m 25 v10)))) (m (-5700258203520) v11)) (m (-42396406547704) v12)) (m 1658929512561 v13)) (m 4041199346005 v14)) (m 245398450376 v15)) (m 4003837185050 v16)) z0
def fR:=L z0 jS
def z:=L (a v0 v2) v6
def cC:=L (s l2 v0) v4
def b2:=L lh v14
def cT:=L (a (m (-12) (k 256)) (m 3 jS)) v15
def ev:=L (a ld (m 1 jS)) v16
def bs:=L ld v16
def hh:=L (s (a l2 v4) v0) (a (m 2 v3) (m 2 v7))
def fS:=L jS z0
def cN:=L (m (-12) (k 256)) v15
def e1:=L (s (m 3 jS) (m 15 (k 256))) v15
def ik:=L jY jS
def bx:=E v3 (s v4 v7)
def hi:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def bt:=E v12 (k 256)
def ew:=L lc v16
def fT:=L lb v14
def b5:=L (s v12 (k 256)) v8
def dp:=L (m 9 (k 256)) v15
def dJ:=L (m 2 v2) v4
def il:=L (m 2 (a (k 90) z1)) l9
def bX:=L (m 0 (k 256)) v16
def cO:=E jS la
def fU:=L (m 2 (a (k 89) z1)) l9
def im:=L v16 (a z1 (s v16 v17))
def io:=L (s v16 v17) (m 2 z0)
def ip:=L (a v17 l2) (a v3 (m 2 v7))
def bi:=L (a v2 (m 3 v5)) v17
def cU:=L (a l2 v17) (a v7 v4)
def dq:=L (a (a (s (s jX (k 34)) (m 31 v0)) v17) v6) v9
def e2:=L v7 v4
def fV:=L (a (k 256) v6) v4
def hk:=L la jS
def cV:=L (m 7 (k 256)) jS
def bS:=L l3 v17
def hl:=L v17 (k 256)
def fW:=L (m (-5) (k 256)) v15
def fX:=L (m (-4) (k 256)) v16
def cW:=L (s v17 (k 256)) v14
def dK:=L (m 4 v12) v14
def fY:=L jY v15
def hm:=L v17 jY
def hn:=L jY v14
def fZ:=L v17 l6
def it:=L (a v4 z1) v7
def cX:=L z0 v17
def b6:=E v7 (s (a l2 v17) v4)
def iv:=L (m (-9) (k 256)) v15
def cv:=L l0 v16
def iw:=E jS l6
def ch:=L jW v16
def ix:=E jS lb
def iy:=L (a z0 z1) v0
def iz:=L (a (k 165) z1) v3
def iA:=L v17 z1
def iB:=L (k 2) v17
def ho:=L jZ l4
def iD:=L (k 3) v17
def iE:=L l9 (m 2 (k 90))
def hp:=E v17 z1
def iF:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v17) v0)
def iG:=L l9 (m 2 (k 89))
def ey:=L (a (s (m 5 (a (a jX v17) v6)) (m 18 v11)) (m 10 v5)) v9
def bK:=G (m 2 (s (m 3 v4) l2)) (a (m 3 (s v17 v0)) v6)
def cn:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cD:=E jS lc
def ez:=L l9 (m 2 (k 85))
def iI:=L v3 (k 213)
def hq:=L (a (k 170) z1) v4
def iJ:=L (a (k 798) z1) v9
def g0:=L l4 jZ
def dr:=L (s l5 (m 20 jZ)) (m 2 v9)
def iK:=L v9 (k 834)
def g1:=L (a (k 213) z1) v3
def hr:=L (a (k 834) z1) v9
def eA:=L z0 (s (a (s (m 2 v4) v7) v6) v17)
def g2:=L (m 2 (a (k 85) z1)) l9
def eB:=L (s l5 (m 20 l4)) (m 2 v9)
def iM:=L (a z0 z1) v17
def cY:=L (s (s (a (m 5 (a (a jX v17) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def cZ:=L jZ z0
def dL:=L (m (-8) (k 256)) v15
def hs:=L (k 2) l4
def e3:=L (m 8 (k 256)) jS
def ds:=E v8 v12
def iN:=L jS (m 9 (k 256))
def dt:=E v12 jY
def iO:=E jS (m 10 (k 256))
def e4:=L (m 11 (k 256)) jS
def iP:=L (m 5 v7) (a (a (s (a (m 4 v12) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g4:=L l2 (m 3 v8)
def iQ:=L jS (m 15 (k 256))
def eC:=E v12 l6
def iR:=L (m 17 (k 256)) jS
def iS:=L lb v8
def iT:=L lb v12
def eD:=L l7 v18
def iW:=L v18 (k 256)
def g5:=L (s v18 (k 256)) v14
def iX:=L v18 jY
def cE:=L (a v2 (m 3 v5)) v18
def ht:=L l8 v17
def e5:=L (a jW (m 2 v17)) v16
def iY:=L (a l0 (m 3 v18)) v15
def hu:=L l3 v18
def co:=L jY v12
def iZ:=L (a jW (m 2 v18)) v16
def hv:=L v17 (s (m 4 v12) (k 256))
def eE:=L (a l0 (m 3 v19)) v15
def j0:=L l3 v19
def cP:=L l8 v19
def d0:=L (s v19 (k 256)) v14
def hw:=L (a l0 (m 3 v17)) v15
def eF:=L (a jW (m 2 v19)) v16
def e6:=L (a l0 (m 3 v20)) v15
def j1:=L l7 v20
def j2:=L l7 v19
def hx:=L (a jW (m 2 v20)) v16
def g6:=L l8 v20
def g7:=L l3 v20
def g:Int:=1658929512561
def h:Int:=245398450376
def i:Int:=2481229291594
def j:Int:=4003837185050
def l:Int:=4041199346005
def y:Int:=47214045804800
def U:Int:=1888561832192
def V:Int:=0xb06bec123ff
def W:Int:=736195351128
def b0:Int:=0xaeca5e1244e
def b1:Int:=4976788537683
def b3:Int:=9442809160960
def b7:Int:=7443687874782
def bb:Int:=0xf56b0219f00
def bc:Int:=944280916096
def be:Int:=5700258203520
def bg:Int:=0x80d2a1492b00
def bk:Int:=0x8c100d000d00
def bl:Int:=52810585887488
def bp:Int:=26405292943744
def bq:=-0xfc7f76dbdce
def br:Int:=32105551147264
def bu:Int:=41513787601280
def bv:Int:=5665685496576
def bA:Int:=50594989792512
def bC:Int:=0xf8d95989680
def bF:Int:=0xbe1bd507d600
def bG:Int:=25517890846720
def bH:Int:=79215878831232
def bI:Int:=96316653441792
def bL:Int:=1226992251880
def bM:Int:=20019185925250
def bN:Int:=8294647562805
def bO:Int:=0xb4887f3e172
def bP:Int:=28501291017600
def bT:Int:=20205996730025
def bY:Int:=0xbcc868d0f780
def bZ:Int:=33729993195008
def ca:Int:=57560527515648
def cc:Int:=0xa34565d1cd00
def cd:Int:=0xb90fd5525500
def ce:Int:=55026181982464
def cf:Int:=72563272251136
def ci:Int:=0x71450bb09480
def cp:Int:=0x5c9050ec1b00
def cq:Int:=17849885879808
def cr:Int:=363027312927488
def cw:Int:=0xbb6bc04d1328
def cx:Int:=0xfc7f76dbdce
def cy:Int:=2095133547208
def cz:Int:=28328427482880
def cA:Int:=96954758422280
def cF:Int:=0x9017c4a2f900
def cG:Int:=34837791242496
def cH:Int:=69675582484992
def cQ:Int:=0xdad9f11bf00
def d1:=-52054572218730
def d2:Int:=0x6291c0c1b900
def d3:Int:=0xb22192d7200
def d4:Int:=0xca31efd18600
def d5:Int:=0xd7575ec0e400
def d6:Int:=0xe96e516770
def d7:Int:=0xf11b189c5300
def d8:Int:=18885618321920
def d9:Int:=21555769542560
def da:Int:=2798270041344
def db:Int:=31709371470592
def dc:Int:=417484232729098
def dd:Int:=538555368957696
def de:Int:=593501001868800
def df:Int:=67988225958912
def dg:Int:=69945933204992
def dh:Int:=78923417275392
def di:Int:=885983623568
def dj:Int:=88716451836416
def dk:Int:=93962766519040
def du:Int:=0x43185eab71100
def dv:Int:=0x5b0966542e8a
def dw:Int:=0x5be2e049814d
def dx:Int:=0x63996d66fd180
def dy:Int:=0xba9c3404900
def dz:Int:=0xce1dcedb780
def dA:Int:=0xeb3b385580
def dB:Int:=22091556609088
def dC:Int:=310216727040000
def dD:Int:=41473237814025
def dE:Int:=6134961259400
def dF:Int:=62030732289850
def dG:Int:=66099664126720
def dM:=-0x63081927292a
def dN:=-26794333233870
def dO:Int:=0xbb99039b0d7c
def dP:Int:=355749647254272
def dQ:Int:=37456708176506
def dR:Int:=64211102294528
def dS:Int:=69704568581044
def dT:Int:=73897284544256
def dU:Int:=76553672540160
def dV:Int:=77887684833280
def dW:Int:=80382999701610
def dX:Int:=80544072829184
def e9:=-0xbe1bd507d600
def ea:=-428736547511710
def eb:Int:=0x5e0bfc9b3000
def ec:Int:=0x8844472429e8
def ed:Int:=0xd6b462249d00
def ee:Int:=2832842748288
def ef:Int:=39915177256110
def eg:Int:=51619450970766
def eh:Int:=53489049048448
def ei:Int:=56656854965760
def ej:Int:=69480608114432
def eH:Int:=0x3c40aa8964900
def eI:Int:=0x48767ab928300
def eJ:Int:=0x48cb55c6dfd00
def eK:Int:=0x4b0c6114e1b00
def eL:Int:=0x618b841bbb00
def eM:Int:=0x6251d4ea46be
def eN:Int:=0x633cb4ca43f7
def eO:Int:=0x638f5fed3100
def eP:Int:=0x67daa991c380
def eQ:Int:=0x6997922ca700
def eR:Int:=0x7e73743442400
def eS:Int:=0x81759de57200
def eT:Int:=0x819bdea23b80
def eU:Int:=0x8c61d8e223740
def eV:Int:=0x9716d3a40f00
def eW:Int:=0x9807fa1aeb00
def eX:Int:=0xa8fbf548317
def eY:Int:=0xaa0d241dace
def eZ:Int:=0xb206c65d3a00
def f0:Int:=0xb3a3f425f80
def f1:Int:=0xb8a7e36f9280
def f2:Int:=0xbd93a4e57500
def f3:Int:=0xc6949b24980
def f4:Int:=0xd594c1a85325a
def f5:Int:=0xdd303649380
def f6:Int:=0xddbfad7a3a400
def f7:Int:=0xea47bd35f00
def f8:Int:=0xf768af9e48400
def f9:Int:=0xfcbf188a206
def fa:Int:=1717789152632
def fb:Int:=1842836069184
def fc:Int:=19760753824128
def fd:Int:=212411964326
def fe:Int:=236070229024
def ff:Int:=24023023110300
def fg:Int:=28026860295350
def fh:Int:=300773917879040
def fi:Int:=328747621631232
def fj:Int:=3680976755640
def fk:Int:=37265637017600
def fl:Int:=39901807424640
def fm:Int:=44791096839147
def fo:Int:=472140458048
def fp:Int:=47452289471700
def fq:Int:=481898513991936
def fr:Int:=49124913749120
def fs:Int:=50991169469184
def ft:Int:=51060314883072
def fu:Int:=5110472866812160
def fv:Int:=517866221056
def fw:Int:=52256686863744
def fx:Int:=524489789177600
def fy:Int:=560237008155648
def fz:Int:=575315406349056
def fA:Int:=6625758160152
def fB:Int:=6644539119616
def fC:Int:=66974799628928
def fD:Int:=698066706150080
def fE:Int:=7519674621824
def fF:Int:=7543094272704
def fG:Int:=79349693416192
def fH:Int:=8049807437696
def fI:Int:=85860417950848
def fJ:Int:=99202037320576
def gc:=-31634859647800
def gd:Int:=0x5c2c0411d5640
def gf:Int:=0x66e1b2f0e45c
def gg:Int:=0x6bd9ce738100
def gh:Int:=0x70f8e6edbf80
def gi:Int:=0x719e4be20e57
def gj:Int:=0x740abc18c000
def gk:Int:=0x8bf1df513b00
def gl:Int:=0x8f66f1c819a9
def gm:Int:=0x9309fe91df1
def gn:Int:=0x97d32241479c
def go:Int:=0xaa24b7af864
def gp:Int:=0xad5af93d9580
def gq:Int:=0xadcb13356470
def gr:Int:=0xb24f452d400
def gs:Int:=0xb936fe6c705
def gu:Int:=0xc0601666700
def gv:Int:=0xc53e4434b54
def gw:Int:=0xc60195761ba9
def gx:Int:=0xc6b26850fb00
def gy:Int:=0xcec0cb77bf00
def gz:Int:=0xf0ae980f1d74
def gA:Int:=0xff1c6f17d0500
def gB:Int:=18183949486946
def gC:Int:=18380018695680
def gD:Int:=19957588628055
def gE:Int:=21846150460247
def gF:Int:=2208586053384
def gG:Int:=23337316944842
def gH:Int:=26307805758464
def gI:Int:=290596513208960
def gJ:Int:=30216989315072
def gK:Int:=331543350316692
def gL:Int:=33775731420866
def gM:Int:=33924967565568
def gN:Int:=343208359192910
def gO:Int:=39164238367104
def gP:Int:=41950241813632
def gQ:Int:=424223897097052
def gR:Int:=44504558218688
def gS:Int:=5153367457896
def gT:Int:=51935450385280
def gU:Int:=523783386802
def gV:Int:=5341161302610
def gW:Int:=54366411628160
def gX:Int:=57328736365596
def gY:Int:=59824660883072
def gZ:Int:=660132323593600
def h0:Int:=66993190873038
def h1:Int:=723446997314490
def h2:Int:=802638778681600
def h3:Int:=8432498298752
def h4:Int:=848124189139200
def h5:Int:=8537338257604
def h6:Int:=88799762051246
def h7:Int:=91004033404062
def h8:Int:=93215320406871
@[reducible] def c0:List FQ.C:=[p [h9,hJ] [1,1]]
@[reducible] def c1:List FQ.C:=[p [h9,ih,iU] [1,2,1]]
@[reducible] def c2:List FQ.C:=[p [ja,jg] [1,1],p [jn,jr] [1,1],p [hH,jH] [-1,1],p [hH,hK] [-1,1],p [hU,i3] [1,1],p [dH,dY] [1,-1],p [dH,el] [1,1],p [fM,dH] [-1,1],p [fM,dY] [1,-1],p [fM,el] [1,1],p [em,hg] [1,1],p [dH,hg] [1,1],p [dY,el] [1,1],p [em,el] [1,1],p [dH,fO] [1,1],p [em,fO] [1,1],p [dY,fO] [1,1],p [dH,fP] [1,1],p [em,fP] [1,1],p [dY,fP] [1,1],p [ij,hj] [1,-1],p [hj,iq] [1,1]]
@[reducible] def c3:List FQ.C:=[p [ir,iu,iC,iH,iL] [-4,4,4,4,1]]
@[reducible] def c4:List FQ.C:=[p [g3,iV,ba,j3,j4] [4,4,4,4,1],p [g3,hy,j5,j6,j7] [4,4,4,4,1],p [g3,j8,j9,bf,jb] [4,4,4,4,1],p [c,jc,jd,g8,hz,hA] [1,1,1,2,-3,1],p [je,jf,bn,hB,jh,hz] [1,1,1,2,-3,1]]
@[reducible] def c5:List FQ.C:=[p [c,eG,ji,jj,jk,jl,jm,ba] [3,3,1,9,1,6,-1,5],p [hC,hA,e7,jo,hD,hE,jp,bo] [-1,-5,-1,1,2,1,3,3]]
@[reducible] def c6:List FQ.C:=[p [g9,ga,A,jq,js,bn,c,eG,jt] [2,4,1,1,1,2,51,43,-1],p [g9,ga,hF,hG,bn,c,eG,gb,ju] [2,4,1,1,2,51,43,1,-1],p [g9,ga,hF,hG,bn,c,eG,gb,jv] [2,4,1,1,2,51,43,1,1],p [jw,jx,bf,jy,A,jz,hy,jA,jB] [5,-1,2,6,14,2,1,1,2],p [c,D,jC,jD,A,jE,jF,jG,hI] [14,1,6,1,2,5,2,-1,2],p [hC,bf,hE,bn,jI,A,hD,jJ,jK] [-4,56,24,4,8,8,8,20,-1],p [jL,e8,jM,hB,jN,jO,jP,jQ] [4,6,8,14,6,12,12,-3]]
@[reducible] def c7:List FQ.C:=[p [hL,D,hM,hN,hO,A,hI,hP,ba,hQ] [2,4,8,8,-6,4,12,10,8,1],p [hR,hS,hT,d,ha,hV,g8,hW,hX,hY] [1,25,42,42,50,15,20,2,5,-10],p [hZ,i0,i1,bd,i2,ha,e8,g8,i4,i5] [8,412,76,164,8,152,168,336,23,16]]
@[reducible] def c8:List FQ.C:=[p [q,fK,bJ,M,bD,d,c,t,cs,ba,I,e,bB,hb,b] [1,gc,f3,bA,gO,i,df,U,be,0xcd6f516b100,g,l,h,j,y],p [q,fK,bJ,M,bD,d,c,t,w,ba,I,e,bB,hb,dl] [1,gc,f3,bA,gO,i,df,U,y,0x62b8b5f22300,g,l,h,j,bu],p [q,fK,bJ,M,bD,d,c,t,w,ba,e,bB,bz,b,B] [1,gc,f3,bA,gO,i,df,U,be,bG,l,h,j,bu,g],p [q,B,bj,dm,d,c,dn,t,cR,w,r,bE,hc,N,b,ek] [3,b1,dC,cF,b7,dP,dT,bv,dV,bC,V,W,b0,dX,ci,eg],p [q,B,bj,dm,d,c,dn,t,cR,w,r,bE,bz,N,b,ek] [3,b1,dC,cF,b7,dP,dT,bv,dV,bC,V,W,b0,dX,ci,eg],p [q,bo,B,x,d,c,fL,t,f,bd,dm,r,bE,bU,b,i6] [1,eb,g,bp,i,0xdcdd1d85100,bA,U,br,cc,bl,l,h,j,y,0xc01fb0d94c0],p [q,f,hd,B,bd,d,fL,c,t,x,dZ,r,bE,bU,b] [1,br,bA,g,cc,i,bA,df,U,bp,eb,l,h,j,y],p [q,bd,B,hd,d,f,c,t,cR,x,dZ,r,bE,bU,b] [1,cc,g,bA,i,6808056251008,df,U,bA,1107798047488,eb,l,h,j,y],p [q,i7,J,bj,B,bn,d,D,t,f,x,he,r,bE,bU,b,hf] [3,514181404916736,0xc9e5cb0eb100,dC,b1,659616523808000,b7,0xc9e5cb0eb100,bv,bI,bH,380420549093888,V,W,b0,bg,55497197857856],p [q,bd,bj,B,c,d,i8,t,f,x,dZ,r,bE,bU,b] [1,0x7541556cf000,bA,g,0x99ddded85e00,i,bA,U,br,bp,bl,l,h,j,y],p [q,dl,ba,fL,B,bd,d,c,t,w,dZ,r,bE,bU,bo] [1,bu,gJ,bA,g,cc,i,df,U,y,bl,l,h,j,bA],p [q,gb,bj,B,c,d,D,J,t,N,f,r,bE,bU,e7,b,dI] [1,0x5f0dea83eb00,eb,g,66880427911424,i,51702787840000,51702787840000,U,bl,be,l,h,j,-0xa6e67c361600,y,0xc01fb0d94c0],p [q,bj,f,B,c,d,x,t,N,i9,r,bE,bU,b,dn] [1,bA,18238807676416,g,gg,i,0xb675bc98e80,U,27733486941696,bl,l,h,j,y,bA],p [q,bj,dm,d,c,dn,t,cR,w,I,r,bE,bU,N,b,ia] [3,dC,cF,b7,dP,dT,bv,dV,bC,b1,V,W,b0,dX,ci,39607939415616],p [q,bj,dm,d,c,dn,t,cR,w,I,r,bE,cg,N,ib,b] [3,dC,cF,b7,dP,dT,bv,dV,bC,b1,V,W,b0,dX,eg,ci],p [q,bj,dm,d,c,dn,t,cR,w,I,r,bE,hc,N,ek,b] [3,dC,cF,b7,dP,dT,bv,dV,bC,b1,V,W,b0,dX,eg,ci],p [q,B,bj,dm,d,c,dn,t,cR,w,r,bE,bz,N,ek,b] [3,b1,dC,cF,b7,dP,dT,bv,dV,bC,V,W,b0,dX,eg,ci]]
@[reducible] def c9:List FQ.C:=[p [q,cI,cj,bf,ct,ck,d,w,M,cS,bn,cu,I,r,b9,b8,b4] [1,di,dg,d3,da,d9,i,y,dk,d6,cq,b3,g,l,h,j,dN],p [q,B,cj,bf,ct,ck,d,w,M,cS,bn,cu,cI,r,b9,bz,b4] [1,g,dg,d3,da,d9,i,y,dk,d6,cq,b3,di,l,h,j,dN],p [q,cI,cj,w,ct,cu,d,cS,M,ck,bf,I,r,b9,b8,bn,b4] [1,di,dg,y,da,b3,i,d6,dk,d9,d3,g,l,h,j,cq,dN],p [q,B,cj,w,ct,cu,d,cS,M,ck,bf,cI,r,b9,bz,bn,b4] [1,g,dg,y,da,b3,i,d6,dk,d9,d3,di,l,h,j,cq,dN],p [q,bV,bm,bj,bJ,bo,d,cJ,f,x,I,r,b9,b8,bd,b,b4] [3,U,d5,ei,cp,eS,b7,d7,bI,bH,b1,V,W,b0,fq,bg,dM],p [q,B,bm,bj,bJ,bo,d,cJ,f,x,bV,r,b9,bz,bd,b,b4] [3,b1,d5,ei,cp,eS,b7,d7,bI,bH,U,V,W,b0,fq,bg,dM],p [q,bV,c,bj,bQ,bh,d,cJ,N,f,I,r,b9,b8,bR,b,b4] [3,U,fy,fh,fz,fG,b7,d7,cF,bC,b1,V,W,b0,d5,bg,dM],p [q,B,c,bj,bQ,bh,d,cJ,N,f,bV,r,b9,bz,bR,b,b4] [3,b1,fy,fh,fz,fG,b7,d7,cF,bC,U,V,W,b0,d5,bg,dM],p [q,en,M,A,bf,d,cj,bm,f,x,I,r,b9,b8,b,b4] [1,bc,fJ,fv,cQ,i,fH,b3,br,bp,g,l,h,j,y,bq],p [q,B,M,A,bf,d,cj,bm,f,x,en,r,b9,bz,b,b4] [1,g,fJ,fv,cQ,i,fH,b3,br,bp,bc,l,h,j,y,bq],p [q,bf,bm,A,d,bn,eo,M,f,x,I,r,b9,b8,b,b4] [1,cQ,b3,ft,i,f7,bc,eL,br,bp,g,l,h,j,y,bq],p [q,bm,fN,bf,M,d,bD,A,f,x,I,r,b9,b8,b,b4] [1,b3,bc,f3,ej,i,20278620045184,0xd5a70292580,0xac1ac06f180,6126672898560,g,l,h,j,y,bq],p [q,cB,ep,A,bf,d,bD,cu,M,f,x,I,r,b9,b8,b,b4] [1,354105343536,590175572560,0xcd106f49330,19548103245984,i,7294757448864,7082106870720,dh,0xce750d93ac0,8487375188800,g,l,h,j,y,bq],p [q,er,M,d,bD,bm,A,f,x,I,r,b9,b8,bf,b,b4] [3,fo,f2,b7,60835860135552,d8,eh,35480793306240,gC,b1,V,W,b0,40939042561152,bg,d1],p [q,es,M,bm,A,d,bD,bf,f,x,I,r,b9,b8,b,b4] [3,fe,gy,b3,eh,b7,gP,gY,gW,fk,b1,V,W,b0,bg,d1],p [q,c,bn,bf,A,d,e0,eo,f,x,I,r,b9,b8,M,b,b4] [1,b3,f7,cQ,ft,i,b3,bc,br,bp,g,l,h,j,eL,y,bq],p [q,bJ,A,c,e0,M,d,bd,ic,f,x,I,r,b9,b8,b,b4] [1,bl,b3,y,cz,db,i,eQ,bc,br,bp,g,l,h,j,y,bq],p [q,cB,ep,e0,A,d,cu,M,bD,f,ba,I,r,b9,b8,b,b4] [1,354105343536,590175572560,0xbda43d555c0,7575869974608,i,20114175701376,dh,778723033536,be,9089387283712,g,l,h,j,y,bq],p [q,er,e0,M,A,d,cu,c,bD,f,bf,I,r,b9,b8,b,b4] [3,fo,fk,f2,44299039700608,b7,gC,d8,51645850787712,bC,0xc28b75c7f80,b1,V,W,b0,bg,d1],p [q,es,e0,c,M,bf,d,bd,cK,f,x,I,r,b9,b8,b,b4] [3,fe,20981616395776,20981616395776,0xc44234f61e00,96005499079296,b7,0x614bc7892b00,5769403617408,bI,bH,b1,V,W,b0,bg,d1],p [q,B,bJ,c,M,d,bd,bo,f,x,cB,r,b9,bz,bm,b,b4] [1,g,bl,d8,db,i,eQ,dz,br,bp,bc,l,h,j,cz,y,bq],p [q,cB,bQ,bj,M,d,c,x,N,f,I,r,b9,b8,bR,b,b4] [1,bc,eO,fC,db,i,eP,fb,fr,fF,g,l,h,j,cz,y,bq],p [q,B,bQ,bj,M,d,c,x,N,f,cB,r,b9,bz,bR,b,b4] [1,g,eO,fC,db,i,eP,fb,fr,fF,bc,l,h,j,cz,y,bq],p [q,et,x,bD,M,d,cK,bn,f,I,r,b9,b8,b,b4] [1,bc,fB,fc,dh,i,dz,cq,f0,g,l,h,j,y,bq],p [q,B,x,bD,M,d,cK,bn,f,et,r,b9,bz,b,b4] [1,g,fB,fc,dh,i,dz,cq,f0,bc,l,h,j,y,bq],p [q,bm,bn,bf,d,eo,A,f,x,I,r,b9,b8,M,b,b4] [1,b3,f7,cQ,i,bc,ft,br,bp,g,l,h,j,eL,y,bq],p [q,fN,M,bf,A,d,bm,bD,f,bn,I,r,b9,b8,b,b4] [1,bc,ej,fE,20808752861056,i,b3,bp,be,gr,g,l,h,j,y,bq],p [q,cL,ep,A,bf,d,M,c,bD,f,x,I,r,b9,b8,b,b4] [11,ee,7554247328768,0xdbe2b5b25700,0xcd3ac4f25080,27293522207534,839829162546432,cz,0x862bb91a1280,0xbb06fe958880,0x81ffda10b600,18248224638171,44453192806055,2699382954136,44042209035550,519354503852800,-0xad97a1b727da],p [q,er,A,bf,d,M,bm,bD,f,x,I,r,b9,b8,b,b4] [3,fo,eh,40939042561152,b7,f2,d8,60835860135552,35480793306240,gC,b1,V,W,b0,bg,d1],p [q,es,A,M,d,bm,bf,bD,f,x,I,r,b9,b8,b,b4] [3,fe,eh,gy,b7,b3,gY,gP,gW,fk,b1,V,W,b0,bg,d1],p [q,B,bV,c,bd,d,bJ,bo,f,x,cL,r,b9,bz,bm,b,b4] [25,dD,dA,gp,gA,dF,h4,gd,h2,gZ,dB,dw,dE,dv,dx,du,ea],p [q,cL,bV,bj,c,d,bQ,bh,N,f,I,r,b9,b8,bR,b,b4] [25,dB,dA,eU,fu,dF,f8,fD,eK,eT,dD,dw,dE,dv,dx,du,ea]]
@[reducible] def c10:List FQ.C:=[p [q,B,bV,bj,c,d,bQ,bh,N,f,cL,r,b9,bz,bR,b,b4] [25,dD,dA,eU,fu,dF,f8,fD,eK,eT,dB,dw,dE,dv,dx,du,ea],p [q,bn,bf,d,bm,eo,A,f,x,I,r,b9,b8,M,b,b4] [1,f7,cQ,i,b3,bc,ft,br,bp,g,l,h,j,eL,y,bq],p [q,fN,A,bf,bm,d,bD,M,f,bn,I,r,b9,b8,b,b4] [1,bc,20808752861056,fE,b3,i,bp,ej,be,gr,g,l,h,j,y,bq],p [q,cM,ep,bD,d,M,bf,f,x,I,r,b9,b8,A,b,b4] [5,1416421374144,3304983206336,54179054421120,bO,394617086376960,0x68ff50e92880,0x60b93c907080,77847410297600,bN,bT,bL,bM,0x5ead8f7b73c0,ed,-86757620364550],p [q,er,bf,bd,bm,d,M,f,x,I,r,b9,b8,bJ,b,b4] [3,fo,94428091609600,0x6ea8e7aa7d00,d8,b7,f2,bI,bH,b1,V,W,b0,7346811087104,bg,d1],p [q,es,M,A,bm,d,bf,f,x,I,r,b9,b8,bD,b,b4] [3,fe,gy,eh,b3,b7,gY,gW,fk,b1,V,W,b0,gP,bg,d1],p [q,B,M,bd,d,bJ,bo,f,x,cM,r,b9,bz,bm,b,b4] [1,g,dy,gk,i,gM,gT,br,bp,bc,l,h,j,dG,y,bq],p [q,cM,M,bj,c,d,bQ,bh,N,f,I,r,b9,b8,bR,b,b4] [1,bc,dy,fI,eW,i,eV,f5,bl,be,g,l,h,j,dG,y,bq],p [q,B,M,bj,c,d,bQ,bh,N,f,cM,r,b9,bz,bR,b,b4] [1,g,dy,fI,eW,i,eV,f5,bl,be,bc,l,h,j,dG,y,bq],p [q,cI,cj,bf,ct,cu,d,w,cS,bn,ck,I,r,cl,bw,M,bW] [1,di,dg,d3,da,b3,i,y,d6,cq,d9,g,l,h,j,dk,dN],p [q,cI,cj,ck,ct,bn,d,cS,M,bf,cu,I,r,cl,bw,w,bW] [1,di,dg,d9,da,cq,i,d6,dk,d3,b3,g,l,h,j,y,dN],p [q,bV,bm,bj,bJ,bo,d,cJ,f,x,I,r,cl,bw,bd,b,bW] [3,U,d5,ei,cp,eS,b7,d7,bI,bH,b1,V,W,b0,fq,bg,dM],p [q,bV,c,bj,bQ,bh,d,cJ,N,f,I,r,cl,bw,bR,b,bW] [3,U,fy,fh,fz,fG,b7,d7,cF,bC,b1,V,W,b0,d5,bg,dM],p [q,en,M,A,bf,d,cj,bm,f,x,I,r,cl,bw,b,bW] [1,bc,fJ,fv,cQ,i,fH,b3,br,bp,g,l,h,j,y,bq],p [q,cB,bJ,c,M,d,bd,bo,f,x,I,r,cl,bw,bm,b,bW] [1,bc,bl,d8,db,i,eQ,dz,br,bp,g,l,h,j,cz,y,bq],p [q,cB,bQ,bj,M,d,c,x,N,f,I,r,cl,bw,bR,b,bW] [1,bc,eO,fC,db,i,eP,fb,fr,fF,g,l,h,j,cz,y,bq],p [q,et,x,bD,M,d,cK,bn,f,I,r,cl,bw,b,bW] [1,bc,fB,fc,dh,i,dz,cq,f0,g,l,h,j,y,bq],p [q,cL,bV,c,bd,d,bJ,bo,f,x,I,r,cl,bw,bm,b,bW] [25,dB,dA,gp,gA,dF,h4,gd,h2,gZ,dD,dw,dE,dv,dx,du,ea],p [q,cL,bV,bj,c,d,bQ,bh,N,f,I,r,cl,bw,bR,b,bW] [25,dB,dA,eU,fu,dF,f8,fD,eK,eT,dD,dw,dE,dv,dx,du,ea],p [q,cM,M,bd,d,bJ,bo,f,x,I,r,cl,bw,bm,b,bW] [1,bc,dy,gk,i,gM,gT,br,bp,g,l,h,j,dG,y,bq],p [q,cM,M,bj,c,d,bQ,bh,N,f,I,r,cl,bw,bR,b,bW] [1,bc,dy,fI,eW,i,eV,f5,bl,be,g,l,h,j,dG,y,bq],p [q,cI,cj,bf,ct,cu,d,w,cS,bn,ck,I,r,cm,bw,M,cb] [1,di,dg,d3,da,b3,i,y,d6,cq,d9,g,l,h,j,dk,26794333233870],p [q,cI,cj,ck,ct,bn,d,cS,M,bf,cu,I,r,cm,bw,w,cb] [1,di,dg,d9,da,cq,i,d6,dk,d3,b3,g,l,h,j,y,26794333233870],p [q,bV,bm,bj,bJ,bo,d,cJ,f,x,I,r,cm,bw,bd,b,cb] [3,U,d5,ei,cp,eS,b7,d7,bI,bH,b1,V,W,b0,fq,bg,0x63081927292a],p [q,bV,c,bj,bQ,bh,d,cJ,N,f,I,r,cm,bw,bR,b,cb] [3,U,fy,fh,fz,fG,b7,d7,cF,bC,b1,V,W,b0,d5,bg,0x63081927292a],p [q,en,M,A,bf,d,cj,bm,f,x,I,r,cm,bw,b,cb] [1,bc,fJ,fv,cQ,i,fH,b3,br,bp,g,l,h,j,y,cx],p [q,cB,bJ,c,M,d,bd,bo,f,x,I,r,cm,bw,bm,b,cb] [1,bc,bl,d8,db,i,eQ,dz,br,bp,g,l,h,j,cz,y,cx],p [q,cB,bQ,bj,M,d,c,x,N,f,I,r,cm,bw,bR,b,cb] [1,bc,eO,fC,db,i,eP,fb,fr,fF,g,l,h,j,cz,y,cx],p [q,et,x,bD,M,d,cK,bn,f,I,r,cm,bw,b,cb] [1,bc,fB,fc,dh,i,dz,cq,f0,g,l,h,j,y,cx],p [q,cL,bV,c,bd,d,bJ,bo,f,x,I,r,cm,bw,bm,b,cb] [25,dB,dA,gp,gA,dF,h4,gd,h2,gZ,dD,dw,dE,dv,dx,du,428736547511710],p [q,cL,bV,bj,c,d,bQ,bh,N,f,I,r,cm,bw,bR,b,cb] [25,dB,dA,eU,fu,dF,f8,fD,eK,eT,dD,dw,dE,dv,dx,du,428736547511710],p [q,cM,M,bd,d,bJ,bo,f,x,I,r,cm,bw,bm,b,cb] [1,bc,dy,gk,i,gM,gT,br,bp,g,l,h,j,dG,y,cx]]
@[reducible] def c11:List FQ.C:=[p [q,cM,M,bj,c,d,bQ,bh,N,f,I,r,cm,bw,bR,b,cb] [1,bc,dy,fI,eW,i,eV,f5,bl,be,g,l,h,j,dG,y,cx],p [q,bj,c,J,B,d,D,cK,ie,f,x,eu,r,bE,bU,bo,b,dI] [3,0xe62c795e4700,0xc7419a56f500,71369169946624,b1,b7,71369169946624,gx,bv,bI,bH,431273427735296,V,W,b0,51472352372224,bg,94225328569600],p [q,cB,c,J,B,d,D,cK,bd,f,x,eu,r,bE,bU,bo,b,dI] [3,ee,ei,60037798953472,b1,b7,60037798953472,gx,298404173143808,bI,bH,521924395680512,V,W,b0,296052513298560,bg,94225328569600],p [q,bo,bd,J,B,d,D,cL,cK,f,x,eu,r,bE,bU,c,b,dI] [3,296052513298560,0xed0b5598cb00,ej,b1,b7,ej,ee,0x9bc187e34200,bI,bH,569138441485312,V,W,b0,cz,bg,0x64ba0cfcfdc0],p [q,bo,c,J,B,d,D,cM,cK,f,x,eu,r,bE,bU,bj,b,dI] [1,24396937814144,74287233285376,gH,g,i,gH,bc,60232773324032,br,bp,0xa9ae191d9d00,l,h,j,74287233285376,y,37703648963840],p [q,ig,dZ,B,w,d,ii,cI,x,bd,bj,r,bE,bU,fQ,bo,dI] [1,b3,cQ,g,y,i,0x9512f7d29900,U,fE,0x7a0c3c72b500,45325483972608,l,h,j,d8,33597933302784,b3],p [o,J,fR,z,c,bh,d,D,cC,t,N,w,e,b2,cT,ev,b,B] [1,bb,4216249149376,bG,ca,bZ,i,bb,cH,U,bl,be,g,l,h,j,bu,cA],p [o,J,fR,z,c,bh,d,D,cC,t,N,w,e,b2,cT,bs,b,B] [1,bb,fd,bG,ca,bZ,i,bb,cH,U,bl,be,g,l,h,j,bu,cA],p [o,J,fR,z,cC,c,bh,d,D,t,N,w,e,b2,cT,bs,b,B] [1,bb,fd,bG,cH,ca,bZ,i,bb,U,bl,be,g,l,h,j,bu,cA],p [o,J,hh,bh,c,d,D,z,cC,t,N,w,e,b2,cT,ev,b,B] [1,bb,h3,bZ,ca,i,bb,bG,61243084186240,U,bl,be,g,l,h,j,bu,cA],p [o,J,fS,z,c,bh,d,D,hh,t,N,w,e,b2,cT,bs,b,B] [1,bb,34625379278170,bG,ca,bZ,i,bb,cH,U,bl,be,g,l,h,j,bu,cA],p [o,J,b4,bh,c,d,D,z,cC,t,N,w,e,b2,cN,bs,b,B] [1,bb,gU,bZ,ca,i,bb,bG,cH,U,bl,be,g,l,h,j,bu,cA],p [o,t,J,cC,z,c,d,D,B,bh,N,w,e,bB,e1,bs,b,ik] [1,U,bb,cH,bG,ca,i,bb,cA,bZ,bl,be,g,l,h,j,bu,fd],p [o,t,J,cC,z,c,d,D,B,bh,N,w,e,b2,e1,bs,b,cb] [1,U,bb,cH,bG,ca,i,bb,cA,bZ,bl,be,g,l,h,j,bu,fd],p [o,bx,hi,A,bd,bt,bf,c,t,cs,e,ew,fT,ct,b5,b,dp] [1,cy,h3,bG,cc,ef,29137533038976,35882674811648,U,be,g,j,l,br,i,y,h],p [o,bx,hi,A,dl,bd,bt,c,t,w,ba,e,ew,fT,bf,b5,dp] [1,cy,h3,bG,bu,cc,ef,df,U,y,gJ,g,j,l,61243084186240,i,h],p [o,J,bx,bt,D,c,z,t,N,f,e,ew,fT,dJ,e7,b5,b,dp] [1,bb,cy,ef,bb,93506116805632,bG,U,bl,be,g,j,l,cH,-0x600fd86ca600,i,y,h],p [o,t,il,J,bd,bt,A,fQ,D,c,cs,e,b2,bz,bX,b5,b,cO] [1,U,cH,bb,0x65eaa54b5100,ef,95193473331712,dR,bb,df,be,g,l,h,j,i,y,gU],p [o,z,fU,t,bo,b5,bt,D,ba,dl,w,e,b2,bz,bX,J,c,cO] [1,0x65eaa54b5100,cH,U,bb,i,ef,bb,gJ,bu,y,g,l,h,j,bb,0xa3c06359f500,gU]]
@[reducible] def c12:List FQ.C:=[p [q,bd,bo,B,im,d,cJ,c,t,f,x,he,r,bE,bU,io,b,hf] [1,cc,eb,g,bA,i,bA,gg,U,br,bp,bk,l,h,j,bA,y,25297494896256],p [o,ip,J,cC,c,bi,d,D,z,bh,t,N,w,e,b2,cT,ev,b,B] [5,bA,0x5c0820c9ba00,0xf0279d0f9f00,355262623968256,bA,bO,0x5c0820c9ba00,gj,0xb81041937400,b3,0x661b6be10800,bP,bN,bT,bL,bM,bY,417313805721384],p [o,fS,cU,z,J,c,d,D,A,bi,t,w,ba,e,b2,cT,ev,b,B] [5,0xc82f201f240,bF,cf,bk,cd,bO,bk,ce,bF,b3,bP,cr,bN,bT,bL,bM,bY,cw],p [o,J,fS,z,A,c,d,D,bi,cU,t,w,ba,e,b2,cT,bs,b,B] [5,bk,gL,cf,ce,cd,bO,bk,bF,bF,b3,bP,cr,bN,bT,bL,bM,bY,cw],p [o,J,b4,z,A,c,d,D,bi,cU,t,w,ba,e,b2,cN,bs,b,B] [5,bk,dQ,cf,ce,cd,bO,bk,bF,bF,b3,bP,cr,bN,bT,bL,bM,bY,cw],p [o,t,J,cU,bi,z,c,d,D,A,B,cs,ba,e,bB,e1,bs,b,bW] [5,b3,bk,bF,bF,cf,cd,bO,bk,ce,cw,bP,306024730892288,bN,bT,bL,bM,ed,gL],p [o,dl,J,cU,w,z,c,d,D,A,B,ba,t,e,bB,e1,bs,bi,bW] [5,bY,bk,bF,ed,cf,cd,bO,bk,ce,cw,778165188940288,b3,bN,bT,bL,bM,bF,gL],p [o,dq,cU,bi,z,c,e2,fV,b5,bo,w,ba,e,b2,e1,bs,b,cb] [1,U,gD,gE,gl,gw,h8,gV,i,gi,be,gs,g,l,h,j,bu,0xb4c3aeb6d26],p [o,e2,dq,z,bi,c,d,cC,B,bh,N,w,e,b2,cg,bs,b,hk] [1,73257731778816,U,27406452678912,U,0x841e7b6aef00,i,45256338558720,48116270569736,0x5dbfd7d85b00,47144900390912,be,g,l,h,j,bu,eY],p [o,dq,cU,bi,z,fV,bo,e2,b5,c,w,ba,e,b2,cg,bs,b,hk] [1,U,gD,gE,gl,gV,gi,h8,i,gw,be,gs,g,l,h,j,bu,eY],p [o,e2,dq,z,bi,c,d,cC,B,bh,N,w,e,b2,cN,bs,b,cV] [1,73257731778816,U,27406452678912,U,0x841e7b6aef00,i,45256338558720,48116270569736,0x5dbfd7d85b00,47144900390912,be,g,l,h,j,bu,eY],p [o,cV,dq,z,w,cU,fV,bo,bi,b5,e2,c,ba,e,b2,cN,bs,b] [1,eY,U,gl,be,gD,gV,gi,gE,i,h8,gw,gs,g,l,h,j,bu],p [o,J,bx,bh,c,bS,d,D,z,t,N,w,e,hl,fW,fX,cW,b,B] [1,bb,cy,bZ,ca,cG,i,bb,bG,U,bl,be,g,30796591896491,h,j,l,bu,cA],p [o,J,dK,bh,c,bx,d,D,t,N,w,e,z,fW,fX,hl,bS,b,B] [1,bb,l,bZ,ca,cy,i,bb,U,bl,be,g,bG,h,j,cG,cG,bu,gf],p [o,J,bx,bh,c,d,D,z,t,N,w,e,fY,hm,B,bX,bS,b,hn] [1,bb,cy,bZ,ca,i,bb,bG,U,bl,be,g,h,cG,cA,j,cG,bu,l],p [o,J,bh,c,bx,d,D,z,t,N,w,e,fY,hm,B,bX,dK,bS,b] [1,bb,bZ,ca,cy,i,bb,bG,U,bl,be,g,h,cG,gf,j,l,cG,bu],p [o,J,bx,bh,c,fZ,d,D,z,t,N,w,e,B,bS,bX,cW,b,dp] [1,bb,cy,bZ,ca,30796591896491,i,bb,bG,U,bl,be,g,cA,cG,j,l,bu,h],p [o,J,bh,c,fZ,d,D,z,t,N,w,e,B,bx,bX,dK,bS,b,dp] [1,bb,bZ,ca,cG,i,bb,bG,U,bl,be,g,gf,cy,j,l,cG,bu,h],p [o,it,bi,bn,w,z,J,d,D,cX,B,b6,t,e,bB,iv,bs,b,bW] [3,0x758dcead0f00,bl,0x9814624b3000,bC,dU,0x830f27454100,b7,0x830f27454100,98455846242816,0x9f795fa6ab18,-0x899375f41d00,bv,b1,V,W,b0,ci,48324408563222],p [o,z,b6,bi,J,A,c,d,D,t,B,w,ba,e,b2,bw,cv,b,iw] [5,cf,e9,bF,bk,ce,cd,bO,bk,b3,cw,bP,cr,bN,bT,bL,bM,bY,dQ],p [o,D,b6,J,A,c,d,z,t,bi,w,ba,e,bB,b8,ch,B,b,ix] [5,bk,e9,bk,ce,cd,bO,cf,b3,bF,bP,cr,bN,bT,bL,bM,cw,bY,dQ],p [o,t,iy,z,b6,d,iz,cX,B,bh,bi,cs,e,b2,bz,bX,b,cO] [3,bv,830093913917440,dU,-79215878831232,b7,0xd21813801380,0xda592601a80,31242538019352,397790594123008,dR,bC,b1,V,W,b0,bg,34024067316342],p [o,b6,fU,t,A,c,bt,e8,b5,bd,cs,e,b2,bz,bX,iA,b,cO] [1,bA,bk,U,cc,gg,0x80559abfdeae,dR,i,cc,be,g,l,h,j,bA,y,-7908714911950],p [o,cs,b6,A,J,c,d,D,B,t,e8,iB,e,b2,bz,bX,bd,b,cO] [5,bP,e9,gj,bk,0x7710e1415e00,bO,bk,cw,b3,321055511472640,bF,bN,bT,bL,bM,281590019706112,ed,dQ],p [o,dq,bo,b6,J,bh,d,D,ho,B,e8,cs,e,b2,bz,bX,bn,b,cO] [1,U,409532660552960,-0xc4fab1425a00,0x9a19ea37ea00,0xa4e4a57c600,i,0x9a19ea37ea00,gx,390765583019784,dR,be,g,l,h,j,291087735629312,y,73032208620082],p [o,D,b6,t,iD,c,d,J,iE,B,fQ,cs,e,b2,bz,bX,bd,b,cO] [5,cc,-285580419995136,b3,285580419995136,54360709799424,bO,cc,gj,359178807251752,321055511472640,bP,bN,bT,bL,bM,cc,ed,50215653599866],p [o,b5,b6,fU,t,z,bt,hp,c,N,cs,e,b2,bz,bX,e7,b,cO] [1,i,bA,bk,U,cc,0x80559abfdeae,bA,298101672070656,dR,be,g,l,h,j,-64211102294528,y,-7908714911950],p [o,iF,D,w,J,b6,d,cX,t,B,dl,ba,iG,e,b2,bz,bX,bi,cO] [1,6795088724928,44057797733760,y,30467620283904,-61193137233984,i,23930428225152,U,79989867920264,bu,0x6e9cd3f78200,32312979571648,g,l,h,j,30467620283904,0x9c08f1fbc12],p [o,ey,b5,b6,z,w,bt,bK,ck,cn,bi,e,bB,cg,cv,N,c,cD] [27,fs,h0,f6,eR,eI,f4,eJ,f1,fx,eZ,fm,eN,fA,eM,fi,eH,-723446997314490],p [o,b6,ez,iI,bh,hq,bt,b5,iJ,g0,f,x,e,bB,cg,cv,b,cD] [1,99367224023552,0xcbf4d0fff400,0x86bb67c95700,80151232295680,376430148804864,0xd90cf22458ae,i,U,99367224023552,br,bp,g,l,h,j,y,-44943579475598],p [o,dr,ez,iK,bi,bo,B,d,g1,b6,f,ba,e,bB,cg,cv,b,cD] [7,19763869291904,0x90514cc289f00,gH,0x476e5c8bc9b00,0x8629f5e6c5f00,0x678609a09e538,f9,0x7d44343c02b00,-0x3c32570a6c400,fl,0xc1479e4b98c00,eX,28288395422035,fa,fg,330498320633600,297927853082142],p [o,b6,ez,bi,cX,g0,bt,b5,hr,hq,f,bd,e,bB,cg,cv,b,cD] [3,-26089854249600,432303319794432,bl,0x89794df59900,0xa1c6b5ad4180,67565823269130,b7,bv,360680545330560,bC,307869959443072,b1,V,W,b0,bg,-23726144735850]]
@[reducible] def c13:List FQ.C:=[p [o,dr,b6,bd,A,c,bt,eA,b5,f,x,e,bB,cg,cv,g2,b,cD] [1,bc,48904517798656,cc,59442858412288,dh,0x7d426ac8baae,39461708637696,i,br,bp,g,l,h,j,73386676203264,y,bq],p [o,dr,z,e7,b6,bt,c,b5,g2,N,f,e,bB,cg,cv,hp,b,cD] [1,bc,0xc59fb2f66100,-90581822531328,88366226436352,0xc50a350906ae,296213110238464,i,0xae6a5a24a100,bl,be,g,l,h,j,dh,y,bq],p [o,eB,b6,bo,iM,b5,bt,g1,bd,f,x,e,bB,cg,cv,c,b,cD] [1,bc,-0xf6d62d20480,gr,fE,i,5990209690542,gh,0xb4728c641700,br,bp,g,l,h,j,0x6a221764e000,y,0xc76424db212],p [o,g1,B,hr,c,ho,d,bi,cX,b6,f,bd,e,bB,cg,cv,b,cD] [3,288416102613888,69519374289432,bv,432303319794432,38276836270080,b7,bl,7266874808704,-98354296966272,bC,524021619340288,b1,V,W,b0,bg,48377880917622],p [o,cY,c,A,b6,bK,bt,cZ,b5,f,x,e,bB,cg,cv,z,b,cD] [3,bv,d2,dj,de,d4,dc,cp,b7,bI,bH,b1,V,W,b0,dd,bg,-80382999701610],p [o,cY,A,b5,cZ,b6,bt,c,bK,f,x,e,bB,cg,cv,z,b,cD] [3,bv,dj,b7,cp,de,dc,d2,d4,bI,bH,b1,V,W,b0,dd,bg,-80382999701610],p [o,ey,b5,z,b6,bt,w,ck,cn,bK,bi,e,b2,dL,bs,N,c,cV] [27,fs,h0,eR,f6,f4,eI,f1,fx,eJ,eZ,fm,eN,fA,eM,fi,eH,h1],p [o,dr,b6,cn,bK,bn,bt,b5,f,x,e,b2,dL,bs,ez,b,cV] [1,bc,24053228308288,64312998128064,4870139715776,77733536193024,68541075009582,i,br,bp,g,l,h,j,30388030562496,y,cx],p [o,dr,eA,c,b5,g0,bt,z,b6,f,x,e,b2,dL,bs,g2,b,cV] [1,bc,b3,0x99253a8d1600,i,30018899476736,0x7d426ac8baae,0x87f813facc00,48904517798656,br,bp,g,l,h,j,73386676203264,y,cx],p [o,eB,b5,cX,bK,bt,c,hs,bd,f,x,e,b2,dL,bs,b6,b,cV] [3,ee,b7,22559023865472,gh,0xf249ead1d20a,35743836900992,29151430383232,624363654306688,bI,bH,b1,V,W,b0,321755534274816,bg,52054572218730],p [o,cY,c,A,b6,bK,bt,cZ,b5,f,x,e,b2,dL,bs,z,b,cV] [3,bv,d2,dj,de,d4,dc,cp,b7,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,cY,c,b5,cZ,A,bt,b6,bK,f,x,e,b2,dL,bs,z,b,cV] [3,bv,d2,b7,cp,dj,dc,de,d4,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,ey,b5,z,b6,bt,w,ck,cn,bi,bK,e,b2,cN,bs,N,c,e3] [27,fs,h0,eR,f6,f4,eI,f1,fx,eZ,eJ,fm,eN,fA,eM,fi,eH,h1],p [o,dr,b6,eA,bK,A,bt,b5,c,cn,f,x,e,b2,cN,bs,b,e3] [1,bc,32531965842304,0x9f693d06a40,4044836722368,18608081054848,h6,i,21909293028480,44879614079808,br,bp,g,l,h,j,y,cx],p [o,eB,c,b5,cX,bt,bK,hs,bd,f,x,e,b2,cN,bs,b6,b,e3] [3,ee,35743836900992,b7,22559023865472,0xf249ead1d20a,gh,29151430383232,624363654306688,bI,bH,b1,V,W,b0,321755534274816,bg,52054572218730],p [o,cY,bK,A,b6,cZ,bt,c,b5,f,x,e,b2,cN,bs,z,b,e3] [3,bv,d4,dj,de,cp,dc,d2,b7,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,cY,c,b5,cZ,A,bt,b6,bK,f,x,e,b2,cN,bs,z,b,e3] [3,bv,d2,b7,cp,dj,dc,de,d4,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,bi,b6,A,ds,c,iN,D,z,J,t,w,ba,e,b2,b8,ch,b,dt] [5,bF,e9,ce,-0xb4887f3e172,cd,dQ,bk,cf,bk,b3,bP,cr,bN,bT,bL,bM,bY,-0xc6b44840f49a],p [o,J,c,bi,ds,b6,A,D,t,dt,z,w,ba,e,bB,b8,ch,b,iO] [5,bk,cd,bF,-0xb4887f3e172,e9,ce,bk,b3,-0xc6b44840f49a,cf,bP,cr,bN,bT,bL,bM,bY,dQ],p [o,ey,ds,cn,bK,bi,z,dt,b6,w,c,e,b2,b8,ch,N,ck,e4] [27,fs,-66993190873038,fx,eJ,eZ,eR,f4,f6,eI,eH,fm,eN,fA,eM,fi,f1,h1],p [o,dr,A,c,ds,bK,b6,eA,dt,f,x,e,b2,b8,ch,cn,b,e4] [1,bc,18608081054848,21909293028480,-2481229291594,4044836722368,32531965842304,0x9f693d06a40,h6,br,bp,g,l,h,j,44879614079808,y,cx],p [o,eB,ds,dt,iP,cn,c,z,x,N,f,e,b2,b8,ch,b6,b,e4] [1,bc,-2481229291594,h6,0xf68beb88580,31981900022912,21631755761408,21631755761408,1982933549696,48844718788096,7683191753216,g,l,h,j,-9442809160960,y,cx],p [o,cY,c,dt,b6,bK,cZ,A,ds,f,x,e,b2,b8,ch,z,b,e4] [3,bv,d2,dc,de,d4,cp,dj,-7443687874782,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,cY,ds,c,cZ,b6,A,dt,bK,f,x,e,b2,b8,ch,z,b,e4] [3,bv,-7443687874782,d2,cp,de,dj,dc,d4,bI,bH,b1,V,W,b0,dd,bg,dW],p [o,bi,g4,A,iQ,c,b6,D,z,J,t,w,ba,e,b2,b8,ch,b,eC] [15,627080242364928,bO,0x962358175b00,0x6633355b1f6e,610432963772160,-627080242364928,462001696417536,0xc5fcdc32e500,462001696417536,cz,85503873052800,0x3de83a617a900,24883942688415,60617990190075,fj,60057557775750,622706814019200,-643026679430236],p [o,t,g4,c,bi,A,b6,cn,D,bn,eC,cs,J,e,bB,b8,ch,b,cX] [3,bv,i,0x7df23d35af90,dR,dU,-65485315390576,74913416353012,fp,0xdc01032a220,-8743869721228,bC,fp,b1,V,W,b0,bg,1274213096048],p [o,dl,g4,c,bi,A,b6,cn,D,w,J,ba,t,e,bB,b8,ch,bn,eC] [3,ci,i,0x7df23d35af90,65485315390576,dU,-65485315390576,74913416353012,fp,bg,fp,287106914116944,bv,b1,V,W,b0,0xee8bd377c90,-8743869721228],p [o,iR,eC,c,bK,b6,z,dq,b5,cn,bi,w,e,b2,b8,ch,N,b] [9,0x5fa76450b13e,527244954625566,0xc08641939800,0x9bc859138d00,426573760096256,417942864328192,0xf756f83a900,22331063624346,0xd3ae5c46c900,0x5ed7094d6800,51302323831680,0xd943f2383f9,36370794114045,gF,36034534665450,0x93c23200b300,373624088411520],p [o,bi,b6,A,cn,iS,bK,D,c,J,t,w,ba,e,b2,b8,ch,b,iT] [21,474789977465760,-425611668270576,552268477512848,491608375007628,52105815123474,0xee8bd377c90,332166026301900,952962767671392,332166026301900,39659798476032,0x6cdf172c1d80,315347628760032,34837519763781,84865186266105,gS,84080580886050,871789539626880,26469877966280]]
@[reducible] def c14:List FQ.C:=[p [o,bx,A,J,c,eD,d,D,z,bi,t,w,ba,e,iW,fW,fX,g5,b,B] [5,ec,ce,bk,cd,fw,bO,bk,cf,bF,b3,bP,cr,bN,32050690133719,bL,bM,bT,bY,cw],p [o,bx,A,J,c,d,D,z,bi,t,w,ba,e,fY,iX,B,bX,eD,b,hn] [5,ec,ce,bk,cd,bO,bk,cf,bF,b3,bP,cr,bN,bL,fw,cw,bM,fw,bY,bT],p [o,bx,A,J,c,fZ,d,D,z,cE,t,w,ba,e,B,ht,bX,cW,b,dp] [5,ec,ce,bk,cd,32050690133719,bO,bk,cf,bF,b3,bP,cr,bN,cw,fw,bM,bT,bY,bL],p [o,bx,bJ,J,c,eD,bt,D,z,bi,t,w,cR,e,dJ,b5,ew,g5,b,dp] [3,42931189145092,84040203097836,62443593441104,316064161362672,V,22756747464210,62443593441104,0x920f2ce916ec,48494392152060,bv,bC,0xbc6d395490c,b1,39846363701612,b7,b0,V,ci,W],p [o,J,dK,c,z,D,b5,t,N,w,e,bx,e5,dJ,iY,hu,ct,bS,b,co] [1,bb,l,58356954140660,bG,bb,i,U,0xfe7ae7f5518,be,g,cy,j,34526419820020,h,W,17661423222516,8007674370100,bu,0xa358c0a0ad6]]
@[reducible] def c15:List FQ.C:=[p [o,J,bx,bh,c,bS,z,D,b5,t,N,w,e,iZ,hv,eE,cW,j0,hu,b,co] [1,bb,cy,bZ,ca,26093921521268,bG,bb,i,U,bl,be,g,j,22052722175263,h,l,W,8007674370100,bu,0xa358c0a0ad6],p [o,dK,A,cW,c,ht,cE,D,z,b5,t,w,ba,e,J,eE,e5,cP,bx,b,co] [5,0xa9cd23e45e5,ce,h5,cd,48575710108104,bF,bk,cf,bO,b3,bP,cr,bN,bk,bL,bM,fj,ec,bY,0xf127913a0c2e],p [o,b5,dK,bS,A,cP,J,D,w,d0,c,ba,e,z,t,hw,eF,cE,bx,b,co] [5,bO,9091974743473,fj,44719447066672,51152393837052,0x8ab93bace850,0x8ab93bace850,bP,0xa1baf5520f8,0xbfc1ebf20c70,349775796607184,bN,82870007166928,b3,bL,bM,0xba17610e67f0,0x8596a47de088,bY,0xed231d409e1e],p [o,b5,dJ,bS,A,cP,J,D,w,d0,c,ba,e,z,t,eE,e5,cE,bx,b,co] [3,b7,65432807291716,ff,5010928855668,0xd08f8bddb07,dS,dS,bC,V,0x9abc1782c438,gv,b1,71542743684492,bv,W,b0,gX,gR,ci,h7]]
@[reducible] def c16:List FQ.C:=[p [o,bx,A,J,c,eD,bi,D,z,b5,t,w,ba,e,eF,e6,bB,g5,j1,j2,b,co] [5,ec,ce,bk,cd,h5,bF,bk,cf,bO,b3,bP,cr,bN,bM,bL,0xa9cd23e45e5,h5,fj,40038371850500,bY,0xc6b44840f49a],p [o,b5,bx,bS,A,cP,J,D,w,z,c,ba,e,hw,t,d0,cW,hx,cE,g6,b,co] [7,f9,gq,gG,go,gm,dO,dO,fl,gn,gK,gQ,eX,fa,gu,gm,gB,fg,gz,56053720590700,gI,gN],p [o,b5,bx,bS,A,cP,J,D,w,z,c,ba,e,e5,t,d0,dJ,e6,cE,g6,b,co] [3,b7,gR,ff,5010928855668,V,dS,dS,bC,71542743684492,0x9abc1782c438,gv,b1,b0,bv,V,65432807291716,W,gX,gF,ci,h7],p [o,b5,bx,ct,bS,cP,J,D,w,z,c,N,e,e5,t,dJ,e6,g7,cE,d0,b,co] [3,b7,38614995409664,4489877515488,ff,V,66759787176532,66759787176532,bC,dU,0x9f39dc90afdc,3968826175308,b1,b0,bv,71249664692020,W,gF,48494392152060,V,ci,82169689190526],p [o,b5,bx,bS,A,cP,J,D,c,z,w,ba,e,t,d0,e6,eF,g6,cE,cW,b,co] [7,f9,gq,gG,go,61004799067893,dO,dO,gK,gn,fl,gQ,eX,gu,4951078477193,fa,fg,gS,gz,gG,gI,gN],p [o,b5,bx,bS,A,cP,J,D,w,z,c,ba,e,e6,t,d0,cW,eF,cE,g7,b,co] [7,f9,gq,gB,go,66158166525789,dO,dO,fl,gn,gK,gQ,eX,fa,gu,gm,gB,fg,gz,gS,gI,gN],p [o,b5,bx,bh,bS,cP,J,D,w,z,c,ba,e,hx,t,d0,hv,eE,cE,g7,b,co] [3,b7,gR,0x7276d3d60c14,32716403645858,0xd08f8bddb07,dS,dS,bC,dU,0xd63edabeff7c,gv,b1,b0,bv,V,32716403645858,W,gX,ff,ci,h7]]
end _F420_0
private theorem _k0:W.ok 1 _F420_0.c0=true:=by decide +kernel
private theorem _k1:W.ok 2 _F420_0.c1=true:=by decide +kernel
private theorem _k2:W.ok 3 _F420_0.c2=true:=by decide +kernel
private theorem _k3:W.ok 5 _F420_0.c3=true:=by decide +kernel
private theorem _k4:W.ok 6 _F420_0.c4=true:=by decide +kernel
private theorem _k5:W.ok 7 _F420_0.c5=true:=by decide +kernel
private theorem _k6:W.ok 8 _F420_0.c6=true:=by decide +kernel
private theorem _k7:W.ok 9 _F420_0.c7=true:=by decide +kernel
private theorem _k8:W.ok 16 _F420_0.c8=true:=by decide +kernel
private theorem _k9:W.ok 17 _F420_0.c9=true:=by decide +kernel
private theorem _k10:W.ok 17 _F420_0.c10=true:=by decide +kernel
private theorem _k11:W.ok 17 _F420_0.c11=true:=by decide +kernel
private theorem _k12:W.ok 18 _F420_0.c12=true:=by decide +kernel
private theorem _k13:W.ok 18 _F420_0.c13=true:=by decide +kernel
private theorem _k14:W.ok 19 _F420_0.c14=true:=by decide +kernel
private theorem _k15:W.ok 20 _F420_0.c15=true:=by decide +kernel
private theorem _k16:W.ok 21 _F420_0.c16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem geFarG256Psi73psidx1098a0n0P {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G256Psi73psidx1098a0n0P:JRulesB72 .d .psi 256 ⟨118583215751424,118583215751424,-179518456319232,31634859647800,71770716032200,-103405575680000,-18960130144712,0,2481229291594,128923466526720,1888561832192,-5700258203520,-42396406547704,1658929512561,4041199346005,0,245398450376⟩ 4003837185050 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero hdz ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pos;have m7:=h.q.he.1;have m8:=h.q.he.2;have m9:=h.q.hv.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x4:=h.q.hr;have x8:=h.limit;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  have cashZ : 256≤z ∨ 4*(k-r+w)≤ -3*256 ∨ (4*(k-r+w)= -2*256 ∧ 4*256≤yJ ∧ -4*256≤yW) ∨ (4*(k-r+w)= -256 ∧ 2*256≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     have hh73:=ps73 rfl hz72
     clear * - hh hb0 hh73
     omega
    have hpz:=h.cz
    clear * - hpz hdz hz72
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q3,q6,t0,w0⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q3 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0,t3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact W.g16 _k8 0 q3 re erz ezr x1 x3 m6 q0 un x9 q6 w0 o0 bzero
    ·exact W.g16 _k8 1 q3 re erz ezr x1 x3 m6 bone un x9 q6 w0 o0 q0
   ·exact W.g16 _k8 2 q3 re erz ezr x1 x3 m6 bone un q6 w0 t3 bzero o0
  ·rcases h.noGPay with q1|⟨q1,y6⟩|q1
   ·exact False.elim (W.f8 _k6 0 u2 hz.hw m7 az q1 u1 m9 x0 q3)
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_1 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩|⟨q2,q7,y8⟩
     ·exact W.g17 _k9 0 y6 hz.hw x4 ur q1 x1 bone erz q4 m9 av x9 x2 q6 q7 q3
     ·exact W.g17 _k9 1 q7 hz.hw x4 ur q1 x1 bone erz q4 m9 av y6 x2 q6 y8 q3
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k9 2 q4 hz.hw bone ur av x1 q7 erz q0 x4 x9 x2 q6 q8 m9 q3
      ·exact W.g17 _k9 3 q8 hz.hw bone ur av x1 q7 erz q0 x4 q4 x2 q6 o1 m9 q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k9 4 q1 x8 ez re m8 x1 q4 q0 ut x9 x2 q6 q8 q2 bzero q3
      ·exact W.g17 _k9 5 q8 x8 ez re m8 x1 q4 q0 ut q1 x2 q6 o1 q2 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k9 6 q1 x3 ez vr x0 x1 q4 uv q0 x9 x2 q6 q8 q7 bzero q3
      ·exact W.g17 _k9 7 q8 x3 ez vr x0 x1 q4 uv q0 q1 x2 q6 o1 q7 bzero q3
    ·have mixZ:=pickZero73_1 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩|⟨q2,q7,y8⟩
     ·exact W.g17 _k9 8 y5 erz m7 x4 x1 hz.hw x8 q0 ut x9 x2 q6 q7 bzero q3
     ·exact W.g17 _k9 9 q7 erz m7 x4 x1 hz.hw x8 q0 ut y5 x2 q6 y8 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·rcases h.zero66 with q9|q9|q9|q9
       ·exact False.elim (W.f1 _k0 0 q9 q0)
       ·exact False.elim (W.f3 _k2 0 q4 q9)
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t4⟩|y4|y4|y4
        ·exact False.elim (W.f1 _k0 0 y4 q0)
        ·exact False.elim (W.f3 _k2 0 q4 y4)
        ·exact W.g17 _k9 10 x4 x8 m7 x1 m9 y4 erz q0 ut x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 11 x8 t4 x4 erz x1 ezr m7 q0 ut x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 12 y5 y4 m7 x4 x1 ezr av erz q0 ut x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 13 y4 erz x1 ezr x8 m7 q0 ut x9 x2 q6 q8 x4 bzero q3
        ·exact W.g17 _k9 14 y4 erz x8 m7 x1 ezr x4 q0 ut x9 x2 q6 q8 bzero q3
       ·rcases h.zero67 with y4|y4|y4|⟨y4,t4⟩|y4|y4|y4
        ·exact False.elim (W.f1 _k0 0 y4 q0)
        ·exact False.elim (W.f3 _k2 0 q4 y4)
        ·exact W.g17 _k9 15 x3 m9 x4 m7 x1 q9 y4 q0 ut x9 x2 q6 q8 erz bzero q3
        ·exact W.g17 _k9 16 re m7 x3 q9 erz x1 q2 y4 q0 ut x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 17 y5 y4 q9 m7 x1 av erz ezr q0 un x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 18 y4 q9 erz m7 x1 av x3 ezr q0 x4 x9 x2 q6 q8 bzero q3
        ·exact W.g17 _k9 19 y4 q9 x3 erz x4 x1 q2 y1 q0 ut x9 x2 q6 q8 bzero q3
      ·exact W.g17 _k9 20 q8 re x3 erz x1 q2 m8 q0 ut y5 x2 q6 o1 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k9 21 y5 vr ez erz x1 x3 ut uv q0 x9 x2 q6 q8 q7 bzero q3
      ·exact W.g17 _k9 22 q8 vr ez erz x1 x3 ut uv q0 y5 x2 q6 o1 q7 bzero q3
    ·have mixZ:=pickZero73_1 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩|⟨q2,q7,y8⟩
     ·exact W.g17 _k9 23 y5 ut ezr erz x1 y1 m9 q0 x9 x2 q6 q7 bzero q3
     ·exact W.g17 _k9 24 q7 ut ezr erz x1 y1 m9 q0 y5 x2 q6 y8 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·rcases h.zero67 with q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
       ·exact False.elim (W.f1 _k0 0 q9 q0)
       ·exact False.elim (W.f3 _k2 1 q9 q4)
       ·exact W.g17 _k9 25 x8 m9 x4 x1 q9 m7 q0 ut x9 x2 q6 q8 erz bzero q3
       ·exact W.g17 _k9 26 o3 erz x4 m7 x1 x8 ezr q0 m9 x9 x2 q6 q8 bzero q3
       ·exact W.g17 _k9 27 y5 q9 m7 x4 x1 erz x3 ezr q0 ut x9 x2 q6 q8 bzero q3
       ·exact W.g17 _k9 28 q9 m7 x4 x1 erz x8 ezr q0 ut x9 x2 q6 q8 bzero q3
       ·exact W.g17 _k9 29 q9 m7 erz x1 x8 x4 ezr q0 ut x9 x2 q6 q8 bzero q3
      ·exact W.g17 _k9 30 q8 q1 x3 q2 x1 re m8 q0 ut y5 x2 q6 o1 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k9 31 y5 q1 ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
      ·exact W.g17 _k10 0 q8 q1 ez x3 x1 vr x0 uv q0 y5 x2 q6 o1 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·rcases h.zero67 with q9|q9|q9|⟨q9,o3⟩|q9|q9|q9
       ·exact False.elim (W.f1 _k0 0 q9 q0)
       ·exact False.elim (W.f3 _k2 1 q9 q4)
       ·exact W.g17 _k10 1 m9 x4 x1 x8 q9 m7 q0 ut x9 x2 q6 q8 erz bzero q3
       ·exact W.g17 _k10 2 o3 m7 x4 x8 x1 ezr erz q0 m9 x9 x2 q6 q8 bzero q3
       ·exact W.g17 _k10 3 y5 q9 ezr x1 erz x4 q0 ut x9 x2 q6 q8 m7 bzero q3
       ·exact W.g17 _k10 4 q9 x4 q2 x8 x1 erz q0 ut x9 x2 q6 q8 re bzero q3
       ·exact W.g17 _k10 5 q9 erz m7 x8 x1 x4 q0 ut x9 x2 q6 q8 ezr bzero q3
      ·exact W.g17 _k10 6 q8 erz q2 x1 re m8 q0 ut y5 x2 q6 o1 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_1 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩|⟨q5,q8,o1⟩
      ·exact W.g17 _k10 7 y5 erz ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
      ·exact W.g17 _k10 8 q8 erz ez x3 x1 vr x0 uv q0 y5 x2 q6 o1 q7 bzero q3
  ·rcases h.noGPay with q1|⟨q1,y6⟩|q1
   ·exact False.elim (W.f8 _k6 1 u2 hz.hw az q1 u1 m9 x0 m7 q3)
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 9 y6 hz.hw x4 ur av x1 bone q4 m9 q1 x9 x2 q6 q7 erz q3
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 10 q4 hz.hw q0 ur m9 x1 q7 erz x4 av x9 x2 q6 q8 bone q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 11 q1 x8 ez re m8 x1 q4 q0 ut x9 x2 q6 q8 q2 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 12 q1 x3 ez vr x0 x1 q4 uv q0 x9 x2 q6 q8 q7 bzero q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 13 y5 erz m7 x4 x1 hz.hw x8 q0 ut x9 x2 q6 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 14 y5 re x3 erz x1 q2 m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 15 y5 vr ez erz x1 x3 ut uv q0 x9 x2 q6 q8 q7 bzero q3
    ·have mixZ:=pickZero73_2 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 16 y5 ut ezr erz x1 y1 m9 q0 x9 x2 q6 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 17 y5 q1 x3 q2 x1 re m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 18 y5 q1 ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 19 y5 erz q2 x1 re m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_2 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 20 y5 erz ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
  ·rcases h.noGPay with q1|⟨q1,y6⟩|q1
   ·exact False.elim (W.f8 _k6 2 u2 hz.hw az q1 u1 m9 x0 m7 q3)
   ·rcases h.cash67 with q0|⟨q0,q4⟩
    ·exact False.elim (W.f1 _k0 0 q1 q0)
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 21 y6 hz.hw x4 ur av x1 bone q4 m9 q1 x9 x2 q6 q7 erz q3
   ·rcases h.zeros60 with ⟨q0,q4⟩|⟨q0,q4⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩
    ·rcases h.cash67 with q2|⟨q2,q7⟩
     ·exact False.elim (W.f1 _k0 0 q0 q2)
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 22 q4 hz.hw q0 ur m9 x1 q7 erz x4 av x9 x2 q6 q8 bone q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 23 q1 x8 ez re m8 x1 q4 q0 ut x9 x2 q6 q8 q2 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 24 q1 x3 ez vr x0 x1 q4 uv q0 x9 x2 q6 q8 q7 bzero q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 25 y5 erz m7 x4 x1 hz.hw x8 q0 ut x9 x2 q6 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 26 y5 re x3 erz x1 q2 m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 27 y5 vr ez erz x1 x3 ut uv q0 x9 x2 q6 q8 q7 bzero q3
    ·have mixZ:=pickZero73_3 (by decide) q3 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q2,q7⟩
     ·exact W.g17 _k10 28 y5 ut ezr erz x1 y1 m9 q0 x9 x2 q6 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 29 y5 q1 x3 q2 x1 re m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 30 y5 q1 ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k10 31 y5 erz q2 x1 re m8 q0 ut x9 x2 q6 q8 x8 bzero q3
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      have mixZ:=pickZero73_3 (by decide) q3 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨q5,q8⟩
      ·exact W.g17 _k11 0 y5 erz ez x3 x1 vr x0 uv q0 x9 x2 q6 q8 q7 bzero q3
  ·rcases cashZ with q1|q1|⟨q1,y6,y9⟩|⟨q1,y6⟩|q1
   ·have mixZ:=pickZero73_4 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact W.g16 _k8 3 q1 ez kwz x1 x3 kz m6 uk bone x2 q6 y1 uv bzero q3
    ·exact W.g16 _k8 4 q1 ez kwz x1 x3 kz m6 uk bone x2 q6 y1 uv bzero q3
    ·rcases h.vCases with q2|⟨q2,q7,y8,o6,o4,o7⟩
     ·rcases h.fix with q5|⟨q5,q8,o1⟩
      ·rcases splitGap53 h.q.hp (by decide) (63) with q9|q9
       ·exact False.elim (W.f6 _k4 0 kwz q9 m9 ez q0)
       ·rcases splitMultiple53 hb0 (by decide) (-3) with y4|y4
        ·exact W.g16 _k8 5 m8 q1 ut x1 x3 h.q.hK m6 q5 q2 kwz x2 q6 q4 bzero y4
        ·rcases h.zeros60 with ⟨o2,o8⟩|⟨o2,o8⟩|⟨o2,o8,t1,t5⟩|⟨o2,o8,t1,t5⟩|⟨o2,o8,t1,t5⟩|⟨o2,o8,t1,t5⟩|⟨o2,o8,t1,t5⟩
         ·exact False.elim (W.f1 _k0 0 o2 q5)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with t7|t7
          ·rcases step53 r (128) with t6|t6
           ·exact W.g16 _k8 6 q5 t6 q1 q2 x1 h.q.hK x3 m6 ut q9 x2 q6 q4 bzero
           ·exact W.g18 _k12 0 q2 m8 q1 ay x1 o8 x3 m6 q5 ut t6 x2 q6 q4 t7 bzero y4
          ·rcases step53 k (0) with t6|t6
           ·rcases step53 r (128) with w1|w1
            ·exact W.g16 _k8 7 q2 q1 w1 x1 q5 x3 m6 uk ut q9 x2 q6 q4 bzero
            ·exact W.g16 _k8 8 t6 u2 ez q1 m9 x1 u1 m6 q5 ut w1 x2 q6 q4 bzero y4
           ·exact W.g16 _k8 9 q2 ez q1 x3 x1 t6 m6 q5 ut q9 x2 q6 q4 bzero
         ·exact W.g17 _k11 1 ez x3 u2 q1 x1 u1 t1 h.pay.floor q5 ut o8 x2 q6 q4 m8 bzero q0
         ·exact W.g17 _k11 2 t5 x3 u2 q1 x1 u1 t1 q2 q5 ut o8 x2 q6 q4 m8 bzero q0
         ·exact W.g17 _k11 1 ez x3 u2 q1 x1 u1 t1 h.pay.floor q5 ut o8 x2 q6 q4 m8 bzero q0
         ·exact W.g17 _k11 3 m8 q2 u2 q1 x1 u1 t5 t1 q5 ut o8 x2 q6 q4 x3 bzero q0
         ·exact W.g17 _k11 4 m8 x3 u2 q1 x1 u1 t5 t1 q5 ut o8 x2 q6 q4 ez bzero q0
      ·rcases h.uCases with q9|⟨q9,o3,t2,o9,w3⟩
       ·rcases splitGap53 h.q.hp (by decide) (63) with y4|y4
        ·exact False.elim (W.f6 _k4 1 kwz m9 y4 ez q0)
        ·rcases splitGap53 h.modT (by decide) (0) with o2|o2
         ·exact False.elim (W.f2 _k1 0 q5 q9 o2)
         ·exact W.g16 _k8 10 o2 un h.q.hK q1 q2 x1 x3 m6 bone y4 x2 q6 q4 m8
       ·rcases splitGap53 h.q.hp (by decide) (63) with y4|y4
        ·exact False.elim (W.f6 _k4 2 kwz ez y4 m9 q0)
        ·exact W.g17 _k11 5 t2 y4 q1 bone x1 w3 o1 ut q2 ez x2 q6 q4 um m8 q0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv q2
      rcases h.neg hz with q5|⟨q5,q8⟩
      ·exact W.g16 _k8 11 q5 ez q1 x3 x1 u1 u2 m6 uv o4 x2 q6 q4 q2 bzero q0
      ·rcases splitGap53 h.q.hp (by decide) (64) with q9|q9
       ·exact False.elim (W.f5 _k3 0 q2 q8 ve q9 q0)
       ·exact W.g16 _k8 12 ez o4 q1 x3 x1 ut m6 uv q9 x2 q6 q4 bzero kz
   ·have mixZ:=pickZero73_4 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 2 q0 q1)
    ·exact False.elim (W.f3 _k2 2 q0 q1)
    ·exact W.g16 _k8 13 ez kwz x1 x3 kz m6 uk bone x9 x2 q6 q4 uv bzero q1
   ·exact W.g16 _k8 14 ez kwz x1 x3 kz m6 uk bone x9 x2 q6 y9 uv q1 bzero
   ·have mixZ:=pickZero73_4 (by decide) q3 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact W.g16 _k8 15 ez kwz x1 x3 kz m6 uk bone x9 x2 q6 y1 uv q3 bzero
    ·exact W.g16 _k8 16 q4 ez kwz x1 x3 kz m6 uk bone x2 q6 y1 uv q3 bzero
    ·exact False.elim (W.f3 _k2 3 q1 q0)
   ·exact False.elim (W.f3 _k2 4 q1 q3)
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m5:=h.pay.floor;have m6:=h.pay.pos;have m7:=h.q.he.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x2:=h.q.hL;have x3:=h.q.hi;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q3,q6⟩|⟨q3,q6⟩|⟨q3,q6,t0⟩|⟨q3,q6,t0⟩|⟨q3,q6⟩
  ·rcases hf with q1|q1
   ·rcases geFarG256Psi73psidx1098a0n0P more with q0|q0|q0
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact W.g17 _k11 6 u2 q0 ie x3 x0 x1 u1 q1 m6 uv bone x9 x2 q6 q7 bzero hg
     ·exact W.g17 _k11 7 u2 q0 ie x3 x0 x1 u1 q1 m6 uv bone x9 x2 q6 y8 bzero hg
     ·exact False.elim (W.f3 _k2 5 q3 q2)
     ·exact False.elim (W.f3 _k2 6 q3 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact W.g18 _k12 1 q0 u2 q1 x3 av x1 u1 ie x0 m6 uv bone x9 x2 q6 q7 bzero hg
     ·exact W.g17 _k11 8 u2 q2 ie q1 x3 x0 x1 u1 m6 uv bone x9 x2 q6 y8 bzero hg
     ·exact False.elim (W.f3 _k2 5 q3 q2)
     ·exact False.elim (W.f3 _k2 6 q3 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact W.g17 _k11 9 u2 q0 x0 x3 x1 u1 ie q1 m6 uv bone x9 x2 q6 q7 bzero hg
     ·exact W.g17 _k11 10 u2 q3 ie x3 x0 x1 u1 q0 m6 uv bone x9 x2 q6 y8 bzero hg
     ·exact False.elim (W.f3 _k2 5 q3 q2)
     ·exact False.elim (W.f3 _k2 6 q3 q2)
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact W.g18 _k12 2 q3 q1 ie u2 x3 x1 u1 m7 av m6 bone un x9 x2 q6 q4 bzero hg
    ·exact W.g18 _k12 3 u2 q3 ie m7 x3 x1 u1 av q1 m6 bone un x9 x2 q6 y1 bzero hg
    ·exact False.elim (W.f3 _k2 5 q3 q0)
    ·exact False.elim (W.f3 _k2 6 q3 q0)
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 7 q3 q0)
    ·exact W.g17 _k11 11 u2 q3 x0 x3 x1 u1 ie q1 m6 uv bone x9 x2 q6 y1 bzero hg
    ·exact False.elim (W.f3 _k2 8 q3 q0)
    ·exact False.elim (W.f3 _k2 9 q3 q0)
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 7 q3 q0)
    ·exact W.g18 _k12 4 u2 q3 ie m7 x3 x1 u1 av q1 m6 bone un x9 x2 q6 y1 bzero hg
    ·exact False.elim (W.f3 _k2 8 q3 q0)
    ·exact False.elim (W.f3 _k2 9 q3 q0)
  ·rcases hf with q1|q1
   ·rcases id hp with q0|⟨q0,q4⟩|q0
    ·exact False.elim (W.f3 _k2 10 q0 q3)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact False.elim (W.f3 _k2 11 q2 q3)
     ·exact False.elim (W.f3 _k2 10 q7 q3)
     ·exact W.g17 _k11 12 m6 u2 q1 ie x3 x1 u1 hg x0 uv bone x9 q4 t0 y8 bzero q3
     ·exact False.elim (W.f3 _k2 12 q0 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact False.elim (W.f3 _k2 6 q2 q0)
     ·exact False.elim (W.f3 _k2 13 q7 q0)
     ·exact False.elim (W.f3 _k2 12 q2 q0)
     ·exact W.g17 _k11 13 m6 u2 q1 ie x3 x1 u1 hg x0 uv bone x9 x2 t0 q7 bzero q0
   ·rcases id hp with q0|⟨q0,q4⟩|q0
    ·exact False.elim (W.f3 _k2 10 q0 q3)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact False.elim (W.f3 _k2 11 q2 q3)
     ·exact False.elim (W.f3 _k2 10 q7 q3)
     ·rcases splitGap53 h.modT (by decide) (0) with q5|q5
      ·exact W.g18 _k12 5 m6 u2 q1 av ie x3 x1 u1 m7 hg q5 un x9 q4 t0 y8 bzero q0
      ·exact W.g18 _k12 6 q5 u2 q1 bone ie x3 x1 u1 m7 hg un m6 x9 q4 t0 y8 av q0
     ·exact False.elim (W.f3 _k2 12 q0 q2)
    ·rcases costs53 mix hp with ⟨q2,q7⟩|⟨q2,q7,y8⟩|⟨q2,q7,y8⟩|⟨q2,q7⟩
     ·exact False.elim (W.f3 _k2 6 q2 q0)
     ·exact False.elim (W.f3 _k2 13 q7 q0)
     ·exact False.elim (W.f3 _k2 12 q2 q0)
     ·exact W.g18 _k12 7 m5 q1 av ie x3 hw her cm h.q.he.2 bone un x9 x2 t0 q7 bzero q0
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 14 q0 q3)
    ·exact False.elim (W.f3 _k2 15 q4 q3)
    ·exact False.elim (W.f3 _k2 16 q0 q3)
    ·exact W.g18 _k12 8 hw m5 ie av x3 x1 q1 hg x0 uv bone x9 x2 t0 q4 bzero q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 14 q0 q3)
    ·exact False.elim (W.f3 _k2 15 q4 q3)
    ·exact False.elim (W.f3 _k2 16 q0 q3)
    ·exact W.g18 _k12 9 m5 q1 av ie her h.q.he.2 hw cm x3 bone un x9 x2 t0 q4 bzero q3
  ·rcases hf with q1|q1
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 17 q0 q3)
    ·exact False.elim (W.f3 _k2 18 q4 q3)
    ·exact False.elim (W.f3 _k2 19 q0 q3)
    ·exact W.g18 _k12 10 hw m5 ie av x3 x1 q1 hg x0 uv bone x9 x2 q6 q4 bzero q3
   ·rcases costs53 mix hp with ⟨q0,q4⟩|⟨q0,q4,y1⟩|⟨q0,q4,y1⟩|⟨q0,q4⟩
    ·exact False.elim (W.f3 _k2 17 q0 q3)
    ·exact False.elim (W.f3 _k2 18 q4 q3)
    ·exact False.elim (W.f3 _k2 19 q0 q3)
    ·exact W.g18 _k12 11 q3 m5 ie bone q1 her h.q.he.2 av cm hw x3 un x9 x2 q6 q4 bzero
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pos;have m7:=h.q.he.1;have x0:=h.q.hv.2;have x1:=h.q.hc;have x3:=h.q.hi;have x9:=h.cz;have u1:=h.b0;have u2:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix jetCost (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,JSpec72,dSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,q8⟩:=mixCell
     exact W.g19 _k14 0 hk m7 u2 x3 q1 x1 u1 ie av m6 bone un x9 wax0 wax1 q8 lmu bzero hg
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3⟩:=mixCell
      exact W.g18 _k12 12 u2 hk x0 x3 q1 x1 u1 ie m6 uv bone x9 wax0 wax1 o3 lmu bzero hg
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3⟩:=mixCell
      exact W.g18 _k12 13 u2 q0 x0 x3 hk x1 u1 m6 uv bone x9 ie wax1 o3 wax0 q5 bzero hg
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,q8,o1,t8⟩:=mixCell
     exact W.g19 _k14 1 hk m7 u2 x3 x1 u1 ie av m6 bone un x9 wax3 wax0 hg t8 q2 bzero wax1
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3,t2,o9⟩:=mixCell
      exact W.g18 _k12 14 u2 hk x0 x3 x1 u1 ie m6 uv bone x9 wax3 wax0 hg o9 q5 bzero wax1
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3,t2,o9⟩:=mixCell
      exact W.g18 _k12 15 u2 x0 x3 hk x1 u1 ie m6 uv bone x9 wax3 wax0 hg o9 q0 q5 bzero
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,q8,o1,t8⟩:=mixCell
     exact W.g19 _k14 2 hk m7 u2 x3 wax0 x1 u1 ie av m6 bone un x9 hg q1 t8 lmu bzero wax3
    ·rcases nearDiv53 nuq with q0|⟨q0,q4⟩
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3,t2,o9⟩:=mixCell
      exact W.g18 _k12 16 u2 hk x0 x3 wax0 x1 u1 ie m6 uv bone x9 hg q1 o9 lmu bzero wax3
     ·have q2:=q1
      have q5:=q1
      obtain ⟨q9,o3,t2,o9⟩:=mixCell
      exact W.g18 _k12 17 u2 x0 x3 wax0 x1 u1 ie m6 uv bone x9 hg hk o9 q0 q5 bzero wax3
   ·rcases nu with q1|q1
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,q8,o1⟩:=mixCell
     exact W.g19 _k14 3 hk re u2 x3 q1 y0 u1 ie av m6 bone uk x9 rv cm o1 lmu bzero wax2
    ·have q0:=q1
     have q2:=q1
     obtain ⟨q5,q8,o1⟩:=mixCell
     obtain ⟨q9,o3,t2⟩:=jetCell
     rcases h.vCases with y4|⟨y4,t4,w4,w6,w8,m1⟩
     ·rcases splitGap53 h.modT (by decide) (0) with o2|o2
      ·exact W.g17 _k11 14 hk h.q.hs m7 y4 y0 h.q.hr x3 m6 o2 x9 o1 wax0 ur cm bzero wax2
      ·exact W.g17 _k11 15 hk h.q.hs m7 o2 y4 y0 x3 m6 bone un x9 o1 wax0 h.q.hr cm wax2
     ·have vr:=hv y4
      exact W.g17 _k11 16 u2 hk y0 u1 x3 ie m6 uv w8 x9 o1 wax0 rv y4 cm bzero wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with q1|q1
   ·rcases nu2 with q0|q0
    ·rcases nu with q2|q2
     ·exact W.g21 _k16 0 hk m7 u2 x3 q1 av u1 ie cm m6 bone un x9 y2 y hL lmu3 q2 q0 bzero y0
     ·exact W.g21 _k16 1 cm hk q2 m7 q1 u2 u1 bone ie x3 un x9 y m6 lmu3 lmu y2 av q0 bzero y0
    ·rcases nu with q2|q2
     ·exact W.g21 _k16 2 cm hk q0 m7 q1 u2 u1 bone ie x3 un x9 y2 m6 lmu3 rv y av q2 bzero y0
     ·exact W.g21 _k16 3 cm hk ur q0 q1 u2 u1 bone ie x3 uv x9 y2 m6 rv y q2 av lmu3 bzero y0
   ·rcases nearDiv53 nuq3 with q0|⟨q0,q4⟩
    ·rcases nu2 with q2|q2
     ·rcases nu with q5|q5
      ·exact W.g21 _k16 4 cm hk q1 m7 q2 u2 u1 x3 ie bone un x9 m6 lmu2 y y2 q5 av lmu3 bzero y0
      ·exact W.g21 _k16 5 cm hk q1 m7 q2 u2 u1 bone ie x3 un x9 y m6 lmu2 lmu3 y2 av q5 bzero y0
     ·rcases nu with q5|q5
      ·exact W.g21 _k16 6 cm hk x0 q1 q5 u2 u1 bone ie x3 un x9 y2 m6 lmu q0 y av q2 bzero y0
      ·exact W.g20 _k15 0 u2 hk x0 x3 q1 ie u1 cm m6 uv bone x9 y2 q0 y lmu3 q5 q2 bzero y0
    ·rcases nu2 with q2|q2
     ·rcases nu with q5|q5
      ·exact W.g20 _k15 1 q0 m7 lmu2 x3 q2 av u1 ie cm m6 bone un x9 u2 y y2 q5 hk bzero y0
      ·exact W.g20 _k15 2 cm q0 q5 m7 q2 u2 u1 bone lmu2 x3 un x9 ie m6 y y2 av hk bzero y0
     ·rcases nu with q5|q5
      ·exact W.g20 _k15 3 cm rv q2 m7 q5 u2 u1 bone lmu x3 un x9 ie m6 y y2 av hk bzero y0
      ·exact W.g19 _k14 4 u2 q0 x3 ie u1 cm m6 uv bone x9 hk y2 rv y q5 ur q2 bzero y0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog ps73
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m6:=h.pay.pos;have m7:=h.q.he.1;have x2:=h.q.hL;have x3:=h.q.hi;have x9:=h.cz
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have bzero : 0 ≤ max (T-2) 0 := le_max_right _ _
  have bone : T-2 ≤ max (T-2) 0 := le_max_left _ _
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o5⟩|⟨y0,o5⟩|⟨y0,o5⟩
  ·have fresh73:4*(k-r+w)≤2*256 ∨ 4*(k-r+w)=3*256 ∧ -3*256≤yW ∨ 4*256≤4*(k-r+w):=by
     have hh73:=ps73 rfl rfl y0
     clear * - hh73 hb0
     omega
   have oneAll:=mainBands73 (by decide) (one y0) (mainY y0) (mainJ y0)
   simp only[JSpec72,dSpec,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (W.f8 _k6 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (W.f8 _k6 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨q1,y6,y9⟩:=mixCell
    exact W.g18 _k12 18 hw av h.q.hv.1 bone ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos h.cz wax1 wax2 y9 bzero wax0
   ·rcases fresh73 with q1|⟨q1,y6⟩|q1
    ·exact False.elim (W.f3 _k2 20 q1 wax0)
    ·exact W.g18 _k12 19 ie high.eq av h.so h.q.he.1 h.q.hi h.q.hc h.b0 h.pay.pos hg bone un h.cz h.q.hL wax1 y6 bzero wax0
    ·exact False.elim (W.f3 _k2 21 wax0 q1)
   ·obtain ⟨q1,y6,y9,o0⟩:=jetCell
    obtain ⟨q0,q4,y1,y5⟩:=mixCell
    exact W.g18 _k12 20 h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc ie h.pay.pos av bone un h.cz wax1 wax3 y5 hg bzero wax0
   ·obtain ⟨q1,y6,y9⟩:=mixCell
    rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
     ·rcases step53 k (165) with q5|q5
      ·exact False.elim (W.f8 _k6 5 high.eq h.q.hv.1 h.q.hv.2 h.q.ha h.so h.b0 hg q5 wax0)
      ·rcases step53 i (0) with q9|q9
       ·exact False.elim (W.f9 _k7 0 la h.b0 q9 h.q.he.2 high.eq h.q.ha hg q2 h.q.hv.1 wax0)
       ·exact W.g18 _k12 21 h.pay.pos q9 ie high.eq h.q.hc q5 h.q.ha hg h.q.hv.2 av q0 h.cz h.q.hL wax2 y9 bzero wax0
     ·rcases h.vCases with q5|⟨q5,q8,o1,t8,w9,m0⟩
      ·rcases h.uCases with q9|⟨q9,o3,t2,o9,w3⟩
       ·rcases h.highCash64 high with ⟨y4,t4⟩|y4|⟨y4,t4,w4,w6⟩|⟨y4,t4,w4,w6⟩
        ·exact False.elim (W.f2 _k1 0 y4 q9 q0)
        ·exact W.g18 _k12 22 high.eq q2 h.pay.pos h.q.he.1 h.q.hi y0 q9 cm q5 q0 h.cz h.q.hL wax2 y9 y4 bzero wax0
        ·exact W.g18 _k12 23 q0 high.eq h.q.he.1 h.so h.q.hi h.q.hc h.b0 hg h.pay.pos q9 t4 h.cz h.q.hL wax2 y9 q5 bzero wax0
        ·exact W.g18 _k12 24 h.pay.floor h.q.he.2 high.eq h.so h.q.hv.2 h.q.hc h.b0 w4 hg q9 q0 h.cz h.q.hL wax2 y9 h.q.hv.1 bzero wax0
       ·rcases splitGap53 h.q.hp (by decide) (90) with y4|y4
        ·exact W.g18 _k12 25 h.b0 high.eq h.pay.pos t2 h.q.hi h.q.hc h.so y4 hg um q0 h.cz h.q.hL wax2 y9 q5 bzero wax0
        ·exact W.g17 _k11 17 h.pay.pos y4 h.so q5 y0 h.q.he.1 um h.b0 h.q.hi q0 h.cz h.q.hL wax2 y9 cm bzero wax0
      ·exact W.g18 _k12 26 cm high.eq q2 h.pay.pos ie y0 q8 h.q.hi uv q0 h.cz h.q.hL wax2 y9 q5 bzero wax0
    ·rcases splitGap53 h.q.hp (by decide) (89) with q2|q2
     ·exact W.g18 _k12 27 la h.b0 bone h.so high.eq h.q.hc h.q.ha h.pay.pos hg q0 un q2 h.cz h.q.hL wax2 y9 av wax0
     ·exact W.g17 _k11 18 ie q2 h.pay.pos h.q.he.2 cm y0 h.b0 un q0 bone h.cz h.q.hL wax2 y9 h.so h.q.hi wax0
   ·rcases h.mains60 high with ⟨q1,y6⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0,t3⟩|⟨q1,y6,y9,o0,t3⟩
    ·rcases h.cash67 with q0|⟨q0,q4⟩
     ·exact False.elim (W.f1 _k0 0 q1 q0)
     ·obtain ⟨q2,q7,y8,_⟩:=mixCell
      exact W.g18 _k12 28 y6 cm high.eq ie bone y0 lm q1 high.w2 av h.cz wax1 wax2 y8 uv h.q.hi wax0
    ·obtain ⟨q0,q4,y1,_⟩:=mixCell
     rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
     ·rcases step53 r (170) with q5|q5
      ·exact False.elim (W.f7 _k5 0 h.q.hv.1 h.q.hv.2 y6 q5 lm hg high.eq h.q.ha)
      ·rcases h.vCases with q9|⟨q9,o3,t2,o9,w3,m2⟩
       ·rcases step53 p (798) with y4|y4
        ·exact False.elim (W.f9 _k7 1 o0 high.eq h.q.hv.2 h.q.hv.1 y0 y6 h.q.he.2 y4 q2 wax0)
        ·rcases step53 k (213) with o2|o2
         ·exact W.g18 _k12 29 high.eq q2 o2 h.q.hv.2 q5 y0 cm y4 y9 q1 ut h.cz wax1 wax2 y1 bzero wax0
         ·rcases step53 p (834) with t7|t7
          ·exact W.g18 _k12 30 o0 q2 t7 av h.q.he.2 hg h.q.hc o2 high.eq q1 un h.cz wax1 wax2 y1 bzero wax0
          ·exact W.g18 _k12 31 high.eq q2 av h.q.ha y9 y0 cm t7 q5 q1 q9 h.cz wax1 wax2 y1 bzero wax0
       ·exact False.elim (W.f7 _k5 1 high.eq q9 o3 high.w2 hg h.q.hv.2 q2 h.q.he.2)
     ·rcases h.vCases with q5|⟨q5,q8,o1,t8,w9,m0⟩
      ·exact W.g18 _k13 0 o0 high.eq q5 h.q.he.1 h.q.hi y0 y6 cm q1 ut h.cz wax1 wax2 y1 q2 bzero wax0
      ·exact W.g18 _k13 1 o0 ie q5 high.eq y0 h.q.hi cm q2 uv q1 h.cz wax1 wax2 y1 q8 bzero wax0
    ·rcases h.vCases with q0|⟨q0,q4,y1,y5,t9,w7⟩
     ·obtain ⟨q2,q7,y8,_⟩:=mixCell
      rcases step53 k (213) with q5|q5
      ·exact False.elim (W.f8 _k6 6 lm q0 y0 h.q.he.2 y6 q5 high.eq wax0)
      ·rcases step53 p (834) with q9|q9
       ·rcases step53 a (0) with y4|y4
        ·exact False.elim (W.f9 _k7 2 o0 q5 high.eq y4 y9 y0 q0 h.q.he.2 wax0 q9)
        ·exact W.g18 _k13 2 o0 high.eq h.q.he.2 y4 cm y0 q5 q0 q1 ut h.cz wax1 wax2 y8 h.q.hi bzero wax0
       ·exact W.g18 _k13 3 q5 hg q9 h.q.hi y9 h.q.hc av h.q.ha high.eq q1 q0 h.cz wax1 wax2 y8 bzero wax0
     ·exact False.elim (W.f6 _k4 3 h.q.hi y9 high.w2 h.q.he.2 q0 q4)
    ·obtain ⟨q0,q4,y1,_⟩:=mixCell
     exact W.g18 _k13 4 o0 h.q.hi h.q.he.1 high.eq lm y0 y6 cm q1 ut h.cz wax1 wax2 y1 ie bzero wax0
    ·obtain ⟨q0,q4,y1,_⟩:=mixCell
     exact W.g18 _k13 5 o0 h.q.he.1 cm y6 high.eq y0 h.q.hi lm q1 ut h.cz wax1 wax2 y1 ie bzero wax0
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q1,y6⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0,t3⟩|⟨q1,y6,y9,o0,t3⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g18 _k13 6 y6 cm ie high.eq y0 bone q1 high.w2 lm av h.cz h.q.hL y7 q7 uv h.q.hi wax0
     ·obtain ⟨q0,q4⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (85) with q2|q2
      ·exact W.g18 _k13 7 o0 high.eq high.w2 lm h.q.hv.1 y0 cm q1 ut h.cz h.q.hL y7 q4 q2 bzero wax0
      ·exact W.g18 _k13 8 o0 y6 h.q.hi cm y9 y0 ie high.eq q1 ut h.cz h.q.hL y7 q4 q2 bzero wax0
     ·rcases h.vCases with q0|⟨q0,q4,y1,y5,t9,w7⟩
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g18 _k13 9 o0 cm h.q.ha lm y0 h.q.hi y6 q0 q1 ut h.cz h.q.hL y7 q7 high.eq bzero wax0
      ·exact False.elim (W.f6 _k4 3 h.q.hi y9 high.w2 h.q.he.2 q0 q4)
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g18 _k13 10 o0 h.q.hi h.q.he.1 high.eq lm y0 y6 cm q1 ut h.cz h.q.hL y7 q4 ie bzero wax0
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g18 _k13 11 o0 h.q.hi cm y6 h.q.he.1 y0 high.eq lm q1 ut h.cz h.q.hL y7 q4 ie bzero wax0
    ·rcases h.mains60 high with ⟨q1,y6⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0⟩|⟨q1,y6,y9,o0,t3⟩|⟨q1,y6,y9,o0,t3⟩
     ·rcases h.cash67 with q0|⟨q0,q4⟩
      ·exact False.elim (W.f1 _k0 0 q1 q0)
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g18 _k13 12 y6 cm ie high.eq y0 bone q1 high.w2 av lm h.cz h.q.hL wax1 q7 uv h.q.hi ge8
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g18 _k13 13 o0 high.eq y6 lm h.q.he.1 y0 cm h.q.hi high.w2 q1 ut h.cz h.q.hL wax1 q4 bzero ge8
     ·rcases h.vCases with q0|⟨q0,q4,y1,y5,t9,w7⟩
      ·obtain ⟨q2,q7⟩:=mixCell
       exact W.g18 _k13 14 o0 h.q.hi cm h.q.ha y0 lm y6 q0 q1 ut h.cz h.q.hL wax1 q7 high.eq bzero ge8
      ·exact False.elim (W.f6 _k4 4 high.w2 y9 h.q.hi h.q.he.2 q0 q4)
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g18 _k13 15 o0 lm h.q.he.1 high.eq y6 y0 h.q.hi cm q1 ut h.cz h.q.hL wax1 q4 ie bzero ge8
     ·obtain ⟨q0,q4⟩:=mixCell
      exact W.g18 _k13 16 o0 h.q.hi cm y6 h.q.he.1 y0 high.eq lm q1 ut h.cz h.q.hL wax1 q4 ie bzero ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q1|⟨q1,y6⟩|q1
   ·exact W.g18 _k13 17 av high.eq m7 o5 x3 q1 h.b0 ie h.so m6 bone un x9 x2 y y2 bzero y0
   ·exact W.g18 _k13 18 h.so x3 av o5 high.eq m7 h.b0 m6 y0 ie bone un x9 y6 y y2 bzero q1
   ·rcases h.mains60 high with ⟨q0,q4⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5⟩|⟨q0,q4,y1,y5,t9⟩|⟨q0,q4,y1,y5,t9⟩
    ·exact W.g18 _k13 19 q4 o5 high.w2 lm av ie y0 high.eq bone x3 x9 x2 y y2 uv q0 q1
    ·exact W.g18 _k13 20 y5 m7 x3 o5 lm high.eq q4 y0 q0 ut x9 x2 y y2 high.w2 bzero q1
    ·exact W.g18 _k13 21 y5 o5 y0 high.w5 high.w2 x3 ie ut uv q0 x9 x2 y y2 high.eq bzero q1
    ·exact W.g18 _k13 22 y5 x3 y0 high.eq lm q4 m7 o5 q0 ut x9 x2 y y2 ie bzero q1
    ·exact W.g18 _k13 23 y5 o5 x3 q4 high.eq m7 y0 lm q0 ut x9 x2 y y2 ie bzero q1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q1|⟨q1,y6,y9⟩|q1
   ·exact W.g18 _k13 24 av o5 m7 q1 x3 high.eq h.b0 ie h.so m6 bone un x9 x2 y y2 bzero y0
   ·rcases splitGap53 h.modT (by decide) (0) with q0|q0
    ·exact W.g18 _k13 25 m6 o5 x3 av m7 high.eq high.w2 h.b0 h.q.hv.1 y0 q0 h.so x9 y6 y y2 bzero h.q.ha
    ·exact W.g18 _k13 26 q0 o5 x3 av m7 high.eq high.w2 h.b0 bone h.so un m6 x9 y6 y y2 h.q.hv.1 y0
   ·exact W.g18 _k13 27 q1 y0 x3 lm high.eq ie h.pay.floor cm high.w2 av bone x9 x2 y y2 uv bzero
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact W.g18 _k13 28 av high.eq m7 high.w2 o5 lm h.b0 x3 h.so m6 bone un x9 x2 y y2 bzero y0

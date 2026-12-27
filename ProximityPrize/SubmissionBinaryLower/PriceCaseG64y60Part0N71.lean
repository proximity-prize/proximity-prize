import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AlignPay73
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.PriceLive0x120q3N70
import ProximityPrize.SubmissionBinaryLower.Pay69PriceCaseG64y60N0
import ProximityPrize.SubmissionBinaryLower.AffineLocal0x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal2x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal3x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal4x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal5x68
import ProximityPrize.SubmissionBinaryLower.LocalG64At64x65
import ProximityPrize.SubmissionBinaryLower.PointG64Psi63
import ProximityPrize.SubmissionBinaryLower.LocalPay71PriceProofF12863x49gen71s0r13
import ProximityPrize.SubmissionBinaryLower.PriceSiteG64y60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.PriceLive1x89q3N70
import ProximityPrize.SubmissionBinaryLower.AffineLocal1x68
import ProximityPrize.SubmissionBinaryLower.AffineLocal7x68
import ProximityPrize.SubmissionBinaryLower.LocalG32At32x65
import ProximityPrize.SubmissionBinaryLower.PointG32Psi63
import ProximityPrize.SubmissionBinaryLower.PointG32Skip63
import ProximityPrize.SubmissionBinaryLower.PriceSiteExtra61
import ProximityPrize.SubmissionBinaryLower.PriceSiteG32y60
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F786_0
open ProximityPrize.SubmissionBinaryLower.FQ.S
def jt:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def ju:=m 4 (a (s v3 v4) v7)
def jv:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def jw:=s (m 8 v3) (m 4 v7)
def jx:=a (a (a (a (a (a (a (m 1565644215 (s v0 v1)) (m 1434191433 v1)) (m (-1602093439) v2)) (m 302491824 v3)) (m 1004406845 (s v4 v5))) (m (-1306882668) v6)) (m (-251488494) (s v7 v5))) (m 44983099 v8)
def jy:=m 4 (a (s v0 v1) v2)
def jz:=a (a jt (k 21)) (m 15 v15)
def jA:=a (a jt (k 31)) (m 15 v15)
def jB:=s v10 (m 2 v5)
def jC:=m 2 (k 64)
def jD:=m 6 (k 64)
def jE:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jF:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jG:=m 5 (a (a jw v16) v6)
def jH:=m 4 (a (s v4 v7) v5)
def jI:=s (s jw (k 34)) (m 31 v0)
def jJ:=m 2 (k 21)
def jK:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jL:=m (-2) (k 64)
def jM:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def jN:=m 3 (k 64)
def jO:=m 4 v11
def jP:=s (s (s (a jG (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def jQ:=s (a (m 3 v6) v2) (m 2 v0)
def jR:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def jS:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jT:=a v4 v0
def jU:=m 2 v11
def jV:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jW:=m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)
def jX:=m (-6) (k 64)
def jY:=m (-3) (k 64)
def jZ:=s v4 v6
def l0:=m 2 (a (k 21) z1)
def fN:=L v0 z0
def fO:=L (k 2) v0
def hq:=L jC v0
def hS:=E v0 (k 64)
def fC:=L (k 64) v0
def fE:=L (m 4 v0) v1
def iT:=L v1 (k 64)
def j2:=L v1 jC
def jd:=L v1 jN
def jk:=L (a (s v0 (m 2 v1)) z1) v2
def gC:=L v2 (s v0 (m 2 v1))
def cP:=L jy z0
def d5:=E jy jC
def d6:=L jN jy
def ff:=E jy (k 64)
def fZ:=L jC jy
def e4:=L jy (k 64)
def fh:=L (m 5 (k 64)) jy
def fi:=L (m 7 (k 64)) jy
def bM:=L v0 z1
def hr:=L (k 2) (s (a (m 3 v0) v1) (m 2 v2))
def d9:=L v1 z0
def ht:=L (a z0 z1) v2
def g5:=L v1 v2
def hE:=L (k 2) (s (a (m 3 v0) v3) (m 2 v2))
def g7:=L v3 z0
def dc:=L (a z0 z1) v1
def f:=L z0 v0
def hM:=L (k 64) v1
def hP:=E v2 (s (a (m 2 v1) v0) v3)
def hT:=L z0 (s (a (s (m 2 v3) v2) v4) v0)
def hZ:=L (m 2 (a (k 20) z1)) (s v3 v4)
def i4:=L v3 (k 42)
def A:=L z0 v1
def dj:=L (a v2 v1) z1
def ih:=L (n v2) v3
def il:=L (s v4 v0) (m 2 (k 63))
def iw:=L (a (n (k 646)) z1) v5
def iB:=L (m 4 (a (s v3 v4) v5)) (m 64 (n (k 49)))
def dR:=L (a v1 v0) z1
def g:=L z0 v2
def fD:=L (k 64) v3
def iE:=L (a v1 v0) v4
def iF:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def iG:=L v5 (k 42)
def iH:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def iI:=L (s v4 v0) jJ
def iJ:=L (k 3) v5
def iK:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def iL:=E v5 (s (a (m 2 v2) v3) v1)
def iM:=E v2 (k 64)
def iN:=L (s v1 v0) jJ
def iO:=L (a (k 85) z1) v5
def iP:=L v4 z0
def cZ:=L z0 v3
def iQ:=L (k 64) v4
def iR:=G (m 2 (s (m 3 v5) (m 2 v4))) (a (m 3 (s v3 v2)) v0)
def iS:=L (s v5 v0) (m 2 (k 20))
def gx:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gy:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gz:=E v4 z1
def fF:=E v5 z1
def iU:=L (a v0 v1) v2
def iV:=L v3 (s (a (m 2 v4) v0) (m 4 v1))
def iW:=E v1 z1
def iX:=L (s (a (a (s (m 2 v4) v3) z1) v2) v5) z0
def iY:=L (s v1 v2) v1
def iZ:=L jT v5
def j0:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def j1:=L l0 (s v6 v5)
def j3:=L (m 2 (a z1 z1)) (s v1 v2)
def j4:=L v6 (k 44)
def j5:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def j6:=L (s (m 2 v5) (m 2 v2)) v6
def j7:=L v5 (a v7 v2)
def j8:=L jN jH
def j9:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def ja:=L (n v2) v4
def jb:=L (a (a (s (s (s (m 8 v4) (m 4 v5)) (k 34)) (m 31 v2)) v3) v0) v6
def jc:=L (s v7 v0) (m 2 (k 63))
def je:=L v6 (k 2509)
def jf:=L jH (m 64 (n (k 49)))
def fG:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def fH:=L (k 64) v6
def gA:=L (a v7 z1) v5
def fI:=E v5 (s (a (m 2 v6) v2) v7)
def jg:=E jH (m 0 (k 64))
def jh:=E jH (m 1 (k 64))
def ji:=E jH (m 5 (k 64))
def jj:=L v7 (k 44)
def jl:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def jm:=E v1 (s (a (m 2 v6) v3) v7)
def jn:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def gB:=E v6 (k 64)
def jo:=E (m 4 (a (s v0 v7) v1)) jD
def jp:=L (s v7 v4) jJ
def jq:=L v5 (k 27)
def jr:=L (a (k 42) z1) v7
def W:=L v2 z0
def js:=L (a v1 v0) v2
def gD:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def gE:=E v6 (s (a (m 2 v4) v5) v3)
def fe:=E v4 (k 64)
def gF:=E (m 4 (a (s v7 v3) v6)) jD
def gG:=L v7 (k 52)
def gH:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def gI:=E v5 (s (a (m 2 v1) v2) v0)
def gJ:=E v1 (k 64)
def gK:=E (m 4 (a (s v6 v0) v5)) jD
def gL:=L (k 2) (s (a (m 3 v4) v7) (m 2 v3))
def gM:=L v7 z0
def gN:=L v6 (k 53)
def gO:=L v1 (a z1 (s v1 v2))
def gP:=L (a v3 v0) v4
def gQ:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gR:=E v7 (s (a (m 2 v6) v1) v5)
def gS:=E (m 4 (a (s v8 v5) v7)) jD
def gT:=L l0 (s v5 v4)
def fP:=L v8 (k 53)
def gU:=L (s v1 v2) (m 2 z1)
def fQ:=E v3 (s (a (m 2 v4) v5) v6)
def fR:=E (m 4 (a (s v7 v6) v3)) jD
def gV:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gW:=L (s (s (s (s (a jW (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def fS:=L (s v6 v0) jJ
def gX:=L v8 (k 158)
def gY:=L (s (a (a (s jW (m 4 v8)) (m 10 v2)) (m 48 v1)) (k 28)) v9
def gZ:=L (s v8 (m 2 v2)) (m 4 (k 22))
def h0:=L v9 (k 66)
def h1:=L (a (k 53) z1) v7
def h2:=E v2 (s (a (m 2 v3) v4) v5)
def h3:=E v3 (k 64)
def h4:=E (m 4 (a (s v6 v5) v2)) jD
def h5:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def h6:=L (s v5 v0) jJ
def h7:=L v9 (k 27)
def h8:=L (a z0 z1) v8
def h9:=L v7 (k 99)
def ha:=L (a (k 52) z1) v6
def fT:=L (a v2 v0) v3
def fU:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def fV:=E v7 (s (a (m 2 v5) v6) v4)
def fg:=E v5 (k 64)
def fW:=E (m 4 (a (s v8 v4) v7)) jD
def fX:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def hb:=L (s v4 v3) jJ
def cg:=L (a (k 42) z1) v4
def fY:=L v9 (k 99)
def hc:=L v10 (k 15)
def hd:=E v4 (s (a (m 2 v5) v6) v7)
def he:=E (m 4 (a (s v8 v7) v4)) jD
def hf:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v0)) (m 4 v9)) (m 10 v3)) (m 48 v2)) (k 28)) v10
def hg:=L (s v7 v0) jJ
def hh:=L v10 (k 27)
def hi:=L (a (k 52) z1) v8
def hj:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hk:=L v10 (k 48)
def hl:=L v9 (k 84)
def h:=T (a (a (a (a (a (a jx (m 29206268 v9)) (m 40808175 v10)) (m 100 v11)) (m 48926654 v12)) (m 27782618 v13)) (m 13858958 v14)) z0
def b:=L z0 v8
def c:=L v1 v0
def b0:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def r:=L z0 v11
def B:=L z0 v9
def q:=L z0 v10
def bg:=L z0 v5
def bL:=L (a v6 v5) jT
def b9:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def x:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def g0:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def V:=L z0 v13
def hm:=L z0 v14
def b7:=L (k 64) v11
def bR:=L (m 0 (k 64)) v14
def j:=L (n (k 64)) v12
def i:=L (m 2 v5) v10
def bk:=L (a v2 v5) z1
def d7:=L v5 (a v3 v0)
def bt:=L (a (a v6 v0) v2) z1
def fj:=L (m 2 v2) (a v3 v0)
def fk:=L z0 (a (a v3 v7) v0)
def g1:=L ju (n (k 64))
def fl:=L (m 3 ju) v13
def hn:=L jL v14
def ho:=L ju jL
def hp:=L (a jX (m 1 ju)) v14
def M:=L z0 v6
def U:=L (a v0 v2) z1
def e5:=L (s (m 2 v7) (m 2 v0)) v15
def l:=E ju (k 64)
def w:=L (m (-4) (k 64)) v13
def t:=L jY v14
def o:=L v10 z0
def g2:=L (a (a jw v15) v6) (s (a (k 34) (m 31 v0)) z1)
def D:=L v6 z1
def be:=L v15 (a (a (m 2 v4) v0) z1)
def dE:=L (s (a (s (m 5 (a (a jw v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def fm:=L v3 (s v15 (m 2 v7))
def I:=L z0 v4
def d8:=L (a v4 (m 2 v7)) (m 2 v15)
def fo:=L (s jv (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bN:=L v15 z1
def g3:=L z0 (a jz jV)
def fp:=L z0 (a jz jR)
def e6:=L z0 (a jz jS)
def hs:=L z0 (a jz jM)
def fq:=L z0 (a (m 6 jz) jE)
def g4:=L z0 (a (m 12 jz) jF)
def cQ:=L v7 jT
def bV:=L (s jv (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dF:=L z0 (a jA jV)
def dG:=L v6 z0
def dH:=L z0 (a jA jS)
def dI:=L z0 (a jA jM)
def dJ:=L z0 (a (m 6 jA) jE)
def dK:=L z0 (a (m 12 jA) jF)
def dL:=L v15 (m 2 v4)
def ch:=L v6 v4
def fr:=L (s jv (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cR:=L (s jv (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hu:=L z0 (a jA jR)
def hv:=L z0 v7
def fs:=E v2 z1
def hw:=E v15 z1
def bu:=L v5 z0
def hx:=E v6 z0
def hy:=L (k 2) v4
def dM:=L v7 (n z1)
def cS:=L (a v2 (m 3 v5)) v15
def cT:=L (s jv (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cU:=L (s (a (a (s (m 5 (a (a jw v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def hz:=L jB (m 4 (k 34))
def hA:=L v3 (k 15)
def ft:=L z0 v15
def fu:=L (a (k 15) z1) v3
def hB:=L v10 (k 129)
def da:=L (a (a jI v15) v6) v9
def hC:=L (a (k 129) z1) v10
def hD:=L jB (m 4 (k 32))
def hF:=L (m 4 (a (k 32) z1)) jB
def hG:=L (m 4 (a (k 34) z1)) jB
def fv:=L (s (m 5 jI) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cC:=E ju jC
def cV:=L (m (-8) (k 64)) v13
def bW:=L jX v14
def fw:=L jN ju
def g6:=L (m (-12) (k 64)) v13
def e:=T (a (a (a (a (a (a (a (a jx (m 1259321427 v6)) (m 29206268 v9)) (m 40808175 v10)) (m (-528897930) v11)) (m 100 v12)) (m 48926654 v13)) (m 27782618 v14)) (m 13858958 v15)) z0
def z:=L (n (k 64)) v13
def ct:=L (n v0) v3
def bv:=L (s v11 (k 64)) v8
def db:=L (a (s (m 5 jI) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bO:=L (a (m (-12) (k 64)) (m 3 ju)) v14
def bP:=L (s jU v0) v4
def bX:=L (a jX (m 1 ju)) v15
def e7:=L jZ (m 2 (k 63))
def g8:=L ju (m 64 (n (k 49)))
def hH:=L v7 (n (k 646))
def e8:=L (m 64 (a (n (k 49)) z1)) ju
def hI:=L (a (k 2509) z1) v9
def bb:=L (a v0 v2) v6
def g9:=L (m 2 (a (k 63) z1)) jZ
def J:=E v11 (k 64)
def hJ:=L z0 ju
def bh:=L jX v15
def bQ:=L (m (-12) (k 64)) v14
def cD:=L jC v11
def ci:=E v8 v11
def dd:=E v11 jN
def de:=L jU (m 3 v8)
def e9:=L (m 4 (k 64)) v11
def ea:=L (m 4 (k 64)) v8
def hK:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def eb:=L v11 v4
def ec:=L (a (k 64) v6) v4
def hL:=L jC ju
def ga:=L (s (m 3 ju) (m 15 (k 64))) v14
def ed:=L (m 2 v5) jT
def bJ:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def ee:=L (m 2 v2) v4
def hN:=L (m 4 (k 64)) v13
def ef:=L (m 9 (k 64)) v14
def gb:=L jD v15
def bp:=L (a (a jI v16) v6) v9
def N:=L (a v2 (m 3 v5)) v16
def cE:=E v11 jC
def hO:=L (a (s jG (m 18 v10)) (m 10 v5)) v9
def br:=L z0 v16
def gc:=L ju z0
def df:=L (a jU v16) (a v7 v4)
def fx:=L v7 v4
def hQ:=L (m 5 (k 64)) ju
def ba:=L (m (-4) (k 64)) v14
def cW:=L (m 7 (k 64)) ju
def gd:=L (m (-5) (k 64)) v14
def eg:=L (s jO (m 2 jT)) v16
def hR:=L v16 (k 64)
def eh:=L (m (-4) (k 64)) v15
def ei:=L jC v13
def gf:=L jC v14
def hU:=L v16 jC
def dg:=L (m 0 (k 64)) v15
def gg:=L v16 (s jO (k 64))
def cu:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def hV:=L (a v4 z1) v7
def y:=E v7 (s (a jU v16) v4)
def hW:=L (m (-9) (k 64)) v14
def hX:=L v7 (k 70)
def hY:=E ju jN
def i0:=L (a (k 70) z1) v7
def i1:=E ju (m 4 (k 64))
def bS:=L jL v15
def gh:=E ju (m 5 (k 64))
def i2:=L jZ (m 2 (k 22))
def gi:=L (a (k 44) z1) v4
def i3:=L (m 2 (a (k 22) z1)) jZ
def bs:=G (m 2 (s (m 3 v4) jU)) (a (m 3 (s v16 v0)) v6)
def bc:=E ju jD
def bd:=L jY v15
def bl:=L (s (a (a (s jG (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bY:=L jZ jJ
def gj:=L jB (m 4 (k 22))
def dh:=L v3 (k 53)
def i5:=L (a (k 66) z1) v9
def cX:=L (a (k 53) z1) v3
def fy:=L jB (m 4 (k 23))
def i6:=L v16 z0
def i7:=L (a z0 z1) v16
def fz:=L (a z0 z1) v0
def di:=L (a (k 52) z1) v3
def i8:=L (m 4 (a (k 23) z1)) jB
def i9:=L v7 (k 85)
def ej:=L (a (k 85) z1) v7
def gk:=L v10 (k 96)
def gl:=L (a (k 27) z1) v9
def gm:=L v9 (k 48)
def ia:=L v10 (k 84)
def fA:=L (m 5 v7) (a (a (s (a jO (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def cY:=L l0 jZ
def ib:=L (a (k 48) z1) v9
def gn:=L v5 z1
def ic:=L (k 3) v16
def dN:=L jQ jK
def ie:=L (a (k 158) z1) v9
def cF:=L (s jP (m 20 jK)) (m 2 v9)
def ig:=L v9 (k 185)
def dO:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def go:=L (a (k 185) z1) v9
def bT:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def gp:=E v16 z1
def ek:=L (s jP (m 20 jQ)) (m 2 v9)
def el:=L jK z0
def em:=L (s (s (a jG (m 35 v6)) (k 25)) (m 21 v0)) v9
def dk:=L (m (-8) (k 64)) v14
def ii:=L jB (m 4 (k 55))
def ij:=L (m 4 (a (k 55) z1)) jB
def fB:=L (k 2) jQ
def en:=L (m 8 (k 64)) ju
def ik:=L ju (m 9 (k 64))
def im:=E ju (m 10 (k 64))
def dP:=L (m 11 (k 64)) ju
def io:=L ju (m 15 (k 64))
def ip:=E ju (m 16 (k 64))
def iq:=L (m 17 (k 64)) ju
def cG:=L (m 4 (s (s (a v16 jU) v7) v4)) v17
def ir:=L v17 (k 64)
def it:=L v17 jC
def iu:=L v17 jN
def iv:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def dQ:=L (s v17 (k 64)) v13
def ix:=L (s v16 (k 64)) v13
def gq:=L (a jL (m 2 v16)) v15
def eo:=L (a jY (m 3 v17)) v14
def gr:=L (s jO (m 2 jT)) v17
def iy:=L jO v13
def iz:=L jO v16
def gs:=L (a jL (m 2 v17)) v15
def gu:=L (a jY (m 3 v18)) v14
def iA:=L (m 4 (s (s (a v16 jU) v7) v4)) v18
def gv:=L (s jO (m 2 jT)) v18
def gw:=L (a jL (m 2 v18)) v15
def iC:=L v18 (s jO (k 64))
def iD:=L jO v18
def b1:Int:=752918351
def b2:Int:=200
def b3:Int:=27717916
def b4:Int:=29206268
def b5:Int:=55565236
def b6:Int:=97853308
def b8:Int:=89966198
def bf:Int:=166695708
def bi:Int:=262905564
def bj:Int:=58412536
def bm:Int:=293559924
def bn:Int:=600
def bo:Int:=83153748
def bq:Int:=269898594
def bw:Int:=40808175
def bx:Int:=671302001
def bz:Int:=788716692
def bA:Int:=111130472
def bB:Int:=179932396
def bC:Int:=195706616
def bD:Int:=55435832
def bE:Int:=13858958
def bF:Int:=27782618
def bG:Int:=44983099
def bH:Int:=48926654
def bI:=-443308592
def bK:Int:=525811128
def bU:Int:=81616350
def bZ:Int:=131452782
def ca:Int:=14603134
def cb:Int:=1505836702
def cc:Int:=2258755053
def cd:Int:=2765134026
def ce:Int:=292062680
def cf:Int:=876188040
def cj:Int:=1224245250
def ck:Int:=1467799620
def cl:Int:=2013906003
def cm:Int:=333391416
def cn:Int:=4127476028
def co:Int:=415768740
def cp:Int:=7529183510
def cq:Int:=833478540
def cr:Int:=9347228716
def cs:Int:=937578457
def cv:Int:=116825072
def cw:Int:=166307496
def cx:Int:=175237608
def cy:Int:=244849050
def cz:Int:=25183193
def cA:Int:=342429066
def cB:Int:=587119848
def cH:=-1329925776
def cI:Int:=15058367020
def cJ:Int:=1577433384
def cK:Int:=304067588
def cL:Int:=3313948281
def cM:Int:=558942167
def cN:Int:=584125360
def cO:Int:=76016897
def d0:Int:=1666957080
def d1:Int:=2698985940
def d2:Int:=337585982
def d3:Int:=6828634068
def d4:Int:=831537480
def dl:Int:=1027287198
def dm:Int:=10414366616
def dn:Int:=11165273922
def dp:Int:=13473504684
def dq:Int:=1426837230
def dr:Int:=163232700
def ds:Int:=16876412226
def dt:Int:=280057772
def du:Int:=2860336716
def dv:Int:=2935599240
def dw:Int:=350475216
def dx:Int:=438094020
def dy:Int:=47561241
def dz:Int:=539797188
def dA:Int:=6344917460
def dB:Int:=7221690462
def dC:Int:=8438206113
def dD:Int:=86054549
def dS:=-8866171840
def dT:Int:=1111304720
def dU:Int:=1349492970
def dV:Int:=1799323960
def dW:Int:=1957066160
def dX:Int:=2451557860
def dY:Int:=302491824
def dZ:Int:=39586260
def e0:Int:=489698100
def e1:Int:=5258111280
def e2:Int:=554358320
def e3:Int:=87618804
def ep:=-16876412226
def er:=-221654296
def es:Int:=1012757946
def et:Int:=110534664
def eu:Int:=1106539540
def ev:Int:=110871664
def ew:Int:=1187587800
def ey:Int:=122424525
def ez:Int:=13255793124
def eA:Int:=1342604002
def eB:Int:=13426040020
def eC:Int:=13567059570
def eD:Int:=146779962
def eE:Int:=1602093439
def eF:Int:=16568919178
def eG:Int:=16603272414
def eH:Int:=171214533
def eI:Int:=1752376080
def eJ:Int:=1818045206
def eK:Int:=1843422684
def eL:Int:=184620104
def eM:Int:=184660106
def eN:Int:=18694457432
def eO:Int:=19235379522
def eP:Int:=1984148676
def eQ:Int:=2086284130
def eR:Int:=221069328
def eS:Int:=221743328
def eT:Int:=2274790260
def eU:Int:=2448490500
def eV:Int:=2603591654
def eW:Int:=26947009368
def eX:Int:=2853674460
def eY:Int:=3204186878
def eZ:Int:=3954498936
def f0:Int:=4126275968
def f1:Int:=443161838
def f2:Int:=444521888
def f3:Int:=449830990
def f4:Int:=553980318
def f5:Int:=6164072800
def f6:Int:=665299547
def f7:Int:=719729584
def f8:Int:=782826464
def f9:Int:=7920391486
def fa:Int:=8254952056
def fb:Int:=851004847
def fc:Int:=904455534
def fd:Int:=9074754720
def fJ:=-13299257760
def fK:=-1349492970
def fL:=-17732343680
def fM:=-2745021613
@[reducible] def c0:List FQ.C:=[p [fN,fO] [1,1],p [fO,fN] [1,1],p [hq,hS] [1,1]]
@[reducible] def c1:List FQ.C:=[p [fC,fE,iT] [4,1,1],p [fC,fE,j2] [4,1,1],p [fC,fE,jd] [4,1,1]]
@[reducible] def c2:List FQ.C:=[p [jk,gC] [1,1],p [cP,d5] [1,-1],p [cP,d6] [1,1],p [ff,cP] [-1,1],p [ff,d5] [1,-1],p [ff,d6] [1,1],p [fZ,e4] [1,1],p [fZ,cP] [1,1],p [d5,d6] [1,1],p [d6,cP] [1,1],p [d6,e4] [1,1],p [d6,d5] [1,1],p [fh,cP] [1,1],p [fh,e4] [1,1],p [fh,d5] [1,1],p [fi,cP] [1,1],p [fi,e4] [1,1],p [fi,d5] [1,1],p [bM,hr,d9,ht] [3,1,1,2]]
@[reducible] def c3:List FQ.C:=[p [bM,g5,hE,g7,dc] [3,2,1,1,2]]
@[reducible] def c4:List FQ.C:=[p [f,hM,hP,hT,hZ,i4] [2,2,-1,1,1,4]]
@[reducible] def c5:List FQ.C:=[p [bM,A,dj,ih,il,iw,iB] [4,4,4,4,4,4,1],p [f,dR,g,fD,iE,iF,iG] [3,2,3,4,1,1,6],p [bM,A,dj,fD,iH,iI,iJ] [5,3,3,4,1,6,3],p [bM,iK,iL,iM,iN,iO,iP] [2,1,3,2,3,3,3],p [bM,A,dj,cZ,iQ,iR,iS] [5,3,3,3,4,1,6],p [bM,A,gx,gy,gz,fF] [2,1,1,1,-3,1],p [bM,A,gx,gz,fF,gy] [2,1,1,-3,1,1],p [iU,iV,iW,fF,iX] [1,1,-5,1,1]]
@[reducible] def c6:List FQ.C:=[p [f,iY,fD,iZ,j0,j1,j3,j4] [3,3,4,3,1,2,3,8]]
@[reducible] def c7:List FQ.C:=[p [f,A,dj,cZ,j5,j6,j7,j8,j9] [1,51,43,2,2,1,4,1,1],p [bM,A,dj,cZ,ja,jb,jc,je,jf] [3,43,43,1,12,1,4,1,1],p [f,dR,g,cZ,fG,fH,gA,fI,jg] [14,6,1,2,2,2,5,-1,1],p [f,dR,g,cZ,fG,fH,gA,fI,jh] [14,6,1,2,2,2,5,-1,1],p [f,dR,g,cZ,fG,fH,fI,ji,jj] [14,6,6,2,2,12,-6,1,10],p [jl,jm,jn,gB,jo,jp,jq,jr,W] [5,5,11,54,-10,27,5,28,210],p [f,dR,js,gD,gE,fe,gF,gG] [12,8,4,4,12,8,-3,12],p [gH,gI,gJ,gK,gL,gM,g7,gN] [12,36,24,-9,4,4,28,36]]
@[reducible] def c8:List FQ.C:=[p [f,gO,gP,gQ,gR,gB,gS,gT,fP,gU] [3,1,3,1,4,4,-1,2,4,1],p [bM,A,dj,fQ,fe,fR,gV,gW,fS,gX] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c9:List FQ.C:=[p [bM,A,g,fQ,fe,fR,gY,fS,gZ,h0,h1] [20,192,8,20,40,15,4,40,16,4,220],p [bM,A,h2,h3,h4,h5,h6,h7,h8,h9,ha] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c10:List FQ.C:=[p [f,A,fT,fU,fV,fg,fW,fX,hb,cg,fY,hc] [21,30,21,55,180,140,-30,3,49,19,12,3],p [bM,g5,cZ,hd,fg,he,hf,hg,hh,dc,fY,hi] [20,192,40,20,40,15,4,40,4,192,16,220],p [f,A,fT,fU,fV,hj,fg,fW,fX,hk,hl,fP] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c11:List FQ.C:=[p [h,b,f,c,b0,r,B,q,bg,bL,b9,x,g0,d,V,hm] [2,b8,748734332,262889563,16001,b2,bj,bU,494164805,1011703899,494148804,1107912633,-604951646,b6,b5,b3],p [h,b,f,c,b0,B,q,bg,bL,b9,x,g0,d,V,b7,bR] [2,b8,748734332,262889563,16001,bj,bU,494164805,1011703899,494148804,1107912633,-604951646,b6,b5,b2,b3],p [h,b,j,f,c,r,B,i,bk,d7,bt,fj,fk,g1,fl,hn] [12,dz,cB,17210105184,cJ,1200,dw,e0,2119416548,5936207464,15682592016,711556352,9035020212,2013046287,cm,cw],p [h,b,j,f,c,B,i,bk,d7,bt,fj,fk,g1,fl,b7,bR] [12,dz,cB,17210105184,cJ,dw,e0,2119416548,5936207464,15682592016,711556352,9035020212,2013046287,cm,1200,cw],p [h,b,j,f,c,r,B,i,bk,d7,bt,fj,fk,fl,ho,hp] [12,dz,cB,17210105184,cJ,1200,dw,e0,2119416548,5936207464,15682592016,711556352,9035020212,cm,1846738791,cw]]
@[reducible] def c12:List FQ.C:=[p [h,b,j,M,g,U,c,r,B,i,x,e5,l,w,t,o,g2] [2,b8,b6,6776297161,44685168277,30615066863,bi,b2,bj,b1,8637144146,b1,-1657082614,b5,b3,bx,b1],p [h,b,j,D,f,c,r,be,q,bg,bt,b9,l,w,t,dE,fm] [6,bq,bm,701806720,1302629304,bz,bn,5952446028,cy,es,4082292582,cd,fM,bf,bo,bj,d3],p [h,b,j,M,g,I,c,r,i,x,l,w,t,o,d8,fo,bN] [2,b8,b6,342236334,1831628422,997260921,bi,b2,b1,2809970330,bI,b5,b3,bx,cz,b4,cA],p [h,b,j,M,g,I,c,r,be,i,bt,x,l,w,t,o,g3] [2,b8,b6,2049313846,eT,d2,bi,b2,ce,b1,cA,du,bI,b5,b3,bx,b4],p [h,b,j,g,I,c,r,be,q,i,b9,x,l,w,t,fp,e6] [20,899661980,978533080,2709677140,5337909760,2629055640,2000,dA,590474310,225689190,7303494320,10072278640,-4433085920,555652360,277179160,eH,120848147],p [h,b,j,M,g,U,I,c,r,i,x,l,w,t,o,d8,hs] [2,b8,b6,830696740,eu,cA,483617322,bi,b2,b1,eP,bI,b5,b3,bx,dx,b4],p [h,b,j,M,g,U,I,c,r,be,i,x,l,w,t,o,fq] [6,bq,bm,155588780,1567242540,dl,cd,bz,bn,cN,cc,5076257988,cH,bf,bo,cl,ca],p [h,b,j,M,g,U,I,c,r,be,i,x,l,w,t,o,g4] [6,bq,bm,739714140,2735493260,dl,cd,bz,bn,ce,cc,5660383348,cH,bf,bo,cl,7301567],p [h,b,j,M,I,c,r,i,x,cQ,l,w,t,o,bV,dF,bN] [40,dV,dW,13429008045,20448882280,e1,4000,cI,37631290450,17560788430,dS,dT,e2,eB,cz,cM,dA],p [h,b,j,M,g,U,I,c,r,be,i,x,l,w,t,o,g3] [2,b8,b6,1706884780,eT,cA,d2,bi,b2,ce,b1,du,bI,b5,b3,bx,b4],p [h,b,j,g,I,c,r,i,x,l,w,t,o,bV,dG,dH,bN] [40,dV,dW,1585046840,31627725620,e1,4000,cI,32834392200,dS,dT,e2,eB,cz,2546733545,cM,dA],p [h,b,j,U,I,c,r,be,i,x,l,w,t,o,dG,fp,e6] [10,f3,489266540,1189731150,5130970890,1314527820,1000,1982727580,3764591755,7415601620,-2216542960,277826180,138589580,3356510005,1272284860,26120709,119910631],p [h,b,j,g,U,I,c,r,i,x,l,w,t,o,bV,dG,dI] [2,b8,b6,230351500,50366386,1213774022,bi,b2,b1,1692085996,bI,b5,b3,bx,ca,118506970,ca],p [h,b,j,I,c,r,i,b9,x,l,w,t,o,bV,dG,dJ,bN] [260,11695605740,12720930040,193963353750,34177723320,26000,91851944520,6027441110,202244705960,-57630116960,7223480680,3603329080,81241819020,f1,17513104020,cM,35652541820],p [h,b,j,g,I,c,r,i,x,l,w,t,o,bV,dG,dK,bN] [80,3598647920,3914132320,3170093680,60061496000,10516222560,8000,30116734040,65668784400,fL,2222609440,1108716640,26852080040,210064148,5891955900,79848881,9495879680],p [h,b,j,M,g,I,c,r,i,x,l,w,t,o,bV,dL,dF] [40,dV,dW,30989796475,35121576860,7759047360,e1,4000,cI,55192078880,dS,dT,e2,eB,cz,dA,cM],p [h,b,j,M,g,c,r,q,bg,b9,x,l,w,t,bV,dL,dH] [40,dV,dW,16391157155,39460828240,e1,4000,1632327000,7759047360,18937890700,32834392200,dS,dT,e2,cz,dA,cM],p [h,b,j,g,c,r,q,bg,b9,x,cQ,l,w,t,bV,dL,dI] [80,3598647920,3914132320,18946449530,10516222560,8000,3264654000,37875781400,49054624740,24502337585,41166446815,fL,2222609440,1108716640,609308553,1510991580,cM],p [h,b,j,M,g,c,r,q,bg,b9,x,l,w,t,bV,dL,dJ] [260,11695605740,12720930040,105145166090,245316540220,34177723320,26000,10610125500,61612651180,128685711220,202244705960,-57630116960,7223480680,3603329080,f1,35652541820,cM],p [h,b,j,M,g,I,c,r,i,x,l,w,t,o,d8,dL,dK] [6,bq,bm,4489622,237757026,2397521767,bz,bn,cc,4925158830,cH,bf,bo,cl,367612259,dl,7301567],p [h,b,j,g,I,c,r,ch,i,bt,x,l,w,t,o,d8,fr] [2,b8,b6,eu,342461068,bi,b2,141156254,b1,cA,eP,bI,b5,b3,bx,dx,b4],p [h,b,j,M,g,I,c,r,i,x,l,w,t,o,cR,dF,bN] [80,3598647920,3914132320,64120164355,71754145300,40897764560,10516222560,8000,30116734040,111391485480,fL,2222609440,1108716640,26852080040,cz,1143067527,13445330710],p [h,b,j,g,I,c,r,ch,i,x,l,w,t,o,hu,dH,bN] [40,dV,dW,1585046840,29710571900,e1,4000,1917153720,cI,32834392200,dS,dT,e2,eB,cz,cM,dA],p [h,b,j,g,I,c,r,be,i,bt,x,l,w,t,o,fp,e6] [60,d1,dv,825537100,30620717920,7887166920,6000,11731258060,22587550530,7303494320,44823824560,fJ,d0,d4,20139060030,148468883,727719157],p [h,b,j,I,c,r,i,bt,x,cQ,l,w,t,o,cR,W,dI] [22,989628178,1076386388,10138824762,2891961204,2200,8282101861,2890531686,13740285790,7209161606,-4876394512,611217596,304897076,7384322011,e3,4874952392,233650144],p [h,b,j,I,c,r,ch,i,x,l,w,t,o,cR,W,dJ,bN] [500,22491549500,24463327000,357735664290,65726391000,50000,35043467450,188229587750,387568551960,-110827148000,13891309000,6929479000,167825500250,f1,25909615580,1143067527,81175648120],p [h,b,j,I,c,r,be,i,bt,x,cQ,l,w,t,o,W,fq] [6,bq,bm,cd,bz,bn,cN,cc,dl,3893382010,1182875978,cH,bf,bo,cl,798509416,ca],p [h,b,j,g,I,c,r,ch,i,x,l,w,t,o,cR,dK,bN] [1040,46782422960,50883720160,41211217840,765122624220,136710893280,104000,40884521540,391517542520,853694197200,-230520467840,28893922720,14413316320,349077040520,1470449036,1143067527,163358623960],p [h,b,j,f,c,r,q,w,l,t,cR,hv,fs,hw,bu,hx,hy] [1,bG,bH,820859805,bZ,100,bw,bF,er,bE,ca,322207722,eE,1168250720,b1,1233866998,2475149389],p [h,b,j,M,f,I,c,r,be,q,bg,b9,l,w,t,dM,dF] [2,b8,b6,740704183,2517907650,1303766579,bi,b2,ce,bU,2282475536,1894156119,bI,b5,b3,du,b4],p [h,b,j,f,I,c,r,be,q,bg,bL,b9,l,w,t,dM,dH] [2,b8,b6,1214173073,876220042,bi,b2,ce,bU,1833834033,135483857,eE,bI,b5,b3,1692085996,b4],p [h,b,j,M,f,I,c,r,q,bg,cS,b9,l,w,t,dM,dI] [2,b8,b6,10547483,1641719610,865672559,bi,b2,bU,3450726256,cf,1163999419,bI,b5,b3,du,b4]]
@[reducible] def c13:List FQ.C:=[p [h,b,j,M,f,c,r,be,q,bg,bL,b9,l,w,t,dM,dJ] [6,bq,bm,2920722806,1013859093,bz,bn,cN,cy,8130162225,3035111697,4806280317,cH,bf,bo,5076257988,ca],p [h,b,j,f,I,c,r,be,q,bg,bL,b9,l,w,t,dM,dK] [6,bq,bm,4518707259,3504848166,bz,bn,ce,cy,5209439419,114388891,4806280317,cH,bf,bo,5660383348,7301567],p [h,b,j,M,g,I,c,r,i,x,l,w,t,o,cT,dF,bN] [60,d1,dv,47554980415,53437861080,31176987280,7887166920,6000,22587550530,83291782180,fJ,d0,d4,20139060030,cz,fb,10272871980],p [h,b,j,g,I,c,r,ch,i,x,l,w,t,o,cT,dH,bN] [60,d1,dv,2377570260,44691773815,7887166920,6000,3505310405,22587550530,49251588300,fJ,d0,d4,20139060030,cz,fb,10272871980],p [h,b,j,g,U,I,c,r,be,i,bt,x,l,w,t,o,e6] [2,b8,b6,522414180,296937766,921711342,bi,b2,ce,b1,45491300,1692085996,bI,b5,b3,bx,b4],p [h,b,j,g,U,I,c,r,i,x,cQ,l,w,t,o,cT,dI] [10,f3,489266540,1168576480,1712145330,4608556710,1314527820,1000,3764591755,7738682770,2182060610,-2216542960,277826180,138589580,3356510005,43809402,102221938],p [h,b,j,I,c,r,ch,i,b9,x,l,w,t,o,cT,dJ,bN] [380,17093577620,18592128520,275956193770,49952057160,38000,19800881840,133563362240,9491124450,294906628960,-84228632480,10557394840,5266404040,118056255740,f1,fb,65061522540],p [h,b,j,g,U,I,c,r,be,i,x,cQ,l,w,t,o,fq] [6,bq,bm,1256064980,dl,cd,bz,bn,cN,cc,4920669208,155588780,cH,bf,bo,cl,ca],p [h,b,j,g,I,c,r,ch,i,x,l,w,t,o,cT,dK,bN] [800,35986479200,39141323200,31700936800,601563683180,105162225600,80000,41064106420,301167340400,656687844000,-177323436800,22226094400,11087166400,268520800400,1470449036,fb,136971626400],p [h,b,j,M,g,I,c,r,be,i,bt,x,l,w,t,o,g4] [6,bq,bm,1767001338,2735493260,cd,bz,bn,ce,cc,dl,5660383348,cH,bf,bo,cl,7301567],p [h,b,j,M,g,I,c,r,cS,b9,x,l,w,t,cU,hz,hA] [4,bB,bC,7050554766,17563671760,325581074,bK,400,cN,349590890,11344369188,-2000478443,bA,bD,cv,cK,2118943596],p [h,b,j,f,g,ft,c,r,cS,bL,x,l,w,t,cU,fu,hB] [12,dz,cB,20102891628,5752529540,cN,cJ,1200,1168250720,2025515892,11904700044,-469333449,cm,cw,dw,15771576732,912202764],p [h,b,j,g,c,r,da,b9,x,e5,l,w,t,cU,fu,hC,hD] [268,12055470532,13112343272,251864356876,35229345576,26800,7376135840,182518406548,158094292716,9631855760,-17857916201,7445741624,3714200744,451143984,86690990108,93015082398,83883067434],p [h,b,j,g,c,r,da,ch,cS,b9,x,l,w,t,cU,fu,hF] [268,12055470532,13112343272,85097903600,35229345576,26800,7376135840,88199154518,9631855760,75055540510,177358004236,-17857916201,7445741624,3714200744,451143984,86690990108,9132014964],p [h,b,j,g,U,I,ft,c,r,da,bg,b9,x,l,w,t,hG] [1,bG,bH,1328917770,375658409,262872413,b4,bZ,100,b4,75139731,373220866,fc,-134035492,bF,bE,bw],p [h,b,j,M,g,U,c,B,i,x,e5,l,w,b7,bR,o,g2] [2,b8,b6,6776297161,44685168277,30615066863,bi,bj,b1,8637144146,b1,-1657082614,b5,b2,b3,bx,b1],p [h,b,j,D,f,c,be,q,bg,bt,b9,l,w,b7,bR,dE,fm] [6,bq,bm,701806720,1302629304,bz,5952446028,cy,es,4082292582,cd,fM,bf,bn,bo,bj,d3],p [h,b,j,M,g,U,I,c,be,i,x,l,w,b7,bR,o,fo] [2,b8,b6,392602720,eT,cA,d2,bi,ce,b1,du,bI,b5,b2,b3,bx,b4],p [h,b,j,D,f,g,c,be,q,bg,b9,x,l,w,b7,bR,bV] [1,bG,bH,219031009,120848147,427578539,bZ,dx,bw,b1,b1,261917638,er,bF,100,bE,ca],p [h,b,j,g,I,c,ch,i,bt,x,l,w,b7,bR,o,d8,fr] [2,b8,b6,eu,342461068,bi,141156254,b1,cA,eP,bI,b5,b2,b3,bx,dx,b4],p [h,b,j,f,c,be,q,bg,bL,bt,b9,l,w,b7,bR,dE,cR] [100,4498309900,4892665400,60753626675,13145278200,87826377020,4080817500,11979331165,4899967935,77838145570,41185599165,-21091403860,2778261800,10000,1385895800,214805148,1138105678],p [h,b,j,f,c,be,q,bg,bL,bt,b9,l,w,b7,bR,dE,cT] [240,10795943760,11742396960,131582383045,31548667680,238097841120,9793962000,29319447635,11190870205,185673443690,99414490835,-52895580620,6667828320,24000,3326149920,60290084,3414317034],p [h,b,j,M,g,U,I,c,da,cS,b9,x,l,w,b7,bR,cU] [4,bB,bC,1510850805,7025911637,237580211,1009733147,bK,cO,dt,881709169,5576614536,-862607368,bA,400,bD,bw],p [h,b,j,U,c,r,be,i,bk,fv,bt,b9,cC,cV,o,bW,fm] [6,bq,bm,448890488,bz,bn,d3,1441664227,309616192,bj,6828538062,es,fM,bf,2598716041,bo,d3],p [h,b,j,M,g,U,I,c,r,be,i,x,cC,cV,o,bW,fo] [2,b8,b6,392602720,eT,cA,d2,bi,b2,ce,b1,du,bI,b5,bx,b3,b4],p [h,b,j,D,f,g,c,r,be,q,bg,b9,x,cC,cV,bW,bV] [1,bG,bH,219031009,120848147,427578539,bZ,100,dx,bw,b1,b1,261917638,er,bF,bE,ca],p [h,b,j,g,I,c,r,ch,i,bt,x,cC,cV,o,bW,d8,fr] [2,b8,b6,eu,342461068,bi,b2,141156254,b1,cA,eP,bI,b5,bx,b3,dx,b4],p [h,b,j,D,f,c,r,be,bg,fv,bt,b9,cC,cV,o,bW,cR] [50,2249154950,2446332700,2214903585,26100985612,6572639100,5000,45524227120,706664222,107402574,40463259290,19820706330,-10545701930,1389130900,537253026,692947900,569052839],p [h,b,j,D,f,c,r,be,q,bg,fv,bt,b9,cC,cV,bW,cT] [120,5397971880,5871198480,10437244155,59683290706,15774333840,12000,119501096190,4173499992,18084715896,30145042,83454554160,54398329260,-26447790310,3333914160,1663074960,1707158517],p [h,b,j,M,g,U,I,c,r,da,cS,b9,x,cC,cV,cU,bW] [4,bB,bC,1510850805,7025911637,237580211,1009733147,bK,400,cO,dt,881709169,5576614536,-862607368,bA,bw,bD],p [h,b,j,M,g,U,I,c,r,da,cS,b9,x,fw,g6,cU,bW] [4,bB,bC,1510850805,7025911637,237580211,1009733147,bK,400,cO,dt,881709169,5576614536,862607368,bA,bw,bD],p [h,b,j,g,ft,c,r,q,bt,b9,x,e5,cQ,fw,g6,dE,bW] [12,dz,cB,3660109408,506378973,cJ,1200,e0,7311702636,4517510106,3269253914,1245997107,7896020008,2075726192,cm,cv,cw]]
@[reducible] def c14:List FQ.C:=[p [e,z,D,U,ct,c,d,i,bv,b7,db,bO,bP,bX,o,e7,g8] [6,bm,1607741584,9612560634,d3,bz,bn,2609230269,bq,1766775182,bj,bf,2335132084,bo,3766282083,1322374138,dD],p [e,z,D,U,c,d,i,bv,b7,db,bO,bP,bX,o,e7,hH,e8] [6,bm,1607741584,9612560634,bz,bn,2609230269,bq,15424043318,bj,bf,9163766152,bo,3766282083,1322374138,d3,1621103968],p [e,z,D,U,ct,c,d,i,bv,b7,bO,bP,bX,o,e7,hI,e8] [2,b6,3553894888,eY,1107960636,bi,b2,b1,b8,8961388554,b5,4964609108,b3,bx,3458772406,bj,68669377],p [e,b,z,U,ct,c,d,i,bk,bb,db,bO,bX,o,g9,J,g8] [6,bq,bm,6550038050,d3,bz,bn,1441664227,2335132084,727390500,bj,bf,bo,2598716041,es,3173387580,dD],p [e,z,D,f,U,A,b0,d,B,q,bk,bv,b7,bO,bP,hJ,bh] [1,bH,dy,eL,et,53207324,eM,100,b4,bw,b1,bG,1391242083,bF,cs,66640757,bE],p [e,z,D,f,U,A,b0,d,B,q,bk,bv,b7,l,bQ,bh,bP] [1,bH,dy,eL,et,53207324,eM,100,b4,bw,b1,bG,1391242083,16707097,bF,bE,cs],p [e,z,D,f,U,A,b0,d,B,q,bk,l,bQ,cD,bP,ci,bh] [1,bH,dy,eL,et,53207324,eM,100,b4,bw,b1,16707097,bF,1391242083,cs,-44983099,bE],p [e,z,D,f,U,A,b0,d,B,q,bk,l,bQ,bP,dd,de,bh] [3,eD,142683723,553860312,331603992,159621972,f4,300,e3,ey,cc,50121291,83347854,2812735371,-4128743150,bG,41576874],p [e,z,D,f,U,A,b0,d,B,q,bk,l,bQ,bP,e9,ea,bh] [1,bH,dy,eL,et,53207324,eM,100,b4,bw,b1,16707097,bF,cs,1346258984,bG,bE],p [e,f,A,d,B,i,bk,bv,b7,bb,hK,eb,ec,hL,ga,V,bh] [4,5553900068,28169190,400,cv,dr,2685208004,bB,486485272,1507244480,f4,2422144596,1143509126,358893081,bA,bC,bD],p [e,b,f,c,b0,d,B,q,d7,ed,bL,bJ,ee,J,hN,ef,gb] [6,bq,3787303386,514914141,273802551,bn,cx,cy,1267345842,1482398409,285367446,411709471,3435256273,3173387580,bm,bf,bo]]
@[reducible] def c15:List FQ.C:=[p [e,z,D,U,ct,c,d,bp,i,N,bv,b7,bO,bP,bX,o,e7,e8] [2,b6,1158980912,3145774342,1808911068,bi,b2,bj,f6,bj,b8,3821085386,b5,2394457524,b3,583683197,1122270966,10256841],p [e,b,z,f,ct,c,d,q,bp,bg,bk,N,bb,bO,bX,g9,J,e8] [2,b8,b6,484159794,1808911068,bi,b2,bU,bj,579698636,1910297730,bj,1235476612,b5,b3,1272186558,1057795860,10256841],p [e,z,D,U,ct,c,d,bp,i,bk,N,db,bO,bP,bX,o,cE,ci] [4,bC,104190415,4436766710,3863986320,bK,400,dD,495519676,1885552497,dD,10256841,bA,2052044748,bD,578451160,-2168430172,-179932396],p [e,z,D,U,ct,c,d,bp,i,bk,N,db,bO,bP,bX,o,dd,de] [12,cB,312571245,13310300130,11591958960,cJ,1200,258163647,1486559028,5656657491,258163647,30770523,cm,6156134244,cw,1735353480,-6325358120,bB],p [e,z,D,U,ct,c,d,bp,i,bk,N,db,bO,bP,bX,o,e9,ea] [4,bC,104190415,4436766710,3863986320,bK,400,dD,495519676,1885552497,dD,10256841,bA,2052044748,bD,578451160,1988497776,bB],p [e,z,D,U,ct,c,d,B,bp,N,d7,bv,b7,bO,bP,bX,W,hO] [6,bm,79359315,5162138150,2032521017,bz,bn,23640377,137994506,206008131,3763458463,bq,4483466178,bf,3693477582,bo,4244414353,13602725],p [e,z,D,f,g,br,A,b0,d,B,q,N,bv,b7,gc,bO,df,bX] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,dU,eO,397743921,cq,ds,co],p [e,z,D,f,g,br,A,b0,d,B,q,N,bv,b7,gc,bO,df,bh] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,dU,eO,813512661,cq,ds,co],p [e,z,D,f,g,br,A,b0,d,B,q,N,bv,b7,l,bQ,bh,df] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,dU,eO,cL,cq,co,ds],p [e,z,D,f,g,br,A,b0,d,B,q,N,l,bQ,cD,df,ci,bh] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,cL,cq,eO,ds,fK,co],p [e,z,D,f,g,br,A,b0,d,B,q,N,l,bQ,df,dd,de,bh] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,cL,cq,ds,-18785548532,f3,co],p [e,z,D,f,g,br,A,b0,d,B,q,N,l,bQ,df,e9,ea,bh] [30,ck,dq,dp,cn,cr,dB,dn,3000,cf,cj,cp,cL,cq,ds,17885886552,dU,co],p [e,z,f,U,c,d,q,bp,bk,N,bv,bb,eb,ec,fx,ga,fw,bh] [1,bH,1436384749,773764149,bZ,100,bw,b4,f6,b4,bG,133823475,483914831,152178448,fc,bF,217383346,bE],p [e,z,f,U,c,d,q,bp,bk,N,bv,bb,eb,ec,fx,hQ,ba,bh] [1,bH,1436384749,773764149,bZ,100,bw,b4,f6,b4,bG,133823475,483914831,152178448,fc,134035492,bF,bE],p [e,z,f,U,c,d,q,bp,bk,N,bv,bb,eb,ec,fx,cW,bQ,bh] [1,bH,1436384749,773764149,bZ,100,bw,b4,f6,b4,bG,133823475,483914831,152178448,fc,134035492,bF,bE],p [e,b,D,f,U,A,b0,d,B,q,bk,b7,bJ,V,gd,eg,hR,eh] [2,b8,95122482,369240208,eR,dZ,dY,b2,bj,bU,cb,2692517968,66828388,b6,b5,cs,cs,b3],p [e,b,D,f,U,A,b0,d,B,q,bk,b7,bJ,ei,gf,eg,hU,dg] [2,b8,95122482,369240208,eR,dZ,dY,b2,bj,bU,cb,2692517968,66828388,b6,b5,cs,cs,b3],p [e,b,D,f,U,A,b0,d,B,q,bk,bJ,J,ei,ef,eg,gg,dg] [2,b8,95122482,369240208,eR,dZ,dY,b2,bj,bU,cb,66828388,1057795860,b6,b5,cs,cs,b3],p [e,b,g,A,b0,d,B,q,N,b7,bb,cu,hV,y,cC,V,hW,bh] [6,bq,6023573739,4518450581,765164623,bn,cx,cy,cb,4380288474,1985633879,2271001325,2007777909,-3776838027,1064345238,bm,bf,bo],p [e,b,z,f,U,A,d,B,q,bg,N,b7,bb,cu,y,bW,eh,hX] [1,bG,bH,1104609425,40264187,171039042,100,b4,bw,1806564448,853160933,1479915760,103684671,151245912,-1004406845,bF,bE,1104649427],p [e,b,z,D,g,br,A,b0,d,B,q,N,y,J,hY,bW,eh,i0] [6,bq,bm,285367446,4418429788,72978452,2342571738,3131288430,bn,cx,cy,cb,-1578815154,15757272,1111906479,bf,bo,4491168228],p [e,b,M,f,g,A,b0,d,B,q,N,b7,cu,y,i1,V,t,bS] [30,dU,f9,f0,cn,eF,eJ,3000,cf,cj,cp,17885886552,cr,ep,cL,ck,cq,co],p [e,b,z,g,br,A,d,B,i,N,b7,cu,y,gh,bR,dg,i2,gi] [24,1079594376,1174239696,4495634632,121786940,15632863812,2400,700950432,979396200,5370416008,17078586156,9393865290,-14886068238,2881981701,666782832,332614992,8252395506,5944164744],p [e,b,z,M,f,A,b0,d,B,i,N,bb,y,J,gh,bR,dg,i3] [18,809695782,880679772,3163363622,20326064396,2300335834,4666485910,1800,525712824,734547150,4027812006,6143926256,-4027812006,1464538728,972029747,500087124,249461244,10163392216],p [e,b,c,d,bs,y,J,bc,V,ba,bd,bl,W,bY,cg,bu,gj,dh] [4,bB,bK,400,3781456396,11928494548,10846755232,-2146509783,bC,bA,bD,cv,6408373756,4175336792,6018759476,dX,cK,2703068956],p [e,b,c,d,bs,y,J,bc,V,ba,bd,bl,W,bY,cg,bu,i5,dh] [16,f7,2103244512,1600,10260744176,31598396028,30616182232,-6077481531,f8,f2,eS,dr,25633495024,10315927820,20730294436,dm,cK,12940748940],p [e,b,f,br,c,d,J,V,ba,bc,bd,bl,W,bY,cg,bu,gj,cX] [2,b8,5672184594,ce,bi,b2,1057795860,b6,b5,417806927,b3,bj,eY,196940198,534526180,1225778930,152033794,4612712796],p [e,b,f,c,d,y,J,V,ba,bc,bd,bl,W,bY,fy,cg,bu,i6] [1,bG,2836092297,bZ,100,2306356398,5141610726,bH,bF,-367685636,bE,b4,eE,98470099,cO,4879975886,612889465,2160325058],p [e,b,D,d,bs,y,J,bc,V,ba,bd,bl,W,bY,fy,bu,i7,d9] [1,bG,65932579,100,989181693,2306356398,1184883954,-367685636,bH,bF,bE,b4,eE,1153584371,cO,612889465,807220021,bZ],p [e,b,c,d,bs,y,J,bc,V,ba,bd,bl,W,bY,fy,cg,bu,dc] [3,134949297,2421660063,300,2160325058,6919069194,6783531946,-1103056908,eD,83347854,41576874,e3,4806280317,2455735355,228050691,3838302368,1838668395,2027301717],p [e,b,d,bp,bb,y,J,bc,V,ba,bd,bl,W,cg,bu,d9,fz,di] [4,bB,400,cO,89812808,dt,2675707264,461531823,bC,bA,bD,bw,6318560948,dX,eV,bK,5954658261,5296556764],p [e,b,c,d,bp,y,J,bc,V,ba,bd,bl,W,bY,cg,bu,dc,di] [4,bB,5864845453,400,cO,dt,2675707264,461531823,bC,bA,bD,bw,6408373756,89812808,2541370668,eV,5339034325,5296556764]]
@[reducible] def c16:List FQ.C:=[p [e,b,D,f,br,c,d,bp,N,b7,y,bc,V,ba,bd,W,i8,i9] [3,134949297,55064919,1586391375,4037963242,394358346,300,e3,bx,7656599088,-4621646439,-402106476,eD,83347854,41576874,4134978316,ey,7335013041],p [e,b,d,bb,y,J,V,ba,bc,bd,bl,W,ej,bu,di,gk,d9,fz] [4,bB,400,393880396,cN,3283842440,bC,bA,1150438185,bD,cv,6014493360,eK,eK,10484722916,cK,bK,12264060712],p [e,b,c,d,bb,y,J,V,ba,bc,bd,bl,W,ej,bu,di,gk,dc] [4,bB,12264060712,400,393880396,cN,3283842440,bC,bA,1150438185,bD,cv,6014493360,eK,eK,10484722916,cK,11738249584],p [e,b,d,bb,y,J,V,ba,bc,bd,bl,W,gl,ej,bu,di,d9,fz] [16,f7,1600,55183644,816163500,10094693880,f8,f2,4221668255,eS,dr,25578311380,cK,dm,dm,28255850204,2103244512,32940660684],p [e,b,c,d,bb,y,J,V,ba,bc,bd,bl,W,gl,ej,bu,di,dc] [16,f7,32940660684,1600,55183644,816163500,10094693880,f8,f2,4221668255,eS,dr,25578311380,cK,dm,dm,28255850204,30837416172],p [e,b,c,d,bp,bb,y,J,bc,V,ba,bd,bl,W,bu,gm,ia,cX] [232,10436078968,30497045424,23200,30726271156,76304320804,87338528716,297381377192,80090229189,11350983728,6445567376,3215278256,11322451512,295381357044,61452542312,35272868492,35822309448,0xfd9c3204f4],p [e,b,g,c,d,bp,bb,y,fA,J,bc,V,ba,bd,bl,cY,bu,dh] [32,1439459168,63628835212,4206489024,3200,608135176,114895825260,2240462176,31521619972,147492138000,-35709770381,1565652928,889043776,443486656,326465400,51134082852,20828733232,115235645748],p [e,b,c,d,bp,bb,y,J,bc,V,ba,bd,bl,W,cY,bu,gm,cX] [512,23031346688,67303824384,51200,41251782788,293773825532,67369014788,405533769736,82717288323,25050446848,14224700416,7095786496,5223446400,526498015236,250756166136,333259731712,31521619972,0xee94b4ae2c],p [e,b,g,c,d,bb,y,fA,J,bc,V,ba,bd,bl,cY,bu,ib,dh] [32,1439459168,93427458836,4206489024,3200,144694448884,1632327000,41251782788,185196518912,-48328575283,1565652928,889043776,443486656,326465400,62080516020,20828733232,608135176,170575946764],p [e,b,M,f,c,d,bp,y,J,bc,V,ba,bd,bl,W,cY,bu,cX] [4,bB,2541370668,5339034325,bK,400,cO,dt,2675707264,461531823,bC,bA,bD,bw,6408373756,dX,eV,5296556764],p [e,b,c,d,bp,gn,bb,y,fA,J,bc,V,ba,bd,bl,W,dh,gi] [16,f7,2103244512,1600,cK,dm,14836176920,1120231088,7238462844,39656680432,-7201951263,f8,f2,eS,dr,10797318104,15006087164,17044694284],p [e,b,M,f,c,d,bp,gn,y,J,bc,V,ba,bd,bl,W,ic,cX] [8,359864792,179625616,10678068650,1051622256,800,152033794,5207183308,-1891442316,448298808,1535953111,391413232,222260944,ev,bU,12816747512,dX,13044671388],p [e,b,c,d,i,y,J,bc,V,ba,bd,o,dN,cg,W,bY,ie,dh] [4,bB,bK,400,cb,2868382866,7852357452,-1182702939,bC,bA,bD,eA,2868382866,11426577038,3539990890,5546520768,cv,3520844460],p [e,b,D,br,c,d,i,J,V,ba,bc,bd,o,cF,W,ig,bY,cX] [14,629763386,9247552900,4780638110,1840338948,1400,5270428457,7404571020,684973156,388956652,880209729,194025412,4699114007,478063811,22429308146,547239870,8581695526,26878276892],p [e,b,M,f,c,d,i,y,J,bc,V,ba,bd,o,dO,cF,W,cY] [2,b8,826588860,1641719610,bi,b2,b1,1284137018,3626069896,bI,b6,b5,b3,bx,992074338,b4,eY,1913785680],p [e,b,c,d,i,y,J,bc,V,ba,bd,o,dN,cF,cg,W,go,bY] [8,359864792,1051622256,800,3011673404,4660952147,13553087734,-1582995998,391413232,222260944,ev,2685208004,3682939797,97801235,14735651571,9133807715,38047674,6985389666],p [e,b,M,f,c,d,i,y,J,bc,V,ba,bd,o,dO,W,go,cY] [2,b8,1410714220,2868382866,bi,b2,b1,f4,2165756496,-151245912,b6,b5,b3,bx,f4,eY,bj,2059817020],p [e,b,D,f,c,d,q,y,bT,J,bc,V,ba,bd,cF,fs,gp,bu] [1,bG,dy,5858356,bZ,100,bw,323104229,815001449,1175106388,er,bH,bF,bE,ca,-1657912357,177072889,b1],p [e,b,D,f,br,d,i,y,J,bc,V,ba,bd,o,ek,W,d9,cX] [8,359864792,5053492808,12291503576,675171964,800,3011673404,-1843422684,544338072,1547958019,391413232,222260944,ev,2685208004,cv,15153248952,1051622256,13284769548],p [e,b,M,g,c,d,i,bb,bs,y,J,bc,V,ba,bd,o,el,em] [6,bq,eQ,eZ,bz,bn,cc,eC,f5,eG,11723641208,-2206113816,bm,bf,bo,cl,cd,cx],p [e,b,z,br,c,d,N,bs,y,bT,J,cW,dk,bl,bh,W,bY,ii] [12,dz,cB,5657649008,cJ,1200,dX,10884903015,26297878257,1378398519,15402919614,4412227632,cm,dw,cw,11259969332,12066544203,912202764],p [e,b,z,c,d,bp,N,bb,bs,y,bT,J,cW,dk,bl,bh,W,ij] [507,22806431193,24805813578,66646560474,50700,12066544203,111622682387,191337739319,189679575938,483187757995,106940814047,475808462748,89884263828,14085787326,2741033673,7026491706,81537695679,9725610033],p [e,b,z,M,c,d,bp,N,bb,bs,y,J,cW,dk,bl,bh,W,cY] [36,1619391564,1761359544,18315571121,4732300152,3600,684152073,7810774962,7428476913,18493261946,50189530824,45446339344,7763466312,1000174248,367273575,498922488,42436111929,6442470816],p [e,b,z,g,c,d,i,bs,y,bT,J,cW,dk,o,dO,dN,cF,bh] [2,b8,b6,1584545472,bi,b2,b1,99525475,845259408,1176331645,2350212776,443308592,b5,bx,eH,83405770,b4,b3],p [e,b,z,D,br,c,d,i,bs,y,J,cW,dk,o,fB,ek,W,bh] [4,bB,bC,1846284317,d2,bK,400,cb,2214128258,5720673432,4700425552,886617184,bA,eA,511222057,bj,8087846533,bD],p [e,b,z,M,g,c,d,i,bb,bs,y,J,cW,dk,o,el,em,bh] [6,bq,bm,eQ,eZ,bz,bn,cc,eC,f5,eG,11723641208,2206113816,bf,cl,cd,cx,bo],p [e,b,z,f,c,d,bp,bk,N,bb,bs,y,bT,J,bQ,en,bl,bh] [36,1619391564,1761359544,9725610033,4732300152,3600,684152073,2313539544,7039595114,16382907098,15574591826,42204700312,7984830512,41151358800,1000174248,7763466312,367273575,498922488],p [e,b,z,g,c,d,i,bs,y,bT,J,bQ,en,o,dO,dN,cF,bh] [2,b8,b6,1584545472,bi,b2,b1,99525475,845259408,1176331645,2350212776,b5,443308592,bx,eH,83405770,b4,b3],p [e,b,z,D,br,c,d,i,bs,y,J,bQ,en,o,fB,ek,W,bh] [4,bB,bC,1846284317,d2,bK,400,cb,2214128258,5720673432,4700425552,bA,886617184,eA,511222057,bj,8087846533,bD],p [e,b,z,M,g,c,d,i,bb,bs,y,J,bQ,en,o,el,em,bh] [6,bq,bm,eQ,eZ,bz,bn,cc,eC,f5,eG,11723641208,bf,2206113816,cl,cd,cx,bo],p [e,z,M,f,g,A,b0,d,B,q,N,cu,y,cE,ci,t,bS,ik] [30,ck,f9,f0,cn,eF,eJ,3000,cf,cj,cp,cr,ep,-19235379522,fK,cq,co,cL],p [e,M,f,g,A,b0,d,B,q,N,cu,y,cE,ci,t,bS,im,V] [30,f9,f0,cn,eF,eJ,3000,cf,cj,cp,cr,ep,-19235379522,fK,cq,co,cL,ck]]
@[reducible] def c17:List FQ.C:=[p [e,z,M,c,d,bp,N,bb,bs,y,bT,cE,ci,t,bS,dP,W,bl] [12,cB,3241870011,cJ,1200,228050691,eV,2476158971,5448590558,14582353336,2147490272,13177322412,-539797188,cm,cw,2587822104,5555409555,ey],p [e,z,g,c,d,i,bs,y,bT,cE,ci,t,bS,dP,o,dO,dN,cF] [2,b6,1584545472,bi,b2,b1,99525475,845259408,1176331645,2260246578,-89966198,b5,b3,443308592,bx,eH,83405770,b4],p [e,z,D,br,c,d,i,bs,y,cE,ci,t,bS,dP,W,o,fB,ek] [4,bC,1846284317,d2,bK,400,cb,2214128258,5720673432,4520493156,-179932396,bA,bD,886617184,8087846533,eA,511222057,bj],p [e,z,M,g,c,d,i,bb,bs,y,cE,ci,t,bS,dP,o,el,em] [6,bm,eQ,eZ,bz,bn,cc,eC,f5,eG,11453742614,-269898594,bf,bo,2206113816,cl,cd,cx],p [e,z,D,f,c,d,q,y,bT,cE,ci,t,bS,dP,fs,gp,bu,cF] [1,bH,dy,5858356,bZ,100,bw,323104229,815001449,1130123289,-44983099,bF,bE,221654296,-1657912357,177072889,b1,ca],p [e,z,M,f,g,A,b0,d,B,q,N,cu,y,dd,de,t,bS,io] [30,ck,f9,f0,cn,eF,eJ,3000,cf,cj,cp,cr,ep,-18785548532,f3,cq,co,cL],p [e,M,f,b0,d,B,q,bg,N,bs,cu,bT,dd,de,t,bS,ip,V] [12,939099304,7972479420,1215418140,1200,dw,e0,2381396088,3805472100,1328826574,181007622,2458486530,671604072,bB,cm,cw,-209262591,cB],p [e,z,U,c,d,q,bp,bg,N,bb,bs,y,bT,dd,de,t,bS,iq] [3,eD,913677891,394358346,300,ey,e3,24817890,761190981,886869513,941934432,2152231119,561135483,2033452102,bG,83347854,41576874,402106476],p [e,z,f,g,A,b0,d,B,q,N,bs,cu,y,bT,e9,ea,t,bS] [6,bm,4176772574,3626930228,312445833,713788419,bn,cx,cy,cb,91680393,193687053,-1424482576,2025938068,42299144,bq,bf,bo]]
@[reducible] def c18:List FQ.C:=[p [e,b,D,f,g,br,A,b0,d,B,q,N,b7,bJ,V,gd,cG,ir,eh] [60,d1,eX,eW,fa,eN,ew,fd,6000,eI,eU,cI,35771773104,ez,dv,d0,dC,dC,d4],p [e,b,D,f,g,br,A,b0,d,B,q,N,b7,bJ,ei,gf,cG,it,dg] [60,d1,eX,eW,fa,eN,ew,fd,6000,eI,eU,cI,35771773104,ez,dv,d0,dC,dC,d4],p [e,b,D,f,g,br,A,b0,d,B,q,N,b7,bJ,ei,ef,cG,iu,dg] [60,d1,eX,eW,fa,eN,ew,fd,6000,eI,eU,cI,35771773104,ez,dv,d0,dC,dC,d4],p [e,b,f,iv,c,d,B,q,N,d7,ed,bL,bJ,ee,dQ,J,ef,cG,gb] [18,809695782,11322395412,900437145,2366150076,1800,525712824,734547150,3522719088,1843104252,142583232,856102338,2082879230,8491722947,880679772,2474724564,500087124,880679772,249461244],p [e,D,f,A,b0,d,B,q,bg,bk,bv,bJ,ix,cD,gq,eo,eg,gg,gr] [2,95122482,148170880,dZ,dY,b2,bj,bU,eR,1726906030,b8,66828388,b6,312109730,b3,b5,770882749,617593609,bf],p [e,f,A,b0,d,B,i,bk,ed,bL,bv,bJ,ee,cD,gq,eo,iy,iz,gr] [4,1982697031,79172520,604983648,400,cv,dr,81101518,1206930761,190244964,bB,133656776,1686355271,624219460,bD,bA,bC,ev,cm]]
@[reducible] def c19:List FQ.C:=[p [e,D,f,g,br,A,b0,d,B,q,N,bv,bJ,V,dQ,cD,gs,gu,cG,iA] [60,eX,eW,fa,eN,ew,fd,6000,eI,eU,cI,d1,ez,1161339327,1774259913,38470759044,d4,d0,3437334873,5000871240],p [e,M,f,A,b0,d,B,q,bg,N,bL,bv,bJ,ee,dQ,cD,gs,gu,cG,gv] [2,276611721,705045615,dZ,dY,b2,bj,bU,705367181,613156560,371734203,b8,271213908,148103695,b6,925266290,b3,b5,153289140,bf],p [e,D,f,g,br,A,b0,d,B,q,N,bv,bJ,dQ,cD,gw,eo,gv,iC,cG] [6,285367446,2560904768,557902868,1668751490,118758780,907475472,bn,cx,cy,cb,bq,1258681228,bm,4110917382,bo,bf,167245211,937715,793647048],p [e,f,g,br,A,b0,d,B,q,N,ed,bL,bv,bJ,dQ,cD,gw,eo,iD,cG] [9,3841357152,645047603,2694933934,178138170,1361213208,900,262856412,367273575,2066948354,73684464,428051169,404847891,1888021842,440339886,6166376073,124730622,250043562,249461244,1190470572]]
end _F786_0
private theorem _k0:FQ.allOk 1 _F786_0.c0=true:=by decide +kernel
private theorem _k1:FQ.allOk 2 _F786_0.c1=true:=by decide +kernel
private theorem _k2:FQ.allOk 3 _F786_0.c2=true:=by decide +kernel
private theorem _k3:FQ.allOk 4 _F786_0.c3=true:=by decide +kernel
private theorem _k4:FQ.allOk 5 _F786_0.c4=true:=by decide +kernel
private theorem _k5:FQ.allOk 6 _F786_0.c5=true:=by decide +kernel
private theorem _k6:FQ.allOk 7 _F786_0.c6=true:=by decide +kernel
private theorem _k7:FQ.allOk 8 _F786_0.c7=true:=by decide +kernel
private theorem _k8:FQ.allOk 9 _F786_0.c8=true:=by decide +kernel
private theorem _k9:FQ.allOk 10 _F786_0.c9=true:=by decide +kernel
private theorem _k10:FQ.allOk 11 _F786_0.c10=true:=by decide +kernel
private theorem _k11:FQ.allOk 15 _F786_0.c11=true:=by decide +kernel
private theorem _k12:FQ.allOk 16 _F786_0.c12=true:=by decide +kernel
private theorem _k13:FQ.allOk 16 _F786_0.c13=true:=by decide +kernel
private theorem _k14:FQ.allOk 16 _F786_0.c14=true:=by decide +kernel
private theorem _k15:FQ.allOk 17 _F786_0.c15=true:=by decide +kernel
private theorem _k16:FQ.allOk 17 _F786_0.c16=true:=by decide +kernel
private theorem _k17:FQ.allOk 17 _F786_0.c17=true:=by decide +kernel
private theorem _k18:FQ.allOk 18 _F786_0.c18=true:=by decide +kernel
private theorem _k19:FQ.allOk 19 _F786_0.c19=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG64y60x114q3:MixRules62 .psi 64 ⟨1565644215,1434191433,-1602093439,302491824,1004406845,-1306882668,-251488494,0,44983099,1259321427,29206268,40808175,-528897930,100,48926654,0,27782618⟩ 13858958:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u8:=h.q.hr;have k2:=h.limit;have k3:=h.cz;have k4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q6,t3,t9⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩
   ·exact FQ.g15 _k11 0 u5 u7 k4 h.so k3 u0 x7 un ue ezr erz q2 q6 t9 o3
   ·exact FQ.g15 _k11 1 u5 u7 k4 h.so u0 x7 un ue ezr erz q2 q6 t9 o3 t4
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5⟩|⟨q4,q5,y3⟩
   ·rcases h.fix with q0|⟨q0,q8,o2⟩
    ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
     ·exact FQ.g16 _k12 0 u5 u6 u1 u3 u4 k4 k3 u0 ut erz az q2 q6 q5 q0 q3
     ·exact False.elim (FQ.f1 _k0 0 q0 q3)
     ·rcases h.zeros60 with ⟨q1,y4⟩|⟨q1,y4⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q1)
      ·exact FQ.g16 _k12 1 u5 u6 u2 u7 k4 k3 k2 x7 un ez ezr q2 q6 q5 q3 y4
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,o9⟩|q7|q7|q7
       ·exact False.elim (FQ.f1 _k0 0 q0 q7)
       ·exact False.elim (FQ.f3 _k2 0 y4 q7)
       ·exact FQ.g16 _k12 2 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 y9 o0 q7
       ·exact FQ.g16 _k12 3 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 q7
       ·exact FQ.g16 _k12 4 u5 u6 u3 u8 k4 k3 k2 x7 ut ezr erz q2 q6 q5 q7 o9
       ·exact FQ.g16 _k12 5 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q0 y9 q7
       ·exact FQ.g16 _k12 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7
       ·exact FQ.g16 _k12 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exact False.elim (FQ.f1 _k0 0 q0 q7)
       ·exact False.elim (FQ.f3 _k2 0 y4 q7)
       ·rcases h.alignedZero73 q1 y4 with ⟨y1,alignedPay⟩|⟨⟨y1,t2⟩,alignedPay⟩|⟨y1,alignedPay⟩|⟨y1,alignedPay⟩|⟨y1,alignedPay⟩
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k12 8 u5 u6 u1 u8 k4 k3 ut erz hz.hw q2 q6 q5 q0 o0 y1 y5
         ·exact FQ.g16 _k12 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
        ·rcases alignedPay with y5|⟨y5,t7⟩
         ·exact FQ.g16 _k12 10 u5 u6 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 t2 y5
         ·exact FQ.g16 _k12 11 u5 u6 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7 y5 t7
        ·exact FQ.g16 _k12 12 u5 u6 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k12 13 u5 u6 u8 k4 k3 ut ezr erz q2 q6 q5 q0 o0 q7 y1 y5
         ·exact FQ.g16 _k12 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k12 14 u5 u6 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1 y5
         ·exact FQ.g16 _k12 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
       ·rcases h.zero67 with y1|y1|y1|⟨y1,t2⟩|y1|y1|y1
        ·exact False.elim (FQ.f1 _k0 0 q0 y1)
        ·exact False.elim (FQ.f3 _k2 0 y4 y1)
        ·exact FQ.g16 _k12 15 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k12 16 u5 u6 u1 u3 k4 k3 x7 un ezr erz q2 q6 q5 o0 q7 t2
        ·exact FQ.g16 _k12 17 u5 u6 u3 k4 k3 x7 un ezr erz hz.hw q2 q6 q5 o0 q7 y1
        ·exact FQ.g16 _k12 18 u5 u6 u1 u3 k4 k3 x7 un ezr erz q2 q6 q5 o0 q7 y1
        ·exact FQ.g16 _k12 19 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 y9 q7 y1
      ·exact FQ.g16 _k12 20 u5 u6 u3 u8 k4 k3 re ut ez erz q2 q6 q5 q0 y9 o0
      ·rcases h.neg hz with q7|⟨q7,o9⟩
       ·rcases h.vCases with y1|⟨y1,t2,w7,m0,m1,m7⟩
        ·rcases h.alignedZero73 q1 y4 with ⟨y5,alignedPay⟩|⟨⟨y5,t7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k12 21 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 y5 y8
          ·exact FQ.g16 _k12 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y8
         ·rcases alignedPay with y8|⟨y8,w4⟩
          ·exact FQ.g16 _k12 22 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 y5 t7 y8
          ·exact FQ.g16 _k12 23 u5 u6 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y8 w4
         ·exact FQ.g16 _k12 24 u5 u6 u8 k4 k3 ut ez erz hz.hw q2 q6 q5 q0 o0 y1 y5
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k12 25 u5 u6 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 y1 y5 y8
          ·exact FQ.g16 _k12 26 u5 u6 u8 k4 k3 k2 ut ez erz hz.hw q2 q6 q5 q0 y1 y8
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k12 27 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 y5 y8
          ·exact FQ.g16 _k12 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y8
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y1
         exact FQ.g16 _k12 28 u5 u6 u7 k4 k3 x7 q6 q4 q5 o0 q7 y1 t2 m7 ve vr
       ·rcases h.zero67 with y1|y1|y1|⟨y1,t2⟩|y1|y1|y1
        ·exact False.elim (FQ.f1 _k0 0 q0 y1)
        ·exact False.elim (FQ.f3 _k2 0 y4 y1)
        ·exact FQ.g16 _k12 29 u5 u6 u1 u7 u8 k4 k3 k2 x7 un ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k12 30 u5 u6 u7 u8 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 t2
        ·exact FQ.g16 _k12 31 u5 u6 u1 u7 u8 k4 k3 x7 un av ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k13 0 u5 u6 u1 u7 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k13 1 u5 u6 u7 u8 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 y1
      ·rcases h.alignedZero73 q1 y4 with ⟨q7,alignedPay⟩|⟨⟨q7,o9⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k13 2 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k12 3 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1
       ·rcases alignedPay with y1|⟨y1,t2⟩
        ·exact FQ.g16 _k13 3 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 o9 y1
        ·exact FQ.g16 _k13 4 u5 u6 u3 u4 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 t2
       ·exact FQ.g16 _k13 5 u5 u6 u3 u4 u8 k4 k3 ut erz hz.hw q2 q6 q5 q0 o0 q7
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k13 6 u5 u6 u8 k4 k3 re ut ezr erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k13 7 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q0 y1
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k13 8 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k13 9 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q3)
     ·rcases splitGap53 h.modT (by decide) (34) with q1|q1
      ·rcases step53 k (15) with q7|q7
       ·exact FQ.g16 _k13 10 u5 u6 u1 u3 u8 k4 k3 av ezr erz q2 q6 q5 q9 q1 q7
       ·rcases step53 T (129) with y1|y1
        ·exact FQ.g16 _k13 11 u5 u6 u7 u3 h.q.ha k4 k3 av ue erz q2 q6 q5 q9 q7 y1
        ·rcases splitGap53 h.modT (by decide) (32) with y5|y5
         ·exact FQ.g16 _k13 12 u5 u6 u3 k4 k3 x9 ezr erz az q2 q6 q5 q9 q7 y1 y5
         ·exact FQ.g16 _k13 13 u5 u6 u3 k4 k3 x9 re av ezr erz q2 q6 q5 q9 q7 y5
      ·exact FQ.g16 _k13 14 u5 u6 u3 u4 u8 h.q.ha k4 k3 x9 un ezr erz q2 q6 q5 q1
   ·rcases h.fix with q0|⟨q0,q8,o2⟩
    ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
     ·exact FQ.g16 _k13 15 u5 u6 u1 u3 u4 k4 u0 ut erz az q2 q6 q5 y3 q0 q3
     ·exact False.elim (FQ.f1 _k0 0 q0 q3)
     ·rcases h.zeros60 with ⟨q1,y4⟩|⟨q1,y4⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩
      ·exact False.elim (FQ.f1 _k0 0 q0 q1)
      ·exact FQ.g16 _k13 16 u5 u6 u2 u7 k4 k2 x7 un ez ezr q2 q6 q5 y3 q3 y4
      ·exact FQ.g16 _k13 17 u5 u6 u1 u3 u4 u8 k4 k2 ut erz q2 q6 q5 y3 q0 o0
      ·exact FQ.g16 _k13 18 u5 u6 u2 u7 u3 k4 k2 x7 un ezr erz q2 q6 q5 y3 o0
      ·exact FQ.g16 _k13 19 u5 u6 u3 u8 k4 re ut ez erz q2 q6 q5 y3 q0 y9 o0
      ·exact FQ.g16 _k13 20 u5 u6 u7 k4 k2 x7 un ue ez ezr q2 q6 q5 y3 q3 o0
      ·exact FQ.g16 _k13 21 u5 u6 u7 k4 k2 x7 un ue ez ezr q2 q6 q5 y3 q3 o0
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q3)
     ·exact FQ.g16 _k13 22 u5 u6 u1 u3 u4 u8 k4 x9 av ezr erz q2 q6 q5 y3 q9
  ·rcases h.fix with q4|⟨q4,q5,y3⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·exact False.elim (FQ.f1 _k0 0 q4 q3)
     ·exact FQ.g16 _k13 23 u5 u6 u4 k4 k3 k2 ut uv rb ez ezr q2 q6 q4 q8 q9
     ·exact FQ.g16 _k13 24 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q4 q8 y6
     ·exact FQ.g16 _k13 25 u5 u6 u2 u7 u3 k4 k3 k2 x7 un ezr erz q2 q6 q8 y6
     ·exact FQ.g16 _k13 26 u5 u6 u3 u8 k4 k3 re ut ez erz q2 q6 q4 q8 o1 y6
     ·exact FQ.g16 _k13 27 u5 u6 u2 u7 k4 k3 k2 un rb ez ezr q2 q6 q4 q8 y6
     ·exact FQ.g16 _k13 28 u5 u6 u2 u7 k4 k3 k2 x7 un rb ez ezr q2 q6 q8 y6
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 1 q4 q0)
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q9⟩
     ·exact FQ.g16 _k13 29 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q8 q9
  ·rcases h.noGPay with q4|⟨q4,q5⟩|q4
   ·exact False.elim (FQ.f8 _k7 0 u1 u3 u4 h.b0 h.so az hz.hw q2 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k0 1 q4 q0)
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q9⟩
     ·exact FQ.g16 _k13 30 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q8 q9
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·exact FQ.g16 _k13 31 u5 u6 u3 h.q.ha k4 k3 x7 ez ezr erz az hz.hw q2 q6 q4 q8
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact FQ.g15 _k11 2 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q2 q6 y3
   ·exact FQ.g15 _k11 3 u5 u6 u7 k4 u0 ut uv uk ez kz kwz q2 q6 q5 y3
   ·exact FQ.g15 _k11 4 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q6 q4 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,t3⟩|⟨q2,q6,t3⟩|⟨q2,q6⟩
  ·rcases hf with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·rcases h.fix with q3|⟨q3,q9,o1⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
      ·rcases step53 p (2509) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (-49) with y1|y1
        ·exact False.elim (FQ.f8 _k7 1 u2 u3 u4 u9 h.q.hK x9 q1 q7 y1)
        ·exact FQ.g17 _k15 0 u6 u2 u4 h.q.hK k4 k3 x9 ut av cm hg q6 q4 q8 q3 q1 y1
       ·rcases step53 w (-646) with y1|y1
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
         ·exact FQ.g16 _k14 0 u6 u2 u4 h.q.hK k4 k3 ut cm hg lf q6 q4 q8 q3 q1 y5
         ·exact FQ.g16 _k14 1 u6 u2 u4 k4 k3 ut cm hg lf q6 q4 q8 q3 q1 y1 y5
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
         ·exact False.elim (FQ.f6 _k5 0 u2 u3 u4 h.q.hK q1 y1 y5)
         ·exact FQ.g16 _k14 2 u6 u2 u4 h.q.hK k4 k3 ut cm hg q6 q4 q8 q3 q1 q7 y5
      ·rcases h.bucket hg with q7|⟨q7,o9⟩|⟨q7,o9⟩|⟨q7,o9⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with y1|y1
        ·exact FQ.g16 _k14 3 h.q.hc u6 u4 h.q.hK k4 k3 ut uv ie lf q6 q8 q3 q1 q7 y1
        ·exact FQ.g17 _k15 1 h.q.hc u6 u7 h.q.hK k4 k3 x7 x9 un uv av ie q6 q8 q1 q7 y1
       ·exact FQ.g17 _k15 2 u6 u2 u4 h.q.hK k4 k3 x9 ut uv av lf q6 q4 q8 q3 q7 o9
       ·exact FQ.g17 _k15 3 u6 u2 u4 h.q.hK k4 k3 x9 ut uv av lf q6 q4 q8 q3 q7 o9
       ·exact FQ.g17 _k15 4 u6 u2 u4 h.q.hK k4 k3 x9 ut uv av lf q6 q4 q8 q3 q7 o9
     ·exact FQ.g17 _k15 5 u6 u2 u4 h.q.hK k4 k3 u0 x9 av uk cm hg q6 q4 q8 q9 o1
    ·exact FQ.g16 _k14 4 u6 u2 u7 u4 k5 k6 k3 u0 x7 uv cm hg q6 q4 q0 o2
    ·exact False.elim (FQ.f3 _k2 1 q2 q0)
    ·exact False.elim (FQ.f3 _k2 2 q2 q0)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact FQ.g17 _k15 6 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 q4 q8
    ·exact FQ.g17 _k15 7 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 q4 o2
    ·exact False.elim (FQ.f3 _k2 1 q2 q0)
    ·exact False.elim (FQ.f3 _k2 2 q2 q0)
  ·rcases h.far1 hg more q2 with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 3 q2 q0)
    ·rcases hf with q3|q3
     ·exact FQ.g16 _k14 5 u6 u2 u7 u4 k5 k6 k3 u0 x7 uv cm hg q2 q6 o2 q3
     ·exact FQ.g17 _k15 8 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 o2 q3
    ·exact False.elim (FQ.f3 _k2 4 q2 q0)
    ·exact False.elim (FQ.f3 _k2 5 q2 q0)
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k0 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g16 _k14 6 u6 u2 u7 u4 k5 k6 k3 u0 x7 uv q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g16 _k14 7 u6 u2 u7 u4 k5 k6 k3 u0 x7 uv q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g16 _k14 8 u6 u2 u7 u4 k5 k6 k3 u0 x7 uv q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k0 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g17 _k15 9 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g17 _k15 10 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k2 3 q2 q1)
      ·exact FQ.g17 _k15 11 u6 u2 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k2 4 q2 q1)
      ·exact False.elim (FQ.f3 _k2 5 q2 q1)
  ·rcases id hp with q4|⟨q4,q5⟩|q4
   ·exact False.elim (FQ.f3 _k2 6 q2 q4)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 7 q2 q0)
    ·exact False.elim (FQ.f3 _k2 6 q2 q8)
    ·exact FQ.g16 _k14 9 u7 k5 k3 u0 ut uv cm hg ie ef gr her q2 t3 q5 o2
    ·exact False.elim (FQ.f3 _k2 8 q4 q0)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k2 9 q4 q0)
    ·exact False.elim (FQ.f3 _k2 10 q4 q8)
    ·exact False.elim (FQ.f3 _k2 11 q4 q0)
    ·exact FQ.g17 _k15 12 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw t3 q4 q8
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k2 12 q2 q4)
   ·exact False.elim (FQ.f3 _k2 13 q2 q5)
   ·exact False.elim (FQ.f3 _k2 14 q2 q4)
   ·exact FQ.g17 _k15 13 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw q2 t3 q5
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k2 15 q2 q4)
   ·exact False.elim (FQ.f3 _k2 16 q2 q5)
   ·exact False.elim (FQ.f3 _k2 17 q2 q4)
   ·exact FQ.g17 _k15 14 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw q2 q6 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have u0:=h.pay.pos;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u5:=h.q.hc;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9⟩:=mixCell
     exact FQ.g18 _k18 0 u5 u2 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs hL wax1 q4 q3 q9
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4⟩:=mixCell
      exact FQ.g17 _k15 15 u5 u2 u7 h.q.hv.2 k5 k6 k3 u0 x7 uv hg hs hL wax1 q4 q1 y4
     ·have q3:=q4
      obtain ⟨q1,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k1 0 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k18 1 u5 u2 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact FQ.g17 _k15 16 u5 u2 u7 h.q.hv.2 k5 k6 k3 u0 x7 uv hg hs wax1 wax3 q4 q1 o0
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact False.elim (FQ.f2 _k1 1 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k18 2 u5 u2 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact FQ.g17 _k15 17 u5 u2 u7 h.q.hv.2 k5 k6 k3 u0 x7 uv hs y0 wax1 wax3 q4 q0 o0
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact False.elim (FQ.f2 _k1 2 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g18 _k18 3 u5 u7 h.q.hs h.bi k3 u0 x7 av uk ur ue hs rv lmu y0 wax2 q4 o1
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g16 _k14 10 u5 u7 h.bi k6 k3 u0 x7 uk ur ue hs rv y0 wax0 wax2 o1
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k19 0 u2 u7 u3 u9 k5 k6 k3 u0 x7 av cm hs hL lmu2 y0 y2 y q4 q0
    ·exact FQ.g19 _k19 1 h.q.he.1 u7 k5 k6 k3 u0 x7 un av ue cm hs rv lmu2 y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k19 2 u2 u7 u3 u9 k5 k6 k3 u0 x7 av cm hs lmu y0 y2 y q4 q0 q3
     ·exact FQ.g18 _k18 4 u2 u7 k5 k6 k3 u0 x7 un uv cm hs lmu2 y0 y2 y q4 q0 q3
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k19 3 u7 u3 u9 k5 k6 k3 u0 x7 av ur ue cm hs lmu y0 y2 y q8 q3
     ·exact FQ.g18 _k18 5 u7 k5 k6 k3 u0 ut uv ur ue cm hs rv y0 y2 y q0 q8 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o6⟩|⟨y0,o6⟩|⟨y0,o6⟩
  ·have oneAll:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k7 2 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k7 3 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    exact FQ.g17 _k15 18 u5 u3 k5 k6 k3 u0 x7 av hg ie la hw high.eq wax0 wax1 wax2 y3
   ·obtain ⟨q4,q5⟩:=mixCell
    rcases step53 w (70) with q0|q0
    ·exact FQ.g17 _k15 19 u5 u6 u7 u4 k5 k3 u0 x7 un av hg ie la high.eq wax1 q5 q0
    ·exact FQ.g17 _k15 20 u5 u6 u2 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 wax0 wax1 q5 q0
   ·obtain ⟨q4,q5,y3,o3⟩:=mixCell
    exact FQ.g17 _k15 21 u5 u1 u7 u3 k5 k6 k3 u0 x7 av hg la high.eq wax0 wax1 wax3 o3
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exact False.elim (FQ.f8 _k7 4 u3 u4 u9 k5 k6 hg high.eq wax0 q3)
     ·exact FQ.g17 _k15 22 u5 u6 u3 u9 k5 k3 u0 ut av hg la high.eq wax0 wax2 y3 q0 q3
    ·exact FQ.g17 _k15 23 u5 u6 u1 u7 k5 k6 k3 u0 ut av ie high.eq y0 wax0 wax2 y3 q0
   ·obtain ⟨q4,q5,y3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4,t5⟩|⟨q0,q8,o2,o4,t5⟩
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k0 1 q0 q3)
     ·rcases h.vCases with q1|⟨q1,y4,y9,o0,w0,m2⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·rcases splitGap53 h.modT (by decide) (23) with y1|y1
        ·rcases step53 r (42) with y5|y5
         ·exact False.elim (FQ.f6 _k5 1 u3 u4 u9 hg ie lm y5)
         ·rcases h.uCases with y8|⟨y8,w4,w8,m8,m3⟩
          ·rcases splitGap53 h.modT (by decide) (22) with o5|o5
           ·rcases step53 p (66) with o7|o7
            ·rcases step53 k (53) with o8|o8
             ·exact FQ.g17 _k15 24 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y5 y8 o5 o8
             ·exact False.elim (FQ.f10 _k9 0 u2 u7 un high.eq y0 wax0 q9 q7 o5 o7 o8)
            ·rcases step53 k (53) with o8|o8
             ·exact FQ.g17 _k15 25 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y5 y8 o7 o8
             ·exact FQ.g17 _k15 26 u5 u7 u9 k4 k3 y0 wax1 wax2 q4 y3 q9 q1 q7 y5 y8 o5 o8
           ·rcases step53 a (0) with o7|o7
            ·exact FQ.g17 _k15 27 u5 u7 k4 k3 high.eq y0 wax1 wax2 q4 y3 q9 q1 q7 y1 y5 y8 o7
            ·rcases step53 b (0) with o8|o8
             ·exact FQ.g17 _k15 28 u5 u2 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y8 o7 o8
             ·exact FQ.g17 _k15 29 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y5 y8 o8
          ·exact False.elim (FQ.f6 _k5 2 u2 u3 u4 hg lm q7 w8)
        ·rcases step53 p (27) with y5|y5
         ·rcases step53 r (42) with y8|y8
          ·exact False.elim (FQ.f6 _k5 1 u3 u4 u9 hg ie lm y8)
          ·rcases h.uCases with o5|⟨o5,x2,m9,x3,x4⟩
           ·rcases step53 b (0) with o7|o7
            ·rcases step53 i (0) with o8|o8
             ·exact False.elim (FQ.f8 _k7 5 x9 high.eq high.w5 y0 wax0 q7 y5 y8 o8)
             ·rcases step53 T (99) with t0|t0
              ·rcases step53 p (15) with t1|t1
               ·exact False.elim (FQ.f11 _k10 0 u3 un ie lm high.eq y0 wax0 q9 q7 y8 t0 t1)
               ·rcases step53 k (52) with w6|w6
                ·exact False.elim (FQ.f8 _k7 6 u3 u4 ie lm high.eq y0 wax0 w6)
                ·exact False.elim (FQ.f10 _k9 1 u2 un high.eq y0 wax0 q9 q7 y5 o8 t0 w6)
              ·rcases step53 k (52) with t1|t1
               ·exact False.elim (FQ.f8 _k7 6 u3 u4 ie lm high.eq y0 wax0 t1)
               ·exact FQ.g17 _k15 30 u5 k3 x9 ie high.eq y0 wax0 wax1 wax2 y3 q9 q1 y8 o5 o7 o8 t1
            ·rcases step53 T (99) with o8|o8
             ·rcases step53 p (15) with t0|t0
              ·exact False.elim (FQ.f11 _k10 0 u3 un ie lm high.eq y0 wax0 q9 q7 y8 o8 t0)
              ·rcases step53 k (52) with t1|t1
               ·exact False.elim (FQ.f8 _k7 6 u3 u4 ie lm high.eq y0 wax0 t1)
               ·exact False.elim (FQ.f11 _k10 1 u2 k4 un high.eq y0 wax0 q9 q7 y5 o7 o8 t1)
             ·rcases step53 k (52) with t0|t0
              ·exact False.elim (FQ.f8 _k7 6 u3 u4 ie lm high.eq y0 wax0 t0)
              ·exact FQ.g17 _k15 31 u5 k4 k3 x9 high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y8 o5 o7 t0
           ·exact False.elim (FQ.f6 _k5 2 u2 u3 u4 hg lm q7 m9)
         ·rcases step53 w (85) with y8|y8
          ·exact FQ.g17 _k16 0 u5 u2 u7 u9 k4 k3 x9 av hg high.eq wax0 wax1 wax2 y3 q1 y1 y8
          ·rcases h.uCases with o5|⟨o5,x2,m9,x3,x4⟩
           ·rcases step53 k (52) with o7|o7
            ·exact False.elim (FQ.f8 _k7 6 u3 u4 ie lm high.eq y0 wax0 o7)
            ·rcases step53 T (96) with o8|o8
             ·rcases step53 b (0) with t0|t0
              ·rcases step53 i (0) with t1|t1
               ·exact False.elim (FQ.f6 _k5 3 u2 lm high.eq y0 q7 y8 t1)
               ·exact FQ.g17 _k16 1 u5 k3 ie high.eq y0 wax1 wax2 q4 y3 q9 q1 y8 o5 o7 o8 t0 t1
              ·exact FQ.g17 _k16 2 u5 k4 k3 ie high.eq y0 wax1 wax2 q4 y3 q9 q1 y8 o5 o7 o8 t0
             ·rcases step53 b (0) with t0|t0
              ·rcases step53 i (0) with t1|t1
               ·exact False.elim (FQ.f6 _k5 3 u2 lm high.eq y0 q7 y8 t1)
               ·exact FQ.g17 _k16 3 u5 k3 ie high.eq y0 wax1 wax2 q4 y3 q9 q1 y5 y8 o5 o7 t0 t1
              ·exact FQ.g17 _k16 4 u5 k4 k3 ie high.eq y0 wax1 wax2 q4 y3 q9 q1 y5 y8 o5 o7 t0
           ·exact False.elim (FQ.f6 _k5 2 u2 u3 u4 hg lm q7 m9)
       ·rcases h.uCases with y1|⟨y1,t2,w7,m0,m1⟩
        ·rcases step53 p (48) with y5|y5
         ·rcases step53 T (84) with y8|y8
          ·rcases step53 k (53) with o5|o5
           ·exact False.elim (FQ.f11 _k10 2 u3 un ie lm high.eq high.w5 y0 wax0 q9 y5 y8 o5)
           ·exact FQ.g17 _k16 5 u5 k4 k3 x9 ie high.eq y0 wax0 wax1 wax2 y3 q9 q1 y1 y5 y8 o5
          ·rcases step53 k (53) with o5|o5
           ·exact FQ.g17 _k16 6 u5 u3 k4 k3 x9 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q7 y1 o5
           ·exact FQ.g17 _k16 7 u5 k4 k3 x9 ie high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y5 o5
         ·rcases step53 k (53) with y8|y8
          ·exact FQ.g17 _k16 8 u5 u3 k4 k3 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q7 y1 y5 y8
          ·exact FQ.g17 _k16 9 u5 u1 u7 k4 k3 x9 high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y8
        ·rcases step53 k (53) with y5|y5
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y8|y8
          ·exact False.elim (FQ.f9 _k8 0 u3 ay ie lm high.eq y0 wax0 q7 y5 y8)
          ·rcases step53 r (44) with o5|o5
           ·exact False.elim (FQ.f7 _k6 0 u3 ya hg ie lm q7 y8 o5)
           ·exact FQ.g17 _k16 10 u5 k4 k3 x9 um ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q1 y5 o5
         ·exact FQ.g17 _k16 11 u5 u1 u7 k4 k3 x9 um high.eq y0 wax0 wax1 wax2 y3 q9 q1 w7 y5
      ·exact False.elim (FQ.f1 _k0 1 q0 w0)
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exact False.elim (FQ.f6 _k5 4 u2 u3 u4 u9 hg lm q3)
     ·rcases step53 r (42) with q1|q1
      ·exact False.elim (FQ.f5 _k4 0 u9 hg high.eq q8 q3 q1)
      ·rcases h.vCases with q7|⟨q7,o9,t8,w1,m4,m5⟩
       ·rcases step53 p (185) with y1|y1
        ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
         ·rcases step53 p (158) with y8|y8
          ·exact False.elim (FQ.f9 _k8 1 u2 u3 u4 high.eq y0 wax0 q8 o4 y5 y8)
          ·rcases step53 k (53) with o5|o5
           ·exact FQ.g17 _k16 12 u5 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 o2 q1 q7 y5 y8 o5
           ·exact FQ.g17 _k16 13 u5 u2 u9 k4 k3 ut y0 wax1 wax2 q4 y3 q0 o4 q7 y1 y5 o5
         ·exact FQ.g17 _k16 14 u5 u1 u7 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4 q7 y5
        ·rcases splitGap53 h.q.hp (by decide) (21) with y5|y5
         ·exact FQ.g17 _k16 15 u5 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 o2 o4 q1 q7 y1 y5
         ·exact FQ.g17 _k16 16 u5 u1 u7 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 q8 q7 y1 y5
       ·exact FQ.g17 _k16 17 u5 u2 u7 k4 k3 x7 high.eq high.w2 y0 wax0 wax1 wax2 y3 o4 q7 o9 m5
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·rcases step53 b (0) with q1|q1
      ·rcases step53 i (0) with q7|q7
       ·rcases step53 k (53) with y1|y1
        ·exact False.elim (FQ.f8 _k7 7 lm high.eq y0 wax0 q8 q3 q7 y1)
        ·exact FQ.g17 _k16 18 u5 u2 u7 u9 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 o4 q3 q1 y1
       ·exact False.elim (FQ.f3 _k2 18 u2 q8 q3 q7)
      ·exact False.elim (FQ.f4 _k3 0 u2 k4 q8 q3 q1)
     ·exact False.elim (FQ.f6 _k5 5 u2 u7 high.w2 o2 q3 q9)
    ·exact FQ.g17 _k16 19 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
    ·exact FQ.g17 _k16 19 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 1 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       rcases h.vCases with q1|⟨q1,y4,y9,o0,w0,m2⟩
       ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
        ·rcases splitGap53 h.modT (by decide) (55) with y1|y1
         ·exact FQ.g17 _k16 20 u5 u6 u9 k4 k3 av lm high.eq high.w2 y0 wax0 y7 q8 q9 q1 q7 y1
         ·exact FQ.g17 _k16 21 u5 u6 k4 k3 x9 av ie lm high.eq high.w2 y0 wax0 y7 q8 q9 q1 y1
        ·exact FQ.g17 _k16 22 u5 u6 u1 k4 k3 x9 av ie lm high.eq y0 wax0 y7 q8 q9 q1 q7
       ·exact False.elim (FQ.f1 _k0 1 q4 w0)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 23 u5 u6 u3 k4 k3 ut lm high.eq high.w2 y0 wax0 y7 q4 q5 y3 o3 q8
     ·rcases h.vCases with q0|⟨q0,q8,o2,o4,t5,w9⟩
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k16 24 u5 u6 u2 u9 k4 k3 ut lm high.eq y0 wax0 y7 q4 q5 o3 q0 q9
      ·exact False.elim (FQ.f6 _k5 5 u2 u7 high.w2 y3 q0 q8)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 25 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 25 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
    ·rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k0 1 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k16 26 u5 u6 u7 k4 k3 x9 uv av ie lm high.eq high.w2 y0 wax1 ge8 q8 q9
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 27 u5 u6 u3 k4 k3 ut lm high.eq high.w2 y0 wax1 ge8 q4 q5 y3 o3 q8
     ·rcases h.vCases with q0|⟨q0,q8,o2,o4,t5,w9⟩
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k16 28 u5 u6 u2 u9 k4 k3 ut lm high.eq y0 wax1 ge8 q4 q5 o3 q0 q9
      ·exact False.elim (FQ.f6 _k5 5 u2 u7 high.w2 y3 q0 q8)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 29 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k16 29 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,q5⟩|q4
   ·exact FQ.g17 _k16 30 u6 u1 u7 u3 k5 k6 k3 u0 x7 av la high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k16 31 u1 u7 u3 k5 k6 k3 u0 x7 av la high.eq y0 o6 y y2 q4 q5
   ·rcases h.vCases with q0|⟨q0,q8,o2,o4,t5,w9⟩
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6,t6⟩|⟨q3,q9,o1,y6,t6⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k0 1 q3 q1)
      ·exact FQ.g17 _k17 0 u6 u1 k4 k3 x9 av ie lm high.eq high.w2 y0 o6 y y2 q4 q0 y4
     ·exact FQ.g17 _k17 1 u6 u3 k4 k3 ut lm high.eq high.w2 y0 o6 y y2 q4 q3 q9 o1 y6
     ·exact FQ.g17 _k17 2 u6 u2 u9 k4 k3 ut lm high.eq y0 o6 y y2 q4 q0 q3 q9 y6
     ·exact FQ.g17 _k17 3 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q3 q9 y6
     ·exact FQ.g17 _k17 3 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q3 q9 y6
    ·rcases h.mains60 high with ⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6,t6⟩|⟨q3,q9,o1,y6,t6⟩
     ·exact False.elim (FQ.f1 _k0 0 t5 q3)
     ·exact FQ.g17 _k17 4 u6 u2 u7 k4 k3 x7 high.eq high.w2 y0 o6 y y2 q4 q0 q8 w9 y6
     ·exact False.elim (FQ.f6 _k5 6 u2 u7 high.w2 q0 q8 o1)
     ·exact False.elim (FQ.f6 _k5 7 ie high.w2 q0 q8 q9)
     ·exact False.elim (FQ.f6 _k5 7 ie high.w2 q0 q8 q9)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,q5,y3⟩|q4
   ·exact FQ.g17 _k17 5 u6 u1 u7 u3 k5 k6 k3 u0 x7 av la high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k17 6 u1 u7 k6 k3 u0 x7 un av lm la high.w2 y0 o6 y y2 q4 q5
   ·exact FQ.g17 _k17 7 u6 u4 k4 k3 x7 x9 un av ie lm high.eq high.w2 y0 o6 y y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k17 8 u6 u7 u3 k5 k6 k3 u0 x7 av lm la high.eq high.w2 y0 o6 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
section
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F786_1
open ProximityPrize.SubmissionBinaryLower.FQ.S
def ji:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def jj:=m 4 (a (s v3 v4) v7)
def jk:=s (m 8 v3) (m 4 v7)
def jl:=s (s (s (m 5 (a (a jk v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def jm:=a (a (a (a (a (a (a (m 3264407450 (s v0 v1)) (m 3041771291 v1)) (m (-3395532573) v2)) (m 620604365 v3)) (m 2149338882 (s v4 v5))) (m (-2769942847) v6)) (m (-558414711) (s v7 v5))) (m 136794605 v8)
def jn:=s (a (m 5 (a (a jk v16) v6)) (m 15 v6)) (m 42 v0)
def jo:=m 4 (a (s v0 v1) v2)
def jp:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def jq:=a (a ji (k 21)) (m 15 v15)
def jr:=a (a ji (k 31)) (m 15 v15)
def js:=m 2 (k 64)
def jt:=m 6 (k 64)
def ju:=s (a (m 3 v6) v2) (m 2 v0)
def jv:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def jw:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def jx:=m 4 (a (s v4 v7) v5)
def jy:=s (s jk (k 34)) (m 31 v0)
def jz:=m 2 (k 21)
def jA:=m (-2) (k 64)
def jB:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def jC:=m 3 (k 64)
def jD:=s (m 4 v11) (m 2 (a v4 v0))
def jE:=m 5 (k 64)
def jF:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def jG:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def jH:=m 2 v11
def jI:=m 5 (a (a jk v16) v6)
def jJ:=s v10 (m 2 v5)
def jK:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def jL:=m (-6) (k 64)
def jM:=m (-3) (k 64)
def jN:=s v16 v17
def jO:=s v4 v6
def jP:=m 2 (a (k 21) z1)
def fu:=L v0 z0
def fv:=L (k 2) v0
def hi:=L js v0
def hE:=E v0 (k 64)
def ei:=L (k 64) v0
def fp:=L (m 4 v0) v1
def iL:=L v1 (k 64)
def iU:=L v1 js
def j3:=L v1 jC
def f:=L z0 v0
def gk:=L (m 4 (a (k 23) z1)) (s v1 (m 2 v0))
def e0:=L v1 z0
def gE:=L (a (s v0 (m 2 v1)) z1) v2
def gO:=L v2 (s v0 (m 2 v1))
def cR:=L jo z0
def db:=E jo js
def dc:=L jC jo
def eV:=E jo (k 64)
def fG:=L js jo
def e2:=L jo (k 64)
def f0:=L jE jo
def f3:=L (m 7 (k 64)) jo
def hk:=E v1 (s (a (m 2 v0) v2) v3)
def ho:=E (m 4 (a (s v4 v3) v1)) jt
def hr:=L (k 3) v2
def hs:=L (a (k 53) z1) v4
def hv:=L v3 (k 44)
def ck:=L v0 z1
def V:=L z0 v1
def dh:=L (a v2 v1) z1
def hF:=L (n v2) v3
def hJ:=L (s v4 v0) (m 2 (k 63))
def hN:=L (a (n (k 646)) z1) v5
def hS:=L (m 4 (a (s v3 v4) v5)) (m 64 (n (k 49)))
def dj:=L (a v1 v0) z1
def h:=L z0 v2
def dJ:=L (k 64) v3
def ia:=L (a v1 v0) v4
def ih:=G (m 2 (s (m 3 v5) (m 2 v3))) (a (m 3 (s v2 v1)) v4)
def ip:=L v5 (k 42)
def it:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v5 v2)) v0)
def iu:=L (s v4 v0) jz
def iv:=L (k 3) v5
def iw:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def ix:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def iy:=E v4 z1
def gd:=E v5 z1
def iz:=G (m 2 (s (m 3 v0) (m 2 v1))) (a (m 3 (s v2 v3)) v4)
def iA:=E v5 (s (a (m 2 v1) v2) v0)
def iB:=E v1 (k 64)
def iC:=E (m 4 (a (s v6 v0) v5)) jt
def iD:=L (s v0 v4) jz
def iE:=L (a (k 42) z1) v0
def iF:=L v3 z0
def gf:=L v6 (k 53)
def iG:=L (s v1 v2) v1
def iH:=L (a v4 v0) v5
def iI:=G (m 2 (s (m 3 v6) (m 2 v3))) (a (m 3 (s v1 v4)) v5)
def iJ:=L jP (s v6 v5)
def iK:=L (m 2 (a z1 z1)) (s v1 v2)
def iM:=L v6 (k 44)
def iN:=G (m 2 (s (m 3 v4) (m 2 v3))) (a (m 3 (s v2 v1)) v5)
def iO:=E v6 (s (a (m 2 v3) v2) v4)
def iP:=L z0 (s (a (s (m 2 v4) v6) v5) v2)
def iQ:=L v4 (k 42)
def iR:=L (a v1 v2) z1
def iS:=E v4 (s (a (m 2 v3) v5) v6)
def iT:=L v4 (s (a (m 2 v6) v1) (m 4 v2))
def gg:=L (s v6 v0) jz
def ej:=E v2 z1
def d3:=L z0 v3
def gh:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def iV:=L (s (m 2 v5) (m 2 v2)) v6
def iW:=L v5 (a v7 v2)
def iX:=L jC jx
def iY:=L (a (a (s (m 8 v4) (m 4 v5)) v6) v0) (s (a (k 34) (m 31 v2)) z1)
def iZ:=L (n v2) v4
def j0:=L (a (a (s (s (s (m 8 v4) (m 4 v5)) (k 34)) (m 31 v2)) v3) v0) v6
def j1:=L (s v7 v0) (m 2 (k 63))
def j2:=L v6 (k 2509)
def j4:=L jx (m 64 (n (k 49)))
def fq:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def ek:=L (k 64) v6
def gi:=L (a v7 z1) v5
def fr:=E v5 (s (a (m 2 v6) v2) v7)
def j5:=E jx (m 0 (k 64))
def j6:=E jx (m 1 (k 64))
def j7:=E jx jE
def j8:=L v7 (k 44)
def j9:=L (a (a (s (s (s (m 8 v0) (m 4 v1)) (k 34)) (m 31 v2)) v3) v4) v5
def ja:=E v1 (s (a (m 2 v6) v3) v7)
def jb:=L (m 5 v1) (a (a (s (a (m 4 v6) (m 4 v7)) (m 2 v4)) (m 5 v2)) (k 2))
def gj:=E v6 (k 64)
def jc:=E (m 4 (a (s v0 v7) v1)) jt
def jd:=L (s v7 v4) jz
def je:=L (a (k 42) z1) v7
def jf:=L v5 (k 30)
def bp:=L v2 z0
def jg:=L (a v1 v0) v2
def jh:=G (m 2 (s (m 3 v3) (m 2 v4))) (a (m 3 (s v5 v1)) v2)
def gl:=E v6 (s (a (m 2 v4) v5) v3)
def fw:=E v4 (k 64)
def gm:=E (m 4 (a (s v7 v3) v6)) jt
def gn:=L v7 (k 52)
def go:=G (m 2 (s (m 3 v1) (m 2 v2))) (a (m 3 (s v3 v4)) v0)
def gp:=E v5 (s (a (m 2 v2) v3) v1)
def gq:=E v2 (k 64)
def gr:=E (m 4 (a (s v6 v1) v5)) jt
def gs:=L (k 2) (s (a (m 3 v0) v7) (m 2 v4))
def gu:=L v7 z0
def gv:=E v5 (s (a (m 2 v6) v7) v8)
def gw:=E (m 4 (a (s v4 v8) v5)) jE
def gx:=L (s v8 v0) (m 2 (k 22))
def fx:=L (k 3) v7
def gy:=L (a (s (m 4 v0) (m 3 v2)) v1) (s (m 2 v3) v4)
def gz:=L (k 64) v5
def gA:=L (a v2 v0) v6
def gB:=E v4 (s (a (m 2 v5) v7) v8)
def gC:=E (m 4 (a (s v3 v8) v4)) jE
def gD:=L (m 2 (a (k 22) z1)) (s v8 v6)
def gF:=L v8 (k 46)
def gG:=L v1 (a z1 (s v1 v2))
def gH:=L (a v3 v0) v4
def gI:=G (m 2 (s (m 3 v5) (m 2 v6))) (a (m 3 (s v1 v3)) v4)
def gJ:=E v7 (s (a (m 2 v6) v1) v5)
def gK:=E (m 4 (a (s v8 v5) v7)) jt
def gL:=L jP (s v5 v4)
def fy:=L v8 (k 53)
def gM:=L (s v1 v2) (m 2 z1)
def gN:=E v3 (s (a (m 2 v4) v5) v6)
def gP:=E (m 4 (a (s v7 v6) v3)) jt
def gQ:=L z0 (s (a (s (m 2 v6) v3) v0) v5)
def gR:=L (s (s (s (s (a (m 5 (a (a (s (m 8 v7) (m 4 v3)) v5) v0)) (m 15 v0)) (m 42 v2)) (k 31)) (m 15 v5)) (m 20 (s (a (a (s (m 2 v6) v3) z1) v0) v5))) (m 2 v8)
def gS:=L v8 (k 158)
def gT:=E v2 (s (a (m 2 v3) v4) v5)
def gU:=E v3 (k 64)
def gV:=E (m 4 (a (s v6 v5) v2)) jt
def gW:=L (s (a (a (s (m 5 (a (a (s (m 8 v6) (m 4 v2)) v4) v0)) (m 4 v7)) (m 10 v1)) (m 48 v8)) (k 28)) v9
def gX:=L (s v5 v0) jz
def gY:=L v9 (k 30)
def gZ:=L (a z0 z1) v8
def h0:=L v7 (k 99)
def h1:=L (a (k 52) z1) v6
def fz:=L (a v2 v0) v3
def fA:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v6 v2)) v3)
def fB:=E v7 (s (a (m 2 v5) v6) v4)
def eT:=E v5 (k 64)
def fC:=E (m 4 (a (s v8 v4) v7)) jt
def fD:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v7)) v6) v3)) (m 4 v9)) (m 10 v1)) (m 48 v2)) (k 28)) v10
def h2:=L (s v4 v3) jz
def bE:=L (a (k 42) z1) v4
def fE:=L v9 (k 99)
def h3:=L v10 (k 15)
def h4:=L v1 v2
def h5:=E v4 (s (a (m 2 v5) v6) v7)
def h6:=E (m 4 (a (s v8 v7) v4)) jt
def h7:=L (s (a (a (s (m 5 (a (a (s (m 8 v8) (m 4 v4)) v6) v0)) (m 4 v9)) (m 10 v3)) (m 48 v2)) (k 28)) v10
def h8:=L (s v7 v0) jz
def h9:=L v10 (k 30)
def eU:=L (a z0 z1) v1
def ha:=L (a (k 52) z1) v8
def hb:=L (m 5 v7) (a (a (s (a (m 4 v5) (m 4 v4)) (m 2 v3)) (m 5 v2)) (k 2))
def hc:=L v10 (k 48)
def hd:=L v9 (k 84)
def r:=T (a (a (a (a (a (a jm (m 61857210 v9)) (m 89500652 v10)) (m 10 v11)) (m 103746096 v12)) (m 63910795 v13)) (m 20876953 v14)) z0
def b:=L z0 v8
def e1:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def c:=L v1 v0
def z:=L z0 v11
def M:=L z0 v9
def A:=L z0 v10
def bw:=L z0 v5
def cS:=L (a v6 v5) (a v4 v0)
def bc:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def W:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fF:=E (a (s v3 v4) v7) z0
def d:=L z0 v12
def b1:=L z0 v13
def he:=L z0 v14
def b4:=L (k 64) v11
def bL:=L (m 0 (k 64)) v14
def x:=L (n (k 64)) v12
def g:=L (m 2 v5) v10
def be:=L (a v2 v5) z1
def cT:=L v5 (a v3 v0)
def bt:=L (a (a v6 v0) v2) z1
def eW:=L (m 2 v2) (a v3 v0)
def eX:=L z0 (a (a v3 v7) v0)
def fH:=L jj (n (k 64))
def eY:=L (m 3 jj) v13
def hf:=L jA v14
def hg:=L jj jA
def hh:=L (a jL (m 1 jj)) v14
def i:=L z0 v6
def bl:=L (a v0 v2) z1
def eZ:=L (s (m 2 v7) (m 2 v0)) v15
def y:=E jj (k 64)
def N:=L (m (-4) (k 64)) v13
def D:=L jM v14
def w:=L v10 z0
def fI:=L (a (a jk v15) v6) (s (a (k 34) (m 31 v0)) z1)
def cs:=L v6 z1
def bo:=L v15 (a (a (m 2 v4) v0) z1)
def dw:=L (s (a (s (m 5 (a (a jk v15) v6)) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def f1:=L v3 (s v15 (m 2 v7))
def b0:=L z0 v4
def dd:=L (a v4 (m 2 v7)) (m 2 v15)
def f2:=L (s jl (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def bM:=L v15 z1
def fJ:=L z0 (a jq jK)
def f4:=L z0 (a jq jF)
def f5:=L z0 (a jq jG)
def hj:=L z0 (a jq jB)
def fK:=L z0 (a (m 6 jq) jv)
def fL:=L z0 (a (m 12 jq) jw)
def f6:=L v7 (a v4 v0)
def cf:=L (s jl (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def dx:=L z0 (a jr jK)
def dy:=L v6 z0
def dz:=L z0 (a jr jG)
def dA:=L z0 (a jr jB)
def dB:=L z0 (a (m 6 jr) jv)
def dC:=L z0 (a (m 12 jr) jw)
def dD:=L v15 (m 2 v4)
def ct:=L v6 v4
def f7:=L (s jl (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def cU:=L (s jl (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def hl:=L z0 (a jr jF)
def hm:=L z0 v7
def hn:=E v15 z1
def bm:=L v5 z0
def hp:=E v6 z0
def hq:=L (k 2) v4
def dE:=L v7 (n z1)
def f8:=L z0 v15
def cV:=L (s jl (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def e3:=L (a (a jy v15) v6) v9
def f9:=L (a v2 (m 3 v5)) v15
def e4:=L (s (a (a (s (m 5 (a (a jk v15) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fa:=L (s (m 5 jy) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def cK:=E jj js
def cW:=L (m (-8) (k 64)) v13
def bF:=L jL v14
def fb:=L jC jj
def fM:=L (m (-12) (k 64)) v13
def e:=T (a (a (a (a (a (a (a (a jm (m 4360866938 v6)) (m 61857210 v9)) (m 89500652 v10)) (m (-1115443056) v11)) (m 10 v12)) (m 103746096 v13)) (m 63910795 v14)) (m 20876953 v15)) z0
def B:=L (n (k 64)) v13
def cu:=L (n v0) v3
def br:=L (s v11 (k 64)) v8
def I:=L (a v0 v2) v6
def de:=L (a (s (m 5 jy) (m 40 v4)) (k 66)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def bN:=L (a (m (-12) (k 64)) (m 3 jj)) v14
def bO:=L (s jH v0) v4
def cg:=L (a jL (m 1 jj)) v15
def e5:=L jO (m 2 (k 63))
def fN:=L jj (m 64 (n (k 49)))
def ht:=L v7 (n (k 646))
def e6:=L (m 64 (a (n (k 49)) z1)) jj
def hu:=L (a (k 2509) z1) v9
def fO:=L (m 2 (a (k 63) z1)) jO
def U:=E v11 (k 64)
def b2:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def bP:=L v5 z1
def hw:=L z0 jj
def b9:=L jL v15
def bQ:=L (m (-12) (k 64)) v14
def cL:=L js v11
def cv:=E v8 v11
def df:=E v11 jC
def dg:=L jH (m 3 v8)
def fc:=L (m 4 (k 64)) v11
def e7:=L (m 4 (k 64)) v8
def e8:=L v11 v4
def e9:=L (a (k 64) v6) v4
def hx:=L js jj
def fP:=L (s (m 3 jj) (m 15 (k 64))) v14
def bG:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def hy:=L (m 4 (k 64)) v13
def ea:=L (m 9 (k 64)) v14
def fQ:=L jt v15
def dF:=E jj jC
def cX:=L (m (-4) (k 64)) v15
def fR:=L (a (k 57) z1) v4
def hz:=L v3 (k 35)
def hA:=L (a (k 35) z1) v3
def fd:=E jj jE
def cY:=L (m 0 (k 64)) v15
def fS:=L (m 2 (a (k 22) z1)) jO
def eb:=L z1 v5
def fT:=L (k 2) v10
def hB:=L (a (k 46) z1) v4
def bd:=L (a (a jy v16) v6) v9
def b3:=L (a v2 (m 3 v5)) v16
def cZ:=E v11 js
def b6:=L z0 v16
def hC:=L (a (s jI (m 18 v10)) (m 10 v5)) v9
def fU:=L jj z0
def di:=L (a jH v16) (a v7 v4)
def fe:=L v7 v4
def hD:=L jE jj
def b8:=L (m (-4) (k 64)) v14
def cw:=L (m 7 (k 64)) jj
def fV:=L (m (-5) (k 64)) v14
def dG:=L jD v16
def hG:=L v16 (k 64)
def ec:=L js v13
def fW:=L js v14
def hH:=L v16 js
def fX:=L v16 (s (m 4 v11) (k 64))
def hI:=L (a v4 z1) v7
def J:=E v7 (s (a jH v16) v4)
def hK:=L (m (-9) (k 64)) v14
def hL:=L v4 (k 57)
def fY:=E v16 z1
def fZ:=L (k 3) v16
def hM:=E jj (m 4 (k 64))
def ch:=L jA v15
def bu:=G (m 2 (s (m 3 v4) jH)) (a (m 3 (s v16 v0)) v6)
def ba:=E jj jt
def bb:=L jM v15
def bq:=L (s (a (a (s jI (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def bR:=L jO jz
def g0:=L jJ (m 4 (k 22))
def hO:=L v9 (k 66)
def hP:=L (a (k 66) z1) v9
def dH:=L v3 (k 53)
def cl:=L (a (k 53) z1) v3
def g1:=L jJ (m 4 (k 23))
def hQ:=L v16 z0
def hR:=L (a z0 z1) v16
def g2:=L (a z0 z1) v0
def g3:=L (a (k 52) z1) v3
def ff:=L (m 4 (a (k 23) z1)) jJ
def g4:=L (a (k 30) z1) v9
def d0:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g5:=L v9 (k 48)
def hT:=L v10 (k 84)
def bX:=L jP jO
def hU:=L (a (k 48) z1) v9
def fg:=L (a (k 44) z1) v4
def g6:=L jO (m 2 (k 22))
def g7:=L ju jp
def hV:=L (a (k 158) z1) v9
def d1:=L (s (s (s jn (k 31)) (m 15 v16)) (m 20 jp)) (m 2 v9)
def hW:=L v16 z1
def dI:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def hX:=L (s (s (s jn (k 21)) (m 15 v16)) (m 20 jp)) (m 2 v9)
def g8:=L jp ju
def hY:=L (s (s (s jn (k 21)) (m 15 v16)) (m 20 ju)) (m 2 v9)
def ed:=L (s (s (s jn (k 31)) (m 15 v16)) (m 20 ju)) (m 2 v9)
def ee:=L jp z0
def ef:=L (s (s (a jI (m 35 v6)) (k 25)) (m 21 v0)) v9
def bY:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def cx:=L (m (-8) (k 64)) v14
def hZ:=L jJ (m 4 (k 55))
def i0:=L v3 (k 69)
def i1:=E jj (m 7 (k 64))
def i2:=L (a (k 69) z1) v3
def fh:=L (k 2) ju
def eg:=L (m 8 (k 64)) jj
def i3:=L jj (m 9 (k 64))
def i4:=E jj (m 10 (k 64))
def eh:=L (m 11 (k 64)) jj
def i5:=L jj (m 15 (k 64))
def i6:=L (m 17 (k 64)) jj
def d2:=L (m 4 (s (s (a v16 jH) v7) v4)) v17
def i7:=L v17 (k 64)
def i8:=L v17 js
def i9:=L v17 jC
def fi:=L (m 2 v5) (a v4 v0)
def g9:=L (m 2 v2) v4
def dK:=L (s v17 (k 64)) v13
def ib:=L (s v16 (k 64)) v13
def ga:=L (a jA (m 2 v16)) v15
def fj:=L (a jM (m 3 v17)) v14
def fk:=L jD v17
def ic:=L (m 4 v11) v13
def ie:=L z0 jN
def fl:=L jN v16
def ig:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def ii:=L v16 (a z1 jN)
def ij:=L jN (m 2 z0)
def gb:=L (m 2 (a z0 z1)) jN
def ik:=L v10 (k 91)
def il:=L (a (k 91) z1) v10
def fm:=L (a jA (m 2 v17)) v15
def fo:=L (a jM (m 3 v18)) v14
def gc:=L (m 4 (s (s (a v16 jH) v7) v4)) v18
def im:=L jD v18
def io:=L (s v18 (k 64)) v13
def iq:=L (a jA (m 2 v18)) v15
def ir:=L (m 4 v11) v18
def j:Int:=547178420
def l:Int:=255643180
def o:Int:=414984384
def q:Int:=83507812
def t:Int:=890544636
def b5:Int:=3181848342
def b7:=-1857748565
def bf:Int:=120
def bg:Int:=1237144200
def bh:Int:=1244953152
def bi:Int:=250523436
def bj:Int:=2823845734
def bk:Int:=766929540
def bn:Int:=123714420
def bs:Int:=247428840
def bv:Int:=1641535260
def bx:Int:=1456429380
def bz:Int:=2671633908
def bA:Int:=742286520
def bB:Int:=358002608
def bC:Int:=13582130292
def bD:Int:=371143260
def bH:Int:=1278215900
def bI:Int:=1790013040
def bJ:Int:=31818481820
def bK:Int:=417539060
def bS:Int:=17900601124
def bT:Int:=2074921920
def bU:Int:=23807166356
def bV:Int:=2735892100
def bW:Int:=89500652
def bZ:Int:=10606161140
def ca:Int:=13201005216
def cb:Int:=4716076304
def cc:Int:=5878906848
def cd:Int:=5951791589
def ce:Int:=9545545026
def ci:Int:=1074007824
def cj:Int:=157928188
def cm:Int:=11343126112
def cn:Int:=125261718
def co:Int:=15795849292
def cp:Int:=496225057
def cq:Int:=6363696684
def cr:Int:=9664653104
def cy:Int:=1094356840
def cz:Int:=1415119884
def cA:Int:=167015624
def cB:Int:=1781089272
def cC:Int:=236464581
def cD:Int:=383464770
def cE:Int:=511286360
def cF:Int:=537003912
def cG:Int:=622476576
def cH:Int:=829968768
def cI:Int:=8427508904
def cJ:Int:=8471537202
def cM:Int:=2044442396
def cN:Int:=3889408284
def cO:Int:=4794902821
def cP:Int:=5468690164
def cQ:Int:=605431448
def d4:Int:=1861813095
def d5:Int:=25305471592
def d6:Int:=4461772224
def d7:Int:=5152833788
def d8:Int:=6971079524
def d9:Int:=820767630
def da:Int:=82476280
def dk:=-23807166356
def dl:Int:=10964259
def dm:Int:=11375822232
def dn:Int:=11981253680
def dp:Int:=12138941504
def dq:Int:=19091089092
def dr:Int:=2693573580
def ds:Int:=2790996568
def dt:Int:=3834647700
def du:Int:=525996141
def dv:Int:=7685222384
def dL:=-1641535260
def dM:=-3715497130
def dN:Int:=1252617180
def dO:Int:=14152077836
def dP:Int:=179001304
def dQ:Int:=20308583224
def dR:Int:=268501956
def dS:Int:=273589210
def dT:Int:=28041363692
def dU:Int:=3711432600
def dV:Int:=41753906
def dW:Int:=4729316896
def dX:Int:=5647691468
def dY:Int:=6224765760
def dZ:Int:=7190364704
def el:=-1831467261
def em:Int:=1012488297
def en:Int:=10154291612
def eo:Int:=103746096
def ep:Int:=11567342632
def er:Int:=11668224852
def es:Int:=127821590
def et:Int:=136794605
def eu:Int:=1395498284
def ev:Int:=16650807768
def ew:Int:=1753320470
def ey:Int:=1855716300
def ez:Int:=189499974
def eA:Int:=207492192
def eB:Int:=24043669484
def eC:Int:=26103479072
def eD:Int:=29157055172
def eE:Int:=361076277
def eF:Int:=413911048
def eG:Int:=473784564
def eH:Int:=5573245695
def eI:Int:=5672635120
def eJ:Int:=57397198644
def eK:Int:=6206043650
def eL:Int:=6363696364
def eM:Int:=6791065146
def eN:Int:=70353644964
def eO:Int:=7076038918
def eP:Int:=9284678295
def eQ:Int:=9545544546
def eR:Int:=9589805642
def eS:Int:=9677893696
def fs:=-2735892100
def ft:=-3861530441
@[reducible] def c0:List FQ.C:=[p [fu,fv] [1,1],p [fv,fu] [1,1],p [hi,hE] [1,1]]
@[reducible] def c1:List FQ.C:=[p [ei,fp,iL] [4,1,1],p [ei,fp,iU] [4,1,1],p [ei,fp,j3] [4,1,1],p [f,gk,e0] [2,1,1]]
@[reducible] def c2:List FQ.C:=[p [gE,gO] [1,1],p [cR,db] [1,-1],p [cR,dc] [1,1],p [eV,cR] [-1,1],p [eV,db] [1,-1],p [eV,dc] [1,1],p [fG,e2] [1,1],p [fG,cR] [1,1],p [db,dc] [1,1],p [dc,cR] [1,1],p [dc,e2] [1,1],p [dc,db] [1,1],p [f0,cR] [1,1],p [f0,e2] [1,1],p [f0,db] [1,1],p [f3,cR] [1,1],p [f3,e2] [1,1],p [f3,db] [1,1]]
@[reducible] def c3:List FQ.C:=[p [ei,hk,ho,hr,hs,hv] [8,-4,1,4,4,8]]
@[reducible] def c4:List FQ.C:=[p [ck,V,dh,hF,hJ,hN,hS] [4,4,4,4,4,4,1],p [f,dj,h,dJ,ia,ih,ip] [3,2,3,4,1,1,6],p [ck,V,dh,dJ,it,iu,iv] [5,3,3,4,1,6,3],p [ck,V,iw,ix,iy,gd] [2,1,1,1,-3,1]]
@[reducible] def c5:List FQ.C:=[p [iz,iA,iB,iC,iD,iE,iF,gf] [4,12,8,-3,4,4,12,12],p [f,iG,dJ,iH,iI,iJ,iK,iM] [3,3,4,3,1,2,3,8],p [f,dj,h,dJ,iN,iO,iP,iQ] [3,3,5,6,1,-1,1,9],p [ck,iR,dJ,iS,iT,gg,ej,gd] [3,1,2,-1,1,3,-5,-1]]
@[reducible] def c6:List FQ.C:=[p [f,V,dh,d3,gh,iV,iW,iX,iY] [1,51,43,2,2,1,4,1,1],p [ck,V,dh,d3,iZ,j0,j1,j2,j4] [3,43,43,1,12,1,4,1,1],p [f,dj,h,d3,fq,ek,gi,fr,j5] [14,6,1,2,2,2,5,-1,1],p [f,dj,h,d3,fq,ek,gi,fr,j6] [14,6,1,2,2,2,5,-1,1],p [f,dj,h,d3,fq,ek,fr,j7,j8] [14,6,6,2,2,12,-6,1,10],p [j9,ja,jb,gj,jc,jd,je,jf,bp] [5,5,11,54,-10,27,28,5,210],p [f,dj,jg,jh,gl,fw,gm,gn] [12,8,4,4,12,8,-3,12],p [ck,go,gp,gq,gr,gs,gu,gf] [14,4,12,8,-3,6,6,12]]
@[reducible] def c7:List FQ.C:=[p [ck,V,dh,d3,gh,ek,gv,gw,gx,fx] [10,14,6,2,2,12,-6,1,10,6],p [f,V,gy,gz,gA,gB,gC,gD,fx,gF] [14,2,2,12,6,-6,1,6,6,16],p [f,gG,gH,gI,gJ,gj,gK,gL,fy,gM] [3,1,3,1,4,4,-1,2,4,1],p [ck,V,dh,gN,fw,gP,gQ,gR,gg,gS] [20,42,42,25,50,-10,15,1,5,2]]
@[reducible] def c8:List FQ.C:=[p [ck,V,gT,gU,gV,gW,gX,gY,gZ,h0,h1] [20,40,20,40,15,4,40,4,192,16,220]]
@[reducible] def c9:List FQ.C:=[p [f,V,fz,fA,fB,eT,fC,fD,h2,bE,fE,h3] [21,30,21,55,180,140,-30,3,49,19,12,3],p [ck,h4,d3,h5,eT,h6,h7,h8,h9,eU,fE,ha] [20,192,40,20,40,15,4,40,4,192,16,220],p [f,V,fz,fA,fB,hb,eT,fC,fD,hc,hd,fy] [292,80,292,92,316,80,584,-139,8,8,32,236]]
@[reducible] def c10:List FQ.C:=[p [r,b,f,e1,c,z,M,A,bw,cS,bc,W,fF,d,b1,he] [2,dS,1581151309,160,445272318,20,bn,dP,1037495541,2144353121,1037495381,2358037192,-1241208090,eA,es,dV],p [r,b,f,e1,c,M,A,bw,cS,bc,W,fF,d,b1,b4,bL] [2,dS,1581151309,160,445272318,bn,dP,1037495541,2144353121,1037495381,2358037192,-1241208090,eA,es,20,dV],p [r,b,x,f,c,z,M,g,be,cT,bt,eW,eX,fH,eY,hf] [6,d9,cG,18250625346,1335816954,60,bD,cF,2182794616,6288742586,16619657082,785371870,ce,2073614013,cD,cn],p [r,b,x,f,c,M,g,be,cT,bt,eW,eX,fH,eY,b4,bL] [6,d9,cG,18250625346,1335816954,bD,cF,2182794616,6288742586,16619657082,785371870,ce,2073614013,cD,60,cn],p [r,b,x,f,c,z,M,g,be,cT,bt,eW,eX,eY,hg,hh] [6,d9,cG,18250625346,1335816954,60,bD,cF,2182794616,6288742586,16619657082,785371870,ce,cD,1948352295,cn]]
@[reducible] def c11:List FQ.C:=[p [r,b,x,i,h,bl,c,z,M,g,W,eZ,y,N,D,w,fI] [4,j,o,28636636678,188855459002,129368469846,t,40,bs,b5,36534559724,b5,-6984301049,l,q,bj,b5],p [r,b,x,cs,f,c,z,bo,A,bw,bt,bc,y,N,D,dw,f1] [4,j,o,974667980,1872595944,t,40,cI,bB,cz,5803313724,cN,ft,l,q,da,cr],p [r,b,x,i,h,b0,c,z,g,W,y,N,D,w,dd,f2,bM] [4,j,o,1458457036,7782893956,4218336054,t,40,b5,11919656324,b7,l,q,bj,109642590,bn,bx],p [r,b,x,i,h,b0,c,z,bo,g,bt,W,y,N,D,w,fJ] [4,j,o,8701320496,eS,cz,t,40,bg,b5,bx,dp,b7,l,q,bj,bn],p [r,b,x,h,b0,c,z,bo,A,g,bc,W,y,N,D,f4,f5] [4,j,o,1154547284,2255004820,t,40,dr,266987110,91015498,3090832844,4277505944,b7,l,q,72821469,50892951],p [r,b,x,i,h,bl,b0,c,z,g,W,y,N,D,w,dd,hj] [4,j,o,3533458516,dW,bx,2033691984,t,40,b5,cI,b7,l,q,bj,ey,bn],p [r,b,x,i,h,bl,b0,c,z,bo,g,W,y,N,D,w,fK] [4,j,o,234407316,2255028496,bx,cN,t,40,824762800,b5,dZ,b7,l,q,bj,20619070],p [r,b,x,i,h,bl,b0,c,z,bo,g,W,y,N,D,w,fL] [4,j,o,1059170116,3904554096,bx,cN,t,40,412381400,b5,8015127504,b7,l,q,bj,10309535],p [r,b,x,i,b0,c,z,g,W,f6,y,N,D,w,cf,dx,bM] [8,cy,cH,5665283671,8655957288,cB,80,cq,15946776102,7453966186,dM,cE,cA,dX,dl,cC,dr],p [r,b,x,i,h,bl,b0,c,z,bo,g,W,y,N,D,w,fJ] [4,j,o,7244891116,eS,bx,cz,t,40,bg,b5,dp,b7,l,q,bj,bn],p [r,b,x,h,b0,c,z,g,W,y,N,D,w,cf,dy,dz,bM] [8,cy,cH,720057512,13385248908,cB,80,cq,13942159048,dM,cE,cA,dX,dl,1068625003,cC,dr],p [r,b,x,bl,b0,c,z,bo,g,W,y,N,D,w,dy,f4,f5] [100,13679460500,10374609600,25135592020,108510349580,22263615900,1000,42203747480,79546208550,157208832640,-46443714125,6391079500,2087695300,70596143350,26999637060,563757124,2529103376],p [r,b,x,h,bl,b0,c,z,g,W,y,N,D,w,cf,dy,dA] [4,j,o,1017884296,219285180,5126552484,t,40,b5,dZ,b7,l,q,bj,61857210,487260134,61857210],p [r,b,x,b0,c,z,g,bc,W,y,N,D,w,cf,dy,dB,bM] [52,7113319460,5394796992,82250367386,11577080268,520,38974923740,2389104706,85894742192,-24150731345,3323361340,1085601556,34320889836,ez,7512765076,cC,15143582460],p [r,b,x,h,b0,c,z,g,W,y,N,D,w,cf,dy,dC,bM] [112,15320995760,11619562752,10080805168,177934901472,24935249808,1120,89091753576,195190226672,-52016959820,7158009040,2338218736,79067680552,626428788,17325395852,cC,28251446880],p [r,b,x,i,h,b0,c,z,g,W,y,N,D,w,cf,dD,dx] [8,cy,cH,13119249857,14907932372,3268810128,cB,80,cq,23400742288,dM,cE,cA,dX,dl,dr,cC],p [r,b,x,i,h,c,z,A,bw,bc,W,y,N,D,cf,dD,dz] [8,cy,cH,6929476745,16716261008,cB,80,716005216,3268810128,7998101748,13942159048,dM,cE,cA,dl,dr,cC],p [r,b,x,h,c,z,A,bw,bc,W,f6,y,N,D,cf,dD,dA] [16,2188713680,1659937536,8079260846,3562178544,160,1432010432,15996203496,20725495116,10478395891,17405922205,-7430994260,1022572720,334031248,258393099,657855540,cC],p [r,b,x,i,h,c,z,A,bw,bc,W,y,N,D,cf,dD,dB] [52,7113319460,5394796992,44450437390,103926404932,11577080268,520,4654033904,25976557452,54352307172,85894742192,-24150731345,3323361340,1085601556,ez,15143582460,cC],p [r,b,x,i,h,b0,c,z,g,W,y,N,D,w,dd,dD,dC] [4,j,o,15122136,360028756,3367384294,t,40,b5,d8,b7,l,q,bj,522023990,bx,10309535],p [r,b,x,h,b0,c,z,ct,g,bt,W,y,N,D,w,dd,f7] [4,j,o,dW,1456430980,t,40,577261004,b5,bx,cI,b7,l,q,bj,ey,bn],p [r,b,x,i,h,b0,c,z,g,W,y,N,D,w,cU,dx,bM] [16,2188713680,1659937536,27170461729,30473720284,17311914576,3562178544,160,12727393368,47240054936,-7430994260,1022572720,334031248,11295382936,dl,483893421,5716074930],p [r,b,x,h,b0,c,z,ct,g,W,y,N,D,w,hl,dz,bM] [8,cy,cH,720057512,12590730380,cB,80,794518528,cq,13942159048,dM,cE,cA,dX,dl,cC,dr],p [r,b,x,h,b0,c,z,bo,g,bt,W,y,N,D,w,f4,f5] [60,8207676300,dY,1864045040,64733400740,13358169540,600,24949439480,47727725130,15454164220,95070917600,-27866228475,dt,dN,42357686010,319613824,1536102476],p [r,b,x,i,h,bl,b0,c,z,g,W,y,N,D,w,cU,dA] [44,6018962620,4564828224,18455164376,40888188056,12309290580,42783491124,9795990996,440,35000331762,88991165344,-20435234215,2812074980,918585932,31062303074,bD,989715360],p [r,b,x,b0,c,z,ct,g,W,y,N,D,w,cU,bp,dB,bM] [100,13679460500,10374609600,151597695670,22263615900,1000,14668980950,79546208550,164599119680,-46443714125,6391079500,2087695300,70596143350,ez,10355017940,483893421,34515734760],p [r,b,x,h,b0,c,z,ct,g,W,y,N,D,w,cU,dC,bM] [208,28453277840,21579187968,18721495312,324226845940,46308321072,2080,16962464588,165456113784,362496135248,-96602925380,13293445360,4342406224,146839978168,626428788,483893421,69470039880],p [r,b,x,f,c,z,A,N,y,D,cU,hm,ej,hn,bm,hp,hq] [4,j,o,d8,t,40,bB,l,b7,q,bn,2706788896,bC,9897153600,cq,10461199288,20976926588],p [r,b,x,i,f,b0,c,z,bo,A,bw,bc,y,N,D,dE,dx] [4,j,o,3134158958,10682512124,5525852042,t,40,bg,bB,9692722008,8028209346,b7,l,q,dp,bn],p [r,b,x,f,b0,c,z,bo,A,bw,cS,bc,y,N,D,dE,dz] [4,j,o,5156661682,3711434200,t,40,bg,bB,7795707250,577273642,eM,b7,l,q,dZ,bn],p [r,b,x,i,f,b0,f8,c,z,A,bw,bc,y,N,D,dE,dA] [4,j,o,1897014758,d8,1814419442,dU,t,40,bB,7218433608,eM,b7,l,q,dp,bn],p [r,b,x,i,f,c,z,bo,A,bw,cS,bc,y,N,D,dE,dB] [4,j,o,4123815600,1445227482,t,40,824762800,bB,11507141450,4288707842,eM,b7,l,q,dZ,20619070]]
@[reducible] def c12:List FQ.C:=[p [r,b,x,f,b0,c,z,bo,A,bw,cS,bc,y,N,D,dE,dC] [4,j,o,6393805882,4948578400,t,40,412381400,bB,7383325850,164892242,eM,b7,l,q,8015127504,10309535],p [r,b,x,i,h,b0,c,z,g,W,y,N,D,w,cV,dx,bM] [4,j,o,6714951931,7563608776,4401073704,t,40,b5,11773466204,b7,l,q,bj,3654753,120059667,bx],p [r,b,x,h,b0,c,z,ct,g,W,y,N,D,w,cV,dz,bM] [4,j,o,360028756,6313638955,t,40,488628089,b5,d8,b7,l,q,bj,3654753,120059667,bx],p [r,b,x,i,h,b0,c,z,g,bt,W,y,N,D,w,cV,dA] [4,j,o,3319743226,dW,cN,t,40,b5,bx,cI,b7,l,q,bj,37114326,86600094],p [r,b,x,b0,c,z,ct,g,bc,W,y,N,D,w,cV,dB,bM] [76,10396389980,7884703296,116957648470,16920348084,760,8502118528,56671811660,3783306838,125246930936,-35297222735,4857220420,1586648428,49869762108,ez,360179001,27672158220],p [r,b,x,i,h,b0,c,z,bo,g,bt,W,y,N,D,w,fK] [4,j,o,1690836696,2255028496,cN,t,40,824762800,b5,bx,dZ,b7,l,q,bj,20619070],p [r,b,x,h,b0,c,z,ct,g,W,y,N,D,w,cV,dC,bM] [160,21887136800,16599375360,14401150240,254946751540,35621785440,1600,17143930220,127273933680,278843180960,-74309942600,10225727200,3340312480,112953829360,626428788,360179001,58257175200],p [r,b,x,i,h,b0,c,z,bo,g,bt,W,y,N,D,w,fL] [4,j,o,2515599496,3904554096,cN,t,40,412381400,b5,bx,8015127504,b7,l,q,bj,10309535],p [r,b,x,i,h,bl,b0,c,z,e3,f9,bc,W,y,N,D,e4] [4,j,o,3333111650,15052115384,eF,2115772982,t,40,cj,cQ,1826197910,dn,el,l,q,bW],p [r,b,x,i,h,bl,c,M,g,W,eZ,y,N,b4,bL,w,fI] [4,j,o,28636636678,188855459002,129368469846,t,bs,b5,36534559724,b5,-6984301049,l,40,q,bj,b5],p [r,b,x,cs,f,c,bo,A,bw,bt,bc,y,N,b4,bL,dw,f1] [4,j,o,974667980,1872595944,t,cI,bB,cz,5803313724,cN,ft,l,40,q,da,cr],p [r,b,x,i,h,bl,b0,c,bo,g,W,y,N,b4,bL,w,f2] [4,j,o,1677742216,eS,bx,cz,t,bg,b5,dp,b7,l,40,q,bj,bn],p [r,b,x,cs,f,h,c,bo,A,bw,bc,W,y,N,b4,bL,cf] [4,j,o,1855714700,1017859020,3628838884,t,dU,bB,cq,cq,2241787904,b7,l,40,q,bn],p [r,b,x,h,b0,c,ct,g,bt,W,y,N,b4,bL,w,dd,f7] [4,j,o,dW,1456430980,t,577261004,b5,bx,cI,b7,l,40,q,bj,ey,bn],p [r,b,x,cs,f,c,bo,A,bw,bt,bc,y,N,b4,bL,dw,cU] [300,41038381500,31123828800,61019282120,357899390640,66790847700,559578269520,26850195600,106133991300,435248529300,291705621300,-132564170135,19173238500,3000,6263085900,1353394448,7248489828],p [r,b,x,cs,f,c,bo,A,bw,bt,bc,y,N,b4,bL,dw,cV] [60,8207676300,dY,11599815605,64331388300,13358169540,126412633560,5370039120,21226798260,87049705860,58341124260,-27720915665,dt,600,dN,29062562,1812122457],p [r,b,x,i,h,bl,b0,c,e3,f9,bc,W,y,N,b4,bL,e4] [4,j,o,3333111650,15052115384,eF,2115772982,t,cj,cQ,1826197910,dn,el,l,40,q,bW],p [r,b,x,bl,c,z,bo,g,be,fa,bt,bc,cK,cW,w,bF,f1] [4,j,o,616739836,t,40,cr,2026336546,470499184,da,9664651504,cz,ft,l,3647764658,q,cr],p [r,b,x,i,h,bl,b0,c,z,bo,g,W,cK,cW,w,bF,f2] [4,j,o,1677742216,eS,bx,cz,t,40,bg,b5,dp,b7,l,bj,q,bn],p [r,b,x,cs,h,c,z,bo,A,bw,cS,bc,W,cK,cW,bF,cf] [4,j,o,1855714700,1593120844,t,40,dU,bB,5345837664,1017859020,5345837664,2241787904,b7,l,q,bn],p [r,b,x,h,b0,c,z,ct,g,bt,W,cK,cW,w,bF,dd,f7] [4,j,o,dW,1456430980,t,40,577261004,b5,bx,cI,b7,l,bj,q,ey,bn],p [r,b,x,cs,f,c,z,bo,bw,fa,bt,bc,cK,cW,w,bF,cU] [300,41038381500,31123828800,27184420920,334891685024,66790847700,3000,579879186240,8689591044,1353394448,516452196180,251103787860,-132564170135,19173238500,5631271152,6263085900,7248489828],p [r,b,x,cs,f,c,z,bo,A,bw,fa,bt,bc,cK,cW,bF,cV] [60,8207676300,dY,10873251555,63837324746,13358169540,600,126848571990,4672537632,19134293796,29062562,88793459580,57469247400,-27720915665,dt,dN,1812122457],p [r,b,x,i,h,bl,b0,c,z,e3,f9,bc,W,cK,cW,e4,bF] [4,j,o,3333111650,15052115384,eF,2115772982,t,40,cj,cQ,1826197910,dn,el,l,bW,q],p [r,b,x,i,h,b0,f8,c,z,e3,bt,bc,W,fb,fM,e4,bF] [4,j,o,4655169870,16262978280,1207625810,cQ,t,40,cj,eF,2734345082,dn,1831467261,l,bW,q],p [r,b,x,h,f8,c,z,A,bt,bc,W,eZ,f6,fb,fM,dw,bF] [4,j,o,2584787704,353779971,t,40,bB,5167861980,b5,2317679666,883364229,5580244980,1445367165,l,da,q],p [e,B,bl,cu,c,d,g,br,b4,I,de,bN,bO,cg,w,e5,fN] [4,o,9104052996,cr,t,40,3676706022,j,2686884100,4478077296,da,l,3300738952,q,5298134134,1885619068,120358759],p [e,B,bl,c,d,g,br,b4,I,de,bN,bO,cg,w,e5,ht,e6] [4,o,9104052996,t,40,3676706022,j,22016190308,4478077296,da,l,12965392056,q,5298134134,1885619068,cr,2295804517],p [e,B,cs,cu,c,d,g,br,b4,I,bN,bO,cg,w,e5,hu,e6] [4,o,21887876396,cb,t,40,b5,j,38151684500,bC,l,21033139152,q,bj,14669442468,bs,292022641],p [e,b,B,bl,cu,c,d,g,be,I,de,bN,cg,w,fO,U,fN] [4,j,o,2502575092,cr,t,40,2026336546,3300738952,7778816248,da,l,q,3647764658,cz,d6,120358759],p [e,B,f,V,b2,d,M,bP,g,be,br,b4,I,bN,bO,hw,b9] [12,bh,dQ,cM,cb,bf,bA,dO,ci,ds,bv,35870551300,dq,bk,bU,1804563563,bi],p [e,B,f,V,b2,d,M,bP,g,be,br,b4,I,y,bQ,b9,bO] [12,bh,dQ,cM,cb,bf,bA,dO,ci,ds,bv,35870551300,dq,cp,bk,bi,bU]]
@[reducible] def c13:List FQ.C:=[p [e,B,f,V,b2,d,M,bP,g,be,I,y,bQ,cL,bO,cv,b9] [12,bh,dQ,cM,cb,bf,bA,dO,ci,ds,dq,cp,bk,35870551300,bU,dL,bi],p [e,B,f,V,b2,d,M,bP,g,be,I,y,bQ,bO,df,dg,b9] [12,bh,dQ,cM,cb,bf,bA,dO,ci,ds,dq,cp,bk,bU,-35323372880,j,bi],p [e,B,f,V,b2,d,M,bP,g,be,I,y,bQ,bO,fc,e7,b9] [12,bh,dQ,cM,cb,bf,bA,dO,ci,ds,dq,cp,bk,bU,34229016040,bv,bi],p [e,f,V,b2,d,M,bP,g,br,b4,I,e8,e9,hx,fP,b1,b9] [12,46906746148,cM,cb,bf,bA,16943074404,ci,bv,9272388376,21882085660,21016169788,ds,1804563563,bk,bh,bi],p [e,b,i,f,b0,e1,c,d,M,A,cS,I,bG,U,hy,ea,fQ] [12,bv,1405588724,40038526948,2854263209,d4,bz,bf,bA,ci,19091090052,36776590420,992450114,13385316672,bh,bk,bi],p [e,b,B,h,V,b2,d,M,A,I,U,dF,bF,cX,fR,bm,hz] [1,et,eo,4669166906,1395807688,1618443847,10,61857210,bW,1590924091,1115443056,-265007284,63910795,20876953,3209368018,1590924171,3676312465],p [e,b,B,i,f,c,d,M,A,U,dF,bF,cX,fR,bm,bp,hA] [4,j,o,eL,12167085164,t,40,bs,bB,d6,558414711,l,q,cq,cq,bC,cb],p [e,b,B,i,f,V,b2,d,M,A,I,U,fd,bL,cY,fS,bm] [12,bv,bh,21016169788,46906746148,cM,cb,bf,bA,ci,21882085660,13385316672,cp,bk,bi,bU,19091090052],p [e,b,B,i,f,V,b2,d,M,be,U,fd,bL,cY,eb,fT,hB] [12,bv,bh,dq,25024660488,cM,cb,bf,bA,21882085660,13385316672,cp,bk,bi,2790995608,ci,bU]]
@[reducible] def c14:List FQ.C:=[p [e,B,bl,cu,c,d,bd,g,b3,br,b4,I,bN,bO,cg,w,e5,e6] [4,o,11495865116,dv,t,40,bs,2810705082,bs,j,16377946580,1838836336,l,10146270192,q,2452702474,4772288868,44593801],p [e,b,B,f,cu,c,d,bd,g,be,b3,I,bN,cg,w,fO,U,e6] [4,j,o,8796675268,dv,t,40,bs,2135907620,1349594924,bs,11985106528,l,q,1777905012,5373981324,d6,44593801],p [e,B,bl,cu,c,d,bd,g,be,b3,I,de,bN,bO,cg,w,cZ,cv] [8,cH,5730920601,16440695992,cB,80,eE,2097747724,7983794701,eE,13088469005,44593801,cE,8607460200,cA,2451993732,-9385732792,-1094356840],p [e,B,bl,cu,c,d,bd,g,be,b3,I,de,bN,bO,cg,w,df,dg] [24,2489906304,17192761803,49322087976,5343267816,240,1083228831,6293243172,23951384103,1083228831,39265407015,133781403,1533859080,25822380600,501046872,7355981196,-27062841536,cy],p [e,B,bl,cu,c,d,bd,g,be,b3,I,de,bN,bO,cg,w,fc,e7] [8,cH,5730920601,16440695992,cB,80,eE,2097747724,7983794701,eE,13088469005,44593801,cE,8607460200,cA,2451993732,8291375952,cy],p [e,B,bl,b6,cu,c,d,M,bd,cT,br,b4,I,bN,bO,cg,bp,hC] [36,3734859456,5067464242,2628203769,18499874848,8014901724,360,314661007,1733197249,55483257116,4924605780,58289565924,59901471045,2300788620,46760455080,751570308,57270237341,dP],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,br,b4,fU,bN,di,cg] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,bV,dT,542716061,bH,bU,bK],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,br,b4,fU,bN,di,b9] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,bV,dT,960255121,bH,bU,bK],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,br,b4,y,bQ,b9,di] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,bV,dT,cO,bH,bK,bU],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,y,bQ,cL,di,cv,b9] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,cO,bH,dT,bU,fs,bK],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,y,bQ,di,df,dg,b9] [60,dY,95455445460,53701803372,17636720544,39603015648,34029378336,47387547876,600,dU,5370039120,31818483420,14384708463,dt,71421499068,-81388198976,bV,dN],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,y,bQ,di,fc,e7,b9] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,cO,bH,bU,d5,bV,bK],p [e,B,f,c,d,A,bd,g,be,b3,br,I,e8,e9,fe,fP,fb,b9] [4,o,12567303848,t,40,179391890,bs,178610718,5264188728,bs,j,8070512724,3914593804,1459387520,dv,l,1882391585,q],p [e,B,f,c,d,A,bd,g,be,b3,br,I,e8,e9,fe,hD,b8,b9] [4,o,12567303848,t,40,179391890,bs,178610718,5264188728,bs,j,8070512724,3914593804,1459387520,dv,1115462045,l,q],p [e,B,f,c,d,A,bd,g,be,b3,br,I,e8,e9,fe,cw,bQ,b9] [4,o,12567303848,t,40,179391890,bs,178610718,5264188728,bs,j,8070512724,3914593804,1459387520,dv,1115462045,l,q],p [e,b,f,V,b2,d,M,bP,g,be,b4,I,bG,b1,fV,dG,hG,cX] [6,d9,en,du,d4,60,bD,eO,cF,eu,17114508020,eQ,cp,cG,cD,cd,cd,cn],p [e,b,f,V,b2,d,M,bP,g,be,b4,I,bG,ec,fW,dG,hH,cY] [6,d9,en,du,d4,60,bD,eO,cF,eu,17114508020,eQ,cp,cG,cD,cd,cd,cn],p [e,b,f,V,b2,d,M,bP,g,be,I,bG,U,ec,ea,dG,fX,cY] [6,d9,en,du,d4,60,bD,eO,cF,eu,eQ,cp,6692658336,cG,cD,cd,cd,cn],p [e,b,h,b6,V,b2,d,M,A,b3,b4,I,hI,J,cK,b1,hK,b9] [4,j,20797899852,4297503808,5583230752,6473775388,40,bs,bB,2121232228,8375699848,eL,8286513824,-6418736036,2616283329,o,l,q],p [e,b,B,h,b6,V,b2,d,M,A,b3,b4,I,J,dF,bF,cX,hL] [4,j,o,20797899852,12584017632,5583230752,6473775388,40,bs,bB,2121232228,24948727496,eL,-14705249860,2616283329,l,q,16573027648],p [e,b,B,f,V,b2,d,M,A,b4,I,J,dF,bF,cX,bm,ej,fY] [20,bV,bT,49719082944,cm,co,200,bg,bI,d5,bJ,dk,cO,bH,bK,31818483420,-27091227528,dk],p [e,b,B,i,f,V,b2,d,M,bP,be,b4,J,dF,bF,cX,fT,fZ] [20,bV,bT,bJ,bS,cm,co,200,bg,27091229128,4727254292,d5,dk,cO,bH,bK,bI,bU],p [e,b,i,f,h,b6,V,b2,d,M,A,b3,b4,J,hM,b1,D,ch] [20,bV,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,d5,dk,cO,bT,bH,bK],p [e,b,c,d,bu,J,U,ba,b1,b8,bb,bq,bR,bE,bp,bm,g0,hO] [84,11490746820,18701437356,840,442818021428,1440219197184,1202863525360,-236562957465,8714672064,5368506780,1753664052,22353026580,688220777972,598328142536,285224736132,73895467668,81894051552,17157020940],p [e,b,c,d,bu,J,U,ba,b1,b8,bb,bq,bR,bE,bp,bm,hP,dH] [12,bv,bz,bf,16463116460,50731859160,48996569152,-9665210877,bh,bk,bi,dR,36896715332,53302785824,40746390876,16406070492,eG,20473512888],p [e,b,f,b6,c,d,U,b1,b8,ba,bb,bq,bR,bE,bp,bm,g0,cl] [4,j,eB,bg,t,40,d6,o,l,1795558911,q,bs,7600840564,9015960448,bC,d7,631712752,19561806704],p [e,b,f,c,d,J,U,b1,b8,ba,bb,bq,bR,g1,bE,bp,bm,hQ] [4,j,eB,t,40,19561806704,43585385632,o,l,-3094892765,q,bs,7600840564,631712752,48139573856,bC,d7,18324662504],p [e,b,c,d,bu,J,U,ba,b1,b8,bb,bq,bR,g1,bE,bp,bm,hR] [12,bv,bz,bf,eB,58685420112,34581478960,-9284678295,bh,bk,bi,bA,46846191176,1895138256,24200374148,40746390876,15458501364,17157020940],p [e,b,d,bd,I,J,U,ba,b1,b8,bb,bq,bE,bp,bm,e0,g2,g3] [4,j,40,cj,6969127812,cQ,eI,em,o,l,q,bW,d7,6613002480,cP,t,19427015080,dm],p [e,b,c,d,bd,J,U,ba,b1,b8,bb,bq,bR,bE,bp,bm,eU,g3] [4,j,12457887268,40,cj,cQ,eI,em,o,l,q,bW,6969127812,12121961600,bC,cP,ep,dm],p [e,b,f,b6,d,bd,U,b1,b8,ba,bb,bR,ff,bE,bp,bm,e0,cl] [4,j,5387335760,bs,40,bs,d6,o,l,805843551,q,6611125204,bB,11985106528,bC,dX,t,dv],p [e,b,d,I,bu,J,U,ba,b1,b8,bb,ff,bE,bp,bm,g4,e0,g2] [12,bv,bf,23807165396,cb,14148228912,22817469280,-1861813095,bh,bk,bi,ci,19091090052,16939225480,16943074404,bA,bz,48831825884]]
@[reducible] def c15:List FQ.C:=[p [e,b,c,d,bu,J,U,ba,b1,b8,bb,bR,ff,bE,bp,bm,g4,eU] [12,bv,25024660488,bf,cb,14148228912,22817469280,-1861813095,bh,bk,bi,23807165396,ci,42898255448,40746390876,16943074404,bA,22353026580],p [e,b,c,d,bd,I,J,d0,U,ba,b1,b8,bb,bq,bm,g5,hT,cl] [2030,277693048150,451951402770,20300,699650408654,6892931123190,2024501470544,819426873958,9591059840600,777487976293,210604574880,129738913850,42380214590,264970212378,579873943350,839050484732,878194525952,20565790530474],p [e,b,h,c,d,bd,I,J,d0,U,ba,b1,b8,bb,bq,bX,bm,dH] [1,et,8518446914,222636159,10,39482047,11913979487,151357862,2961163029,13262810896,-3448331712,eo,63910795,20876953,22375163,4249371476,1367172541,11961859587],p [e,b,bl,c,d,bd,I,J,U,ba,b1,b8,bb,bq,bX,bm,g5,cl] [31,4240632755,17603675594,6901720929,310,7511311688,87657834169,10979461953,56537658642,12562310475,3216128976,1981234645,647185543,693630053,27359725395,42382348771,6287368231,157323672839],p [e,b,h,c,d,I,J,d0,U,ba,b1,b8,bb,bq,bX,bm,hU,dH] [4,j,41812268868,t,40,55394399160,447503260,14371503124,62842791240,-17070336749,o,l,q,bW,19840193288,cP,cj,62218903456],p [e,b,h,c,d,bd,bP,I,J,d0,U,ba,b1,b8,bb,bq,dH,fg] [3,410383815,4308483362,667908477,30,118446141,4101517623,14495081081,454073586,4634117611,22790946784,-5033280791,311238288,191732385,62630859,67125489,14638721381,8498742952],p [e,b,f,c,d,bd,be,J,U,ba,b1,b8,bb,bq,eb,cl,fg,g6] [4,j,ep,t,40,cj,bC,cQ,eI,em,o,l,q,bW,8113440128,dm,12121961600,6969127812],p [e,b,i,f,c,d,bd,be,J,U,ba,b1,b8,bb,bq,eb,cl,fS] [4,j,12121961600,ep,t,40,cj,bC,cQ,eI,em,o,l,q,bW,8113440128,dm,d7],p [e,b,c,d,g,J,U,ba,b1,b8,bb,w,g7,bR,bE,bp,hV,dH] [2,dS,445272318,20,1590924171,3041771291,8314428694,-1241678290,eA,es,dV,1411922867,3041771291,9265390764,15489010397,3749293855,bn,3725504430],p [e,b,f,b6,c,d,g,U,b1,b8,ba,bb,w,d1,bR,bE,bp,cl] [4,j,d8,bg,t,40,b5,d6,o,l,558414711,q,bj,bn,eL,7778816248,bC,cr],p [e,b,i,f,c,d,g,J,U,ba,b1,b8,bb,w,d1,bX,bp,hW] [4,j,27108122456,d8,t,40,b5,cr,23791078432,b7,o,l,q,bj,bn,20744426092,bC,cI],p [e,b,i,f,c,d,g,J,U,ba,b1,b8,bb,w,dI,bX,bp,hX] [4,j,10253104648,d8,t,40,b5,5450898652,15363569528,b7,o,l,q,bj,4213754452,8103162736,bC,bn],p [e,b,f,c,d,g,J,U,ba,b1,b8,bb,w,dI,bX,bp,g8,hY] [12,bv,41419447868,bz,bf,ce,16352695956,46090708584,-5573245695,bh,bk,bi,cJ,22894368004,24309488208,50999495524,2830239448,bD],p [e,b,f,c,d,A,I,J,U,ba,b1,b8,bb,d1,bX,ej,fY,bm] [4,j,34079201980,t,40,bB,27108122456,cr,23791078432,b7,o,l,q,bn,20744426092,-13525992164,cI,cq],p [e,b,f,b6,c,d,g,b4,J,ba,b1,b8,bb,w,g8,ed,bp,cl] [16,2188713680,53339103552,1415120204,3562178544,160,12727393368,540783368,-9193936132,7713991059,1659937536,1022572720,334031248,11295382936,2830239128,494857680,67055913896,60579941276],p [e,b,i,h,c,d,g,I,bu,J,U,ba,b1,b8,bb,w,ee,ef] [12,bv,eD,ev,bz,bf,ce,eJ,eC,eN,49678690312,-9284678295,bh,bk,bi,cJ,er,bA],p [e,b,B,h,b6,c,d,b3,bu,J,bY,U,cw,cx,bq,b9,bR,hZ] [12,bv,bh,37007565356,12004187152,bz,bf,d7,17993575947,40535139501,18150280611,22481291886,eP,bk,bA,bi,40796097639,1895138256],p [e,b,B,bl,c,d,bd,b3,bu,J,bY,U,cw,cx,bq,b9,bR,bE] [12,bv,bh,4894128964,bz,bf,eG,cP,10666754641,28347868103,7595892937,27414034314,5494401783,bk,dR,bi,31574138077,28499366176],p [e,b,B,i,f,c,d,bd,I,bu,J,U,cw,cx,bq,b9,bX,bm] [4,j,o,2331772052,13773650692,t,40,cj,bC,3791940744,dn,13256516608,1831467261,l,bW,q,d7,cP],p [e,b,B,h,c,d,bd,bP,I,J,d0,U,cw,cx,bq,b9,bX,i0] [1,et,eo,8518446914,222636159,10,39482047,1367172541,11913979487,151357862,2961163029,13262810896,3448331712,63910795,22375163,20876953,4249371476,11961859587],p [e,b,B,i,f,c,d,bd,be,J,U,i1,cx,bq,b9,eb,fZ,i2] [8,cy,cH,13938255624,23134685264,cB,80,315856376,27164260584,-3941970892,1039602664,3313185041,cE,dP,cA,16226880256,d7,27904478252],p [e,b,B,h,b6,c,d,g,I,J,bY,U,cw,cx,w,d1,b9,bR] [4,j,o,22045792659,92291591,t,40,b5,1548720971,1144852609,8519800495,6751477442,1857748565,l,bj,bn,q,4814975393],p [e,b,B,f,c,d,g,I,J,U,cw,cx,w,dI,g7,d1,b9,bX] [4,j,o,18056440583,t,40,b5,12749873881,5450898652,15363569528,1857748565,l,bj,3381498041,832256411,bn,q,8103162736],p [e,b,B,f,b6,c,d,g,bu,J,U,cw,cx,w,fh,ed,b9,bp] [36,4924605780,3734859456,17182104778,6368039478,8014901724,360,28636635078,42250936938,109250473536,89653149336,16719737085,2300788620,25414611606,18329004338,1113429780,751570308,162836772566],p [e,b,B,i,h,c,d,g,I,bu,J,U,cw,cx,w,ee,ef,b9] [12,bv,bh,eD,ev,bz,bf,ce,eJ,eC,eN,49678690312,eP,bk,cJ,er,bA,bi],p [e,b,B,i,f,c,d,bd,b3,I,bu,J,bY,U,bQ,eg,bq,b9] [12,bv,bh,15405845476,12299087604,bz,bf,eG,cP,17193216568,11691678608,31422640004,4521121036,29463882248,bk,5494401783,dR,bi],p [e,b,B,i,f,h,c,d,g,J,bY,U,bQ,eg,w,dI,d1,b9] [12,bv,bh,14552988472,4706913100,24078911012,bz,bf,ce,8249533220,16206325472,29884383112,bk,eH,cJ,4538100620,bD,bi],p [e,b,B,f,c,d,g,I,bu,bY,d0,U,bQ,eg,w,fh,ed,b9] [12,bv,bh,10220498801,bz,bf,ce,11356711799,bg,9607270462,5361910810,29884383112,bk,eH,cJ,1616537571,bD,bi],p [e,b,B,i,h,c,d,g,I,bu,J,U,bQ,eg,w,ee,ef,b9] [12,bv,bh,eD,ev,bz,bf,ce,eJ,eC,eN,49678690312,bk,eP,cJ,er,bA,bi],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,J,cZ,cv,D,ch,i3] [20,bT,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,dk,-28041363692,fs,bH,bK,cO],p [e,i,f,h,b6,V,b2,d,M,A,b3,J,cZ,cv,D,ch,i4,b1] [20,bJ,bS,cc,ca,cm,co,200,bg,bI,bZ,dk,-28041363692,fs,bH,bK,cO,bT],p [e,B,i,f,c,d,bd,b3,I,bu,J,bY,cZ,cv,D,ch,eh,bq] [12,bh,15405845476,12299087604,bz,bf,eG,cP,17193216568,11691678608,31422640004,4521121036,27822346988,dL,bk,bi,5494401783,dR]]
@[reducible] def c16:List FQ.C:=[p [e,B,i,f,h,c,d,g,J,bY,cZ,cv,D,ch,eh,w,dI,d1] [12,bh,14552988472,4706913100,24078911012,bz,bf,ce,8249533220,16206325472,28242847852,dL,bk,bi,eH,cJ,4538100620,bD],p [e,B,f,c,d,g,I,bu,bY,d0,cZ,cv,D,ch,eh,w,fh,ed] [12,bh,10220498801,bz,bf,ce,11356711799,bg,9607270462,5361910810,28242847852,dL,bk,bi,eH,cJ,1616537571,bD],p [e,B,i,h,c,d,g,I,bu,J,cZ,cv,D,ch,eh,w,ee,ef] [12,bh,eD,ev,bz,bf,ce,eJ,eC,eN,48037155052,dL,bk,bi,eP,cJ,er,bA],p [e,B,i,f,h,b6,V,b2,d,M,A,b3,J,df,dg,D,ch,i5] [60,dY,95455445460,53701803372,17636720544,39603015648,34029378336,47387547876,600,dU,5370039120,31818483420,-71421499068,-81388198976,bV,dt,dN,14384708463],p [e,i,f,b6,V,b2,d,M,A,b3,bu,J,bY,df,dg,D,ch,b1] [6,10724984117,8026663023,1303818879,du,d4,60,bD,cF,b5,1179439571,-947348508,2436023679,-466975384,dS,cD,cn,cG],p [e,B,i,b6,c,d,A,bd,b3,I,bu,J,bY,df,dg,D,ch,i6] [84,8714672064,88055260244,320504328,18701437356,840,7518054768,5196005640,44545876788,106627431936,55849062896,127876813212,33512856852,118394093664,3830248940,5368506780,1753664052,23424702945],p [e,B,i,f,b6,V,b2,d,M,A,b3,br,bu,J,bY,e7,D,ch] [6,cG,10724984117,8026663023,1303818879,du,d4,60,bD,cF,b5,80203036,1179439571,-947348508,2436023679,740564594,cD,cn]]
@[reducible] def c17:List FQ.C:=[p [e,b,i,f,h,b6,V,b2,d,M,A,b3,b4,bG,b1,fV,d2,i7,cX] [20,bV,bJ,bS,cc,ca,ew,eK,200,bg,bI,bZ,d5,eR,bT,bH,cd,cd,bK],p [e,b,i,f,h,b6,V,b2,d,M,A,b3,b4,bG,ec,fW,d2,i8,cY] [20,bV,bJ,bS,cc,ca,ew,eK,200,bg,bI,bZ,d5,eR,bT,bH,cd,cd,bK],p [e,b,i,f,h,b6,V,b2,d,M,A,b3,b4,bG,ec,ea,d2,i9,cY] [20,bV,bJ,bS,cc,ca,ew,eK,200,bg,bI,bZ,d5,eR,bT,bH,cd,cd,bK],p [e,b,i,f,e1,c,d,M,A,b3,cT,fi,bG,g9,dK,U,ea,d2,fQ] [18,2462302890,28636633638,23954756154,2288382459,4007450862,180,1113429780,1611011736,7469718912,2017348734,2105064804,4314806264,18195321173,1867429728,5138537184,1150394310,1867429728,375785154],p [e,f,V,b2,d,M,bP,g,be,br,I,bG,ib,cL,ga,fj,dG,fX,fk] [6,en,du,d4,60,bD,eO,cF,eu,d9,eQ,cp,cG,2221686582,cn,cD,4801397279,3928397267,1150394310],p [e,i,f,b2,d,M,g,cT,fi,br,I,bG,g9,cL,ga,fj,dG,ic,fk] [1,1214077934,1376966539,222636159,10,61857210,bW,175332047,618295410,et,376846157,111926184,840218522,370281097,20876953,63910795,dV,eo,191732385],p [e,b,B,V,d,M,A,b3,ie,fl,b4,ig,J,fd,bL,cY,g6,fg,bm] [2,dS,eA,2819135132,20,bn,dP,262250246,644119052,644119052,2846259934,1632203725,-2538573023,505799680,es,dV,4814051907,4550957928,2395097604],p [e,b,i,f,c,d,bd,ii,J,U,ba,b1,b8,bb,bq,bX,bm,bp,ij] [4,j,34873606064,ep,t,40,cj,dm,dn,28424279584,el,o,l,q,bW,27904478252,cP,bC,dm],p [e,b,i,f,c,d,fl,U,ba,b1,b8,bb,bq,bX,bm,cl,bp,gb,ik] [4,j,9015960448,eB,t,40,bg,d6,1795558911,o,l,q,bs,cz,cN,19561806704,bC,bg,631712752],p [e,b,i,f,c,d,bd,fl,b4,J,ba,b1,b8,bb,bm,cl,bp,gb,il] [8,cy,13222250408,8993582248,cB,80,494857680,5868839004,1824418200,-5373981324,2955182433,cH,cE,cA,12727393368,20744426092,27164260584,5868839004,716005216]]
@[reducible] def c18:List FQ.C:=[p [e,i,f,h,b6,V,b2,d,M,A,b3,br,bG,b1,dK,cL,fm,fo,d2,gc] [20,bJ,bS,cc,ca,ew,eK,200,bg,bI,bZ,bV,eR,792856151,1282065769,dT,bK,bH,2117143889,dt],p [e,i,f,b6,V,b2,d,M,A,b3,fi,br,I,bG,dK,cL,fm,fo,d2,im] [18,11761461410,25685413522,8496044074,1577988423,5585439285,180,1113429780,1611011736,1979956070,11348383434,2462302890,16875172228,4980675219,1867429728,17141059890,375785154,1150394310,2619000036,3451182930],p [e,i,f,h,b6,V,b2,d,M,A,b3,br,bG,dK,io,cL,fm,fo,fk,gc] [14,22272937274,11896135866,2846664952,8289276270,1227324329,4344230555,140,866000940,1253009128,7424312798,1915124470,6395721489,208301467,1244143877,20897524426,292277342,894751130,792856151,3928397267],p [e,i,f,h,b6,V,b2,d,M,A,b3,cT,br,bG,dK,cL,iq,fj,ir,d2] [3,4772772273,2710423350,636948607,1997039570,199665117,867573594,30,185571630,dR,1548702202,126665907,410383815,1451137437,311238288,4656585063,62630859,191732385,cn,886435443]]
end _F786_1
private theorem _k20:FQ.allOk 1 _F786_1.c0=true:=by decide +kernel
private theorem _k21:FQ.allOk 2 _F786_1.c1=true:=by decide +kernel
private theorem _k22:FQ.allOk 3 _F786_1.c2=true:=by decide +kernel
private theorem _k23:FQ.allOk 5 _F786_1.c3=true:=by decide +kernel
private theorem _k24:FQ.allOk 6 _F786_1.c4=true:=by decide +kernel
private theorem _k25:FQ.allOk 7 _F786_1.c5=true:=by decide +kernel
private theorem _k26:FQ.allOk 8 _F786_1.c6=true:=by decide +kernel
private theorem _k27:FQ.allOk 9 _F786_1.c7=true:=by decide +kernel
private theorem _k28:FQ.allOk 10 _F786_1.c8=true:=by decide +kernel
private theorem _k29:FQ.allOk 11 _F786_1.c9=true:=by decide +kernel
private theorem _k30:FQ.allOk 15 _F786_1.c10=true:=by decide +kernel
private theorem _k31:FQ.allOk 16 _F786_1.c11=true:=by decide +kernel
private theorem _k32:FQ.allOk 16 _F786_1.c12=true:=by decide +kernel
private theorem _k33:FQ.allOk 16 _F786_1.c13=true:=by decide +kernel
private theorem _k34:FQ.allOk 17 _F786_1.c14=true:=by decide +kernel
private theorem _k35:FQ.allOk 17 _F786_1.c15=true:=by decide +kernel
private theorem _k36:FQ.allOk 17 _F786_1.c16=true:=by decide +kernel
private theorem _k37:FQ.allOk 18 _F786_1.c17=true:=by decide +kernel
private theorem _k38:FQ.allOk 19 _F786_1.c18=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payCase72x64x170r2:MixRules62 .psi 64 ⟨3264407450,3041771291,-3395532573,620604365,2149338882,-2769942847,-558414711,0,136794605,4360866938,61857210,89500652,-1115443056,10,103746096,0,63910795⟩ 20876953:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u8:=h.q.hr;have k2:=h.limit;have k3:=h.cz;have k4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q6,t3,t9⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩
   ·exact FQ.g15 _k30 0 u5 u7 h.q.hs k4 k3 u0 x7 un ue ezr erz q2 q6 t9 o3
   ·exact FQ.g15 _k30 1 u5 u7 h.q.hs k4 u0 x7 un ue ezr erz q2 q6 t9 o3 t4
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5⟩|⟨q4,q5,y3⟩
   ·rcases h.fix with q0|⟨q0,q8,o2⟩
    ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
     ·exact FQ.g16 _k31 0 u5 u6 u1 u3 u4 k4 k3 u0 ut erz az q2 q6 q5 q0 q3
     ·exact False.elim (FQ.f1 _k20 0 q0 q3)
     ·rcases h.zeros60 with ⟨q1,y4⟩|⟨q1,y4⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩
      ·exact False.elim (FQ.f1 _k20 0 q0 q1)
      ·exact FQ.g16 _k31 1 u5 u6 u2 u7 k4 k3 k2 x7 un ez ezr q2 q6 q5 q3 y4
      ·rcases h.zero67plus with q7|q7|q7|q7|⟨q7,o9⟩|q7|q7|q7
       ·exact False.elim (FQ.f1 _k20 0 q0 q7)
       ·exact False.elim (FQ.f3 _k22 0 y4 q7)
       ·exact FQ.g16 _k31 2 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 y9 o0 q7
       ·exact FQ.g16 _k31 3 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 q7
       ·exact FQ.g16 _k31 4 u5 u6 u3 u8 k4 k3 k2 x7 ut ezr erz q2 q6 q5 q7 o9
       ·exact FQ.g16 _k31 5 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q0 y9 q7
       ·exact FQ.g16 _k31 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7
       ·exact FQ.g16 _k31 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7
      ·rcases h.zero66 with q7|q7|q7|q7
       ·exact False.elim (FQ.f1 _k20 0 q0 q7)
       ·exact False.elim (FQ.f3 _k22 0 y4 q7)
       ·rcases h.alignedZero73 q1 y4 with ⟨y1,alignedPay⟩|⟨⟨y1,t2⟩,alignedPay⟩|⟨y1,alignedPay⟩|⟨y1,alignedPay⟩|⟨y1,alignedPay⟩
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k31 8 u5 u6 u1 u8 k4 k3 ut erz hz.hw q2 q6 q5 q0 o0 y1 y5
         ·exact FQ.g16 _k31 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
        ·rcases alignedPay with y5|⟨y5,t7⟩
         ·exact FQ.g16 _k31 10 u5 u6 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 t2 y5
         ·exact FQ.g16 _k31 11 u5 u6 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 q7 y5 t7
        ·exact FQ.g16 _k31 12 u5 u6 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k31 13 u5 u6 u8 k4 k3 ut ezr erz q2 q6 q5 q0 o0 q7 y1 y5
         ·exact FQ.g16 _k31 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
        ·rcases alignedPay with y5|y5
         ·exact FQ.g16 _k31 14 u5 u6 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1 y5
         ·exact FQ.g16 _k31 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y5
       ·rcases h.zero67 with y1|y1|y1|⟨y1,t2⟩|y1|y1|y1
        ·exact False.elim (FQ.f1 _k20 0 q0 y1)
        ·exact False.elim (FQ.f3 _k22 0 y4 y1)
        ·exact FQ.g16 _k31 15 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k31 16 u5 u6 u1 u3 k4 k3 x7 un ezr erz q2 q6 q5 o0 q7 t2
        ·exact FQ.g16 _k31 17 u5 u6 u3 k4 k3 x7 un ezr erz hz.hw q2 q6 q5 o0 q7 y1
        ·exact FQ.g16 _k31 18 u5 u6 u1 u3 k4 k3 x7 un ezr erz q2 q6 q5 o0 q7 y1
        ·exact FQ.g16 _k31 19 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 y9 q7 y1
      ·exact FQ.g16 _k31 20 u5 u6 u3 u8 k4 k3 re ut ez erz q2 q6 q5 q0 y9 o0
      ·rcases h.neg hz with q7|⟨q7,o9⟩
       ·rcases h.vCases with y1|⟨y1,t2,w7,m0,m1,m7⟩
        ·rcases h.alignedZero73 q1 y4 with ⟨y5,alignedPay⟩|⟨⟨y5,t7⟩,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩|⟨y5,alignedPay⟩
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k31 21 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 y5 y8
          ·exact FQ.g16 _k31 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y8
         ·rcases alignedPay with y8|⟨y8,w4⟩
          ·exact FQ.g16 _k31 22 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 y5 t7 y8
          ·exact FQ.g16 _k31 23 u5 u6 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y8 w4
         ·exact FQ.g16 _k31 24 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q0 o0 y5
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k31 25 u5 u6 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 y1 y5 y8
          ·exact FQ.g16 _k31 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y8
         ·rcases alignedPay with y8|y8
          ·exact FQ.g16 _k31 26 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 y5 y8
          ·exact FQ.g16 _k31 7 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q0 y8
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv y1
         exact FQ.g16 _k31 27 u5 u6 u7 k4 k3 x7 q6 q4 q5 o0 q7 y1 t2 m7 ve vr
       ·rcases h.zero67 with y1|y1|y1|⟨y1,t2⟩|y1|y1|y1
        ·exact False.elim (FQ.f1 _k20 0 q0 y1)
        ·exact False.elim (FQ.f3 _k22 0 y4 y1)
        ·exact FQ.g16 _k31 28 u5 u6 u1 u7 u8 k4 k3 k2 x7 un ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k31 29 u5 u6 u7 u8 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 t2
        ·exact FQ.g16 _k31 30 u5 u6 u1 u7 u8 h.q.ha k4 k3 x7 un ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k31 31 u5 u6 u1 u7 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 y1
        ·exact FQ.g16 _k32 0 u5 u6 u7 u8 k4 k3 k2 x7 un ue ezr q2 q6 q5 q7 y1
      ·rcases h.alignedZero73 q1 y4 with ⟨q7,alignedPay⟩|⟨⟨q7,o9⟩,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩|⟨q7,alignedPay⟩
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k32 1 u5 u6 u1 u3 u8 k4 k3 ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k31 3 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1
       ·rcases alignedPay with y1|⟨y1,t2⟩
        ·exact FQ.g16 _k32 2 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 o9 y1
        ·exact FQ.g16 _k31 23 u5 u6 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1 t2
       ·exact FQ.g16 _k32 3 u5 u6 u1 u3 u8 k4 k3 ut ez erz q2 q6 q5 q0 o0 q7
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k32 4 u5 u6 u8 k4 k3 re ut ezr erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k32 5 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1
       ·rcases alignedPay with y1|y1
        ·exact FQ.g16 _k32 6 u5 u6 u3 u8 k4 k3 re ut erz q2 q6 q5 q0 o0 q7 y1
        ·exact FQ.g16 _k32 7 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q0 y1
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 1 q0 q3)
     ·exact FQ.g16 _k32 8 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q5 q9
   ·rcases h.fix with q0|⟨q0,q8,o2⟩
    ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
     ·exact FQ.g16 _k32 9 u5 u6 u1 u3 u4 k4 u0 ut erz az q2 q6 q5 y3 q0 q3
     ·exact False.elim (FQ.f1 _k20 0 q0 q3)
     ·rcases h.zeros60 with ⟨q1,y4⟩|⟨q1,y4⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩
      ·exact False.elim (FQ.f1 _k20 0 q0 q1)
      ·exact FQ.g16 _k32 10 u5 u6 u2 u7 k4 k2 x7 un ez ezr q2 q6 q5 y3 q3 y4
      ·exact FQ.g16 _k32 11 u5 u6 u1 u3 u4 u8 k4 k2 ut erz q2 q6 q5 y3 q0 o0
      ·exact FQ.g16 _k32 12 u5 u6 u2 u7 u3 k4 k2 x7 un ezr erz q2 q6 q5 y3 o0
      ·exact FQ.g16 _k32 13 u5 u6 u3 u8 k4 re ut ez erz q2 q6 q5 y3 q0 y9 o0
      ·exact FQ.g16 _k32 14 u5 u6 u2 u7 k4 k2 x7 un ez ezr q2 q6 q5 y3 q3 o0
      ·exact FQ.g16 _k32 15 u5 u6 u2 u7 k4 k2 x7 un ez ezr q2 q6 q5 y3 q3 o0
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 1 q0 q3)
     ·exact FQ.g16 _k32 16 u5 u6 u1 u3 u4 u8 k4 x9 av ezr erz q2 q6 q5 y3 q9
  ·rcases h.fix with q4|⟨q4,q5,y3⟩
   ·have mixZ:=pickZero73_2 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·exact False.elim (FQ.f1 _k20 0 q4 q3)
     ·exact FQ.g16 _k32 17 u5 u6 u4 k4 k3 k2 ut uv rb ez ezr q2 q6 q4 q8 q9
     ·exact FQ.g16 _k32 18 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q4 q8 y6
     ·exact FQ.g16 _k32 19 u5 u6 u2 u3 k4 k3 k2 x7 un ue ezr erz q2 q6 q8 y6
     ·exact FQ.g16 _k32 20 u5 u6 u3 u8 k4 k3 re ut ez erz q2 q6 q4 q8 o1 y6
     ·exact FQ.g16 _k32 21 u5 u6 u2 u7 k4 k3 k2 un rb ez ezr q2 q6 q4 q8 y6
     ·exact FQ.g16 _k32 22 u5 u6 u2 u7 k4 k3 k2 x7 un rb ez ezr q2 q6 q8 y6
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k20 1 q4 q0)
    ·have mixZ:=pickZero73_2 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q9⟩
     ·exact FQ.g16 _k32 23 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q8 q9
  ·rcases h.noGPay with q4|⟨q4,q5⟩|q4
   ·exact False.elim (FQ.f8 _k26 0 u1 u3 u4 h.b0 h.so az hz.hw q2 q4)
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k20 1 q4 q0)
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q9⟩
     ·exact FQ.g16 _k32 24 u5 u6 u1 u3 u8 h.q.ha k4 k3 x9 ez ezr erz q2 q6 q8 q9
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·exact FQ.g16 _k32 25 u5 u6 u3 h.q.ha k4 k3 x7 ez ezr erz az hz.hw q2 q6 q4 q8
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact FQ.g15 _k30 2 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q2 q6 y3
   ·exact FQ.g15 _k30 3 u5 u6 u7 k4 u0 ut uv uk ez kz kwz q2 q6 q5 y3
   ·exact FQ.g15 _k30 4 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q6 q4 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,t3⟩|⟨q2,q6,t3⟩|⟨q2,q6⟩
  ·rcases hf with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·rcases h.fix with q3|⟨q3,q9,o1⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with q1|q1
      ·rcases step53 p (2509) with q7|q7
       ·rcases splitMultiple53 hb0 (by decide) (-49) with y1|y1
        ·exact False.elim (FQ.f8 _k26 1 h.q.he.2 u3 u4 u9 h.q.hK x9 q1 q7 y1)
        ·exact FQ.g17 _k34 0 u6 u4 h.q.hK k4 k3 x9 ut av cm hg ie q6 q4 q8 q3 q1 y1
       ·rcases step53 w (-646) with y1|y1
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
         ·exact FQ.g16 _k32 26 u6 u4 h.q.hK k4 k3 ut cm hg ie lf q6 q4 q8 q3 q1 y5
         ·exact FQ.g16 _k32 27 u6 u4 k4 k3 ut cm hg ie lf q6 q4 q8 q3 q1 y1 y5
        ·rcases splitMultiple53 hb0 (by decide) (-49) with y5|y5
         ·exact False.elim (FQ.f6 _k24 0 h.q.he.2 u3 u4 h.q.hK q1 y1 y5)
         ·exact FQ.g16 _k32 28 u6 h.q.he.2 h.q.hK k4 k3 ut cm hg ie q6 q4 q8 q3 q1 q7 y5
      ·rcases h.bucket hg with q7|⟨q7,o9⟩|⟨q7,o9⟩|⟨q7,o9⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with y1|y1
        ·exact FQ.g16 _k32 29 h.q.hc u6 u4 h.q.hK k4 k3 ut uv ie lf q6 q8 q3 q1 q7 y1
        ·exact FQ.g17 _k34 1 h.q.hc u6 u7 h.q.hK k4 k3 x9 ut uv av ie q6 q8 q3 q1 q7 y1
       ·exact FQ.g17 _k34 2 u6 u4 h.q.hK k4 k3 x9 ut uv av ie lf q6 q4 q8 q3 q7 o9
       ·exact FQ.g17 _k34 3 u6 u4 h.q.hK k4 k3 x9 ut uv av ie lf q6 q4 q8 q3 q7 o9
       ·exact FQ.g17 _k34 4 u6 u4 h.q.hK k4 k3 x9 ut uv av ie lf q6 q4 q8 q3 q7 o9
     ·exact FQ.g17 _k34 5 u6 u4 u9 h.q.hK k4 k3 u0 x9 uk cm hg ie q6 q4 q8 q9 o1
    ·exact FQ.g16 _k32 30 u6 u7 k5 k6 k3 u0 um ut uv cm hg ie q6 q4 q0 o2
    ·exact False.elim (FQ.f3 _k22 1 q2 q0)
    ·exact False.elim (FQ.f3 _k22 2 q2 q0)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact FQ.g17 _k34 6 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 q4 q8
    ·exact FQ.g17 _k34 7 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 q4 o2
    ·exact False.elim (FQ.f3 _k22 1 q2 q0)
    ·exact False.elim (FQ.f3 _k22 2 q2 q0)
  ·rcases h.far1 hg more q2 with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k22 3 q2 q0)
    ·rcases hf with q3|q3
     ·exact FQ.g16 _k32 31 u6 u7 k5 k6 k3 u0 um ut uv cm hg ie q2 q6 o2 q3
     ·exact FQ.g17 _k34 8 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av cm hg q2 q6 o2 q3
    ·exact False.elim (FQ.f3 _k22 4 q2 q0)
    ·exact False.elim (FQ.f3 _k22 5 q2 q0)
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g16 _k33 0 u6 u7 k5 k6 k3 u0 um ut uv ie q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g16 _k33 1 u6 u7 k5 k6 k3 u0 um ut uv ie q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g16 _k33 2 u6 u7 k5 k6 k3 u0 um ut uv ie q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g17 _k34 9 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g17 _k34 10 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k22 3 q2 q1)
      ·exact FQ.g17 _k34 11 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k22 4 q2 q1)
      ·exact False.elim (FQ.f3 _k22 5 q2 q1)
  ·rcases id hp with q4|⟨q4,q5⟩|q4
   ·exact False.elim (FQ.f3 _k22 6 q2 q4)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k22 7 q2 q0)
    ·exact False.elim (FQ.f3 _k22 6 q2 q8)
    ·exact FQ.g16 _k33 3 u7 k5 k6 k3 u0 um ut cm hg ie gr her q2 t3 q5 o2
    ·exact False.elim (FQ.f3 _k22 8 q4 q0)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k22 9 q4 q0)
    ·exact False.elim (FQ.f3 _k22 10 q4 q8)
    ·exact False.elim (FQ.f3 _k22 11 q4 q0)
    ·exact FQ.g17 _k34 12 u6 u7 k4 k3 x7 x9 ut uv av cm ie gr her hw t3 q4 q8
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k22 12 q2 q4)
   ·exact False.elim (FQ.f3 _k22 13 q2 q5)
   ·exact False.elim (FQ.f3 _k22 14 q2 q4)
   ·exact FQ.g17 _k34 13 u6 u7 k4 k3 x7 x9 ut uv av cm ie gr her hw q2 t3 q5
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k22 15 q2 q4)
   ·exact False.elim (FQ.f3 _k22 16 q2 q5)
   ·exact False.elim (FQ.f3 _k22 17 q2 q4)
   ·exact FQ.g17 _k34 14 u6 u7 k4 k3 x7 x9 ut uv av cm ie gr her hw q2 q6 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have u0:=h.pay.pos;have u1:=h.q.he.1;have u3:=h.q.hv.1;have u5:=h.q.hc;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9⟩:=mixCell
     exact FQ.g18 _k37 0 u5 u1 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs hL wax1 q4 q3 q9
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4⟩:=mixCell
      exact FQ.g17 _k34 15 u5 u7 k5 k6 k3 u0 um ut uv hg ie hs hL wax1 q4 q1 y4
     ·have q3:=q4
      obtain ⟨q1,y4⟩:=mixCell
      exact False.elim (FQ.f2 _k21 0 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k37 1 u5 u1 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact FQ.g17 _k34 16 u5 u7 k5 k6 k3 u0 um ut uv hg ie hs wax1 wax3 q4 q1 o0
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact False.elim (FQ.f2 _k21 1 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k37 2 u5 u1 u7 u3 u9 k5 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·rcases nearDiv53 nuq with q0|⟨q0,q8⟩
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact FQ.g17 _k34 17 u5 u7 k5 k6 k3 u0 um ut uv ie hs y0 wax1 wax3 q4 q0 o0
     ·have q3:=q4
      obtain ⟨q1,y4,y9,o0⟩:=mixCell
      exact False.elim (FQ.f2 _k21 2 hg q8 q1)
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g18 _k37 3 u5 u1 u7 h.q.hs h.bi k3 u0 x7 av uk ur hs rv lmu y0 wax2 q4 o1
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g16 _k33 4 u5 u1 u7 h.q.hr h.q.hs h.bi k3 u0 x7 ue ie hs y0 wax0 wax2 o1
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k38 0 u1 u7 u3 u9 k5 k6 k3 u0 x7 av cm hs hL lmu2 y0 y2 y q4 q0
    ·exact FQ.g19 _k38 1 u1 u7 u9 k5 k6 k3 u0 x7 av ur cm ie hs lmu2 y0 y2 y q4 q0
   ·rcases nearDiv53 nuq2 with q0|⟨q0,q8⟩
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k38 2 u1 u7 u3 u9 k5 k6 k3 u0 x7 av cm hs lmu2 lmu y0 y2 y q4 q3
     ·exact FQ.g18 _k37 4 u7 k5 k6 k3 u0 um ut uv cm ie hs lmu2 y0 y2 y q4 q0 q3
    ·rcases nu with q3|q3
     ·exact FQ.g19 _k38 3 u1 u7 u3 u9 k5 k6 k3 u0 x7 av uk cm hs lmu y0 y2 y q8 q3
     ·exact FQ.g18 _k37 5 u1 u7 k6 k3 u0 ut uk ur cm ie hs rv y0 y2 y q4 q0 q3
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o6⟩|⟨y0,o6⟩|⟨y0,o6⟩
  ·have oneAll:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k26 2 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k26 3 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    exact FQ.g17 _k34 18 u5 u3 u9 k5 k6 k3 u0 x7 av hg ie hw high.eq wax0 wax1 wax2 y3
   ·obtain ⟨q4,q5⟩:=mixCell
    rcases step53 r (57) with q0|q0
    ·exact FQ.g17 _k34 19 u5 u6 u3 u9 k5 k6 k3 u0 x7 av hg ie high.eq wax0 wax1 q5 q0
    ·rcases h.uCases with q3|⟨q3,q9,o1,y6,t6⟩
     ·rcases h.vCases with q1|⟨q1,y4,y9,o0,w0,m2⟩
      ·rcases step53 k (35) with q7|q7
       ·exact FQ.g16 _k33 5 u5 u6 u3 k5 k6 k3 u0 x7 ie y0 wax0 wax1 q5 q0 q3 q7
       ·exact FQ.g16 _k33 6 u5 u6 u1 u7 k4 k3 u0 x7 y0 wax0 wax1 q5 q0 q3 q1 q7
      ·exact FQ.g17 _k34 20 u5 u6 u7 k5 k6 k3 u0 x7 hg ie high.eq wax0 wax1 q5 q3 q1 y4
     ·exact FQ.g17 _k34 21 u5 u6 u1 u7 k5 k6 k3 u0 um uv hg high.eq wax0 wax1 q5 q9 o1
   ·obtain ⟨q4,q5,y3,o3⟩:=mixCell
    exact FQ.g17 _k34 22 u5 u1 u7 u3 u9 k5 k6 k3 u0 x7 av hg high.eq wax0 wax1 wax3 o3
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (22) with q0|q0
    ·rcases step53 r (44) with q3|q3
     ·exact False.elim (FQ.f8 _k26 4 u3 u4 u9 k5 k6 hg high.eq wax0 q3)
     ·rcases h.uCases with q1|⟨q1,y4,y9,o0,w0⟩
      ·exact FQ.g18 _k37 6 u5 u6 k5 k3 u0 x7 av yn ya hg la high.eq wax0 wax2 y3 q0 q3 q1
      ·exact False.elim (FQ.f9 _k27 0 u2 u3 u4 k5 k6 hg high.eq wax0 q0 y9)
    ·rcases h.uCases with q3|⟨q3,q9,o1,y6,t6⟩
     ·exact FQ.g16 _k33 7 u5 u6 u1 u7 k5 k6 k3 u0 x7 ie y0 wax0 wax2 y3 q0 q3
     ·rcases step53 r (46) with q1|q1
      ·exact False.elim (FQ.f9 _k27 1 u3 k5 k6 hg ie high.eq wax0 q0 o1 q1)
      ·exact FQ.g16 _k33 8 u5 u6 u1 u7 k5 k6 k3 u0 uv y0 wax0 wax2 y3 q3 q9 q1
   ·obtain ⟨q4,q5,y3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4,t5⟩|⟨q0,q8,o2,o4,t5⟩
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 1 q0 q3)
     ·rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
      ·rcases splitGap53 h.modT (by decide) (23) with q7|q7
       ·rcases step53 r (42) with y1|y1
        ·exact False.elim (FQ.f6 _k24 1 u3 u4 u9 hg ie lm y1)
        ·rcases h.vCases with y5|⟨y5,t7,x0,x1,m6,x5⟩
         ·rcases h.uCases with y8|⟨y8,w4,w8,m8,m3⟩
          ·rcases splitGap53 h.modT (by decide) (22) with o5|o5
           ·rcases step53 p (66) with o7|o7
            ·exact FQ.g17 _k34 23 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 y1 y5 y8 o5 o7
            ·rcases step53 k (53) with o8|o8
             ·exact FQ.g17 _k34 24 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 y1 y5 y8 o7 o8
             ·exact FQ.g17 _k34 25 u5 u7 u9 k4 k3 y0 wax1 wax2 q4 y3 q9 q1 y1 y5 y8 o5 o8
           ·rcases step53 a (0) with o7|o7
            ·exact FQ.g17 _k34 26 u5 u7 k4 k3 high.eq y0 wax1 wax2 q4 y3 q9 q1 q7 y1 y5 y8 o7
            ·exact FQ.g17 _k34 27 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y5 y8 o7
          ·exact False.elim (FQ.f6 _k24 2 u2 u3 u4 hg lm q1 w8)
         ·exact False.elim (FQ.f1 _k20 1 q0 m6)
       ·rcases step53 r (42) with y1|y1
        ·exact False.elim (FQ.f6 _k24 1 u3 u4 u9 hg ie lm y1)
        ·rcases h.vCases with y5|⟨y5,t7,x0,x1,m6,x5⟩
         ·rcases h.uCases with y8|⟨y8,w4,w8,m8,m3⟩
          ·rcases step53 p (30) with o5|o5
           ·rcases step53 b (0) with o7|o7
            ·rcases step53 i (0) with o8|o8
             ·exact False.elim (FQ.f8 _k26 5 x9 high.eq high.w5 y0 wax0 q1 y1 o5 o8)
             ·rcases step53 T (99) with t0|t0
              ·rcases step53 p (15) with t1|t1
               ·exact False.elim (FQ.f11 _k29 0 u3 un ie lm high.eq y0 wax0 q9 q1 y1 t0 t1)
               ·rcases step53 k (52) with w6|w6
                ·exact False.elim (FQ.f8 _k26 6 u3 u4 ie lm high.eq y0 wax0 w6)
                ·exact False.elim (FQ.f10 _k28 0 u2 un high.eq y0 wax0 q9 q1 o5 o8 t0 w6)
              ·rcases step53 k (52) with t1|t1
               ·exact False.elim (FQ.f8 _k26 6 u3 u4 ie lm high.eq y0 wax0 t1)
               ·exact FQ.g17 _k34 28 u5 k3 x9 ie high.eq y0 wax0 wax1 wax2 y3 q9 y1 y5 y8 o7 o8 t1
            ·rcases step53 T (99) with o8|o8
             ·rcases step53 p (15) with t0|t0
              ·exact False.elim (FQ.f11 _k29 0 u3 un ie lm high.eq y0 wax0 q9 q1 y1 o8 t0)
              ·rcases step53 k (52) with t1|t1
               ·exact False.elim (FQ.f8 _k26 6 u3 u4 ie lm high.eq y0 wax0 t1)
               ·exact False.elim (FQ.f11 _k29 1 u2 k4 un high.eq y0 wax0 q9 q1 o5 o7 o8 t1)
             ·rcases step53 k (52) with t0|t0
              ·exact False.elim (FQ.f8 _k26 6 u3 u4 ie lm high.eq y0 wax0 t0)
              ·exact FQ.g17 _k34 29 u5 k4 k3 x9 high.eq y0 wax0 wax1 wax2 y3 q9 q1 y1 y5 y8 o7 t0
           ·rcases step53 b (0) with o7|o7
            ·rcases step53 i (0) with o8|o8
             ·rcases step53 k (53) with t0|t0
              ·exact False.elim (FQ.f7 _k25 0 lm high.eq y0 wax0 q1 y1 o8 t0)
              ·exact FQ.g17 _k34 30 u5 u7 u9 k3 x9 y0 wax1 wax2 q4 y3 q1 q7 y1 y5 y8 o7 t0
             ·exact FQ.g17 _k34 31 u5 k3 ie lm high.eq y0 wax0 wax1 wax2 y3 q7 y1 y5 y8 o5 o7 o8
            ·exact FQ.g17 _k35 0 u5 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q1 q7 y1 y5 y8 o5 o7
          ·exact False.elim (FQ.f6 _k24 2 u2 u3 u4 hg lm q1 w8)
         ·exact False.elim (FQ.f2 _k21 3 un q7 m6)
      ·rcases h.uCases with q7|⟨q7,o9,t8,w1,m4⟩
       ·rcases step53 p (48) with y1|y1
        ·rcases step53 T (84) with y5|y5
         ·rcases step53 k (53) with y8|y8
          ·exact False.elim (FQ.f11 _k29 2 u3 un ie lm high.eq high.w5 y0 wax0 q9 y1 y5 y8)
          ·exact FQ.g17 _k35 1 u5 k4 k3 x9 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q7 y1 y5 y8
         ·rcases step53 k (53) with y8|y8
          ·exact FQ.g17 _k35 2 u5 u3 k4 k3 x9 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q1 q7 y8
          ·exact FQ.g17 _k35 3 u5 u4 k4 k3 x9 ie high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y8
        ·rcases step53 k (53) with y5|y5
         ·exact FQ.g17 _k35 4 u5 u3 k4 k3 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 q1 q7 y1 y5
         ·rcases h.vCases with y8|⟨y8,w4,w8,m8,m3,x6⟩
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with o5|o5
           ·exact FQ.g18 _k37 7 u5 u1 u7 k4 k3 x9 ay high.eq y0 wax0 wax1 wax2 y3 q9 q1 q7 y8 o5
           ·rcases step53 T (91) with o7|o7
            ·exact FQ.g18 _k37 8 u5 u1 u7 k4 k3 ya y0 wax0 wax1 wax2 y3 q9 q1 q7 y5 y8 o5 o7
            ·exact FQ.g18 _k37 9 u5 u1 u7 k4 k3 x9 ya hg high.eq wax0 wax1 wax2 y3 q7 y5 y8 o5 o7
          ·exact False.elim (FQ.f1 _k20 1 q0 m3)
       ·rcases step53 k (53) with y1|y1
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with y5|y5
         ·exact False.elim (FQ.f9 _k27 2 u3 ay ie lm high.eq y0 wax0 q1 y1 y5)
         ·rcases step53 r (44) with y8|y8
          ·exact False.elim (FQ.f7 _k25 1 u3 ya hg ie lm q1 y5 y8)
          ·exact FQ.g17 _k35 5 u5 u3 k4 k3 x9 um ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q9 y1 y8
        ·rcases step53 r (44) with y5|y5
         ·exact False.elim (FQ.f5 _k23 0 hg high.eq wax0 t8 y1 y5)
         ·rcases splitGap53 h.q.hp (by decide) (22) with y8|y8
          ·exact FQ.g17 _k35 6 u5 u7 k4 k3 x9 uv high.eq y0 wax0 wax1 wax2 y3 q9 q7 y1 y5 y8
          ·exact FQ.g17 _k35 7 u5 u1 u7 k4 k3 x9 uv high.eq y0 wax0 wax1 wax2 y3 q9 q7 y1 y8
    ·rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
     ·rcases step53 r (42) with q1|q1
      ·exact False.elim (FQ.f7 _k25 2 u3 u4 u9 hg lm high.eq q8 q1)
      ·rcases h.vCases with q7|⟨q7,o9,t8,w1,m4,m5⟩
       ·rcases step53 p (158) with y1|y1
        ·exact False.elim (FQ.f9 _k27 3 u2 u3 u4 high.eq y0 wax0 q8 o4 q3 y1)
        ·rcases step53 k (53) with y5|y5
         ·exact FQ.g17 _k35 8 u5 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 o2 q3 q1 q7 y1 y5
         ·exact FQ.g17 _k35 9 u5 u7 u9 k4 k3 ut y0 wax1 wax2 q4 y3 q0 o4 q3 q1 q7 y5
       ·exact False.elim (FQ.f7 _k25 3 u2 u4 hg high.eq high.w2 q3 q7 o9)
     ·rcases h.vCases with q1|⟨q1,y4,y9,o0,w0,m2⟩
      ·rcases h.highCash64 high with ⟨q7,o9⟩|q7|⟨q7,o9,t8,w1⟩|⟨q7,o9,t8,w1⟩
       ·exact False.elim (FQ.f1 _k20 0 q0 q7)
       ·exact FQ.g17 _k35 10 u5 u1 u7 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 o4 q3 q1 q7
       ·exact FQ.g17 _k35 11 u5 u1 u7 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 q8 q3 q1 w1
       ·exact FQ.g17 _k35 12 u5 u7 k4 k3 ut high.eq y0 wax0 wax1 wax2 y3 q0 q8 q3 q1 t8 w1
      ·exact FQ.g17 _k35 13 u5 u7 k4 k3 x7 ie high.eq y0 wax0 wax1 wax2 y3 o4 q3 q1 y4 m2
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·rcases step53 k (53) with q1|q1
      ·exact False.elim (FQ.f8 _k26 7 u2 lm high.eq y0 wax0 q8 q3 q1)
      ·exact FQ.g17 _k35 14 u5 u7 u9 k4 k3 ut hg high.eq wax0 wax1 wax2 y3 q0 o2 o4 q3 q1
     ·exact False.elim (FQ.f6 _k24 3 u2 u7 high.w2 o2 q3 q9)
    ·exact FQ.g17 _k35 15 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
    ·exact FQ.g17 _k35 15 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k20 1 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (21) with q1|q1
       ·rcases splitGap53 h.modT (by decide) (55) with q7|q7
        ·exact FQ.g17 _k35 16 u5 u6 u3 u9 k4 k3 av lm high.eq high.w2 y0 wax0 y7 q8 q9 q1 q7
        ·rcases step53 r (42) with y1|y1
         ·exact False.elim (FQ.f6 _k24 1 u3 u4 u9 hg ie lm y1)
         ·exact FQ.g17 _k35 17 u5 u6 u4 k4 k3 x9 av lm high.eq high.w2 y0 wax0 y7 q8 q9 q1 y1
       ·rcases h.uCases with q7|⟨q7,o9,t8,w1,m4⟩
        ·exact FQ.g17 _k35 18 u5 u6 u1 u7 k4 k3 x9 ie lm high.eq y0 wax0 y7 q8 q9 q1 q7
        ·rcases step53 k (69) with y1|y1
         ·exact FQ.g17 _k35 19 u5 u6 u3 k4 k3 x9 um ie high.eq high.w5 y0 wax0 y7 q8 q9 q1 y1
         ·exact FQ.g17 _k35 20 u5 u6 u1 u7 k4 k3 x9 uv high.eq y0 eq7 y7 q8 q9 q7 t8 y1
     ·obtain ⟨q0,q8⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (21) with q3|q3
      ·exact FQ.g17 _k35 21 u5 u6 u3 u9 k4 k3 ut ie high.eq high.w2 y0 wax0 y7 q4 o3 q8 q3
      ·exact FQ.g17 _k35 22 u5 u6 u7 k4 k3 ut ie high.eq y0 wax0 y7 q4 q5 y3 o3 q8 q3
     ·obtain ⟨q0,q8⟩:=mixCell
      rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
      ·exact FQ.g17 _k35 23 u5 u6 u7 u9 k4 k3 ut lm high.eq y0 wax0 y7 q4 q5 o3 q8 q3
      ·exact False.elim (FQ.f6 _k24 3 u2 u7 high.w2 y3 q3 q9)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 24 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 24 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
    ·rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k20 1 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k35 25 u5 u6 u1 u7 k4 k3 x9 av ie lm high.eq high.w2 y0 wax1 ge8 q8 q9
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 26 u5 u6 u1 u7 u3 k4 k3 ut high.eq high.w2 y0 wax1 ge8 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 27 u5 u6 u7 k4 k3 ut ie lm high.w2 high.w5 y0 wax1 ge8 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 28 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k35 28 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,q5⟩|q4
   ·exact FQ.g17 _k35 29 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k35 30 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4 q5
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4,t5⟩|⟨q0,q8,o2,o4,t5⟩
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k20 1 q0 q3)
     ·exact FQ.g17 _k35 31 u6 u1 u7 k4 k3 x9 av ie lm high.eq high.w2 y0 o6 y y2 q4 q9
    ·exact FQ.g17 _k36 0 u6 u1 u7 u3 k4 k3 ut high.eq high.w2 y0 o6 y y2 q4 q0 q8 o4
    ·exact FQ.g17 _k36 1 u6 u7 k4 k3 ut ie lm high.w2 high.w5 y0 o6 y y2 q4 q0 q8 o4
    ·exact FQ.g17 _k36 2 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q0 q8 o4
    ·exact FQ.g17 _k36 2 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q0 q8 o4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,q5,y3⟩|q4
   ·exact FQ.g17 _k36 3 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k36 4 u1 u7 u9 k5 k6 k3 u0 x7 av lm high.eq high.w2 y0 o6 y y2 q5
   ·exact FQ.g17 _k36 5 u6 u1 u9 k4 k3 x7 x9 av ie lm high.eq high.w2 y0 o6 y y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k36 6 u6 u1 u7 u9 k5 k6 k3 u0 x7 av cm lm high.eq high.w2 o6 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
end
section
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
namespace _F786_2
open ProximityPrize.SubmissionBinaryLower.FQ.S
def hc:=a (s (s (m 2 v9) (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6))) (m 15 (s z1 v6))) (m 42 v0)
def hd:=m 4 (a (s v3 v4) v7)
def he:=s (s (s (m 5 (a (a (s (m 8 v3) (m 4 v7)) v15) v6)) (m 42 v0)) (k 16)) (m 15 v15)
def hf:=a (a (a (a (a (a (a (m 28032529409 (s v0 v1)) (m 21392090487 v1)) (m (-29999997000) v2)) (m 6489782725 v3)) (m 17647609610 (s v4 v5))) (m (-24137376335) v6)) (m (-4641297136) (s v7 v5))) (m 911403346 v8)
def hg:=s (m 8 v3) (m 4 v7)
def hh:=m 4 (a (s v0 v1) v2)
def hi:=a (a hc (k 21)) (m 15 v15)
def hj:=a (a hc (k 31)) (m 15 v15)
def hk:=m 2 (k 32)
def hl:=m 20 (a (a (s (a (a (s (n v15) (m 12 v7)) (m 8 v4)) (m 10 (s z1 v6))) (m 3 v6)) v0) (k 8))
def hm:=m 20 (a (s (a (a (s (m (-4) v15) (m 20 v7)) (m 16 v4)) (m 19 (s z1 v6))) (m 7 v6)) (k 16))
def hn:=s (s (s (a (m 5 (a (a hg v16) v6)) (m 15 v6)) (m 42 v0)) (k 31)) (m 15 v16)
def ho:=m 3 (k 32)
def hp:=s (a (a (s (m 2 v4) v7) z1) v6) v16
def hq:=m (-2) (k 32)
def hr:=m 20 (a (s (a (s (m 3 v4) (m 2 v15)) (m 2 (s z1 v6))) v6) z1)
def hs:=s (m 4 v11) (m 2 (a v4 v0))
def ht:=s (a (m 3 v6) v2) (m 2 v0)
def hu:=m 5 (k 32)
def hv:=s (s hg (k 34)) (m 31 v0)
def hw:=s v4 v6
def hx:=m 20 (s (a (a v15 (m 3 (s z1 v6))) v6) (m 4 v7))
def hy:=m 20 (s (a (a (m 2 (s z1 v6)) v4) z1) (m 2 v7))
def hz:=a (a hg v15) v6
def hA:=m 2 v11
def hB:=m 4 (a (s v4 v7) v5)
def hC:=m 20 (s (a (m 3 (s z1 v6)) v2) (m 2 v0))
def hD:=m (-3) (k 32)
def hE:=m (-6) (k 32)
def f7:=L (k 2) v0
def f8:=L v0 z0
def g1:=L hk v0
def gF:=E v0 (k 32)
def gL:=L (a (s v0 (m 2 v1)) z1) v2
def gT:=L v2 (s v0 (m 2 v1))
def d3:=L hh z0
def dU:=E hh hk
def fF:=L ho hh
def eI:=E hh (k 32)
def f9:=L hk hh
def el:=L hh (k 32)
def ep:=L hu hh
def et:=L (m 7 (k 32)) hh
def r:=L z0 v0
def fJ:=E v1 (s (a (m 2 v2) v0) v3)
def fM:=E v2 hk
def fP:=L z0 (s (a (s (m 2 v3) v1) v4) v0)
def fR:=L (m 2 (a (k 20) z1)) (s v3 v4)
def fU:=L v3 (k 42)
def dh:=L v0 z1
def g4:=L (k 32) v1
def g9:=E v2 (s (a (m 2 v1) v3) v4)
def gf:=E (m 4 (a (s v5 v4) v2)) hu
def gl:=E v3 z1
def gu:=L (k 4) (s (m 2 v5) v2)
def gC:=L (s v4 v0) (m 2 (k 11))
def bi:=L z0 v1
def gD:=L v2 (s (a (m 2 v3) v1) (m 4 v4))
def gE:=L (s (a (a (s (m 2 v3) v2) z1) v0) v5) (s (a (m 3 v0) v4) (m 2 v1))
def gG:=E v4 z1
def gH:=E v5 z1
def eE:=L (a v2 v1) z1
def d2:=L z0 v3
def gI:=G (m 2 (s (m 3 v4) (m 2 v5))) (a (m 3 (s v3 v2)) v0)
def gJ:=E v5 hk
def gK:=L (s v4 v0) (m 2 (k 20))
def eF:=L (a v1 v0) z1
def d:=L z0 v2
def eG:=L (a (s (m 4 v0) (m 3 v1)) v3) (s (m 2 v4) v5)
def dl:=L (k 32) v6
def fB:=L (a v7 z1) v5
def eH:=E v5 (s (a (m 2 v6) v2) v7)
def gM:=E hB (m 0 (k 32))
def gN:=E hB (m 1 (k 32))
def gO:=E hB ho
def gP:=L v7 (k 28)
def gQ:=L (a (s (m 4 v1) (m 3 v2)) v3) (s (m 2 v4) v5)
def gR:=E v5 (s (a (m 2 v6) v7) v8)
def gS:=E (m 4 (a (s v4 v8) v5)) ho
def gU:=L (s v8 v0) (m 2 (k 14))
def gV:=L (k 3) v7
def B:=L z0 v4
def gW:=L (a (s (m 4 v1) (m 3 v2)) v4) (s (m 2 v5) v6)
def gX:=L (k 32) v7
def gY:=E v6 (s (a (m 2 v7) v3) v8)
def gZ:=E (m 4 (a (s v5 v8) v6)) hu
def h0:=L (s v8 v0) (m 2 (k 10))
def h1:=L (a (s (m 4 v0) (m 3 v3)) v2) (s (m 2 v4) v5)
def h2:=L (a v3 v0) v7
def h3:=E v5 (s (a (m 2 v6) v1) v8)
def h4:=E (m 4 (a (s v4 v8) v5)) hu
def h5:=L v8 (k 22)
def h6:=L (m 2 (a (k 10) z1)) (s v8 v7)
def e:=T (a (a (a (a (a (a hf (m 650315724 v9)) (m 776771406 v10)) (m 100 v11)) (m 1079450622 v12)) (m 350945083 v13)) (m 402530543 v14)) z0
def c:=L z0 v8
def fC:=L (s (s (m 2 v7) v4) (m 6 v0)) (m 4 v3)
def b:=L v1 v0
def q:=L z0 v11
def o:=L z0 v9
def x:=L z0 v10
def be:=L z0 v5
def fD:=L (a v6 v5) (a v4 v0)
def A:=L (a (a v6 (m 2 v2)) (m 2 v5)) v4
def y:=L (a v6 (m 2 v2)) (a (s v4 v7) v0)
def fE:=E (a (s v3 v4) v7) z0
def g:=L z0 v12
def bf:=L z0 v13
def h7:=L z0 v14
def N:=L (k 32) v11
def bj:=L (m 0 (k 32)) v14
def f:=L (n (k 32)) v12
def V:=L (a (a v6 v0) v2) z1
def l:=E hd (k 32)
def t:=L (m (-4) (k 32)) v13
def w:=L hD v14
def dV:=L (m 4 (a (k 17) z1)) (s v10 (m 2 v5))
def h8:=L (a z0 z1) v7
def cv:=L v5 z0
def j:=L (m 2 v5) v10
def bk:=L (a v2 v5) z1
def dW:=L v5 (a v3 v0)
def eJ:=L (m 2 v2) (a v3 v0)
def eK:=L z0 (a (a v3 v7) v0)
def fG:=L hd (n (k 32))
def eL:=L (m 3 hd) v13
def h9:=L hq v14
def ha:=L hd hq
def hb:=L (a hE (m 1 hd)) v14
def h:=L z0 v6
def cV:=L z0 v15
def cy:=L (s (m 2 v7) (m 2 v0)) v15
def bv:=L hz (s (a (k 34) (m 31 v0)) z1)
def cz:=L (s (a (a (s (m 5 hz) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def fa:=L (s v10 (m 2 v5)) (m 4 (k 17))
def dC:=L (a v2 (m 3 v5)) v15
def fb:=L v7 z0
def fc:=L z1 v5
def W:=L (a v0 v2) z1
def J:=L (a (s (m 4 v2) (m 3 v0)) v1) (s (m 2 v3) v7)
def b0:=L v15 (a (a (m 2 v4) v0) z1)
def z:=L v10 z0
def db:=L v3 (s v15 (m 2 v7))
def dc:=L (a v4 (m 2 v7)) (m 2 v15)
def em:=L (s he (m 20 (s (a (k 3) v2) (m 2 v0)))) (m 2 v9)
def br:=L v15 z1
def cW:=L z0 (a hi hC)
def en:=L z0 (a hi hy)
def fd:=L z0 (a hi hr)
def eo:=L z0 (a (m 6 hi) hl)
def fe:=L z0 (a (m 12 hi) hm)
def bL:=L v6 v4
def cX:=L (s he (m 20 (s (a v15 (k 3)) (m 4 v7)))) (m 2 v9)
def ff:=L z0 (a hi hx)
def er:=L (s he (m 20 (a (s (m 3 v4) (m 2 v15)) (k 3)))) (m 2 v9)
def bQ:=L (s he (m 10 (a (s (s (m 7 v15) (m 12 v7)) (m 4 v4)) (k 3)))) (m 2 v9)
def es:=L z0 (a hj hC)
def fg:=L z0 (a hj hx)
def dD:=L v7 (a v4 v0)
def fh:=L z0 (a hj hr)
def eu:=L z0 (a (m 6 hj) hl)
def ev:=L z0 (a (m 12 hj) hm)
def ca:=L (s he (m 20 (a (s (s (m 3 v15) (m 5 v7)) (m 2 v4)) z1))) (m 2 v9)
def cE:=L (a (a hv v15) v6) v9
def ci:=L (s (a (s (m 5 hz) (m 40 v4)) (m 10 v15)) (k 2)) (m 3 (a (a v9 (k 34)) (m 31 v0)))
def fi:=L z0 (a hj hy)
def fH:=L (a (s (m 5 hz) (m 18 v10)) (m 10 v5)) v9
def ct:=E hd hk
def cA:=L (m (-8) (k 32)) v13
def bR:=L hE v14
def fI:=L (s (m 5 hv) (m 40 v4)) (m 3 (a (a v9 (m 8 v10)) (m 4 v5)))
def ew:=L ho hd
def fj:=L (m (-12) (k 32)) v13
def i:=T (a (a (a (a (a (a (a (a hf (m 27961902516 v6)) (m 650315724 v9)) (m 776771406 v10)) (m (-9891485494) v11)) (m 100 v12)) (m 1079450622 v13)) (m 350945083 v14)) (m 402530543 v15)) z0
def D:=L (n (k 32)) v13
def cb:=L v5 z1
def bC:=L (s v11 (k 32)) v8
def M:=L (a v0 v2) v6
def dE:=L (a (m (-12) (k 32)) (m 3 hd)) v14
def cY:=L (s hA v0) v4
def fK:=L z0 hd
def bc:=L hE v15
def bM:=L (m (-12) (k 32)) v14
def cZ:=L hk v11
def cu:=E v8 v11
def dd:=E v11 ho
def de:=L hA (m 3 v8)
def ey:=L (m 4 (k 32)) v11
def ez:=L (m 4 (k 32)) v8
def fL:=L v6 (s (a (s (s (a (s (m 2 v3) v7) (m 4 v0)) (m 4 v2)) v1) v4) v7)
def dF:=L v11 v4
def dG:=L (a (k 32) v6) v4
def fN:=L hk hd
def fk:=L (s (m 3 hd) (m 15 (k 32))) v14
def df:=L (m 2 v5) (a v4 v0)
def bS:=L (m 3 v7) (s (a (m 2 v4) (m 3 v0)) (m 4 v2))
def eA:=L (m 2 v2) v4
def bb:=E v11 (k 32)
def fO:=L (m 4 (k 32)) v13
def dH:=L (m 9 (k 32)) v14
def fl:=L (m 6 (k 32)) v15
def dI:=E hd hu
def cB:=L (m 0 (k 32)) v15
def bD:=L v2 z0
def eB:=L (m 2 (a (k 11) z1)) hw
def fQ:=L (n v0) v3
def cj:=L (a (a hv v16) v6) v9
def U:=L (a v2 (m 3 v5)) v16
def fm:=L (a hE (m 1 hd)) v15
def bd:=L z0 v16
def fo:=L hd z0
def d0:=L (a hA v16) (a v7 v4)
def eC:=L v7 v4
def fS:=L hu hd
def bN:=L (m (-4) (k 32)) v14
def dg:=L (m 7 (k 32)) hd
def fp:=L (m (-5) (k 32)) v14
def dJ:=L hs v16
def fT:=L v16 (k 32)
def dK:=L (m (-4) (k 32)) v15
def dL:=L hk v13
def fq:=L hk v14
def fV:=L v16 hk
def fW:=L v16 ho
def fX:=L (a v4 z1) v7
def I:=E v7 (s (a hA v16) v4)
def fY:=L (m (-9) (k 32)) v14
def fr:=E hd ho
def fZ:=L (m 2 (a (k 14) z1)) hw
def g0:=E hd (m 4 (k 32))
def bT:=L hq v15
def fs:=L (a v6 v1) (a (a (s (s (a (s (m 2 v3) v7) (m 3 v0)) (m 4 v2)) v1) v16) v0)
def g2:=L (a (k 22) z1) v4
def ft:=L hw (m 2 (k 11))
def g3:=L (k 2) v10
def fu:=L (k 3) v16
def fv:=E v2 z1
def fw:=E v16 z1
def cF:=L v6 z1
def cc:=L v7 (s (a (m 2 v4) v0) (m 4 v2))
def bU:=E hd (m 6 (k 32))
def bV:=L hD v15
def ck:=L (s (a (a (s (m 5 (a (a hg v16) v6)) (m 4 v10)) (m 10 v5)) (m 48 v0)) (k 28)) v9
def g5:=L hw (m 2 (k 10))
def bm:=G (m 2 (s (m 3 v4) hA)) (a (m 3 (s v16 v0)) v6)
def eD:=L (m 2 (a (k 10) z1)) hw
def g6:=L (s v10 (m 2 v5)) (m 4 (k 10))
def di:=L (m 5 v7) (a (a (s (a (m 4 v11) (m 4 v4)) (m 2 v6)) (m 5 v0)) (k 2))
def g7:=L v3 (k 26)
def g8:=L (a (k 26) z1) v3
def dj:=L z0 (s (a (s (m 2 v4) v7) v6) v16)
def d1:=L (s hn (m 20 hp)) (m 2 v9)
def ga:=L v9 (k 53)
def gb:=L v6 z0
def dM:=L ht hp
def gc:=L (a (k 53) z1) v9
def gd:=L (a z0 z1) v6
def dN:=L (k 2) ht
def dO:=L (s hn (m 20 ht)) (m 2 v9)
def dP:=L hp z0
def dQ:=L (s (s (a (m 5 (a (a hg v16) v6)) (m 35 v6)) (k 25)) (m 21 v0)) v9
def dR:=L (m (-8) (k 32)) v14
def dS:=L (m 8 (k 32)) hd
def cG:=E v11 hk
def gg:=L hd (m 9 (k 32))
def gh:=E hd (m 10 (k 32))
def dk:=L (m 11 (k 32)) hd
def gi:=L hw (m 2 (k 21))
def gj:=L (m 2 (a (k 21) z1)) hw
def gk:=L (a (k 42) z1) v4
def gm:=L hd (m 15 (k 32))
def gn:=L (m 17 (k 32)) hd
def cH:=L (m 4 (s (s (a v16 hA) v7) v4)) v17
def go:=L v17 (k 32)
def gp:=L v17 hk
def gq:=L v17 ho
def dT:=L (s v17 (k 32)) v13
def gr:=L (s v16 (k 32)) v13
def gs:=L (a hq (m 2 v16)) v15
def fx:=L (a hD (m 3 v17)) v14
def gv:=L hs v17
def gw:=L z0 (s v16 v17)
def gx:=L (s v16 v17) v16
def gy:=L hw (m 2 (k 14))
def gz:=L (a (k 28) z1) v4
def fy:=L (a hq (m 2 v17)) v15
def fz:=L (a hD (m 3 v18)) v14
def gA:=L (m 4 (s (s (a v16 hA) v7) v4)) v18
def fA:=L hs v18
def gB:=L (a hq (m 2 v18)) v15
def b1:Int:=3645613384
def b2:Int:=400
def b3:Int:=1403780332
def b4:Int:=1610122172
def b5:Int:=26561755688
def b6:Int:=4317802488
def b7:Int:=1200
def b8:Int:=12953407464
def b9:Int:=4211340996
def ba:Int:=4830366516
def bg:Int:=10936840152
def bh:Int:=3901894344
def bl:Int:=39018943440
def bn:=-19496097205
def bo:Int:=21056704980
def bp:Int:=24151832580
def bq:Int:=6000
def bs:Int:=26012624948
def bt:Int:=64767037320
def bu:Int:=79685267064
def bw:Int:=18228066920
def bx:Int:=260126249480
def bz:Int:=46606284360
def bA:Int:=78037874844
def bB:Int:=7803788688
def bE:Int:=153013094888
def bF:Int:=2000
def bG:Int:=21589012440
def bH:Int:=229471570860
def bI:Int:=341673957916
def bJ:Int:=7018901660
def bK:Int:=8050610860
def bO:Int:=132808778440
def bP:Int:=3107085624
def bW:Int:=1300631448
def bX:Int:=22905539324
def bY:Int:=54684200760
def bZ:Int:=68716617972
def cd:Int:=114527696620
def ce:Int:=130063124740
def cf:Int:=2601262896
def cg:Int:=4660628436
def ch:Int:=6476703732
def cl:Int:=2105670498
def cm:Int:=2415183258
def cn:Int:=24795331032
def co:Int:=412286765484
def cp:Int:=423221666352
def cq:Int:=52601421752
def cr:Int:=5468420076
def cs:Int:=9321256872
def cw:Int:=2792811547
def cx:Int:=52025249896
def cC:Int:=114264092301
def cD:Int:=26012620936
def cI:=-97480486025
def cJ:Int:=1142155494584
def cK:Int:=156761375512
def cL:Int:=185665506984
def cM:Int:=19469348175
def cN:Int:=200600069132
def cO:Int:=20373285357
def cP:Int:=311796996704
def cQ:Int:=45894314172
def cR:Int:=60362554276
def cS:Int:=6503156237
def cT:Int:=69235253396
def cU:Int:=776771406
def d4:Int:=150450051849
def d5:Int:=22947157086
def d6:Int:=35160947620
def d7:Int:=44524319444
def d8:Int:=50150017283
def d9:Int:=601800207396
def da:Int:=650315724
def dm:Int:=1079450622
def dn:Int:=12950691996
def dp:Int:=136008372052
def dq:Int:=1424863892
def dr:Int:=1822806692
def ds:Int:=2158901244
def dt:Int:=350945083
def du:Int:=402530543
def dv:Int:=610111285152
def dw:Int:=6640438922
def dx:Int:=664795485912
def dy:Int:=701890166
def dz:Int:=78037862808
def dA:Int:=805061086
def dB:Int:=911403346
def dX:=-601800207396
def dY:Int:=13280877844
def dZ:Int:=133604681832
def e0:Int:=135568504756
def e1:Int:=166904624233
def e2:Int:=194693481750
def e3:Int:=19509471720
def e4:Int:=203732853570
def e5:Int:=208553911914
def e6:Int:=228528184602
def e7:Int:=239619020596
def e8:Int:=266031574392
def e9:Int:=41044042504
def ea:Int:=49671206704
def eb:Int:=58488291615
def ec:Int:=612810971440
def ed:Int:=626031538392
def ee:Int:=6503149216
def ef:Int:=679838142420
def eg:Int:=70536948404
def eh:Int:=75739474196
def ei:Int:=83543262884
def ej:Int:=96549585388
def ek:Int:=99687959520
def eM:=-19649026693
def eN:=-54684200760
def eO:=-58488291615
def eP:=-97480475995
def eQ:Int:=116580667176
def eR:Int:=128352446922
def eS:Int:=135568480684
def eT:Int:=141251156168
def eU:Int:=144824258010
def eV:Int:=193099146704
def eW:Int:=211319328644
def eX:Int:=263007036544
def eY:Int:=263007108760
def eZ:Int:=293439152488
def f0:Int:=367686498612
def f1:Int:=388154963792
def f2:Int:=398426335320
def f3:Int:=516939983508
def f4:Int:=519898028384
def f5:Int:=717167403576
def f6:Int:=758565914684
@[reducible] def c0:List FQ.C:=[p [f7,f8] [1,1],p [f8,f7] [1,1],p [g1,gF] [1,1]]
@[reducible] def c1:List FQ.C:=[p [gL,gT] [1,1],p [d3,dU] [1,-1],p [d3,fF] [1,1],p [eI,d3] [-1,1],p [eI,dU] [1,-1],p [eI,fF] [1,1],p [f9,d3] [1,1],p [f9,el] [1,1],p [ep,d3] [1,1],p [ep,el] [1,1],p [ep,dU] [1,1],p [et,d3] [1,1],p [et,el] [1,1],p [et,dU] [1,1]]
@[reducible] def c2:List FQ.C:=[p [r,fJ,fM,fP,fR,fU] [2,-1,-2,1,1,4]]
@[reducible] def c3:List FQ.C:=[p [dh,g4,g9,gf,gl,gu,gC] [10,12,-6,1,-6,2,10],p [dh,bi,gD,gE,gG,gH] [2,1,1,1,-3,1],p [dh,bi,eE,d2,gI,gJ,gK] [5,3,3,3,1,-4,6]]
@[reducible] def c4:List FQ.C:=[p [r,eF,d,d2,eG,dl,fB,eH,gM] [14,6,1,2,2,2,5,-1,1],p [r,eF,d,d2,eG,dl,fB,eH,gN] [14,6,1,2,2,2,5,-1,1],p [r,eF,d,d2,eG,dl,eH,gO,gP] [14,6,6,2,2,12,-6,1,10]]
@[reducible] def c5:List FQ.C:=[p [dh,bi,eE,d2,gQ,dl,gR,gS,gU,gV] [10,14,6,2,2,12,-6,1,10,6],p [dh,bi,eE,d2,B,gW,gX,gY,gZ,h0] [10,14,6,6,2,2,12,-6,1,10],p [r,bi,d,h1,dl,h2,h3,h4,h5,h6] [14,6,2,2,12,6,-6,1,16,6]]
@[reducible] def c6:List FQ.C:=[p [e,c,r,fC,b,q,o,x,be,fD,A,y,fE,g,bf,h7] [1,dB,1123632791,3200,dw,100,da,cU,3868941039,9137377835,3868937839,11131060661,-6489769925,dm,dt,du],p [e,c,r,fC,b,o,x,be,fD,A,y,fE,g,bf,N,bj] [1,dB,1123632791,3200,dw,da,cU,3868941039,9137377835,3868937839,11131060661,-6489769925,dm,dt,100,du],p [e,c,f,d,B,b,q,o,V,y,l,t,w,dV,h8,cv] [4,b1,b6,67608450984,5490635696,b5,b2,cf,5490571696,91058933644,-6489782725,b3,b4,bP,46534614200,45811078648],p [e,c,f,r,b,q,o,j,bk,dW,V,eJ,eK,fG,eL,h9] [6,cr,ch,eR,39842633532,600,bh,cg,13012000534,55704617438,eU,11081861728,bA,20154402921,cl,cm],p [e,c,f,r,b,o,j,bk,dW,V,eJ,eK,fG,eL,N,bj] [6,cr,ch,eR,39842633532,bh,cg,13012000534,55704617438,eU,11081861728,bA,20154402921,cl,600,cm],p [e,c,f,r,b,q,o,j,bk,dW,V,eJ,eK,eL,ha,hb] [6,cr,ch,eR,39842633532,600,bh,cg,13012000534,55704617438,eU,11081861728,bA,cl,17739219663,cm]]
@[reducible] def c7:List FQ.C:=[p [e,c,f,h,d,cV,b,q,A,y,cy,l,t,w,bv,cz,fa] [172,cK,cL,5121906445528,0xb23e98c4748,112900519170,cJ,17200,873083886404,7831350878352,456199891222,-1417261477959,cR,cT,9828887752,111854304528,313812536280],p [e,c,f,h,B,b,q,o,dC,V,A,l,t,w,bv,cz,fb] [116,105722788136,125216272152,516822841813,5188659631773,770290914952,11600,52910253210,318995409530,2834521931816,163241155327,-826194518085,40709629628,46693542988,206363555660,22526370774,5119150178236],p [e,c,f,h,d,b,q,o,A,y,cy,l,t,w,bv,dV,fc] [172,cK,cL,369399134536,3799968159304,cJ,17200,111854304528,2154997660520,2324986161132,e9,-361148742183,cR,cT,e9,dZ,2340118939176],p [e,c,f,d,W,J,q,b0,o,j,V,l,t,w,bv,z,db] [1,dB,dm,392242088456,381366329131,dw,100,99266895773,da,cS,14314000637,-45221545484,dt,du,9823375698,5726384831,109090271471],p [e,c,f,d,B,b,q,j,V,y,l,t,w,z,dc,em,br] [4,b1,b6,30540454716,80095845058,b5,b2,bs,3539624524,86506723576,bn,b3,b4,bX,18027741374,bW,49061797228],p [e,c,f,h,d,b,q,b0,o,j,V,y,l,t,w,z,cW] [20,bw,bG,718228293134,f6,bO,bF,65031562370,2006,ce,eX,ec,eP,bJ,bK,cd,cS],p [e,c,f,h,d,W,B,b,q,b0,j,y,l,t,w,z,en] [4,b1,b6,13006386504,73675330560,cq,cD,b5,b2,13006314480,bs,eg,bn,b3,b4,bX,bW],p [e,c,f,h,d,W,B,b,q,j,y,l,t,w,z,dc,fd] [4,b1,b6,52025329944,ek,cq,ee,b5,b2,bs,ei,bn,b3,b4,bX,e3,bW],p [e,c,f,h,d,W,B,b,q,b0,j,y,l,t,w,z,eo] [4,b1,b6,17341824664,73675330560,cq,cD,b5,b2,8670876320,bs,eg,bn,b3,b4,bX,216771908],p [e,c,f,h,d,W,B,b,q,b0,j,y,l,t,w,z,fe] [4,b1,b6,26012700984,91017083200,cq,cD,b5,b2,4335438160,bs,79207824724,bn,b3,b4,bX,108385954],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,bv,cX,br] [172,cK,cL,2628595959712,cJ,17200,dZ,1279563075652,0xf06ad8c1b0,1634835243412,945164498588,-863192481111,cR,cT,12430150648,55927152264,1665384417272],p [e,c,f,h,d,W,b,q,b0,j,y,l,t,w,z,cX,cW] [20,bw,bG,455221241545,758565926720,263007088700,bO,bF,65031592460,ce,612810951380,cI,bJ,bK,cd,1003,cS],p [e,c,f,h,d,b,q,b0,x,be,V,A,y,l,t,w,ff] [4,b1,b6,39595171272,47662685552,b5,b2,bl,bP,cx,26588792792,cx,18511690484,bn,b3,b4,bW],p [e,c,f,h,d,b,q,x,be,V,A,y,l,t,w,cX,fd] [4,b1,b6,88368850572,138706886912,b5,b2,bP,cD,39595107272,39018935416,eg,bn,b3,b4,da,da],p [e,c,f,h,d,b,q,b0,x,j,V,A,y,l,t,w,eo] [4,b1,b6,95955867352,125700572432,b5,b2,8670876320,3107081612,4012,cq,cD,eg,bn,b3,b4,216771908],p [e,c,f,h,d,B,b,q,b0,j,V,y,l,t,w,z,fe] [4,b1,b6,78614122736,91017083200,cD,b5,b2,4335438160,bs,cq,79207824724,bn,b3,b4,bX,108385954],p [e,c,f,h,d,B,b,q,j,V,y,l,t,w,z,dc,er] [4,b1,b6,46098336536,ek,ee,b5,b2,bs,cq,ei,bn,b3,b4,bX,e3,bW],p [e,c,f,B,b,q,x,bL,be,A,l,t,w,bv,bQ,es,br] [4200,3827894053200,4533692612400,0x74ad053084dd,27889843472400,420000,3262439905200,21105526563865,74711567493860,64669039942330,-22997683881890,1473969348600,1690628280600,1263390908320,1198758396167,e1,96306327027370],p [e,c,f,h,d,W,b,q,b0,j,y,l,t,w,z,bQ,cW] [20,bw,bG,455221035930,758565625820,263007088700,bO,bF,65031712820,ce,612810790900,cI,bJ,bK,cd,2006,6503155234],p [e,c,f,B,b,q,x,bL,be,A,l,t,w,bv,bQ,fg,br] [1240,1130140149040,1338518771280,34552854833185,8234144263280,124000,963196543440,4832335753855,21072168812240,18599998140000,-6662626956190,435171902920,499137873320,309418411320,236291124647,e1,23601010287430],p [e,c,f,h,B,b,q,b0,j,V,y,l,t,w,z,ff,en] [20,bw,bG,107013049600,203738435240,bO,bF,138706902960,ce,189331778200,205334080900,cI,bJ,bK,cd,3683766528,2819390712],p [e,c,f,d,W,B,b,q,j,y,dD,l,t,w,z,bQ,fh] [44,40101747224,47495827368,264161843472,539596695832,286138830296,292179312568,4400,286138874428,522282507820,357674440464,-214457069255,15441583652,17711343892,251960932564,bh,10405051584],p [e,c,f,B,b,q,x,bL,be,A,l,t,w,bv,bQ,eu,br] [14640,0xc22a57f0160,0xe5f7590cda0,398147692027150,97216025818080,1464000,0xa57bc0cbca0,78050416787730,0xe2455d0886a0,0xc7b99aaf0ac0,-78446621967620,5137836015120,5893047149520,3545453098660,3758883354282,e1,303841400213220],p [e,c,f,d,W,B,b,q,b0,j,y,dD,l,t,w,z,eo] [4,b1,b6,38991681232,cq,cD,b5,b2,8670876320,bs,53195123740,17341824664,bn,b3,b4,bX,216771908],p [e,c,f,B,b,q,x,bL,be,A,l,t,w,bv,bQ,ev,br] [32240,29383643875040,34801488053280,886690901966500,0xc2b630570360,3224000,25043110129440,0xa153c537980c,547876389118240,483599951640000,-0x9d8cdb567e0c,0xa4a5aef1650,0xbcd94539310,8044878694320,8480233980084,e1,677050024681720],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,bv,ca,br] [172,cK,cL,5099795710912,cJ,17200,dZ,1253550446692,2645367736816,2441226741172,138773000828,-915217739031,cR,cT,38442779608,55927152264,3876457878872],p [e,c,f,h,d,W,b,q,b0,j,y,l,t,w,z,ca,cW] [20,bw,bG,455221076050,758565726120,eY,bO,bF,65031692760,ce,612810831020,cI,bJ,bK,cd,2006,6503155234],p [e,c,f,d,W,B,b,q,b0,j,y,dD,l,t,w,z,en] [4,b1,b6,47662557552,cq,cD,b5,b2,13006314480,bs,57530561900,13006386504,bn,b3,b4,bX,bW],p [e,c,f,h,d,W,B,b,q,j,y,l,t,w,z,ca,fh] [20,bw,bG,172334026980,498439797600,eY,130063104680,bO,bF,ce,417716314420,cI,bJ,bK,cd,1950947172,4552210068],p [e,c,f,h,d,cV,b,q,cE,A,y,cy,l,t,w,cz,fa] [124,113014014904,133851877128,3274923764848,8088156837032,122880447006,823414426328,12400,9828887752,639261457020,5264816775496,240999750866,-928943660219,43517190292,49913787332,70810262024,186921393752],p [e,c,f,d,B,cV,b,q,cE,be,A,y,l,t,w,dV,fb] [4,b1,b6,67896496888,23411430064,cf,b5,b2,cf,132226981896,89019030272,4929212172,-11692308517,b3,b4,bP,70810262024],p [e,c,f,h,d,b,q,o,cE,A,y,cy,l,t,w,dV,fc] [172,cK,cL,369399134536,3799968159304,cJ,17200,70810262024,e9,2154997660520,2324986161132,e9,-361148742183,cR,cT,dZ,2340118939176]]
@[reducible] def c8:List FQ.C:=[p [e,c,f,h,d,W,b,q,dC,A,y,cy,l,t,w,ci,cz] [4,b1,b6,37995596420,204334849554,61326280358,b5,b2,7767706036,10477208864,117143216716,5238608444,-20339135085,b3,b4,608163830,cU],p [e,c,f,d,W,b,q,b0,x,j,V,A,l,t,w,ci,db] [2,dr,ds,5319652292,6206302234,dY,200,41771631442,1553540806,2006,33100723122,13006310468,eM,dy,dA,433543816,48274788682],p [e,c,f,h,d,W,b,q,b0,o,j,y,l,t,w,z,cW] [20,bw,bG,455221256590,f6,eX,bO,bF,65031562370,2006,ce,ec,eP,bJ,bK,cd,cS],p [e,c,f,r,d,B,b,q,x,be,A,y,l,t,w,cX,br] [4,b1,b6,12430150648,60092708200,58528479160,b5,b2,bP,91044065336,71534657616,18511690484,bn,b3,b4,bW,bl],p [e,c,f,h,B,b,q,j,A,y,l,t,w,z,bQ,es,br] [40,36456133840,43178024880,142667392905,0xe990ac907a,265617556880,4000,211252502930,48873746550,631695454160,-194960972050,14037803320,16101221720,180181646690,4949388409,8056926071,476520333430],p [e,c,f,h,B,b,q,x,be,A,y,l,t,w,fg,fi,br] [20,bw,bG,12347160500,411798789680,bO,bF,15535428120,30455279200,145290764340,154709205660,cI,bJ,bK,4949388409,1553768831,164019340580],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,bQ,eu,br] [500,455701673000,539725311000,0x9329fa0fbc4,3320219461000,50000,388385703000,0xeca8825fd8,1405936065680,3954546151340,3545453098660,-2437012150625,175472541500,201265271500,65895818148,16113852142,5916219537520],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,bQ,ev,br] [520,473929739920,561314323440,0x9b35335c11c,3453028239440,52000,403921131120,1166671168860,791837259200,3777559872840,4022439347160,-2534492636650,182491443160,209315882360,72398975388,8056926071,6114195073880],p [e,c,f,h,B,b,q,j,A,y,l,t,w,z,ca,es,br] [60,bY,bt,77892908110,1628466622600,f2,bq,242637928260,147551445960,848555413060,-292441458075,bo,bp,196031643900,9898776818,9610694902,789021326280],p [e,c,f,h,d,b,q,b0,j,V,y,l,t,w,z,ca,cW] [20,bw,bG,718228184810,758565726120,bO,bF,65031692760,ce,eY,612810831020,cI,bJ,bK,cd,2006,6503155234],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,ca,fi,br] [60,bY,bt,1321931734630,f2,bq,bz,210427938950,91365837600,435872293020,464127616980,-292441458075,bo,bp,9898776818,9610694902,789021326280],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,ca,eu,br] [380,346333271480,410191236360,8292145195140,2523366790360,38000,295173134280,1220585506160,963078100880,2952738420500,2747261009500,-1852129234475,133359131540,152961606340,65895818148,9610694902,4997135066440],p [e,c,f,B,b,q,x,bL,be,A,y,l,t,w,ca,ev,br] [b2,364561338400,431780248800,8844913880540,2656175568800,40000,310708562400,1370817276660,609105584000,2905815286800,3094184113200,-1949609720500,140378033200,161012217200,72398975388,4805347451,5260142175200],p [e,c,f,h,d,B,cV,b,o,A,y,l,t,N,bj,bv,cz] [172,cK,cL,1297926319932,5341653339260,490634173366,198728637922,cJ,78453134070,951537020474,4299289391156,-676517933019,cR,17200,cT,31722785632,33401170458],p [e,c,f,d,W,J,b0,o,j,V,l,t,N,bj,bv,z,db] [1,dB,dm,392242088456,381366329131,dw,99266895773,da,cS,14314000637,-45221545484,dt,100,du,9823375698,5726384831,109090271471],p [e,c,f,h,d,b,b0,o,j,V,y,l,t,N,bj,z,em] [20,bw,bG,425586262469,f6,bO,65031562370,2006,ce,eX,ec,eP,bJ,bF,bK,cd,cS],p [e,c,f,h,d,b,b0,x,be,V,A,y,l,t,N,bj,cX] [4,b1,b6,7079385072,47662685552,b5,bl,bP,cx,26588792792,cx,18511690484,bn,b3,b2,b4,bW],p [e,c,f,h,d,B,b,j,V,y,l,t,N,bj,z,dc,er] [4,b1,b6,46098336536,ek,ee,b5,bs,cq,ei,bn,b3,b2,b4,bX,e3,bW],p [e,c,f,d,W,B,b,b0,j,V,l,t,N,bj,bv,z,bQ] [12,bg,b8,110677815894,208917127453,61281079090,bu,303773155661,bA,261760652441,-75245075333,b9,b7,ba,8378391859,bZ,bh],p [e,c,f,W,B,b,b0,j,V,A,l,t,N,bj,bv,z,ca] [12,bg,b8,30018231946,12569471197,bu,271257369461,16319952471,206545887308,61717922373,-62238760853,b9,b7,ba,1875234619,6998695599,bh],p [e,c,f,h,d,B,cV,b,o,cE,A,y,l,t,N,bj,cz] [172,cK,cL,1297926319932,5341653339260,490634173366,198728637922,cJ,46730348438,31722785632,951537020474,4299289391156,-676517933019,cR,17200,cT,33401170458],p [e,c,f,h,d,cV,b,V,A,y,cy,l,t,N,bj,ci,fH] [12,bg,b8,314968293332,540246984372,1294612992,bu,279521724012,75448636824,234913975356,37724330448,-48934294495,b9,b7,ba,2428647028,517847604],p [e,c,f,d,W,b,b0,x,j,V,A,l,t,N,bj,ci,db] [2,dr,ds,5319652292,6206302234,dY,41771631442,1553540806,2006,33100723122,13006310468,eM,dy,200,dA,433543816,48274788682],p [e,c,f,b,b0,bL,j,V,A,y,l,t,N,bj,ci,z,bQ] [220,200508736120,237479136840,1460896562840,3487479717120,232528669360,232528890020,2922830451320,1198165482120,640418962220,-989496507235,77207918260,22000,88556719460,16557767808,61639180700,46698077928],p [e,c,f,b,b0,x,bL,j,V,A,y,l,t,N,bj,ci,ca] [1180,0xfa662b75f8,1273751733960,7835717927960,22314060868080,284955421660,631633653880,631634837420,0xf256cd42948,7042089522240,2331201682700,-5562016236595,414115197940,118000,474986040740,37866487776,326886545496],p [e,c,f,h,d,W,b,q,o,j,y,cy,ct,cA,bR,z,bv] [4,b1,b6,234113688532,1566799980108,0xfadfef5db4,b5,b2,cf,bs,304650568924,bs,-58515032621,b3,b4,bX,bs],p [e,c,f,d,W,b,q,b0,x,j,V,A,ct,cA,bR,ci,db] [2,dr,ds,5319652292,6206302234,dY,200,41771631442,1553540806,2006,33100723122,13006310468,eM,dy,dA,433543816,48274788682],p [e,c,f,h,d,W,b,q,b0,j,y,ct,cA,bR,z,ci,em] [60,bY,bt,487737742970,2275698261600,789021446640,f2,bq,195094596840,390189374220,1838432974500,-292441438015,bo,bp,343583089860,4012,19509465702],p [e,c,f,d,b,q,b0,x,be,V,A,y,dD,ct,cA,bR,cX] [4,b1,b6,33503915408,b5,b2,bl,bP,cx,26588792792,cx,11432305412,7079385072,bn,b3,b4,bW],p [e,c,f,d,W,B,b,q,j,V,y,ct,cA,bR,z,dc,er] [4,b1,b6,ek,46098336536,ee,b5,b2,bs,6503085216,ei,bn,b3,b4,bX,e3,bW],p [e,c,f,r,b,q,b0,x,j,V,A,y,ct,cA,bR,ci,bQ] [244,222382416424,263385951768,651080274208,1620267096968,24400,4324533800640,189531978332,244732,3740564373000,1586769877096,202947570404,-1114352756705,85630600252,98217452492,14981834560,56865766488],p [e,c,f,h,r,b,q,b0,x,j,V,A,ct,cA,bR,ci,ca] [240,218736803040,259068149280,227084964745,809885385420,1593705341280,24000,5012595773040,186424896720,240720,4078484767680,1560757256160,-1151013486110,84226819920,96607330320,3750469238,72412183023]]
@[reducible] def c9:List FQ.C:=[p [e,c,f,h,d,W,B,b,q,cE,dC,A,y,ct,cA,bR,cz] [4,b1,b6,35749590002,185620202602,46730348438,15625610678,b5,b2,1824491490,5708348520,13566245138,113024501684,-17906479765,b3,b4,cU],p [e,c,f,h,d,W,b,q,cE,j,fI,y,cy,ew,fj,z,bR] [108,98431561368,eQ,1836324,5898931472056,3925254211120,f5,10800,12036,842809045908,23411362052,2606838468468,12036,409337778167,37902068964,1320790423308,43473298644],p [e,c,f,h,d,W,B,b,q,cE,dC,A,y,ew,fj,cz,bR] [4,b1,b6,35749590002,185620202602,46730348438,15625610678,b5,b2,1824491490,5708348520,13566245138,113024501684,17906479765,b3,cU,b4],p [i,D,r,b,J,g,o,cb,j,bk,bC,N,M,dE,cY,fK,bc] [12,b8,dn,d6,d7,b7,bB,dq,cs,dp,bg,eZ,cQ,b9,cN,9841211441,ba],p [i,D,r,b,J,g,o,cb,j,bk,bC,N,M,l,bM,bc,cY] [12,b8,dn,d6,d7,b7,bB,dq,cs,dp,bg,eZ,cQ,cw,b9,ba,cN],p [i,D,r,b,J,g,o,cb,j,bk,M,l,bM,cZ,cY,cu,bc] [12,b8,dn,d6,d7,b7,bB,dq,cs,dp,cQ,cw,b9,eZ,cN,-10936840152,ba],p [i,D,r,b,J,g,o,cb,j,bk,M,l,bM,cY,dd,de,bc] [12,b8,dn,d6,d7,b7,bB,dq,cs,dp,cQ,cw,b9,cN,-289793539104,b1,ba],p [i,D,r,b,J,g,o,cb,j,bk,M,l,bM,cY,ey,ez,bc] [12,b8,dn,d6,d7,b7,bB,dq,cs,dp,cQ,cw,b9,cN,282502312336,bg,ba],p [i,r,b,g,o,j,bk,bC,N,M,fL,dF,dG,fN,fk,bf,bc] [8,163679424546,30861351654,800,5202525792,6214171248,91622157296,7291226768,48001191684,59329179816,22262159722,119841848868,6470810646,10271167581,2807560664,8635604976,3220244344],p [i,c,h,r,b,J,g,o,x,be,df,bS,eA,bb,fO,dH,fl] [6,cr,d5,26211048921,cO,cM,600,bh,cg,31610851176,54824363010,cw,45475671556,59348912964,ch,cl,cm],p [i,c,D,h,r,b,J,g,o,x,bb,dI,bj,cB,bD,cv,eB] [12,bg,b8,246494383304,167656446956,d6,d7,b7,bB,cs,118697825928,cw,b9,ba,181902686224,156075749688,cN]]
@[reducible] def c10:List FQ.C:=[p [i,D,r,W,fQ,b,g,o,x,cj,U,dW,bC,N,M,dE,cY,fm] [1,dm,15453034832,25585387803,2550390007,dw,100,355274216,cU,295041508,295041508,12121187950,dB,14672210736,4119567689,dt,11826146442,du],p [i,D,h,r,d,bd,bi,J,g,o,x,U,bC,N,fo,dE,d0,fm] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,bY,dx,26942144781,bo,d9,bp],p [i,D,h,r,d,bd,bi,J,g,o,x,U,bC,N,fo,dE,d0,bc] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,bY,dx,51093977361,bo,d9,bp],p [i,D,h,r,d,bd,bi,J,g,o,x,U,bC,N,l,bM,bc,d0] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,bY,dx,cC,bo,bp,d9],p [i,D,h,r,d,bd,bi,J,g,o,x,U,l,bM,cZ,d0,cu,bc] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,cC,bo,dx,d9,eN,bp],p [i,D,h,r,d,bd,bi,J,g,o,x,U,l,bM,d0,dd,de,bc] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,cC,bo,d9,-646567418992,bw,bp],p [i,D,h,r,d,bd,bi,J,g,o,x,U,l,bM,d0,ey,ez,bc] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,cC,bo,d9,dv,bY,bp],p [i,D,r,W,b,g,x,cj,bk,U,bC,M,dF,dG,eC,fk,ew,bc] [4,b6,78106476068,49578026556,b5,b2,bP,cf,44221461208,cf,b1,23599237340,35920328592,5699869720,eh,b3,15903649513,b4],p [i,D,r,W,b,g,x,cj,bk,U,bC,M,dF,dG,eC,fS,bN,bc] [4,b6,78106476068,49578026556,b5,b2,bP,cf,44221461208,cf,b1,23599237340,35920328592,5699869720,eh,11692308517,b3,b4],p [i,D,r,W,b,g,x,cj,bk,U,bC,M,dF,dG,eC,dg,bM,bc] [4,b6,78106476068,49578026556,b5,b2,bP,cf,44221461208,cf,b1,23599237340,35920328592,5699869720,eh,11692308517,b3,b4],p [i,c,r,b,J,g,o,cb,j,bk,N,M,bS,bf,fp,dJ,fT,dK] [6,cr,3682534451,cO,cM,600,bh,712431946,cg,68004186026,eT,d5,cw,ch,cl,d8,d8,cm],p [i,c,r,b,J,g,o,cb,j,bk,N,M,bS,dL,fq,dJ,fV,cB] [6,cr,3682534451,cO,cM,600,bh,712431946,cg,68004186026,eT,d5,cw,ch,cl,d8,d8,cm],p [i,c,r,b,J,g,o,cb,j,bk,N,M,bS,dL,dH,dJ,fW,cB] [6,cr,3682534451,cO,cM,600,bh,712431946,cg,68004186026,eT,d5,cw,ch,cl,d8,d8,cm],p [i,c,d,bd,bi,J,g,o,x,U,N,M,fX,I,ct,bf,fY,bc] [12,bg,247632489508,89726736128,47742955296,127428222360,b7,bB,cs,cx,164806146120,cQ,106959722724,-141751986024,44244763005,b8,b9,ba],p [i,c,D,h,r,b,J,g,o,j,U,M,I,bb,fr,bR,dK,fZ] [36,32810520456,38860222392,285397248536,636377691708,59671764212,179384036980,3600,23411366064,27963770616,137433235944,225030508136,-137433235944,81227005896,31283973965,12634022988,14491099548,372744814156],p [i,c,h,r,d,bd,bi,J,g,o,x,U,N,I,g0,bf,w,bT] [60,bY,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,dv,dX,cC,bt,bo,bp],p [i,c,D,r,bi,g,o,x,N,fs,I,dI,bj,cB,g2,bD,cv,ft] [2,dr,ds,11540739374,8981281878,200,bW,1553542812,2479188734,11131079861,-11131079861,2320648568,dy,dA,33661677310,15475674556,bs,18780132223],p [i,c,D,h,r,bi,J,g,o,cb,N,I,dI,bj,cB,bD,g3,fu] [20,bw,bG,76490523620,137428921828,8265110344,141073888784,bF,13006314480,bx,203370428384,-200600069132,38088030767,bJ,bK,35704384864,15535428120,cN],p [i,c,D,r,b,g,x,cj,M,I,bb,dI,bj,cB,fv,fw,cv,eB] [4,b1,b6,215927726496,b5,b2,bP,cf,210998514324,eh,191044890368,-11692308517,b3,b4,-90998526324,73138211300,cx,eV],p [i,c,cF,d,b,g,o,be,U,N,I,cc,bU,bf,bN,bV,ck,g5] [4,b1,130627177170,407020212406,b5,b2,1824491490,62562392150,35606642662,23879629288,-31722785632,122853389436,-14257496785,b6,b3,b4,cU,149809138924],p [i,c,h,r,b,g,bm,I,bb,bU,bf,bN,bV,bD,ck,eD,cv,g6] [12,bg,350544899144,68505606696,bu,b7,187593778724,601800279612,571923270256,-97507235055,b8,b9,ba,359999964000,bB,dz,121825658568,21893897880],p [i,c,d,b,g,o,M,I,di,bb,bU,bf,bN,bV,ck,eD,cv,g7] [16,14582453536,891515360516,106247022752,1600,7297965960,1371515312516,15535428120,372585774052,1679677720352,-435515457931,17271209952,5615121328,6440488688,bP,549615917396,177030143344,1513941883164],p [i,c,h,r,b,g,cj,I,bb,bU,bf,bN,bV,bD,ck,eD,cv,g8] [2,dr,30807503050,33147076623,dY,200,912245745,2854174260,25491319508,4461279263,ds,dy,dA,59999994000,388385703,20304276428,22128767918,53658076582],p [i,c,b,g,o,cb,M,bm,I,bb,bU,bf,bN,bV,bD,ck,fu,ft] [16,14582453536,106247022752,1600,7297965960,177030143344,49766013117,180393190287,364522415216,165735837188,-57029987140,17271209952,5615121328,6440488688,430233938883,bP,192192583765,207355024186],p [i,c,h,b,g,cj,cb,M,I,di,bb,bU,bf,bN,bV,bD,ck,eB] [20,bw,424913490402,bO,bF,9122457450,221287679180,205109999590,28541742600,107316153164,684177807736,-89532398825,bG,bJ,bK,394889940410,3883857030,310358917444],p [i,c,cF,d,b,g,j,M,I,bb,bU,bf,bN,bV,z,dj,d1,ga] [20,bw,3841360813476,2092229454216,bO,bF,ce,2692229394216,1968496039060,4134821788000,-775323009805,bG,bJ,bK,cd,1225621942880,74287409618,e0],p [i,c,r,bd,b,g,j,M,I,bb,bU,bf,bN,bV,z,dj,d1,gb] [12,bg,452825487396,e0,bu,b7,bA,359999964000,ej,cP,eO,b8,b9,ba,bZ,eV,bh,507204796532],p [i,c,bd,b,g,j,bm,I,bb,bU,bf,bN,bV,z,dM,gc,gd,bD] [12,bg,123132127512,bu,b7,bA,25442691724,43384452996,103695965024,-19469348175,b8,b9,ba,bZ,90188505336,bB,251714016568,269811458664],p [i,c,cF,b,g,x,M,I,cc,bb,bU,bf,bN,bV,d1,fv,fw,cv] [12,bg,54379309136,bu,b7,cs,100273623308,ej,eV,cP,eO,b8,b9,ba,bh,-512670246124,57530641948,156075749688],p [i,c,cF,b,g,j,bm,I,di,bb,bU,bf,bN,bV,z,dN,dO,bD] [12,bg,eW,bu,b7,bA,eS,f0,24072,cP,eO,b8,b9,ba,bZ,78902132628,bh,f3],p [i,c,h,d,b,g,j,M,bm,I,bb,bU,bf,bN,bV,z,dP,dQ] [12,bg,ea,e8,bu,b7,bA,ed,e7,ef,f4,-97507235055,b8,b9,ba,bZ,dz,bB],p [i,c,D,r,b,g,cj,bk,U,M,bm,I,cc,bb,dg,dR,ck,bc] [108,98431561368,eQ,59948642574,f5,10800,49261270230,25546754112,389802237820,1557344878180,990170640592,2734835093996,316826451472,2577268058976,483474953655,37902068964,20972827962,43473298644]]
@[reducible] def c11:List FQ.C:=[p [i,c,D,d,b,g,j,M,I,cc,bb,dg,dR,z,dj,dM,d1,bc] [12,bg,b8,f1,bu,b7,bA,151501599632,ej,e0,cP,eb,b9,bZ,3151332812,54379309136,bh,ba],p [i,c,D,cF,b,g,j,bm,I,di,bb,dg,dR,z,dN,dO,bD,bc] [12,bg,b8,eW,bu,b7,bA,eS,f0,24072,cP,eb,b9,bZ,78902132628,bh,f3,ba],p [i,c,D,h,d,b,g,j,M,bm,I,bb,dg,dR,z,dP,dQ,bc] [12,bg,b8,ea,e8,bu,b7,bA,ed,e7,ef,f4,97507235055,b9,bZ,dz,bB,ba],p [i,c,D,r,b,g,cj,bk,U,M,bm,I,cc,bb,bM,dS,ck,bc] [108,98431561368,eQ,59948642574,f5,10800,49261270230,25546754112,389802237820,1557344878180,990170640592,2734835093996,316826451472,2577268058976,37902068964,483474953655,20972827962,43473298644],p [i,c,D,d,b,g,j,M,I,cc,bb,bM,dS,z,dj,dM,d1,bc] [12,bg,b8,f1,bu,b7,bA,151501599632,ej,e0,cP,b9,eb,bZ,3151332812,54379309136,bh,ba],p [i,c,D,cF,b,g,j,bm,I,di,bb,bM,dS,z,dN,dO,bD,bc] [12,bg,b8,eW,bu,b7,bA,eS,f0,24072,cP,b9,eb,bZ,78902132628,bh,f3,ba],p [i,c,D,h,d,b,g,j,M,bm,I,bb,bM,dS,z,dP,dQ,bc] [12,bg,b8,ea,e8,bu,b7,bA,ed,e7,ef,f4,b9,97507235055,bZ,dz,bB,ba],p [i,D,h,r,d,bd,bi,J,g,o,x,U,I,cG,cu,w,bT,gg] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,dX,-664795485912,eN,bo,bp,cC],p [i,h,r,d,bd,bi,J,g,o,x,U,I,cG,cu,w,bT,gh,bf] [60,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,dX,-664795485912,eN,bo,bp,cC,bt],p [i,D,bd,b,g,o,U,bm,I,cc,cG,cu,w,bT,dk,bD,ck,gi] [24,25906814928,125124784300,159370534128,2400,10946948940,88515071672,195940765755,397485583473,149298039351,226730075478,-21873680304,8422681992,9660733032,85544980710,34292698924,cg,311032536279],p [i,D,h,r,b,g,o,U,bm,I,cG,cu,w,bT,dk,bD,ck,gj] [36,38860222392,611408039452,187687176450,239055801192,3600,16420423410,132772607508,305997776158,820175434236,739642721168,-32810520456,12634022988,14491099548,128317471065,947227284492,6990942654,132772607508],p [i,D,b,g,j,M,I,cc,cG,cu,w,bT,dk,z,dj,dM,d1,gk] [52,56131432344,345302823944,5200,338164124324,138966980016,547766524612,328693544748,1562497320920,-47392973992,18249144316,20931588236,253449263665,297772011212,272425751380,106258684992,16908208824,f1],p [i,D,cF,b,g,o,j,bm,I,cG,cu,w,bT,dk,z,dN,dO,bD] [20,bG,352198769406,bO,bF,2006,ce,225947511270,ec,501433540760,-18228066920,bJ,bK,97480475995,cd,131503518272,cS,861566583012],p [i,D,h,d,b,g,j,M,bm,I,cG,cu,w,bT,dk,z,dP,dQ] [12,b8,ea,e8,bu,b7,bA,ed,e7,ef,508961188232,-10936840152,b9,ba,97507235055,bZ,dz,bB],p [i,D,h,r,d,bd,bi,J,g,o,x,U,I,dd,de,w,bT,gm] [60,bt,bH,co,bE,bI,cn,cp,bq,bl,bz,bx,dX,-646567418992,bw,bo,bp,cC],p [i,h,r,bd,b,J,g,o,x,U,bm,I,cc,dd,de,w,bT,bf] [12,64954853851,83591091931,26454482035,40746570714,38938696350,b7,bB,cs,cx,19060539679,-21298112894,38054982176,-7431785344,b1,b9,ba,b8],p [i,D,b,g,o,x,cj,j,U,M,bm,I,cc,dd,de,w,bT,gn] [660,712437410520,4382689688520,66000,186920110992,221136254298,242288266848,291532873662,2667033495172,6070873689628,3304398143320,7488449201636,2765522708800,7886668783792,200508736120,231623754780,265670158380,1555390683321],p [i,D,h,r,d,bd,b,J,g,o,x,U,I,cc,ey,ez,w,bT] [6,ch,d5,51325815805,76242158716,3696971178,cO,cM,600,bh,cg,bs,-29709596126,38088030767,70279288,cr,cl,cm]]
@[reducible] def c12:List FQ.C:=[p [i,c,h,r,d,bd,b,J,g,o,x,U,N,bS,bf,fp,cH,go,dK] [60,bY,bH,e5,bE,bI,e4,e2,bq,bl,bz,bx,dv,e6,bt,bo,d4,d4,bp],p [i,c,h,r,d,bd,b,J,g,o,x,U,N,bS,dL,fq,cH,gp,cB] [60,bY,bH,e5,bE,bI,e4,e2,bq,bl,bz,bx,dv,e6,bt,bo,d4,d4,bp],p [i,c,h,r,d,bd,b,J,g,o,x,U,N,bS,dL,dH,cH,gq,cB] [60,bY,bH,e5,bE,bI,e4,e2,bq,bl,bz,bx,dv,e6,bt,bo,d4,d4,bp],p [i,c,h,r,B,b,J,g,o,x,U,df,bS,eA,dT,bb,dH,cH,fl] [6,cr,d5,54969881973,41712240516,cO,cM,600,bh,cg,25906814928,158715030,11428416523,15251054140,ch,7535283108,cl,ch,cm],p [i,r,b,J,g,o,j,bk,df,bC,M,bS,eA,gr,cZ,gs,fx,dJ,gv] [12,72060724011,40746570714,38938696350,b7,bB,cs,6617061834,65408087055,bg,cQ,5585623094,64695655109,b8,33231668160,ba,b9,22614140496,12634022988],p [i,c,D,bi,g,o,x,U,gw,gx,N,fs,I,fr,bR,dK,gy,gz,cv] [8,7291226768,8635604976,59006606260,800,5202525792,6214171248,15739740728,7341738020,7341738020,79161191180,56065058818,-79146537566,15052963959,2807560664,3220244344,86661268266,88483751744,56831277608]]
@[reducible] def c13:List FQ.C:=[p [i,h,r,d,bd,b,J,g,o,x,U,bC,bS,bf,dT,cZ,fy,fz,cH,gA] [60,bH,e5,bE,bI,e4,e2,bq,bl,bz,bx,bY,e6,25790765571,38976271749,dx,bp,bo,87279936909,63170114940],p [i,h,r,bd,b,J,g,o,x,U,df,bC,M,bS,dT,cZ,fy,fz,cH,fA] [6,10122451406,23712270373,27406018216,cO,cM,600,bh,cg,17822262776,12285543258,cr,12824705680,17868905211,ch,61844115072,cm,cl,11307070248,6317011494],p [i,h,r,bd,b,J,g,o,x,U,df,bC,M,bS,dT,cZ,gB,fx,fA,cH] [18,68029026994,45368298167,86182441256,61119856071,58408044525,1800,11705683032,13981885308,67342141456,16043600082,16405260228,812444264,59553295545,19430111196,203372084952,7245549774,6317011494,14491099548,38381145678]]
end _F786_2
private theorem _k39:FQ.allOk 1 _F786_2.c0=true:=by decide +kernel
private theorem _k40:FQ.allOk 3 _F786_2.c1=true:=by decide +kernel
private theorem _k41:FQ.allOk 5 _F786_2.c2=true:=by decide +kernel
private theorem _k42:FQ.allOk 6 _F786_2.c3=true:=by decide +kernel
private theorem _k43:FQ.allOk 8 _F786_2.c4=true:=by decide +kernel
private theorem _k44:FQ.allOk 9 _F786_2.c5=true:=by decide +kernel
private theorem _k45:FQ.allOk 15 _F786_2.c6=true:=by decide +kernel
private theorem _k46:FQ.allOk 16 _F786_2.c7=true:=by decide +kernel
private theorem _k47:FQ.allOk 16 _F786_2.c8=true:=by decide +kernel
private theorem _k48:FQ.allOk 16 _F786_2.c9=true:=by decide +kernel
private theorem _k49:FQ.allOk 17 _F786_2.c10=true:=by decide +kernel
private theorem _k50:FQ.allOk 17 _F786_2.c11=true:=by decide +kernel
private theorem _k51:FQ.allOk 18 _F786_2.c12=true:=by decide +kernel
private theorem _k52:FQ.allOk 19 _F786_2.c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PriceCaseG32y60x102q0:MixRules62 .psi 32 ⟨28032529409,21392090487,-29999997000,6489782725,17647609610,-24137376335,-4641297136,0,911403346,27961902516,650315724,776771406,-9891485494,100,1079450622,0,350945083⟩ 402530543:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u8:=h.q.hr;have u9:=h.q.ha;have k2:=h.limit;have k3:=h.cz;have k4:=h.bi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨q2,q6,t3,t9⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6⟩
  ·have mixZ:=pickZero73_0 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩
   ·exact FQ.g15 _k45 0 u5 u7 h.q.hs k4 k3 u0 x7 un ue ezr erz q2 q6 t9 o3
   ·exact FQ.g15 _k45 1 u5 u7 h.q.hs k4 u0 x7 un ue ezr erz q2 q6 t9 o3 t4
  ·have mixZ:=pickZero73_1 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5⟩|⟨q4,q5,y3⟩
   ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k39 0 q3 q1)
      ·rcases splitGap53 h.modT (by decide) (17) with q7|q7
       ·exact FQ.g16 _k46 0 u5 u6 u1 u3 u9 k4 k3 ezr erz az q2 q6 q5 q0 y4 q7
       ·rcases step53 w (0) with y1|y1
        ·exact FQ.g16 _k46 1 u5 u6 u1 u8 k4 k3 u0 av ez ezr q2 q6 q5 q0 y4 y1
        ·rcases h.uCases with y5|⟨y5,t7,x0,x1,m6⟩
         ·exact FQ.g15 _k45 2 u5 u6 u3 u8 k4 k3 u0 ez erz q2 q6 q5 q7 y1 y5
         ·exact FQ.g16 _k46 2 u5 u6 u1 u3 k4 k3 u0 ezr erz az q2 q6 q5 q0 q7 y5
     ·exact FQ.g16 _k46 3 u5 u6 u3 u4 h.so k3 k2 u0 ut ez q2 q6 q5 q0 q3 q9
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,y4⟩|q1|q1|q1
      ·exact False.elim (FQ.f1 _k39 1 q3 q1)
      ·exact False.elim (FQ.f3 _k40 0 q9 q1)
      ·exact FQ.g16 _k46 4 u5 u6 u3 u8 k4 k3 ut ez erz q2 q6 q5 q3 o1 y6 q1
      ·exact FQ.g16 _k46 5 u5 u6 u1 u3 k4 k3 k2 u0 ut ez erz q2 q6 q5 q3 q1
      ·exact FQ.g16 _k46 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 y4
      ·exact FQ.g16 _k46 7 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q3 o1 q1
      ·exact FQ.g16 _k46 8 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q1
      ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q1
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,y4⟩|q1|q1|q1
      ·exact False.elim (FQ.f1 _k39 1 q3 q1)
      ·exact False.elim (FQ.f3 _k40 0 q9 q1)
      ·exact FQ.g16 _k46 10 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 q0 y6 q1
      ·exact FQ.g16 _k46 11 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q3 y6 q1
      ·exact FQ.g16 _k46 12 u5 u6 u1 u3 k4 k3 k2 x7 un ez ezr erz q2 q6 q5 q1
      ·exact FQ.g16 _k46 13 u5 u6 u1 u3 k4 k3 x7 un ez ezr erz q2 q6 q5 y6 q1
      ·exact FQ.g16 _k46 14 u5 u6 u1 u3 k4 k3 k2 x7 ut ez ezr erz q2 q6 q5 q1
      ·exact FQ.g16 _k46 15 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q3 q1
     ·exact FQ.g16 _k46 16 u5 u6 u1 u3 u8 k4 k3 ut ez erz q2 q6 q5 q3 o1 y6
     ·rcases h.alignedZero73 q3 q9 with ⟨q1,alignedPay⟩|⟨⟨q1,y4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 17 u5 u6 u8 k4 k3 x7 re un ezr q2 q6 q5 q0 y6 q1 q7
       ·exact FQ.g16 _k46 18 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q3 y6 q7
      ·rcases alignedPay with q7|⟨q7,o9⟩
       ·exact FQ.g16 _k46 19 u5 u6 u8 k4 k3 x7 re un ezr q2 q6 q5 q0 y6 q1 q7
       ·exact FQ.g16 _k46 20 u5 u6 u1 u8 k4 k3 k2 ut ez erz q2 q6 q5 q3 q7 o9
      ·exact FQ.g16 _k46 21 u5 u6 u3 u4 u8 k4 k3 ut erz hz.hw q2 q6 q5 q3 y6 q1
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 22 u5 u6 u8 k4 k3 x7 re un ezr q2 q6 q5 q0 y6 q1 q7
       ·exact FQ.g16 _k46 23 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q3 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 24 u5 u6 u8 k4 k3 x7 re un ezr q2 q6 q5 q0 y6 q1 q7
       ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q7
     ·rcases h.alignedZero73 q3 q9 with ⟨q1,alignedPay⟩|⟨⟨q1,y4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 25 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 q0 y6 q7
       ·exact FQ.g16 _k46 26 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q3 y6 q7
      ·rcases alignedPay with q7|⟨q7,o9⟩
       ·exact FQ.g16 _k46 25 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 q0 y6 q7
       ·exact FQ.g16 _k46 27 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q3 o9
      ·exact FQ.g16 _k46 28 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q3 y6 q1
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 25 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 q0 y6 q7
       ·exact FQ.g16 _k46 23 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q3 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k46 25 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 q0 y6 q7
       ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q7
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k39 0 q0 q3)
     ·rcases splitGap53 h.modT (by decide) (17) with q1|q1
      ·exact FQ.g16 _k46 29 u5 u6 u1 u3 u9 k4 k3 x9 ezr erz az q2 q6 q5 q9 q1
      ·rcases step53 w (0) with q7|q7
       ·exact FQ.g16 _k46 30 u5 u6 u3 u8 u9 k4 k3 x9 un ezr erz q2 q6 q5 q1 q7
       ·rcases h.uCases with y1|⟨y1,t2,w7,m0,m1⟩
        ·exact FQ.g15 _k45 2 u5 u6 u3 u8 k4 k3 u0 ez erz q2 q6 q5 q1 q7 y1
        ·exact FQ.g16 _k46 31 u5 u6 u1 u3 k4 k3 u0 x9 ezr erz az q2 q6 q5 q1 y1
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k39 0 q3 q1)
      ·exact FQ.g16 _k47 0 u5 u6 u1 u3 u4 k4 k3 av ezr erz az q2 q6 q5 q0 y4
     ·exact FQ.g16 _k47 1 u5 u6 u3 u4 k4 k3 k2 x7 ut ez ezr q2 q6 q5 q0 q9
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,y4⟩|q1|q1|q1
      ·exact False.elim (FQ.f1 _k39 1 q3 q1)
      ·exact False.elim (FQ.f3 _k40 0 q9 q1)
      ·exact FQ.g16 _k46 4 u5 u6 u3 u8 k4 k3 ut ez erz q2 q6 q5 q3 o1 y6 q1
      ·exact FQ.g16 _k47 2 u5 u6 u1 u3 u4 k4 k3 k2 u0 ut erz q2 q6 q5 q3 q1
      ·exact FQ.g16 _k46 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 y4
      ·exact FQ.g16 _k46 7 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q3 o1 q1
      ·exact FQ.g16 _k46 8 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q1
      ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q1
     ·rcases h.zero67plus with q1|q1|q1|q1|⟨q1,y4⟩|q1|q1|q1
      ·exact False.elim (FQ.f1 _k39 1 q3 q1)
      ·exact False.elim (FQ.f3 _k40 0 q9 q1)
      ·exact FQ.g16 _k47 3 u5 u6 u7 u3 u8 k4 k3 x7 un ezr erz q2 q6 q5 y6 q1
      ·exact FQ.g16 _k46 11 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q3 y6 q1
      ·exact FQ.g16 _k46 12 u5 u6 u1 u3 k4 k3 k2 x7 un ez ezr erz q2 q6 q5 q1
      ·exact FQ.g16 _k46 13 u5 u6 u1 u3 k4 k3 x7 un ez ezr erz q2 q6 q5 y6 q1
      ·exact FQ.g16 _k46 14 u5 u6 u1 u3 k4 k3 k2 x7 ut ez ezr erz q2 q6 q5 q1
      ·exact FQ.g16 _k46 15 u5 u6 u1 u3 u8 k4 k3 k2 ut ez erz q2 q6 q5 q3 q1
     ·exact FQ.g16 _k46 16 u5 u6 u1 u3 u8 k4 k3 ut ez erz q2 q6 q5 q3 o1 y6
     ·rcases h.alignedZero73 q3 q9 with ⟨q1,alignedPay⟩|⟨⟨q1,y4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 4 u5 u6 u1 u8 k4 k3 ut ezr erz q2 q6 q5 q3 y6 q1 q7
       ·exact FQ.g16 _k46 18 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q3 y6 q7
      ·rcases alignedPay with q7|⟨q7,o9⟩
       ·exact FQ.g16 _k47 5 u5 u6 u1 u8 k4 k3 x7 un ezr erz q2 q6 q5 q1 y4 q7
       ·exact FQ.g16 _k46 20 u5 u6 u1 u8 k4 k3 k2 ut ez erz q2 q6 q5 q3 q7 o9
      ·exact FQ.g16 _k46 21 u5 u6 u3 u4 u8 k4 k3 ut erz hz.hw q2 q6 q5 q3 y6 q1
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 6 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 y6 q1 q7
       ·exact FQ.g16 _k46 23 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q3 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 7 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 y6 q1 q7
       ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q7
     ·rcases h.alignedZero73 q3 q9 with ⟨q1,alignedPay⟩|⟨⟨q1,y4⟩,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩|⟨q1,alignedPay⟩
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 8 u5 u6 u1 u8 k4 k3 ut ezr erz q2 q6 q5 q3 y6 q1 q7
       ·exact FQ.g16 _k47 9 u5 u6 u1 u3 k4 k3 k2 ut ez erz q2 q6 q5 q3 y6 q7
      ·rcases alignedPay with q7|⟨q7,o9⟩
       ·exact FQ.g16 _k47 10 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 y6 y4 q7
       ·exact FQ.g16 _k46 6 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 o9
      ·exact FQ.g16 _k46 28 u5 u6 u1 u3 u4 u8 k4 k3 ut erz q2 q6 q5 q3 y6 q1
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 11 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 y6 q1 q7
       ·exact FQ.g16 _k46 23 u5 u6 u3 u4 u8 k4 k3 k2 ut erz hz.hw q2 q6 q5 q3 q7
      ·rcases alignedPay with q7|q7
       ·exact FQ.g16 _k47 12 u5 u6 u8 k4 k3 x7 re un ezr erz q2 q6 q5 y6 q1 q7
       ·exact FQ.g16 _k46 9 u5 u6 u1 u3 u4 u8 k4 k3 k2 ut erz q2 q6 q5 q3 q7
   ·rcases h.noGPay with q0|⟨q0,q8⟩|q0
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k39 0 q3 q1)
      ·exact FQ.g16 _k47 13 u5 u6 u1 u3 u8 u9 k4 u0 ezr erz q2 q6 q5 y3 q0 y4
     ·exact FQ.g16 _k47 14 u5 u6 u3 u4 h.so k2 u0 ut ez q2 q6 q5 y3 q0 q3 q9
     ·exact FQ.g16 _k47 15 u5 u6 u1 u3 k4 k2 u0 ut ez erz q2 q6 q5 y3 q3 y6
     ·exact FQ.g16 _k47 16 u5 u6 u1 u3 k4 k2 x7 un ez ezr erz q2 q6 q5 y3 y6
     ·exact FQ.g16 _k47 17 u5 u6 u1 u3 u8 k4 ut ez erz q2 q6 q5 y3 q3 o1 y6
     ·exact FQ.g16 _k47 18 u5 u6 u3 u4 u8 k4 k2 ut ez q2 q6 q5 y3 q0 q3 y6
     ·exact FQ.g16 _k47 19 u5 u6 u4 u8 k4 k2 ut ez ezr q2 q6 q5 y3 q0 q3 y6
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k39 0 q0 q3)
     ·exact FQ.g16 _k47 20 u5 u6 u1 u3 u8 u9 k4 u0 x9 ezr erz q2 q6 q5 y3 q9
    ·rcases h.zeros60 with ⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩|⟨q3,q9,o1,y6⟩
     ·exact FQ.g16 _k47 21 u5 u6 u1 u3 u9 k4 ez ezr erz az q2 q6 q5 y3 q0 q9
     ·exact FQ.g16 _k47 22 u5 u6 u3 u4 k4 k2 x7 ut ez ezr q2 q6 q5 y3 q0 q9
     ·exact FQ.g16 _k47 15 u5 u6 u1 u3 k4 k2 u0 ut ez erz q2 q6 q5 y3 q3 y6
     ·exact FQ.g16 _k47 16 u5 u6 u1 u3 k4 k2 x7 un ez ezr erz q2 q6 q5 y3 y6
     ·exact FQ.g16 _k47 17 u5 u6 u1 u3 u8 k4 ut ez erz q2 q6 q5 y3 q3 o1 y6
     ·exact FQ.g16 _k47 23 u5 u6 k4 k2 re ut ez ezr erz q2 q6 q5 y3 q0 q3 y6
     ·exact FQ.g16 _k47 24 u5 u6 k4 k2 x7 re ut ez ezr erz q2 q6 q5 y3 q0 y6
  ·have mixZ:=pickZero73_2 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5⟩
   ·rcases h.fix with q0|⟨q0,q8,o2⟩
    ·rcases h.noGPay with q3|⟨q3,q9⟩|q3
     ·exact FQ.g16 _k47 25 u5 u6 u1 u3 u4 k4 k3 u0 ut erz az q2 q6 q5 q0 q3
     ·exact False.elim (FQ.f1 _k39 1 q0 q3)
     ·rcases h.zeros60 with ⟨q1,y4⟩|⟨q1,y4⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩|⟨q1,y4,y9,o0⟩
      ·exact False.elim (FQ.f1 _k39 1 q0 q1)
      ·exact FQ.g16 _k47 26 u5 u6 u3 u4 k4 k3 k2 x7 ut ez ezr q2 q6 q5 q3 y4
      ·exact FQ.g16 _k47 27 u5 u6 u1 u3 u4 k4 k3 k2 ut erz q2 q6 q5 q0 q3 o0
      ·exact FQ.g16 _k47 28 u5 u6 u3 k4 k3 k2 x7 un ez ezr erz hz.hw q2 q6 q5 o0
      ·exact FQ.g16 _k47 29 u5 u6 u3 u4 u8 k4 k3 ut ez erz q2 q6 q5 q0 y9 o0
      ·exact FQ.g16 _k47 30 u5 u6 u7 k4 k3 k2 x7 ut ez ezr erz q2 q6 q5 q3 o0
      ·exact FQ.g16 _k47 31 u5 u6 u1 u7 k4 k3 k2 x7 ut ez ezr q2 q6 q5 q3 o0
    ·rcases h.cash67 with q3|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k39 0 q0 q3)
     ·exact FQ.g16 _k48 0 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q5 q9
  ·rcases h.fix with q4|⟨q4,q5,y3⟩
   ·have mixZ:=pickZero73_3 (by decide) q2 mix
    try simp only[TSpec62,psiSpec] at mixZ
    rcases mixZ with ⟨q0,q8⟩
    ·exact FQ.g16 _k48 1 u5 u6 u1 u3 u4 k4 k3 x9 ut rb erz az q2 q6 q4 q8
   ·rcases h.cash67 with q0|⟨q0,q8⟩
    ·exact False.elim (FQ.f1 _k39 0 q4 q0)
    ·have mixZ:=pickZero73_3 (by decide) q2 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨q3,q9⟩
     ·exact FQ.g16 _k48 2 u5 u6 u1 u3 u4 u8 k4 k3 x9 av ezr erz q2 q6 q8 q9
  ·have mixZ:=pickZero73_4 (by decide) q2 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact FQ.g15 _k45 3 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q2 q6 y3
   ·exact FQ.g15 _k45 4 u5 u6 u7 k4 u0 ut uv uk ez kz kwz q2 q6 q5 y3
   ·exact FQ.g15 _k45 5 u5 u6 u7 k4 k3 u0 ut uv uk ez kz kwz q6 q4 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨q2,q6⟩|⟨q2,q6⟩|⟨q2,q6,t3⟩|⟨q2,q6,t3⟩|⟨q2,q6⟩
  ·rcases hf with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact FQ.g17 _k49 0 u6 u7 u4 h.q.hK k4 k3 u0 x7 x9 av uk cm hg ie q6 q4 q8
    ·exact FQ.g16 _k48 3 u6 u7 k4 k6 k3 u0 um ut uv cm hg ie q6 q4 q0 o2
    ·exact False.elim (FQ.f3 _k40 1 q2 q0)
    ·exact False.elim (FQ.f3 _k40 2 q2 q0)
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact FQ.g17 _k49 1 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av cm hg q2 q6 q4 q8
    ·exact FQ.g17 _k49 2 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av cm hg q2 q6 q4 o2
    ·exact False.elim (FQ.f3 _k40 1 q2 q0)
    ·exact False.elim (FQ.f3 _k40 2 q2 q0)
  ·rcases h.far1 hg more q2 with q4|q4
   ·rcases costs53 mix hp with ⟨q0,q8⟩|⟨q0,q8,o2⟩|⟨q0,q8,o2⟩|⟨q0,q8⟩
    ·exact False.elim (FQ.f3 _k40 3 q2 q0)
    ·rcases hf with q3|q3
     ·exact FQ.g16 _k48 4 u6 u7 k4 k6 k3 u0 um ut uv cm hg ie q2 q6 o2 q3
     ·exact FQ.g17 _k49 3 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av cm hg q2 q6 o2 q3
    ·exact False.elim (FQ.f3 _k40 4 q2 q0)
    ·exact False.elim (FQ.f3 _k40 5 q2 q0)
   ·rcases hf with q0|q0
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k39 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g16 _k48 5 u6 u7 k4 k6 k3 u0 um ut uv ie q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g16 _k48 6 u6 u7 k4 k6 k3 u0 um ut uv ie q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g16 _k48 7 u6 u7 k4 k6 k3 u0 um ut uv ie q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
    ·rcases h.bucket hg with q3|⟨q3,q9⟩|⟨q3,q9⟩|⟨q3,q9⟩
     ·exact False.elim (FQ.f1 _k39 2 q4 q3)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g17 _k49 4 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av q2 q6 q4 q0 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g17 _k49 5 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
     ·rcases costs53 mix hp with ⟨q1,y4⟩|⟨q1,y4,y9⟩|⟨q1,y4,y9⟩|⟨q1,y4⟩
      ·exact False.elim (FQ.f3 _k40 3 q2 q1)
      ·exact FQ.g17 _k49 6 u6 u1 u7 u3 u9 h.b0 k6 k3 u0 x7 av q2 q6 q0 q3 q9 y9
      ·exact False.elim (FQ.f3 _k40 4 q2 q1)
      ·exact False.elim (FQ.f3 _k40 5 q2 q1)
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k40 6 q2 q4)
   ·exact False.elim (FQ.f3 _k40 7 q2 q5)
   ·exact FQ.g16 _k48 8 u7 k4 k3 u0 ut uv cm hg ie ef gr her q2 t3 q5 y3
   ·exact FQ.g17 _k49 7 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw t3 q4 q5
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k40 8 q2 q4)
   ·exact False.elim (FQ.f3 _k40 9 q2 q5)
   ·exact False.elim (FQ.f3 _k40 10 q2 q4)
   ·exact FQ.g17 _k49 8 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw q2 t3 q5
  ·rcases costs53 mix hp with ⟨q4,q5⟩|⟨q4,q5,y3⟩|⟨q4,q5,y3⟩|⟨q4,q5⟩
   ·exact False.elim (FQ.f3 _k40 11 q2 q4)
   ·exact False.elim (FQ.f3 _k40 12 q2 q5)
   ·exact False.elim (FQ.f3 _k40 13 q2 q4)
   ·exact FQ.g17 _k49 9 u6 u7 u4 k4 k3 x7 x9 uv av cm ie gr her hw q2 q6 q5
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have u0:=h.pay.pos;have u1:=h.q.he.1;have u3:=h.q.hv.1;have u5:=h.q.hc;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with y0|y0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) y0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9⟩:=mixCell
     exact FQ.g18 _k51 0 u5 u1 u7 u3 u9 k4 k6 k3 u0 x7 av hg hs hL wax1 q4 q3 q9
    ·have q0:=q4
     obtain ⟨q3,q9⟩:=mixCell
     exact FQ.g17 _k49 10 u5 u7 k4 k6 k3 u0 um ut uv hg ie hs hL wax1 q4 q3 q9
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k51 1 u5 u1 u7 u3 u9 k4 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g17 _k49 11 u5 u7 k4 k6 k3 u0 um ut uv hg ie hs wax1 wax3 q4 q3 y6
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g18 _k51 2 u5 u1 u7 u3 u9 k4 k6 k3 u0 x7 av hg hs wax1 wax3 q4 q3 y6
    ·have q0:=q4
     obtain ⟨q3,q9,o1,y6⟩:=mixCell
     exact FQ.g17 _k49 12 u5 u7 k4 k6 k3 u0 um ut uv hg ie hs wax1 wax3 q4 q3 y6
   ·rcases nu with q4|q4
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g18 _k51 3 u5 u1 u7 h.q.hr k4 k6 k3 u0 x7 av ur hs rv lmu y0 wax2 q4 o1
    ·have q0:=q4
     obtain ⟨q3,q9,o1⟩:=mixCell
     exact FQ.g16 _k48 9 u5 u1 u7 k4 k6 k3 u0 x7 un ur hs rv y0 wax0 wax2 o1
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with q4|q4
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k52 0 u1 u7 u3 u9 k4 k6 k3 u0 x7 av cm hs hL lmu2 y0 y2 y q4 q0
    ·exact FQ.g19 _k52 1 u1 u7 u9 k4 k6 k3 u0 x7 av ur cm ie hs lmu2 y0 y2 y q4 q0
   ·rcases nu with q0|q0
    ·exact FQ.g19 _k52 2 u1 u7 u9 k4 k6 k3 u0 x7 av ur cm ie hs lmu y0 y2 y q4 q0
    ·exact FQ.g18 _k51 4 u7 k4 k6 k3 u0 ut uv ur cm ie hs rv lmu2 y0 y2 y q4 q0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x7:=h.pay.pole.1;have x9:=h.pay.floor;have u0:=h.pay.pos;have u1:=h.q.he.1;have u2:=h.q.he.2;have u3:=h.q.hv.1;have u4:=h.q.hv.2;have u5:=h.q.hc;have u6:=h.q.hL;have u7:=h.q.hi;have u9:=h.q.ha;have k3:=h.cz;have k4:=h.bi;have k5:=h.b0;have k6:=h.so
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with y0|⟨y0,o6⟩|⟨y0,o6⟩|⟨y0,o6⟩
  ·have oneAll:=mainBands73 (by decide) (one y0) (mainY y0) (mainY y0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (FQ.f8 _k43 0 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 _k43 1 u3 u4 u9 k5 k6 hg hw high.eq wax0)
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    exact FQ.g17 _k49 13 u5 u3 u9 k5 k6 k3 u0 x7 av hg ie hw high.eq wax0 wax1 wax2 y3
   ·obtain ⟨q4,q5⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (14) with q0|q0
    ·rcases step53 r (28) with q3|q3
     ·exact False.elim (FQ.f8 _k43 2 u3 u4 u9 k5 k6 hg high.eq wax0 q3)
     ·rcases h.uCases with q1|⟨q1,y4,y9,o0,w0⟩
      ·exact FQ.g18 _k51 5 u5 u6 k5 k3 u0 x7 av yn ya hg la high.eq wax0 wax1 q5 q0 q3 q1
      ·exact False.elim (FQ.f9 _k44 0 u2 u3 u4 k5 k6 hg high.eq wax0 q0 y9)
    ·exact FQ.g17 _k49 14 u5 u6 u1 u7 k4 k6 k3 u0 ut av ie high.eq y0 wax0 wax1 q5 q0
   ·obtain ⟨q4,q5,y3,o3⟩:=mixCell
    exact FQ.g17 _k49 15 u5 u1 u7 u3 u9 k5 k6 k3 u0 x7 av hg high.eq wax0 wax1 wax3 o3
   ·obtain ⟨q4,q5,y3⟩:=mixCell
    rcases step53 r (22) with q0|q0
    ·rcases splitGap53 h.q.hp (by decide) (10) with q3|q3
     ·exact False.elim (FQ.f9 _k44 1 u2 u3 u4 u9 k5 k6 hg high.eq wax0 q3)
     ·exact False.elim (FQ.f9 _k44 2 u3 u9 k5 k6 hg ie high.eq wax0 q0 q3)
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·rcases h.uCases with q1|⟨q1,y4,y9,o0,w0⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with q7|q7
       ·exact FQ.g17 _k49 16 u5 u6 u7 k5 k3 u0 x7 hg la high.eq wax0 wax2 y3 q0 q3 q1 q7
       ·exact FQ.g16 _k48 10 u5 u6 u1 u7 k4 k6 k3 u0 x7 y0 wax0 wax2 y3 q3 q1 q7
      ·exact FQ.g17 _k49 17 u5 u6 u1 u7 k5 k6 k3 u0 um hg high.eq wax0 wax2 y3 q3 y4 y9
     ·rcases splitGap53 h.q.hp (by decide) (11) with q1|q1
      ·exact False.elim (FQ.f6 _k42 0 u2 hg high.eq wax0 q9 y6 q1)
      ·exact FQ.g17 _k49 18 u5 u6 u7 k4 k3 x7 x9 ie high.eq y0 wax0 wax2 y3 q3 q9 w3 q1
   ·obtain ⟨q4,q5,y3,_⟩:=mixCell
    rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4,t5⟩|⟨q0,q8,o2,o4,t5⟩
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k39 0 q0 q1)
      ·rcases splitGap53 h.q.hp (by decide) (10) with q7|q7
       ·exact FQ.g17 _k49 19 u5 u2 u3 k4 k3 u0 un av hg high.eq high.w2 wax0 wax1 wax2 y3 y4 q7
       ·rcases h.uCases with y1|⟨y1,t2,w7,m0,m1⟩
        ·rcases splitGap53 h.modT (by decide) (10) with y5|y5
         ·exact FQ.g17 _k49 20 u5 u1 u7 k4 k3 lm high.eq y0 wax0 wax1 wax2 y3 q3 y4 q7 y1 y5
         ·rcases step53 k (26) with y8|y8
          ·exact FQ.g17 _k49 21 u5 u3 k4 k3 u0 ie high.eq high.w5 y0 wax0 wax1 wax2 y3 y4 q7 y1 y8
          ·exact FQ.g17 _k49 22 u5 u1 u7 k4 k3 x9 high.eq y0 wax0 wax1 wax2 y3 q3 y4 q7 y1 y8
        ·rcases splitGap53 h.q.hp (by decide) (11) with y5|y5
         ·exact FQ.g17 _k49 23 u5 k4 k3 u0 um ie lm high.eq y0 wax0 wax1 wax2 y3 q3 y4 w7 y5
         ·exact FQ.g17 _k49 24 u5 u1 k4 k3 x9 um ie high.eq high.w5 y0 wax0 wax1 wax2 y3 q3 y4 y5
     ·exact False.elim (FQ.f1 _k39 0 q0 t6)
    ·rcases step53 p (53) with q3|q3
     ·exact FQ.g17 _k49 25 u5 u2 u3 k4 k3 ut ie high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4 q3
     ·rcases step53 e (0) with q1|q1
      ·exact FQ.g17 _k49 26 u5 u7 u9 k4 k3 ut ie high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4 q1
      ·rcases h.vCases with q7|⟨q7,o9,t8,w1,m4,m5⟩
       ·exact FQ.g17 _k49 27 u5 u9 k4 k3 ut lm high.eq y0 wax0 wax1 wax2 y3 q0 o2 q3 q1 q7
       ·exact FQ.g17 _k49 28 u5 u2 k4 k3 x7 ie high.eq high.w2 y0 wax0 wax1 wax2 y3 o4 q7 o9 m5
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·exact FQ.g17 _k49 29 u5 u2 k4 k3 ut lm high.eq high.w5 y0 wax0 wax1 wax2 y3 q0 q8 o4 q3
     ·exact False.elim (FQ.f6 _k42 1 u2 u7 high.w2 o2 q3 q9)
    ·exact FQ.g17 _k49 30 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
    ·exact FQ.g17 _k49 30 u5 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 wax1 wax2 y3 q0 q8 o4
   ·rcases se y0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k39 0 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k49 31 u5 u6 u7 k4 k3 x9 uv av ie lm high.eq high.w2 y0 wax0 y7 q8 q9
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 0 u5 u6 u3 k4 k3 ut ie high.eq high.w2 y0 wax0 y7 q4 q5 y3 o3 q8
     ·rcases h.vCases with q0|⟨q0,q8,o2,o4,t5,w9⟩
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k50 1 u5 u6 u2 k4 k3 ut lm high.eq high.w5 y0 wax0 y7 q4 q5 o3 q0 q9
      ·exact False.elim (FQ.f6 _k42 1 u2 u7 high.w2 y3 q0 q8)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 2 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 2 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax0 y7 q4 q5 o3 q8
    ·rcases h.mains60 high with ⟨q4,q5⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3⟩|⟨q4,q5,y3,o3,t4⟩|⟨q4,q5,y3,o3,t4⟩
     ·rcases h.cash67 with q0|⟨q0,q8⟩
      ·exact False.elim (FQ.f1 _k39 0 q4 q0)
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k50 3 u5 u6 u7 k4 k3 x9 uv av ie lm high.eq high.w2 y0 wax1 ge8 q8 q9
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 4 u5 u6 u3 k4 k3 ut ie high.eq high.w2 y0 wax1 ge8 q4 q5 y3 o3 q8
     ·rcases h.vCases with q0|⟨q0,q8,o2,o4,t5,w9⟩
      ·obtain ⟨q3,q9⟩:=mixCell
       exact FQ.g17 _k50 5 u5 u6 u2 k4 k3 ut lm high.eq high.w5 y0 wax1 ge8 q4 q5 o3 q0 q9
      ·exact False.elim (FQ.f6 _k42 1 u2 u7 high.w2 y3 q0 q8)
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 6 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
     ·obtain ⟨q0,q8⟩:=mixCell
      exact FQ.g17 _k50 6 u5 u6 u1 u3 k4 k3 ut ie lm high.eq y0 wax1 ge8 q4 q5 o3 q8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 y0 with q4|⟨q4,q5⟩|q4
   ·exact FQ.g17 _k50 7 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k50 8 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4 q5
   ·rcases h.mains60 high with ⟨q0,q8⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4⟩|⟨q0,q8,o2,o4,t5⟩|⟨q0,q8,o2,o4,t5⟩
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·rcases h.cash67 with q1|⟨q1,y4⟩
      ·exact False.elim (FQ.f1 _k39 0 q0 q1)
      ·rcases splitGap53 h.q.hp (by decide) (21) with q7|q7
       ·exact FQ.g17 _k50 9 u6 u9 k4 k3 u0 av lm high.eq high.w2 y0 o6 y y2 q4 q3 y4 q7
       ·exact FQ.g17 _k50 10 u6 u1 u7 k4 k3 u0 av lm high.eq y0 o6 y y2 q4 q3 y4 q7
     ·exact False.elim (FQ.f1 _k39 0 q0 t6)
    ·rcases splitGap53 h.q.hp (by decide) (20) with q3|q3
     ·exact False.elim (FQ.f6 _k42 2 u2 u3 u4 u9 lm y0 q3)
     ·rcases step53 r (42) with q1|q1
      ·exact False.elim (FQ.f5 _k41 0 u9 high.eq y0 q8 q3 q1)
      ·exact FQ.g17 _k50 11 u6 k4 k3 ut ie high.eq high.w2 y0 o6 y y2 q4 q0 q8 o2 o4 q1
    ·rcases h.vCases with q3|⟨q3,q9,o1,y6,t6,w3⟩
     ·exact FQ.g17 _k50 12 u6 u2 k4 k3 u0 ut lm high.eq y0 o6 y y2 q4 q0 q8 o4 q3
     ·exact False.elim (FQ.f6 _k42 1 u2 u7 high.w2 o2 q3 q9)
    ·exact FQ.g17 _k50 13 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q0 q8 o4
    ·exact FQ.g17 _k50 13 u6 u1 u3 k4 k3 ut ie lm high.eq y0 o6 y y2 q4 q0 q8 o4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 y0 with q4|⟨q4,q5,y3⟩|q4
   ·exact FQ.g17 _k50 14 u6 u1 u7 u3 u9 k5 k6 k3 u0 x7 av high.eq y0 o6 y y2 q4
   ·exact FQ.g17 _k50 15 u1 u7 u9 k4 k6 k3 u0 x7 av lm high.eq high.w2 y0 o6 y y2 q5
   ·exact FQ.g17 _k50 16 u6 k4 k3 u0 x7 x9 ut av ie lm high.eq high.w2 y0 o6 y y2 q4
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact FQ.g17 _k50 17 u6 u1 u7 u3 u9 k4 k6 k3 u0 x7 av high.eq high.w2 y0 o6 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end
